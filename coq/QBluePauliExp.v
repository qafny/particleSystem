(* exp(-i t P) for Pauli strings, and the qubit-indexed tensor product used by
   the synthesis proofs (QBlueSynthDigitalProof.v, QBlueSynthProof.v).

   A Pauli string squares to I, so its exponential is cos t I - i sin t P.
   Strings are built with qubit 0 as the leftmost factor, the same order as
   SQIR's f_to_vec and pad_u. *)

Require Import Reals.
Require Import QuantumLib.Matrix.
Require Import QuantumLib.Quantum.
Require Import QuantumLib.Pad.
Require Import QuantumLib.VectorStates.

Require Import Lia Lra.

Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueMatrixExp.
Require Import QBlue.QBlueMatNorm.
Require Import QBlue.QBlueExpH.
Require Import QBlue.QBlueProofUtility.

Local Open Scope C_scope.

(* ---------- exponential of an involution ---------- *)

Section Inv.

Variable n : nat.
Variable M : Square n.
Hypothesis WFM : WF_Matrix M.
Hypothesis MM : M × M = I n.

Definition ev (a b : C) : C := RtoC (/ 2) * (a + b).
Definition od (a b : C) : C := RtoC (/ 2) * (a - b).

Lemma lin2 : forall (a b c d : C) (X Y : Square n),
  (a .* X .+ b .* Y) .+ (c .* X .+ d .* Y) = (a + c) .* X .+ (b + d) .* Y.
Proof. intros. prep_matrix_equality. unfold Mplus, scale. ring. Qed.

Lemma pow_inv : forall k, matrix_power ((- Ci) .* M) k =
  ev ((- Ci) ^ k) (Ci ^ k) .* I n .+ od ((- Ci) ^ k) (Ci ^ k) .* M.
Proof.
  induction k as [| k IH].
  - simpl. unfold ev, od.
    replace (RtoC (/ 2) * (C1 + C1)) with C1 by (apply c_proj_eq; simpl; field).
    replace (RtoC (/ 2) * (C1 - C1)) with C0 by (apply c_proj_eq; simpl; field).
    rewrite Mscale_1_l, Mscale_0_l, Mplus_0_r. reflexivity.
  - simpl. rewrite IH.
    rewrite Mmult_plus_distr_l, !Mscale_mult_dist_r, !Mscale_mult_dist_l.
    rewrite Mmult_1_r by exact WFM. rewrite MM, !Mscale_assoc, Mplus_comm.
    unfold ev, od. f_equal; f_equal; ring.
Qed.

Lemma partial_inv : forall t k,
  matrix_exp_partial (RtoC t .* ((- Ci) .* M)) k =
  ev (pz (- Ci) t k) (pz Ci t k) .* I n .+ od (pz (- Ci) t k) (pz Ci t k) .* M.
Proof.
  intros t k. induction k as [| k IH].
  - simpl. unfold matrix_exp_term. simpl. rewrite inv_fact_0.
    unfold ev, od.
    replace (RtoC (/ 2) * (C1 + C1)) with C1 by (apply c_proj_eq; simpl; field).
    replace (RtoC (/ 2) * (C1 - C1)) with C0 by (apply c_proj_eq; simpl; field).
    rewrite Mscale_1_l, Mscale_0_l, Mplus_0_r. reflexivity.
  - rewrite partial_scale_S, IH, pow_inv.
    rewrite Mscale_plus_distr_r, !Mscale_assoc, lin2.
    cbn [pz]. unfold ev, od. f_equal; f_equal; ring.
Qed.

End Inv.

(* the scalar series pz (-i) t k and pz i t k converge to e^{-it} and e^{it};
   read off from the 2x2 case already done for exp(-itZ) *)
Lemma pz_cv : forall t,
  (Un_cv (fun k => fst (pz (- Ci) t k)) (fst (Cexp (- t))) /\
   Un_cv (fun k => snd (pz (- Ci) t k)) (snd (Cexp (- t)))) /\
  (Un_cv (fun k => fst (pz Ci t k)) (fst (Cexp t)) /\
   Un_cv (fun k => snd (pz Ci t k)) (snd (Cexp t))).
Proof.
  intros t.
  pose proof (mexp_cv 2 (RtoC t .* gz)) as Hc. fold (expm t gz) in Hc.
  rewrite expm_gz in Hc.
  split.
  - destruct (mcv_entry 2 _ _ 0 0 Hc ltac:(lia) ltac:(lia)) as [A B].
    split; eapply Un_cv_ext; try eassumption; intros k; cbv beta; rewrite partial_gz; reflexivity.
  - destruct (mcv_entry 2 _ _ 1 1 Hc ltac:(lia) ltac:(lia)) as [A B].
    split; eapply Un_cv_ext; try eassumption; intros k; cbv beta; rewrite partial_gz; reflexivity.
Qed.

Local Open Scope R_scope.

Lemma mcv_cscale : forall n (c : nat -> C) (L : C) (A : Square n),
  Un_cv (fun k => fst (c k)) (fst L) -> Un_cv (fun k => snd (c k)) (snd L) ->
  mcv (fun k => c k .* A) (L .* A).
Proof.
  intros n c L A H1 H2 eps He.
  set (K := (mnorm n A + 1)%R).
  assert (HK : 0 < K) by (unfold K; pose proof (mnorm_nonneg n A); lra).
  destruct (H1 (eps / K / 2)) as [N1 HN1]. { apply Rdiv_lt_0_compat; [apply Rdiv_lt_0_compat|]; lra. }
  destruct (H2 (eps / K / 2)) as [N2 HN2]. { apply Rdiv_lt_0_compat; [apply Rdiv_lt_0_compat|]; lra. }
  exists (Nat.max N1 N2). intros k Hk.
  replace (Mminus (c k .* A) (L .* A)) with ((c k - L)%C .* A)
    by (prep_matrix_equality; unfold Mminus, Mplus, Mopp, scale; ring).
  rewrite mnorm_cscale.
  specialize (HN1 k ltac:(lia)). specialize (HN2 k ltac:(lia)). unfold R_dist in *.
  pose proof (Cmod_le_fst_snd (c k - L)%C) as Hm.
  replace (fst (c k - L)%C) with (fst (c k) - fst L) in Hm by (simpl; ring).
  replace (snd (c k - L)%C) with (snd (c k) - snd L) in Hm by (simpl; ring).
  pose proof (mnorm_nonneg n A).
  assert (Cmod (c k - L)%C < eps / K) by lra.
  apply Rle_lt_trans with (Cmod (c k - L)%C * K).
  - apply Rmult_le_compat_l; [apply Cmod_ge_0 | unfold K; lra].
  - replace eps with (eps / K * K) by (field; lra). apply Rmult_lt_compat_r; lra.
Qed.

Lemma ev_cv : forall (a b : nat -> C) (A B : C),
  Un_cv (fun k => fst (a k)) (fst A) -> Un_cv (fun k => snd (a k)) (snd A) ->
  Un_cv (fun k => fst (b k)) (fst B) -> Un_cv (fun k => snd (b k)) (snd B) ->
  (Un_cv (fun k => fst (ev (a k) (b k))) (fst (ev A B)) /\
   Un_cv (fun k => snd (ev (a k) (b k))) (snd (ev A B))) /\
  (Un_cv (fun k => fst (od (a k) (b k))) (fst (od A B)) /\
   Un_cv (fun k => snd (od (a k) (b k))) (snd (od A B))).
Proof.
  intros a b A B H1 H2 H3 H4.
  assert (Hc : Un_cv (fun _ => / 2) (/ 2)) by apply Un_cv_const.
  unfold ev, od; simpl.
  repeat split;
    match goal with |- Un_cv ?u ?l =>
      first [ eapply Un_cv_ext; [| replace l with (/ 2 * (fst A + fst B)) by ring;
                                   apply CV_mult; [exact Hc | apply CV_plus; eassumption]];
              intros k; simpl; ring
            | eapply Un_cv_ext; [| replace l with (/ 2 * (snd A + snd B)) by ring;
                                   apply CV_mult; [exact Hc | apply CV_plus; eassumption]];
              intros k; simpl; ring
            | eapply Un_cv_ext; [| replace l with (/ 2 * (fst A - fst B)) by ring;
                                   apply CV_mult; [exact Hc | apply CV_minus; eassumption]];
              intros k; simpl; ring
            | eapply Un_cv_ext; [| replace l with (/ 2 * (snd A - snd B)) by ring;
                                   apply CV_mult; [exact Hc | apply CV_minus; eassumption]];
              intros k; simpl; ring ] end.
Qed.

Theorem expH_involution : forall n t (M : Square n), WF_Matrix M -> M × M = I n ->
  expH n t M = RtoC (cos t) .* I n .+ (- Ci * RtoC (sin t))%C .* M.
Proof.
  intros n t M WFM MM.
  replace (RtoC (cos t)) with (ev (Cexp (- t)) (Cexp t))
    by (unfold ev, Cexp; apply c_proj_eq; simpl; rewrite cos_neg, sin_neg; field).
  replace (- Ci * RtoC (sin t))%C with (od (Cexp (- t)) (Cexp t))
    by (unfold od, Cexp; apply c_proj_eq; simpl; rewrite cos_neg, sin_neg; field).
  rewrite expH_eq, hgen_WF by exact WFM. unfold expm.
  symmetry. apply mexp_unique; [auto with wf_db |].
  destruct (pz_cv t) as [[A1 A2] [B1 B2]].
  destruct (ev_cv _ _ _ _ A1 A2 B1 B2) as [[E1 E2] [O1 O2]].
  eapply mcv_ext. { intros k. symmetry. apply partial_inv; assumption. }
  apply mcv_plus; apply mcv_cscale; assumption.
Qed.

Local Open Scope C_scope.

(* ---------- qubit-indexed tensor products ---------- *)

(* tens n g = g 0 ⊗ g 1 ⊗ ... ⊗ g (n-1) *)
Fixpoint tens (n : nat) (g : nat -> Square 2) : Square (2 ^ n) :=
  match n with
  | 0 => I 1
  | S m => tens m g ⊗ g m
  end.

Lemma WF_tens : forall n g, (forall q, WF_Matrix (g q)) -> WF_Matrix (tens n g).
Proof. induction n; intros g H; simpl; auto with wf_db. Qed.

Lemma tens_ext : forall n g h, (forall q, (q < n)%nat -> g q = h q) -> tens n g = tens n h.
Proof.
  induction n; intros g h H; simpl; [reflexivity |].
  rewrite (IHn g h) by (intros; apply H; lia). rewrite H by lia. reflexivity.
Qed.

Lemma tens_mult : forall n g h, tens n g × tens n h = tens n (fun q => g q × h q).
Proof.
  induction n; intros g h; simpl.
  - apply Mmult_1_l, WF_I.
  - restore_dims. rewrite kron_mixed_product, IHn. reflexivity.
Qed.

Lemma tens_adjoint : forall n g, (tens n g) † = tens n (fun q => (g q) †).
Proof.
  induction n; intros g; simpl.
  - apply id_adjoint_eq.
  - restore_dims. rewrite kron_adjoint, IHn. reflexivity.
Qed.

Lemma tens_I : forall n g, (forall q, (q < n)%nat -> g q = I 2) -> tens n g = I (2 ^ n).
Proof.
  induction n; intros g H; simpl; [reflexivity |].
  rewrite IHn by (intros; apply H; lia). rewrite H by lia.
  rewrite id_kron. replace (2 ^ n * 2)%nat with (2 ^ n + (2 ^ n + 0))%nat by lia. reflexivity.
Qed.

Lemma tens_scale : forall n g q (c : C), (q < n)%nat ->
  tens n (fun r => if r =? q then c .* g r else g r) = c .* tens n g.
Proof.
  induction n; intros g q c Hq; [lia |]. simpl.
  destruct (Nat.eq_dec q n) as [-> | Hne].
  - rewrite Nat.eqb_refl.
    rewrite (tens_ext n _ g) by (intros r Hr; destruct (Nat.eqb_spec r n); [lia | reflexivity]).
    restore_dims. rewrite Mscale_kron_dist_r. reflexivity.
  - rewrite IHn by lia. destruct (Nat.eqb_spec n q); [lia |].
    restore_dims. rewrite Mscale_kron_dist_l. reflexivity.
Qed.

Lemma tens_plus : forall n g h q, (q < n)%nat ->
  (forall r, (r < n)%nat -> r <> q -> g r = h r) ->
  tens n g .+ tens n h = tens n (fun r => if r =? q then g r .+ h r else g r).
Proof.
  induction n; intros g h q Hq Hgh; [lia |]. simpl.
  destruct (Nat.eq_dec q n) as [-> | Hne].
  - rewrite Nat.eqb_refl.
    rewrite (tens_ext n h g) by (intros r Hr; symmetry; apply Hgh; lia).
    rewrite (tens_ext n (fun r => if r =? n then g r .+ h r else g r) g) by (intros r Hr; destruct (Nat.eqb_spec r n); [lia | reflexivity]).
    restore_dims. rewrite <- kron_plus_distr_l. reflexivity.
  - rewrite (Hgh n) by lia. destruct (Nat.eqb_spec n q); [lia |].
    restore_dims. rewrite <- kron_plus_distr_r, (IHn g h q) by (lia || (intros; apply Hgh; lia)). reflexivity.
Qed.

(* a single-qubit gate is a tensor product *)
Lemma pad_tens : forall n k (A : Square 2), (k < n)%nat -> WF_Matrix A ->
  pad_u n k A = tens n (fun q => if q =? k then A else I 2).
Proof.
  induction n; intros k A Hk WFA; [lia |].
  simpl. destruct (Nat.eq_dec k n) as [-> | Hne].
  - rewrite Nat.eqb_refl.
    rewrite tens_I by (intros q Hq; destruct (Nat.eqb_spec q n); [lia | reflexivity]).
    unfold pad_u, pad. destruct (Nat.leb_spec (n + 1) (S n)); [| lia].
    replace (S n - (n + 1))%nat with 0%nat by lia. simpl. rewrite kron_1_r. reflexivity.
  - destruct (Nat.eqb_spec n k); [lia |].
    rewrite <- IHn by (auto; lia).
    unfold pad_u, pad.
    destruct (Nat.leb_spec (k + 1) (S n)); [| lia].
    destruct (Nat.leb_spec (k + 1) n); [| lia].
    replace (S n - (k + 1))%nat with (S (n - (k + 1))) by lia.
    remember (n - (k + 1))%nat as j.
    replace (I (2 ^ S j)) with (I (2 ^ j) ⊗ I 2)
      by (rewrite id_kron; f_equal; simpl; lia).
    restore_dims. rewrite <- kron_assoc by auto with wf_db. reflexivity.
Qed.

(* ---------- Pauli strings ---------- *)

Definition pstr (n : nat) (f : nat -> paulimat) : Square (2 ^ n) :=
  tens n (fun q => pauli2mat (f q)).

Lemma WF_pstr : forall n f, WF_Matrix (pstr n f).
Proof. intros. apply WF_tens. intros. apply WF_pauli2mat. Qed.

Lemma pauli2mat_sq : forall p, pauli2mat p × pauli2mat p = I 2.
Proof. destruct p; simpl; solve_matrix. Qed.

Lemma pstr_sq : forall n f, pstr n f × pstr n f = I (2 ^ n).
Proof.
  intros. unfold pstr. rewrite tens_mult. apply tens_I. intros. apply pauli2mat_sq.
Qed.

Corollary expH_pstr : forall n t f,
  expH (2 ^ n) t (pstr n f) = RtoC (cos t) .* I (2 ^ n) .+ (- Ci * RtoC (sin t))%C .* pstr n f.
Proof. intros. apply expH_involution; [apply WF_pstr | apply pstr_sq]. Qed.

(* Z on the support of a string, I elsewhere *)
Definition zfun (p : paulimat) : Square 2 := if is_i p then I 2 else σz.

Definition zstr (n : nat) (f : nat -> paulimat) : Square (2 ^ n) :=
  tens n (fun q => zfun (f q)).

Lemma WF_zstr : forall n f, WF_Matrix (zstr n f).
Proof. intros. apply WF_tens. intros. unfold zfun. destruct (is_i (f q)); auto with wf_db. Qed.

(* parity of a basis state on the support of f, below qubit n *)
Fixpoint parS (n : nat) (f : nat -> paulimat) (x : nat -> bool) : bool :=
  match n with
  | 0 => false
  | S m => xorb (parS m f x) (negb (is_i (f m)) && x m)
  end.

Definition sgn (b : bool) : C := if b then (- C1)%C else C1.

Lemma zstr_fvec : forall n f x,
  zstr n f × f_to_vec n x = sgn (parS n f x) .* f_to_vec n x.
Proof.
  induction n; intros f x; unfold zstr in *; simpl.
  - rewrite Mmult_1_l by auto with wf_db. unfold sgn. rewrite Mscale_1_l. reflexivity.
  - restore_dims. rewrite kron_mixed_product, IHn.
    assert (Hz : zfun (f n) × ∣ Nat.b2n (x n) ⟩ = sgn (negb (is_i (f n)) && x n) .* ∣ Nat.b2n (x n) ⟩).
    { unfold zfun, sgn. destruct (f n), (x n); simpl; solve_matrix. }
    rewrite Hz, Mscale_kron_dist_l, Mscale_kron_dist_r, Mscale_assoc.
    f_equal. unfold sgn. destruct (parS n f x), (negb (is_i (f n)) && x n); simpl; lca.
Qed.

(* basis change taking each Pauli to Z: V P V^dag = Z *)
Definition Vmat (p : paulimat) : Square 2 :=
  match p with
  | paulix => hadamard
  | pauliy => hadamard × phase_shift (- (PI / 2))
  | _ => I 2
  end.

Lemma WF_Vmat : forall p, WF_Matrix (Vmat p).
Proof. destruct p; simpl; auto with wf_db. Qed.

Lemma Cexp_mpi2 : Cexp (- (PI / 2)) = (- Ci)%C.
Proof. unfold Cexp. rewrite cos_neg, sin_neg, cos_PI2, sin_PI2. lca. Qed.

Ltac hsolve := repeat rewrite ?Mmult_adjoint, ?hadamard_hermitian;
  unfold phase_shift; rewrite ?Cexp_mpi2; solve_matrix; try (C_field_simplify; try lca; nonzero).

Lemma Vmat_conj : forall p, Vmat p × pauli2mat p × (Vmat p) † = zfun p.
Proof.
  destruct p; unfold Vmat, zfun; simpl; hsolve.
Qed.

Lemma Vmat_unitary : forall p, (Vmat p) † × Vmat p = I 2.
Proof.
  destruct p; unfold Vmat; simpl; hsolve.
Qed.

Lemma Vmat_unitary' : forall p, Vmat p × (Vmat p) † = I 2.
Proof.
  destruct p; unfold Vmat; simpl; hsolve.
Qed.

Definition vstr (n : nat) (f : nat -> paulimat) : Square (2 ^ n) :=
  tens n (fun q => Vmat (f q)).

Lemma vstr_conj : forall n f, vstr n f × pstr n f × (vstr n f) † = zstr n f.
Proof.
  intros. unfold vstr, pstr, zstr. rewrite tens_adjoint, !tens_mult.
  apply tens_ext. intros. apply Vmat_conj.
Qed.

Lemma vstr_unitary : forall n f, (vstr n f) † × vstr n f = I (2 ^ n).
Proof.
  intros. unfold vstr. rewrite tens_adjoint, tens_mult. apply tens_I. intros. apply Vmat_unitary.
Qed.

Lemma vstr_unitary' : forall n f, vstr n f × (vstr n f) † = I (2 ^ n).
Proof.
  intros. unfold vstr. rewrite tens_adjoint, tens_mult. apply tens_I. intros. apply Vmat_unitary'.
Qed.
