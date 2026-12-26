(* Correctness of digital synthesis (paper's Algorithm 1, Lemma 4.6).

   synth_digital_ibm_apauli builds V; CX ladder; U1; ladder^-1; V^-1, where
   V moves X/Y qubits to the Z basis.  synth_digital_correct shows the
   circuit is exp(-i t P) up to the global phase Cexp t, for any Pauli
   string P (qubit q of the circuit is factor q of pstr, SQIR order).
   synth_z_1qubit_correct is the one-qubit case of Fig. 8. *)

Require Import QuantumLib.Matrix.
Require Import QuantumLib.Quantum.
Require Import QuantumLib.Pad.
Require Import QuantumLib.Proportional.
From SQIR Require Import SQIR ExtractionGateSet UnitarySem UnitaryOps.

Require Import QBlue.QBlueProofUtility.
Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueSynthDigital.
Require Import QBlue.QBluePauliExp.

Module EG := ExtractionGateSet.

(* Generic SQIR/ExtractionGateSet facts not already available as lemmas in
   the imported libraries -- reusable for the X/Y/multi-qubit cases too. *)

Lemma uc_eval_useq : forall dim u1 u2,
  EG.uc_eval dim (EG.useq u1 u2) = Mmult (EG.uc_eval dim u2) (EG.uc_eval dim u1).
Proof. intros. reflexivity. Qed.

Lemma uc_eval_U1_1qubit : forall a : R,
  EG.uc_eval 1 (EG.U1 a 0) = rotation 0 0 a.
Proof.
  intros a.
  unfold EG.uc_eval, EG.U1.
  cbn [EG.to_base_ucom].
  unfold SQIR.U1.
  unfold UnitarySem.uc_eval, ueval_r.
  unfold pad_u, pad.
  simpl.
  rewrite kron_1_l; auto with wf_db.
  rewrite kron_1_r.
  reflexivity.
Qed.

Lemma uc_eval_SKIP_1qubit : EG.uc_eval 1 EG.SKIP = I 2.
Proof.
  unfold EG.SKIP, EG.ID.
  rewrite uc_eval_U1_1qubit.
  exact I_rotation.
Qed.

(* EG.uc_eval dim (invert u) = (EG.uc_eval dim u)† for well-formed u --
   combines EG.invert_same (EG-level invert matches base-level invert) with
   UnitaryOps.invert_correct (base-level invert is the adjoint), neither of
   which is stated at the EG level directly. *)
Lemma uc_eval_invert : forall dim u, well_formed u ->
  EG.uc_eval dim (EG.invert u) = (EG.uc_eval dim u) †.
Proof.
  intros dim u Hwf.
  rewrite (EG.invert_same dim u Hwf).
  unfold EG.uc_eval.
  symmetry. apply invert_correct.
Qed.

(* Single-qubit, Z-only case. *)

Definition f_z : nat -> paulimat := fun _ => pauliz.

(* For a lone Z (no basis conversion needed, no other qubits to ladder CX
   from), the "half" circuit collapses to three SKIPs. *)
Lemma half_z_shape :
  EG.useq (cvt_all 1 f_z) (abit_cx_all 0 0 f_z)
  = EG.useq (EG.useq EG.SKIP EG.SKIP) EG.SKIP.
Proof. reflexivity. Qed.

Lemma half_z_is_id : EG.uc_eval 1 (EG.useq (cvt_all 1 f_z) (abit_cx_all 0 0 f_z)) = I 2.
Proof.
  rewrite half_z_shape.
  rewrite uc_eval_useq, uc_eval_useq, uc_eval_SKIP_1qubit.
  repeat rewrite Mmult_1_l; auto with wf_db.
Qed.

Lemma wf_half_z : well_formed (EG.useq (cvt_all 1 f_z) (abit_cx_all 0 0 f_z)).
Proof.
  rewrite half_z_shape.
  repeat constructor.
Qed.

(* Lemma 4.3, single-qubit Z case: the circuit synth_digital_ibm_apauli
   produces is the same unitary as expH t Z, up to a global phase.
   (Global phase, not literal equality, because SQIR's U1(a) = diag(1, e^ia)
   differs from the paper's Figure 8 RZ(2t) = diag(e^-it, e^it) by exactly
   that -- a standard, physically unobservable discrepancy.) *)
Theorem synth_z_1qubit_correct : forall t : R,
  expH 2 t (lowprogten2mat C1 1 f_z) ∝ EG.uc_eval 1 (synth_digital_ibm_apauli t 1 f_z).
Proof.
  intros t.
  assert (Hgen: lowprogten2mat C1 1 f_z = σz).
  { simpl. rewrite Mscale_1_l. apply kron_1_r. }
  rewrite Hgen, expH_Z.
  cbn [synth_digital_ibm_apauli find_last_abit is_i f_z].
  rewrite uc_eval_useq, uc_eval_useq.
  rewrite (uc_eval_invert 1 _ wf_half_z).
  rewrite half_z_is_id, uc_eval_U1_1qubit.
  rewrite id_adjoint_eq.
  rewrite Mmult_1_l, Mmult_1_r; auto with wf_db.
  exists (-t)%R.
  assert (H0: (0/2)%R = 0%R) by lra.
  unfold rotation, scale.
  rewrite H0, cos_0, sin_0, Cexp_0.
  apply functional_extensionality; intro x.
  apply functional_extensionality; intro y.
  destruct x as [|[|x]], y as [|[|y]]; try lca.
  rewrite Cmult_1_r, <- Cexp_add. f_equal. unfold QBlueUtility.R2. ring.
Qed.

(* ---------- general case: any Pauli string on n qubits ---------- *)

Lemma uc_SKIP : forall n, (0 < n)%nat -> EG.uc_eval n EG.SKIP = I (2 ^ n).
Proof.
  intros n Hn. unfold EG.uc_eval, EG.SKIP, EG.ID, EG.U1. simpl.
  autorewrite with eval_db. rewrite phase_shift_rotation.
  replace R0 with 0%R by reflexivity. rewrite phase_0.
  apply pad_id. lia.
Qed.

Lemma uc_U1 : forall n a q, EG.uc_eval n (EG.U1 a q) = pad_u n q (phase_shift a).
Proof.
  intros. unfold EG.uc_eval, EG.U1. simpl. autorewrite with eval_db.
  rewrite phase_shift_rotation. reflexivity.
Qed.

Lemma uc_CX : forall n a b, EG.uc_eval n (EG.CX a b) = UnitarySem.uc_eval (@SQIR.CNOT n a b).
Proof. reflexivity. Qed.

Lemma uc_cvt2base : forall n q p, (q < n)%nat ->
  EG.uc_eval n (cvt2base q p) = pad_u n q (Vmat p).
Proof.
  intros n q p Hq. destruct p; unfold cvt2base, Vmat.
  - apply denote_H.
  - rewrite uc_eval_useq, uc_U1. unfold EG.uc_eval at 1. simpl. rewrite denote_H.
    rewrite <- pad_u_mmult by auto with wf_db.
    unfold QBlueUtility.R2. replace (R1 + R1)%R with 2%R by lra. reflexivity.
  - rewrite uc_SKIP by lia. symmetry. apply pad_id. exact Hq.
  - rewrite uc_SKIP by lia. symmetry. apply pad_id. exact Hq.
Qed.

Lemma uc_cvt_all : forall n f k, (k <= n)%nat -> (0 < n)%nat ->
  EG.uc_eval n (cvt_all k f) = tens n (fun q => if q <? k then Vmat (f q) else I 2).
Proof.
  intros n f k. induction k; intros Hk Hn; simpl.
  - rewrite uc_SKIP by exact Hn. symmetry. apply tens_I. reflexivity.
  - rewrite uc_eval_useq, IHk by lia. rewrite uc_cvt2base by lia.
    rewrite pad_tens by (auto using WF_Vmat; lia). rewrite tens_mult.
    apply tens_ext. intros q Hq.
    destruct (Nat.ltb_spec q k); destruct (Nat.ltb_spec q (S k)); destruct (Nat.eqb_spec q k);
      subst; try lia.
    + rewrite Mmult_1_r by apply WF_Vmat. reflexivity.
    + rewrite Mmult_1_l by apply WF_Vmat. reflexivity.
    + apply Mmult_1_l, WF_I.
Qed.

Lemma fla_some : forall n f m, find_last_abit n f = Some m ->
  (m < n)%nat /\ is_i (f m) = false /\ (forall q, (m < q < n)%nat -> is_i (f q) = true).
Proof.
  induction n; intros f m H; simpl in H; [discriminate |].
  destruct (is_i (f n)) eqn:E.
  - destruct (IHn f m H) as [A [B C]]. repeat split; auto. intros q Hq.
    destruct (Nat.eq_dec q n); [subst; auto | apply C; lia].
  - inversion H; subst. repeat split; auto. intros; lia.
Qed.

Lemma fla_none : forall n f, find_last_abit n f = None -> forall q, (q < n)%nat -> is_i (f q) = true.
Proof.
  induction n; intros f H q Hq; simpl in H; [lia |].
  destruct (is_i (f n)) eqn:E; [| discriminate].
  destruct (Nat.eq_dec q n); [subst; auto | apply IHn; auto; lia].
Qed.

Lemma Vmat_i : forall p, is_i p = true -> Vmat p = I 2.
Proof. destruct p; simpl; easy. Qed.

Lemma parS_top : forall n m f x, (m < n)%nat -> (forall q, (m < q < n)%nat -> is_i (f q) = true) ->
  parS n f x = parS (S m) f x.
Proof.
  induction n; intros m f x Hm H; [lia |].
  destruct (Nat.eq_dec m n) as [-> | Hne]; [reflexivity |].
  simpl. rewrite (H n) by lia. simpl. rewrite xorb_false_r.
  apply IHn; [lia | intros; apply H; lia].
Qed.

(* the CX ladder abit_cx_all c t puts the parity of the support below c into t *)
Lemma ladder : forall n f c t x, (c <= t)%nat -> (t < n)%nat -> exists y,
  EG.uc_eval n (abit_cx_all c t f) × f_to_vec n x = f_to_vec n y /\
  y t = xorb (x t) (parS c f x) /\
  (forall j, (c <= j)%nat -> j <> t -> y j = x j).
Proof.
  intros n f. induction c; intros t x Hct Htn; simpl.
  - exists x. rewrite uc_SKIP by lia. rewrite Mmult_1_l by auto with wf_db.
    repeat split; auto. destruct (x t); reflexivity.
  - destruct (is_i (f c)) eqn:Ei.
    + destruct (IHc t x) as [y [H1 [H2 H3]]]; try lia. exists y. repeat split; auto.
      * rewrite H2. try rewrite Ei; simpl. rewrite xorb_false_r. reflexivity.
      * intros. apply H3; lia.
    + destruct (IHc c x) as [y [H1 [H2 H3]]]; try lia.
      exists (update y t (xorb (y t) (y c))).
      rewrite uc_eval_useq, Mmult_assoc, H1, uc_CX, f_to_vec_CNOT by lia.
      repeat split.
      * rewrite update_index_eq, (H3 t), H2 by lia. simpl.
        destruct (x t), (x c), (parS c f x); reflexivity.
      * intros j Hj Hjt. rewrite update_index_neq by auto. apply H3; lia.
Qed.

Lemma ladder_wt : forall n f c t, (c <= t)%nat -> (t < n)%nat ->
  uc_well_typed (EG.to_base_ucom n (abit_cx_all c t f)).
Proof.
  intros n f. induction c; intros t Hct Htn; simpl.
  - constructor. lia.
  - destruct (is_i (f c)).
    + apply IHc; lia.
    + constructor; [apply IHc; lia | apply uc_well_typed_CNOT; lia].
Qed.

Lemma wf_cvt_all : forall k f, well_formed (cvt_all k f).
Proof.
  induction k; intros f; simpl; repeat constructor; auto.
  destruct (f k); simpl; repeat constructor.
Qed.

Lemma wf_ladder : forall c t f, well_formed (abit_cx_all c t f).
Proof.
  induction c; intros t f; simpl; [repeat constructor |].
  destruct (is_i (f c)); [auto | repeat constructor; auto].
Qed.

Lemma phase_scalar : forall (t : R) (b : bool),
  Cexp (b2R b * (QBlueUtility.R2 * t)) = Cexp t * (RtoC (cos t) + (- Ci * RtoC (sin t)) * sgn b).
Proof.
  intros t b. unfold QBlueUtility.R2. replace (R1 + R1)%R with 2%R by lra.
  unfold sgn, Cexp. destruct b; simpl; apply c_proj_eq; simpl.
  - replace (1 * (2 * t))%R with (2 * t)%R by ring. rewrite cos_2a. ring.
  - replace (1 * (2 * t))%R with (2 * t)%R by ring. rewrite sin_2a. ring.
  - rewrite Rmult_0_l, cos_0. pose proof (sin2_cos2 t). unfold Rsqr in H. lra.
  - rewrite Rmult_0_l, sin_0. ring.
Qed.

(* Lemma 4.6 (Digital Synthesis Correctness).  For any n-qubit Pauli string f
   and angle t, the circuit built by Algorithm 1 is exp(-i t P) up to the
   global phase e^{it} (SQIR's U1 is diag(1, e^{ia}), not Rz). *)
Theorem synth_digital_correct : forall n t f, (0 < n)%nat ->
  EG.uc_eval n (synth_digital_ibm_apauli t n f) = Cexp t .* expH (2 ^ n) t (pstr n f).
Proof.
  intros n t f Hn. rewrite expH_pstr.
  unfold synth_digital_ibm_apauli.
  destruct (find_last_abit n f) as [m |] eqn:Ef.
  - destruct (fla_some n f m Ef) as [Hm [Hfm Htop]].
    set (half := EG.useq (cvt_all (S m) f) (abit_cx_all m m f)).
    assert (Hwf : well_formed half) by (constructor; [apply wf_cvt_all | apply wf_ladder]).
    rewrite uc_eval_useq, uc_eval_useq, (uc_eval_invert n half Hwf).
    set (V := EG.uc_eval n (cvt_all (S m) f)).
    set (L := EG.uc_eval n (abit_cx_all m m f)).
    assert (HV : V = vstr n f).
    { unfold V. rewrite uc_cvt_all by lia. apply tens_ext. intros q Hq.
      destruct (Nat.ltb_spec q (S m)); [reflexivity |]. symmetry. apply Vmat_i, Htop. lia. }
    assert (HL : WF_Unitary L) by (apply uc_eval_unitary, ladder_wt; lia).
    assert (Hhalf : EG.uc_eval n half = L × V) by reflexivity.
    rewrite Hhalf, Mmult_adjoint.
    (* the diagonal middle: L^dag U1 L multiplies |x> by e^{2it parity} *)
    assert (HD : L † × EG.uc_eval n (EG.U1 (QBlueUtility.R2 * t) m) × L =
                 Cexp t .* (RtoC (cos t) .* I (2 ^ n) .+ (- Ci * RtoC (sin t)) .* zstr n f)).
    { destruct HL as [WFL UL]. rewrite uc_U1.
      apply equal_on_basis_states_implies_equal;
        [auto with wf_db | apply WF_scale, WF_plus; [apply WF_scale, WF_I | apply WF_scale, WF_zstr] |].
      intros x. destruct (ladder n f m m x) as [y [H1 [H2 _]]]; try lia.
      rewrite !Mmult_assoc. fold L in H1. rewrite H1.
      rewrite f_to_vec_phase_shift by lia.
      rewrite Mscale_mult_dist_r.
      assert (Hback : L † × f_to_vec n y = f_to_vec n x)
        by (rewrite <- H1, <- Mmult_assoc, UL; apply Mmult_1_l; auto with wf_db).
      rewrite Hback.
      rewrite Mscale_mult_dist_l, Mmult_plus_distr_r, !Mscale_mult_dist_l, Mmult_1_l by auto with wf_db.
      rewrite zstr_fvec, Mscale_assoc, <- Mscale_plus_distr_l, Mscale_assoc.
      f_equal.
      assert (Hp : y m = parS n f x).
      { rewrite H2, (parS_top n m f x Hm Htop). simpl. rewrite Hfm. simpl.
        destruct (x m), (parS m f x); reflexivity. }
      rewrite Hp. rewrite <- phase_scalar. reflexivity. }
    match goal with |- ?A × (?U × ?B) = _ =>
      replace (A × (U × B)) with (V † × (L † × U × L) × V) by (unfold V, L; rewrite !Mmult_assoc; reflexivity) end.
    rewrite HD, HV.
    rewrite <- vstr_conj.
    rewrite Mscale_mult_dist_r, Mscale_mult_dist_l. f_equal.
    rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, !Mscale_mult_dist_r, !Mscale_mult_dist_l.
    assert (WV : WF_Matrix (vstr n f)) by (apply WF_tens; intros; apply WF_Vmat).
    assert (E1 : (vstr n f) † × I (2 ^ n) × vstr n f = I (2 ^ n))
      by (rewrite Mmult_1_r by (apply WF_adjoint; exact WV); apply vstr_unitary).
    assert (E2 : (vstr n f) † × (vstr n f × pstr n f × (vstr n f) †) × vstr n f = pstr n f).
    { rewrite <- !Mmult_assoc, vstr_unitary, Mmult_1_l by apply WF_pstr.
      rewrite Mmult_assoc, vstr_unitary. apply Mmult_1_r, WF_pstr. }
    rewrite E1, E2. reflexivity.
  - pose proof (fla_none n f Ef) as Hi.
    rewrite uc_SKIP by exact Hn.
    assert (HP : pstr n f = I (2 ^ n)).
    { unfold pstr. apply tens_I. intros q Hq. specialize (Hi q Hq). destruct (f q); easy. }
    rewrite HP, <- Mscale_plus_distr_l, Mscale_assoc.
    replace (Cexp t * (RtoC (cos t) + - Ci * RtoC (sin t)))%C with C1.
    + symmetry. apply Mscale_1_l.
    + pose proof (sin2_cos2 t) as Hsc. unfold Rsqr in Hsc. unfold Cexp. apply c_proj_eq; simpl; lra.
Qed.
