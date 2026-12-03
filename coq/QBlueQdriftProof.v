Require Import Reals.
Require Import Psatz.
Require Import QuantumLib.Complex.
Require Import QuantumLib.Matrix.
Require Import QBlue.QBlueQdrift.
Require Import QBlue.QBlueType.
Require Import QBlue.QBlueCompile.
Require Import QBlue.QBlueParTransJwt.
Require Import QuantumLib.Matrix.
Require Import QBlue.QBlueProofUtility.
Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueQdrift.
Require Import QBlue.QBlueTrotterProof.
Require Import QuantumLib.VecSet.
Require QBlue.QBlueExpH.
Require QBlue.QBlueHamiltonian.
Require QBlue.QBlueQdrift_01.
Require QBlue.QBlueQdriftProof_2.
Local Open Scope R_scope.


Require Import List.
Import ListNotations.
Local Open Scope list_scope.

From SQIR Require Import SQIR. 

Local Open Scope matrix_scope.
(* The "no randomness" version: evolve rho by the full combined Hamiltonian,
   for the per-round time step s (= t/N -- the ordinary, un-boosted step). *)
Definition qdrift_round_ideal (d : nat) (s : R) (hlist : norm_prog) (rho : Square (2^d)) : Square (2^d) :=
  let U := expH (2^d) s (norm_prog2mat hlist d) in
  Mmult U (Mmult rho (U †)).

(* The actual QDrift round, averaged over its own randomness: pick term i with
   probability |amp_i|/lam, evolve rho by conjugating with exp(-i tau sign(amp_i) H_i). *)
Fixpoint qdrift_round (d : nat) (tau lam : R) (hlist : norm_prog) (rho : Square (2^d)) : Square (2^d) :=
  match hlist with
  | [] => Zero
  | (amp, f) :: rem =>
    let sgn := if Rltb amp R0 then (- R1)%R else R1 in
    let U := expH (2^d) tau (normten2mat sgn d f) in
    Mplus (scale (Rabs amp / lam)%R (Mmult U (Mmult rho (U †))))
          (qdrift_round d tau lam rem rho)
  end.

(* One QDrift round vs. the ideal evolution it stands in for. Campbell,
   "A random compiler for fast Hamiltonian simulation" (arXiv:1811.08017),
   App. B, Eq. (B10)-(B12): with tau = lam*t/N and lam = sum |h_j|, the
   diamond distance d = (1/2)||.|| of one round is at most
   2 tau^2 e^(2 tau) (his (2 lam^2 t^2 / N^2) e^(2 lam t / N)); we state the
   un-halved norm, hence the 4. Needs lam to really be the total weight, so
   the probabilities |amp|/lam sum to 1 -- without that the statement is false. *)
(* The bound is proved in QBlueQdriftProof_2.v for the series-defined
   exponential; the lemmas below connect its definitions to the ones here. *)
Lemma pauli2mat_same : forall p, pauli2mat p = QBlueHamiltonian.pauli2mat p.
Proof. destruct p; reflexivity. Qed.

Lemma normten_same : forall amp d f, normten2mat amp d f = QBlueHamiltonian.normten2mat amp d f.
Proof.
  intros amp d f. unfold normten2mat, QBlueHamiltonian.normten2mat.
  induction d as [| d IH]; simpl; [reflexivity |]. rewrite IH, pauli2mat_same. reflexivity.
Qed.

Lemma norm_prog_same : forall np d, norm_prog2mat np d = QBlueHamiltonian.norm_prog2mat np d.
Proof.
  induction np as [| [amp f] nx IH]; intros d; simpl; [reflexivity |].
  rewrite normten_same, IH. reflexivity.
Qed.

Lemma sum_w_same : forall hl n, sum_w hl n = QBlueQdrift_01.qdrift_sum_w hl n.
Proof.
  induction hl as [| [amp f] rem IH]; intros n; destruct n; simpl; try reflexivity; rewrite IH; reflexivity.

Qed.

Lemma expH_exact : forall d tau (H : Square (2^d)), WF_Matrix H ->
  QBlueQdriftProof_2.exact_hamiltonian_evolution tau H (expH (2^d) tau H).
Proof.
  intros d tau H WH.
  unfold QBlueQdriftProof_2.exact_hamiltonian_evolution, QBlueQdriftProof_2.matrix_exp_exact.
  rewrite expH_eq, hgen_WF by exact WH. unfold QBlueExpH.expm.
  replace (RtoC tau .* (- Ci .* H)) with (QBlueQdriftProof_2.hamiltonian_generator tau H).
  - exact (QBlueExpH.mexp_cv _ _).
  - unfold QBlueQdriftProof_2.hamiltonian_generator. prep_matrix_equality. unfold scale. lca.
Qed.

Lemma round_exact : forall d tau lam rho hlist, (forall a b, Rltb a b = true <-> a < b) ->
  QBlueQdriftProof_2.exact_qdrift_round d tau lam rho hlist (qdrift_round d tau lam hlist rho).
Proof.
  intros d tau lam rho hlist HR. induction hlist as [| [amp f] rem IH]; simpl.
  - constructor.
  - assert (Hs : (if Rltb amp R0 then (- R1)%R else R1) = QBlueQdriftProof_2.qdrift_sign amp).
    { unfold QBlueQdriftProof_2.qdrift_sign. destruct (Rlt_dec amp 0) as [Hl | Hl].
      - assert (E : Rltb amp R0 = true) by (apply HR; exact Hl). rewrite E. lra.
      - destruct (Rltb amp R0) eqn:E; [| lra]. apply HR in E. contradiction. }
    rewrite Hs, normten_same.
    apply QBlueQdriftProof_2.ExactQDriftCons; [| exact IH].
    apply expH_exact. auto with wf_db.
Qed.

Lemma ideal_exact : forall d s hlist rho,
  QBlueQdriftProof_2.exact_qdrift_round_ideal d s hlist rho (qdrift_round_ideal d s hlist rho).
Proof.
  intros d s hlist rho. unfold qdrift_round_ideal. rewrite norm_prog_same.
  apply QBlueQdriftProof_2.ExactQDriftIdeal. apply expH_exact. auto with wf_db.
Qed.

Theorem qdrift_round_bound : forall (d : nat) (tau lam : R) (hlist : norm_prog) (rho : Square (2^d)),
  (forall a b, Rltb a b = true <-> a < b) -> 0 <= tau ->
  lam > 0 ->
  lam = sum_w hlist (length hlist) ->
  WF_Matrix rho ->
  norm (2^d) rho <= 1 ->
  norm (2^d) (Mminus (qdrift_round d tau lam hlist rho)
                      (qdrift_round_ideal d (tau/lam) hlist rho))
  <= 4 * tau * tau * exp (2 * tau).
Proof.
  intros d tau lam hlist rho HR Htau Hlam Hsum Hwf Hrho. unfold norm.
  apply (QBlueQdriftProof_2.qdrift_round_bound d tau lam hlist rho); auto.
  - apply round_exact; exact HR.
  - apply ideal_exact.
Qed.



(* U x U† = I implies U† x U = I too, for a square matrix -- a one-sided
   inverse is automatically two-sided. QuantumLib's Minv_flip does the real
   work; this just packages it for expH specifically. *)
Lemma expH_adjoint_unitary : forall (n : nat) (t : R) (M : Square n), M † = M ->
  Mmult ((expH n t M) †) (expH n t M) = I n.
Proof.
  intros n t M HM.
  apply Minv_flip.
  - auto with wf_db.
  - auto with wf_db.
  - apply expH_unitary; exact HM.
Qed.

Lemma Mscale_minus_distr : forall n (p : R) (X Y : Square n), Mminus (scale p X) (scale p Y) = scale p (Mminus X Y).
Proof. intros. lma. Qed.

Lemma qdrift_term_contract : forall (d : nat) (tau p : R) (M rho1 rho2 : Square (2^d)), M † = M ->
  norm (2^d) (Mminus (scale p (Mmult (expH (2^d) tau M) (Mmult rho1 ((expH (2^d) tau M) †))))
                      (scale p (Mmult (expH (2^d) tau M) (Mmult rho2 ((expH (2^d) tau M) †)))))
  <= Rabs p * norm (2^d) (Mminus rho1 rho2).
Proof.
  intros d tau p M rho1 rho2 HM.
  rewrite Mscale_minus_distr.
  rewrite matnorm_scale.
  apply Rmult_le_compat_l.
  - apply Rabs_pos.
  - apply sandwich_diff_bound.
    + auto with wf_db.
    + auto with wf_db.
    + apply expH_unitary; exact HM.
    + rewrite adjoint_involutive. apply expH_adjoint_unitary; exact HM.
Qed.

Lemma qdrift_round_contract : forall (d : nat) (tau lam : R) (hlist : norm_prog) (rho1 rho2 : Square (2^d)),
  lam > 0 ->
  norm (2^d) (Mminus (qdrift_round d tau lam hlist rho1) (qdrift_round d tau lam hlist rho2))
  <= (sum_w hlist (length hlist) / lam) * norm (2^d) (Mminus rho1 rho2).
Proof.
  intros d tau lam hlist.
  induction hlist as [| [amp f] rem IH]; intros rho1 rho2 Hlam.
  - simpl.
    unfold Mminus. rewrite Mplus_opp_0.
    rewrite zero_norm_eqzero.
    right. unfold Rdiv. ring.
  - simpl.
    assert (Hsplit: forall (U : Square (2^d)),
      Mminus (Mplus (scale (Rabs amp / lam)%R (Mmult U (Mmult rho1 (U †)))) (qdrift_round d tau lam rem rho1))
             (Mplus (scale (Rabs amp / lam)%R (Mmult U (Mmult rho2 (U †)))) (qdrift_round d tau lam rem rho2))
    = Mplus (Mminus (scale (Rabs amp / lam)%R (Mmult U (Mmult rho1 (U †)))) (scale (Rabs amp / lam)%R (Mmult U (Mmult rho2 (U †)))))
            (Mminus (qdrift_round d tau lam rem rho1) (qdrift_round d tau lam rem rho2))).
    { intros U. unfold Mminus, Mopp. lma. }
    rewrite Hsplit.
    assert (Hb1: norm (2^d) (Mminus (scale (Rabs amp / lam)%R (Mmult (expH (2^d) tau (normten2mat (if Rltb amp R0 then (-R1)%R else R1) d f)) (Mmult rho1 ((expH (2^d) tau (normten2mat (if Rltb amp R0 then (-R1)%R else R1) d f)) †))))
                                    (scale (Rabs amp / lam)%R (Mmult (expH (2^d) tau (normten2mat (if Rltb amp R0 then (-R1)%R else R1) d f)) (Mmult rho2 ((expH (2^d) tau (normten2mat (if Rltb amp R0 then (-R1)%R else R1) d f)) †)))))
      <= Rabs (Rabs amp / lam) * norm (2^d) (Mminus rho1 rho2)).
    { apply qdrift_term_contract. apply hermitian_normten. }
    assert (Hb2: norm (2^d) (Mminus (qdrift_round d tau lam rem rho1) (qdrift_round d tau lam rem rho2))
      <= (sum_w rem (length rem) / lam) * norm (2^d) (Mminus rho1 rho2)).
    { apply IH. exact Hlam. }
    eapply Rle_trans.
    + apply matnorm_sum_triangle_ineq.
    + eapply Rle_trans.
      * apply Rplus_le_compat; [exact Hb1 | exact Hb2].
      * rewrite Rabs_right by (unfold Rdiv; apply Rle_ge; apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; exact Hlam]).
        right. unfold Rdiv. field. lra.
Qed.

Lemma expH_conj_norm_le : forall (n : nat) (t : R) (M rho : Square n), M † = M ->
  norm n (Mmult (expH n t M) (Mmult rho ((expH n t M) †))) <= norm n rho.
Proof.
  intros n t M rho HM.
  destruct n as [| n'].
  { rewrite !norm_dim0. lra. }
  assert (HU: norm (S n') (expH (S n') t M) = 1).
  { apply unitarymat_norm_eqone; [auto with wf_db | lia | apply expH_unitary; exact HM]. }
  assert (HUd: norm (S n') ((expH (S n') t M) †) = 1).
  { apply unitarymat_norm_eqone; [auto with wf_db | lia |].
    rewrite adjoint_involutive. apply expH_adjoint_unitary; exact HM. }
  eapply Rle_trans.
  - apply matnorm_mult_triangle_ineq.
  - rewrite HU, Rmult_1_l.
    eapply Rle_trans.
    + apply matnorm_mult_triangle_ineq.
    + rewrite HUd, Rmult_1_r. apply Rle_refl.
Qed.

Lemma qdrift_round_ideal_norm_le : forall (d : nat) (s : R) (hlist : norm_prog) (rho : Square (2^d)),
  norm (2^d) (qdrift_round_ideal d s hlist rho) <= norm (2^d) rho.
Proof.
  intros d s hlist rho.
  unfold qdrift_round_ideal.
  apply expH_conj_norm_le. apply hermitian_norm_prog2mat.
Qed.



Lemma qdrift_round_norm_le : forall (d : nat) (tau lam : R) (hlist : norm_prog) (rho : Square (2^d)),
  lam > 0 ->
  norm (2^d) (qdrift_round d tau lam hlist rho) <= (sum_w hlist (length hlist) / lam) * norm (2^d) rho.
Proof.
  intros d tau lam hlist rho.
  induction hlist as [| [amp f] rem IH]; intros Hlam.
  - simpl.
    rewrite zero_norm_eqzero.
    assert (H0: (R0 / lam * norm (2^d) rho)%R = 0%R) by (unfold Rdiv; ring).
    rewrite H0. apply Rle_refl.

  - simpl.
     assert (Hb1: norm (2^d) (scale (Rabs amp / lam)%R (Mmult (expH (2^d) tau (normten2mat (if Rltb amp R0 then (-R1)%R else R1) d f)) (Mmult rho ((expH (2^d) tau (normten2mat (if Rltb amp R0 then (-R1)%R else R1) d f)) †))))
                <= Rabs (Rabs amp / lam) * norm (2^d) rho).
    { rewrite matnorm_scale.
      apply Rmult_le_compat_l.
      - apply Rabs_pos.
      - apply expH_conj_norm_le. apply hermitian_normten. }
        assert (Hb2: norm (2^d) (qdrift_round d tau lam rem rho)
                <= (sum_w rem (length rem) / lam) * norm (2^d) rho).
    { apply IH. exact Hlam. }
        eapply Rle_trans.
    + apply matnorm_sum_triangle_ineq.
    + eapply Rle_trans.
      * apply Rplus_le_compat; [exact Hb1 | exact Hb2].
      * rewrite Rabs_right by (unfold Rdiv; apply Rle_ge; apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; exact Hlam]).
        right. unfold Rdiv. field. lra.
Qed.

Fixpoint qdrift_iter (d : nat) (tau lam : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)) : Square (2^d) :=
  match N with
  | 0 => rho
  | S N' => qdrift_round d tau lam hlist (qdrift_iter d tau lam hlist N' rho)
  end.

Fixpoint qdrift_ideal_iter (d : nat) (s : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)) : Square (2^d) :=
  match N with
  | 0 => rho
  | S N' => qdrift_round_ideal d s hlist (qdrift_ideal_iter d s hlist N' rho)
  end.

Lemma qdrift_ideal_iter_norm_le : forall (d : nat) (s : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)),
  norm (2^d) (qdrift_ideal_iter d s hlist N rho) <= norm (2^d) rho.
Proof.
  intros d s hlist N rho.
  induction N as [| N' IH].
  - simpl. apply Rle_refl.
  - simpl.
    eapply Rle_trans.
    + apply qdrift_round_ideal_norm_le.
    + exact IH.
Qed.

Lemma qdrift_ideal_iter_wf : forall (d : nat) (s : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)),
  WF_Matrix rho -> WF_Matrix (qdrift_ideal_iter d s hlist N rho).
Proof.
  intros d s hlist N rho Hwf.
  induction N as [| N' IH].
  - simpl. exact Hwf.
  - simpl. unfold qdrift_round_ideal. auto with wf_db.
Qed.

Lemma qdrift_iter_bound : forall (d : nat) (tau lam : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)),
  (forall a b, Rltb a b = true <-> a < b) -> 0 <= tau -> lam > 0 ->
  lam = sum_w hlist (length hlist) ->
  WF_Matrix rho ->
  norm (2^d) rho <= 1 ->
  norm (2^d) (Mminus (qdrift_iter d tau lam hlist N rho)
                      (qdrift_ideal_iter d (tau / lam) hlist N rho))
  <= INR N * (4 * tau * tau * exp (2 * tau)).
Proof.
  intros d tau lam hlist N rho HR Htau Hlam Hsum Hwf Hn1.
  induction N as [| N' IH].
  - simpl.
    unfold Mminus. rewrite Mplus_opp_0.
    rewrite zero_norm_eqzero.
    rewrite Rmult_0_l. apply Rle_refl.
  - cbn [qdrift_iter qdrift_ideal_iter].
    rewrite S_INR.
    rewrite (Mminus_split (2^d) _
      (qdrift_round d tau lam hlist (qdrift_ideal_iter d (tau / lam) hlist N' rho)) _).
    eapply Rle_trans.
    + apply matnorm_sum_triangle_ineq.
    + assert (Hc: norm (2^d) (Mminus (qdrift_round d tau lam hlist (qdrift_iter d tau lam hlist N' rho))
                                      (qdrift_round d tau lam hlist (qdrift_ideal_iter d (tau / lam) hlist N' rho)))
                  <= norm (2^d) (Mminus (qdrift_iter d tau lam hlist N' rho)
                                         (qdrift_ideal_iter d (tau / lam) hlist N' rho))).
      { eapply Rle_trans.
        - apply qdrift_round_contract. exact Hlam.
        - rewrite <- Hsum. unfold Rdiv. rewrite Rinv_r by lra.
          rewrite Rmult_1_l. apply Rle_refl. }
      assert (Hb: norm (2^d) (Mminus (qdrift_round d tau lam hlist (qdrift_ideal_iter d (tau / lam) hlist N' rho))
                                      (qdrift_round_ideal d (tau / lam) hlist (qdrift_ideal_iter d (tau / lam) hlist N' rho)))
                  <= 4 * tau * tau * exp (2 * tau)).
      { apply qdrift_round_bound; [exact HR | exact Htau | | | |].
        - exact Hlam.
        - exact Hsum.
        - apply qdrift_ideal_iter_wf. exact Hwf.
        - eapply Rle_trans.
          + apply qdrift_ideal_iter_norm_le.
          + exact Hn1. }
      eapply Rle_trans.
      * apply Rplus_le_compat; [exact Hc | exact Hb].
      * nra.
Qed.

Lemma qdrift_round_ideal_add : forall (d : nat) (s1 s2 : R) (hlist : norm_prog) (rho : Square (2^d)),
  WF_Matrix rho ->
  qdrift_round_ideal d s1 hlist (qdrift_round_ideal d s2 hlist rho)
  = qdrift_round_ideal d (s1 + s2) hlist rho.
Proof.
  intros d s1 s2 hlist rho Hwf.
  unfold qdrift_round_ideal.
  rewrite <- expH_add.
  rewrite Mmult_adjoint.
  repeat rewrite Mmult_assoc.
  reflexivity.
Qed.

Lemma qdrift_ideal_iter_full : forall (d : nat) (s : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)),
  WF_Matrix rho ->
  qdrift_ideal_iter d s hlist (S N) rho = qdrift_round_ideal d (INR (S N) * s) hlist rho.
Proof.
  intros d s hlist N rho Hwf.
  induction N as [| N' IH].
  - cbn [qdrift_ideal_iter].
    replace (INR 1 * s) with s by (simpl; ring).
    reflexivity.
  - assert (Hstep: qdrift_ideal_iter d s hlist (S (S N')) rho
                  = qdrift_round_ideal d s hlist (qdrift_ideal_iter d s hlist (S N') rho))
      by reflexivity.
    rewrite Hstep, IH.
    rewrite qdrift_round_ideal_add by exact Hwf.
    f_equal.
    rewrite (S_INR (S N')).
    ring.
Qed.

Theorem qdrift_error_bound : forall (d : nat) (tau lam t : R) (hlist : norm_prog) (N : nat) (rho : Square (2^d)),
  (forall a b, Rltb a b = true <-> a < b) -> 0 <= tau -> lam > 0 ->
  lam = sum_w hlist (length hlist) ->
  INR (S N) * (tau / lam) = t ->
  WF_Matrix rho ->
  norm (2^d) rho <= 1 ->
  norm (2^d) (Mminus (qdrift_iter d tau lam hlist (S N) rho)
                      (qdrift_round_ideal d t hlist rho))
  <= INR (S N) * (4 * tau * tau * exp (2 * tau)).
Proof.
  intros d tau lam t hlist N rho HR Htau Hlam Hsum Ht Hwf Hn1.
  rewrite <- Ht.
  rewrite <- qdrift_ideal_iter_full by exact Hwf.
  apply qdrift_iter_bound; assumption.
Qed.












