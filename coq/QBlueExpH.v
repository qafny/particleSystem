(* The matrix exponential, defined as the limit of its power series, and the
   facts about it that the error proofs need: existence, exp(sX) exp(tX) =
   exp((s+t)X), unitarity for anti-Hermitian X, first-order expansions with
   explicit remainders, and the first- and second-order Trotter error bounds
   (Childs et al., "A Theory of Trotter Error", with their constants).

   No integrals are used: derivatives are replaced by explicit first-order
   expansions, and integrals by telescoping sums whose step count goes to
   infinity (see `mvi` below). *)
Require Import Reals Psatz Lia.
Require Import QuantumLib.Matrix.
Require Import QuantumLib.CauchySchwarz.
Require Import QuantumLib.Quantum.
Require Import QBlue.QBlueMatNorm.
Require Import QBlue.QBlueMatrixExp.

Local Open Scope R_scope.

(* ================================================================ *)
(* 1. Small real-number facts                                       *)
(* ================================================================ *)

Lemma Rabs_fst_le_Cmod : forall z : C, Rabs (fst z) <= Cmod z.
Proof.
  intros [a b]. unfold Cmod. simpl.
  rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. nra.
Qed.

Lemma Rabs_snd_le_Cmod : forall z : C, Rabs (snd z) <= Cmod z.
Proof.
  intros [a b]. unfold Cmod. simpl.
  rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. nra.
Qed.

Lemma Cmod_le_fst_snd : forall z : C, Cmod z <= Rabs (fst z) + Rabs (snd z).
Proof.
  intros [a b]. unfold Cmod. simpl.
  pose proof (Rabs_pos a). pose proof (Rabs_pos b).
  rewrite <- (sqrt_Rsqr (Rabs a + Rabs b)) by lra.
  apply sqrt_le_1_alt. unfold Rsqr.
  pose proof (Rsqr_abs a). pose proof (Rsqr_abs b). unfold Rsqr in *. nra.
Qed.

Lemma exists_nat_ge : forall r : R, exists m : nat, r <= INR m.
Proof.
  intros r. destruct (archimed r) as [H _].
  destruct (Rle_or_lt r 0) as [Hr | Hr].
  - exists 0%nat. simpl. lra.
  - exists (Z.to_nat (up r)).
    rewrite INR_IZR_INZ, Z2Nat.id; [lra |].
    apply le_IZR. lra.
Qed.

(* if x <= C/m for every large m, then x <= 0 *)
Lemma le_inv_nat_le_0 : forall (x C : R) (m0 : nat),
  (forall m : nat, (m0 <= m)%nat -> (0 < m)%nat -> x <= C / INR m) -> x <= 0.
Proof.
  intros x C m0 H.
  destruct (Rle_or_lt x 0) as [Hx | Hx]; [exact Hx |].
  exfalso.
  destruct (exists_nat_ge (Rabs C / x)) as [m1 Hm1].
  set (m := S (Nat.max m0 m1)).
  assert (Hm0 : (m0 <= m)%nat) by (unfold m; lia).
  assert (Hm : (0 < m)%nat) by (unfold m; lia).
  specialize (H m Hm0 Hm).
  assert (HmR : INR m1 < INR m) by (apply lt_INR; unfold m; lia).
  assert (Hpos : 0 < INR m) by (apply lt_0_INR; exact Hm).
  assert (HC : Rabs C / x < INR m) by lra.
  apply (Rmult_lt_compat_r x) in HC; [| exact Hx].
  unfold Rdiv in HC. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in HC by lra.
  apply (Rmult_le_compat_r (INR m)) in H; [| lra].
  unfold Rdiv in H. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in H by lra.
  pose proof (Rle_abs C). nra.
Qed.

(* a limit keeps a bound that holds from some point on *)
Lemma cv_abs_bound : forall (u : nat -> R) (L c r : R) (k : nat),
  Un_cv u L -> (forall m, (k <= m)%nat -> Rabs (u m - c) <= r) -> Rabs (L - c) <= r.
Proof.
  intros u L c r k Hcv H.
  destruct (Rle_or_lt (Rabs (L - c)) r) as [Hle | Hlt]; [exact Hle |].
  exfalso.
  destruct (Hcv (Rabs (L - c) - r)) as [N HN]; [lra |].
  specialize (HN (Nat.max N k) ltac:(lia)).
  specialize (H (Nat.max N k) ltac:(lia)).
  unfold R_dist in HN.
  pose proof (Rabs_triang (L - u (Nat.max N k)) (u (Nat.max N k) - c)) as Ht.
  replace (L - u (Nat.max N k) + (u (Nat.max N k) - c)) with (L - c) in Ht by ring.
  rewrite Rabs_minus_sym in HN. lra.
Qed.

Lemma exp_mono : forall a b, a <= b -> exp a <= exp b.
Proof. intros a b H. destruct (Rle_lt_or_eq_dec a b H) as [Hl | ->]; [left; apply exp_increasing; exact Hl | right; reflexivity]. Qed.

Lemma Rabs_neg1 : Rabs (-1) = 1.
Proof. rewrite Rabs_left; lra. Qed.

Lemma Un_cv_const : forall c : R, Un_cv (fun _ => c) c.
Proof.
  intros c eps Heps. exists 0%nat. intros. unfold R_dist. rewrite Rminus_eq_0, Rabs_R0. lra.
Qed.

(* ================================================================ *)
(* 2. Entries and the operator norm                                 *)
(* ================================================================ *)

Lemma big_sum_ge_term : forall (f : nat -> R) n i,
  (forall k, (k < n)%nat -> 0 <= f k) -> (i < n)%nat -> f i <= big_sum f n.
Proof.
  intros f n. induction n as [| n IH]; intros i Hf Hi; [lia |].
  simpl. destruct (Nat.eq_dec i n) as [-> | Hne].
  - assert (0 <= big_sum f n).
    { apply Rsum_ge_0. intros. apply Hf. lia. }
    lra.
  - pose proof (Hf n ltac:(lia)).
    pose proof (IH i ltac:(intros; apply Hf; lia) ltac:(lia)). lra.
Qed.

Lemma big_sum_le_const : forall (f : nat -> R) (c : R) n,
  (forall k, (k < n)%nat -> f k <= c) -> big_sum f n <= INR n * c.
Proof.
  intros f c n. induction n as [| n IH]; intros H; simpl.
  - lra.
  - pose proof (IH ltac:(intros; apply H; lia)). pose proof (H n ltac:(lia)).
    destruct n; simpl in *; lra.
Qed.

Lemma vec_entry_le_norm : forall {n} (v : Vector n) i,
  (i < n)%nat -> Cmod (v i 0%nat) <= norm v.
Proof.
  intros n v i Hi. unfold norm. rewrite fst_inner_self.
  rewrite <- (sqrt_pow2 (Cmod (v i 0%nat))) by apply Cmod_ge_0.
  apply sqrt_le_1_alt.
  apply (big_sum_ge_term (fun k => Cmod (v k 0%nat) ^ 2)); [| exact Hi].
  intros. apply pow2_ge_0.
Qed.

(* column-j indicator vector *)
Definition evec (n j : nat) : Vector n := fun k c => if (k =? j) && (c =? 0) then C1 else C0.

Lemma evec_norm : forall n j, (j < n)%nat -> norm (evec n j) = 1.
Proof.
  intros n j Hj. unfold norm. rewrite fst_inner_self.
  replace (big_sum (fun k => Cmod (evec n j k 0%nat) ^ 2) n)
    with (big_sum (fun k => if k =? j then 1 else 0) n).
  2: { apply big_sum_eq_bounded. intros k Hk. unfold evec. simpl.
       destruct (k =? j); simpl; [rewrite Cmod_1 | rewrite Cmod_0]; ring. }
  assert (H : forall m, big_sum (fun k => if k =? j then 1 else 0) m = if (j <? m) then 1 else 0).
  { induction m as [| m IH]; [reflexivity |].
    simpl. rewrite IH.
    destruct (Nat.eq_dec m j) as [-> | Hne].
    - rewrite Nat.eqb_refl. replace (j <? j) with false by (symmetry; apply Nat.ltb_ge; lia).
      replace (j <? S j) with true by (symmetry; apply Nat.ltb_lt; lia). ring.
    - replace (m =? j) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
      destruct (Nat.ltb_spec j m); destruct (Nat.ltb_spec j (S m)); try ring; exfalso; lia. }
  rewrite H. replace (j <? n) with true by (symmetry; apply Nat.ltb_lt; exact Hj).
  apply sqrt_1.
Qed.

Lemma Mmult_evec : forall n (M : Square n) i j,
  (j < n)%nat -> (M × evec n j) i 0%nat = M i j.
Proof.
  intros n M i j Hj. unfold Mmult, evec.
  simpl.
  assert (H : forall m, big_sum (fun k => M i k * (if (k =? j) && true then C1 else C0))%C m
                      = if (j <? m) then M i j else C0).
  { induction m as [| m IH]; [reflexivity |].
    simpl. rewrite IH.
    destruct (Nat.eq_dec m j) as [-> | Hne].
    - rewrite Nat.eqb_refl. replace (j <? j) with false by (symmetry; apply Nat.ltb_ge; lia).
      replace (j <? S j) with true by (symmetry; apply Nat.ltb_lt; lia). simpl. lca.
    - replace (m =? j) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
      destruct (Nat.ltb_spec j m); destruct (Nat.ltb_spec j (S m)); simpl; try lca; exfalso; lia. }
  rewrite H. replace (j <? n) with true by (symmetry; apply Nat.ltb_lt; exact Hj). reflexivity.
Qed.

Lemma mnorm_entry_le : forall n (M : Square n) i j,
  (i < n)%nat -> (j < n)%nat -> Cmod (M i j) <= mnorm n M.
Proof.
  intros n M i j Hi Hj.
  rewrite <- (Mmult_evec n M i j Hj).
  eapply Rle_trans; [apply vec_entry_le_norm; exact Hi |].
  apply mnorm_upper. rewrite evec_norm by exact Hj. lra.
Qed.

Lemma mnorm_le_entries : forall n (M : Square n) (d : R),
  0 <= d -> (forall i j, (i < n)%nat -> (j < n)%nat -> Cmod (M i j) <= d) ->
  mnorm n M <= INR n * d.
Proof.
  intros n M d Hd H. apply mnorm_least. intros v Hv.
  pose proof (Mmult_norm_sq_le M v) as Hsq.
  assert (Hb : mbound M <= INR n * (INR n * (d * d))).
  { unfold mbound. apply big_sum_le_const. intros i Hi.
    unfold norm. rewrite pow2_sqrt by (rewrite fst_inner_self; apply Rsum_ge_0; intros; apply pow2_ge_0).
    rewrite fst_inner_self. apply big_sum_le_const. intros j Hj.
    unfold mrow. rewrite Cmod_Cconj. pose proof (H i j Hi Hj). pose proof (Cmod_ge_0 (M i j)).
    simpl. nra. }
  pose proof (norm_ge_0 v). pose proof (norm_ge_0 (M × v)). pose proof (pos_INR n).
  assert (norm v ^ 2 <= 1) by nra.
  assert (Hsq2 : norm (M × v) ^ 2 <= (INR n * d) ^ 2).
  { pose proof (mbound_nonneg M). simpl in *. nra. }
  assert (0 <= INR n * d) by nra.
  simpl in Hsq2. nra.
Qed.

Lemma Mminus_self : forall n (A : Square n), Mminus A A = Zero.
Proof. intros. prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale, Zero. lca. Qed.

Lemma mnorm_Mminus_sym : forall n (A B : Square n), mnorm n (Mminus A B) = mnorm n (Mminus B A).
Proof.
  intros. replace (Mminus A B) with (RtoC (-1) .* Mminus B A).
  - rewrite mnorm_scale, Rabs_neg1. ring.
  - prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. lca.
Qed.

Lemma mnorm_cscale : forall n (c : C) (A : Square n), mnorm n (c .* A) = Cmod c * mnorm n A.
Proof.
  intros n c A.
  assert (Hle : forall (c' : C) (B : Square n), mnorm n (c' .* B) <= Cmod c' * mnorm n B).
  { intros c' B. apply mnorm_least. intros v Hv.
    rewrite Mscale_mult_dist_l, norm_scale.
    apply Rmult_le_compat_l; [apply Cmod_ge_0 | apply mnorm_upper; exact Hv]. }
  apply Rle_antisym; [apply Hle |].
  destruct (Ceq_dec c C0) as [Hc | Hc].
  - subst. rewrite Cmod_0, Rmult_0_l. apply mnorm_nonneg.
  - assert (HA : A = (/ c)%C .* (c .* A)).
    { rewrite Mscale_assoc, Cinv_l by exact Hc. rewrite Mscale_1_l. reflexivity. }
    pose proof (Hle (/ c)%C (c .* A)) as H. rewrite <- HA in H.
    rewrite Cmod_inv in H by exact Hc.
    assert (Hpos : 0 < Cmod c) by (apply Cmod_gt_0; exact Hc).
    apply (Rmult_le_compat_l (Cmod c)) in H; [| lra].
    replace (Cmod c * (/ Cmod c * mnorm n (c .* A))) with (mnorm n (c .* A)) in H
      by (field; lra).
    exact H.
Qed.

Lemma mnorm_zero_WF_eq : forall n (A B : Square n),
  WF_Matrix A -> WF_Matrix B -> mnorm n (Mminus A B) <= 0 -> A = B.
Proof.
  intros n A B HA HB H. prep_matrix_equality.
  destruct (lt_dec x n) as [Hx | Hx]; [destruct (lt_dec y n) as [Hy | Hy] |].
  - pose proof (mnorm_entry_le n (Mminus A B) x y Hx Hy) as He.
    assert (Hz : Cmod (Mminus A B x y) = 0) by (pose proof (Cmod_ge_0 (Mminus A B x y)); lra).
    apply Cmod_eq_0 in Hz. unfold Mminus, Mplus, Mopp, scale in Hz.
    apply (f_equal (fun z => z + B x y)%C) in Hz.
    replace (A x y + - C1 * B x y + B x y)%C with (A x y) in Hz by lca.
    rewrite Hz. lca.
  - rewrite HA, HB by lia. reflexivity.
  - rewrite HA, HB by lia. reflexivity.
Qed.

(* ================================================================ *)
(* 3. Convergence of matrix sequences in the operator norm          *)
(* ================================================================ *)

Definition mcv {n} (F : nat -> Square n) (L : Square n) : Prop :=
  forall eps, eps > 0 -> exists N, forall k, (N <= k)%nat -> mnorm n (Mminus (F k) L) < eps.

Lemma mcv_unique : forall n (F : nat -> Square n) L1 L2,
  WF_Matrix L1 -> WF_Matrix L2 -> mcv F L1 -> mcv F L2 -> L1 = L2.
Proof.
  intros n F L1 L2 W1 W2 H1 H2. apply mnorm_zero_WF_eq; auto.
  destruct (Rle_or_lt (mnorm n (Mminus L1 L2)) 0) as [Hle | Hlt]; [exact Hle | exfalso].
  destruct (H1 (mnorm n (Mminus L1 L2) / 2)) as [N1 HN1]; [lra |].
  destruct (H2 (mnorm n (Mminus L1 L2) / 2)) as [N2 HN2]; [lra |].
  specialize (HN1 (Nat.max N1 N2) ltac:(lia)). specialize (HN2 (Nat.max N1 N2) ltac:(lia)).
  assert (Heq : Mminus L1 L2 = Mminus (F (Nat.max N1 N2)) L2 .+ RtoC (-1) .* Mminus (F (Nat.max N1 N2)) L1).
  { prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. lca. }
  pose proof (mnorm_triangle n (Mminus (F (Nat.max N1 N2)) L2) (RtoC (-1) .* Mminus (F (Nat.max N1 N2)) L1)) as Ht.
  rewrite <- Heq, mnorm_scale, Rabs_neg1, Rmult_1_l in Ht.
  lra.
Qed.

(* a bound that holds from some point on passes to the limit *)
Lemma mcv_norm_le : forall n (F : nat -> Square n) L c K,
  mcv F L -> (forall k, (K <= k)%nat -> mnorm n (F k) <= c) -> mnorm n L <= c.
Proof.
  intros n F L c K Hcv H.
  destruct (Rle_or_lt (mnorm n L) c) as [Hle | Hlt]; [exact Hle | exfalso].
  destruct (Hcv (mnorm n L - c)) as [N HN]; [lra |].
  specialize (HN (Nat.max N K) ltac:(lia)). specialize (H (Nat.max N K) ltac:(lia)).
  assert (Heq : L = F (Nat.max N K) .+ RtoC (-1) .* Mminus (F (Nat.max N K)) L).
  { prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. lca. }
  pose proof (mnorm_triangle n (F (Nat.max N K)) (RtoC (-1) .* Mminus (F (Nat.max N K)) L)) as Ht.
  rewrite <- Heq, mnorm_scale, Rabs_neg1, Rmult_1_l in Ht. lra.
Qed.

Lemma mcv_ext : forall n (F G : nat -> Square n) L,
  (forall k, F k = G k) -> mcv F L -> mcv G L.
Proof. intros n F G L H Hc eps He. destruct (Hc eps He) as [N HN]. exists N. intros. rewrite <- H. auto. Qed.

Lemma mcv_shift : forall n (F : nat -> Square n) L, mcv F L -> mcv (fun k => F (S k)) L.
Proof. intros n F L Hc eps He. destruct (Hc eps He) as [N HN]. exists N. intros. apply HN. lia. Qed.

Lemma mcv_const : forall n (L : Square n), mcv (fun _ => L) L.
Proof. intros n L eps He. exists 0%nat. intros. rewrite Mminus_self, mnorm_zero. lra. Qed.

Lemma mcv_plus : forall n (F G : nat -> Square n) L K,
  mcv F L -> mcv G K -> mcv (fun k => F k .+ G k) (L .+ K).
Proof.
  intros n F G L K HF HG eps He.
  destruct (HF (eps/2)) as [N1 H1]; [lra |]. destruct (HG (eps/2)) as [N2 H2]; [lra |].
  exists (Nat.max N1 N2). intros k Hk.
  replace (Mminus (F k .+ G k) (L .+ K)) with (Mminus (F k) L .+ Mminus (G k) K).
  2: { prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. lca. }
  eapply Rle_lt_trans; [apply mnorm_triangle |].
  specialize (H1 k ltac:(lia)). specialize (H2 k ltac:(lia)). lra.
Qed.

Lemma mcv_scale : forall n (F : nat -> Square n) L (c : C),
  mcv F L -> mcv (fun k => c .* F k) (c .* L).
Proof.
  intros n F L c HF eps He.
  destruct (HF (eps / (Cmod c + 1))) as [N HN].
  { pose proof (Cmod_ge_0 c). apply Rdiv_lt_0_compat; lra. }
  exists N. intros k Hk.
  replace (Mminus (c .* F k) (c .* L)) with (c .* Mminus (F k) L).
  2: { prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. lca. }
  rewrite mnorm_cscale. specialize (HN k Hk).
  pose proof (Cmod_ge_0 c). pose proof (mnorm_nonneg n (Mminus (F k) L)).
  apply (Rmult_lt_compat_l (Cmod c + 1)) in HN; [| lra].
  replace ((Cmod c + 1) * (eps / (Cmod c + 1))) with eps in HN by (field; lra).
  nra.
Qed.

Lemma mcv_mult_l : forall n (F : nat -> Square n) L (M : Square n),
  mcv F L -> mcv (fun k => M × F k) (M × L).
Proof.
  intros n F L M HF eps He.
  destruct (HF (eps / (mnorm n M + 1))) as [N HN].
  { pose proof (mnorm_nonneg n M). apply Rdiv_lt_0_compat; lra. }
  exists N. intros k Hk.
  replace (Mminus (M × F k) (M × L)) with (M × Mminus (F k) L).
  2: { unfold Mminus, Mopp. rewrite Mmult_plus_distr_l, Mscale_mult_dist_r. reflexivity. }
  eapply Rle_lt_trans; [apply mnorm_submult |].
  specialize (HN k Hk).
  pose proof (mnorm_nonneg n M). pose proof (mnorm_nonneg n (Mminus (F k) L)).
  apply (Rmult_lt_compat_l (mnorm n M + 1)) in HN; [| lra].
  replace ((mnorm n M + 1) * (eps / (mnorm n M + 1))) with eps in HN by (field; lra).
  nra.
Qed.

Lemma mcv_mult_r : forall n (F : nat -> Square n) L (M : Square n),
  mcv F L -> mcv (fun k => F k × M) (L × M).
Proof.
  intros n F L M HF eps He.
  destruct (HF (eps / (mnorm n M + 1))) as [N HN].
  { pose proof (mnorm_nonneg n M). apply Rdiv_lt_0_compat; lra. }
  exists N. intros k Hk.
  replace (Mminus (F k × M) (L × M)) with (Mminus (F k) L × M).
  2: { unfold Mminus, Mopp. rewrite Mmult_plus_distr_r, Mscale_mult_dist_l. reflexivity. }
  eapply Rle_lt_trans; [apply mnorm_submult |].
  specialize (HN k Hk).
  pose proof (mnorm_nonneg n M). pose proof (mnorm_nonneg n (Mminus (F k) L)).
  apply (Rmult_lt_compat_l (mnorm n M + 1)) in HN; [| lra].
  replace ((mnorm n M + 1) * (eps / (mnorm n M + 1))) with eps in HN by (field; lra).
  nra.
Qed.

Lemma mcv_adjoint : forall n (F : nat -> Square n) L,
  mcv F L -> mcv (fun k => (F k) †) (L †).
Proof.
  intros n F L HF eps He. destruct (HF eps He) as [N HN]. exists N. intros k Hk.
  replace (Mminus ((F k) †) (L †)) with ((Mminus (F k) L) †).
  2: { prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale, adjoint. lca. }
  rewrite mnorm_adjoint. auto.
Qed.

(* ================================================================ *)
(* 4. Existence of the exponential                                  *)
(* ================================================================ *)

Section Exists.
Variable n : nat.
Variable A : Square n.

Let P := fun k => @matrix_exp_partial n A k.
Let a := mnorm n A.
Let Ssum := fun k => scalar_exp_partial a k.

Lemma a_nonneg : 0 <= a.
Proof. apply mnorm_nonneg. Qed.

Lemma S_growing : Un_growing Ssum.
Proof.
  intros k. unfold Ssum. rewrite scalar_exp_partial_S.
  pose proof (inv_fact_nonneg (S k)). pose proof (pow_le a (S k) a_nonneg). nra.
Qed.

Lemma S_le_exp : forall k, Ssum k <= exp a.
Proof. intros. apply growing_ineq; [apply S_growing | apply scalar_exp_partial_cvg]. Qed.

Lemma P_diff_le : forall m d, mnorm n (Mminus (P (m + d)%nat) (P m)) <= Ssum (m + d)%nat - Ssum m.
Proof.
  intros m d. induction d as [| d IH].
  - rewrite Nat.add_0_r, Mminus_self, mnorm_zero. lra.
  - rewrite Nat.add_succ_r.
    replace (Mminus (P (S (m + d))) (P m)) with (Mminus (P (m + d)%nat) (P m) .+ matrix_exp_term A (S (m + d))).
    2: { unfold P. rewrite matrix_exp_partial_S.
         prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. lca. }
    eapply Rle_trans; [apply mnorm_triangle |].
    pose proof (mnorm_matrix_exp_term_le n A (S (m + d))).
    unfold Ssum, a in *. rewrite scalar_exp_partial_S. lra.
Qed.

Lemma P_diff_le' : forall m k, (m <= k)%nat -> mnorm n (Mminus (P k) (P m)) <= exp a - Ssum m.
Proof.
  intros m k Hk. replace k with (m + (k - m))%nat by lia.
  pose proof (P_diff_le m (k - m)). pose proof (S_le_exp (m + (k - m))). lra.
Qed.

Definition re_seq (i j : nat) : nat -> R :=
  fun k => if (i <? n) && (j <? n) then fst (P k i j) else 0.
Definition im_seq (i j : nat) : nat -> R :=
  fun k => if (i <? n) && (j <? n) then snd (P k i j) else 0.

Lemma S_cauchy : Cauchy_crit Ssum.
Proof. apply CV_Cauchy. exists (exp a). apply scalar_exp_partial_cvg. Qed.

Lemma entry_diff_le : forall i j k m, (i < n)%nat -> (j < n)%nat ->
  Cmod (P k i j - P m i j)%C <= Rabs (Ssum k - Ssum m).
Proof.
  intros i j k m Hi Hj.
  assert (Hgen : forall k m, (m <= k)%nat -> Cmod (P k i j - P m i j)%C <= Ssum k - Ssum m).
  { clear k m. intros k m Hmk.
    replace (P k i j - P m i j)%C with (Mminus (P k) (P m) i j)
      by (unfold Mminus, Mplus, Mopp, scale; lca).
    eapply Rle_trans; [apply mnorm_entry_le; auto |].
    replace k with (m + (k - m))%nat by lia. apply P_diff_le. }
  destruct (le_dec m k) as [Hmk | Hmk].
  - eapply Rle_trans; [apply Hgen; exact Hmk | apply Rle_abs].
  - replace (P k i j - P m i j)%C with (- (P m i j - P k i j))%C by lca.
    rewrite Cmod_opp. eapply Rle_trans; [apply Hgen; lia |].
    rewrite Rabs_minus_sym. apply Rle_abs.
Qed.

Lemma re_cauchy : forall i j, Cauchy_crit (re_seq i j).
Proof.
  intros i j eps He. destruct (S_cauchy eps He) as [N HN]. exists N. intros k m Hk Hm.
  unfold re_seq, R_dist.
  destruct (i <? n) eqn:Ei; destruct (j <? n) eqn:Ej; simpl;
    try (rewrite Rminus_eq_0, Rabs_R0; lra).
  apply Nat.ltb_lt in Ei. apply Nat.ltb_lt in Ej.
  eapply Rle_lt_trans; [| apply (HN k m Hk Hm)].
  unfold R_dist. eapply Rle_trans; [| apply (entry_diff_le i j k m Ei Ej)].
  replace (fst (P k i j) - fst (P m i j)) with (fst (P k i j - P m i j)%C) by (simpl; ring).
  apply Rabs_fst_le_Cmod.
Qed.

Lemma im_cauchy : forall i j, Cauchy_crit (im_seq i j).
Proof.
  intros i j eps He. destruct (S_cauchy eps He) as [N HN]. exists N. intros k m Hk Hm.
  unfold im_seq, R_dist.
  destruct (i <? n) eqn:Ei; destruct (j <? n) eqn:Ej; simpl;
    try (rewrite Rminus_eq_0, Rabs_R0; lra).
  apply Nat.ltb_lt in Ei. apply Nat.ltb_lt in Ej.
  eapply Rle_lt_trans; [| apply (HN k m Hk Hm)].
  unfold R_dist. eapply Rle_trans; [| apply (entry_diff_le i j k m Ei Ej)].
  replace (snd (P k i j) - snd (P m i j)) with (snd (P k i j - P m i j)%C) by (simpl; ring).
  apply Rabs_snd_le_Cmod.
Qed.

End Exists.

Definition mexp {n} (A : Square n) : Square n :=
  fun i j => (proj1_sig (R_complete _ (re_cauchy n A i j)),
              proj1_sig (R_complete _ (im_cauchy n A i j))).

Lemma WF_mexp : forall n (A : Square n), WF_Matrix (mexp A).
Proof.
  intros n A i j Hij. unfold mexp.
  destruct (R_complete _ (re_cauchy n A i j)) as [r Hr].
  destruct (R_complete _ (im_cauchy n A i j)) as [s Hs]. simpl.
  assert (Hz : (i <? n) && (j <? n) = false).
  { destruct Hij; [apply Nat.ltb_ge in H; rewrite H | apply Nat.ltb_ge in H; rewrite H, andb_false_r]; reflexivity. }
  unfold re_seq in Hr. unfold im_seq in Hs. rewrite Hz in Hr, Hs.
  rewrite (UL_sequence _ r 0 Hr (Un_cv_const 0)), (UL_sequence _ s 0 Hs (Un_cv_const 0)).
  reflexivity.
Qed.
Global Hint Resolve WF_mexp : wf_db.

Lemma mexp_rate : forall n (A : Square n) k,
  mnorm n (Mminus (matrix_exp_partial A k) (mexp A))
  <= INR n * (2 * (exp (mnorm n A) - scalar_exp_partial (mnorm n A) k)).
Proof.
  intros n A k. apply mnorm_le_entries.
  { pose proof (S_le_exp n A k). lra. }
  intros i j Hi Hj. unfold mexp, Mminus, Mplus, Mopp, scale.
  destruct (R_complete _ (re_cauchy n A i j)) as [r Hr].
  destruct (R_complete _ (im_cauchy n A i j)) as [s Hs]. simpl.
  assert (Hin : (i <? n) && (j <? n) = true).
  { apply Nat.ltb_lt in Hi. apply Nat.ltb_lt in Hj. rewrite Hi, Hj. reflexivity. }
  set (z := matrix_exp_partial A k i j).
  assert (Hre : Rabs (r - fst z) <= exp (mnorm n A) - scalar_exp_partial (mnorm n A) k).
  { apply (cv_abs_bound _ r (fst z) _ k Hr). intros m Hm. unfold re_seq. rewrite Hin.
    eapply Rle_trans; [| apply (P_diff_le' n A k m Hm)].
    eapply Rle_trans; [| apply (mnorm_entry_le n _ i j Hi Hj)].
    eapply Rle_trans; [| apply Rabs_fst_le_Cmod].
    unfold Mminus, Mplus, Mopp, scale, z. simpl. right. f_equal. ring. }
  assert (Him : Rabs (s - snd z) <= exp (mnorm n A) - scalar_exp_partial (mnorm n A) k).
  { apply (cv_abs_bound _ s (snd z) _ k Hs). intros m Hm. unfold im_seq. rewrite Hin.
    eapply Rle_trans; [| apply (P_diff_le' n A k m Hm)].
    eapply Rle_trans; [| apply (mnorm_entry_le n _ i j Hi Hj)].
    eapply Rle_trans; [| apply Rabs_snd_le_Cmod].
    unfold Mminus, Mplus, Mopp, scale, z. simpl. right. f_equal. ring. }
  fold z.
  eapply Rle_trans; [apply Cmod_le_fst_snd |].
  replace (fst (z + - C1 * (r, s))%C) with (- (r - fst z)) by (simpl; ring).
  replace (snd (z + - C1 * (r, s))%C) with (- (s - snd z)) by (simpl; ring).
  rewrite !Rabs_Ropp. lra.
Qed.

Theorem mexp_cv : forall n (A : Square n), mcv (fun k => matrix_exp_partial A k) (mexp A).
Proof.
  intros n A eps He.
  pose proof (scalar_exp_partial_cvg (mnorm n A)) as Hc.
  destruct (Hc (eps / (2 * INR n + 1))) as [N HN].
  { pose proof (pos_INR n). apply Rdiv_lt_0_compat; lra. }
  exists N. intros k Hk. specialize (HN k Hk). unfold R_dist in HN.
  eapply Rle_lt_trans; [apply mexp_rate |].
  pose proof (S_le_exp n A k) as Hle.
  rewrite Rabs_left1 in HN by lra.
  pose proof (pos_INR n).
  assert (Hr : exp (mnorm n A) - scalar_exp_partial (mnorm n A) k < eps / (2 * INR n + 1)) by lra.
  apply (Rmult_lt_compat_l (2 * INR n + 1)) in Hr; [| lra].
  replace ((2 * INR n + 1) * (eps / (2 * INR n + 1))) with eps in Hr by (field; lra).
  nra.
Qed.

Lemma mexp_unique : forall n (A U : Square n),
  WF_Matrix U -> mcv (fun k => matrix_exp_partial A k) U -> U = mexp A.
Proof. intros. eapply mcv_unique; eauto with wf_db. apply mexp_cv. Qed.

Lemma mcv_minus : forall n (F G : nat -> Square n) L K,
  mcv F L -> mcv G K -> mcv (fun k => Mminus (F k) (G k)) (Mminus L K).
Proof. intros. unfold Mminus, Mopp. apply mcv_plus; auto. apply mcv_scale; auto. Qed.

Ltac Cring := apply c_proj_eq; simpl; ring.
Ltac mring := prep_matrix_equality; unfold Mminus, Mplus, Mopp, scale, Zero; Cring.
Ltac mfield := prep_matrix_equality; unfold Mminus, Mplus, Mopp, scale, Zero; apply c_proj_eq; simpl; field.
Ltac mdist := repeat (rewrite Mmult_plus_distr_l || rewrite Mmult_plus_distr_r || rewrite Mscale_mult_dist_l
                      || rewrite Mscale_mult_dist_r || rewrite Mmult_assoc).

(* ================================================================ *)
(* 5. exp(sX) for real s                                            *)
(* ================================================================ *)

Definition expm {n} (s : R) (X : Square n) : Square n := mexp (RtoC s .* X).

Lemma WF_expm : forall n s (X : Square n), WF_Matrix (expm s X).
Proof. intros. apply WF_mexp. Qed.
Global Hint Resolve WF_expm : wf_db.

Lemma scalar_exp_partial_le_exp : forall y k, 0 <= y -> scalar_exp_partial y k <= exp y.
Proof.
  intros y k Hy. apply growing_ineq; [| apply scalar_exp_partial_cvg].
  intros j. rewrite scalar_exp_partial_S.
  pose proof (inv_fact_nonneg (S j)). pose proof (pow_le y (S j) Hy). nra.
Qed.

Lemma power_scale : forall n (X : Square n) (s : R) k,
  matrix_power (RtoC s .* X) k = RtoC (s ^ k) .* matrix_power X k.
Proof.
  intros n X s k. induction k as [| k IH].
  - simpl. mring.
  - simpl. rewrite IH, Mscale_mult_dist_l, Mscale_mult_dist_r, Mscale_assoc, <- RtoC_mult.
    reflexivity.
Qed.

Lemma power_comm : forall n (X : Square n) k,
  WF_Matrix X -> X × matrix_power X k = matrix_power X k × X.
Proof.
  intros n X k HX. induction k as [| k IH].
  - simpl. rewrite Mmult_1_r, Mmult_1_l by exact HX. reflexivity.
  - simpl. rewrite Mmult_assoc, <- IH. reflexivity.
Qed.

Lemma WF_power : forall n (X : Square n) k, WF_Matrix X -> WF_Matrix (matrix_power X k).
Proof. intros n X k HX. induction k; simpl; auto with wf_db. Qed.
Global Hint Resolve WF_power : wf_db.

Lemma partial_scale_S : forall n (X : Square n) s N,
  matrix_exp_partial (RtoC s .* X) (S N)
  = matrix_exp_partial (RtoC s .* X) N .+ RtoC (inv_fact (S N) * s ^ (S N)) .* matrix_power X (S N).
Proof.
  intros. rewrite matrix_exp_partial_S. unfold matrix_exp_term.
  rewrite power_scale, Mscale_assoc, <- RtoC_mult. reflexivity.
Qed.

Lemma inv_fact_S : forall k, inv_fact (S k) * INR (S k) = inv_fact k.
Proof.
  intros k. unfold inv_fact. rewrite fact_simpl, mult_INR.
  pose proof (INR_fact_neq_0 k). pose proof (pos_INR k). rewrite S_INR. field. split; lra.
Qed.

(* second-order Taylor remainder of a real power *)
Lemma pow_taylor2 : forall s h k,
  Rabs ((s + h) ^ (S (S k)) - s ^ (S (S k)) - INR (S (S k)) * s ^ (S k) * h)
  <= INR (S (S k)) * INR (S k) / 2 * (h * h) * (Rabs s + Rabs h) ^ k.
Proof.
  intros s h k. induction k as [| k IH].
  - simpl. replace ((s + h) * ((s + h) * 1) - s * (s * 1) - (1 + 1) * (s * 1) * h) with (h * h) by ring.
    rewrite Rabs_right by nra. lra.
  - set (g := (s + h) ^ S (S k) - s ^ S (S k) - INR (S (S k)) * s ^ S k * h) in *.
    replace ((s + h) ^ S (S (S k)) - s ^ S (S (S k)) - INR (S (S (S k))) * s ^ S (S k) * h)
      with ((s + h) * g + INR (S (S k)) * s ^ S k * (h * h)).
    2: { unfold g. rewrite !S_INR. simpl. ring. }
    eapply Rle_trans; [apply Rabs_triang |]. rewrite !Rabs_mult.
    set (r := Rabs s + Rabs h).
    assert (Hr : Rabs (s + h) <= r) by apply Rabs_triang.
    assert (Hs : Rabs s <= r) by (unfold r; pose proof (Rabs_pos h); lra).
    assert (Hr0 : 0 <= r) by (unfold r; pose proof (Rabs_pos s); pose proof (Rabs_pos h); lra).
    rewrite <- RPow_abs.
    assert (Hp : Rabs s ^ S k <= r ^ S k) by (apply pow_incr; split; [apply Rabs_pos | exact Hs]).
    rewrite (Rabs_right (INR _)) by (apply Rle_ge, pos_INR).
    assert (Hhh2 : Rabs h * Rabs h = h * h) by (rewrite <- Rabs_mult; apply Rabs_right; nra). rewrite Hhh2.
    pose proof (Rabs_pos g). pose proof (pos_INR k). pose proof (pow_le r k Hr0).
    assert (Hhh : 0 <= h * h) by nra.
    rewrite !S_INR in *. simpl.
    apply Rle_trans with (r * ((INR k + 1 + 1) * (INR k + 1) / 2 * (h * h) * r ^ k)
                          + (INR k + 1 + 1) * (r * r ^ k) * (h * h)).
    + apply Rplus_le_compat.
      * apply Rmult_le_compat; auto; apply Rabs_pos.
      * simpl in Hp. apply Rmult_le_compat_r; [exact Hhh |].
        apply Rmult_le_compat_l; [lra | exact Hp].
    + right. field.
Qed.

Section Expand.
Variable n : nat.
Variable X : Square n.
Hypothesis WFX : WF_Matrix X.

Let x := mnorm n X.
Let Pp (N : nat) (u : R) := matrix_exp_partial (RtoC u .* X) N.

Definition Rrem (s h : R) (N : nat) : Square n :=
  Mminus (Mminus (Pp (S N) (s + h)) (Pp (S N) s)) (RtoC h .* (X × Pp N s)).

Lemma Rrem_0 : forall s h, Rrem s h 0 = Zero.
Proof.
  intros s h. unfold Rrem, Pp. rewrite !partial_scale_S.
  rewrite !matrix_exp_partial_0, !matrix_exp_term_0. simpl matrix_power.
  rewrite !Mmult_1_r by exact WFX. rewrite inv_fact_1. mring.
Qed.

Lemma Rrem_S : forall s h N,
  Rrem s h (S N) = Rrem s h N .+ RtoC (inv_fact (S (S N)) * ((s + h) ^ S (S N) - s ^ S (S N))
                                       - h * (inv_fact (S N) * s ^ S N)) .* matrix_power X (S (S N)).
Proof.
  intros s h N. unfold Rrem, Pp.
  rewrite (partial_scale_S n X (s + h) (S N)), (partial_scale_S n X s (S N)), (partial_scale_S n X s N).
  rewrite Mmult_plus_distr_l, Mscale_mult_dist_r.
  change (X × matrix_power X (S N)) with (matrix_power X (S (S N))).
  remember (matrix_exp_partial (RtoC (s + h) .* X) (S N)) as A1.
  remember (matrix_exp_partial (RtoC s .* X) (S N)) as A2.
  remember (X × matrix_exp_partial (RtoC s .* X) N) as A3.
  remember (matrix_power X (S (S N))) as Q.
  mring.
Qed.

Fixpoint Tsum (y : R) (N : nat) : R :=
  match N with O => 0 | S N' => Tsum y N' + inv_fact N' * y ^ N' end.

Lemma Tsum_le : forall y N, 0 <= y -> Tsum y N <= exp y.
Proof.
  intros y N Hy. destruct N as [| N].
  - simpl. pose proof (exp_pos y). lra.
  - assert (H : forall N, Tsum y (S N) = scalar_exp_partial y N).
    { induction N0 as [| N0 IH]; [simpl; ring |].
      change (Tsum y (S (S N0))) with (Tsum y (S N0) + inv_fact (S N0) * y ^ S N0).
      rewrite IH, scalar_exp_partial_S. reflexivity. }
    rewrite H. apply scalar_exp_partial_le_exp. exact Hy.
Qed.

Lemma Rrem_bound : forall s h N,
  mnorm n (Rrem s h N) <= (h * h * (x * x) / 2) * Tsum ((Rabs s + Rabs h) * x) N.
Proof.
  intros s h N. induction N as [| N IH].
  - rewrite Rrem_0, mnorm_zero. simpl. lra.
  - rewrite Rrem_S. eapply Rle_trans; [apply mnorm_triangle |].
    rewrite mnorm_scale.
    set (r := Rabs s + Rabs h).
    assert (Hx : 0 <= x) by apply mnorm_nonneg.
    assert (Hr : 0 <= r) by (unfold r; pose proof (Rabs_pos s); pose proof (Rabs_pos h); lra).
    assert (Hc : Rabs (inv_fact (S (S N)) * ((s + h) ^ S (S N) - s ^ S (S N)) - h * (inv_fact (S N) * s ^ S N))
                 <= h * h / 2 * r ^ N * inv_fact N).
    { replace (inv_fact (S (S N)) * ((s + h) ^ S (S N) - s ^ S (S N)) - h * (inv_fact (S N) * s ^ S N))
        with (inv_fact (S (S N)) * ((s + h) ^ S (S N) - s ^ S (S N) - INR (S (S N)) * s ^ S N * h)).
      2: { rewrite <- (inv_fact_S (S N)). ring. }
      rewrite Rabs_mult, (Rabs_right (inv_fact _)) by (apply Rle_ge, inv_fact_nonneg).
      eapply Rle_trans.
      { apply Rmult_le_compat_l; [apply inv_fact_nonneg | apply pow_taylor2]. }
      rewrite <- (inv_fact_S N), <- (inv_fact_S (S N)). fold r. right. field.
      }
    pose proof (mnorm_matrix_power_le n X (S (S N))) as Hp. fold x in Hp.
    pose proof (Rabs_pos (inv_fact (S (S N)) * ((s + h) ^ S (S N) - s ^ S (S N)) - h * (inv_fact (S N) * s ^ S N))).
    pose proof (mnorm_nonneg n (matrix_power X (S (S N)))).
    eapply Rle_trans.
    { apply Rplus_le_compat_l. apply Rmult_le_compat; eauto. }
    simpl Tsum. rewrite Rpow_mult_distr.
    replace (x ^ S (S N)) with (x * x * x ^ N) by (simpl; ring).
    pose proof (inv_fact_nonneg N). pose proof (pow_le r N Hr). pose proof (pow_le x N Hx).
    assert (0 <= h * h) by nra.
    fold r in IH. nra.
Qed.

End Expand.

Lemma Rrem_cv : forall n (X : Square n) s h,
  mcv (fun N => Rrem n X s h N)
      (Mminus (Mminus (expm (s + h) X) (expm s X)) (RtoC h .* (X × expm s X))).
Proof.
  intros. unfold Rrem, expm. apply mcv_minus; [apply mcv_minus |].
  - apply (mcv_shift n (fun N => matrix_exp_partial (RtoC (s + h) .* X) N)). apply mexp_cv.
  - apply (mcv_shift n (fun N => matrix_exp_partial (RtoC s .* X) N)). apply mexp_cv.
  - apply mcv_scale. apply mcv_mult_l. apply mexp_cv.
Qed.

(* exp((s+h)X) = exp(sX) + h X exp(sX) + O(h^2) *)
Theorem expm_expand : forall n (X : Square n) s h, WF_Matrix X ->
  mnorm n (Mminus (Mminus (expm (s + h) X) (expm s X)) (RtoC h .* (X × expm s X)))
  <= (h * h * (mnorm n X * mnorm n X) / 2) * exp ((Rabs s + Rabs h) * mnorm n X).
Proof.
  intros n X s h HX. eapply mcv_norm_le; [apply Rrem_cv | instantiate (1 := 0%nat)].
  intros N _. eapply Rle_trans; [apply Rrem_bound; exact HX |].
  apply Rmult_le_compat_l.
  - pose proof (mnorm_nonneg n X). assert (0 <= h * h) by nra. nra.
  - apply Tsum_le. pose proof (mnorm_nonneg n X). pose proof (Rabs_pos s). pose proof (Rabs_pos h). nra.
Qed.

Lemma expm_0 : forall n (X : Square n), expm 0 X = I n.
Proof.
  intros n X. symmetry. apply mexp_unique; [auto with wf_db |].
  apply (mcv_ext n (fun _ => I n)); [| apply mcv_const].
  intros k. induction k as [| k IH].
  - simpl. rewrite matrix_exp_term_0. reflexivity.
  - rewrite partial_scale_S, <- IH. rewrite pow_i by lia. mring.
Qed.

Lemma expm_comm : forall n (X : Square n) s, WF_Matrix X -> X × expm s X = expm s X × X.
Proof.
  intros n X s HX.
  assert (Hp : forall k, X × matrix_exp_partial (RtoC s .* X) k = matrix_exp_partial (RtoC s .* X) k × X).
  { induction k as [| k IH].
    - simpl. rewrite matrix_exp_term_0, Mmult_1_r, Mmult_1_l by exact HX. reflexivity.
    - rewrite partial_scale_S, Mmult_plus_distr_l, Mmult_plus_distr_r, IH,
        Mscale_mult_dist_r, Mscale_mult_dist_l, power_comm by exact HX. reflexivity. }
  apply (mcv_unique n (fun k => X × matrix_exp_partial (RtoC s .* X) k)); auto with wf_db.
  - apply mcv_mult_l. apply mexp_cv.
  - apply (mcv_ext n (fun k => matrix_exp_partial (RtoC s .* X) k × X)); [intros; symmetry; apply Hp |].
    apply mcv_mult_r. apply mexp_cv.
Qed.

(* ================================================================ *)
(* 6. exp(sX) exp(tX) = exp((s+t)X), by a discrete Gronwall argument *)
(* ================================================================ *)

Lemma exp_pow_INR : forall y m, exp y ^ m = exp (INR m * y).
Proof.
  intros y m. induction m as [| m IH].
  - simpl. rewrite Rmult_0_l, exp_0. reflexivity.
  - rewrite S_INR. simpl. rewrite IH, <- exp_plus. f_equal. ring.
Qed.

Section Semigroup.
Variable n : nat.
Variable X : Square n.
Hypothesis WFX : WF_Matrix X.
Variable t : R.

Let x := mnorm n X.
Definition Dg (u : R) : Square n := Mminus (expm (u + t) X) (expm u X × expm t X).

Lemma Dg_0 : Dg 0 = Zero.
Proof. unfold Dg. rewrite Rplus_0_l, expm_0, Mmult_1_l by auto with wf_db. apply Mminus_self. Qed.

Lemma Dg_step : forall u h,
  mnorm n (Dg (u + h)) <= (1 + Rabs h * x) * mnorm n (Dg u)
    + (h * h * (x * x) / 2) * (exp ((Rabs (u + t) + Rabs h) * x)
                                + exp ((Rabs u + Rabs h) * x) * mnorm n (expm t X)).
Proof.
  intros u h.
  set (R1 := Mminus (Mminus (expm (u + t + h) X) (expm (u + t) X)) (RtoC h .* (X × expm (u + t) X))).
  set (R2 := Mminus (Mminus (expm (u + h) X) (expm u X)) (RtoC h .* (X × expm u X))).
  assert (Heq : Dg (u + h) = (Dg u .+ RtoC h .* (X × Dg u)) .+ (R1 .+ (- C1) .* (R2 × expm t X))).
  { unfold Dg, R1, R2. replace (u + h + t) with (u + t + h) by ring.
    unfold Mminus, Mopp.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mscale_mult_dist_r, !Mscale_mult_dist_l,
      !Mmult_assoc.
    remember (expm (u + t + h) X) as M1. remember (expm (u + t) X) as M2.
    remember (X × expm (u + t) X) as M3. remember (expm (u + h) X × expm t X) as M4.
    remember (expm u X × expm t X) as M5. remember (X × (expm u X × expm t X)) as M6.
    mring. }
  rewrite Heq.
  pose proof (expm_expand n X (u + t) h WFX) as H1. fold x in H1. fold R1 in H1.
  pose proof (expm_expand n X u h WFX) as H2. fold x in H2. fold R2 in H2.
  eapply Rle_trans; [apply mnorm_triangle |].
  apply Rplus_le_compat.
  - eapply Rle_trans; [apply mnorm_triangle |].
    rewrite mnorm_scale. pose proof (mnorm_submult n X (Dg u)). fold x in H.
    pose proof (Rabs_pos h). pose proof (mnorm_nonneg n (Dg u)). nra.
  - eapply Rle_trans; [apply mnorm_triangle |].
    rewrite mnorm_cscale, Cmod_opp, Cmod_1, Rmult_1_l.
    pose proof (mnorm_submult n R2 (expm t X)).
    pose proof (mnorm_nonneg n (expm t X)). pose proof (mnorm_nonneg n R2).
    assert (H3b : mnorm n R2 * mnorm n (expm t X)
                 <= (h * h * (x * x) / 2) * exp ((Rabs u + Rabs h) * x) * mnorm n (expm t X))
      by (apply Rmult_le_compat_r; auto).
    lra.
Qed.

Theorem expm_add_gen : forall T, expm T X × expm t X = expm (T + t) X.
Proof.
  intros T. symmetry. apply mnorm_zero_WF_eq; auto with wf_db. fold (Dg T).
  assert (Hx : 0 <= x) by apply mnorm_nonneg.
  set (Et := mnorm n (expm t X)).
  assert (HEt : 0 <= Et) by apply mnorm_nonneg.
  set (K := (x * x / 2) * (exp ((Rabs T + Rabs t + 1) * x) + exp ((Rabs T + 1) * x) * Et)).
  assert (HK : 0 <= K).
  { unfold K. apply Rmult_le_pos.
    - unfold Rdiv. apply Rmult_le_pos; [nra | lra].
    - pose proof (exp_pos ((Rabs T + Rabs t + 1) * x)) as Ha.
      pose proof (exp_pos ((Rabs T + 1) * x)) as Hb.
      pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Hb) HEt). lra. }
  destruct (exists_nat_ge (Rabs T)) as [m0 Hm0].
  apply (le_inv_nat_le_0 _ (K * (T * T) * exp (Rabs T * x)) m0).
  intros m Hm Hmpos.
  assert (HmR : 0 < INR m) by (apply lt_0_INR; exact Hmpos).
  set (h := T / INR m).
  assert (Hh : Rabs h <= 1).
  { unfold h, Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_right (INR m)) by lra.
    apply (Rmult_le_reg_r (INR m)); [lra |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
    apply le_INR in Hm. lra. }
  (* Gronwall over the grid j*h *)
  assert (Hg : forall j, (j <= m)%nat ->
            mnorm n (Dg (INR j * h)) <= INR j * (K * (h * h)) * (1 + Rabs h * x) ^ j).
  { induction j as [| j IH]; intros Hj.
    - simpl. rewrite Rmult_0_l, Dg_0, mnorm_zero. lra.
    - specialize (IH ltac:(lia)).
      replace (INR (S j) * h) with (INR j * h + h) by (rewrite S_INR; ring).
      eapply Rle_trans; [apply Dg_step |].
      assert (Hu : Rabs (INR j * h) <= Rabs T).
      { unfold h. rewrite Rabs_mult, (Rabs_right (INR j)) by (apply Rle_ge, pos_INR).
        unfold Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_right (INR m)) by lra.
        assert (INR j <= INR m) by (apply le_INR; lia).
        pose proof (pos_INR j). pose proof (Rabs_pos T).
        apply (Rmult_le_reg_r (INR m)); [lra |].
        replace (INR j * (Rabs T * / INR m) * INR m) with (INR j * Rabs T) by (field; lra).
        nra. }
      assert (Hloc : (h * h * (x * x) / 2) * (exp ((Rabs (INR j * h + t) + Rabs h) * x)
                       + exp ((Rabs (INR j * h) + Rabs h) * x) * Et) <= K * (h * h)).
      { unfold K. pose proof (Rabs_triang (INR j * h) t).
        assert (E1 : exp ((Rabs (INR j * h + t) + Rabs h) * x) <= exp ((Rabs T + Rabs t + 1) * x)).
        { destruct (Req_dec x 0) as [-> | Hx0]; [rewrite !Rmult_0_r; lra |].
          apply exp_mono. apply Rmult_le_compat_r; lra. }
        assert (E2 : exp ((Rabs (INR j * h) + Rabs h) * x) <= exp ((Rabs T + 1) * x)).
        { destruct (Req_dec x 0) as [-> | Hx0]; [rewrite !Rmult_0_r; lra |].
          apply exp_mono. apply Rmult_le_compat_r; lra. }
        assert (0 <= h * h) by nra. assert (0 <= x * x) by nra.
        assert (E3 : exp ((Rabs (INR j * h) + Rabs h) * x) * Et <= exp ((Rabs T + 1) * x) * Et)
          by (apply Rmult_le_compat_r; auto).
        replace (h * h * (x * x) / 2) with ((x * x / 2) * (h * h)) by field.
        replace (x * x / 2 * (exp ((Rabs T + Rabs t + 1) * x) + exp ((Rabs T + 1) * x) * Et) * (h * h))
          with ((x * x / 2) * (h * h) * (exp ((Rabs T + Rabs t + 1) * x) + exp ((Rabs T + 1) * x) * Et))
          by ring.
        apply Rmult_le_compat_l; [nra | lra]. }
      set (q := 1 + Rabs h * x) in *.
      assert (Hq : 1 <= q) by (unfold q; pose proof (Rabs_pos h); nra).
      pose proof (pow_le q j ltac:(lra)) as Hqj.
      assert (Hqj1 : 1 <= q ^ j) by (apply pow_R1_Rle; exact Hq).
      rewrite S_INR. simpl pow.
      pose proof (mnorm_nonneg n (Dg (INR j * h))). pose proof (pos_INR j).
      assert (0 <= h * h) by nra.
      assert (Hc : q * mnorm n (Dg (INR j * h)) <= q * (INR j * (K * (h * h)) * q ^ j))
        by (apply Rmult_le_compat_l; lra).
      assert (Hk0 : 0 <= K * (h * h)) by (apply Rmult_le_pos; lra).
      assert (Hqq : 1 <= q * q ^ j) by nra.
      assert (Hm1 : K * (h * h) * 1 <= K * (h * h) * (q * q ^ j)) by (apply Rmult_le_compat_l; lra).
      unfold Et in *. apply Rle_trans with (q * (INR j * (K * (h * h)) * q ^ j) + K * (h * h) * (q * q ^ j)); [lra |].
      right. ring. }
  specialize (Hg m (le_n m)).
  replace (INR m * h) with T in Hg by (unfold h; field; lra).
  eapply Rle_trans; [exact Hg |].
  assert (Hpow : (1 + Rabs h * x) ^ m <= exp (Rabs T * x)).
  { eapply Rle_trans.
    - apply pow_incr. split; [pose proof (Rabs_pos h); nra | apply exp_ineq1_le].
    - rewrite exp_pow_INR. unfold h, Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_right (INR m)) by lra.
      right. f_equal. field. lra. }
  replace (INR m * (K * (h * h))) with (K * (T * T) / INR m) by (unfold h; field; lra).
  assert (0 <= K * (T * T) / INR m).
  { apply Rmult_le_pos; [| left; apply Rinv_0_lt_compat; lra]. assert (0 <= T * T) by nra. nra. }
  replace (K * (T * T) * exp (Rabs T * x) / INR m) with (K * (T * T) / INR m * exp (Rabs T * x)) by (field; lra).
  apply Rmult_le_compat_l; auto.
Qed.

End Semigroup.

Theorem expm_add : forall n (X : Square n) s t, WF_Matrix X ->
  expm s X × expm t X = expm (s + t) X.
Proof. intros. apply expm_add_gen. auto. Qed.

(* ================================================================ *)
(* 7. Adjoints and unitarity                                        *)
(* ================================================================ *)

Lemma power_adjoint : forall n (X : Square n) k, WF_Matrix X ->
  (matrix_power X k) † = matrix_power (X †) k.
Proof.
  intros n X k HX. induction k as [| k IH].
  - simpl. apply id_adjoint_eq.
  - simpl. rewrite Mmult_adjoint, IH. apply eq_sym, power_comm. auto with wf_db.
Qed.

Lemma expm_adjoint : forall n (X : Square n) s, WF_Matrix X -> (expm s X) † = expm s (X †).
Proof.
  intros n X s HX.
  apply (mcv_unique n (fun k => (matrix_exp_partial (RtoC s .* X) k) †)); auto with wf_db.
  - apply mcv_adjoint. apply mexp_cv.
  - apply (mcv_ext n (fun k => matrix_exp_partial (RtoC s .* X †) k)); [| apply mexp_cv].
    intros k. induction k as [| k IH].
    + simpl. rewrite !matrix_exp_term_0. symmetry. apply id_adjoint_eq.
    + rewrite !partial_scale_S, Mplus_adjoint, <- IH, Mscale_adj, Cconj_R, power_adjoint by exact HX.
      reflexivity.
Qed.

Definition anti_herm {n} (X : Square n) : Prop := X † = RtoC (-1) .* X.

Lemma expm_neg : forall n (X : Square n) s, expm s (RtoC (-1) .* X) = expm (- s) X.
Proof.
  intros. unfold expm. f_equal. rewrite Mscale_assoc, <- RtoC_mult. f_equal. f_equal. ring.
Qed.

Lemma expm_adjoint_ah : forall n (X : Square n) s, WF_Matrix X -> anti_herm X ->
  (expm s X) † = expm (- s) X.
Proof. intros n X s HX HA. rewrite expm_adjoint, HA by exact HX. apply expm_neg. Qed.

Theorem expm_unitary : forall n (X : Square n) s, WF_Matrix X -> anti_herm X ->
  expm s X × (expm s X) † = I n.
Proof.
  intros. rewrite expm_adjoint_ah, expm_add by auto. rewrite Rplus_opp_r. apply expm_0.
Qed.

Lemma expm_unitary' : forall n (X : Square n) s, WF_Matrix X -> anti_herm X ->
  (expm s X) † × expm s X = I n.
Proof.
  intros. rewrite expm_adjoint_ah, expm_add by auto. rewrite Rplus_opp_l. apply expm_0.
Qed.

Lemma expm_norm_le1 : forall n (X : Square n) s, WF_Matrix X -> anti_herm X ->
  mnorm n (expm s X) <= 1.
Proof.
  intros n X s HX HA. destruct n as [| n'].
  - rewrite mnorm_dim0. lra.
  - rewrite mnorm_unitary; [lra | auto with wf_db | lia | apply expm_unitary; auto].
Qed.

(* multiplying by norm-<=1 matrices on both sides does not increase the norm *)
Lemma mnorm_sandwich : forall n (U M V : Square n),
  mnorm n U <= 1 -> mnorm n V <= 1 -> mnorm n (U × M × V) <= mnorm n M.
Proof.
  intros n U M V HU HV.
  eapply Rle_trans; [apply mnorm_submult |].
  pose proof (mnorm_submult n U M).
  pose proof (mnorm_nonneg n U). pose proof (mnorm_nonneg n M). pose proof (mnorm_nonneg n V).
  pose proof (mnorm_nonneg n (U × M)). nra.
Qed.

Lemma mnorm_I_le1 : forall n, mnorm n (I n) <= 1.
Proof.
  intros n. destruct n as [| n'].
  - rewrite mnorm_dim0. lra.
  - rewrite mnorm_unitary; [lra | auto with wf_db | lia | rewrite id_adjoint_eq, Mmult_1_l; auto with wf_db].
Qed.

(* ================================================================ *)
(* 8. Mean-value inequality by telescoping                          *)
(*    If every step of length h moves f by at most                  *)
(*    h (a + b u + c u^2) + K h^2, then f(T) - f(0) is at most the  *)
(*    integral a T + b T^2/2 + c T^3/3.                              *)
(* ================================================================ *)

Lemma mvi : forall n (f : R -> Square n) (T a b c K : R),
  0 <= T -> 0 <= K ->
  (forall u h, 0 <= u -> 0 < h -> h <= 1 -> u + h <= T ->
     mnorm n (Mminus (f (u + h)) (f u)) <= h * (a + b * u + c * (u * u)) + K * (h * h)) ->
  mnorm n (Mminus (f T) (f 0)) <= a * T + b * (T * T) / 2 + c * (T * T * T) / 3.
Proof.
  intros n f T a b c K HT HK Hstep.
  destruct (Req_dec T 0) as [-> | HT0].
  { rewrite Mminus_self, mnorm_zero. lra. }
  assert (HTp : 0 < T) by lra.
  set (target := a * T + b * (T * T) / 2 + c * (T * T * T) / 3).
  cut (mnorm n (Mminus (f T) (f 0)) - target <= 0); [lra |].
  destruct (exists_nat_ge T) as [m0 Hm0].
  apply (le_inv_nat_le_0 _ (Rabs b * (T * T) + Rabs c * (T * T * T) + K * (T * T)) m0).
  intros m Hm Hmpos.
  assert (HM : 0 < INR m) by (apply lt_0_INR; exact Hmpos).
  assert (HM1 : 1 <= INR m) by (apply (le_INR 1); lia).
  set (h := T / INR m).
  assert (Hh0 : 0 < h) by (unfold h; apply Rdiv_lt_0_compat; lra).
  assert (HTh : T = INR m * h) by (unfold h; field; lra).
  assert (Hh1 : h <= 1).
  { apply le_INR in Hm. apply (Rmult_le_reg_l (INR m)); [lra |]. rewrite <- HTh. lra. }
  set (closed := fun j : R => a * (j * h) + b * (h * h) * (j * (j - 1)) / 2
                              + c * (h * h * h) * ((j - 1) * j * (2 * j - 1)) / 6 + K * (h * h) * j).
  assert (Hc : forall j, (j <= m)%nat -> mnorm n (Mminus (f (INR j * h)) (f 0)) <= closed (INR j)).
  { induction j as [| j IH]; intros Hj.
    - simpl. rewrite Rmult_0_l, Mminus_self, mnorm_zero. unfold closed. right. field.
    - specialize (IH ltac:(lia)).
      replace (INR (S j) * h) with (INR j * h + h) by (rewrite S_INR; ring).
      replace (Mminus (f (INR j * h + h)) (f 0))
        with (Mminus (f (INR j * h + h)) (f (INR j * h)) .+ Mminus (f (INR j * h)) (f 0)) by mring.
      eapply Rle_trans; [apply mnorm_triangle |].
      assert (Hu : 0 <= INR j * h) by (pose proof (pos_INR j); nra).
      assert (Hle : INR j * h + h <= T).
      { rewrite HTh. assert (INR (S j) <= INR m) by (apply le_INR; exact Hj). rewrite S_INR in H. nra. }
      pose proof (Hstep (INR j * h) h Hu Hh0 Hh1 Hle) as Hs.
      replace (closed (INR (S j)))
        with (closed (INR j) + (h * (a + b * (INR j * h) + c * (INR j * h * (INR j * h))) + K * (h * h))).
      + lra.
      + unfold closed. rewrite S_INR. field. }
  specialize (Hc m (le_n m)). rewrite <- HTh in Hc.
  unfold target. rewrite HTh in *.
  set (M := INR m) in *.
  assert (Hcl : closed M - (a * (M * h) + b * (M * h * (M * h)) / 2 + c * (M * h * (M * h) * (M * h)) / 3)
                = - b * (h * h) * M / 2 + c * (h * h * h) * (M * (1 - 3 * M)) / 6 + K * (h * h) * M)
    by (unfold closed; field).
  replace ((Rabs b * (M * h * (M * h)) + Rabs c * (M * h * (M * h) * (M * h)) + K * (M * h * (M * h))) / M)
    with (Rabs b * (h * h) * M + Rabs c * (h * h * h) * (M * M) + K * (h * h) * M) by (field; lra).
  assert (Hb : - b * (h * h) * M / 2 <= Rabs b * (h * h) * M).
  { assert (0 <= h * h * M) by (apply Rmult_le_pos; nra).
    pose proof (Rle_abs (- b)). rewrite Rabs_Ropp in H0. pose proof (Rabs_pos b). nra. }
  assert (Hcc : c * (h * h * h) * (M * (1 - 3 * M)) / 6 <= Rabs c * (h * h * h) * (M * M)).
  { assert (Hw : 0 <= h * h * h * M) by (apply Rmult_le_pos; [| lra]; apply Rmult_le_pos; nra).
    assert (Hca : c * (1 - 3 * M) <= Rabs c * (3 * M - 1)).
    { destruct (Rle_or_lt 0 c).
      - rewrite Rabs_right by lra. nra.
      - rewrite Rabs_left by lra. nra. }
    pose proof (Rabs_pos c).
    assert (Rabs c * (3 * M - 1) <= 6 * (Rabs c * M)) by nra.
    replace (c * (h * h * h) * (M * (1 - 3 * M)) / 6) with ((c * (1 - 3 * M)) * (h * h * h * M) / 6) by field.
    replace (Rabs c * (h * h * h) * (M * M)) with ((Rabs c * M) * (h * h * h * M)) by ring.
    apply (Rmult_le_compat_r (h * h * h * M)) in Hca; [| exact Hw].
    assert (Rabs c * (3 * M - 1) * (h * h * h * M) <= 6 * (Rabs c * M) * (h * h * h * M))
      by (apply Rmult_le_compat_r; [exact Hw | lra]).
    lra. }
  lra.
Qed.

(* ================================================================ *)
(* 9. First-order expansions with explicit remainders               *)
(* ================================================================ *)

Lemma hh_le1 : forall h, Rabs h <= 1 -> h * h <= 1.
Proof.
  intros h Hh. replace (h * h) with (Rabs h * Rabs h) by (rewrite <- Rabs_mult; apply Rabs_right; nra).
  pose proof (Rabs_pos h). nra.
Qed.

Definition fo {n} (P : R -> Square n) (P0 P1 : Square n) (K : R) : Prop :=
  forall h, Rabs h <= 1 -> mnorm n (Mminus (Mminus (P h) P0) (RtoC h .* P1)) <= K * (h * h).

Definition Kmul (p0 p1 q0 q1 K1 K2 : R) : R := p1 * q1 + (p0 + p1) * K2 + K1 * (q0 + q1 + K2).

Lemma Kmul_nonneg : forall p0 p1 q0 q1 K1 K2,
  0 <= p0 -> 0 <= p1 -> 0 <= q0 -> 0 <= q1 -> 0 <= K1 -> 0 <= K2 -> 0 <= Kmul p0 p1 q0 q1 K1 K2.
Proof. intros. unfold Kmul. assert (0 <= p1 * q1) by nra. assert (0 <= (p0 + p1) * K2) by nra.
  assert (0 <= K1 * (q0 + q1 + K2)) by nra. lra. Qed.

Lemma fo_ext : forall n (P P' : R -> Square n) P0 P0' P1 P1' K K',
  fo P P0 P1 K -> (forall h, P h = P' h) -> P0 = P0' -> P1 = P1' -> K <= K' -> fo P' P0' P1' K'.
Proof.
  intros n P P' P0 P0' P1 P1' K K' H HP H0 H1 HK h Hh. rewrite <- HP, <- H0, <- H1.
  eapply Rle_trans; [apply H; exact Hh |]. apply Rmult_le_compat_r; [nra | exact HK].
Qed.

Lemma fo_const : forall n (M : Square n), fo (fun _ => M) M Zero 0.
Proof.
  intros n M h Hh. replace (Mminus (Mminus M M) (RtoC h .* Zero)) with (@Zero n n) by mring.
  rewrite mnorm_zero. lra.
Qed.

Lemma fo_bound : forall n (P : R -> Square n) P0 P1 K h, fo P P0 P1 K -> Rabs h <= 1 ->
  mnorm n (Mminus (P h) P0) <= Rabs h * mnorm n P1 + K * (h * h).
Proof.
  intros n P P0 P1 K h H Hh.
  replace (Mminus (P h) P0) with (Mminus (Mminus (P h) P0) (RtoC h .* P1) .+ RtoC h .* P1) by mring.
  eapply Rle_trans; [apply mnorm_triangle |]. rewrite mnorm_scale. specialize (H h Hh). lra.
Qed.

Lemma fo_minus : forall n (P Q : R -> Square n) P0 P1 Q0 Q1 K1 K2,
  fo P P0 P1 K1 -> fo Q Q0 Q1 K2 ->
  fo (fun h => Mminus (P h) (Q h)) (Mminus P0 Q0) (Mminus P1 Q1) (K1 + K2).
Proof.
  intros n P Q P0 P1 Q0 Q1 K1 K2 HP HQ h Hh.
  replace (Mminus (Mminus (Mminus (P h) (Q h)) (Mminus P0 Q0)) (RtoC h .* Mminus P1 Q1))
    with (Mminus (Mminus (P h) P0) (RtoC h .* P1) .+ RtoC (-1) .* Mminus (Mminus (Q h) Q0) (RtoC h .* Q1))
    by mring.
  eapply Rle_trans; [apply mnorm_triangle |]. rewrite mnorm_scale, Rabs_neg1, Rmult_1_l.
  specialize (HP h Hh). specialize (HQ h Hh). lra.
Qed.

Lemma fo_mult : forall n (P Q : R -> Square n) P0 P1 Q0 Q1 K1 K2 p0 p1 q0 q1,
  0 <= K1 -> 0 <= K2 ->
  mnorm n P0 <= p0 -> mnorm n P1 <= p1 -> mnorm n Q0 <= q0 -> mnorm n Q1 <= q1 ->
  fo P P0 P1 K1 -> fo Q Q0 Q1 K2 ->
  fo (fun h => P h × Q h) (P0 × Q0) (P1 × Q0 .+ P0 × Q1) (Kmul p0 p1 q0 q1 K1 K2).
Proof.
  intros n P Q P0 P1 Q0 Q1 K1 K2 p0 p1 q0 q1 HK1 HK2 Hp0 Hp1 Hq0 Hq1 HP HQ h Hh.
  set (r1 := Mminus (Mminus (P h) P0) (RtoC h .* P1)).
  set (r2 := Mminus (Mminus (Q h) Q0) (RtoC h .* Q1)).
  assert (Heq : Mminus (Mminus (P h × Q h) (P0 × Q0)) (RtoC h .* (P1 × Q0 .+ P0 × Q1))
                = RtoC (h * h) .* (P1 × Q1) .+ P0 × r2 .+ RtoC h .* (P1 × r2) .+ r1 × Q h).
  { unfold r1, r2, Mminus, Mopp.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mscale_mult_dist_l, !Mscale_mult_dist_r.
    remember (P h × Q h) as A1. remember (P0 × Q0) as A2. remember (P1 × Q0) as A3.
    remember (P0 × Q1) as A4. remember (P1 × Q1) as A5. remember (P0 × Q h) as A6.
    remember (P1 × Q h) as A7.
    mring. }
  rewrite Heq.
  pose proof (HP h Hh) as H1. fold r1 in H1. pose proof (HQ h Hh) as H2. fold r2 in H2.
  assert (HQh : mnorm n (Q h) <= q0 + q1 + K2).
  { replace (Q h) with (Q0 .+ RtoC h .* Q1 .+ r2) by (unfold r2; mring).
    eapply Rle_trans; [apply mnorm_triangle |]. eapply Rle_trans; [apply Rplus_le_compat_r, mnorm_triangle |].
    rewrite mnorm_scale. pose proof (mnorm_nonneg n Q1).
    assert (Rabs h * mnorm n Q1 <= q1) by (pose proof (Rabs_pos h); nra).
    assert (h * h <= 1) by (apply hh_le1; exact Hh).
    assert (K2 * (h * h) <= K2) by nra. lra. }
  assert (Hhh : 0 <= h * h) by nra.
  assert (Hh2 : h * h <= 1) by (apply hh_le1; exact Hh).
  (*
  *)
  pose proof (mnorm_nonneg n P0). pose proof (mnorm_nonneg n P1).
  pose proof (mnorm_nonneg n Q0). pose proof (mnorm_nonneg n Q1).
  pose proof (mnorm_nonneg n r1). pose proof (mnorm_nonneg n r2). pose proof (mnorm_nonneg n (Q h)).
  pose proof (Rabs_pos h).
  eapply Rle_trans; [apply mnorm_triangle |].
  eapply Rle_trans; [apply Rplus_le_compat_r, mnorm_triangle |].
  eapply Rle_trans; [apply Rplus_le_compat_r, Rplus_le_compat_r, mnorm_triangle |].
  rewrite !mnorm_scale.
  pose proof (mnorm_submult n P1 Q1). pose proof (mnorm_submult n P0 r2).
  pose proof (mnorm_submult n P1 r2). pose proof (mnorm_submult n r1 (Q h)).
  rewrite (Rabs_right (h * h)) by lra.
  assert (T1 : h * h * mnorm n (P1 × Q1) <= (p1 * q1) * (h * h)).
  { assert (mnorm n P1 * mnorm n Q1 <= p1 * q1) by (apply Rmult_le_compat; lra). nra. }
  assert (T2 : mnorm n (P0 × r2) <= (p0 * K2) * (h * h)).
  { assert (mnorm n P0 * mnorm n r2 <= p0 * (K2 * (h * h))) by (apply Rmult_le_compat; lra). nra. }
  assert (T3 : Rabs h * mnorm n (P1 × r2) <= (p1 * K2) * (h * h)).
  { assert (mnorm n P1 * mnorm n r2 <= p1 * (K2 * (h * h))) by (apply Rmult_le_compat; lra).
    assert (Rabs h * mnorm n (P1 × r2) <= 1 * mnorm n (P1 × r2)) by (apply Rmult_le_compat_r; [apply mnorm_nonneg | exact Hh]).
    assert (0 <= p1 * K2) by nra. nra. }
  assert (T4 : mnorm n (r1 × Q h) <= (K1 * (q0 + q1 + K2)) * (h * h)).
  { assert (mnorm n r1 * mnorm n (Q h) <= (K1 * (h * h)) * (q0 + q1 + K2)) by (apply Rmult_le_compat; lra).
    nra. }
  unfold Kmul. nra.
Qed.

Definition Kexp (z : R) : R := z * z * exp z / 2.

Lemma Kexp_nonneg : forall z, 0 <= Kexp z.
Proof. intros. unfold Kexp. pose proof (exp_pos z). assert (0 <= z * z) by nra. unfold Rdiv.
  apply Rmult_le_pos; [nra | lra]. Qed.

(* exp(c h X) = I + c h X + O(h^2), for |c| <= 1 *)
Lemma fo_expm : forall n (X : Square n) c, WF_Matrix X -> Rabs c <= 1 ->
  fo (fun h => expm (c * h) X) (I n) (RtoC c .* X) (Kexp (mnorm n X)).
Proof.
  intros n X c HX Hc h Hh.
  pose proof (expm_expand n X 0 (c * h) HX) as H.
  rewrite Rplus_0_l, expm_0, Mmult_1_r, Rabs_R0, Rplus_0_l in H by exact HX.
  replace (Mminus (Mminus (expm (c * h) X) (I n)) (RtoC h .* (RtoC c .* X)))
    with (Mminus (Mminus (expm (c * h) X) (I n)) (RtoC (c * h) .* X)).
  2: { rewrite Mscale_assoc, <- RtoC_mult, Rmult_comm. reflexivity. }
  eapply Rle_trans; [exact H |].
  set (x := mnorm n X). assert (Hx : 0 <= x) by apply mnorm_nonneg.
  rewrite Rabs_mult.
  assert (Hch : Rabs c * Rabs h <= 1) by (pose proof (Rabs_pos c); pose proof (Rabs_pos h); nra).
  assert (He : exp (Rabs c * Rabs h * x) <= exp x) by (apply exp_mono; nra).
  assert (Hc2 : c * h * (c * h) <= h * h).
  { replace (c * h * (c * h)) with ((c * c) * (h * h)) by ring.
    assert (c * c <= 1).
    { replace (c * c) with (Rabs c * Rabs c) by (rewrite <- Rabs_mult; apply Rabs_right; nra).
      pose proof (Rabs_pos c). nra. }
    assert (0 <= h * h) by nra. nra. }
  unfold Kexp. fold x.
  assert (0 <= x * x) by nra. pose proof (exp_pos (Rabs c * Rabs h * x)).
  assert (0 <= c * h * (c * h)) by nra.
  replace (c * h * (c * h) * (x * x) / 2 * exp (Rabs c * Rabs h * x))
    with ((c * h * (c * h)) * ((x * x) / 2 * exp (Rabs c * Rabs h * x))) by field.
  replace (x * x * exp x / 2 * (h * h)) with ((h * h) * ((x * x) / 2 * exp x)) by field.
  apply Rmult_le_compat; try lra.
  - apply Rmult_le_pos; [unfold Rdiv; apply Rmult_le_pos; lra | lra].
  - apply Rmult_le_compat_l; [unfold Rdiv; apply Rmult_le_pos; lra | exact He].
Qed.

(* ================================================================ *)
(* 10. Conjugation and the first-order Trotter bound                *)
(* ================================================================ *)

Definition cm {n} (A B : Square n) : Square n := Mminus (A × B) (B × A).

Lemma WF_cm : forall n (A B : Square n), WF_Matrix A -> WF_Matrix B -> WF_Matrix (cm A B).
Proof. intros. unfold cm, Mminus, Mopp. auto with wf_db. Qed.
Global Hint Resolve WF_cm : wf_db.

Lemma expm_split : forall n (X : Square n) u h, WF_Matrix X -> expm (u + h) X = expm u X × expm h X.
Proof. intros. rewrite expm_add; auto. Qed.

Lemma expm_inv : forall n (X : Square n) s, WF_Matrix X -> expm (- s) X × expm s X = I n.
Proof. intros. rewrite expm_add, Rplus_opp_l by auto. apply expm_0. Qed.

Lemma expm_inv' : forall n (X : Square n) s, WF_Matrix X -> expm s X × expm (- s) X = I n.
Proof. intros. rewrite expm_add, Rplus_opp_r by auto. apply expm_0. Qed.

Lemma anti_herm_neg : forall n (X : Square n), anti_herm X -> anti_herm (RtoC (-1) .* X).
Proof.
  intros n X H. unfold anti_herm in *. rewrite Mscale_adj, H, Cconj_R. reflexivity.
Qed.

Lemma anti_herm_plus : forall n (X Y : Square n), anti_herm X -> anti_herm Y -> anti_herm (X .+ Y).
Proof. intros n X Y HX HY. unfold anti_herm in *. rewrite Mplus_adjoint, HX, HY. mring. Qed.

Lemma anti_herm_scale : forall n (X : Square n) (c : R), anti_herm X -> anti_herm (RtoC c .* X).
Proof. intros n X c H. unfold anti_herm in *. rewrite Mscale_adj, H, Cconj_R. mring. Qed.

Lemma mnorm_scale_le : forall n (c : R) (A : Square n) a, Rabs c <= 1 -> mnorm n A <= a ->
  mnorm n (RtoC c .* A) <= a.
Proof. intros. rewrite mnorm_scale. pose proof (Rabs_pos c). pose proof (mnorm_nonneg n A). nra. Qed.

Lemma mnorm_Zero_le : forall n, mnorm n (@Zero n n) <= 0.
Proof. intros. rewrite mnorm_zero. lra. Qed.

Lemma mnorm_mult_le : forall n (A B : Square n) a b,
  mnorm n A <= a -> mnorm n B <= b -> mnorm n (A × B) <= a * b.
Proof.
  intros. eapply Rle_trans; [apply mnorm_submult |].
  pose proof (mnorm_nonneg n A). pose proof (mnorm_nonneg n B). apply Rmult_le_compat; lra.
Qed.

Lemma mnorm_plus_le : forall n (A B : Square n) a b,
  mnorm n A <= a -> mnorm n B <= b -> mnorm n (A .+ B) <= a + b.
Proof. intros. eapply Rle_trans; [apply mnorm_triangle | lra]. Qed.

Lemma mnorm_Mminus_le : forall n (A B : Square n) a b,
  mnorm n A <= a -> mnorm n B <= b -> mnorm n (Mminus A B) <= a + b.
Proof.
  intros. unfold Mminus, Mopp. eapply Rle_trans; [apply mnorm_triangle |].
  rewrite mnorm_cscale, Cmod_opp, Cmod_1. lra.
Qed.

Ltac norm_bounds :=
  repeat first
    [ apply mnorm_mult_le | apply mnorm_plus_le | apply mnorm_Mminus_le
    | apply mnorm_I_le1 | apply mnorm_Zero_le | apply Rle_refl ].

(* exp(c h Y) V exp(d h X), V fixed with |V| <= 1 *)
Lemma fo_exp2 : forall n (X Y V : Square n) c d,
  WF_Matrix X -> WF_Matrix Y -> WF_Matrix V -> Rabs c <= 1 -> Rabs d <= 1 -> mnorm n V <= 1 ->
  fo (fun h => expm (c * h) Y × V × expm (d * h) X) V
     (RtoC c .* (Y × V) .+ RtoC d .* (V × X))
     (Kmul 1 (mnorm n Y) 1 (mnorm n X) (Kmul 1 (mnorm n Y) 1 0 (Kexp (mnorm n Y)) 0) (Kexp (mnorm n X))).
Proof.
  intros n X Y V c d HX HY HV Hc Hd HVn.
  set (x := mnorm n X). set (y := mnorm n Y).
  assert (Hx : 0 <= x) by apply mnorm_nonneg. assert (Hy : 0 <= y) by apply mnorm_nonneg.
  assert (F1 : fo (fun h => expm (c * h) Y) (I n) (RtoC c .* Y) (Kexp y)) by (apply fo_expm; auto).
  assert (F12 : fo (fun h => expm (c * h) Y × V) (I n × V) (RtoC c .* Y × V .+ I n × Zero)
                   (Kmul 1 y 1 0 (Kexp y) 0)).
  { apply fo_mult; [apply Kexp_nonneg | lra | apply mnorm_I_le1 | apply mnorm_scale_le; [exact Hc | unfold y; lra]
                   | exact HVn | apply mnorm_Zero_le | exact F1 | apply fo_const]. }
  assert (F3 : fo (fun h => expm (d * h) X) (I n) (RtoC d .* X) (Kexp x)) by (apply fo_expm; auto).
  assert (F : fo (fun h => expm (c * h) Y × V × expm (d * h) X) (I n × V × I n)
                 ((RtoC c .* Y × V .+ I n × Zero) × I n .+ (I n × V) × (RtoC d .* X))
                 (Kmul 1 y 1 x (Kmul 1 y 1 0 (Kexp y) 0) (Kexp x))).
  { apply fo_mult.
    - apply Kmul_nonneg; try lra; apply Kexp_nonneg.
    - apply Kexp_nonneg.
    - rewrite Mmult_1_l by exact HV. exact HVn.
    - rewrite Mmult_0_r, Mplus_0_r. replace y with (y * 1) by ring.
      apply mnorm_mult_le; [apply mnorm_scale_le; [exact Hc | unfold y; lra] | exact HVn].
    - apply mnorm_I_le1.
    - apply mnorm_scale_le; [exact Hd | unfold x; lra].
    - exact F12.
    - exact F3. }
  eapply fo_ext; [exact F | | | | lra].
  - intros h. reflexivity.
  - rewrite Mmult_1_l, Mmult_1_r by auto with wf_db. reflexivity.
  - rewrite Mmult_0_r, Mplus_0_r, Mmult_1_l, Mmult_1_r by auto with wf_db.
    rewrite !Mscale_mult_dist_l, !Mscale_mult_dist_r. reflexivity.
Qed.

(* exp(c h X) C exp(-c h X) = C + c h [X, C] + O(h^2) *)
Lemma fo_conj : forall n (X C : Square n) c,
  WF_Matrix X -> WF_Matrix C -> Rabs c <= 1 -> mnorm n C <= 1 ->
  fo (fun h => expm (c * h) X × C × expm (- (c * h)) X) C (RtoC c .* cm X C)
     (Kmul 1 (mnorm n X) 1 (mnorm n X) (Kmul 1 (mnorm n X) 1 0 (Kexp (mnorm n X)) 0) (Kexp (mnorm n X))).
Proof.
  intros n X C c HX HC Hc HCn.
  eapply fo_ext; [apply (fo_exp2 n X X C c (- c)); auto; rewrite Rabs_Ropp; exact Hc | | | |].
  - intros h. cbv beta. rewrite <- Ropp_mult_distr_l. reflexivity.
  - reflexivity.
  - unfold cm. prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
  - lra.
Qed.

(* |exp(sX) C exp(-sX) - C| <= |s| |[X, C]|; C scaled to norm <= 1 inside the proof *)
Lemma conj1_pos_unit : forall n (X C : Square n) s,
  WF_Matrix X -> anti_herm X -> WF_Matrix C -> mnorm n C <= 1 -> 0 <= s ->
  mnorm n (Mminus (expm s X × C × expm (- s) X) C) <= s * mnorm n (cm X C).
Proof.
  intros n X C s HX HA HC HCn Hs.
  set (K := Kmul 1 (mnorm n X) 1 (mnorm n X) (Kmul 1 (mnorm n X) 1 0 (Kexp (mnorm n X)) 0) (Kexp (mnorm n X))).
  pose proof (fo_conj n X C 1 HX HC ltac:(rewrite Rabs_R1; lra) HCn) as F. fold K in F.
  pose proof (mnorm_nonneg n X).
  assert (HK : 0 <= K) by (unfold K; repeat apply Kmul_nonneg; try lra; apply Kexp_nonneg).
  set (f := fun u => expm u X × C × expm (- u) X).
  assert (Hf0 : f 0 = C) by (unfold f; rewrite Ropp_0, expm_0, Mmult_1_l, Mmult_1_r by auto with wf_db; reflexivity).
  pose proof (mvi n f s (mnorm n (cm X C)) 0 0 K Hs HK) as Hm.
  rewrite Hf0 in Hm. unfold f in Hm.
  replace (mnorm n (cm X C) * s + 0 * (s * s) / 2 + 0 * (s * s * s) / 3) with (s * mnorm n (cm X C)) in Hm by field.
  apply Hm. intros u h Hu Hh0 Hh1 Hle.
  assert (Heq : Mminus (f (u + h)) (f u)
                = expm u X × Mminus (expm (1 * h) X × C × expm (- (1 * h)) X) C × expm (- u) X).
  { unfold f. rewrite Rmult_1_l. replace (- (u + h)) with (- h + - u) by ring.
    rewrite expm_split, (expm_split n X (- h) (- u)) by exact HX.
    unfold Mminus, Mopp.
    mdist.
    reflexivity. }
  unfold f in Heq. cbv beta in Heq. rewrite Heq.
  eapply Rle_trans; [apply mnorm_sandwich; apply expm_norm_le1; auto |].
  assert (Hh : Rabs h <= 1) by (rewrite Rabs_right; lra).
  pose proof (fo_bound _ _ _ _ _ h F Hh) as B.
  rewrite mnorm_scale, Rabs_R1, Rmult_1_l, Rabs_right in B by lra.
  replace (h * (mnorm n (cm X C) + 0 * u + 0 * (u * u)) + K * (h * h))
    with (h * mnorm n (cm X C) + K * (h * h)) by ring.
  repeat rewrite Rmult_1_l in *. exact B.
Qed.

Lemma cm_scale_r : forall n (X C : Square n) (c : R), cm X (RtoC c .* C) = RtoC c .* cm X C.
Proof.
  intros. unfold cm. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r.
  prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
Qed.

Lemma cm_neg_l : forall n (X C : Square n), cm (RtoC (-1) .* X) C = RtoC (-1) .* cm X C.
Proof.
  intros. unfold cm. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r.
  prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
Qed.

Lemma conj1_pos : forall n (X C : Square n) s,
  WF_Matrix X -> anti_herm X -> WF_Matrix C -> 0 <= s ->
  mnorm n (Mminus (expm s X × C × expm (- s) X) C) <= s * mnorm n (cm X C).
Proof.
  intros n X C s HX HA HC Hs.
  set (k := mnorm n C + 1).
  assert (Hk : 0 < k) by (unfold k; pose proof (mnorm_nonneg n C); lra).
  pose proof (conj1_pos_unit n X (RtoC (/ k) .* C) s HX HA ltac:(auto with wf_db)) as H.
  rewrite mnorm_scale, Rabs_right in H by (apply Rle_ge; left; apply Rinv_0_lt_compat; lra).
  assert (Hc : / k * mnorm n C <= 1).
  { pose proof (mnorm_nonneg n C). assert (Hk1 : mnorm n C <= k) by (unfold k; lra).
    apply (Rmult_le_reg_l k); [lra |].
    rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l, Rmult_1_r by lra. exact Hk1. }
  specialize (H Hc Hs).
  rewrite cm_scale_r, mnorm_scale, Rabs_right in H by (apply Rle_ge; left; apply Rinv_0_lt_compat; lra).
  replace (Mminus (expm s X × (RtoC (/ k) .* C) × expm (- s) X) (RtoC (/ k) .* C))
    with (RtoC (/ k) .* Mminus (expm s X × C × expm (- s) X) C) in H.
  2: { rewrite Mscale_mult_dist_r, Mscale_mult_dist_l. prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring. }
  rewrite mnorm_scale, Rabs_right in H by (apply Rle_ge; left; apply Rinv_0_lt_compat; lra).
  apply (Rmult_le_reg_l (/ k)); [apply Rinv_0_lt_compat; lra |]. lra.
Qed.

Theorem conj1 : forall n (X C : Square n) s,
  WF_Matrix X -> anti_herm X -> WF_Matrix C ->
  mnorm n (Mminus (expm s X × C × expm (- s) X) C) <= Rabs s * mnorm n (cm X C).
Proof.
  intros n X C s HX HA HC.
  destruct (Rle_or_lt 0 s) as [Hs | Hs].
  - rewrite Rabs_right by lra. apply conj1_pos; auto.
  - rewrite Rabs_left by lra.
    pose proof (conj1_pos n (RtoC (-1) .* X) C (- s) ltac:(auto with wf_db) (anti_herm_neg n X HA) HC ltac:(lra)) as H.
    rewrite !expm_neg, Ropp_involutive, cm_neg_l, mnorm_scale, Rabs_neg1, Rmult_1_l in H.
    exact H.
Qed.

(* first-order Trotter error for anti-Hermitian generators *)
Section Trotter1.
Variable n : nat.
Variables X Y : Square n.
Hypotheses (HX : WF_Matrix X) (HY : WF_Matrix Y) (AX : anti_herm X) (AY : anti_herm Y).

Let H := X .+ Y.
Let WFH : WF_Matrix H. Proof. unfold H. auto with wf_db. Qed.
Let AH : anti_herm H. Proof. apply anti_herm_plus; auto. Qed.

Let K1 := Kmul 1 (mnorm n Y) 1 (mnorm n X) (Kmul 1 (mnorm n Y) 1 0 (Kexp (mnorm n Y)) 0) (Kexp (mnorm n X)).
Let K2 := Kmul 1 (mnorm n H) 1 (mnorm n (@Zero n n)) (Kmul 1 (mnorm n H) 1 0 (Kexp (mnorm n H)) 0) (Kexp (mnorm n (@Zero n n))).

Lemma trotter1_local : forall V h, WF_Matrix V -> mnorm n V <= 1 -> Rabs h <= 1 ->
  mnorm n (Mminus (expm h Y × V × expm h X) (expm h H × V))
  <= Rabs h * mnorm n (Mminus (V × X) (X × V)) + (K1 + K2) * (h * h).
Proof.
  intros V h HV HVn Hh.
  pose proof (fo_exp2 n X Y V 1 1 HX HY HV ltac:(rewrite Rabs_R1; lra) ltac:(rewrite Rabs_R1; lra) HVn) as F1.
  pose proof (fo_exp2 n Zero H V 1 0 ltac:(auto with wf_db) WFH HV ltac:(rewrite Rabs_R1; lra)
                ltac:(rewrite Rabs_R0; lra) HVn) as F2.
  pose proof (fo_minus _ _ _ _ _ _ _ _ _ F1 F2) as F. fold K1 K2 in F.
  pose proof (fo_bound _ _ _ _ _ h F Hh) as B.
  cbv beta in B. repeat rewrite Rmult_1_l in B. repeat rewrite Rmult_0_l in B. rewrite expm_0 in B.
  rewrite Mmult_1_r in B by auto with wf_db. rewrite Mminus_self in B.
  replace (Mminus (Mminus (expm h Y × V × expm h X) (expm h H × V)) Zero)
    with (Mminus (expm h Y × V × expm h X) (expm h H × V)) in B by mring.
  replace (Mminus (RtoC 1 .* (Y × V) .+ RtoC 1 .* (V × X)) (RtoC 1 .* (H × V) .+ RtoC 0 .* (V × Zero)))
    with (Mminus (V × X) (X × V)) in B.
  - exact B.
  - unfold H. rewrite Mmult_plus_distr_r. prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
Qed.

Lemma trotter1_pos : forall t, 0 <= t ->
  mnorm n (Mminus (expm t Y × expm t X) (expm t H)) <= t * t / 2 * mnorm n (cm Y X).
Proof.
  intros t Ht.
  assert (HK : 0 <= K1 + K2).
  { pose proof (mnorm_nonneg n X). pose proof (mnorm_nonneg n Y). pose proof (mnorm_nonneg n H).
    pose proof (mnorm_nonneg n (@Zero n n)).
    unfold K1, K2. apply Rplus_le_le_0_compat; repeat apply Kmul_nonneg; try lra; apply Kexp_nonneg. }
  set (f := fun u => expm (t - u) H × expm u Y × expm u X).
  pose proof (mvi n f t 0 (mnorm n (cm Y X)) 0 (K1 + K2) Ht HK) as Hm.
  unfold f in Hm. rewrite Rminus_diag_eq, Rminus_0_r, !expm_0, Mmult_1_l, !Mmult_1_r in Hm by auto with wf_db.
  replace (0 * t + mnorm n (cm Y X) * (t * t) / 2 + 0 * (t * t * t) / 3) with (t * t / 2 * mnorm n (cm Y X)) in Hm
    by field.
  apply Hm. intros u h Hu Hh0 Hh1 Hle.
  set (W := expm (t - (u + h)) H). set (V := expm u Y).
  assert (Heq : Mminus (W × expm (u + h) Y × expm (u + h) X)
                       (expm (t - u) H × V × expm u X)
                = W × Mminus (expm h Y × V × expm h X) (expm h H × V) × expm u X).
  { unfold W, V. replace (u + h) with (h + u) by ring. replace (t - u) with (t - (h + u) + h) by ring.
    rewrite (expm_split n Y h u), (expm_split n X h u), (expm_split n H (t - (h + u)) h) by auto.
    unfold Mminus, Mopp.
    mdist.
    reflexivity. }
  rewrite Heq.
  eapply Rle_trans; [apply mnorm_sandwich; [unfold W | ]; apply expm_norm_le1; auto |].
  assert (HVn : mnorm n V <= 1) by (apply expm_norm_le1; auto).
  eapply Rle_trans; [apply trotter1_local; [unfold V; auto with wf_db | exact HVn | rewrite Rabs_right; lra] |].
  (* |V X - X V| <= u |[Y, X]| *)
  assert (Hc : mnorm n (Mminus (V × X) (X × V)) <= u * mnorm n (cm Y X)).
  { replace (Mminus (V × X) (X × V)) with (Mminus (V × X × expm (- u) Y) X × V).
    - eapply Rle_trans; [apply mnorm_submult |].
      pose proof (conj1_pos n Y X u HY AY HX Hu) as C. fold V in C.
      pose proof (mnorm_nonneg n (Mminus (V × X × expm (- u) Y) X)).
      apply Rle_trans with (mnorm n (Mminus (V × X × expm (- u) Y) X) * 1); [apply Rmult_le_compat_l; auto | lra].
    - unfold Mminus, Mopp. rewrite Mmult_plus_distr_r, Mscale_mult_dist_l, !Mmult_assoc.
      unfold V. rewrite expm_inv, Mmult_1_r by auto with wf_db. reflexivity. }
  rewrite Rabs_right by lra.
  replace (h * (0 + mnorm n (cm Y X) * u + 0 * (u * u)) + (K1 + K2) * (h * h))
    with (h * (u * mnorm n (cm Y X)) + (K1 + K2) * (h * h)) by ring.
  apply Rplus_le_compat_r. apply Rmult_le_compat_l; lra.
Qed.

End Trotter1.

Theorem trotter1 : forall n (X Y : Square n) t,
  WF_Matrix X -> WF_Matrix Y -> anti_herm X -> anti_herm Y ->
  mnorm n (Mminus (expm t Y × expm t X) (expm t (X .+ Y))) <= t * t / 2 * mnorm n (cm Y X).
Proof.
  intros n X Y t HX HY AX AY.
  destruct (Rle_or_lt 0 t) as [Ht | Ht].
  - apply trotter1_pos; auto.
  - pose proof (trotter1_pos n (RtoC (-1) .* X) (RtoC (-1) .* Y) ltac:(auto with wf_db) ltac:(auto with wf_db)
                  (anti_herm_neg n X AX) (anti_herm_neg n Y AY) (- t) ltac:(lra)) as H.
    replace (RtoC (-1) .* X .+ RtoC (-1) .* Y) with (RtoC (-1) .* (X .+ Y)) in H by mring.
    rewrite !expm_neg, Ropp_involutive in H.
    replace (cm (RtoC (-1) .* Y) (RtoC (-1) .* X)) with (cm Y X) in H.
    + replace (- t * - t) with (t * t) in H by ring. exact H.
    + unfold cm. rewrite !Mscale_mult_dist_l, !Mscale_mult_dist_r.
      prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
Qed.

(* ================================================================ *)
(* 11. Second-order (Strang) Trotter bound                          *)
(* ================================================================ *)

Lemma fo_scale : forall n (P : R -> Square n) P0 P1 K (k : R), 0 <= k ->
  fo P P0 P1 K -> fo (fun h => RtoC k .* P h) (RtoC k .* P0) (RtoC k .* P1) (k * K).
Proof.
  intros n P P0 P1 K k Hk F h Hh.
  replace (Mminus (Mminus (RtoC k .* P h) (RtoC k .* P0)) (RtoC h .* (RtoC k .* P1)))
    with (RtoC k .* Mminus (Mminus (P h) P0) (RtoC h .* P1)) by mring.
  rewrite mnorm_scale, Rabs_right by lra. specialize (F h Hh).
  rewrite Rmult_assoc. apply Rmult_le_compat_l; lra.
Qed.

Definition Kconj (x : R) : R := Kmul 1 x 1 x (Kmul 1 x 1 0 (Kexp x) 0) (Kexp x).

Lemma Kconj_nonneg : forall x, 0 <= x -> 0 <= Kconj x.
Proof. intros. unfold Kconj. repeat apply Kmul_nonneg; try lra; apply Kexp_nonneg. Qed.

(* the conjugation expansion for any C, constant scaled by |C| + 1 *)
Lemma fo_conj_gen : forall n (X C : Square n) c,
  WF_Matrix X -> WF_Matrix C -> Rabs c <= 1 ->
  fo (fun h => expm (c * h) X × C × expm (- (c * h)) X) C (RtoC c .* cm X C)
     ((mnorm n C + 1) * Kconj (mnorm n X)).
Proof.
  intros n X C c HX HC Hc.
  set (k := mnorm n C + 1).
  assert (Hk : 0 < k) by (unfold k; pose proof (mnorm_nonneg n C); lra).
  assert (Hn : mnorm n (RtoC (/ k) .* C) <= 1).
  { rewrite mnorm_scale, Rabs_right by (apply Rle_ge; left; apply Rinv_0_lt_compat; lra).
    pose proof (mnorm_nonneg n C). assert (Hk1 : mnorm n C <= k) by (unfold k; lra).
    apply (Rmult_le_reg_l k); [lra |].
    rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l, Rmult_1_r by lra. exact Hk1. }
  pose proof (fo_conj n X (RtoC (/ k) .* C) c HX ltac:(auto with wf_db) Hc Hn) as F.
  pose proof (fo_scale _ _ _ _ _ k ltac:(lra) F) as F2.
  eapply fo_ext; [exact F2 | | | | unfold Kconj; lra].
  - intros h. cbv beta. rewrite Mscale_mult_dist_r, Mscale_mult_dist_l, Mscale_assoc, <- RtoC_mult, Rinv_r by lra.
    rewrite Mscale_1_l. reflexivity.
  - rewrite Mscale_assoc, <- RtoC_mult, Rinv_r, Mscale_1_l by lra. reflexivity.
  - rewrite cm_scale_r, !Mscale_assoc, <- !RtoC_mult. f_equal. f_equal. field. lra.
Qed.

Lemma expm_cancel_l : forall n (X Z : Square n) s, WF_Matrix X -> WF_Matrix Z ->
  expm (- s) X × (expm s X × Z) = Z.
Proof. intros. rewrite <- Mmult_assoc, expm_inv, Mmult_1_l; auto. Qed.

Section Strang.
Variable n : nat.
Variables X Y : Square n.
Hypotheses (HX : WF_Matrix X) (HY : WF_Matrix Y) (AX : anti_herm X) (AY : anti_herm Y).

Let H := X .+ Y.
Let WFH : WF_Matrix H. Proof. unfold H. auto with wf_db. Qed.
Let AH : anti_herm H. Proof. apply anti_herm_plus; auto. Qed.
Let Xh := RtoC (/ 2) .* X.
Let WFXh : WF_Matrix Xh. Proof. unfold Xh. auto with wf_db. Qed.
Let C := cm X Y.
Let alpha := mnorm n (cm X C).
Let beta := mnorm n (cm Y C).

Let ex (s : R) := expm s X.
Let ey (s : R) := expm s Y.

Definition psi (tau u : R) : Square n :=
  ex (/ 2 * u) × Y × ex (- (/ 2 * u)) .+ ex (/ 2 * tau) × (ey u × Xh × ey (- u)) × ex (- (/ 2 * tau)).

Definition Dpsi (tau u : R) : Square n :=
  ex (/ 2 * u) × (RtoC (/ 2) .* C) × ex (- (/ 2 * u))
  .+ ex (/ 2 * tau) × (ey u × (RtoC 1 .* cm Y Xh) × ey (- u)) × ex (- (/ 2 * tau)).

Let KP := (mnorm n Y + 1) * Kconj (mnorm n X).
Let KQ := (mnorm n Xh + 1) * Kconj (mnorm n Y).

Lemma ex_norm : forall s, mnorm n (ex s) <= 1.
Proof. intros. apply expm_norm_le1; auto. Qed.
Lemma ey_norm : forall s, mnorm n (ey s) <= 1.
Proof. intros. apply expm_norm_le1; auto. Qed.

Lemma psi_local : forall tau u h, Rabs h <= 1 ->
  mnorm n (Mminus (Mminus (psi tau (u + h)) (psi tau u)) (RtoC h .* Dpsi tau u)) <= (KP + KQ) * (h * h).
Proof.
  intros tau u h Hh.
  pose proof (fo_conj_gen n X Y (/ 2) HX HY ltac:(rewrite Rabs_right; lra)) as FP. fold KP in FP.
  pose proof (fo_conj_gen n Y Xh 1 HY WFXh ltac:(rewrite Rabs_R1; lra)) as FQ. fold KQ in FQ.
  specialize (FP h Hh). specialize (FQ h Hh). cbv beta in FP, FQ.
  rewrite Rmult_1_l in FQ.
  set (rP := Mminus (Mminus (expm (/ 2 * h) X × Y × expm (- (/ 2 * h)) X) Y) (RtoC h .* (RtoC (/ 2) .* C))) in FP.
  set (rQ := Mminus (Mminus (expm h Y × Xh × expm (- h) Y) Xh) (RtoC h .* (RtoC 1 .* cm Y Xh))) in FQ.
  assert (Heq : Mminus (Mminus (psi tau (u + h)) (psi tau u)) (RtoC h .* Dpsi tau u)
                = ex (/ 2 * u) × rP × ex (- (/ 2 * u))
                  .+ (ex (/ 2 * tau) × ey u) × rQ × (ey (- u) × ex (- (/ 2 * tau)))).
  { unfold psi, Dpsi, rP, rQ, ex, ey.
    replace (/ 2 * (u + h)) with (/ 2 * u + / 2 * h) by ring.
    replace (- (/ 2 * u + / 2 * h)) with (- (/ 2 * h) + - (/ 2 * u)) by ring.
    replace (- (u + h)) with (- h + - u) by ring.
    rewrite (expm_split n X (/ 2 * u) (/ 2 * h)), (expm_split n X (- (/ 2 * h)) (- (/ 2 * u))),
      (expm_split n Y u h), (expm_split n Y (- h) (- u)) by auto.
    unfold Mminus, Mopp. mdist.
    remember (expm (/ 2 * u) X) as A1. remember (expm (/ 2 * h) X) as A2.
    remember (expm (- (/ 2 * h)) X) as A3. remember (expm (- (/ 2 * u)) X) as A4.
    remember (expm (/ 2 * tau) X) as A5. remember (expm u Y) as A6. remember (expm h Y) as A7.
    remember (expm (- h) Y) as A8. remember (expm (- u) Y) as A9. remember (expm (- (/ 2 * tau)) X) as A10.
    mring. }
  rewrite Heq. eapply Rle_trans; [apply mnorm_triangle |].
  rewrite Rmult_plus_distr_r. apply Rplus_le_compat.
  - eapply Rle_trans; [apply mnorm_sandwich; apply ex_norm | exact FP].
  - eapply Rle_trans; [apply mnorm_sandwich | exact FQ].
    + replace 1 with (1 * 1) by ring. apply mnorm_mult_le; [apply ex_norm | apply ey_norm].
    + replace 1 with (1 * 1) by ring. apply mnorm_mult_le; [apply ey_norm | apply ex_norm].
Qed.

Lemma cm_Y_Xh : cm Y Xh = RtoC (- / 2) .* C.
Proof.
  unfold cm, Xh, C. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r.
  prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
Qed.

Lemma Dpsi_bound : forall tau u, 0 <= u -> u <= tau ->
  mnorm n (Dpsi tau u) <= / 2 * (/ 2 * (tau - u) * alpha + u * beta).
Proof.
  intros tau u Hu Hut.
  set (s := / 2 * tau + - (/ 2 * u)).
  set (Z0 := ey u × C × ey (- u)).
  assert (WFC : WF_Matrix C) by (unfold C; auto with wf_db).
  assert (Heq : Dpsi tau u
                = RtoC (/ 2) .* (ex (/ 2 * u) × Mminus C (expm s X × Z0 × expm (- s) X) × ex (- (/ 2 * u)))).
  { unfold Dpsi. rewrite cm_Y_Xh.
    assert (E1 : ex (/ 2 * u) × expm s X = ex (/ 2 * tau)).
    { unfold ex, s. rewrite expm_add by exact HX. f_equal. ring. }
    assert (E2 : expm (- s) X × ex (- (/ 2 * u)) = ex (- (/ 2 * tau))).
    { unfold ex, s. rewrite expm_add by exact HX. f_equal. ring. }
    rewrite <- E1, <- E2. unfold Z0, Mminus, Mopp. mdist.
    remember (ex (/ 2 * u)) as A1. remember (expm s X) as A2. remember (ey u) as A3.
    remember (ey (- u)) as A4. remember (expm (- s) X) as A5. remember (ex (- (/ 2 * u))) as A6.
    mring. }
  rewrite Heq, mnorm_scale, Rabs_right by lra.
  apply Rmult_le_compat_l; [lra |].
  eapply Rle_trans; [apply mnorm_sandwich; apply ex_norm |].
  replace (Mminus C (expm s X × Z0 × expm (- s) X))
    with (Mminus C (expm s X × C × expm (- s) X) .+ expm s X × Mminus C Z0 × expm (- s) X).
  2: { unfold Mminus, Mopp. mdist. remember (expm s X) as A1. remember (expm (- s) X) as A2. mring. }
  eapply Rle_trans; [apply mnorm_triangle |].
  apply Rplus_le_compat.
  - rewrite mnorm_Mminus_sym. eapply Rle_trans; [apply conj1; auto |].
    unfold alpha. rewrite Rabs_right by (unfold s; lra). right. unfold s. ring.
  - eapply Rle_trans; [apply mnorm_sandwich; apply expm_norm_le1; auto |].
    rewrite mnorm_Mminus_sym. unfold Z0, ey. eapply Rle_trans; [apply conj1; auto |].
    unfold beta. rewrite Rabs_right by lra. lra.
Qed.

Lemma E_bound : forall tau, 0 <= tau ->
  mnorm n (Mminus (psi tau tau) (psi tau 0)) <= tau * tau * (alpha / 8 + beta / 4).
Proof.
  intros tau Ht.
  assert (HK : 0 <= KP + KQ).
  { unfold KP, KQ. pose proof (mnorm_nonneg n X). pose proof (mnorm_nonneg n Y). pose proof (mnorm_nonneg n Xh).
    pose proof (Kconj_nonneg _ (mnorm_nonneg n X)). pose proof (Kconj_nonneg _ (mnorm_nonneg n Y)). nra. }
  pose proof (mvi n (psi tau) tau (tau * alpha / 4) (beta / 2 - alpha / 4) 0 (KP + KQ) Ht HK) as Hm.
  replace (tau * tau * (alpha / 8 + beta / 4))
    with (tau * alpha / 4 * tau + (beta / 2 - alpha / 4) * (tau * tau) / 2 + 0 * (tau * tau * tau) / 3) by field.
  apply Hm. intros u h Hu Hh0 Hh1 Hle.
  pose proof (psi_local tau u h ltac:(rewrite Rabs_right; lra)) as L.
  replace (Mminus (psi tau (u + h)) (psi tau u))
    with (Mminus (Mminus (psi tau (u + h)) (psi tau u)) (RtoC h .* Dpsi tau u) .+ RtoC h .* Dpsi tau u) by mring.
  eapply Rle_trans; [apply mnorm_triangle |].
  rewrite mnorm_scale, Rabs_right by lra.
  pose proof (Dpsi_bound tau u Hu ltac:(lra)) as D.
  assert (h * mnorm n (Dpsi tau u) <= h * (tau * alpha / 4 + (beta / 2 - alpha / 4) * u + 0 * (u * u))).
  { apply Rmult_le_compat_l; [lra |]. eapply Rle_trans; [exact D | right; field]. }
  lra.
Qed.

Definition Sst (tau : R) : Square n := ex (/ 2 * tau) × (ey tau × ex (/ 2 * tau)).

Lemma Sst_norm : forall tau, mnorm n (Sst tau) <= 1.
Proof.
  intros. unfold Sst. replace 1 with (1 * (1 * 1)) by ring.
  apply mnorm_mult_le; [apply ex_norm |]. apply mnorm_mult_le; [apply ey_norm | apply ex_norm].
Qed.

Lemma comm_l : forall s (Z : Square n), WF_Matrix Z -> ex s × (X × Z) = X × (ex s × Z).
Proof. intros. unfold ex. rewrite <- !Mmult_assoc, expm_comm by exact HX. reflexivity. Qed.

Lemma comm_r : forall s, X × ex s = ex s × X.
Proof. intros. unfold ex. apply expm_comm. exact HX. Qed.

Lemma ESt_eq : forall tau,
  Mminus (((RtoC (/ 2) .* (X × ex (/ 2 * tau)) .+ RtoC 1 .* (ex (/ 2 * tau) × Y)) × (ey tau × ex (/ 2 * tau))
            .+ ex (/ 2 * tau) × Zero) × I n
          .+ (ex (/ 2 * tau) × (ey tau × ex (/ 2 * tau))) × (RtoC (/ 2) .* X))
         (RtoC 1 .* (H × Sst tau) .+ RtoC 0 .* (Sst tau × Zero))
  = Mminus (psi tau tau) (psi tau 0) × Sst tau.
Proof.
  intros tau.
  set (a := ex (/ 2 * tau)). set (a' := ex (- (/ 2 * tau))). set (b := ey tau). set (b' := ey (- tau)).
  assert (Wa : WF_Matrix a) by (unfold a, ex; auto with wf_db).
  assert (Wb : WF_Matrix b) by (unfold b, ey; auto with wf_db).
  assert (Ca : forall Z, WF_Matrix Z -> a' × (a × Z) = Z) by (intros; unfold a, a', ex; apply expm_cancel_l; auto).
  assert (Cb : forall Z, WF_Matrix Z -> b' × (b × Z) = Z) by (intros; unfold b, b', ey; apply expm_cancel_l; auto).
  assert (P0 : psi tau 0 = Y .+ a × Xh × a').
  { unfold psi. rewrite Rmult_0_r, Ropp_0. unfold ex, ey. rewrite !expm_0.
    rewrite Mmult_1_l, Mmult_1_r, Mmult_1_l, Mmult_1_r by auto with wf_db. reflexivity. }
  rewrite P0. unfold psi, Sst. fold a a' b b'.
  rewrite Mmult_0_r, Mplus_0_r, Mmult_1_r by (unfold Xh; auto with wf_db).
  unfold Xh, H, Mminus, Mopp. mdist.
  rewrite !Ca, !Cb by auto with wf_db.
  assert (Ra : X × a = a × X) by (unfold a; apply comm_r). rewrite Ra.
  assert (La : forall Z, WF_Matrix Z -> a × (X × Z) = X × (a × Z)) by (intros; unfold a; apply comm_l; auto).
  rewrite !La by auto with wf_db.
  mdist.
  remember (a × (Y × (b × a))) as T1. remember (a × (b × (a × X))) as T2.
  remember (X × (a × (b × a))) as T3. remember (Y × (a × (b × a))) as T4.
  mfield.
Qed.

Lemma Sst_split : forall tau h,
  Sst (tau + h) = expm (/ 2 * h) X × ex (/ 2 * tau) × expm (1 * h) Y × (ey tau × ex (/ 2 * tau)) × expm (/ 2 * h) X.
Proof.
  intros tau h. unfold Sst, ex, ey.
  assert (E1 : expm (/ 2 * (tau + h)) X = expm (/ 2 * h) X × expm (/ 2 * tau) X)
    by (rewrite expm_add by exact HX; f_equal; ring).
  assert (E2 : expm (tau + h) Y = expm (1 * h) Y × expm tau Y)
    by (rewrite expm_add by exact HY; f_equal; ring).
  assert (E3 : expm (/ 2 * (tau + h)) X = expm (/ 2 * tau) X × expm (/ 2 * h) X)
    by (rewrite expm_add by exact HX; f_equal; ring).
  rewrite E1 at 1. rewrite E2, E3. rewrite !Mmult_assoc. reflexivity.
Qed.

Let x := mnorm n X.
Let y := mnorm n Y.
Let Ka := Kmul 1 x 1 y (Kmul 1 x 1 0 (Kexp x) 0) (Kexp y).
Let Kc := Kmul 1 ((x + y) * 1 + 1 * 0) 1 x (Kmul 1 (x + y) 1 0 Ka 0) (Kexp x).
Let KH := Kmul 1 (mnorm n H) 1 (mnorm n (@Zero n n)) (Kmul 1 (mnorm n H) 1 0 (Kexp (mnorm n H)) 0)
             (Kexp (mnorm n (@Zero n n))).

Lemma strang_local : forall tau h, Rabs h <= 1 ->
  mnorm n (Mminus (Sst (tau + h)) (expm h H × Sst tau))
  <= Rabs h * mnorm n (Mminus (psi tau tau) (psi tau 0)) + (Kc + KH) * (h * h).
Proof.
  intros tau h Hh.
  assert (Hx : 0 <= x) by apply mnorm_nonneg. assert (Hy : 0 <= y) by apply mnorm_nonneg.
  set (a := ex (/ 2 * tau)). set (M2 := ey tau × ex (/ 2 * tau)).
  assert (Wa : WF_Matrix a) by (unfold a, ex; auto with wf_db).
  assert (WM2 : WF_Matrix M2) by (unfold M2, ey, ex; auto with wf_db).
  assert (Na : mnorm n a <= 1) by apply ex_norm.
  assert (NM2 : mnorm n M2 <= 1).
  { unfold M2. replace 1 with (1 * 1) by ring. apply mnorm_mult_le; [apply ey_norm | apply ex_norm]. }
  pose proof (fo_exp2 n Y X a (/ 2) 1 HY HX Wa ltac:(rewrite Rabs_right; lra) ltac:(rewrite Rabs_R1; lra) Na) as Fa.
  fold x y Ka in Fa.
  assert (Fb : fo (fun h => expm (/ 2 * h) X × a × expm (1 * h) Y × M2) (a × M2)
                  ((RtoC (/ 2) .* (X × a) .+ RtoC 1 .* (a × Y)) × M2 .+ a × Zero) (Kmul 1 (x + y) 1 0 Ka 0)).
  { apply fo_mult; [unfold Ka; repeat apply Kmul_nonneg; try lra; apply Kexp_nonneg | lra | exact Na | | exact NM2
                   | apply mnorm_Zero_le | exact Fa | apply fo_const].
    apply mnorm_plus_le.
    - apply mnorm_scale_le; [rewrite Rabs_right; lra |]. replace x with (x * 1) by ring.
      apply mnorm_mult_le; [unfold x; lra | exact Na].
    - apply mnorm_scale_le; [rewrite Rabs_R1; lra |]. replace y with (1 * y) by ring.
      apply mnorm_mult_le; [exact Na | unfold y; lra]. }
  assert (Fc : fo (fun h => expm (/ 2 * h) X × a × expm (1 * h) Y × M2 × expm (/ 2 * h) X) (a × M2 × I n)
                  (((RtoC (/ 2) .* (X × a) .+ RtoC 1 .* (a × Y)) × M2 .+ a × Zero) × I n .+ (a × M2) × (RtoC (/ 2) .* X))
                  Kc).
  { apply fo_mult.
    - repeat apply Kmul_nonneg; try lra; unfold Ka; repeat apply Kmul_nonneg; try lra; apply Kexp_nonneg.
    - apply Kexp_nonneg.
    - replace 1 with (1 * 1) by ring. apply mnorm_mult_le; auto.
    - apply mnorm_plus_le; apply mnorm_mult_le; [| exact NM2 | exact Na | apply mnorm_Zero_le].
      apply mnorm_plus_le.
      + apply mnorm_scale_le; [rewrite Rabs_right; lra |]. replace x with (x * 1) by ring.
        apply mnorm_mult_le; [unfold x; lra | exact Na].
      + apply mnorm_scale_le; [rewrite Rabs_R1; lra |]. replace y with (1 * y) by ring.
        apply mnorm_mult_le; [exact Na | unfold y; lra].
    - apply mnorm_I_le1.
    - apply mnorm_scale_le; [rewrite Rabs_right; lra | unfold x; lra].
    - exact Fb.
    - apply fo_expm; [exact HX | rewrite Rabs_right; lra]. }
  pose proof (fo_exp2 n Zero H (Sst tau) 1 0 ltac:(auto with wf_db) WFH ltac:(unfold Sst, ex, ey; auto with wf_db)
                ltac:(rewrite Rabs_R1; lra) ltac:(rewrite Rabs_R0; lra) (Sst_norm tau)) as FH.
  fold KH in FH.
  pose proof (fo_minus _ _ _ _ _ _ _ _ _ Fc FH) as F.
  pose proof (fo_bound _ _ _ _ _ h F Hh) as B. cbv beta in B.
  unfold a, M2 in B. rewrite ESt_eq in B.
  rewrite Mmult_1_r in B by (unfold ex, ey; auto with wf_db).
  replace (ex (/ 2 * tau) × (ey tau × ex (/ 2 * tau))) with (Sst tau) in B by reflexivity.
  rewrite Mminus_self, Rmult_0_l, Rmult_1_l, expm_0, Mmult_1_r in B by (unfold Sst, ex, ey; auto with wf_db).
  replace (Mminus (Mminus (expm (/ 2 * h) X × ex (/ 2 * tau) × expm h Y × (ey tau × ex (/ 2 * tau))
                             × expm (/ 2 * h) X) (expm h H × Sst tau)) Zero)
    with (Mminus (Sst (tau + h)) (expm h H × Sst tau)) in B by (rewrite Sst_split, Rmult_1_l; mring).
  eapply Rle_trans; [exact B |].
  apply Rplus_le_compat_r. apply Rmult_le_compat_l; [apply Rabs_pos |].
  eapply Rle_trans; [apply mnorm_submult |].
  pose proof (Sst_norm tau). pose proof (mnorm_nonneg n (Mminus (psi tau tau) (psi tau 0))).
  apply Rle_trans with (mnorm n (Mminus (psi tau tau) (psi tau 0)) * 1); [apply Rmult_le_compat_l; auto | lra].
Qed.

Lemma strang_pos : forall t, 0 <= t ->
  mnorm n (Mminus (Sst t) (expm t H)) <= t * t * t / 3 * (alpha / 8 + beta / 4).
Proof.
  intros t Ht.
  assert (HK : 0 <= Kc + KH).
  { assert (Hx : 0 <= x) by apply mnorm_nonneg. assert (Hy : 0 <= y) by apply mnorm_nonneg.
    pose proof (mnorm_nonneg n H). pose proof (mnorm_nonneg n (@Zero n n)).
    unfold Kc, KH, Ka. apply Rplus_le_le_0_compat; repeat apply Kmul_nonneg; try lra;
      try apply Kexp_nonneg; repeat apply Kmul_nonneg; try lra; apply Kexp_nonneg. }
  assert (Hab : 0 <= alpha / 8 + beta / 4).
  { unfold alpha, beta. pose proof (mnorm_nonneg n (cm X C)). pose proof (mnorm_nonneg n (cm Y C)). lra. }
  set (f := fun u => expm (t - u) H × Sst u).
  pose proof (mvi n f t 0 0 (alpha / 8 + beta / 4) (Kc + KH) Ht HK) as Hm.
  unfold f in Hm. cbv beta in Hm.
  rewrite Rminus_diag_eq, Rminus_0_r, expm_0, Mmult_1_l in Hm by (try reflexivity; unfold Sst, ex, ey; auto with wf_db).
  assert (S0 : Sst 0 = I n).
  { unfold Sst, ex, ey. rewrite Rmult_0_r, !expm_0, !Mmult_1_l by auto with wf_db. reflexivity. }
  rewrite S0, Mmult_1_r in Hm by auto with wf_db.
  replace (0 * t + 0 * (t * t) / 2 + (alpha / 8 + beta / 4) * (t * t * t) / 3)
    with (t * t * t / 3 * (alpha / 8 + beta / 4)) in Hm by field.
  apply Hm. intros u h Hu Hh0 Hh1 Hle.
  replace (Mminus (expm (t - (u + h)) H × Sst (u + h)) (expm (t - u) H × Sst u))
    with (expm (t - (u + h)) H × Mminus (Sst (u + h)) (expm h H × Sst u)).
  2: { replace (t - u) with (t - (u + h) + h) by ring. rewrite expm_split by exact WFH.
       unfold Mminus, Mopp. mdist. reflexivity. }
  eapply Rle_trans; [apply mnorm_submult |].
  pose proof (expm_norm_le1 n H (t - (u + h)) WFH AH).
  pose proof (mnorm_nonneg n (Mminus (Sst (u + h)) (expm h H × Sst u))).
  eapply Rle_trans; [apply Rmult_le_compat_r; [auto | exact H0] | rewrite Rmult_1_l].
  eapply Rle_trans; [apply strang_local; rewrite Rabs_right; lra |].
  rewrite Rabs_right by lra.
  apply Rplus_le_compat_r.
  replace (h * (0 + 0 * u + (alpha / 8 + beta / 4) * (u * u))) with (h * (u * u * (alpha / 8 + beta / 4))) by ring.
  apply Rmult_le_compat_l; [lra | apply E_bound; exact Hu].
Qed.

End Strang.

Lemma cm_neg_both : forall n (A B : Square n),
  cm (RtoC (-1) .* A) (RtoC (-1) .* B) = cm A B.
Proof.
  intros. unfold cm. rewrite !Mscale_mult_dist_l, !Mscale_mult_dist_r.
  prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring.
Qed.

Lemma cm_swap : forall n (A B : Square n), cm A B = RtoC (-1) .* cm B A.
Proof. intros. unfold cm. prep_matrix_equality. unfold Mminus, Mplus, Mopp, scale. Cring. Qed.

(* second-order Trotter error for anti-Hermitian generators, Childs et al. constants *)
Theorem strang : forall n (X Y : Square n) t,
  WF_Matrix X -> WF_Matrix Y -> anti_herm X -> anti_herm Y ->
  mnorm n (Mminus (expm (t / 2) X × (expm t Y × expm (t / 2) X)) (expm t (X .+ Y)))
  <= Rabs t ^ 3 / 12 * mnorm n (cm Y (cm Y X)) + Rabs t ^ 3 / 24 * mnorm n (cm X (cm X Y)).
Proof.
  intros n X Y t HX HY AX AY.
  assert (Hbeta : forall X' Y' : Square n, mnorm n (cm Y' (cm X' Y')) = mnorm n (cm Y' (cm Y' X'))).
  { intros. rewrite (cm_swap n X' Y'), cm_scale_r, mnorm_scale, Rabs_neg1. ring. }
  destruct (Rle_or_lt 0 t) as [Ht | Ht].
  - pose proof (strang_pos n X Y HX HY AX AY t Ht) as H. unfold Sst in H.
    replace (t / 2) with (/ 2 * t) by field.
    rewrite Rabs_right by lra. rewrite <- Hbeta.
    eapply Rle_trans; [exact H | right; simpl; field].
  - pose proof (strang_pos n (RtoC (-1) .* X) (RtoC (-1) .* Y) ltac:(auto with wf_db) ltac:(auto with wf_db)
                  (anti_herm_neg n X AX) (anti_herm_neg n Y AY) (- t) ltac:(lra)) as H. unfold Sst in H.
    rewrite !expm_neg in H.
    replace (RtoC (-1) .* X .+ RtoC (-1) .* Y) with (RtoC (-1) .* (X .+ Y)) in H by mring.
    rewrite expm_neg, Ropp_involutive in H.
    replace (- (/ 2 * - t)) with (t / 2) in H by field.
    replace (- - t) with t in H by ring.
    rewrite !cm_neg_both, cm_neg_l, mnorm_scale, Rabs_neg1, Rmult_1_l in H.
    rewrite (cm_neg_l n Y), mnorm_scale, Rabs_neg1, Rmult_1_l in H.
    rewrite Rabs_left by lra. rewrite <- Hbeta.
    eapply Rle_trans; [exact H | right; simpl; field].
Qed.

(* ================================================================ *)
(* 12. exp(-i t Z), from the cosine and sine series                 *)
(* ================================================================ *)

Definition dz (a b : C) : Square 2 :=
  fun x y => match x, y with 0, 0 => a | 1, 1 => b | _, _ => C0 end.

Definition gz : Square 2 := (- Ci) .* σz.

Lemma WF_gz : WF_Matrix gz.
Proof. unfold gz. auto with wf_db. Qed.


Lemma pow_gz : forall k, matrix_power gz k = dz ((- Ci) ^ k) (Ci ^ k).
Proof.
  induction k as [| k IH].
  - simpl. prep_matrix_equality; destruct x as [| [| x]]; destruct y as [| [| y]]; unfold I, dz; simpl; try reflexivity.
    all: try (destruct (x =? y); reflexivity).
    all: try (destruct x; reflexivity).
  - simpl. rewrite IH. prep_matrix_equality; destruct x as [| [| x]]; destruct y as [| [| y]]; unfold Mmult, gz, scale, dz, σz; simpl; lca.
Qed.

Fixpoint pz (c : C) (t : R) (k : nat) : C :=
  match k with
  | O => C1
  | S k' => (pz c t k' + RtoC (inv_fact (S k') * t ^ S k') * c ^ S k')%C
  end.

Lemma partial_gz : forall t k, matrix_exp_partial (RtoC t .* gz) k = dz (pz (- Ci) t k) (pz Ci t k).
Proof.
  intros t k. induction k as [| k IH].
  - simpl. rewrite matrix_exp_term_0.
    prep_matrix_equality; destruct x as [| [| x]]; destruct y as [| [| y]]; unfold I, dz; simpl; try reflexivity.
    all: try (destruct (x =? y); reflexivity).
    all: try (destruct x; reflexivity).
  - rewrite partial_scale_S, IH, pow_gz. prep_matrix_equality; destruct x as [| [| x]]; destruct y as [| [| y]]; unfold Mplus, scale, dz; simpl; try lca.
Qed.

Lemma Ci_pow : forall m, (Ci ^ (2 * m) = RtoC ((-1) ^ m))%C /\ (Ci ^ (2 * m + 1) = RtoC ((-1) ^ m) * Ci)%C.
Proof.
  induction m as [| m [IH1 IH2]].
  - simpl. split; lca.
  - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    replace (S (S (2 * m)) + 1)%nat with (S (S (2 * m + 1))) by lia.
    cbn [Cpow]. rewrite IH1, IH2. cbn [pow].
    generalize ((-1) ^ m). intros r. split; apply c_proj_eq; simpl; ring.
Qed.

Lemma mCi_pow : forall m, ((- Ci) ^ (2 * m) = RtoC ((-1) ^ m))%C /\ ((- Ci) ^ (2 * m + 1) = RtoC ((-1) ^ m) * (- Ci))%C.
Proof.
  induction m as [| m [IH1 IH2]].
  - simpl. split; lca.
  - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    replace (S (S (2 * m)) + 1)%nat with (S (S (2 * m + 1))) by lia.
    cbn [Cpow]. rewrite IH1, IH2. cbn [pow].
    generalize ((-1) ^ m). intros r. split; apply c_proj_eq; simpl; ring.
Qed.

Lemma pz_odd : forall t N,
  pz (- Ci) t (2 * N + 1) = (A1 t N, - B1 t N) /\ pz Ci t (2 * N + 1) = (A1 t N, B1 t N).
Proof.
  intros t N. induction N as [| N [IH1 IH2]].
  - simpl. unfold A1, B1. simpl. rewrite inv_fact_1. split; apply c_proj_eq; simpl; field.
  - replace (2 * S N + 1)%nat with (S (S (2 * N + 1))) by lia.
    cbn [pz]. rewrite IH1, IH2.
    replace (S (2 * N + 1)) with (2 * S N)%nat by lia.
    replace (S (2 * S N)) with (2 * S N + 1)%nat by lia.
    destruct (Ci_pow (S N)) as [E1 E2]. destruct (mCi_pow (S N)) as [E3 E4].
    rewrite E1, E2, E3, E4.
    unfold A1, B1. cbn [sum_f_R0]. fold (A1 t N) (B1 t N).
    unfold Rdiv. change (/ INR (fact (2 * S N))) with (inv_fact (2 * S N)).
    change (/ INR (fact (2 * S N + 1))) with (inv_fact (2 * S N + 1)).
    generalize (inv_fact (2 * S N)) (inv_fact (2 * S N + 1)) ((-1) ^ S N) (t ^ (2 * S N)) (t ^ (2 * S N + 1)).
    intros r1 r2 r3 r4 r5.
    split; apply c_proj_eq; simpl; ring.
Qed.

Lemma mcv_entry : forall n (F : nat -> Square n) L i j, mcv F L -> (i < n)%nat -> (j < n)%nat ->
  Un_cv (fun k => fst (F k i j)) (fst (L i j)) /\ Un_cv (fun k => snd (F k i j)) (snd (L i j)).
Proof.
  intros n F L i j H Hi Hj.
  assert (Hb : forall k, Cmod (F k i j - L i j)%C <= mnorm n (Mminus (F k) L)).
  { intros k. replace (F k i j - L i j)%C with (Mminus (F k) L i j) by (unfold Mminus, Mplus, Mopp, scale; lca).
    apply mnorm_entry_le; auto. }
  split; intros eps He; destruct (H eps He) as [N HN]; exists N; intros k Hk;
    specialize (HN k Hk); unfold R_dist; specialize (Hb k).
  - replace (fst (F k i j) - fst (L i j)) with (fst (F k i j - L i j)%C) by (simpl; ring).
    pose proof (Rabs_fst_le_Cmod (F k i j - L i j)%C). lra.
  - replace (snd (F k i j) - snd (L i j)) with (snd (F k i j - L i j)%C) by (simpl; ring).
    pose proof (Rabs_snd_le_Cmod (F k i j - L i j)%C). lra.
Qed.

Lemma Un_cv_odd : forall u l, Un_cv u l -> Un_cv (fun N => u (2 * N + 1)%nat) l.
Proof. intros u l H eps He. destruct (H eps He) as [N HN]. exists N. intros k Hk. apply HN. lia. Qed.

Theorem expm_gz : forall t, expm t gz =
  fun x y => match x, y with 0, 0 => Cexp (- t) | 1, 1 => Cexp t | _, _ => C0 end.
Proof.
  intros t.
  pose proof (mexp_cv 2 (RtoC t .* gz)) as Hc. fold (expm t gz) in Hc.
  assert (Hent : forall i j, (i < 2)%nat -> (j < 2)%nat ->
            Un_cv (fun k => fst (dz (pz (- Ci) t k) (pz Ci t k) i j)) (fst (expm t gz i j)) /\
            Un_cv (fun k => snd (dz (pz (- Ci) t k) (pz Ci t k) i j)) (snd (expm t gz i j))).
  { intros i j Hi Hj. destruct (mcv_entry 2 _ _ i j Hc Hi Hj) as [A B].
    split; [apply (Un_cv_ext (fun k => fst (matrix_exp_partial (RtoC t .* gz) k i j))); [intros k; rewrite partial_gz; reflexivity | exact A]
           |apply (Un_cv_ext (fun k => snd (matrix_exp_partial (RtoC t .* gz) k i j))); [intros k; rewrite partial_gz; reflexivity | exact B]]. }
  prep_matrix_equality.
  destruct x as [| [| x]]; destruct y as [| [| y]];
    try (rewrite WF_expm by lia; reflexivity).
  - destruct (Hent 0%nat 0%nat ltac:(lia) ltac:(lia)) as [A B].
    apply Un_cv_odd in A. apply Un_cv_odd in B. cbn [dz] in A, B.
    unfold Cexp. apply c_proj_eq; simpl.
    + rewrite cos_neg. eapply UL_sequence; [exact A |].
      eapply Un_cv_ext; [| apply A1_cvg]. intros N. cbv beta. destruct (pz_odd t N) as [E _]. rewrite E. reflexivity.
    + rewrite sin_neg. eapply UL_sequence; [exact B |].
      eapply Un_cv_ext; [| apply CV_opp, B1_cvg]. intros N. unfold opp_seq.
      destruct (pz_odd t N) as [E _]. rewrite E. reflexivity.
  - destruct (Hent 0%nat 1%nat ltac:(lia) ltac:(lia)) as [A B]. simpl in A, B.
    apply c_proj_eq; simpl; [eapply UL_sequence; [exact A | apply Un_cv_const]
                           | eapply UL_sequence; [exact B | apply Un_cv_const]].
  - destruct (Hent 1%nat 0%nat ltac:(lia) ltac:(lia)) as [A B]. simpl in A, B.
    apply c_proj_eq; simpl; [eapply UL_sequence; [exact A | apply Un_cv_const]
                           | eapply UL_sequence; [exact B | apply Un_cv_const]].
  - destruct (Hent 1%nat 1%nat ltac:(lia) ltac:(lia)) as [A B].
    apply Un_cv_odd in A. apply Un_cv_odd in B. cbn [dz] in A, B.
    unfold Cexp. apply c_proj_eq; simpl.
    + eapply UL_sequence; [exact A |].
      eapply Un_cv_ext; [| apply A1_cvg]. intros N. cbv beta. destruct (pz_odd t N) as [_ E]. rewrite E. reflexivity.
    + eapply UL_sequence; [exact B |].
      eapply Un_cv_ext; [| apply B1_cvg]. intros N. destruct (pz_odd t N) as [_ E]. rewrite E. reflexivity.
Qed.
