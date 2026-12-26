(* Error bound for MarQSim (paper's Lemma 4.5, MarQSim case).

   MarQSim samples term j_1 from pi and each later term from the kernel
   K = r P + (1 - r) Pi, where P keeps pi stationary and Pi resets to pi.
   Unlike QDrift the steps are correlated, so the QDrift constant alone is
   not enough.  We average over the chain by keeping one matrix per "last
   term" and split the error into
     - the mean part, bounded by the QDrift one-round bound, and
     - the fluctuation part, which the kernel shrinks by r every step.
   The result is O(lam^2 t^2 / (N (1 - r))). *)

Require Import Reals.
Require Import QuantumLib.Matrix.
Require Import Lia Lra.
Require Import QBlue.QBlueProofUtility.
Require Import QBlue.QBlueMatNorm.
Require QBlue.QBlueExpH.

Local Open Scope R_scope.

(* ---------- finite sums ---------- *)

Fixpoint rsum (L : nat) (a : nat -> R) : R :=
  match L with
  | O => 0
  | S L' => a O + rsum L' (fun i => a (S i))
  end.

Fixpoint msum {n} (L : nat) (g : nat -> Square n) : Square n :=
  match L with
  | O => Zero
  | S L' => g O .+ msum L' (fun i => g (S i))
  end.

Lemma rsum_ext : forall L a b, (forall i, (i < L)%nat -> a i = b i) -> rsum L a = rsum L b.
Proof.
  induction L; intros; simpl; auto.
  rewrite H by lia. f_equal. apply IHL. intros. apply H. lia.
Qed.

Lemma rsum_le : forall L a b, (forall i, (i < L)%nat -> a i <= b i) -> rsum L a <= rsum L b.
Proof.
  induction L; intros; simpl; [lra |].
  apply Rplus_le_compat; [apply H; lia | apply IHL; intros; apply H; lia].
Qed.

Lemma rsum_nonneg : forall L a, (forall i, (i < L)%nat -> 0 <= a i) -> 0 <= rsum L a.
Proof.
  intros. replace 0 with (rsum L (fun _ => 0)).
  - apply rsum_le. auto.
  - induction L; simpl; auto. rewrite IHL; [lra | intros; apply H; lia].
Qed.

Lemma rsum_plus : forall L a b, rsum L (fun i => a i + b i) = rsum L a + rsum L b.
Proof. induction L; intros; simpl; [lra | rewrite IHL; lra]. Qed.

Lemma rsum_scale : forall L c a, rsum L (fun i => c * a i) = c * rsum L a.
Proof. induction L; intros; simpl; [lra | rewrite IHL; lra]. Qed.

Lemma rsum_swap : forall L M (a : nat -> nat -> R),
  rsum L (fun j => rsum M (fun i => a i j)) = rsum M (fun i => rsum L (fun j => a i j)).
Proof.
  induction L; intros; simpl.
  - induction M; simpl; auto. rewrite <- IHM. lra.
  - rewrite IHL. rewrite <- rsum_plus. reflexivity.
Qed.

Section MSUM.
Variable n : nat.

Lemma msum_ext : forall L (g h : nat -> Square n), (forall i, (i < L)%nat -> g i = h i) ->
  msum L g = msum L h.
Proof.
  induction L; intros; simpl; auto.
  rewrite H by lia. f_equal. apply IHL. intros. apply H. lia.
Qed.

Lemma msum_plus : forall L (g h : nat -> Square n),
  msum L (fun i => g i .+ h i) = msum L g .+ msum L h.
Proof.
  induction L; intros; simpl.
  - lma.
  - rewrite IHL. lma.
Qed.

Lemma msum_scale : forall L (c : C) (g : nat -> Square n),
  msum L (fun i => c .* g i) = c .* msum L g.
Proof.
  induction L; intros; simpl.
  - lma.
  - rewrite IHL. lma.
Qed.

Lemma msum_const : forall L (a : nat -> R) (X : Square n),
  msum L (fun i => RtoC (a i) .* X) = RtoC (rsum L a) .* X.
Proof.
  induction L; intros; simpl.
  - lma.
  - rewrite IHL. rewrite RtoC_plus. lma.
Qed.

Lemma msum_zero : forall L, msum L (fun _ => @Zero n n) = Zero.
Proof. induction L; simpl; auto. rewrite IHL. lma. Qed.

Lemma msum_swap : forall L M (g : nat -> nat -> Square n),
  msum L (fun j => msum M (fun i => g i j)) = msum M (fun i => msum L (fun j => g i j)).
Proof.
  induction L; intros; simpl.
  - rewrite msum_zero. reflexivity.
  - rewrite IHL. rewrite <- msum_plus. reflexivity.
Qed.

Lemma msum_minus : forall L (g h : nat -> Square n),
  msum L (fun i => Mminus (g i) (h i)) = Mminus (msum L g) (msum L h).
Proof.
  induction L; intros; simpl.
  - lma.
  - rewrite IHL. lma.
Qed.

Lemma WF_msum : forall L (g : nat -> Square n), (forall i, (i < L)%nat -> WF_Matrix (g i)) ->
  WF_Matrix (msum L g).
Proof.
  induction L; intros; simpl; auto with wf_db.
  apply WF_plus; [apply H; lia | apply IHL; intros; apply H; lia].
Qed.

Lemma norm_msum : forall L (g : nat -> Square n),
  norm n (msum L g) <= rsum L (fun i => norm n (g i)).
Proof.
  induction L; intros; simpl.
  - unfold norm. rewrite mnorm_zero. lra.
  - unfold norm in *. eapply Rle_trans; [apply mnorm_triangle |].
    apply Rplus_le_compat_l. apply IHL.
Qed.

End MSUM.

Lemma norm_rscale : forall n (c : R) (X : Square n), norm n (RtoC c .* X) = Rabs c * norm n X.
Proof. intros. unfold norm. apply mnorm_scale. Qed.

Lemma norm_nonneg : forall n (X : Square n), 0 <= norm n X.
Proof. intros. unfold norm. apply mnorm_nonneg. Qed.

Lemma norm_tri : forall n (X Y : Square n), norm n (X .+ Y) <= norm n X + norm n Y.
Proof. intros. unfold norm. apply mnorm_triangle. Qed.

(* ---------- the abstract argument ---------- *)

Section CHAIN.

Variable n : nat.
Variable L : nat.
Variable V : nat -> Square n -> Square n.   (* one step with term j *)
Variable E : Square n -> Square n.          (* one ideal step *)
Variable pi : nat -> R.
Variable P : nat -> nat -> R.
Variable r d1 d2 : R.

Hypothesis V_plus : forall j X Y, V j (X .+ Y) = V j X .+ V j Y.
Hypothesis V_scale : forall j (c : C) X, V j (c .* X) = c .* V j X.
Hypothesis V_WF : forall j X, WF_Matrix X -> WF_Matrix (V j X).
Hypothesis V_contr : forall j X, norm n (V j X) <= norm n X.
Hypothesis V_close : forall j X, WF_Matrix X -> norm n (Mminus (V j X) X) <= d1 * norm n X.
Hypothesis E_minus : forall X Y, E (Mminus X Y) = Mminus (E X) (E Y).
Hypothesis E_contr : forall X, norm n (E X) <= norm n X.
Hypothesis A_close : forall X, WF_Matrix X -> norm n X <= 1 ->
  norm n (Mminus (msum L (fun j => RtoC (pi j) .* V j X)) (E X)) <= d2.

Hypothesis pi_pos : forall j, (j < L)%nat -> 0 <= pi j.
Hypothesis pi_sum : rsum L pi = 1.
Hypothesis P_pos : forall i j, (i < L)%nat -> (j < L)%nat -> 0 <= P i j.
Hypothesis P_row : forall i, (i < L)%nat -> rsum L (fun j => P i j) = 1.
Hypothesis P_stat : forall j, (j < L)%nat -> rsum L (fun i => pi i * P i j) = pi j.
Hypothesis r_range : 0 <= r <= 1.
Hypothesis d1_pos : 0 <= d1.
Hypothesis q_lt1 : r * (1 + d1) < 1.

Definition K i j := r * P i j + (1 - r) * pi j.

Variable rho : Square n.
Hypothesis rho_WF : WF_Matrix rho.
Hypothesis rho_norm : norm n rho <= 1.

(* x k j: averaged state after k+1 steps whose last term is j *)
Fixpoint x (k : nat) (j : nat) : Square n :=
  match k with
  | O => RtoC (pi j) .* V j rho
  | S k' => V j (msum L (fun i => RtoC (K i j) .* x k' i))
  end.

Definition Sk k := msum L (x k).
Definition fl k j := Mminus (x k j) (RtoC (pi j) .* Sk k).
Definition gl k j := msum L (fun i => RtoC (P i j) .* fl k i).
Definition AS X := msum L (fun j => RtoC (pi j) .* V j X).

Fixpoint Ei (k : nat) (X : Square n) : Square n :=
  match k with O => X | S k' => E (Ei k' X) end.

Definition B := 2 * d1 / (1 - r * (1 + d1)).

Lemma K_pos : forall i j, (i < L)%nat -> (j < L)%nat -> 0 <= K i j.
Proof.
  intros. unfold K. pose proof (P_pos i j H H0). pose proof (pi_pos j H0).
  apply Rplus_le_le_0_compat; apply Rmult_le_pos; lra.
Qed.

Lemma K_row : forall i, (i < L)%nat -> rsum L (fun j => K i j) = 1.
Proof.
  intros. unfold K. rewrite rsum_plus, !rsum_scale, P_row, pi_sum by auto. lra.
Qed.

Lemma K_stat : forall j, (j < L)%nat -> rsum L (fun i => pi i * K i j) = pi j.
Proof.
  intros. unfold K.
  rewrite (rsum_ext _ _ (fun i => r * (pi i * P i j) + ((1 - r) * pi j) * pi i))
    by (intros; lra).
  rewrite rsum_plus, !rsum_scale, P_stat, pi_sum by auto. lra.
Qed.

Lemma x_WF : forall k j, WF_Matrix (x k j).
Proof.
  induction k; intros; simpl.
  - apply WF_scale, V_WF, rho_WF.
  - apply V_WF, WF_msum. intros. apply WF_scale, IHk.
Qed.

Lemma Sk_WF : forall k, WF_Matrix (Sk k).
Proof. intros. apply WF_msum. intros. apply x_WF. Qed.

Lemma fl_WF : forall k j, WF_Matrix (fl k j).
Proof. intros. unfold fl, Mminus, Mopp. apply WF_plus; [apply x_WF | apply WF_scale, WF_scale, Sk_WF]. Qed.

Lemma gl_WF : forall k j, WF_Matrix (gl k j).
Proof. intros. unfold gl. apply WF_msum. intros. apply WF_scale, fl_WF. Qed.

Lemma V_msum : forall j M (g : nat -> Square n), V j (msum M g) = msum M (fun i => V j (g i)).
Proof.
  intros j M. induction M; intros; simpl.
  - replace (@Zero n n) with (RtoC 0 .* @Zero n n) by lma.
    rewrite V_scale. lma.
  - rewrite V_plus, IHM. reflexivity.
Qed.

Lemma V_minus : forall j X Y, V j (Mminus X Y) = Mminus (V j X) (V j Y).
Proof. intros. unfold Mminus, Mopp. rewrite V_plus, V_scale. reflexivity. Qed.

(* the fluctuations sum to zero *)
Lemma fl_sum : forall k, msum L (fl k) = Zero.
Proof.
  intros. unfold fl. rewrite msum_minus, msum_const, pi_sum. fold (Sk k). lma.
Qed.

Lemma gl_sum : forall k, msum L (gl k) = Zero.
Proof.
  intros. unfold gl. rewrite msum_swap.
  rewrite (msum_ext _ _ _ (fun i => fl k i)).
  - apply fl_sum.
  - intros. rewrite msum_const, P_row by auto. lma.
Qed.

(* mixing one step: the part along pi plus r times the fluctuation *)
Lemma mix_split : forall k j, (j < L)%nat ->
  msum L (fun i => RtoC (K i j) .* x k i) = RtoC (pi j) .* Sk k .+ RtoC r .* gl k j.
Proof.
  intros k j Hj.
  rewrite (msum_ext _ _ _ (fun i => RtoC (r * P i j) .* fl k i .+
                                   (RtoC ((1 - r) * pi j) .* fl k i .+
                                    RtoC (pi i * K i j) .* Sk k))).
  2: { intros. unfold fl, K. rewrite !RtoC_mult, RtoC_plus, RtoC_minus. lma. }
  rewrite !msum_plus, msum_const, K_stat by auto.
  rewrite !msum_scale.
  replace (msum L (fun i => RtoC (r * P i j) .* fl k i))
    with (RtoC r .* gl k j).
  2: { unfold gl. rewrite <- msum_scale. apply msum_ext. intros. rewrite RtoC_mult. lma. }
  rewrite fl_sum. lma.
Qed.

Definition Wk k := msum L (fun j => Mminus (V j (gl k j)) (gl k j)).

Lemma S_step : forall k, Sk (S k) = AS (Sk k) .+ RtoC r .* Wk k.
Proof.
  intros. unfold Sk at 1. simpl.
  rewrite (msum_ext _ _ _ (fun j => RtoC (pi j) .* V j (Sk k) .+ RtoC r .* V j (gl k j))).
  2: { intros. rewrite mix_split, V_plus, !V_scale by auto. reflexivity. }
  rewrite msum_plus, msum_scale. unfold AS, Wk. rewrite msum_minus, gl_sum. lma.
Qed.

Lemma fl_step : forall k j, (j < L)%nat ->
  fl (S k) j = RtoC (pi j) .* (Mminus (V j (Sk k)) (Sk k) .+ Mminus (Sk k) (AS (Sk k)))
               .+ RtoC r .* V j (gl k j) .+ Mopp (RtoC (pi j * r) .* Wk k).
Proof.
  intros k j Hj. unfold fl. rewrite S_step. simpl.
  rewrite mix_split, V_plus, !V_scale by auto. rewrite RtoC_mult. lma.
Qed.

(* norms *)

Lemma norm_Mopp : forall X : Square n, norm n (Mopp X) = norm n X.
Proof.
  intros. replace (Mopp X) with (RtoC (-1) .* X) by lma.
  rewrite norm_rscale. replace (Rabs (-1)) with 1 by (rewrite Rabs_left; lra). lra.
Qed.

Lemma norm_minus_sym : forall X Y : Square n, norm n (Mminus X Y) = norm n (Mminus Y X).
Proof. intros. unfold norm. apply QBlueExpH.mnorm_Mminus_sym. Qed.

Definition Xn k := rsum L (fun j => norm n (x k j)).
Definition Fn k := rsum L (fun j => norm n (fl k j)).

Lemma norm_mix : forall k j, (j < L)%nat ->
  norm n (msum L (fun i => RtoC (K i j) .* x k i)) <= rsum L (fun i => K i j * norm n (x k i)).
Proof.
  intros. eapply Rle_trans; [apply norm_msum |]. apply rsum_le. intros.
  rewrite norm_rscale, Rabs_right; [lra | apply Rle_ge, K_pos; auto].
Qed.

Lemma Xn_step : forall k, Xn (S k) <= Xn k.
Proof.
  intros. unfold Xn. simpl.
  eapply Rle_trans.
  - apply rsum_le. intros j Hj. eapply Rle_trans; [apply V_contr |]. apply norm_mix. auto.
  - rewrite rsum_swap. right. apply rsum_ext. intros i Hi.
    rewrite (rsum_ext _ _ (fun j => norm n (x k i) * K i j)) by (intros; lra).
    rewrite rsum_scale, K_row by auto. lra.
Qed.

Lemma Xn_0 : Xn 0 <= norm n rho.
Proof.
  unfold Xn. simpl. eapply Rle_trans.
  - apply rsum_le. intros j Hj. rewrite norm_rscale, Rabs_right by (apply Rle_ge, pi_pos; auto).
    apply Rmult_le_compat_l; [apply pi_pos; auto | apply V_contr].
  - rewrite (rsum_ext _ _ (fun j => norm n rho * pi j)) by (intros; lra).
    rewrite rsum_scale, pi_sum. lra.
Qed.

Lemma Xn_le : forall k, Xn k <= 1.
Proof.
  induction k.
  - pose proof Xn_0. lra.
  - pose proof (Xn_step k). lra.
Qed.

Lemma Sk_norm : forall k, norm n (Sk k) <= 1.
Proof. intros. unfold Sk. eapply Rle_trans; [apply norm_msum |]. apply Xn_le. Qed.

Lemma close_A : forall X, WF_Matrix X -> norm n (Mminus X (AS X)) <= d1 * norm n X.
Proof.
  intros. unfold AS.
  replace (Mminus X (msum L (fun j => RtoC (pi j) .* V j X)))
    with (msum L (fun j => RtoC (pi j) .* Mminus X (V j X))).
  2: { rewrite (msum_ext _ _ _ (fun j => Mminus (RtoC (pi j) .* X) (RtoC (pi j) .* V j X))) by (intros; lma).
       rewrite msum_minus, msum_const, pi_sum. lma. }
  eapply Rle_trans; [apply norm_msum |].
  eapply Rle_trans.
  - apply rsum_le. intros j Hj. rewrite norm_rscale, Rabs_right by (apply Rle_ge, pi_pos; auto).
    rewrite norm_minus_sym. apply Rmult_le_compat_l; [apply pi_pos; auto | apply V_close; auto].
  - right. rewrite (rsum_ext _ _ (fun j => (d1 * norm n X) * pi j)) by (intros; lra).
    rewrite rsum_scale, pi_sum. lra.
Qed.

Lemma gl_norm : forall k, rsum L (fun j => norm n (gl k j)) <= Fn k.
Proof.
  intros. unfold gl, Fn. eapply Rle_trans.
  - apply rsum_le. intros j Hj. eapply Rle_trans; [apply norm_msum |].
    apply rsum_le. intros i Hi. rewrite norm_rscale, Rabs_right by (apply Rle_ge, P_pos; auto).
    apply Rle_refl.
  - rewrite rsum_swap. right. apply rsum_ext. intros i Hi.
    rewrite (rsum_ext _ _ (fun j => norm n (fl k i) * P i j)) by (intros; lra).
    rewrite rsum_scale, P_row by auto. lra.
Qed.

Lemma Wk_norm : forall k, norm n (Wk k) <= d1 * Fn k.
Proof.
  intros. unfold Wk. eapply Rle_trans; [apply norm_msum |].
  eapply Rle_trans; [apply rsum_le; intros; apply V_close; apply gl_WF |].
  rewrite rsum_scale. apply Rmult_le_compat_l; [lra | apply gl_norm].
Qed.

Lemma Fn_0 : Fn 0 <= 2 * d1.
Proof.
  unfold Fn. eapply Rle_trans.
  - apply rsum_le. intros j Hj.
    replace (fl 0 j) with (RtoC (pi j) .* (Mminus (V j rho) rho .+ Mminus rho (AS rho))).
    2: { unfold fl, Sk. simpl. fold (AS rho). lma. }
    rewrite norm_rscale, Rabs_right by (apply Rle_ge, pi_pos; auto).
    apply Rmult_le_compat_l; [apply pi_pos; auto |].
    eapply Rle_trans; [apply norm_tri |].
    apply Rplus_le_compat; [apply V_close, rho_WF | apply close_A, rho_WF].
  - rewrite (rsum_ext _ _ (fun j => (d1 * norm n rho + d1 * norm n rho) * pi j)) by (intros; lra).
    rewrite rsum_scale, pi_sum.
    pose proof (norm_nonneg n rho). nra.
Qed.

Lemma norm3 : forall (a b c : R) (X Y Z : Square n),
  norm n (RtoC a .* X .+ RtoC b .* Y .+ Mopp (RtoC c .* Z))
  <= Rabs a * norm n X + Rabs b * norm n Y + Rabs c * norm n Z.
Proof.
  intros. eapply Rle_trans; [apply norm_tri |].
  rewrite norm_Mopp, norm_rscale.
  apply Rplus_le_compat_r. eapply Rle_trans; [apply norm_tri |].
  rewrite !norm_rscale. lra.
Qed.

Lemma Fn_step : forall k, Fn (S k) <= 2 * d1 + r * (1 + d1) * Fn k.
Proof.
  intros. unfold Fn at 1.
  pose proof (Wk_norm k) as HW.
  apply Rle_trans with
    (rsum L (fun j => pi j * (2 * d1) + r * norm n (gl k j) + pi j * r * (d1 * Fn k))).
  - apply rsum_le. intros j Hj. rewrite fl_step by auto.
    pose proof (pi_pos j Hj) as Hp.
    eapply Rle_trans; [apply norm3 |].
    rewrite (Rabs_right (pi j)), (Rabs_right r), (Rabs_right (pi j * r)) by
      (apply Rle_ge; try apply Rmult_le_pos; lra).
    assert (H1 : norm n (Mminus (V j (Sk k)) (Sk k) .+ Mminus (Sk k) (AS (Sk k))) <= 2 * d1).
    { eapply Rle_trans; [apply norm_tri |].
      pose proof (V_close j (Sk k) (Sk_WF k)). pose proof (close_A (Sk k) (Sk_WF k)).
      pose proof (Sk_norm k). pose proof (norm_nonneg n (Sk k)).
      assert (d1 * norm n (Sk k) <= d1) by (rewrite <- (Rmult_1_r d1) at 2; apply Rmult_le_compat_l; lra).
      lra. }
    pose proof (V_contr j (gl k j)) as H2.
    apply Rplus_le_compat; [apply Rplus_le_compat |].
    + apply Rmult_le_compat_l; lra.
    + apply Rmult_le_compat_l; lra.
    + apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact HW].
  - rewrite !rsum_plus.
    rewrite (rsum_ext _ (fun j => pi j * (2 * d1)) (fun j => (2 * d1) * pi j)) by (intros; lra).
    rewrite (rsum_ext _ (fun j => pi j * r * (d1 * Fn k)) (fun j => (r * d1 * Fn k) * pi j))
      by (intros; lra).
    rewrite rsum_scale, rsum_scale, rsum_scale, pi_sum.
    pose proof (gl_norm k). nra.
Qed.

Lemma B_ge : 2 * d1 <= B.
Proof.
  unfold B, Rdiv. assert (0 < 1 - r * (1 + d1)) by lra. assert (0 <= r * (1 + d1)) by nra.
  rewrite <- (Rmult_1_r (2 * d1)) at 1. apply Rmult_le_compat_l; [lra |].
  rewrite <- Rinv_1. apply Rinv_le_contravar; lra.
Qed.

Lemma Fn_le : forall k, Fn k <= B.
Proof.
  induction k.
  - pose proof Fn_0. pose proof B_ge. lra.
  - pose proof (Fn_step k).
    assert (2 * d1 + r * (1 + d1) * B = B).
    { unfold B. field. lra. }
    assert (0 <= r * (1 + d1)) by nra.
    nra.
Qed.

Theorem chain_error : forall k,
  norm n (Mminus (Sk k) (Ei (S k) rho)) <= INR (S k) * d2 + INR k * (r * d1 * B).
Proof.
  induction k.
  - simpl. rewrite Rmult_0_l, Rmult_1_l, Rplus_0_r.
    unfold Sk. simpl. apply A_close; auto.
  - rewrite S_step.
    replace (Mminus (AS (Sk k) .+ RtoC r .* Wk k) (Ei (S (S k)) rho))
      with (Mminus (AS (Sk k)) (E (Sk k)) .+ E (Mminus (Sk k) (Ei (S k) rho)) .+ RtoC r .* Wk k).
    2: { rewrite E_minus. simpl. lma. }
    eapply Rle_trans; [apply norm_tri |].
    eapply Rle_trans; [apply Rplus_le_compat_r, norm_tri |].
    rewrite norm_rscale, Rabs_right by lra.
    pose proof (A_close (Sk k) (Sk_WF k) (Sk_norm k)).
    pose proof (E_contr (Mminus (Sk k) (Ei (S k) rho))).
    pose proof (Wk_norm k). pose proof (Fn_le k). pose proof (norm_nonneg n (Wk k)).
    rewrite !S_INR. rewrite S_INR in IHk.
    assert (r * norm n (Wk k) <= r * d1 * B).
    { replace (r * d1 * B) with (r * (d1 * B)) by ring.
      apply Rmult_le_compat_l; [lra |]. eapply Rle_trans; [eauto |].
      apply Rmult_le_compat_l; lra. }
    unfold AS in *. lra.
Qed.

End CHAIN.

(* ---------- MarQSim on Pauli strings ---------- *)

Require Import QBlue.QBlueUtility.
Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueQdrift.
Require Import QBlue.QBlueQdriftProof.
Require Import QBlue.QBluePauliExp.
Require Import QBlue.QBlueTrotterProof.
Local Open Scope R_scope.

Definition dflt : norm_ten := (0%R, fun _ => paulii).
Definition sgn_of (a : R) : R := if Rltb a R0 then (- R1)%R else R1.

Definition Um d tau (hl : norm_prog) j : Square (2^d) :=
  expH (2^d) tau (normten2mat (sgn_of (fst (nth j hl dflt))) d (snd (nth j hl dflt))).

Definition Vm d tau hl j (X : Square (2^d)) : Square (2^d) :=
  Mmult (Um d tau hl j) (Mmult X ((Um d tau hl j) †)).

Definition pim lam (hl : norm_prog) j : R := Rabs (fst (nth j hl dflt)) / lam.

(* the MarQSim channel averaged over the chain, after N+1 steps *)
Definition marqsim_avg d tau lam hl r P N (rho : Square (2^d)) : Square (2^d) :=
  Sk (2^d) (length hl) (Vm d tau hl) (pim lam hl) P r rho N.

Lemma conj_plus : forall n (U W X Y : Square n),
  U × ((X .+ Y) × W) = U × (X × W) .+ U × (Y × W).
Proof. intros. rewrite Mmult_plus_distr_r, Mmult_plus_distr_l. reflexivity. Qed.

Lemma conj_scale : forall n (U W X : Square n) (c : C),
  U × ((c .* X) × W) = c .* (U × (X × W)).
Proof. intros. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r. reflexivity. Qed.

Lemma conj_minus : forall n (U W X Y : Square n),
  U × ((Mminus X Y) × W) = Mminus (U × (X × W)) (U × (Y × W)).
Proof. intros. unfold Mminus, Mopp. rewrite conj_plus, conj_scale. reflexivity. Qed.

Lemma round_msum : forall d tau lam hl (X : Square (2^d)),
  qdrift_round d tau lam hl X = msum (length hl) (fun j => RtoC (pim lam hl j) .* Vm d tau hl j X).
Proof.
  intros d tau lam hl X. induction hl as [| [a f] rem IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma pim_sum : forall lam hl, rsum (length hl) (pim lam hl) = sum_w hl (length hl) / lam.
Proof.
  intros lam hl. induction hl as [| [a f] rem IH]; simpl.
  - unfold Rdiv. lra.
  - unfold pim in *. simpl. rewrite IH. unfold Rdiv. lra.
Qed.

Lemma lowten_sq : forall c n f, lowprogten2mat c n f × lowprogten2mat c n f = (c * c)%C .* I (2^n).
Proof.
  intros c n f. induction n; simpl.
  - rewrite Mscale_mult_dist_l, Mscale_mult_dist_r, Mmult_1_l by auto with wf_db.
    rewrite Mscale_assoc. reflexivity.
  - restore_dims. rewrite kron_mixed_product, IHn, pauli2mat_sq.
    rewrite Mscale_kron_dist_r, id_kron. restore_dims. reflexivity.
Qed.

Lemma sgn_sq : forall a, (RtoC (sgn_of a) * RtoC (sgn_of a))%C = C1.
Proof. intros. unfold sgn_of. destruct (Rltb a R0); lca. Qed.

Lemma abs_sin_le : forall x, 0 <= x -> Rabs (sin x) <= x.
Proof.
  intros x Hx. destruct (Req_dec x 0) as [-> | Hne].
  - rewrite sin_0, Rabs_R0. lra.
  - assert (sin x < x) by (apply sin_lt_x; lra).
    pose proof (SIN_bound x).
    destruct (Rle_dec 1 x).
    + apply Rabs_le. lra.
    + assert (0 <= sin x) by (apply sin_ge_0; [lra | pose proof PI2_1; lra]).
      rewrite Rabs_right; lra.
Qed.

Lemma one_minus_cos_le : forall x, 0 <= x -> Rabs (cos x - 1) <= x.
Proof.
  intros x Hx.
  replace x with (2 * (x / 2)) at 1 by field.
  rewrite cos_2a_sin.
  pose proof (abs_sin_le (x / 2) ltac:(lra)) as H1.
  pose proof (SIN_bound (x / 2)) as H2.
  assert (Rabs (sin (x / 2)) <= 1) by (apply Rabs_le; lra).
  replace (1 - 2 * sin (x / 2) * sin (x / 2) - 1) with (- (2 * (sin (x / 2) * sin (x / 2)))) by ring.
  rewrite Rabs_Ropp, Rabs_mult, Rabs_mult, (Rabs_right 2) by lra.
  pose proof (Rabs_pos (sin (x / 2))). nra.
Qed.

Lemma Um_unitary : forall d tau hl j, Um d tau hl j × (Um d tau hl j) † = I (2^d).
Proof. intros. unfold Um. apply expH_unitary, hermitian_normten. Qed.

Lemma Um_adj_unitary : forall d tau hl j, (Um d tau hl j) † × ((Um d tau hl j) †) † = I (2^d).
Proof. intros. rewrite adjoint_involutive. unfold Um. apply expH_adjoint_unitary, hermitian_normten. Qed.

Lemma Um_close : forall d tau hl j, 0 <= tau -> norm (2^d) (Mminus (Um d tau hl j) (I (2^d))) <= 2 * tau.
Proof.
  intros d tau hl j Ht. unfold Um.
  set (M := normten2mat (sgn_of (fst (nth j hl dflt))) d (snd (nth j hl dflt))).
  assert (WM : WF_Matrix M) by (unfold M; auto with wf_db).
  assert (MM : M × M = I (2^d)).
  { unfold M, normten2mat. rewrite lowten_sq, sgn_sq. apply Mscale_1_l. }
  rewrite expH_involution by auto.
  replace (Mminus (RtoC (cos tau) .* I (2 ^ d) .+ (- Ci * RtoC (sin tau))%C .* M) (I (2 ^ d)))
    with (RtoC (cos tau - 1) .* I (2 ^ d) .+ (- Ci * RtoC (sin tau))%C .* M)
    by (rewrite RtoC_minus; lma).
  eapply Rle_trans; [apply norm_tri |].
  unfold norm. rewrite mnorm_scale, QBlueExpH.mnorm_cscale.
  assert (HI : mnorm (2^d) (I (2^d)) <= 1) by apply QBlueExpH.mnorm_I_le1.
  assert (HM : mnorm (2^d) M <= 1).
  { right. apply mnorm_unitary; [exact WM | apply two_pow_pos |].
    unfold M. rewrite (hermitian_normten _ d _). fold M. exact MM. }
  rewrite Cmod_mult, Cmod_opp, Cmod_Ci, Rmult_1_l, Cmod_R.
  pose proof (one_minus_cos_le tau Ht). pose proof (abs_sin_le tau Ht).
  pose proof (Rabs_pos (cos tau - 1)). pose proof (Rabs_pos (sin tau)).
  pose proof (mnorm_nonneg _ (I (2^d))). pose proof (mnorm_nonneg _ M).
  nra.
Qed.

Lemma Vm_close : forall d tau hl j (X : Square (2^d)), WF_Matrix X -> 0 <= tau ->
  norm (2^d) (Mminus (Vm d tau hl j X) X) <= 4 * tau * norm (2^d) X.
Proof.
  intros d tau hl j X WX Ht. unfold Vm.
  set (U := Um d tau hl j).
  replace (Mminus (U × (X × U †)) X)
    with (Mminus U (I (2^d)) × (X × U †) .+ X × (Mminus (U †) (I (2^d)))).
  2: { unfold Mminus, Mopp. rewrite Mmult_plus_distr_r, Mmult_plus_distr_l.
       rewrite Mscale_mult_dist_l, Mscale_mult_dist_r, Mmult_1_l, Mmult_1_r by
         (unfold U, Um; auto with wf_db).
       set (B := X × U †). set (A := U × B). lma. }
  assert (HU : norm (2^d) (U †) = 1).
  { apply unitarymat_norm_eqone; [unfold U, Um; auto with wf_db | apply two_pow_pos |].
    apply Um_adj_unitary. }
  assert (HD : norm (2^d) (Mminus (U †) (I (2^d))) = norm (2^d) (Mminus U (I (2^d)))).
  { unfold norm. rewrite <- mnorm_adjoint. f_equal. unfold Mminus, Mopp.
    rewrite Mplus_adjoint, Mscale_adj, id_adjoint_eq, adjoint_involutive.
    f_equal. f_equal. lca. }
  pose proof (Um_close d tau hl j Ht) as HC. fold U in HC.
  eapply Rle_trans; [apply norm_tri |].
  eapply Rle_trans; [apply Rplus_le_compat; apply matnorm_mult_triangle_ineq |].
  rewrite HD.
  eapply Rle_trans; [apply Rplus_le_compat_l, Rmult_le_compat_l, HC; apply norm_nonneg |].
  eapply Rle_trans; [apply Rplus_le_compat_r, Rmult_le_compat_l, matnorm_mult_triangle_ineq;
                     apply norm_nonneg |].
  rewrite HU. pose proof (norm_nonneg _ X). pose proof (norm_nonneg _ (Mminus U (I (2^d)))).
  nra.
Qed.

Lemma Ei_iter : forall d s hl k (rho : Square (2^d)),
  Ei (2^d) (qdrift_round_ideal d s hl) k rho = qdrift_ideal_iter d s hl k rho.
Proof. induction k; intros; simpl; [reflexivity | rewrite IHk; reflexivity]. Qed.

(* Lemma 4.5 for MarQSim.  P is the flow kernel (rows sum to 1, keeps pi);
   the sampler uses K = r P + (1 - r) pi.  With tau = lam t / (N+1) the
   bound is O(lam^2 t^2 / (N (1 - r))). *)
Theorem marqsim_error_bound :
  forall d tau lam t (hl : norm_prog) r (P : nat -> nat -> R) N (rho : Square (2^d)),
    (forall a b, Rltb a b = true <-> a < b) ->
    0 <= tau -> lam > 0 -> lam = sum_w hl (length hl) ->
    INR (S N) * (tau / lam) = t ->
    WF_Matrix rho -> norm (2^d) rho <= 1 ->
    0 <= r <= 1 -> r * (1 + 4 * tau) < 1 ->
    (forall i j, (i < length hl)%nat -> (j < length hl)%nat -> 0 <= P i j) ->
    (forall i, (i < length hl)%nat -> rsum (length hl) (fun j => P i j) = 1) ->
    (forall j, (j < length hl)%nat ->
       rsum (length hl) (fun i => pim lam hl i * P i j) = pim lam hl j) ->
    norm (2^d) (Mminus (marqsim_avg d tau lam hl r P N rho) (qdrift_round_ideal d t hl rho))
    <= INR (S N) * (4 * tau * tau * exp (2 * tau))
       + INR N * (r * (4 * tau) * (2 * (4 * tau) / (1 - r * (1 + 4 * tau)))).
Proof.
  intros d tau lam t hl r P N rho HR Ht Hlam Hsum HN Hwf Hn Hr Hq HP0 HProw HPst.
  rewrite <- HN, <- qdrift_ideal_iter_full by exact Hwf.
  rewrite <- Ei_iter. unfold marqsim_avg.
  apply (chain_error (2^d) (length hl) (Vm d tau hl) (qdrift_round_ideal d (tau / lam) hl)
           (pim lam hl) P r (4 * tau) (4 * tau * tau * exp (2 * tau))).
  - intros. unfold Vm. apply conj_plus.
  - intros. unfold Vm. apply conj_scale.
  - intros. unfold Vm, Um. auto with wf_db.
  - intros. unfold Vm, Um. apply expH_conj_norm_le, hermitian_normten.
  - intros. apply Vm_close; auto.
  - intros. unfold qdrift_round_ideal. apply conj_minus.
  - intros. apply qdrift_round_ideal_norm_le.
  - intros X WX NX. rewrite <- round_msum. apply qdrift_round_bound; auto.
  - intros. unfold pim. apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; lra].
  - rewrite pim_sum, <- Hsum. field. lra.
  - exact HP0.
  - exact HProw.
  - exact HPst.
  - exact Hr.
  - lra.
  - exact Hq.
  - exact Hwf.
  - exact Hn.
Qed.

(* Same bound, with P given as a kernel in the sense of QBlueMarQSimProof.v,
   e.g. the transition matrix of a checked min-cost flow (QBlueMarQSimFlow.v). *)
Require Import QBlue.QBlueMarQSimProof.
Local Open Scope R_scope.

Lemma sum_first_S : forall m g, marqsim_sum_first (S m) g = g O + marqsim_sum_first m (fun i => g (S i)).
Proof. induction m; intros; simpl in *; [lra | rewrite IHm; simpl; lra]. Qed.

Lemma rsum_sum_first : forall m g, rsum m g = marqsim_sum_first m g.
Proof. induction m; intros; [reflexivity |]. rewrite sum_first_S. simpl. rewrite IHm. reflexivity. Qed.

Corollary marqsim_error_bound_kernel :
  forall d tau lam t (hl : norm_prog) r (P : MarQKernel) N (rho : Square (2^d)),
    (forall a b, Rltb a b = true <-> a < b) ->
    0 <= tau -> lam > 0 -> lam = sum_w hl (length hl) ->
    INR (S N) * (tau / lam) = t ->
    WF_Matrix rho -> norm (2^d) rho <= 1 ->
    0 <= r <= 1 -> r * (1 + 4 * tau) < 1 ->
    marqsim_stochastic_kernel (length hl) P ->
    marqsim_stationary_kernel (length hl) (pim lam hl) P ->
    norm (2^d) (Mminus (marqsim_avg d tau lam hl r P N rho) (qdrift_round_ideal d t hl rho))
    <= INR (S N) * (4 * tau * tau * exp (2 * tau))
       + INR N * (r * (4 * tau) * (2 * (4 * tau) / (1 - r * (1 + 4 * tau)))).
Proof.
  intros d tau lam t hl r P N rho HR Ht Hlam Hsum HN Hwf Hn Hr Hq HK HS.
  apply marqsim_error_bound; auto.
  - intros i j Hi Hj. apply (proj1 (HK i Hi)). exact Hj.
  - intros i Hi. rewrite rsum_sum_first. apply (proj2 (HK i Hi)).
  - intros j Hj. rewrite rsum_sum_first. apply HS. exact Hj.
Qed.
