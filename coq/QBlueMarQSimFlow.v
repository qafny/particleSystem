(* MarQSim's flow network, checked min-cost flow -> transition matrix.

   build_flow_graph (MarQsim/Marqsim.v, and networks.py) builds
     source -> B_i   capacity a_i, cost 0
     B_i -> C_j      for allowed i j, cost = gate cost of going from term i to j
     C_j -> sink     capacity a_j, cost 0
   with demand -S at the source and S at the sink, S = sum a_i.
   A flow that passes QBlueMinCostFlow.check is a minimum-cost flow, and the
   theorem at the end shows it also gives a stochastic transition matrix with
   stationary distribution a_i / S, via marqsim_flow_network_correct.
   Nodes are numbered: source 0, sink 1, B_i = 2 + i, C_j = 2 + n + j. *)
From Coq Require Import List ZArith Lia Bool Reals Lra.
Import ListNotations.
Require Import QBlue.QBlueMinCostFlow.
Require Import QBlue.QBlueMarQSimProof.

Open Scope Z_scope.

Lemma zsum_cons : forall {A} (h : A -> Z) x l, zsum h (x :: l) = h x + zsum h l.
Proof. reflexivity. Qed.

Lemma zsum_app : forall {A} (h : A -> Z) l1 l2, zsum h (l1 ++ l2) = zsum h l1 + zsum h l2.
Proof. intros. induction l1; simpl; lia. Qed.

Lemma zsum_map : forall {A B} (h : B -> Z) (g : A -> B) l, zsum h (map g l) = zsum (fun x => h (g x)) l.
Proof. intros. induction l; simpl; lia. Qed.

Lemma zsum_flat_map : forall {A B} (h : B -> Z) (g : A -> list B) l,
  zsum h (flat_map g l) = zsum (fun x => zsum h (g x)) l.
Proof. intros. induction l; simpl; [lia |]. rewrite zsum_app. lia. Qed.

Lemma zsum_pick_in : forall (h : nat -> Z) k l, NoDup l -> In k l ->
  zsum (fun x => if Nat.eqb k x then h x else 0) l = h k.
Proof.
  intros h k l Hnd Hin. induction l as [| x l IH]; [destruct Hin |].
  inversion Hnd as [| ? ? Hx Hnd']; subst. simpl.
  destruct (Nat.eqb_spec k x) as [-> | Hne].
  - rewrite zsum_zero; [lia |]. intros y Hy. destruct (Nat.eqb_spec x y); [subst; contradiction | auto].
  - destruct Hin as [-> | Hin]; [contradiction |]. rewrite IH; auto.
Qed.

(* if x_i <= c_i and the totals agree, every x_i = c_i *)
Lemma zsum_saturate : forall (x c : nat -> Z) l,
  (forall i, In i l -> x i <= c i) -> zsum x l = zsum c l -> forall i, In i l -> x i = c i.
Proof.
  intros x c l. induction l as [| k l IH]; intros Hle Hs i Hi; [destruct Hi |].
  rewrite !zsum_cons in Hs.
  assert (zsum x l <= zsum c l).
  { assert (0 <= zsum (fun j => c j - x j) l) by (apply zsum_nonneg; intros; specialize (Hle x0 (or_intror H)); lia).
    rewrite zsum_minus in H. lia. }
  pose proof (Hle k (or_introl eq_refl)).
  destruct Hi as [-> | Hi]; [lia |].
  apply IH; [intros j Hj; apply Hle; simpl; auto | lia | exact Hi].
Qed.

Section Transport.
Variable n : nat.
Variable a : nat -> Z.
Variable allowed : nat -> nat -> bool.
Variable mcap mcost : nat -> nat -> Z.

Definition idx := seq 0 n.
Definition bnode i := (2 + i)%nat.
Definition cnode j := (2 + n + j)%nat.
Definition src_edge i := {| esrc := 0; edst := bnode i; ecap := a i; ecost := 0 |}.
Definition snk_edge j := {| esrc := cnode j; edst := 1; ecap := a j; ecost := 0 |}.
Definition mid_edge i j := {| esrc := bnode i; edst := cnode j; ecap := mcap i j; ecost := mcost i j |}.

Definition mid_edges :=
  flat_map (fun i => flat_map (fun j => if allowed i j then [mid_edge i j] else []) idx) idx.
Definition tedges := map src_edge idx ++ mid_edges ++ map snk_edge idx.
Definition tnodes := seq 0 (2 + n + n).
Definition total := zsum a idx.
Definition tdemand v := if Nat.eqb v 0 then - total else if Nat.eqb v 1 then total else 0.

(* the flow from B_i to C_j, 0 on edges that are not there *)
Definition fmid (f : edge -> Z) i j := if allowed i j then f (mid_edge i j) else 0.

Lemma zsum_if_list : forall (h : edge -> Z) (b : bool) e, zsum h (if b then [e] else []) = if b then h e else 0.
Proof. intros. destruct b; simpl; lia. Qed.

Lemma tclosed : closed tnodes tedges.
Proof.
  split; [apply seq_NoDup |].
  intros e He. unfold tnodes. rewrite !in_seq.
  unfold tedges in He. apply in_app_or in He as [He | He]; [| apply in_app_or in He as [He | He]].
  - apply in_map_iff in He as [i [<- Hi]]. unfold idx in Hi. apply in_seq in Hi. simpl. unfold bnode. lia.
  - unfold mid_edges in He. apply in_flat_map in He as [i [Hi He]]. apply in_flat_map in He as [j [Hj He]].
    unfold idx in Hi, Hj. apply in_seq in Hi. apply in_seq in Hj.
    destruct (allowed i j); [| destruct He]. destruct He as [<- | []]. simpl. unfold bnode, cnode. lia.
  - apply in_map_iff in He as [j [<- Hj]]. unfold idx in Hj. apply in_seq in Hj. simpl. unfold cnode. lia.
Qed.

(* any sum over the edges, split into source, middle and sink edges *)
Lemma tsum : forall h, zsum h tedges
  = zsum (fun i => h (src_edge i)) idx
    + zsum (fun i => zsum (fun j => if allowed i j then h (mid_edge i j) else 0) idx) idx
    + zsum (fun j => h (snk_edge j)) idx.
Proof.
  intros h. unfold tedges, mid_edges. rewrite !zsum_app, !zsum_map, zsum_flat_map.
  rewrite (zsum_ext (fun x => zsum h (flat_map _ idx)) (fun i => zsum (fun j => if allowed i j then h (mid_edge i j) else 0) idx)).
  - lia.
  - intros i _. rewrite zsum_flat_map. apply zsum_ext. intros j _. apply zsum_if_list.
Qed.

Lemma zero1 : forall {A} (l : list A), zsum (fun _ => 0) l = 0.
Proof. intros. apply zsum_zero. auto. Qed.

Lemma zero2 : forall (l1 l2 : list nat), zsum (fun i => zsum (fun j => if allowed i j then 0 else 0) l2) l1 = 0.
Proof. intros. apply zsum_zero. intros. apply zsum_zero. intros. destruct (allowed _ _); auto. Qed.

Lemma in_idx : forall k, In k idx <-> (k < n)%nat.
Proof. intros. unfold idx. rewrite in_seq. lia. Qed.

Ltac go := intros; unfold inflow, outflow; rewrite !tsum;
  cbn [esrc edst src_edge snk_edge mid_edge bnode cnode Nat.add Nat.eqb]; rewrite ?zero1, ?zero2.

(* the four kinds of nodes, one balance equation each *)
Lemma bal_source : forall f, inflow tedges f 0 - outflow tedges f 0 = - zsum (fun i => f (src_edge i)) idx.
Proof. go. lia. Qed.

Lemma bal_sink : forall f, inflow tedges f 1 - outflow tedges f 1 = zsum (fun j => f (snk_edge j)) idx.
Proof. go. lia. Qed.

Lemma bal_b : forall f i, (i < n)%nat ->
  inflow tedges f (bnode i) - outflow tedges f (bnode i) = f (src_edge i) - zsum (fmid f i) idx.
Proof.
  go. rename H into Hi.
  assert (Hin : In i idx) by (apply in_idx; exact Hi).
  replace (zsum (fun i0 => if (i0 =? i)%nat then f (src_edge i0) else 0) idx) with (f (src_edge i)).
  2: { rewrite <- (zsum_pick_in (fun x => f (src_edge x)) i idx (seq_NoDup _ _) Hin).
       apply zsum_ext. intros x _. rewrite Nat.eqb_sym. reflexivity. }
  replace (zsum (fun i0 => zsum (fun j => if allowed i0 j then if (n + j =? i)%nat then f (mid_edge i0 j) else 0
                                           else 0) idx) idx) with 0.
  2: { symmetry. apply zsum_zero. intros x _. apply zsum_zero. intros j _.
       destruct (allowed x j); auto. destruct (Nat.eqb_spec (n + j) i); auto. lia. }
  replace (zsum (fun j => if (n + j =? i)%nat then f (snk_edge j) else 0) idx) with 0.
  2: { symmetry. apply zsum_zero. intros j _. destruct (Nat.eqb_spec (n + j) i); auto. lia. }
  replace (zsum (fun i0 => zsum (fun j => if allowed i0 j then if (i0 =? i)%nat then f (mid_edge i0 j) else 0
                                           else 0) idx) idx) with (zsum (fmid f i) idx).
  2: { rewrite <- (zsum_pick_in (fun x => zsum (fmid f x) idx) i idx (seq_NoDup _ _) Hin).
       apply zsum_ext. intros x _. rewrite Nat.eqb_sym.
       destruct (Nat.eqb_spec i x) as [-> | Hne].
       - rewrite Nat.eqb_refl. apply zsum_ext. intros j _. unfold fmid. destruct (allowed x j); auto.
       - replace (x =? i)%nat with false by (symmetry; apply Nat.eqb_neq; auto).
         symmetry. apply zsum_zero. intros j _. destruct (allowed x j); auto. }
  lia.
Qed.

Lemma bal_c : forall f j, (j < n)%nat ->
  inflow tedges f (cnode j) - outflow tedges f (cnode j) = zsum (fun i => fmid f i j) idx - f (snk_edge j).
Proof.
  go. rename H into Hj.
  assert (Hin : In j idx) by (apply in_idx; exact Hj).
  replace (zsum (fun i => if (i =? n + j)%nat then f (src_edge i) else 0) idx) with 0.
  2: { symmetry. apply zsum_zero. intros x Hx. apply in_idx in Hx. destruct (Nat.eqb_spec x (n + j)); auto. lia. }
  replace (zsum (fun i => zsum (fun j0 => if allowed i j0 then if (i =? n + j)%nat then f (mid_edge i j0) else 0
                                          else 0) idx) idx) with 0.
  2: { symmetry. apply zsum_zero. intros x Hx. apply in_idx in Hx. apply zsum_zero. intros k _.
       destruct (allowed x k); auto. destruct (Nat.eqb_spec x (n + j)); auto. lia. }
  replace (zsum (fun j0 => if (n + j0 =? n + j)%nat then f (snk_edge j0) else 0) idx) with (f (snk_edge j)).
  2: { rewrite <- (zsum_pick_in (fun x => f (snk_edge x)) j idx (seq_NoDup _ _) Hin).
       apply zsum_ext. intros x _. destruct (Nat.eqb_spec (n + x) (n + j)); destruct (Nat.eqb_spec j x); auto; lia. }
  replace (zsum (fun i => zsum (fun j0 => if allowed i j0 then if (n + j0 =? n + j)%nat then f (mid_edge i j0) else 0
                                          else 0) idx) idx) with (zsum (fun i => fmid f i j) idx).
  2: { apply zsum_ext. intros x _. unfold fmid.
       rewrite <- (zsum_pick_in (fun k => if allowed x k then f (mid_edge x k) else 0) j idx (seq_NoDup _ _) Hin).
       apply zsum_ext. intros k _. destruct (allowed x k); destruct (Nat.eqb_spec (n + k) (n + j));
         destruct (Nat.eqb_spec j k); auto; lia. }
  unfold fmid. lia.
Qed.

Lemma total_pos : forall i, (i < n)%nat -> (forall k, (k < n)%nat -> 0 < a k) -> 0 < total.
Proof.
  intros i Hi Ha. unfold total.
  assert (H : forall l, (forall k, In k l -> 0 < a k) -> forall k, In k l -> a k <= zsum a l).
  { induction l as [| x l IH]; intros Hp k Hk; [destruct Hk |]. rewrite zsum_cons.
    assert (0 <= zsum a l) by (apply zsum_nonneg; intros; apply Z.lt_le_incl, Hp; simpl; auto).
    destruct Hk as [-> | Hk]; [lia |]. pose proof (Hp x (or_introl eq_refl)).
    pose proof (IH (fun y Hy => Hp y (or_intror Hy)) k Hk). lia. }
  assert (Hk : forall k, In k idx -> 0 < a k) by (intros k Hk; unfold idx in Hk; apply in_seq in Hk; apply Ha; lia).
  pose proof (H idx Hk i ltac:(unfold idx; apply in_seq; lia)). pose proof (Hk i ltac:(unfold idx; apply in_seq; lia)).
  lia.
Qed.

(* a feasible flow saturates the source and sink edges, so the B -> C part has
   row sums a_i and column sums a_j *)
Lemma feasible_margins : forall f, feasible tnodes tdemand tedges f ->
  (forall i j, In (mid_edge i j) tedges -> 0 <= f (mid_edge i j)) /\
  (forall i, (i < n)%nat -> zsum (fmid f i) idx = a i) /\
  (forall j, (j < n)%nat -> zsum (fun i => fmid f i j) idx = a j).
Proof.
  intros f [Hcap Hbal].
  assert (Hnode : forall v, (v < 2 + n + n)%nat -> In v tnodes) by (intros; unfold tnodes; apply in_seq; lia).
  assert (Hsrc : forall i, In i idx -> f (src_edge i) = a i).
  { apply (zsum_saturate (fun i => f (src_edge i)) a).
    - intros i Hi. apply (Hcap (src_edge i)). unfold tedges. apply in_or_app. left. apply in_map. exact Hi.
    - pose proof (Hbal 0%nat (Hnode 0%nat ltac:(lia))). rewrite bal_source in H. unfold tdemand in H. cbn [Nat.eqb Nat.add] in H.
      unfold total in H. lia. }
  assert (Hsnk : forall j, In j idx -> f (snk_edge j) = a j).
  { apply (zsum_saturate (fun j => f (snk_edge j)) a).
    - intros j Hj. apply (Hcap (snk_edge j)). unfold tedges. apply in_or_app. right. apply in_or_app. right.
      apply in_map. exact Hj.
    - pose proof (Hbal 1%nat (Hnode 1%nat ltac:(lia))). rewrite bal_sink in H. unfold tdemand in H. cbn [Nat.eqb Nat.add] in H.
      unfold total in H. lia. }
  split; [| split].
  - intros i j He. apply (Hcap _ He).
  - intros i Hi. pose proof (Hbal (bnode i) (Hnode (bnode i) ltac:(unfold bnode; lia))) as H.
    rewrite bal_b in H by exact Hi. unfold tdemand, bnode in H. cbn [Nat.eqb Nat.add] in H.
    rewrite Hsrc in H by (unfold idx; apply in_seq; lia). lia.
  - intros j Hj. pose proof (Hbal (cnode j) (Hnode (cnode j) ltac:(unfold cnode; lia))) as H.
    rewrite bal_c in H by exact Hj. unfold tdemand, cnode in H. cbn [Nat.eqb Nat.add] in H.
    rewrite Hsnk in H by (unfold idx; apply in_seq; lia). lia.
Qed.

Open Scope R_scope.

Definition pi_r (i : nat) : R := IZR (a i) / IZR total.
Definition flow_r (f : edge -> Z) (i j : nat) : R := IZR (fmid f i j) / IZR total.

Lemma sum_first_IZR : forall (g : nat -> Z) m c,
  marqsim_sum_first m (fun i => IZR (g i) / c) = IZR (zsum g (seq 0 m)) / c.
Proof.
  intros g m c. induction m as [| m IH].
  - simpl. unfold Rdiv. ring.
  - rewrite seq_S, zsum_app. simpl. rewrite IH, plus_IZR, plus_IZR. unfold Rdiv. ring.
Qed.

(* the checked networkx answer is a min-cost flow and gives MarQSim's kernel *)
Theorem marqsim_checked_flow : forall (f : edge -> Z) (p : nat -> Z),
  (forall i, (i < n)%nat -> (0 < a i)%Z) ->
  check tnodes tdemand tedges f p = true ->
  (forall f', feasible tnodes tdemand tedges f' -> (cost tedges f <= cost tedges f')%Z) /\
  marqsim_stochastic_kernel n (marqsim_flow_transition pi_r (flow_r f)) /\
  marqsim_stationary_kernel n pi_r (marqsim_flow_transition pi_r (flow_r f)).
Proof.
  intros f p Ha Hc.
  destruct (check_sound tnodes tdemand tedges f p tclosed Hc) as [Hf Hopt].
  destruct (feasible_margins f Hf) as [Hnn [Hrow Hcol]].
  split; [exact Hopt |].
  apply marqsim_flow_network_correct.
  - intros i Hi. unfold pi_r. apply Rdiv_lt_0_compat; apply IZR_lt; [apply Ha; exact Hi | apply (total_pos i Hi Ha)].
  - intros i j Hi Hj. unfold flow_r, fmid. apply Rmult_le_pos.
    + apply IZR_le. destruct (allowed i j) eqn:E; [| lia]. apply Hnn. unfold tedges. apply in_or_app. right.
      apply in_or_app. left. unfold mid_edges. apply in_flat_map. exists i. split; [unfold idx; apply in_seq; lia |].
      apply in_flat_map. exists j. split; [unfold idx; apply in_seq; lia | rewrite E; left; reflexivity].
    + left. apply Rinv_0_lt_compat. apply IZR_lt. apply (total_pos i Hi Ha).
  - intros i Hi. unfold flow_r. rewrite sum_first_IZR. fold idx. rewrite Hrow by exact Hi. reflexivity.
  - intros j Hj. unfold flow_r. rewrite (sum_first_IZR (fun i => fmid f i j)). fold idx. rewrite Hcol by exact Hj.
    reflexivity.
Qed.

End Transport.
