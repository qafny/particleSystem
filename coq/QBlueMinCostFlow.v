(* Minimum-cost flow, as used by MarQSim to build its transition matrix.

   networkx.network_simplex is not verified here. Instead we check its answer:
   given the flow and a set of node potentials (the dual solution), the
   checker below tests feasibility and complementary slackness, and
   check_sound proves that a flow passing the check has the smallest cost
   among all feasible flows. So nothing about the solver itself is trusted;
   a wrong answer is rejected.

   Conventions follow networkx: demand v = inflow - outflow, and an edge
   carries 0 <= flow <= capacity. *)
From Coq Require Import List ZArith Lia Bool.
Import ListNotations.
Open Scope Z_scope.

Record edge := { esrc : nat; edst : nat; ecap : Z; ecost : Z }.

Definition zsum {A} (h : A -> Z) (l : list A) : Z := fold_right (fun x acc => h x + acc) 0 l.

Lemma zsum_ext : forall {A} (h1 h2 : A -> Z) l,
  (forall x, In x l -> h1 x = h2 x) -> zsum h1 l = zsum h2 l.
Proof.
  intros A h1 h2 l H. induction l as [| x l IH]; simpl; auto.
  rewrite H, IH; auto; [intros; apply H |]; simpl; auto.
Qed.

Lemma zsum_plus : forall {A} (h1 h2 : A -> Z) l,
  zsum (fun x => h1 x + h2 x) l = zsum h1 l + zsum h2 l.
Proof. intros. induction l; simpl; lia. Qed.

Lemma zsum_minus : forall {A} (h1 h2 : A -> Z) l,
  zsum (fun x => h1 x - h2 x) l = zsum h1 l - zsum h2 l.
Proof. intros. induction l; simpl; lia. Qed.

Lemma zsum_zero : forall {A} (h : A -> Z) l, (forall x, In x l -> h x = 0) -> zsum h l = 0.
Proof. intros A h l H. rewrite (zsum_ext h (fun _ => 0)) by auto. clear H. induction l; simpl; lia. Qed.

Lemma zsum_nonneg : forall {A} (h : A -> Z) l, (forall x, In x l -> 0 <= h x) -> 0 <= zsum h l.
Proof.
  intros A h l H. induction l as [| x l IH]; simpl; [lia |].
  pose proof (H x (or_introl eq_refl)). pose proof (IH (fun y Hy => H y (or_intror Hy))). lia.
Qed.

(* summing p v * c over a duplicate-free list that contains s, picking out v = s *)
Lemma zsum_pick : forall (p : nat -> Z) c s l, NoDup l -> In s l ->
  zsum (fun v => if Nat.eqb s v then p v * c else 0) l = p s * c.
Proof.
  intros p c s l Hnd Hin. induction l as [| v l IH]; [destruct Hin |].
  inversion Hnd as [| ? ? Hv Hnd']; subst. simpl.
  destruct (Nat.eqb_spec s v) as [-> | Hne].
  - rewrite zsum_zero; [lia |]. intros w Hw.
    destruct (Nat.eqb_spec v w); [subst; contradiction | reflexivity].
  - destruct Hin as [-> | Hin]; [contradiction |]. rewrite IH; auto.
Qed.

Section MCF.
Variable nodes : list nat.
Variable demand : nat -> Z.

Definition inflow (l : list edge) (f : edge -> Z) v :=
  zsum (fun e => if Nat.eqb (edst e) v then f e else 0) l.
Definition outflow (l : list edge) (f : edge -> Z) v :=
  zsum (fun e => if Nat.eqb (esrc e) v then f e else 0) l.

Definition feasible (l : list edge) (f : edge -> Z) : Prop :=
  (forall e, In e l -> 0 <= f e <= ecap e) /\
  (forall v, In v nodes -> inflow l f v - outflow l f v = demand v).

Definition cost (l : list edge) (f : edge -> Z) : Z := zsum (fun e => f e * ecost e) l.

Definition rcost (p : nat -> Z) (e : edge) : Z := ecost e + p (esrc e) - p (edst e).

(* complementary slackness *)
Definition slack (l : list edge) (f : edge -> Z) (p : nat -> Z) : Prop :=
  forall e, In e l -> (0 < rcost p e -> f e = 0) /\ (rcost p e < 0 -> f e = ecap e).

Definition closed (l : list edge) : Prop :=
  NoDup nodes /\ forall e, In e l -> In (esrc e) nodes /\ In (edst e) nodes.

(* the potentials telescope: pushing g along an edge u -> v changes
   sum_v p(v) * (out - in) by g * (p u - p v) *)
Lemma potential_sum : forall l (g : edge -> Z) (p : nat -> Z), closed l ->
  zsum (fun e => g e * (p (esrc e) - p (edst e))) l
  = zsum (fun v => p v * (outflow l g v - inflow l g v)) nodes.
Proof.
  intros l g p [Hnd Hcl]. induction l as [| e l IH].
  - unfold outflow, inflow. simpl. rewrite zsum_zero; [lia |]. intros. lia.
  - destruct (Hcl e (or_introl eq_refl)) as [Hs Hd].
    assert (E : zsum (fun v => p v * (outflow (e :: l) g v - inflow (e :: l) g v)) nodes
                = zsum (fun v => p v * (outflow l g v - inflow l g v)) nodes
                  + p (esrc e) * g e - p (edst e) * g e).
    { rewrite (zsum_ext _ (fun v => p v * (outflow l g v - inflow l g v)
                                   + ((if Nat.eqb (esrc e) v then p v * g e else 0)
                                      - (if Nat.eqb (edst e) v then p v * g e else 0)))).
      - rewrite zsum_plus, zsum_minus, !zsum_pick by auto. ring.
      - intros v _. unfold outflow, inflow. simpl.
        destruct (Nat.eqb (esrc e) v); destruct (Nat.eqb (edst e) v); ring. }
    rewrite E. simpl. rewrite IH by (intros; apply Hcl; simpl; auto). ring.
Qed.

Theorem slack_optimal : forall l f f' p, closed l ->
  feasible l f -> slack l f p -> feasible l f' -> cost l f <= cost l f'.
Proof.
  intros l f f' p Hcl [Hcap Hbal] Hsl [Hcap' Hbal'].
  set (g := fun e => f' e - f e).
  (* cost f' - cost f splits into a reduced-cost part and a potential part *)
  assert (Hsplit : cost l f' - cost l f
                   = zsum (fun e => g e * rcost p e) l - zsum (fun e => g e * (p (esrc e) - p (edst e))) l).
  { unfold cost. rewrite <- !zsum_minus. apply zsum_ext. intros e _. unfold g, rcost. lia. }
  assert (Hpot : zsum (fun e => g e * (p (esrc e) - p (edst e))) l = 0).
  { rewrite potential_sum by exact Hcl. apply zsum_zero. intros v Hv.
    assert (outflow l g v - inflow l g v
            = (inflow l f v - outflow l f v) - (inflow l f' v - outflow l f' v)).
    { unfold outflow, inflow, g. rewrite <- !zsum_minus. apply zsum_ext. intros e _.
      destruct (Nat.eqb (esrc e) v); destruct (Nat.eqb (edst e) v); lia. }
    rewrite H, Hbal, Hbal' by exact Hv. lia. }
  assert (Hred : 0 <= zsum (fun e => g e * rcost p e) l).
  { apply zsum_nonneg. intros e He. unfold g.
    destruct (Hsl e He) as [H1 H2]. pose proof (Hcap e He). pose proof (Hcap' e He).
    destruct (Z_lt_le_dec 0 (rcost p e)) as [Hp | Hp]; [rewrite (H1 Hp); nia |].
    destruct (Z_lt_le_dec (rcost p e) 0) as [Hn | Hn]; [rewrite (H2 Hn); nia |].
    assert (rcost p e = 0) by lia. nia. }
  lia.
Qed.

(* executable check of a solver's answer *)
Definition check (l : list edge) (f : edge -> Z) (p : nat -> Z) : bool :=
  forallb (fun e => (0 <=? f e) && (f e <=? ecap e)
                    && (negb (0 <? rcost p e) || (f e =? 0))
                    && (negb (rcost p e <? 0) || (f e =? ecap e))) l
  && forallb (fun v => inflow l f v - outflow l f v =? demand v) nodes.

Lemma check_feasible_slack : forall l f p, check l f p = true -> feasible l f /\ slack l f p.
Proof.
  intros l f p H. unfold check in H. apply andb_true_iff in H as [He Hv].
  rewrite forallb_forall in He, Hv.
  split; [split |].
  - intros e Hin. specialize (He e Hin). repeat rewrite andb_true_iff in He.
    destruct He as [[[A B] _] _]. apply Z.leb_le in A. apply Z.leb_le in B. lia.
  - intros v Hin. apply Z.eqb_eq. exact (Hv v Hin).
  - intros e Hin. specialize (He e Hin). repeat rewrite andb_true_iff in He.
    destruct He as [[_ C] D]. apply orb_true_iff in C. apply orb_true_iff in D.
    split; intros Hr.
    + destruct C as [C | C]; [apply negb_true_iff, Z.ltb_ge in C; lia | apply Z.eqb_eq; exact C].
    + destruct D as [D | D]; [apply negb_true_iff, Z.ltb_ge in D; lia | apply Z.eqb_eq; exact D].
Qed.

(* the guarantee we rely on: a checked answer is a minimum-cost feasible flow *)
Theorem check_sound : forall l f p, closed l -> check l f p = true ->
  feasible l f /\ forall f', feasible l f' -> cost l f <= cost l f'.
Proof.
  intros l f p Hcl Hc. destruct (check_feasible_slack l f p Hc) as [Hf Hs].
  split; [exact Hf |]. intros f' Hf'. eapply slack_optimal; eauto.
Qed.

End MCF.
