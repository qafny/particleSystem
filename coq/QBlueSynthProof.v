(* Correctness of analog synthesis (paper's Algorithms 2 and 3, Lemma 4.7).

   An analog schedule is a list of ugates (t, P), each run as exp(-i t P).
   We read a list as the composition U1 ∘ U2 ∘ ... (the paper's ∘, Fig. 5),
   i.e. the matrix product in list order.  For the IBM backend
   (synth_analog_ibm_single) and the Indiana backend
   (synth_analog_indiana_single) we show the schedule for t P equals
   exp(-i t P) up to a global phase.

   An earlier version of this file proved an older digital circuit; that is
   now QBlueSynthDigitalProof.v. *)

Require Import Reals.
Require Import QuantumLib.Matrix.
Require Import QuantumLib.Quantum.
Require Import QuantumLib.Proportional.
Require Import Lia Lra.

Require Import QBlue.QBlueUtility.
Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueSynth.
Require Import QBlue.QBlueProofUtility.
Require Import QBlue.QBluePauliExp.

Import ListNotations.
Local Open Scope C_scope.

(* ---------- 2x2 matrices by entries ---------- *)

Definition m2 (a b c d : C) : Square 2 :=
  fun x y => match x, y with 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d | _, _ => C0 end%nat.

Lemma m2_mult : forall a b c d e f g h,
  m2 a b c d × m2 e f g h = m2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h).
Proof. intros. prep_matrix_equality. unfold m2, Mmult. destruct x as [|[|x]], y as [|[|y]]; simpl; lca. Qed.

Lemma m2_plus : forall a b c d e f g h, m2 a b c d .+ m2 e f g h = m2 (a + e) (b + f) (c + g) (d + h).
Proof. intros. prep_matrix_equality. unfold m2, Mplus. destruct x as [|[|x]], y as [|[|y]]; simpl; lca. Qed.

Lemma m2_scale : forall k a b c d, k .* m2 a b c d = m2 (k * a) (k * b) (k * c) (k * d).
Proof. intros. prep_matrix_equality. unfold m2, scale. destruct x as [|[|x]], y as [|[|y]]; simpl; lca. Qed.

Lemma I_m2 : I 2 = m2 C1 C0 C0 C1.
Proof.
  prep_matrix_equality. unfold m2, I.
  destruct x as [|[|x]], y as [|[|y]]; simpl; try reflexivity. destruct (x =? y); reflexivity.
Qed.

Lemma X_m2 : σx = m2 C0 C1 C1 C0.
Proof. prep_matrix_equality. unfold m2, σx. destruct x as [|[|x]], y as [|[|y]]; reflexivity. Qed.

Lemma Y_m2 : σy = m2 C0 (- Ci) Ci C0.
Proof. prep_matrix_equality. unfold m2, σy. destruct x as [|[|x]], y as [|[|y]]; reflexivity. Qed.

Lemma Z_m2 : σz = m2 C1 C0 C0 (- C1).
Proof. prep_matrix_equality. unfold m2, σz. destruct x as [|[|x]], y as [|[|y]]; reflexivity. Qed.

Lemma H_m2 : hadamard = m2 (C1 / √ 2) (C1 / √ 2) (C1 / √ 2) (- (C1 / √ 2)).
Proof. prep_matrix_equality. unfold m2, hadamard. destruct x as [|[|x]], y as [|[|y]]; reflexivity. Qed.

Lemma P_m2 : forall a, phase_shift a = m2 C1 C0 C0 (Cexp a).
Proof. intros. prep_matrix_equality. unfold m2, phase_shift. destruct x as [|[|x]], y as [|[|y]]; reflexivity. Qed.

Lemma c4 : RtoC (cos (PI / 4)) = / √ 2.
Proof.
  rewrite cos_PI4. replace (1 / sqrt 2)%R with (/ sqrt 2)%R by (field; apply sqrt2_neq_0).
  rewrite RtoC_inv; try reflexivity; try apply sqrt2_neq_0.
Qed.

Lemma s4 : RtoC (sin (PI / 4)) = / √ 2.
Proof.
  rewrite sin_PI4. replace (1 / sqrt 2)%R with (/ sqrt 2)%R by (field; apply sqrt2_neq_0).
  rewrite RtoC_inv; try reflexivity; try apply sqrt2_neq_0.
Qed.

Lemma c7 : RtoC (cos (7 * PI / 4)) = / √ 2.
Proof.
  replace (7 * PI / 4)%R with (- (PI / 4) + 2 * INR 1 * PI)%R by (simpl; lra).
  rewrite cos_period, cos_neg. apply c4.
Qed.

Lemma s7 : RtoC (sin (7 * PI / 4)) = - / √ 2.
Proof.
  replace (7 * PI / 4)%R with (- (PI / 4) + 2 * INR 1 * PI)%R by (simpl; lra).
  rewrite sin_period, sin_neg, RtoC_opp, s4. reflexivity.
Qed.

Lemma Cexp_m2 : Cexp (- (PI / 2)) = - Ci.
Proof. unfold Cexp. rewrite cos_neg, sin_neg, cos_PI2, sin_PI2. lca. Qed.

Lemma Cexp_cs : forall a, Cexp a = RtoC (cos a) + RtoC (sin a) * Ci.
Proof. intros. unfold Cexp. lca. Qed.

Lemma Cexp_p4 : Cexp (PI / 4) = / √ 2 + / √ 2 * Ci.
Proof. rewrite Cexp_cs, c4, s4. reflexivity. Qed.

Lemma Cexp_m4 : Cexp (- (PI / 4)) = / √ 2 - / √ 2 * Ci.
Proof. rewrite Cexp_cs, cos_neg, sin_neg, RtoC_opp, c4, s4. lca. Qed.

Ltac m2s := rewrite ?I_m2, ?X_m2, ?Y_m2, ?Z_m2, ?H_m2, ?P_m2;
  rewrite ?Cexp_m2, ?Cexp_p4, ?Cexp_m4, ?Cexp_PI2;
  repeat (rewrite ?m2_scale, ?m2_plus, ?m2_mult);
  f_equal; C_field_simplify; try lca; try nonzero.

(* one-qubit exponential exp(-i t P) = cos t I - i sin t P *)
Definition e1 (t : R) (P : Square 2) : Square 2 :=
  RtoC (cos t) .* I 2 .+ (- Ci * RtoC (sin t)) .* P.

Definition Hx : Square 2 := e1 (PI / 4) σx × e1 (PI / 4) σz × e1 (PI / 4) σx.

Lemma Hx_eq : Hx = Cexp (- (PI / 2)) .* hadamard.
Proof. unfold Hx, e1. rewrite c4, s4. m2s. Qed.

Lemma Sx_eq : e1 (PI / 4) σz = Cexp (- (PI / 4)) .* phase_shift (PI / 2).
Proof. unfold e1. rewrite c4, s4. m2s. Qed.

Lemma Sdx_eq : e1 (7 * PI / 4) σz = Cexp (PI / 4) .* phase_shift (- (PI / 2)).
Proof. unfold e1. rewrite c7, s7. m2s. Qed.

(* ---------- schedules ---------- *)

Definition ugm (n : nat) (u : ugate) : Square (2 ^ n) := expH (2 ^ n) (fst u) (pstr n (snd u)).

Fixpoint ugsm (n : nat) (l : list ugate) : Square (2 ^ n) :=
  match l with
  | [] => I (2 ^ n)
  | u :: l' => ugm n u × ugsm n l'
  end.

Lemma WF_ugm : forall n u, WF_Matrix (ugm n u).
Proof. intros. apply WF_expH. Qed.

Lemma WF_ugsm : forall n l, WF_Matrix (ugsm n l).
Proof. induction l; simpl; auto using WF_ugm with wf_db. Qed.

Lemma ugsm_app : forall n l1 l2, ugsm n (l1 ++ l2) = ugsm n l1 × ugsm n l2.
Proof.
  induction l1; intros; simpl.
  - symmetry. apply Mmult_1_l, WF_ugsm.
  - rewrite IHl1, Mmult_assoc. reflexivity.
Qed.

Definition delta (q : nat) (A : Square 2) : nat -> Square 2 := fun r => if r =? q then A else I 2.

Lemma expH_single : forall n q t g, (q < n)%nat ->
  (forall r, (r < n)%nat -> r <> q -> g r = paulii) ->
  expH (2 ^ n) t (pstr n g) = tens n (delta q (e1 t (pauli2mat (g q)))).
Proof.
  intros n q t g Hq Hg. rewrite expH_pstr.
  assert (HI : I (2 ^ n) = tens n (fun _ => I 2)) by (symmetry; apply tens_I; auto).
  rewrite HI. unfold pstr.
  rewrite <- (tens_scale n (fun _ => I 2) q (RtoC (cos t))) by exact Hq.
  rewrite <- (tens_scale n (fun r => pauli2mat (g r)) q (- Ci * RtoC (sin t))) by exact Hq.
  rewrite (tens_plus n _ _ q Hq).
  - apply tens_ext. intros r Hr. unfold delta, e1. destruct (Nat.eqb_spec r q); [subst; reflexivity |].
    try rewrite Hg by auto; reflexivity.
  - intros r Hr Hne. destruct (Nat.eqb_spec r q); [lia |]. try rewrite Hg by auto; reflexivity.
Qed.

Lemma WF_tens_delta : forall n q A, WF_Matrix A -> WF_Matrix (tens n (delta q A)).
Proof. intros. apply WF_tens. intros. unfold delta. destruct (_ =? _); auto with wf_db. Qed.

Lemma tens_delta_mult : forall n q A B,
  tens n (delta q A) × tens n (delta q B) = tens n (delta q (A × B)).
Proof.
  intros. rewrite tens_mult. apply tens_ext. intros r Hr. unfold delta.
  destruct (r =? q); [reflexivity | apply Mmult_1_l, WF_I].
Qed.

(* scalars per qubit come out as a product *)
Fixpoint cprod (n : nat) (k : nat -> C) : C :=
  match n with 0 => C1 | S m => cprod m k * k m end.

Lemma tens_scale_all : forall n (k : nat -> C) A,
  tens n (fun r => k r .* A r) = cprod n k .* tens n A.
Proof.
  induction n; intros; simpl.
  - rewrite Mscale_1_l. reflexivity.
  - rewrite IHn. restore_dims. rewrite Mscale_kron_dist_l, Mscale_kron_dist_r, Mscale_assoc. reflexivity.
Qed.

Lemma cprod_sign : forall n (k : nat -> C), (forall r, k r = C1 \/ k r = - C1) ->
  exists a, cprod n k = Cexp a.
Proof.
  induction n; intros k Hk; simpl.
  - exists 0%R. rewrite Cexp_0. reflexivity.
  - destruct (IHn k Hk) as [a Ha]. rewrite Ha. destruct (Hk n) as [-> | ->].
    + exists a. lca.
    + exists (a + PI)%R. rewrite Cexp_add, Cexp_PI. lca.
Qed.

(* final assembly shared by both backends:
   W (cos I - i sin Z) W' = c (cos I - i sin P) when W Z W' = c P, W W' = c I per qubit *)
Lemma conj_assemble : forall n t (W W' Zq : nat -> Square 2) (k : nat -> C) f,
  (forall r, WF_Matrix (W r)) -> (forall r, WF_Matrix (W' r)) -> (forall r, WF_Matrix (Zq r)) ->
  (forall r, W r × W' r = k r .* I 2) ->
  (forall r, W r × Zq r × W' r = k r .* pauli2mat (f r)) ->
  tens n W × (RtoC (cos t) .* I (2 ^ n) .+ (- Ci * RtoC (sin t)) .* tens n Zq) × tens n W'
  = cprod n k .* expH (2 ^ n) t (pstr n f).
Proof.
  intros n t W W' Zq k f HW HW' HZ H1 H2.
  rewrite expH_pstr.
  rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, !Mscale_mult_dist_r, !Mscale_mult_dist_l.
  rewrite Mmult_1_r by (apply WF_tens; auto).
  rewrite !tens_mult.
  rewrite (tens_ext n (fun q => W q × W' q) (fun r => k r .* I 2)) by (intros; apply H1).
  rewrite (tens_ext n (fun q => W q × Zq q × W' q) (fun r => k r .* pauli2mat (f r))) by (intros; apply H2).
  rewrite !tens_scale_all, tens_I by auto.
  rewrite !Mscale_assoc, Mscale_plus_distr_r, !Mscale_assoc.
  unfold pstr. f_equal; f_equal; ring.
Qed.

(* ---------- IBM backend (Algorithm 2) ---------- *)

Lemma inb_In : forall r l, inb Nat.eqb r l = true <-> In r l.
Proof.
  induction l; simpl; [split; easy |].
  destruct (Nat.eqb_spec a r); subst; [tauto |]. rewrite IHl. split; [auto | intros [? | ?]; [lia | auto]].
Qed.

Lemma eqb_i : forall p, paulimat_eqb p paulii = is_i p.
Proof. destruct p; reflexivity. Qed.

Lemma find_aux_spec : forall qid rem f acc l,
  find_nonI_bounded_aux qid rem f acc = Some l ->
  (forall q, In q l <-> In q acc \/ ((q < qid)%nat /\ is_i (f q) = false)) /\
  (NoDup acc -> (forall a, In a acc -> (qid <= a)%nat) -> NoDup l).
Proof.
  induction qid; intros rem f acc l H; simpl in H.
  - inversion H; subst. split.
    + intros q. rewrite <- in_rev. split; [auto | intros [? | ?]; [auto | lia]].
    + intros. apply NoDup_rev. auto.
  - rewrite eqb_i in H. destruct (is_i (f qid)) eqn:E.
    + destruct (IHqid rem f acc l H) as [A B]. split.
      * intros q. rewrite A. split; [intros [Hq | [Hq Hf]]; [auto | right; split; [lia | auto]] |].
        intros [Hq | [Hq Hf]]; [auto | right; split; [| auto]]. destruct (Nat.eq_dec q qid); [subst; congruence | lia].

      * intros Nd Ha. apply B; auto. intros a Ia. specialize (Ha a Ia). lia.
    + destruct rem as [| rem']; [discriminate |].
      destruct (IHqid rem' f (qid :: acc) l H) as [A B]. split.
      * intros q. rewrite A. simpl. split.
        -- intros [[Hq | Hq] | [Hq Hf]]; [subst; right; split; [lia | auto] | auto | right; split; [lia | auto]].
        -- intros [? | [? ?]]; auto. destruct (Nat.eq_dec q qid); [subst; auto | right; split; [lia | auto]].
      * intros Nd Ha. apply B.
        -- constructor; auto. intros Ia. specialize (Ha qid Ia). lia.
        -- intros a [<- | Ia]; [lia |]. specialize (Ha a Ia). lia.
Qed.

Lemma find_nonI_spec : forall n f ml, find_nonI n f = Some ml ->
  (forall q, In q ml <-> (q < n)%nat /\ is_i (f q) = false) /\ NoDup ml.
Proof.
  intros n f ml H. unfold find_nonI in H. destruct (find_aux_spec _ _ _ _ _ H) as [A B].
  split.
  - intros q. rewrite A. simpl. tauto.
  - apply B; [constructor | intros a []].
Qed.

Definition WL (p : paulimat) : Square 2 :=
  match p with
  | paulix => Hx
  | pauliy => e1 (PI / 4) σz × Hx
  | _ => I 2
  end.

Definition WR (p : paulimat) : Square 2 :=
  match p with
  | paulix => Hx
  | pauliy => Hx × e1 (7 * PI / 4) σz
  | _ => I 2
  end.

Definition kI (p : paulimat) : C := match p with paulix | pauliy => - C1 | _ => C1 end.

Lemma WF_e1 : forall t P, WF_Matrix P -> WF_Matrix (e1 t P).
Proof. intros. unfold e1. auto with wf_db. Qed.

Lemma WF_Hx : WF_Matrix Hx.
Proof. unfold Hx. apply WF_mult; [apply WF_mult |]; apply WF_e1; auto with wf_db. Qed.

Lemma WF_WL : forall p, WF_Matrix (WL p).
Proof. destruct p; simpl; auto using WF_Hx, WF_e1 with wf_db. Qed.

Lemma WF_WR : forall p, WF_Matrix (WR p).
Proof. destruct p; simpl; auto using WF_Hx, WF_e1 with wf_db. Qed.

Lemma WL_WR : forall p, WL p × WR p = kI p .* I 2.
Proof.
  destruct p; unfold WL, WR, kI.
  - rewrite Hx_eq. m2s.
  - rewrite Hx_eq, Sx_eq, Sdx_eq. m2s.
  - m2s.
  - m2s.
Qed.

Lemma WL_Z_WR : forall p, WL p × zfun p × WR p = kI p .* pauli2mat p.
Proof.
  destruct p; unfold WL, WR, kI, zfun; simpl.
  - rewrite Hx_eq. m2s.
  - rewrite Hx_eq, Sx_eq, Sdx_eq. m2s.
  - m2s.
  - m2s.
Qed.

Lemma fill_pl_single : forall q p r, fill_pl [q] p r = if r =? q then p else paulii.
Proof.
  intros. unfold fill_pl. simpl. destruct (Nat.eqb_spec q r), (Nat.eqb_spec r q); subst; try lia; reflexivity.
Qed.

Lemma ugm_single : forall n q t p, (q < n)%nat ->
  ugm n (t, fill_pl [q] p) = tens n (delta q (e1 t (pauli2mat p))).
Proof.
  intros. unfold ugm. simpl.
  rewrite (expH_single n q t) by (first [assumption | intros r _ Hr; rewrite fill_pl_single; destruct (Nat.eqb_spec r q); [lia | reflexivity]]).
  rewrite fill_pl_single, Nat.eqb_refl. reflexivity.
Qed.

Lemma R4_eq : R4 = 4%R.
Proof. unfold R4. lra. Qed.

Lemma R7_eq : R7 = 7%R.
Proof. unfold R7, R2, R4. lra. Qed.

Lemma ugsm_H : forall n q, (q < n)%nat -> ugsm n (H_u q) = tens n (delta q Hx).
Proof.
  intros. unfold H_u, exp_ugate. simpl. rewrite R4_eq, !ugm_single by auto.
  rewrite Mmult_1_r by (apply WF_tens_delta, WF_e1; auto with wf_db).
  rewrite !tens_delta_mult. unfold Hx. rewrite Mmult_assoc. reflexivity.
Qed.

Lemma ugsm_S : forall n q, (q < n)%nat -> ugsm n (S_u q) = tens n (delta q (e1 (PI / 4) σz)).
Proof.
  intros. unfold S_u, exp_ugate. simpl. rewrite R4_eq, ugm_single by auto.
  apply Mmult_1_r, WF_tens_delta, WF_e1; auto with wf_db.
Qed.

Lemma ugsm_Sd : forall n q, (q < n)%nat -> ugsm n (SDag_u q) = tens n (delta q (e1 (7 * PI / 4) σz)).
Proof.
  intros. unfold SDag_u, exp_ugate. simpl. rewrite R4_eq, R7_eq, ugm_single by auto.
  apply Mmult_1_r, WF_tens_delta, WF_e1; auto with wf_db.
Qed.

Definition mask (ml : list nat) (W : nat -> Square 2) : nat -> Square 2 :=
  fun r => if inb Nat.eqb r ml then W r else I 2.

Lemma mask_cons_l : forall n m ax A (W : nat -> Square 2), WF_Matrix A -> (forall r, WF_Matrix (W r)) ->
  inb Nat.eqb m ax = false ->
  tens n (mask ax W) × tens n (delta m A) = tens n (mask (m :: ax) (fun r => if r =? m then A else W r)).
Proof.
  intros n m ax A W WA WW Hn. rewrite tens_mult. apply tens_ext. intros r _.
  unfold mask, delta. simpl. destruct (Nat.eqb_spec m r) as [<- | Hne].
  - rewrite Hn, Nat.eqb_refl. apply Mmult_1_l, WA.
  - destruct (Nat.eqb_spec r m); [lia |]. destruct (inb Nat.eqb r ax); apply Mmult_1_r; auto with wf_db.
Qed.

Lemma mask_cons_r : forall n m ax A (W : nat -> Square 2), WF_Matrix A -> (forall r, WF_Matrix (W r)) ->
  inb Nat.eqb m ax = false ->
  tens n (delta m A) × tens n (mask ax W) = tens n (mask (m :: ax) (fun r => if r =? m then A else W r)).
Proof.
  intros n m ax A W WA WW Hn. rewrite tens_mult. apply tens_ext. intros r _.
  unfold mask, delta. simpl. destruct (Nat.eqb_spec m r) as [<- | Hne].
  - rewrite Hn, Nat.eqb_refl. apply Mmult_1_r, WA.
  - destruct (Nat.eqb_spec r m); [lia |]. destruct (inb Nat.eqb r ax); apply Mmult_1_l; auto with wf_db.
Qed.

Lemma mask_same : forall n m ax (W : nat -> Square 2) A, W m = A ->
  tens n (mask (m :: ax) (fun r => if r =? m then A else W r)) = tens n (mask (m :: ax) W).
Proof.
  intros. apply tens_ext. intros r _. unfold mask. destruct (Nat.eqb_spec r m); subst; reflexivity.
Qed.

Lemma mask_skip : forall n m ax (W : nat -> Square 2), W m = I 2 ->
  tens n (mask ax W) = tens n (mask (m :: ax) W).
Proof.
  intros. apply tens_ext. intros r _. unfold mask. simpl.
  destruct (Nat.eqb_spec m r); subst; [| reflexivity]. rewrite H. destruct (inb _ _ _); reflexivity.
Qed.

Opaque H_u S_u SDag_u.

Lemma helper_sem : forall n f ml, NoDup ml -> (forall m, In m ml -> (m < n)%nat) ->
  ugsm n (fst (synth_analog_ibm_helper ml n f)) = tens n (mask ml (fun r => WL (f r))) /\
  ugsm n (snd (synth_analog_ibm_helper ml n f)) = tens n (mask ml (fun r => WR (f r))).
Proof.
  intros n f. induction ml as [| m ax IH]; intros Nd Hlt; simpl.
  - split; symmetry; apply tens_I; reflexivity.
  - inversion Nd; subst.
    destruct (IH H2 (fun m' Hm' => Hlt m' (or_intror Hm'))) as [IL IR].
    destruct (synth_analog_ibm_helper ax n f) as [left right]. simpl in IL, IR.
    assert (Hm : (m < n)%nat) by (apply Hlt; left; auto).
    assert (Hn : inb Nat.eqb m ax = false)
      by (destruct (inb Nat.eqb m ax) eqn:E; auto; apply inb_In in E; contradiction).
    assert (WL' : forall r, WF_Matrix (WL (f r))) by (intros; apply WF_WL).
    assert (WR' : forall r, WF_Matrix (WR (f r))) by (intros; apply WF_WR).
    assert (TL : WF_Matrix (tens n (mask ax (fun r => WL (f r)))))
      by (apply WF_tens; intros r; unfold mask; destruct (inb Nat.eqb r ax); [apply WF_WL | apply WF_I]).
    assert (TR : WF_Matrix (tens n (mask ax (fun r => WR (f r)))))
      by (apply WF_tens; intros r; unfold mask; destruct (inb Nat.eqb r ax); [apply WF_WR | apply WF_I]).
    destruct (f m) eqn:Efm; cbn [fst snd]; rewrite !ugsm_app, IL, IR.
    + rewrite ugsm_H by auto.
      rewrite mask_cons_l, mask_cons_r by (auto using WF_Hx).
      split; apply mask_same; rewrite Efm; reflexivity.
    + rewrite ugsm_S, ugsm_H, ugsm_Sd, !tens_delta_mult by auto.
      rewrite mask_cons_l, mask_cons_r by (auto using WF_Hx, WF_e1, WF_mult with wf_db).
      split; apply mask_same; rewrite Efm; reflexivity.
    + simpl ugsm. rewrite (Mmult_1_r _ _ _ TL), (Mmult_1_l _ _ _ TR).
      split; apply mask_skip; rewrite Efm; reflexivity.
    + simpl ugsm. rewrite (Mmult_1_r _ _ _ TL), (Mmult_1_l _ _ _ TR).
      split; apply mask_skip; rewrite Efm; reflexivity.
Qed.

Transparent H_u S_u SDag_u.

(* Lemma 4.7, IBM: the schedule of Algorithm 2 for a (at most) 2-local string *)
Theorem synth_analog_ibm_correct : forall n t f ml, find_nonI n f = Some ml ->
  ugsm n (synth_analog_ibm_single t n f) ∝ expH (2 ^ n) t (pstr n f).
Proof.
  intros n t f ml Hf. destruct (find_nonI_spec n f ml Hf) as [Hin Nd].
  assert (Hlt : forall m, In m ml -> (m < n)%nat) by (intros m Hm; apply Hin in Hm; tauto).
  destruct (helper_sem n f ml Nd Hlt) as [IL IR].
  unfold synth_analog_ibm_single. rewrite Hf.
  destruct (synth_analog_ibm_helper ml n f) as [left right]. simpl in IL, IR.
  rewrite !ugsm_app. simpl. rewrite IL, IR.
  rewrite Mmult_1_r by apply WF_ugm.
  unfold ugm, exp_ugate. simpl. rewrite expH_pstr.
  assert (HZ : pstr n (fill_pl ml pauliz) = zstr n f).
  { apply tens_ext. intros r Hr. unfold fill_pl, zfun.
    destruct (inb Nat.eqb r ml) eqn:E.
    - apply inb_In, Hin in E. destruct E as [_ E]. rewrite E. reflexivity.
    - destruct (is_i (f r)) eqn:Ei; [reflexivity |].
      assert (In r ml) by (apply Hin; auto). apply inb_In in H. congruence. }
  rewrite HZ.
  assert (Hmask : forall W : paulimat -> Square 2, (forall p, is_i p = true -> W p = I 2) ->
            tens n (mask ml (fun r => W (f r))) = tens n (fun r => W (f r))).
  { intros W HW. apply tens_ext. intros r Hr. unfold mask.
    destruct (inb Nat.eqb r ml) eqn:E; [reflexivity |].
    symmetry. apply HW. destruct (is_i (f r)) eqn:Ei; auto.
    assert (In r ml) by (apply Hin; auto). apply inb_In in H. congruence. }
  rewrite (Hmask WL) by (destruct p; easy). rewrite (Hmask WR) by (destruct p; easy).
  rewrite <- Mmult_assoc.
  unfold zstr.
  rewrite (conj_assemble n t (fun r => WL (f r)) (fun r => WR (f r)) (fun r => zfun (f r)) (fun r => kI (f r)) f).
  - destruct (cprod_sign n (fun r => kI (f r))) as [a Ha]. { intros r. destruct (f r); simpl; auto. }
    exists a. rewrite Ha. reflexivity.
  - intros. apply WF_WL.
  - intros. apply WF_WR.
  - intros. unfold zfun. destruct (is_i _); auto with wf_db.
  - intros. apply WL_WR.
  - intros. apply WL_Z_WR.
Qed.

(* ---------- Indiana backend (Algorithm 3) ---------- *)

Definition WiL (p : paulimat) : Square 2 :=
  match p with pauliy => e1 (PI / 4) σz | pauliz => Hx | _ => I 2 end.

Definition WiR (p : paulimat) : Square 2 :=
  match p with pauliy => e1 (7 * PI / 4) σz | pauliz => Hx | _ => I 2 end.

Definition kJ (p : paulimat) : C := match p with pauliz => - C1 | _ => C1 end.

Definition xfun (p : paulimat) : Square 2 := if is_i p then I 2 else σx.

Lemma WF_WiL : forall p, WF_Matrix (WiL p).
Proof. destruct p; simpl; auto using WF_Hx, WF_e1 with wf_db. Qed.

Lemma WF_WiR : forall p, WF_Matrix (WiR p).
Proof. destruct p; simpl; auto using WF_Hx, WF_e1 with wf_db. Qed.

Lemma WiL_WiR : forall p, WiL p × WiR p = kJ p .* I 2.
Proof.
  destruct p; unfold WiL, WiR, kJ.
  - m2s.
  - rewrite Sx_eq, Sdx_eq. m2s.
  - rewrite Hx_eq. m2s.
  - m2s.
Qed.

Lemma WiL_X_WiR : forall p, WiL p × xfun p × WiR p = kJ p .* pauli2mat p.
Proof.
  destruct p; unfold WiL, WiR, kJ, xfun; simpl.
  - m2s.
  - rewrite Sx_eq, Sdx_eq. m2s.
  - rewrite Hx_eq. m2s.
  - m2s.
Qed.

Lemma indiana_x_spec : forall n f r,
  syn_analog_indiana_x' n f r = if (r <? n) && negb (is_i (f r)) then paulix else paulii.
Proof.
  induction n; intros f r; simpl; [reflexivity |].
  destruct (is_i (f n)) eqn:E.
  - rewrite IHn. destruct (Nat.ltb_spec r n), (Nat.ltb_spec r (S n)); try lia; try reflexivity.
    assert (r = n) by lia. subst. rewrite E. reflexivity.
  - destruct (Nat.eqb_spec r n).
    + subst. rewrite E. destruct (Nat.ltb_spec n (S n)); [reflexivity | lia].
    + rewrite IHn. destruct (Nat.ltb_spec r n), (Nat.ltb_spec r (S n)); try lia; reflexivity.
Qed.

Lemma ugm_delta : forall n q t p, (q < n)%nat ->
  ugm n (t, fun i => if i =? q then p else paulii) = tens n (delta q (e1 t (pauli2mat p))).
Proof.
  intros. unfold ugm. simpl.
  rewrite (expH_single n q t) by (first [assumption | intros r _ Hr; destruct (Nat.eqb_spec r q); [lia | reflexivity]]).
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Definition below (k : nat) (W : nat -> Square 2) : nat -> Square 2 := fun r => if r <? k then W r else I 2.

Lemma below_step_l : forall n k (W : nat -> Square 2) A, (k < n)%nat -> W k = A -> WF_Matrix A ->
  (forall r, WF_Matrix (W r)) ->
  tens n (below k W) × tens n (delta k A) = tens n (below (S k) W).
Proof.
  intros n k W A Hk HW WA WW. rewrite tens_mult. apply tens_ext. intros r _. unfold below, delta.
  destruct (Nat.ltb_spec r k), (Nat.ltb_spec r (S k)), (Nat.eqb_spec r k); subst; try lia.
  - apply Mmult_1_r. apply WW.
  - apply Mmult_1_l. apply WW.
  - apply Mmult_1_l, WF_I.
Qed.

Lemma below_step_r : forall n k (W : nat -> Square 2) A, (k < n)%nat -> W k = A -> WF_Matrix A ->
  (forall r, WF_Matrix (W r)) ->
  tens n (delta k A) × tens n (below k W) = tens n (below (S k) W).
Proof.
  intros n k W A Hk HW WA WW. rewrite tens_mult. apply tens_ext. intros r _. unfold below, delta.
  destruct (Nat.ltb_spec r k), (Nat.ltb_spec r (S k)), (Nat.eqb_spec r k); subst; try lia.
  all: first [rewrite Mmult_1_l | rewrite Mmult_1_r]; first [reflexivity | apply WW | exact WA | apply WF_I].
Qed.

Lemma below_skip : forall n k (W : nat -> Square 2), W k = I 2 -> tens n (below k W) = tens n (below (S k) W).
Proof.
  intros. apply tens_ext. intros r _. unfold below.
  destruct (Nat.ltb_spec r k), (Nat.ltb_spec r (S k)); try lia; try reflexivity.
  assert (r = k) by lia. subst. auto.
Qed.

Lemma WF_below : forall n k W, (forall r, WF_Matrix (W r)) -> WF_Matrix (tens n (below k W)).
Proof. intros. apply WF_tens. intros. unfold below. destruct (_ <? _); auto with wf_db. Qed.

Opaque ugm.

Lemma dl_sem : forall n f k accf A, (k <= n)%nat -> WF_Matrix A ->
  (forall tl, ugsm n (accf tl) = A × ugsm n tl) ->
  ugsm n (syn_analog_indiana_a_dl k f accf [])
  = tens n (below k (fun r => WiL (f r))) × A × tens n (below k (fun r => WiR (f r))).
Proof.
  intros n f. induction k; intros accf A Hk WA Hacc; simpl.
  - rewrite Hacc. simpl.
    rewrite !tens_I by (intros; unfold below; simpl; reflexivity).
    rewrite Mmult_1_l, !Mmult_1_r by auto with wf_db. reflexivity.
  - assert (WiL' : forall r, WF_Matrix (WiL (f r))) by (intros; apply WF_WiL).
    assert (WiR' : forall r, WF_Matrix (WiR (f r))) by (intros; apply WF_WiR).
    destruct (f k) eqn:Efk.
    + rewrite IHk with (A := A); auto; [| lia].
      rewrite <- below_skip, <- (below_skip n k (fun r => WiR (f r))) by (rewrite Efk; reflexivity).
      reflexivity.
    + rewrite R4_eq, R7_eq.
      rewrite IHk with (A := ugm n ((PI / 4)%R, fun i => if i =? k then pauliz else paulii) × A ×
                              ugm n ((7 * PI / 4)%R, fun i => if i =? k then pauliz else paulii)).
      * rewrite !ugm_delta by lia.
        rewrite <- (below_step_l n k (fun r => WiL (f r)) (e1 (PI / 4)%R (pauli2mat pauliz)))
          by (first [lia | (rewrite Efk; reflexivity) | (apply WF_e1; auto with wf_db) | (intros; apply WF_WiL) | (intros; apply WF_WiR)]).
        rewrite <- (below_step_r n k (fun r => WiR (f r)) (e1 (7 * PI / 4)%R (pauli2mat pauliz)))
          by (first [lia | (rewrite Efk; reflexivity) | (apply WF_e1; auto with wf_db) | (intros; apply WF_WiL) | (intros; apply WF_WiR)]).
        rewrite !Mmult_assoc. reflexivity.
      * lia.
      * apply WF_mult; [apply WF_mult |]; auto using WF_ugm.
      * intros tl. simpl. rewrite Hacc. simpl. rewrite !Mmult_assoc. reflexivity.
    + rewrite R4_eq.
      set (v1 := ((PI / 4)%R, fun i => if i =? k then paulix else paulii)).
      set (v2 := ((PI / 4)%R, fun i => if i =? k then pauliz else paulii)).
      assert (HG : ugm n v1 × (ugm n v2 × ugm n v1) = tens n (delta k Hx)).
      { unfold v1, v2. rewrite !ugm_delta by lia. rewrite !tens_delta_mult. unfold Hx.
        rewrite Mmult_assoc. reflexivity. }
      rewrite IHk with (A := (ugm n v1 × (ugm n v2 × ugm n v1)) × A × (ugm n v1 × (ugm n v2 × ugm n v1))).
      * rewrite HG.
        rewrite <- (below_step_l n k (fun r => WiL (f r)) Hx) by (first [lia | (rewrite Efk; reflexivity) | apply WF_Hx | (intros; apply WF_WiL) | (intros; apply WF_WiR)]).
        rewrite <- (below_step_r n k (fun r => WiR (f r)) Hx) by (first [lia | (rewrite Efk; reflexivity) | apply WF_Hx | (intros; apply WF_WiL) | (intros; apply WF_WiR)]).
        rewrite !Mmult_assoc. reflexivity.
      * lia.
      * apply WF_mult; [apply WF_mult |]; auto using WF_ugm, WF_mult.
      * intros tl. simpl. rewrite Hacc. simpl. rewrite !Mmult_assoc. reflexivity.
    + rewrite IHk with (A := A); auto; [| lia].
      rewrite <- below_skip, <- (below_skip n k (fun r => WiR (f r))) by (rewrite Efk; reflexivity).
      reflexivity.
Qed.

Transparent ugm.

(* Lemma 4.7, Indiana: the schedule of Algorithm 3 for any string *)
Theorem synth_analog_indiana_correct : forall n t f,
  ugsm n (synth_analog_indiana_single t n f) ∝ expH (2 ^ n) t (pstr n f).
Proof.
  intros n t f. unfold synth_analog_indiana_single, syn_analog_indiana_a.
  rewrite (dl_sem n f n _ (ugm n (syn_analog_indiana_x t n f))); auto using WF_ugm.
  assert (HL : tens n (below n (fun r => WiL (f r))) = tens n (fun r => WiL (f r)))
    by (apply tens_ext; intros r Hr; unfold below; destruct (Nat.ltb_spec r n); [reflexivity | lia]).
  assert (HR : tens n (below n (fun r => WiR (f r))) = tens n (fun r => WiR (f r)))
    by (apply tens_ext; intros r Hr; unfold below; destruct (Nat.ltb_spec r n); [reflexivity | lia]).
  rewrite HL, HR.
  unfold ugm, syn_analog_indiana_x. simpl. rewrite expH_pstr.
  assert (HX : pstr n (syn_analog_indiana_x' n f) = tens n (fun r => xfun (f r))).
  { apply tens_ext. intros r Hr. rewrite indiana_x_spec. unfold xfun.
    destruct (Nat.ltb_spec r n); [| lia]. destruct (is_i (f r)); reflexivity. }
  rewrite HX.
  rewrite (conj_assemble n t (fun r => WiL (f r)) (fun r => WiR (f r)) (fun r => xfun (f r)) (fun r => kJ (f r)) f).
  - destruct (cprod_sign n (fun r => kJ (f r))) as [a Ha]. { intros r. destruct (f r); simpl; auto. }
    exists a. rewrite Ha. reflexivity.
  - intros. apply WF_WiL.
  - intros. apply WF_WiR.
  - intros. unfold xfun. destruct (is_i _); auto with wf_db.
  - intros. apply WiL_WiR.
  - intros. apply WiL_X_WiR.
Qed.
