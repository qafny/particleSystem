Require Import Reals.
Require Import Coq.Strings.String.
Require Import Psatz.
Require Import QuantumLib.Complex.
Require Import QuantumLib.VectorStates.
Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueSemantics.
Require Import QBlue.QBlueType.
Local Open Scope nat_scope.


Inductive interprete_herm : iota -> blueExp -> Prop :=
  | R_blueExp_Hermitian : forall ia e,
      typing ia e (HER, ia) ->
      blueExp_Hermitian ia e ->
      interprete_herm ia e.


(* The estimated state for HAnni 
g: context number to record the # of fermions; amp: amplitude; 
f: mapping to record the # of particles per site *)
Definition ket_minus_one_fem (g : nat) (amp : C) (f : basisKet) : list (C * basisKet) :=
  match anni_sem (f 0) with
  | None => []
  | Some (c, m') => [(Cmult (Cpow (-C1) g) (Cmult c amp), update f 0 m')]
  end.

Fixpoint tysound_hanni_fem (g : nat) (s : psi) : psi := 
  match s with 
  | [] => []
  | k :: s' => ket_minus_one_fem g (fst k) (snd k) ++ (tysound_hanni_fem g s')
  end.

Definition ket_minus_one_bos (amp : C) (f : basisKet) : list (C * basisKet) :=
  match anni_sem (f 0) with
  | None => []
  | Some (c, m') => [(Cmult c amp, update f 0 m')]
  end.

Fixpoint tysound_hanni_bos (s : psi) : psi := 
  match s with 
  | [] => []
  | k :: s' => ket_minus_one_bos (fst k) (snd k) ++ (tysound_hanni_bos s')
  end.

Definition ket_plus_one_fem (g : nat) (amp : C) (f : basisKet) : list (C * basisKet) :=
  match create_sem 1 (f 0) with
  | None => []
  | Some (c, m') => [(Cmult (Cpow (-C1) g) (Cmult c amp), update f 0 m')]
  end.

Fixpoint tysound_hdag_fem (g : nat) (s : psi) : psi := 
  match s with 
  | [] => []
  | k :: s' => ket_plus_one_fem g (fst k) (snd k) ++ (tysound_hdag_fem g s')
  end.
  
(* b: # of particles in one site should be <= b *)
Definition ket_plus_one_bos (b : nat) (amp : C) (f : basisKet) : list (C * basisKet) :=
  match create_sem b (f 0) with
  | None => []
  | Some (c, m') => [(Cmult c amp, update f 0 m')]
  end.

Fixpoint tysound_hdag_bos (b : nat) (s : psi) : psi := 
  match s with 
  | [] => []
  | k :: s' => ket_plus_one_bos b (fst k) (snd k) ++ (tysound_hdag_bos b s')
  end.


(* Estimate state for HTensor.
 len_s1: length for each pure state of s1 *)
Fixpoint tysound_htensor_abs (len_s1 : nat) (F1 F2 : (C * basisKet) -> psi) (s : psi) : psi :=
  match s with
  | [] => []
  | w :: s' => combine len_s1 (F1 w) (F2 w) ++ tysound_htensor_abs len_s1 F1 F2 s'
  end.

(* Get the state transition for blueExp e in the exp: e1 tensor e2. *)
Fixpoint tysound_st_trans_forHTensor (e : blueExp) (w : C * basisKet) : psi :=
  match e with 
  | HId => [w]
  | HAnni => match anni_sem ((snd w) 0) with 
    | None => []
    | Some (c, m) => [(Cmult c (fst w), update (snd w) 0 m)]
    end
  | HDag HAnni => match create_sem 2 ((snd w) 0) with 
    | None => []
    | Some (c, m) => [(Cmult c (fst w), update (snd w) 0 m)]
    end
  | HApp e1 e2 => 
    match tysound_st_trans_forHTensor e2 w with 
    | [] => []
    | w' :: aw => tysound_st_trans_forHTensor e1 w'
    end

  | HTensor e1 e2 => (tysound_st_trans_forHTensor e1 w) ++ (tysound_st_trans_forHTensor e2 w)
  | _ => []
  end.

Definition tysound_htensor (len_s1 : nat) (e e' : blueExp) (s : psi) : psi :=
  tysound_htensor_abs len_s1 (tysound_st_trans_forHTensor e) (tysound_st_trans_forHTensor e') s.

(* Get the context number based on the first pure state of s1
n: context number of s1; t1: type of s1 *)
Definition tysound_htensor_ctxn (n : nat) (t1 : iota) (s1 : psi) : nat :=
  match s1 with 
  | [] => 0
  | k :: ak => n + (allFem t1 (snd k))
  end.

Lemma part_is_wfstate_fem: forall (a: (C * basisKet)) (s : list (C * basisKet)),
  WFState [Fem] (a :: s) -> WFState [Fem] s.
Proof.
  intros a s IH1 t IH2.
  apply IH1. right. easy.
Qed.

Lemma part_is_wfstate_bos: forall (a : C * basisKet) (s : list (C * basisKet)) (m : nat),
  WFState [Bos m] (a :: s) -> WFState [Bos m] s.
Proof.
  intros a s m IH1 t IH2.
  apply IH1. right. easy.
Qed.

Lemma fem_bound_ins: forall (a : C * basisKet) (s : list (C * basisKet)), 
  WFState [Fem] (a :: s) -> snd a 0 < 2.
Proof.
  intros a s H. specialize (H a (or_introl eq_refl)). inversion H. auto.
Qed.

Lemma fem_bound1: forall (a : C * basisKet) (c : C) (n0 : nat), 
  snd a 0 < 2 -> anni_sem (snd a 0) = Some (c, n0) -> n0 < 2.
Proof.
  intros a c n0 Hb H. unfold anni_sem in H.
  destruct (snd a 0 =? 0) eqn:E; inversion H. lia.
Qed.

Lemma fem_bound2: forall (a : C * basisKet) (c : C) (n0 : nat), 
  snd a 0 < 2 -> create_sem 1 (snd a 0) = Some (c, n0) -> n0 < 2.
Proof.
  intros a c n0 Hb H. unfold create_sem in H.
  destruct (snd a 0 <? 1) eqn:E; inversion H. apply Nat.ltb_lt in E. lia.
Qed.

Lemma canonical_next_implies_is_canonical :
  forall e, canonical_next e = true -> is_canonical e = true.
Proof.
  intros e H.
  destruct e; simpl; easy. 
Qed.





