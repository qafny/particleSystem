(* Utilities for proving, not to be extracted to ocaml *)
Require Import QuantumLib.Matrix.
Require Import QuantumLib.Quantum.

Require Import QBlue.QBlueSyntax.
Require Import QBlue.QBlueMatNorm.
Require Import QBlue.QBlueExpH.


(* matrix norm (operator norm), defined in QBlueMatNorm.v *)
Definition norm (n : nat) (M : Square n) : R := mnorm n M.

(* exp(-i t H), the matrix exponential of the generator -i H (QBlueExpH.v),
   with entries outside the n x n block set to zero. *)
Definition hgen {n : nat} (M : Square n) : Square n := make_WF ((- Ci) .* M).

Definition expH_raw (n : nat) (t : R) (M : Square n) : Square n := expm t (hgen M).

Definition expH (n : nat) (t : R) (M : Square n) : Square n :=
  fun i j => if (i <? n) && (j <? n) then expH_raw n t M i j else C0.

Lemma WF_expH : forall (n : nat) (t : R) (M : Square n), WF_Matrix (expH n t M).
Proof.
  intros n t M i j H.
  unfold expH.
  destruct H as [H | H]; apply Nat.ltb_ge in H; rewrite H.
  - reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.
Global Hint Resolve WF_expH : wf_db.

Lemma WF_hgen : forall n (M : Square n), WF_Matrix (hgen M).
Proof. intros. unfold hgen. apply WF_make_WF. Qed.
Global Hint Resolve WF_hgen : wf_db.

Lemma expH_eq : forall n t (M : Square n), expH n t M = expm t (hgen M).
Proof.
  intros n t M. unfold expH, expH_raw. prep_matrix_equality.
  destruct (Nat.ltb_spec x n); destruct (Nat.ltb_spec y n); simpl; try reflexivity;
    rewrite WF_expm; auto.
Qed.

(* nothing downstream should look inside expH *)
Global Opaque expH.

(* a Hermitian M gives an anti-Hermitian generator -i M *)
Lemma hgen_anti_herm : forall n (M : Square n), M † = M -> anti_herm (hgen M).
Proof.
  intros n M HM. unfold anti_herm, hgen. prep_matrix_equality.
  assert (Hxy : (M †) x y = M x y) by (rewrite HM; reflexivity).
  unfold adjoint in Hxy. unfold make_WF, adjoint, scale.
  destruct (Nat.ltb_spec x n); destruct (Nat.ltb_spec y n); simpl; try lca.
  rewrite Cconj_mult_distr, Hxy. lca.
Qed.

Lemma hgen_plus : forall n (A B : Square n), hgen (A .+ B) = hgen A .+ hgen B.
Proof.
  intros. unfold hgen. prep_matrix_equality. unfold make_WF, Mplus, scale.
  destruct (Nat.ltb_spec x n); destruct (Nat.ltb_spec y n); simpl; lca.
Qed.

Lemma hgen_WF : forall n (M : Square n), WF_Matrix M -> hgen M = (- Ci) .* M.
Proof.
  intros n M H. unfold hgen. prep_matrix_equality. unfold make_WF, scale.
  destruct (Nat.ltb_spec x n); destruct (Nat.ltb_spec y n); simpl; try reflexivity; rewrite H by lia; lca.
Qed.

(* exp(-itM) is unitary for Hermitian M *)
Lemma expH_unitary : forall (n : nat) (t : R) (M : Square n), M † = M ->
  Mmult (expH n t M) ((expH n t M) †) = I n.
Proof.
  intros n t M HM. rewrite expH_eq. apply expm_unitary; [auto with wf_db | apply hgen_anti_herm; exact HM].
Qed.

(* simulating for t1 then t2 is simulating for t1 + t2 *)
Lemma expH_add : forall (n : nat) (t1 t2 : R) (M : Square n),
  Mmult (expH n t1 M) (expH n t2 M) = expH n (t1 + t2) M.
Proof. intros. rewrite !expH_eq. apply expm_add. auto with wf_db. Qed.

(* scaling the generator is the same as scaling the time: exp(-it(cM)) = exp(-i(ct)M).
   The compiler puts 1/N on the amplitudes, the error theorems put it on the time. *)
Lemma expH_scale : forall (n : nat) (c t : R) (M : Square n),
  expH n t (scale (RtoC c) M) = expH n (c * t) M.
Proof.
  intros. rewrite !expH_eq. unfold expm. f_equal.
  unfold hgen. prep_matrix_equality. unfold make_WF, scale.
  destruct (Nat.ltb_spec x n); destruct (Nat.ltb_spec y n); simpl; lca.
Qed.

Lemma expH_double : forall n t M, Mmult (expH n t M) (expH n t M) = expH n (2*t) M.
Proof.
  intros. rewrite expH_add. f_equal. ring.
Qed.

(* exp(-itZ) = diag(e^-it, e^it), as in the paper's Figure 8 *)
Lemma expH_Z : forall (t : R),
  expH 2 t σz = fun x y => match x, y with
    | 0, 0 => Cexp (-t)     | 1, 1 => Cexp t
    | _, _ => C0
    end.
Proof.
  intros t. rewrite expH_eq, hgen_WF by auto with wf_db. apply expm_gz.
Qed.

(*********** Transform lowprog into Matrix. Needed for proving Hermitian **************)
Definition pauli2mat (p : paulimat) : Square 2 :=
  match p with
  | paulix => σx 
  | pauliy => σy
  | pauliz => σz 
  | paulii => I 2 
  end.

Lemma WF_pauli2mat : forall p : paulimat, WF_Matrix (pauli2mat p).
Proof.
  intro p; destruct p.
  - show_wf.
  - show_wf.
  - show_wf.
  - apply WF_I.
Qed.
Global Hint Resolve WF_pauli2mat : wf_db.

(* get exp(-i t H) from t, H.
n: # of paulimat in one pauli string *)  
Fixpoint lowprogten2mat (amp : C) (n : nat) (f: nat->paulimat) : Matrix (2^n) (2^n) :=
  match n with
  | 0 => scale amp (I (1 % nat))
  | S n' => kron (pauli2mat (f n')) (lowprogten2mat amp n' f)
  end.

Lemma wf_lowprogten2mat :
  forall (amp : C) (n : nat) (f : nat -> paulimat),
    WF_Matrix (lowprogten2mat amp n f).
Proof.
  intros amp n f.
  induction n as [| n' IH].
  - simpl. auto with wf_db. 
  - simpl.
    apply WF_kron; auto with wf_db.
Qed.
Global Hint Resolve wf_lowprogten2mat : wf_db.

Fixpoint lowprog2mat (ham : lowprog) (n : nat) : Matrix (2^n) (2^n) :=
  match ham with
  | [] => Zero
  | (amp, _, f) :: hx =>
      Mplus (lowprogten2mat amp n f) (lowprog2mat hx n)
  end.

Lemma wf_lowprog2mat :
  forall (lp : lowprog) (n : nat),
    WF_Matrix (lowprog2mat lp n).
Proof.
  intros lp n.
  induction lp as [| [[amp k] f] lpx IH].
  - simpl. apply WF_Zero.
  - simpl.
    apply WF_plus; auto with wf_db.
Qed.
Global Hint Resolve wf_lowprog2mat : wf_db.

(* lowprog2mat folds the term list via matrix sum (Mplus), which is
   commutative/associative -- so it's invariant under list order, in
   particular under reversal. *)
Lemma lowprog2mat_app : forall l1 l2 d,
  lowprog2mat (l1 ++ l2) d = Mplus (lowprog2mat l1 d) (lowprog2mat l2 d).
Proof.
  induction l1 as [| [[amp k] f] l1' IH]; intros l2 d.
  - simpl. rewrite Mplus_0_l; auto with wf_db.
  - simpl. rewrite IH. rewrite Mplus_assoc. reflexivity.
Qed.

Lemma lowprog2mat_rev : forall l d, lowprog2mat (rev l) d = lowprog2mat l d.
Proof.
  induction l as [| [[amp k] f] l' IH]; intros d.
  - reflexivity.
  - simpl. rewrite lowprog2mat_app. simpl.
    rewrite Mplus_0_r; auto with wf_db.
    rewrite IH. apply Mplus_comm.
Qed.

Definition is_hermitian_mat {n : nat} (M : Matrix n n) : Prop :=
  M † = M.

Definition is_hermitian_lowprog (H : lowprog) (n : nat) : Prop :=
  is_hermitian_mat (lowprog2mat H n).

(*********** norm_prog: the real-amplitude Pauli-string representation.
   lowprog's amplitude is an unrestricted C, which is more general than any
   actual Hamiltonian coefficient needs to be -- at the Pauli-string level
   every term's amplitude is real (Definition 3.1 in the paper: "rj is a
   real number"). Working with norm_prog (R amplitude) instead of lowprog
   (C amplitude) throughout the Trotter proofs lets Hermiticity of the
   generator be PROVED rather than assumed, which expH_unitary above needs
   (it holds for Hermitian M). **************)

Definition normten2mat (amp : R) (n : nat) (f : nat -> paulimat) : Matrix (2^n) (2^n) :=
  lowprogten2mat (RtoC amp) n f.

Lemma wf_normten2mat : forall (amp : R) (n : nat) (f : nat -> paulimat),
  WF_Matrix (normten2mat amp n f).
Proof. intros. unfold normten2mat. auto with wf_db. Qed.
Global Hint Resolve wf_normten2mat : wf_db.

Fixpoint norm_prog2mat (np : norm_prog) (n : nat) : Matrix (2^n) (2^n) :=
  match np with
  | [] => Zero
  | (amp, f) :: nx => Mplus (normten2mat amp n f) (norm_prog2mat nx n)
  end.

Lemma wf_norm_prog2mat : forall (np : norm_prog) (n : nat), WF_Matrix (norm_prog2mat np n).
Proof.
  induction np as [| [amp f] nx IH]; intros n.
  - simpl. apply WF_Zero.
  - simpl. apply WF_plus; auto with wf_db.
Qed.
Global Hint Resolve wf_norm_prog2mat : wf_db.

(* norm_prog2mat analogs of lowprog2mat_app/lowprog2mat_rev above -- same
   proofs, same reason (Mplus is commutative/associative). *)
Lemma norm_prog2mat_app : forall l1 l2 d,
  norm_prog2mat (l1 ++ l2) d = Mplus (norm_prog2mat l1 d) (norm_prog2mat l2 d).
Proof.
  induction l1 as [| [amp f] l1' IH]; intros l2 d.
  - simpl. rewrite Mplus_0_l; auto with wf_db.
  - simpl. rewrite IH. rewrite Mplus_assoc. reflexivity.
Qed.

Lemma norm_prog2mat_rev : forall l d, norm_prog2mat (rev l) d = norm_prog2mat l d.
Proof.
  induction l as [| [amp f] l' IH]; intros d.
  - reflexivity.
  - simpl. rewrite norm_prog2mat_app. simpl.
    rewrite Mplus_0_r; auto with wf_db.
    rewrite IH. apply Mplus_comm.
Qed.

Definition is_hermitian_norm_prog (np : norm_prog) (n : nat) : Prop :=
  is_hermitian_mat (norm_prog2mat np n).

Lemma Cconj_RtoC : forall r : R, Cconj (RtoC r) = RtoC r.
Proof. intros r. lca. Qed.

Lemma scale_adjoint : forall {m n} (c : C) (A : Matrix m n),
  (scale c A) † = scale (Cconj c) (A †).
Proof.
  intros m n c A.
  unfold adjoint, scale.
  prep_matrix_equality.
  apply Cconj_mult_distr.
Qed.

Lemma hermitian_pauli2mat : forall p, is_hermitian_mat (pauli2mat p).
Proof.
  intros p. unfold is_hermitian_mat. destruct p; simpl.
  - exact σx_hermitian.
  - exact σy_hermitian.
  - exact σz_hermitian.
  - exact I_hermitian.
Qed.

(* The key payoff: a norm_prog-embedded Hamiltonian is ALWAYS Hermitian,
   unconditionally, provably -- not axiomatized, not assumed. Pauli matrices
   are Hermitian, tensoring preserves that, scaling by a REAL amplitude
   preserves that (unlike a general complex one), and summing preserves it. *)
Lemma hermitian_normten : forall amp n f, is_hermitian_mat (normten2mat amp n f).
Proof.
  intros amp n f.
  unfold normten2mat, is_hermitian_mat.
  induction n as [| n' IH].
  - simpl. rewrite scale_adjoint.
    rewrite Cconj_RtoC.
    rewrite id_adjoint_eq.
    reflexivity.
  - cbn [lowprogten2mat].
    (* NOTE: a bare `rewrite kron_adjoint` fails to find this subterm despite
       being present (a rewrite-vs-apply matching quirk with kron's implicit
       dimension arguments) -- transitivity + apply is the robust workaround. *)
    transitivity (kron ((pauli2mat (f n')) †) ((lowprogten2mat amp n' f) †)).
    + apply kron_adjoint.
    + rewrite IH. rewrite (hermitian_pauli2mat (f n')). reflexivity.
Qed.

Lemma hermitian_norm_prog2mat : forall np n, is_hermitian_mat (norm_prog2mat np n).
Proof.
  induction np as [| [amp f] nx IH]; intros n.
  - unfold is_hermitian_mat. simpl. apply zero_adjoint_eq.
  - unfold is_hermitian_mat in *. simpl.
    rewrite Mplus_adjoint.
    rewrite (hermitian_normten amp n f).
    rewrite IH.
    reflexivity.
Qed.

Lemma WF_opp : forall {m n} (A : Matrix m n), WF_Matrix A -> WF_Matrix (Mopp A).
Proof.
  intros m n A H. unfold Mopp. auto with wf_db.
Qed.
Global Hint Resolve WF_opp : wf_db.


(* Define long z interaction as the basis for exp of a pauli-string matrix. *)
Fixpoint count_paulis (n:nat) (f:nat -> paulimat) : nat :=
  match n with
   | 0 => 0
   | S m => if is_i (f m) then S (count_paulis m f) else count_paulis m f
  end.

Definition first_pad (n:nat) : Square (2^n) := if n =? 0 then I 1 else if n =? 1 then σx else I (2^(n-1)) ⊗ σx.


Fixpoint long_z (n:nat) (f: nat -> paulimat) t : Square (2^n) * bool :=
  match n with
   | 0 => (I 1, false)
   | S m => if is_i (f m)
            then let (c,b') := (long_z m f t) in (c ⊗ (I 2), b')
            else let (c,b') := long_z m f t in
                               if negb b' then (c ⊗ (phase_shift t), true)
                                          else ((c ⊗ ∣0⟩⟨0∣) .+ (( first_pad m × c × first_pad m) ⊗ ∣1⟩⟨1∣),true)
  end.

Fixpoint add_front (n:nat) (f: nat -> paulimat) : Square (2^n) :=
  match n with
   | 0 => I 1
   | S m => match (f m) with
              | paulix => add_front m f ⊗ hadamard
              | pauliy => add_front m f ⊗ (hadamard × (phase_shift (PI / (IZR 2))))
              | _ => add_front m f ⊗ I 2
            end
  end.


Definition exp_paulis (n:nat) (t:R) (f: nat -> paulimat) : Square (2^n) :=
  (adjoint (add_front n f)) × (fst (long_z n f t)) × (add_front n f).



(*********** Transform lowprog into Matrix. **************)

