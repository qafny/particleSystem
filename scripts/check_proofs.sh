#!/usr/bin/env bash
# Build the Coq development and check that the proofs are complete:
# no Admitted in any built file, and the paper's theorems use only
# Coq's standard axioms (plus Rltb, the float comparison, see coq/README.md).
set -euo pipefail
cd "$(dirname "$0")/../coq"

coq_makefile -f _CoqProject -o CoqMakefile
make -f CoqMakefile -j"${JOBS:-4}"

bad=""
for f in $(grep '\.v$' _CoqProject); do
  hits=$(perl -0pe 's/\(\*.*?\*\)//gs' "$f" | grep -nE '\b(Admitted|admit)\b|^\s*Axiom\b' || true)
  [ -n "$hits" ] && bad+="$f: $hits"$'\n'
done
if [ -n "$bad" ]; then
  echo "unfinished proofs:"; echo "$bad"; exit 1
fi
echo "no Admitted in $(grep -c '\.v$' _CoqProject) files"

theorems="first_trotter_error_bound second_trotter_error_bound qdrift_error_bound
  marqsim_error_bound marqsim_error_bound_kernel QBlue_MarQSim_Main_Correctness
  marqsim_checked_flow check_sound synth_digital_correct synth_analog_ibm_correct
  synth_analog_indiana_correct"
allowed="ClassicalDedekindReals.sig_forall_dec ClassicalDedekindReals.sig_not_dec
  Classical_Prop.classic Eqdep.Eq_rect_eq.eq_rect_eq
  FunctionalExtensionality.functional_extensionality_dep QBlueUtility.Rltb"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo "From QBlue Require Import QBlueTrotterProof QBlueQdriftProof QBlueMarQSimError"
  echo "  QBlueMarQSimProof QBlueMinCostFlow QBlueMarQSimFlow QBlueSynthDigitalProof QBlueSynthProof."
  for t in $theorems; do echo "Print Assumptions $t."; done
} > "$tmp/CheckAssumptions.v"
coqc -R . QBlue "$tmp/CheckAssumptions.v" > "$tmp/out.txt"

used=$(grep -E '^[A-Za-z]' "$tmp/out.txt" | grep -vE '^(Axioms:|Closed under)' | sed 's/ :.*//' | sort -u)
extra=""
for a in $used; do
  case " $(echo $allowed) " in *" $a "*) ;; *) extra+=" $a" ;; esac
done
if [ -n "$extra" ]; then
  echo "unexpected assumptions:$extra"; exit 1
fi
echo "checked $(echo $theorems | wc -w) theorems; assumptions used:"
for a in $used; do echo "  $a"; done
