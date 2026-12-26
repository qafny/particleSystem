# QBlue Compiler
To compile QBlue, you will need [Coq](https://coq.inria.fr/). We recommend using [opam](https://opam.ocaml.org/doc/Install.html) to install Coq and `opam switch` to manage Coq versions. We currently support Coq **versions 8.16**.


## Environment Setup
```
# initialize opam
opam init -a  

# create a switch named qblue and import the environment
opam switch create qblue
opam switch import opam-switch.export

# check if the switch and packages are right
opam switch
opam list

# install python3 for running networks
install python3.9
pip install networkx[default]

```

To install SQIR, run opam pin coq-sqir https://github.com/inQWIRE/SQIR.git

To pull subsequent updates, run opam install coq-sqir.

To import SQIR files, use Require Import SQIR.FILENAME

To install VOQC, run opam pin coq-voqc https://github.com/inQWIRE/SQIR.git

To pull subsequent updates, run opam install coq-voqc.


## Compile & Running QBlue
1. Generate Makefile if it is the first time, run `coq_makefile -f _CoqProject -o Makefile`.

2. Compile, run `make` in the current directory. 


## Directory Contents

* QBlueSyntax.v - The QBlue language syntax.
* QBlueType.v - The QBlue type system and equational theories and the dag canonical form proof.
* QBlueSemantics.v - The QBlue language semantics.
* QBlueCompiler.v - The QBlue compiler flow with different pipelines composed of different algorithms.
* QBlueParTransJwt.v - Jordan Wigner Transformation from translating high level hamiltonian to Pauli strings.
* QBlueTrotter.v - Standard Trotterization.
* QBlueQdrift.v - QDrift algorithm.
* QBlueSynthDigital.v - Decompose onto digital gates.
* QBlueSynth.v - Decompose onto analog gates.


* QBlueTrotterProof.v, QBlueQdriftProof.v - error bounds for first/second-order Trotter and QDrift.
* QBlueSynthDigitalProof.v, QBlueSynthProof.v - digital and analog (IBM, Indiana) synthesis correctness.
* QBlueMarQSimProof.v, QBlueMinCostFlow.v, QBlueMarQSimFlow.v - MarQSim kernel and min-cost flow checker.


## What is proved

Proved without extra axioms (only Coq's standard classical/extensionality
axioms show up in `Print Assumptions`):

* Trotter (1st and 2nd order) and QDrift error bounds: `first_trotter_error_bound`,
  `second_trotter_error_bound`, `qdrift_error_bound`.
* Synthesis, up to global phase: `synth_digital_correct`,
  `synth_analog_ibm_correct`, `synth_analog_indiana_correct`.
* MarQSim kernel: the mixed transition matrix is stochastic, keeps the target
  distribution and is strongly connected (`QBlue_MarQSim_Main_Correctness`).
* Min-cost flow: networkx's solver is not verified. Instead `check_sound`
  shows any flow accepted by the checker is feasible and of minimum cost, and
  `marqsim_checked_flow` shows such a flow gives a correct MarQSim kernel.

Assumed, not proved:

* MarQSim error bound. `QBlue_MarQSim_Approximation_Error_Bound` takes the
  per-step error and its composition as a hypothesis
  (`MarQSimAnalyticCertificate`), and the diamond norm is a parameter.
  The bound depends on how fast the chain mixes, so the QDrift-style constant
  used there should be read as an assumption.
* Jordan-Wigner is trusted, as in the paper.

There are no Admitted proofs in the build.

`Rltb` is extracted to OCaml's float `<`; the QDrift proofs take as a
hypothesis that it agrees with `<` on reals.
