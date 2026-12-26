# QBlue artifact: Coq proofs, extracted compiler, benchmarks.
#   docker build -t qblue .
#   docker run --rm -it qblue make quick      # proofs + compiler + tests, a few minutes
#   docker run --rm -it qblue make artifact   # everything in the paper, many hours
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
      opam libgmp-dev pkg-config m4 git make gcc g++ perl ca-certificates \
      curl unzip bzip2 patch rsync \
      python3 python3-venv python3-pip \
    && rm -rf /var/lib/apt/lists/*

RUN useradd -m qblue
USER qblue
WORKDIR /home/qblue

# same versions as the switch the paper runs used
RUN opam init -y --bare --disable-sandboxing \
 && opam switch create qblue ocaml-base-compiler.4.12.0 \
 && opam repo add -y coq-released https://coq.inria.fr/opam/released \
 && opam install -y coq.8.16.1 coq-quantumlib.1.8.0 dune.3.21.0 menhir.20250912 \
      yojson.3.0.0 zarith.1.14 \
 && opam pin add -y coq-sqir "git+https://github.com/inQWIRE/SQIR.git#134fb942265091baa3e3972f78f72da41827351f" \
 && opam pin add -y coq-voqc "git+https://github.com/inQWIRE/SQIR.git#134fb942265091baa3e3972f78f72da41827351f" \
 && opam clean -a -c -s --logs

ENV OPAMSWITCH=qblue
WORKDIR /home/qblue/qblue
COPY --chown=qblue:qblue requirements.txt requirements-lock.txt ./
RUN python3 -m venv .venv && .venv/bin/pip install --no-cache-dir -r requirements-lock.txt

COPY --chown=qblue:qblue . .
# check the proofs and build the compiler once, so `make quick` is fast
RUN opam exec -- make proofs extract build

ENTRYPOINT ["opam", "exec", "--"]
CMD ["bash"]
