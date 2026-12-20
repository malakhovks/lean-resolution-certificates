# First-order resolution certificates in Lean 4

This repository checks explicit binary resolution refutations of first-order clauses. Its main theorem is [`Resolution.check_sound`](Resolution/Soundness.lean). If a certificate is accepted, the given list of universally closed clauses has no model on any nonempty carrier. Functions and predicates are uninterpreted. The signature distinguishes the kind, spelling and number of arguments of a symbol. There is no built-in equality.

The theorem starts with **typed Lean data**. File parsing, correspondence to a source problem, search, translation into CNF, Skolemization and extraction of an executable are outside that theorem. The checker validates a supplied substitution. It does not compute an MGU or decide satisfiability. Rejection, a timeout and absence of a certificate leave satisfiability unknown.

For the restricted mode, [the correspondence guide](docs/correspondence.md) explains how to recover a derivation from an accepted certificate and construct a certificate from a derivation. Both directions are proved in Lean. The rules are defined independently of the executable checker.

The [reproducibility guide](docs/reproduce.md) shows how to record the source revision, build the checker, audit the theorems, replay the examples and check the AnTT lemmas.

## Requirements

Use a non-root account on Linux x86-64 with Bash, Docker Engine, Compose 2.24.4 or newer, Git, curl, GNU tar with zstd, and coreutils. Allow about 8 GiB of free space. Lean runs in Docker. The [AnTT guide](comparisons/antt/README.md#reproduce) lists the additional requirements for that check.

## Clean build and example replay

Run from the root of a fresh checkout with no `.lake` directory. Only dependency preparation needs network access. The [guide](docs/reproduce.md#2-prepare-the-pinned-dependencies-on-the-host) gives the cached, offline preparation route.

```bash
set -euo pipefail
unset LAKE_DIR
test ! -e .lake
scripts/prepare proof
scripts/proof lean --version
scripts/proof lake build Resolution check-cert
scripts/proof .lake/build/bin/check-cert --mode resolution \
  Examples/data/scrooge.cnf.json Examples/data/scrooge.trace.json

docker pull --platform=linux/amd64 python@sha256:f78d4aeebc7903c6a445e7480e2d765dc0f67e6d235564e66f1f556172e60612
comparisons/nfk/run .lake/build/bin/check-cert ../nfk-replay
(cd ../nfk-replay && sha256sum -c SHA256SUMS)
cat ../nfk-replay/lean/verdicts.tsv
```

Expect Lean 4.37.0, a successful build, and `ACCEPT mode=resolution clauses=8 steps=8 final=15` for ordinary Scrooge. The [pilot](comparisons/nfk/README.md) reads the frozen `scrooge.json`, `john.json` and `dependent.json` and applies `mutation.json` as a fourth case. Start with a new `../nfk-replay` directory. Expect the following restricted-mode outcomes.

| Fixture | CLI exit | Outcome |
|---|---:|---|
| Scrooge | 0 | `ACCEPT mode=linear-input-last clauses=8 steps=8 final=15` |
| John | 0 | `ACCEPT mode=linear-input-last clauses=8 steps=8 final=15` |
| Function term | 0 | `ACCEPT mode=linear-input-last clauses=3 steps=2 final=4` |
| Scrooge, altered binding | 1 | `REJECT mode=linear-input-last id=8 reason=not-complementary` |

The runner returns success when both paths match all four expected outcomes. Read `report/outcomes.csv`, `report/metrics.csv` and `wire/lineage.csv` in the output directory. The [guide's token recount](docs/reproduce.md#5-reconstruct-the-token-table) adds the quoted-identifier totals including the signature sidecar.

## Checking occurrence deletion with AnTT

The [AnTT project](comparisons/antt/README.md) formalizes the list operation used by the checker in a second proof assistant. It proves that deleting two different valid positions gives the same ordered remainder exactly when every entry from one position through the other is equal. The proof applies to lists of instantiated signed literals, with their repetitions intact.

AnTT is the proof assistant used by Rattle. Its standalone tools check the list lemmas and examples. Lean remains responsible for certificate acceptance, soundness and the correspondence with derivations. The [AnTT commands](docs/reproduce.md#7-check-occurrence-deletion-with-antt) run separately from the Lean build and NFK replay.

## Broader acceptance suite

The acceptance suite uses the Linux amd64 image pinned by digest in [Compose](docker/compose.yaml). Preparation downloads only missing dependencies. Lean [4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) is selected in `lean-toolchain`. The archive SHA-256 is checked in `scripts/prepare`. The Lake manifest has no external packages. A predownloaded archive can be supplied as an absolute path via `LEAN_ARCHIVE`.

```bash
scripts/prepare proof
scripts/accept ../proof-results
```

Choose a new results directory. The script checks that the checkout is clean, creates an empty Lake directory under `.run`, builds the checker, audits theorem dependencies, and runs the CLI and decoding tests. Check the exit status, `environment.log` and `proof.log`. The NFK and AnTT checks run separately.

The container mounts the toolchain, project inputs and test scripts read-only. It uses a writable Lake directory and a temporary directory, runs as the caller's nonzero UID, and has a read-only root filesystem, no network and no Linux capabilities.

## Individual commands

These are alternatives for development or independent inspection. They use `.lake` by default, separate from the clean run.

```bash
scripts/proof lake build Resolution check-cert Examples.Direct Examples.John Examples.Dependent Tests.Controls Tests.Correspondence Tests.Adequacy
scripts/proof lake env lean Tests/Axioms.lean
scripts/proof scripts/test
scripts/proof lake exe check-cert --mode resolution Examples/data/scrooge.cnf.json Examples/data/scrooge.trace.json
scripts/proof lake exe check-cert --mode linear-input-last Examples/data/scrooge.cnf.json Examples/data/scrooge-linear.trace.json
```

For an external input pair, build the executable first. Mount only the two files.

```bash
scripts/proof --files /absolute/input.json /absolute/trace.json \
  .lake/build/bin/check-cert --mode resolution /in/cnf.json /in/trace.json
```

| Exit | Report | Meaning |
|---|---|---|
| 0 | `ACCEPT` | All checks in the requested mode succeeded. |
| 1 | `REJECT` | The certificate decoded but failed a rule. The failing ID and reason are printed. |
| 2 | `INPUT_ERROR` | Usage, read or decoding error. |

Unexpected process termination is inconclusive. The [format specification](docs/format.md) gives indexing, substitutions and an example. Check the problem independently before accepting a trace supplied by someone else.

## Scope of the proofs

| Declaration | What to inspect |
|---|---|
| [`Resolution.eval_subst` and `rename_sound`](Resolution/Semantics.lean) | Evaluation under substitution and preservation of universally valid clauses |
| [`Resolution.resolve_sound`, `replay_sound`, `check_sound`](Resolution/Soundness.lean) | Binary step, model invariant and contradiction from the named empty clause |
| [`Resolution.checkLinear_iff`, `checkLinear_sound`](Resolution/Linear.lean) | Exact additional trace conditions and inherited semantic soundness |
| [`Resolution.accepted_iff_aligned`, `linear_refutation_iff`](Resolution/Correspondence.lean) | Trace-wise and existence equivalences with the [inductive rules](Resolution/Derivation.lean) |
| [`Resolution.rename_encoding`, `accepted_iff_prescribed`](Resolution/Renaming.lean) | Change the apart embeddings at each step while transporting the substitution and preserving the certificate |
| [`Resolution.same_derivation_iff`](Resolution/Canonical.lean) | A test for a common derivation witness on two accepted linear certificates |
| [`Tests.Correspondence`](Tests/Correspondence.lean) | Witness transport, repeated occurrences, empty roots, unused bindings and unchecked data |
| [`Tests.Adequacy`](Tests/Adequacy.lean) | A consequence that cannot be the exact result of a single binary step |
| [`Examples.Scrooge`](Examples/Scrooge.lean) | Two kernel-checked eight-step refutations of one shared ordered input |
| [`Tests.strict_filter`](Tests/Controls.lean) | Proper inclusion of accepted **traces**, without comparing the sets of refutable problems |
| [`Examples.John`](Examples/John.lean) and [`Examples.Dependent`](Examples/Dependent.lean) | Witness constants and a separate positive-arity function example |
| [`Examples.Direct`](Examples/Direct.lean) | Independent logical controls, with no checker import |

In `linear-input-last`, the initial center is an input clause. Later centers are the immediately preceding results. The left pivot is the last occurrence in the center. All right parents must belong to the initial input. Repeated literals are retained. The mode omits framed literals, ancestor reduction, factoring and MGU checks. The mode implements a restricted rule and makes no completeness guarantee.

[Tests/Axioms.lean](Tests/Axioms.lean) prints transitive axioms and checks an allowlist. `propext` identifies logically equivalent propositions. `Quot.sound` identifies quotient representatives related by the underlying relation and can occur through function extensionality in library proofs. Closed sample computations use kernel reduction. [Tests/Compare.lean](Tests/Compare.lean) compares JSON samples to the actual Lean values at runtime. This is a finite integration check.

## Sources of the exercises

Scrooge is exercise 2 in G. S. Novak's [Resolution Example and Exercises](https://www.cs.utexas.edu/~novak/reso.html). His [selected solutions](https://www.cs.utexas.edu/~novak/resosol.html) give its predicate formulas. John is the worked example on the first page. The encodings, substitutions and step IDs here follow this repository's format.
