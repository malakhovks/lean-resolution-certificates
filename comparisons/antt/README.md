# Occurrence deletion in AnTT

[AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt) is the research-preview proof assistant used for Rattle's contracts and proofs. This project uses its standalone command-line tools. The input is a list of arbitrary elements and zero-based positions. For resolution each element represents a complete signed literal after renaming and substitution.

## The claim

Write `D−i` for deletion at position `i`. For `u < v < length D`,

```text
D−u = D−v  iff  D[k] = D[u] for every k from u through v, inclusive.
```

[Lib.antt](src/Lib.antt) defines `Run` by pointwise lookup over the closed interval. In the theorem the lookups are all in range. Equal endpoints alone do not suffice. The proof cancels the shared initial segment recursively. At the first position, equality of the remaining lists equates successive entries through the second position. Conversely a constant segment allows any one copy to be removed.

| Checked statement in `Resolution` | Content |
| --- | --- |
| `pick_inside`, `pick_outside`, `pick_spec` | A valid position returns the indexed element and its ordered remainder. A position beyond the last element fails. Success implies validity and identifies both components. |
| `delete_order`, `pick_size` | A deletion takes the prefix and skips one occurrence before appending the suffix. A successful pick shortens the list by one. |
| `pick_decompose`, `pick_at`, `pick_last_iff` | Recover the precise split and index from success, select at a given split, and characterize selection at the last index. Compare `Resolution/Syntax.lean` and `Resolution/Rule.lean` in the Lean checkout. |
| `run_of_delete_equal`, `delete_equal_of_run`, `delete_equal_iff_run` | Necessity, sufficiency and the two directions together. No equality decision procedure is required. |
| `pick_equal_iff_run`, `result_equal_iff_run` | The same criterion characterizes equality of the full returned pair, and equality of remainders after prepending any fixed center prefix. |

The two definitions of `pick` follow the same three cases. Their correspondence is a source comparison. No formal translation between Lean and AnTT is assumed. The AnTT proofs cover list operations only. The Lean checker still handles the resolution rule, substitution, traces and semantics. Counting completions of an entire trace and analyzing translations require further arguments. No Rattle executable is built.

## Reproduce

Use a non-root account on Linux x86-64 with local Docker, Bash, GNU coreutils, GNU tar with gzip and xz, curl, and Python 3.11 or newer with `tomllib` and `tarfile.data_filter`. Budget at least 9 GiB of RAM for the upstream release build and several GiB of free space. Start in this directory. The example uses a fresh directory under your current account.

```bash
set -euo pipefail
out=$(mktemp -d)
echo "$out"
./prepare "$out/downloads" "$out/inputs"
./build "$out/inputs" "$out/build"
./check "$out/inputs" "$out/build" "$out/results"
(cd "$out/results/logs" && sha256sum -c SHA256SUMS)
sha256sum -c "$out/results/logs/inputs.sha256"
cat "$out/results/logs/summary.txt"
```

Only `prepare` needs the network on first use. It checks the source archive, Cargo lockfile, the Rust nightly of 2026-08-15 and every crate checksum. The local Docker image is pinned by digest. Keep the downloads and image for offline use. With those available, `OFFLINE=1 ./prepare "$out/downloads" "$out/fresh"` reconstructs the inputs without a download. The source tree includes the standard library's symlink targets. No host Rust installation, Bazel or Lean packages are needed.

The build runs `cargo build --release --locked --offline -p antt -p antt-core` in the upstream `antt` directory. It preserves overflow checking. Build and verification containers run without network access, with read-only inputs. To repeat the proofs without rebuilding, give `./check` the same inputs and build, and a new third directory.

## Inspect the evidence

1. Read `positive.log`. The library and [closed examples](tests/positive/src/Lib.antt) start from separate empty caches. The runner compares the two copies of `Resolution.oantt` byte for byte. In `two_positions`, the distinct side literals become two adjacent copies of ¬P(a) after the binding. In Scrooge result 11, positions 1 and 3 of the next center hold ¬REINDEER(v9) with ¬REDNOSE(v9) between them. The residues differ. These examples use named literals, with a single local map for the binding.
2. Compare `statements.txt` with the source. It extracts the 13 named list lemmas, 18 examples and one standard library control from `core.log`. The [core checker](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/core-checker.md) reads the same frozen objects with the main and proved kernels. `command.txt` records the invocation. Expect both kernel headings, no admitted axioms or native answers and a final `passed`. The checks share components, including the input reader and the toolchain.
3. Read `negative.log`. The isolated [false claim](tests/negative/src/Lib.antt) attempts to equate the picks at 0 and 2 in `[true, false, true]` by reflexivity. It must fail at that proof. The residues are `[false, true]` and `[true, false]`. The positive example `counterexample` proves the negation of the exact claim. The proof of `separated` treats the Scrooge instance.
4. Keep `build.log` from the build directory and the files under `results/logs/`. The logs include the hashes of the checked sources, both tools and the cache objects. Cache and binary hashes identify a run. Reproduction is judged by the statements, checks and verdicts.
