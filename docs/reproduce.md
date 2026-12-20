# Reproducibility guide for a fixed certificate replay

Use the reviewed checkout specified in the authors' technical manifest. On Linux amd64, use a fresh working directory, a non-root account, Bash, Git, curl, GNU coreutils, tar with zstd, Docker Engine and Compose 2.24.4 or newer. Allow 8 GiB. Keep Git credentials on the host. Run the numbered blocks in order in **one Bash session**, starting at the checked-out project root.

## 1. Verify the checkout

```bash
set -eu -o pipefail
test "$(realpath .)" = "$(git rev-parse --show-toplevel)"
test -z "$(git status --porcelain)"
test -x comparisons/nfk/run
git rev-parse HEAD 'HEAD^{tree}'
cat lean-toolchain
```

Match the printed commit and tree to the authors' technical manifest. Expect `leanprover/lean4:v4.37.0`. This guide builds `.lake/build/bin/check-cert`. The broader `scripts/accept` suite uses its own build directory.

## 2. Prepare the pinned dependencies on the host

With both digest-addressed images cached, set `LEAN_ARCHIVE` to the absolute path of the official Linux x86-64 `lean-4.37.0-linux.tar.zst` for offline preparation. Otherwise leave it unset to use `scripts/prepare proof`. The manifest contains no external Lake packages. The build, audit, replay and recount use isolated containers with networking disabled.

```bash
set -eu -o pipefail
img=$(docker compose -f docker/compose.yaml --profile proof config --images)
py=python@sha256:f78d4aeebc7903c6a445e7480e2d765dc0f67e6d235564e66f1f556172e60612
for ref in "$img" "$py"; do
  docker image inspect "$ref" >/dev/null 2>&1 || docker pull --platform=linux/amd64 "$ref"
  docker image inspect "$ref" --format '{{.Id}} {{.Architecture}}'
done
if [[ -n ${LEAN_ARCHIVE:-} ]]; then
  printf '%s  %s\n' 7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43 "$LEAN_ARCHIVE" | sha256sum -c -
  mkdir -p .deps/lean
  tar --zstd --strip-components=1 --no-same-owner -xf "$LEAN_ARCHIVE" -C .deps/lean
else
  scripts/prepare proof
fi
```

## 3. Build from an empty Lake directory and inspect the theorems

```bash
set -eu -o pipefail
unset LAKE_DIR
test ! -e .lake
scripts/proof bash -eu -c '
  test ! -w /work/Resolution
  test ! -d .lake/build
  test "$(ls /sys/class/net)" = lo
  id
  grep -E "^(CapEff|NoNewPrivs):" /proc/self/status
  lean --version
  lake --version
  sha256sum lean-toolchain lakefile.toml lake-manifest.json
  if grep -nE "\b(sorry(Ax)?|admit|axiom|native_decide|unsafe)\b" Resolution.lean Main.lean Resolution/*.lean Examples/*.lean Tests/*.lean; then
    exit 1
  else
    test "$?" -eq 1
  fi
  echo "PASS source scan"
  lake build Resolution check-cert Examples.Direct Examples.John Examples.Dependent Tests.Controls Tests.Correspondence Tests.Adequacy
  lake env lean Tests/Axioms.lean
' 2>&1 | tee ../proof.log
sha256sum .lake/build/bin/check-cert
```

Read `../proof.log`. Check each main type and its own axiom line. Expect Lean 4.37.0, `PASS source scan`, a successful build and `PASS transitive dependencies within allowlist (114 declarations)`. Each main theorem reports only `propext` and `Quot.sound`. A lexical scan alone cannot establish this.

## 4. Replay the same records once on each path

The recognition-only NFK subset and the first-order terminals are an **experimental reconstruction**. See the [protocol](../comparisons/nfk/README.md) and [source boundaries](../comparisons/nfk/SOURCES.md) in this checkout. The directory `../nfk-replay` must be new.

```bash
set -eu -o pipefail
comparisons/nfk/run .lake/build/bin/check-cert ../nfk-replay
(cd ../nfk-replay && sha256sum -c SHA256SUMS)
cat ../nfk-replay/lean/verdicts.tsv
sha256sum ../nfk-replay/SHA256SUMS
test -z "$(git status --porcelain)"
```

The runner validates `comparisons/nfk/fixtures/SHA256SUMS`, loads `scrooge.json`, `john.json` and `dependent.json`, applies `mutation.json` separately and compares with `expected.json`. It exports the actual decoded proposals to `wire/`, then calls the freshly built `check-cert --mode linear-input-last` on each pair. The expected rows of `lean/verdicts.tsv` are

```text
scrooge	0	ACCEPT mode=linear-input-last clauses=8 steps=8 final=15
john	0	ACCEPT mode=linear-input-last clauses=8 steps=8 final=15
dependent	0	ACCEPT mode=linear-input-last clauses=3 steps=2 final=4
bad-binding	1	REJECT mode=linear-input-last id=8 reason=not-complementary
```

The last row changes only the image of key 0 from variable 3 to Scrooge at step 8. Both paths must parse it. Exit 2, a missing verdict or termination without a result is inconclusive.

## 5. Reconstruct the token table

The commit pins `comparisons/nfk/neutral.py` and `compare.py` (converter), `measure.py` (both token rules), grammar and engine. Their SHA-256 values are in `../nfk-replay/run.log`. This block uses the same Python image (3.12.16) and adds the quoted-identifier cost of the signature file to the quoted counts in `report/metrics.csv`. Both totals already include that file where applicable.

```bash
docker run --rm -i --pull=never --platform=linux/amd64 --network=none --read-only \
  --user "$(id -u):$(id -g)" --cap-drop=ALL --security-opt=no-new-privileges \
  -v "$PWD/comparisons/nfk:/src:ro" -v "$(realpath ../nfk-replay):/out:ro" \
  -w /src "$py" python3 -B - <<'PY' | tee ../table.txt
import csv, sys
from pathlib import Path
from measure import size
base = Path('/out')
print(sys.version.split()[0])
print('case surface primary quoted sig sig-quoted parents pivots lists pairs')
with (base/'report/metrics.csv').open() as f:
    for r in csv.DictReader(f):
        n, s = r['case'], r['surface']
        if n == 'bad-binding':
            continue
        sig = (base/'data'/(n+'.sig.json')).read_text()
        p,q = size(sig)[:2] if s in ('project-seq','shared-seq') else (0,0)
        assert p == int(r['sidecar_tokens'])
        t = int(r['input_quoted_tokens']) + int(r['trace_quoted_tokens']) + q
        print(n, s, r['tokens_with_sidecar'], t, p, q, r['parent_ids'],
              r['pivot_indices'], r['nonempty_substitutions'], r['binding_pairs'])
PY
```

The first two numeric columns give expected totals with the primary and quoted-identifier scanners.

```text
case surface primary quoted sig sig-quoted parents pivots lists pairs
scrooge project-seq 476 454 85 63 16 16 5 6
scrooge cli-json 1312 880 0 0 16 16 5 6
scrooge shared-seq 476 454 85 63 16 16 5 6
scrooge lean-defs 545 469 0 0 16 16 5 6
john project-seq 449 427 85 63 16 16 6 6
john cli-json 1197 795 0 0 16 16 6 6
john shared-seq 449 427 85 63 16 16 6 6
john lean-defs 499 435 0 0 16 16 6 6
dependent project-seq 144 132 45 33 4 4 1 2
dependent cli-json 326 218 0 0 4 4 1 2
dependent shared-seq 144 132 45 33 4 4 1 2
dependent lean-defs 150 136 0 0 4 4 1 2
```

Each `shared-seq` row equals its `project-seq` row because the converter uses those files. The `cli-json` row counts the generated transfer files. The Lean size reference includes local aliases and excludes shared constructors and proofs. These are counts of data and recorded fields, including forced indices. Search, author effort and native NFK execution are outside the experiment.

## 6. Check two focused examples in the kernel

This block is self-contained after step 3. It reconstructs the exact typed mutation and checks two different right positions with identical supplied results. It does not modify the checker or add declarations to the 114-target audit.

```bash
scripts/proof lake env lean --stdin <<'LEAN' 2>&1 | tee ../focused.log
import Tests.Correspondence
open Resolution Examples
set_option maxHeartbeats 2000000
def bad : Certificate :=
  { Scrooge.linear with steps := Scrooge.linear.steps.map fun s =>
    if s.id = 8 then {s with bindings := [(0, Scrooge.S)]} else s }
theorem pilot_rejection :
    verifyLinear Scrooge.input bad = .error ⟨8, .notComplementary⟩ := by rfl
def a := k "a"
def problem : CNF := [[pos "P" [a]], [neg "P" [v 0], neg "P" [a]]]
def atRight (j : Nat) : Certificate :=
  ⟨[⟨2,0,1,0,j,[(1,a)],[neg "P" [a]]⟩, ⟨3,2,0,0,0,[],[]⟩],3⟩
theorem two_positions :
    checkLinear problem (atRight 0) = true ∧ checkLinear problem (atRight 1) = true ∧
    ¬ ∃ d, LinearRefutation problem d ∧ Encodes problem d (atRight 0) ∧
        Encodes problem d (atRight 1) := by
  have h : checkLinear problem (atRight 0) = true := by decide +kernel
  have k : checkLinear problem (atRight 1) = true := by decide +kernel
  refine ⟨h, k, ?_⟩
  rw [same_derivation_iff h k]
  decide +kernel
#print axioms pilot_rejection
#print axioms two_positions
LEAN
```

Expect no axioms for `pilot_rejection` and only `propext` and `Quot.sound` for `two_positions` in `../focused.log`. This checks a concrete ambiguity. The general counting argument is separate.

## 7. Check occurrence deletion with AnTT

Run this block on its own from the repository root. See the [AnTT guide](../comparisons/antt/README.md) for additional prerequisites, offline staging, statements and scope. Use a new directory for the prepared inputs, the build and each result. The download cache can be reused.

```bash
set -euo pipefail
comparisons/antt/prepare ../antt-downloads ../antt-inputs
comparisons/antt/build ../antt-inputs ../antt-build
comparisons/antt/check ../antt-inputs ../antt-build ../antt-results
(cd ../antt-results/logs && sha256sum -c SHA256SUMS)
(cd comparisons/antt && sha256sum -c ../../../antt-results/logs/inputs.sha256)
cat ../antt-results/logs/summary.txt
```

Expect the positive checks to succeed, `core.log` to end in `passed` after both kernels, and the isolated claim `endpoints_suffice` to fail at its proof. The script checks the cause of the failure. Preserve `logs/` alongside the source revision. To recheck with a clean cache, repeat only the check step with a new result directory.

## Evidence map

All Lean modules below have the `.lean` extension. Paths for reports are relative to `../nfk-replay/`.

| Claim or data | Where to check | Expected evidence |
|---|---|---|
| Typed semantic implication | `Resolution/Soundness`, `check_sound` | `../proof.log`, `check = true` implies `Unsat` |
| Fixed certificate | `Resolution/Correspondence`, `accepted_iff_aligned` | `../proof.log`, `checkLinear = true` iff some `LinearRefutation` also satisfies `Encodes` for that certificate |
| Sharing a witness | `Resolution/Canonical`, `same_derivation_iff` | For two certificates accepted on the same input, shared witness iff canonical records agree. Step 6 rules out sharing in its example |
| Scrooge and John | `Examples/Scrooge`, `linear_accepted` and `Examples/John`, `accepted`, step 4 | `report/outcomes.csv`, rows 8–15 in `wire/lineage.csv`. At 11 Scrooge retains positions 1 and 3 from 3@1 and 5@0 |
| Function application | `Tests/Correspondence`, `functional_linear`, step 4 | Final 4 in `lean/verdicts.tsv` |
| Negative control | `comparisons/nfk/fixtures/mutation.json`, steps 4 and 6 | ID 8 after decoding. `binding_rejected` in `Tests/Controls` concerns a different, ordinary trace |
| Token counts | Step 5, `measure.size` | `../table.txt` and `report/metrics.csv`. Compare both scanners and the shared input |
| Selection and side-position ambiguity | Step 7, `comparisons/antt/src/Lib.antt` | `../antt-results/logs/core.log` shows `pick_decompose`, both directions of `delete_equal_iff_run`, the complete pair and the fixed-prefix version |

Compare `../nfk-replay/SHA256SUMS` with the replay checksum in the authors' technical manifest. This index covers generated data, observations, transfer, verdicts and reports. Build logs and local binary digests can vary. The earlier totals of 23 command-line scenarios and 11 decoding checks belong to the separate historical suite.

OpenAI Codex prepared this guide and the two focused checks. No change to proof or runtime sources is required.
