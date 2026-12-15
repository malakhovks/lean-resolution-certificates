# Restricted replay with an experimental NFK subset

## What the experiment measures

A certificate is supplied in full. How much data must the user-facing notation express to replay that **same** trace? The unit of comparison is one ordered input and one candidate, with every parent, pivot, binding, proposed output and final reference fixed. Search and performance are outside the protocol. Scrooge is [Novak's exercise 2](https://www.cs.utexas.edu/~novak/reso.html), with a [published solution](https://www.cs.utexas.edu/~novak/resosol.html). John is his worked example. The particular indexed certificates, negative mutation and functional-term control are project data.

This is a recognition-only **reference reconstruction**. No native NFK runtime for first-order resolution has been validated here. The published metalanguage informs a small grammar interpreter. Local Python terminals implement the additional FOL rules. These terminals do not call Lean. A later, separate check uses the repository's existing Lean CLI. Only the typed Lean theorem has a kernel-checked soundness guarantee.

## Run once

Use Linux amd64, a non-root account, Bash, GNU coreutils, Git, Docker and Compose supporting `!override` (v2.24.4+). The prep step can access the network. The three roles below use no package index during execution. The only Python dependency is its standard library.

```bash
# From the repository root. Pull once, or import the image by digest.
docker pull --platform=linux/amd64 python@sha256:f78d4aeebc7903c6a445e7480e2d765dc0f67e6d235564e66f1f556172e60612

# Only when a matching proof environment or binary is missing
scripts/prepare proof
scripts/proof lake build check-cert

# Pass an existing binary built from the same checker sources and a new path.
comparisons/nfk/run .lake/build/bin/check-cert ../nfk-replay
(cd ../nfk-replay && sha256sum -c SHA256SUMS)
```

An earlier clean build can supply its `build/bin/check-cert` directly. Verify the source revision and binary hash first. The runner records the binary digest, HEAD, index tree, worktree status and hashes of comparison sources. It never rebuilds Lean or runs the general acceptance suite. Containers have a nonzero UID, read-only root, no capabilities, no network and small writable output mounts. The Compose override keeps the proof image and replaces its mounts. No host paths for credentials, sockets, user homes or unrelated project material are required.

1. `compare.py prepare` checks the manifest, matches the three frozen objects to the existing fixtures in both directions and generates the object notation. The fourth case is a single replacement defined by `fixtures/mutation.json`.
2. `engine/main.py` sees only `engine/`, `grammar/`, `data/` and its empty output directory. It checks the metalanguage subset, recognizes the candidate and runs the inference program. It has no reference trace, expected verdict, comparison code or Lean binary mounted.
3. `compare.py transfer` compares the decoded data with the frozen records by value, checks occurrence order, selected instances, computed residues and ancestry, and exports the **decoded proposal** to a fresh CLI pair. An invalid proposal is preserved. No replacement with an expected conclusion is permitted.
4. `lean.sh` runs `--mode linear-input-last` only on the four newly converted pairs. `measure.py` checks each exit code and the entire verdict, then computes data sizes. Exit 2, unsupported syntax, parse errors and missing output cannot pass as a rule rejection.

Inspect `report/outcomes.csv`, `report/metrics.csv`, `wire/lineage.csv`, `observed/*.json`, `run.log` and `SHA256SUMS`. Only compare completed runs with the same scope. The native NFK column records an unavailable capability of this experiment.

## Frozen objects and notation

`fixtures/{scrooge,john,dependent}.json` are generated neutral serializations of the existing ordered project data. `fixtures/expected.json` is separate. A signature enumerates (kind, name, arity). Clauses have input IDs, and each literal has a zero-based occurrence index, sign, symbol and argument list. A variable is `["V",index]`. An application is `["F",name,args]`, with an empty list for a constant. Each step has its own ID, center and side pairs (ID, position), ordered binding pairs and indexed output. Input IDs and occurrence numbers are validated before projecting to positional lists.

The following surface is a **project object language**. The NFK-style definitions that recognize it are in `grammar/`. The distinction matters when attributing notation.

| Data | Rule |
|---|---|
| Input row | `id: [literals];` in order, starting at zero |
| Literal | mandatory `+` or `-`, identifier, parentheses, one or more comma-separated terms |
| Term | `$n` for a variable, bare identifier for a constant, `f(t,...)` for a non-nullary application |
| Inference | `id: center@position side@position {bindings} [proposed literals];` |
| Binding | `$n=term;`, no repeated keys |
| Closure | `end id;`, empty clause written `[]` |

For instance `8: 0@1 3@0 {$0=$3;} [-CHILD($3) -REINDEER($5) +LOVES($3,$5)];` records all choices. One control changes only the image of variable 0 to `Scrooge`. The proposed conclusion is untouched. The two selected literals then have opposite signs but incompatible supplied instances. A more general unifier is never sought.

The first center and every side come from the input. Later centers are the immediately previous result. The terminal program uses a disjoint even/odd renaming, then **one simultaneous** substitution, then selects the last center occurrence and the specified side occurrence. For opposite instantiated pivots, write the resulting parents as `xs ++ [flip q]` and `ys ++ q :: zs`. The only proposed residue that can match is `xs ++ (ys ++ zs)`. Only selected occurrences disappear. IDs increase from the input length. The named last clause must be empty. With zero steps the specified input row must itself be empty.

For Scrooge, the required positions at ID 11 are 1 and 3. They descend from `3@1` and `5@0`. The second disappears at 12 and the first at 14. John uses the constants `a` and `b` without a distinctness premise. The functional-term case checks `f(x)` and two local variables numbered zero. No example establishes correctness of obtaining clauses from formulas.

## Measuring notation

All generated surfaces start from the same frozen candidate. Report four rows per successful problem and three per control.

* `project-seq` counts the generated object record and a separate signature sidecar used for arity validation.
* `cli-json` counts the two generated checker files. The checker infers symbol kind and arity from occurrences. Keys and delimiters count.
* `shared-seq` counts the **same entry files** with the exporter and checker downstream. It is an input-cost control within the same run. No extra inference run is counted. This row shares the front end and is not independent confirmation of the parser.
* `lean-defs` measures existing Lean source data only. It includes local aliases and the ordered input, plus just `linear` or `trace`. Imports, comments, blank lines, other traces, proofs, the shared constructors in `Examples.Common` and the checker are excluded. This is a size reference, without a new elaboration run.

The primary lexeme rule is `[A-Za-z][A-Za-z0-9]*|[0-9]+|[^\s]` on Unicode text. Every other non-whitespace code point, including a quote, is a token. The sensitivity column recognizes a double-quoted identifier as one token before trying the same rule. Byte counts use UTF-8 including LF. Source slices trim trailing whitespace and discard blank lines. Generated JSON is compact, key-sorted and LF-terminated. Totals with and without the sidecar remain separate. Counts of symbols, clauses, supplied nonempty substitutions, binding pairs, IDs, choices, steps and proposed result literals are structural. A forced position still counts when it is encoded.

Common setup consists of the baseline fixture mapping, the local recognizer and terminal library or the Lean data constructors and checker, and the optional converter. Per problem, the record contains the supplied choices plus any local aliases or required sidecar. There are zero manual edits to generated surfaces. The single mutation is specified separately and applied programmatically. Human effort in producing the original witnesses is unknown. A generated input length measures encoding size, not usability, speed, proof strength or search effort.

See [source boundaries](SOURCES.md) for what was reconstructed. The Python paths and JSON translation are outside all Lean theorems.
