# Working with typed linear certificates

Import `Resolution` to use the full API. All names below are in the `Resolution` namespace. The endpoint remains the input `CNF`. See [the format guide](format.md) for wire data and the distinct ordinary mode.

## Read the independent rules first

[Derivation.lean](../Resolution/Derivation.lean) imports only the syntax module. `LinearRefutation input d` selects a starting position in the input and asks for a `LinearDerivation` from that clause. Each node stores a right input position, a right pivot occurrence, two injective variable embeddings with disjoint ranges, a simultaneous substitution and a result. It carries no database of intermediate clauses or executable verification condition.

With the embeddings and substitution applied, `Inference.Rule` requires these list decompositions. Here `++` is concatenation.

```text
center instance = xs ++ [q.flip]
side instance   = ys ++ [q] ++ zs
right index     = length ys
result          = xs ++ (ys ++ zs)
```

The result becomes the next center. The only terminal node is an empty center with no remaining inferences. There is no contraction of repeated literals. A sequence of length zero must start at an actual empty input clause. The empty input list has no such start.

## Convert in either direction

| Operation | Input evidence | Lean result |
|---|---|---|
| `c.extract` | `h : checkLinear input c = true` | `LinearDerivation.ofAccepted h` proves `LinearRefutation input c.extract`. `extract_represents h` relates the data to this same certificate. |
| `LinearDerivation.encode input d` | `h : LinearRefutation input d` | `LinearDerivation.encode_represents h` proves alignment. `LinearDerivation.encode_accepted h` proves acceptance. |
| `d.renamed input plan` | `h : LinearRefutation input d` | `rename_encoding h plan` preserves validity and the exact encoded certificate. |
| `canonicalize input c` | `h : checkLinear input c = true` | `canonicalize_accepted h` and `canonicalize_idempotent h` justify reuse on accepted traces. |

For a start at input index `i` and input length `n`, the first step has ID `n` and left parent `i`. Step `k > 0` has ID `n+k` and left parent `n+k-1`. The side index always addresses an input. Every left pivot is `length center - 1`. A rule entails that the current center is nonempty. The final ID is the last step ID or `i` for zero steps.

[Encoding.lean](../Resolution/Encoding.lean) defines `Encodes` using `Alignment`. It relates addresses, positions, variable images and recorded results, leaving logical correctness as a separate obligation. For an aligned pair `h : Encodes input d c`, `h.accepted_iff` states that checking `c` succeeds exactly when `d` is a refutation. [Rule.lean](../Resolution/Rule.lean) uses list decomposition to relate a single rule to executable resolution. [Run.lean](../Resolution/Run.lean) handles the address and prefix invariant during replay.

## Variable transport

[Transport.lean](../Resolution/Transport.lean) uses only variables actually present in the two parents, traversing nested terms as well. If the witness uses `L`, `R` and `σ`, its certificate needs these images.

```text
2*x     ↦ σ (L x)    for each x occurring in the center
2*y + 1 ↦ σ (R y)    for each y occurring in the side
```

The encoder emits one entry per distinct key, in order of last occurrence. The witness function can have infinite support. Explicit term images remain unchanged, including any variables they contain. `Inference.Represents` allows different key order, unused distinct keys and omitted identity entries. Even a variable occurring only in an eliminated pivot must have the right image.

[Renaming.lean](../Resolution/Renaming.lean) transports images back to any prescribed pair of embeddings per step ID. The finite table is constructed directly on the parents, with no global inverse or choice of fresh names. `accepted_iff_prescribed input c plan` quantifies over each fixed plan and produces a refutation encoding exactly `c`, with finite substitution witnesses under those names. This does not quotient residual clauses by arbitrary variable renaming.

## Choose a theorem for the task

- `checkLinear_iff` splits validation into ordinary checking and the linear guard on a given list of steps.
- [`accepted_iff_aligned`](../Resolution/Correspondence.lean) relates an individual trace to an independent derivation via `Encodes`. `linear_refutation_iff` drops the individual witnesses on both sides. Neither direction starts from unsatisfiability.
- `LinearDerivation.unsat` composes encoding with `checkLinear_sound`.
- [`same_derivation_iff`](../Resolution/Canonical.lean) relates two accepted traces on the same input. A common derivation witness exists precisely when the two canonical certificates are equal. The equality retains input addresses, occurrence choices, variable images and the result sequence. It is finer than equality of final clauses.

**Always check the original first.** Re-encoding can reconstruct fields that an invalid file got wrong. `Tests.Correspondence.unchecked_repair` gives a concrete failing left index that disappears under re-encoding. The CLI has no pre-validation normalization pass.

## Inspect the controls

```bash
scripts/proof lake build Tests.Correspondence Tests.Adequacy
scripts/proof lake env lean Tests/Axioms.lean
```

[Correspondence controls](../Tests/Correspondence.lean) include a witness built independently of extraction, swapped and shifted namespaces, an infinite-support substitution, duplicate literals, omitted identity entries and distinct pivot-only images. [Adequacy controls](../Tests/Adequacy.lean) use the example in [Chihani, Miller and Renaud, §5](https://www.lix.polytechnique.fr/Labo/Dale.Miller/papers/cade2013.pdf#page=13). A weakened consequence is valid in every model of its parents, yet no step on those two parents can yield that three-literal result. `resolve_length` rules it out even in ordinary mode. This comparison checks the local rule only. No external checker is invoked.
