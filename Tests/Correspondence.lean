import Resolution.Renaming
import Tests.Controls
import Examples.John
import Examples.Dependent

/-! Kernel controls for both directions and for equality of canonical encodings. -/
namespace Tests.Correspondence
open Resolution Examples

set_option maxHeartbeats 2000000

theorem scrooge_extract : LinearRefutation Scrooge.input Scrooge.linear.extract :=
  LinearDerivation.ofAccepted Scrooge.linear_accepted

theorem scrooge_encode :
    checkLinear Scrooge.input (LinearDerivation.encode Scrooge.input Scrooge.linear.extract)
      = true := by decide +kernel

theorem john_extract : LinearRefutation John.input John.trace.extract :=
  LinearDerivation.ofAccepted John.accepted

theorem john_encode :
    checkLinear John.input (LinearDerivation.encode John.input John.trace.extract)
      = true := by decide +kernel

/-- Deleting one of the repeated literals from result 11 changes the inference. -/
def collapsed : Certificate :=
  { Scrooge.linear with steps := Scrooge.linear.steps.map fun s =>
    if s.id = 11 then {s with result := s.result.dropLast} else s }

theorem collapsed_rejected :
    verifyLinear Scrooge.input collapsed = .error ⟨11, .wrongResult⟩ := by rfl

theorem not_last_has_no_aligned_derivation :
    ¬ ∃ d, LinearRefutation Scrooge.input d ∧ Encodes Scrooge.input d Scrooge.ordinary := by
  intro h
  have ok := (accepted_iff_aligned _ _).mpr h
  rw [Scrooge.ordinary_not_linear] at ok
  contradiction

theorem ancestor_has_no_aligned_derivation :
    ¬ ∃ d, LinearRefutation ancestorInput d ∧ Encodes ancestorInput d ancestorTrace := by
  intro h
  have ok := (accepted_iff_aligned _ _).mpr h
  unfold checkLinear at ok
  rw [ancestor_rejected] at ok
  contradiction

/-- Both parents have variable zero. The abstract derivation uses odd left
    names, even right names and a substitution with infinite support. -/
def swapped : ApartNames :=
  ⟨rightVar, leftVar, rightVar_inj, leftVar_inj, fun x y => Ne.symm (apart y x)⟩

open Examples.Dependent in
def functional : DerivationData :=
  ⟨0, [⟨1, 0, swapped, fun i => if i = 1 then c else f c, [pos "Q" [f c]]⟩,
       ⟨2, 0, swapped, Term.var, []⟩]⟩

open Examples.Dependent in
theorem functional_refutes : LinearRefutation input functional := by
  refine ⟨[pos "R" [v 0, f (v 0)]], rfl, ?_⟩
  refine .next (b := [neg "R" [c, v 0], pos "Q" [v 0]]) rfl ?_ ?_
  · exact ⟨[], [], [pos "Q" [f c]], neg "R" [c, f c], rfl, rfl, rfl, rfl⟩
  · refine .next (b := [neg "Q" [f c]]) rfl ?_ .done
    exact ⟨[], [], [], neg "Q" [f c], rfl, rfl, rfl, rfl⟩

theorem functional_encoding :
    LinearDerivation.encode Dependent.input functional = Dependent.trace := by rfl

theorem functional_linear : checkLinear Dependent.input Dependent.trace = true :=
  functional_encoding ▸ LinearDerivation.encode_accepted functional_refutes

def emptyAtOne : CNF := [[pos "P" []], []]

theorem empty_root : LinearRefutation emptyAtOne ⟨1, []⟩ := ⟨[], rfl, .done⟩

theorem zero_steps :
    LinearDerivation.encode emptyAtOne ⟨1, []⟩ = ⟨[], 1⟩ ∧
    checkLinear emptyAtOne ⟨[], 1⟩ = true ∧ checkLinear emptyAtOne ⟨[], 0⟩ = false ∧
    checkLinear [] ⟨[], 0⟩ = false := by decide +kernel

open Examples.Dependent in
/-- Binding order is reversed. Key 17 is unused in either parent. -/
def padded : Certificate :=
  ⟨[⟨3, 0, 1, 0, 0, [(1, f c), (17, k "extra"), (0, c)], [pos "Q" [f c]]⟩,
    ⟨4, 3, 2, 0, 0, [], []⟩], 4⟩

theorem padded_accepted : checkLinear Dependent.input padded = true := by decide +kernel

theorem padded_shared :
    Dependent.trace ≠ padded ∧
    ∃ d, LinearRefutation Dependent.input d ∧
      Encodes Dependent.input d Dependent.trace ∧ Encodes Dependent.input d padded :=
  ⟨by decide +kernel, (same_derivation_iff functional_linear padded_accepted).mpr rfl⟩

def alternative : CNF := [[pos "P" [v 0]], [neg "P" [v 0]]]

def instantiateBoth (t : Term) : Certificate :=
  ⟨[⟨2, 0, 1, 0, 0, [(0, t), (1, t)], []⟩], 2⟩

/-- The same pivot positions and final empty result do not determine the
    images of variables that occur only in the eliminated literals. -/
theorem different_pivot_images :
    ¬ ∃ d, LinearRefutation alternative d ∧ Encodes alternative d (instantiateBoth (k "c")) ∧
      Encodes alternative d (instantiateBoth (k "d")) := by
  have hc : checkLinear alternative (instantiateBoth (k "c")) = true := by decide +kernel
  have hd : checkLinear alternative (instantiateBoth (k "d")) = true := by decide +kernel
  rw [same_derivation_iff hc hd]
  decide +kernel

theorem omitted_identity :
    let a := instantiateBoth (v 0)
    let b : Certificate := ⟨[⟨2, 0, 1, 0, 0, [(1, v 0)], []⟩], 2⟩
    checkLinear alternative a = true ∧ checkLinear alternative b = true ∧
    canonicalize alternative a = canonicalize alternative b := by decide +kernel

/-- Re-encoding cannot validate the original file. Here it silently fixes a
    bad left index, illustrating why acceptance is a theorem hypothesis. -/
theorem unchecked_repair :
    let bad : Certificate := ⟨[⟨2, 0, 1, 1, 0, [(1, v 0)], []⟩], 2⟩
    checkLinear alternative bad = false ∧
    checkLinear alternative (canonicalize alternative bad) = true := by decide +kernel

/-- Two indistinguishable input clauses at different positions retain
    their different initial addresses, even for an empty derivation. -/
theorem distinct_empty_addresses :
    checkLinear [[], []] ⟨[], 0⟩ = true ∧ checkLinear [[], []] ⟨[], 1⟩ = true ∧
    canonicalize [[], []] ⟨[], 0⟩ ≠ canonicalize [[], []] ⟨[], 1⟩ := by decide +kernel

/-- The images may omit an initial segment and may change at every step. -/
def shifted (n : Nat) : ApartNames :=
  ⟨fun i => n + rightVar i, fun i => n + leftVar i,
    fun x y h => rightVar_inj x y (Nat.add_left_cancel h),
    fun x y h => leftVar_inj x y (Nat.add_left_cancel h),
    fun x y h => apart y x (Nat.add_left_cancel h.symm)⟩

open Examples.Dependent in
theorem prescribed_bindings :
    let d := functional.renamed input shifted
    d.uses.map (fun w => (w.σ 3, w.σ 4, w.σ 5)) =
      [(f c, c, v 5), (v 3, v 4, v 5)] ∧
    LinearDerivation.encode input d = trace := by
  exact ⟨rfl, rfl⟩

theorem prescribed_scrooge :
    let d := Scrooge.linear.extract.renamed Scrooge.input shifted
    LinearRefutation Scrooge.input d ∧ Encodes Scrooge.input d Scrooge.linear ∧
      Prescribed shifted Scrooge.input.length d.uses := by
  obtain ⟨enc, names⟩ := (extract_represents Scrooge.linear_accepted).renamed shifted
  exact ⟨enc.accepted_iff.mp Scrooge.linear_accepted, enc, names⟩

/-- An image that is a variable keeps its original number, even with no
    corresponding key of that number in the new parent namespaces. -/
theorem prescribed_image :
    let d := (instantiateBoth (v 0)).extract.renamed alternative shifted
    d.uses.map (fun w => (w.σ 2, w.σ 3)) = [(v 0, v 0)] ∧
    LinearDerivation.encode alternative d = instantiateBoth (v 0) := by
  exact ⟨rfl, rfl⟩

end Tests.Correspondence
