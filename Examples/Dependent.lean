import Examples.Common

namespace Examples.Dependent
open Resolution
universe u

def f (t : Term) := Term.app "f" [t]
def c := k "c"

-- Both parents use local variable 0. Their simultaneous instances differ.
def input : CNF := [
  [pos "R" [v 0, f (v 0)]],
  [neg "R" [c, v 0], pos "Q" [v 0]],
  [neg "Q" [f c]]
]

def trace : Certificate := ⟨[
  ⟨3, 0, 1, 0, 0, [(0, c), (1, f c)], [pos "Q" [f c]]⟩,
  ⟨4, 3, 2, 0, 0, [], []⟩
], 4⟩

theorem accepted : check input trace = true := by decide +kernel
theorem unsat : Unsat.{u} input := check_sound accepted

/-- A separate illustration of witness dependence in a two-element domain. -/
theorem witness_varies :
    (∀ x : Bool, ∃ y : Bool, x = y) ∧ ¬ (∃ y : Bool, ∀ x : Bool, x = y) := by
  refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
  rintro ⟨y, h⟩
  have contra := (h true).trans (h false).symm
  contradiction

end Examples.Dependent
