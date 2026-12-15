import Examples.Scrooge

namespace Tests
open Resolution Examples

/-- Two well-formed mutations of the same ordinary certificate. -/
def badBinding : Certificate :=
  { Scrooge.ordinary with steps := Scrooge.ordinary.steps.map fun s =>
    if s.id = 8 then {s with bindings := [(0, Scrooge.R)]} else s }

def badResult : Certificate :=
  { Scrooge.ordinary with steps := Scrooge.ordinary.steps.map fun s =>
    if s.id = 9 then
      {s with result := [neg "REINDEER" [v 5], pos "LOVES" [v 3, v 5]]}
    else s }

theorem binding_rejected :
    verify Scrooge.input badBinding = .error ⟨8, .notComplementary⟩ := by rfl

theorem result_rejected :
    verify Scrooge.input badResult = .error ⟨9, .wrongResult⟩ := by rfl

theorem order_rejected :
    verifyLinear Scrooge.input Scrooge.ordinary = .error ⟨8, .notLast⟩ := by rfl

def ancestorInput : CNF := [
  [pos "P" []], [neg "P" [], pos "Q" []],
  [neg "Q" [], pos "R" []], [neg "R" [], neg "Q" []]
]

def ancestorTrace : Certificate := ⟨[
  ⟨4, 0, 1, 0, 0, [], [pos "Q" []]⟩,
  ⟨5, 4, 2, 0, 0, [], [pos "R" []]⟩,
  ⟨6, 5, 3, 0, 0, [], [neg "Q" []]⟩,
  ⟨7, 6, 4, 0, 0, [], []⟩
], 7⟩

theorem ancestor_ordinary : check ancestorInput ancestorTrace = true := by decide +kernel

theorem ancestor_rejected :
    verifyLinear ancestorInput ancestorTrace = .error ⟨7, .nonInputSide⟩ := by rfl

/-- Separation of accepted traces. No claim about existence of alternative proofs. -/
theorem strict_filter :
    (∀ db t, checkLinear db t = true → check db t = true) ∧
    (∃ db t, check db t = true ∧ checkLinear db t = false) :=
  ⟨fun db t h => ((checkLinear_iff db t).mp h).1,
   Scrooge.input, Scrooge.ordinary, Scrooge.ordinary_accepted, Scrooge.ordinary_not_linear⟩

end Tests
