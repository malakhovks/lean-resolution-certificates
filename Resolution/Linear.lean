import Resolution.Soundness

namespace Resolution

universe u

/-- A center is initially an input and subsequently the immediately preceding result. -/
def center (input : CNF) (prev : Option Step) (i : Nat) : Option Clause :=
  match prev with
  | none => entry input i
  | some p => if p.id = i then some p.result else none

/-- The order condition on a trace, independent of resolution and of substitutions. -/
def Linear (input : CNF) (prev : Option Step) : List Step → Prop
  | [] => True
  | s :: ss =>
    (∃ c, center input prev s.left = some c ∧ s.leftIdx + 1 = c.length) ∧
    s.right < input.length ∧ Linear input (some s) ss

def guardLinear (input : CNF) (prev : Option Step) : List Step → Verdict
  | [] => .ok ()
  | s :: ss =>
    match center input prev s.left with
    | none => .error ⟨s.id, .wrongCenter⟩
    | some c =>
      if s.leftIdx + 1 ≠ c.length then .error ⟨s.id, .notLast⟩
      else if s.right ≥ input.length then .error ⟨s.id, .nonInputSide⟩
      else guardLinear input (some s) ss

def verifyLinear (input : CNF) (cert : Certificate) : Verdict :=
  match verify input cert with
  | .error e => .error e
  | .ok () => guardLinear input none cert.steps

def checkLinear (input : CNF) (cert : Certificate) : Bool :=
  (verifyLinear input cert).isOk

theorem guardLinear_iff (input : CNF) (prev : Option Step) (ss : List Step) :
    (guardLinear input prev ss).isOk = true ↔ Linear input prev ss := by
  induction ss generalizing prev with
  | nil => simp [guardLinear, Except.isOk, Except.toBool, Linear]
  | cons s ss ih =>
    cases hc : center input prev s.left with
    | none => simp [guardLinear, hc, Linear, Except.isOk, Except.toBool]
    | some c =>
      by_cases hl : s.leftIdx + 1 = c.length
      · by_cases hr : s.right < input.length
        · simp [guardLinear, Linear, hc, hl, hr, Nat.not_le.mpr hr, ih]
        · simp [guardLinear, Linear, hc, hl, hr, Nat.le_of_not_lt hr, Except.isOk, Except.toBool]
      · simp [guardLinear, Linear, hc, hl, Except.isOk, Except.toBool]

theorem checkLinear_iff (input : CNF) (cert : Certificate) :
    checkLinear input cert = true ↔ check input cert = true ∧ Linear input none cert.steps := by
  unfold checkLinear verifyLinear check
  cases verify input cert with
  | error e => simp [Except.isOk, Except.toBool]
  | ok _ => exact (guardLinear_iff input none cert.steps).trans ⟨fun h => ⟨rfl, h⟩, And.right⟩

theorem checkLinear_sound {input : CNF} {cert : Certificate}
    (h : checkLinear input cert = true) : Unsat.{u} input :=
  check_sound ((checkLinear_iff input cert).mp h).1

end Resolution
