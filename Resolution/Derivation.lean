import Resolution.Syntax

/-!
A mathematical linear input derivation. No database of past resolvents, trace
IDs, finite bindings or executable resolution tests occur in its rules.
Occurrences, including repeated ones, are represented by list decompositions.
-/
namespace Resolution

/-- Structural lookup of a position in the input, without database operations. -/
def inputAt : CNF → Nat → Option Clause
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, i + 1 => inputAt as i

theorem inputAt_bound {input : CNF} {i : Nat} {b : Clause}
    (h : inputAt input i = some b) : i < input.length := by
  induction input generalizing i with
  | nil => simp [inputAt] at h
  | cons a as ih =>
    cases i with
    | zero => exact Nat.succ_pos _
    | succ i => exact Nat.succ_lt_succ (ih h)

theorem inputAt_exists {input : CNF} {i : Nat} (h : i < input.length) :
    ∃ b, inputAt input i = some b := by
  induction input generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a as ih =>
    cases i with
    | zero => exact ⟨_, rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

/-- Two embeddings of independent parent namespaces into the variable supply. -/
structure ApartNames where
  left : Nat → Nat
  right : Nat → Nat
  injL : ∀ x y, left x = left y → x = y
  injR : ∀ x y, right x = right y → x = y
  disjoint : ∀ x y, left x ≠ right y

/-- Mathematical witnesses. The simultaneous substitution may have infinite
    support. The side index distinguishes equal input clauses at different positions. -/
structure Inference where
  side : Nat
  pivot : Nat
  names : ApartNames
  σ : Subst
  result : Clause

def Inference.leftImage (w : Inference) (x : Nat) : Term := w.σ (w.names.left x)
def Inference.rightImage (w : Inference) (x : Nat) : Term := w.σ (w.names.right x)

/-- A single rule stated on instances. The center must end in the opposite
    of the selected side literal. The output preserves order and multiplicity. -/
def Inference.Rule (w : Inference) (a b : Clause) : Prop :=
  ∃ (xs ys zs : Clause) (q : Literal),
    a.map (Literal.subst w.leftImage) = xs ++ [q.flip] ∧
    b.map (Literal.subst w.rightImage) = ys ++ q :: zs ∧
    w.pivot = ys.length ∧ w.result = xs ++ (ys ++ zs)

/-- A path from a specified center to the empty clause. -/
inductive LinearDerivation (input : CNF) : Clause → List Inference → Prop
  | done : LinearDerivation input [] []
  | next {a b : Clause} {w : Inference} {ws : List Inference}
      (side : inputAt input w.side = some b) (rule : w.Rule a b)
      (rest : LinearDerivation input w.result ws) :
      LinearDerivation input a (w :: ws)

/-- Data can be encoded by computation without eliminating a proof into Type. -/
structure DerivationData where
  start : Nat
  uses : List Inference

def LinearRefutation (input : CNF) (d : DerivationData) : Prop :=
  ∃ a, inputAt input d.start = some a ∧ LinearDerivation input a d.uses

theorem Inference.Rule.nonempty {w : Inference} {a b : Clause}
    (h : w.Rule a b) : 0 < a.length := by
  obtain ⟨xs, _, _, q, l, _⟩ := h
  have len := congrArg List.length l
  simp only [List.length_map, List.length_append, List.length_singleton] at len
  rw [len]
  exact Nat.succ_pos _

end Resolution
