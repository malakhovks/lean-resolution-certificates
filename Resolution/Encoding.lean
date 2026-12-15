import Resolution.Transport

namespace Resolution

/-- This particular pair is used only to extract a witness from existing steps. -/
def canonicalNames : ApartNames :=
  ⟨leftVar, rightVar, leftVar_inj, rightVar_inj, apart⟩

def Step.asInference (s : Step) : Inference :=
  ⟨s.right, s.rightIdx, canonicalNames, binding s.bindings, s.result⟩

def Certificate.extract (c : Certificate) : DerivationData :=
  ⟨(c.steps.head?.map Step.left).getD c.finalId, c.steps.map Step.asInference⟩

/-- Structural alignment only. This does not require either a successful
    checker run or the independent mathematical rule. -/
inductive Alignment (input : CNF) :
    Nat → Nat → Clause → List Inference → List Step → Nat → Prop
  | nil {n i a} : Alignment input n i a [] [] i
  | cons {n i : Nat} {a b : Clause} {w : Inference} {ws : List Inference}
      {s : Step} {ss : List Step} {f : Nat}
      (side : inputAt input w.side = some b)
      (id : s.id = n) (left : s.left = i) (right : s.right = w.side)
      (last : s.leftIdx + 1 = a.length) (pivot : s.rightIdx = w.pivot)
      (subst : w.Represents a b s.bindings) (result : s.result = w.result)
      (rest : Alignment input (n + 1) n w.result ws ss f) :
      Alignment input n i a (w :: ws) (s :: ss) f

def Encodes (input : CNF) (d : DerivationData) (c : Certificate) : Prop :=
  ∃ a, inputAt input d.start = some a ∧
    Alignment input input.length d.start a d.uses c.steps c.finalId

theorem Alignment.length_eq {input : CNF} {n i a ws ss f}
    (h : Alignment input n i a ws ss f) : ss.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem Alignment.start_eq {input : CNF} {n i a ws ss f}
    (h : Alignment input n i a ws ss f) : (ss.head?.map Step.left).getD f = i := by
  cases h with
  | nil => rfl
  | cons _ _ left _ _ _ _ _ _ => exact left

namespace LinearDerivation

/-- Computational encoder. Theorems about its output require LinearRefutation.
    The default values on ill-formed data carry no proof of acceptance. -/
def encodeFrom (input : CNF) (n i : Nat) (a : Clause) : List Inference → Certificate
  | [] => ⟨[], i⟩
  | w :: ws =>
    let b := (inputAt input w.side).getD []
    let s : Step := ⟨n, i, w.side, a.length - 1, w.pivot, w.bindings a b, w.result⟩
    let tail := encodeFrom input (n + 1) n w.result ws
    ⟨s :: tail.steps, tail.finalId⟩

def encode (input : CNF) (d : DerivationData) : Certificate :=
  encodeFrom input input.length d.start ((inputAt input d.start).getD []) d.uses

theorem align_encodeFrom {input : CNF} {a : Clause} {ws : List Inference}
    (h : LinearDerivation input a ws) (n i : Nat) :
    Alignment input n i a ws (encodeFrom input n i a ws).steps
      (encodeFrom input n i a ws).finalId := by
  induction h generalizing n i with
  | done => exact .nil
  | @next a b w ws side rule _ ih =>
    simp only [encodeFrom, side, Option.getD_some]
    exact .cons side rfl rfl rfl (Nat.sub_add_cancel rule.nonempty)
      rfl (w.bindings_represent a b) rfl (ih _ _)

theorem encode_represents {input : CNF} {d : DerivationData} (h : LinearRefutation input d) :
    Encodes input d (encode input d) := by
  obtain ⟨a, ha, deriv⟩ := h
  refine ⟨a, ha, ?_⟩
  simp only [encode, ha, Option.getD_some]
  exact align_encodeFrom deriv _ _

end LinearDerivation
end Resolution
