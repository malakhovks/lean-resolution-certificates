import Resolution.Linear
import Resolution.Derivation

/-! A suffix invariant for the existing checker. Only this bridge uses its
    executable replay and its previous filter theorem. -/
namespace Resolution.Bridge

local instance : LawfulBEq Nat := instLawfulBEq

theorem entry_eq (db : CNF) (i : Nat) : entry db i = inputAt db i := by
  induction db generalizing i with
  | nil => simp [entry, inputAt]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem inputAt_append {db : CNF} {i : Nat} {c : Clause} (ys : CNF)
    (h : inputAt db i = some c) : inputAt (db ++ ys) i = some c := by
  induction db generalizing i with
  | nil => simp [inputAt] at h
  | cons a as ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih h

def Extends (input db : CNF) : Prop :=
  ∀ i c, inputAt input i = some c → entry db i = some c

theorem extends_self (input : CNF) : Extends input input :=
  fun i _ h => (entry_eq _ i).trans h

theorem Extends.push {input db : CNF} (h : Extends input db) (d : Clause) :
    Extends input (db ++ [d]) := by
  intro i c he
  have hc := h i c he
  rw [entry_eq] at hc ⊢
  exact inputAt_append _ hc

theorem entry_push (db : CNF) (d : Clause) :
    entry (db ++ [d]) db.length = some d := by
  simp [entry]

/-- The current center has a known address, including on the first step. -/
def orderAt (input : CNF) (i : Nat) (a : Clause) : List Step → Prop
  | [] => True
  | s :: ss => s.left = i ∧ s.leftIdx + 1 = a.length ∧
      s.right < input.length ∧ Linear input (some s) ss

theorem orderAt_prev (input : CNF) (s : Step) (ss : List Step) :
    orderAt input s.id s.result ss ↔ Linear input (some s) ss := by
  cases ss with
  | nil => exact Iff.rfl
  | cons t ts =>
    by_cases h : s.id = t.left
    · simp [Linear, center, orderAt, h]
    · have ne := Ne.symm h
      simp [Linear, center, orderAt, h, ne]

def endAt (i : Nat) (ss : List Step) : Nat := (ss.getLast?.map Step.id).getD i

theorem endAt_cons (i : Nat) (s : Step) (ss : List Step) :
    endAt i (s :: ss) = endAt s.id ss := by
  cases ss <;> simp [endAt, List.getLast?_cons]

structure Run (input db : CNF) (i : Nat) (a : Clause) (ss : List Step) (f : Nat) : Prop where
  ok : replay db f ss = .ok ()
  order : orderAt input i a ss
  last : endAt i ss = f

theorem check_iff_replay (input : CNF) (ss : List Step) (f : Nat) :
    check input ⟨ss, f⟩ = true ↔
      ss.getLast?.all (fun s => s.id == f) = true ∧ replay input f ss = .ok () := by
  unfold check verify
  dsimp only
  split
  · rename_i h
    cases he : replay input f ss with
    | ok x => cases x; simp [h, Except.isOk, Except.toBool]
    | error e => simp [h, Except.isOk, Except.toBool]
  · rename_i h
    simp [h, Except.isOk, Except.toBool]

theorem check_iff_run (input : CNF) (ss : List Step) (f : Nat) :
    checkLinear input ⟨ss, f⟩ = true ↔
      ∃ i a, inputAt input i = some a ∧ Run input input i a ss f := by
  rw [checkLinear_iff, check_iff_replay]
  cases ss with
  | nil =>
    constructor
    · rintro ⟨⟨_, ok⟩, _⟩
      refine ⟨f, [], ?_, ok, trivial, rfl⟩
      simp [replay, entry_eq] at ok
      exact ok
    · rintro ⟨i, a, _, run⟩
      exact ⟨⟨rfl, run.ok⟩, trivial⟩
  | cons s ss =>
    simp only [List.getLast?_cons, Option.all_some, beq_iff_eq,
      Linear, center, entry_eq]
    constructor
    · rintro ⟨⟨last, ok⟩, ⟨a, ha, hl⟩, hr, tail⟩
      exact ⟨s.left, a, ha, ok, ⟨rfl, hl, hr, tail⟩, by simpa [endAt, List.getLast?_cons] using last⟩
    · rintro ⟨i, a, ha, ok, ord, last⟩
      obtain ⟨eq, hl, hr, tail⟩ := ord
      subst i
      exact ⟨⟨by simpa [endAt, List.getLast?_cons] using last, ok⟩, ⟨a, ha, hl⟩, hr, tail⟩

theorem run_nil {input db : CNF} {i f : Nat} {a : Clause} (ha : entry db i = some a) :
    Run input db i a [] f ↔ i = f ∧ a = [] := by
  constructor
  · rintro ⟨ok, _, last⟩
    change i = f at last
    subst f
    simp [replay, ha] at ok
    exact ⟨rfl, ok⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp [replay, ha], trivial, rfl⟩

theorem run_cons {input db : CNF} {i f : Nat} {a : Clause}
    {s : Step} {ss : List Step} (he : Extends input db) (ha : entry db i = some a) :
    Run input db i a (s :: ss) f ↔
      s.id = db.length ∧ s.left = i ∧ s.leftIdx + 1 = a.length ∧
      (s.bindings.map Prod.fst).Nodup ∧
      (∃ b, inputAt input s.right = some b ∧ resolve a b s = .ok s.result) ∧
      Run input (db ++ [s.result]) s.id s.result ss f := by
  constructor
  · rintro ⟨ok, ord, last⟩
    obtain ⟨eq, hl, hr, tail⟩ := ord
    obtain ⟨b, right⟩ := inputAt_exists hr
    rw [endAt_cons] at last
    simp only [replay, eq, ha, he _ _ right] at ok
    split at ok
    · contradiction
    rename_i hid
    split at ok
    · contradiction
    rename_i hnd
    refine ⟨Decidable.not_not.mp hid, eq, hl, Decidable.not_not.mp hnd, ?_⟩
    split at ok
    · contradiction
    · rename_i c hc
      split at ok
      · rename_i es
        subst c
        exact ⟨⟨_, right, hc⟩, ok, (orderAt_prev _ _ _).mpr tail, last⟩
      · contradiction
  · rintro ⟨hid, eq, hl, hnd, ⟨b, hb, hr⟩, ok, ord, last⟩
    have lt := inputAt_bound hb
    refine ⟨?_, ⟨eq, hl, lt, (orderAt_prev _ _ _).mp ord⟩, (endAt_cons _ _ _).trans last⟩
    simpa [replay, hid, eq, ha, he _ _ hb, hr, hnd] using ok

end Resolution.Bridge
