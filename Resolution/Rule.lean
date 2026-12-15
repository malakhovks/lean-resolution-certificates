import Resolution.Transport
import Resolution.Checker

namespace Resolution

/-- Recover exactly the occurrence removed by the executable operation. -/
theorem pick_decompose {i : Nat} {c : Clause} {p : Literal} {rest : Clause}
    (h : pick i c = some (p, rest)) :
    ∃ xs ys : Clause, c = xs ++ p :: ys ∧ i = xs.length ∧ rest = xs ++ ys := by
  induction c generalizing i rest with
  | nil => simp [pick] at h
  | cons l ls ih =>
    cases i with
    | zero =>
      simp only [pick, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], _, rfl, rfl, rfl⟩
    | succ i =>
      cases hp : pick i ls with
      | none => simp [pick, hp] at h
      | some z =>
        obtain ⟨q, rs⟩ := z
        simp only [pick, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨xs, ys, rfl, rfl, rfl⟩ := ih hp
        exact ⟨l :: xs, ys, rfl, rfl, rfl⟩

theorem pick_at (xs ys : Clause) (p : Literal) :
    pick xs.length (xs ++ p :: ys) = some (p, xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pick, ih]

theorem pick_last_iff {i : Nat} {a : Clause} {p : Literal} {xs : Clause}
    (last : i + 1 = a.length) : pick i a = some (p, xs) ↔ a = xs ++ [p] := by
  constructor
  · intro h
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := pick_decompose h
    simp only [List.length_append, List.length_cons] at last
    have hz : post.length = 0 := (Nat.succ.inj (Nat.add_left_cancel last)).symm
    rw [List.eq_nil_of_length_eq_zero hz, List.append_nil]
  · intro h
    subst a
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at last
    subst i
    simpa using pick_at xs [] p

private theorem pick_size {i : Nat} {a : Clause} {p : Literal} {xs : Clause}
    (h : pick i a = some (p, xs)) : a.length = xs.length + 1 := by
  obtain ⟨pre, post, rfl, _, rfl⟩ := pick_decompose h
  simp only [List.length_append, List.length_cons, Nat.add_succ]

/-- Every successful binary resolution removes exactly two occurrences,
    regardless of the positions, names, repeated literals or substitution. -/
theorem resolve_length {a b d : Clause} {s : Step}
    (h : resolve a b s = .ok d) : a.length + b.length = d.length + 2 := by
  unfold resolve at h
  split at h
  · rename_i p xs q ys left right
    split at h
    · injection h with hd
      subst d
      have l := pick_size left
      have r := pick_size right
      simp only [instanceOf, rename, List.length_map] at l r
      rw [l, r, List.length_append]
      simp only [Nat.add_succ, Nat.succ_add]
    · contradiction
  all_goals contradiction

/-- The order constraint and the binary step together express exactly the
    independent list rule when the finite substitution represents the witness. -/
theorem resolve_iff_rule {a b : Clause} {s : Step} {w : Inference}
    (rep : w.Represents a b s.bindings) (idx : s.rightIdx = w.pivot)
    (last : s.leftIdx + 1 = a.length) :
    resolve a b s = .ok w.result ↔ w.Rule a b := by
  unfold resolve
  rw [rep.instances.1, rep.instances.2, idx]
  constructor
  · intro ok
    split at ok
    · rename_i p xs q rs hp hq
      split at ok
      · rename_i opp
        injection ok with eq
        obtain ⟨ys, zs, side, ip, rfl⟩ := pick_decompose hq
        have len : s.leftIdx + 1 = (a.map (Literal.subst w.leftImage)).length := by
          rw [List.length_map, last]
        rw [opp] at hp
        exact ⟨xs, ys, zs, q, (pick_last_iff len).mp hp, side, ip, eq.symm⟩
      · contradiction
    all_goals contradiction
  · intro h
    obtain ⟨xs, ys, zs, q, left, side, ip, result⟩ := h
    -- The left index is supplied by the encoding, independent of the right pivot.
    have len := congrArg List.length left
    simp only [List.length_map, List.length_append, List.length_singleton] at len
    have li : s.leftIdx = xs.length := Nat.add_right_cancel (last.trans len)
    rw [li, ip, left, side, pick_at, pick_at, result]
    simp

end Resolution
