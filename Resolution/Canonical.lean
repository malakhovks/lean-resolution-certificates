import Resolution.Correspondence

/-! A consequence of explicit witness transport. A typed certificate need
    not use the encoder's order of bindings. On accepted traces we can
    characterize sharing an independent derivation by equality of encodings.
    The construction is never called by the checker. -/
namespace Resolution

private theorem tabulate_congr {σ τ : Subst} (xs : List Nat)
    (h : ∀ i ∈ xs, σ i = τ i) : tabulate σ xs = tabulate τ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [tabulate, tabulate, eq, h x (List.mem_cons_self ..)]

theorem Inference.Represents.canonical {w : Inference} {a b : Clause} {s : Step}
    (h : w.Represents a b s.bindings) :
    s.asInference.bindings a b = w.bindings a b := by
  apply tabulate_congr
  intro i hi
  rcases List.mem_append.mp hi with hl | hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    simp only [paired, unpair_left, Bool.false_eq_true, ↓reduceIte]
    exact h.left x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    simp only [paired, unpair_right, ↓reduceIte]
    exact h.right x hx

theorem Inference.Represents.transfer {w v : Inference} {a b : Clause} {bs cs : Bindings}
    (h : w.Represents a b bs) (k : w.Represents a b cs) (g : v.Represents a b bs) :
    v.Represents a b cs :=
  ⟨k.unique, fun x hx => (k.left x hx).trans ((h.left x hx).symm.trans (g.left x hx)),
    fun x hx => (k.right x hx).trans ((h.right x hx).symm.trans (g.right x hx))⟩

theorem Alignment.canonical {input : CNF} {n i a ws ss f}
    (h : Alignment input n i a ws ss f) :
    LinearDerivation.encodeFrom input n i a (ss.map Step.asInference) =
      LinearDerivation.encodeFrom input n i a ws := by
  induction h with
  | nil => rfl
  | @cons n i a b w ws s ss f side _ _ right _ pivot subst result _ ih =>
    simp only [List.map_cons, LinearDerivation.encodeFrom]
    have rs : s.asInference.side = w.side := right
    have rp : s.asInference.pivot = w.pivot := pivot
    have re : s.asInference.result = w.result := result
    rw [rs, side, Option.getD_some, rp, re, subst.canonical (s := s), ih]

/-- Re-encode the extracted witnesses. On unchecked data this may discard
    malformed fields. Always check the original certificate first. -/
def canonicalize (input : CNF) (c : Certificate) : Certificate :=
  LinearDerivation.encode input c.extract

theorem Encodes.canonical {input : CNF} {d : DerivationData} {c : Certificate}
    (h : Encodes input d c) : canonicalize input c = LinearDerivation.encode input d := by
  obtain ⟨a, ha, align⟩ := h
  have root : c.extract.start = d.start := align.start_eq
  unfold canonicalize LinearDerivation.encode
  rw [root, ha, Option.getD_some]
  exact align.canonical

theorem Alignment.transfer {input : CNF} {n i a ws ss f ts g vs}
    (h : Alignment input n i a ws ss f) (k : Alignment input n i a ws ts g)
    (v : Alignment input n i a vs ss f) : Alignment input n i a vs ts g := by
  induction h generalizing ts g vs with
  | nil =>
    cases k
    cases v
    exact .nil
  | @cons n i a b w ws s ss f side _ _ right _ pivot subst result _ ih =>
    cases k with
    | @cons _ _ _ b' _ _ t _ _ side' id' left' right' last' pivot' subst' result' rest' =>
      obtain rfl := Option.some.inj (side'.symm.trans side)
      cases v with
      | @cons _ _ _ bv u us _ _ _ sideU _ _ rightU _ pivotU substU resultU restU =>
        have su : w.side = u.side := right.symm.trans rightU
        have ru : w.result = u.result := result.symm.trans resultU
        rw [← su] at sideU
        obtain rfl := Option.some.inj (sideU.symm.trans side')
        refine .cons (b := bv) (su ▸ sideU) id' left' (right'.trans su) last'
          (pivot'.trans (pivot.symm.trans pivotU)) (subst.transfer subst' substU)
          (result'.trans ru) ?_
        rw [← ru] at restU ⊢
        exact ih rest' restU

theorem Encodes.transfer {input : CNF} {d e : DerivationData} {c c' : Certificate}
    (h : Encodes input d c) (k : Encodes input d c') (v : Encodes input e c) :
    Encodes input e c' := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  obtain ⟨x, hx, v⟩ := v
  obtain rfl := Option.some.inj (hb.symm.trans ha)
  have he := v.start_eq.symm.trans h.start_eq
  rw [he] at hx v
  obtain rfl := Option.some.inj (hx.symm.trans hb)
  refine ⟨x, ?_, ?_⟩
  · rw [he]; exact hx
  · rw [he]; exact h.transfer k v

theorem canonicalize_accepted {input : CNF} {c : Certificate}
    (h : checkLinear input c = true) : checkLinear input (canonicalize input c) = true :=
  LinearDerivation.encode_accepted (LinearDerivation.ofAccepted h)

theorem canonicalize_idempotent {input : CNF} {c : Certificate}
    (h : checkLinear input c = true) :
    canonicalize input (canonicalize input c) = canonicalize input c :=
  (LinearDerivation.encode_represents (LinearDerivation.ofAccepted h)).canonical

/-- Equality of canonical encodings characterizes a common witness for
    accepted traces. This does not identify all logically equivalent proofs. -/
theorem same_derivation_iff {input : CNF} {c c' : Certificate}
    (h : checkLinear input c = true) (h' : checkLinear input c' = true) :
    (∃ d, LinearRefutation input d ∧ Encodes input d c ∧ Encodes input d c') ↔
      canonicalize input c = canonicalize input c' := by
  constructor
  · rintro ⟨_, _, hc, hc'⟩
    exact hc.canonical.trans hc'.canonical.symm
  · intro eq
    have hd := LinearDerivation.ofAccepted h
    have x : Encodes input c.extract (canonicalize input c') :=
      eq ▸ (show Encodes input c.extract (canonicalize input c) from
        LinearDerivation.encode_represents hd)
    exact ⟨_, hd, extract_represents h,
      (LinearDerivation.encode_represents (LinearDerivation.ofAccepted h')).transfer
        (extract_represents h') x⟩

end Resolution
