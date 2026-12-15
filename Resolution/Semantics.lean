import Resolution.Syntax

namespace Resolution

universe u

structure Model (D : Type u) where
  func : String → List D → D
  pred : String → List D → Prop

variable {D : Type u} (M : Model D) (v : Nat → D)

mutual
  def eval : Term → D
    | .var x => v x
    | .app f ts => M.func f (evalArgs ts)

  def evalArgs : List Term → List D
    | [] => []
    | t :: ts => eval t :: evalArgs ts
end

def Holds (l : Literal) : Prop :=
  if l.pos then M.pred l.name (l.args.map (eval M v))
  else ¬ M.pred l.name (l.args.map (eval M v))

def Satisfies (c : Clause) : Prop := ∃ l ∈ c, Holds M v l

def Valid (c : Clause) : Prop := ∀ w, Satisfies M w c

def Models (db : CNF) : Prop := ∀ c ∈ db, Valid M c

def Unsat (input : CNF) : Prop :=
  ∀ (A : Type u) (_ : Nonempty A) (N : Model A), ¬ Models N input

mutual
  theorem eval_subst (σ : Subst) (t : Term) :
      eval M v (t.subst σ) = eval M (fun x => eval M v (σ x)) t := by
    cases t with
    | var x => rfl
    | app f ts => exact congrArg (M.func f) (evalArgs_subst σ ts)

  theorem evalArgs_subst (σ : Subst) (ts : List Term) :
      evalArgs M v (substArgs σ ts) = evalArgs M (fun x => eval M v (σ x)) ts := by
    cases ts with
    | nil => rfl
    | cons t ts => rw [substArgs, evalArgs, evalArgs, eval_subst σ t, evalArgs_subst σ ts]
end

theorem holds_subst (σ : Subst) (l : Literal) :
    Holds M v (l.subst σ) ↔ Holds M (fun x => eval M v (σ x)) l := by
  simp only [Holds, Literal.subst, List.map_map, Function.comp_def, eval_subst]

theorem subst_sound (σ : Subst) {c : Clause} (h : Valid M c) :
    Valid M (c.map (Literal.subst σ)) := by
  intro w
  obtain ⟨l, hl, ht⟩ := h (fun x => eval M w (σ x))
  exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, (holds_subst M w σ l).mpr ht⟩

theorem rename_sound (r : Nat → Nat) {c : Clause} (h : Valid M c) :
    Valid M (rename r c) :=
  subst_sound M (fun x => .var (r x)) h

theorem instance_sound (r : Nat → Nat) (bs : Bindings) {c : Clause} (h : Valid M c) :
    Valid M (instanceOf r bs c) :=
  subst_sound M _ (rename_sound M r h)

theorem flip_conflict (l : Literal) : Holds M v l.flip → Holds M v l → False := by
  cases l with
  | mk pos name args =>
    cases pos <;> simp only [Holds, Literal.flip, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false] <;> exact fun a b => by first | exact a b | exact b a

theorem pick_sound {i : Nat} {c : Clause} {p : Literal} {rest : Clause}
    (h : pick i c = some (p, rest)) (hc : Satisfies M v c) :
    Holds M v p ∨ Satisfies M v rest := by
  induction c generalizing i rest with
  | nil => simp [pick] at h
  | cons l ls ih =>
    cases i with
    | zero =>
      simp [pick] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [Satisfies] using hc
    | succ i =>
      cases hp : pick i ls with
      | none => simp [pick, hp] at h
      | some pair =>
        obtain ⟨q, qs⟩ := pair
        simp [pick, hp] at h
        obtain ⟨rfl, rfl⟩ := h
        have h' : Holds M v l ∨ Satisfies M v ls := by simpa [Satisfies] using hc
        rcases h' with hl | hls
        · exact .inr ⟨l, by simp, hl⟩
        rcases ih hp hls with hq | ⟨k, hk, ht⟩
        · exact .inl hq
        · exact .inr ⟨k, List.mem_cons_of_mem l hk, ht⟩

end Resolution
