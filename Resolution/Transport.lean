import Resolution.Derivation

/-! Transport arbitrary apart names to a finite certificate substitution.
    Agreement concerns only variables occurring in the two parents. -/

namespace Resolution

-- Select the direct decidable-equality proof. The generic order-based
-- instance for Nat carries an unnecessary dependency on classical choice.
local instance : LawfulBEq Nat := instLawfulBEq

mutual
  def Term.variables : Term → List Nat
    | .var x => [x]
    | .app _ ts => argVars ts

  def argVars : List Term → List Nat
    | [] => []
    | t :: ts => t.variables ++ argVars ts
end

def clauseVars (a : Clause) := a.flatMap fun l => argVars l.args

mutual
  theorem subst_ren (r : Nat → Nat) (σ τ : Subst) (t : Term)
      (h : ∀ x ∈ t.variables, σ (r x) = τ x) :
      (t.subst (fun x => .var (r x))).subst σ = t.subst τ := by
    cases t with
    | var x => exact h x (by simp [Term.variables])
    | app f ts => exact congrArg (Term.app f) (args_ren r σ τ ts h)

  theorem args_ren (r : Nat → Nat) (σ τ : Subst) (ts : List Term)
      (h : ∀ x ∈ argVars ts, σ (r x) = τ x) :
      substArgs σ (substArgs (fun x => .var (r x)) ts) = substArgs τ ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [argVars, List.mem_append] at h
      rw [substArgs, substArgs, substArgs,
        subst_ren r σ τ t (fun x hx => h x (.inl hx)),
        args_ren r σ τ ts (fun x hx => h x (.inr hx))]
end

theorem instance_transport (r : Nat → Nat) (bs : Bindings) (τ : Subst) (a : Clause)
    (h : ∀ x ∈ clauseVars a, binding bs (r x) = τ x) :
    instanceOf r bs a = a.map (Literal.subst τ) := by
  unfold instanceOf rename
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp_apply, Literal.subst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  apply subst_ren
  intro x hx
  apply h
  apply List.mem_flatMap.mpr
  refine ⟨l, hl, ?_⟩
  suffices ∀ ts : List Term, t ∈ ts → x ∈ argVars ts from this l.args ht
  intro ts
  induction ts with
  | nil => simp
  | cons u us ih =>
    simp only [List.mem_cons, argVars, List.mem_append]
    rintro (rfl | hm)
    · exact .inl hx
    · exact .inr (ih hm)

/-- Keep one binding for each distinct key. The value for a key is
    independent of which occurrence is used to emit it. -/
def tabulate (σ : Subst) : List Nat → Bindings
  | [] => []
  | x :: xs =>
    if x ∈ xs then tabulate σ xs else (x, σ x) :: tabulate σ xs

theorem tabulate_keys (σ : Subst) (xs : List Nat) (y : Nat) :
    y ∈ (tabulate σ xs).map Prod.fst ↔ y ∈ xs := by
  induction xs with
  | nil => simp [tabulate]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [tabulate, h, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun p => p.elim (fun e => e.symm ▸ h) id⟩
    · simp [tabulate, h, ih]

theorem tabulate_nodup (σ : Subst) (xs : List Nat) :
    ((tabulate σ xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [tabulate]
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [tabulate, h, ih, tabulate_keys]

theorem tabulate_lookup (σ : Subst) (xs : List Nat) (y : Nat) (hy : y ∈ xs) :
    binding (tabulate σ xs) y = σ y := by
  unfold binding
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [tabulate]
    split
    · rename_i h
      apply ih
      rcases List.mem_cons.mp hy with rfl | mem
      · exact h
      · exact mem
    · by_cases eq : y = x
      · subst y
        have selfEq : (x == x) = true := decide_eq_true rfl
        rw [List.lookup_cons, selfEq]
        rfl
      · have ne : (y == x) = false := decide_eq_false eq
        rw [List.lookup_cons, ne]
        exact ih ((List.mem_cons.mp hy).resolve_left eq)

namespace Inference

/-- Inverse on the two disjoint images. Division is only applied to
    supported keys, with no traversal of smaller variable numbers. -/
def unpair (i : Nat) : Bool × Nat := (decide (i % 2 = 1), i / 2)

theorem unpair_left (i : Nat) : unpair (leftVar i) = (false, i) := by
  unfold unpair leftVar
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

theorem unpair_right (i : Nat) : unpair (rightVar i) = (true, i) := by
  have hm : rightVar i % 2 = 1 := Nat.mul_add_mod 2 i 1
  have div := Nat.div_add_mod (rightVar i) 2
  rw [hm] at div
  have hd : rightVar i / 2 = i :=
    Nat.mul_left_cancel (by decide : 0 < 2) (Nat.succ.inj div)
  unfold unpair
  rw [hm, hd]
  rfl

/-- Images of renamed variables are inserted once, even if they contain
    other variables of the same step. No substitution is made inside an image. -/
def paired (w : Inference) (i : Nat) : Term :=
  if (unpair i).1 then w.rightImage (unpair i).2 else w.leftImage (unpair i).2

def support (a b : Clause) : List Nat :=
  (clauseVars a).map leftVar ++ (clauseVars b).map rightVar

def bindings (w : Inference) (a b : Clause) : Bindings :=
  tabulate w.paired (support a b)

/-- A relation, since an external file may reorder bindings, omit identity
    images or contain additional distinct keys outside the parents. -/
structure Represents (w : Inference) (a b : Clause) (bs : Bindings) : Prop where
  unique : (bs.map Prod.fst).Nodup
  left : ∀ x ∈ clauseVars a, binding bs (leftVar x) = w.leftImage x
  right : ∀ x ∈ clauseVars b, binding bs (rightVar x) = w.rightImage x

theorem bindings_represent (w : Inference) (a b : Clause) :
    w.Represents a b (w.bindings a b) := by
  constructor
  · exact tabulate_nodup _ _
  · intro x hx
    have mem : leftVar x ∈ support a b :=
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [bindings, tabulate_lookup _ _ _ mem]
    simp [paired, unpair_left]
  · intro x hx
    have mem : rightVar x ∈ support a b :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [bindings, tabulate_lookup _ _ _ mem]
    simp [paired, unpair_right]

theorem Represents.instances {w : Inference} {a b : Clause} {bs : Bindings}
    (h : w.Represents a b bs) :
    instanceOf leftVar bs a = a.map (Literal.subst w.leftImage) ∧
    instanceOf rightVar bs b = b.map (Literal.subst w.rightImage) :=
  ⟨instance_transport _ _ _ _ h.left, instance_transport _ _ _ _ h.right⟩

end Inference
end Resolution
