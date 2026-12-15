import Std

/-! The effective signature has one symbol per (kind, name, argument count).
    Lists retain order and multiplicity. Variables are local to each clause. -/
namespace Resolution

inductive Term where
  | var (index : Nat)
  | app (name : String) (args : List Term)
  deriving Repr

-- Lean cannot derive DecidableEq for a nested inductive. Keeping this
-- structural lets the kernel compute equality even in certificate proofs.
mutual
  def decTerm : (a b : Term) → Decidable (a = b)
    | .var x, .var y =>
      if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Term.var.inj e))
    | .app f xs, .app g ys =>
      let _ := decArgs xs ys
      if h : f = g ∧ xs = ys then isTrue (by rw [h.1, h.2])
      else isFalse (fun e => h (Term.app.inj e))
    | .var _, .app _ _ => isFalse (by intro h; contradiction)
    | .app _ _, .var _ => isFalse (by intro h; contradiction)

  def decArgs : (as bs : List Term) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse (by intro h; contradiction)
    | [], _ :: _ => isFalse (by intro h; contradiction)
    | x :: xs, y :: ys =>
      let _ := decTerm x y
      let _ := decArgs xs ys
      if h : x = y ∧ xs = ys then isTrue (by rw [h.1, h.2])
      else isFalse (fun e => h (List.cons.inj e))
end

instance : DecidableEq Term := decTerm

structure Literal where
  pos : Bool
  name : String
  args : List Term
  deriving DecidableEq, Repr

abbrev Clause := List Literal
abbrev CNF := List Clause
abbrev Subst := Nat → Term
abbrev Bindings := List (Nat × Term)

def binding (bs : Bindings) (x : Nat) : Term :=
  (bs.lookup x).getD (.var x)

mutual
  /-- Parallel (one-pass) substitution. Images are never recursively rewritten. -/
  def Term.subst (σ : Subst) : Term → Term
    | .var x => σ x
    | .app f ts => .app f (substArgs σ ts)

  def substArgs (σ : Subst) : List Term → List Term
    | [] => []
    | t :: ts => t.subst σ :: substArgs σ ts
end

def Literal.subst (σ : Subst) (l : Literal) : Literal :=
  { l with args := l.args.map (Term.subst σ) }

def Literal.flip (l : Literal) : Literal := { l with pos := !l.pos }

def leftVar (x : Nat) := 2 * x
def rightVar (x : Nat) := 2 * x + 1

theorem apart (x y : Nat) : leftVar x ≠ rightVar y := by
  intro h
  have parity := congrArg (fun n => n % 2) h
  change 2 * x % 2 = (2 * y + 1) % 2 at parity
  rw [Nat.mul_mod_right, Nat.mul_add_mod] at parity
  contradiction

theorem leftVar_inj (x y : Nat) : leftVar x = leftVar y → x = y :=
  Nat.mul_left_cancel (by decide : 0 < 2)

theorem rightVar_inj (x y : Nat) : rightVar x = rightVar y → x = y :=
  fun h => leftVar_inj x y (Nat.add_right_cancel h)

def rename (r : Nat → Nat) (c : Clause) : Clause :=
  c.map (Literal.subst (fun x => .var (r x)))

def instanceOf (r : Nat → Nat) (bs : Bindings) (c : Clause) : Clause :=
  (rename r c).map (Literal.subst (binding bs))

/-- Remove exactly the selected occurrence, retaining the order of the rest. -/
def pick : Nat → Clause → Option (Literal × Clause)
  | _, [] => none
  | 0, l :: ls => some (l, ls)
  | i + 1, l :: ls => (pick i ls).map fun (p, rest) => (p, l :: rest)

structure Step where
  id : Nat
  left : Nat
  right : Nat
  leftIdx : Nat
  rightIdx : Nat
  bindings : Bindings
  result : Clause
  deriving Repr, DecidableEq

structure Certificate where
  steps : List Step
  finalId : Nat
  deriving Repr, DecidableEq

end Resolution
