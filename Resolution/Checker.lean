import Resolution.Syntax

namespace Resolution

inductive Reason where
  | badId | badParent | repeatedBinding | badIndex | notComplementary
  | wrongResult | badFinalId | notEmpty | wrongCenter | nonInputSide | notLast
  deriving Repr, DecidableEq

structure Reject where
  id : Nat
  reason : Reason
  deriving Repr, DecidableEq

abbrev Verdict := Except Reject Unit

/-- Zero-based lookup. This expression also reduces directly in the kernel. -/
def entry (db : CNF) (i : Nat) : Option Clause := (db.drop i).head?

theorem entry_mem {db : CNF} {i : Nat} {c : Clause} (h : entry db i = some c) :
    c ∈ db := List.mem_of_mem_drop (List.mem_of_head? h)

/-- Substitution is applied after fresh even/odd renaming of both clauses. -/
def resolve (a b : Clause) (s : Step) : Except Reason Clause :=
  match pick s.leftIdx (instanceOf leftVar s.bindings a),
        pick s.rightIdx (instanceOf rightVar s.bindings b) with
  | some (l, xs), some (r, ys) =>
    if l = r.flip then .ok (xs ++ ys) else .error .notComplementary
  | none, _ | some _, none => .error .badIndex

def replay (db : CNF) (finalId : Nat) : List Step → Verdict
  | [] =>
    if entry db finalId = some [] then .ok () else .error ⟨finalId, .notEmpty⟩
  | s :: ss =>
    if s.id ≠ db.length then .error ⟨s.id, .badId⟩
    else if ¬ (s.bindings.map Prod.fst).Nodup then .error ⟨s.id, .repeatedBinding⟩
    else
      match entry db s.left, entry db s.right with
      | some a, some b =>
        match resolve a b s with
        | .error e => .error ⟨s.id, e⟩
        | .ok c =>
          if s.result = c then replay (db ++ [c]) finalId ss
          else .error ⟨s.id, .wrongResult⟩
      | none, _ | some _, none => .error ⟨s.id, .badParent⟩

/-- For a zero-step certificate the named input itself must be empty. -/
def verify (input : CNF) (cert : Certificate) : Verdict :=
  if cert.steps.getLast?.all (fun s => s.id == cert.finalId) then
    replay input cert.finalId cert.steps
  else .error ⟨cert.finalId, .badFinalId⟩

def check (input : CNF) (cert : Certificate) : Bool :=
  (verify input cert).isOk

end Resolution
