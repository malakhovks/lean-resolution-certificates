import Resolution.Linear

namespace Examples
open Resolution

def k (s : String) : Term := .app s []
def v (n : Nat) := Term.var n
def pos (s : String) (xs : List Term) : Literal := ⟨true, s, xs⟩
def neg (s : String) (xs : List Term) : Literal := ⟨false, s, xs⟩

end Examples
