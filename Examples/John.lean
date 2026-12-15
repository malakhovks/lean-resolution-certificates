import Examples.Common

/-! Novak's worked example, https://www.cs.utexas.edu/~novak/reso.html.
    The two witnesses are constants. No distinctness assumption is used. -/
namespace Examples.John
open Resolution
universe u

def J := k "John"
def a := k "a"
def b := k "b"

def input : CNF := [
  [neg "HOUND" [v 0], pos "HOWL" [v 0]],
  [neg "HAVE" [v 1, v 2], neg "CAT" [v 2], neg "HAVE" [v 1, v 3], neg "MOUSE" [v 3]],
  [neg "LS" [v 4], neg "HAVE" [v 4, v 5], neg "HOWL" [v 5]],
  [pos "HAVE" [J, a]],
  [pos "CAT" [a], pos "HOUND" [a]],
  [pos "LS" [J]],
  [pos "HAVE" [J, b]],
  [pos "MOUSE" [b]]
]

def trace : Certificate := ⟨[
  ⟨8, 4, 0, 1, 0, [(1, a)], [pos "CAT" [a], pos "HOWL" [a]]⟩,
  ⟨9, 8, 2, 1, 2, [(11, a)], [pos "CAT" [a], neg "LS" [v 9], neg "HAVE" [v 9, a]]⟩,
  ⟨10, 9, 3, 2, 0, [(18, J)], [pos "CAT" [a], neg "LS" [J]]⟩,
  ⟨11, 10, 5, 1, 0, [], [pos "CAT" [a]]⟩,
  ⟨12, 11, 1, 0, 1, [(5, a)],
    [neg "HAVE" [v 3, a], neg "HAVE" [v 3, v 7], neg "MOUSE" [v 7]]⟩,
  ⟨13, 12, 7, 2, 0, [(14, b)], [neg "HAVE" [v 6, a], neg "HAVE" [v 6, b]]⟩,
  ⟨14, 13, 6, 1, 0, [(12, J)], [neg "HAVE" [J, a]]⟩,
  ⟨15, 14, 3, 0, 0, [], []⟩
], 15⟩

set_option maxHeartbeats 1000000 in
theorem accepted : checkLinear input trace = true := by decide +kernel

theorem unsat : Unsat.{u} input := checkLinear_sound accepted

end Examples.John
