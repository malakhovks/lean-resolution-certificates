import Examples.Common

/-! Novak, Resolution Example and Exercises, exercise 2.
    https://www.cs.utexas.edu/~novak/reso.html
    The two certificates share the very same ordered input. -/
namespace Examples.Scrooge
open Resolution
universe u

def S := k "Scrooge"
def T := k "Santa"
def R := k "Rudolph"

def input : CNF := [
  [neg "CHILD" [v 0], pos "LOVES" [v 0, T]],
  [pos "REINDEER" [R]],
  [pos "REDNOSE" [R]],
  [neg "LOVES" [v 1, T], neg "REINDEER" [v 2], pos "LOVES" [v 1, v 2]],
  [neg "REDNOSE" [v 3], pos "WEIRD" [v 3], pos "CLOWN" [v 3]],
  [neg "REINDEER" [v 4], neg "CLOWN" [v 4]],
  [neg "WEIRD" [v 5], neg "LOVES" [S, v 5]],
  [pos "CHILD" [S]]
]

-- Both first inferences use clause 0 as the center. Only the pivot differs.
def ordinary : Certificate := ⟨[
  ⟨8, 0, 7, 0, 0, [(0, S)], [pos "LOVES" [S, T]]⟩,
  ⟨9, 8, 3, 0, 0, [(3, S)], [neg "REINDEER" [v 5], pos "LOVES" [S, v 5]]⟩,
  ⟨10, 9, 1, 0, 0, [(10, R)], [pos "LOVES" [S, R]]⟩,
  ⟨11, 10, 6, 0, 1, [(11, R)], [neg "WEIRD" [R]]⟩,
  ⟨12, 11, 4, 0, 1, [(7, R)], [neg "REDNOSE" [R], pos "CLOWN" [R]]⟩,
  ⟨13, 12, 5, 1, 1, [(9, R)], [neg "REDNOSE" [R], neg "REINDEER" [R]]⟩,
  ⟨14, 13, 1, 1, 0, [], [neg "REDNOSE" [R]]⟩,
  ⟨15, 14, 2, 0, 0, [], []⟩
], 15⟩

def linear : Certificate := ⟨[
  ⟨8, 0, 3, 1, 0, [(0, v 3)],
    [neg "CHILD" [v 3], neg "REINDEER" [v 5], pos "LOVES" [v 3, v 5]]⟩,
  ⟨9, 8, 6, 2, 1, [(6, S), (11, v 10)],
    [neg "CHILD" [S], neg "REINDEER" [v 10], neg "WEIRD" [v 10]]⟩,
  ⟨10, 9, 4, 2, 1, [(20, v 7)],
    [neg "CHILD" [S], neg "REINDEER" [v 7], neg "REDNOSE" [v 7], pos "CLOWN" [v 7]]⟩,
  -- The two occurrences of the negative REINDEER literal are both retained.
  ⟨11, 10, 5, 3, 1, [(14, v 9)],
    [neg "CHILD" [S], neg "REINDEER" [v 9], neg "REDNOSE" [v 9], neg "REINDEER" [v 9]]⟩,
  ⟨12, 11, 1, 3, 0, [(18, R)],
    [neg "CHILD" [S], neg "REINDEER" [R], neg "REDNOSE" [R]]⟩,
  ⟨13, 12, 2, 2, 0, [], [neg "CHILD" [S], neg "REINDEER" [R]]⟩,
  ⟨14, 13, 1, 1, 0, [], [neg "CHILD" [S]]⟩,
  ⟨15, 14, 7, 0, 0, [], []⟩
], 15⟩

set_option maxHeartbeats 1000000

theorem ordinary_accepted : check input ordinary = true := by decide +kernel
theorem linear_accepted : checkLinear input linear = true := by decide +kernel
theorem ordinary_not_linear : checkLinear input ordinary = false := by decide +kernel

theorem unsat : Unsat.{u} input := check_sound ordinary_accepted
theorem unsat_linear : Unsat.{u} input := checkLinear_sound linear_accepted

end Examples.Scrooge
