import Strip

namespace Egyptian.Boxes
open Egyptian.Finite
example : Label 7 3 ⟨1,1,1,1⟩ 2 4 := by unfold Label; decide
example : num (1,1,2,1) = 0 := rfl
example : ¬ valid 1 (1,1,2,1) := by decide
example : valid 1 (1,1,1,2) := by decide
example : valid 4 (1,4,5,3) := by decide
example : ¬ valid 3 (1,4,5,3) := by decide
example : ¬ valid 4 (1,4,2,2) := by decide
example : ¬ IsI 4 5 ⟨5,2,10⟩ := by unfold IsI; decide

/-- The executable test is checked against an independent equation search.
The preceding theorems do not depend on these evaluations. -/
def dump (m n : Nat) : IO Unit := do
  let rs := solutions m n
  IO.println s!"I {m} {n} {rs.length}"
  for t in rs do
    IO.println s!"t {t.x} {t.y} {t.z}"

#eval show IO Unit from do
  for m in [1:9] do
    for n in [1:19] do dump m n
    for X in [0,1,2,5,12,18] do
      IO.println s!"s {m} {X} {labelSum m X prime} {regular m X prime}"

end Egyptian.Boxes
