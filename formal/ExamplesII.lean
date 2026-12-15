import TwoTypes

namespace Egyptian.Second
open Egyptian.Finite

def dump (m n : Nat) : IO Unit := do
  let rs := solutions m n
  IO.println s!"II {m} {n} {rs.length}"
  for t in rs do
    IO.println s!"t {t.x} {t.y} {t.z}"

#eval show IO Unit from do
  for m in [1:9] do
    for n in [1:19] do dump m n
end Egyptian.Second
