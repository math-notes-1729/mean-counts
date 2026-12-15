"""Cross-check the compiled transfer against ordered denominators and f bins."""
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "checks"))
import check_first_bridge as bridge

def source():
    return """import FactorEstimate
import RationalCut
open Egyptian Egyptian.FactorLift MeanDensity
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

def passN (n : Nat) : Bool := decide (n%3 ≠ 2)
def trial (m X : Nat) : IO Unit := do
  let ks := Boxes.keys m X (Band.hi passN X)
  let l := ((ks.map project).filter fun w =>
    decide (w.1 < w.2.2.2 ∧ (w.1 + w.2.1)%3 ≠ 1)).eraseDups
  let diag := FirstWindow.weighted m (diagonal ks)
  let rest := FirstWindow.weighted m (outside l ks)
  IO.println s!"B {m} {X} {diag} {rest}"
  for d in [false,true] do
    for s in [false,true] do
      for (a,D,f,c) in generate d s m X passN l do
        IO.println s!"K {m} {X} {d.toNat} {s.toNat} {a} {D} {f} {c}"
#eval show IO Unit from do
  for X in [1,2,3,4,5,8,11,15,16,20] do
    for m in [1,2,3,4] do trial m X

def whole (A : Nat) : DyadicCut.Span A :=
  RationalCut.interval (d:=1) (u:=A) (v:=2*A) (by decide) (by omega) (by omega) (by omega)
#eval show IO Unit from do
  let b : Box 1 := ⟨0,0,0,0,by decide⟩
  let l := DyadicCut.rows (whole 4) (whole 8) (whole 2) [b]
  for side in [false,true] do
    let g := branch side 4 65536 (fun _ => true) l
    IO.println s!"W {side.toNat} {l.length} {g}"
    for j in List.range 10 do
      let t := l.map (massAt side 4 65536 (fun _ => true) (FirstGrid.matchesBox 4 4 j))
      IO.println s!"F {side.toNat} {j} {t.sum}"
"""

def check(out):
    expected = Counter()
    for X in [1,2,3,4,5,8,11,15,16,20]:
        for m in [1,2,3,4]:
            diag = rest = 0
            for n in range(X//2+1, X+1):
                if n%3 == 2:
                    continue
                for r in bridge.denominators(m,n):
                    if r.f == r.e:
                        diag += 1
                    elif (min(r.e,r.f)+r.a)%3 == 1:
                        rest += 1
                    else:
                        expected[('K',m,X,int(r.f<r.e),r.copy,r.a,r.D,r.f,r.c)] += 1
            expected[('B',m,X,diag,rest)] += 1
    for d, bins in [(0,{5:1000,6:1292,7:996}),(1,{1:2226})]:
        expected[('W',d,17,sum(bins.values()))] += 1
        for j in range(10):
            expected[('F',d,j,bins.get(j,0))] += 1
    actual = Counter()
    for line in out.splitlines():
        kind,*nums = line.split()
        actual[(kind,*map(int,nums))] += 1
    bridge.equal(actual,expected,'Lean vs denominators, diagonal, complementary rows and bins')
    kept = sum(v for k,v in actual.items() if k[0]=='K')
    return f'PASS 40 filtered bands, {kept} projected copies, 17 points, 5514 weighted rows and 20 original bins.'
