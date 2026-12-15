import CubeMean

namespace Egyptian.CubeMatrix
open Egyptian.Orbit (Sym Vec)
open Egyptian.CubeMean
open Egyptian.ClassError (Near)
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Col := Vec Rat
def Box (Y : Mat) (r : Rat) := Near Y.A 0 r ∧ Near Y.B 0 r ∧ Near Y.C 0 r
def Small (x : Col) (r : Rat) := Near x.i 0 r ∧ Near x.j 0 r
def Close (x y : Col) (e : Rat) := Near x.i y.i e ∧ Near x.j y.j e
def diff (x y : Col) : Col := ⟨x.i-y.i,x.j-y.j⟩
def sub (Y Z : Mat) : Mat := ⟨Y.A-Z.A,Y.B-Z.B,Y.C-Z.C⟩
def inv (Y : Mat) : Mat := ⟨Y.C/Y.det,-Y.B/Y.det,Y.A/Y.det⟩
def solve (Y : Mat) (z : Col) := (inv Y).mv z

theorem mul {a b c H e : Rat} (ha : Near a 0 H) (hb : Near b c e) :
    Near (a*b) (a*c) (H*e) := by
  have k : 0 ≤ e := by unfold Near at hb;grind
  by_cases p : 0 ≤ a
  · have u := ClassError.scale p hb
    have v := Rat.mul_le_mul_of_nonneg_right ha.1 k
    unfold Near at *;grind
  · have u := ClassError.scale (show 0 ≤ -a by grind) hb
    have v := Rat.mul_le_mul_of_nonneg_right ha.2 k
    unfold Near at *;grind

theorem mv {Y : Mat} {x : Col} {r s : Rat} (m : Box Y r) (v : Small x s) :
    Small (Y.mv x) (2*r*s) := by
  have a := mul m.1 v.1
  have b := mul m.2.1 v.2
  have c := mul m.2.1 v.1
  have d := mul m.2.2 v.2
  unfold Small Sym.mv
  simp only [Near] at *
  grind

theorem left {Y : Mat} (p : Y.det ≠ 0) (x : Col) : solve Y (Y.mv x) = x := by
  have a := Rat.div_mul_cancel (a:=Y.C) p
  have b := Rat.div_mul_cancel (a:=-Y.B) p
  have c := Rat.div_mul_cancel (a:=Y.A) p
  have h : ∀ u v : Rat, u*Y.det=v*Y.det → u=v := by
    intro u v e
    rw [← Rat.mul_div_cancel (a:=u) p, e,Rat.mul_div_cancel p]
  have d : Y.det = Y.A*Y.C-Y.B*Y.B := rfl
  unfold solve inv Sym.mv
  cases x
  simp only [Vec.mk.injEq]
  constructor <;> apply h <;> grind

theorem right {Y : Mat} (p : Y.det ≠ 0) (x : Col) : Y.mv (solve Y x) = x := by
  have a := Rat.div_mul_cancel (a:=Y.C) p
  have b := Rat.div_mul_cancel (a:=-Y.B) p
  have c := Rat.div_mul_cancel (a:=Y.A) p
  have h : ∀ u v : Rat, u*Y.det=v*Y.det → u=v := by
    intro u v e
    rw [← Rat.mul_div_cancel (a:=u) p, e,Rat.mul_div_cancel p]
  have d : Y.det = Y.A*Y.C-Y.B*Y.B := rfl
  unfold solve inv Sym.mv
  cases x
  simp only [Vec.mk.injEq]
  constructor <;> apply h <;> grind

theorem variation {Y Z : Mat} {D r S : Rat} {z : Col} (p : Y.det ≠ 0) (q : Z.det ≠ 0)
    (m : Box (inv Y) D) (t : Box (sub Z Y) r) (v : Small (solve Z z) S) :
    Close (solve Y z) (solve Z z) (4*D*r*S) := by
  have e : (sub Z Y).mv (solve Z z) = Y.mv (diff (solve Y z) (solve Z z)) := by
    have a := congrArg Vec.i (right p z)
    have b := congrArg Vec.j (right p z)
    have c := congrArg Vec.i (right q z)
    have d := congrArg Vec.j (right q z)
    simp only [diff,sub,Sym.mv,Vec.mk.injEq] at *
    grind
  have a := mv t v
  rw [e] at a
  have h := mv m a
  change Small (solve Y (Y.mv _)) _ at h
  rw [left p] at h
  unfold Small diff at h
  unfold Close
  simp only [Near] at *
  grind

theorem swapped {Y Z : Mat} {r : Rat} (h : Box (sub Y Z) r) : Box (sub Z Y) r := by
  simp only [Box,sub,Near] at *
  grind

theorem shifted {r : Rat} (p : 0 ≤ r) (Y : Mat) (i j k : Bool) :
    Box (sub (move Y r i j k) Y) r := by
  have h (b : Bool) : Near (shift r b) 0 r := by
    unfold shift Near;split <;> grind
  have a := h i
  have b := h j
  have c := h k
  simp only [Box,sub,Near,move] at *
  grind

#print axioms mul
#print axioms mv
#print axioms left
#print axioms right
#print axioms variation
#print axioms shifted
end Egyptian.CubeMatrix
