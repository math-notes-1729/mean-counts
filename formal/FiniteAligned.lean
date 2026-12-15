import FiniteGap
import Cubic

/-! Obtain the exclusion directly from aligned matrix-frequency errors.
The off-diagonal coefficient has weight one in the unscaled product. -/
namespace Egyptian.FiniteAligned
open Egyptian.FiniteGap
open Egyptian.ShortColumns (Col Quad Primitive aligned_iff quad perp)

def col (v : V) : Col := ⟨v.1,v.2⟩
def vec (v : Col) : V := (v.a,v.b)
def height (k : Nat) (f : Quad) :=
  max f.a.natAbs (max (k*f.b.natAbs) (k*k*f.c.natAbs))

private theorem split_abs (u v : Int) :
    u.natAbs ≤ (u+v).natAbs + v.natAbs := by
  have t := Int.natAbs_sub_le (u+v) v
  rwa [show u+v-v = u by omega] at t

/-- If the middle coefficient cancels, one of the outside coefficients
controls the smaller of the two cross products. -/
theorem product_bound (a b c d : Int) (W : Nat)
    (lo : (a*c).natAbs ≤ W) (mid : (a*d+b*c).natAbs ≤ W)
    (hi : (b*d).natAbs ≤ W) :
    max a.natAbs b.natAbs * max c.natAbs d.natAbs ≤ 2*W := by
  have m := split_abs (a*d) (b*c)
  have n := split_abs (b*c) (a*d)
  rw [Int.add_comm (b*c)] at n
  simp only [Int.natAbs_mul] at lo hi m n
  by_cases h : a.natAbs ≤ b.natAbs
  · rw [Nat.max_eq_right h, ← Nat.mul_max_mul_left]
    have := Nat.le_trans (Nat.mul_le_mul_right d.natAbs h) hi
    omega
  · have e : b.natAbs ≤ a.natAbs := by omega
    rw [Nat.max_eq_left e,← Nat.mul_max_mul_left]
    have := Nat.le_trans (Nat.mul_le_mul_right c.natAbs e) lo
    omega

theorem scaled (k : Nat) (y v : V) :
    size k y * size k v ≤ 2*height k (ShortColumns.times (col y) (col v)) := by
  have e : (k : Int)*y.2*(k*v.2) = k*k*(y.2*v.2) := by grind
  have d : y.1*(k*v.2)+(k : Int)*y.2*v.1 = k*(y.1*v.2+y.2*v.1) := by grind
  have h := product_bound y.1 (k*y.2) v.1 (k*v.2)
    (height k (ShortColumns.times (col y) (col v)))
  rw [d,e] at h
  simp only [size,height,ShortColumns.times,col,Int.natAbs_mul,Int.natAbs_natCast] at h ⊢
  exact h (by omega) (by omega) (by omega)

/-- The numerator of l X_x A_(p/q) - m, before dividing by q. -/
def err (l q : Nat) (x p : V) (m : Quad) : Quad :=
  let f := ShortColumns.times (col x) (col p)
  ⟨l*f.a-q*m.a,l*f.b-q*m.b,l*f.c-q*m.c⟩

theorem err_aligned (l q h : Nat) (y p j : V) :
    err l q (times h y) p (ShortColumns.times (col y) (col j)) =
      ShortColumns.times (col y) (col (sub (times (l*h) p) (times q j))) := by
  simp only [err,ShortColumns.times,col,sub,times,Int.natCast_mul,Quad.mk.injEq]
  grind

theorem aligned_bound (l q h k : Nat) (y p : V) (m : Quad)
    (hy : Primitive (col y)) (aligned : quad m (perp (col y)) = 0) :
    ∃ j : V, m = ShortColumns.times (col y) (col j) ∧
      size k (times h y) * size k (sub (times (l*h) p) (times q j)) ≤
        2*h*height k (err l q (times h y) p m) := by
  obtain ⟨j,rfl⟩ := (aligned_iff hy m).mp aligned
  refine ⟨vec j, rfl, ?_⟩
  let v := sub (times (l*h) p) (times q (vec j))
  have d : size k (times h y) = h * size k y := by
    simp only [size,times,Int.natAbs_mul,Int.natAbs_natCast]
    rw [Nat.mul_left_comm k h,Nat.mul_max_mul_left]
  have a := Nat.mul_le_mul_left h (scaled k y v)
  rw [d, Nat.mul_assoc,show 2*h = h*2 by omega,Nat.mul_assoc h 2]
  have e := err_aligned l q h y p (vec j)
  rw [show ShortColumns.times (col y) j =
    ShortColumns.times (col y) (col (vec j)) by rfl, e]
  exact a

/-- Both content cutoffs in one statement. S and W are integer scales
chosen so that S times the weighted numerator error is at most W*l*q.
No lower bound on D is required. -/
theorem exclude {B : Mat} {g z p y : V} {m : Quad} {k C D q l h r S W : Nat}
    (b : Bounds k C B) (cg : Centre l q B g z) (high : High l q D g)
    (near : Near k q r g p) (room : 4*C*(l*D)*r ≤ q) (pq : 0 < q)
    (hp : 0 < h) (hy : Primitive (col y)) (ny : y.2 ≠ 0)
    (aligned : quad m (perp (col y)) = 0)
    (shell : S * height k (err l q (times h y) p m) ≤ W*l*q) :
    k*h ≤ size k (times h y) ∧
      (D < h ∨ S * size k (times h y) ≤ 8*C*h*W*l) := by
  constructor
  · have lo := Nat.mul_le_mul_left k (Nat.le_mul_of_pos_right h (Int.natAbs_pos.mpr ny))
    simp only [size,times,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_trans lo (Nat.le_max_right _ _)
  · by_cases le : h ≤ D
    · right
      obtain ⟨j,_,d⟩ := aligned_bound l q h k y p m hy aligned
      have gap := sample_gap b cg high near hp le room j
      let Y := size k (times h y)
      let Z := size k (sub (times (l*h) p) (times q j))
      let E := height k (err l q (times h y) p m)
      apply Nat.le_of_mul_le_mul_right _ pq
      calc
        S*Y*q ≤ S*Y*(4*C*Z) := Nat.mul_le_mul_left _ gap
        _ = (4*C*S)*(Y*Z) := by grind
        _ ≤ (4*C*S)*(2*h*E) := Nat.mul_le_mul_left _ d
        _ = 8*C*h*(S*E) := by grind
        _ ≤ 8*C*h*(W*l*q) := Nat.mul_le_mul_left _ shell
        _ = 8*C*h*W*l*q := by grind
    · exact .inl (by omega)

#print axioms product_bound
#print axioms scaled
#print axioms err_aligned
#print axioms aligned_bound
#print axioms exclude

end Egyptian.FiniteAligned
