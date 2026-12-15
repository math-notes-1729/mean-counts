import FiniteAligned
import FiniteSample

/-! Conditional sampling of a fixed short-column frequency. The estimate
counts points on the actual finite grid instead of integrating a weight. -/
namespace Egyptian.FiniteShort

open Egyptian.FiniteGap Egyptian.FiniteAligned Egyptian.FiniteSample
open Egyptian.ShortColumns (Col Quad quad perp diff)

def mult (u : Nat) (m : Quad) : Quad := ⟨u*m.a,u*m.b,u*m.c⟩
def translated (y j : V) (m : Quad) := diff m (ShortColumns.times (col y) (col j))

/-- Q = l*h*d and alpha = (d*j + p)/Q. Subtract the integral
translation X_y A_j. The remaining sample is beta = p/d. -/
theorem shift (l h d : Nat) (y j p : V) (m : Quad) :
    err l (l*h*d) (times h y) (add (times d j) p) m =
      mult (l*h) (err 1 d y p (translated y j m)) := by
  simp only [err,col,mult,times,add,translated,diff,ShortColumns.times,
    Int.natCast_mul,Int.natCast_one,Quad.mk.injEq]
  grind

theorem same_value (y j : V) (m : Quad) :
    quad (translated y j m) (perp (col y)) = quad m (perp (col y)) := by
  have t := ShortColumns.product_eval (col y) (col j) (perp (col y))
  have z : ShortColumns.lin (col y) (perp (col y)) = 0 := by
    unfold ShortColumns.lin perp
    grind
  rw [z,Int.zero_mul] at t
  rw [show quad (translated y j m) (perp (col y)) =
    quad m (perp (col y)) -
      quad (ShortColumns.times (col y) (col j)) (perp (col y)) by
      unfold translated diff quad; grind,t,Int.sub_zero]

theorem height_mult (k u : Nat) (m : Quad) :
    height k (mult u m) = u * height k m := by
  simp only [height,mult,Int.natAbs_mul,Int.natAbs_natCast]
  rw [Nat.mul_left_comm k u, Nat.mul_left_comm (k*k) u,
    Nat.mul_max_mul_left,Nat.mul_max_mul_left]

theorem height_diff (k : Nat) (m n : Quad) :
    height k (diff m n) ≤ height k m + height k n := by
  have a := Int.natAbs_sub_le m.a n.a
  have b := Nat.mul_le_mul_left k (Int.natAbs_sub_le m.b n.b)
  have c := Nat.mul_le_mul_left (k*k) (Int.natAbs_sub_le m.c n.c)
  rw [Nat.mul_add] at b c
  simp only [height,diff]
  omega

variable {k d E : Nat} {y p t : V} {m : Quad}

theorem diameter (hp : height k (err 1 d y p m) ≤ E)
    (ht : height k (err 1 d y t m) ≤ E) :
    size k y * size k (sub p t) ≤ 4*E := by
  have bound := height_diff k (err 1 d y p m) (err 1 d y t m)
  rw [show diff (err 1 d y p m) (err 1 d y t m) =
    ShortColumns.times (col y) (col (sub p t)) by
      simp only [diff,err,ShortColumns.times,col,sub,Int.natCast_one,Quad.mk.injEq]
      grind] at bound
  have s := scaled k y (sub p t)
  omega

/-- Upper bound on raw grid points. Neither side length has to be
resolved for this estimate, which keeps both endpoint terms. -/
theorem sample_count (ps : List V) (nd : ps.Nodup) (pk : 0 < k) (py : 0 < size k y)
    (close : ∀ p ∈ ps, height k (err 1 d y p m) ≤ E) :
    ps.length ≤ (2*(4*E / size k y)+1) * (2*(4*E / (k * size k y))+1) := by
  cases ps with
  | nil => simp
  | cons t ts =>
    let a := 4*E / size k y
    let b := 4*E / (k * size k y)
    have incl : t :: ts ⊆ unfolded t.1 t.2 a b 1 := by
      intro p hp
      have bound := diameter (close p hp) (close t (by simp))
      have i := Nat.le_trans (Nat.mul_le_mul_left (size k y)
        (show (p.1-t.1).natAbs ≤ size k (sub p t) from Nat.le_max_left _ _)) bound
      have j := Nat.le_trans (Nat.mul_le_mul_left (size k y)
        (show k*(p.2-t.2).natAbs ≤ size k (sub p t) from Nat.le_max_right _ _)) bound
      rw [Nat.mul_comm] at i
      rw [show size k y * (k*(p.2-t.2).natAbs) =
        (p.2-t.2).natAbs*(k*size k y) by grind] at j
      rw [unfolded,Egyptian.Finite.mem_cross]
      simp only [line_spec _ _ _ (show 0 < 1 by decide),Int.natCast_one,Int.mul_one]
      exact ⟨(Nat.le_div_iff_mul_le py).mpr i,(Nat.le_div_iff_mul_le (Nat.mul_pos pk py)).mpr j⟩
    have h := (grid_upper t.1 t.2 a b (show 0 < 1 by decide)).2
    rw [Nat.one_pow,Nat.mul_one] at h
    exact Nat.le_trans (nd.length_le_of_subset incl) h

private theorem side {u : Nat} (le : u ≤ E) : (2*(4*E/u)+1)*u ≤ 9*E := by
  have t := Nat.div_mul_le_self (4*E) u
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

/-- The mesh resolves the shorter dimension. After normalization this
gives the same area factor as for a continuous rectangle. -/
theorem resolved (ps : List V) (nd : ps.Nodup) (pk : 0 < k) (py : 0 < size k y)
    (mesh : k*size k y ≤ E) (close : ∀ p ∈ ps, height k (err 1 d y p m) ≤ E) :
    ps.length * (k * size k y * size k y) ≤ 81 * E * E := by
  let Y := size k y
  let a := 2*(4*E / Y)+1
  let b := 2*(4*E / (k * Y))+1
  have h : ps.length ≤ a*b := sample_count ps nd pk py close
  have x : a*Y ≤ 9*E := side (Nat.le_trans (Nat.le_mul_of_pos_left _ pk) mesh)
  have t : b*(k*Y) ≤ 9*E := side mesh
  calc
    ps.length * (k * Y * Y) ≤ a*b*(k*Y*Y) := Nat.mul_le_mul_right _ h
    _ = (a*Y)*(b*(k*Y)) := by grind
    _ ≤ (9*E)*(9*E) := Nat.mul_le_mul x t
    _ = 81*E*E := by grind

/-- Apply the estimate to the original numerators on a conditional
block of the Q-grid. Additional restrictions may remove arbitrary points. -/
theorem block {l h : Nat} {j : V} (ps : List V) (nd : ps.Nodup)
    (pl : 0 < l) (ph : 0 < h) (pk : 0 < k) (py : 0 < size k y)
    (mesh : k*size k y ≤ E)
    (close : ∀ p ∈ ps, height k (err l (l*h*d) (times h y) (add (times d j) p) m)
        ≤ l*h*E) :
    ps.length * (k * size k y * size k y) ≤ 81 * E * E := by
  apply resolved (m := translated y j m) (d := d) ps nd pk py mesh
  intro p hp
  have e := close p hp
  rw [shift,height_mult] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.mul_pos pl ph)

#print axioms shift
#print axioms same_value
#print axioms diameter
#print axioms sample_count
#print axioms resolved
#print axioms block

end Egyptian.FiniteShort
