import GridMargins
import GridSums
import IntegerMean
import PeriodBridge
import SecondGrid

namespace Egyptian.Fourth
open Egyptian.SecondBoundary Egyptian.SecondGrid Egyptian.Density Egyptian.Dyadic
set_option maxHeartbeats 1800000
variable {m b q r k X Y U V B i j t : Nat} {P : Nat → Bool}

theorem remove_tail (h : U ≤ V) (e : m*Y*V ≤ m*Y*U + 480*X)
    (hy : 480*q*k ≤ Y) (py : 0 < Y) :
    Err ↑k (↑q*(↑m*↑U)) (↑q*(↑m*↑V)) ↑X := by
  have a := Nat.mul_le_mul_left (q*k) e
  have d := Nat.mul_le_mul_right X hy
  have f : k*(q*(m*V)) ≤ k*(q*(m*U))+X :=
    Nat.le_of_mul_le_mul_left (c := Y) (by grind) py
  have g := Rat.natCast_le_natCast.mpr f
  have u := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left (k*q*m) h)
  have z := Rat.natCast_nonneg (a := X)
  simp only [Rat.natCast_mul,Rat.natCast_add] at g u
  clear a d f e hy
  constructor <;> grind

theorem genuine_cell (hm : PeriodII.Matches m X Y P (PeriodII.sieve b q r Y))
    (hq : q ∣ modulus Y) (cop : Nat.gcd (Nat.gcd b q) r = 1)
    (pk : 2 ≤ k) (ny : 2*k ≤ Y) (hy : 480*q*k ≤ Y)
    (h : Good m X i j t (modulus Y) k) :
    Err ↑k (↑q*(↑m*↑(total m X P i j t))) (↑X*target b q r Y) (21*↑X) := by
  have bd : 0 < density b q r Y ∧ density b q r Y ≤ 1 :=
    bounded _ (regular cop) Y
  have v := mass_estimate pk ny (Rat.le_of_lt bd.1) bd.2 (sieve_box b r hq pk ny h)
  have w := PeriodII.bridge hm (PeriodII.zero_one _ _ _ _) h.inside
  have z := remove_tail w.1 w.2 hy (by omega)
  rw [show (21:Rat)*↑X = ↑X+20*↑X by grind]
  exact z.link v

theorem target_bounds (cop : Nat.gcd (Nat.gcd b q) r = 1) (pk : 2 ≤ k) (ny : 2*k ≤ Y) :
    0 ≤ target b q r Y ∧ target b q r Y ≤ 8 := by
  have bd : 0 < density b q r Y ∧ density b q r Y ≤ 1 :=
    bounded _ (regular cop) Y
  obtain ⟨l,u⟩ := logarithm pk ny
  have lo := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt bd.1)
  have hi := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt bd.1)
  unfold target
  grind

theorem sub_grid (hr : Room X B k) :
    grid (core X B) B ⊆ grid (outer X) 0 := by
  rintro ⟨i,j,t⟩ hu
  obtain ⟨_,_,_,f,g⟩ := mem_grid.mp hu
  apply mem_grid.mpr
  unfold core at f g
  unfold Room at hr
  unfold outer
  omega

/-- A finite estimate on the actual sum in (X/2,X], no asymptotic inputs. -/
theorem actual (pm : 0 < m) (px : 0 < X)
    (hm : PeriodII.Matches m X Y P (PeriodII.sieve b q r Y))
    (hq : q ∣ modulus Y) (cop : Nat.gcd (Nat.gcd b q) r = 1)
    (pk : 2 ≤ k) (ny : 2*k ≤ Y) (hy : 480*q*k ≤ Y)
    (hr : Room X (pad m (modulus Y) k) k) :
    Err ↑k (8*(↑q*(↑m*↑(Second.labelSum m X (Band.hi P X)))))
      (↑(IntegerMean.W X)*target b q r Y) ((29+20*↑q)*↑(IntegerMean.W X)) := by
  let B := pad m (modulus Y) k
  let f := fun u : Nat × Nat × Nat => total m X P u.1 u.2.1 u.2.2
  have h := sub_total f m (20*X) (fun u => (box_bound m X P u.1 u.2.1 u.2.2).1)
    (grid_nd _ _) (grid_nd _ _) (sub_grid hr)
  rw [grid_length,grid_length] at h
  have s := total_err f (grid (core X B) B) (m := m) (q := q) (s := k)
    (x := ↑X*target b q r Y) (b := 21*↑X) (by
      rintro ⟨i,j,t⟩ hu
      obtain ⟨a,c,d,v,w⟩ := mem_grid.mp hu
      exact genuine_cell hm hq cop pk ny hy (padded pm px hr rfl a c d v w))
  rw [grid_length] at s
  obtain ⟨a,c,d⟩ := sizes (by unfold pad; omega) hr
  obtain ⟨p,u⟩ := target_bounds cop pk ny
  rw [← sum_grid,show IntegerMean.W X = X*(L X)^3 by unfold IntegerMean.W; grind]
  exact combine a c d h.1 h.2 p u s

#print axioms remove_tail
#print axioms genuine_cell
#print axioms target_bounds
#print axioms sub_grid
#print axioms actual
end Egyptian.Fourth
