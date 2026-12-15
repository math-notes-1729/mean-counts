import CubeMatrix

namespace Egyptian.CubeWeights
open Egyptian.CubeMean Egyptian.CubeMatrix
open Egyptian.ClassError (Near)
open Egyptian.Harmonic (recp positive)
open Egyptian.LiPoint (den pos)
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Weights where
  R : Rat
  S : Rat
  D : Rat
  H : Rat
  L : Rat
  r : 0 < R
  s : 0 ≤ S
  d : 0 ≤ D
  h : 0 ≤ H
  l : 0 ≤ L
  phi : Test
  psi : Nat → Col → Rat
  matrix : ∀ n Y, Near (phi n Y) 0 H
  column : ∀ n v, Near (psi n v) 0 H
  support : ∀ n Y, phi n Y ≠ 0 → Box Y R ∧ 0 < Y.det ∧ 1/Y.det ≤ D
  range_col : ∀ n v, psi n v ≠ 0 → Small v S
  reg_m : ∀ n Y Z e, Box (sub Y Z) e →
    Near (phi (n+1) Y) (phi n Z) (L*(recp (den n)+e))
  reg_v : ∀ n v w e, Close v w e →
    Near (psi (n+1) v) (psi n w) (L*(recp (den n)+e))

def density (w : Weights) (n : Nat) (Y : Mat) := w.phi n Y * (1/Y.det)
def kernel (w : Weights) (z : Col) : Test := fun n Y =>
  density w n Y * w.psi n (solve Y z)

theorem recip {M : Mat} {D : Rat} (p : 0 < M.det) (h : 1/M.det ≤ D) :
    Near (1/M.det) 0 D := by
  have b : 0 < 1/M.det := by rw [Rat.div_def,Rat.one_mul];exact Rat.inv_pos.mpr p
  unfold Near;grind

theorem inv_box {Y : Mat} {R D : Rat} (b : Box Y R) (p : 0 < Y.det)
    (h : 1/Y.det ≤ D) : Box (inv Y) (D*R) := by
  have d := recip p h
  have a := mul d b.1
  have m := mul d b.2.1
  have c := mul d b.2.2
  simp only [Box,inv,Near,Rat.div_def] at *
  grind

theorem shift_det {Y Z : Mat} {R e : Rat}
    (a : Box Y R) (b : Box Z R) (p : Box (sub Y Z) e) :
    Near Y.det Z.det (4*R*e) := by
  have t := mul a.1 p.2.2
  have u := mul b.2.2 p.1
  have v := mul a.2.1 p.2.1
  have s := mul b.2.1 p.2.1
  simp only [Near,sub,Orbit.Sym.det] at *
  grind

theorem shift_inv {Y Z : Mat} {D e : Rat}
    (a : 0 < Y.det) (b : 0 < Z.det) (x : 1/Y.det ≤ D) (y : 1/Z.det ≤ D)
    (v : Near Y.det Z.det e) : Near (1/Y.det) (1/Z.det) (D*(D*e)) := by
  have m := mul (recip a x) (mul (recip b y) v)
  have z := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt b)
  have w := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt a)
  rw [z,Rat.mul_one,Rat.mul_comm (1/Z.det),← Rat.mul_assoc,w,Rat.one_mul] at m
  exact ⟨m.2,m.1⟩

theorem size (w : Weights) (n : Nat) (Y : Mat) :
    Near (density w n Y) 0 (w.D*w.H) := by
  unfold density
  by_cases a : w.phi n Y = 0
  · have := Rat.mul_nonneg w.d w.h
    rw [a];unfold Near;grind
  obtain ⟨_,p,t⟩ := w.support n Y a
  have := mul (recip p t) (w.matrix n Y)
  unfold Near at *;grind

def price (w : Weights) := w.D*(w.L*(1+w.R))+w.H*(w.D*(w.D*(4*w.R*w.R)))

theorem price_nn (w : Weights) : 0 ≤ price w := by
  have a := Rat.le_of_lt w.r
  exact Rat.add_nonneg (Rat.mul_nonneg w.d
    (Rat.mul_nonneg w.l (Rat.add_nonneg (by decide) a)))
    (Rat.mul_nonneg w.h (Rat.mul_nonneg w.d (Rat.mul_nonneg w.d
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) a) a))))

theorem density_step (w : Weights) (n : Nat) (Y Z : Mat)
    (p : Box (sub Y Z) (w.R*recp (den n))) :
    Near (density w (n+1) Y) (density w n Z) (price w*recp (den n)) := by
  have l := w.reg_m n Y Z _ p
  have a := Rat.le_of_lt w.r
  have z := Rat.le_of_lt (positive _ (pos n))
  have extra := Rat.mul_nonneg (Rat.mul_nonneg w.h (Rat.mul_nonneg w.d (Rat.mul_nonneg w.d
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat) ≤ 4) a) a)))) z
  have t := Rat.mul_nonneg (price_nn w) z
  unfold density price
  by_cases y : w.phi (n+1) Y = 0
  · by_cases e : w.phi n Z = 0
    · rw [y,e];unfold price at t; unfold Near;grind
    obtain ⟨_,q,d⟩ := w.support n Z e
    have m := mul (recip q d) l
    rw [y] at m ⊢;unfold Near at *;grind
  obtain ⟨b,u,v⟩ := w.support (n+1) Y y
  have k := mul (recip u v) l
  by_cases e : w.phi n Z = 0
  · rw [e] at k ⊢;unfold Near at *;grind
  obtain ⟨c,q,d⟩ := w.support n Z e
  have j := mul (w.matrix n Z) (shift_inv u q v d (shift_det b c p))
  unfold Near at *;grind

#print axioms inv_box
#print axioms shift_det
#print axioms shift_inv
#print axioms size
#print axioms density_step
end Egyptian.CubeWeights
