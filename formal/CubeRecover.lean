import CubePaper

namespace Egyptian.CubeRecover
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeScale (Seq)
open Egyptian.CubeApprox (LimitNear Data weights)
open Egyptian.CubePoint (Agree)

theorem pass {f g : Seq} {L e : Rat}
    (a : ∀ n, Near (f (n+1)) (f n) (L*(recp (den n)+0)))
    (b : ∀ n, Near (f (n+1)) (g n) (L*(recp (den n)+e))) :
    LimitNear f g (L*e) := by
  intro ε p
  refine ⟨(2*L/ε).ceil.toNat,fun n hn => ?_⟩
  have z := Rat.mul_le_mul_of_nonneg_right (CubeRate.small _ hn) (Rat.le_of_lt p)
  rw [Rat.mul_assoc,Rat.mul_comm (recp _),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)] at z
  have t := a n
  have u := b n
  unfold Near at t u ⊢;grind

def data (w : Weights) : Data where
  R := w.R
  S := w.S
  D := w.D
  H := w.H
  L := w.L
  r := w.r
  s := w.s
  d := w.d
  h := w.h
  l := w.l
  phi Y n := w.phi n Y
  psi v n := w.psi n v
  phi_cauchy Y := ((CubeReal.reflexive w).1 Y).1
  psi_cauchy v := ((CubeReal.reflexive w).2 v).1
  matrix Y := by
    intro ε p;refine ⟨0,fun n _ => ?_⟩
    have := w.matrix n Y;unfold Near at *;grind
  column v := by
    intro ε p;refine ⟨0,fun n _ => ?_⟩
    have := w.column n v;unfold Near at *;grind
  support Y h := by
    intro ε p;refine ⟨0,fun n _ => ?_⟩
    have e : w.phi n Y = 0 := Classical.byContradiction (fun s => h (w.support _ _ s))
    dsimp only;rw [e];unfold Near;grind
  range_col v h := by
    intro ε p;refine ⟨0,fun n _ => ?_⟩
    have e : w.psi n v = 0 := Classical.byContradiction (fun s => h (w.range_col _ _ s))
    dsimp only;rw [e];unfold Near;grind
  lip_m Y Z e d := pass (fun n => w.reg_m n Y Y 0 (by unfold Box sub Near;grind))
    (fun n => w.reg_m n Y Z e d)
  lip_v u v e d := pass (fun n => w.reg_v n u u 0 (by unfold Close Near;grind))
    (fun n => w.reg_v n u v e d)

theorem roundtrip (w : Weights) : Agree w (weights (data w)) :=
  ⟨fun Y => CubePoint.reverse (CubeApprox.matrix_limit (data w) Y),
    fun v => CubePoint.reverse (CubeApprox.column_limit (data w) v)⟩

theorem inverse (w : Data) : CubePaper.Equivalent (data (weights w)) w :=
  ⟨CubeApprox.matrix_limit w,CubeApprox.column_limit w⟩

#print axioms pass
#print axioms data
#print axioms roundtrip
#print axioms inverse
end Egyptian.CubeRecover
