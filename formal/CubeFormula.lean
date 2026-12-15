import CubePhysical

namespace Egyptian.CubeFormula
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubePhysical (jac physicalMatrix physicalColumn)
open Egyptian.CubeIntegral (output)
open Egyptian.Orbit (Vec)
open Egyptian.Harmonic (posmul)

def base (ρ B : Rat) (M : Mat) : Mat :=
  ⟨(ρ*ρ)*M.A/B,M.B/B,M.C/(B*(ρ*ρ))⟩

def column (ρ T : Rat) (v : Col) : Col := ⟨v.i/(ρ*T),ρ*v.j/T⟩

def physical (f : Mat → Rat) (g : Col → Rat) (B T ρ : Rat) (u : Vec Int) (M : Mat) :=
  f (base ρ B M)*g (column ρ T (solve M ⟨↑u.i,↑u.j⟩)) / M.det

theorem restore_matrix {B ρ : Rat} (b : 0 < B) (p : 0 < ρ) (Y : Mat) :
    base ρ B (physicalMatrix ρ B Y) = Y := by
  have h := Rat.div_mul_cancel (a:=B) (Rat.ne_of_gt (posmul p p))
  unfold base physicalMatrix
  rw [← Rat.mul_assoc (ρ*ρ),Rat.mul_comm (ρ*ρ) _,h,
      Rat.mul_comm B Y.A,Rat.mul_div_cancel (Rat.ne_of_gt b),
      Rat.mul_comm B Y.B,Rat.mul_div_cancel (Rat.ne_of_gt b),
      Rat.mul_comm (B*(ρ*ρ)) Y.C,Rat.mul_div_cancel (Rat.ne_of_gt (posmul b (posmul p p)))]

theorem restore_column {T ρ : Rat} (t : 0 < T) (p : 0 < ρ) (v : Col) :
    column ρ T (physicalColumn ρ T v) = v := by
  unfold column physicalColumn
  rw [Rat.mul_comm (ρ*T) v.i,Rat.mul_div_cancel (Rat.ne_of_gt (posmul p t)),
    ← Rat.mul_assoc ρ,Rat.mul_comm ρ (T/ρ),Rat.div_mul_cancel (Rat.ne_of_gt p),
    Rat.mul_comm T v.j,Rat.mul_div_cancel (Rat.ne_of_gt t)]

theorem invert {B T ρ : Rat} (b : 0 < B) (t : 0 < T) (p : 0 < ρ)
    (u : Vec Int) (Y : Mat) (d : Y.det ≠ 0) :
    column ρ T (solve (physicalMatrix ρ B Y) ⟨↑u.i,↑u.j⟩) =
      solve Y (output ρ (B*T) u) := by
  have e : (physicalMatrix ρ B Y).det ≠ 0 := by
    rw [CubePhysical.det p,show B^2=B*B by grind]
    have := Rat.ne_of_gt (posmul b b)
    grind
  have h := CubePhysical.restore p (posmul b t) Y d u
  rw [← h,left e,restore_column t p]

theorem local_identity {B T ρ : Rat} (b : 0 < B) (t : 0 < T) (p : 0 < ρ)
    (u : Vec Int) (Y : Mat) (f : Mat → Rat) (g : Col → Rat) :
    jac ρ B * physical f g B T ρ u (physicalMatrix ρ B Y) =
      B*(f Y*(1/Y.det)*g (solve Y (output ρ (B*T) u))) := by
  unfold physical
  rw [restore_matrix b p]
  by_cases d : Y.det = 0
  · rw [CubePhysical.det p,d,Rat.mul_zero]
    simp only [Rat.div_def,Rat.inv_zero,Rat.mul_zero,Rat.zero_mul]
  rw [invert b t p u Y d]
  have a := CubePhysical.measure p b Y d
  let z := g (solve Y (output ρ (B*T) u))
  have w := congrArg (fun r => r*f Y*z) a
  unfold z at w
  simp only [Rat.div_def] at w ⊢
  grind

#print axioms restore_matrix
#print axioms restore_column
#print axioms invert
#print axioms local_identity
end Egyptian.CubeFormula
