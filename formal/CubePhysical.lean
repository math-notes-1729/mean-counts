import CubeIntegral

namespace Egyptian.CubePhysical
open Egyptian.CubeIntegral Egyptian.CubeMatrix Egyptian.CubeMean Egyptian.CubeWeights
open Egyptian.Orbit (Vec Sym)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def physicalMatrix (ρ B : Rat) (Y : Mat) : Mat :=
  ⟨B/(ρ*ρ)*Y.A,B*Y.B,B*(ρ*ρ)*Y.C⟩
def physicalColumn (ρ T : Rat) (v : Col) : Col := ⟨ρ*T*v.i,T/ρ*v.j⟩
def jac (ρ B : Rat) := B/(ρ*ρ)*B*(B*(ρ*ρ))

theorem factors {ρ : Rat} (p : 0 < ρ) (B : Rat) :
    B/(ρ*ρ)*(B*(ρ*ρ)) = B*B := by
  rw [Rat.mul_comm B (ρ*ρ), ← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt (Harmonic.posmul p p))]

theorem jacobian {ρ : Rat} (p : 0 < ρ) (B : Rat) : jac ρ B = B^3 := by
  have := congrArg (fun a => a*B) (factors p B)
  unfold jac
  grind

theorem det {ρ : Rat} (p : 0 < ρ) (B : Rat) (Y : Mat) :
    (physicalMatrix ρ B Y).det = B^2 * Y.det := by
  have := congrArg (fun a => a*Y.A*Y.C) (factors p B)
  unfold physicalMatrix Sym.det
  grind

theorem col {ρ : Rat} (p : 0 < ρ) (B T : Rat) (Y : Mat) (v : Col) :
    let u := (physicalMatrix ρ B Y).mv (physicalColumn ρ T v)
    ρ*u.i = (B*T)*(Y.mv v).i ∧ u.j = (B*T)*ρ*(Y.mv v).j := by
  have a := Rat.div_mul_cancel (a:=B) (Rat.ne_of_gt (Harmonic.posmul p p))
  have b := Rat.div_mul_cancel (a:=T) (Rat.ne_of_gt p)
  have ai := congrArg (fun x => x*Y.A*T*v.i) a
  have bi := congrArg (fun x => B*Y.B*x*v.j) b
  have bj := congrArg (fun x => B*ρ*Y.C*x*v.j) b
  simp only [physicalMatrix,physicalColumn,Sym.mv]
  grind

theorem restore {ρ B T : Rat} (p : 0 < ρ) (q : 0 < B*T)
    (Y : Mat) (d : Y.det ≠ 0) (u : Vec Int) :
    (physicalMatrix ρ B Y).mv (physicalColumn ρ T (solve Y (output ρ (B*T) u))) =
    (⟨↑u.i,↑u.j⟩ : Col) := by
  let v := solve Y (output ρ (B*T) u)
  have a := col p B T Y v
  have c : Y.mv v = output ρ (B*T) u := right d _
  dsimp only at a
  rw [c] at a
  simp only [output] at a
  rw [Rat.mul_comm (B*T) (_/(B*T)), Rat.div_mul_cancel (Rat.ne_of_gt q),
    Rat.mul_comm (B*T*ρ) (_/(B*T*ρ)),Rat.div_mul_cancel (Rat.ne_of_gt (Harmonic.posmul q p))] at a
  have e : ((physicalMatrix ρ B Y).mv (physicalColumn ρ T v)).i = (↑u.i:Rat) := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ p <;> grind
  change (physicalMatrix ρ B Y).mv (physicalColumn ρ T v) = _
  cases h : (physicalMatrix ρ B Y).mv (physicalColumn ρ T v)
  rw [h] at a e
  exact Vec.mk.injEq _ _ _ _ |>.mpr ⟨e,a.2⟩

theorem measure {ρ B : Rat} (p : 0 < ρ) (q : 0 < B) (Y : Mat) (d : Y.det ≠ 0) :
    jac ρ B / (physicalMatrix ρ B Y).det = B*(1/Y.det) := by
  have t := Rat.ne_of_gt (Harmonic.posmul q q)
  have e : B^2*Y.det ≠ 0 := by rw [show B^2=B*B by grind];grind
  rw [jacobian p,det p]
  have k := Rat.div_mul_cancel (a:=(1:Rat)) d
  have k' := congrArg (fun a => B^3*a) k
  rw [← Rat.mul_div_cancel (a:=B*(1/Y.det)) e]
  apply congrArg (fun a => a/(B^2*Y.det))
  grind

#print axioms jacobian
#print axioms det
#print axioms col
#print axioms restore
#print axioms measure
end Egyptian.CubePhysical
