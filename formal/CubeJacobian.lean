import CubeFormula
import CubePull

namespace Egyptian.CubeJacobian
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval (sum)
open Egyptian.CubePartition (Tile Region)
open Egyptian.CubeTagged (Partition total)
open Egyptian.CubePull (Division pull push)
open Egyptian.CubeFormula (physical)
open Egyptian.CubeStretch (tile domain)
open Egyptian.CubePhysical (jac physicalMatrix)
open Egyptian.CubeIntegral (output)
open Egyptian.Orbit (Vec)
open Egyptian.Harmonic (posmul)

def a (ρ B : Rat) := B/(ρ*ρ)
def c (ρ B : Rat) := B*(ρ*ρ)
abbrev box (R ρ B : Rat) := domain R (a ρ B) B (c ρ B)

theorem apos {B ρ : Rat} (b : 0 < B) (p : 0 < ρ) : 0 < a ρ B := by
  unfold a;rw [Rat.div_def]
  exact posmul b (Rat.inv_pos.mpr (posmul p p))

theorem cpos {B ρ : Rat} (b : 0 < B) (p : 0 < ρ) : 0 < c ρ B :=
  posmul b (posmul p p)

def sumPhys (ps : List Tile) (f : Mat → Rat) (g : Col → Rat) (B T ρ : Rat) (u : Vec Int) :=
  sum ps (fun p => CubePartition.size p.cell * physical f g B T ρ u p.tag)

def reduced (f : Mat → Rat) (g : Col → Rat) (B T ρ : Rat) (u : Vec Int) (Y : Mat) :=
  f Y*(1/Y.det)*g (solve Y (output ρ (B*T) u))

theorem push_sum {B T ρ R : Rat} (b : 0 < B) (t : 0 < T) (p : 0 < ρ)
    (P : Partition R) (f : Mat → Rat) (g : Col → Rat) (u : Vec Int) :
    sumPhys (push (apos b p) b (cpos b p) P).cells f g B T ρ u =
      B*total P (reduced f g B T ρ u) := by
  change sum (P.tiles.map (tile (a ρ B) B (c ρ B))) _ = B*sum P.tiles _
  rw [CubeMesh.maps,Rat.mul_comm B,← CubeInterval.sum_mul]
  apply CubeInterval.congr
  intro q _
  simp only [tile,CubeStretch.volume_scale (apos b p) b (cpos b p)]
  change jac ρ B*CubePartition.size q.cell*physical f g B T ρ u (physicalMatrix ρ B q.tag) = _
  rw [Rat.mul_comm (jac ρ B),Rat.mul_assoc,CubeFormula.local_identity b t p]
  unfold reduced;grind

theorem exact_sum {B T ρ R : Rat} (b : 0 < B) (t : 0 < T) (p : 0 < ρ)
    (Q : Division (box R ρ B)) (f : Mat → Rat) (g : Col → Rat) (u : Vec Int) :
    sumPhys Q.cells f g B T ρ u =
      B*total (pull (apos b p) b (cpos b p) Q) (reduced f g B T ρ u) := by
  rw [← push_sum b t p,CubePull.bijective]

#print axioms apos
#print axioms push_sum
#print axioms exact_sum
end Egyptian.CubeJacobian
