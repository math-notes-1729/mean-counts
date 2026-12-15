import CubeIdentity
import CubePositive
import CubeRecover

namespace Egyptian.CubeWitness
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeScale (Seq)
open Egyptian.CubeRecover (data)
open Egyptian.CubeReal (Scales weight)
open Egyptian.CubeRadical (Parameters scales)
open Egyptian.CubeExample (sample)
open Egyptian.CubePhysicalLimit (Riemann physical)

def unit : Parameters where
  B _ := 1
  T _ := 1
  K _ := 1
  b := cauchy_constant _
  t := cauchy_constant _
  k := cauchy_constant _
  unit := ⟨0,fun _ _ => by grind⟩
  pb := CubeFloor.away_const _ (by decide)
  pk := CubeFloor.away_const _ (by decide)

def flat : Scales where
  B _ := 1
  T _ := 1
  rho _ := 1
  b := cauchy_constant _
  t := cauchy_constant _
  r := cauchy_constant _
  unit := ⟨0,fun _ _ => by grind⟩
  pos := CubeFloor.away_const _ (by decide)

theorem normalized : CubeReal.Equal flat (scales unit) := by
  have e : CubeSqrt.sq flat.rho=unit.K := by
    funext n;change (1:Rat)^2=1;grind
  refine ⟨same_self flat.b,same_self flat.t,?_⟩
  apply CubeRadical.unique (fun _ => by change (0:Rat) ≤ 1;decide)
    (fun _ => CubeSqrt.root_nn _ _)
  rw [e]
  exact CubePoint.reverse (CubeRadical.root_spec unit)

theorem positive :
    (∃ I : Seq, Riemann (data sample) (scales unit) ⟨1,0⟩ I) ∧
    ∀ I : Seq, Riemann (data sample) (scales unit) ⟨1,0⟩ I →
      ∃ N, ∀ n, N ≤ n → 1/6912 ≤ I n := by
  have e := physical (data sample) (scales unit) unit.pb ⟨1,0⟩
  refine ⟨⟨_,e⟩,fun I h => ?_⟩
  have m := CubeIdentity.unique unit.pb e h
  exact CubePositive.positive_rep (Low.same_trans
    (CubeReal.real_unique (CubeRecover.roundtrip sample) normalized ⟨1,0⟩) m)

#print axioms normalized
#print axioms positive
end Egyptian.CubeWitness
