import CubeReal
import CubeTagged

namespace Egyptian.CubeRiemann
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeTagged (Partition Fine rad loss total)
open Egyptian.CubeContinuity (Cross Related moving)
open Egyptian.CubeReal (Scales Equal zed weight)
open Egyptian.CubeScale (Seq)
open Egyptian.CubePoint (Agree)
open Egyptian.Orbit (Vec)

def Shrinks {R : Rat} (P : Nat → Partition R) :=
  ∀ n, ∃ j, ∀ m, j ≤ m → Fine (P m) (rad R n)
def Advances (k : Nat → Nat) := ∀ n, ∃ j, ∀ m, j ≤ m → n ≤ k m

def tagged (w : Weights) (u : Nat → Col) (P : Nat → Partition w.R) (k : Nat → Nat) : Seq :=
  fun m => total (P m) (kernel w (u m) (k m))

theorem converge {f g : Seq} (p : CauchyQ g) (s : Cross f g) : SameLimit f g := by
  refine ⟨?_,p,s⟩
  intro d
  obtain ⟨j,h⟩ := s (2*d)
  refine ⟨j,fun m n a b => ?_⟩
  have x := (h m j a (Nat.le_refl _)).1
  have y := (h n j b (Nat.le_refl _)).2
  rw [Rat.natCast_mul] at x y
  grind

theorem riemann (w : Weights) {u : Nat → Col} (s : Related u u)
    {P : Nat → Partition w.R} {k : Nat → Nat} (g : Shrinks P) (a : Advances k) :
    SameLimit (tagged w u P k) (moving w u) := by
  have p := CubeContinuity.moving_same w s
  apply converge p.1
  intro d
  let c := loss w+CubeMotion.modulus w
  let n := ((↑d:Rat)*c).ceil.toNat
  obtain ⟨i,b⟩ := g n
  obtain ⟨j,v⟩ := a n
  obtain ⟨r,x⟩ := CubeContinuity.dyadic s.1 n
  obtain ⟨t,y⟩ := CubeContinuity.dyadic s.2 n
  refine ⟨n+i+j+r+t,fun m l hm hl => ?_⟩
  have h := CubeTagged.estimate w (u m) (P m) (b m (by omega)) (v m (by omega))
  have e : Close (u m) (u l) (recp (den n)) :=
    ⟨x m l (by omega) (by omega),y m l (by omega) (by omega)⟩
  have z := CubeMotion.joint w (Nat.le_refl n) (show n ≤ l by omega) e
  apply CubeContinuity.times (c:=c) (n:=n) _ (Nat.le_refl _)
  unfold tagged moving c
  unfold Near at h z ⊢;grind

def integral (w : Weights) (x : Scales) (P : Nat → Partition w.R) (k : Nat → Nat)
    (u : Vec Int) : Seq := fun m => x.B m*tagged w (zed x u) P k m

theorem identify (w : Weights) (x : Scales) {P : Nat → Partition w.R} {k : Nat → Nat}
    (g : Shrinks P) (a : Advances k) (u : Vec Int) :
    SameLimit (integral w x P k u) (weight w x u) := by
  have z := same_mul (same_self x.b) (riemann w (CubeReal.zed_same (CubeReal.self x) u) g a)
  unfold integral weight CubeIntegral.integral
  simpa only [moving,CubePoint.quad,zed,← Rat.mul_assoc] using z

theorem intrinsic {w v : Weights} {x y : Scales} (p : Agree w v) (h : Equal x y)
    {P : Nat → Partition w.R} {Q : Nat → Partition v.R} {j k : Nat → Nat}
    (b : Shrinks P) (c : Shrinks Q) (d : Advances j) (e : Advances k) (u : Vec Int) :
    SameLimit (integral w x P j u) (integral v y Q k u) :=
  Low.same_trans (identify w x b d u) (Low.same_trans (CubeReal.real_unique p h u)
    (CubePoint.reverse (identify v y c e u)))

#print axioms riemann
#print axioms identify
#print axioms intrinsic
end Egyptian.CubeRiemann
