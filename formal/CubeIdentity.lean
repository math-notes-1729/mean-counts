import CubePhysicalLimit
import CubeRegular

namespace Egyptian.CubeIdentity
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeApprox (Data weights)
open Egyptian.CubeReal (Scales weight)
open Egyptian.CubeScale (Away Seq)
open Egyptian.CubePull (Division Mesh push)
open Egyptian.CubeJacobian (box apos cpos)
open Egyptian.CubePhysicalLimit (Riemann away3)
open Egyptian.CubeRegular (stepSize boxes)
open Egyptian.Orbit (Vec)

theorem push_mesh {R a b c δ : Rat} (rp : 0 < R) (x : 0 < a) (y : 0 < b) (z : 0 < c) (p : 0 < δ) :
    ∃ Q : Division (CubeStretch.domain R a b c), Mesh Q δ := by
  let H := a+b+c
  let j := (2*R*H/δ).ceil.toNat
  have k := Rat.mul_le_mul_of_nonneg_right (CubeRate.ceiling (2*R*H/δ)) (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at k
  change 2*R*H ≤ (↑j:Rat)*δ at k
  have r := Rat.le_of_lt (positive _ (Nat.succ_pos j))
  have u := Rat.mul_le_mul_of_nonneg_right (show 2*R*H ≤ (↑(j+1):Rat)*δ by
    rw [Rat.natCast_add];grind) r
  have v := congrArg (fun t => δ*t) (inverse _ (Nat.succ_pos j))
  have e : H*stepSize R j ≤ δ := by unfold stepSize;grind
  let P := boxes rp (t:=0) (by decide) (by decide) j
  have f : CubeTagged.Fine P (stepSize R j) := CubeRegular.enough _ _ _ _
  refine ⟨push x y z P,fun q hq => ?_⟩
  change q ∈ P.tiles.map (CubeStretch.tile a b c) at hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  have l := f t ht
  have bound {w i : Rat} (pw : 0 < w) (hw : w ≤ H) (hi : i ≤ stepSize R j) :
      w*i ≤ δ :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt pw))
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hw (CubeRegular.step_nn rp _)) e)
  simp only [CubeStretch.tile,CubeStretch.scale,CubeStretch.width_scale x,
    CubeStretch.width_scale y,CubeStretch.width_scale z]
  exact ⟨bound x (by unfold H;grind) l.1,bound y (by unfold H;grind) l.2.1,
    bound z (by unfold H;grind) l.2.2⟩

theorem mono {δ ε : Rat} {D : CubePartition.Region} {Q : Division D}
    (s : Mesh Q δ) (h : δ ≤ ε) : Mesh Q ε := by
  intro t ht
  have := s t ht
  grind

theorem unique {wU : Vec Int} {w : Data} {x : Scales} {f g : Seq} (p : Away x.B)
    (s : Riemann w x wU f) (t : Riemann w x wU g) : SameLimit f g := by
  refine ⟨s.1,t.1,fun d => ?_⟩
  obtain ⟨δ,a,i,u⟩ := s.2 (2*d)
  obtain ⟨ε,b,j,v⟩ := t.2 (2*d)
  obtain ⟨c,h,k,r⟩ := away3 x p
  let n := i+j+k
  obtain ⟨pr,_,_,e,_⟩ := r n (by unfold n;omega)
  have pb : 0 < x.B n := by grind
  obtain ⟨Q,m⟩ := push_mesh w.r (apos pb pr) pb (cpos pb pr)
    (show 0 < min δ ε by rw [Rat.min_def];grind)
  refine ⟨n,fun l o u' v' => ?_⟩
  obtain ⟨A,pa⟩ := u n l (by unfold n;omega) (by omega) Q (mono m (by rw [Rat.min_def];grind))
  obtain ⟨B,pb'⟩ := v n o (by unfold n;omega) (by omega) Q (mono m (by rw [Rat.min_def];grind))
  have q := pa (A+B) (by omega)
  have w' := pb' (A+B) (by omega)
  rw [Rat.natCast_mul] at q w'
  unfold Near at q w' ⊢;grind

theorem exists_unique (w : Data) (x : Scales) (p : Away x.B) (u : Vec Int) :
    ∃ f : Seq, Riemann w x u f ∧ ∀ g, Riemann w x u g → SameLimit f g := by
  have q := CubePhysicalLimit.physical w x p u
  exact ⟨_,q,fun _ h => unique p q h⟩

#print axioms push_mesh
#print axioms unique
#print axioms exists_unique
end Egyptian.CubeIdentity
