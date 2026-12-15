import CubeMesh
import CubeRiemann

namespace Egyptian.CubeRegular
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeMesh
open Egyptian.CubeTagged (Tagged Partition Fine rad)
open Egyptian.CubeRiemann (Shrinks Advances)
open Egyptian.CubeReal (Scales Equal weight)
open Egyptian.Orbit (Vec)

def stepSize (R : Rat) (j : Nat) := 2*R*recp (j+1)

variable {R t : Rat}

theorem step_nn (p : 0 < R) (j : Nat) : 0 ≤ stepSize R j :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt p))
    (Rat.le_of_lt (positive _ (Nat.succ_pos _)))

theorem endpt (R : Rat) (j : Nat) : point (-R) (stepSize R j) (j+1) = R := by
  have := congrArg (fun v => R*v) (inverse (j+1) (by omega))
  unfold point stepSize;grind

def boxes (p : 0 < R) (a : 0 ≤ t) (b : t ≤ 1) (j : Nat) : Partition R where
  tiles := grid (-R) (stepSize R j) t (j+1)
  covers := by
    intro Y
    have e := coverage (-R) (step_nn p j) t (j+1) Y
    rw [endpt] at e
    simpa only [CubePartition.cube,CubePartition.origin,CubePartition.band,
      Rat.zero_add,show ∀ z : Rat, 0-z = -z by intro;grind] using e
  valid := by
    intro x hx
    obtain ⟨i,l,k,u,v,w,rfl⟩ := each hx
    exact ⟨valid (step_nn p j) a b (endpt R j) u,valid (step_nn p j) a b (endpt R j) v,
      valid (step_nn p j) a b (endpt R j) w⟩

theorem enough (p : 0 < R) (a : 0 ≤ t) (b : t ≤ 1) (j : Nat) :
    Fine (boxes p a b j) (stepSize R j) := by
  intro x hx
  obtain ⟨i,l,k,_,_,_,rfl⟩ := each hx
  simp only [tile,edge _ (step_nn p j),Rat.le_refl,and_self]

theorem shrink (p : 0 < R) (a : 0 ≤ t) (b : t ≤ 1) :
    Shrinks (boxes p a b) := by
  intro n
  refine ⟨2*den n,fun j hj => ?_⟩
  have v := Harmonic.decreasing (show 0 < 2*den n by have := pos n;omega)
    (show 2*den n ≤ j+1 by omega)
  have k := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt p)
  have u := congrArg (fun v => R*v) (IntegralLog.half (den n) (pos n))
  have m : stepSize R j ≤ rad R n := by unfold stepSize rad;grind
  intro x hx
  have := enough p a b j x hx
  grind

theorem all_tags (w : Weights) (x : Scales) (a : 0 ≤ t) (b : t ≤ 1)
    {k : Nat → Nat} (h : Advances k) (u : Vec Int) :
    SameLimit (CubeRiemann.integral w x (boxes w.r a b) k u) (weight w x u) :=
  CubeRiemann.identify w x (shrink w.r a b) h u

#print axioms endpt
#print axioms enough
#print axioms shrink
#print axioms all_tags
end Egyptian.CubeRegular
