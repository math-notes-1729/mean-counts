import CubeJacobian
import CubeOriginal
import CubeOutputs

namespace Egyptian.CubePhysicalLimit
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
open Egyptian.CubePull (Division pull Mesh)
open Egyptian.CubeJacobian (a c box apos cpos sumPhys)
open Egyptian.CubeTagged (rad)
open Egyptian.Harmonic (posmul)
open Egyptian.Orbit (Vec)

theorem lower (x : Scales) (p : Away x.B) : Away (fun n => a (x.rho n) (x.B n)) := by
  obtain ⟨b,u,j,h⟩ := p
  obtain ⟨r,v,k,s⟩ := x.pos
  obtain ⟨M,m,q⟩ := CubeOutputs.upper (same_mul (same_self x.r) (same_self x.r)).1
  have w (n) (hn : k ≤ n) : 0 < x.rho n := by have := s n hn;grind
  have pos : 0 < M := by
    have y := w (m+k) (by omega)
    have z := posmul y y
    have := q (m+k) (by omega)
    grind
  have pb : 0 < b/M := by rw [Rat.div_def];exact posmul u (Rat.inv_pos.mpr pos)
  refine ⟨b/M,pb,j+k+m,fun n hn => ?_⟩
  have t := w n (by omega)
  have z := posmul t t
  have e := Rat.mul_le_mul_of_nonneg_left (q n (by omega)) (Rat.le_of_lt pb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at e
  apply Rat.le_of_mul_le_mul_right _ z
  unfold a;rw [Rat.div_mul_cancel (Rat.ne_of_gt z)]
  exact Rat.le_trans e (h n (by omega))

theorem away3 (x : Scales) (p : Away x.B) :
    ∃ r : Rat, 0 < r ∧ ∃ J, ∀ n, J ≤ n →
      0 < x.rho n ∧ 0 < x.T n ∧ r ≤ a (x.rho n) (x.B n) ∧ r ≤ x.B n ∧
      r ≤ c (x.rho n) (x.B n) := by
  obtain ⟨u,pu,i,f⟩ := lower x p
  obtain ⟨v,pv,j,g⟩ := p
  obtain ⟨r,pr,k,h⟩ := x.pos
  obtain ⟨l,t⟩ := x.unit
  let m := v*(r*r)
  have pm : 0 < m := posmul pv (posmul pr pr)
  refine ⟨min u (min v m),by simp only [Rat.min_def];grind,i+j+k+l,fun n hn => ?_⟩
  have b := g n (by omega)
  have y := h n (by omega)
  have z := t n (by omega)
  have d := f n (by omega)
  have py : 0 < x.rho n := by grind
  have pt : 0 < x.T n := by
    apply Rat.not_le.mp;intro e
    have := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ x.B n by grind)
    grind
  have r2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right y (Rat.le_of_lt pr))
    (Rat.mul_le_mul_of_nonneg_left y (Rat.le_of_lt py))
  have cv : m ≤ c (x.rho n) (x.B n) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (posmul pr pr)))
      (Rat.mul_le_mul_of_nonneg_left r2 (by grind))
  simp only [Rat.min_def];grind

def Riemann (w : Data) (x : Scales) (u : Vec Int) (I : Seq) : Prop :=
  CauchyQ I ∧ ∀ d : Nat, ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n m : Nat, N ≤ n → N ≤ m →
    ∀ Q : Division (box w.R (x.rho n) (x.B n)), Mesh Q δ → ∃ j, ∀ i, j ≤ i →
      Near (↑d*sumPhys Q.cells (fun Y => w.phi Y i) (fun v => w.psi v i)
        (x.B n) (x.T n) (x.rho n) u) (↑d*I m) 1

theorem physical (w : Data) (x : Scales) (p : Away x.B) (u : Vec Int) :
    Riemann w x u (weight (weights w) x u) := by
  refine ⟨CubeReal.real_limit _ _ _,fun d => ?_⟩
  obtain ⟨j,h⟩ := CubeOriginal.criterion w x u d
  obtain ⟨r,s,k,g⟩ := away3 x p
  have e : 0 < rad w.R j := posmul w.r (positive _ (pos _))
  refine ⟨r*rad w.R j,posmul s e,k+j,fun n m hn hm Q mesh => ?_⟩
  obtain ⟨pr,pt,l,b,t⟩ := g n (by omega)
  have pb : 0 < x.B n := by grind
  have y := CubePull.fine (apos pb pr) pb (cpos pb pr) Q mesh
    (Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt e))
    (Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt e))
    (Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt e))
  obtain ⟨a,v⟩ := h _ y n m (by omega) (by omega)
  refine ⟨a,fun i hi => ?_⟩
  rw [CubeJacobian.exact_sum pb pt pr]
  exact v i hi

#print axioms lower
#print axioms away3
#print axioms physical
end Egyptian.CubePhysicalLimit
