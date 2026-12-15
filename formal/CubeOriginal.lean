import CubeApprox
import CubeReal
import CubeTagged

namespace Egyptian.CubeOriginal
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeTagged (Partition Fine rad loss total)
open Egyptian.CubePoint (quad)
open Egyptian.CubeReal (Scales zed weight)
open Egyptian.CubeApprox (Data weights)
open Egyptian.CubeIntegral (volume)
open Egyptian.Orbit (Vec)

def samples (a : Data) (P : Partition a.R) (z : Col) (j : Nat) :=
  total P (fun Y => a.phi Y j*(1/Y.det)*a.psi (solve Y z) j)

theorem table (a : Data) (P : Partition a.R) (z : Col) :
    SameLimit (fun k => total P (kernel (weights a) z k)) (samples a P z) := by
  unfold samples total CubeInterval.sum
  apply Low.same_sum
  intro t _
  exact same_mul (same_self (cauchy_constant _)) (CubeApprox.kernel_limit a z t.tag)

def original (a : Data) (x : Scales) (P : Partition a.R) (u : Vec Int) (n i : Nat) :=
  x.B n * samples a P (zed x u n) i

def error (w : Weights) := loss w+2*(volume w*budget w)

theorem compare (w : Weights) (z : Col) (P : Partition w.R) {j k n : Nat}
    (f : Fine P (rad w.R j)) (h : j ≤ k) (g : j ≤ n) :
    Near (total P (kernel w z k)) (quad w z n) (error w*recp (den j)) := by
  have a := CubeTagged.estimate w z P f h
  have b := CubeRate.rest (Rat.mul_nonneg (CubeIntegral.volume_nn w) (budget_nn w))
    (CubeScale.geo_quad w z) g
  unfold error
  unfold Near at a b ⊢
  grind

theorem bounded (x : Scales) : ∃ H : Rat, ∃ r, ∀ n, r ≤ n → Near (x.B n) 0 H := by
  obtain ⟨r,h⟩ := (same_self x.b).2.2 1
  refine ⟨Critical.magnitude (x.B r)+1,r,fun n hn => ?_⟩
  have a := h n r hn (Nat.le_refl _)
  have v := Critical.mag (x.B r)
  unfold Near at a ⊢;grind

theorem thirds {A B C E : Rat} {d : Nat}
    (s : Near (↑(3*d)*A) (↑(3*d)*B) 1)
    (l : Near (↑(3*d)*A) (↑(3*d)*C) 1)
    (y : Near (↑(3*d)*C) (↑(3*d)*E) 1) :
    Near (↑d*B) (↑d*E) 1 := by
  rw [Rat.natCast_mul] at s l y
  unfold Near at *;grind

theorem criterion (a : Data) (x : Scales) (u : Vec Int) (d : Nat) :
    ∃ N, ∀ P : Partition a.R, Fine P (rad a.R N) →
      ∀ n m : Nat, N ≤ n → N ≤ m → ∃ j, ∀ i, j ≤ i →
        Near (↑d*original a x P u n i) (↑d*weight (weights a) x u m) 1 := by
  let w := weights a
  obtain ⟨H,r,b⟩ := bounded x
  obtain ⟨q,c⟩ := (same_self (CubeReal.real_limit w x u)).2.2 (3*d)
  let D := 3*d
  let t := ((↑D:Rat)*(H*error w)).ceil.toNat
  let N := r+q+t
  refine ⟨N,fun P f n m hn hm => ?_⟩
  have v := same_mul (same_self (cauchy_constant (x.B n))) (table a P (zed x u n))
  obtain ⟨j,eq⟩ := v.2.2 D
  refine ⟨j,fun i hi => ?_⟩
  have s := eq (N+j) i (by omega) hi
  have e := compare w (zed x u n) P (j:=N) f (Nat.le_add_right N j) hn
  have l' := mul (b n (by unfold N at hn;omega)) e
  rw [← Rat.mul_assoc H] at l'
  have l := CubeContinuity.times (d:=D) l' (show t ≤ N by unfold N;omega)
  have y := c n m (by unfold N at hn;omega) (by unfold N at hm;omega)
  have k : x.B n * quad w (zed x u n) n = weight w x u n := by
    unfold weight quad CubeIntegral.integral zed;rw [Rat.mul_assoc]
  rw [k] at l
  change Near (↑D*(x.B n*total P (kernel w (zed x u n) (N+j))))
    (↑D*original a x P u n i) 1 at s
  change Near (↑d*original a x P u n i) (↑d*weight w x u m) 1
  exact thirds s l y

#print axioms table
#print axioms compare
#print axioms criterion
end Egyptian.CubeOriginal
