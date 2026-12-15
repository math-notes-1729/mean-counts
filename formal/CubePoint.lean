import CubeIntegral
import CubeRate

namespace Egyptian.CubePoint
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeRate
open Egyptian.CubeIntegral (volume integral output)
open Egyptian.Orbit (Vec)

def Agree (w v : Weights) : Prop :=
  (∀ Y, SameLimit (fun n => w.phi n Y) (fun n => v.phi n Y)) ∧
  (∀ x, SameLimit (fun n => w.psi n x) (fun n => v.psi n x))

theorem fixed (w : Weights) (z : Col) (Y : Mat) :
    Geo (fun n => kernel w z n Y) (budget w) := by
  intro n
  apply jump
  have := Rat.mul_nonneg (Rat.le_of_lt w.r) (Rat.le_of_lt (positive _ (pos n)))
  unfold Box Near sub;grind

variable {w v : Weights}

theorem uniform (s : Agree w v) (n : Nat) (z : Col) (Y : Mat) :
    Near (kernel w z n Y) (kernel v z n Y) (2*(budget w+budget v)*recp (den n)) :=
  point (budget_nn w) (budget_nn v) (fixed w z Y) (fixed v z Y)
    (same_mul (same_mul (s.1 Y) (same_self (cauchy_constant _))) (s.2 (solve Y z))) n

theorem compare {f g : Test} {R : Rat} (n : Nat) (b : Nat → Rat)
    (h : ∀ k Y, Near (f k Y) (g k Y) (b k)) :
    Near (result R f n) (result R g n) (b n) := by
  have x := monotone R f g n b (fun k Y => (h k Y).1) 0 ⟨0,0,0⟩
  have y := monotone R g f n b (fun k Y => (h k Y).2) 0 ⟨0,0,0⟩
  rw [Nat.zero_add] at x y
  exact ⟨x,y⟩

def quad (w : Weights) (z : Col) (j : Nat) :=
  volume w * result w.R (kernel w z) j

theorem quad_limit (w : Weights) (z : Col) : CauchyQ (quad w z) :=
  (same_mul (same_self (cauchy_constant _))
    (same_self (convergent (budget_nn w) (stable w z)))).1

theorem same_box (s : Agree w v) (e : w.R = v.R) (z : Col) :
    SameLimit (quad w z) (quad v z) := by
  unfold quad volume
  rw [e]
  apply same_mul (same_self (cauchy_constant _))
  refine diagonal (a:=2*(budget w+budget v)) ?_ ?_ ?_
  · rw [← e];exact convergent (budget_nn w) (stable w _)
  · exact convergent (budget_nn v) (stable v _)
  · exact fun n => compare n _ (fun k Y => uniform s k z Y)

theorem reverse {f g : Nat → Rat} (h : SameLimit f g) : SameLimit g f := by
  refine ⟨h.2.1,h.1,fun d => ?_⟩
  obtain ⟨r,p⟩ := h.2.2 d
  exact ⟨r,fun m n a b => ⟨(p n m b a).2,(p n m b a).1⟩⟩

theorem costs {I J : Vec Int → Nat → Rat} (l D : Nat) [NeZero l] (s : List (Vec Int))
    (h : ∀ u ∈ s, SameLimit (I u) (J u)) :
    SameLimit (fun n => Low.paperCost l D n s (fun u => I u n))
      (fun n => Low.paperCost l D n s (fun u => J u n)) := by
  unfold Low.paperCost
  apply Low.same_sum
  intro u hu
  apply Low.same_sum
  intro z _
  apply Low.same_square
  apply Low.same_sub
  · exact same_mul (same_self (cauchy_constant _)) (h u hu)
  · simp only [Low.paper_value]
    exact same_mul (same_mul (same_self (cauchy_constant (Low.mainFactor z.1 z.2 u)))
      (same_self (Low.corrected_limit l).2.1)) (h u hu)

#print axioms uniform
#print axioms same_box
#print axioms costs
end Egyptian.CubePoint
