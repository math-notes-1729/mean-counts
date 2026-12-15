import CubeMotion

namespace Egyptian.CubeContinuity
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeRate Egyptian.CubePoint Egyptian.CubeMotion

def Cross (f g : Nat → Rat) :=
  ∀ d : Nat, ∃ R, ∀ m n : Nat, R ≤ m → R ≤ n → Near (↑d*f m) (↑d*g n) 1

theorem cross_same {f g : Nat → Rat} (x : Cross f f) (y : Cross g g) (z : Cross f g) :
    SameLimit f g := by
  have w (q : Nat → Rat) (p : Cross q q) : CauchyQ q := by
    intro d
    obtain ⟨r,a⟩ := p d
    refine ⟨r,fun m n u v => ?_⟩
    have := (a m n u v).1
    grind
  exact ⟨w f x,w g y,z⟩

theorem dyadic {f g : Nat → Rat} (s : SameLimit f g) (k : Nat) :
    ∃ R, ∀ m n : Nat, R ≤ m → R ≤ n → Near (f m) (g n) (recp (den k)) := by
  obtain ⟨r,a⟩ := s.2.2 (den k)
  refine ⟨r,fun m n u v => ?_⟩
  have x := ClassError.scale (Rat.le_of_lt (positive _ (pos k))) (a m n u v)
  rwa [← Rat.mul_assoc,← Rat.mul_assoc,inverse _ (pos k),Rat.one_mul,Rat.one_mul,Rat.mul_one] at x

theorem times {x y c : Rat} {d n : Nat} (h : Near x y (c*recp (den n)))
    (k : ((↑d:Rat)*c).ceil.toNat ≤ n) : Near (↑d*x) (↑d*y) 1 := by
  have t := ClassError.scale (Rat.natCast_nonneg (a:=d)) h
  have := small _ k
  unfold Near at *;grind

def Related (u v : Nat → Col) :=
  SameLimit (fun n => (u n).i) (fun n => (v n).i) ∧
  SameLimit (fun n => (u n).j) (fun n => (v n).j)

def moving (w : Weights) (z : Nat → Col) (n : Nat) := quad w (z n) n

theorem track (w : Weights) {u v : Nat → Col} (s : Related u v) :
    Cross (moving w u) (moving w v) := by
  intro d
  let k := ((↑d:Rat)*modulus w).ceil.toNat
  obtain ⟨a,x⟩ := dyadic s.1 k
  obtain ⟨b,y⟩ := dyadic s.2 k
  refine ⟨k+a+b,fun i j p q => ?_⟩
  have h : Close (u i) (v j) (recp (den k)) :=
    ⟨x i j (by omega) (by omega),y i j (by omega) (by omega)⟩
  exact times (joint w (by omega) (by omega) h) (Nat.le_refl k)

theorem moving_same (w : Weights) {u v : Nat → Col} (s : Related u v) :
    SameLimit (moving w u) (moving w v) :=
  cross_same (track w ⟨same_self s.1.1,same_self s.2.1⟩)
    (track w ⟨same_self s.1.2.1,same_self s.2.2.1⟩) (track w s)

#print axioms dyadic
#print axioms track
#print axioms moving_same
end Egyptian.CubeContinuity
