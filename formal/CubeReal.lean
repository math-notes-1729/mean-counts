import CubeScale

namespace Egyptian.CubeReal
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubePoint Egyptian.CubeContinuity Egyptian.CubeScale
open Egyptian.CubeIntegral (volume integral output)
open Egyptian.Orbit (Vec)
open Egyptian.CubeRate (Geo rest)

theorem geo_limit {f : Seq} {a : Rat} (p : 0 ≤ a) (s : Geo f a) : CauchyQ f := by
  intro d
  let k := ((↑d:Rat)*(4*a)).ceil.toNat
  refine ⟨k,fun m n u v => ?_⟩
  have x := rest p s u
  have y := rest p s v
  have q : Near (f m) (f n) (4*a*recp (den k)) := by unfold Near at *;grind
  have := (times q (d:=d) (Nat.le_refl k)).1
  grind

theorem reflexive (w : Weights) : Agree w w := by
  constructor
  · intro Y
    apply same_self
    apply geo_limit w.l
    intro n
    simpa only [Rat.add_zero] using w.reg_m n Y Y 0 (by unfold Box sub Near;grind)
  · intro v
    apply same_self
    apply geo_limit w.l
    intro n
    simpa only [Rat.add_zero] using w.reg_v n v v 0 (by unfold Close Near;grind)

structure Scales where
  B : Seq
  T : Seq
  rho : Seq
  b : CauchyQ B
  t : CauchyQ T
  r : CauchyQ rho
  unit : ∃ j, ∀ n, j ≤ n → 1 ≤ B n * T n
  pos : Away rho

def Equal (x y : Scales) := SameLimit x.B y.B ∧ SameLimit x.T y.T ∧ SameLimit x.rho y.rho

theorem self (x : Scales) : Equal x x := ⟨same_self x.b,same_self x.t,same_self x.r⟩

def zed (x : Scales) (u : Vec Int) (n : Nat) := output (x.rho n) (x.B n*x.T n) u
def weight (w : Weights) (x : Scales) (u : Vec Int) (n : Nat) :=
  integral w (x.B n) (x.T n) (x.rho n) u n

theorem zed_same {x y : Scales} (s : Equal x y) (u : Vec Int) :
    Related (zed x u) (zed y u) := by
  have p : Away (fun n => x.B n * x.T n) := ⟨1,by decide,x.unit⟩
  have q : Away (fun n => y.B n * y.T n) := ⟨1,by decide,y.unit⟩
  have h := same_mul s.1 s.2.1
  exact ⟨divide p q (same_mul s.2.2 (same_self (cauchy_constant _))) h,
    divide (product p x.pos) (product q y.pos) (same_self (cauchy_constant _)) (same_mul h s.2.2)⟩

theorem real_unique {w v : Weights} {x y : Scales} (h : Agree w v) (s : Equal x y) (u : Vec Int) :
    SameLimit (weight w x u) (weight v y u) := by
  have a := same_mul s.1 (moving_unique h (zed_same s u))
  unfold weight integral
  simpa only [quad,moving,zed,← Rat.mul_assoc] using a

theorem real_limit (w : Weights) (x : Scales) (u : Vec Int) : CauchyQ (weight w x u) :=
  (real_unique (reflexive w) (self x) u).1

noncomputable def price (w : Weights) (x : Scales) (l D : Nat) [NeZero l]
    (xs : List (Vec Int)) (n : Nat) :=
  Low.paperCost l D n xs (fun u => weight w x u n)

theorem real_cost {w v : Weights} {x y : Scales} (h : Agree w v) (s : Equal x y)
    (l D : Nat) [NeZero l] (xs : List (Vec Int)) :
    SameLimit (price w x l D xs) (price v y l D xs) :=
  costs l D xs (fun u _ => real_unique h s u)

#print axioms reflexive
#print axioms real_unique
#print axioms real_limit
#print axioms real_cost
end Egyptian.CubeReal
