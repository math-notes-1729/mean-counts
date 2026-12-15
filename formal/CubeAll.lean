import CubePaper
import CubeTotal

namespace Egyptian.CubeAll
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeScale (Seq)
open Egyptian.CubeReal (Scales Equal weight)
open Egyptian.CubePoint (reverse Agree)
open Egyptian.CubeFloor (Floor ratio cutoff_exists)
open Egyptian.CubeRadical (Parameters scales Same)
open Egyptian.CubeApprox (Data weights)
open Egyptian.CubeTotal (sumAll stabilization)
open Egyptian.CubeOutputs (all exact_table unique_table)
open Egyptian.CubeCompletion (limitBound Le)
open Egyptian.Orbit (Vec)

variable {l D E : Nat} [NeZero l]

theorem intrinsic {w v : Weights} {x y : Scales} (h : Agree w v) (e : Equal x y)
    (l D : Nat) [NeZero l] : SameLimit (sumAll w x l D) (sumAll v y l D) := by
  obtain ⟨A,p⟩ := stabilization w x l D
  obtain ⟨B,q⟩ := stabilization v y l D
  exact Low.same_trans (p (A+B) (by omega)) (Low.same_trans (CubeReal.real_cost h e l D _)
    (reverse (q (A+B) (by omega))))

theorem independent {a b : Data} {x y : Parameters} (h : CubePaper.Equivalent a b) (e : Same x y)
    (p : Floor (ratio l x.B x.K) D) (q : Floor (ratio l y.B y.K) E) :
    D = E ∧ SameLimit (sumAll (weights a) (scales x) l D) (sumAll (weights b) (scales y) l E) := by
  have z := CubeFloor.floor_same (CubeFloor.ratio_same l x.pk y.pk e.1 e.2.2) p q
  subst E
  exact ⟨rfl,intrinsic (CubePaper.realize h) (CubeRadical.same e) _ _⟩

theorem bound (w : Weights) (x : Parameters) (h : Floor (ratio l x.B x.K) D) :
    CauchyQ (sumAll w (scales x) l D) ∧ CauchyQ (limitBound w (scales x) l D x.K) ∧
    Le (sumAll w (scales x) l D) (limitBound w (scales x) l D x.K) := by
  obtain ⟨m,p⟩ := stabilization w (scales x) l D
  have u := p m (Nat.le_refl _)
  have a := Low.cost_limit l D (all m) (weight w (scales x))
    (fun z _ => CubeReal.real_limit w _ z)
  have b := (CubeCompletion.bound_same w (CubeReal.self (scales x)) l D (same_self x.k)).1
  obtain ⟨_,v⟩ := CubeCompletion.eventually w (scales x) x.pb x.pk h.1
    (all m) (unique_table _) (fun _ t => (exact_table.mp t).1)
  exact ⟨u.1,b,CubeCompletion.via (Low.same_trans a (reverse u)) b v⟩

theorem low_order (a : Data) (x : Parameters) (l : Nat) [NeZero l] :
    ∃ D, Floor (ratio l x.B x.K) D ∧
      CauchyQ (sumAll (weights a) (scales x) l D) ∧
      CauchyQ (limitBound (weights a) (scales x) l D x.K) ∧
      Le (sumAll (weights a) (scales x) l D) (limitBound (weights a) (scales x) l D x.K) := by
  obtain ⟨d,h⟩ := cutoff_exists l x.pk x.b x.k
  exact ⟨d,h,bound _ _ h⟩

theorem characters {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {χ : Low.Family l F} (hχ : Low.ValidThrough χ D)
    (w : Weights) (x : Scales) (n : Nat) :
    Low.fieldCost χ D n (all n) (fun u => weight w x u n) =
      Low.evalQ F (sumAll w x l D n) :=
  Low.cost_identification hχ n (all n) (fun _ t => (exact_table.mp t).1) _

#print axioms independent
#print axioms bound
#print axioms low_order
#print axioms characters
end Egyptian.CubeAll
