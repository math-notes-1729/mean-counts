import CubeAll
import CubeIdentity

namespace Egyptian.CubeConclusion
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
open Egyptian.CubeFloor (Floor ratio)
open Egyptian.CubeRadical (Parameters scales)
open Egyptian.CubePhysicalLimit (Riemann physical)
open Egyptian.CubeOutputs (all exact_table)
open Egyptian.CubePoint (reverse)
open Egyptian.CubeTotal (sumAll stabilization)
open Egyptian.CubeCompletion (Le limitBound)
open Egyptian.Orbit (Vec)

/-- The inner limit is taken at a fixed finite set of primitive outputs.
The resulting values are constant once the set contains the full support. -/
def Full (w : Data) (x : Scales) (l D : Nat) [NeZero l] (g : Seq) :=
  ∀ I : Vec Int → Seq, (∀ u, Riemann w x u (I u)) →
    ∃ A, ∀ M, A ≤ M → SameLimit g
      (fun n => Low.paperCost l D n (all M) (fun u => I u n))

theorem all_representatives (w : Data) (x : Scales) (p : Away x.B) (l D : Nat) [NeZero l] :
    Full w x l D (sumAll (weights w) x l D) := by
  intro I h
  obtain ⟨A,r⟩ := stabilization (weights w) x l D
  refine ⟨A,fun M m => Low.same_trans (r M m) ?_⟩
  exact CubePoint.costs l D (all M) (fun u _ => CubeIdentity.unique p (physical w x p u) (h u))

theorem full_unique {w : Data} {x : Scales} {f g : Seq} {l D : Nat} [NeZero l]
    (p : Away x.B) (a : Full w x l D f) (b : Full w x l D g) :
    SameLimit f g := by
  obtain ⟨A,v⟩ := a _ (physical w x p)
  obtain ⟨B,u⟩ := b _ (physical w x p)
  exact Low.same_trans (v (A+B) (by omega)) (reverse (u (A+B) (by omega)))

theorem change {f g b : Seq} (s : SameLimit f g) (p : Le f b) : Le g b := by
  intro d
  obtain ⟨j,h⟩ := s.2.2 (2*d)
  obtain ⟨k,t⟩ := p (2*d)
  refine ⟨j+k,fun n hn => ?_⟩
  have u := (h n n (by omega) (by omega)).2
  have v := t n (by omega)
  rw [Rat.natCast_mul] at u v
  grind

/-- All primitive outputs and all classes. Only the error made when
completing the truncated low-order coefficient is included. -/
theorem low_order (w : Data) (x : Parameters) (l : Nat) [NeZero l] :
    (∀ u, ∃ f : Seq, Riemann w (scales x) u f ∧
      ∀ g, Riemann w (scales x) u g → SameLimit f g) ∧
    ∃ D, Floor (ratio l x.B x.K) D ∧
      CauchyQ (limitBound (weights w) (scales x) l D x.K) ∧
      (∃ g, Full w (scales x) l D g) ∧
      ∀ g, Full w (scales x) l D g →
        CauchyQ g ∧ Le g (limitBound (weights w) (scales x) l D x.K) := by
  obtain ⟨D,h,_,b,c⟩ := CubeAll.low_order w x l
  have r := all_representatives w (scales x) x.pb l D
  refine ⟨CubeIdentity.exists_unique w (scales x) x.pb,D,h,b,⟨_,r⟩,fun g v => ?_⟩
  have e := full_unique x.pb r v
  exact ⟨e.2.1,change e c⟩

theorem invariant {w v : Data} {x y : Parameters} {l D E : Nat} [NeZero l] {f g : Seq}
    (s : CubePaper.Equivalent w v) (h : CubeRadical.Same x y)
    (r : Floor (ratio l x.B x.K) D) (t : Floor (ratio l y.B y.K) E)
    (p : Full w (scales x) l D f) (q : Full v (scales y) l E g) :
    D = E ∧ SameLimit f g := by
  have a := full_unique x.pb p (all_representatives w (scales x) x.pb l D)
  have b := full_unique y.pb (all_representatives v (scales y) y.pb l E) q
  obtain ⟨e,u⟩ := CubeAll.independent s h r t
  exact ⟨e,Low.same_trans a (Low.same_trans u b)⟩

#print axioms all_representatives
#print axioms full_unique
#print axioms low_order
#print axioms invariant
end Egyptian.CubeConclusion
