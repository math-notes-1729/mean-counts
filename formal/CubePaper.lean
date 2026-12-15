import CubeApprox
import CubeCompletion
import CubeRadical

namespace Egyptian.CubePaper
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeReal Egyptian.CubeScale Egyptian.CubeFloor Egyptian.CubeRadical
open Egyptian.CubeApprox (Data weights matrix_limit column_limit)
open Egyptian.CubePoint (Agree reverse)
open Egyptian.CubeCompletion (Le limitBound)
open Egyptian.Orbit (Vec)

def Equivalent (a b : Data) :=
  (∀ Y, SameLimit (a.phi Y) (b.phi Y)) ∧ (∀ v, SameLimit (a.psi v) (b.psi v))

theorem realize {a b : Data} (h : Equivalent a b) : Agree (weights a) (weights b) :=
  ⟨fun Y => Low.same_trans (matrix_limit a Y)
      (Low.same_trans (h.1 Y) (reverse (matrix_limit b Y))),
    fun v => Low.same_trans (column_limit a v)
      (Low.same_trans (h.2 v) (reverse (column_limit b v)))⟩

variable {l D E : Nat} [NeZero l]

theorem invariant {a b : Data} {x y : Parameters} (h : Equivalent a b) (q : Same x y)
    (m : Floor (ratio l x.B x.K) D) (n : Floor (ratio l y.B y.K) E) (s : List (Vec Int)) :
    D=E ∧ (∀ u, SameLimit (weight (weights a) (scales x) u) (weight (weights b) (scales y) u)) ∧
    SameLimit (CubeReal.price (weights a) (scales x) l D s)
      (CubeReal.price (weights b) (scales y) l E s) := by
  have e := floor_same (ratio_same l x.pk y.pk q.1 q.2.2) m n
  subst E
  exact ⟨rfl,real_unique (realize h) (same q),real_cost (realize h) (same q) l D s⟩

theorem low_order (a : Data) (x : Parameters) (l : Nat) [NeZero l]
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u) :
    ∃ D, Floor (ratio l x.B x.K) D ∧
      CauchyQ (CubeReal.price (weights a) (scales x) l D s) ∧
      CauchyQ (limitBound (weights a) (scales x) l D x.K) ∧
      Le (CubeReal.price (weights a) (scales x) l D s)
        (limitBound (weights a) (scales x) l D x.K) := by
  obtain ⟨d,h⟩ := cutoff_exists l x.pk x.b x.k
  exact ⟨d,h,CubeCompletion.real_order (weights a) (scales x) x.pb x.pk x.k h s nd p⟩

theorem via_characters {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {χ : Low.Family l F} (hχ : Low.ValidThrough χ D)
    (a : Data) (x : Parameters) (m : Floor (ratio l x.B x.K) D)
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u) :
    (∀ n, Low.fieldCost χ D n s (fun u => weight (weights a) (scales x) u n) =
      Low.evalQ F (CubeReal.price (weights a) (scales x) l D s n)) ∧
    CauchyQ (CubeReal.price (weights a) (scales x) l D s) ∧
    CauchyQ (limitBound (weights a) (scales x) l D x.K) ∧
    Le (CubeReal.price (weights a) (scales x) l D s)
      (limitBound (weights a) (scales x) l D x.K) :=
  CubeCompletion.complete hχ (weights a) (scales x) x.pb x.pk x.k m s nd p

#print axioms realize
#print axioms invariant
#print axioms low_order
#print axioms via_characters
end Egyptian.CubePaper
