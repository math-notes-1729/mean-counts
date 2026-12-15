import CubeFinite
import CubeFloor
import CubeReal

namespace Egyptian.CubeCompletion
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubePoint Egyptian.CubeScale Egyptian.CubeFloor Egyptian.CubeReal
open Egyptian.CubeRound (upper factor)
open Egyptian.Orbit (Vec)
open Egyptian.Harmonic (posmul)

def limitBound (w : Weights) (x : Scales) (l D : Nat) (K : Seq) : Seq :=
  fun n => upper w l D (x.B n) (x.T n) (K n)

theorem bound_same (w : Weights) {x y : Scales} (s : Equal x y) (l D : Nat) {K K' : Seq}
    (h : SameLimit K K') :
    SameLimit (limitBound w x l D K) (limitBound w y l D K') := by
  have b : SameLimit (fun n => x.B n ^ 3) (fun n => y.B n ^ 3) := by
    simpa only [show ∀ z : Rat, z^2*z=z^3 by intro;grind] using same_mul (Low.same_square s.1) s.1
  exact same_mul (same_mul (same_mul (same_mul (same_self (cauchy_constant _)) h)
    b) (Low.same_square s.2.1)) (same_self (cauchy_constant _))

def Le (f g : Seq) := ∀ d : Nat, ∃ j, ∀ n, j ≤ n → (↑d:Rat)*(f n-g n) ≤ 1

theorem via {f g b : Seq} (s : SameLimit f g) (c : CauchyQ b) {j : Nat}
    (h : ∀ n, j ≤ n → f n ≤ b n) : Le g b := by
  have a := Low.transfer_bound (J:=j) (b:=0) (Low.same_sub s (same_self c))
    (fun n hn => by have := h n hn;grind)
  unfold Le
  simpa only [show ∀ x : Rat, x-0=x by intro;grind] using a

variable {l D : Nat} [NeZero l]

theorem eventually (w : Weights) (x : Scales) {K : Seq}
    (pb : Away x.B) (pk : Away K) (h : Below (ratio l x.B K) D)
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u) :
    ∃ j, ∀ n, j ≤ n →
      Low.totalCost l D n s (fun u => weight w x u n) ≤ limitBound w x l D K n := by
  obtain ⟨b,qb,i,u⟩ := pb
  obtain ⟨k,qk,j,v⟩ := pk
  obtain ⟨r,qr,a,t⟩ := x.pos
  obtain ⟨c,qc,m,f⟩ := h
  obtain ⟨e,unit⟩ := x.unit
  refine ⟨i+j+a+m+e+l+D,fun n hn => ?_⟩
  have b' := u n (by omega)
  have k' := v n (by omega)
  have r' := t n (by omega)
  have d := f n (by omega)
  have pos : 0 < K n*↑l := posmul (by grind) (Rat.natCast_pos.mpr (Nat.pos_of_neZero l))
  have hi : x.B n/(K n*↑l) < ↑D+1 := by unfold ratio Low.radius at d;grind
  exact CubeFinite.finite w s nd p (by omega) (by omega) (by grind) (by grind)
    (by grind) (unit n (by omega)) (Rat.le_of_lt ((Rat.div_lt_iff pos).mp hi))

theorem real_order (w : Weights) (x : Scales) {K : Seq}
    (pb : Away x.B) (pk : Away K) (ck : CauchyQ K) (h : Floor (ratio l x.B K) D)
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u) :
    CauchyQ (CubeReal.price w x l D s) ∧ CauchyQ (limitBound w x l D K) ∧
    Le (CubeReal.price w x l D s) (limitBound w x l D K) := by
  obtain ⟨j,a⟩ := eventually w x pb pk h.1 s nd p
  have t := Low.cost_limit l D s (weight w x) (fun u _ => real_limit w x u)
  have c := (bound_same w (self x) l D (same_self ck)).1
  exact ⟨t.2.1,c,via t c a⟩

theorem complete {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {χ : Low.Family l F} (hχ : Low.ValidThrough χ D)
    (w : Weights) (x : Scales) {K : Seq}
    (pb : Away x.B) (pk : Away K) (ck : CauchyQ K) (h : Floor (ratio l x.B K) D)
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u) :
    (∀ n, Low.fieldCost χ D n s (fun u => weight w x u n) =
      Low.evalQ F (CubeReal.price w x l D s n)) ∧
    CauchyQ (CubeReal.price w x l D s) ∧ CauchyQ (limitBound w x l D K) ∧
    Le (CubeReal.price w x l D s) (limitBound w x l D K) :=
  ⟨fun n => Low.cost_identification hχ n s p _,real_order w x pb pk ck h s nd p⟩

#print axioms bound_same
#print axioms eventually
#print axioms real_order
#print axioms complete
end Egyptian.CubeCompletion
