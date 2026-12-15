import CubeScale
import CutThreshold

namespace Egyptian.CubeFloor
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeRate Egyptian.CubePoint Egyptian.CubeScale
open Egyptian.Harmonic (posmul)

def Below (f : Seq) (D : Nat) := Away (fun n => (↑D+1) - f n)
def Floor (f : Seq) (D : Nat) := Below f D ∧ ∀ d, Below f d → D ≤ d

theorem away_const (a : Rat) (p : 0 < a) : Away (fun _ => a) :=
  ⟨a,p,0,fun _ _ => Rat.le_refl⟩

theorem away_same {f g : Seq} (s : SameLimit f g) (h : Away f) : Away g := by
  obtain ⟨c,p,j,a⟩ := h
  let d := (2/c).ceil.toNat
  obtain ⟨r,q⟩ := s.2.2 d
  have k := Rat.mul_le_mul_of_nonneg_right (ceiling (2/c)) (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at k
  change 2 ≤ (↑d:Rat)*c at k
  refine ⟨c/2,by grind,j+r,fun n hn => ?_⟩
  have u := (q n n (by omega) (by omega)).1
  have v := Rat.mul_le_mul_of_nonneg_left (a n (by omega)) (Rat.natCast_nonneg (a:=d))
  by_cases y : g n < c/2
  · have pos : 0 < (↑d:Rat) := by
      have t := Rat.natCast_nonneg (a:=d)
      have s' : (↑d:Rat) ≠ 0 := by intro w;rw [w] at k;grind
      grind
    have b' := Rat.mul_lt_mul_of_pos_left y pos
    grind
  · grind

theorem exists_floor {f : Seq} (s : CauchyQ f) : ∃ D, Floor f D := by
  obtain ⟨j,h⟩ := s 1
  let D := (f j+1).ceil.toNat
  have a : Below f D := by
    refine ⟨1,by decide,j,fun n hn => ?_⟩
    have := h n j hn (Nat.le_refl j)
    have : f j+1 ≤ (↑D:Rat) := ceiling _
    grind
  exact DyadicCut.least (p:=Below f) a

theorem below_iff {f : Seq} {D d : Nat} (h : Floor f D) : Below f d ↔ D ≤ d := by
  refine ⟨h.2 d,fun e => ?_⟩
  obtain ⟨c,p,j,v⟩ := h.1
  refine ⟨c,p,j,fun n hn => ?_⟩
  have := v n hn
  have := Rat.natCast_le_natCast.mpr e
  grind

theorem below_same {f g : Seq} {D : Nat} (s : SameLimit f g) (h : Below f D) :
    Below g D :=
  away_same (Low.same_sub (same_self (cauchy_constant (↑D+1))) s) h

theorem floor_same {f g : Seq} {D E : Nat} (s : SameLimit f g) (p : Floor f D) (q : Floor g E) :
    D=E :=
  Nat.le_antisymm (p.2 _ (below_same (reverse s) q.1)) (q.2 _ (below_same s p.1))

theorem rational (x : Rat) : Floor (fun _ => x) (Low.cutoff x) := by
  have a (d : Nat) : Low.cutoff x ≤ d ↔ x < ↑d+1 := by
    have t := Low.cutoff_spec (R:=x) (n:=d+1) (by omega)
    rw [Rat.natCast_add] at t
    constructor
    · intro v
      have u : ¬ ((↑d:Rat) + ↑(1:Nat) ≤ x) := fun w => by have := t.mpr w;omega
      grind
    · intro v
      have u : ¬ d+1 ≤ Low.cutoff x := fun w => by have := t.mp w;grind
      omega
  refine ⟨away_const _ (by have := (a _).mp (Nat.le_refl _);grind),fun d h => ?_⟩
  obtain ⟨c,p,j,b⟩ := h
  have := b j (Nat.le_refl _)
  exact (a d).mpr (by grind)

def ratio (l : Nat) (B K : Seq) := fun n => Low.radius l (B n) (K n)

theorem ratio_same (l : Nat) [NeZero l] {B B' K K' : Seq}
    (p : Away K) (q : Away K') (a : SameLimit B B') (b : SameLimit K K') :
    SameLimit (ratio l B K) (ratio l B' K') := by
  have t := away_const (↑l:Rat) (Rat.natCast_pos.mpr (Nat.pos_of_neZero _))
  exact divide (product p t) (product q t) a (same_mul b (same_self (cauchy_constant _)))

theorem cutoff_exists (l : Nat) [NeZero l] {B K : Seq}
    (p : Away K) (a : CauchyQ B) (b : CauchyQ K) :
    ∃ D, Floor (ratio l B K) D :=
  exists_floor (ratio_same l p p (same_self a) (same_self b)).1

#print axioms exists_floor
#print axioms floor_same
#print axioms rational
#print axioms cutoff_exists
end Egyptian.CubeFloor
