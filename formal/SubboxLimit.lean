import CutBox

/-! The family of rational main terms used for arbitrary subboxes. -/
namespace Egyptian.DyadicCut
open Egyptian.Harmonic Egyptian.ClassError Egyptian.BoxLoss
set_option maxHeartbeats 2200000
variable {A D F c m j t b r : Nat}

theorem rate_gap (pc : 0 < c) (h : m ≤ c) (pb : 0 < b) (le : b ≤ r) :
    Near (rate m c r) (rate m c b) (recp b) := by
  have p := Rat.le_of_lt (positive c pc)
  have a := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) p
  have u := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h) p
  rw [inverse _ pc] at u
  have e := PrimeCut.tail 1 pb le
  have t := positive r (by omega)
  have v := positive b pb
  have g : Near (PrimeCut.product 1 r) (PrimeCut.product 1 b) (recp b) :=
    by unfold Near;grind
  have z := scaled g a (show (↑m:Rat)*recp c ≤ 1 by grind)
  rwa [Rat.one_mul] at z

theorem simple_volume (x : Span A) (y : Span D) (z : Span F) (pf : 0 < F) (le : j ≤ t) :
    Near (volume x y z t) (volume x y z j) ((↑(2*A*D+A+D):Rat)*recp (2^j)) := by
  have d := decreasing (Nat.pow_pos (show 0 < 2 by decide)) (Nat.le_mul_of_pos_left (2^j) pf)
  have u := Rat.mul_le_mul_of_nonneg_left d (Rat.mul_nonneg
    (Rat.natCast_nonneg (a:=A)) (Rat.natCast_nonneg (a:=D)))
  apply widen (volume_gap x y z pf le)
  simp only [Rat.natCast_add,Rat.natCast_mul]
  grind

theorem main_gap (x : Span A) (y : Span D) (z : Span F)
    (pf : 0 < F) (pc : 0 < c) (h : m ≤ c)
    (pb : 0 < b) (le : b ≤ r) (jt : j ≤ t) :
    Near (main x y z m c r t) (main x y z m c b j)
      (↑(2*A*D+A+D)*recp (2^j) + ↑A*↑D*recp b) := by
  have e := multiply (rate_gap pc h pb le) (simple_volume x y z pf jt)
    (rate_bounds pc h r) (volume_bounds x y z pf j)
  rwa [Rat.one_mul] at e

def representative (x : Span A) (y : Span D) (z : Span F) (m c i : Nat) :=
  main x y z m c (2*F+i) i

theorem converges (x : Span A) (y : Span D) (z : Span F)
    (pf : 0 < F) (pc : 0 < c) (h : m ≤ c) :
    Enclosures.CauchyQ (representative x y z m c) := by
  let K := 2*A*D+A+D+A*D
  have aux (i l : Nat) (pi : 0 < i) (il : i ≤ l) :
      Near (representative x y z m c l) (representative x y z m c i) (↑K*recp i) := by
    have e := main_gap x y z pf pc h (by omega : 0 < 2*F+i) (Nat.add_le_add_left il (2*F)) il
    have a := Rat.mul_le_mul_of_nonneg_left (decreasing pi (Nat.le_of_lt Nat.lt_two_pow_self))
      (Rat.natCast_nonneg (a:=2*A*D+A+D))
    have d := Rat.mul_le_mul_of_nonneg_left (decreasing pi (Nat.le_add_left i (2*F)))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (Rat.natCast_nonneg (a:=D)))
    apply widen e
    rw [show K = (2*A*D+A+D)+A*D by rfl,Rat.natCast_add (2*A*D+A+D) (A*D),Rat.natCast_mul A D]
    grind
  refine fun d => ⟨2*K*d+1,fun i l u v => ?_⟩
  have a := aux _ i (Nat.succ_pos _) u
  have b := aux _ l (Nat.succ_pos _) v
  have w := Rat.mul_le_mul_of_nonneg_left (show
    representative x y z m c i-representative x y z m c l ≤ 2*↑K*recp (2*K*d+1)
    by unfold Near at *; grind) (Rat.natCast_nonneg (a:=d))
  have g := PrimeCut.small (Nat.succ_pos (2*K*d)) (Nat.le_succ _) Rat.le_refl
  rw [Rat.natCast_mul,Rat.natCast_mul] at g
  grind

#print axioms rate_gap
#print axioms main_gap
#print axioms converges
end Egyptian.DyadicCut
