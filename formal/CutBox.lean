import CutVolume
import FirstPowerBox

/-! The subbox count, with the correction for arbitrary endpoint cuts. -/
namespace Egyptian.DyadicCut
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.ClassError
open Egyptian.FirstPowerBox Egyptian.BoxPower Egyptian.BoxPoints
set_option maxHeartbeats 2400000
variable {k : Nat} [NeZero k]
variable {A D F B C P c m j b : Nat}

def rate (m c b : Nat) := (↑m:Rat)*recp c*PrimeCut.product 1 b

theorem rate_bounds (pc : 0 < c) (h : m ≤ c) (b : Nat) :
    0 ≤ rate m c b ∧ rate m c b ≤ 1 := by
  have p := Rat.le_of_lt (positive c pc)
  have a := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) p
  have u := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h) p
  rw [inverse _ pc] at u
  have t := PrimeCut.unit 1 b
  exact ⟨Rat.mul_nonneg a t.1,Rat.le_trans (times a t.2) (by grind)⟩

def main (x : Span A) (y : Span D) (z : Span F) (m c b j : Nat) :=
  rate m c b * volume x y z j

theorem base (x : Span A) (y : Span D) (z : Span F) (m c b : Nat) :
    main x y z m c b 0 =
    WindowClasses.mainTerm c m (y.steps 0) (x.steps 0)
      (DarbouxWindow.upper z.start (z.steps 0) 0) (PrimeCut.product 1 b) := by
  unfold main rate volume WindowClasses.mainTerm Span.len Span.log DarbouxWindow.upper Span.start
  simp only [Nat.pow_zero,invOne,Rat.mul_one,Nat.mul_one,Rat.natCast_mul]
  grind

theorem transfer (w : FirstPowerBox.Range A D F P B C) (x : Span A) (y : Span D) (z : Span F)
    (pc : 0 < c) (h : m ≤ c) (b j : Nat) :
    Near (↑B*main x y z m c b 0) (↑B*main x y z m c b j) (↑(4*(A*D))) := by
  have pp : 0 < P := Nat.lt_of_lt_of_le (by decide) w.big
  have pf := Nat.lt_of_lt_of_le pp w.lowF
  have pd := Nat.le_trans (Nat.le_mul_of_pos_right _ pf) w.first
  have g := rate_bounds pc h b
  have e := scaled (volume_gap x y z pf (Nat.zero_le j)) g.1 g.2
  rw [Nat.pow_zero,invOne,Nat.mul_one,Rat.mul_one,Rat.one_mul] at e
  have bp : B ≤ P := Nat.le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) _) w.root
  have v := scaled e Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr bp)
  have u := BoxLoss.widen v (round_budget w.lowA pd w.lowF pp)
  exact ⟨u.2,u.1⟩

def rows (x : Span A) (y : Span D) (z : Span F) (s : List (Box k)) :=
  smallerPoints s (x.start-1) (x.steps 0) (y.start-1) (y.steps 0) z.start (z.steps 0)

def captures (x : Span A) (a : Nat) := x.left.grid 0 ≤ a ∧ a < x.right.grid 0

def contains (x : Span A) (y : Span D) (z : Span F) (w : Point) :=
  captures x w.2.1 ∧ captures y w.2.2.1 ∧ captures z w.1 ∧
  w.1 < w.2.2.2 ∧ w.1*w.2.2.2 = w.2.1*w.2.1*w.2.2.1+1

theorem member (x : Span A) (y : Span D) (z : Span F) (pa : 0 < A) (pd : 0 < D)
    (w : Point) :
    (BoxPoints.inside (x.start-1) (x.steps 0) (y.start-1) (y.steps 0) z.start (z.steps 0) w ∧
      w.1 < w.2.2.2) ↔ contains x y z w := by
  have u := x.order 0
  have v := y.order 0
  have t := z.order 0
  have h := (initial x).1
  have g := (initial y).1
  unfold Span.start at h g
  unfold contains captures BoxPoints.inside Span.start Span.steps
  omega

#print axioms rate_bounds
#print axioms base
#print axioms transfer
#print axioms member
end Egyptian.DyadicCut
