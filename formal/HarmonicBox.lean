import AbelBound
import AbelBox
import FirstSubbox

/-! Two-dimensional partial summation directly on the formal lists.
No uniform-distribution premise is added. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.DyadicCut
open Egyptian.BoxPoints Egyptian.FirstCutoff Egyptian.ClassError
set_option maxHeartbeats 1600000
variable {A D F k i j n m B C P V : Nat} [NeZero k]
variable {s : List (Box k)}

def sheet (z : Span F) (a : n ≤ A) (b : m ≤ D) (s : List (Box k)) :=
  DyadicCut.rows (segment A n a) (segment D m b) z s

def lead (A D n m : Nat) (z : Span F) (r V cut j : Nat) :=
  DyadicCut.rate r V cut * z.log j * hsum A n * hsum D m

theorem prefix_error (w : FirstPowerBox.Range A D F P B C)
    (z : Span F) (a : n ≤ A) (b : m ≤ D) (kb : k ≤ B)
    (hc : Full (Box k) V) (hs : s.Nodup) {cut : Nat} (hc' : 2*F ≤ cut)
    (r : Nat) (u : i ≤ n) (v : j ≤ m) :
    Near (↑B * ↑(count (sheet z a b s) A D i j))
      (↑B * (DyadicCut.rate s.length V cut*z.log r) * ↑i * ↑j)
      (↑(16*C+14) * ↑A * ↑D) := by
  have pp : 0 < P := Nat.lt_of_lt_of_le (by decide) w.big
  have pa := Nat.lt_of_lt_of_le pp w.lowA
  have pf := Nat.lt_of_lt_of_le pp w.lowF
  have pd := Nat.lt_of_lt_of_le (Nat.mul_pos pp pf) w.first
  rw [sheet,prefix_count pa pd pf z a b u v hs]
  have h := (FirstSubbox.estimate w (segment A i (Nat.le_trans u a))
    (segment D j (Nat.le_trans v b)) z kb hc hs).2.2.2 cut r hc'
  rw [DyadicCut.main,volume,width,width,Rat.natCast_mul,Rat.natCast_mul (a:=A)] at h
  rw [Rat.mul_assoc (↑(16*C+14):Rat)]
  rwa [show (↑B:Rat) * (DyadicCut.rate s.length V cut*z.log r) * ↑i * ↑j =
      ↑B * (DyadicCut.rate s.length V cut * (↑i*↑j*z.log r)) by grind]

theorem harmonic (w : FirstPowerBox.Range A D F P B C)
    (z : Span F) (a : n ≤ A) (b : m ≤ D) (kb : k ≤ B)
    (hc : Full (Box k) V) (hs : s.Nodup) {cut : Nat} (hc' : 2*F ≤ cut) (r : Nat) :
    Near (↑B * harmonicSum (sheet z a b s))
      (↑B * lead A D n m z s.length V cut r) (↑(16*C+14)) := by
  have pp : 0 < P := Nat.lt_of_lt_of_le (by decide) w.big
  have pa := Nat.lt_of_lt_of_le pp w.lowA
  have pf := Nat.lt_of_lt_of_le pp w.lowF
  have pd := Nat.lt_of_lt_of_le (Nat.mul_pos pp pf) w.first
  have h := weighted (B:=↑B) (C:=↑B * (DyadicCut.rate s.length V cut*z.log r))
    (E:=↑(16*C+14)) pa pd (included pa pd pf z a b s)
    (fun _ u _ v => prefix_error w z a b kb hc hs hc' r u v)
  simp only [lead,sheet,harmonicSum,Rat.mul_assoc] at h ⊢
  exact h

#print axioms prefix_error
#print axioms harmonic
end Egyptian.RectangleAbel
