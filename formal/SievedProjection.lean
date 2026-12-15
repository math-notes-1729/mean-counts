import FactorBound
import SievedClasses

/-! From local congruence classes to the exact projected solutions.
All estimates are simultaneous in the list of admissible classes. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.DyadicCut
open Egyptian.BoxPoints Egyptian.FirstCutoff Egyptian.ClassError Egyptian.Density
open Egyptian.FactorLift Egyptian.FirstWindow
set_option maxHeartbeats 2200000
variable {A D F Y n j m B C P V q X : Nat} {d : Bool}
variable {s : List (Box (modulus Y))}

theorem shrink {r x y e : Rat} (h : Near (r*x) (r*y) e)
    (g : (0:Rat) < r) (p : 0 ≤ (↑Y:Rat)) (small : ↑Y*e ≤ r) :
    Near (↑Y*x) (↑Y*y) 1 := by
  have a := ClassError.scale p h
  unfold Near at *
  constructor
  · apply Rat.le_of_mul_le_mul_left _ g
    grind
  · apply Rat.le_of_mul_le_mul_left _ g
    grind

theorem combine {a b c : Rat}
    (h : Near (↑Y*a) (↑Y*(↑X*b)) (↑(312*X)))
    (v : Near (↑Y*b) (↑Y*c) 1) :
    Near (↑Y*a) (↑Y*(↑X*c)) (↑(313*X)) := by
  have e := ClassError.scale (Rat.natCast_nonneg (a:=X)) v
  unfold Near at *
  rw [Rat.natCast_mul] at h
  rw [Rat.natCast_mul]
  grind

theorem actual (w : FirstPowerBox.Range A D F P B C)
    (pm : 0 < m) (py : 0 < Y) (hm : m ∣ modulus Y) (hq : q ∣ modulus Y)
    (room : Y*(A*D)*(modulus Y+1) ≤ X)
    (fit : F*(if d then 1 else Y*logCap A D) ≤ D)
    (small : inner d A D F X) (kb : modulus Y ≤ B)
    (hc : Full (Box (modulus Y)) V) (hs : s.Nodup)
    (scaleOK : Y*(s.length*(16*C+14)) ≤ B)
    (z : Span F) (a : n ≤ A) (b : j ≤ D) {cut : Nat} (hc' : 2*F ≤ cut)
    (i r : Nat) :
    let l := sheet z a b s
    let ks := Boxes.keys m X (Band.hi (Band.reduced m q r) X)
    Near (↑Y * ↑(FirstWindow.weighted m (restrict d l ks)))
      (↑Y * (↑X * (coeff d m q r s * lead A D n j z 1 V cut i))) (↑(313*X)) := by
  have pp : 0 < P := Nat.lt_of_lt_of_le (by decide) w.big
  have pa := Nat.lt_of_lt_of_le pp w.lowA
  have pf := Nat.lt_of_lt_of_le pp w.lowF
  have pd := Nat.lt_of_lt_of_le (Nat.mul_pos pp pf) w.first
  have e := rows_estimate pm pa pd pf py room fit small hm hq r
    (segment A n a) (segment D j b) z hs
  have v := per_class w z a b kb hc hc' i d m q r s
  have big : 0 < (↑B:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (modulus_pos Y) kb)
  have u := Rat.natCast_le_natCast.mpr scaleOK
  rw [Rat.natCast_mul,Rat.natCast_mul (a:=s.length)] at u
  have t := shrink v big Rat.natCast_nonneg u
  dsimp only at e ⊢
  rw [selected_count] at e
  have c := combine e t
  obtain ⟨nd,p,_⟩ := cut_data hs (segment A n a) (segment D j b) z pa pd pf
  rw [sheet,weight_all nd p]
  exact c

#print axioms shrink
#print axioms combine
#print axioms actual
end Egyptian.RectangleAbel
