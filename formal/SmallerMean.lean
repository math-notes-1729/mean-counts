import DyadicTarget
import FirstCutoffEuler
import SievedProjection

/-! The actual weighted Type I labels projected onto one complete
interior box of (a,D,min(e,f)), for either choice of the smaller factor. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.Density
open Egyptian.Fourth Egyptian.Enclosures Egyptian.DyadicCut Egyptian.ClassError
open Egyptian.BoxPoints Egyptian.FirstCutoff Egyptian.FactorLift Egyptian.FirstWindow
set_option maxHeartbeats 2200000
variable {A D F Y m B C P V q X k r : Nat} {d : Bool}
variable {s : List (Box (modulus Y))}

theorem smaller (w : FirstPowerBox.Range A D F P B C)
    (pm : 0 < m) (pq : 0 < q) (my : m ≤ Y) (qy : q ≤ Y)
    (room : Y*(A*D)*(modulus Y+1) ≤ X)
    (fit : F*(if d then 1 else Y*logCap A D) ≤ D)
    (small : inner d A D F X) (kb : modulus Y ≤ B)
    (hc : Full (Box (modulus Y)) V) (hs : s.Nodup) (all : ∀ b, b ∈ s)
    (scaleOK : Y*(s.length*(16*C+14)) ≤ B)
    (pk : 2 ≤ k) (ny : 2*k ≤ Y)
    (a : Wide k A) (b : Wide k D) (t : Wide k F)
    (cop : Nat.gcd (Nat.gcd m q) r = 1) :
    let l := sheet (whole F) (Nat.le_refl A) (Nat.le_refl D) s
    let ks := Boxes.keys m X (Band.hi (Band.reduced m q r) X)
    let M := FirstWindow.weighted m (restrict d l ks)
    Err ↑k (↑q*(↑m*↑M)) (↑X*target m q r Y) (↑(313*q*m+20)*↑X) := by
  let cut := modulus Y + Y + 2*F
  have hm := divides_factorial pm my
  have hq := divides_factorial pq qy
  have v := coefficient hc (show modulus Y ≤ cut by unfold cut;omega) pq qy
    (classRate_sum hm d q r hs all)
  have e := actual w pm (by omega : 0 < Y) hm hq room fit small kb hc hs scaleOK
    (whole F) (Nat.le_refl A) (Nat.le_refl D) (show 2*F ≤ cut by unfold cut;omega) 0 r
  exact project_err pk ny (by unfold cut;omega : Y ≤ cut) a b t cop v e

#print axioms smaller
end Egyptian.RectangleAbel
