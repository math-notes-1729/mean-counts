import CellAccuracy
import DyadicLead
import HarmonicBox

/-! Recover the target used for the integer mean on one complete box
of smaller factors. This is not a fixed-original-f box. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.Density
open Egyptian.Fourth Egyptian.Enclosures Egyptian.DyadicCut Egyptian.ClassError
set_option maxHeartbeats 2200000
variable {Y k A D F cut V m q r X : Nat}

def whole (A : Nat) := segment A A (Nat.le_refl _)
theorem whole_log (F : Nat) : (whole F).log 0 = block F := by
  simp [whole,segment,Span.log,Span.steps,RationalCut.interval,RationalCut.endpoint,
    RationalCut.ceil,block]

theorem main_target (pk : 2 ≤ k) (ny : 2*k ≤ Y) (big : Y ≤ cut)
    (a : Wide k A) (b : Wide k D) (t : Wide k F)
    (cop : Nat.gcd (Nat.gcd m q) r = 1)
    {u : Rat} (v : ↑q*↑m*(u*DyadicCut.rate 1 V cut) =
      density m q r Y * PrimeCut.product (modulus Y) cut) (X : Nat) :
    Err ↑k (↑q*(↑m*(↑X*(u*lead A D A D (whole F) 1 V cut 0))))
      (↑X*target m q r Y) (20*↑X) := by
  have p := dyadic_main pk ny big a b t
  have g : 0 < density m q r Y ∧ density m q r Y ≤ 1 := bounded _ (regular cop) Y
  have h := Rat.mul_nonneg (Rat.natCast_nonneg (a:=X)) (Rat.le_of_lt g.1)
  have l := Rat.mul_le_mul_of_nonneg_right p.1 h
  have w := Rat.mul_le_mul_of_nonneg_right p.2 h
  rw [lead,whole_log]
  have e : ↑q*(↑m*(↑X*(u*(DyadicCut.rate 1 V cut * block F * hsum A A * hsum D D)))) =
      (PrimeCut.product (modulus Y) cut * (block F * block A * block D)) *
      (↑X*density m q r Y) := by
    calc
      _ = (↑q*↑m*(u*DyadicCut.rate 1 V cut)) * (block F * block A * block D) * ↑X := by
        unfold block
        grind
      _ = _ := by rw [v];grind
  rw [e]
  rw [← Rat.mul_assoc (small k Y)] at l
  rw [← Rat.mul_assoc (large k Y)] at w
  exact mass_estimate pk ny (Rat.le_of_lt g.1) g.2 ⟨l,w⟩

theorem decrease {a b e : Rat} (h : Near (↑Y*a) (↑Y*b) e) (he : 0 ≤ e)
    (ky : k ≤ Y) : Err ↑k a b e := by
  have g := Rat.natCast_le_natCast.mpr ky
  have t := Rat.natCast_nonneg (a:=k)
  have aux (x y : Rat) (p : ↑Y*x ≤ ↑Y*y+e) : ↑k*(x-y) ≤ e := by
    by_cases z : x ≤ y
    · have f := Rat.mul_le_mul_of_nonneg_left z t
      grind
    · have f := Rat.mul_le_mul_of_nonneg_right g (show 0 ≤ x-y by grind)
      grind
  exact ⟨aux a b h.1,aux b a h.2⟩

theorem project_err {M : Nat} {u : Rat} (pk : 2 ≤ k) (ny : 2*k ≤ Y) (big : Y ≤ cut)
    (a : Wide k A) (b : Wide k D) (t : Wide k F)
    (cop : Nat.gcd (Nat.gcd m q) r = 1)
    (v : ↑q*↑m*(u*DyadicCut.rate 1 V cut) =
      density m q r Y * PrimeCut.product (modulus Y) cut)
    (e : Near (↑Y*↑M) (↑Y*(↑X*(u*lead A D A D (whole F) 1 V cut 0))) (↑(313*X))) :
    Err ↑k (↑q*(↑m*↑M)) (↑X*target m q r Y) (↑(313*q*m+20)*↑X) := by
  have w := decrease e Rat.natCast_nonneg (show k ≤ Y by omega)
  have g := (w.scale (Rat.natCast_nonneg (a:=m))).scale (Rat.natCast_nonneg (a:=q))
  have f := g.link (main_target pk ny big a b t cop v X)
  apply f.relax
  simp only [Rat.natCast_add,Rat.natCast_mul]
  grind

#print axioms whole_log
#print axioms main_target
#print axioms decrease
#print axioms project_err
end Egyptian.RectangleAbel
