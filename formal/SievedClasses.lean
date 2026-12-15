import FactorPartition
import HarmonicBox

/-! Sum one error per selected class. The cutoff estimate itself has
just one error for the whole list of classes. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.DyadicCut
open Egyptian.BoxPoints Egyptian.FirstCutoff Egyptian.ClassError Egyptian.Density
set_option maxHeartbeats 1700000
variable {A D F Y n j m B C P V q X : Nat} {d : Bool}
variable {s : List (Box (modulus Y))}

def coeff (d : Bool) (m q r : Nat) (s : List (Box (modulus Y))) :=
  (s.map (classRate d m q r)).sum

theorem class_unit (d : Bool) (m q r : Nat) (b : Box (modulus Y)) :
    0 ≤ classRate d m q r b ∧ classRate d m q r b ≤ 1 := by
  unfold classRate
  split
  · exact FirstCutoff.rate_bounds _ _ _ _ _ _
  · exact ⟨Rat.le_refl,by decide⟩

theorem per_class (w : FirstPowerBox.Range A D F P B C)
    (z : Span F) (a : n ≤ A) (b : j ≤ D) (kb : modulus Y ≤ B)
    (hc : Full (Box (modulus Y)) V) {cut : Nat} (hc' : 2*F ≤ cut) (i : Nat)
    (d : Bool) (m q r : Nat) (s : List (Box (modulus Y))) :
    Near (↑B * classSum d m q r (segment A n a) (segment D j b) z s)
      (↑B * (coeff d m q r s * lead A D n j z 1 V cut i))
      (↑s.length * ↑(16*C+14)) := by
  induction s with
  | nil =>
    simp only [classSum,coeff,List.map_nil,List.sum_nil,List.length_nil,Near]
    grind
  | cons g l ih =>
    have u := harmonic w z a b kb hc (show [g].Nodup by simp) hc' i
    have t := class_unit d m q r g
    have e := DyadicCut.scaled u t.1 t.2
    rw [Rat.one_mul] at e
    unfold sheet at e
    simp only [List.length_cons,List.length_nil] at e
    simp only [classSum,coeff,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add]
      at ih ⊢
    unfold Near at *
    grind

theorem no_base {a D f : Nat} (nd : ¬ m ∣ D) (P : Nat → Bool) (X : Nat) :
    FirstWindow.multiplicity m X P a D f = 0 := by
  have e (s : Bool) : FirstWindow.fibre s m X P a D f = [] := by
    simp [FirstWindow.fibre,FirstWindow.accept,FirstWindow.Base,nd]
  simp [FirstWindow.multiplicity,e]

theorem selected_count (d : Bool) (m X : Nat) (P : Nat → Bool) (l : List Point) :
    FirstCutoff.count d m X P (selected m l) = FactorLift.branch d m X P l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [FirstCutoff.count,selected,FactorLift.branch,FirstCutoff.factor,
      FactorLift.factor] at ih ⊢
    by_cases h : m ∣ x.2.2.1
    · simp [h,ih]
    · simp [h,ih,no_base h]

#print axioms class_unit
#print axioms per_class
#print axioms no_base
#print axioms selected_count
end Egyptian.RectangleAbel
