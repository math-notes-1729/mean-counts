import FirstSubbox
import LogSaving

/-! Uniform first-range estimate, for all fixed J,N, on the paper's
integer dyadic logarithmic scale. The large-X threshold is explicit. -/
namespace Egyptian.FirstLogBox
open MeanDensity MeanDensity.Composite Egyptian.ClassError Egyptian.BoxPoints
open Egyptian.DyadicCut Egyptian.LogSaving Egyptian.Dyadic
set_option maxHeartbeats 2400000

theorem lower_scale {R S T : Nat} {x y : Rat} (h : R ≤ S)
    (e : Near (↑S*x) (↑S*y) (↑T)) : Near (↑R*x) (↑R*y) (↑T) := by
  have u := Rat.natCast_le_natCast.mpr h
  have p := Rat.natCast_nonneg (a:=R)
  have q := Rat.natCast_nonneg (a:=T)
  unfold Near at *
  by_cases t : x ≤ y
  · have a := Rat.mul_le_mul_of_nonneg_left t p
    have b := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ y-x by grind)
    grind
  · have a := Rat.mul_le_mul_of_nonneg_left (show y ≤ x by grind) p
    have b := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ x-y by grind)
    grind

theorem first (J N c : Nat) (pc : 0 < c)
    {X P A D F k : Nat} [NeZero k]
    (large : LogSaving.threshold (max J N * 4 * c) ≤ X)
    (margin : X ≤ P^c) (pp : 2 ≤ P) (pa : P ≤ A) (pf : P ≤ F)
    (range₁ : P*F ≤ D) (gap : (P*F)*(P*F) ≤ A*A*D) (growth : F ≤ X^6)
    (small : k ≤ (L X)^J) (x : Span A) (y : Span D) (z : Span F)
    {s : List (Box k)} (hs : s.Nodup) :
    ∃ V, Full (Box k) V ∧ 0 < V ∧ s.length ≤ V ∧ V ≤ k^3 ∧
    let l := DyadicCut.rows x y z s
    l.Nodup ∧
    (∀ a, a ∈ l ↔ contains x y z a ∧ ∃ t ∈ s, tag t a) ∧
    Enclosures.CauchyQ (representative x y z s.length V) ∧
    ∀ i : Nat, Near (↑((L X)^N) * ↑l.length)
      (↑((L X)^N) * representative x y z s.length V i)
      (↑((16*(c*6)+14)*(A*D))) := by
  obtain ⟨B,_,root,next⟩ := BoxPower.fourth_root (show 0 < P by omega)
  have g := both pc margin next large
  have f := Nat.le_trans growth (Nat.pow_le_pow_left margin 6)
  rw [← Nat.pow_mul] at f
  have w : FirstPowerBox.Range A D F P B (c*6) :=
    ⟨pp,pa,pf,range₁,gap,root,next,f⟩
  obtain ⟨V,h,p,a,b,t⟩ := FirstSubbox.first w x y z (Nat.le_trans small g.1) hs
  exact ⟨V,h,p,a,b,t.1,t.2.1,t.2.2.1,fun i => lower_scale g.2 (t.2.2.2 i)⟩

#print axioms lower_scale
#print axioms first
end Egyptian.FirstLogBox
