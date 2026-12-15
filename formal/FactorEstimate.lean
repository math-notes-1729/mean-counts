import FactorBound
import FactorCopies
import FirstLogBox

/-! A bound for actual weighted rows in every subbox of the first range.
The main term below approximates the count of points before c is chosen.
It yields an upper bound for accepted rows, not a lower bound for them. -/
namespace Egyptian.FactorLift
open MeanDensity MeanDensity.Composite Egyptian.FirstWindow Egyptian.BoxPoints
open Egyptian.DyadicCut Egyptian.Dyadic Egyptian.ClassError
set_option maxHeartbeats 2200000

theorem bound_from_count {A D X B C : Nat} {l : List Point}
    (pos : 0 < A*D) (low : ∀ x ∈ l, A ≤ x.2.1 ∧ D ≤ x.2.2.1)
    (u : B*l.length ≤ (B+C)*(A*D)) (d : Bool) (m : Nat) (P : Nat → Bool) :
    B*branch d m X P l ≤ (X+2*(A*D))*(B+C) := by
  have w := Nat.mul_le_mul_left B (total_bound pos d m X P low)
  have g := Nat.mul_le_mul_left (X+2*(A*D)) u
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = B*(A*D*branch d m X P l) := by grind
    _ ≤ B*((X+2*(A*D))*l.length) := w
    _ = (X+2*(A*D))*(B*l.length) := by grind
    _ ≤ (X+2*(A*D))*((B+C)*(A*D)) := g
    _ = _ := by grind

theorem from_near {A D F m c B C n : Nat}
    (x : Span A) (y : Span D) (z : Span F) (pf : 0 < F) (pc : 0 < c) (h : m ≤ c)
    (e : Near (↑B * ↑n) (↑B * representative x y z m c 0) (↑(C*(A*D)))) :
    B*n ≤ (B+C)*(A*D) := by
  have a := (rate_bounds pc h (2*F+0)).2
  have v := volume_bounds x y z pf 0
  have j := Rat.mul_le_mul_of_nonneg_right a v.1
  rw [Rat.one_mul] at j
  have b : representative x y z m c 0 ≤ (↑A:Rat)*↑D := Rat.le_trans j v.2
  have q := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=B))
  have g := e.1
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_add] at g ⊢
  grind

theorem first_range (J N c : Nat) (pc : 0 < c)
    {X P A D F k : Nat} [NeZero k]
    (large : LogSaving.threshold (max J N * 4 * c) ≤ X)
    (margin : X ≤ P^c) (pp : 2 ≤ P) (pa : P ≤ A) (pf : P ≤ F)
    (range₁ : P*F ≤ D) (gap : (P*F)*(P*F) ≤ A*A*D) (growth : F ≤ X^6)
    (small : k ≤ (L X)^J) (x : Span A) (y : Span D) (z : Span F)
    {s : List (Box k)} (hs : s.Nodup) (m : Nat) (test : Nat → Bool) :
    let l := DyadicCut.rows x y z s
    let R := (L X)^N
    let ks := Boxes.keys m X (Band.hi test X)
    Band.inc test (Boxes.F m) X =
      branch true m X test l + branch false m X test l +
      weighted m (diagonal ks) + weighted m (outside l ks) ∧
    (∀ d, R*branch d m X test l ≤ (X+2*(A*D))*(R+(16*(c*6)+14))) ∧
    (∀ d keep, weighted m (sliceKeys d m X test l keep) =
      2*((generate d false m X test l).filter keep).length) := by
  obtain ⟨V,_,pv,hv,_,_,_,_,e⟩ :=
    FirstLogBox.first J N c pc large margin pp pa pf range₁ gap growth small x y z hs
  have pF : 0 < F := by omega
  have pD := Nat.lt_of_lt_of_le (Nat.mul_pos (show 0 < P by omega) pF) range₁
  obtain ⟨n,p,t,_⟩ := cut_data hs x y z (by omega) pD pF
  have u := from_near x y z pF pv hv (e 0)
  exact ⟨band m X test n p,fun d => bound_from_count (Nat.mul_pos (by omega) pD) t u d m test,
    fun d keep => double_projection n p (fun w g => Nat.le_trans (Nat.le_trans pp pa)
      (t w g).1) d m X test keep⟩

#print axioms bound_from_count
#print axioms from_near
#print axioms first_range
end Egyptian.FactorLift
