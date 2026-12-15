import CutLimit

/-! Product estimates for the rounded and moving subbox. -/
namespace Egyptian.DyadicCut
open Egyptian.Harmonic Egyptian.ClassError Egyptian.BoxLoss
set_option maxHeartbeats 2000000
variable {A D F P j m : Nat}

theorem connect {a b c e f : Rat} (x : Near a b e) (y : Near b c f) :
    Near a c (e+f) := by unfold Near at *;grind

theorem scaled {x y e a A : Rat} (v : Near x y e) (l : 0 ≤ a) (u : a ≤ A) :
    Near (a*x) (a*y) (A*e) := by
  have h : 0 ≤ e := by unfold Near at v;grind
  exact widen (ClassError.scale l v) (Rat.mul_le_mul_of_nonneg_right u h)

theorem multiply {a b c d e f X Y : Rat} (g : Near a b e) (h : Near c d f)
    (u : 0 ≤ a ∧ a ≤ X) (v : 0 ≤ d ∧ d ≤ Y) :
    Near (a*c) (b*d) (X*f+Y*e) := by
  have t := scaled g v.1 v.2
  rw [Rat.mul_comm d a,Rat.mul_comm d b] at t
  exact connect (scaled h u.1 u.2) t

def volume (x : Span A) (y : Span D) (z : Span F) (j : Nat) :=
  x.len j * y.len j * z.log j

theorem volume_bounds (x : Span A) (y : Span D) (z : Span F) (pf : 0 < F) (j : Nat) :
    0 ≤ volume x y z j ∧ volume x y z j ≤ (↑A:Rat)*↑D := by
  have l := len_bounds x j
  have h := len_bounds y j
  have v := log_bounds z pf j
  have u := Rat.mul_nonneg l.1 h.1
  exact ⟨Rat.mul_nonneg u v.1,
    Rat.le_trans (times u v.2) (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right l.2 h.1)
      (Rat.mul_le_mul_of_nonneg_left h.2 Rat.natCast_nonneg))⟩

theorem volume_gap (x : Span A) (y : Span D) (z : Span F) (pf : 0 < F) (le : j ≤ m) :
    Near (volume x y z m) (volume x y z j)
      (↑A*↑D*(2*recp (F*2^j))+(↑A+↑D)*recp (2^j)) := by
  have a := len_bounds x m
  have d := len_bounds y m
  have u := multiply (len_gap x le) (len_gap y le) a (len_bounds y j)
  have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.2 d.1)
    (Rat.mul_le_mul_of_nonneg_left d.2 Rat.natCast_nonneg)
  have t := multiply u (log_gap pf z le) ⟨Rat.mul_nonneg a.1 d.1,h⟩ (log_bounds z pf j)
  rw [Rat.one_mul,← Rat.add_mul] at t
  exact t

theorem volume_limit (x : Span A) (y : Span D) (z : Span F) (pf : 0 < F) :
    Enclosures.CauchyQ (volume x y z) := by
  apply modulus (c:=2*A*D+A+D)
  intro j m h
  have t := decreasing (Nat.pow_pos (show 0 < 2 by decide)) (Nat.le_mul_of_pos_left (2^j) pf)
  have u := Rat.mul_le_mul_of_nonneg_left t (Rat.mul_nonneg
    (Rat.natCast_nonneg (a:=A)) (Rat.natCast_nonneg (a:=D)))
  apply widen (volume_gap x y z pf h)
  simp only [Rat.natCast_add,Rat.natCast_mul]
  grind

theorem round_budget (pa : P ≤ A) (pd : P ≤ D) (pf : P ≤ F) (p : 0 < P) :
    (↑P:Rat)*(↑A*↑D*(2*recp F)+(↑A+↑D)) ≤ ↑(4*(A*D)) := by
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pf)
    (Rat.le_of_lt (positive F (by omega)))
  rw [Rat.mul_comm (↑F:Rat),inverse _ (by omega)] at v
  have t := Rat.mul_le_mul_of_nonneg_left v
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=A)) (Rat.natCast_nonneg (a:=D)))
  have l := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr pa) (Rat.natCast_nonneg (a:=D))
  have r := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr pd) (Rat.natCast_nonneg (a:=A))
  rw [Rat.natCast_mul,Rat.natCast_mul]
  grind

#print axioms multiply
#print axioms volume_gap
#print axioms volume_limit
#print axioms round_budget
end Egyptian.DyadicCut
