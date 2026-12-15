import AbelList
import FirstCutoffRows
import RationalCut

/-! Exact integer prefix rectangles in the first range. A and D denote
the left endpoints, while n and m denote lengths. The t-cut is free. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.DyadicCut
open Egyptian.BoxPoints Egyptian.FirstCutoff Egyptian.ClassError
set_option maxHeartbeats 1800000
variable {A D F k i j n m : Nat} [NeZero k]
variable {s : List (Box k)}

def segment (A n : Nat) (h : n ≤ A) : Span A :=
  RationalCut.interval (d:=1) (u:=A) (v:=A+n) (by decide) (by omega) (by omega) (by omega)

theorem bounds (h : n ≤ A) (t : Nat) :
    captures (segment A n h) t ↔ A ≤ t ∧ t < A+n := by
  simp [captures,segment,RationalCut.interval,RationalCut.endpoint,RationalCut.ceil]

theorem width (h : n ≤ A) (i : Nat) : (segment A n h).len i = ↑n := by
  have p : 0 < 2^i := Nat.pow_pos (by decide)
  have t : (segment A n h).steps i = n*2^i := by
    simp [Span.steps,segment,RationalCut.interval,RationalCut.endpoint,RationalCut.ceil,
      Nat.add_mul]
  rw [Span.len,t,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_comm (↑(2^i:Nat):Rat),inverse _ p,
    Rat.mul_one]

theorem included (pa : 0 < A) (pd : 0 < D) (pf : 0 < F) (z : Span F)
    (a : n ≤ A) (b : m ≤ D) (s : List (Box k)) :
    ∀ w ∈ DyadicCut.rows (segment A n a) (segment D m b) z s,
      A ≤ w.2.1 ∧ w.2.1 < A+n ∧ D ≤ w.2.2.1 ∧ w.2.2.1 < D+m := by
  intro w member
  have u := ((rows_spec pa pd pf _ _ _ _ _).mp member).1
  exact ⟨((bounds a _).mp u.1).1,((bounds a _).mp u.1).2,(bounds b _).mp u.2.1⟩

theorem prefix_count (pa : 0 < A) (pd : 0 < D) (pf : 0 < F) (z : Span F)
    (a : n ≤ A) (b : m ≤ D) (u : i ≤ n) (v : j ≤ m) (hs : s.Nodup) :
    count (DyadicCut.rows (segment A n a) (segment D m b) z s) A D i j =
    (DyadicCut.rows (segment A i (Nat.le_trans u a))
      (segment D j (Nat.le_trans v b)) z s).length := by
  unfold count
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((rows_nd pf _ _ _ hs).filter _)
    (rows_nd pf _ _ _ hs)).mpr
  intro w
  simp only [List.mem_filter,decide_eq_true_eq,rows_spec pa pd pf,contains,bounds]
  grind

#print axioms bounds
#print axioms width
#print axioms included
#print axioms prefix_count
end Egyptian.RectangleAbel
