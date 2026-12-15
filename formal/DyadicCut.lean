import ClassError

/-! A cut records the index of the first dyadic grid point on its right.
Equality at a grid point can be resolved on either side. -/
namespace Egyptian.DyadicCut
open Egyptian.ClassError Egyptian.Harmonic
set_option maxHeartbeats 2000000
variable {A j m : Nat}

structure Cut (A : Nat) where
  grid : Nat → Nat
  lower : ∀ j, A*2^j ≤ grid j
  upper : ∀ j, grid j ≤ (2*A)*2^j
  refine : ∀ j, grid (j+1) ≤ 2*grid j ∧ 2*grid j ≤ grid (j+1)+1

structure Span (A : Nat) where
  left : Cut A
  right : Cut A
  order : ∀ j, left.grid j ≤ right.grid j

def Span.start (s : Span A) := s.left.grid 0
def Span.steps (s : Span A) (j : Nat) := s.right.grid j-s.left.grid j
def Span.len (s : Span A) (j : Nat) := ↑(s.steps j)*recp (2^j)
def Span.log (s : Span A) (j : Nat) := hsum (s.left.grid j) (s.steps j)

theorem Range (s : Span A) (j : Nat) :
    A*2^j ≤ s.left.grid j ∧ s.left.grid j+s.steps j ≤ 2*(A*2^j) ∧
    s.steps j ≤ A*2^j ∧ s.steps j ≤ s.left.grid j := by
  have a := s.left.lower j
  have b := s.right.upper j
  have o := s.order j
  rw [Nat.mul_assoc] at b
  unfold Span.steps
  omega

theorem initial (s : Span A) :
    A ≤ s.start ∧ s.start+s.steps 0 ≤ 2*A ∧ s.steps 0 ≤ A := by
  simpa only [Span.start,Nat.pow_zero,Nat.mul_one] using
    And.intro (Range s 0).1 (And.intro (Range s 0).2.1 (Range s 0).2.2.1)

theorem Cut.zoom (x : Cut A) (j d : Nat) :
    x.grid (j+d) ≤ x.grid j * 2^d ∧ x.grid j * 2^d < x.grid (j+d)+2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have t := x.refine (j+d)
    rw [← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem len_bounds (s : Span A) (j : Nat) : 0 ≤ s.len j ∧ s.len j ≤ ↑A := by
  have p := Nat.pow_pos (show 0 < 2 by decide) (n:=j)
  have v := Rat.le_of_lt (positive _ p)
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Range s j).2.2.1) v
  rw [Rat.natCast_mul] at a
  have w := inverse _ p
  unfold Span.len
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg v,by grind⟩

theorem log_bounds (s : Span A) (p : 0 < A) (j : Nat) :
    0 ≤ s.log j ∧ s.log j ≤ 1 :=
  DarbouxWindow.h_range (Nat.lt_of_lt_of_le (Nat.mul_pos p (Nat.pow_pos (by decide)))
    (s.left.lower j)) (Range s j).2.2.2

theorem len_gap (s : Span A) (le : j ≤ m) :
    Near (s.len m) (s.len j) (recp (2^j)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have a := s.left.zoom j d
  have b := s.right.zoom j d
  have e : s.steps j * 2^d = s.right.grid j * 2^d-s.left.grid j * 2^d :=
    Nat.sub_mul _ _ _
  have g := Nat.mul_le_mul_right (2^d) (s.order j)
  have x : s.steps (j+d) ≤ s.steps j * 2^d + 2^d := by
    unfold Span.steps at *;omega
  have y : s.steps j * 2^d ≤ s.steps (j+d) + 2^d := by
    unfold Span.steps at *;omega
  have pd := Nat.pow_pos (show 0 < 2 by decide) (n:=d)
  have pj := Nat.pow_pos (show 0 < 2 by decide) (n:=j)
  have v := Rat.le_of_lt (positive _ (Nat.mul_pos pj pd))
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr x) v
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr y) v
  have h := inverse _ pd
  simp only [Rat.natCast_mul,Rat.natCast_add,HarmonicClass.recip_mul pj pd] at u t
  unfold Near Span.len
  rw [Nat.pow_add,HarmonicClass.recip_mul pj pd]
  grind

#print axioms Cut.zoom
#print axioms len_bounds
#print axioms log_bounds
#print axioms len_gap
end Egyptian.DyadicCut
