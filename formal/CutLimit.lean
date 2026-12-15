import BoxLoss
import CutIntegral
import WindowLimit

/-! Cauchy certificates for endpoint lengths and the log integral. -/
namespace Egyptian.DyadicCut
open Egyptian.Harmonic Egyptian.Enclosures Egyptian.ClassError
set_option maxHeartbeats 1800000
variable {A j m : Nat}

theorem modulus {x : Nat → Rat} {c : Nat}
    (gap : ∀ j m : Nat, j ≤ m → Near (x m) (x j) (↑c*recp (2^j))) :
    CauchyQ x := by
  refine fun d => ⟨2*c*d, fun i l u v => ?_⟩
  have a := gap _ i u
  have b := gap _ l v
  have z := Rat.mul_le_mul_of_nonneg_left
    (show x i-x l ≤ 2*↑c*recp (2^(2*c*d)) by unfold Near at *;grind)
    (Rat.natCast_nonneg (a:=d))
  have h := PrimeCut.small (Nat.pow_pos (show 0 < 2 by decide))
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=2*c*d))) Rat.le_refl
  rw [Rat.natCast_mul,Rat.natCast_mul] at h
  grind

theorem length_limit (s : Span A) : CauchyQ s.len := by
  apply modulus (c:=1)
  intro i l il
  simpa using len_gap s il

theorem log_limit (p : 0 < A) (s : Span A) : CauchyQ s.log := by
  apply modulus (c:=2)
  intro i l il
  have t := decreasing (Nat.pow_pos (show 0 < 2 by decide)) (Nat.le_mul_of_pos_left (2^i) p)
  exact BoxLoss.widen (log_gap p s il) (by grind)

theorem from_zero (s : Span A) (j : Nat) : Near (s.len j) (↑(s.steps 0)) 1 := by
  have h := len_gap s (Nat.zero_le j)
  simpa only [Span.len,Nat.pow_zero,invOne,Rat.mul_one] using h

theorem log_zero (p : 0 < A) (s : Span A) (j : Nat) :
    Near (s.log j) (hsum s.start (s.steps 0)) (2*recp A) := by
  simpa only [Span.start,Span.log,Nat.pow_zero,Nat.mul_one] using log_gap p s (Nat.zero_le j)

theorem initial_member (s : Span A) (p : 0 < A) :
    WindowLimit.Mesh s.start (s.steps 0) (DarbouxWindow.upper s.start (s.steps 0)) :=
  (WindowLimit.endpoints (Nat.lt_of_lt_of_le p (initial s).1) _).1

#print axioms length_limit
#print axioms log_limit
#print axioms from_zero
#print axioms log_zero
end Egyptian.DyadicCut
