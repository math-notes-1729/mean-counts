import ClassError

/-! Shared rational limits. These estimates need no matrix, character
or Fourier bounds. Keep the original names for downstream proofs. -/
namespace Egyptian.Critical
open Egyptian.Enclosures Egyptian.ClassError
set_option maxHeartbeats 1500000
def magnitude (x : Rat) := if 0 ≤ x then x else -x

theorem mag (x : Rat) : 0 ≤ magnitude x ∧ -magnitude x ≤ x ∧ x ≤ magnitude x := by
  unfold magnitude
  split <;> grind

theorem scale_signed {x y e : Rat} (h : Near x y e) (z : Rat) :
    Near (x*z) (y*z) (magnitude z*e) := by
  unfold magnitude
  split
  next a =>
    have t := ClassError.scale a h
    unfold Near at *
    grind
  next a =>
    have t := ClassError.scale (show 0 ≤ -z by grind) h
    unfold Near at *
    grind

theorem both_cauchy {a b : Nat → Rat}
    (h : ∀ d : Nat, ∃ B, ∀ m n : Nat, B ≤ m → B ≤ n → Near (↑d*a m) (↑d*b n) 1) :
    CauchyQ a ∧ CauchyQ b := by
  constructor
  · intro d
    obtain ⟨B,u⟩ := h (2*d)
    refine ⟨B,fun m n hm hn => ?_⟩
    have e := (u m n hm hn).1
    have g := (u n n hn hn).2
    rw [Rat.natCast_mul] at e g
    grind
  · intro d
    obtain ⟨B,u⟩ := h (2*d)
    refine ⟨B,fun m n hm hn => ?_⟩
    have e := (u n m hn hm).2
    have g := (u n n hn hn).1
    rw [Rat.natCast_mul] at e g
    grind

#print axioms mag
#print axioms scale_signed
#print axioms both_cauchy
end Egyptian.Critical

namespace Egyptian.Low
open Egyptian.Enclosures Egyptian.ClassError
def SameLimit (f g : Nat → Rat) : Prop :=
  CauchyQ f ∧ CauchyQ g ∧ ∀ d : Nat, ∃ R, ∀ D N : Nat, R ≤ D → R ≤ N →
    Near (↑d * f D) (↑d * g N) 1

end Egyptian.Low
