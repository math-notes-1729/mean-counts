import Std
/-! Section 8. Rational enclosures for the positive log series and
a termwise lower bound for the cubic Dirichlet series. -/
namespace Egyptian.Enclosures
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Evaluation of 2(z + z³/3 + ...) by nested multiplication.
The initial index is i and t is the number of retained terms. -/
def horner (z : Rat) (tail : Rat) (i : Nat) : Nat → Rat
  | 0 => tail
  | t+1 => 2*z/((↑(2*i+1) : Rat)) + z*z*horner z tail (i+1) t

private theorem step_bounds (z : Rat) (i : Nat) (hz : 0 ≤ z) (hu : z ≤ 9/10) :
    0 ≤ 2*z/(↑(2*i+1) : Rat) ∧ 2*z/(↑(2*i+1) : Rat) ≤ 9/5 := by
  let a : Rat := (↑(2*i+1) : Rat)
  have ha : 1 ≤ a := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ 2*i+1)
  have pa : 0 < a := Rat.natCast_lt_natCast.mpr (by omega : 0 < 2*i+1)
  have e : 2*z/a*a = 2*z := Rat.div_mul_cancel (Rat.ne_of_gt pa)
  change 0 ≤ 2*z/a ∧ 2*z/a ≤ 9/5
  constructor
  · apply Rat.le_of_mul_le_mul_right _ pa
    rw [Rat.zero_mul,e]
    grind
  · apply Rat.le_of_mul_le_mul_right _ pa
    rw [e]
    grind

theorem residual (z : Rat) (hz : 0 ≤ z) (hu : z ≤ 9/10) (i n : Nat) :
    0 ≤ horner z 0 i n ∧ horner z 0 i n ≤ 10 := by
  induction n generalizing i with
  | zero => rw [horner]; decide
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (i+1)
    obtain ⟨a,b⟩ := step_bounds z i hz hu
    have nn := Rat.mul_nonneg hz hz
    have h := Rat.mul_le_mul_of_nonneg_left u nn
    have k := Rat.mul_le_mul_of_nonneg_left hu hz
    have p := Rat.mul_nonneg nn l
    rw [horner]
    grind

theorem nest (z : Rat) (hz : 0 ≤ z) (hu : z ≤ 9/10) (i N n : Nat) :
    horner z 0 i N ≤ horner z 0 i (n+N) ∧
    horner z 0 i (n+N) ≤ horner z 10 i N := by
  induction N generalizing i with
  | zero => exact residual z hz hu i n
  | succ N ih =>
    obtain ⟨l,u⟩ := ih (i+1)
    simp only [Nat.add_succ,horner]
    exact ⟨Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left l (Rat.mul_nonneg hz hz)),
      Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg hz hz))⟩

def scale : Nat := 1000000000000
def floors : Nat → Nat
  | 0 => 0
  | n+1 => floors n + scale / ((n+1)*(n+1)*(n+1))
def cubic : Nat → Rat
  | 0 => 0
  | n+1 => cubic n + 1 / (↑((n+1)*(n+1)*(n+1)) : Rat)

theorem floors_lower (n : Nat) : (↑(floors n) : Rat) ≤ (↑scale : Rat) * cubic n := by
  induction n with
  | zero => rw [floors,cubic,Rat.mul_zero]; decide
  | succ n ih =>
    let d := (n+1)*(n+1)*(n+1)
    have pd : (0 : Rat) < ↑d := Rat.natCast_lt_natCast.mpr
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) (Nat.succ_pos n))
    have l : (↑(scale/d) : Rat) ≤ ↑scale * (1/↑d) := by
      apply Rat.le_of_mul_le_mul_right _ pd
      rw [Rat.mul_assoc (↑scale : Rat),Rat.div_mul_cancel (Rat.ne_of_gt pd),
        Rat.mul_one, ← Rat.natCast_mul]
      exact Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self _ _)
    rw [floors,cubic,Rat.natCast_add,Rat.mul_add]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr l)

theorem floor_cut : 1202056700000 ≤ floors 2048 := by decide +kernel

#print axioms nest
#print axioms floors_lower
#print axioms floor_cut
end Egyptian.Enclosures
