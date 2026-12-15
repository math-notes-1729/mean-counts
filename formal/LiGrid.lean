import LiCell

/-! Prefix integrals of 1/log t. The index t counts whole mesh cells after 2.
The upper sum also covers a possible fractional cell at the right end. -/
namespace Egyptian.LiGrid
open Egyptian.Harmonic Egyptian.LiCell
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {r t t' : Nat}

def low (r t : Nat) := mass 0 t (lo r)
def high (r t : Nat) := mass 0 (t+1) (hi r)

theorem grow (hr : 0 < r) (t d : Nat) :
    low r t ≤ low r (t+d) ∧ low r (t+d) - low r t ≤ 2*recp r*↑d := by
  unfold low
  induction d with
  | zero => simp; grind
  | succ d ih =>
    rw [← Nat.add_assoc,last,Rat.natCast_add]
    have h := cell hr (0+(t+d))
    grind

theorem whole (hr : 0 < r) (t : Nat) :
    low r t ≤ mass 0 t (hi r) ∧
    mass 0 t (hi r) - low r t ≤ 4*recp r*recp r*↑t := by
  unfold low
  induction t with
  | zero => simp [empty]; grind
  | succ t ih =>
    rw [last,last,Rat.natCast_add]
    have h := cell hr (0+t)
    grind

theorem enclose (hr : 0 < r) (t : Nat) :
    low r t ≤ high r t ∧ high r t - low r t ≤ 4*recp r*recp r*↑t + 2*recp r := by
  unfold high
  rw [last]
  have := whole hr t
  have h := cell hr (0+t)
  grind

theorem double_grid (hr : 0 < r) (t : Nat) :
    low r t ≤ low (2*r) (2*t) ∧ mass 0 (2*t) (hi (2*r)) ≤ mass 0 t (hi r) := by
  unfold low
  induction t with
  | zero => simp [empty]
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega]
    simp only [last 0 t, last 0 (2*t+1),last 0 (2*t), Nat.zero_add]
    have a := refine_cell hr t (2*t) (by omega) (by omega)
    have b := refine_cell hr t (2*t+1) (by omega) (by omega)
    grind

theorem finer (hr : 0 < r) (h : 2*t ≤ t') (k : t' ≤ 2*t+1) :
    low r t ≤ low (2*r) t' ∧ high (2*r) t' ≤ high r t := by
  obtain ⟨l,_⟩ := double_grid hr t
  have u := (double_grid hr (t+1)).2
  rw [show 2*(t+1)=2*t+1+1 by omega] at u
  have s : 0 < 2*r := by omega
  unfold high
  rcases (show t'=2*t ∨ t'=2*t+1 by omega) with b|b <;> rw [b]
  · rw [last] at u
    have c := cell s (0+(2*t+1))
    exact ⟨l,by grind⟩
  · exact ⟨Rat.le_trans l (grow s (2*t) 1).1,u⟩

theorem width (hr : 0 < r) {B : Nat} (h : t ≤ B*r) :
    high r t - low r t ≤ ↑(4*B+2)*recp r := by
  have x := (enclose hr t).2
  have pr := Rat.le_of_lt (positive r hr)
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat) ≤ 4) pr) pr)
  rw [Rat.natCast_mul] at a
  have e : 4 * recp r * recp r * ((↑B:Rat)*↑r) = 4 * ↑B * recp r := by
    rw [show 4 * recp r * recp r * ((↑B:Rat)*↑r) =
      4 * ↑B * recp r * (recp r * ↑r) by grind, inverse r hr,Rat.mul_one]
  rw [e] at a
  rw [Rat.natCast_add,Rat.natCast_mul]
  grind

#print axioms grow
#print axioms enclose
#print axioms finer
#print axioms width
end Egyptian.LiGrid
