import IntegralLog
import Packing
import PeriodicMass

/-! Darboux bounds for 1/log t on the cell [2+i/r, 2+(i+1)/r].
The two bounding logarithms are harmonic sums from the mesh for 1/t.
The cell width is included in both weights. -/
namespace Egyptian.LiCell
open Egyptian.Harmonic
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {r i : Nat}

def smallLog (r i : Nat) := hsum (r+1) (r+i)
def bigLog (r i : Nat) := hsum r (r+i+1)
def lo (r i : Nat) := recp r * (1 / bigLog r i)
def hi (r i : Nat) := recp r * (1 / smallLog r i)

theorem gap (r i : Nat) : bigLog r i = recp r + smallLog r i :=
  first r (r+i) recp

theorem half (hr : 0 < r) (i : Nat) : 1/2 ≤ smallLog r i := by
  have h : mass (r+1) r (fun _ => recp (2*r)) ≤ mass (r+1) r recp := by
    apply Selberg.mono
    intro k hk
    have := List.mem_range'_1.mp hk
    exact decreasing (by omega) (by omega)
  have E (n : Nat) : mass (r+1) n (fun _ => recp (2*r)) = recp (2*r)*↑n := by
    induction n with
    | zero => simp [empty]
    | succ n ih => rw [last,ih,Rat.natCast_add]; grind
  rw [E] at h
  have u := inverse (2*r) (by omega)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
  have w : 0 ≤ mass (r+1+r) i recp :=
    sum_nonneg (fun k hk _ => Rat.le_of_lt (positive _ (by omega)))
  unfold smallLog hsum
  rw [join]
  grind

private theorem inv_range {a : Rat} (p : 1/2 ≤ a) :
    0 ≤ 1/a ∧ 1/a ≤ 2 ∧ 1/a*a = 1 := by
  have pa : 0 < a := by grind
  have e := Rat.div_mul_cancel (a := (1:Rat)) (Rat.ne_of_gt pa)
  have v : 0 < 1/a := by
    rw [Rat.div_def,Rat.one_mul]; exact Rat.inv_pos.mpr pa
  exact ⟨Rat.le_of_lt v,Rat.le_of_mul_le_mul_right (by grind) pa,e⟩

theorem inv_anti {a b : Rat} (pa : 1/2 ≤ a) (h : a ≤ b) : 1/b ≤ 1/a := by
  obtain ⟨p,_,e⟩ := inv_range pa
  have f := (inv_range (Rat.le_trans pa h)).2.2
  have w := Rat.mul_le_mul_of_nonneg_left h p
  apply Rat.le_of_mul_le_mul_right _ (show 0 < b by grind)
  grind

theorem cell (hr : 0 < r) (i : Nat) :
    0 ≤ lo r i ∧ lo r i ≤ hi r i ∧ hi r i ≤ 2*recp r ∧
    hi r i - lo r i ≤ 4*recp r*recp r := by
  have pr := Rat.le_of_lt (positive r hr)
  have a := half hr i
  have e := gap r i
  have b : smallLog r i ≤ bigLog r i := by grind
  obtain ⟨_,x,hx⟩ := inv_range a
  obtain ⟨py,y,hy⟩ := inv_range (Rat.le_trans a b)
  have delta := Rat.mul_le_mul_of_nonneg_left (inv_anti a b) pr
  have top := Rat.mul_le_mul_of_nonneg_left x pr
  have u := Rat.mul_le_mul_of_nonneg_right y pr
  have v : 1/smallLog r i - 1/bigLog r i ≤ 4*recp r := by
    apply Rat.le_of_mul_le_mul_right _ (show 0 < smallLog r i by grind)
    have a' : (1:Rat) ≤ 2*smallLog r i := by grind
    have x' := Rat.mul_le_mul_of_nonneg_left a' pr
    have h' : (1 / bigLog r i) * (recp r + smallLog r i) = 1 := by rw [← e,hy]
    rw [Rat.mul_add] at h'
    grind
  have z := Rat.mul_le_mul_of_nonneg_left v pr
  unfold lo hi
  exact ⟨Rat.mul_nonneg pr py,delta,by grind,by grind⟩

theorem refine_cell (hr : 0 < r) (i j : Nat) (ij : 2*i ≤ j) (ji : j ≤ 2*i+1) :
    lo r i ≤ 2*lo (2*r) j ∧ 2*hi (2*r) j ≤ hi r i := by
  have p := IntegralLog.doubles hr (r+i)
  have q := IntegralLog.doubles hr (r+i+1)
  have z := positive (2*r+(2*r+2*i+1)) (by omega)
  have v : smallLog r i ≤ smallLog (2*r) j ∧ bigLog (2*r) j ≤ bigLog r i := by
    unfold smallLog bigLog hsum
    unfold hsum at p q
    rw [show 2*(r+i+1)=2*(r+i)+1+1 by omega,last] at q
    rw [show 2*(r+i)=2*r+2*i by omega] at p q
    rcases (show j=2*i ∨ j=2*i+1 by omega) with h|h <;> rw [h]
    · grind
    · rw [show 2*r+(2*i+1)=2*r+2*i+1 by omega,last (2*r+1) (2*r+2*i) recp,
        last (2*r) (2*r+2*i+1) recp]
      grind
  have pr := Rat.le_of_lt (positive r hr)
  have hb : 1/2 ≤ bigLog (2*r) j := by
    have := half (show 0 < 2*r by omega) j
    have := positive (2*r) (by omega)
    rw [gap];grind
  have l := Rat.mul_le_mul_of_nonneg_left (inv_anti hb v.2) pr
  have h := Rat.mul_le_mul_of_nonneg_left (inv_anti (half hr i) v.1) pr
  unfold lo hi
  rw [← Rat.mul_assoc,← Rat.mul_assoc,IntegralLog.half r hr]
  exact ⟨l,h⟩

#print axioms gap
#print axioms half
#print axioms cell
#print axioms refine_cell
end Egyptian.LiCell
