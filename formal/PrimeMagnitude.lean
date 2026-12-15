import PrimeTotient

/-! The loss q/phi(q) in the main term is paid for by the logarithm
on the whole half-interval, at every mesh resolution. -/
namespace Egyptian.PrimeMagnitude
open Egyptian.LiPoint Egyptian.LiGrid Egyptian.LiCell Egyptian.PrimeMesh
open Egyptian.Harmonic
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem blocks {r : Nat} (hr : 0 < r) (t : Nat) :
    ↑t ≤ 2 * hsum (r+1) (2^t*r-r) := by
  induction t with
  | zero => simp [hsum,empty]
  | succ t ih =>
    have h : r ≤ 2^t*r := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have a := LiCell.half (r:=2^t*r) (by omega) 0
    simp only [smallLog,Nat.add_zero,hsum] at a
    unfold hsum at ih ⊢
    rw [Nat.pow_succ, Nat.mul_comm (2^t),Nat.mul_assoc,
      show 2*(2^t*r)-r=(2^t*r-r)+2^t*r by omega,join,
      show r+1+(2^t*r-r)=2^t*r+1 by omega,Rat.natCast_add]
    grind

theorem log_scale {r i t : Nat} (hr : 0 < r) (s : 2^t*r ≤ 2*(2*r+i)+1) :
    ↑(t+1) ≤ 6 * bigLog r i := by
  have a := gap r i
  have b := LiCell.half hr i
  have h := positive r hr
  cases t with
  | zero => grind
  | succ t =>
    rw [Nat.pow_succ,Nat.mul_comm (2^t),Nat.mul_assoc] at s
    have z := blocks hr t
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (show 2^t*r-r ≤ r+i by omega)
    have v : 0 ≤ mass (r+1+(2^t*r-r)) d recp :=
      sum_nonneg (fun k hk _ => Rat.le_of_lt (positive _ (by omega)))
    unfold smallLog hsum at b
    unfold smallLog hsum at a
    unfold hsum at z
    rw [eq,join] at a b
    rw [Rat.natCast_add,Rat.natCast_add]
    grind

theorem single {r i q : Nat} (hr : 0 < r) (pq : 0 < q) (s : q*r ≤ 2*(2*r+i)+1) :
    ↑q*unitWeight q*lo r i ≤ 6*recp r := by
  obtain ⟨t,u,v,_⟩ := PrimeTotient.scale q pq
  have w := log_scale hr (Nat.le_trans (Nat.mul_le_mul_right r u) s)
  have pu := (bounded pq).1
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr v) pu
  rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm (↑(phi q)),
      show unitWeight q * ↑(phi q) = 1 from inverse _ (phi_pos pq),Rat.mul_one] at a
  have p : 0 < bigLog r i := by
    have := LiCell.half hr i
    have := positive r hr
    rw [gap];grind
  have z := Rat.div_mul_cancel (a := (1:Rat)) (Rat.ne_of_gt p)
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a w) (Rat.le_of_lt (positive _ hr))
  apply Rat.le_of_mul_le_mul_right _ p
  unfold lo
  rw [Rat.mul_assoc (↑q*unitWeight q),Rat.mul_assoc (recp r),z,Rat.mul_one]
  grind

theorem partial_sum {r q a : Nat} (hr : 0 < r) (pq : 0 < q)
    (s : q*r ≤ 2*(2*r+a)+1) (d : Nat) :
    ↑q*unitWeight q*(low r (a+d)-low r a) ≤ 6*recp r*↑d := by
  unfold low
  induction d with
  | zero => simp;grind
  | succ d ih =>
    rw [← Nat.add_assoc,last,Nat.zero_add,Rat.natCast_add]
    have b := single (i:=a+d) hr pq (by omega)
    grind

theorem main_bound {x : Point} {q : Nat} (j : Nat) (pq : 0 < q) (h : q ≤ floor x) :
    0 ≤ actual x j q ∧ ↑q*actual x j q ≤ 6*↑(floor x) := by
  let r := den j
  have g := digits x j
  have l : cells (midpoint x) j ≤ cells x j := by simp only [cells,midpoint];omega
  have s : q*r ≤ 2*(2*r+cells (midpoint x) j)+1 := by
    have a := Nat.le_trans (Nat.mul_le_mul_right r h) g.1
    simp only [cells,midpoint,r] at *
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have u := partial_sum (pos j) pq s d
  have v := (grow (pos j) (cells (midpoint x) j) d).1
  rw [← e] at u v
  have t : d ≤ floor x*den j := by
    rw [Nat.add_mul,Nat.one_mul] at g
    unfold cells at e;omega
  have c := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr t)
    (Rat.le_of_lt (positive _ (pos j)))
  rw [Rat.natCast_mul,Rat.mul_comm (↑(floor x)), ← Rat.mul_assoc, inverse _ (pos j),Rat.one_mul] at c
  unfold actual li
  exact ⟨Rat.mul_nonneg (by grind) (bounded pq).1,by grind⟩

#print axioms blocks
#print axioms log_scale
#print axioms single
#print axioms main_bound
end Egyptian.PrimeMagnitude
