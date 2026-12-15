import LogBlocks
import LogSaving
import FiniteTilt

/-! Absorb arbitrary fixed polynomial losses in the two geometric savings. -/
namespace Egyptian.WindowScale
open Egyptian.LogBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1100
set_option maxHeartbeats 2100000
variable {N J C R i j s k w : Nat}

def lever (J : Nat) := 2^(J/1000+1)

theorem lever_bounds (h : 1000 ≤ J) (lo : 2^J ≤ N) (hi : N < 2^(J+1)) :
    lever J ≤ N ∧ N ≤ (lever J)^1000 := by
  refine ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (small_root h)) lo,?_⟩
  rw [lever,← Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_lt hi) (Nat.pow_le_pow_right (by decide) (root_budget J))

theorem powers_fall {x : Rat} (hx : 0 ≤ x) (hu : x ≤ 1) {m n : Nat} (h : m ≤ n) :
    x^n ≤ x^m := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction b with
  | zero => exact Rat.le_refl
  | succ b ih =>
    rw [Nat.add_succ,Rat.pow_succ]
    have a := Rat.mul_le_mul_of_nonneg_left hu (Rat.pow_nonneg (n:=m+b) hx)
    rw [Rat.mul_one] at a
    exact Rat.le_trans a ih

theorem geometric {x : Rat} {b l m : Nat} (hx : 0 ≤ x) (hu : x ≤ 1)
    (step : x^b*2 ≤ 1) (h : b*l ≤ m) :
    (↑(2^l:Nat):Rat)*x^m ≤ 1 := by
  have a : (↑(2^l:Nat):Rat)*x^(b*l) ≤ 1 := by
    clear h
    induction l with
    | zero => simp [Rat.pow_zero]
    | succ l ih =>
      have t := Rat.mul_le_mul_of_nonneg_left step
        (Rat.mul_nonneg (Rat.natCast_nonneg (a:=2^l)) (Rat.pow_nonneg (n:=b*l) hx))
      rw [Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat,Nat.mul_succ,RationalTilt.power_add]
      grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (powers_fall hx hu h) Rat.natCast_nonneg) a

theorem main_decay (h : 1000 ≤ J) :
    (↑(lever J * lever J):Rat)*(5/6)^ (J/40) ≤ 1 := by
  have u := geometric (by decide +kernel : (0:Rat) ≤ 5/6) (by decide +kernel)
    density_block (block_budget h)
  rw [Nat.mul_two,Nat.pow_add] at u
  exact u

theorem tail_room (h : 64*(R+2) ≤ J) : 32*((J+1)*(R+2)) ≤ J^2 := by
  have g := Nat.mul_le_mul_left J h
  have k := Nat.mul_le_mul_right (R+2) (show J+1 ≤ 2*J by omega)
  rw [Nat.pow_two]
  have t := Nat.mul_le_mul_left 32 k
  apply Nat.le_trans t
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm 64 J,Nat.mul_assoc]
  exact g

theorem tail_decay (hi : N < 2^(J+1)) (h : 64*(R+2) ≤ J) :
    (↑(N^(R+2)):Rat)*(32/33)^(J^2) ≤ 1 := by
  have u := geometric (by decide +kernel : (0:Rat) ≤ 32/33) (by decide +kernel)
    tail_block (tail_room h)
  have v := Nat.pow_le_pow_left (Nat.le_of_lt hi) (R+2)
  rw [← Nat.pow_mul] at v
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr v)
    (Rat.pow_nonneg (by decide +kernel))) u

def major (C R : Nat) := (2^60*6*3) * (4*(C+2))^R
def minor (C R : Nat) := (2*4*17) * (2^60 * (6*(C+1)^R))

structure Budget (C R N J : Nat) : Prop where
  big : 1000 ≤ J
  lo : 2^J ≤ N
  hi : N < 2^(J+1)
  denom : J^14 ≤ N
  small : major C R * (J^14)^R ≤ lever J
  large : minor C R ≤ N
  room : 64*(R+2) ≤ J

theorem eventual (C R : Nat) : ∃ M, ∀ N ≥ M, Budget C R N N.log2 := by
  let a := max 1000 (max (64*(R+2)) (major C R))
  let r := (14*R+1)*1000
  refine ⟨max (2^a) (max (minor C R) (LogSaving.threshold r)),?_⟩
  intro N h
  have s : 2^a ≤ N := by omega
  have p : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) s
  have v := (Nat.le_log2 (Nat.ne_of_gt p)).mpr s
  have b : 1000 ≤ N.log2 := by omega
  have lo := Nat.log2_self_le (Nat.ne_of_gt p)
  have hi := Nat.lt_log2_self (n:=N)
  have ar := LogSaving.power (a:=r) (X:=N) (by omega)
  have y : N.log2^14 ≤ N := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ N.log2) 14)
    (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (show 14 ≤ r by omega)) ar)
  refine ⟨b,lo,hi,y,?_,by omega,by omega⟩
  have e : N.log2^(14*R+1) ≤ lever N.log2 := by
    apply LogSaving.reflect (show 0 < 1000 by decide)
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ N.log2) r)
      (Nat.le_trans ar (lever_bounds b lo hi).2)
  rw [Nat.pow_succ',Nat.pow_mul] at e
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show major C R ≤ N.log2 by omega)) e

#print axioms lever_bounds
#print axioms powers_fall
#print axioms geometric
#print axioms main_decay
#print axioms tail_room
#print axioms tail_decay
#print axioms eventual
end Egyptian.WindowScale
