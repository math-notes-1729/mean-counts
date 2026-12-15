import WindowRoom

/-! Natural-number budgets before applying the two rational discounts. -/
namespace Egyptian.WindowScale
open Egyptian.LogBlocks
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {N J C R i j s k w : Nat}

def volume (i j : Nat) := 2^i * 2^j

def mainCost (i j s n k m D R : Nat) :=
  2^60*((6*2^i*2^j)*D^R*(s*n+1024^m*k+1))

def tailCost (i j s R : Nat) :=
  ((2*2^i*2^j)*(4*(16*s+1)))*(2^60*(6*2^i*2^j*((i+j)/4+1)^R))

theorem main_size (h : Budget C R N J) (i j : Nat) :
    mainCost i j (step N J) (J^2) (first J) (J/40) (bound C J) R ≤
      volume i j * N * lever J := by
  have a := Nat.mul_le_mul_left (2^60) (Nat.mul_le_mul_left
    (6*2^i*2^j*bound C J^R) (height h))
  apply Nat.le_trans a
  have b := Nat.mul_le_mul_left (volume i j * N) h.small
  apply Nat.le_trans _ b
  unfold major volume bound
  rw [Nat.mul_pow]
  exact Nat.le_of_eq (by grind)

theorem tail_size (h : Budget C R N J) (scale : i+j ≤ C*N) :
    tailCost i j (step N J) R ≤ (volume i j)^2 * N^(R+2) := by
  have pn := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h.lo
  have v : step N J ≤ N := Nat.div_le_self _ _
  have t : 16*step N J+1 ≤ 17*N := by omega
  have u : (i+j)/4+1 ≤ (C+1)*N := by rw [Nat.add_mul];omega
  have a := Nat.mul_le_mul
    (Nat.mul_le_mul_left (2*2^i*2^j) (Nat.mul_le_mul_left 4 t))
    (Nat.mul_le_mul_left (2^60) (Nat.mul_le_mul_left (6*2^i*2^j) (Nat.pow_le_pow_left u R)))
  apply Nat.le_trans a
  have b := Nat.mul_le_mul_left ((volume i j)^2 * N^(R+1)) h.large
  rw [Nat.mul_assoc ((volume i j)^2) (N^(R+1)) N,← Nat.pow_succ] at b
  apply Nat.le_trans _ b
  unfold minor volume
  rw [Nat.mul_pow (C+1) N,Nat.pow_succ N R,Nat.pow_two]
  exact Nat.le_of_eq (by grind)

theorem main_discount {a q : Nat} (h : Budget C R N J) (e : a ≤ q*N*lever J) :
    (↑(lever J):Rat)*(↑a*(5/6:Rat)^(J/40)) ≤ ↑(q*N:Nat) := by
  have u := Rat.natCast_le_natCast.mpr e
  rw [Rat.natCast_mul] at u
  have t := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right u (Rat.pow_nonneg (n:=J/40) (by decide +kernel : (0:Rat) ≤ 5/6)))
    (Rat.natCast_nonneg (a:=lever J))
  have g := Rat.mul_le_mul_of_nonneg_left (main_decay h.big) (Rat.natCast_nonneg (a:=q*N))
  rw [Rat.natCast_mul,Rat.mul_one] at g
  exact Rat.le_trans t (by grind)

theorem error_discount {a q e : Nat} (h : Budget C R N J) (cost : a ≤ q^2*N^(R+2))
    (loss : (↑e:Rat)^2 ≤ ↑a*(32/33:Rat)^(J^2)) : e ≤ q := by
  have u := Rat.natCast_le_natCast.mpr cost
  rw [Rat.natCast_mul] at u
  have t := Rat.le_trans loss (Rat.mul_le_mul_of_nonneg_right u (Rat.pow_nonneg (by decide +kernel)))
  have g := Rat.mul_le_mul_of_nonneg_left (tail_decay h.hi h.room) (Rat.natCast_nonneg (a:=q^2))
  rw [Rat.mul_one] at g
  rw [Rat.mul_assoc,← Rat.natCast_pow] at t
  exact LogSaving.reflect (by decide : 0 < 2) (Rat.natCast_le_natCast.mp (Rat.le_trans t g))

set_option exponentiation.threshold 1100 in
theorem finish {u q a b e : Nat} (h : Budget C R N J)
    (ua : a ≤ q*N*lever J) (ub : b ≤ q^2*N^(R+2))
    (sel : (↑u:Rat) ≤ ↑a*(5/6)^(J/40)+(↑e:Rat))
    (loss : (↑e:Rat)^2 ≤ ↑b*(32/33:Rat)^(J^2)) :
    u^1000 ≤ (2*q)^1000 * N^999 := by
  obtain ⟨l,g⟩ := lever_bounds h.big h.lo h.hi
  have er := error_discount h ub loss
  have m := main_discount h ua
  have k := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul l er)
  rw [Rat.natCast_mul,Nat.mul_comm N q] at k
  have a' := Rat.mul_le_mul_of_nonneg_left sel (Rat.natCast_nonneg (a:=lever J))
  have b' : (↑(lever J * u):Rat) ≤ ↑(2*q*N:Nat) := by
    rw [Rat.natCast_mul,Nat.mul_assoc,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  have z := Nat.pow_le_pow_left (Rat.natCast_le_natCast.mp b') 1000
  rw [Nat.mul_pow,Nat.mul_pow (2*q)] at z
  have t := Nat.le_trans (Nat.mul_le_mul_right _ g) z
  rw [Nat.pow_succ N 999,← Nat.mul_assoc,Nat.mul_comm _ N] at t
  exact Nat.le_of_mul_le_mul_left t
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h.lo)

#print axioms main_size
#print axioms tail_size
#print axioms main_discount
#print axioms error_discount
#print axioms finish
end Egyptian.WindowScale
