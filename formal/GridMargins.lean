import SievedBox

namespace Egyptian.Fourth
open Egyptian.Harmonic Egyptian.SecondBoundary Egyptian.Dyadic Egyptian.Volumes
set_option maxHeartbeats 1600000

def pad (m M k : Nat) := 2*k*(M+1) + 2*k + m + (M+1) + 10
def core (X B : Nat) := X.log2/2-2*B
def outer (X : Nat) := X.log2/2+4
def Room (X B k : Nat) := 4*B+20+12*k*(4*B+10) ≤ X.log2

variable {m M k B X i j t : Nat}

theorem long_pow (h : pad m M k ≤ i) : Long M k (2^i) := by
  unfold pad at h
  have p : 1 ≤ i := by omega
  refine ⟨⟨2^(i-1),Nat.pow_pos (by decide),?_⟩,?_⟩
  · rw [Nat.mul_comm,← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel p]
  · have e : i < 2^i := Nat.lt_two_pow_self
    omega

theorem padded {B : Nat} (p : 0 < m) (px : 0 < X) (h : Room X B k)
    (e : B = pad m M k) (a : B ≤ i) (c : B ≤ j) (d : B ≤ t)
    (f : 2*i+t < 2*core X B+3*B) (g : i+j+t < 2*core X B+3*B) :
    Good m X i j t M k := by
  refine ⟨?_,long_pow (m := m) (e ▸ a),long_pow (m := m) (e ▸ c),
    long_pow (m := m) (e ▸ d)⟩
  unfold pad at e
  unfold Room at h
  unfold core at f g
  exact safe_log p px (Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := M+1))) (Nat.lt_two_pow_self (n := 2*k))
    (by omega) (by omega) (by omega)

theorem margins (pb : 0 < B) (h : Room X B k) :
    2*core X B+2 ≤ L X ∧ L X ≤ 2*outer X ∧
    2*outer X+2 ≤ 2*L X ∧ 2*outer X+2 = 2*core X B + (4*B+10) := by
  unfold Room at h
  unfold core L outer
  omega

theorem cubes (n : Nat) :
    (2*n)^3 ≤ 8*second n ∧ 8*second n ≤ (2*n+2)^3 := by
  have h := typeII_grid n
  have a := Nat.zero_le (n*n)
  grind

theorem move_cube {a b d L k : Nat} (e : b = a+d) (r : b ≤ 2*L)
    (h : 12*k*d ≤ L) : k*b^3 ≤ k*a^3 + L^3 := by
  have l : a ≤ b := by omega
  have z := Nat.mul_le_mul l l
  have w := Nat.mul_le_mul_right b l
  have t := Nat.mul_le_mul r r
  have p : a*a+a*b+b*b ≤ 12*(L*L) := by grind
  have u := Nat.mul_le_mul_left (k*d) p
  have v := Nat.mul_le_mul_right (L*L) h
  rw [e] at *
  grind

theorem sizes (pb : 0 < B) (h : Room X B k) :
    8*second (core X B) ≤ (L X)^3 ∧ (L X)^3 ≤ 8*second (outer X) ∧
    k*(8*second (outer X)) ≤ k*(8*second (core X B))+(L X)^3 := by
  obtain ⟨p,q,r,e⟩ := margins pb h
  have a := cubes (core X B)
  have b := cubes (outer X)
  refine ⟨Nat.le_trans a.2 (Nat.pow_le_pow_left p 3),
    Nat.le_trans (Nat.pow_le_pow_left q 3) b.1,?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left k b.2) (Nat.le_trans
    (move_cube (k := k) e r (by unfold Room at h; unfold L; omega)) (Nat.add_le_add_right
      (Nat.mul_le_mul_left k a.1) _))

theorem eventually_room (B k : Nat) :
    ∃ M, ∀ X : Nat, M ≤ X → 0 < X ∧ Room X B k := by
  refine ⟨2^(4*B+20+12*k*(4*B+10)),fun X hx => ?_⟩
  have p := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hx
  exact ⟨p,(Nat.le_log2 (Nat.ne_of_gt p)).mpr hx⟩

#print axioms padded
#print axioms margins
#print axioms move_cube
#print axioms sizes
#print axioms eventually_room
end Egyptian.Fourth
