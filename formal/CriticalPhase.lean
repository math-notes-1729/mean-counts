import CriticalOrders

/-! The argument of the character is obtained from the symmetric
matrix, the centre numerator and the actual dilated column. The
bound is uniform in all pairs of bounded rational phase tables. -/
namespace Egyptian.Critical
set_option maxHeartbeats 1500000
variable {L D N : Nat} {u v : Nat → Rat}

def Table (L : Nat) (u : Nat → Rat) := ∀ i, i < L → -1 ≤ u i ∧ u i ≤ 1
def phases (L : Nat) (u : Nat → Rat) : Family := fun _ a b r s t i j =>
  u (((a*r+b*s)*i + (a*s+b*t)*j)%L)
def paired (L D N : Nat) (u v : Nat → Rat) :=
  allOrders L D N (phases L u) + allOrders L D N (phases L v)

theorem argument (L a b r s t i j : Nat) (u : Nat → Rat) (n : Nat) :
    phases L u n a b r s t i j = u ((a*(r*i+s*j) + b*(s*i+t*j))%L) := by
  unfold phases
  have e : (a*r+b*s)*i+(a*s+b*t)*j = a*(r*i+s*j) + b*(s*i+t*j) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  rw [e]

theorem phase_bound (pl : 0 < L) (h : Table L u) : Bounded L (phases L u) := by
  intro n a b r s t
  refine ⟨fun i j => h _ (Nat.mod_lt _ pl),fun i j => ?_,fun i j => ?_⟩
  · unfold phases
    rw [Nat.mul_add,Nat.add_right_comm,Nat.add_mul_mod_self_right]
  · unfold phases
    rw [Nat.mul_add,← Nat.add_assoc,Nat.add_mul_mod_self_right]

theorem low_centres (pl : 0 < L) (le : D ≤ N) (h : Table L u) (g : Table L v) :
    ↑L*↑D*paired L D N u v ≤ 32 := by
  have a := total pl le (phase_bound pl h)
  have b := total pl le (phase_bound pl g)
  unfold paired
  grind

#print axioms argument
#print axioms low_centres
end Egyptian.Critical
