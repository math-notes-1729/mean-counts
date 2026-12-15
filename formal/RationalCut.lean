import CutBox

/-! Executable half-open rational intervals with a common denominator. -/
namespace Egyptian.RationalCut
open Egyptian.DyadicCut
set_option maxHeartbeats 1800000
variable {A d u v m n i : Nat}

def ceil (n d : Nat) := (n+(d-1))/d

theorem le (p : 0 < d) : ceil n d ≤ i ↔ n ≤ i*d := by
  unfold ceil
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p,Nat.succ_mul]
  omega

theorem covers (p : 0 < d) (n : Nat) : n ≤ ceil n d*d := (le p).mp (Nat.le_refl _)

theorem slack (p : 0 < d) (n : Nat) : ceil n d*d < n+d := by
  have t := Nat.div_mul_le_self (n+(d-1)) d
  unfold ceil
  omega

def endpoint (p : 0 < d) (l : A*d ≤ n) (h : n ≤ 2*A*d) : Cut A where
  grid := fun j => ceil (n*2^j) d
  lower := by
    intro j
    have t := Nat.mul_le_mul_right (2^j) l
    rw [show A*d*2^j=A*2^j*d by grind] at t
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans t (covers p _)) p
  upper := by
    intro j
    rw [le p,show 2*A*2^j*d=2*A*d*2^j by grind]
    exact Nat.mul_le_mul_right _ h
  refine := by
    intro j
    have a := covers p (n*2^j)
    have b := slack p (n*2^j)
    have c := covers p (n*2^(j+1))
    have z : n*2^(j+1) = 2*(n*2^j) := by rw [Nat.pow_succ];grind
    rw [z] at c ⊢
    constructor
    · rw [le p,Nat.mul_assoc]
      omega
    · have t : 2*ceil (n*2^j) d*d < (ceil (2*(n*2^j)) d+2)*d := by
        rw [Nat.mul_assoc,Nat.add_mul]
        omega
      have := Nat.lt_of_mul_lt_mul_right t
      omega

def interval (p : 0 < d) (l : A*d ≤ u) (o : u ≤ v) (h : v ≤ 2*A*d) : Span A where
  left := endpoint p l (Nat.le_trans o h)
  right := endpoint p (Nat.le_trans l o) h
  order := fun j => (le p).mpr (Nat.le_trans (Nat.mul_le_mul_right (2^j) o) (covers p _))

theorem indices (p : 0 < d) (l : A*d ≤ u) (o : u ≤ v) (h : v ≤ 2*A*d) (j i : Nat) :
    let s := interval p l o h
    (s.left.grid j ≤ i ∧ i < s.right.grid j) ↔ u*2^j ≤ i*d ∧ i*d < v*2^j := by
  dsimp only [interval,endpoint]
  rw [le p,← Nat.not_le,le p,Nat.not_le]

theorem member (p : 0 < d) (l : A*d ≤ u) (o : u ≤ v) (h : v ≤ 2*A*d) (i : Nat) :
    captures (interval p l o h) i ↔ u ≤ i*d ∧ i*d < v := by
  simpa only [captures,Nat.pow_zero,Nat.mul_one] using indices p l o h 0 i

#print axioms covers
#print axioms slack
#print axioms indices
#print axioms member
end Egyptian.RationalCut
