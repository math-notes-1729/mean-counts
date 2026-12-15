import LiGrid

/-! A nonnegative endpoint is encoded by its exact dyadic floors.
The final hypothesis on the digits excludes the noncanonical trailing ones. -/
namespace Egyptian.LiPoint
open Egyptian.Harmonic Egyptian.LiGrid Egyptian.Enclosures
set_option autoImplicit false
set_option maxHeartbeats 1400000

structure Point where
  tick : Nat → Nat
  step : ∀ j, 2*tick j ≤ tick (j+1) ∧ tick (j+1) ≤ 2*tick j+1
  canonical : ∀ j, ∃ k, j ≤ k ∧ tick (k+1) = 2*tick k

def den (j : Nat) := 2^j
theorem pos (j : Nat) : 0 < den j := Nat.pow_pos (by decide)
theorem twice (j : Nat) : den (j+1) = 2*den j := by
  unfold den; rw [Nat.pow_succ,Nat.mul_comm]

def integer (n : Nat) : Point where
  tick j := n*den j
  step j := by rw [twice,Nat.mul_left_comm]; omega
  canonical j := ⟨j,Nat.le_refl _,by rw [twice,Nat.mul_left_comm]⟩

def midpoint (x : Point) : Point where
  tick j := x.tick j / 2
  step j := by have := x.step j; omega
  canonical j := by
    obtain ⟨k,hk,ek⟩ := x.canonical j
    have := x.step (k+1)
    exact ⟨k+1,by omega,by omega⟩

def floor (x : Point) := x.tick 0
def cells (x : Point) (j : Nat) := x.tick j - 2*den j
def li (x : Point) (j : Nat) := low (den j) (cells x j)
def cap (x : Point) (j : Nat) := high (den j) (cells x j)

theorem digits (x : Point) (j : Nat) :
    floor x*den j ≤ x.tick j ∧ x.tick j < (floor x+1)*den j := by
  induction j with
  | zero => simp [den,floor]
  | succ j ih =>
    have := x.step j
    rw [twice,Nat.mul_left_comm (floor x),Nat.mul_left_comm (floor x+1)]
    omega

theorem nest (x : Point) {j k : Nat} (h : j ≤ k) :
    li x j ≤ li x k ∧ cap x k ≤ cap x j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ i ih =>
    let k := j+i
    have s := x.step k
    have u : 2*cells x k ≤ cells x (k+1) ∧ cells x (k+1) ≤ 2*cells x k+1 := by
      unfold cells;rw [twice];omega
    have v : li x k ≤ li x (k+1) ∧ cap x (k+1) ≤ cap x k := by
      unfold li cap
      rw [twice]
      exact finer (pos k) u.1 u.2
    exact ⟨Rat.le_trans ih.1 v.1,Rat.le_trans v.2 ih.2⟩

def bracket (x : Point) (f : Nat → Rat) := ∀ j, li x j ≤ f j ∧ f j ≤ cap x j

theorem endpoints (x : Point) : bracket x (li x) ∧ bracket x (cap x) := by
  have h (j : Nat) : li x j ≤ cap x j := (enclose (pos j) (cells x j)).1
  exact ⟨fun j => ⟨Rat.le_refl,h j⟩,fun j => ⟨h j,Rat.le_refl⟩⟩

theorem mesh_bound (x : Point) {f g : Nat → Rat} (hf : bracket x f) (hg : bracket x g)
    (d m n : Nat) (hm : (4*(floor x+1)+2)*d ≤ m) (hn : (4*(floor x+1)+2)*d ≤ n) :
    ↑d*(f m-g n) ≤ 1 := by
  let k := (4*(floor x+1)+2)*d
  have a := Rat.le_trans (hf m).2 (nest x (j:=k) hm).2
  have b := Rat.le_trans (nest x (j:=k) hn).1 (hg n).1
  have u : cap x k-li x k ≤ ↑(4*(floor x+1)+2)*recp (den k) :=
    width (pos k) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt (digits x k).2))
  have v := Rat.mul_le_mul_of_nonneg_left
    (show f m-g n ≤ ↑(4*(floor x+1)+2)*recp (den k) by grind)
    (Rat.natCast_nonneg (a:=d))
  have h : k < den k := Nat.lt_two_pow_self
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_lt h))
    (Rat.le_of_lt (positive _ (pos k)))
  rw [inverse _ (pos k),show k = (4*(floor x+1)+2)*d from rfl, Rat.natCast_mul] at z
  grind

theorem cauchy (x : Point) : CauchyQ (li x) :=
  fun d => ⟨_,mesh_bound x (endpoints x).1 (endpoints x).1 d⟩

theorem rounding (x : Point) (j : Nat) :
    0 ≤ li x j - li (integer (floor x)) j ∧ li x j - li (integer (floor x)) j ≤ 2 := by
  have h : cells (integer (floor x)) j ≤ cells x j ∧
      cells x j < cells (integer (floor x)) j + den j := by
    have a := digits x j
    rw [Nat.add_mul,Nat.one_mul] at a
    have := pos j
    simp only [cells,integer];omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h.1
  have b := grow (pos j) (cells (integer (floor x)) j) d
  rw [← e] at b
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (show d ≤ den j by omega))
    (Rat.le_of_lt (positive _ (pos j)))
  rw [inverse _ (pos j)] at z
  unfold li;grind

#print axioms digits
#print axioms nest
#print axioms mesh_bound
#print axioms cauchy
#print axioms rounding
end Egyptian.LiPoint
