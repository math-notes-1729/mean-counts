import Endpoint
/-! Cauchy representatives for the seven logarithms and zeta(3).
All tolerances and strict gaps are expressed in rational arithmetic. -/
namespace Egyptian.Enclosures
set_option maxHeartbeats 1200000

/-- Quantify over both orders of m,n. The tolerances 1/d are cofinal. -/
def CauchyQ (a : Nat → Rat) :=
  ∀ d : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → (↑d : Rat)*(a m-a n) ≤ 1

theorem decay (z : Rat) (hz : 0 ≤ z) (hu : z ≤ 9/10) (i n : Nat) :
    let w := horner z 10 i n - horner z 0 i n
    0 ≤ w ∧ w ≤ 10 ∧ (↑n : Rat)*w ≤ 60 := by
  induction n generalizing i with
  | zero =>
    simp only [horner]
    decide +kernel
  | succ n ih =>
    let w := horner z 10 (i+1) n - horner z 0 (i+1) n
    have eq : horner z 10 i (n+1) - horner z 0 i (n+1) = z*z*w := by
      rw [horner,horner]; unfold w; grind
    have a : 0 ≤ w ∧ w ≤ 10 ∧ (↑n : Rat)*w ≤ 60 := ih (i+1)
    have zu := Rat.mul_le_mul_of_nonneg_left hu hz
    have sq : z*z ≤ 81/100 := by grind
    have nn := Rat.mul_nonneg hz hz
    have p := Rat.mul_nonneg nn a.1
    have x := Rat.mul_le_mul_of_nonneg_left a.2.1 nn
    have y := Rat.mul_le_mul_of_nonneg_left a.2.2 nn
    dsimp only
    rw [eq,Rat.natCast_add]
    grind

theorem logarithm_cauchy (z : Rat) (hz : 0 ≤ z) (hu : z ≤ 9/10) :
    CauchyQ (fun m => horner z 0 0 m) := by
  intro d
  refine ⟨60*d,?_⟩
  intro m n hm hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have a := (nest z hz hu 0 (60*d) r).2
  have b := (nest z hz hu 0 (60*d) s).1
  have c := (decay z hz hu 0 (60*d)).2.2
  rw [Rat.natCast_mul] at c
  dsimp only
  rw [Nat.add_comm (60*d) r, Nat.add_comm (60*d) s]
  have p := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := d))
  have q := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a := d))
  grind

private theorem succ_pos (j : Nat) : (0 : Rat) < ↑(j+1) :=
  Rat.natCast_lt_natCast.mpr (Nat.succ_pos j)

private theorem telescope (j : Nat) (hj : 0 < j) :
    cubic j ≤ cubic (j+1) ∧
    cubic (j+1) + 1/(↑(j+1) : Rat) ≤ cubic j + 1/(↑j : Rat) := by
  let a : Rat := ↑j
  let b : Rat := ↑(j+1)
  have pa : 0 < a := Rat.natCast_lt_natCast.mpr hj
  have pb : 0 < b := succ_pos j
  have e : b = a+1 := Rat.natCast_add j 1
  have pab : 0 < a*b := by
    have := Rat.mul_lt_mul_of_pos_left pb pa
    rwa [Rat.mul_zero] at this
  have pbb : 0 < b*b := by
    have := Rat.mul_lt_mul_of_pos_left pb pb
    rwa [Rat.mul_zero] at this
  have pbbb : 0 < b*b*b := by
    have := Rat.mul_lt_mul_of_pos_left pb pbb
    rwa [Rat.mul_zero] at this
  have ea := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt pa)
  have eb := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt pb)
  have et := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt pbbb)
  have u : 0 ≤ 1/(b*b*b) := by
    apply Rat.le_of_mul_le_mul_right _ pbbb
    rw [Rat.zero_mul,et]
    decide +kernel
  have aa : a ≤ b*b := by
    have := Rat.le_of_lt pa
    have := Rat.mul_nonneg (Rat.le_of_lt pa) (Rat.le_of_lt pa)
    grind
  have sub : 1/(b*b*b) * (a*b) ≤ 1 := by
    have v := Rat.mul_le_mul_of_nonneg_right aa (Rat.le_of_lt pb)
    have := Rat.mul_le_mul_of_nonneg_left v u
    rwa [et] at this
  rw [cubic, Rat.natCast_mul, Rat.natCast_mul]
  change cubic j ≤ cubic j + 1/(b*b*b) ∧
    cubic j + 1/(b*b*b) + 1/b ≤ cubic j + 1/a
  refine ⟨by grind,?_⟩
  apply Rat.le_of_mul_le_mul_right _ pab
  have ea' := congrArg (fun x => x*b) ea
  have eb' := congrArg (fun x => x*a) eb
  grind

private theorem z_tail (N k : Nat) (hp : 0 < N) :
    cubic N ≤ cubic (N+k) ∧
    cubic (N+k) + 1/(↑(N+k) : Rat) ≤ cubic N + 1/(↑N : Rat) := by
  induction k with
  | zero => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ k ih =>
    have a := telescope (N+k) (by omega)
    exact ⟨Rat.le_trans ih.1 a.1, Rat.le_trans a.2 ih.2⟩

theorem cubic_cauchy : CauchyQ cubic := by
  intro d
  refine ⟨d+1,?_⟩
  intro m n hm hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have a := (z_tail (d+1) r (by omega)).2
  have b := (z_tail (d+1) s (by omega)).1
  have nonneg (x : Rat) (h : 0 < x) : 0 ≤ 1/x := by
    apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt h)]
    decide +kernel
  have nn := nonneg _ (Rat.natCast_lt_natCast.mpr (by omega : 0 < d+1+r))
  have df : cubic (d+1+r)-cubic (d+1+s) ≤ 1/(↑(d+1) : Rat) := by grind
  have p := Rat.mul_le_mul_of_nonneg_left df (Rat.natCast_nonneg (a := d))
  have pd := succ_pos d
  have q := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_succ d)) (nonneg _ pd)
  have eq := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt pd)
  grind

def logApprox (b : Rat) (n : Nat) := horner ((b-1)/(b+1)) 0 0 n
def areaApprox (n : Nat) :=
  areas (logApprox 2 n) (logApprox 3 n) (logApprox 5 n) (logApprox 7 n)
    (logApprox 13 n) (logApprox 17 n) (logApprox 19 n)

/-- A strictly positive, uniform rational separation of the two sides of
the cross-multiplied inequality. It remains strict on taking limits. -/
theorem separated (m n : Nat) (hm : 128 ≤ m) (hn : 2048 ≤ n) :
    9*areaApprox m + 1/10000000 ≤ (3976484/1000000)*(7*cubic n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 128]
  have h := (uniform_endpoint k k k k k k k n hn).1
  have z := zeta_floor n hn
  unfold areaApprox logApprox
  rw [show ((2:Rat)-1)/(2+1) = 1/3 by decide +kernel,
      show ((3:Rat)-1)/(3+1) = 1/2 by decide +kernel,
      show ((5:Rat)-1)/(5+1) = 2/3 by decide +kernel,
      show ((7:Rat)-1)/(7+1) = 3/4 by decide +kernel,
      show ((13:Rat)-1)/(13+1) = 6/7 by decide +kernel,
      show ((17:Rat)-1)/(17+1) = 8/9 by decide +kernel,
      show ((19:Rat)-1)/(19+1) = 9/10 by decide +kernel]
  unfold H at h
  grind

#print axioms logarithm_cauchy
#print axioms cubic_cauchy
#print axioms separated
end Egyptian.Enclosures
