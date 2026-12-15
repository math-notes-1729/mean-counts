import BandSum

/-! Finite transfer for the distribution hypothesis of Sections 7 and 9.
The real logarithmic integral divided by phi(q) is represented here by
an arbitrary rational approximant at each endpoint. No distribution
theorem or limit theorem is assumed as an axiom. -/
namespace Egyptian.PrimeTransfer
open Egyptian.Finite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

def inClass (q r n : Nat) := prime n && decide (n % q = r)
def count (q r N : Nat) := Band.count (inClass q r) (fun _ => 1) N
def interval (q r N : Nat) := Band.inc (inClass q r) (fun _ => 1) N
def units (q : Nat) := (List.range q).filter fun r => decide (Nat.gcd r q = 1)

def larger (a b : Rat) := if a ≤ b then b else a

def top (f : Nat → Rat) : List Nat → Rat
  | [] => 0
  | i :: xs => larger (f i) (top f xs)

theorem top_nn (f : Nat → Rat) (xs : List Nat) : 0 ≤ top f xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih => rw [top]; unfold larger; split <;> grind

theorem top_le (f : Nat → Rat) (xs : List Nat) (M : Rat)
    (nn : 0 ≤ M) (h : ∀ i ∈ xs, f i ≤ M) : top f xs ≤ M := by
  induction xs with
  | nil => exact nn
  | cons i xs ih =>
    have u := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have v := h i (by simp)
    rw [top]; unfold larger; split <;> grind

theorem le_top (f : Nat → Rat) (xs : List Nat) (i : Nat)
    (h : i ∈ xs) : f i ≤ top f xs := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    rw [List.mem_cons] at h
    rw [top]; unfold larger; split <;> grind

abbrev Main := Nat → Nat → Rat

def prefixMax (m : Main) (N q : Nat) :=
  top (fun y => top (fun r => ((↑(count q r y) : Rat) - m y q).abs)
    (units q)) (List.range (N+1))

def error (m : Main) (N q : Nat) :=
  top (fun r => ((↑(interval q r N) : Rat) - (m N q - m (N/2) q)).abs)
    (units q)

theorem prefixMax_bound (m : Main) (N q y r : Nat) (hy : y ≤ N) (hr : r ∈ units q) :
    ((↑(count q r y) : Rat) - m y q).abs ≤ prefixMax m N q := by
  exact Rat.le_trans (le_top _ (units q) r hr)
    (le_top _ (List.range (N+1)) y (List.mem_range.mpr (by omega)))

private theorem abs_sub (x y J : Rat) (u : x.abs ≤ J) (v : y.abs ≤ J) :
    (x-y).abs ≤ 2*J := by
  by_cases a : 0 ≤ x <;> by_cases b : 0 ≤ y <;> by_cases c : 0 ≤ x-y
    <;> (first | rw [Rat.abs_of_nonneg a] at u | rw [Rat.abs_of_nonpos (by grind : x ≤ 0)] at u)
    <;> (first | rw [Rat.abs_of_nonneg b] at v | rw [Rat.abs_of_nonpos (by grind : y ≤ 0)] at v)
    <;> (first | rw [Rat.abs_of_nonneg c] | rw [Rat.abs_of_nonpos (by grind : x-y ≤ 0)])
    <;> grind

theorem endpoint (m : Main) (N q : Nat) :
    error m N q ≤ 2 * prefixMax m N q := by
  apply top_le
  · exact Rat.mul_nonneg (by decide) (top_nn _ _)
  intro r hr
  have h : count q r N = count q r (N/2) + interval q r N :=
    Band.split _ _ _
  have v := abs_sub _ _ _ (prefixMax_bound m N q N r (Nat.le_refl _) hr)
    (prefixMax_bound m N q (N/2) r (Nat.div_le_self _ _) hr)
  rw [h,Rat.natCast_add] at v
  rw [show (↑(interval q r N) : Rat) - (m N q - m (N/2) q) =
    (↑(count q r (N/2)) + ↑(interval q r N) - m N q) -
    (↑(count q r (N/2)) - m (N/2) q) by grind]
  exact v


def total (L : List Nat) (f : Nat → Rat) := (L.map f).sum

private theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have a : 0 ≤ -x := by grind
    have := Rat.mul_nonneg a a
    grind

private theorem quadratic (b d q S T : Rat) (pq : 0 < q) :
    2*S*T*(b*d) ≤ S*S*(b*b/q) + T*T*(q*d*d) := by
  have e := Rat.div_mul_cancel (a:=b*b) (show q ≠ 0 by grind)
  have u := congrArg (fun x => S*S*x) e
  have h := square (S*b-T*q*d)
  apply Rat.le_of_mul_le_mul_right _ pq
  grind

private theorem combine (A B Z : Rat) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ S T : Rat, 2*S*T*Z ≤ S*S*A + T*T*B) :
    Z*Z ≤ A*B := by
  by_cases a : 0 < A
  · have := h Z A
    apply Rat.le_of_mul_le_mul_right _ a
    grind
  by_cases b : 0 < B
  · have := h B Z
    apply Rat.le_of_mul_le_mul_right _ b
    grind
  have := h Z 1
  rw [show A = 0 by grind,show B = 0 by grind] at this ⊢
  simp only [Rat.mul_zero,Rat.add_zero] at this ⊢
  grind

private theorem total_nn (L : List Nat) (f : Nat → Rat)
    (h : ∀ q ∈ L, 0 ≤ f q) : 0 ≤ total L f := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    exact Rat.add_nonneg (h a (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem total_quad (L : List Nat) (b d : Nat → Rat) (p : ∀ q ∈ L, 0 < q)
    (S T : Rat) :
    2*S*T*total L (fun q => b q*d q) ≤
    S*S*total L (fun q => b q*b q/↑q) + T*T*total L (fun q => ↑q*d q*d q) := by
  induction L with
  | nil => simp [total]; grind
  | cons a l ih =>
    have u := quadratic (b a) (d a) (↑a) S T (Rat.natCast_lt_natCast.mpr (p a (by simp)))
    have v := ih (fun i hi => p i (List.mem_cons_of_mem _ hi))
    simp only [total,List.map_cons,List.sum_cons] at v ⊢
    grind


private theorem cost_nn (L : List Nat) (b : Nat → Rat) (p : ∀ q ∈ L, 0 < q) :
    0 ≤ total L (fun q => b q*b q/↑q) := by
  apply total_nn
  intro q h
  have pq : (0:Rat) < ↑q := Rat.natCast_lt_natCast.mpr (p q h)
  apply Rat.le_of_mul_le_mul_right _ pq
  rw [Rat.zero_mul,Rat.div_mul_cancel (by grind : (↑q : Rat) ≠ 0)]
  exact square _

theorem weighted_cs (L : List Nat) (b d : Nat → Rat) (p : ∀ q ∈ L, 0 < q) :
    total L (fun q => b q*d q) * total L (fun q => b q*d q) ≤
      total L (fun q => b q*b q/↑q) * total L (fun q => ↑q*d q*d q) := by
  refine combine _ _ _ (cost_nn _ _ p) ?_ (total_quad _ _ _ p)
  apply total_nn
  intro q _
  rw [Rat.mul_assoc]
  exact Rat.mul_nonneg Rat.natCast_nonneg (square _)

theorem sum_majorant (L : List Nat) (m : Main) (N : Nat) (C : Rat)
    (nn : 0 ≤ C) (h : ∀ q ∈ L, ↑q * error m N q ≤ C) :
    total L (fun q => ↑q * error m N q * error m N q) ≤
      2*C*total L (prefixMax m N) := by
  induction L with
  | nil => simp [total]
  | cons a l ih =>
    have u := Rat.mul_le_mul_of_nonneg_right (h a (by simp))
      (show 0 ≤ error m N a from top_nn _ _)
    have v := Rat.mul_le_mul_of_nonneg_left (endpoint m N a) nn
    have w := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [total,List.map_cons,List.sum_cons] at w ⊢
    grind

theorem weighted_distribution (Q N : Nat) (b : Nat → Rat) (m : Main) (C V M : Rat)
    (nn : 0 ≤ C) (h : ∀ q ∈ pos Q, ↑q * error m N q ≤ C)
    (bv : total (pos Q) (prefixMax m N) ≤ V)
    (moment : total (pos Q) (fun q => b q*b q/↑q) ≤ M) :
    total (pos Q) (fun q => b q*error m N q) *
    total (pos Q) (fun q => b q*error m N q) ≤ M * (2*C*V) := by
  have p : ∀ q ∈ pos Q, 0 < q := fun _ hq => (mem_pos.mp hq).1
  have u := weighted_cs _ b (error m N) p
  have v := sum_majorant _ _ _ _ nn h
  have w := Rat.mul_le_mul_of_nonneg_left bv (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) nn)
  have pa := cost_nn _ b p
  have pb : 0 ≤ total (pos Q) (prefixMax m N) := total_nn _ _ (fun _ _ => top_nn _ _)
  exact Rat.le_trans u (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans v w) pa)
    (Rat.mul_le_mul_of_nonneg_right moment
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) nn) (Rat.le_trans pb bv))))

example : interval 5 3 23 = 2 := by decide +kernel
example : interval 5 1 23 = 0 := by decide +kernel
example : error (fun _ _ => 0) 12 1 = 2 := by decide +kernel
example : error (fun _ _ => 0) 13 5 = 1 := by decide +kernel

example : error (fun _ _ => 0) 23 5 = 2 := by decide +kernel
example : units 1 = [0] := by decide +kernel

#print axioms endpoint
#print axioms weighted_distribution

end Egyptian.PrimeTransfer
