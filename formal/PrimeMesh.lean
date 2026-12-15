import PrimeTransfer
import LiPoint

/-! Section 7 uses a real interval. Counts depend only on integer floors,
but the integral is evaluated at the original endpoints. -/
namespace Egyptian.PrimeMesh
open Egyptian.Finite Egyptian.PrimeTransfer Egyptian.LiPoint
open Egyptian.Harmonic (recp positive decreasing)
set_option autoImplicit false
set_option maxHeartbeats 1400000

def phi (q : Nat) := (units q).length
def unitWeight (q : Nat) := recp (phi q)

theorem phi_pos {q : Nat} (p : 0 < q) : 0 < phi q := by
  have h : 1%q ∈ units q := by
    simp only [units,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨Nat.mod_lt _ p,?_⟩
    rw [← Nat.gcd_rec,Nat.gcd_one_right]
  exact List.length_pos_of_mem h

theorem bounded {q : Nat} (p : 0 < q) : 0 ≤ unitWeight q ∧ unitWeight q ≤ 1 := by
  have a := phi_pos p
  exact ⟨Rat.le_of_lt (positive _ a),
    Rat.le_trans (decreasing (n:=1) (by decide) a) (by decide +kernel)⟩

def main (a : Rat) (j : Nat) : Main := fun y q =>
  if y < 2 then 0 else (a + li (integer y) j) * unitWeight q
def actual (x : Point) (j q : Nat) : Rat :=
  (li x j - li (midpoint x) j) * unitWeight q
def delta (x : Point) (j q : Nat) : Rat :=
  top (fun r => ((↑(interval q r (floor x)) : Rat) - actual x j q).abs) (units q)
def budget (x : Point) (a : Rat) (j q : Nat) :=
  prefixMax (main a j) (floor x) q

theorem abs_bounds {u v : Rat} : u.abs ≤ v ↔ -v ≤ u ∧ u ≤ v := by
  by_cases h : 0 ≤ u
  · rw [Rat.abs_of_nonneg h];grind
  · rw [Rat.abs_of_nonpos (by grind : u ≤ 0)];grind

theorem displacement (x : Point) (p : 4 ≤ floor x) (a : Rat) (j q : Nat) (pq : 0 < q) :
    (actual x j q - (main a j (floor x) q - main a j (floor x/2) q)).abs ≤
      2*unitWeight q := by
  have b := rounding x j
  have c := rounding (midpoint x) j
  rw [show floor (midpoint x) = floor x / 2 from rfl] at c
  have d := (bounded pq).1
  have eb := Rat.mul_le_mul_of_nonneg_right b.2 d
  have ec := Rat.mul_le_mul_of_nonneg_right c.2 d
  have fb := Rat.mul_nonneg b.1 d
  have fc := Rat.mul_nonneg c.1 d
  unfold actual main
  rw [ite_eq_right (by omega),ite_eq_right (by omega),abs_bounds]
  grind

theorem corrected (x : Point) (p : 4 ≤ floor x) (a : Rat) (j q : Nat) (pq : 0 < q) :
    delta x j q ≤ 2*budget x a j q + 2*unitWeight q := by
  have s : 0 ≤ budget x a j q := top_nn _ _
  have t := bounded pq
  apply top_le
  · grind
  intro r hr
  have u := le_top (fun r => ((↑(interval q r (floor x)) : Rat) -
    (main a j (floor x) q - main a j (floor x/2) q)).abs) (units q) r hr
  have v := abs_bounds.mp (Rat.le_trans u (endpoint (main a j) (floor x) q))
  have w := abs_bounds.mp (displacement x p a j q pq)
  rw [abs_bounds]
  unfold budget
  grind

theorem combine (x : Point) (p : 4 ≤ floor x) (a : Rat) (j : Nat)
    (l : List Nat) (ps : ∀ q ∈ l, 0 < q) :
    total l (delta x j) ≤ 2*(total l (budget x a j) + total l unitWeight) := by
  induction l with
  | nil => simp [total];grind
  | cons q l ih =>
    have u := corrected x p a j q (ps q (by simp))
    have v := ih (fun t ht => ps t (List.mem_cons_of_mem _ ht))
    simp only [total,List.map_cons,List.sum_cons] at v ⊢
    grind

#print axioms phi_pos
#print axioms displacement
#print axioms corrected
#print axioms combine
end Egyptian.PrimeMesh
