import BalancedBox
import BalancedPacket

namespace Egyptian.BalancedCount
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Egyptian.BalancedBox
open Egyptian.SecondBoundary (constant_cross_length)
variable {A B b r : Nat}

theorem cardinality (A B b r : Nat) :
    (target A B b r).length = b*((B/b+1)*(tau r*((2*A)/(b*r)+1))) := by
  unfold target tau
  simp only [constant_cross_length,List.length_range]

theorem quadratic_side (pb : 0 < b) (pr : 0 < r) (co : Nat.Coprime b r)
    (s : b ≤ B) (t : b*r ≤ A) :
    b*r*(hits A B (b*r)).length ≤ 6*A*B*tau r := by
  have a := encode A B (b*r) (code A B b r) (target A B b r)
    (lands pb pr) (inject pb pr co)
  rw [cardinality] at a
  have v : b*(B/b+1) ≤ 2*B := by rw [Nat.mul_succ];have := Nat.mul_div_le B b;omega
  have w : b*r*((2*A)/(b*r)+1) ≤ 3*A := by
    rw [Nat.mul_succ];have := Nat.mul_div_le (2*A) (b*r);omega
  have q := Nat.mul_le_mul_right (tau r) (Nat.mul_le_mul v w)
  refine Nat.le_trans (Nat.mul_le_mul_left _ a) ?_
  grind

theorem box (pb : 0 < b) (pr : 0 < r) (co : Nat.Coprime b r)
    (s : b ≤ B) (t : b*r ≤ max A B) :
    b*r*(hits A B (b*r)).length ≤ 6*A*B*tau r := by
  by_cases h : b*r ≤ A
  · exact quadratic_side pb pr co s h
  have u := linear_side (Nat.mul_pos pb pr) (show b*r ≤ B by omega) A
  have v := Nat.mul_le_mul_left (6*A*B) (BalancedPacket.positive pr)
  have w := Nat.mul_le_mul_right B (Nat.mul_le_mul_right A (show 2 ≤ 6 by decide))
  rw [Nat.mul_one] at v
  exact Nat.le_trans u (Nat.le_trans w v)

theorem root_bound (D : Nat) (pr : 0 < r) :
    ((List.range r).filter (fun x => decide (r ∣ x*x*D+1))).length ≤ 2*tau r := by
  let xs := (List.range r).filter (fun x => decide (r ∣ x*x*D+1))
  let label := fun x => (BalancedRoots.key r (BalancedRoots.base r D) x,2*x/r)
  let ys := cross (dvs r) (fun _ => List.range 2)
  have mem {x : Nat} (h : x ∈ xs) : x < r ∧ r ∣ x*x*D+1 := by
    simpa only [xs,List.mem_filter,List.mem_range,decide_eq_true_eq] using h
  have step {x y : Nat} (u : x ∈ xs) (v : y ∈ xs) (e : label x=label y) : x ≤ y := by
    have a := (mem u).2
    have b := (mem v).2
    have k := BalancedRoots.collision a b (BalancedRoots.chosen a).1
      (BalancedRoots.chosen a).2 (BalancedRoots.chosen b).2 (congrArg Prod.fst e)
    rw [Nat.mul_sub] at k
    have := narrow pr (show 2*x/r=2*y/r from congrArg Prod.snd e) k
    omega
  have m : xs.Nodup := List.nodup_range.filter _
  have nd := ndmap (f:=label) m (fun _ u _ v e => Nat.le_antisymm (step u v e) (step v u e.symm))
  have sub : xs.map label ⊆ ys := by
    intro p hp
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hp
    exact mem_cross.mpr ⟨(dv pr).mpr (Nat.gcd_dvd_right _ _),
      List.mem_range.mpr ((Nat.div_lt_iff_lt_mul pr).mpr (by have := (mem h).1;omega))⟩
  have f := nd.length_le_of_subset sub
  unfold ys at f
  rw [List.length_map,constant_cross_length,List.length_range,Nat.mul_comm] at f
  exact f

#print axioms quadratic_side
#print axioms box
#print axioms root_bound
end Egyptian.BalancedCount
