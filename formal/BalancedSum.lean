import BalancedCount

namespace Egyptian.BalancedSum
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Egyptian.Selberg
open Egyptian.BalancedPacket (weight)
open Egyptian.BalancedBox (hits)

abbrev Pair := Nat × Nat
def grid (A B : Nat) := cross (List.range' A A) (fun _ => List.range' B B)
def number (x : Pair) := x.1*x.1*x.2+1
def total (ps : List Pair) (f : Pair → Rat) := (ps.map f).sum
def item (b d : Nat) (x : Pair) (r : Nat) : Rat :=
  if b*r ∣ number x then ↑(tau r ^ d) else 0

theorem many {ps : List Pair} {f g : Pair → Rat} (h : ∀ x ∈ ps, f x ≤ g x) :
    total ps f ≤ total ps g := by
  unfold total
  induction ps with
  | nil => exact Rat.le_refl
  | cons x ps ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have := ih (fun y a => h y (List.mem_cons_of_mem _ a))
    have := h x List.mem_cons_self
    grind

theorem scalar (ps : List Pair) (f : Pair → Rat) (c : Rat) :
    total ps (fun x => c*f x) = c*total ps f := by
  unfold total
  induction ps with
  | nil => simp
  | cons x ps ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Rat.mul_add]

theorem flip (ps : List Pair) (rs : List Nat) (f : Pair → Nat → Rat) :
    total ps (fun x => S rs (f x)) = S rs (fun r => total ps (fun x => f x r)) := by
  unfold total
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil,Selberg.zero]
  | cons x ps ih => simp only [List.map_cons,List.sum_cons,ih,Selberg.add]

theorem count (ps : List Pair) (b d r : Nat) :
    total ps (fun x => item b d x r) =
      ↑(ps.filter (fun x => decide (b*r ∣ number x))).length * (↑(tau r ^ d) : Rat) := by
  unfold total
  induction ps with
  | nil => simp
  | cons x ps ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases e : b*r ∣ number x
    · simp only [item,ite_eq_left e,decide_eq_true e,↓reduceIte,List.length_cons,Rat.natCast_add]
      grind
    · simp only [item,ite_eq_right e,decide_eq_false e,Bool.false_eq_true,↓reduceIte]
      grind

theorem per_r {A B b r : Nat} (pb : 0 < b) (pr : 0 < r) (co : Nat.Coprime b r)
    (s : b ≤ B) (t : b*r ≤ max A B) (d : Nat) :
    (↑b:Rat)*total (grid A B) (fun x => item b d x r) ≤
      ↑(6*A*B)*weight (d+1) r := by
  rw [count]
  change (↑b:Rat)*(↑(hits A B (b*r)).length * ↑(tau r ^ d)) ≤ _
  have a := Rat.natCast_le_natCast.mpr (BalancedCount.box pb pr co s t)
  rw [Rat.natCast_mul,Rat.natCast_mul b r,Rat.natCast_mul (6*A*B)] at a
  have v := Rat.mul_le_mul_of_nonneg_right a (Rat.natCast_nonneg (a:=tau r ^ d))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pr)
  unfold BalancedPacket.weight
  rw [Nat.pow_succ,Rat.natCast_mul (tau r ^ d) (tau r)]
  rw [Rat.mul_assoc (↑(6*A*B):Rat) _ (↑r:Rat),
    Rat.mul_assoc _ (↑r:Rat)⁻¹ (↑r:Rat),Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pr))]
  grind

theorem combined {A B b : Nat} (pb : 0 < b) (s : b ≤ B) (rs : List Nat)
    (v : ∀ r ∈ rs, 0 < r ∧ Nat.Coprime b r ∧ b*r ≤ max A B) (d : Nat) :
    (↑b:Rat)*total (grid A B) (fun x => S rs (item b d x)) ≤
      ↑(6*A*B)*S rs (weight (d+1)) := by
  rw [flip,← smul,← smul]
  apply Selberg.mono
  intro r hr
  have a := v r hr
  exact per_r pb a.1 a.2.1 s a.2.2 d

#print axioms flip
#print axioms count
#print axioms per_r
#print axioms combined
end Egyptian.BalancedSum
