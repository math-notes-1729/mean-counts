import Edge
import Fibre

namespace Egyptian.Boxes
open Egyptian.Finite

/-- All oriented parameter rows outside a=D=1. This includes ties. -/
def regular (m X : Nat) (accept : Nat → Bool) :=
  ((keys m X accept).filter (fun k => !(edge k))).length

private theorem add_edges (xs : List Key) :
    xs.length = (xs.filter (fun k => !(edge k))).length + (xs.filter edge).length := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases h : edge k <;> simp [h] <;> omega

private theorem counted (m : Nat) (xs : List Key) (h : ∀ k ∈ xs, valid m k) :
    (xs.map (fun k => weight (row m k).2)).sum + (xs.filter (tie m)).length =
    2*xs.length := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    have step := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ok := h k (by simp)
    obtain ⟨g,ab⟩ := (labels_iff _ _ _).mpr ⟨_,_,ok.2⟩
    have hp := Nat.mul_pos g.2.2.2.2.2.1 g.2.2.2.2.1
    have piece : weight (row m k).2 + (if tie m k then 1 else 0) = 2 := by
      change (1 + (if (param m k).d * (param m k).c * (param m k).a <
          (param m k).d * (param m k).c * (param m k).b then 1 else 0)) + _ = 2
      by_cases eq : (param m k).a = (param m k).b
      · simp [eq,tie]
      · have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne ab eq) hp
        simp [tie,eq,lt]
    rw [List.map_cons,List.sum_cons,List.length_cons]
    cases ht : tie m k <;> simp [ht] at piece ⊢ <;> omega

theorem count_identity (m X : Nat) (accept : Nat → Bool) :
    ((domain X accept).map (F m)).sum + ((keys m X accept).filter (tie m)).length =
    2 * regular m X accept + 2 * ((keys m X accept).filter edge).length := by
  rw [sum_formula]
  have eq := counted m (keys m X accept) (fun _ hk => (mem_keys.mp hk).1)
  rw [add_edges (keys m X accept),Nat.mul_add] at eq
  exact eq

theorem strip_estimate (m X : Nat) (accept : Nat → Bool) :
    let total := ((domain X accept).map (F m)).sum
    let R := regular m X accept
    total ≤ 2*R + 4*X ∧ 2*R ≤ total + 2*X := by
  have := count_identity m X accept
  have := tie_bound m X accept
  have := edge_bound m X accept
  dsimp only
  omega

theorem prime_reduction (X : Nat) (choose : Nat → Nat)
    (hc : ∀ p ∈ domain X prime, 0 < choose p) :
    primeSum X choose ≤ 2*regular 1 X prime + 4*X :=
  Nat.le_trans ((prime_max X).1 choose hc)
    (by rw [← sum_formula]; exact (strip_estimate 1 X prime).1)

/-- For every selected n, this is the count of ordered solutions with y=z. -/
theorem tie_iff {m : Nat} {k : Key} (h : valid m k) :
    tie m k = true ↔ (row m k).2.y = (row m k).2.z := by
  have g := ((labels_iff _ _ _).mpr ⟨_,_,h.2⟩).1
  have hp := Nat.mul_pos g.2.2.2.2.2.1 g.2.2.2.2.1
  rw [tie,decide_eq_true_eq]
  exact ⟨fun eq => congrArg (fun j => (param m k).d*(param m k).c*j) eq,
    fun eq => Nat.mul_left_cancel hp eq⟩

#print axioms count_identity
#print axioms strip_estimate
#print axioms prime_reduction
#print axioms tie_iff
end Egyptian.Boxes
