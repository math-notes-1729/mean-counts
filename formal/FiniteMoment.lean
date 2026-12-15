import Std

/-! Finite Cauchy bounds, for both column multiplicities and divisor windows. -/
namespace Egyptian.FiniteMoment
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem twice (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h; grind

theorem cauchy {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map f).sum * (xs.map f).sum ≤ xs.length * (xs.map (fun x => f x*f x)).sum := by
  have aux : ∀ a : Nat, ∀ l : List α,
      2*a*(l.map f).sum ≤ l.length*(a*a)+(l.map (fun x => f x*f x)).sum := by
    intro a l
    induction l with
    | nil => simp
    | cons x l ih =>
      have b := twice a (f x)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      grind
  induction xs with
  | nil => simp
  | cons x l ih =>
    have a := aux (f x) l
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    grind

theorem restricted {α : Type} (xs : List α) (p : α → Bool) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (((xs.filter p).map f).sum)^2 ≤ (xs.filter p).length * (xs.map (fun x => (g x)^2)).sum := by
  rw [Nat.pow_two]
  refine Nat.le_trans (cauchy _ _) (Nat.mul_le_mul_left _ ?_)
  induction xs with
  | nil => simp
  | cons x l ih =>
    have e := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons,← Nat.pow_two]
      exact Nat.add_le_add (Nat.pow_le_pow_left (h x List.mem_cons_self) 2) e
    · exact Nat.le_trans e (Nat.le_add_left _ _)

#print axioms cauchy
#print axioms restricted
end Egyptian.FiniteMoment
