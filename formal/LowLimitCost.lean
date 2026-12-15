import LowScaled
import LowZeta

/-! The finite upper bound controls a representative of the real
squared completion cost, also when the integral varies with precision. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.ClassError (Near)
open Egyptian.Critical (magnitude)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Orbit (Vec)
open Egyptian.Harmonic (recp)
set_option maxHeartbeats 2000000
variable {l D : Nat} [NeZero l] {A B C T ρ : Rat}

theorem same_square {f g : Nat → Rat} (h : SameLimit f g) :
    SameLimit (fun n => (f n)^2) (fun n => (g n)^2) := by
  refine ⟨cauchy_square h.1,cauchy_square h.2.1,?_⟩
  have a := (same_mul h h).2.2
  simpa only [show ∀ x : Rat, x^2 = x*x by intro x;grind] using a

theorem same_sum {α : Type} (xs : List α) {v w : Nat → α → Rat}
    (h : ∀ x ∈ xs, SameLimit (fun n => v n x) (fun n => w n x)) :
    SameLimit (fun n => (xs.map (v n)).sum) (fun n => (xs.map (w n)).sum) := by
  refine ⟨cauchy_sum xs (fun x hx => (h x hx).1),cauchy_sum xs (fun x hx => (h x hx).2.1),?_⟩
  induction xs with
  | nil =>
    simpa only [List.map_nil,List.sum_nil] using (same_self (cauchy_constant 0)).2.2
  | cons x xs ih =>
    intro d
    obtain ⟨U,p⟩ := (h x List.mem_cons_self).2.2 (2*d)
    obtain ⟨V,q⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (2*d)
    refine ⟨U+V,fun m n hm hn => ?_⟩
    have a := p m n (by omega) (by omega)
    have b := q m n (by omega) (by omega)
    rw [Rat.natCast_mul] at a b
    simp only [List.map_cons,List.sum_cons]
    unfold Near at *
    grind

noncomputable def paperCost (l D N : Nat) [NeZero l] (s : List (Vec Int))
    (I : Vec Int → Rat) :=
  (s.map fun u => ((table l).map fun z =>
    (cut D u (I u) z - paper N u (I u) z)^2).sum).sum

theorem cost_limit (l D : Nat) [NeZero l] (s : List (Vec Int)) (I : Vec Int → Nat → Rat)
    (hI : ∀ u ∈ s, CauchyQ (I u)) :
    SameLimit (fun n => totalCost l D n s (fun u => I u n))
      (fun n => paperCost l D n s (fun u => I u n)) := by
  unfold totalCost paperCost
  apply same_sum
  intro u hu
  unfold classCost
  apply same_sum
  intro z _
  have a := same_mul (same_self (cauchy_constant (truncated D z.1 z.2 u))) (same_self (hI u hu))
  exact same_square (same_sub a (paper_limit u z (hI u hu)))

/-- The first sequence is bounded eventually by the displayed
constant and represents the same real number as the second sequence. -/
theorem completed_cost (l : Nat) [NeZero l]
    (s : List (Vec Int)) (I : Vec Int → Nat → Rat)
    (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    (pr : 0 < ρ) (unit : 1 ≤ B*T) (box : ∀ u ∈ s, Rect ρ (C*(B*T)) u)
    (hI : ∀ u ∈ s, CauchyQ (I u))
    {J : Nat} (bd : ∀ n, J ≤ n → ∀ u ∈ s, magnitude (I u n) ≤ A*B) :
    SameLimit (fun n => totalCost l D n s (fun u => I u n))
      (fun n => paperCost l D n s (fun u => I u n)) ∧
    ∀ n, max J (max l D) ≤ n →
      totalCost l D n s (fun u => I u n) ≤
        256*(1+C^2)*A^2 * B^4*T^2 * recp (l^3) * (recp (max 1 D))^2 := by
  refine ⟨cost_limit _ _ _ _ hI,fun n h => ?_⟩
  exact scaled_cost (by omega) (by omega) s _ nd p pr unit box (bd n (by omega))

/-- An order statement directly on the paper's representative:
the excess above the bound is at most 1/d eventually, for each d. -/
theorem transfer_bound {f g : Nat → Rat} {b : Rat} {J : Nat}
    (h : SameLimit f g) (p : ∀ n, J ≤ n → f n ≤ b) (d : Nat) :
    ∃ R, ∀ n, R ≤ n → (↑d:Rat)*(g n - b) ≤ 1 := by
  obtain ⟨U,k⟩ := h.2.2 d
  refine ⟨U,fun n hn => ?_⟩
  have w := (k (U+J) n (by omega) hn).2
  have t := Rat.mul_le_mul_of_nonneg_left (p (U+J) (by omega)) (Rat.natCast_nonneg (a:=d))
  grind

#print axioms same_square
#print axioms same_sum
#print axioms cost_limit
#print axioms completed_cost
#print axioms transfer_bound
end Egyptian.Low
