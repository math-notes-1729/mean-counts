import CriticalTail

/-! The deficit as a linear functional, including signed tests. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.ZetaSieve Egyptian.Selberg
set_option maxHeartbeats 1600000
variable {L T N : Nat} {f g : Test}

theorem coeff_add (L T : Nat) (f g : Test) :
    coeff L T (fun i j => f i j + g i j) = coeff L T f + coeff L T g := by
  unfold coeff partialMass mass
  rw [← Selberg.add]
  apply Selberg.congr
  intro k _
  rw [← Rat.mul_add]
  apply congrArg (weight [] k * ·)
  unfold vec
  rw [← grid_add]
  apply congrArg (grid L)
  funext i j
  unfold mask twist
  split <;> grind

theorem gap_add (L T N : Nat) (f g : Test) :
    gap L T N (fun i j => f i j + g i j) = gap L T N f + gap L T N g := by
  unfold gap main
  rw [grid_add,coeff_add]
  grind

theorem gap_sub (L T N : Nat) (f g : Test) :
    gap L T N (fun i j => f i j - g i j) = gap L T N f - gap L T N g := by
  have a := gap_add L T N (fun i j => f i j - g i j) g
  simp only [Rat.sub_add_cancel] at a
  grind

theorem gap_zero (L T N : Nat) : gap L T N (fun _ _ => 0) = 0 := by
  have a := gap_sub L T N (fun _ _ => 0) (fun _ _ => 0)
  simp only [Rat.sub_self] at a
  exact a

theorem commute_gap (L T N : Nat) (l : List Nat) (F : Nat → Test) :
    S l (fun a => gap L T N (F a)) = gap L T N (fun i j => S l (fun a => F a i j)) := by
  induction l with
  | nil => simp only [nil,gap_zero]
  | cons x l ih =>
    simp only [cons,ih]
    exact (gap_add _ _ _ _ _).symm

theorem grid_gap (L T N : Nat) (F : Nat → Nat → Test) :
    grid L (fun a b => gap L T N (F a b)) =
      gap L T N (fun i j => grid L (fun a b => F a b i j)) := by
  unfold grid axis mass
  simp only [commute_gap]

def Boxed (L : Nat) (f : Test) :=
  (∀ i j, -1 ≤ f i j ∧ f i j ≤ 1) ∧
  (∀ i j, f (i+L) j = f i j) ∧ ∀ i j, f i (j+L) = f i j

theorem trap (pl : 0 < L) (pt : 0 < T) (le : T ≤ N)
    (a : Good L (fun i j => g i j + f i j)) (b : Good L (fun i j => g i j - f i j)) :
    -gap L T N g ≤ gap L T N f ∧ gap L T N f ≤ gap L T N g := by
  have u := dominate pl a pt le
  have v := dominate pl b pt le
  rw [gap_add] at u
  rw [gap_sub] at v
  grind

theorem complete (pl : 0 < L) (pt : 0 < T) (le : T ≤ N) (h : Boxed L f) :
    ClassError.Near (coeff L T f) (main L N f) (2*↑L*↑L*recp T) := by
  have a : Good L (fun i j => 1+f i j) :=
    ⟨fun i j => by have := h.1 i j;grind,
    fun i j => by rw [h.2.1],fun i j => by rw [h.2.2]⟩
  have b : Good L (fun i j => 1-f i j) :=
    ⟨fun i j => by have := h.1 i j;grind,
    fun i j => by rw [h.2.1],fun i j => by rw [h.2.2]⟩
  have c := trap (g:=fun _ _ => 1) pl pt le a b
  have d := deficit pl pt le
  unfold gap at *
  unfold ClassError.Near
  grind

#print axioms grid_gap
#print axioms complete
end Egyptian.Critical
