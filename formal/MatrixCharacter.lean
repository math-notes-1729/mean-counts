import Finite

/-! Cancellation by finite permutations. A primitive additive character
has invertible differences from 1 off zero. No orthogonality statement
about either of the actual sets is a hypothesis. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Lean.Grind
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1400000

variable {N : Nat} {R : Type} [CommRing R] {α : Type}

structure Character (χ : Fin N → R) [NeZero N] : Prop where
  one : χ 0 = 1
  add : ∀ x y, χ (x+y) = χ x * χ y
  units : ∀ d, d ≠ 0 → ∃ z : R, z * (χ d - 1) = 1

theorem perm_add {s t : List R} (h : s.Perm t) : s.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ ha hb => exact ha.trans hb

theorem move_perm {s : List α} (nd : s.Nodup) (f : α → α) (inj : Function.Injective f)
    (cl : ∀ a ∈ s, f a ∈ s) : (s.map f).Perm s := by
  have ng := Finite.ndmap nd (fun _ _ _ _ e => inj e)
  have sub : s.map f ⊆ s := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact cl _ hb
  apply (List.perm_ext_iff_of_nodup ng nd).mpr
  intro a
  refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction
  intro e
  have w := (List.nodup_cons.mpr ⟨e,ng⟩).length_le_of_subset
    (show a :: s.map f ⊆ s by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | u
      · exact h
      · exact sub u)
  rw [List.length_cons,List.length_map] at w
  omega

theorem sum_single {s : List α} (f : α → R) (z : R) (eq : ∀ a ∈ s, f a = z) :
    (s.map f).sum = Nat.cast s.length*z := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,eq _ List.mem_cons_self,
      ih (fun b h => eq b (List.mem_cons_of_mem _ h)),List.length_cons]
    rw [Semiring.natCast_add,Semiring.natCast_one]
    grind

theorem translate [NeZero N] {χ : Fin N → R} (hχ : Character χ)
    {s : List α} (nd : s.Nodup) (f : α → α) (inj : Function.Injective f)
    (cl : ∀ a ∈ s, f a ∈ s) (arg : α → Fin N)
    (d : Fin N) (ne : d ≠ 0) (step : ∀ a, arg (f a) = arg a+d) :
    (s.map (fun a => χ (arg a))).sum = 0 := by
  have p := perm_add ((move_perm nd f inj cl).map (fun a => χ (arg a)))
  rw [List.map_map] at p
  have e (l : List α) : (l.map (fun a => χ (arg (f a)))).sum =
      (l.map (fun a => χ (arg a))).sum * χ d := by
    induction l with
    | nil => simp only [List.map_nil,List.sum_nil]; grind
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,step,hχ.add]
      grind
  have t := (e s).symm.trans p
  obtain ⟨z,hz⟩ := hχ.units d ne
  let b := (s.map (fun a => χ (arg a))).sum
  have u : b*(χ d-1) = 0 := by change b * χ d = b at t; grind
  calc
    b = b * (z * (χ d-1)) := by rw [hz];grind
    _ = z * (b*(χ d-1)) := by grind
    _ = 0 := by rw [u]; grind

#print axioms perm_add
#print axioms move_perm
#print axioms sum_single
#print axioms translate
end Egyptian.MatrixCentre
