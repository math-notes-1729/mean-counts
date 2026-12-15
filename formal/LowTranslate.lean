import CharacterPrimitive
import LowFrequency
import MatrixCharacter

/-! Geometric sums over all l^2 translates, and the exact character
of order n which remains on a compatible output. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Primitive dot)
open Egyptian.OrbitCRT (columnMod cast_zero cast_mul cast_add)
open Egyptian.Character (Exact line two)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] {l n N : Nat} [NeZero l] [NeZero n] [NeZero N]

theorem exact_nat {χ : Fin N → F} (hχ : MatrixCentre.Character χ) :
    Exact N (fun a => χ (Fin.ofNat N a)) := by
  constructor
  · intro i j;rw [cast_add,hχ.add]
  · intro i
    rw [← cast_zero]
    refine ⟨fun h => ?_,fun e => by rw [e,hχ.one]⟩
    by_cases a : Fin.ofNat N i = 0
    · exact a
    obtain ⟨z,hz⟩ := hχ.units _ a
    rw [h] at hz
    exact False.elim (Field.zero_ne_one (α:=F) (by grind))

/-- A natural-index character can also be used without changing its values. -/
theorem exact_fin {f : Nat → F} (h : Exact N f) :
    MatrixCentre.Character (fun a : Fin N => f a.val) := by
  constructor
  · rw [Fin.val_zero];exact (h.unit 0).mpr (Nat.dvd_zero _)
  · intro x y
    have e (a : Nat) : f (a%N) = f a := by
      calc
        _ = f (a%N) * f (N*(a/N)) := by rw [(h.unit _).mpr (Nat.dvd_mul_right _ _),Semiring.mul_one]
        _ = _ := by rw [← h.add,Nat.mod_add_div]
    rw [Fin.val_add,e,h.add]
  · intro d hd
    have b : f d.val ≠ 1 := by
      intro a
      have e := (cast_zero d.val).mpr ((h.unit d.val).mp a)
      exact hd ((show d = Fin.ofNat N d.val from (down_back d).symm).trans e)
    exact ⟨_,Field.inv_mul_cancel (a := f d.val-1) (by grind)⟩

variable {χ : Fin (l*n) → F}

def induced (χ : Fin (l*n) → F) (s : Nat) : F := χ (Fin.ofNat (l*n) (l*s))

theorem induced_exact (hχ : MatrixCentre.Character χ) : Exact n (induced χ) := by
  have h := exact_nat hχ
  constructor
  · intro i j;unfold induced;rw [Nat.mul_add];exact h.add _ _
  · intro i
    exact (h.unit (l*i)).trans ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_neZero l),
      Nat.mul_dvd_mul_left l⟩

theorem two_zero (l : Nat) : two l (fun _ _ => (0 : F)) = 0 := by
  simp only [two,line,Character.zero]

theorem two_const (l : Nat) (z : F) : two l (fun _ _ => z) = Nat.cast (l^2) * z := by
  have e (a : F) : line l (fun _ => a) = Nat.cast l * a := by
    unfold line Character.sum
    rw [sum_single _ a (fun _ _ => rfl),List.length_range]
  rw [two,e,e,← Semiring.mul_assoc,← Semiring.natCast_mul,Nat.pow_two]

theorem two_same {a : Nat} {f g : Nat → Nat → F}
    (h : ∀ i j, i < a → j < a → f i j = g i j) : two a f = two a g := by
  apply Character.same
  intro i hi
  apply Character.same
  intro j hj
  exact h i j (List.mem_range.mp hi) (List.mem_range.mp hj)

theorem axis_cancel (hχ : MatrixCentre.Character χ) (s : Nat) (bad : ¬ l ∣ s) :
    line l (fun a => χ (Fin.ofNat (l*n) (n*s*a))) = 0 := by
  have d : l*n ∣ n*s*l := by
    rw [show n*s*l = l*n*s by grind];exact Nat.dvd_mul_right _ _
  have b : ¬ l*n ∣ n*s := by
    rw [Nat.mul_comm l n]
    exact fun e => bad (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_neZero n) e)
  exact Character.geometric (exact_nat hχ) (n*s) l d b

theorem dot_expansion (t : Col (l*n)) (i j a b : Nat) :
    dot (num l n i j a b) t =
      Fin.ofNat (l*n) (t.i.val*i + t.j.val*j) +
      (Fin.ofNat (l*n) (n*t.i.val*a) + Fin.ofNat (l*n) (n*t.j.val*b)) := by
  have e (x : Fin (l*n)) : Fin.ofNat (l*n) x.val = x := down_back _
  simp only [dot,num,column,cast_add,cast_mul,e]
  grind

theorem translates_zero (hχ : MatrixCentre.Character χ) (i j : Nat)
    {t : Col (l*n)} (bad : rv l t ≠ zero l) :
    two l (fun a b => χ (dot (num l n i j a b) t)) = 0 := by
  simp only [dot_expansion,hχ.add]
  rw [Character.distribute,Character.product]
  by_cases e : l ∣ t.i.val
  · have q : ¬ l ∣ t.j.val := fun d => bad ((divides_iff t).mp ⟨e,d⟩)
    rw [axis_cancel hχ _ q];grind
  · rw [axis_cancel hχ _ e];grind

omit [Field F] in
theorem translates_equal (χ : Fin (l*n) → F) (i j a b : Nat)
    {t : Col (l*n)} (h : rv l t = zero l) :
    χ (dot (num l n i j a b) t) =
      induced χ ((quotient l t).1*i+(quotient l t).2*j) := by
  have d := (divides_iff t).mpr h
  have z (u r : Nat) (p : l ∣ u) :
      Fin.ofNat (l*n) (n*u*r) = 0 := by
    rw [cast_zero,Nat.mul_comm l n,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left n (Nat.dvd_trans p (Nat.dvd_mul_right _ _))
  rw [dot_expansion,z _ _ d.1,z _ _ d.2,Fin.add_zero,Fin.add_zero]
  unfold induced quotient
  rw [Nat.mul_add,← Nat.mul_assoc l _ i,← Nat.mul_assoc l _ j,
    Nat.mul_div_cancel' d.1,Nat.mul_div_cancel' d.2]

#print axioms exact_nat
#print axioms exact_fin
#print axioms induced_exact
#print axioms two_zero
#print axioms two_const
#print axioms two_same
#print axioms axis_cancel
#print axioms dot_expansion
#print axioms translates_zero
#print axioms translates_equal
end Egyptian.Low
