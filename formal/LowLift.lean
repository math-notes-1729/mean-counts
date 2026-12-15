import LowTranslate
import MatrixEnergy
import MatrixRoot

/-! Sum the actual matrix coefficient times the inverse Fourier phase
over the l^2 numerators above one primitive residue. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Primitive dot)
open Egyptian.OrbitCRT (columnMod)
open Egyptian.Character (two)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {l n : Nat} [NeZero l] [NeZero n]
variable {χ : Fin (l*n) → F} {M : Mat l} {x : Col l} {u : Vec Int}

def inverseTerm (χ : Fin (l*n) → F) (M : Mat l) (x : Col l) (u : Vec Int) (k : Col (l*n)) :=
  coefficient χ k M x * χ (-dot k (columnMod (l*n) u))

def translated (χ : Fin (l*n) → F) (M : Mat l) (x : Col l) (u : Vec Int) (i j : Nat) :=
  two l (fun a b => inverseTerm χ M x u (num l n i j a b))

theorem two_add (l : Nat) (f g : Nat → Nat → F) :
    two l (fun i j => f i j + g i j) = two l f + two l g := by
  simp only [two,Character.line,Character.add]

private theorem over_columns {α : Type} (l : Nat) (s : List α) (f : α → Nat → Nat → F) :
    two l (fun a b => (s.map fun w => f w a b).sum) = (s.map fun w => two l (f w)).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,two_zero]
  | cons w s ih => simp only [List.map_cons,List.sum_cons,two_add,ih]

private theorem put_phase (hχ : MatrixCentre.Character χ) (k : Col (l*n)) (M : Mat l)
    (u : Vec Int) (s : List (Col l)) :
    (s.map fun w => χ (dual k M w)).sum * χ (-dot k (columnMod (l*n) u)) =
      (s.map fun w => χ (dot k (freq n M w u))).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.zero_mul]
  | cons w s ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Semiring.right_distrib,
      ih,← hχ.add,freq_dot]

/-- This is the finite inverse transform after applying (bg). -/
theorem via_bg (hχ : MatrixCentre.Character χ) (M : Mat l) (x : Col l) (u : Vec Int)
    {i j : Nat} (p : Primitive (column n i j)) :
    translated χ M x u i j =
      (Nat.cast (l^5*n^2))⁻¹ * ((new n x).map fun w =>
        two l (fun a b => χ (dot (num l n i j a b) (freq n M w u)))).sum := by
  have e (a b : Nat) : inverseTerm χ M x u (num l n i j a b) =
      (Nat.cast (l^5*n^2))⁻¹ * ((new n x).map fun w =>
        χ (dot (num l n i j a b) (freq n M w u))).sum := by
    have h : Primitive (rv n (num l n i j a b)) := by rw [num_down];exact p
    rw [inverseTerm,coefficient,bg_field hχ h,columnSum,Field.div_eq_mul_inv,
      CommSemiring.mul_comm _ (Nat.cast (l^5*n^2))⁻¹,Semiring.mul_assoc,put_phase hχ]
  unfold translated
  simp only [e]
  rw [Character.distribute,over_columns l (new n x)
    (fun w a b => χ (dot (num l n i j a b) (freq n M w u)))]

theorem translated_bad (hχ : MatrixCentre.Character χ) {i j : Nat}
    (p : Primitive (column n i j)) (bad : M.mv x ≠ columnMod l u) :
    translated χ M x u i j = 0 := by
  rw [via_bg hχ _ _ _ p]
  have e (w : Col l) (hw : w ∈ new n x) : rv l (freq n M w u) ≠ zero l :=
    fun h => bad ((freq_small (mem_new.mp hw) M u).mp h)
  rw [sum_single _ 0 (fun w hw => translates_zero hχ i j (e w hw)),
    Semiring.mul_zero,Semiring.mul_zero]

omit [NeZero n] in
theorem no_root (hu : Prim u) (ok : M.mv x = columnMod l u) (bad : ¬Nat.Coprime l n) :
    new n x = [] := by
  cases e : new n x with
  | nil => rfl
  | cons w s =>
    have h : w ∈ new n x := by rw [e];exact List.mem_cons_self
    exact False.elim (bad (compatible_coprime hu (mem_new.mp h) ok))

omit [NeZero n] in
theorem one_root (cp : Nat.Coprime l n) (x : Col l) :
    ∃ w : Col l, roots n x w ∧ new n x = [w] := by
  have e := new_length n x
  have h : divides (Nat.gcd l n) x := by rw [cp.gcd_eq_one]; exact ⟨Nat.one_dvd _,Nat.one_dvd _⟩
  rw [ite_eq_left h,cp.gcd_eq_one,Nat.one_pow] at e
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp e
  exact ⟨w,mem_new.mp (by rw [hw];exact List.mem_cons_self),hw⟩

private theorem reduce_den (l n : Nat) :
    (Nat.cast (l^5*n^2) : F)⁻¹ * Nat.cast (l^2) = (Nat.cast (l^3*n^2))⁻¹ := by
  simp only [Semiring.natCast_mul,Semiring.natCast_pow,Field.inv_mul,Field.inv_pow]
  by_cases h : (Nat.cast l : F) = 0
  · rw [h,Field.inv_zero];grind
  · have t := Field.mul_inv_cancel h
    grind

theorem translated_good (hχ : MatrixCentre.Character χ) {i j : Nat}
    (p : Primitive (column n i j)) (ok : M.mv x = columnMod l u) {w : Col l}
    (r : roots n x w) (s : new n x = [w]) :
    translated χ M x u i j = (Nat.cast (l^3*n^2))⁻¹ *
      induced χ ((quotient l (freq n M w u)).1*i + (quotient l (freq n M w u)).2*j) := by
  have h := (freq_small r M u).mpr ok
  rw [via_bg hχ _ _ _ p,s,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]
  simp only [translates_equal χ i j _ _ h]
  rw [two_const,← Semiring.mul_assoc,reduce_den]

#print axioms two_add
#print axioms via_bg
#print axioms translated_bad
#print axioms no_root
#print axioms one_root
#print axioms translated_good
end Egyptian.Low
