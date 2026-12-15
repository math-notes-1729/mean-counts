import LowOrder
import LowRational
import MobiusTruncation

/-! Exact identification of the low-order approximation after inversion,
through every finite cutoff. Frequencies above the cutoff are irrelevant. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec)
open Egyptian.OrbitCRT (columnMod)
open Egyptian.Harmonic (recp)
open Egyptian.Ramanujan (series partialSum)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] {l n D : Nat} [NeZero l] [NeZero n]
variable {M : Mat l} {x : Col l} {u : Vec Int}

abbrev Family (l : Nat) (F : Type) := (n : Nat) → Fin (l*n) → F

def ValidThrough (χ : Family l F) (D : Nat) : Prop :=
  ∀ n : Nat, ∀ [NeZero n], n ≤ D → MatrixCentre.Character (χ n)

def level (χ : Family l F) (M : Mat l) (x : Col l) (u : Vec Int) (n : Nat) : F :=
  if h : 0 < n then
    letI : NeZero n := ⟨Nat.ne_of_gt h⟩
    orderSum (χ n) M x u
  else 0

def lowSum (χ : Family l F) (D : Nat) (M : Mat l) (x : Col l) (u : Vec Int) : F :=
  Character.sum (List.range' 1 D) (level χ M x u)

def mainFactor (M : Mat l) (x : Col l) (u : Vec Int) : Rat :=
  if M.mv x = columnMod l u then recp (l^3) else 0

noncomputable def truncated (D : Nat) (M : Mat l) (x : Col l) (u : Vec Int) : Rat :=
  mainFactor M x u * partialSum l D

/-- The order formula needs only an individual character. -/
theorem level_eq [IsCharP F 0] {χ : Family l F} (hχ : MatrixCentre.Character (χ n))
    (hu : Prim u) (M : Mat l) (x : Col l) :
    level χ M x u n = evalQ F (mainFactor M x u) * evalQ F (series l n) := by
  have p := Nat.pos_of_neZero n
  have q : 0 < l^3 := Nat.pow_pos (Nat.pos_of_neZero _)
  rw [level,dite_eq_left p]
  change orderSum (χ n) M x u = _
  rw [order_formula hχ hu,mainFactor,series]
  by_cases ok : M.mv x = columnMod l u
  · rw [ite_eq_left ok,evalQ_recp _ q]
    by_cases cp : Nat.Coprime l n
    · rw [ite_eq_left ⟨ok,cp⟩,ite_eq_left cp,evalQ_mul,evalQ_mob _ p,
        evalQ_mul,evalQ_recp _ p,Field.div_eq_mul_inv,Semiring.natCast_mul,
        Semiring.natCast_pow n,Field.inv_mul,Field.inv_pow]
      grind
    · rw [ite_eq_right (fun e => cp e.2),ite_eq_right cp,evalQ_zero,Semiring.mul_zero]
  · rw [ite_eq_right (fun e => ok e.1),ite_eq_right ok,evalQ_zero,Semiring.zero_mul]

/-- All classes at once, including those with nonprimitive image.
The scalar multiplying I(u) is a rational number in the character field. -/
theorem low_formula [IsCharP F 0] {χ : Family l F} (hχ : ValidThrough χ D)
    (hu : Prim u) (M : Mat l) (x : Col l) :
    lowSum χ D M x u = evalQ F (truncated D M x u) := by
  rw [lowSum,truncated,evalQ_mul,partialSum,evalQ_mass,← Character.scale]
  apply Character.same
  intro n hn
  have a := List.mem_range'_1.mp hn
  letI : NeZero n := ⟨by omega⟩
  exact level_eq (hχ n (by omega)) hu M x

theorem main_formula [IsCharP F 0] {χ : Family l F} (hχ : ValidThrough χ D)
    (hu : Prim u) (M : Mat l) (x : Col l) (I : F) :
    I * lowSum χ D M x u =
      if M.mv x = columnMod l u then
        (I / Nat.cast (l^3)) * evalQ F (partialSum l D) else 0 := by
  rw [low_formula hχ hu,truncated,evalQ_mul,mainFactor]
  split
  · rw [evalQ_recp _ (Nat.pow_pos (Nat.pos_of_neZero _)),Field.div_eq_mul_inv,Semiring.mul_assoc]
  · rw [evalQ_zero,Semiring.zero_mul,Semiring.mul_zero]

/-- A family of primitive roots supplies all the required characters. -/
def powers (l : Nat) (z : Nat → F) : Family l F := fun n a => (z n)^a.val

omit [NeZero l] in
theorem valid_powers (l D : Nat) [NeZero l] (z : Nat → F)
    (hz : ∀ n, 0 < n → n ≤ D →
      (z n)^(l*n) = 1 ∧ ∀ a : Nat, 0 < a → a < l*n → (z n)^a ≠ 1) :
    ValidThrough (powers l z) D := by
  intro n inst h
  obtain ⟨w,b⟩ := hz n (Nat.pos_of_neZero n) h
  exact of_root w b

#print axioms level_eq
#print axioms low_formula
#print axioms main_formula
#print axioms valid_powers
end Egyptian.Low
