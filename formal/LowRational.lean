import CharacterPrimitive

/-! Interpret the rational main factor in the same field as the
characters. No embedding, sum identity or preservation rule is assumed. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [IsCharP F 0]

def evalQ (F : Type) [Field F] (q : Rat) : F := Int.cast q.num / Nat.cast q.den

theorem nonzero_nat (F : Type) [Field F] [IsCharP F 0] (a : Nat) (p : a ≠ 0) :
    (Nat.cast a : F) ≠ 0 := by
  rw [Ne,IsCharP.natCast_eq_zero_iff 0,Nat.mod_zero]
  exact p

private theorem fraction (F : Type) [Field F] [IsCharP F 0]
    {a : Int} {b : Nat} (hb : b ≠ 0) {q : Rat} (eq : Rat.divInt a b = q) :
    evalQ F q = (Int.cast a : F) / Nat.cast b := by
  have e := (Rat.divInt_eq_divInt_iff (Int.ofNat_ne_zero.mpr hb)
    (Int.ofNat_ne_zero.mpr q.den_nz)).mp (eq.trans (Rat.num_divInt_den q).symm)
  have w := congrArg (fun z : Int => (Int.cast z : F)) e
  simp only [Ring.intCast_mul,Ring.intCast_natCast] at w
  have h := Field.mul_inv_cancel (nonzero_nat F _ hb)
  have j := Field.mul_inv_cancel (nonzero_nat F _ q.den_nz)
  simp only [evalQ,Field.div_eq_mul_inv]
  calc
    _ = (Int.cast q.num * Nat.cast b) *
        ((Nat.cast q.den : F)⁻¹ * (Nat.cast b : F)⁻¹) := by grind
    _ = _ := by rw [← w];grind

omit [IsCharP F 0] in
theorem evalQ_nat (F : Type) [Field F] (a : Nat) : evalQ F (↑a) = Nat.cast a := by
  rw [evalQ,Rat.num_natCast,Rat.den_natCast,Ring.intCast_natCast,Semiring.natCast_one,
    Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one]

theorem evalQ_add (F : Type) [Field F] [IsCharP F 0] (a b : Rat) :
    evalQ F (a+b) = evalQ F a + evalQ F b := by
  have e := (Rat.divInt_add_divInt a.num b.num (Int.ofNat_ne_zero.mpr a.den_nz)
    (Int.ofNat_ne_zero.mpr b.den_nz)).symm
  rw [Rat.num_divInt_den,Rat.num_divInt_den,← Int.natCast_mul] at e
  rw [fraction F (Nat.mul_ne_zero a.den_nz b.den_nz) e]
  simp only [evalQ,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast,
    Semiring.natCast_mul,Field.div_eq_mul_inv,Field.inv_mul]
  have u := Field.mul_inv_cancel (nonzero_nat F _ a.den_nz)
  have v := Field.mul_inv_cancel (nonzero_nat F _ b.den_nz)
  grind

theorem evalQ_mul (F : Type) [Field F] [IsCharP F 0] (a b : Rat) :
    evalQ F (a*b) = evalQ F a * evalQ F b := by
  have e := (Rat.divInt_mul_divInt (d₁:=a.den) (d₂:=b.den) a.num b.num).symm
  rw [Rat.num_divInt_den,Rat.num_divInt_den,← Int.natCast_mul] at e
  rw [fraction F (Nat.mul_ne_zero a.den_nz b.den_nz) e]
  simp only [evalQ,Ring.intCast_mul,Semiring.natCast_mul,Field.div_eq_mul_inv,Field.inv_mul]
  grind

theorem evalQ_recp (F : Type) [Field F] [IsCharP F 0] {n : Nat} (p : 0 < n) :
    evalQ F (Harmonic.recp n) = (Nat.cast n : F)⁻¹ := by
  have e : Rat.divInt 1 ↑n = Harmonic.recp n := by
    rw [Rat.divInt_eq_div,Rat.intCast_natCast,Harmonic.recp]
    rfl
  rw [fraction F (Nat.ne_of_gt p) e,Ring.intCast_one,Field.div_eq_mul_inv,Semiring.one_mul]

omit [IsCharP F 0] in
theorem evalQ_zero (F : Type) [Field F] : evalQ F 0 = 0 := by
  have a := evalQ_nat F 0
  rw [Semiring.natCast_zero,Semiring.natCast_zero] at a
  exact a

omit [IsCharP F 0] in
theorem evalQ_one (F : Type) [Field F] : evalQ F 1 = 1 := by
  have a := evalQ_nat F 1
  rw [Semiring.natCast_one,Semiring.natCast_one] at a
  exact a

theorem evalQ_neg (F : Type) [Field F] [IsCharP F 0] (q : Rat) :
    evalQ F (-q) = -evalQ F q := by
  have e := evalQ_add F (-q) q
  rw [Rat.neg_add_cancel,evalQ_zero] at e
  grind

theorem evalQ_mob (F : Type) [Field F] [IsCharP F 0] {n : Nat} (p : 0 < n) :
    evalQ F (Ramanujan.mob n) = Character.mobius F n := by
  rw [← Character.rational_value p]
  unfold Character.mobius Character.sign
  split
  · split
    · exact evalQ_one F
    · rw [evalQ_neg,evalQ_one]
  · exact evalQ_zero F

theorem evalQ_mass (F : Type) [Field F] [IsCharP F 0] (a b : Nat) (f : Nat → Rat) :
    evalQ F (Harmonic.mass a b f) = Character.sum (List.range' a b) (fun i => evalQ F (f i)) := by
  unfold Harmonic.mass Selberg.S Character.sum
  induction List.range' a b with
  | nil => simp only [List.map_nil,List.sum_nil,evalQ_zero]
  | cons i s ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,evalQ_add,ih]

#print axioms nonzero_nat
#print axioms evalQ_nat
#print axioms evalQ_add
#print axioms evalQ_mul
#print axioms evalQ_recp
#print axioms evalQ_zero
#print axioms evalQ_one
#print axioms evalQ_neg
#print axioms evalQ_mob
#print axioms evalQ_mass
end Egyptian.Low
