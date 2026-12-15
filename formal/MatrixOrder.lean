import MatrixLists

/-! Arithmetic meaning of the order n. A centre modulo one is stored
by its full numerator k modulo l*n. Signed input coordinates are
allowed in the integer specialization at the end. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Primitive Vec Sym vec_eq sym_eq)
open Egyptian.OrbitCRT (cast_zero cast_mul columnMod cast_nat_fin)
open MeanDensity.Composite (down dnat dsub)
set_option maxHeartbeats 1500000

variable {l n N : Nat} [NeZero l] [NeZero n] [NeZero N]

theorem primitive_order (v : Col n) :
    Primitive v ↔ ∀ a : Nat, scale a v = zero n ↔ n ∣ a := by
  constructor
  · rintro ⟨w,e⟩ a
    rw [← cast_zero (k:=n)]
    simp only [Orbit.wedge] at e
    simp only [scale,zero,Vec.mk.injEq]
    constructor
    · rintro ⟨u,b⟩
      calc
        _ = Fin.ofNat n a*(v.i*w.j-v.j*w.i) := by rw [e];grind
        _ = 0 := by grind
    · intro h
      rw [h]
      grind
  · intro e
    apply Orbit.primitive_of_gcd
    let d := Nat.gcd (Nat.gcd v.i.val v.j.val) n
    have hn := Nat.pos_of_neZero n
    have p : 0 < d := Nat.gcd_pos_of_pos_right _ hn
    letI : NeZero d := ⟨Nat.ne_of_gt p⟩
    have u : d ∣ Nat.gcd v.i.val v.j.val := Nat.gcd_dvd_left _ _
    have a : d ∣ n := Nat.gcd_dvd_right _ _
    have z : scale (n/d) v = zero n :=
      vec_eq ((jump_zero a _).mpr ((cast_zero _).mpr (Nat.dvd_trans u (Nat.gcd_dvd_left _ _))))
        ((jump_zero a _).mpr ((cast_zero _).mpr (Nat.dvd_trans u (Nat.gcd_dvd_right _ _))))
    have t := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn a) p) ((e _).mp z)
    change d = 1
    by_cases r : 1 < d
    · exact False.elim (Nat.not_le_of_lt (Nat.div_lt_self hn r) t)
    omega

theorem scale_zero (k : Col (l*n)) :
    scale l k = zero (l*n) ↔ rv n k = zero n := by
  have a (x : Fin (l*n)) : Fin.ofNat (l*n) l * x = 0 ↔ down n x = 0 := by
    have z := jump_zero (Nat.dvd_mul_left n l) x
    have eq : l*n/n = l := Nat.div_eq_of_eq_mul_left (Nat.pos_of_neZero n) rfl
    rwa [jump,eq] at z
  simp only [scale,zero,rv,Vec.mk.injEq,a]

/-- The denominator of l gamma in lowest terms is exactly n. -/
theorem order_iff (k : Col (l*n)) :
    Primitive (rv n k) ↔ ∀ a : Nat, scale (l*a) k = zero (l*n) ↔ n ∣ a := by
  rw [primitive_order]
  have e (a : Nat) : scale (l*a) k = scale l (scale a k) := by
    apply vec_eq <;> simp only [scale,cast_mul,Fin.mul_assoc]
  simp only [e,scale_zero,rv_scale (Nat.dvd_mul_left n l)]

theorem centre_iff (k : Col (l*n)) (M : Mat (l*n)) :
    scale l (M.mv k) = zero (l*n) ↔ (rm n M).mv (rv n k) = zero n := by
  rw [scale_zero,rv_mv (Nat.dvd_mul_left n l)]

/-- Cardinality bound for any duplicate-free collection of centres
of order n modulo one. -/
theorem centres_le (l n : Nat) (s : List (Col (l*n))) (nd : s.Nodup) :
    s.length ≤ l^2*n^2 := by
  have u := nd.length_le_of_subset (show s ⊆ columns (l*n) from fun k _ => mem_columns k)
  rwa [columns_length,Nat.mul_pow] at u

section Signed
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

def signed (N : Nat) [NeZero N] (M : Sym Int) : Mat N :=
  ⟨Int.cast M.A,Int.cast M.B,Int.cast M.C⟩

theorem cast_signed_zero (n : Nat) [NeZero n] (a : Int) :
    (Int.cast a : Fin n) = 0 ↔ (n : Int) ∣ a := by
  have e : ∀ k : Nat, (Int.cast (↑k : Int) : Fin n) = 0 ↔ (n : Int) ∣ (k : Int) := by
    intro k
    rw [cast_nat_fin,cast_zero,Int.natCast_dvd_natCast]
  by_cases h : 0 ≤ a
  · simpa only [Int.toNat_of_nonneg h] using e a.toNat
  · have g := e (-a).toNat
    rw [Int.toNat_of_nonneg (by omega),Ring.intCast_neg,Int.dvd_neg] at g
    grind

theorem down_signed (d : n ∣ N) (a : Int) :
    down n (Int.cast a : Fin N) = Int.cast a := by
  have e (k : Nat) : down n (Int.cast (k : Int) : Fin N) = Int.cast (k : Int) := by
    rw [cast_nat_fin,cast_nat_fin,dnat d]
  have b : a = (a.toNat:Int)-((-a).toNat:Int) := by omega
  rw [b,Ring.intCast_sub,Ring.intCast_sub,dsub d,e,e]

/-- The lift equation is precisely the pair of integer divisibilities,
also for negative entries of the matrix or of the numerator. -/
theorem signed_centre (l n : Nat) [NeZero l] [NeZero n] (M : Sym Int) (k : Vec Int) :
    (rm n (signed (l*n) M)).mv (rv n (columnMod (l*n) k)) = zero n ↔
      (n : Int) ∣ (M.mv k).i ∧ (n : Int) ∣ (M.mv k).j := by
  rw [← cast_signed_zero,← cast_signed_zero]
  simp only [rm,rv,signed,columnMod,down_signed (Nat.dvd_mul_left n l),Sym.mv,
    zero,Vec.mk.injEq,Ring.intCast_add,Ring.intCast_mul]

end Signed

#print axioms primitive_order
#print axioms scale_zero
#print axioms order_iff
#print axioms centre_iff
#print axioms centres_le
#print axioms cast_signed_zero
#print axioms down_signed
#print axioms signed_centre
end Egyptian.MatrixCentre
