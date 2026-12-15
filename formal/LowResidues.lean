import MatrixOrder

/-! Integral outputs, primitive residues and the exact parametrization
of all numerators in a fixed order. No unit coordinate is required. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive wedge dot vec_eq)
open Egyptian.OrbitCRT (columnMod cast_zero cast_mul cast_add)
open MeanDensity.Composite (down dnat)
set_option maxHeartbeats 1700000

variable {l n N g : Nat} [NeZero l] [NeZero n] [NeZero N] [NeZero g]

def Prim (u : Vec Int) := Nat.Coprime u.i.natAbs u.j.natAbs

theorem prim_iff (v : Col n) :
    Primitive v ↔ Nat.Coprime n (Nat.gcd v.i.val v.j.val) := by
  rw [Nat.coprime_comm]
  refine ⟨fun h => ?_,Orbit.primitive_of_gcd _⟩
  let d := Nat.gcd (Nat.gcd v.i.val v.j.val) n
  have p : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_neZero _)
  have b : d ∣ n := Nat.gcd_dvd_right _ _
  letI : NeZero d := ⟨Nat.ne_of_gt p⟩
  obtain ⟨w,e⟩ := rv_primitive b h
  have t : d ∣ Nat.gcd v.i.val v.j.val := Nat.gcd_dvd_left _ _
  have z : rv d v = zero d := (divides_iff _).mp
    ⟨Nat.dvd_trans t (Nat.gcd_dvd_left _ _),Nat.dvd_trans t (Nat.gcd_dvd_right _ _)⟩
  rw [z] at e
  have a : (1:Fin d) = 0 := by
    rw [← e]
    simp only [wedge,zero,Fin.zero_mul,Fin.sub_self]
  exact Nat.dvd_one.mp ((cast_zero 1).mp a)

theorem signed_down (h : g ∣ N) (u : Vec Int) :
    rv g (columnMod N u) = columnMod g u :=
  vec_eq (down_signed h _) (down_signed h _)

theorem signed_prim (n : Nat) [NeZero n] {u : Vec Int} (hu : Prim u) :
    Primitive (columnMod n u) := by
  apply (Orbit.primitive_iff_avoid _).mpr
  intro q hq t
  obtain ⟨pr,d⟩ := (Orbit.primeDivisors_mem (Nat.pos_of_neZero n) q).mp hq
  letI : NeZero q := ⟨by have := pr.1;omega⟩
  have z := (divides_iff (g:=q) (columnMod n u)).mp t
  rw [signed_down d] at z
  have a := (cast_signed_zero q u.i).mp (congrArg Vec.i z)
  have b := (cast_signed_zero q u.j).mp (congrArg Vec.j z)
  have c := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr a) (Int.natAbs_dvd_natAbs.mpr b)
  rw [Int.natAbs_natCast,hu.gcd_eq_one] at c
  have := pr.1
  have := Nat.dvd_one.mp c
  omega

def column (N : Nat) [NeZero N] (i j : Nat) : Col N :=
  ⟨Fin.ofNat N i, Fin.ofNat N j⟩

theorem column_prim (n : Nat) [NeZero n] {i j : Nat} (hi : i < n) (hj : j < n) :
    Primitive (column n i j) ↔ Nat.Coprime n (Nat.gcd i j) := by
  rw [prim_iff]
  simp only [column,Fin.val_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

def num (l n : Nat) [NeZero l] [NeZero n] (i j a b : Nat) :=
  column (l*n) (i+n*a) (j+n*b)

theorem num_down (l n : Nat) [NeZero l] [NeZero n] (i j a b : Nat) :
    rv n (num l n i j a b) = column n i j := by
  have d := Nat.dvd_mul_left n l
  apply vec_eq <;> simp only [num,column,rv] <;>
    rw [dnat d,cast_add,cast_mul,(cast_zero (k:=n) n).mpr (Nat.dvd_refl _)] <;> grind

private theorem digit_val {i a : Nat} (hi : i < n) (ha : a < l) :
    (Fin.ofNat (l*n) (i+n*a)).val = i+n*a := by
  apply Nat.mod_eq_of_lt
  have h := Nat.mul_le_mul_left n ha
  rw [Nat.mul_succ,Nat.mul_comm n l] at h
  omega

/-- An exact encoding and decoding for the l^2 translates of each
reduced numerator. The first two digits, not the last two, select v. -/
theorem num_iff {i j a b : Nat} (hi : i < n) (hj : j < n)
    (ha : a < l) (hb : b < l) (k : Col (l*n)) :
    num l n i j a b = k ↔ k.i.val % n = i ∧ k.j.val % n = j ∧
      k.i.val / n = a ∧ k.j.val / n = b := by
  constructor
  · rintro rfl
    simp only [num,column,digit_val hi ha,digit_val hj hb,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.add_mul_div_left _ _ (Nat.pos_of_neZero n),
      Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,Nat.zero_add,and_self]
  · rintro ⟨e,f,g,h⟩
    apply vec_eq
    · apply Fin.ext
      exact (digit_val hi ha).trans (by rw [← e,← g,Nat.mod_add_div])
    · apply Fin.ext
      exact (digit_val hj hb).trans (by rw [← f,← h,Nat.mod_add_div])

theorem num_full (k : Col (l*n)) :
    ∃ i j a b, i < n ∧ j < n ∧ a < l ∧ b < l ∧ num l n i j a b = k := by
  have e (x : Fin (l*n)) : x.val/n < l :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n l]; exact x.isLt)
  have d (x : Fin (l*n)) := Nat.mod_lt x.val (Nat.pos_of_neZero n)
  exact ⟨_,_,_,_,d k.i,d k.j,e k.i,e k.j,(num_iff (d k.i) (d k.j) (e k.i) (e k.j) k).mpr
    ⟨rfl,rfl,rfl,rfl⟩⟩

#print axioms prim_iff
#print axioms signed_down
#print axioms signed_prim
#print axioms column_prim
#print axioms num_down
#print axioms num_iff
#print axioms num_full
end Egyptian.Low
