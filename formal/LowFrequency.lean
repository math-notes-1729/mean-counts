import LowResidues

/-! Transfer of the signed output to the frequency in the column sum.
The divisibility test only uses the actual relation n w = x modulo l. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive wedge dot vec_eq)
open Egyptian.OrbitCRT (columnMod cast_zero cast_mul cast_add)
open MeanDensity.Composite (down dnat dsub)
set_option maxHeartbeats 1800000
variable {l n N : Nat} [NeZero l] [NeZero n] [NeZero N]

def diff (a b : Col N) : Col N := ⟨a.i-b.i,a.j-b.j⟩
def freq (n : Nat) [NeZero n] (M : Mat l) (w : Col l) (u : Vec Int) : Col (l*n) :=
  diff (MatrixCentre.scale n (rv (l*n) (M.mv w))) (columnMod (l*n) u)

theorem rv_diff (d : n ∣ N) (x y : Col N) :
    rv n (diff x y) = diff (rv n x) (rv n y) :=
  vec_eq (dsub d _ _) (dsub d _ _)

theorem scale_mv (n : Nat) (M : Mat l) (w : Col l) :
    MatrixCentre.scale n (M.mv w) = M.mv (MatrixCentre.scale n w) := by
  apply vec_eq <;> simp only [MatrixCentre.scale,Sym.mv] <;> grind

theorem freq_small {x w : Col l} (r : roots n x w) (M : Mat l) (u : Vec Int) :
    rv l (freq n M w u) = zero l ↔ M.mv x = columnMod l u := by
  have d := Nat.dvd_mul_right l n
  rw [freq,rv_diff d,rv_scale d,rv_rv d,rv_self,signed_down d,scale_mv,show MatrixCentre.scale n w=x from r]
  simp only [diff,zero,Vec.mk.injEq]
  constructor
  · rintro ⟨a,b⟩
    apply vec_eq <;> grind
  · intro h;rw [h];grind

theorem freq_large (n : Nat) [NeZero n] (M : Mat l) (w : Col l) (u : Vec Int) :
    rv n (freq n M w u) = neg (columnMod n u) := by
  have d := Nat.dvd_mul_left n l
  rw [freq,rv_diff d,rv_scale d,signed_down d]
  apply vec_eq <;> simp only [MatrixCentre.scale,diff,neg,(cast_zero n).mpr (Nat.dvd_refl _)] <;> grind

theorem freq_dot (k : Col (l*n)) (M : Mat l) (w : Col l) (u : Vec Int) :
    dual k M w + -dot k (columnMod (l*n) u) = dot k (freq n M w u) := by
  have d := Nat.dvd_mul_right l n
  have e : down l (down (l*n) (dot (rv l k) (M.mv w))) =
      down l (dot k (rv (l*n) (M.mv w))) := by
    rw [down_down d,down_back,down_dot d,rv_rv d,rv_self]
  rw [dual_dot,embed_congr e]
  simp only [dot,freq,diff,MatrixCentre.scale]
  grind

/-- If a scaled vector is primitive then the multiplier is invertible
and the original vector is primitive. -/
theorem unscale {a : Nat} {v : Col n} (h : Primitive (MatrixCentre.scale a v)) :
    Nat.Coprime a n ∧ Primitive v := by
  have d := scale_divides a v
  have c := (prim_iff _).mp h
  have b := Nat.dvd_gcd (Nat.gcd_dvd_right a n) (Nat.dvd_gcd d.1 d.2)
  rw [c.gcd_eq_one] at b
  obtain ⟨w,z⟩ := h
  refine ⟨Nat.dvd_one.mp b,MatrixCentre.scale a w,?_⟩
  simp only [MatrixCentre.scale,wedge] at z ⊢
  grind

omit [NeZero n] in
theorem compatible_coprime {M : Mat l} {x w : Col l} {u : Vec Int}
    (hu : Prim u) (r : roots n x w) (matchClass : M.mv x = columnMod l u) :
    Nat.Coprime l n := by
  have p := signed_prim l hu
  rw [← matchClass,← show MatrixCentre.scale n w=x from r,← scale_mv] at p
  exact (unscale p).1.symm

/-- The quotient is taken on the actual canonical representatives. -/
def quotient (l : Nat) {N : Nat} (t : Col N) := (t.i.val/l,t.j.val/l)

theorem quotient_eq {t : Col (l*n)} (h : rv l t = zero l) :
    MatrixCentre.scale l (column (l*n) (quotient l t).1 (quotient l t).2) = t := by
  have d := (divides_iff _).mpr h
  apply vec_eq <;> simp only [MatrixCentre.scale,column,quotient,← cast_mul,
    Nat.mul_div_cancel' d.1,Nat.mul_div_cancel' d.2] <;> exact down_back _

theorem quotient_prim {M : Mat l} {x w : Col l} {u : Vec Int}
    (hu : Prim u) (r : roots n x w) (matchClass : M.mv x = columnMod l u) :
    Nat.Coprime n (Nat.gcd (quotient l (freq n M w u)).1 (quotient l (freq n M w u)).2) := by
  let t := freq n M w u
  have h := quotient_eq ((freq_small r M u).mpr matchClass)
  have d := Nat.dvd_mul_left n l
  have z := congrArg (rv n) h
  rw [rv_scale d,freq_large] at z
  have p : Primitive (neg (columnMod n u)) := by
    obtain ⟨w,hw⟩ := signed_prim n hu
    refine ⟨neg w,?_⟩
    simp only [neg,wedge] at hw ⊢
    grind
  rw [← z] at p
  have q := (unscale p).2
  have b (a : Fin (l*n)) : a.val/l < n := Nat.div_lt_of_lt_mul a.isLt
  apply (column_prim n (b t.i) (b t.j)).mp
  simpa only [rv,column,dnat d,quotient,t] using q

#print axioms rv_diff
#print axioms scale_mv
#print axioms freq_small
#print axioms freq_large
#print axioms freq_dot
#print axioms unscale
#print axioms compatible_coprime
#print axioms quotient_eq
#print axioms quotient_prim
end Egyptian.Low
