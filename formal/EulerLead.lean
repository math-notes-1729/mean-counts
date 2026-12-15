import CutBox
import EulerRows

/-! Normalization of the density at a finite cutoff. -/
namespace Egyptian.RectangleAbel
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.Density
open Egyptian.DyadicCut Egyptian.ClassError
set_option maxHeartbeats 2000000

variable {Y V cut m q r : Nat}

theorem cancel_four {N : Nat} (p : 0 < N) (u : Rat) :
    (↑N:Rat)^4 * (recp N * (recp N * (recp N * u))) = ↑N*u := by
  rw [Rat.pow_succ, Rat.mul_comm ((↑N:Rat) ^ 3) (↑N:Rat),Rat.mul_assoc]
  congr 1
  rw [← Rat.natCast_pow]
  calc
    _ = recp N*(recp N*(recp N*(↑(N^3)*u))) := by grind
    _ = u := BoxCoefficient.cancel p

theorem coefficient (hc : Full (Box (modulus Y)) V) (hk : modulus Y ≤ cut)
    (hq : 0 < q) (hy : q ≤ Y) {u : Rat}
    (h : ↑m * ↑(modulus Y) * u = (↑(Density.rows m q r Y):Rat)) :
    ↑q * ↑m * (u * DyadicCut.rate 1 V cut) =
      density m q r Y * PrimeCut.product (modulus Y) cut := by
  have t := exact_mass (divides_factorial hq hy) m r (factorial_smooth Y)
    (fun p pr hp => divides_factorial (by have := ((Finite.prime_spec p).mp pr).1; omega) hp)
  change (↑q:Rat) * ↑(Density.rows m q r Y) = _ at t
  rw [← h] at t
  have p := modulus_pos Y
  have pos := Rat.natCast_pos.mpr p
  have v : DyadicCut.rate 1 V cut = PrimeCut.value (modulus Y) cut := by
    rw [BoxCoefficient.normalize hc hk, DyadicCut.rate]
    simp [Rat.one_mul]
  rw [v,PrimeCut.value]
  have cancel {a x y : Rat} (g : 0 < a) (e : a*x=a*y) : x=y :=
    Rat.le_antisymm (Rat.le_of_mul_le_mul_left (show a*x ≤ a*y by rw [e];exact Rat.le_refl) g)
      (Rat.le_of_mul_le_mul_left (show a*y ≤ a*x by rw [e];exact Rat.le_refl) g)
  apply cancel pos
  let z := PrimeCut.product (modulus Y) cut
  let k := modulus Y
  calc
    _ = (↑q * (↑m * ↑k * u)) * (recp k*(recp k*(recp k*z))) := by
      unfold k z
      grind
    _ = density m q r Y * (↑k^4 * (recp k*(recp k*(recp k*z)))) := by rw [t]; unfold k; grind
    _ = _ := by rw [cancel_four p];unfold z;grind

theorem no_factors (Y : Nat) : PrimeCut.product (modulus Y) Y = 1 := by
  have h : PrimeCut.primes (modulus Y) Y = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p v
    obtain ⟨a,b,c⟩ := PrimeCut.mem.mp v
    exact c (divides_factorial (by have := ((Finite.prime_spec p).mp b).1; omega) a)
  rw [PrimeCut.product,h]
  decide +kernel

theorem zeta_gap (py : 0 < Y) (big : Y ≤ cut) :
    Near (PrimeCut.product (modulus Y) cut) 1 (recp Y) := by
  have t := PrimeCut.tail (modulus Y) py big
  rw [no_factors] at t
  have a := positive cut (by omega)
  have b := positive Y py
  unfold Near
  grind

#print axioms cancel_four
#print axioms coefficient
#print axioms no_factors
#print axioms zeta_gap
end Egyptian.RectangleAbel
