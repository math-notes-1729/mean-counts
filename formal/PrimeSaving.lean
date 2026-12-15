import PrimeLimit
import LogSaving

/-! Absorb the rounding loss and the cost of Cauchy-Schwarz in
Sections 7 and 9. The prefix distribution hypothesis is explicit. -/
namespace Egyptian.PrimeSaving
open Egyptian.PrimeTransfer Egyptian.PrimeMesh Egyptian.PrimeWeighted
open Egyptian.PrimeContinuity Egyptian.PrimeLimit
open Egyptian.LiPoint (Point floor integer)
open Egyptian.Dyadic (L)
set_option autoImplicit false
set_option maxHeartbeats 1700000

def ell (N e : Nat) : Rat := ↑((L N)^e)

def PrefixDistribution : Prop :=
  ∀ e : Nat, ∃ B C N₀ : Nat, ∀ N Q : Nat, N₀ ≤ N → Q^2*(L N)^B ≤ N →
    Below (fun j => ell N e*prefixes (integer N) Q j) (fun _ => ↑C*↑N)

theorem margin {N Q s : Nat} (ps : 0 < s) (h : Q^(2*s)*N ≤ N^s)
    (b : Nat) (big : LogSaving.threshold (b*s) ≤ N) : Q^2*(L N)^b ≤ N := by
  apply LogSaving.reflect ps
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (LogSaving.power big)) h

theorem ell_nn (N e : Nat) : 0 ≤ ell N e := Rat.natCast_nonneg

theorem unpack (N A D : Nat) : ell N (2*A+D) = ell N A*ell N A*ell N D := by
  unfold ell
  rw [Nat.pow_add,show 2*A=A+A by omega,Nat.pow_add,Rat.natCast_mul,Rat.natCast_mul]

theorem unsquare {v z c : Rat} (hz : 0 ≤ z) (hc : 1 ≤ c) (h : v*v ≤ c*z*z) :
    v.abs ≤ c*z := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (show z ≤ c*z by grind) (show 0 ≤ c*z by grind)
  by_cases b : v.abs ≤ c*z
  · exact b
  have h3 : c*z < v.abs := by grind
  have h4 := Rat.mul_lt_mul_of_pos_left h3 (show 0 < v.abs by grind)
  have h5 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h3) (show 0 ≤ c*z by grind)
  by_cases u : 0 ≤ v
  · rw [Rat.abs_of_nonneg u] at h4 h5;grind
  · rw [Rat.abs_of_nonpos (by grind : v ≤ 0)] at h4 h5;grind

theorem product {U M V N R A D C H : Rat}
    (na : 0 ≤ A) (nm : 0 ≤ M) (nn : 0 ≤ N)
    (nc : 1 ≤ C) (nh : 1 ≤ H) (m : M ≤ C*D) (v : A*A*D*(V+R) ≤ H*N)
    (h : U*U ≤ 12*N*M*(V+R)) :
    (A*U).abs ≤ 12*C*H*N := by
  have pc : 0 ≤ C := by grind
  have ph : 0 ≤ H := by grind
  have hi := Rat.mul_le_mul_of_nonneg_left nh pc
  apply unsquare nn (show 1 ≤ 12*C*H by grind)
  by_cases p : 0 ≤ V+R
  · have a := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg na na)
    have b := Rat.mul_le_mul_of_nonneg_right m
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg na na) nn) p)
    have c := Rat.mul_le_mul_of_nonneg_left v (Rat.mul_nonneg pc nn)
    grind
  · have w := Rat.mul_nonneg (Rat.mul_nonneg nn nm) (show 0 ≤ -(V+R) by grind)
    have z := Rat.mul_le_mul_of_nonneg_left (show U*U ≤ 0 by grind) (Rat.mul_nonneg na na)
    have a := Rat.mul_nonneg (Rat.mul_nonneg pc ph) (Rat.mul_nonneg nn nn)
    grind

theorem round_bound (N Q A D : Nat) (b : Nat → Rat) {C : Rat} (hc : 1 ≤ C)
    (m : moment Q b ≤ C*ell N D) (r : Q^2*(L N)^(2*A+D) ≤ N) :
    (ell N A*total (Finite.pos Q) b).abs ≤ C*↑N := by
  apply unsquare Rat.natCast_nonneg hc
  have c := rounding_cost Q b
  by_cases z : Q = 0
  · subst Q
    have e : total (Finite.pos 0) b = 0 := rfl
    have := Rat.mul_nonneg (show 0 ≤ C by grind)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=N)) (Rat.natCast_nonneg (a:=N)))
    rw [e];grind
  have u := Rat.natCast_le_natCast.mpr (show 1 ≤ Q by omega)
  have t := Rat.mul_le_mul_of_nonneg_left (show (↑Q:Rat)+1 ≤ 2*↑Q by grind)
    (Rat.mul_nonneg (moment_nn Q b) (Rat.natCast_nonneg (a:=Q)))
  have a := ell_nn N A
  have p : total (Finite.pos Q) b * total (Finite.pos Q) b ≤ moment Q b * ↑Q * ↑Q := by grind
  have v := Rat.mul_le_mul_of_nonneg_left p (Rat.mul_nonneg a a)
  have f := Rat.mul_le_mul_of_nonneg_right m
    (Rat.mul_nonneg (Rat.mul_nonneg a a) (Rat.mul_nonneg
      (Rat.natCast_nonneg (a:=Q)) (Rat.natCast_nonneg (a:=Q))))
  rw [show Q^2=Q*Q by grind] at r
  have rr := Rat.natCast_le_natCast.mpr r
  rw [Rat.natCast_mul,Rat.natCast_mul] at rr
  change ↑Q*↑Q*ell N (2*A+D) ≤ ↑N at rr
  rw [unpack] at rr
  have y := Rat.mul_le_mul_of_nonneg_left rr (show 0 ≤ C by grind)
  have n : (1:Rat) ≤ ↑N := by
    have l : 0 < L N := Nat.succ_pos _
    exact Rat.natCast_le_natCast.mpr (Nat.lt_of_lt_of_le
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos l)) r)
  have w := Rat.mul_le_mul_of_nonneg_left n
    (Rat.mul_nonneg (show 0 ≤ C by grind) (Rat.natCast_nonneg (a:=N)))
  grind

#print axioms margin
#print axioms product
#print axioms round_bound
end Egyptian.PrimeSaving
