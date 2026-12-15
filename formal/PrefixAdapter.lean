import PrimeDistribution
import CommonLog
import PrimeMass

/-! Comparison with the integer-prefix form of Bombieri--Vinogradov.
This is an implication. The real-analytic input is not supplied by this module. -/
namespace Egyptian.PrefixAdapter
open Egyptian.Finite Egyptian.PrimeTransfer Egyptian.PrimeMesh Egyptian.PrimeContinuity
open Egyptian.PrimeSaving Egyptian.PrimeLimit Egyptian.Dyadic
open Egyptian.LiPoint (integer floor)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def raw (N T : Nat) (g : Main) := total (pos T) (prefixMax g N)

theorem zero_count {y : Nat} (h : y < 2) (q r : Nat) : count q r y = 0 := by
  have e : domain y (inClass q r) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨a,b⟩ := mem_domain.mp hp
    have c := ((prime_spec _).mp (Bool.and_eq_true_iff.mp b).1).1
    omega
  simp [count,Band.count,e]

def Agrees (g : Main) (j N : Nat) :=
  ∀ y, 2 ≤ y → y ≤ N → ∀ q, 0 < q → g y q = main (offset j) j y q

theorem early {j N q : Nat} {g : Main} (a : Agrees g j N) (p : 0 < q) :
    prefixMax (main (offset j) j) N q ≤ prefixMax g N q := by
  apply top_le _ _ _ (top_nn _ _)
  intro y hy
  apply top_le _ _ _ (top_nn _ _)
  intro r hr
  have b : y ≤ N := by have e := List.mem_range.mp hy;omega
  by_cases c : 2 ≤ y
  · rw [← a y c b q p]
    exact prefixMax_bound _ _ _ _ _ b hr
  · have d : y < 2 := by omega
    rw [zero_count d,main,ite_eq_left d]
    rw [show ((↑(0:Nat):Rat)-0).abs = 0 by decide +kernel]
    exact top_nn _ _

theorem prefix_comparison {j N Q T : Nat} {g : Main} (a : Agrees g j N) (le : Q ≤ T) :
    prefixes (integer N) Q j ≤ raw N T g := by
  have eq : floor (integer N) = N := by simp [floor,integer,LiPoint.den]
  have u : Selberg.S (pos Q) (prefixMax (main (offset j) j) N) ≤ Selberg.S (pos Q) (prefixMax g N) :=
    Selberg.mono fun _ h => early a (mem_pos.mp h).1
  have sub : pos Q ⊆ pos T := by
    intro x hx
    obtain ⟨p,h⟩ := mem_pos.mp hx
    exact mem_pos.mpr ⟨p,Nat.le_trans h le⟩
  have b := SmoothMean.minor (ndpos Q) (ndpos T) sub
    (show ∀ q ∈ pos T, 0 ≤ prefixMax g N q from fun _ _ => top_nn _ _)
  unfold prefixes PrimeWeighted.volume budget
  rw [eq]
  exact Rat.le_trans u b

theorem prefixes_nn (j N Q : Nat) : 0 ≤ prefixes (integer N) Q j :=
  BandCharge.s_nn (fun _ _ => top_nn _ _)

theorem cut {T N Q B : Nat} (p : Q^2 * (L N)^B ≤ N)
    (c : ∃ j, (↑N:Rat) < ↑((T+1)^2:Nat) * (IntegralLog.left N j)^B) :
    Q ≤ T := by
  obtain ⟨j,h⟩ := c
  have le := Harmonic.power_mono (CommonLog.positive N j) (CommonLog.upper N j) B
  have t := Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a:=(T+1)^2))
  rw [← Rat.natCast_pow,← Rat.natCast_mul] at t
  have z : N < (T+1)^2*(L N)^B := Rat.natCast_lt_natCast.mp (by grind)
  apply Nat.le_of_not_lt
  intro b
  have u := Nat.mul_le_mul_right ((L N)^B) (Nat.pow_le_pow_left (show T+1 ≤ Q from b) 2)
  exact Nat.not_lt_of_ge (Nat.le_trans u p) z

theorem comparison {j N Q T : Nat} {g : Main} (p : 2 ≤ N) (a : Agrees g j N)
    (le : Q ≤ T) (e : Nat) :
    ell N e * prefixes (integer N) Q j ≤
      ↑(4^(e+1):Nat)*((IntegralLog.left N j)^(e+1)*raw N T g) := by
  have inc := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < L N from Nat.succ_pos _)
      (Nat.le_succ e))
  have b := Harmonic.power_mono Rat.natCast_nonneg (CommonLog.binary p j) (e+1)
  rw [CommonLog.mul_power,← Rat.natCast_pow,← Rat.natCast_ofNat (a:=4),← Rat.natCast_pow] at b
  rw [← Rat.mul_assoc]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans inc b) (prefixes_nn j N Q))
  exact Rat.mul_le_mul_of_nonneg_left (prefix_comparison a le)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg (CommonLog.positive N j)))

/-- The real-analytic input written with rational meshes. For y below 2 no
    identity with the external integral's convention is needed. -/
def StandardMesh : Prop :=
  ∀ A : Nat, 0 < A → ∃ B C M : Nat, ∀ N ≥ M, 2 ≤ N →
    ∃ T : Nat, ∃ g : Nat → Main,
      (∃ j, (↑N:Rat) < ↑((T+1)^2:Nat)*(IntegralLog.left N j)^B) ∧
      (∀ j, Agrees (g j) j N) ∧
      ∀ d : Nat, ∃ j₀, ∀ j ≥ j₀,
        ↑d*((IntegralLog.left N j)^A*raw N T (g j)-↑(C*N:Nat)) ≤ (1:Rat)

theorem to_project (source : StandardMesh) : PrefixDistribution := by
  intro e
  obtain ⟨B,C,M,h⟩ := source (e+1) (Nat.succ_pos _)
  refine ⟨B,4^(e+1)*C,max M 2,?_⟩
  intro N Q hn scale
  obtain ⟨T,g,c,a,b⟩ := h N (by omega) (by omega)
  have le := cut scale c
  refine ⟨times (Low.cauchy_constant _) (prefix_sum _ _),Low.cauchy_constant _,?_⟩
  intro d
  obtain ⟨j₀,t⟩ := b (d*4^(e+1))
  refine ⟨j₀,?_⟩
  intro j k u _
  have v := t j u
  rw [Rat.natCast_mul,Rat.natCast_mul C] at v
  have m := Rat.mul_le_mul_of_nonneg_left
    (comparison (by omega : 2 ≤ N) (a j) le e) (Rat.natCast_nonneg (a:=d))
  rw [Rat.natCast_mul]
  grind

#print axioms zero_count
#print axioms early
#print axioms prefix_comparison
#print axioms prefixes_nn
#print axioms cut
#print axioms comparison
#print axioms to_project
end Egyptian.PrefixAdapter
