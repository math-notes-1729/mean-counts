import PrimeSaving

/-! Use the prefix bound only at the exponent 2*A+D. The threshold
and the constant are uniform in x, Q and the signed weight b. -/
namespace Egyptian.PrimeDistribution
open Egyptian.PrimeSaving Egyptian.PrimeTransfer Egyptian.PrimeMesh
open Egyptian.PrimeWeighted Egyptian.PrimeContinuity Egyptian.PrimeLimit
open Egyptian.LiPoint (Point floor integer)
open Egyptian.Dyadic (L)
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem reduced {x : Point} (Q : Nat) (j : Nat) :
    prefixes (integer (floor x)) Q j = prefixes x Q j := by
  unfold prefixes volume budget
  rw [show floor (integer (floor x)) = floor x by simp [integer,floor,LiPoint.den]]

theorem available {x : Point} (p : 4 ≤ floor x) {Q e C : Nat}
    (r : Q^2*(L (floor x))^e ≤ floor x)
    (bv : Below (fun j => ell (floor x) e*prefixes (integer (floor x)) Q j)
      (fun _ => ↑C*↑(floor x))) :
    ∃ J, ∀ j, J ≤ j → ell (floor x) e*(prefixes x Q j + loss Q) ≤
      (↑C+2)*↑(floor x) := by
  obtain ⟨J,g⟩ := bv.2.2 1
  refine ⟨J,fun j hj => ?_⟩
  have u := g j J hj (Nat.le_refl _)
  dsimp only at u
  rw [reduced] at u
  have a : Q ≤ Q^2 := by
    cases Q with
    | zero => decide
    | succ k => exact Nat.le_self_pow (by decide) _
  have b := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.mul_le_mul_right _ a) r)
  rw [Rat.natCast_mul] at b
  change ↑Q*ell (floor x) e ≤ ↑(floor x) at b
  have v := Rat.mul_le_mul_of_nonneg_left (loss_le Q) (ell_nn (floor x) e)
  have w : (1:Rat) ≤ ↑(floor x) := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ floor x)
  grind

theorem saving (bv : PrefixDistribution) {s : Nat} (ps : 0 < s)
    (A D : Nat) (C : Rat) (hc : 1 ≤ C) :
    ∃ N₀ : Nat, ∃ K : Rat, 0 < K ∧ ∀ (x : Point) (Q : Nat) (b : Nat → Rat),
      N₀ ≤ floor x → Q^(2*s)*floor x ≤ (floor x)^s →
      moment Q b ≤ C*ell (floor x) D →
      Below (fun j => (ell (floor x) A*sum x Q b j).abs) (fun _ => K*↑(floor x)) ∧
      (ell (floor x) A*total (Finite.pos Q) b).abs ≤ C*↑(floor x) := by
  obtain ⟨B,H,N,h⟩ := bv (2*A+D)
  have nh : (0:Rat) ≤ ↑H := Rat.natCast_nonneg
  have hH : (1:Rat) ≤ ↑H+2 := by grind
  have pc := Rat.mul_le_mul_of_nonneg_left hH (show 0 ≤ C by grind)
  refine ⟨4+N+LogSaving.threshold (B*s)+LogSaving.threshold ((2*A+D)*s),
    12*C*(↑H+2),by grind,?_⟩
  intro x Q b big rng hm
  have p : 4 ≤ floor x := by omega
  have r := margin ps rng (2*A+D) (by omega)
  have qn : Q ≤ floor x := by
    have l : 0 < (L (floor x))^(2*A+D) := Nat.pow_pos (Nat.succ_pos _)
    exact Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) Q)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ l) r)
  have v := h (floor x) Q (by omega) (margin ps rng B (by omega))
  obtain ⟨J,u⟩ := available p r v
  refine ⟨⟨absolute (times (Low.cauchy_constant _) (weighted_sum x Q b)),
    Low.cauchy_constant _,?_⟩,round_bound _ _ _ _ b hc hm r⟩
  intro d
  refine ⟨J,fun j _ hj _ => ?_⟩
  have a := u j hj
  rw [unpack] at a
  have t := product (ell_nn _ _) (moment_nn _ _) Rat.natCast_nonneg hc hH hm a
    (weighted p qn b (offset j) j)
  have y := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=d))
  grind

#print axioms reduced
#print axioms available
#print axioms saving
end Egyptian.PrimeDistribution
