import BandSum
import EulerRows
import TwoTypes

/-! Precise remaining premises for both ratios of Theorem 1.2.
The scale uses the actual residue count at modulus Y!, and a rational
approximation to (log X)^3. No actual integer-distribution estimate
is inferred from a congruence count. -/
namespace Egyptian.Band
open Egyptian.Enclosures Egyptian.Density Egyptian.Volumes
set_option maxHeartbeats 1800000

def reduced (m q r n : Nat) := decide (n % q = r % q ∧ Nat.Coprime m n)

noncomputable def scale (m q r Y X : Nat) :=
  let L := (↑(Egyptian.Dyadic.L X) : Rat) * logApprox 2 X
  (↑X : Rat) * L * L * L * rowDensity m q r Y / (24 * ↑m * ↑q)

private theorem mulpos {a b : Rat} (h : 0 < a) (k : 0 < b) : 0 < a*b := by
  have v := Rat.mul_lt_mul_of_pos_left k h
  rwa [Rat.mul_zero] at v

theorem scale_pos {m q r Y X : Nat} (hm : 0 < m) (hq : 0 < q)
    (h : Nat.gcd (Nat.gcd m q) r = 1) (hy : q ≤ Y) (hx : 0 < X) :
    0 < scale m q r Y X := by
  have hp : 0 < rowDensity m q r Y := by
    rw [row_eq hq hy]
    exact (bounded _ (regular h) Y).1
  have hl : 0 < logApprox 2 X := by
    cases X with
    | zero => omega
    | succ x =>
      have e := (nest ((2-1)/(2+1)) (by decide +kernel) (by decide +kernel) 0 1 x).1
      have g : 0 < horner ((2-1)/(2+1)) 0 0 1 := by decide +kernel
      unfold logApprox
      grind
  have hL := mulpos (Rat.natCast_lt_natCast.mpr
      (show 0 < Egyptian.Dyadic.L X from Nat.succ_pos _)) hl
  have d := mulpos (mulpos (by decide +kernel : (0:Rat) < 24)
    (Rat.natCast_lt_natCast.mpr hm)) (Rat.natCast_lt_natCast.mpr hq)
  have pos := mulpos (mulpos (mulpos (mulpos (Rat.natCast_lt_natCast.mpr hx) hL) hL) hL) hp
  apply Classical.byContradiction
  intro hn
  have n : scale m q r Y X ≤ 0 := by grind
  have z := Rat.mul_le_mul_of_nonneg_right n (Rat.le_of_lt d)
  rw [scale,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.zero_mul] at z
  grind

def close (k A a : Nat) (S : Rat) :=
  (↑k : Rat)*((↑A : Rat)-↑a*S) ≤ S ∧ (↑k : Rat)*(↑a*S-↑A) ≤ S

/-- The estimates need hold only for one sufficiently large,
fixed cutoff Y at each accuracy, not uniformly as Y tends to infinity. -/
def SampleEstimates (P : Nat → Bool) (m q r b : Nat) :=
  ∀ k : Nat, ∃ Y, q ≤ Y ∧ ∃ N, ∀ X : Nat, N ≤ X →
    close k (Boxes.labelSum m X (hi P X)) 10 (scale m q r Y X) ∧
    close k (Second.labelSum m X (hi P X)) b (scale m q r Y X)

private theorem compare {A B b k : Nat} {S : Rat} (hs : 0 < S)
    (a : close (20*k+1) A 10 S) (c : close (20*k+1) B b S)
    (bb : b=3 ∨ b=4) :
    0 < B ∧ k*(b*A) ≤ k*(10*B) + b*B ∧ k*(10*B) ≤ k*(b*A) + b*B := by
  have x : 0 ≤ (↑k : Rat)*S := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hs)
  have y : (0:Rat) < ↑B ∧
      (↑k : Rat)*(↑b*↑A) ≤ ↑k*(10*↑B)+↑b*↑B ∧
      (↑k : Rat)*(10*↑B) ≤ ↑k*(↑b*↑A)+↑b*↑B := by
    simp only [close,Rat.natCast_add,Rat.natCast_mul] at a c
    have step (v : Rat) (t : ((↑(20:Nat) : Rat)*↑k+↑(1:Nat))*v ≤ S) :
        v ≤ S ∧ 20*(↑k : Rat)*v ≤ S := by
      by_cases he : 0 ≤ v
      · have hv := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) he
        grind
      · have hv := Rat.mul_le_mul_of_nonneg_left (show v ≤ 0 by grind)
          (Rat.natCast_nonneg (a := k))
        grind
    have la := step _ a.1
    have ua := step _ a.2
    have lc := step _ c.1
    have uc := step _ c.2
    rcases bb with rfl|rfl <;> grind
  refine ⟨Rat.natCast_lt_natCast.mp y.1,Rat.natCast_le_natCast.mp ?_,
    Rat.natCast_le_natCast.mp ?_⟩
  · simp only [Rat.natCast_mul,Rat.natCast_add]
    exact y.2.1
  · simp only [Rat.natCast_mul,Rat.natCast_add]
    exact y.2.2

theorem ratio {m q r b : Nat} {P : Nat → Bool} (hm : 0 < m) (hq : 0 < q)
    (h : Nat.gcd (Nat.gcd m q) r = 1) (bb : b = 3 ∨ b = 4)
    (est : SampleEstimates P m q r b) :
    Tends (count P (Boxes.F m)) (count P (Second.F m)) 10 b := by
  apply cumulative
  refine ⟨by omega,fun k => ?_⟩
  obtain ⟨Y,u,N,d⟩ := est (20*k+1)
  refine ⟨N+1,fun X hx => ?_⟩
  obtain ⟨a,c⟩ := d X (by omega)
  simp only [inc,count,Boxes.sum_formula,Second.sum_formula]
  exact compare (scale_pos hm hq h u (by omega)) a c bb

theorem reduced_ratio {m q r : Nat} (hm : 0 < m) (hq : 0 < q)
    (h : Nat.gcd (Nat.gcd m q) r = 1) (est : SampleEstimates (reduced m q r) m q r 3) :
    Tends (count (reduced m q r) (Boxes.F m)) (count (reduced m q r) (Second.F m)) 10 3 :=
  ratio hm hq h (Or.inl rfl) est

theorem unrestricted_four (est : SampleEstimates (fun _ => true) 4 1 0 4) :
    Tends (count (fun _ => true) (Boxes.F 4)) (count (fun _ => true) (Second.F 4)) 5 2 := by
  obtain ⟨_,d⟩ := ratio (by decide) (by decide) (by decide) (Or.inr rfl) est
  refine ⟨by decide,fun k => ?_⟩
  obtain ⟨B,a⟩ := d k
  refine ⟨B,fun i hi => ?_⟩
  have h := a i hi
  simp only [← Nat.mul_assoc] at h ⊢
  grind

#print axioms scale_pos
#print axioms ratio
#print axioms reduced_ratio
#print axioms unrestricted_four
end Egyptian.Band
