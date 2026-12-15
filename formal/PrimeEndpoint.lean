import BandSum
import Layers
import TwoTypes

/-! From two explicit, still analytic, inequalities on the actual
ordered labels in prime bands, to a strict upper coefficient for
the sum of all ordered triples. -/
namespace Egyptian.PrimeEnd
open Egyptian.Enclosures Egyptian.Layers Egyptian.Finite
set_option maxHeartbeats 2000000

def level (X : Nat) := (↑(Dyadic.L X) : Rat) * logApprox 2 X
def size (X : Nat) := (↑X : Rat)*(level X*level X)
def full (X : Nat) := Band.count prime Split.f X
def spanCount (X : Nat) := Band.inc prime Split.f X

private theorem log_mono {x y : Nat} (le : x ≤ y) : logApprox 2 x ≤ logApprox 2 y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm]
  exact (nest _ (by decide +kernel) (by decide +kernel) 0 x d).1

theorem level_mono {x y : Nat} (le : x ≤ y) : level x ≤ level y := by
  have hx : 0 ≤ logApprox 2 x :=
    Rat.le_trans (by decide +kernel) (log_mono (Nat.zero_le _))
  have d : Dyadic.L x ≤ Dyadic.L y := by
    unfold Dyadic.L
    by_cases h : x = 0
    · rw [h]; simp
    · have hy : y ≠ 0 := by omega
      have := (Nat.le_log2 hy).mpr (Nat.le_trans (Nat.log2_self_le h) le)
      omega
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr d) hx)
    (Rat.mul_le_mul_of_nonneg_left (log_mono le) Rat.natCast_nonneg)

theorem size_bound (X : Nat) : 0 ≤ size X ∧ 2*size (X/2) ≤ size X ∧
    (0 < X → (↑X : Rat) ≤ 3*size X) := by
  have nn (i : Nat) : 0 ≤ level i :=
    Rat.le_trans (by decide +kernel) (level_mono (Nat.zero_le _))
  have u := level_mono (Nat.div_le_self X 2)
  have r := Rat.mul_le_mul_of_nonneg_left u (nn (X/2))
  have w := Rat.mul_le_mul_of_nonneg_right u (nn X)
  have s := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans r w) (Rat.natCast_nonneg (a := X/2))
  have e := Rat.natCast_le_natCast.mpr (by omega : 2*(X/2) ≤ X)
  rw [Rat.natCast_mul] at e
  have z := Rat.mul_nonneg (nn X) (nn X)
  have v := Rat.mul_le_mul_of_nonneg_right e z
  unfold size
  refine ⟨Rat.mul_nonneg Rat.natCast_nonneg z,by grind,?_⟩
  intro h
  have b : 2/3 ≤ level X := Rat.le_trans (by decide +kernel) (level_mono h)
  have t := Rat.mul_le_mul_of_nonneg_right b (nn X)
  have i := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ 3*(level X*level X) by grind)
    (Rat.natCast_nonneg (a := X))
  grind

theorem band_identity (X : Nat) :
    spanCount X = 3*(Boxes.labelSum 4 X (Band.hi prime X) +
      Second.labelSum 4 X (Band.hi prime X)) := by
  simp only [spanCount,Band.inc,Band.count,← Boxes.sum_formula,← Second.sum_formula]
  suffices aux : ∀ l : List Nat, (∀ p ∈ l, prime p = true) →
      (l.map Split.f).sum = 3 * ((l.map (Boxes.F 4)).sum + (l.map (Second.F 4)).sum) from
    aux _ fun _ hp => (Bool.and_eq_true _ _).mp (mem_domain.mp hp).2 |>.1
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro h
    have step := ih (fun q g => h q (by simp [g]))
    simp only [List.map_cons,List.sum_cons,step,Split.pointwise (h p (by simp))]
    omega

def Input (X : Nat) :=
  let L := fun p : Nat => logApprox (↑p : Rat) X
  let I := Boxes.labelSum 4 X (Band.hi prime X)
  let II := Second.labelSum 4 X (Band.hi prime X)
  14*cubic X*↑I ≤ (3*evalI L + 1/1000000000)*size X ∧
  14*cubic X*↑II ≤ (3*evalII L + 1/1000000000)*size X

private theorem num (n : Nat) (hn : 2048 ≤ n) :
    9*sumApprox n ≤ (39764839/10000000)*(7*cubic n) := by
  rw [sameSequence]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 128 ≤ n by omega)
  have h := (uniform_endpoint k k k k k k k n hn).1
  have t : n = k+128 := by omega
  unfold areaApprox logApprox
  rw [show ((2:Rat)-1)/(2+1) = 1/3 by decide +kernel,
      show ((3:Rat)-1)/(3+1) = 1/2 by decide +kernel,
      show ((5:Rat)-1)/(5+1) = 2/3 by decide +kernel,
      show ((7:Rat)-1)/(7+1) = 3/4 by decide +kernel,
      show ((13:Rat)-1)/(13+1) = 6/7 by decide +kernel,
      show ((17:Rat)-1)/(17+1) = 8/9 by decide +kernel,
      show ((19:Rat)-1)/(19+1) = 9/10 by decide +kernel]
  unfold H at h
  rw [← t] at h
  exact h

def C : Rat := 397648391/100000000

theorem band {X : Nat} (h : Input X) (hx : 2048 ≤ X) :
    2*(↑(spanCount X) : Rat) ≤ C*size X := by
  have e := (size_bound X).1
  have l := zeta_floor X hx
  have u := Rat.mul_le_mul_of_nonneg_right (num X hx) e
  have b := Rat.mul_le_mul_of_nonneg_right l e
  have p : 0 < 7*cubic X := by grind
  apply Rat.le_of_mul_le_mul_left _ p
  rw [band_identity,Rat.natCast_mul,Rat.natCast_add]
  unfold sumApprox at u
  unfold Input at h
  unfold C
  grind

private theorem initial (N : Nat) : ∃ B : Nat, ∀ i < N, full i ≤ B := by
  induction N with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+full n,fun i hi => ?_⟩
    by_cases e : i=n
    · rw [e];omega
    · have := h i (by omega);omega

theorem accumulate {N : Nat} (h : ∀ X, N ≤ X → Input X) :
    ∃ B : Nat, ∀ X, (↑(full X) : Rat) ≤ C*size X + ↑B := by
  obtain ⟨B,b⟩ := initial (N+2048)
  refine ⟨B,?_⟩
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    have c : 0 ≤ C := by decide +kernel
    obtain ⟨s,t,_⟩ := size_bound X
    by_cases small : X < N+2048
    · have := Rat.natCast_le_natCast.mpr (b X small)
      have := Rat.mul_nonneg c s
      grind
    · have l := ih (X/2) (by omega)
      have g := Rat.mul_le_mul_of_nonneg_left t c
      have u := band (h X (by omega)) (by omega)
      have e : full X = full (X/2) + spanCount X := Band.split _ _ X
      rw [e,Rat.natCast_add]
      grind

/-- The last 10⁻⁸ is a uniform buffer; the bound is on the total
count of ordered triples, including ties and p = 2. -/
theorem upper {N : Nat} (h : ∀ X, N ≤ X → Input X) :
    ∃ M : Nat, ∀ X : Nat, M ≤ X →
      (↑(((domain X prime).map Split.f).sum) : Rat) + (1/100000000)*size X ≤
        (3976484/1000000)*size X := by
  obtain ⟨B,b⟩ := accumulate h
  refine ⟨300000000*B+1,fun X hx => ?_⟩
  have z := b X
  unfold C at z
  have hi := Rat.natCast_le_natCast.mpr (by omega : 300000000*B ≤ X)
  rw [Rat.natCast_mul] at hi
  have t := (size_bound X).2.2 (by omega)
  change (↑(full X) : Rat) + _ ≤ _
  grind

#print axioms accumulate
#print axioms upper
#print axioms level_mono
#print axioms size_bound
#print axioms band_identity
#print axioms band
end Egyptian.PrimeEnd
