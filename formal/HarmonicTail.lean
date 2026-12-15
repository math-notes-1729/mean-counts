import SieveTail
import ThreeAxes

namespace Egyptian.HarmonicTail
open Egyptian.Harmonic Egyptian.Finite
set_option maxHeartbeats 1800000

def zone (k A T a t : Nat) := decide (a%k = A%k ∧ t%k = T%k)
def clean (M a t : Nat) := decide (Nat.Coprime (a.gcd M) (t%M))
def exactTest (k A T t a : Nat) := zone k A T a t && decide (Nat.Coprime a t)
def finiteTest (k A T M t a : Nat) := zone k A T a t && clean M a t
def loss (k A T M t a : Nat) := finiteTest k A T M t a && !(exactTest k A T t a)
def count (H : Nat) (w : Nat → Nat → Bool) (t : Nat) := Intervals.count (w t) 1 H
def score (F H : Nat) (w : Nat → Nat → Bool) :=
  weighted F F (fun t => ↑(count H w t))

variable {k M A T a t F Y H : Nat}

theorem subset (h : exactTest k A T t a = true) :
    finiteTest k A T M t a = true := by
  simp only [exactTest,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [finiteTest,clean,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h.1,?_⟩
  let d := (a.gcd M).gcd (t%M)
  have v : d ∣ a.gcd M := Nat.gcd_dvd_left _ _
  have l := Nat.dvd_trans v (Nat.gcd_dvd_left a M)
  have r : d ∣ t := (Nat.dvd_mod_iff (Nat.dvd_trans v (Nat.gcd_dvd_right a M))).mp
    (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_one.mp (h.2 ▸ Nat.dvd_gcd l r : d ∣ 1)

theorem beyond (smooth : ∀ d, 0 < d → d ≤ Y → d ∣ M) (pa : 0 < a)
    (h : loss k A T M t a = true) : Y < a.gcd t := by
  simp only [loss,finiteTest,exactTest,clean,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at h
  by_cases u : a.gcd t ≤ Y
  · have d := smooth _ (Nat.gcd_pos_of_pos_left t pa) u
    have g : a.gcd t ∣ a.gcd M := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) d
    have f : a.gcd t ∣ t%M := (Nat.dvd_mod_iff d).mpr (Nat.gcd_dvd_right _ _)
    have cp : Nat.Coprime a t := Nat.dvd_one.mp
      (show a.gcd t ∣ 1 by rw [← h.1.2.gcd_eq_one]; exact Nat.dvd_gcd g f)
    have x := h.2
    rw [h.1.1,decide_eq_true cp] at x
    contradiction
  omega

theorem split_count (H k A T M t : Nat) :
    count H (finiteTest k A T M) t = count H (exactTest k A T) t + count H (loss k A T M) t := by
  unfold count Intervals.count
  induction List.range' 1 H with
  | nil => rfl
  | cons a l ih =>
    have e := @subset k M A T a t
    cases v : finiteTest k A T M t a <;> cases w : exactTest k A T t a <;>
      simp [v,w,loss] at ih ⊢ <;> grind

theorem bound (_pf : 0 < F) (smooth : ∀ d, 0 < d → d ≤ Y → d ∣ M)
    (H k A T : Nat) : Y*Intervals.S (count H (loss k A T M)) F F ≤ (2*F)*H := by
  let r := fun t => (List.range' 1 H).filter (loss k A T M t)
  let l := cross (List.range' F F) r
  have nd : l.Nodup := ndcross (List.nodup_range' 1) (fun _ => (List.nodup_range' 1).filter _)
  have h : Y*l.length ≤ (2*F)*H := by
    apply SieveTail.lost_pairs _ _ _ _ nd
    rintro ⟨t,a⟩ hx
    simp only [l,r,mem_cross,List.mem_filter,List.mem_range'_1] at hx
    have le := beyond smooth (show 0 < a by omega) hx.2.2
    exact ⟨by omega,by omega,by omega,by omega,_,le,Nat.gcd_dvd_right _ _,Nat.gcd_dvd_left _ _⟩
  rw [show l.length = Intervals.S (count H (loss k A T M)) F F from cross_sum _ _] at h
  exact h

theorem difference (F H k A T M : Nat) :
    score F H (finiteTest k A T M) =
      score F H (exactTest k A T) + score F H (loss k A T M) := by
  unfold score weighted mass
  simp only [split_count,Rat.natCast_add,Rat.mul_add,Selberg.add]

theorem cost (pf : 0 < F) (smooth : ∀ d, 0 < d → d ≤ Y → d ∣ M)
    (H k A T : Nat) :
    0 ≤ score F H (finiteTest k A T M) - score F H (exactTest k A T) ∧
      (↑Y:Rat)*(score F H (finiteTest k A T M) - score F H (exactTest k A T)) ≤ 2*↑H := by
  rw [difference]
  let f := count H (loss k A T M)
  have g : 0 ≤ score F H (loss k A T M) :=
    sum_nonneg (fun t a _ => Rat.mul_nonneg (Rat.le_of_lt (positive t (by omega))) Rat.natCast_nonneg)
  have d : (↑F:Rat)*score F H (loss k A T M) ≤ ↑(Intervals.S f F F) := by
    rw [← cast_sum]
    unfold score weighted
    unfold mass
    rw [← Selberg.smul]
    apply mass_mono
    intro t low _
    have z := Rat.mul_le_mul_of_nonneg_right (decreasing pf low) (Rat.natCast_nonneg (a := f t))
    have w := Rat.mul_le_mul_of_nonneg_left z (Rat.natCast_nonneg (a := F))
    rw [← Rat.mul_assoc (↑F:Rat) (recp F),Rat.mul_comm _ (recp F),inverse F pf,Rat.one_mul] at w
    exact w
  have a := Rat.natCast_le_natCast.mpr (bound pf smooth H k A T)
  simp only [Rat.natCast_ofNat,Rat.natCast_mul] at a
  have e := Rat.mul_le_mul_of_nonneg_left d (Rat.natCast_nonneg (a := Y))
  unfold f at e
  refine ⟨by grind,Rat.le_of_mul_le_mul_left ?_ (natpos pf)⟩
  grind

#print axioms subset
#print axioms beyond
#print axioms bound
#print axioms difference
#print axioms cost
end Egyptian.HarmonicTail
