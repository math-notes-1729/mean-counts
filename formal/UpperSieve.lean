import SieveWeights

/-! A weighted, finite Selberg inequality. The list of rows may repeat.
No unproved asymptotic bound is supplied to this theorem. -/
namespace Egyptian.Selberg
open Egyptian.Finite
set_option maxHeartbeats 1200000

def target (Z n : Nat) : Rat := if prime n && decide (Z < n) then 1 else 0
def test (l : List Nat) (w : Nat → Rat) (n : Nat) := S l fun i => w i * I i n
def mass (ns : List Nat) (v : Nat → Rat) (d : Nat) := S ns fun n => v n * I d n

theorem majorant {P Z : Nat} (hz : 0 < Z) (w : Nat → Rat) (one : w 1 = 1) (n : Nat) :
    target Z n ≤ test (support P Z) w n * test (support P Z) w n := by
  unfold target
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨pr,gt⟩ := h
    have lt := of_decide_eq_true gt
    have e : test (support P Z) w n = 1 := by
      have eq : test (support P Z) w n =
          S (support P Z) (fun i => if 1=i then 1 else 0) := by
        apply congr
        intro i hi
        have le := (mem_support.mp hi).1
        by_cases d : i ∣ n
        · have a : i=1 := (((prime_spec n).mp pr).2 i d).resolve_right (by omega)
          subst i
          rw [one,I,ite_eq_left (Nat.one_dvd n),ite_eq_left rfl,Rat.one_mul]
        · have ne : 1 ≠ i := by intro a; subst i; exact d (Nat.one_dvd _)
          rw [I,ite_eq_right d,ite_eq_right ne,Rat.mul_zero]
      rw [eq, diagonal (support_nd P Z) 1 (support_one _ _ hz)]
    rw [e,Rat.mul_one]
    exact Rat.le_refl
  · rcases @Rat.le_total 0 (test (support P Z) w n) with h|h
    · exact Rat.mul_nonneg h h
    · have hh := Rat.neg_le_neg h
      have hh' : 0 ≤ -test (support P Z) w n := by grind
      have := Rat.mul_nonneg hh' hh'
      grind

theorem lcm_hit (i j n : Nat) : I i n * I j n = I (Nat.lcm i j) n := by
  have e : Nat.lcm i j ∣ n ↔ i ∣ n ∧ j ∣ n :=
    ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left i j) h,
      Nat.dvd_trans (Nat.dvd_lcm_right i j) h⟩,fun h => Nat.lcm_dvd h.1 h.2⟩
  by_cases d : i ∣ n <;> by_cases g : j ∣ n <;> simp [I,e,d,g] <;> decide +kernel

theorem square_sum (l ns : List Nat) (v w : Nat → Rat) :
    S ns (fun n => v n * (test l w n * test l w n)) =
      form l w (fun i j => mass ns v (Nat.lcm i j)) := by
  let F := fun n i j => w i*w j*(v n*I (Nat.lcm i j) n)
  calc
    _ = S ns (fun n => S l (fun i => S l (F n i))) := by
      apply congr
      intro n _
      let f := fun i => w i*I i n
      change v n * (S l f * S l f) = _
      rw [← smul,← smul]
      apply congr
      intro i _
      rw [Rat.mul_comm (S l f),← smul,← smul]
      apply congr
      intro j _
      unfold F f
      rw [← lcm_hit]
      grind
    _ = S l (fun i => S ns (fun n => S l (F n i))) :=
      commute ns l (fun n i => S l (F n i))
    _ = _ := by
      apply congr
      intro i _
      rw [commute ns l (fun n => F n i)]
      apply congr
      intro j _
      exact smul ns (w i*w j) (fun n => v n * I (Nat.lcm i j) n)

private theorem bounded {a b r E : Rat} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hr : -E ≤ r ∧ r ≤ E) : a*b*r ≤ E := by
  have step : ∀ x y : Rat, -1 ≤ x ∧ x ≤ 1 → -E ≤ y ∧ y ≤ E → -E ≤ x*y ∧ x*y ≤ E := by
    intro x y hx hy
    rcases @Rat.le_total 0 y with h|h
    · have l := Rat.mul_le_mul_of_nonneg_right hx.1 h
      have u := Rat.mul_le_mul_of_nonneg_right hx.2 h
      grind
    · have l := Rat.mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ -y by grind)
      have u := Rat.mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ -y by grind)
      grind
  rw [Rat.mul_assoc]
  exact (step a _ ha (step b r hb hr)).2

theorem finite_sieve (c P Z : Nat) (hz : 0 < Z) (ns : List Nat)
    (v : Nat → Rat) (hv : ∀ n ∈ ns, 0 ≤ v n) (M : Rat) (E : Nat → Rat)
    (err : ∀ i ∈ support P Z, ∀ j ∈ support P Z,
      let d := Nat.lcm i j; -E d ≤ mass ns v d - M*g c d ∧ mass ns v d - M*g c d ≤ E d) :
    S ns (fun n => v n*target Z n) ≤ M / S (support P Z) (b c) +
      S (support P Z) (fun i => S (support P Z) (fun j => E (Nat.lcm i j))) := by
  let l := support P Z
  let w := coeff l mu (b c) (g c)
  obtain ⟨_,one,bd,law⟩ := sieve_law c P Z hz
  have a : S ns (fun n => v n*target Z n) ≤ S ns (fun n => v n*(test l w n*test l w n)) :=
    mono (fun n hn => Rat.mul_le_mul_of_nonneg_left (majorant hz w one n) (hv n hn))
  apply Rat.le_trans a
  rw [square_sum,Rat.div_def,← law]
  unfold form
  rw [← smul,← add]
  apply mono
  intro i hi
  rw [← smul,← add]
  apply mono
  intro j hj
  have e := bounded (bd _ hi) (bd _ hj) (err i hi j hj)
  change w i*w j*(mass ns v (Nat.lcm i j)-M*g c (Nat.lcm i j)) ≤ E (Nat.lcm i j) at e
  change w i*w j*mass ns v (Nat.lcm i j) ≤ M*(w i*w j*g c (Nat.lcm i j))+E (Nat.lcm i j)
  grind

#print axioms majorant
#print axioms square_sum
#print axioms finite_sieve
end Egyptian.Selberg
