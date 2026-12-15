import DivisorExpansion

/-! An explicit reciprocal-square tail and a logarithmic cost even when
the common multiple contains arbitrarily many extra prime factors. -/
namespace Egyptian.ChargeBound
open Egyptian.Harmonic Egyptian.FactorTree Egyptian.ClassError Egyptian.DivisorExpansion
set_option maxHeartbeats 2000000

variable {a B i k : Nat} {ps : List Nat}

theorem step (hi : 0 < i) :
    recp (i+1)*recp (i+1) ≤ recp i - recp (i+1) := by
  have eq : recp i - recp (i+1) = recp i * recp (i+1) := by
    have h := inverse i hi
    have e := inverse (i+1) (by omega)
    rw [Rat.natCast_add] at e
    grind
  rw [eq]
  exact Rat.mul_le_mul_of_nonneg_right (decreasing hi (Nat.le_succ _))
    (Rat.le_of_lt (positive _ (by omega)))

theorem tail (hb : 0 < B) (m : Nat) :
    mass (B+1) m (fun i => recp i * recp i) ≤ recp B - recp (B+m) := by
  induction m with
  | zero => rw [empty,Nat.add_zero];grind
  | succ m ih =>
    have q := step (show 0 < B+m by omega)
    rw [last,show B+1+m=B+m+1 by omega,← Nat.add_assoc]
    grind

theorem budget (_pa : 0 < a) (hb : 0 < B) (m : Nat) :
    mass 1 (B+m) (charge a B) ≤ 2*recp a * hsum 1 B + recp B := by
  have small : mass 1 B (charge a B) = 2*recp a * hsum 1 B := by
    unfold hsum mass
    rw [← Selberg.smul]
    apply Selberg.congr
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [charge,ite_eq_left (show j ≤ B by omega),Rat.mul_comm]
  have large : mass (B+1) m (charge a B) =
      mass (B+1) m (fun i => recp i*recp i) := by
    apply Selberg.congr
    intro j hj
    rw [List.mem_range'_1] at hj
    simp only [charge,ite_eq_right (show ¬ j ≤ B by omega)]
  rw [join,small,Nat.add_comm 1 B,large]
  have h := tail hb m
  have e := positive (B+m) (by omega)
  grind

theorem total (pa : 0 < a) (hb : 0 < B) (v : Valid ps k) :
    cost ps 1 a B ≤ 2*recp a * hsum 1 B + recp B := by
  obtain ⟨m,h⟩ : ∃ m, ∀ i ∈ terms ps, i ≤ m := by
    suffices ∀ l : List Nat, ∃ m, ∀ i ∈ l, i ≤ m from this _
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons i t ih =>
      obtain ⟨b,hh⟩ := ih
      refine ⟨i+b,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · omega
      · have := hh x ht;omega
  have sub : terms ps ⊆ List.range' 1 (B+m) := by
    intro x hx
    have := FactorTree.pos v hx
    have := h x hx
    rw [List.mem_range'_1]
    omega
  refine Rat.le_trans ?_ (budget pa hb m)
  simp only [cost,Nat.one_mul]
  rw [Selberg.subset_sum (List.nodup_range' 1) (unique v) sub]
  apply Selberg.mono
  intro i hi
  rw [List.mem_range'_1] at hi
  split
  · exact Rat.le_refl
  · have ri := Rat.le_of_lt (positive i hi.1)
    have ra := Rat.le_of_lt (positive a pa)
    unfold charge
    split
    · exact Rat.mul_nonneg ri (Rat.mul_nonneg (by decide) ra)
    · exact Rat.mul_nonneg ri ri

#print axioms step
#print axioms tail
#print axioms total
end Egyptian.ChargeBound
