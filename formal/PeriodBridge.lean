import PeriodIITail
import SecondBoundary

/-!
Transport the finite sieve and its true large-prime losses to the ordered
Type II window of SecondBoundary. No condition on the residues at the
rejected keys is needed other than Matches.
-/
namespace Egyptian.PeriodII

open Egyptian.Finite

variable {m X a c d e i j t M T : Nat} {w : W}

theorem weak_window :
    e ∈ SecondWindow.window false m X a c d ↔ window m X (a,c,d,e) := by
  rw [SecondWindow.window_iff]
  constructor
  · rintro ⟨lower,upper,cut,_⟩
    obtain ⟨_,pm,pa,pc,pd,pe⟩ :=
      SecondWindow.output_positive (Nat.lt_of_le_of_lt (Nat.zero_le _) lower)
    exact ⟨pm,pa,pc,pd,pe,cut,lower,upper⟩
  · rintro ⟨_,_,_,_,_,cut,lower,upper⟩
    exact ⟨lower,upper,cut,by simp⟩

/-- The natural polynomial used for acceptance in the true window agrees
    with the one used in PeriodII, at all positive outputs. -/
theorem weak_exact (m X : Nat) (P : Nat → Bool) (a c d : Nat) :
    (SecondWindow.fibre false m X P a c d).length = trueE m X P a c d := by
  have nd : ((windowE m X a c d).filter fun e => actual m X P (a,c,d,e)).Nodup :=
    ((ndpos _).filter _).filter _
  apply eq_len (SecondWindow.fibre_nd _ _ _ _ _ _ _) nd
  intro e
  rw [SecondWindow.mem_fibre,List.mem_filter,actual,decide_eq_true_eq,mem_windowE]
  exact ⟨fun ⟨k,_⟩ => ⟨((mem_half _ _ _ _).mp k).1,k⟩,fun ⟨_,k⟩ => ⟨k,by simp⟩⟩

theorem weak_trial (bin : Binary w) (m X a c d : Nat) :
    ((SecondWindow.window false m X a c d).filter
      (fun e => decide (w a c d e = 1))).length = fibre m X w a c d := by
  have nd : (SecondWindow.window false m X a c d).Nodup := List.nodup_range'
  rw [fibre_as nd (fun _ => weak_window)]
  clear nd
  induction SecondWindow.window false m X a c d with
  | nil => rfl
  | cons k l ih =>
    rcases bin a c d k with b|b <;> simp [b,ih,Nat.add_comm]

theorem interior_both (small : SecondWindow.shift m a d ≤ X/2) (bin : Binary w)
    (P : Nat → Bool) (c : Nat) :
    SecondWindow.observed m X a c d (fun e => decide (w a c d e = 1)) =
      fibre m X w a c d + fibre m X w a c d ∧
    SecondWindow.multiplicity m X P a c d =
      trueE m X P a c d + trueE m X P a c d := by
  have eq : SecondWindow.window true m X a c d = SecondWindow.window false m X a c d := by
    rw [SecondWindow.window_interior small,SecondWindow.window_interior small]
  constructor
  · rw [SecondWindow.observed,eq,weak_trial bin]
  · have same : SecondWindow.fibre true m X P a c d =
        SecondWindow.fibre false m X P a c d := by rw [SecondWindow.fibre,eq];rfl
    rw [SecondWindow.multiplicity,same,weak_exact]

theorem cell_mem {v u : Nat} (lo : 2^u ≤ v) (hi : v < 2^u + 2^u) :
    v ∈ SecondBoundary.cell u := by
  rw [SecondBoundary.cell,List.mem_range']
  exact ⟨v-2^u,by omega,by rw [Nat.one_mul];omega⟩

theorem safe_doubles (bin : Binary w) (safe : SecondBoundary.Safe m X i j t M T)
    (P : Nat → Bool) :
    block (2^i) (2^j) (2^t) (fun a c d =>
      SecondWindow.observed m X a c d (fun e => decide (w a c d e = 1))) =
        2*block (2^i) (2^j) (2^t) (fibre m X w) ∧
    SecondBoundary.total m X P i j t = 2*(genuine m X P (2^i) (2^j) (2^t)).length := by
  have small {a c d : Nat} (ha : 2^i ≤ a) (la : a < 2^i + 2^i)
      (hc : 2^j ≤ c) (lc : c < 2^j + 2^j) (hd : 2^t ≤ d) (ld : d < 2^t + 2^t) :
      SecondWindow.shift m a d ≤ X/2 :=
    (SecondBoundary.safe_interior safe (cell_mem ha la) (cell_mem hc lc) (cell_mem hd ld)).1
  constructor
  · rw [Nat.two_mul,← block_add]
    exact block_congr fun _ c _ ha la hc lc hd ld =>
      (interior_both (small ha la hc lc hd ld) bin P c).1
  · rw [SecondBoundary.total_eq,← trueE_sum,Nat.two_mul,← block_add]
    change block (2^i) (2^j) (2^t) (SecondWindow.multiplicity m X P) = _
    exact block_congr fun _ c _ ha la hc lc hd ld =>
      (interior_both (small ha la hc lc hd ld) bin P c).2

/-- Explicit comparison between the ordered finite table and the literal
    Type II solution count on the safe dyadic block. -/
theorem bridge {m X Y i j t M T : Nat} {P : Nat → Bool} {w : W}
    (h : Matches m X Y P w) (bin : Binary w) (safe : SecondBoundary.Safe m X i j t M T) :
    let V := block (2^i) (2^j) (2^t) (fun a c d =>
      SecondWindow.observed m X a c d (fun e => decide (w a c d e = 1)))
    let F := SecondBoundary.total m X P i j t
    F ≤ V ∧ m*Y*V ≤ m*Y*F + 480*X := by
  obtain ⟨ev,ef⟩ := safe_doubles bin safe P
  obtain ⟨lo,hi⟩ := box_error h bin (2^i) (2^j) (2^t)
  dsimp only
  rw [ev,ef]
  exact ⟨Nat.mul_le_mul_left 2 lo,by grind⟩

#print axioms weak_window
#print axioms weak_exact
#print axioms weak_trial
#print axioms interior_both
#print axioms safe_doubles
#print axioms bridge

end Egyptian.PeriodII
