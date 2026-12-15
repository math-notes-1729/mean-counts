import FirstCutoff

/-! Actual losses in the two order windows. The bound for adding one
prime retains the divisibility condition on a or f for use in sums. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.FirstWindow Egyptian.Finite Egyptian.Density
set_option maxHeartbeats 1200000

variable {m X a D f c q Y H : Nat} {s : Bool}

theorem width_le (h : Base m a D f) (ph : 0 < H) (hx : X ≤ a*D*H) (b : Bool) :
    width b X a D f ≤ H := by
  have pk := Nat.mul_pos h.2.1 h.2.2.1
  have u := (span_error pk X f).1
  rw [Nat.mul_assoc] at u
  have w : width b X a D f ≤ span X (a*D) f := by unfold width first span; omega
  have t := Nat.le_of_mul_le_mul_left (c := a*D)
    (show a*D*(2*span X (a*D) f) ≤ a*D*(H+2) by
      rw [Nat.mul_add, Nat.mul_comm (a*D) 2,← Nat.mul_assoc,Nat.mul_comm (a*D) 2,
        Nat.mul_assoc]
      omega) pk
  omega

private theorem edges (w : c ∈ window s X a D f) (hw : width s X a D f ≤ H) :
    first s X a D f < c ∧ c ≤ first s X a D f+H := by
  rw [window,List.mem_range'_1] at w
  omega

/-- No interior assumption, including for f and the lower order edge. -/
theorem gap_le (h : Base m a D f) (ph : 0 < H) (hx : X ≤ a*D*H)
    (Y : Nat) (P : Nat → Bool) :
    gap Y X a D f P ≤ 2*(a*f).log2*(H/(Y+1)+1) := by
  have pf := Nat.mul_pos h.2.1 h.2.2.2.1
  have b (s : Bool) : ((window s X a D f).filter (missed Y a D f P)).length ≤
      (a*f).log2*(H/(Y+1)+1) := by
    apply SieveTail.large_primes (a*f) Y (first s X a D f) H pf _
      ((List.nodup_range' 1).filter _)
    intro x mem
    obtain ⟨w,ok⟩ := List.mem_filter.mp mem
    have u := edges w (width_le h ph hx s)
    exact ⟨u.1,u.2,((missed_iff pf).mp ok).2⟩
  rw [Nat.mul_assoc,Nat.two_mul]
  exact Nat.add_le_add (b false) (b true)

def flagged (p a f : Nat) : Bool := decide (p ∣ a ∨ p ∣ f)

theorem next_hit (Y a f c : Nat) (ok : clean Y a f c) (no : ¬clean (Y+1) a f c) :
    flagged (Y+1) a f = true ∧ Y+1 ∣ c := by
  apply Classical.byContradiction
  intro bad
  apply no
  rw [clean_iff]
  intro p hp sm conflict
  by_cases e : p ≤ Y
  · exact (clean_iff _ _ _ _).mp ok p hp e conflict
  have eq : Y+1=p := by omega
  rw [eq] at bad
  apply bad
  refine ⟨decide_eq_true ?_,conflict.1⟩
  by_cases dv : p ∣ a
  · exact Or.inl dv
  · exact Or.inr (((Split.cop hp a).mpr dv).dvd_of_dvd_mul_left conflict.2)

/-- Only rows divisible by the new prime can disappear. The indicator
on the right is allowed to overcount at composite steps. -/
theorem step (h : Base m a D f) (ph : 0 < H) (hx : X ≤ a*D*H)
    (Y : Nat) (P : Nat → Bool) :
    truncated Y X a D f P ≤ truncated (Y+1) X a D f P +
      if flagged (Y+1) a f then 2*(H/(Y+1)+1) else 0 := by
  have one (s : Bool) :
      ((window s X a D f).filter (keep Y a D f P)).length ≤
      ((window s X a D f).filter (keep (Y+1) a D f P)).length +
        if flagged (Y+1) a f then H/(Y+1)+1 else 0 := by
    let extra := if flagged (Y+1) a f then SieveTail.hits (first s X a D f) H (Y+1) else []
    have sub : (window s X a D f).filter (keep Y a D f P) ⊆
        (window s X a D f).filter (keep (Y+1) a D f P) ++ extra := by
      intro c hc
      obtain ⟨w,k⟩ := List.mem_filter.mp hc
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at k
      rw [List.mem_append]
      by_cases ok : clean (Y+1) a f c
      · exact Or.inl (List.mem_filter.mpr ⟨w,by simp [keep,ok,k.2]⟩)
      · obtain ⟨hit,d⟩ := next_hit _ _ _ _ k.1 ok
        have e := edges w (width_le h ph hx s)
        right
        rw [show extra = SieveTail.hits (first s X a D f) H (Y+1) by simp [extra,hit]]
        exact SieveTail.hits_mem (Nat.succ_pos _) e.1 e.2 d
    have nd : ((window s X a D f).filter (keep Y a D f P)).Nodup :=
      (List.nodup_range' 1).filter _
    have le := nd.length_le_of_subset sub
    split <;> rename_i g <;> simpa [extra,g,SieveTail.hits] using le
  have lo := one false
  have hi := one true
  unfold truncated observed
  split <;> rename_i g <;> simp [g] at lo hi <;> omega

/-- The truncation error is one-sided. The period rounding on the
upper side does not pay for the omitted prime factors. -/
theorem actual (hq : q ∣ modulus Y) (r : Nat) (h : Base m a D f) (small : f ≤ X/2) :
    let N := modulus Y
    let R := residues Y q r a D f
    let W := a*D*N*multiplicity m X (Band.reduced m q r) a D f
    let E := 2*(a*D)*(N+1)*R
    W ≤ X*R + E ∧ X*R ≤ W + E + a*D*N*gap Y X a D f (Band.reduced m q r) := by
  have t := rounded hq r h small
  dsimp only at t ⊢
  rw [split h,Nat.mul_add] at t
  unfold Close at t
  omega

#print axioms width_le
#print axioms gap_le
#print axioms next_hit
#print axioms step
#print axioms actual
end Egyptian.FirstCutoff
