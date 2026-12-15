import BandPair

/-! Count occupied bands, regardless of how many primes or prime powers
a single band contributes. The half-open intervals are (lo, hi]. -/
namespace Egyptian.BandPair
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
open Egyptian.BalancedPacket (selected narrow)
set_option autoImplicit false

abbrev Band := Nat × Nat

def hit (N : Nat) (b : Band) : Bool :=
  (dvs N).any fun p => prime p && decide (b.1 < p ∧ p ≤ b.2)

def count (N : Nat) (bs : List Band) := (bs.filter (hit N)).length

/-- Sufficient separation, charged even for unoccupied bands. -/
def Sparse : Nat → List Band → Prop
  | _, [] => True
  | W, b :: bs => W ≤ b.1 ∧ b.1 ≤ b.2 ∧ Sparse (W*b.2) bs

variable {W U N M : Nat} {bs : List Band} {b : Band} {ps S : List Nat}

theorem hit_iff (n : 0 < N) :
    hit N b = true ↔ ∃ p, p ∣ N ∧ prime p = true ∧ b.1 < p ∧ p ≤ b.2 := by
  simp only [hit,List.any_eq_true,dv n,Bool.and_eq_true,decide_eq_true_eq]

theorem count_mono (m : 0 < M) (n : 0 < N) (d : M ∣ N) (bs : List Band) :
    count M bs ≤ count N bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have h : hit M b = true → hit N b = true := by
      intro t
      obtain ⟨p,q,r,s⟩ := (hit_iff m).mp t
      exact (hit_iff n).mpr ⟨p,Nat.dvd_trans q d,r,s⟩
    unfold count at *
    rw [List.filter_cons,List.filter_cons]
    split <;> split <;> grind

theorem separated_mono (h : Separated W ps) (le : U ≤ W) : Separated U ps := by
  induction ps generalizing W U with
  | nil => exact True.intro
  | cons p ps ih =>
    obtain ⟨a,b⟩ := h
    exact ⟨Nat.lt_of_le_of_lt le a,ih b (Nat.mul_le_mul_right p le)⟩

/-- Pick exactly one divisor prime per occupied band. -/
theorem representatives (n : 0 < N) (hw : 0 < W) (gap : Sparse W bs) :
    ∃ ps, ps.length = count N bs ∧ Separated W ps ∧ Occupied N ps := by
  induction bs generalizing W with
  | nil => exact ⟨[],rfl,True.intro,fun p m => False.elim (by simp at m)⟩
  | cons b bs ih =>
    obtain ⟨lo,hi,tail⟩ := gap
    have pos : 0 < b.2 := Nat.lt_of_lt_of_le hw (Nat.le_trans lo hi)
    obtain ⟨ps,len,sep,occ⟩ := ih (Nat.mul_pos hw pos) tail
    by_cases hb : hit N b = true
    · obtain ⟨p,d,pr,a,c⟩ := (hit_iff n).mp hb
      refine ⟨p::ps,?_,⟨Nat.lt_of_le_of_lt lo a,
        separated_mono sep (Nat.mul_le_mul_left W c)⟩,?_⟩
      · simp only [count,List.filter_cons,hb,ite_true,List.length_cons,len]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | h
        · exact ⟨pr,d⟩
        · exact occ q h
    · refine ⟨ps,?_,separated_mono sep (Nat.le_mul_of_pos_right _ pos),occ⟩
      simpa only [count,List.filter_cons,ite_eq_right hb] using len

theorem bands_discount (n : 0 < N) (hw : 0 < W) (gap : Sparse W bs)
    (nd : S.Nodup) (sub : S ⊆ dvs N) (h : Window W S) :
    3^count N bs * S.length ≤ 2^count N bs * tau N := by
  obtain ⟨ps,len,sep,occ⟩ := representatives n hw gap
  rw [← len]
  exact discount n hw sep occ nd sub h

theorem actual_bands {a D w : Nat} {f : Nat → Nat → Nat → Bool}
    (h : narrow w (selected f a D)) (gap : Sparse (2^w) bs) :
    3^count (a*a*D+1) bs * (selected f a D).length ≤
      2^count (a*a*D+1) bs * tau (a*a*D+1) := by
  obtain ⟨ps,len,sep,occ⟩ := representatives (Nat.succ_pos (a*a*D))
    (Nat.pow_pos (by decide)) gap
  rw [← len]
  exact actual h sep occ

/-- Starting exponent k, upper multiplier b, next exponent multiplier r. -/
def geometric (b r : Nat) : Nat → Nat → List Band
  | _, 0 => []
  | k, m+1 => (2^k,2^(b*k)) :: geometric b r (r*k) m

theorem geometric_length (b r k m : Nat) : (geometric b r k m).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [geometric,List.length_cons,ih]

theorem geometric_at (b r k : Nat) {v m : Nat} (h : v < m) :
    (geometric b r k m)[v]? = some (2^(r^v*k),2^(b*(r^v*k))) := by
  induction m generalizing v k with
  | zero => omega
  | succ m ih =>
    cases v with
    | zero => simp only [geometric,List.getElem?_cons_zero,Nat.pow_zero,Nat.one_mul]
    | succ v =>
      rw [geometric,List.getElem?_cons_succ,ih _ (Nat.lt_of_succ_lt_succ h),
        Nat.pow_succ,Nat.mul_assoc]

theorem geometric_sparse {b r k w : Nat} (a : 1 ≤ b) (c : b+1 ≤ r)
    (lo : w ≤ k) (m : Nat) : Sparse (2^w) (geometric b r k m) := by
  induction m generalizing k w with
  | zero => exact True.intro
  | succ m ih =>
    rw [geometric,Sparse,← Nat.pow_add]
    refine ⟨Nat.pow_le_pow_right (by decide) lo,
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ a),ih ?_⟩
    have le := Nat.mul_le_mul_right k c
    rw [Nat.succ_mul] at le
    omega

/-- The specific 256/1024 bands. Only w ≤ k is needed at the first band. -/
theorem actual_geometric {a D w k : Nat} {f : Nat → Nat → Nat → Bool}
    (h : narrow w (selected f a D)) (lo : w ≤ k) (m : Nat) :
    let t := count (a*a*D+1) (geometric 256 1024 k m)
    3^t * (selected f a D).length ≤ 2^t * tau (a*a*D+1) :=
  actual_bands h (geometric_sparse (by decide) (by decide) lo m)

#print axioms hit_iff
#print axioms count_mono
#print axioms separated_mono
#print axioms representatives
#print axioms bands_discount
#print axioms actual_bands
#print axioms geometric_length
#print axioms geometric_at
#print axioms geometric_sparse
#print axioms actual_geometric
end Egyptian.BandPair
