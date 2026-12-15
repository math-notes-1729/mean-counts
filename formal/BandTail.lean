import BandMain

/-! Detect a large smooth part by a single divisor in (H, H*z]. -/
namespace Egyptian.BandCharge
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BalancedSum
open Egyptian.BalancedPacket (rough rough_spec)
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem one_smooth (z : Nat) : Smooth 1 z := by
  intro p d e
  have u := (prime_spec _).mp e
  have r := Nat.dvd_one.mp d
  omega

theorem extend {p b z : Nat} (pr : prime p = true) (pz : p ≤ z) (s : Smooth b z) :
    Smooth (p*b) z := by
  intro q dq eq
  by_cases d : q ∣ p
  · rcases ((prime_spec _).mp pr).2 q d with a|a
    · have u := ((prime_spec _).mp eq).1
      omega
    · exact a.symm ▸ pz
  · exact s q (((Split.cop eq p).mpr d).dvd_of_dvd_mul_left dq) eq

theorem extract {N : Nat} (pn : 0 < N) (z : Nat) :
    ∃ M R, M*R=N ∧ Smooth M z ∧ (∀ p, p ∣ R → prime p = true → z < p) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases e : ∃ p, p ∣ N ∧ prime p = true ∧ p ≤ z
    · obtain ⟨p,⟨k,eq⟩,pr,a⟩ := e
      have g := ((prime_spec _).mp pr).1
      have pk := Nat.pos_of_mul_pos_left (eq ▸ pn : 0 < p*k)
      have lt : k < N := by simpa only [eq,Nat.one_mul] using Nat.mul_lt_mul_of_pos_right g pk
      obtain ⟨M,R,f,s,h⟩ := ih k lt pk
      exact ⟨p*M,R,by rw [Nat.mul_assoc,f,eq],extend pr a s,h⟩
    · exact ⟨1,N,Nat.one_mul _,one_smooth _,fun p d pr =>
        Nat.lt_of_not_ge (fun a => e ⟨p,d,pr,a⟩)⟩

theorem small_iff {H z N : Nat} (pn : 0 < N) :
    Small H z N ↔ ∀ d, d ∣ N → Smooth d z → d ≤ H := by
  constructor
  · rintro ⟨M,R,fac,h,_,u⟩ d dv s
    have pd := Nat.pos_of_dvd_of_pos dv pn
    have pr := Nat.pos_of_dvd_of_pos (show R ∣ N from fac ▸ Nat.dvd_mul_left R M) pn
    have pm := Nat.pos_of_dvd_of_pos (show M ∣ N from ⟨R,fac.symm⟩) pn
    have a := cop (smooth_iff.mpr ⟨pd,Nat.le_refl _,s⟩)
      (rough_spec.mpr ⟨pr,Nat.le_refl _,u⟩)
    exact Nat.le_trans (Nat.le_of_dvd pm (a.dvd_of_dvd_mul_right (fac.symm ▸ dv))) h
  · intro v
    obtain ⟨M,R,fac,s,u⟩ := extract pn z
    exact ⟨M,R,fac,v _ ⟨R,fac.symm⟩ s,s,u⟩

theorem cross_threshold {H z N : Nat} (s : Smooth N z) (h : 1 ≤ H) (a : H < N) :
    ∃ d, d ∣ N ∧ Smooth d z ∧ H < d ∧ d ≤ H*z := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    obtain ⟨p,pr,dv⟩ := MeanDensity.Composite.primeFactor N (by omega)
    have pz := s p dv ((prime_spec _).mpr pr)
    obtain ⟨k,rfl⟩ := dv
    have pk := Nat.pos_of_mul_pos_left (by omega : 0 < p*k)
    by_cases b : H < k
    · have lt : k < p*k := by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right pr.1 pk
      have sk : Smooth k z := fun q dq => s q (Nat.dvd_trans dq (Nat.dvd_mul_left k p))
      obtain ⟨d,dd,u,v,w⟩ := ih k lt sk b
      exact ⟨d,Nat.dvd_trans dd (Nat.dvd_mul_left k p),u,v,w⟩
    · exact ⟨_,Nat.dvd_refl _,s,a,by rw [Nat.mul_comm p k];exact Nat.mul_le_mul (by omega) pz⟩

def tail (H z : Nat) := (smooth (H*z) z).filter fun d => decide (H < d)

theorem tail_iff {H z d : Nat} :
    d ∈ tail H z ↔ H < d ∧ d ≤ H*z ∧ Smooth d z := by
  rw [tail,List.mem_filter,smooth_iff,decide_eq_true_eq]
  grind

/-- The exceptional event is witnessed by one divisor in a bounded interval. -/
theorem exceptional {H z N : Nat} (h : 1 ≤ H) (pn : 0 < N) :
    ¬Small H z N ↔ ∃ d ∈ tail H z, d ∣ N := by
  rw [small_iff pn]
  constructor
  · intro a
    apply Classical.byContradiction
    intro b
    apply a
    intro M d s
    apply Nat.le_of_not_gt
    intro t
    obtain ⟨x,dx,sx,l,u⟩ := cross_threshold s h t
    exact b ⟨x,tail_iff.mpr ⟨l,u,sx⟩,Nat.dvd_trans dx d⟩
  · rintro ⟨d,r,v⟩ f
    obtain ⟨l,_,s⟩ := tail_iff.mp r
    exact Nat.not_lt_of_ge (f d v s) l

def hitTerm (x : Pair) (d : Nat) := item d 0 x 1

theorem hitTerm_nn (x : Pair) (d : Nat) : 0 ≤ hitTerm x d := by
  simp only [hitTerm,item,Nat.pow_zero,Rat.natCast_ofNat]
  split <;> decide +kernel

theorem tail_hit {H z : Nat} (h : 1 ≤ H) (x : Pair) (bad : ¬Small H z (number x)) :
    1 ≤ S (tail H z) (hitTerm x) := by
  obtain ⟨d,hd,dv⟩ := (exceptional h (show 0 < number x from Nat.succ_pos _)).mp bad
  have nd : (tail H z).Nodup := ((ndpos _).filter _).filter _
  have sub : [d] ⊆ tail H z := by simp [hd]
  have eq : S [d] (hitTerm x) = 1 := by
    simp [S,hitTerm,item,dv,Rat.add_zero]
  rw [← eq,subset_sum nd (by simp) sub]
  apply Selberg.mono
  intro r _
  split
  · exact Rat.le_refl
  · exact hitTerm_nn _ _

theorem tail_one {A B d : Nat} (p : 0 < d) (q : d ≤ B) :
    total (grid A B) (fun x => hitTerm x d) ≤ ↑(2*A*B) * (↑d:Rat)⁻¹ := by
  unfold hitTerm
  rw [BalancedSum.count,Nat.mul_one,Nat.pow_zero,Rat.natCast_ofNat,Rat.mul_one]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr p)
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p)),Rat.mul_one,
    Rat.mul_comm,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (BalancedBox.linear_side p q A)

#print axioms small_iff
#print axioms exceptional
#print axioms tail_hit
#print axioms tail_one
end Egyptian.BandCharge
