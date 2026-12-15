import FactorTree
import PrimeWeights

/-! Squarefree support for the signed sum. Selberg.mu by itself is
completely multiplicative and is used only on this support. -/
namespace Egyptian.Ramanujan
open Egyptian.FactorTree Egyptian.FirstDensity Egyptian.Finite
set_option maxHeartbeats 1600000
variable {ps qs : List Nat} {k p n L D : Nat}

def SqFree (n : Nat) := ∀ p, prime p = true → ¬ p*p ∣ n
noncomputable def mob (n : Nat) : Rat :=
  if n ∈ terms (factors 1 n) then Selberg.mu n else 0

theorem sf (v : Valid ps k) (h : n ∈ terms ps) : SqFree n := by
  induction ps generalizing n with
  | nil =>
    simp [terms] at h
    intro p pr d
    rw [h] at d
    have a := big pr
    have b := Nat.le_mul_of_pos_right p (show 0 < p by omega : 0 < p)
    have e := Nat.dvd_one.mp d
    omega
  | cons q ps ih =>
    obtain ⟨w,qr,_,no⟩ := in_tail v
    rw [terms,List.mem_append,List.mem_map] at h
    rcases h with u|⟨m,hm,rfl⟩
    · exact ih w u
    intro p pr d
    by_cases a : p ∣ q
    · have b := ((Finite.prime_spec q).mp qr).2 p a
      have c := big pr
      have e : p=q := by omega
      subst q
      exact no (prime_in w pr hm (Nat.dvd_of_mul_dvd_mul_left (by omega) d))
    have r := (Split.cop pr q).mpr a
    exact ih w hm p pr ((Nat.coprime_mul_iff_left.mpr ⟨r,r⟩).dvd_of_dvd_mul_left d)

theorem one_in (ps : List Nat) : 1 ∈ terms ps := by
  induction ps with
  | nil => simp [terms]
  | cons p ps ih => simp [terms,ih]

theorem insert (h : n ∈ terms ps) (a : p ∈ ps) (b : ¬p ∣ n) : p*n ∈ terms ps := by
  induction ps generalizing n with
  | nil => simp at a
  | cons q ps ih =>
    rw [terms,List.mem_append,List.mem_map] at h ⊢
    rcases h with u|⟨m,hm,rfl⟩
    · rcases List.mem_cons.mp a with rfl|v
      · exact .inr ⟨n,u,rfl⟩
      · exact .inl (ih u v b)
    · rcases List.mem_cons.mp a with rfl|v
      · exact False.elim (b (Nat.dvd_mul_right _ _))
      have c : ¬p ∣ m := fun e => b (Nat.dvd_trans e (Nat.dvd_mul_left _ _))
      exact .inr ⟨p*m,ih hm v c,by rw [← Nat.mul_assoc,Nat.mul_comm q p,Nat.mul_assoc]⟩

theorem support (pn : 0 < n) (h : SqFree n) (a : ∀ p, prime p = true → p ∣ n → p ∈ ps) :
    n ∈ terms ps := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n=1
    · rw [e]; exact one_in ps
    obtain ⟨p,pr,m,rfl⟩ := Selberg.factor_prime n (by omega)
    have b := big pr
    have pm : 0 < m := Nat.pos_of_mul_pos_left pn
    have sm : m < p*m := by have := Nat.mul_lt_mul_of_pos_right b pm;omega
    have r : ∀ d, d ∣ m → d ∣ p*m := fun d hd => Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
    have u := ih m sm pm (fun q pq d => h q pq (r _ d)) (fun q pq d => a q pq (r _ d))
    exact insert u (a p pr (Nat.dvd_mul_right _ _))
      (fun d => h p pr (Nat.mul_dvd_mul_left _ d))

theorem mob_support (pn : 0 < n) : n ∈ terms (factors 1 n) ↔ SqFree n := by
  refine ⟨sf (factors_valid 1 pn), fun h => support pn h ?_⟩
  intro p pr d
  exact (FirstDensity.mem pn).mpr ⟨d,pr,fun e => Nat.ne_of_gt (big pr) (Nat.dvd_one.mp e)⟩

#print axioms sf
#print axioms support
#print axioms mob_support
end Egyptian.Ramanujan
