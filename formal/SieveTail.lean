import Finite

/-! Actual coprimality losses for Section 6. All lengths count the
original candidates, with no uniformity or distribution assumption. -/
namespace Egyptian.SieveTail
open Egyptian.Finite
set_option maxHeartbeats 1500000

/-- A list containing every multiple in the interval (lo,lo+H]. -/
def hits (lo H d : Nat) := (List.range (H/d+1)).map fun j => d*(lo/d+1+j)

theorem hits_mem {lo H d x : Nat} (pd : 0 < d) (a : lo < x) (b : x ≤ lo+H)
    (c : d ∣ x) : x ∈ hits lo H d := by
  obtain ⟨i,rfl⟩ := c
  have z : lo/d < i := Nat.div_lt_of_lt_mul a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show lo/d+1 ≤ i from z)
  apply List.mem_map.mpr
  refine ⟨j,List.mem_range.mpr ?_,rfl⟩
  have g := Nat.lt_mul_div_succ lo pd
  rw [Nat.mul_add] at b
  have u : j ≤ H/d := (Nat.le_div_iff_mul_le pd).mpr (by rw [Nat.mul_comm];omega)
  omega

private theorem shrink {p q N : Nat} (hq : prime q = true) (ne : q ≠ p)
    (hp : prime p = true) (h : q ∣ p*N) : q ∣ N := by
  have cp : Nat.Coprime q p := by
    rcases ((prime_spec q).mp hq).2 _ (Nat.gcd_dvd_left q p) with a|a
    · exact a
    · have d : q ∣ p := a ▸ Nat.gcd_dvd_right q p
      have e := ((prime_spec p).mp hp).2 q d
      exact False.elim (ne (e.resolve_left (by have := ((prime_spec q).mp hq).1; omega)))
  exact cp.dvd_of_dvd_mul_left h

theorem distinct (xs : List Nat) (nd : xs.Nodup) {N : Nat} (pn : 0 < N)
    (h : ∀ p ∈ xs, prime p = true ∧ p ∣ N) : xs.length ≤ N.log2 := by
  apply (Nat.le_log2 (Nat.ne_of_gt pn)).mpr
  induction xs generalizing N with
  | nil => exact pn
  | cons p xs ih =>
    obtain ⟨hp,r,d⟩ := h p (by simp)
    rw [d] at h pn ⊢
    obtain ⟨ne,u⟩ := List.nodup_cons.mp nd
    have b := ih u (N := r) (Nat.pos_of_mul_pos_left pn) (by
      intro q hq
      obtain ⟨pr,e⟩ := h q (by simp [hq])
      exact ⟨pr,shrink pr (by intro eq;subst q;contradiction) hp e⟩)
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm p]
    exact Nat.mul_le_mul b ((prime_spec p).mp hp).1

def divisors (N Z : Nat) := domain N (fun p => prime p && decide (Z < p ∧ p ∣ N))

/-- Apply to N = af, x = c in I, or N = ad, x = e in II. -/
theorem large_primes (N Z lo H : Nat) (pn : 0 < N) (xs : List Nat)
    (nd : xs.Nodup) (loss : ∀ x ∈ xs, lo < x ∧ x ≤ lo+H ∧
      ∃ p, prime p = true ∧ Z < p ∧ p ∣ N ∧ p ∣ x) :
    xs.length ≤ N.log2 * (H/(Z+1)+1) := by
  let v := divisors N Z
  have qual (p : Nat) (e : p ∈ v) : prime p = true ∧ Z < p ∧ p ∣ N := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (mem_domain.mp e).2
  have card := distinct v (nd_domain _ _) pn
    (fun p e => ⟨(qual p e).1,(qual p e).2.2⟩)
  have incl : xs ⊆ v.flatMap (hits lo H) := by
    intro x hx
    obtain ⟨a,b,p,pr,z,d,e⟩ := loss x hx
    apply List.mem_flatMap.mpr
    refine ⟨p,mem_domain.mpr ⟨⟨by omega,Nat.le_of_dvd pn d⟩,?_⟩,
      hits_mem (by omega) a b e⟩
    simp [pr,z,d]
  have aux (l : List Nat) (h : ∀ p ∈ l, Z < p) :
      (l.flatMap (hits lo H)).length ≤ l.length*(H/(Z+1)+1) := by
    induction l with
    | nil => simp
    | cons j ys ih =>
      have a := ih (fun p u => h p (by simp [u]))
      have b : H/j ≤ H/(Z+1) := Nat.div_le_div_left (a := H) (h j (by simp)) (by omega)
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      simp only [hits,List.length_map,List.length_range] at *
      omega
  exact Nat.le_trans (nd.length_le_of_subset incl)
    (Nat.le_trans (aux v (fun p t => (qual p t).2.1)) (Nat.mul_le_mul_right _ card))

def mults (A d : Nat) := (List.range (A/d)).map fun i => d*(i+1)

theorem mults_spec {x A d : Nat} (h : 0 < d) :
    x ∈ mults A d ↔ 0 < x ∧ x ≤ A ∧ d ∣ x := by
  simp only [mults,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨Nat.mul_pos h (Nat.succ_pos _),?_,Nat.dvd_mul_right _ _⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le h).mp hi
  · rintro ⟨px,le,i,rfl⟩
    cases i with
    | zero => simp at px
    | succ i =>
      rw [Nat.mul_comm] at le
      exact ⟨i,(Nat.le_div_iff_mul_le h).mpr le,rfl⟩

def pairs (A C d : Nat) := cross (mults A d) (fun _ => mults C d)
def cover (A C : Nat) : Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | Y, k+1 => pairs A C (Y+1) ++ cover A C (Y+1) k

theorem one_divisor (A C d : Nat) : (pairs A C d).length = A/d*(C/d) := by
  have len (l : List Nat) : (cross l (fun _ => mults C d)).length = l.length*(C/d) := by
    induction l with
    | nil => simp [cross]
    | cons i xs ih =>
      rw [cross,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
        Nat.succ_mul,← ih]
      simp only [mults,List.length_map,List.length_range,cross]
      omega
  rw [pairs,len,mults,List.length_map,List.length_range]

/-- Repetitions count all pairs (a,c) once for every offending divisor
in (Y,Y+k]. This also controls the absolute tail of the Mobius expansion. -/
theorem absolute_tail (A C Y k : Nat) : Y * (cover A C Y k).length ≤ A*C := by
  induction k generalizing Y with
  | zero => simp [cover]
  | succ k ih =>
    rw [cover,List.length_append,one_divisor]
    have a := Nat.mul_le_mul (Nat.mul_div_le A (Y+1)) (Nat.mul_div_le C (Y+1))
    have b := Nat.mul_le_mul_left Y (ih (Y+1))
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos Y)
    have c := Nat.mul_le_mul_right ((A/(Y+1))*(C/(Y+1)))
      (Nat.mul_le_mul_left (Y+1) (Nat.le_succ Y))
    grind

theorem include_pair {A C Y k a c d : Nat} (pa : 0 < a) (pc : 0 < c)
    (la : a ≤ A) (lc : c ≤ C) (da : d ∣ a) (dc : d ∣ c)
    (lo : Y < d) (hi : d ≤ Y+k) : (a,c) ∈ cover A C Y k := by
  induction k generalizing Y with
  | zero => omega
  | succ k ih =>
    rw [cover,List.mem_append]
    by_cases eq : d=Y+1
    · subst d
      exact Or.inl (mem_cross.mpr ⟨(mults_spec (by omega)).mpr ⟨pa,la,da⟩,
        (mults_spec (by omega)).mpr ⟨pc,lc,dc⟩⟩)
    · exact Or.inr (ih (by omega) (by omega))

theorem lost_pairs (A C Y : Nat) (l : List (Nat × Nat)) (nd : l.Nodup)
    (h : ∀ z ∈ l, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≤ A ∧ z.2 ≤ C ∧
      ∃ d, Y < d ∧ d ∣ z.1 ∧ d ∣ z.2) : Y*l.length ≤ A*C := by
  have sub : l ⊆ cover A C Y A := by
    rintro ⟨a,c⟩ hm
    obtain ⟨pa,pc,la,lc,d,lo,da,dc⟩ := h _ hm
    have v := Nat.le_trans (Nat.le_of_dvd pa da) la
    exact include_pair pa pc la lc da dc lo (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (nd.length_le_of_subset sub))
    (absolute_tail A C Y A)

abbrev Quad := Nat × Nat × Nat × Nat
def combine (p q : List (Nat × Nat)) (f : (Nat × Nat) → (Nat × Nat) → Quad) :=
  (cross p (fun _ => q)).map (fun t => f t.1 t.2)

theorem len_combine (p q : List (Nat × Nat)) (f : (Nat × Nat) → (Nat × Nat) → Quad) :
    (combine p q f).length = p.length*q.length := by
  rw [combine,List.length_map]
  induction p with
  | nil => simp [cross]
  | cons x xs ih =>
    rw [cross,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,← ih]
    exact Nat.add_comm _ _

theorem pair_all {a c A C : Nat} (ha : 0 < a) (la : a ≤ A) (hc : 0 < c) (lc : c ≤ C) :
    (a,c) ∈ pairs A C 1 :=
  mem_cross.mpr ⟨(mults_spec (by decide)).mpr ⟨ha,la,Nat.one_dvd _⟩,
    (mults_spec (by decide)).mpr ⟨hc,lc,Nat.one_dvd _⟩⟩

def bad (A C D E Y : Nat) (z : Quad) :=
  let (a,c,d,e) := z
  0 < a ∧ a ≤ A ∧ 0 < c ∧ c ≤ C ∧ 0 < d ∧ d ≤ D ∧ 0 < e ∧ e ≤ E ∧
    ∃ p, prime p = true ∧ Y < p ∧ ((p ∣ a ∧ p ∣ c) ∨ (p ∣ e ∧ p ∣ a*d))

/-- A whole rectangular envelope for the Type II rows. It may first
be cut by arbitrary inequalities or by congruence tests. -/
theorem typeII (A C D E Y : Nat) (xs : List Quad) (nd : xs.Nodup)
    (h : ∀ x ∈ xs, bad A C D E Y x) :
    Y*xs.length ≤ 3*(A*C*D*E) := by
  let a₁ := combine (cover A C Y A) (pairs D E 1) (fun u v => (u.1,u.2,v.1,v.2))
  let a₂ := combine (cover A E Y A) (pairs C D 1) (fun u v => (u.1,v.1,v.2,u.2))
  let a₃ := combine (cover D E Y D) (pairs A C 1) (fun u v => (v.1,v.2,u.1,u.2))
  have incl : xs ⊆ a₁ ++ a₂ ++ a₃ := by
    rintro ⟨a,c,d,e⟩ hx
    obtain ⟨pa,la,pc,lc,pd,ld,pe,le,p,pr,t,v⟩ := h _ hx
    rw [List.mem_append,List.mem_append]
    rcases v with ⟨da,dc⟩ | ⟨de,du⟩
    · have u := Nat.le_trans (Nat.le_of_dvd pa da) la
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨((a,c),(d,e)),mem_cross.mpr
        ⟨include_pair pa pc la lc da dc t (by omega), pair_all pd ld pe le⟩,rfl⟩))
    rcases ((prime_spec _).mp pr).2 _ (Nat.gcd_dvd_left p a) with cop|eq
    · have dd : p ∣ d := Nat.Coprime.dvd_of_dvd_mul_left cop du
      have u := Nat.le_trans (Nat.le_of_dvd pd dd) ld
      exact Or.inr (List.mem_map.mpr ⟨((d,e),(a,c)),mem_cross.mpr
        ⟨include_pair pd pe ld le dd de t (by omega),pair_all pa la pc lc⟩,rfl⟩)
    · have da : p ∣ a := eq ▸ Nat.gcd_dvd_right p a
      have u := Nat.le_trans (Nat.le_of_dvd pa da) la
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨((a,e),(c,d)),mem_cross.mpr
        ⟨include_pair pa pe la le da de t (by omega),pair_all pc lc pd ld⟩,rfl⟩))
  have n := Nat.mul_le_mul_left Y (nd.length_le_of_subset incl)
  simp only [a₁,a₂,a₃,List.length_append,len_combine,one_divisor,Nat.div_one] at n
  have g := Nat.mul_le_mul_right (D*E) (absolute_tail A C Y A)
  have l := Nat.mul_le_mul_right (C*D) (absolute_tail A E Y A)
  have j := Nat.mul_le_mul_right (A*C) (absolute_tail D E Y D)
  grind

#print axioms typeII
#print axioms len_combine
#print axioms mults_spec
#print axioms one_divisor
#print axioms absolute_tail
#print axioms include_pair
#print axioms lost_pairs
#print axioms hits_mem
#print axioms distinct
#print axioms large_primes
end Egyptian.SieveTail
