import Packing
import PrimeSplit

/-! Eliminate the divisor-sum and Gram hypotheses by peeling primes. -/
namespace Egyptian.Selberg
open Egyptian.Finite
set_option maxHeartbeats 1000000

theorem factor_prime (j : Nat) (h : 1 < j) : ∃ p, prime p = true ∧ p ∣ j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : prime j = true
    · exact ⟨j,e,Nat.dvd_refl _⟩
    have b : ¬ (∀ k : Nat, k ∣ j → k=1 ∨ k=j) :=
      fun pr => e ((prime_spec j).mpr ⟨h,pr⟩)
    obtain ⟨k,hk⟩ := Classical.not_forall.mp b
    have d : k ∣ j := Classical.byContradiction fun nd => hk (fun g => False.elim (nd g))
    have ne : k ≠ 1 := fun g => hk (fun _ => .inl g)
    have nj : k ≠ j := fun g => hk (fun _ => .inr g)
    have nz : k ≠ 0 := by intro eq; subst k; simp at d; omega
    have le := Nat.le_of_dvd (by omega) d
    obtain ⟨p,u,v⟩ := ih k (by omega) (by omega)
    exact ⟨p,u,Nat.dvd_trans v d⟩

theorem split_divs {l : List Nat} (nd : l.Nodup) (cl : Closed l)
    (sf : SquarefreeList l) {p n : Nat} (pr : prime p = true) (pn : p*n ∈ l) :
    (divs l (p*n)).Perm (divs l n ++ (divs l n).map (fun i => p*i)) := by
  have hp := ((prime_spec p).mp pr).1
  have h0 : 0 < p := by omega
  have nn : (divs l n).Nodup := nd.sublist List.filter_sublist
  have hn := cl _ pn n (Nat.dvd_mul_left _ _)
  have cp := (Split.cop pr n).mp (sf _ _ pn)
  have nr : (divs l n ++ (divs l n).map (fun i => p*i)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nn,ndmap nn (fun _ _ _ _ eq => Nat.mul_left_cancel h0 eq),?_⟩
    intro a ha b hb e
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    subst a
    exact cp (Nat.dvd_trans (Nat.dvd_mul_right p k) (of_decide_eq_true (List.mem_filter.mp ha).2))
  apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) nr).mpr
  intro k
  simp only [divs,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hk,d⟩
    by_cases a : p ∣ k
    · obtain ⟨i,rfl⟩ := a
      have b := Nat.dvd_of_mul_dvd_mul_left h0 d
      exact .inr ⟨i,⟨cl n hn i b,b⟩,rfl⟩
    · exact .inl ⟨hk,((Split.cop pr k).mpr a).symm.dvd_of_dvd_mul_left d⟩
  · rintro (⟨hk,d⟩ | ⟨i,⟨_,d⟩,rfl⟩)
    · exact ⟨hk,Nat.dvd_trans d (Nat.dvd_mul_left n p)⟩
    · have b := Nat.mul_dvd_mul_left p d
      exact ⟨cl _ pn _ b,b⟩

theorem join (x y : List Nat) (f : Nat → Rat) : S (x++y) f = S x f + S y f := by
  induction x with
  | nil => rw [nil,List.nil_append,Rat.zero_add]
  | cons i x ih => rw [List.cons_append,cons,cons,ih,Rat.add_assoc]

theorem step_divs {l : List Nat} (nd : l.Nodup) (cl : Closed l)
    (sf : SquarefreeList l) {p n : Nat} (pr : prime p = true) (pn : p*n ∈ l)
    (w : Nat → Rat) (mul : ∀ a c, a*c ∈ l → w (a*c) = w a*w c) :
    S (divs l (p*n)) w = (1+w p)* S (divs l n) w := by
  rw [same_sum w (split_divs nd cl sf pr pn),join,Rat.add_mul,Rat.one_mul,← smul]
  apply congrArg (fun z => S (divs l n) w + z)
  unfold S
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro i hi
  have dv : i ∣ n := of_decide_eq_true (List.mem_filter.mp hi).2
  exact mul p i (cl _ pn _ (Nat.mul_dvd_mul_left p dv))

theorem at_one {l : List Nat} (nd : l.Nodup) (h : 1 ∈ l) (w : Nat → Rat) :
    S (divs l 1) w = w 1 := by
  have e : (divs l 1).Perm [1] := by
    apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) (by simp)).mpr
    intro j
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
    exact ⟨fun a => Nat.dvd_one.mp a.2,by rintro rfl; exact ⟨h,Nat.dvd_refl _⟩⟩
  rw [same_sum w e,cons,nil,Rat.add_zero]

theorem divisor_mu {l : List Nat} (nd : l.Nodup) (cl : Closed l) (sf : SquarefreeList l)
    (pos : ∀ x ∈ l, 0 < x) (mu : Nat → Rat)
    (m1 : mu 1 = 1) (mp : ∀ p ∈ l, prime p = true → mu p = -1)
    (mul : ∀ a c, a*c ∈ l → mu (a*c) = mu a*mu c) (j : Nat) (hj : j ∈ l) :
    S (divs l j) mu = if j=1 then 1 else 0 := by
  by_cases h : j=1
  · subst j; rw [at_one nd hj,m1,ite_eq_left rfl]
  rw [ite_eq_right h]
  have := pos j hj
  obtain ⟨p,pr,⟨n,rfl⟩⟩ := factor_prime j (by omega)
  rw [step_divs nd cl sf pr hj mu mul,mp p (cl _ hj _ (Nat.dvd_mul_right p n)) pr]
  grind

theorem euler {l : List Nat} (nd : l.Nodup) (cl : Closed l) (sf : SquarefreeList l)
    (pos : ∀ x ∈ l, 0 < x) (w g : Nat → Rat)
    (w1 : w 1 = 1) (g1 : g 1 = 1)
    (wm : ∀ a c, a*c ∈ l → w (a*c) = w a*w c)
    (gm : ∀ a c, a*c ∈ l → g (a*c) = g a*g c)
    (loc : ∀ p ∈ l, prime p = true → g p*(1+w p) = 1) (j : Nat) (hj : j ∈ l) :
    g j * S (divs l j) w = 1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j=1
    · subst j; rw [at_one nd hj,w1,g1,Rat.one_mul]
    have := pos j hj
    obtain ⟨p,pr,⟨n,rfl⟩⟩ := factor_prime j (by omega)
    have hp := ((prime_spec p).mp pr).1
    have hn := cl _ hj _ (Nat.dvd_mul_left n p)
    have lt : n < p*n := by
      have pn := pos _ hn
      have := Nat.mul_lt_mul_of_pos_right hp pn
      omega
    have a := ih n lt hn
    have b := loc p (cl _ hj _ (Nat.dvd_mul_right p n)) pr
    rw [step_divs nd cl sf pr hj w wm,gm p n hj]
    calc
      _ = (g p*(1+w p)) * (g n*S (divs l n) w) := by grind
      _ = 1 := by rw [a,b,Rat.one_mul]

theorem lcm_factor (g : Nat → Rat) (gm : ∀ a b, Nat.Coprime a b → g (a*b) = g a*g b)
    {l : List Nat} (sf : SquarefreeList l) (pos : ∀ x ∈ l, 0 < x)
    (i : Nat) (hi : i ∈ l) (j : Nat) (hj : j ∈ l) :
    g i*g j = g (Nat.lcm i j)*g (Nat.gcd i j) := by
  let d := Nat.gcd i j
  let a := i/d
  let b := j/d
  have pd : 0 < d := Nat.gcd_pos_of_pos_left _ (pos _ hi)
  have ca : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd pd
  have ei : d*a=i := Nat.mul_div_cancel' (Nat.gcd_dvd_left i j)
  have ej : d*b=j := Nat.mul_div_cancel' (Nat.gcd_dvd_right i j)
  have e : Nat.lcm i j = d*(a*b) := by
    apply Nat.mul_left_cancel pd
    have lcm : d * Nat.lcm i j = i*j := Nat.gcd_mul_lcm _ _
    rw [lcm]
    calc
      _ = (d*a)*(d*b) := by rw [ei,ej]
      _ = _ := by grind
  have da := sf d a (by rwa [ei])
  have db := sf d b (by rwa [ej])
  have ea := gm d a da
  have eb := gm d b db
  rw [ei] at ea
  rw [ej] at eb
  rw [e,gm d _ (da.mul_right db),gm _ _ ca,ea,eb]
  change g d * g a * (g d * g b) = g d * (g a * g b) * g d
  grind

#print axioms factor_prime
#print axioms divisor_mu
#print axioms euler
#print axioms lcm_factor
end Egyptian.Selberg
