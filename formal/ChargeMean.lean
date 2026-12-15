import PrimeMass

/-! One finite inequality for all divisor-closed supports and admissible weights. -/
namespace Egyptian.SmoothMean
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p q s z d b X : Nat}

variable {xs : List Nat} {w : Nat → Rat} {K : Rat}

def Closed (xs : List Nat) : Prop :=
  ∀ d ∈ xs, 0 < d ∧ ∀ r, r ∣ d → r ∈ xs

def Admits (xs : List Nat) (z : Nat) (w : Nat → Rat) (K : Rat) : Prop :=
  ∀ p ∈ primes z, ∀ r, p*r ∈ xs →
    (2+K)*↑p*w (p*r) ≤ (2*K)*w r

def units (w : Nat → Rat) (p d : Nat) : Rat := ↑(mult p d)*w d

def quotients (xs : List Nat) (p : Nat) :=
  (xs.filter fun d => decide (p ∣ d)).map (·/p)

theorem quotients_sub (cl : Closed xs) (p : Nat) : quotients xs p ⊆ xs := by
  intro r hr
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp hr
  have u := (cl d (List.mem_filter.mp h).1).2
  have v := of_decide_eq_true (List.mem_filter.mp h).2
  exact u _ ⟨p,(Nat.div_mul_cancel v).symm⟩

theorem quotient_nd (nx : xs.Nodup) (p : Nat) : (quotients xs p).Nodup := by
  refine ndmap (nx.filter _) ?_
  intro a ha b hb eq
  have x := of_decide_eq_true (List.mem_filter.mp ha).2
  have y := of_decide_eq_true (List.mem_filter.mp hb).2
  change a/p=b/p at eq
  exact (Nat.div_mul_cancel x).symm.trans ((congrArg (·*p) eq).trans (Nat.div_mul_cancel y))

theorem quotient_multiple {r : Nat} (h : r ∈ quotients xs p) : p*r ∈ xs := by
  obtain ⟨d,hf,rfl⟩ := List.mem_map.mp h
  obtain ⟨e,f⟩ := List.mem_filter.mp hf
  rwa [Nat.mul_div_cancel' (of_decide_eq_true f)]

theorem strip_once (nx : xs.Nodup) (w : Nat → Rat) (p : Nat) :
    S xs (units w p) = S (quotients xs p) (fun r => units w p (p*r)) := by
  let l := xs.filter fun d => decide (p ∣ d)
  have a : S xs (units w p) = S l (units w p) := by
    rw [subset_sum nx (nx.filter _) (fun _ t => (List.mem_filter.mp t).1)]
    apply Selberg.congr
    intro d h
    split
    · rfl
    · rename_i n
      have nd : ¬p ∣ d := fun e => n (List.mem_filter.mpr ⟨h,decide_eq_true e⟩)
      simp [units,mult_zero nd]
  rw [a]
  unfold quotients S
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  simp only [Function.comp_def,Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.mp hd).2)]

theorem step_point (hp : p ∈ primes z) (cl : Closed xs) (h : Admits xs z w K)
    {r : Nat} (a : r ∈ quotients xs p) :
    (2+K)*↑p*units w p (p*r) ≤ (2*K)*(w r + units w p r) := by
  have pr := ((prime_spec p).mp (prime_mem.mp hp).1).1
  have hr := (cl r (quotients_sub cl p a)).1
  have t := h p hp r (quotient_multiple a)
  have b := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=mult p r+1))
  rw [Rat.natCast_add,Rat.natCast_ofNat] at b
  unfold units
  rw [mult_step pr hr,Rat.natCast_add,Rat.natCast_ofNat]
  grind

theorem raw_cost (hp : p ∈ primes z) (cl : Closed xs) (nx : xs.Nodup)
    (pos : ∀ d ∈ xs, 0 ≤ w d) (k : 0 ≤ K) (h : Admits xs z w K) :
    (2+K)*↑p*S xs (units w p) ≤ (2*K)*(S xs w + S xs (units w p)) := by
  have a := Selberg.mono (fun r hr => step_point hp cl h (r:=r) hr)
  rw [smul,smul,← strip_once nx w p] at a
  have u : ∀ d ∈ xs, 0 ≤ w d + units w p d :=
    fun d hd => Rat.add_nonneg (pos _ hd) (Rat.mul_nonneg Rat.natCast_nonneg (pos _ hd))
  have b := minor (quotient_nd nx p) nx (quotients_sub cl p) u
  rw [Selberg.add xs] at b
  apply Rat.le_trans a
  have nn : 0 ≤ 2*K := Rat.mul_nonneg (by decide +kernel) k
  have c := Rat.mul_le_mul_of_nonneg_left b nn
  exact c

theorem unit_bound (hp : p ∈ primes z) (cl : Closed xs) (nx : xs.Nodup)
    (pos : ∀ d ∈ xs, 0 ≤ w d) (k : 0 ≤ K) (h : Admits xs z w K) :
    S xs (units w p) ≤ inv p * (K * S xs w) := by
  have pp := ((prime_spec _).mp (prime_mem.mp hp).1).1
  have pg : (2:Rat) ≤ ↑p := by
    simpa using (Rat.natCast_le_natCast.mpr (show 2 ≤ p from pp))
  have ps := Rat.natCast_pos.mpr (show 0 < p by omega)
  have f : 0 ≤ S xs (units w p) :=
    s_nn (fun i u => Rat.mul_nonneg Rat.natCast_nonneg (pos _ u))
  have t := raw_cost hp cl nx pos k h
  have m := Rat.mul_le_mul_of_nonneg_right pg (Rat.mul_nonneg k f)
  have u : (↑p:Rat)*S xs (units w p) ≤ K*S xs w := by grind
  have v := Rat.mul_le_mul_of_nonneg_left u (inv_nn (show 0 < p by omega))
  unfold inv at *
  rwa [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt ps),Rat.one_mul] at v

def paid (xs : List Nat) (z : Nat) (w : Nat → Rat) :=
  S xs (fun d => (↑(cost z d):Rat)*w d)

theorem paid_eq (xs : List Nat) (z : Nat) (w : Nat → Rat) :
    paid xs z w = S (primes z) (fun p => ↑(bits p)*S xs (units w p)) := by
  have aux : S (primes z) (fun p => ↑(bits p)*S xs (units w p)) =
      S (primes z) (fun p => S xs (fun d => ↑(bits p) * units w p d)) := by
    simp only [smul]
  rw [aux,commute]
  apply Selberg.congr
  intro d _
  rw [cost,BalancedMoment.cast_sum,Rat.mul_comm,← smul]
  apply Selberg.congr
  intro p _
  rw [bill,Rat.natCast_mul,units]
  grind

theorem weighted_mean (cl : Closed xs) (nx : xs.Nodup) (pos : ∀ d ∈ xs, 0 ≤ w d)
    (k : 0 ≤ K) (h : Admits xs (2^s) w K) :
    paid xs (2^s) w ≤ 4 * ↑s * (K * S xs w) := by
  rw [paid_eq]
  have a : S (primes (2^s)) (fun p => ↑(bits p)*S xs (units w p)) ≤
      S (primes (2^s)) (fun p => (K*S xs w)*rate p) := by
    apply Selberg.mono
    intro p hp
    have b := Rat.mul_le_mul_of_nonneg_left (unit_bound hp cl nx pos k h)
      (Rat.natCast_nonneg (a:=bits p))
    unfold rate
    grind
  rw [smul,Rat.mul_comm (K*S xs w)] at a
  exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right (prime_budget s)
    (Rat.mul_nonneg k (s_nn pos)))

theorem smooth_closed (X z : Nat) : Closed (smooth X z) := by
  intro d hd
  obtain ⟨a,b,c⟩ := smooth_iff.mp hd
  refine ⟨a,?_⟩
  intro r dr
  exact smooth_iff.mpr ⟨Nat.pos_of_dvd_of_pos dr a,Nat.le_trans (Nat.le_of_dvd a dr) b,
    fun p h => c p (Nat.dvd_trans h dr)⟩

#print axioms quotients_sub
#print axioms quotient_nd
#print axioms quotient_multiple
#print axioms strip_once
#print axioms step_point
#print axioms raw_cost
#print axioms unit_bound
#print axioms paid_eq
#print axioms weighted_mean
#print axioms smooth_closed
end Egyptian.SmoothMean
