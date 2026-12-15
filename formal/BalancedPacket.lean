import BlockDivisors

/-! A finite target for Lemma 5.1 and the small-divisor estimate.
The target is a definition, not claimed as a theorem here. -/
namespace Egyptian.BalancedPacket
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
set_option maxHeartbeats 1600000

def selected (f : Nat → Nat → Nat → Bool) (a D : Nat) :=
  (dvs (a*a*D+1)).filter (f a D)

def narrow (w : Nat) (l : List Nat) : Prop :=
  ∀ d ∈ l, ∀ e ∈ l, d ≤ 2^w * e

def mass (f : Nat → Nat → Nat → Bool) (i j : Nat) :=
  Intervals.S (fun a => Intervals.S (fun D =>
    (selected f a D).length) (2^j) (2^j)) (2^i) (2^i)

def Target : Prop :=
  ∀ C₀ : Nat, 0 < C₀ → ∃ C N : Nat, ∀ n i j w : Nat,
    N ≤ n → i+j ≤ C₀*n → n ≤ min i j * n.log2^11 → 16*w^2 ≤ n →
    ∀ f : Nat → Nat → Nat → Bool,
    (∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j →
      narrow w (selected f a D)) →
    (mass f i j)^1000 ≤ C * (2^i * 2^j)^1000 * n^999

variable {x y l T k Q : Nat}

theorem selected_iff {a D d : Nat} {f : Nat → Nat → Nat → Bool} :
    d ∈ selected f a D ↔ d ∣ a*a*D+1 ∧ f a D d = true := by
  simp only [selected,List.mem_filter,dv (Nat.succ_pos _)]

theorem selected_nd (f : Nat → Nat → Nat → Bool) (a D : Nat) :
    (selected f a D).Nodup := (dnd _).filter _

theorem positive (h : 0 < x) : 1 ≤ tau x := by
  have a := (dv (x:=1) h).mpr (Nat.one_dvd x)
  exact List.length_pos_of_mem a

theorem prime_bound (p : prime x = true) : tau x ≤ 2 := by
  have u := (prime_spec x).mp p
  have h : dvs x ⊆ [1,x] := by
    intro d hd
    simpa using u.2 d ((dv (by omega : 0 < x)).mp hd)
  exact (dnd x).length_le_of_subset h

theorem submul (px : 0 < x) (py : 0 < y) : tau (x*y) ≤ tau x * tau y := by
  let f (d : Nat) := (Nat.gcd d x,d/Nat.gcd d x)
  have back (d : Nat) : (f d).1 * (f d).2 = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have nd : ((dvs (x*y)).map f).Nodup := by
    apply ndmap (dnd _)
    intro a _ b _ h
    exact (back a).symm.trans (by rw [h,back])
  have sub : (dvs (x*y)).map f ⊆ cross (dvs x) (fun _ => dvs y) := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    have gg : 0 < Nat.gcd d x := Nat.gcd_pos_of_pos_right _ px
    have e := (dv (Nat.mul_pos px py)).mp hd
    apply mem_cross.mpr
    refine ⟨(dv px).mpr (Nat.gcd_dvd_right _ _),(dv py).mpr ?_⟩
    apply (Nat.coprime_div_gcd_div_gcd gg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gg
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact e
  have e := nd.length_le_of_subset sub
  simpa only [List.length_map,cross_sum,List.map_const',List.sum_replicate_nat,tau] using e

/-- Peel a factor whose square exceeds the threshold, or a large prime. -/
theorem peel (p : 0 < T) (h : T < l) :
    ∃ d, d ∣ l ∧ T < d^2 ∧ (d ≤ T ∨ prime d = true) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    obtain ⟨a,pa,da⟩ := Selberg.factor_prime l (by omega)
    by_cases u : T < a^2
    · exact ⟨a,da,u,Or.inr pa⟩
    have hp := ((prime_spec a).mp pa).1
    let b := l/a
    have eq : a*b = l := Nat.mul_div_cancel' da
    have ab : a < b := Nat.lt_of_mul_lt_mul_left (by rw [eq];rw [Nat.pow_two] at u;omega)
    have db : b ∣ l := ⟨a,by rw [Nat.mul_comm];exact eq.symm⟩
    by_cases v : b ≤ T
    · have big := Nat.mul_le_mul_right b (Nat.le_of_lt ab)
      rw [eq] at big
      exact ⟨b,db,by rw [Nat.pow_two];omega,Or.inl v⟩
    obtain ⟨d,dv',v',w⟩ := ih b (Nat.div_lt_self (by omega) hp) (by omega)
    exact ⟨d,Nat.dvd_trans dv' db,v',w⟩

/-- Charge all factors to one small divisor, with the number of steps
controlled solely by l^2 ≤ T^k. -/
theorem charge (p : 0 < T) (a : 0 < l) (h : l^2 ≤ T^k) :
    ∃ r, r ∣ l ∧ r ≤ T ∧ tau l ≤ 2^k * tau r^(k+1) := by
  induction k generalizing l with
  | zero =>
    have b : l ≤ l*l := Nat.le_mul_of_pos_right _ a
    rw [Nat.pow_two,Nat.pow_zero] at h
    exact ⟨l,Nat.dvd_refl l,by omega,by simp⟩
  | succ k ih =>
    by_cases v : l ≤ T
    · refine ⟨l,Nat.dvd_refl _,v,?_⟩
      have b : tau l ^ 1 ≤ tau l ^ (k+1+1) :=
        Nat.pow_le_pow_right (positive a) (by omega)
      rw [Nat.pow_one] at b
      exact Nat.le_trans b (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    obtain ⟨d,div,large,kind⟩ := peel p (Nat.lt_of_not_ge v)
    obtain ⟨b,eq⟩ := div
    subst l
    have pd : 0 < d := Nat.pos_of_mul_pos_right a
    have pb : 0 < b := Nat.pos_of_mul_pos_left a
    have low : b^2 ≤ T^k := by
      rw [Nat.mul_pow,Nat.pow_succ T k,Nat.mul_comm (T^k)] at h
      exact Nat.le_of_mul_le_mul_left
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt large)) h) p
    obtain ⟨r,dr,rt,est⟩ := ih pb low
    have pr := positive (Nat.pos_of_dvd_of_pos dr pb)
    have choose : ∃ s, s ∣ d*b ∧ s ≤ T ∧ tau r ≤ tau s ∧ tau d ≤ 2*tau s := by
      have dv' := Nat.dvd_trans dr (Nat.dvd_mul_left b d)
      by_cases f : tau d ≤ 2*tau r
      · exact ⟨r,dv',rt,Nat.le_refl _,f⟩
      have dt : d ≤ T := kind.resolve_right fun g => by have := prime_bound g;omega
      exact ⟨d,Nat.dvd_mul_right d b,dt,by omega,by omega⟩
    obtain ⟨s,ds,st,rs,bd⟩ := choose
    refine ⟨s,ds,st,?_⟩
    have y := Nat.le_trans est (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left rs (k+1)))
    apply Nat.le_trans (submul pd pb)
    apply Nat.le_trans (Nat.mul_le_mul bd y)
    rw [Nat.pow_succ 2 k,Nat.pow_succ (tau s) (k+1)]
    exact Nat.le_of_eq (by ac_rfl)

def packets (l T : Nat) := (dvs l).filter fun r => decide (r ≤ T)

theorem square_packet (p : 0 < T) (a : 0 < l) (h : l^2 ≤ T^k) :
    tau l ^ 2 ≤ 2^(2*k) * ((packets l T).map fun r => tau r ^ (2*(k+1))).sum := by
  obtain ⟨r,dr,rt,est⟩ := charge p a h
  have mem : r ∈ packets l T := List.mem_filter.mpr ⟨(dv a).mpr dr,decide_eq_true rt⟩
  have single (xs : List Nat) (y : Nat) (e : y ∈ xs) : y ≤ xs.sum := by
    induction xs with
    | nil => simp at e
    | cons z zs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp e with f | f
      · omega
      · have := ih f;omega
  have ub := Nat.pow_le_pow_left est 2
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k 2,Nat.mul_comm (k+1) 2] at ub
  exact Nat.le_trans ub (Nat.mul_le_mul_left _ (single _ _ (List.mem_map.mpr ⟨r,mem,rfl⟩)))

theorem box_packet (p : 0 < T) (a : 0 < l) (h : l ≤ Q^3) (b : Q ≤ T^5) :
    tau l ^ 2 ≤ 2^60 * ((packets l T).map fun r => tau r ^ 62).sum := by
  have le := Nat.pow_le_pow_left (Nat.le_trans h (Nat.pow_le_pow_left b 3)) 2
  rw [← Nat.pow_mul,← Nat.pow_mul] at le
  exact square_packet (k:=30) p a le

#print axioms selected_iff
#print axioms selected_nd
#print axioms submul
#print axioms peel
#print axioms charge
#print axioms square_packet
#print axioms box_packet

section Moments
open Egyptian.Selberg
variable {xs : List Nat}

def weight (j r : Nat) : Rat := ↑(tau r ^ j) * (↑r : Rat)⁻¹

theorem weight_nn (j : Nat) (h : 0 < x) : 0 ≤ weight j x :=
  Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr h)))

theorem weight_mul (j : Nat) (px : 0 < x) (py : 0 < y) :
    weight j (x*y) ≤ weight j x * weight j y := by
  have e := Nat.pow_le_pow_left (submul px py) j
  rw [Nat.mul_pow] at e
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr e)
    (Rat.le_of_lt (Rat.inv_pos.mpr (show (0:Rat) < ↑(x*y) from
      Rat.natCast_lt_natCast.mpr (Nat.mul_pos px py))))
  unfold weight
  apply Rat.le_trans h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.inv_mul_rev]
  grind

private theorem const_sum (l : List Nat) (a : Rat) :
    S l (fun _ => a) = ↑l.length * a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [cons,ih,List.length_cons,Rat.natCast_add]
    change a + ↑l.length * a = (↑l.length + (1:Rat))*a
    rw [Rat.add_mul,Rat.one_mul,Rat.add_comm]

def part (j n a b : Nat) : Rat := if n=a*b then weight j a * weight j b else 0

theorem row (nd : xs.Nodup) (cl : Closed xs) (pos : ∀ n ∈ xs, 0 < n)
    (j : Nat) (hn : x ∈ xs) :
    weight (j+1) x ≤ S xs (fun a => S xs (part j x a)) := by
  have px := pos x hn
  have eq : weight (j+1) x = S (dvs x) (fun _ => weight j x) := by
    rw [const_sum,weight,weight,Nat.pow_succ,Rat.natCast_mul]
    change ↑(tau x^j)*(↑(tau x):Rat)*(↑x:Rat)⁻¹ =
      ↑(tau x)*(↑(tau x^j)*(↑x:Rat)⁻¹)
    rw [Rat.mul_comm ↑(tau x^j),Rat.mul_assoc]
  have sub : dvs x ⊆ xs := fun d hd => cl x hn d ((dv px).mp hd)
  rw [eq,subset_sum nd (dnd x) sub]
  apply mono
  intro a ha
  by_cases m : a ∈ dvs x
  · rw [ite_eq_left m]
    have d := (dv px).mp m
    have b := cl x hn _ (Nat.div_dvd_of_dvd d)
    have ok : S xs (part j x a) = weight j a * weight j (x/a) := by
      have e := diagonal nd (x/a) b (weight j a * weight j (x/a))
      apply Eq.trans _ e
      apply Selberg.congr
      intro y _
      unfold part
      by_cases g : x = a*y
      · have t : x/a = y := by rw [g,Nat.mul_div_cancel_left _ (pos a ha)]
        rw [ite_eq_left g,ite_eq_left t,t]
      · have t : x/a ≠ y := fun u => g (u ▸ (Nat.mul_div_cancel' d).symm)
        rw [ite_eq_right g,ite_eq_right t]
    rw [ok]
    have e := weight_mul j (pos a ha) (pos _ b)
    rwa [Nat.mul_div_cancel' d] at e
  · rw [ite_eq_right m,← Selberg.zero xs]
    apply mono
    intro y hy
    unfold part
    split
    · exact Rat.mul_nonneg (weight_nn j (pos a ha)) (weight_nn j (pos y hy))
    · exact Rat.le_refl

theorem moment_step (nd : xs.Nodup) (cl : Closed xs) (pos : ∀ n ∈ xs, 0 < n)
    (j : Nat) :
    S xs (weight (j+1)) ≤ S xs (weight j) * S xs (weight j) := by
  apply Rat.le_trans (mono fun _ hx => row nd cl pos j hx)
  rw [commute xs xs (fun n a => S xs (part j n a))]
  have eq : S xs (fun a => S xs (fun b => weight j a * weight j b)) =
      S xs (weight j) * S xs (weight j) := by
    simp only [smul]
    rw [← smul]
    exact Selberg.congr fun _ _ => Rat.mul_comm _ _
  rw [← eq]
  apply mono
  intro a ha
  rw [commute]
  apply mono
  intro b hb
  by_cases v : a*b ∈ xs
  · have e := diagonal nd (a*b) v (weight j a*weight j b)
    unfold part
    simp only [Eq.comm (a := a*b)] at e
    rw [e]
    exact Rat.le_refl
  · have z : S xs (fun n => part j n a b) = 0 := by
      rw [← Selberg.zero xs]
      apply Selberg.congr
      intro n hn
      have ne : n ≠ a*b := fun u => v (u ▸ hn)
      exact ite_eq_right ne
    rw [z]
    exact Rat.mul_nonneg (weight_nn j (pos _ ha)) (weight_nn j (pos _ hb))

private theorem plus (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc,Rat.pow_succ,ih,Rat.pow_succ x b,Rat.mul_assoc]

theorem moment (nd : xs.Nodup) (cl : Closed xs) (pos : ∀ n ∈ xs, 0 < n)
    (j : Nat) :
    S xs (weight j) ≤ (S xs fun n => (↑n:Rat)⁻¹)^(2^j) := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero]
    change S xs (fun n => (1:Rat)*(↑n:Rat)⁻¹) ≤ (S xs fun n => (↑n:Rat)⁻¹)^1
    simp only [Rat.one_mul,Rat.pow_succ,Rat.pow_zero]
    exact Rat.le_refl
  | succ j ih =>
    have u : 0 ≤ S xs (weight j) := by
      rw [← Selberg.zero xs]
      exact mono fun i hi => weight_nn j (pos i hi)
    rw [Nat.pow_succ,Nat.mul_two,plus]
    apply Rat.le_trans (moment_step nd cl pos j)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih u)
      (Rat.mul_le_mul_of_nonneg_left ih (Rat.le_trans u ih))

#print axioms moment_step
#print axioms moment

/-- Every prime divisor exceeds z.  This permits r = 1. -/
def rough (T z : Nat) :=
  (pos T).filter fun r => (dvs r).all fun p => !(prime p) || decide (z < p)

theorem rough_spec {r z : Nat} :
    r ∈ rough T z ↔ 0 < r ∧ r ≤ T ∧ ∀ p, p ∣ r → prime p = true → z < p := by
  simp only [rough,List.mem_filter,mem_pos,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨a,b,fun p d pr => ?_⟩
    have e := h p ((dv a).mpr d)
    simp [pr] at e
    exact e
  · rintro ⟨a,b,h⟩
    refine ⟨⟨a,b⟩,fun p m => ?_⟩
    cases e : prime p with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h p ((dv a).mp m) e)

theorem rough_moment (T z j : Nat) :
    S (rough T z) (weight j) ≤ (S (rough T z) fun r => (↑r:Rat)⁻¹)^(2^j) := by
  apply moment ((ndpos T).filter _)
  · intro x h d dv'
    obtain ⟨a,b,c⟩ := rough_spec.mp h
    exact rough_spec.mpr ⟨Nat.pos_of_dvd_of_pos dv' a,
      Nat.le_trans (Nat.le_of_dvd a dv') b,fun p v => c p (Nat.dvd_trans v dv')⟩
  · exact fun _ h => (rough_spec.mp h).1

theorem rough_packets {z : Nat} (pl : 0 < l)
    (h : ∀ p, p ∣ l → prime p = true → z < p) :
    packets l T ⊆ rough T z := by
  intro r hr
  obtain ⟨d,b⟩ := List.mem_filter.mp hr
  have div := (dv pl).mp d
  exact rough_spec.mpr ⟨Nat.pos_of_dvd_of_pos div pl,of_decide_eq_true b,
    fun p v => h p (Nat.dvd_trans v div)⟩

#print axioms rough_moment
#print axioms rough_packets
end Moments

/-- The square packet estimate for each divisor of an actual box sample.
It applies both to N and to its rough part. -/
theorem actual {a D i j : Nat} (pa : a < 2*2^i) (pd : D < 2*2^j)
    (large : 20 ≤ i+j) (dl : l ∣ a*a*D+1) :
    tau l ^ 2 ≤ 2^60 *
      ((packets l (2^((i+j)/4))).map fun r => tau r ^ 62).sum := by
  have u : 0 < a*a*D+1 := Nat.succ_pos _
  refine box_packet (Q:=2^(i+j)) (Nat.pow_pos (by decide))
    (Nat.pos_of_dvd_of_pos dl u) (Nat.le_trans (Nat.le_of_dvd u dl) ?_) ?_
  · have pa' : a < 2^(1+i) := by simpa [Nat.pow_add] using pa
    have pd' : D < 2^(1+j) := by simpa [Nat.pow_add] using pd
    have x : a*a*D < 2^(1+i)*2^(1+i)*2^(1+j) := by
      exact Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.le_of_lt pa') (Nat.le_of_lt pa')))
        (Nat.mul_lt_mul_of_pos_left pd' (Nat.mul_pos (by omega) (by omega)))
    rw [← Nat.pow_add,← Nat.pow_add] at x
    rw [← Nat.pow_mul]
    exact Nat.le_trans x (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms actual

/-! Small data check of the actual selector.  All four N are positive.
The first and last rows use different windows, including a ratio of four
in the last row.  The large-scale theorem is not invoked. -/
private def trial (_a D d : Nat) := if D = 2 then decide (d ≤ 4) else decide (7 ≤ d)

theorem trial_data :
    selected trial 2 2 = [1,3] ∧ selected trial 2 3 = [13] ∧
    selected trial 3 2 = [1] ∧ selected trial 3 3 = [7,14,28] ∧
    mass trial 1 1 = 7 ∧ rough 25 3 = [1,5,7,11,13,17,19,23,25] := by
  decide +kernel

theorem width_test :
    narrow 2 (selected trial 3 3) ∧ ¬ narrow 1 (selected trial 3 3) := by
  rw [trial_data.2.2.2.1]
  constructor
  · intro d hd e he
    simp at hd he
    rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;> decide
  · intro h
    have := h 28 (by simp) 7 (by simp)
    omega

/-- On the longer quadratic side, even one prescribed class modulo b
can lift to several classes modulo b*r. Here A=32, D₀=16, D=23, b=3, r=8. -/
theorem not_one_class :
    (List.range' 32 32).filter (fun a =>
      decide (a%3 = 1 ∧ 24 ∣ a*a*23+1)) = [37,43,49,55,61] ∧
    2*32 < 24*5 := by
  decide +kernel

#print axioms trial_data
#print axioms width_test
#print axioms not_one_class
end Egyptian.BalancedPacket
