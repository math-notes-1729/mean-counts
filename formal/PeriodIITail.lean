import PeriodII
import Ratios
import SieveTail

/-!
Pointwise comparison with the genuine Type II positive integer labels.
PeriodII.period uses a modular polynomial, so it has no truncation error
at residue representatives. The true natural subtraction is used only
under the positive-output guard.
-/
namespace Egyptian.PeriodII
open Egyptian.Finite Egyptian.Density
open MeanDensity MeanDensity.Composite

set_option maxHeartbeats 1400000

variable {N m q r Y a c d e n : Nat}

theorem fmul [NeZero N] (x y : Nat) :
    Fin.ofNat N (x*y) = Fin.ofNat N x * Fin.ofNat N y := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, ← Nat.mul_mod]

theorem fadd [NeZero N] (x y : Nat) :
    Fin.ofNat N (x+y) = Fin.ofNat N x + Fin.ofNat N y := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod]

theorem apart_nat [NeZero N] (x y : Nat) :
    Apart (Fin.ofNat N x) (Fin.ofNat N y) ↔ Nat.Coprime N (Nat.gcd x y) := by
  unfold Apart Nat.Coprime
  rw [Fin.val_ofNat,Fin.val_ofNat,modGcd]

theorem apart_m [NeZero N] (hm : m ∣ N) (n : Nat) :
    Apart (Fin.ofNat N m) (Fin.ofNat N n) ↔ Nat.Coprime m n := by
  rw [apart_nat,Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_eq_right (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hm)]

/-- Equality with the signed polynomial without introducing a truncated difference. -/
def balance (m n a c d e : Nat) : Prop :=
  n + m*a*a*d + e = m*a*c*d*e

theorem num_balance (h : 0 < Second.num m ⟨a,c,d,e⟩) :
    balance m (Second.num m ⟨a,c,d,e⟩) a c d e := by
  change 0 < (m*a*c*d-1)*e - m*a*a*d at h
  unfold balance
  change (m*a*c*d-1)*e - m*a*a*d + m*a*a*d + e = m*a*c*d*e
  rw [Nat.sub_mul,Nat.one_mul] at h ⊢
  omega

theorem eval_balance [NeZero N] (h : balance m n a c d e) :
    value m (point N a c d e) = Fin.ofNat N n := by
  have eq := congrArg (Fin.ofNat N) (show n+m*a*a*d+e=m*a*c*d*e from h)
  simp only [fmul,fadd] at eq
  simp only [value,point]
  grind

def Clean (N a c d e : Nat) : Prop :=
  Nat.Coprime N (Nat.gcd a c) ∧ Nat.Coprime N (Nat.gcd e (a*d))

def Exact (a c d e : Nat) : Prop := Nat.Coprime a c ∧ Nat.Coprime e (a*d)

theorem balance_test [NeZero N] (hm : m ∣ N) (hq : q ∣ N)
    (h : balance m n a c d e) (r : Nat) :
    period N m q r a c d e = 1 ↔
    Clean N a c d e ∧ n % q = r % q ∧ Nat.Coprime m n := by
  rw [pass_iff,pass,eval_balance h]
  simp only [point,← fmul,apart_m hm,apart_nat,Fin.val_ofNat,
    Nat.mod_mod_of_dvd n hq,Clean]
  grind only

theorem sieve_test (hm : m ∣ modulus Y) (hq : q ∣ modulus Y)
    (h : 0 < Second.num m ⟨a,c,d,e⟩) (r : Nat) :
    sieve m q r Y a c d e = 1 ↔ Clean (modulus Y) a c d e ∧
      Band.reduced m q r (Second.num m ⟨a,c,d,e⟩) = true := by
  rw [sieve,balance_test hm hq (num_balance h),Band.reduced,decide_eq_true_eq]

theorem raw_test (Y a c d e : Nat) :
    unrestricted Y a c d e = 1 ↔ Clean (modulus Y) a c d e := by
  rw [unrestricted,sieve,pass_iff,pass]
  have u (v : Fin (modulus Y)) : Apart (Fin.ofNat (modulus Y) 1) v := by
    have h := (apart_m (N := modulus Y) (Nat.one_dvd _) v.val).mpr
      (Nat.coprime_one_left v.val)
    rw [show Fin.ofNat (modulus Y) v.val = v from Fin.ext (Nat.mod_eq_of_lt v.isLt)] at h
    exact h
  simp only [u,Nat.mod_one,and_true,point,← fmul,apart_nat,Clean]

#print axioms num_balance
#print axioms eval_balance
#print axioms balance_test
#print axioms sieve_test
#print axioms raw_test

/-- The only omitted prime obstructions are these two common-divisor tests. -/
def hit (p a c d e : Nat) :=
  (p ∣ a ∧ p ∣ c) ∨ (p ∣ e ∧ p ∣ a*d)

def Tail (Y a c d e : Nat) :=
  ∃ p, prime p = true ∧ Y < p ∧ hit p a c d e

theorem cop_tests {x y : Nat} (hx : 0 < x) :
    Nat.Coprime x y ↔ ∀ p, prime p = true → ¬ (p ∣ x ∧ p ∣ y) := by
  constructor
  · intro h p hp t
    have e := Nat.dvd_gcd t.1 t.2
    rw [h.gcd_eq_one] at e
    exact Nat.ne_of_gt ((prime_spec _).mp hp).1 (Nat.eq_one_of_dvd_one e)
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg := Nat.gcd_pos_of_pos_left y hx
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,d⟩ := primeFactor (Nat.gcd x y) (by omega)
    exact h p ((prime_spec _).mpr hp)
      ⟨Nat.dvd_trans d (Nat.gcd_dvd_left _ _),Nat.dvd_trans d (Nat.gcd_dvd_right _ _)⟩

theorem small_tests (Y x y : Nat) :
    Nat.Coprime (modulus Y) (Nat.gcd x y) ↔
      ∀ p, prime p = true → p ≤ Y → ¬ (p ∣ x ∧ p ∣ y) := by
  rw [cop_tests (modulus_pos Y)]
  constructor
  · intro h p hp sm bad
    have hpos := Nat.lt_trans (by decide : 0 < 1) ((prime_spec p).mp hp).1
    exact h p hp ⟨divides_factorial hpos sm,Nat.dvd_gcd bad.1 bad.2⟩
  · intro h p hp bad
    exact h p hp (factorial_smooth Y p hp bad.1)
      ⟨Nat.dvd_trans bad.2 (Nat.gcd_dvd_left _ _),
       Nat.dvd_trans bad.2 (Nat.gcd_dvd_right _ _)⟩

theorem clean_iff (Y a c d e : Nat) :
    Clean (modulus Y) a c d e ↔
      ∀ p, prime p = true → p ≤ Y → ¬ hit p a c d e := by
  rw [Clean,small_tests,small_tests]
  constructor
  · rintro ⟨h,g⟩ p hp sm t
    exact t.elim (h p hp sm) (g p hp sm)
  · intro h
    exact ⟨fun p hp sm bad => h p hp sm (.inl bad),
           fun p hp sm bad => h p hp sm (.inr bad)⟩

theorem exact_iff (ha : 0 < a) (he : 0 < e) (Y c d : Nat) :
    Exact a c d e ↔ Clean (modulus Y) a c d e ∧ ¬ Tail Y a c d e := by
  rw [Exact,cop_tests ha,cop_tests he,clean_iff]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun p hp _ bad => bad.elim (h p hp) (g p hp),
      fun ⟨p,hp,_,bad⟩ => bad.elim (h p hp) (g p hp)⟩
  · rintro ⟨small,big⟩
    have avoid (p : Nat) (hp : prime p = true) : ¬ hit p a c d e := by
      by_cases t : p ≤ Y
      · exact small p hp t
      · exact fun bad => big ⟨p,hp,by omega,bad⟩
    exact ⟨fun p hp bad => avoid p hp (.inl bad),fun p hp bad => avoid p hp (.inr bad)⟩

theorem loss_iff (ha : 0 < a) (he : 0 < e)
    (h : Clean (modulus Y) a c d e) :
    ¬ Exact a c d e ↔ Tail Y a c d e := by
  rw [exact_iff ha he Y]
  exact ⟨fun f => Classical.byContradiction (fun t => f ⟨h,t⟩),fun t s => s.2 t⟩

/-- Pointwise formula for the reduced numerator, in the actual natural
    variables, valid for any divisors m,q of the cutoff modulus. -/
theorem reduced_exact (hm : m ∣ modulus Y) (hq : q ∣ modulus Y)
    (h : 0 < Second.num m ⟨a,c,d,e⟩) (ha : 0 < a) (he : 0 < e) (r : Nat) :
    (Exact a c d e ∧ Band.reduced m q r (Second.num m ⟨a,c,d,e⟩) = true) ↔
    sieve m q r Y a c d e = 1 ∧ ¬ Tail Y a c d e := by
  rw [exact_iff ha he Y,sieve_test hm hq h]
  grind only

theorem raw_exact (ha : 0 < a) (he : 0 < e) (Y c d : Nat) :
    Exact a c d e ↔ unrestricted Y a c d e = 1 ∧ ¬ Tail Y a c d e := by
  rw [raw_test,exact_iff ha he Y]

#print axioms clean_iff
#print axioms exact_iff
#print axioms loss_iff
#print axioms reduced_exact
#print axioms raw_exact

/-- The real geometric restrictions on the integer half-interval.
    There is no congruence or gcd test hidden in this predicate. -/
def window (m X : Nat) (k : Key) :=
  let t := Second.coord k
  0 < m ∧ 0 < t.a ∧ 0 < t.c ∧ 0 < t.d ∧ 0 < t.e ∧
  2*t.a ≤ t.c*t.e ∧ X/2 < Second.num m t ∧ Second.num m t ≤ X

instance winDec (m X : Nat) (k : Key) : Decidable (window m X k) := by
  unfold window
  dsimp only
  infer_instance

def goodKey (k : Key) := Exact k.1 k.2.1 k.2.2.1 k.2.2.2
def beyond (Y : Nat) (k : Key) := Tail Y k.1 k.2.1 k.2.2.1 k.2.2.2

def selected (m X : Nat) (w : W) (k : Key) :=
  decide (window m X k ∧ onKey w k = 1)

def Matches (m X Y : Nat) (accept : Nat → Bool) (w : W) :=
  ∀ k : Key, k ∈ Second.keys m X (Band.hi accept X) ↔
    selected m X w k = true ∧ ¬ beyond Y k

theorem mem_half (m X : Nat) (P : Nat → Bool) (k : Key) :
    k ∈ Second.keys m X (Band.hi P X) ↔
      window m X k ∧ goodKey k ∧ P (Second.num m (Second.coord k)) = true := by
  rw [Second.mem_keys]
  simp only [IsCoordII,Band.hi,Bool.and_eq_true,
    window,Second.coord,goodKey,Exact]
  unfold Second.num
  grind only

theorem matches_reduced (hm : m ∣ modulus Y) (hq : q ∣ modulus Y) (r X : Nat) :
    Matches m X Y (Band.reduced m q r) (sieve m q r Y) := by
  rintro ⟨a,c,d,e⟩
  rw [mem_half,selected,decide_eq_true_eq]
  by_cases h : window m X (a,c,d,e)
  · have ⟨_,ha,_,_,he,_,hl,_⟩ := h
    have pos : 0 < Second.num m ⟨a,c,d,e⟩ := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
    have u := reduced_exact hm hq pos ha he r
    simp only [h,true_and,goodKey,Second.coord,onKey,beyond]
    exact u
  · simp only [h,false_and]

theorem matches_raw (m X Y : Nat) :
    Matches m X Y (fun _ => true) (unrestricted Y) := by
  rintro ⟨a,c,d,e⟩
  rw [mem_half,selected,decide_eq_true_eq]
  by_cases h : window m X (a,c,d,e)
  · have ⟨_,ha,_,_,he,_,_,_⟩ := h
    simp only [h,true_and,and_true,goodKey,onKey,beyond]
    exact raw_exact ha he Y c d
  · simp only [h,false_and]

/-- A missing genuine key after the finite test has an actual large prime
    divisor. This also proves the reverse implication. -/
theorem false_positive {m X Y : Nat} {P : Nat → Bool} {w : W}
    (h : Matches m X Y P w) (k : Key) (kept : selected m X w k = true) :
    k ∉ Second.keys m X (Band.hi P X) ↔ beyond Y k := by
  rw [h]
  exact ⟨fun bad => Classical.byContradiction (fun t => bad ⟨kept,t⟩),fun t s => s.2 t⟩

#print axioms matches_reduced
#print axioms matches_raw
#print axioms false_positive

/-- Crude product envelope for ALL finite-sieve candidates. The proof of
    all_edgesII on exact rows cannot be used to discard non-coprime rows. -/
theorem broad_size {m X a c d e : Nat} (h : window m X (a,c,d,e)) :
    m*a*c*d*e ≤ 10*X := by
  change 0 < m ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    2*a ≤ c*e ∧ X/2 < Second.num m ⟨a,c,d,e⟩ ∧ Second.num m ⟨a,c,d,e⟩ ≤ X at h
  obtain ⟨hm,ha,hc,hd,he,cut,lo,hi⟩ := h
  have hn : 0 < Second.num m ⟨a,c,d,e⟩ := Nat.lt_of_le_of_lt (Nat.zero_le _) lo
  have bal := num_balance hn
  unfold balance at bal
  by_cases small : m*a*c*d ≤ 2
  · have ba : a ≤ 2 := calc
      a ≤ m*a := Nat.le_mul_of_pos_left _ hm
      _ ≤ m*a*c := Nat.le_mul_of_pos_right _ hc
      _ ≤ m*a*c*d := Nat.le_mul_of_pos_right _ hd
      _ ≤ 2 := small
    have b : m*a*a*d ≤ 4 := calc
      _ ≤ m*a*a*d*c := Nat.le_mul_of_pos_right _ hc
      _ = m*a*c*d*a := by ac_rfl
      _ ≤ 2*2 := Nat.mul_le_mul small ba
    have lower : 2 ≤ m*a*c*d := by
      apply Classical.byContradiction
      intro h
      have t := Nat.mul_le_mul_right e (show m*a*c*d ≤ 1 by omega)
      omega
    have t := Nat.mul_le_mul_right e lower
    omega
  · have t := Nat.mul_le_mul_right e (show 3 ≤ m*a*c*d by omega)
    have u : 2*(m*a*a*d) ≤ m*a*c*d*e := calc
      _ = (m*a*d)*(2*a) := by ac_rfl
      _ ≤ (m*a*d)*(c*e) := Nat.mul_le_mul_left _ cut
      _ = _ := by ac_rfl
    omega

def Inside (A C D : Nat) (k : Key) : Prop :=
  A ≤ k.1 ∧ k.1 < A+A ∧ C ≤ k.2.1 ∧ k.2.1 < C+C ∧
  D ≤ k.2.2.1 ∧ k.2.2.1 < D+D

def actual (m X : Nat) (P : Nat → Bool) (k : Key) :=
  decide (k ∈ Second.keys m X (Band.hi P X))

def excess (m X : Nat) (P : Nat → Bool) (w : W) (xs : List Key) :=
  (xs.filter (selected m X w)).filter fun k => !(actual m X P k)

variable {X A C D : Nat} {P : Nat → Bool} {w : W}

theorem overcount_bad (h : Matches m X Y P w)
    {k : Key} (i : Inside A C D k) (s : selected m X w k = true)
    (f : (!actual m X P k) = true) :
    SieveTail.bad (2*A) (2*C) (2*D) (10*X/(m*A*C*D)) Y k := by
  obtain ⟨a,c,d,e⟩ := k
  have b := (false_positive h _ s).mp (by simpa [actual] using f)
  have win := (of_decide_eq_true s).1
  have size := broad_size win
  change A ≤ a ∧ a < A+A ∧ C ≤ c ∧ c < C+C ∧ D ≤ d ∧ d < D+D at i
  obtain ⟨la,ua,lc,uc,ld,ud⟩ := i
  obtain ⟨hm,ha,hc,hd,he,_⟩ := win
  have g : 0 < m*A*C*D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm (by omega)) (by omega)) (by omega)
  refine ⟨ha,by omega,hc,by omega,hd,by omega,he,(Nat.le_div_iff_mul_le g).mpr ?_,b⟩
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ la) lc) ld)) size

/-- No assumption on e lengths or on the position of the half-interval.
    The bound applies after arbitrary further cuts of the three dyadic ranges. -/
theorem dyadic_loss (h : Matches m X Y P w) {xs : List Key} (nd : xs.Nodup)
    (inside : ∀ k ∈ xs, Inside A C D k) :
    m * (Y * (excess m X P w xs).length) ≤ 240*X := by
  have b := SieveTail.typeII (2*A) (2*C) (2*D) (10*X/(m*A*C*D)) Y
    (excess m X P w xs) ((nd.filter _).filter _) (by
      intro k hk
      obtain ⟨v,f⟩ := List.mem_filter.mp hk
      obtain ⟨mem,s⟩ := List.mem_filter.mp v
      exact overcount_bad h (inside _ mem) s f)
  apply Nat.le_trans (Nat.mul_le_mul_left m b)
  have t := Nat.mul_le_mul_left 24 (Nat.mul_div_le (10*X) (m*A*C*D))
  grind

#print axioms broad_size
#print axioms overcount_bad
#print axioms dyadic_loss

open Egyptian.Intervals

/-- Exact positive e window, independent of congruence and coprimality. -/
def windowE (m X a c d : Nat) :=
  (pos (10*X)).filter (fun e => decide (window m X (a,c,d,e)))

theorem mem_windowE {m X a c d e : Nat} :
    e ∈ windowE m X a c d ↔ window m X (a,c,d,e) := by
  rw [windowE,List.mem_filter,decide_eq_true_eq,mem_pos]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have b := broad_size h
  have ⟨hm,ha,hc,hd,he,_⟩ := h
  have t : 0 < m*a*c*d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm ha) hc) hd
  exact ⟨he,Nat.le_trans (Nat.le_mul_of_pos_left _ t) b⟩

def fibre (m X : Nat) (w : W) (a c d : Nat) : Nat :=
  ((windowE m X a c d).map (w a c d)).sum

def block (A C D : Nat) (v : Nat → Nat → Nat → Nat) :=
  S (fun a => S (fun c => S (v a c) D D) C C) A A

def lattice (m X A C D : Nat) : List Key :=
  cross (List.range' A A) fun a =>
    cross (List.range' C C) fun c =>
      cross (List.range' D D) fun d => windowE m X a c d

instance insideDec (A C D : Nat) (k : Key) : Decidable (Inside A C D k) := by
  unfold Inside
  infer_instance

/-- Literal restriction of the exact Type II labels to this block. -/
def genuine (m X : Nat) (P : Nat → Bool) (A C D : Nat) : List Key :=
  (Second.keys m X (Band.hi P X)).filter (fun k => decide (Inside A C D k))

theorem lattice_nd (m X A C D : Nat) : (lattice m X A C D).Nodup :=
  ndcross List.nodup_range' fun _ => ndcross List.nodup_range' fun _ =>
    ndcross List.nodup_range' fun _ => (ndpos _).filter _

theorem mem_lattice {k : Key} :
    k ∈ lattice m X A C D ↔ Inside A C D k ∧ window m X k := by
  obtain ⟨a,c,d,e⟩ := k
  have spec (l x : Nat) : x ∈ List.range' l l ↔ l ≤ x ∧ x < l+l := by
    rw [List.mem_range']
    constructor
    · rintro ⟨q,t,rfl⟩
      rw [Nat.one_mul]
      omega
    · rintro ⟨hl,hh⟩
      exact ⟨x-l,by omega,by rw [Nat.one_mul];omega⟩
  simp only [lattice,mem_cross,spec,mem_windowE,Inside,and_assoc]

theorem perm_genuine (m X : Nat) (P : Nat → Bool) (A C D : Nat) :
    ((lattice m X A C D).filter (actual m X P)).Perm (genuine m X P A C D) := by
  have nd : (genuine m X P A C D).Nodup := ((Second.grid_nd X).filter _).filter _
  apply (List.perm_ext_iff_of_nodup ((lattice_nd _ _ _ _ _).filter _) nd).mpr
  intro k
  simp only [List.mem_filter,mem_lattice,actual,decide_eq_true_eq,genuine]
  exact ⟨fun ⟨⟨i,_⟩,v⟩ => ⟨v,i⟩,fun ⟨v,i⟩ => ⟨⟨i,((mem_half _ _ _ _).mp v).1⟩,v⟩⟩

theorem total_fibre (m X A C D : Nat) (w : W) :
    block A C D (fibre m X w) = ((lattice m X A C D).map (onKey w)).sum := by
  simp only [lattice,sumCross,block,S,onKey]
  rfl

def Binary (w : W) := ∀ a c d e, w a c d e = 0 ∨ w a c d e = 1

theorem trial_size (bin : Binary w) (m X A C D : Nat) :
    block A C D (fibre m X w) = ((lattice m X A C D).filter (selected m X w)).length := by
  rw [total_fibre]
  have h : ∀ k ∈ lattice m X A C D, window m X k := fun _ hk => (mem_lattice.mp hk).2
  generalize lattice m X A C D = l at h ⊢
  induction l with
  | nil => rfl
  | cons k l ih =>
    have u := h k (by simp)
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have b : onKey w k = 0 ∨ onKey w k = 1 := bin _ _ _ _
    rcases b with b|b
    · have no : selected m X w k = false := by simp [selected,b]
      simp [no,b,t]
    · have yes : selected m X w k = true := by simp [selected,b,u]
      simp [yes,b,t,Nat.add_comm]

theorem split_length (h : Matches m X Y P w) (xs : List Key) :
    (xs.filter (selected m X w)).length =
      (xs.filter (actual m X P)).length + (excess m X P w xs).length := by
  unfold excess
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases hv : actual m X P k
    · cases hs : selected m X w k <;> simp [hv,hs,-List.filter_filter] <;> omega
    · have hs := ((h k).mp (of_decide_eq_true hv)).1
      simp [hv,hs,-List.filter_filter]
      omega

theorem dyadic_count (h : Matches m X Y P w) (bin : Binary w) (A C D : Nat) :
    block A C D (fibre m X w) = (genuine m X P A C D).length +
      (excess m X P w (lattice m X A C D)).length ∧
    m * (Y * (excess m X P w (lattice m X A C D)).length) ≤ 240*X := by
  constructor
  · rw [trial_size bin,split_length h,(perm_genuine m X P A C D).length_eq]
  · exact dyadic_loss (A := A) (C := C) (D := D) h (lattice_nd _ _ _ _ _)
      (fun _ hk => (mem_lattice.mp hk).1)

#print axioms mem_windowE
#print axioms trial_size
#print axioms dyadic_count

/-- Interface to any implementation of the e interval, including an empty one. -/
theorem fibre_as {a c d : Nat} {es : List Nat} (nd : es.Nodup)
    (spec : ∀ e, e ∈ es ↔ window m X (a,c,d,e)) (w : W) :
    fibre m X w a c d = (es.map (w a c d)).sum := by
  have n : (windowE m X a c d).Nodup := (ndpos _).filter _
  have perm := (List.perm_ext_iff_of_nodup n nd).mpr (fun e => mem_windowE.trans (spec e).symm)
  exact (perm.map _).sum_nat

theorem fibre_interval {a c d s H : Nat}
    (spec : ∀ e, s ≤ e ∧ e < s+H ↔ window m X (a,c,d,e)) (w : W) :
    fibre m X w a c d = S (w a c d) s H := by
  apply fibre_as List.nodup_range'
  intro e
  rw [← spec,List.mem_range']
  constructor
  · rintro ⟨q,t,rfl⟩
    rw [Nat.one_mul]
    omega
  · rintro ⟨hl,hh⟩
    exact ⟨e-s,by omega,by rw [Nat.one_mul];omega⟩

theorem box_error (h : Matches m X Y P w) (bin : Binary w) (A C D : Nat) :
    (genuine m X P A C D).length ≤ block A C D (fibre m X w) ∧
    m*Y*block A C D (fibre m X w) ≤ m*Y*(genuine m X P A C D).length + 240*X := by
  obtain ⟨eq,b⟩ := dyadic_count h bin A C D
  rw [eq,Nat.mul_add]
  rw [← Nat.mul_assoc] at b
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left b _⟩

theorem reduced_box (hm : m ∣ modulus Y) (hq : q ∣ modulus Y) (r X A C D : Nat) :
    let n := (genuine m X (Band.reduced m q r) A C D).length
    let t := block A C D (fibre m X (sieve m q r Y))
    n ≤ t ∧ m*Y*t ≤ m*Y*n + 240*X :=
  box_error (matches_reduced hm hq r X) (zero_one _ _ _ _) A C D

theorem raw_box (m X Y A C D : Nat) :
    let n := (genuine m X (fun _ => true) A C D).length
    let t := block A C D (fibre m X (unrestricted Y))
    n ≤ t ∧ m*Y*t ≤ m*Y*n + 240*X :=
  box_error (matches_raw m X Y) (zero_one _ _ _ _) A C D

#print axioms fibre_interval
#print axioms box_error
#print axioms reduced_box
#print axioms raw_box

def orderMass (m : Nat) (ks : List Key) :=
  (ks.map fun k => weight (Second.row m k).2).sum

def isTie (m : Nat) (k : Key) :=
  let t := (Second.row m k).2
  decide (t.y = t.z)

theorem restore {ks : List Key} (sub : ks ⊆ Second.keys m X P) :
    orderMass m ks + (ks.filter (isTie m)).length = 2*ks.length := by
  unfold orderMass
  induction ks with
  | nil => rfl
  | cons k l ih =>
    have ok := (Second.mem_keys.mp (sub List.mem_cons_self)).1
    have lt : (Second.row m k).2.y ≤ (Second.row m k).2.z := ok.valid.2
    have t := ih (fun _ hk => sub (List.mem_cons_of_mem _ hk))
    by_cases eq : (Second.row m k).2.y = (Second.row m k).2.z
    · have tie : isTie m k = true := decide_eq_true eq
      have z : Finite.weight (Second.row m k).2 = 1 := by simp [Finite.weight,eq]
      simp [tie,z] <;> omega
    · have tie : isTie m k = false := decide_eq_false eq
      have ne : (Second.row m k).2.y < (Second.row m k).2.z := by omega
      have z : Finite.weight (Second.row m k).2 = 2 := by simp [Finite.weight,ne]
      simp [tie,z] <;> omega

theorem tie_bound {ks : List Key} (nd : ks.Nodup) (sub : ks ⊆ Second.keys m X P) :
    (ks.filter (isTie m)).length ≤ 2*X := by
  let row (k : Key) : EntryII := ⟨(Second.row m k).1,(Second.row m k).2⟩
  have inv (k : Key) (hk : k ∈ ks) : Second.pack (row k).coord = k := by
    simp only [row,EntryII.coord,Second.row,decodeII_tripleII (Second.mem_keys.mp (sub hk)).1]
    rfl
  have ne : ((ks.filter (isTie m)).map row).Nodup := by
    apply ndmap (nd.filter _)
    intro i hi j hj e
    exact (inv i (List.mem_filter.mp hi).1).symm.trans
      (by rw [e,inv j (List.mem_filter.mp hj).1])
  have t := tied_rowsII m X _ ne (by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    obtain ⟨mem,tie⟩ := List.mem_filter.mp hk
    obtain ⟨ok,b,_⟩ := Second.mem_keys.mp (sub mem)
    exact ⟨⟨b,ok.valid⟩,of_decide_eq_true tie⟩)
  rwa [List.length_map] at t

/-- Ties cost at most 2X on the entire half-interval, not per block. -/
theorem global_order (m X : Nat) (P : Nat → Bool) :
    let ks := Second.keys m X (Band.hi P X)
    Second.labelSum m X (Band.hi P X) + (ks.filter (isTie m)).length = 2*ks.length ∧
      (ks.filter (isTie m)).length ≤ 2*X := by
  let ks := Second.keys m X (Band.hi P X)
  have sub : ks ⊆ Second.keys m X (Band.hi P X) := fun _ hk => hk
  exact ⟨restore sub,tie_bound ((Second.grid_nd X).filter _) sub⟩

theorem ordered_box (h : Matches m X Y P w) (bin : Binary w) (A C D : Nat) :
    let ks := genuine m X P A C D
    let t := block A C D (fibre m X w)
    let n := orderMass m ks + (ks.filter (isTie m)).length
    n ≤ 2*t ∧ m*Y*(2*t) ≤ m*Y*n + 480*X := by
  have sub : genuine m X P A C D ⊆ Second.keys m X (Band.hi P X) :=
    fun _ hk => (List.mem_filter.mp hk).1
  have eq := restore sub
  obtain ⟨lo,hi⟩ := box_error h bin A C D
  dsimp only
  rw [eq]
  exact ⟨Nat.mul_le_mul_left 2 lo,by grind⟩

#print axioms restore
#print axioms tie_bound
#print axioms global_order
#print axioms ordered_box

/-- True e count at a fixed triple. -/
def trueE (m X : Nat) (P : Nat → Bool) (a c d : Nat) :=
  ((windowE m X a c d).filter fun e => actual m X P (a,c,d,e)).length

theorem trueE_sum (m X : Nat) (P : Nat → Bool) (A C D : Nat) :
    block A C D (trueE m X P) = (genuine m X P A C D).length := by
  let v := fun k => if actual m X P k then 1 else 0
  have count (l : List Key) : (l.map v).sum = (l.filter (actual m X P)).length := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      cases b : actual m X P k <;> simp [v,b,Nat.add_comm] at ih ⊢ <;> exact ih
  have row (a c d : Nat) : trueE m X P a c d =
      ((windowE m X a c d).map (fun e => v (a,c,d,e))).sum := by
    unfold trueE
    induction windowE m X a c d with
    | nil => rfl
    | cons e l ih =>
      cases b : actual m X P (a,c,d,e) <;> simp [v,b,Nat.add_comm] at ih ⊢ <;> exact ih
  rw [← (perm_genuine m X P A C D).length_eq,← count]
  have g (a c : Nat) : trueE m X P a c =
      fun d => ((windowE m X a c d).map (fun e => v (a,c,d,e))).sum := funext (row a c)
  simp only [block,lattice,sumCross,S,g]

theorem trueE_le (h : Matches m X Y P w) (a c d : Nat) :
    trueE m X P a c d ≤ fibre m X w a c d := by
  unfold trueE fibre
  induction windowE m X a c d with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    cases b : actual m X P (a,c,d,e)
    · simp [b]
      omega
    · have t : w a c d e = 1 :=
        (of_decide_eq_true ((h (a,c,d,e)).mp (of_decide_eq_true b)).1).2
      simp [b,t]
      omega

private theorem sum_addS (f g : Nat → Nat) (a n : Nat) :
    S (fun k => f k + g k) a n = S f a n + S g a n := by
  unfold S
  induction List.range' a n with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem block_add (f g : Nat → Nat → Nat → Nat) (A C D : Nat) :
    block A C D (fun a c d => f a c d + g a c d) =
      block A C D f + block A C D g := by
  unfold block
  simp only [sum_addS]

/-- Sum over the three half-open ranges of the actual number of rejected e
    values. Subtraction is exact in every fibre, including empty fibres. -/
theorem sum_e_losses (h : Matches m X Y P w) (bin : Binary w) (A C D : Nat) :
    m*Y*block A C D (fun a c d => fibre m X w a c d - trueE m X P a c d) ≤
      240*X := by
  let diff := fun a c d => fibre m X w a c d - trueE m X P a c d
  have eq : (fun a c d => diff a c d + trueE m X P a c d) = fibre m X w := by
    funext a c d
    exact Nat.sub_add_cancel (trueE_le h a c d)
  have z := block_add diff (trueE m X P) A C D
  rw [eq,trueE_sum] at z
  have t := (box_error h bin A C D).2
  rw [z,Nat.mul_add] at t
  change m*Y*block A C D diff ≤ 240*X
  omega

#print axioms trueE_sum
#print axioms trueE_le
#print axioms sum_e_losses

/-- Arithmetic interface to the linear inequalities, with all open and
    closed ends specified, not requiring any coprimality hypotheses. -/
theorem window_iff (m X a c d e : Nat) :
    window m X (a,c,d,e) ↔
    0 < m ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 2*a ≤ c*e ∧
    X/2 + m*a*a*d < (m*a*c*d-1)*e ∧ (m*a*c*d-1)*e ≤ X + m*a*a*d := by
  simp only [window,Second.coord,Second.num]
  omega

private theorem agreeS {u v : Nat → Nat} {A : Nat}
    (h : ∀ a, A ≤ a → a < A+A → u a = v a) : S u A A = S v A A := by
  unfold S
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨n,hn,rfl⟩ := List.mem_range'.mp ha
  rw [Nat.one_mul]
  exact h _ (by omega) (by omega)

theorem block_congr {u v : Nat → Nat → Nat → Nat}
    (h : ∀ a c d, A ≤ a → a < A+A → C ≤ c → c < C+C → D ≤ d → d < D+D →
      u a c d = v a c d) : block A C D u = block A C D v := by
  apply agreeS
  intro a ha la
  apply agreeS
  intro c hc lc
  apply agreeS
  intro d hd ld
  exact h _ _ _ ha la hc lc hd ld

/-- Supply the endpoints only on triples in the desired block. Outside
    the block the functions s and H may be arbitrary. -/
theorem intervals_box (h : Matches m X Y P w) (bin : Binary w)
    (s H : Nat → Nat → Nat → Nat)
    (spec : ∀ a c d, A ≤ a → a < A+A → C ≤ c → c < C+C → D ≤ d → d < D+D →
      ∀ e, s a c d ≤ e ∧ e < s a c d + H a c d ↔ window m X (a,c,d,e)) :
    let t := block A C D (fun a c d => S (w a c d) (s a c d) (H a c d))
    let n := (genuine m X P A C D).length
    n ≤ t ∧ m*Y*t ≤ m*Y*n + 240*X := by
  have eq : block A C D (fibre m X w) =
      block A C D (fun a c d => S (w a c d) (s a c d) (H a c d)) :=
    block_congr (fun a c d ha la hc lc hd ld =>
      fibre_interval (spec a c d ha la hc lc hd ld) w)
  dsimp only
  rw [← eq]
  exact box_error h bin A C D

theorem e_loss_bound (hm : 0 < m) (h : Matches m X Y P w) (bin : Binary w)
    (A C D : Nat) :
    Y*block A C D (fun a c d => fibre m X w a c d - trueE m X P a c d) ≤ 240*X := by
  have b := sum_e_losses h bin A C D
  rw [Nat.mul_assoc m] at b
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ hm) b

#print axioms window_iff
#print axioms intervals_box
#print axioms e_loss_bound

end Egyptian.PeriodII
