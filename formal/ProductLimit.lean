import Finite
import Gap

/-! Effective convergence and strict positivity of the Euler product
in Section 6, on the same rational representatives as the endpoint. -/
namespace Egyptian.Density
open Egyptian.Enclosures Egyptian.Finite
set_option maxHeartbeats 1600000

def generic (t : Rat) := (1-t)*(1-t)*(1+2*t)

def term (m q r p : Nat) : Rat :=
  let t := 1/(↑p : Rat)
  if prime p then
    if p ∣ m then
      if p ∣ q then if p ∣ r then 0 else 1-t*t
      else (1-t)*(1-t*t)
    else if p ∣ q then
      if p ∣ r then (1-t)*(1-t)*(1-t)
      else 1-t*t*t
    else generic t
  else 1

def partialProduct (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n+1 => partialProduct f n * f (n+1)

def density (m q r : Nat) := partialProduct (term m q r)

private theorem posmul {a b : Rat} (h : 0 < a) (k : 0 < b) : 0 < a*b := by
  have v := Rat.mul_lt_mul_of_pos_left k h
  rwa [Rat.mul_zero] at v

private theorem inv_pos {a : Rat} (h : 0 < a) : 0 < 1/a := by
  have t := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt h)
  apply Classical.byContradiction
  intro x
  have h1 : 1/a ≤ 0 := by grind
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt h)
  grind

private theorem small {n : Nat} (h : 1 < n) : 0 < 1/(↑n : Rat) ∧ 1/(↑n : Rat) ≤ 1/2 := by
  have hn : (0 : Rat) < n := Rat.natCast_lt_natCast.mpr (by omega : 0 < n)
  have h2 : (2 : Rat) ≤ n := Rat.natCast_le_natCast.mpr (by omega : 2 ≤ n)
  refine ⟨inv_pos hn,Rat.le_of_mul_le_mul_right ?_ hn⟩
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hn)]
  grind

theorem regular {m q r : Nat} (h : Nat.gcd (Nat.gcd m q) r = 1) (p : Nat) :
    0 < term m q r p ∧ term m q r p ≤ 1 := by
  by_cases pr : prime p = true
  · have hp := ((prime_spec p).mp pr).1
    have bad (a : p ∣ m) (b : p ∣ q) (c : p ∣ r) : False := by
      have d := Nat.dvd_gcd (Nat.dvd_gcd a b) c
      rw [h] at d
      have := Nat.le_of_dvd (by decide : 0 < 1) d
      omega
    let t := 1/(↑p : Rat)
    have u : 0 < t ∧ t ≤ 1/2 := small hp
    have ts := posmul u.1 u.1
    have tc := posmul ts u.1
    have a := Rat.mul_le_mul_of_nonneg_right u.2 (Rat.le_of_lt u.1)
    have b := Rat.mul_le_mul_of_nonneg_right u.2 (Rat.le_of_lt ts)
    have c : 0 < 1-t := by grind
    have v := posmul c (by grind : 0 < 1-t*t)
    have w := posmul (posmul c c) c
    have z := posmul (posmul c c) (by grind : 0 < 1+2*t)
    simp only [term,pr,ite_true,generic,← show t = 1/(↑p : Rat) from rfl]
    split <;> split <;> try split
    all_goals grind
  · simp [term,pr]; decide +kernel

theorem bounded (f : Nat → Rat) (hf : ∀ n, 0 < f n ∧ f n ≤ 1) (n : Nat) :
    0 < partialProduct f n ∧ partialProduct f n ≤ 1 := by
  induction n with
  | zero => simp [partialProduct]; decide +kernel
  | succ n ih =>
    rw [partialProduct]
    have := Rat.mul_le_mul_of_nonneg_left (hf (n+1)).2 (Rat.le_of_lt ih.1)
    exact ⟨posmul ih.1 (hf (n+1)).1,by grind⟩

def TailRule (f : Nat → Rat) (B : Nat) :=
  ∀ n, B ≤ n → 1 - f (n+1) ≤ 3*(1/(↑n : Rat) - 1/(↑(n+1) : Rat))

private theorem inv_change (n : Nat) (hn : 0 < n) :
    let t := 1/(↑(n+1) : Rat)
    t*t ≤ 1/(↑n : Rat)-t := by
  let a := (↑n : Rat)
  let b := (↑(n+1) : Rat)
  let t := 1/b
  have pa : 0 < a := Rat.natCast_lt_natCast.mpr hn
  have pb : 0 < b := Rat.natCast_lt_natCast.mpr (Nat.succ_pos _)
  have e : b = a+1 := Rat.natCast_add n 1
  have eq : t*b = 1 := Rat.div_mul_cancel (Rat.ne_of_gt pb)
  have pn : 0 < t := inv_pos pb
  have eq' : 1/a*a = 1 := Rat.div_mul_cancel (Rat.ne_of_gt pa)
  have ax : t*a ≤ 1 := by grind
  have v := Rat.mul_le_mul_of_nonneg_left ax (Rat.le_of_lt pn)
  change t*t ≤ 1/a-t
  apply Rat.le_of_mul_le_mul_right _ pa
  grind

theorem rule {m q : Nat} (a : 0 < m) (b : 0 < q) (r : Nat) :
    TailRule (term m q r) (m+q) := by
  intro n hn
  have h : ¬ n+1 ∣ m := fun d => by have := Nat.le_of_dvd a d; omega
  have k : ¬ n+1 ∣ q := fun d => by have := Nat.le_of_dvd b d; omega
  let t := 1/(↑(n+1) : Rat)
  have pp : 0 < t := inv_pos (Rat.natCast_lt_natCast.mpr (Nat.succ_pos _))
  have ss := posmul pp pp
  have tt := posmul ss pp
  have u : t*t ≤ 1/(↑n : Rat)-t := inv_change n (by omega)
  simp only [term,h,k,ite_false,generic,← show t = 1/(↑(n+1) : Rat) from rfl]
  split <;> grind

theorem tail (f : Nat → Rat) (hf : ∀ n, 0 < f n ∧ f n ≤ 1)
    {B N : Nat} (hr : TailRule f B) (hN : B ≤ N) (n : Nat) (hn : N ≤ n) :
    partialProduct f n ≤ partialProduct f N ∧
    partialProduct f N - partialProduct f n ≤
      3 * partialProduct f N * (1/(↑N : Rat)-1/(↑n : Rat)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => grind
  | succ d ih =>
    specialize ih (by omega)
    let i := N+d
    change partialProduct f (i+1) ≤ _ ∧ partialProduct f N - partialProduct f (i+1) ≤ _
    have p := Rat.le_of_lt (bounded f hf i).1
    have q : 0 ≤ 1-f (i+1) := by have := (hf (i+1)).2; grind
    have s := Rat.mul_le_mul_of_nonneg_right ih.1 q
    have u := Rat.mul_le_mul_of_nonneg_left (hr i (by unfold i; omega)) (Rat.le_of_lt (bounded f hf N).1)
    have e := Rat.mul_nonneg p q
    rw [partialProduct]
    grind

theorem relative (f : Nat → Rat) (hf : ∀ n, 0 < f n ∧ f n ≤ 1)
    {B N : Nat} (hr : TailRule f B) (hN : B ≤ N) (n : Nat) (hn : N ≤ n) (pn : 0 < N) :
    partialProduct f n ≤ partialProduct f N ∧
    (↑N : Rat) * (partialProduct f N - partialProduct f n) ≤ 3 * partialProduct f N := by
  obtain ⟨a,b⟩ := tail f hf hr hN n hn
  have x : 0 < (↑N : Rat) := Rat.natCast_lt_natCast.mpr pn
  have y := inv_pos (a := (↑n : Rat)) (Rat.natCast_lt_natCast.mpr (by omega : 0 < n))
  have eq := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt x)
  have s := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt x)
  have t := posmul (posmul x (bounded f hf N).1) y
  have z := congrArg (fun j => j * partialProduct f N) eq
  exact ⟨a,by grind⟩

theorem converge (f : Nat → Rat) (hf : ∀ n, 0 < f n ∧ f n ≤ 1)
    {B : Nat} (hr : TailRule f B) : CauchyQ (partialProduct f) ∧
    StrictBelow (fun _ => 0) (partialProduct f) := by
  constructor
  · intro d
    let N := B+3*d+1
    refine ⟨N,?_⟩
    intro m n hm hn
    have a := (relative f hf hr (by unfold N; omega : B ≤ N) m hm (by unfold N; omega)).1
    have b := relative f hf hr (by unfold N; omega : B ≤ N) n hn (by unfold N; omega)
    have c := (bounded f hf N).2
    have dN : (3:Rat)*d ≤ ↑N := by
      have h := Rat.natCast_le_natCast.mpr (by unfold N; omega : 3*d ≤ N)
      rw [Rat.natCast_mul] at h
      exact h
    have v := Rat.mul_le_mul_of_nonneg_right dN
      (show 0 ≤ partialProduct f N - partialProduct f n by grind)
    have w := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := d))
    grind
  · let N := B+6
    have x := (bounded f hf N).1
    refine ⟨partialProduct f N * (1/2),posmul x (by decide +kernel),N,?_⟩
    intro m n _ hn
    have h := relative f hf hr (by unfold N; omega : B ≤ N) n hn (by unfold N; omega)
    have a : (6:Rat) ≤ ↑N := Rat.natCast_le_natCast.mpr (by unfold N; omega : 6 ≤ N)
    have c := Rat.mul_le_mul_of_nonneg_right a
      (show 0 ≤ partialProduct f N - partialProduct f n by grind)
    grind

theorem euler_limit {m q r : Nat} (hm : 0 < m) (hq : 0 < q)
    (h : Nat.gcd (Nat.gcd m q) r = 1) :
    CauchyQ (density m q r) ∧ StrictBelow (fun _ => 0) (density m q r) :=
  converge _ (regular h) (rule hm hq r)

#print axioms relative
#print axioms converge
#print axioms euler_limit
#print axioms rule
#print axioms tail
#print axioms regular
#print axioms bounded
end Egyptian.Density
