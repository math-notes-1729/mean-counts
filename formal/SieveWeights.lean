import PrimeWeights
namespace Egyptian.Selberg
open Egyptian.Finite
set_option maxHeartbeats 1000000

def allowed (P i : Nat) : Prop :=
  0 < i ∧ (∀ a b : Nat, i = a*b → Nat.Coprime a b) ∧
  ∀ p, prime p = true → p ∣ i → P < p
noncomputable def support (P Z : Nat) : List Nat := by
  classical
  exact (List.range (Z+1)).filter fun i => decide (allowed P i)

theorem mem_support {P Z i : Nat} :
    i ∈ support P Z ↔ i ≤ Z ∧ allowed P i := by
  classical
  simp [support,Nat.lt_succ_iff]

theorem support_nd (P Z : Nat) : (support P Z).Nodup := by
  unfold support
  exact List.nodup_range.sublist List.filter_sublist

theorem support_closed (P Z : Nat) : Closed (support P Z) := by
  intro x hx d hd
  obtain ⟨le,hp,sf,big⟩ := mem_support.mp hx
  refine mem_support.mpr ⟨Nat.le_trans (Nat.le_of_dvd hp hd) le,
    Nat.pos_of_dvd_of_pos hd hp,?_,fun p pr dv => big p pr (Nat.dvd_trans dv hd)⟩
  rintro a b rfl
  obtain ⟨k,rfl⟩ := hd
  have cp := sf a (b*k) (Nat.mul_assoc _ _ _)
  exact (Nat.coprime_mul_iff_right.mp cp).1

theorem support_sf (P Z : Nat) : SquarefreeList (support P Z) :=
  fun _ _ h => (mem_support.mp h).2.2.1 _ _ rfl

theorem support_one (P Z : Nat) (hz : 0 < Z) : 1 ∈ support P Z := by
  refine mem_support.mpr ⟨hz,by decide,?_,?_⟩
  · intro a b e
    have : a=1 := Nat.dvd_one.mp ⟨b,e⟩
    rw [this,Nat.coprime_iff_gcd_eq_one,Nat.gcd_one_left]
  · intro p pr d
    have := ((prime_spec p).mp pr).1
    have := Nat.dvd_one.mp d
    omega

/-- The two cases of (g_c) in the paper. -/
def localG (c p : Nat) : Rat :=
  if p ∣ c then 1/((p:Rat)+1) else ((p:Rat)-1)/((p:Rat)*((p:Rat)+1))
def odds (c p : Nat) := localG c p/(1-localG c p)
noncomputable def g (c : Nat) := extW (localG c)
noncomputable def b (c : Nat) := extW (odds c)

private theorem unit_div {a d : Rat} (pa : 0 < a) (lt : a < d) :
    0 < a/d ∧ a/d < 1 := by
  have pd : 0 < d := by grind
  constructor
  · rw [Rat.div_def]; exact Rat.mul_pos pa (Rat.inv_pos.mpr pd)
  · apply Rat.not_le.mp
    intro h
    have e := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pd)
    rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt pd)] at e
    exact Rat.not_le.mpr lt e

theorem factors (c p : Nat) (pr : prime p = true) : 0 < localG c p ∧ localG c p < 1 := by
  have hp : (1 : Rat) < ↑p := Rat.natCast_lt_natCast.mpr ((prime_spec p).mp pr).1
  have hp0 : (0:Rat) ≤ ↑p := Rat.natCast_nonneg
  have q := Rat.mul_nonneg hp0 hp0
  unfold localG
  split <;> apply unit_div <;> grind

theorem positive_b (c p : Nat) (pr : prime p = true) : 0 < odds c p := by
  obtain ⟨h,k⟩ := factors c p pr
  rw [odds,Rat.div_def]
  exact Rat.mul_pos h (Rat.inv_pos.mpr (by grind))

theorem local_eq (c p : Nat) (pr : prime p = true) :
    g c p * (1+(b c p)⁻¹) = 1 := by
  rw [g,b,extW_prime _ pr,extW_prime _ pr]
  have a := positive_b c p pr
  have d : 0 < 1-localG c p := by have := (factors c p pr).2; grind
  have e : odds c p * (1-localG c p) = localG c p :=
    Rat.div_mul_cancel (Rat.ne_of_gt d)
  have u : localG c p * (odds c p)⁻¹ = 1-localG c p := by
    calc
      _ = (odds c p * (1-localG c p))*(odds c p)⁻¹ := by rw [e]
      _ = (1-localG c p)*(odds c p*(odds c p)⁻¹) := by grind
      _ = _ := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt a),Rat.mul_one]
  rw [Rat.mul_add,Rat.mul_one,u]
  grind

theorem sum_pos {l : List Nat} {f : Nat → Rat} (one : 1 ∈ l)
    (pos : ∀ a ∈ l, 0 < f a) : 0 < S l f := by
  cases l with
  | nil => simp at one
  | cons a l =>
    have ha := pos a (by simp)
    have s : S l (fun _ => 0) ≤ S l f :=
      mono (fun i h => Rat.le_of_lt (pos i (by simp [h])))
    rw [zero] at s
    rw [cons]; grind

theorem sieve_law (c P Z : Nat) (hz : 0 < Z) :
    let l := support P Z
    let w := coeff l mu (b c) (g c)
    0 < S l (b c) ∧ w 1 = 1 ∧
    (∀ i ∈ l, -1 ≤ w i ∧ w i ≤ 1) ∧
    form l w (fun i j => g c (Nat.lcm i j)) = (S l (b c))⁻¹ := by
  let l := support P Z
  have nd := support_nd P Z
  have cl := support_closed P Z
  have sf := support_sf P Z
  have pos : ∀ i ∈ l, 0 < i := fun i hi => (mem_support.mp hi).2.1
  have hb : ∀ i ∈ l, 0 < b c i :=
    fun i hi => extW_pos _ (positive_b c) i (pos i hi)
  have hg : ∀ i ∈ l, 0 < g c i :=
    fun i hi => extW_pos _ (fun p pr => (factors c p pr).1) i (pos i hi)
  have G := sum_pos (support_one P Z hz) hb
  have loc : ∀ a ∈ l, g c a * S (divs l a) (fun d => (b c d)⁻¹) = 1 := by
    apply euler nd cl sf pos
    · rw [b,extW_one]; decide +kernel
    · exact extW_one _
    · intro a k hk
      have ha := Rat.ne_of_gt (hb a (cl _ hk _ (Nat.dvd_mul_right a k)))
      have hu := Rat.ne_of_gt (hb k (cl _ hk _ (Nat.dvd_mul_left k a)))
      apply Rat.inv_eq_of_mul_eq_one
      change b c (a*k) * ((b c a)⁻¹ * (b c k)⁻¹) = 1
      rw [show b c (a*k) = b c a*b c k from extW_mul _ a k]
      calc
        _ = (b c a * (b c a)⁻¹) * (b c k * (b c k)⁻¹) := by grind
        _ = _ := by rw [Rat.mul_inv_cancel _ ha,Rat.mul_inv_cancel _ hu,Rat.one_mul]
    · exact fun i j _ => extW_mul _ i j
    · exact fun p _ => local_eq c p
  have mm : ∀ a u, a*u ∈ l → mu (a*u) = mu a*mu u :=
    fun a u _ => extW_mul _ a u
  have m1 : mu 1 = 1 := extW_one _
  have mp : ∀ p ∈ l, prime p = true → mu p = -1 := fun _ _ pr => extW_prime (fun _ => -1) pr
  refine ⟨G,normalized _ _ _ _ m1 (extW_one _) (Rat.ne_of_gt G),
    coeff_bound nd cl sf pos _ _ _ (fun a u _ => extW_mul _ a u)
      (fun i hi => mu_sign i (pos i hi)) hb hg G loc,?_⟩
  apply quadratic nd cl pos _ _ _ mm _ (divisor_mu nd cl sf pos _ m1 mp mm)
    (fun i hi => Rat.ne_of_gt (hb i hi)) (fun i hi => Rat.ne_of_gt (hg i hi))
    (Rat.ne_of_gt G) loc (lcm_factor _ (fun a u _ => extW_mul _ a u) sf pos)
  intro i hi
  rcases mu_sign i (pos i hi) with e|e <;> rw [e] <;> decide +kernel

#print axioms support_closed
#print axioms local_eq
#print axioms sieve_law
end Egyptian.Selberg
