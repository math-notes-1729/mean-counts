import Selberg
import Finite

/-! Specialization to a divisor-closed squarefree support. Only
one-variable divisor relations and multiplicativity are required. -/
namespace Egyptian.Selberg
open Egyptian.Finite
set_option maxHeartbeats 1200000

def Closed (l : List Nat) := ∀ x ∈ l, ∀ d : Nat, d ∣ x → d ∈ l

theorem same_sum (f : Nat → Rat) {s t : List Nat} (p : s.Perm t) : S s f = S t f := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [cons,cons,ih]
  | swap => simp only [cons]; grind
  | trans _ _ a b => exact a.trans b

theorem restrict_sum (l : List Nat) (hit : Nat → Bool) (f : Nat → Rat) :
    S (l.filter hit) f = S l (fun i => if hit i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : hit i <;> simp [h,ih,Rat.zero_add]

def divs (l : List Nat) (j : Nat) := l.filter fun i => decide (i ∣ j)
def between (l : List Nat) (d j : Nat) := l.filter fun i => decide (d ∣ i ∧ i ∣ j)

theorem segment_perm {l : List Nat} (nd : l.Nodup) (cl : Closed l)
    {d j : Nat} (hj : j ∈ l) (hp : 0 < d) (hd : d ∣ j) :
    ((divs l (j/d)).map (fun k => d*k)).Perm (between l d j) := by
  have ha : ((divs l (j/d)).map (fun k => d*k)).Nodup :=
    ndmap (nd.sublist List.filter_sublist) (fun _ _ _ _ eq => Nat.mul_left_cancel hp eq)
  apply (List.perm_ext_iff_of_nodup ha (nd.sublist List.filter_sublist)).mpr
  intro i
  simp only [divs,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Nat.dvd_div_iff_mul_dvd hd]
  constructor
  · rintro ⟨k,⟨_,g⟩,rfl⟩
    exact ⟨cl _ hj _ g, Nat.dvd_mul_right _ _,g⟩
  · rintro ⟨_,⟨k,rfl⟩,hk⟩
    exact ⟨k,⟨cl _ hj _ (Nat.dvd_trans (Nat.dvd_mul_left _ _) hk),hk⟩,rfl⟩

theorem cancel_of_mu {l : List Nat} (nd : l.Nodup) (cl : Closed l)
    (pos : ∀ x ∈ l, 0 < x) (mu : Nat → Rat)
    (mul : ∀ a b, a*b ∈ l → mu (a*b) = mu a*mu b)
    (sum : ∀ j ∈ l, S (divs l j) mu = if j=1 then 1 else 0) : Cancel l mu := by
  intro d hd j hj
  have e : S l (fun i => I d i*mu i*I i j) = S (between l d j) mu := by
    rw [between,restrict_sum]
    apply congr
    intro i _
    by_cases a : d ∣ i <;> by_cases b : i ∣ j <;> simp [a,b,I,Rat.mul_one,Rat.one_mul,Rat.mul_zero,Rat.zero_mul]
  rw [e]
  by_cases h : d ∣ j
  · have hjd := cl j hj _ (Nat.div_dvd_of_dvd h)
    have p := segment_perm nd cl hj (pos d hd) h
    rw [← same_sum mu p]
    have a : S ((divs l (j/d)).map fun k => d*k) mu =
        mu d*S (divs l (j/d)) mu := by
      rw [← smul]
      unfold S
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro i hi
      have g : i ∣ j/d := of_decide_eq_true (List.mem_filter.mp hi).2
      exact mul d i (cl _ hj _ ((Nat.dvd_div_iff_mul_dvd h).mp g))
    rw [a,sum _ hjd]
    by_cases eq : d=j
    · subst j
      rw [Nat.div_self (pos d hd),ite_eq_left rfl,ite_eq_left rfl,Rat.mul_one]
    · have neq : j/d ≠ 1 := by
        intro he
        have := Nat.div_mul_cancel h
        rw [he,Nat.one_mul] at this
        contradiction
      rw [ite_eq_right neq,ite_eq_right eq,Rat.mul_zero]
  · have e0 : d ≠ j := by intro e0; subst j; exact h (Nat.dvd_refl d)
    rw [ite_eq_right e0,between,restrict_sum,← zero l]
    apply congr
    intro i _
    have neg : ¬(d ∣ i ∧ i ∣ j) := fun g => h (Nat.dvd_trans g.1 g.2)
    simp [neg,zero]

theorem kernel {l : List Nat} (cl : Closed l) (b g : Nat → Rat)
    (loc : ∀ a ∈ l, g a * S (divs l a) (fun d => (b d)⁻¹) = 1)
    (mult : ∀ i ∈ l, ∀ j ∈ l, g i*g j = g (Nat.lcm i j)*g (Nat.gcd i j))
    (i : Nat) (hi : i ∈ l) (j : Nat) (hj : j ∈ l) :
    g (Nat.lcm i j) = gram l b g i j := by
  have hg := cl i hi _ (Nat.gcd_dvd_left i j)
  have e : S l (fun d => (b d)⁻¹ * (I d i * I d j)) =
      S (divs l (Nat.gcd i j)) (fun d => (b d)⁻¹) := by
    rw [divs,restrict_sum]
    apply congr
    intro k _
    have dv : k ∣ Nat.gcd i j ↔ k ∣ i ∧ k ∣ j :=
      ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left _ _),
        Nat.dvd_trans h (Nat.gcd_dvd_right _ _)⟩, fun h => Nat.dvd_gcd h.1 h.2⟩
    by_cases a : k ∣ i <;> by_cases c : k ∣ j <;>
      simp [I,dv,a,c,Rat.mul_zero,Rat.mul_one]
  rw [gram,e,mult i hi j hj,Rat.mul_assoc,loc _ hg,Rat.mul_one]

theorem quadratic {l : List Nat} (nd : l.Nodup) (cl : Closed l)
    (pos : ∀ x ∈ l, 0 < x) (mu b g : Nat → Rat)
    (mul : ∀ a b, a*b ∈ l → mu (a*b) = mu a*mu b)
    (sign : ∀ i ∈ l, mu i*mu i = 1)
    (sum : ∀ j ∈ l, S (divs l j) mu = if j=1 then 1 else 0)
    (hb : ∀ i ∈ l, b i ≠ 0) (hg : ∀ i ∈ l, g i ≠ 0)
    (G : S l b ≠ 0)
    (loc : ∀ a ∈ l, g a * S (divs l a) (fun d => (b d)⁻¹) = 1)
    (mult : ∀ i ∈ l, ∀ j ∈ l, g i*g j = g (Nat.lcm i j)*g (Nat.gcd i j)) :
    form l (coeff l mu b g) (fun i j => g (Nat.lcm i j)) = (S l b)⁻¹ :=
  selberg nd (cancel_of_mu nd cl pos mu mul sum) sign b g hb hg G _
    (kernel cl b g loc mult)

#print axioms cancel_of_mu
#print axioms kernel
#print axioms quadratic
end Egyptian.Selberg
