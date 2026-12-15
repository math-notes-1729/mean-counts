import Strip

/-! The final dyadic summations of Section 5, with explicit constants.
The hypotheses on the three box contributions are genuine premises. -/
namespace Egyptian.Dyadic
open Egyptian.Finite Egyptian.Boxes

def total (f : Nat → Nat) (L : Nat) := ((List.range L).map f).sum

theorem step (f : Nat → Nat) (L : Nat) : total f (L+1) = total f L + f L := by
  simp [total, List.range_succ]

theorem trivial_sum {f : Nat → Nat} {B L : Nat} (h : ∀ i < L, f i ≤ B) :
    total f L ≤ L*B := by
  induction L with
  | zero => simp [total]
  | succ n ih =>
    rw [step,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem young (s t : Nat) : 2*s*t ≤ s*s+t*t := by
  rcases Nat.le_total s t with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

/-- Discrete square-root summation, with no rounding at the lower end. -/
theorem harmonic {u : Nat → Nat} {C L : Nat}
    (h : ∀ j < L, (j+1)*(u j*u j) ≤ C) :
    total u L * total u L ≤ 4*L*C := by
  induction L with
  | zero => simp [total]
  | succ j ih =>
    rw [step]
    have a := ih (fun i hi => h i (by omega))
    have b := h j (by omega)
    cases j with
    | zero =>
      change (0+u 0)*(0+u 0) ≤ _
      grind
    | succ j =>
      let n := j+1
      let s := total u n
      let t := u n
      change s*s ≤ 4*n*C at a
      change (n+1)*(t*t) ≤ C at b
      change (s+t)*(s+t) ≤ 4*(n+1)*C
      have y : 2*s*(2*n*t) ≤ s*s+(2*n*t)*(2*n*t) := young s (2*n*t)
      have w : 2*n*(2*s*t) ≤ 2*n*(2*C+2*n*(t*t)) := by grind
      have r := Nat.le_of_mul_le_mul_left w (show 0 < 2*n by unfold n; omega)
      grind

theorem near_sum {u : Nat → Nat} {B L : Nat}
    (h : ∀ j < L, (j+1)*(u j*u j) ≤ B*B*L) : total u L ≤ 2*B*L := by
  apply Nat.mul_self_le_mul_self_iff.mp
  exact Nat.le_trans (harmonic h) (by grind)

theorem far_sum {f : Nat → Nat → Nat} {B L : Nat}
    (h : ∀ s < L, ∀ j < s+1, (s+1)*(f s j) ≤ B) :
    total (fun s => total (f s) (s+1)) L ≤ L*B := by
  apply trivial_sum
  intro s hs
  have scale : ∀ n, (s+1)*total (f s) n = total (fun j => (s+1)*(f s j)) n := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih => rw [step,step,Nat.mul_add,ih]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s+1 by omega)
  rw [scale]
  exact trivial_sum (h s hs)

def L (X : Nat) := X.log2 + 1
def mass (X : Nat) := X * L X * L X
def half (X n : Nat) := prime n && decide (X/2 < n)
def band (X : Nat) := regular 1 X (half X)

/-- 'a' indexes dyadic a scales. 'j' indexes c scales. 's' indexes
logarithmic distance bands, each with at most s+1 c slots.
Extra bounded multiplicities can be grouped into the same slot. -/
structure Costs (X : Nat) where
  exceptional : Nat
  near : Nat → Nat → Nat
  far : Nat → Nat → Nat → Nat

def Estimates (C X : Nat) (b : Costs X) : Prop :=
  let N := L X
  band X ≤ b.exceptional + total (fun a => total (b.near a) N +
    total (fun s => total (b.far a s) (s+1)) N) N ∧
  b.exceptional ≤ C * mass X ∧
  (∀ a < N, ∀ j < N, (j+1)*(b.near a j*b.near a j) ≤ (C*X)*(C*X)*N) ∧
  (∀ a < N, ∀ s < N, ∀ j < s+1, (s+1)*b.far a s j ≤ C*X)

theorem band_bound {X C : Nat} {b : Costs X} (h : Estimates C X b) :
    band X ≤ 4*C*mass X := by
  obtain ⟨pay,he,hn,hf⟩ := h
  apply Nat.le_trans pay
  apply Nat.le_trans (Nat.add_le_add he (trivial_sum (B := 3*(C*X)*L X) ?_))
  · unfold mass; grind
  · intro a ha
    have one := near_sum (hn a ha)
    have two := far_sum (hf a ha)
    exact Nat.le_trans (Nat.add_le_add one two) (by grind)

private theorem split (X : Nat) :
    labelSum 1 X prime = labelSum 1 (X/2) prime + labelSum 1 X (half X) := by
  have h : (domain X prime).Perm (domain (X/2) prime ++ domain X (half X)) := by
    have nd : (domain (X/2) prime ++ domain X (half X)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd_domain _ _,nd_domain _ _,?_⟩
      intro a ha b hb eq
      simp only [mem_domain,half,Bool.and_eq_true,decide_eq_true_eq] at ha hb
      omega
    apply (List.perm_ext_iff_of_nodup (nd_domain X prime) nd).mpr
    intro n
    simp only [List.mem_append,mem_domain,half,Bool.and_eq_true,decide_eq_true_eq]
    have := Nat.div_le_self X 2
    grind
  have permSum : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
    intro l r pr
    induction pr with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ ia ib => exact ia.trans ib
  rw [← sum_formula, ← sum_formula, ← sum_formula]
  simpa using permSum (h.map (F 1))

theorem double_mass (X : Nat) : 2 * mass (X/2) ≤ mass X := by
  have hl : L (X/2) ≤ L X := by
    unfold L
    by_cases h : X/2 = 0
    · rw [h]; simp
    · have hx : X ≠ 0 := by omega
      have := (Nat.le_log2 hx).mpr (Nat.le_trans (Nat.log2_self_le h) (Nat.div_le_self X 2))
      omega
  unfold mass
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hl) hl

theorem sum_all {C : Nat} (h : ∀ X : Nat, 0 < X → ∃ b, Estimates C X b) (X : Nat) :
    labelSum 1 X prime ≤ 2*(8*C+4)*mass X := by
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases hx : X = 0
    · subst X; exact Nat.zero_le _
    obtain ⟨b,hb⟩ := h X (by omega)
    have hr := band_bound hb
    have hs := (strip_estimate 1 X (half X)).1
    rw [sum_formula] at hs
    have l : X ≤ mass X :=
      Nat.le_trans (Nat.le_mul_of_pos_right X (Nat.succ_pos X.log2))
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos X.log2))
    have small := ih (X/2) (Nat.div_lt_self (by omega) (by decide))
    have cap := Nat.mul_le_mul_left (8*C+4) (double_mass X)
    rw [split]
    unfold band at hr
    grind

theorem order_from_boxes {C : Nat}
    (h : ∀ X : Nat, 0 < X → ∃ b, Estimates C X b)
    (X : Nat) (choose : Nat → Nat) (hc : ∀ p ∈ domain X prime, 0 < choose p) :
    primeSum X choose ≤ 2*(8*C+4)*mass X :=
  Nat.le_trans ((prime_max X).1 choose hc) (sum_all h X)

#print axioms harmonic
#print axioms near_sum
#print axioms far_sum
#print axioms band_bound
#print axioms double_mass
#print axioms order_from_boxes
end Egyptian.Dyadic
