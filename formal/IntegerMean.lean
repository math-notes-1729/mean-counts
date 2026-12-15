import Ratios

/-! Absolute coefficients of the integer means. A stronger cutoff
quantifier than SampleEstimates is needed. We use scale X*L(X)^3
and put the cube of the approximant to ln 2 into the coefficient. -/
namespace Egyptian.IntegerMean
open Egyptian.Band Egyptian.Dyadic
set_option maxHeartbeats 3200000

def W (X : Nat) := X*L X*L X*L X

theorem dyadic (X : Nat) (hx : 2 ≤ X) :
    2*W (X/2) ≤ W X ∧ W X * L X ≤ 2*W (X/2) * L X + 4*W X := by
  have e : L X = L (X/2)+1 := by
    unfold L
    rw [Nat.log2_def X,ite_eq_left hx]
  have l : L X ≤ X := by
    have lt (n : Nat) : n < 2^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    exact (Nat.log2_lt (by omega : X ≠ 0)).mpr (lt X)
  let a := L (X/2)
  have p := Nat.mul_le_mul_right (a*a*a) (by omega : 2*(X/2) ≤ X)
  have q := Nat.mul_le_mul_right (a*a*a) (by omega : X ≤ 2*(X/2)+1)
  have u : W X ≤ 2*W (X/2) + 4*(X*L X*L X) := by
    have z := Nat.mul_le_mul_right (a*a) (show a ≤ X by unfold a; omega)
    change L X = a+1 at e
    unfold W
    change X*L X*L X*L X ≤ 2*(X/2*a*a*a)+4*(X*L X*L X)
    rw [e]
    grind
  have v := Nat.mul_le_mul_right (L X) u
  have b : 2*W (X/2) ≤ W X := by
    change L X = a+1 at e
    change 2*(X/2*a*a*a) ≤ X*L X*L X*L X
    rw [e]
    grind
  exact ⟨b,by unfold W at *; grind⟩

theorem small_gap (k X : Nat) (hx : 2^(16*k+1) ≤ X) :
    2*W (X/2) ≤ W X ∧ 4*k*(W X - 2*W (X/2)) ≤ W X := by
  have two : 2 ≤ X := by
    rw [Nat.pow_succ] at hx
    have := Nat.pow_pos (n := 16*k) (by decide : 0 < 2)
    omega
  obtain ⟨a,b⟩ := dyadic X two
  have c : 16*k ≤ L X := by
    have := (Nat.le_log2 (by omega : X ≠ 0)).mpr hx
    unfold L
    omega
  have d := Nat.mul_le_mul_right (W X - 2*W (X/2)) c
  have g := congrArg (· * L X) (Nat.sub_add_cancel a)
  exact ⟨a,by grind⟩

def closeTo (k : Nat) (z w : Rat) :=
  (↑k : Rat)*(z-w) ≤ w ∧ (↑k : Rat)*(w-z) ≤ w

/-- Rational formulation of a relative asymptotic, allowing the starting
point in X to depend on the chosen accuracy and the fixed cutoff. -/
def Approx (f : Nat → Nat) (A : Nat → Rat) :=
  ∀ k : Nat, ∃ B, ∀ Y : Nat, B ≤ Y → 0 < A Y ∧
    ∃ M, ∀ X : Nat, M ≤ X → closeTo k (↑(f X)) (A Y*↑(W X))

private theorem initial (f : Nat → Rat) (M : Nat) :
    ∃ C : Rat, ∀ i < M, f i ≤ C ∧ -f i ≤ C := by
  induction M with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨C,c⟩ := ih
    have upper (x y : Rat) : x ≤ max x y ∧ y ≤ max x y := by
      rw [show max x y = (if x ≤ y then y else x) by rfl]
      split <;> grind
    refine ⟨max C (max (f m) (-f m)),fun i hi => ?_⟩
    have a := upper C (max (f m) (-f m))
    have b := upper (f m) (-f m)
    by_cases e : i=m
    · rw [e];grind
    · have t := c i (by omega);grind

private theorem large (C A : Rat) (ha : 0 < A) :
    ∃ M, ∀ X : Nat, M ≤ X → C ≤ A*↑(W X) := by
  refine ⟨(C/A).ceil.toNat,fun X hx => ?_⟩
  have x : X ≤ W X :=
    Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have a := Rat.intCast_le_intCast.mpr (by omega : (C/A).ceil ≤ (↑(W X) : Int))
  rw [Rat.intCast_natCast] at a
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans Rat.le_ceil a) (Rat.le_of_lt ha)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt ha),Rat.mul_comm] at d

theorem sum_error {P : Nat → Bool} {f : Nat → Nat} {A : Rat} {M k : Nat}
    (ha : 0 < A) (h : ∀ X : Nat, M ≤ X → closeTo (4*k) ↑(inc P f X) (A*↑(W X))) :
    ∃ C : Rat, ∀ X, 2*(↑k : Rat)*(↑(count P f X)-2*A*↑(W X)) ≤ 2*A*↑(W X)+C ∧
      2*(↑k : Rat)*(2*A*↑(W X)-↑(count P f X)) ≤ 2*A*↑(W X)+C := by
  let N := M+2^(16*k+1)
  obtain ⟨C,b⟩ := initial (fun i => 2*(↑k : Rat)*(↑(count P f i)-2*A*↑(W i))) N
  refine ⟨C,?_⟩
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
    have p := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.natCast_nonneg (a := W X))
    by_cases small : X < N
    · have s := b X small
      grind
    obtain ⟨l,u⟩ := small_gap k X (by unfold N at small; omega)
    have pos := Nat.pow_pos (n := 16*k+1) (by decide : 0 < 2)
    have s := ih (X/2) (by unfold N at small; omega)
    have raw := h X (by unfold N at small; omega)
    have ht := Rat.natCast_le_natCast.mpr u
    have ce := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel l)
    have t := Rat.natCast_le_natCast.mpr l
    simp only [Rat.natCast_mul,Rat.natCast_add,closeTo] at raw ht ce t
    have j := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt ha)
    have a := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt ha)
    have d := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := k))
    have e := congrArg (fun z => (↑k : Rat)*A*z) ce
    rw [Band.split P f X,Rat.natCast_add]
    grind

theorem sum_limit {P : Nat → Bool} {f : Nat → Nat} {A : Nat → Rat}
    (h : Approx (inc P f) A) : Approx (count P f) (fun Y => 2*A Y) := by
  intro k
  obtain ⟨B,b⟩ := h (4*k)
  refine ⟨B,fun Y hy => ?_⟩
  obtain ⟨ha,M,u⟩ := b Y hy
  obtain ⟨C,c⟩ := sum_error ha u
  have p : 0 < 2*A Y := by grind
  obtain ⟨D,d⟩ := large C _ p
  refine ⟨p,D,fun X hx => ?_⟩
  have a := c X
  have g := d X hx
  unfold closeTo
  grind

/-- No dependence of the lower threshold for X on the cutoff Y. -/
def Joint (f : Nat → Nat) (A : Nat → Rat) :=
  ∀ k : Nat, ∃ B, ∀ X Y : Nat, B ≤ X → B ≤ Y →
    0 < A Y ∧ closeTo k (↑(f X)) (A Y*↑(W X))

private theorem cancel {A B v w : Rat} {s : Nat} (p : 0 < w)
    (a : closeTo s v (A*w)) (b : closeTo s v (B*w)) :
    (↑s : Rat)*(A-B) ≤ A+B ∧ (↑s : Rat)*(B-A) ≤ A+B := by
  unfold closeTo at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind

theorem uniform {f : Nat → Nat} {A : Nat → Rat} (h : Approx f A) : Joint f A := by
  intro k
  let s := 6*k+4
  obtain ⟨B,b⟩ := h s
  obtain ⟨p,M,u⟩ := b B (Nat.le_refl B)
  refine ⟨B+M,fun X Y hx hy => ?_⟩
  obtain ⟨q,N,v⟩ := b Y (by omega)
  let Z := N+M+1
  have z : 0 < (↑(W Z) : Rat) := Rat.natCast_lt_natCast.mpr
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos (N+M)) (Nat.succ_pos _))
      (Nat.succ_pos _)) (Nat.succ_pos _))
  have c := cancel z (u Z (by unfold Z;omega)) (v Z (by unfold Z;omega))
  have w := Rat.natCast_nonneg (a := W X)
  have a := Rat.mul_le_mul_of_nonneg_right c.1 w
  have d := Rat.mul_le_mul_of_nonneg_right c.2 w
  have t := u X (by omega)
  have nn := Rat.mul_nonneg (Rat.le_of_lt q) w
  have o := Rat.mul_nonneg (Rat.le_of_lt p) w
  simp only [closeTo,s,Rat.natCast_mul,Rat.natCast_add] at t a d
  have e : A B * ↑(W X) ≤ 2 * (A Y * ↑(W X)) := by
    by_cases l : A B * ↑(W X) ≤ A Y * ↑(W X)
    · grind
    have y := Rat.mul_le_mul_of_nonneg_left
      (show A Y * ↑(W X) ≤ A B * ↑(W X) by grind) (Rat.natCast_nonneg (a := k))
    grind
  have i := Rat.natCast_nonneg (a := f X)
  refine ⟨q,?_⟩
  unfold closeTo
  by_cases l : (↑(f X) : Rat) ≤ A Y * ↑(W X)
  · have t1 := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a := k))
    grind
  · have t1 := Rat.mul_le_mul_of_nonneg_left
      (show A Y * ↑(W X) ≤ (↑(f X) : Rat) by grind) (Rat.natCast_nonneg (a := k))
    grind

noncomputable def coeff (m q r j Y : Nat) :=
  (↑j : Rat) * Egyptian.Density.rowDensity m q r Y *
    (Egyptian.Enclosures.logApprox 2 Y)^3 / (24 * ↑m * ↑q)

/-- This is the unproved fixed-cutoff estimate on actual weighted keys. -/
def BoxInput (m q r : Nat) :=
  let P := Band.reduced m q r
  Approx (fun X => Boxes.labelSum m X (hi P X)) (coeff m q r 10) ∧
  Approx (fun X => Second.labelSum m X (hi P X)) (coeff m q r 3)

theorem integer_mean {m q r : Nat} (h : BoxInput m q r) :
    Joint (count (Band.reduced m q r) (Boxes.F m)) (fun Y => 2*coeff m q r 10 Y) ∧
    Joint (count (Band.reduced m q r) (Second.F m)) (fun Y => 2*coeff m q r 3 Y) := by
  constructor <;> apply uniform <;> apply sum_limit
  · have eq : inc (Band.reduced m q r) (Boxes.F m) =
        fun X => Boxes.labelSum m X (hi (Band.reduced m q r) X) :=
      funext fun X => Boxes.sum_formula _ _ _
    rw [eq]
    exact h.1
  · have eq : inc (Band.reduced m q r) (Second.F m) =
        fun X => Second.labelSum m X (hi (Band.reduced m q r) X) :=
      funext fun X => Second.sum_formula _ _ _
    rw [eq]
    exact h.2

#print axioms uniform
#print axioms integer_mean
#print axioms sum_error
#print axioms sum_limit
#print axioms dyadic
#print axioms small_gap
end Egyptian.IntegerMean
