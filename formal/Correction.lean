import IntegerMean

/-! All numerators in the unrestricted ratio. Keep the numerator and
denominator of the finite correction separately, even when not coprime. -/
namespace Egyptian.IntegerMean
open Egyptian.Band Egyptian.Density Egyptian.Finite Egyptian.Volumes
set_option maxHeartbeats 2400000

def corr (m j : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => corr m j n * (if prime (n+1) = true ∧ n+1 ∣ m then n+1+j else 1)

theorem corr_pos (m j Y : Nat) : 0 < corr m j Y := by
  induction Y with
  | zero => exact Nat.succ_pos 0
  | succ y ih => rw [corr]; apply Nat.mul_pos ih; split <;> omega

theorem stable {m Y : Nat} (hm : 0 < m) (j : Nat) (hy : m ≤ Y) :
    corr m j Y = corr m j m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hy
  clear hy
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ¬ m+n+1 ∣ m := by intro d; have := Nat.le_of_dvd hm d;omega
    rw [← Nat.add_assoc,corr,ih,ite_eq_right (fun a => h a.2),Nat.mul_one]

private theorem local_ratio (m p : Nat) :
    let d := fun j : Nat => if prime p = true ∧ p ∣ m then p+j else 1
    (↑(d 2) : Rat)*term m 1 0 p = ↑(d 1)*term 1 1 0 p := by
  by_cases hp : prime p = true
  · have gt := ((prime_spec p).mp hp).1
    have h : ¬p ∣ 1 := by intro d; have := Nat.le_of_dvd (by decide : 0 < 1) d;omega
    have a : 0 < (↑p : Rat) := Rat.natCast_lt_natCast.mpr (by omega : 0 < p)
    have b := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt a)
    by_cases d : p ∣ m
    · simp only [hp,d,term,generic,h,ite_true,ite_false,and_self,Rat.natCast_add]
      grind
    · simp [term,hp,d,h]
  · simp [term,hp]

theorem factor (m Y : Nat) :
    (↑(corr m 2 Y) : Rat)*density m 1 0 Y = ↑(corr m 1 Y)*density 1 1 0 Y := by
  unfold density
  induction Y with
  | zero => rfl
  | succ i ih =>
    rw [corr,corr,partialProduct,partialProduct,Rat.natCast_mul,Rat.natCast_mul]
    let d := fun j : Nat => if prime (i+1) = true ∧ i+1 ∣ m then i+1+j else 1
    have e := congrArg (· * ((↑(d 2) : Rat)*term m 1 0 (i+1))) ih
    have t : (↑(d 2) : Rat)*term m 1 0 (i+1) =
      ↑(d 1)*term 1 1 0 (i+1) := local_ratio m (i+1)
    rw [t] at e
    unfold d at e
    grind

noncomputable def allII (m Y : Nat) :=
  (3:Rat) * rowDensity 1 1 0 Y * (Egyptian.Enclosures.logApprox 2 Y)^3 / (24 * ↑m)

theorem main_terms {m Y : Nat} (hm : 0 < m) (hy : m ≤ Y) :
    (↑(3*corr m 2 m) : Rat)*(2*coeff m 1 0 10 Y) =
      ↑(10*corr m 1 m)*(2*allII m Y) := by
  have a := factor m Y
  rw [stable hm 2 hy,stable hm 1 hy] at a
  have t := congrArg (fun z => 60*z*((Egyptian.Enclosures.logApprox 2 Y)^3)/(24*↑m)) a
  rw [coeff,allII,row_eq (by decide) (by omega),row_eq (by decide) (by omega),
    Rat.natCast_mul,Rat.natCast_mul]
  simp only [Rat.div_def] at *
  grind

private theorem divide {p q k A B : Nat} (hp : 0 < p) (hq : 0 < q)
    {a b : Rat} (hb : 0 < b) (eq : (↑q : Rat)*a = ↑p*b)
    (x : closeTo (4*(k+1)*p) ↑A a) (y : closeTo (4*(k+1)*p) ↑B b) :
    0 < B ∧ k*(q*A) ≤ k*(p*B)+q*B ∧ k*(p*B) ≤ k*(q*A)+q*B := by
  let s := 4*(k+1)*p
  have ps : 2 ≤ (↑s : Rat) :=
    Rat.natCast_le_natCast.mpr (by
      have := Nat.le_mul_of_pos_right (4*(k+1)) hp
      unfold s;omega : 2 ≤ s)
  have t : b ≤ 2*↑B := by
    change closeTo s _ _ at y
    unfold closeTo at y
    by_cases h : b ≤ (↑B : Rat)
    · grind
    · have z := Rat.mul_le_mul_of_nonneg_right ps (show 0 ≤ b-↑B by grind)
      grind
  have pp : (0:Rat) < ↑p := Rat.natCast_lt_natCast.mpr hp
  have pq : (0:Rat) < ↑q := Rat.natCast_lt_natCast.mpr hq
  have pb : (0:Rat) < ↑B := by grind
  have w := Rat.mul_le_mul_of_nonneg_right
    (show 1 ≤ (↑q : Rat) from Rat.natCast_le_natCast.mpr hq) (Rat.le_of_lt pb)
  have x1 := Rat.mul_le_mul_of_nonneg_left x.1 (Rat.le_of_lt pq)
  have x2 := Rat.mul_le_mul_of_nonneg_left x.2 (Rat.le_of_lt pq)
  have u1 := Rat.mul_le_mul_of_nonneg_left y.1 (Rat.le_of_lt pp)
  have u2 := Rat.mul_le_mul_of_nonneg_left y.2 (Rat.le_of_lt pp)
  have c := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt pp)
  have e := congrArg (fun z => (↑s : Rat)*z) eq
  have e1 : (↑s : Rat)*(↑q*↑A-↑p*↑B) ≤ 4*↑p*↑B ∧
      (↑s : Rat)*(↑p*↑B-↑q*↑A) ≤ 4*↑p*↑B := by unfold s at *; grind
  have dd (z : Rat) (le : (↑s : Rat)*z ≤ 4*↑p*↑B) :
      (↑k : Rat)*z ≤ ↑q*↑B := by
    by_cases h : z ≤ 0
    · have := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := k))
      grind
    · have h1 := Rat.mul_nonneg (Rat.le_of_lt pp) (show 0 ≤ z by grind)
      unfold s at le
      simp only [Rat.natCast_mul,Rat.natCast_add] at le
      have bd : (↑k : Rat)*z ≤ ↑B := Rat.le_of_mul_le_mul_left (by grind) pp
      grind
  have d1 := dd _ e1.1
  have d2 := dd _ e1.2
  refine ⟨Rat.natCast_lt_natCast.mp pb,Rat.natCast_le_natCast.mp ?_,
    Rat.natCast_le_natCast.mp ?_⟩ <;> simp only [Rat.natCast_mul,Rat.natCast_add] <;> grind

theorem take_ratio {f g : Nat → Nat} {A B : Nat → Rat} {p q H : Nat}
    (hp : 0 < p) (hq : 0 < q) (a : Joint f A) (b : Joint g B)
    (c : ∀ Y, H ≤ Y → (↑q : Rat)*A Y = ↑p*B Y) : Tends f g p q := by
  refine ⟨hq,fun k => ?_⟩
  obtain ⟨M,u⟩ := a (4*(k+1)*p)
  obtain ⟨N,v⟩ := b (4*(k+1)*p)
  refine ⟨M+N+H+1,fun X hx => ?_⟩
  have h := u X X (by omega) (by omega)
  have i := v X X (by omega) (by omega)
  have pos : 0 < (↑(W X) : Rat) := Rat.natCast_lt_natCast.mpr
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < X) (Nat.succ_pos _))
      (Nat.succ_pos _)) (Nat.succ_pos _))
  have z := Rat.mul_lt_mul_of_pos_left pos i.1
  rw [Rat.mul_zero] at z
  apply divide hp hq z _ h.2 i.2
  rw [← Rat.mul_assoc,c X (by omega),Rat.mul_assoc]

def RawInput (m : Nat) :=
  Approx (fun X => Boxes.labelSum m X (hi (fun _ => true) X)) (coeff m 1 0 10) ∧
  Approx (fun X => Second.labelSum m X (hi (fun _ => true) X)) (allII m)

theorem unrestricted {m : Nat} (hm : 0 < m) (h : RawInput m) :
    Tends (count (fun _ => true) (Boxes.F m)) (count (fun _ => true) (Second.F m))
      (10*corr m 1 m) (3*corr m 2 m) := by
  have a : inc (fun _ => true) (Boxes.F m) =
      fun X => Boxes.labelSum m X (hi (fun _ => true) X) := funext fun _ => Boxes.sum_formula _ _ _
  have b : inc (fun _ => true) (Second.F m) =
      fun X => Second.labelSum m X (hi (fun _ => true) X) := funext fun _ => Second.sum_formula _ _ _
  rw [RawInput,← a,← b] at h
  exact take_ratio (H := m) (Nat.mul_pos (by decide) (corr_pos _ _ _))
    (Nat.mul_pos (by decide) (corr_pos _ _ _)) (uniform (sum_limit h.1)) (uniform (sum_limit h.2))
      (fun _ hy => main_terms hm hy)

theorem reduced_from_box {m q r : Nat} (h : BoxInput m q r) :
    Tends (count (Band.reduced m q r) (Boxes.F m)) (count (Band.reduced m q r) (Second.F m))
      10 3 := by
  obtain ⟨a,b⟩ := integer_mean h
  apply take_ratio (H := 0) (by decide) (by decide) a b
  intro Y _
  unfold coeff
  simp only [Rat.div_def]
  grind

#print axioms take_ratio
#print axioms unrestricted
#print axioms reduced_from_box
example : corr 4 1 4 = 3 ∧ corr 4 2 4 = 4 := by decide +kernel
#print axioms corr_pos
#print axioms stable
#print axioms factor
#print axioms main_terms
end Egyptian.IntegerMean
