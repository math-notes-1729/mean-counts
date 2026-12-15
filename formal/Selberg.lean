import Std

/-! Selberg's finite quadratic form over a finite divisor system.
Indicators are rational. Neither a sieve dimension estimate nor an
error bound for prime counts is used. -/
namespace Egyptian.Selberg
set_option maxHeartbeats 1200000

def S (l : List Nat) (f : Nat → Rat) := (l.map f).sum

@[simp] theorem nil (f : Nat → Rat) : S [] f = 0 := rfl
@[simp] theorem cons (x : Nat) (l : List Nat) (f : Nat → Rat) :
    S (x::l) f = f x + S l f := by simp [S]

theorem congr {l : List Nat} {f g : Nat → Rat}
    (h : ∀ a ∈ l, f a = g a) : S l f = S l g := by
  unfold S
  rw [List.map_inj_left.mpr h]

theorem add (l : List Nat) (f g : Nat → Rat) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l with
  | nil => rw [nil,nil,nil,Rat.zero_add]
  | cons i l ih => rw [cons,cons,cons,ih]; grind

theorem smul (l : List Nat) (c : Rat) (f : Nat → Rat) :
    S l (fun i => c * f i) = c * S l f := by
  induction l with
  | nil => simp
  | cons i l ih => rw [cons,cons,ih,Rat.mul_add]

theorem zero (l : List Nat) : S l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [cons,ih,Rat.zero_add]

theorem commute (l r : List Nat) (f : Nat → Nat → Rat) :
    S l (fun i => S r (f i)) = S r (fun j => S l (fun i => f i j)) := by
  induction l with
  | nil => simp [zero]
  | cons x l ih =>
    rw [cons,ih]
    simp only [cons,add]

theorem diagonal {l : List Nat} (nd : l.Nodup) (d : Nat) (hd : d ∈ l) (a : Rat) :
    S l (fun j => if d=j then a else 0) = a := by
  induction l with
  | nil => simp at hd
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp nd
    rw [cons]
    by_cases h : d=j
    · subst j
      have e := congr (l := l) (f := fun i => if d=i then a else 0)
        (g := fun _ => 0) (by intro i hi; have : d ≠ i := by intro e; subst i; contradiction
                              simp [this])
      rw [e,zero,ite_eq_left rfl,Rat.add_zero]
    · rw [ite_eq_right h,Rat.zero_add,ih hl ((List.mem_cons.mp hd).resolve_left h)]

def I (d n : Nat) : Rat := if d ∣ n then 1 else 0
def tail (l : List Nat) (b : Nat → Rat) (d : Nat) := S l fun i => I d i * b i

/-- In a squarefree divisor family this is ordinary interval Möbius
cancellation. The support must contain all divisors of each member. -/
def Cancel (l : List Nat) (mu : Nat → Rat) : Prop :=
  ∀ d ∈ l, ∀ j ∈ l,
    S l (fun i => I d i * mu i * I i j) = if d=j then mu d else 0

theorem invert {l : List Nat} (nd : l.Nodup) {mu : Nat → Rat} (h : Cancel l mu)
    (b : Nat → Rat) (d : Nat) (hd : d ∈ l) :
    S l (fun i => I d i * mu i * tail l b i) = mu d * b d := by
  calc
    _ = S l (fun i => S l (fun j => I d i * mu i * (I i j*b j))) := by
      simp only [smul,tail]
    _ = S l (fun j => S l (fun i => I d i * mu i * (I i j*b j))) :=
      commute l l (fun i j => I d i * mu i * (I i j*b j))
    _ = S l (fun j => if d=j then mu d*b d else 0) := by
      apply congr
      intro j hj
      rw [show S l (fun i => I d i * mu i * (I i j*b j)) =
          b j * S l (fun i => I d i * mu i * I i j) from by
            rw [← smul]; apply congr; intros; grind, h d hd j hj]
      by_cases e : d=j
      · subst j; rw [ite_eq_left rfl, ite_eq_left rfl,Rat.mul_comm]
      · rw [ite_eq_right e,ite_eq_right e,Rat.mul_zero]
    _ = _ := diagonal nd d hd _

def coeff (l : List Nat) (mu b g : Nat → Rat) (i : Nat) :=
  mu i * tail l b i / (S l b * g i)
def transform (l : List Nat) (w g : Nat → Rat) (d : Nat) :=
  S l (fun i => I d i * (w i * g i))

theorem transformed {l : List Nat} (nd : l.Nodup) {mu : Nat → Rat}
    (h : Cancel l mu) (b g : Nat → Rat) (hg : ∀ i ∈ l, g i ≠ 0)
    (G : S l b ≠ 0) (d : Nat) (hd : d ∈ l) :
    S l b * transform l (coeff l mu b g) g d = mu d*b d := by
  rw [transform,← smul, ← invert nd h b d hd]
  apply congr
  intro i hi
  have nz : S l b * g i ≠ 0 := by
    intro e
    have v := congrArg (fun a => a * (g i)⁻¹) e
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (hg i hi), Rat.mul_one,Rat.zero_mul] at v
    contradiction
  have a : coeff l mu b g i * (S l b * g i) = mu i * tail l b i :=
    Rat.div_mul_cancel nz
  calc
    _ = I d i * (coeff l mu b g i * (S l b * g i)) := by grind
    _ = _ := by rw [a]; grind

theorem normalized (l : List Nat) (mu b g : Nat → Rat)
    (m1 : mu 1 = 1) (g1 : g 1 = 1) (G : S l b ≠ 0) :
    coeff l mu b g 1 = 1 := by
  have h : tail l b 1 = S l b := by
    unfold tail
    apply congr
    intro a _
    simp [I]
  rw [coeff,h,m1,g1,Rat.one_mul,Rat.mul_one,Rat.div_def,Rat.mul_inv_cancel _ G]

def gram (l : List Nat) (b g : Nat → Rat) (i j : Nat) :=
  g i*g j*S l (fun d => (b d)⁻¹*(I d i*I d j))

def form (l : List Nat) (w : Nat → Rat) (k : Nat → Nat → Rat) :=
  S l (fun i => S l (fun j => w i*w j*k i j))

theorem diagonalize (l : List Nat) (b g w : Nat → Rat) :
    form l w (gram l b g) =
      S l (fun d => (b d)⁻¹ * (transform l w g d * transform l w g d)) := by
  let F := fun i j d => (b d)⁻¹*((I d i*(w i*g i))*(I d j*(w j*g j)))
  calc
    _ = S l (fun i => S l (fun j => S l (F i j))) := by
      apply congr
      intro i _
      apply congr
      intro j _
      rw [gram, ← smul, ← smul]
      apply congr
      intro d _
      unfold F
      grind
    _ = S l (fun i => S l (fun d => S l (fun j => F i j d))) := by
      apply congr
      intro i _
      exact commute l l (F i)
    _ = S l (fun d => S l (fun i => S l (fun j => F i j d))) :=
      commute l l (fun i d => S l (fun j => F i j d))
    _ = _ := by
      apply congr
      intro d _
      let f := fun i => I d i*(w i*g i)
      change S l (fun i => S l (fun j => (b d)⁻¹*(f i*f j))) =
        (b d)⁻¹*(S l f*S l f)
      simp only [smul]
      rw [show S l (fun i => f i * S l f) = S l f * S l f from by
        calc
          _ = S l (fun i => S l f*f i) := congr fun _ _ => Rat.mul_comm _ _
          _ = _ := smul _ _ _]

theorem selberg {l : List Nat} (nd : l.Nodup) {mu : Nat → Rat}
    (h : Cancel l mu) (sign : ∀ i ∈ l, mu i*mu i = 1)
    (b g : Nat → Rat) (hb : ∀ i ∈ l, b i ≠ 0) (hg : ∀ i ∈ l, g i ≠ 0)
    (G : S l b ≠ 0) (k : Nat → Nat → Rat)
    (factor : ∀ i ∈ l, ∀ j ∈ l, k i j = gram l b g i j) :
    form l (coeff l mu b g) k = (S l b)⁻¹ := by
  let w := coeff l mu b g
  have ef : form l w k = form l w (gram l b g) := by
    apply congr
    intro i hi
    apply congr
    intro j hj
    rw [factor i hi j hj]
  change form l w k = _
  rw [ef,diagonalize]
  calc
    _ = S l (fun d => ((S l b)⁻¹ * (S l b)⁻¹) * b d) := by
      apply congr
      intro d hd
      have a : transform l w g d = (S l b)⁻¹ * (mu d*b d) := by
        rw [← transformed nd h b g hg G d hd, ← Rat.mul_assoc, Rat.inv_mul_cancel _ G,
          Rat.one_mul]
      rw [a]
      calc
        _ = ((S l b)⁻¹ * (S l b)⁻¹) * ((mu d*mu d) * ((b d)⁻¹*b d) * b d) := by grind
        _ = _ := by rw [sign _ hd,Rat.inv_mul_cancel _ (hb _ hd),Rat.one_mul,Rat.one_mul]
    _ = _ := by rw [smul,Rat.mul_assoc,Rat.inv_mul_cancel _ G,Rat.mul_one]

#print axioms invert
#print axioms normalized
#print axioms transformed
#print axioms diagonalize
#print axioms selberg
end Egyptian.Selberg
