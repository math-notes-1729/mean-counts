import ThreeAxes

namespace Egyptian.Harmonic
open Egyptian.Enclosures
set_option maxHeartbeats 2200000

abbrev Count3 := Nat → Nat → Nat → Nat
def rect (A C D : Nat) (f : Count3) :=
  Intervals.S (fun a => Intervals.S (fun c => Intervals.S (f a c) D D) C C) A A

def sum3 (A C D : Nat) (f : Function3) :=
  mass A A fun a => mass C C fun c => mass D D (f a c)

def product (f : Function3) (a c d : Nat) := recp a * (recp c * (recp d * f a c d))
def lift (f : Count3) : Function3 := fun a c d => ↑(f a c d)

theorem cast_rect (A C D : Nat) (f : Count3) : sum3 A C D (lift f) = ↑(rect A C D f) := by
  unfold sum3 lift rect
  simp only [cast_sum]

theorem scalar (s H : Nat) (f : Nat → Rat) (z : Rat) :
    mass s H (fun x => z*f x) = z*mass s H f := Selberg.smul _ _ _

theorem sum_scale (A C D : Nat) (z : Rat) (f : Function3) :
    sum3 A C D (fun a c d => z*f a c d) = z * sum3 A C D f := by
  simp only [sum3,scalar]

theorem boxed (M A C D : Nat) (f : Function3) :
    box M A C D f = (↑M:Rat)^3 * sum3 A C D (product f) := by
  unfold box W weighted sum3 product
  have sw (s H : Nat) (z : Rat) (g : Nat → Rat) :
      mass s H (fun i => recp i * (z * g i)) = z * mass s H (fun i => recp i * g i) := by
    rw [← scalar]
    apply Selberg.congr
    intro i _
    grind
  simp only [sw,scalar]
  clear sw
  grind

def In (A a : Nat) := A ≤ a ∧ a < A+A

theorem sum_mono {A C D : Nat} {f g : Function3}
    (h : ∀ a c d, In A a → In C c → In D d → f a c d ≤ g a c d) :
    sum3 A C D f ≤ sum3 A C D g :=
  mass_mono fun a l r => mass_mono fun c u v => mass_mono fun d x y =>
    h a c d ⟨l,r⟩ ⟨u,v⟩ ⟨x,y⟩

theorem summed {A C D : Nat} {f : Count3} {g : Function3} {l u z : Rat}
    (h : ∀ a c d, In A a → In C c → In D d →
      l*product g a c d ≤ z*↑(f a c d) ∧ z*↑(f a c d) ≤ u*product g a c d) :
    l*sum3 A C D (product g) ≤ z*↑(rect A C D f) ∧
    z*↑(rect A C D f) ≤ u*sum3 A C D (product g) := by
  rw [← cast_rect,← sum_scale,← sum_scale,← sum_scale]
  exact ⟨sum_mono fun a c d i j t => (h a c d i j t).1,
    sum_mono fun a c d i j t => (h a c d i j t).2⟩

/-- Absorb interval rounding before summing over the three axes. -/
theorem aggregate {A C D M : Nat} {f : Count3} {g : Function3} {l u z : Rat}
    (pl : 0 ≤ l) (pu : 0 ≤ u) {k n : Nat} (p : 0 < M) (t : Table M g)
    (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (a : Long M k A) (c : Long M k C) (d : Long M k D)
    (h : ∀ i j r, In A i → In C j → In D r →
      l*product g i j r ≤ z*↑(f i j r) ∧ z*↑(f i j r) ≤ u*product g i j r) :
    l*(lower k n)^3*total M g ≤ (↑M:Rat)^3*z*↑(rect A C D f) ∧
    (↑M:Rat)^3*z*↑(rect A C D f) ≤ u*(upper k n)^3*total M g := by
  have b := uniform_box p t hk hn a c d
  rw [boxed] at b
  have x := Rat.mul_le_mul_of_nonneg_left b.1 pl
  have y := Rat.mul_le_mul_of_nonneg_left b.2 pu
  have q : 0 ≤ (↑M:Rat)^3 := Rat.pow_nonneg Rat.natCast_nonneg
  have w := summed h
  have m := Rat.mul_le_mul_of_nonneg_left w.1 q
  have n' := Rat.mul_le_mul_of_nonneg_left w.2 q
  grind

/-- Convert the unscaled rectangular row inequality by exact cancellation. -/
theorem multiply {m M a c d F R : Nat} (pa : 0 < a) (pc : 0 < c) (pd : 0 < d)
    {l u : Rat}
    (h : l*↑R ≤ ↑(m*a*c*d*M*F) ∧ (↑(m*a*c*d*M*F):Rat) ≤ u*↑R) :
    l*(recp a*(recp c*(recp d*↑R))) ≤ (↑m:Rat)*↑M*↑F ∧
    (↑m:Rat)*↑M*↑F ≤ u*(recp a*(recp c*(recp d*↑R))) := by
  have cancel (x y : Rat) (b : x ≤ ((↑a:Rat)*↑c*↑d)*y) :
      recp a*(recp c*(recp d*x)) ≤ y := by
    apply Rat.le_of_mul_le_mul_left _ (natpos pa)
    rw [← Rat.mul_assoc,Rat.mul_comm _ (recp a),inverse a pa,Rat.one_mul]
    apply Rat.le_of_mul_le_mul_left _ (natpos pc)
    rw [← Rat.mul_assoc,Rat.mul_comm _ (recp c),inverse c pc,Rat.one_mul]
    apply Rat.le_of_mul_le_mul_left _ (natpos pd)
    rw [← Rat.mul_assoc,Rat.mul_comm _ (recp d),inverse d pd,Rat.one_mul]
    grind
  simp only [Rat.natCast_mul] at h
  have p := cancel (l*↑R) ((↑m:Rat)*↑M*↑F) (by grind)
  have q := cancel (-(u*↑R)) (-((↑m:Rat)*↑M*↑F)) (by grind)
  grind

#print axioms cast_rect
#print axioms boxed
#print axioms aggregate
#print axioms multiply
end Egyptian.Harmonic
