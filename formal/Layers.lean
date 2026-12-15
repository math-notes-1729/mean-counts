import Gap

/-!
Section 8, finite calculation from the piecewise cubic volume table.
The logarithms of primes are formal inputs. The identities use no
approximation to these inputs. No claim of a measure or calculus proof.
-/
namespace Egyptian.Layers

open Egyptian.Enclosures
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- Labels for zero and reciprocals of positive integers.
    For a positive endpoint the list must multiply to its denominator. -/
structure Knot where
  den : Nat
  factors : List Nat
  deriving DecidableEq, Repr

def Knot.x (k : Knot) : Rat := if k.den = 0 then 0 else 1 / (k.den : Rat)

def isPrime (n : Nat) : Bool :=
  decide (1 < n) && (List.range n).all (fun i => decide (i ≤ 1 ∨ n % i ≠ 0))

theorem isPrime_sound {n : Nat} (h : isPrime n = true) :
    1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n := by
  simp only [isPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  obtain ⟨hn,h⟩ := h
  refine ⟨hn,?_⟩
  intro d hd
  have pos : 0 < n := by omega
  have dpos := Nat.pos_of_dvd_of_pos hd pos
  have dle := Nat.le_of_dvd pos hd
  by_cases e : d = n
  · exact .inr e
  · have ht := (h d (by omega)).resolve_right (fun b => b (Nat.mod_eq_zero_of_dvd hd))
    exact .inl (by omega)

def Knot.valid (k : Knot) : Bool :=
  if k.den = 0 then decide (k.factors = [])
  else decide (k.factors.prod = k.den) && k.factors.all isPrime

def origin : Knot := ⟨0,[]⟩
def half : Knot := ⟨2,[2]⟩

structure Cubic where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving Repr

def Cubic.val (p : Cubic) (r : Rat) : Rat := p.a + r*(p.b + r*(p.c + r*p.d))
def Cubic.der (p : Cubic) (r : Rat) : Rat := p.b + 2*p.c*r + 3*p.d*r^2
def Cubic.mid (p : Cubic) (l r : Rat) : Rat := p.b + p.c*(l+r) + 3*p.d*l*r

/-- The middle Bernstein coefficient plus the endpoints control the derivative. -/
theorem derivative_basis (p : Cubic) (l r t : Rat) :
    p.der ((1-t)*l+t*r) =
    (1-t)^2*p.der l + 2*t*(1-t)*p.mid l r + t^2*p.der r := by
  unfold Cubic.der Cubic.mid
  grind

theorem derivative_nonneg (p : Cubic) (l r t : Rat)
    (ha : 0 ≤ p.der l) (hb : 0 ≤ p.mid l r) (hc : 0 ≤ p.der r)
    (h : 0 ≤ t) (k : t ≤ 1) : 0 ≤ p.der ((1-t)*l+t*r) := by
  rw [derivative_basis]
  have g : 0 ≤ 1-t := by grind
  have h2 : 0 ≤ (2 : Rat) := by decide
  have sq : ∀ r : Rat, r^2 = r*r := by intro r; grind
  simp only [sq]
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg g g) ha)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg h2 h) g) hb))
      (Rat.mul_nonneg (Rat.mul_nonneg h h) hc)

structure Piece where
  lo : Knot
  hi : Knot
  p : Cubic
  deriving Repr

/-- Coefficients in ascending order. The knots include their factorizations. -/
def tableI : List Piece :=
  [⟨origin,⟨20,[2,2,5]⟩,⟨0,0,14/3,-175/9⟩⟩,
   ⟨⟨20,[2,2,5]⟩,⟨19,[19]⟩,⟨-1/108,5/9,-58/9,1475/27⟩⟩,
   ⟨⟨19,[19]⟩,⟨17,[17]⟩,⟨1/648,-13/216,1135/216,-12613/648⟩⟩,
   ⟨⟨17,[17]⟩,⟨16,[2,2,2,2]⟩,⟨5/81,-169/54,6203/108,-51055/162⟩⟩,
   ⟨⟨16,[2,2,2,2]⟩,⟨14,[2,7]⟩,⟨-1/162,7/54,571/108,-5999/162⟩⟩,
   ⟨⟨14,[2,7]⟩,⟨13,[13]⟩,⟨-8/81,217/54,-5309/108,35161/162⟩⟩,
   ⟨⟨13,[13]⟩,⟨3,[3]⟩,⟨0,1/6,11/12,1/18⟩⟩,
   ⟨⟨3,[3]⟩,half,⟨13/72,-35/24,139/24,-347/72⟩⟩]

def tableII : List Piece :=
  [⟨origin,⟨5,[5]⟩,⟨0,0,0,0⟩⟩,
   ⟨⟨5,[5]⟩,⟨4,[2,2]⟩,⟨-1/24,5/8,-25/8,125/24⟩⟩,
   ⟨⟨4,[2,2]⟩,⟨3,[3]⟩,⟨0,1/8,-9/8,61/24⟩⟩,
   ⟨⟨3,[3]⟩,half,⟨1/4,-17/8,45/8,-101/24⟩⟩]

def Piece.ok (s : Piece) : Bool :=
  s.lo.valid && s.hi.valid &&
  decide (0 ≤ s.lo.x ∧ s.lo.x < s.hi.x ∧ s.hi.x ≤ 1/2) &&
  decide (s.lo.den = 0 → s.p.a = 0 ∧ s.p.b = 0) &&
  decide (0 ≤ s.p.der s.lo.x ∧ 0 ≤ s.p.mid s.lo.x s.hi.x ∧ 0 ≤ s.p.der s.hi.x)

/-- Equality of both P and P' at all interior knots, and the right limit at 1/2. -/
def joined (mass : Rat) : Knot → Rat → Rat → List Piece → Bool
  | left, value, _, [] => decide (left = half ∧ value = mass)
  | left, value, slope, z::zs =>
    decide (z.lo = left ∧ z.p.val z.lo.x = value ∧ z.p.der z.lo.x = slope) &&
    joined mass z.hi (z.p.val z.hi.x) (z.p.der z.hi.x) zs

theorem knotsI : tableI.length = 8 ∧ tableI.all Piece.ok = true ∧
    joined (19/64) origin 0 0 tableI = true ∧
    (5/12 - 19/64 : Rat) = 23/192 := by decide +kernel

theorem knotsII : tableII.length = 4 ∧ tableII.all Piece.ok = true ∧
    joined (13/192) origin 0 0 tableII = true ∧
    (1/8 - 13/192 : Rat) = 11/192 := by decide +kernel

#print axioms knotsI
#print axioms knotsII

theorem derivative_tables (s : Piece) (hs : s ∈ tableI ∨ s ∈ tableII)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ s.p.der ((1-t)*s.lo.x+t*s.hi.x) := by
  have h : s.ok = true := hs.elim (List.all_eq_true.mp knotsI.2.1 s)
     (List.all_eq_true.mp knotsII.2.1 s)
  simp only [Piece.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact derivative_nonneg _ _ _ _ h.2.1 h.2.2.1 h.2.2.2 ht hu

/-- With log inputs L(p), the value at 1/n is minus their sum over
    prime factors with multiplicity. No log is taken at the origin. -/
def Knot.log (L : Nat → Rat) (k : Knot) : Rat := -(k.factors.map L).sum

theorem log_factors (L : Nat → Rat) (h1 : L 1 = 0)
    (hm : ∀ a b, 0 < a → 0 < b → L (a*b) = L a + L b)
    {k : Knot} (hv : k.valid = true) (hn : k.den ≠ 0) :
    k.log L = -L k.den ∧ (∀ p ∈ k.factors, 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p) := by
  simp only [Knot.valid,hn,ite_false,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at hv
  have aux : ∀ w : List Nat, (∀ p ∈ w, isPrime p = true) →
      0 < w.prod ∧ (w.map L).sum = L w.prod := by
    intro w
    induction w with
    | nil => simp [h1]
    | cons a w ih =>
      intro h
      have ha : 0 < a := Nat.lt_trans (by decide) (isPrime_sound
        (h a List.mem_cons_self)).1
      obtain ⟨hp,e⟩ := ih (fun p t => h p (List.mem_cons_of_mem _ t))
      rw [List.prod_cons,List.map_cons,List.sum_cons,e,hm a w.prod ha hp]
      exact ⟨Nat.mul_pos ha hp,rfl⟩
  refine ⟨?_,fun p hp => isPrime_sound (hv.2 p hp)⟩
  unfold Knot.log
  rw [(aux k.factors hv.2).2,hv.1]

/-- Formal antiderivatives of 2 P'(r)/r and 2 P(r)/r^2, respectively.
    The additive constant 2b in the first enforces the exact boundary
    identity F - G = 2P/r. At zero we take the regular limits. -/
def stieltjes (p : Cubic) (r l : Rat) : Rat := 2*p.b + 2*p.b*l + 4*p.c*r + 3*p.d*r^2
def layer (p : Cubic) (r l : Rat) : Rat := -2*p.a/r + 2*p.b*l + 2*p.c*r + p.d*r^2

theorem by_parts (p : Cubic) (r l : Rat) (hr : r ≠ 0) :
    r*(stieltjes p r l - layer p r l) = 2*p.val r := by
  unfold stieltjes layer Cubic.val
  have e : ∀ z : Rat, r*(2*p.b + 2*p.b*l + 4*p.c*r + 3*p.d*r^2 -
      (z + 2*p.b*l + 2*p.c*r + p.d*r^2)) =
      2*(p.a + r*(p.b + r*(p.c + r*p.d))) - (z*r+2*p.a) := by
    intro z
    grind
  rw [e, Rat.div_mul_cancel hr]
  grind

theorem zero_regular (p : Cubic) (ha : p.a = 0) (hb : p.b = 0) (r l : Rat) :
    p.val r = r^2*(p.c+r*p.d) ∧
    stieltjes p r l = r*(4*p.c+3*p.d*r) ∧
    layer p r l = r*(2*p.c+p.d*r) := by
  unfold Cubic.val stieltjes layer
  rw [ha,hb]
  simp only [Rat.div_def,Rat.mul_zero,Rat.zero_mul]
  grind

def endpoint (F : Cubic → Rat → Rat → Rat) (L : Nat → Rat) (p : Cubic) (k : Knot) : Rat :=
  if k.den = 0 then 0 else F p k.x (k.log L)

def differences (F : Cubic → Rat → Rat → Rat) (L : Nat → Rat) : List Piece → Rat
  | [] => 0
  | s::ss => (endpoint F L s.p s.hi - endpoint F L s.p s.lo) + differences F L ss

/-- Contribution from the volume outside the remaining region has weight 1. -/
def evalI (L : Nat → Rat) : Rat := 5/12 - 19/64 + differences stieltjes L tableI
def evalII (L : Nat → Rat) : Rat := 1/8 - 13/192 + differences stieltjes L tableII

theorem integralII (L : Nat → Rat) :
    evalII L = areaII (L 2) (L 3) (L 5) := by
  simp only [evalII,tableII,differences,endpoint,Knot.x,Knot.log,stieltjes,origin,half,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.natCast_ofNat,areaII]
  grind

#print axioms derivative_tables
#print axioms log_factors
#print axioms by_parts
#print axioms zero_regular
#print axioms integralII

theorem integralI (L : Nat → Rat) :
    evalI L = areaI (L 2) (L 3) (L 5) (L 7) (L 13) (L 17) (L 19) := by
  simp only [evalI,tableI,differences,endpoint,Knot.x,Knot.log,stieltjes,origin,half,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.natCast_ofNat,areaI]
  grind

theorem cumulativeI (L : Nat → Rat) :
    5/12 - 19/64 + 4*(19/64) + differences layer L tableI = evalI L := by
  rw [integralI]
  simp only [tableI,differences,endpoint,Knot.x,Knot.log,layer,origin,half,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.natCast_ofNat,areaI]
  grind

theorem cumulativeII (L : Nat → Rat) :
    1/8 - 13/192 + 4*(13/192) + differences layer L tableII = evalII L := by
  rw [integralII]
  simp only [tableII,differences,endpoint,Knot.x,Knot.log,layer,origin,half,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.natCast_ofNat,areaII]
  grind

#print axioms integralI
#print axioms cumulativeI
#print axioms cumulativeII

/-- The five formal basis functions 1/r, 1, log r, r, r^2 are encoded
    in this order. Derivative coefficients are cleared by multiplying by r^2. -/
structure Primitive where
  inv : Rat
  constant : Rat
  logarithm : Rat
  linear : Rat
  quadratic : Rat

def Primitive.val (f : Primitive) (r l : Rat) : Rat :=
  f.inv/r + f.constant + f.logarithm*l + f.linear*r + f.quadratic*r^2

def Primitive.clearedDerivative (f : Primitive) (r : Rat) : Rat :=
  -f.inv + f.logarithm*r + f.linear*r^2 + 2*f.quadratic*r^3

def first (p : Cubic) : Primitive := ⟨0,2*p.b,2*p.b,4*p.c,3*p.d⟩
def second (p : Cubic) : Primitive := ⟨-2*p.a,0,2*p.b,2*p.c,p.d⟩

theorem formal_derivatives (p : Cubic) (r l : Rat) :
    (first p).val r l = stieltjes p r l ∧
    (second p).val r l = layer p r l ∧
    (first p).clearedDerivative r = 2*r*p.der r ∧
    (second p).clearedDerivative r = 2*p.val r := by
  simp only [first,second,Primitive.val,Primitive.clearedDerivative,stieltjes,layer,
    Cubic.der,Cubic.val,Rat.div_def,Rat.zero_mul]
  grind

def sumApprox (n : Nat) : Rat :=
  let L := fun p : Nat => logApprox (p : Rat) n
  evalI L + evalII L

/-- Equality of the sequences, not just their limits. -/
theorem sameSequence : sumApprox = areaApprox := by
  funext n
  simp only [sumApprox,integralI,integralII,Rat.natCast_ofNat,areaApprox,areas]

theorem table_gap (i j : Nat) (hi : 128 ≤ i) (hj : 2048 ≤ j) :
    9*sumApprox i + 1/10000000 ≤ (3976484/1000000)*(7*cubic j) := by
  rw [sameSequence]
  exact separated _ _ hi hj

theorem table_coefficient :
    CauchyQ sumApprox ∧ CauchyQ cubic ∧
    StrictBelow (fun _ => 0) cubic ∧
    StrictBelow (fun i => 9*sumApprox i) (fun j => (3976484/1000000)*(7*cubic j)) := by
  rw [sameSequence]
  exact coefficient

#print axioms isPrime_sound
#print axioms formal_derivatives
#print axioms sameSequence
#print axioms table_gap
#print axioms table_coefficient

/-- The Type I exclusion v+gamma>4r is the open band without
    the closed central strip. In the volume computation, linear
    boundary planes may then be ignored. -/
theorem band_test (a d z g r : Rat) :
    let t := min z (2*a+d-z)
    let v := min (min (a+d/2-t) (a-d/2)) (min (d/2) (t-d/2))
    let w := 4*r-g
    let u := z-a-d/2
    v+g > 4*r ↔
      (a-d/2 > w ∧ d/2 > w ∧ z-d/2 > w ∧ 2*a+d-z-d/2 > w) ∧
      ¬ (-w ≤ u ∧ u ≤ w) := by
  dsimp only
  have mm : ∀ x y t : Rat, min x y > t ↔ x > t ∧ y > t := by
    intro x y t
    rw [show min x y = (if x ≤ y then x else y) by rfl]
    split <;> grind
  have tt : min z (2*a+d-z) = (if z ≤ 2*a+d-z then z else 2*a+d-z) := rfl
  rw [show ∀ x : Rat, x + g > 4*r ↔ x > 4*r-g by intro x; grind]
  simp only [mm,tt]
  split <;> grind

theorem no_cut_at_half (a d g z : Rat) (ha : 0 ≤ a) (hd : 0 ≤ d) (e : a+d+g = 1) :
    let t := min z (2*a+d-z)
    let v := min (min (a+d/2-t) (a-d/2)) (min (d/2) (t-d/2))
    v+g ≤ 1 := by
  dsimp only
  have elem : ∀ x y : Rat, min x y ≤ x ∧ min x y ≤ y := by
    intro x y
    rw [show min x y = (if x ≤ y then x else y) by rfl]
    split <;> grind
  have v := (elem (min (a+d/2 - min z (2*a+d-z)) (a-d/2))
    (min (d/2) (min z (2*a+d-z)-d/2))).2
  have v' := (elem (d/2) (min z (2*a+d-z)-d/2)).1
  grind

#print axioms band_test
#print axioms no_cut_at_half

/-- A polynomial on a fixed slab pulled back by its affine parametrization. -/
def Cubic.onSlab (p : Cubic) (l h : Rat) : Cubic :=
  ⟨p.val l, (h-l)*p.der l, (h-l)^2*(p.c + 3*p.d*l), (h-l)^3*p.d⟩

theorem affine_cubic (p : Cubic) (l h t : Rat) :
    (p.onSlab l h).val t = p.val (l + (h-l)*t) := by
  unfold Cubic.onSlab Cubic.der Cubic.val
  grind

theorem four_nodes (p q : Cubic)
    (e₁ : p.val (1/5) = q.val (1/5))
    (e₂ : p.val (2/5) = q.val (2/5))
    (e₃ : p.val (3/5) = q.val (3/5))
    (e₄ : p.val (4/5) = q.val (4/5)) : p = q := by
  cases p
  cases q
  simp only [Cubic.val] at *
  grind

/-- The four strict interior test points used in check_layers.py suffice
    on any slab on which both candidate volumes are polynomials of degree ≤ 3. -/
theorem slab_identity (p q : Cubic) (l h : Rat)
    (e₁ : p.val (l+(h-l)*(1/5)) = q.val (l+(h-l)*(1/5)))
    (e₂ : p.val (l+(h-l)*(2/5)) = q.val (l+(h-l)*(2/5)))
    (e₃ : p.val (l+(h-l)*(3/5)) = q.val (l+(h-l)*(3/5)))
    (e₄ : p.val (l+(h-l)*(4/5)) = q.val (l+(h-l)*(4/5))) (t : Rat) :
    p.val (l+(h-l)*t) = q.val (l+(h-l)*t) := by
  simp only [← affine_cubic] at e₁ e₂ e₃ e₄ ⊢
  rw [four_nodes _ _ e₁ e₂ e₃ e₄]

#print axioms slab_identity
end Egyptian.Layers
