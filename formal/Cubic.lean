import SignedBezout

set_option warningAsError true

/-!
Integer frequency algebra and prime-power congruences for short columns.
Binary forms use coefficients in descending powers of the first variable.
In particular the middle coefficient of a quadratic multiplies s*t, not 2*s*t.
-/
namespace Egyptian.ShortColumns

open Egyptian.SignedBezout (bezout)

structure Col where
  a : Int
  b : Int
  deriving DecidableEq

def Primitive (y : Col) : Prop := Int.gcd y.a y.b = 1
def perp (y : Col) : Col := ⟨-y.b,y.a⟩
def det (y z : Col) : Int := y.a*z.b-y.b*z.a
def lin (y x : Col) : Int := y.a*x.a+y.b*x.b
def move (z y : Col) (k : Int) : Col := ⟨z.a+y.a*k,z.b+y.b*k⟩

structure Quad where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def quad (m : Quad) (x : Col) : Int := m.a*x.a^2+m.b*x.a*x.b+m.c*x.b^2
def times (y i : Col) : Quad := ⟨y.a*i.a,y.a*i.b+y.b*i.a,y.b*i.b⟩
def plus (m n : Quad) : Quad := ⟨m.a+n.a,m.b+n.b,m.c+n.c⟩
def diff (m n : Quad) : Quad := ⟨m.a-n.a,m.b-n.b,m.c-n.c⟩

theorem product_eval (y i x : Col) : quad (times y i) x = lin y x * lin i x := by
  simp only [quad,times,lin]
  grind

private theorem coefficients {y : Col} (hy : Primitive y) :
    ∃ s t : Int, y.a*s+y.b*t=1 := by
  obtain ⟨s,t,h⟩ := bezout y.a y.b
  unfold Primitive at hy
  rw [hy] at h
  exact ⟨s,t,h⟩

private theorem nonzero {y : Col} (hy : Primitive y) : y.a ≠ 0 ∨ y.b ≠ 0 := by
  obtain ⟨s,t,h⟩ := coefficients hy
  grind

theorem times_injective {y : Col} (hy : Primitive y) : Function.Injective (times y) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ eq
  simp only [times,Quad.mk.injEq,Col.mk.injEq] at eq ⊢
  rcases nonzero hy with ha|hb
  · have h := Int.eq_of_mul_eq_mul_left ha eq.1
    exact ⟨h,Int.eq_of_mul_eq_mul_left ha (by grind)⟩
  · have h := Int.eq_of_mul_eq_mul_left hb eq.2.2
    exact ⟨Int.eq_of_mul_eq_mul_left hb (by grind),h⟩

/-- Integral factorization, including primitive columns on the axes. -/
theorem aligned_iff {y : Col} (hy : Primitive y) (m : Quad) :
    quad m (perp y)=0 ↔ ∃ i : Col, m=times y i := by
  constructor
  · intro zero
    obtain ⟨s,t,hs⟩ := coefficients hy
    let D := m.a*s^2+m.b*s*t+m.c*t^2
    let i : Col := ⟨(y.a*s+y.b*t)*(2*m.a*s+m.b*t)-y.a*D,
      (y.a*s+y.b*t)*(m.b*s+2*m.c*t)-y.b*D⟩
    have h : times y i =
        ⟨(y.a*s+y.b*t)^2*m.a-t^2*quad m (perp y),
         (y.a*s+y.b*t)^2*m.b+2*s*t*quad m (perp y),
         (y.a*s+y.b*t)^2*m.c-s^2*quad m (perp y)⟩ := by
      clear hs zero
      simp only [i,D,times,quad,perp,Quad.mk.injEq]
      grind
    refine ⟨i,?_⟩
    rw [h,hs,zero]
    simp
  · rintro ⟨i,rfl⟩
    rw [product_eval]
    have h : lin y (perp y)=0 := by simp only [lin,perp]; grind
    rw [h,Int.zero_mul]

/-- All quadratics with one prescribed perpendicular value. -/
theorem quadratic_fibre {y : Col} (hy : Primitive y) (m m' : Quad) :
    quad m' (perp y)=quad m (perp y) ↔
      ∃ i : Col, m'=plus m (times y i) := by
  have split : quad (diff m' m) (perp y)=quad m' (perp y)-quad m (perp y) := by
    simp only [quad,diff]
    grind
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (aligned_iff hy (diff m' m)).mp (by rw [split,h]; omega)
    refine ⟨i,?_⟩
    rw [← hi]
    cases m'
    simp only [plus,diff,Quad.mk.injEq]
    omega
  · rintro ⟨i,rfl⟩
    have he := (aligned_iff hy (times y i)).mpr ⟨i,rfl⟩
    have hs : diff (plus m (times y i)) m = times y i := by
      simp only [diff,plus,times,Quad.mk.injEq]
      omega
    rw [hs,he] at split
    omega

/-- At fixed determinant the other column moves by integer multiples of y. -/
theorem determinant_fibre {y : Col} (hy : Primitive y) (z z' : Col) :
    det y z'=det y z ↔ ∃ k : Int, z'=move z y k := by
  obtain ⟨s,t,hs⟩ := coefficients hy
  cases z'
  simp only [det,move,Col.mk.injEq]
  constructor
  · intro h
    rename_i a b
    refine ⟨s*(a-z.a)+t*(b-z.b),?_,?_⟩ <;> grind
  · rintro ⟨k,hk,hl⟩
    grind

structure Cubic where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def cubic (F : Cubic) (x : Col) : Int :=
  F.a*x.a^3+F.b*x.a^2*x.b+F.c*x.a*x.b^2+F.d*x.b^3

/-- F = X_y n - X_z m. -/
def form (y z : Col) (m n : Quad) : Cubic :=
  ⟨y.a*n.a-z.a*m.a, y.a*n.b+y.b*n.a-z.a*m.b-z.b*m.a,
   y.a*n.c+y.b*n.b-z.a*m.c-z.b*m.b, y.b*n.c-z.b*m.c⟩

theorem form_eval (y z : Col) (m n : Quad) (x : Col) :
    cubic (form y z m n) x = lin y x * quad n x - lin z x * quad m x := by
  simp only [cubic,form,lin,quad]
  grind

theorem perpendicular (y z : Col) (m n : Quad) :
    cubic (form y z m n) (perp y) = -det y z * quad m (perp y) ∧
    cubic (form y z m n) (perp z) = -det y z * quad n (perp z) := by
  rw [form_eval,form_eval]
  simp only [lin,perp,det]
  grind

theorem independent {y z : Col} {m : Quad}
    (hd : det y z ≠ 0) (hm : quad m (perp y) ≠ 0) (n : Quad) :
    cubic (form y z m n) (perp y) ≠ 0 ∧
    det y z ∣ cubic (form y z m n) (perp y) ∧
    form y z m n ≠ ⟨0,0,0,0⟩ := by
  have eq := (perpendicular y z m n).1
  have ne : cubic (form y z m n) (perp y) ≠ 0 := by
    rw [eq]
    exact Int.mul_ne_zero (Int.neg_ne_zero.mpr hd) hm
  refine ⟨ne,⟨-quad m (perp y),by rw [eq]; grind⟩,?_⟩
  intro h
  rw [h] at ne
  simp [cubic] at ne

theorem common_shift (y z i : Col) (m n : Quad) :
    form y z (plus m (times y i)) (plus n (times z i)) = form y z m n := by
  simp only [form,plus,times,Cubic.mk.injEq]
  grind

private theorem fixed_first {y : Col} (hy : Primitive y) (z : Col) (m : Quad) :
    Function.Injective (form y z m) := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  simp only [form,Cubic.mk.injEq,Quad.mk.injEq] at h ⊢
  rcases nonzero hy with ha|hb
  · have ea : a=u := Int.eq_of_mul_eq_mul_left ha (by omega)
    subst u
    have eb : b=v := Int.eq_of_mul_eq_mul_left ha (by omega)
    subst v
    exact ⟨rfl,rfl,Int.eq_of_mul_eq_mul_left ha (by omega)⟩
  · have ec : c=w := Int.eq_of_mul_eq_mul_left hb (by omega)
    subst w
    have eb : b=v := Int.eq_of_mul_eq_mul_left hb (by omega)
    subst v
    exact ⟨Int.eq_of_mul_eq_mul_left hb (by omega),rfl,rfl⟩

/-- Exact fibre for independent columns. Only y needs to be primitive. -/
theorem cubic_fibre {y z : Col} (hy : Primitive y) (hd : det y z ≠ 0)
    (m n m' n' : Quad) :
    form y z m' n' = form y z m n ↔
      ∃ i : Col, m'=plus m (times y i) ∧ n'=plus n (times z i) := by
  constructor
  · intro h
    have h' := (perpendicular y z m' n').1
    rw [h,(perpendicular y z m n).1] at h'
    have eq := Int.eq_of_mul_eq_mul_left (Int.neg_ne_zero.mpr hd) h'
    obtain ⟨i,hi⟩ := (quadratic_fibre hy m m').mp eq.symm
    subst m'
    refine ⟨i,rfl,?_⟩
    apply fixed_first hy z (plus m (times y i))
    rw [common_shift,h]
  · rintro ⟨i,rfl,rfl⟩
    exact common_shift _ _ _ _ _

theorem shift_unique {y : Col} (hy : Primitive y) (m : Quad) (i j : Col)
    (h : plus m (times y i)=plus m (times y j)) : i=j := by
  apply times_injective hy
  simp only [plus,times,Quad.mk.injEq] at h ⊢
  omega

/-- Divisibility of the four coefficients before dividing by the reduced modulus. -/
def multiple (l : Int) (G F : Cubic) : Prop :=
  F.a=l*G.a ∧ F.b=l*G.b ∧ F.c=l*G.c ∧ F.d=l*G.d

theorem form_reduced {y z : Col} {m n : Quad} {l : Int}
    (ha : l ∣ y.a-z.a) (hb : l ∣ y.b-z.b)
    (hm : l ∣ m.a-n.a) (hn : l ∣ m.b-n.b) (ho : l ∣ m.c-n.c) :
    ∃ G : Cubic, multiple l G (form y z m n) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv⟩ := hn
  obtain ⟨w,hw⟩ := ho
  refine ⟨form ⟨s,t⟩ z ⟨u,v,w⟩ n,?_⟩
  simp only [multiple,form]
  grind

/-- Derive the reduced column congruence directly from h*y = h*z mod l. -/
theorem reduce_modulus {l h v : Int} (hl : 0 < l) (d : l ∣ h*v) :
    (l / (Int.gcd h l : Int)) ∣ v := by
  obtain ⟨s,t,eq⟩ := bezout h l
  obtain ⟨r,hr⟩ := d
  obtain ⟨k,hk⟩ := Int.gcd_dvd_right h l
  have hg : (Int.gcd h l : Int) ≠ 0 := by
    intro zero
    rw [zero,Int.zero_mul] at hk
    omega
  rw [Int.ediv_eq_of_eq_mul_right hg hk]
  have hv : (Int.gcd h l : Int)*v=l*(s*r+t*v) := by
    rw [← eq]
    grind
  exact ⟨s*r+t*v,Int.eq_of_mul_eq_mul_left hg (by rw [hv,← Int.mul_assoc,← hk])⟩

theorem multiple_eval {l : Int} {G F : Cubic} (h : multiple l G F) (x : Col) :
    cubic F x = l*cubic G x := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold cubic
  rw [ha,hb,hc,hd]
  grind

/-- One reduced integral cubic works for every simultaneous frequency translate. -/
theorem reduced_cubic {y z : Col} {m n : Quad} {l h : Int}
    (hl : 0 < l) (ha : l ∣ h*(y.a-z.a)) (hb : l ∣ h*(y.b-z.b))
    (hm : l ∣ m.a-n.a) (hn : l ∣ m.b-n.b) (ho : l ∣ m.c-n.c)
    (hd : det y z ≠ 0) (hne : quad m (perp y) ≠ 0) :
    let k := l / (Int.gcd h l : Int)
    ∃ G : Cubic, cubic G (perp y) ≠ 0 ∧ det y z ∣ k*cubic G (perp y) ∧
      ∀ i : Col, multiple k G (form y z (plus m (times y i)) (plus n (times z i))) := by
  let k := l / (Int.gcd h l : Int)
  have hk : k ∣ l := by
    obtain ⟨j,ej⟩ := Int.gcd_dvd_right h l
    have hg : (Int.gcd h l : Int) ≠ 0 := by
      intro zero
      rw [zero,Int.zero_mul] at ej
      omega
    have ek : k=j := Int.ediv_eq_of_eq_mul_right hg ej
    rw [ek]
    exact ⟨_,ej.trans (Int.mul_comm _ _)⟩
  obtain ⟨G,eg⟩ := form_reduced (y:=y) (z:=z) (m:=m) (n:=n)
    (reduce_modulus hl ha) (reduce_modulus hl hb)
    (Int.dvd_trans hk hm) (Int.dvd_trans hk hn) (Int.dvd_trans hk ho)
  obtain ⟨nz,dv,_⟩ := independent hd hne n
  rw [multiple_eval eg] at nz dv
  refine ⟨G,?_,dv,?_⟩
  · intro zero
    rw [zero,Int.mul_zero] at nz
    exact nz rfl
  · intro i
    rw [common_shift]
    exact eg

/-- In univariate notation the coefficient order is constant first. -/
def poly (P : Cubic) (x : Int) : Int := P.a + P.b*x + P.c*x^2 + P.d*x^3
def slice (G : Cubic) (u : Int) : Cubic := ⟨-G.a*u^3,G.b*u^2,-G.c*u,G.d⟩

theorem slice_eval (G : Cubic) (x u : Int) :
    poly (slice G u) x = cubic G (perp ⟨x,u⟩) := by
  simp only [slice,poly,cubic,perp]
  grind

def content (F : Cubic) : Nat :=
  Int.gcd (Int.gcd F.a F.b : Int) (Int.gcd F.c F.d : Int)

private theorem gcd_spec {x y : Int} {k : Nat} :
    k ∣ Int.gcd x y ↔ (k:Int) ∣ x ∧ (k:Int) ∣ y := by
  constructor
  · intro h
    have hd := Int.ofNat_dvd.mpr h
    exact ⟨Int.dvd_trans hd (Int.gcd_dvd_left x y),
      Int.dvd_trans hd (Int.gcd_dvd_right x y)⟩
  · exact fun h => Int.dvd_gcd h.1 h.2

theorem content_spec {F : Cubic} {k : Nat} :
    k ∣ content F ↔ (k:Int) ∣ F.a ∧ (k:Int) ∣ F.b ∧ (k:Int) ∣ F.c ∧ (k:Int) ∣ F.d := by
  unfold content
  rw [gcd_spec,Int.ofNat_dvd,Int.ofNat_dvd,gcd_spec,gcd_spec,and_assoc]

private theorem combine_dvd {x y d k : Int} (hx : d ∣ x*k) (hy : d ∣ y*k) :
    d ∣ (Int.gcd x y : Int)*k := by
  obtain ⟨s,t,e⟩ := bezout x y
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨s*u+t*v,by rw [← e]; grind⟩

/-- The content of the specialization divides content(G)*|u|^3. -/
theorem slice_content (G : Cubic) (u : Int) :
    content (slice G u) ∣ content G * u.natAbs^3 := by
  let d := content (slice G u)
  have h : d ∣ content (slice G u) := Nat.dvd_refl _
  obtain ⟨ha,hb,hc,hd⟩ := content_spec.mp h
  simp only [slice] at ha hb hc hd
  have a : (d:Int) ∣ G.a*u^3 := by
    obtain ⟨r,hr⟩ := ha
    exact ⟨-r,by grind⟩
  have b : (d:Int) ∣ G.b*u^3 := by
    obtain ⟨r,hr⟩ := hb
    exact ⟨r*u,by grind⟩
  have c : (d:Int) ∣ G.c*u^3 := by
    obtain ⟨r,hr⟩ := hc
    exact ⟨-r*u^2,by grind⟩
  have e : (d:Int) ∣ G.d*u^3 := Int.dvd_mul_of_dvd_left hd
  have last : (d:Int) ∣ (content G : Int)*u^3 :=
    combine_dvd (combine_dvd a b) (combine_dvd c e)
  have h' := Int.natAbs_dvd_natAbs.mpr last
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using h'

/-- Elementary primality, stated without a library-specific prime API. -/
def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ k : Nat, k ∣ p → k=1 ∨ k=p

private theorem prime_cancel {p : Nat} (hp : Prime p) {x y : Int}
    (hx : ¬(p:Int) ∣ x) (d : (p:Int) ∣ x*y) : (p:Int) ∣ y := by
  have h : Int.gcd x p ∣ p := Int.ofNat_dvd.mp (Int.gcd_dvd_right x p)
  have e : Int.gcd x p = 1 := by
    rcases hp.2 _ h with h₁|h₂
    · exact h₁
    · have hc := Int.gcd_dvd_left x p
      rw [h₂] at hc
      exact (hx hc).elim
  obtain ⟨s,t,hst⟩ := bezout x p
  rw [e] at hst
  obtain ⟨j,hj⟩ := d
  exact ⟨s*j+t*y,by grind⟩

private theorem pow_lower {p x : Int} {i j : Nat} (h : i ≤ j) (d : p^j ∣ x) :
    p^i ∣ x := by
  have hd : p^i ∣ p^j := ⟨p^(j-i), by rw [← Int.pow_add, Nat.add_sub_of_le h]⟩
  exact Int.dvd_trans hd d

private theorem prime_pow_cancel {p : Nat} (hp : Prime p) {x y : Int}
    (hx : ¬(p:Int) ∣ x) (b : Nat) (d : (p:Int)^b ∣ x*y) : (p:Int)^b ∣ y := by
  have pos : 1 < p := hp.1
  have nz : (p:Int) ≠ 0 := by omega
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    rw [Int.pow_succ,Int.mul_comm] at d ⊢
    have dy := prime_cancel hp hx (Int.dvd_trans (Int.dvd_mul_right _ _) d)
    obtain ⟨z,hz⟩ := dy
    obtain ⟨r,hr⟩ := d
    have dz : (p:Int)^b ∣ x*z := ⟨r,Int.eq_of_mul_eq_mul_left nz (by grind)⟩
    obtain ⟨k,hk⟩ := ih dz
    exact ⟨k,by grind⟩

/-- Dividing by a difference nonzero modulo p^(q+1) loses at most q powers. -/
theorem lose_at_most {p : Nat} (hp : Prime p) {x y : Int} {q k : Nat}
    (hx : ¬(p:Int)^(q+1) ∣ x) (h : (p:Int)^(q+k) ∣ x*y) :
    (p:Int)^k ∣ y := by
  have pos : 1 < p := hp.1
  have nz : (p:Int) ≠ 0 := by omega
  induction q generalizing x with
  | zero =>
    simp only [Nat.zero_add,Int.pow_one] at hx h
    exact prime_pow_cancel hp hx k h
  | succ q ih =>
    by_cases a : (p:Int) ∣ x
    · obtain ⟨u,hu⟩ := a
      have nd : ¬(p:Int)^(q+1) ∣ u := by
        rintro ⟨r,hr⟩
        apply hx
        refine ⟨r,?_⟩
        rw [Int.pow_succ]
        grind
      apply ih nd
      rw [show q.succ+k=(q+k)+1 by omega,Int.pow_succ] at h
      obtain ⟨v,hv⟩ := h
      exact ⟨v,Int.eq_of_mul_eq_mul_left nz (by grind)⟩
    · exact prime_pow_cancel hp a k (pow_lower (by omega) h)

/-- First and second divided differences, written as integral polynomials. -/
def d1 (P : Cubic) (x y : Int) : Int :=
  P.b+P.c*(x+y)+P.d*(x^2+x*y+y^2)
def d2 (P : Cubic) (x y z : Int) : Int :=
  P.c+P.d*(x+y+z)

private theorem first_level {P : Cubic} {p q : Nat} (hp : Prime p)
    {x y : Int} (hx : (p:Int)^(3*q+1) ∣ poly P x)
    (hy : (p:Int)^(3*q+1) ∣ poly P y)
    (diffxy : ¬ (p:Int)^(q+1) ∣ x-y) : (p:Int)^(2*q+1) ∣ d1 P x y := by
  apply lose_at_most hp diffxy
  rw [show q+(2*q+1)=3*q+1 by omega,
    show (x-y)*d1 P x y=poly P x-poly P y by unfold d1 poly; grind]
  exact Int.dvd_sub hx hy

private theorem second_level {P : Cubic} {p q : Nat} (hp : Prime p)
    {x y z : Int} (hy : (p:Int)^(2*q+1) ∣ d1 P x y)
    (hz : (p:Int)^(2*q+1) ∣ d1 P x z)
    (diffyz : ¬ (p:Int)^(q+1) ∣ y-z) : (p:Int)^(q+1) ∣ d2 P x y z := by
  apply lose_at_most hp diffyz
  rw [show q+(q+1)=2*q+1 by omega,
    show (y-z)*d2 P x y z=d1 P x y-d1 P x z by unfold d1 d2; grind]
  exact Int.dvd_sub hy hz

private theorem first_power {p : Int} {x : Int} {k : Nat}
    (d : p^(k+1) ∣ x) : p ∣ x := by
  rw [Int.pow_succ] at d
  exact Int.dvd_trans (Int.dvd_mul_left _ _) d

/-- Four roots with distinct classes at the coarser precision force p-content.
This also applies when the leading coefficient vanishes. -/
theorem four_roots {P : Cubic} {p q : Nat} (hp : Prime p)
    {x y z w : Int}
    (hx : (p:Int)^(3*q+1) ∣ poly P x) (hy : (p:Int)^(3*q+1) ∣ poly P y)
    (hz : (p:Int)^(3*q+1) ∣ poly P z) (hw : (p:Int)^(3*q+1) ∣ poly P w)
    (xy : ¬(p:Int)^(q+1) ∣ x-y) (xz : ¬(p:Int)^(q+1) ∣ x-z)
    (xw : ¬(p:Int)^(q+1) ∣ x-w) (yz : ¬(p:Int)^(q+1) ∣ y-z)
    (yw : ¬(p:Int)^(q+1) ∣ y-w) (zw : ¬(p:Int)^(q+1) ∣ z-w) :
    p ∣ content P := by
  have f := first_level hp hx hy xy
  have g := second_level hp f (first_level hp hx hz xz) yz
  have h := second_level hp f (first_level hp hx hw xw) yw
  have dd : (p:Int)^1 ∣ P.d := by
    apply lose_at_most hp zw
    rw [show (z-w)*P.d=d2 P x y z-d2 P x y w by unfold d2; grind]
    exact Int.dvd_sub g h
  rw [Int.pow_one] at dd
  have dc : (p:Int) ∣ P.c := by
    rw [show P.c=d2 P x y z-P.d*(x+y+z) by unfold d2; omega]
    exact Int.dvd_sub (first_power g) (Int.dvd_mul_of_dvd_left dd)
  have db : (p:Int) ∣ P.b := by
    rw [show P.b=d1 P x y-P.d*(x^2+x*y+y^2)-P.c*(x+y) by unfold d1; omega]
    exact Int.dvd_sub (Int.dvd_sub (first_power f) (Int.dvd_mul_of_dvd_left dd))
      (Int.dvd_mul_of_dvd_left dc)
  have da : (p:Int) ∣ P.a := by
    rw [show P.a=poly P x-P.d*x^3-P.c*x^2-P.b*x by unfold poly; omega]
    exact Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (first_power hx)
      (Int.dvd_mul_of_dvd_left dd)) (Int.dvd_mul_of_dvd_left dc))
      (Int.dvd_mul_of_dvd_left db)
  exact content_spec.mpr ⟨da,db,dc,dd⟩

/-- No nonzero-mod-p polynomial of degree at most three has more than
three occupied classes modulo p^ceil(a/3) among its roots modulo p^a. -/
theorem three_classes {P : Cubic} {p a : Nat} (hp : Prime p)
    (hc : ¬p ∣ content P) (ha : 0 < a) :
    ∃ x y z : Int, ∀ t : Int, (p:Int)^a ∣ poly P t →
      (p:Int)^((a+2)/3) ∣ t-x ∨ (p:Int)^((a+2)/3) ∣ t-y ∨
        (p:Int)^((a+2)/3) ∣ t-z := by
  let q := (a-1)/3
  have e : (a+2)/3=q+1 := by dsimp [q]; omega
  have le : 3*q+1≤a := by dsimp [q]; omega
  rw [e]
  let R := fun t : Int => (p:Int)^a ∣ poly P t
  let same := fun t u : Int => (p:Int)^(q+1) ∣ t-u
  change ∃ x y z : Int, ∀ t : Int, R t → same t x ∨ same t y ∨ same t z
  by_cases h₁ : ∃ x, R x
  · obtain ⟨x,hx⟩ := h₁
    by_cases h₂ : ∃ y, R y ∧ ¬same y x
    · obtain ⟨y,hy,yx⟩ := h₂
      by_cases h₃ : ∃ z, R z ∧ ¬same z x ∧ ¬same z y
      · obtain ⟨z,hz,zx,zy⟩ := h₃
        refine ⟨x,y,z,?_⟩
        intro t ht
        by_cases tx : same t x
        · exact Or.inl tx
        by_cases ty : same t y
        · exact Or.inr (Or.inl ty)
        by_cases tz : same t z
        · exact Or.inr (Or.inr tz)
        exact (hc (four_roots (P:=P) (q:=q) hp
          (pow_lower le ht) (pow_lower le hz) (pow_lower le hy) (pow_lower le hx)
          tz ty tx zy zx yx)).elim
      · refine ⟨x,y,y,?_⟩
        intro t ht
        by_cases tx : same t x
        · exact Or.inl tx
        by_cases ty : same t y
        · exact Or.inr (Or.inl ty)
        exact (h₃ ⟨t,ht,tx,ty⟩).elim
    · refine ⟨x,x,x,?_⟩
      intro t ht
      by_cases tx : same t x
      · exact Or.inl tx
      exact (h₂ ⟨t,ht,tx⟩).elim
  · exact ⟨0,0,0,fun t ht => (h₁ ⟨t,ht⟩).elim⟩

/-- The actual distinct representatives used for r(N). -/
def roots (P : Cubic) (N : Nat) : List Nat :=
  (List.range N).filter fun x => decide ((N:Int) ∣ poly P x)

theorem mem_roots (P : Cubic) (N x : Nat) :
    x ∈ roots P N ↔ x<N ∧ (N:Int) ∣ poly P x := by
  simp [roots]

theorem roots_nodup (P : Cubic) (N : Nat) : (roots P N).Nodup :=
  List.nodup_range.sublist List.filter_sublist

private theorem length_cover {xs ys : List Nat} (hd : xs.Nodup)
    (cover : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot,hxs⟩ := List.nodup_cons.mp hd
    have hx := cover x (by simp)
    have hsub : ∀ t ∈ xs, t ∈ ys.erase x := by
      intro t ht
      have hne : t ≠ x := by
        intro h
        subst t
        exact hnot ht
      exact (List.mem_erase_of_ne hne).mpr (cover t (by simp [ht]))
    have h := ih hxs hsub
    rw [List.length_erase_of_mem hx] at h
    have hy := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

private def lifts (D B : Nat) (r : Int) : List Nat :=
  (List.range B).map fun (j : Nat) => (r%(D:Int)+(D:Int)*j).toNat

private theorem mem_lifts {D B t : Nat} {r : Int} (hd : 0 < D) (ht : t<B*D)
    (h : (D:Int) ∣ (t:Int)-r) : t ∈ lifts D B r := by
  have pos := Int.natCast_pos.mpr hd
  have em : (t:Int)%D=r%D :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
  have nonneg := Int.ediv_nonneg (Int.natCast_nonneg t) (Int.le_of_lt pos)
  have lt : ((t:Int)/D).toNat < B := by
    apply (Int.toNat_lt nonneg).mpr
    apply Int.ediv_lt_of_lt_mul pos
    rw [← Int.natCast_mul]
    exact Int.ofNat_lt.mpr ht
  apply List.mem_map.mpr
  refine ⟨((t:Int)/D).toNat,List.mem_range.mpr lt,?_⟩
  rw [Int.toNat_of_nonneg nonneg,← em,Int.emod_add_mul_ediv,Int.toNat_natCast]

/-- Finite, quantitative form of the root estimate. -/
theorem root_count {P : Cubic} {p a : Nat} (hp : Prime p)
    (hc : ¬p ∣ content P) (ha : 0 < a) :
    (roots P (p^a)).length ≤ 3 * p^(a-(a+2)/3) := by
  let k := (a+2)/3
  let D := p^k
  let B := p^(a-k)
  have pos : 0 < D := Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1)
  have size : B*D=p^a := Nat.pow_sub_mul_pow p (show k≤a by dsimp [k]; omega)
  obtain ⟨x,y,z,h⟩ := three_classes hp hc ha
  let L := lifts D B x ++ lifts D B y ++ lifts D B z
  have cover : ∀ t ∈ roots P (p^a), t ∈ L := by
    intro t ht
    obtain ⟨lt,div⟩ := (mem_roots P _ t).mp ht
    rw [Int.natCast_pow] at div
    rw [← size] at lt
    have lift : ∀ r : Int, (p:Int)^k ∣ (t:Int)-r → t ∈ lifts D B r := by
      intro r dr
      apply mem_lifts pos lt
      unfold D
      rw [Int.natCast_pow]
      exact dr
    simp only [L,List.mem_append]
    rcases h t div with dx|dy|dz
    · exact Or.inl (Or.inl (lift x dx))
    · exact Or.inl (Or.inr (lift y dy))
    · exact Or.inr (lift z dz)
  have bound := length_cover (roots_nodup P _) cover
  change (roots P (p^a)).length ≤ 3 * B
  simp only [L,lifts,List.length_append,List.length_map,List.length_range] at bound
  omega

theorem primitive_root_count {P : Cubic} (hc : content P=1)
    {p a : Nat} (hp : Prime p) (ha : 0 < a) :
    (roots P (p^a)).length ≤ 3 * p^(a-(a+2)/3) := by
  apply root_count hp _ ha
  rw [hc,Nat.dvd_one]
  exact Nat.ne_of_gt hp.1

theorem multiple_poly {k : Int} {P Q : Cubic} (h : multiple k Q P) (x : Int) :
    poly P x = k*poly Q x := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold poly
  rw [ha,hb,hc,hd]
  grind

private theorem factor_dvd {k l : Nat} {a b : Int}
    (ha : a=(k:Int)*b) (hb : (l:Int) ∣ b) : ((k*l:Nat):Int) ∣ a := by
  obtain ⟨r,hr⟩ := hb
  exact ⟨r,by rw [ha,hr,Int.natCast_mul,Int.mul_assoc]⟩

/-- A nonzero specialization actually admits removal of its full content. -/
theorem primitive_part {P : Cubic} {x : Int} (h : poly P x ≠ 0) :
    0 < content P ∧ ∃ Q : Cubic, content Q=1 ∧ multiple (content P : Int) Q P := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ :=
    content_spec.mp (Nat.dvd_refl (content P))
  let Q : Cubic := ⟨a,b,c,d⟩
  have hq : multiple (content P : Int) Q P := ⟨ha,hb,hc,hd⟩
  have hp : 0 < content P := by
    by_cases zero : content P = 0
    · rw [multiple_poly hq,zero,Int.natCast_zero,Int.zero_mul] at h
      exact (h rfl).elim
    · omega
  refine ⟨hp,Q,?_,hq⟩
  obtain ⟨da,db,dc,dd⟩ := content_spec.mp (Nat.dvd_refl (content Q))
  have hdv : content P * content Q ∣ content P :=
    content_spec.mpr ⟨factor_dvd ha da,factor_dvd hb db,factor_dvd hc dc,factor_dvd hd dd⟩
  exact Nat.eq_one_of_dvd_one
    (Nat.dvd_of_mul_dvd_mul_left hp (show content P*content Q ∣ content P*1 by
      rw [Nat.mul_one]; exact hdv))

/-- From congruent frequencies and independent columns to the primitive
univariate polynomial to be used in the divisor estimate. -/
theorem short_column_bridge {y z : Col} {m n : Quad} {l h : Int}
    (hl : 0 < l) (ha : l ∣ h*(y.a-z.a)) (hb : l ∣ h*(y.b-z.b))
    (hm : l ∣ m.a-n.a) (hn : l ∣ m.b-n.b) (ho : l ∣ m.c-n.c)
    (hd : det y z ≠ 0) (hne : quad m (perp y) ≠ 0) :
    let k := l / (Int.gcd h l : Int)
    ∃ (G P : Cubic) (D : Nat),
      (∀ i : Col, multiple k G (form y z (plus m (times y i)) (plus n (times z i)))) ∧
      cubic G (perp y) ≠ 0 ∧ det y z ∣ k*cubic G (perp y) ∧
      0 < D ∧ D ∣ content G * y.b.natAbs^3 ∧
      content P=1 ∧ (∀ x : Int, cubic G (perp ⟨x,y.b⟩)=(D:Int)*poly P x) ∧
      ∀ p a : Nat, Prime p → 0 < a →
        (roots P (p^a)).length ≤ 3 * p^(a-(a+2)/3) := by
  obtain ⟨G,nz,dv,tr⟩ := reduced_cubic (y:=y) (z:=z) (m:=m) (n:=n)
    hl ha hb hm hn ho hd hne
  have hpoly : poly (slice G y.b) y.a ≠ 0 := by
    rw [slice_eval]
    exact nz
  obtain ⟨pos,P,prim,coef⟩ := primitive_part hpoly
  refine ⟨G,P,content (slice G y.b),tr,nz,dv,pos,slice_content G y.b,prim,?_,?_⟩
  · intro x
    rw [← slice_eval]
    exact multiple_poly coef x
  · intro p a hp he
    exact primitive_root_count prim hp he

#print axioms product_eval
#print axioms times_injective
#print axioms aligned_iff
#print axioms quadratic_fibre
#print axioms determinant_fibre
#print axioms form_eval
#print axioms perpendicular
#print axioms independent
#print axioms common_shift
#print axioms cubic_fibre
#print axioms shift_unique
#print axioms form_reduced
#print axioms reduce_modulus
#print axioms multiple_eval
#print axioms reduced_cubic
#print axioms slice_eval
#print axioms content_spec
#print axioms slice_content
#print axioms lose_at_most
#print axioms four_roots
#print axioms three_classes
#print axioms mem_roots
#print axioms roots_nodup
#print axioms root_count
#print axioms primitive_root_count
#print axioms multiple_poly
#print axioms primitive_part
#print axioms short_column_bridge

end Egyptian.ShortColumns
