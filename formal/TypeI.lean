import Std

/-! Fixed-position Type I representations and their basic algebra.
The integer equation is obtained by multiplying by n*x*y*z.
The last two denominators are ordered coordinates, with no inequality. -/
namespace Egyptian

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr

def IsI (m n : Nat) (t : Triple) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < t.x ∧ 0 < t.y ∧ 0 < t.z ∧
  n ∣ t.x ∧ Nat.Coprime n (t.y * t.z) ∧
  m * t.x * t.y * t.z = n * (t.y * t.z + t.x * (t.y + t.z))

def scale (m : Nat) (t : Triple) : Triple :=
  ⟨m * t.x, m * t.y, m * t.z⟩

theorem reduced {m n : Nat} {t : Triple} (h : IsI m n t) :
    Nat.Coprime n m := by
  obtain ⟨_, hn, _, _, _, hx, hc, eq⟩ := h
  obtain ⟨k, hk⟩ := hx
  have eq' : m * (k * (t.y * t.z)) = t.y * t.z + t.x * (t.y + t.z) := by
    apply Nat.mul_left_cancel hn
    calc
      n * (m * (k * (t.y * t.z))) = m * t.x * t.y * t.z := by rw [hk]; grind
      _ = _ := eq
  have cop : Nat.Coprime n (m * (k * (t.y * t.z))) := by
    rw [eq', hk, Nat.coprime_iff_gcd_eq_one]
    have e : n * k * (t.y + t.z) = (k * (t.y + t.z)) * n := by grind
    rw [e, Nat.gcd_add_mul_right_right]
    exact hc
  exact (Nat.coprime_mul_iff_right.mp cop).1

theorem scale_valid {m n : Nat} {t : Triple} (h : IsI m n t) :
    IsI 1 n (scale m t) := by
  have cm := reduced h
  obtain ⟨hm, hn, hx, hy, hz, hd, hc, eq⟩ := h
  refine ⟨by decide, hn, Nat.mul_pos hm hx, Nat.mul_pos hm hy,
    Nat.mul_pos hm hz, ?_, ?_, ?_⟩
  · exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
  · obtain ⟨cy, cz⟩ := Nat.coprime_mul_iff_right.mp hc
    exact (cm.mul_right cy).mul_right (cm.mul_right cz)
  · simp only [scale, Nat.one_mul]
    calc
      m*t.x * (m*t.y) * (m*t.z) = m*m * (m*t.x*t.y*t.z) := by grind
      _ = _ := by rw [eq]; grind

theorem scale_injective {m : Nat} (hm : 0 < m) : Function.Injective (scale m) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp only [scale, Triple.mk.injEq] at h
  rw [Nat.mul_left_cancel hm h.1, Nat.mul_left_cancel hm h.2.1,
    Nat.mul_left_cancel hm h.2.2]

def toOne (m n : Nat) (t : {t : Triple // IsI m n t}) :
    {u : Triple // IsI 1 n u} := ⟨scale m t.val, scale_valid t.property⟩

theorem typeI_injection (m n : Nat) (hm : 0 < m) :
    Function.Injective (toOne m n) := by
  intro s t h
  apply Subtype.ext
  apply scale_injective hm
  exact congrArg Subtype.val h

#print axioms reduced
#print axioms scale_valid
#print axioms scale_injective
#print axioms typeI_injection

structure Params where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def realize (n : Nat) (p : Params) : Triple :=
  ⟨n*(p.a*p.b*p.d), (p.d*p.c)*p.a, (p.d*p.c)*p.b⟩

def Good (m n : Nat) (p : Params) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧
  Nat.Coprime p.a p.b ∧ Nat.Coprime n (p.a*p.b*(p.d*p.c)) ∧
  m * p.d * p.a * p.b * p.c = n*(p.a+p.b) + p.c

private theorem reduce_eq (m n u g a b : Nat) (hn : 0 < n) (hg : 0 < g) :
    (m*(n*u)*(g*a)*(g*b) = n*((g*a)*(g*b)+(n*u)*(g*a+g*b))) ↔
    (m*u*(a*b)*g = a*b*g+n*u*(a+b)) := by
  have h : ∀ l r : Nat, n*g*l = n*g*r ↔ l = r := by
    intro l r
    exact ⟨Nat.mul_left_cancel (Nat.mul_pos hn hg), fun e => by rw [e]⟩
  rw [← h (m*u*(a*b)*g) (a*b*g+n*u*(a+b))]
  congr 1 <;> grind

theorem realize_valid (m n : Nat) (p : Params) (ok : Good m n p) :
    IsI m n (realize n p) := by
  rcases p with ⟨a,b,c,d⟩
  simp only [Good] at ok
  obtain ⟨hm,hn,ha,hb,hc,hd,_,hcop,E⟩ := ok
  have hg := Nat.mul_pos hd hc
  have hab := Nat.mul_pos ha hb
  refine ⟨hm,hn,Nat.mul_pos hn (Nat.mul_pos hab hd),
    Nat.mul_pos hg ha,Nat.mul_pos hg hb,Nat.dvd_mul_right _ _,?_,?_⟩
  · obtain ⟨hab',hg'⟩ := Nat.coprime_mul_iff_right.mp hcop
    obtain ⟨ha',hb'⟩ := Nat.coprime_mul_iff_right.mp hab'
    exact (hg'.mul_right ha').mul_right (hg'.mul_right hb')
  · apply (reduce_eq m n (a*b*d) (d*c) a b hn hg).mpr
    calc
      _ = a*b*d * (m*d*a*b*c) := by grind
      _ = _ := by rw [E]; grind

theorem extract (m n : Nat) (t : Triple) (sol : IsI m n t) :
    ∃ p, Good m n p ∧ realize n p = t := by
  rcases t with ⟨x,y,z⟩
  simp only [IsI] at sol
  obtain ⟨hm,hn,hx,hy,hz,hdiv,hcop,E⟩ := sol
  obtain ⟨u,hu⟩ := hdiv
  subst x
  let g := Nat.gcd y z
  let a := y / g
  let b := z / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hy
  have ya : g*a = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)
  have zb : g*b = z := Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (by rw [ya]; exact hy : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (by rw [zb]; exact hz : 0 < g*b)
  have hab := Nat.mul_pos ha hb
  have cop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have cp : Nat.Coprime n ((g*a)*(g*b)) := by rw [ya,zb]; exact hcop
  simp only [Nat.coprime_mul_iff_right] at cp
  have eq : m*u*(a*b)*g = a*b*g+n*u*(a+b) := by
    apply (reduce_eq m n u g a b hn hg).mp
    rw [ya,zb]
    exact E
  have hsum : Nat.Coprime (a*b) (a+b) := by
    rw [Nat.coprime_mul_iff_left]
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right]
      exact cop
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_right]
      exact cop.symm
  have hprod : a*b ∣ n*u*(a+b) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (a*b) g)).mpr
    rw [← eq]
    exact ⟨m*u*g,by grind⟩
  have abn := (cp.1.2.mul_right cp.2.2).symm
  obtain ⟨d,hd⟩ := abn.dvd_of_dvd_mul_left (hsum.dvd_of_dvd_mul_right hprod)
  have dp : 0 < d := Nat.pos_of_mul_pos_left
    (by rw [← hd]; exact Nat.pos_of_mul_pos_left hx : 0 < a*b*d)
  have small : m*d*a*b*g = g+n*d*(a+b) := by
    apply Nat.mul_left_cancel hab
    rw [hd] at eq
    calc
      _ = m*(a*b*d)*(a*b)*g := by grind
      _ = _ := by rw [eq]; grind
  have dg : d ∣ g := by
    apply (Nat.dvd_add_iff_left (show d ∣ n*d*(a+b) from ⟨n*(a+b),by grind⟩)).mpr
    rw [← small]
    exact ⟨m*a*b*g,by grind⟩
  obtain ⟨c,hc⟩ := dg
  have cpos : 0 < c := Nat.pos_of_mul_pos_left (by rw [← hc]; exact hg : 0 < d*c)
  refine ⟨⟨a,b,c,d⟩, ⟨hm,hn,ha,hb,cpos,dp,cop,?_,?_⟩,?_⟩
  · change Nat.Coprime n (a*b*(d*c))
    rw [← hc]
    exact (cp.1.2.mul_right cp.2.2).mul_right cp.1.1
  · change m*d*a*b*c = n*(a+b)+c
    apply Nat.mul_left_cancel dp
    calc
      _ = m*d*a*b*g := by rw [hc]; grind
      _ = _ := by rw [small,hc]; grind
  · change Triple.mk (n*(a*b*d)) (d*c*a) (d*c*b) = _
    rw [← hd,← hc,ya,zb]

theorem unique_params {m n : Nat} {p q : Params}
    (hp : Good m n p) (hq : Good m n q) (same : realize n p = realize n q) : p = q := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨A,B,C,D⟩
  simp only [Good, realize, Triple.mk.injEq] at hp hq same
  obtain ⟨_,hn,ha,hb,hc,hd,hab,_⟩ := hp
  obtain ⟨_,_,_,_,_,_,hAB,_⟩ := hq
  obtain ⟨ex,ey,ez⟩ := same
  have eg : d*c = D*C := by
    have eg' : Nat.gcd (d*c*a) (d*c*b) = Nat.gcd (D*C*A) (D*C*B) := by rw [ey,ez]
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hab.gcd_eq_one,hAB.gcd_eq_one,
      Nat.mul_one,Nat.mul_one] at eg'
    exact eg'
  rw [← eg] at ey ez
  have e1 := Nat.mul_left_cancel (Nat.mul_pos hd hc) ey
  have e2 := Nat.mul_left_cancel (Nat.mul_pos hd hc) ez
  subst A
  subst B
  have e3 := Nat.mul_left_cancel (Nat.mul_pos ha hb) (Nat.mul_left_cancel hn ex)
  subst D
  have e4 := Nat.mul_left_cancel hd eg
  subst C
  rfl

/-- Existence and uniqueness in both directions for the original ordered triple. -/
theorem typeI_classification (m n : Nat) (t : Triple) :
    IsI m n t ↔ ∃ p, Good m n p ∧ realize n p = t ∧
      ∀ q, Good m n q → realize n q = t → q = p := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := extract m n t h
    exact ⟨p,hp,he,fun q hq eq => unique_params hq hp (eq.trans he.symm)⟩
  · rintro ⟨p,hp,he,_⟩
    rw [← he]
    exact realize_valid m n p hp

#print axioms realize_valid
#print axioms extract
#print axioms unique_params
#print axioms typeI_classification

-- Closed examples exercise the scope, not the proof of the universal result.
example : IsI 4 5 ⟨5, 2, 10⟩ → False := by simp [IsI, Nat.Coprime]
example : IsI 4 5 ⟨5, 3, 3⟩ → False := by simp [IsI, Nat.Coprime]
example : IsI 5 3 ⟨3, 1, 3⟩ → False := by simp [IsI, Nat.Coprime]
example : IsI 3 2 ⟨2, 2, 2⟩ → False := by simp [IsI, Nat.Coprime]
example : IsI 3 1 ⟨1,1,1⟩ := by simp [IsI, Nat.Coprime]
example : IsI 7 3 ⟨3,1,1⟩ := by simp [IsI, Nat.Coprime]
example : IsI 13 6 ⟨6,1,1⟩ := by simp [IsI, Nat.Coprime]
example : IsI 1 3 (scale 7 ⟨3,1,1⟩) :=
  scale_valid (by simp [IsI, Nat.Coprime])

/-- The algebraic change of variables used *after* the gcd decomposition.
Neither equality in the conclusion is an extra assumption. -/
theorem label_equiv (a b c D e f n : Nat) (hc : 0 < c)
    (ce : c*e = a+b) (nf : n+f = a*D*c) :
    (D*a*b*c = n*(a+b)+c ↔ e*f = a*a*D+1) := by
  have id : D*a*b*c + c*(a*a*D+1) = n*(a+b)+c + c*(e*f) := by
    calc
      _ = (a+b)*(a*D*c)+c := by grind
      _ = (a+b)*(n+f)+c := by rw [nf]
      _ = _ := by rw [← ce]; grind
  constructor
  · intro h
    apply Nat.mul_left_cancel hc
    rw [h] at id
    exact (Nat.add_left_cancel id).symm
  · intro h
    rw [h] at id
    exact Nat.add_right_cancel id

theorem label_products (a b c D e f n : Nat) (ce : c*e = a+b)
    (nf : n+f = a*D*c) (ef : e*f = a*a*D+1) :
    b*f = a*n+c ∧ n*e+1 = a*b*D := by
  constructor
  · apply Nat.add_left_cancel (n := a*f)
    calc
      a*f+b*f = c*(e*f) := by rw [← Nat.add_mul, ← ce]; grind
      _ = a*f+(a*n+c) := by
        rw [ef]
        have h := congrArg (fun x => a*x) nf
        grind
  · apply Nat.add_left_cancel (n := a*a*D)
    calc
      a*a*D+(n*e+1) = (n+f)*e := by
        rw [Nat.add_mul, Nat.mul_comm f e, ef]
        grind
      _ = a*a*D+a*b*D := by
        rw [nf, Nat.mul_assoc (a*D) c e, ce]
        grind

theorem short_edge (a c D e f n : Nat)
    (big : 2 ≤ a*a*D) (ord : 2*a ≤ c*e)
    (nf : n+f = a*D*c) (ef : e*f = a*a*D+1) :
    a*D*c ≤ 4*n := by
  have h : 2*(a*a*D)*f ≤ (n+f)*(a*a*D+1) := by
    calc
      _ = (2*a)*(a*D*f) := by grind
      _ ≤ (c*e)*(a*D*f) := Nat.mul_le_mul_right _ ord
      _ = (a*D*c)*(e*f) := by grind
      _ = _ := by rw [nf, ef]
  have h' := Nat.mul_le_mul_left (n+f) big
  apply Nat.le_of_mul_le_mul_left (c := a*a*D) _ (by omega)
  rw [← nf]
  rw [Nat.mul_add (n+f) (a*a*D) 1] at h
  grind

#print axioms label_equiv
#print axioms label_products
#print axioms short_edge

def Label (m n : Nat) (p : Params) (e f : Nat) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧
  0 < e ∧ 0 < f ∧ p.c*e = p.a+p.b ∧ n+f = p.a*(m*p.d)*p.c ∧
  e*f = p.a*p.a*(m*p.d)+1 ∧ Nat.Coprime p.c (p.a*f) ∧ 2*p.a ≤ p.c*e

private theorem cp_one {x y k : Nat} (h : x*k+1 = y) : Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one, ← h, Nat.add_comm, Nat.mul_comm x k,
    Nat.gcd_add_mul_right_right, Nat.gcd_one_right]

theorem labels_iff (m n : Nat) (p : Params) :
    (Good m n p ∧ p.a ≤ p.b) ↔ ∃ e f, Label m n p e f := by
  rcases p with ⟨a,b,c,d⟩
  simp only [Good,Label]
  constructor
  · rintro ⟨⟨hm,hn,ha,hb,hc,hd,cab,cp,E⟩,ord⟩
    have cnc := (Nat.coprime_mul_iff_right.mp
      (Nat.coprime_mul_iff_right.mp cp).2).2.symm
    have dv : c ∣ a+b := by
      apply cnc.dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (Nat.dvd_refl c)).mpr
      rw [← E]
      exact Nat.dvd_mul_left _ _
    obtain ⟨e,he⟩ := dv
    have ce := he.symm
    have ep : 0 < e := Nat.pos_of_mul_pos_left
      (by rw [he.symm]; omega : 0 < c*e)
    have E' : (m*d)*a*b*c = n*(a+b)+c := E
    have lt : n < a*(m*d)*c := by
      apply Nat.lt_of_mul_lt_mul_left (a := b)
      calc
        b*n < n*(a+b)+c := by rw [Nat.mul_add, Nat.mul_comm b n]; omega
        _ = _ := by rw [← E']; grind
    let f := a*(m*d)*c - n
    have nf : n+f = a*(m*d)*c := Nat.add_sub_of_le (Nat.le_of_lt lt)
    have fp : 0 < f := by omega
    have ef := (label_equiv a b c (m*d) e f n hc ce nf).mp E'
    have cac : Nat.Coprime c a := by
      have ca : Nat.Coprime a (c*e) := by
        rw [ce, Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right]
        exact cab
      exact (Nat.coprime_mul_iff_right.mp ca).1.symm
    have cfc : Nat.Coprime c f := by
      have gd := Nat.gcd_dvd_left c f
      have df := Nat.gcd_dvd_right c f
      have dn : Nat.gcd c f ∣ n := by
        apply (Nat.dvd_add_iff_left df).mpr
        rw [nf]
        exact Nat.dvd_trans gd (Nat.dvd_mul_left _ _)
      have hh := Nat.dvd_gcd gd dn
      rw [cnc.gcd_eq_one] at hh
      exact Nat.dvd_one.mp hh
    exact ⟨e,f,hm,hn,ha,hb,hc,hd,ep,fp,ce,nf,ef,cac.mul_right cfc,by omega⟩
  · rintro ⟨e,f,hm,hn,ha,hb,hc,hd,_,_,ce,nf,ef,cc,ord⟩
    have E := (label_equiv a b c (m*d) e f n hc ce nf).mpr ef
    have eq := (label_products a b c (m*d) e f n ce nf ef).2
    have c1 := cp_one eq
    have c2 : Nat.Coprime a (e*f) := cp_one
      (show a*(a*(m*d))+1 = e*f from by rw [ef]; grind)
    obtain ⟨ca,cf⟩ := Nat.coprime_mul_iff_right.mp cc
    have ab : Nat.Coprime a b := by
      have h := ca.symm.mul_right (Nat.coprime_mul_iff_right.mp c2).1
      rw [ce,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right] at h
      exact h
    have cn : Nat.Coprime c n := by
      have gd := Nat.gcd_dvd_left c n
      have dn := Nat.gcd_dvd_right c n
      have df : Nat.gcd c n ∣ f := by
        apply (Nat.dvd_add_iff_right dn).mpr
        rw [nf]
        exact Nat.dvd_trans gd (Nat.dvd_mul_left _ _)
      have hh := Nat.dvd_gcd gd df
      rw [cf.gcd_eq_one] at hh
      exact Nat.dvd_one.mp hh
    simp only [Nat.coprime_mul_iff_right] at c1
    have cp := (c1.1.1.mul_right c1.1.2).mul_right (c1.2.2.mul_right cn.symm)
    exact ⟨⟨hm,hn,ha,hb,hc,hd,ab,cp,E⟩,by omega⟩

theorem ordered_labels (m n : Nat) (t : Triple) :
    (IsI m n t ∧ t.y ≤ t.z) ↔
    ∃ p e f, Label m n p e f ∧ realize n p = t ∧
      ∀ q i j, Label m n q i j → realize n q = t → q = p ∧ i = e ∧ j = f := by
  constructor
  · rintro ⟨sol,ord⟩
    obtain ⟨p,hp,he⟩ := extract m n t sol
    have pos := Nat.mul_pos hp.2.2.2.2.2.1 hp.2.2.2.2.1
    rw [← he] at ord
    have ab : p.a ≤ p.b := Nat.le_of_mul_le_mul_left ord pos
    obtain ⟨e,f,h⟩ := (labels_iff m n p).mp ⟨hp,ab⟩
    refine ⟨p,e,f,h,he,?_⟩
    intro q i j hh hq
    have qgood := ((labels_iff m n q).mpr ⟨i,j,hh⟩).1
    have qp := unique_params qgood hp (hq.trans he.symm)
    subst q
    obtain ⟨_,_,_,_,hc,_,_,_,ce,nf,_⟩ := h
    obtain ⟨_,_,_,_,_,_,_,_,ci,nj,_⟩ := hh
    exact ⟨rfl,Nat.mul_left_cancel hc (ci.trans ce.symm),
      Nat.add_left_cancel (nj.trans nf.symm)⟩
  · rintro ⟨p,e,f,h,he,_⟩
    obtain ⟨hp,ab⟩ := (labels_iff m n p).mpr ⟨e,f,h⟩
    rw [← he]
    exact ⟨realize_valid m n p hp,Nat.mul_le_mul_left (p.d*p.c) ab⟩

#print axioms labels_iff
#print axioms ordered_labels

example : IsI 4 7 ⟨14,3,6⟩ := by simp [IsI, Nat.Coprime]
example : IsI 4 7 ⟨14,6,3⟩ := by simp [IsI, Nat.Coprime]
example : Label 4 7 ⟨1,2,3,1⟩ 1 5 := by simp [Label, Nat.Coprime]
example : realize 7 ⟨1,2,3,1⟩ = ⟨14,3,6⟩ := rfl
example : Label 7 3 ⟨1,1,1,1⟩ 2 4 := by simp [Label, Nat.Coprime]
example : ¬ IsI 0 0 ⟨0,0,0⟩ := by simp [IsI]

end Egyptian
