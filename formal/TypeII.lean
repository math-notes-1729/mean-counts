import TypeI

/-!
Type II in Section 2 of *Mean counts of Egyptian fractions over prime
and integer denominators*. The variables are natural numbers. Positivity,
the divisibility requirements and the cleared equation are all explicit.
No primality or reduction condition is imposed on the input m/n.
-/
namespace Egyptian

/-- Fixed positions, prior to ordering the last two denominators. -/
def IsII (m n : Nat) (t : Triple) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < t.x ∧ 0 < t.y ∧ 0 < t.z ∧
  n ∣ t.y ∧ n ∣ t.z ∧ Nat.Coprime n t.x ∧
  m * t.x * t.y * t.z = n * (t.y * t.z + t.x * (t.y + t.z))

/-- The Type II map on the same four natural coordinates as Type I. -/
def realizeII (n : Nat) (p : Params) : Triple :=
  ⟨p.a*p.b*p.d, n*(p.d*p.c*p.a), n*(p.d*p.c*p.b)⟩

/-- Intermediate conditions after removing the two factors n and
taking a gcd. Coprimality between n and c is not required. -/
def GoodII (m n : Nat) (p : Params) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧
  Nat.Coprime p.a p.b ∧ Nat.Coprime n (p.a*p.b*p.d) ∧
  m*p.d*p.a*p.b*p.c = p.a+p.b+n*p.c

private theorem reduce_eqII (m n x g a b : Nat) (hn : 0 < n) (hg : 0 < g) :
    (m*x*(n*(g*a))*(n*(g*b)) =
      n*((n*(g*a))*(n*(g*b))+x*(n*(g*a)+n*(g*b)))) ↔
    (m*x*(a*b)*g = n*(a*b)*g+x*(a+b)) := by
  have h : ∀ l r : Nat, n*n*g*l = n*n*g*r ↔ l = r := by
    intro l r
    exact ⟨Nat.mul_left_cancel (Nat.mul_pos (Nat.mul_pos hn hn) hg),
      fun e => by rw [e]⟩
  rw [← h (m*x*(a*b)*g) (n*(a*b)*g+x*(a+b))]
  congr 1 <;> grind

theorem realizeII_valid {m n : Nat} {p : Params} (ok : GoodII m n p) :
    IsII m n (realizeII n p) := by
  rcases p with ⟨a,b,c,d⟩
  simp only [GoodII] at ok
  obtain ⟨hm,hn,ha,hb,hc,hd,_,cn,E⟩ := ok
  have hg := Nat.mul_pos hd hc
  refine ⟨hm,hn,Nat.mul_pos (Nat.mul_pos ha hb) hd,
    Nat.mul_pos hn (Nat.mul_pos hg ha),Nat.mul_pos hn (Nat.mul_pos hg hb),
    Nat.dvd_mul_right _ _,Nat.dvd_mul_right _ _,cn,?_⟩
  apply (reduce_eqII m n (a*b*d) (d*c) a b hn hg).mpr
  calc
    _ = a*b*d * (m*d*a*b*c) := by grind
    _ = _ := by rw [E]; grind

/-- Extract a,b from gcd(y/n,z/n), d from x, and c from the gcd.
The implication d | gcd(y/n,z/n) is where coprimality of n and x is used. -/
theorem extractII (m n : Nat) (t : Triple) (sol : IsII m n t) :
    ∃ p, GoodII m n p ∧ realizeII n p = t := by
  rcases t with ⟨x,y,z⟩
  simp only [IsII] at sol
  obtain ⟨hm,hn,hx,hy,hz,hdy,hdz,cn,E⟩ := sol
  obtain ⟨v,hv⟩ := hdy
  obtain ⟨w,hw⟩ := hdz
  subst y
  subst z
  have vp := Nat.pos_of_mul_pos_left hy
  have wp := Nat.pos_of_mul_pos_left hz
  let g := Nat.gcd v w
  let a := v / g
  let b := w / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left w vp
  have va : g*a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)
  have wb : g*b = w := Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)
  have ha : 0 < a := Nat.pos_of_mul_pos_left (by rw [va]; exact vp : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (by rw [wb]; exact wp : 0 < g*b)
  have hab := Nat.mul_pos ha hb
  have cop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have eq : m*x*(a*b)*g = n*(a*b)*g+x*(a+b) := by
    apply (reduce_eqII m n x g a b hn hg).mp
    rw [va,wb]
    exact E
  have hsum : Nat.Coprime (a*b) (a+b) := by
    rw [Nat.coprime_mul_iff_left]
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right]
      exact cop
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_right]
      exact cop.symm
  have hprod : a*b ∣ x*(a+b) := by
    apply (Nat.dvd_add_iff_right (show a*b ∣ n*(a*b)*g from ⟨n*g,by grind⟩)).mpr
    rw [← eq]
    exact ⟨m*x*g,by grind⟩
  obtain ⟨d,hd⟩ := hsum.dvd_of_dvd_mul_right hprod
  have dp : 0 < d := Nat.pos_of_mul_pos_left (by rw [← hd]; exact hx : 0 < a*b*d)
  have small : m*d*a*b*g = n*g+d*(a+b) := by
    apply Nat.mul_left_cancel hab
    rw [hd] at eq
    calc
      _ = m*(a*b*d)*(a*b)*g := by grind
      _ = _ := by rw [eq]; grind
  have cnd : Nat.Coprime n (a*b*d) := hd ▸ cn
  have cdn := (Nat.coprime_mul_iff_right.mp cnd).2.symm
  have dg : d ∣ g := by
    apply cdn.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right d (a+b))).mpr
    rw [← small]
    exact ⟨m*a*b*g,by grind⟩
  obtain ⟨c,hc⟩ := dg
  have cp : 0 < c := Nat.pos_of_mul_pos_left (by rw [← hc]; exact hg : 0 < d*c)
  refine ⟨⟨a,b,c,d⟩,⟨hm,hn,ha,hb,cp,dp,cop,cnd,?_⟩,?_⟩
  · change m*d*a*b*c = a+b+n*c
    apply Nat.mul_left_cancel dp
    calc
      _ = m*d*a*b*g := by rw [hc]; grind
      _ = _ := by rw [small,hc]; grind
  · change Triple.mk (a*b*d) (n*(d*c*a)) (n*(d*c*b)) = _
    rw [← hd,← hc,va,wb]

/-- The inverse on the four intermediate coordinates, as a total function. -/
def recoverII (n : Nat) (t : Triple) : Params :=
  let v := t.y / n
  let w := t.z / n
  let g := Nat.gcd v w
  let a := v / g
  let b := w / g
  let d := t.x / (a*b)
  ⟨a,b,g/d,d⟩

theorem recoverII_realize {m n : Nat} {p : Params} (hp : GoodII m n p) :
    recoverII n (realizeII n p) = p := by
  rcases p with ⟨a,b,c,d⟩
  simp only [GoodII] at hp
  obtain ⟨_,hn,ha,hb,hc,hd,hab,_⟩ := hp
  have hg : Nat.gcd (d*c*a) (d*c*b) = d*c := by
    rw [Nat.gcd_mul_left,hab.gcd_eq_one,Nat.mul_one]
  simp only [recoverII,realizeII,Nat.mul_div_cancel_left _ hn,hg,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hd hc),
    Nat.mul_div_cancel_left _ (Nat.mul_pos ha hb),
    Nat.mul_div_cancel_left _ hd]

theorem unique_paramsII {m n : Nat} {p q : Params}
    (hp : GoodII m n p) (hq : GoodII m n q)
    (same : realizeII n p = realizeII n q) : p = q := by
  exact (recoverII_realize hp).symm.trans
    ((congrArg (recoverII n) same).trans (recoverII_realize hq))

theorem typeII_classification (m n : Nat) (t : Triple) :
    IsII m n t ↔ ∃ p, GoodII m n p ∧ realizeII n p = t ∧
      ∀ q, GoodII m n q → realizeII n q = t → q = p := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := extractII m n t h
    exact ⟨p,hp,he,fun q hq eq => unique_paramsII hq hp (eq.trans he.symm)⟩
  · rintro ⟨p,hp,he,_⟩
    rw [← he]
    exact realizeII_valid hp

/-- A fifth coordinate e. The equation n + e = mabd avoids truncated
subtraction. The printed coordinates without b are treated below. -/
def LabelII (m n : Nat) (p : Params) (e : Nat) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < e ∧
  Nat.Coprime p.a p.c ∧ Nat.Coprime e (p.a*p.d) ∧
  p.c*e = p.a+p.b ∧ n+e = m*p.a*p.b*p.d ∧ 2*p.a ≤ p.c*e

private theorem gcd_of_sumII {k u v : Nat} (h : k ∣ u+v) :
    Nat.gcd k u = Nat.gcd k v := by
  apply Nat.dvd_antisymm
  · have hk := Nat.gcd_dvd_left k u
    apply Nat.dvd_gcd hk
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right k u)).mpr (Nat.dvd_trans hk h)
  · have hk := Nat.gcd_dvd_left k v
    apply Nat.dvd_gcd hk
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_right k v)).mpr (Nat.dvd_trans hk h)

private theorem coprime_of_sumII {k u v : Nat} (h : k ∣ u+v) :
    Nat.Coprime k u ↔ Nat.Coprime k v := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,gcd_of_sumII h]

theorem gcd_mn_eq_gcd_meII {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : Nat.gcd m n = Nat.gcd m e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ne,_⟩ := h
  apply gcd_of_sumII
  exact ⟨p.a*p.b*p.d, by rw [ne]; grind⟩

theorem reducedII_iff {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : Nat.Coprime m n ↔ Nat.Coprime m e := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,gcd_mn_eq_gcd_meII h]

theorem gcd_ea_eq_gcd_ebII {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : Nat.gcd e p.a = Nat.gcd e p.b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ce,_⟩ := h
  apply gcd_of_sumII
  rw [← ce]
  exact Nat.dvd_mul_left _ _

theorem LabelII.good {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : GoodII m n p ∧ p.a ≤ p.b := by
  have same := gcd_ea_eq_gcd_ebII h
  obtain ⟨hm,hn,ha,hb,hc,hd,_,ac,ead,ce,ne,ord⟩ := h
  obtain ⟨ea,ed⟩ := Nat.coprime_mul_iff_right.mp ead
  have eb : Nat.Coprime e p.b := by
    rw [Nat.coprime_iff_gcd_eq_one, ← same]
    exact ea
  have ab : Nat.Coprime p.a p.b := by
    have hce := ac.mul_right ea.symm
    rw [ce,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right] at hce
    exact hce
  have div : p.a*p.b*p.d ∣ n+e := ⟨m,by rw [ne]; grind⟩
  have cn : Nat.Coprime n (p.a*p.b*p.d) :=
    ((coprime_of_sumII div).mpr ((ea.mul_right eb).mul_right ed).symm).symm
  refine ⟨⟨hm,hn,ha,hb,hc,hd,ab,cn,?_⟩,by omega⟩
  calc
    _ = p.c*(m*p.a*p.b*p.d) := by grind
    _ = p.a+p.b+n*p.c := by rw [← ne,Nat.mul_add,ce]; grind

theorem labelsII_iff (m n : Nat) (p : Params) :
    (GoodII m n p ∧ p.a ≤ p.b) ↔ ∃ e, LabelII m n p e := by
  constructor
  · rintro ⟨⟨hm,hn,ha,hb,hc,hd,ab,cn,E⟩,ord⟩
    have dvd : p.c ∣ p.a+p.b := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left p.c n)).mpr
      rw [← E]
      exact Nat.dvd_mul_left _ _
    obtain ⟨e,he⟩ := dvd
    have ce := he.symm
    have ep : 0 < e := Nat.pos_of_mul_pos_left (by rw [ce]; omega : 0 < p.c*e)
    have ne : n+e = m*p.a*p.b*p.d := by
      apply Nat.mul_left_cancel hc
      calc
        p.c*(n+e) = p.a+p.b+n*p.c := by rw [Nat.mul_add,ce]; grind
        _ = _ := by rw [← E]; grind
    have ac : Nat.Coprime p.a p.c := by
      have h : Nat.Coprime p.a (p.c*e) := by
        rw [ce,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right]
        exact ab
      exact (Nat.coprime_mul_iff_right.mp h).1
    have div : p.a*p.b*p.d ∣ n+e := ⟨m,by rw [ne]; grind⟩
    have eabd := ((coprime_of_sumII div).mp cn.symm).symm
    obtain ⟨eab,ed⟩ := Nat.coprime_mul_iff_right.mp eabd
    have ead := (Nat.coprime_mul_iff_right.mp eab).1.mul_right ed
    exact ⟨e,hm,hn,ha,hb,hc,hd,ep,ac,ead,ce,ne,by omega⟩
  · rintro ⟨e,h⟩
    exact h.good

theorem pairwiseII {m n : Nat} {p : Params} (h : GoodII m n p) :
    Nat.Coprime p.a p.b ∧ Nat.Coprime p.a p.c ∧ Nat.Coprime p.b p.c := by
  obtain ⟨_,_,_,_,_,_,ab,_,E⟩ := h
  have dvd : p.c ∣ p.a+p.b := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left p.c n)).mpr
    rw [← E]
    exact Nat.dvd_mul_left _ _
  obtain ⟨e,he⟩ := dvd
  have ae : Nat.Coprime p.a (p.c*e) := by
    rw [← he,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right]
    exact ab
  have be : Nat.Coprime p.b (p.c*e) := by
    rw [← he,Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_self_right]
    exact ab.symm
  exact ⟨ab,(Nat.coprime_mul_iff_right.mp ae).1,(Nat.coprime_mul_iff_right.mp be).1⟩

theorem LabelII.valid {m n : Nat} {p : Params} {e : Nat} (h : LabelII m n p e) :
    IsII m n (realizeII n p) ∧ (realizeII n p).y ≤ (realizeII n p).z :=
  ⟨realizeII_valid h.good.1, Nat.mul_le_mul_left n
    (Nat.mul_le_mul_left (p.d*p.c) h.good.2)⟩

theorem LabelII.unique {m n : Nat} {p q : Params} {e i : Nat}
    (hp : LabelII m n p e) (hq : LabelII m n q i)
    (same : realizeII n p = realizeII n q) : p = q ∧ e = i := by
  have pq := unique_paramsII hp.good.1 hq.good.1 same
  subst q
  obtain ⟨_,_,_,_,hc,_,_,_,_,ce,_⟩ := hp
  obtain ⟨_,_,_,_,_,_,_,_,_,ci,_⟩ := hq
  exact ⟨rfl,Nat.mul_left_cancel hc (ce.trans ci.symm)⟩

/-- Ordered fixed-position analogue of Egyptian.ordered_labels for Type II. -/
theorem ordered_labelsII (m n : Nat) (t : Triple) :
    (IsII m n t ∧ t.y ≤ t.z) ↔
    ∃ p e, LabelII m n p e ∧ realizeII n p = t ∧
      ∀ q i, LabelII m n q i → realizeII n q = t → q = p ∧ i = e := by
  constructor
  · rintro ⟨sol,ord⟩
    obtain ⟨p,hp,he⟩ := extractII m n t sol
    have hn := hp.2.1
    have hg := Nat.mul_pos hp.2.2.2.2.2.1 hp.2.2.2.2.1
    rw [← he] at ord
    have ab : p.a ≤ p.b :=
      Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left ord hn) hg
    obtain ⟨e,h⟩ := (labelsII_iff m n p).mp ⟨hp,ab⟩
    exact ⟨p,e,h,he,fun q i hq eq => hq.unique h (eq.trans he.symm)⟩
  · rintro ⟨p,e,h,he,_⟩
    rw [← he]
    exact h.valid

/-- The four independent coordinates displayed in (II) of the paper. -/
structure CoordII where
  a : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Repr

/-- Literal natural-number version of the paper's formula. -/
def IsCoordII (m n : Nat) (r : CoordII) : Prop :=
  0 < m ∧ 0 < n ∧ 0 < r.a ∧ 0 < r.c ∧ 0 < r.d ∧ 0 < r.e ∧
  Nat.Coprime r.a r.c ∧ Nat.Coprime r.e (r.a*r.d) ∧
  2*r.a ≤ r.c*r.e ∧ n = (m*r.a*r.c*r.d-1)*r.e - m*r.a*r.a*r.d

def CoordII.params (r : CoordII) : Params :=
  ⟨r.a,r.c*r.e-r.a,r.c,r.d⟩

def tripleII (n : Nat) (r : CoordII) : Triple := realizeII n r.params

def coordOfII (p : Params) (e : Nat) : CoordII :=
  ⟨p.a,p.c,p.d,e⟩

def decodeII (n : Nat) (t : Triple) : CoordII :=
  let p := recoverII n t
  coordOfII p ((p.a+p.b) / p.c)

/-- Equivalence of the subtracted and additive forms. Positivity of n rules
out a spurious solution produced by truncation at zero. -/
theorem sub_equivII (m n a b c d e : Nat) (hn : 0 < n) (ce : c*e = a+b) :
    (n = (m*a*c*d-1)*e - m*a*a*d ↔ n+e = m*a*b*d) := by
  have id : m*a*c*d*e = m*a*a*d + m*a*b*d := by
    calc
      _ = m*a*d*(c*e) := by grind
      _ = _ := by rw [ce]; grind
  rw [Nat.sub_mul, Nat.one_mul,id]
  omega

theorem coordII_iff_labelII (m n : Nat) (r : CoordII) :
    IsCoordII m n r ↔ LabelII m n r.params r.e := by
  rcases r with ⟨a,c,d,e⟩
  simp only [IsCoordII,LabelII,CoordII.params]
  constructor
  · rintro ⟨hm,hn,ha,hc,hd,he,ac,ead,ord,eq⟩
    have ce : c*e = a+(c*e-a) := by omega
    exact ⟨hm,hn,ha,by omega,hc,hd,he,ac,ead,ce,
      (sub_equivII m n a (c*e-a) c d e hn ce).mp eq,ord⟩
  · rintro ⟨hm,hn,ha,_,hc,hd,he,ac,ead,ce,ne,ord⟩
    exact ⟨hm,hn,ha,hc,hd,he,ac,ead,ord,
      (sub_equivII m n a (c*e-a) c d e hn ce).mpr ne⟩

theorem LabelII.params_eq {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : (coordOfII p e).params = p := by
  rcases p with ⟨a,b,c,d⟩
  simp only [LabelII] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,ce,_⟩ := h
  simp only [coordOfII,CoordII.params,ce,Nat.add_sub_cancel_left]

theorem LabelII.coord {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : IsCoordII m n (coordOfII p e) := by
  apply (coordII_iff_labelII _ _ _).mpr
  rw [h.params_eq]
  exact h

theorem IsCoordII.label {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    LabelII m n r.params r.e := (coordII_iff_labelII m n r).mp h

theorem IsCoordII.reduced_iff {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    Nat.Coprime m n ↔ Nat.Coprime m r.e := reducedII_iff h.label

theorem IsCoordII.valid {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    IsII m n (tripleII n r) ∧ (tripleII n r).y ≤ (tripleII n r).z :=
  h.label.valid

theorem decodeII_realize {m n : Nat} {p : Params} {e : Nat}
    (h : LabelII m n p e) : decodeII n (realizeII n p) = coordOfII p e := by
  unfold decodeII
  rw [recoverII_realize h.good.1]
  obtain ⟨_,_,_,_,hc,_,_,_,_,ce,_⟩ := h
  dsimp only
  rw [← ce, Nat.mul_div_cancel_left _ hc]

theorem decodeII_tripleII {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    decodeII n (tripleII n r) = r := decodeII_realize h.label

theorem decodeII_valid {m n : Nat} {t : Triple} (h : IsII m n t ∧ t.y ≤ t.z) :
    IsCoordII m n (decodeII n t) ∧ tripleII n (decodeII n t) = t := by
  obtain ⟨p,e,hp,he,_⟩ := (ordered_labelsII m n t).mp h
  rw [← he,decodeII_realize hp]
  exact ⟨hp.coord,by unfold tripleII; rw [hp.params_eq]⟩

/-- The literal quadruple in (II) exists and is unique, for the original
ordered triple and without any assumption that m/n is reduced. -/
theorem typeII_coordinates (m n : Nat) (t : Triple) :
    (IsII m n t ∧ t.y ≤ t.z) ↔
    ∃ r, IsCoordII m n r ∧ tripleII n r = t ∧
      ∀ s, IsCoordII m n s → tripleII n s = t → s = r := by
  constructor
  · intro h
    obtain ⟨hr,he⟩ := decodeII_valid h
    refine ⟨decodeII n t,hr,he,?_⟩
    intro s hs eq
    rw [← eq,decodeII_tripleII hs]
  · rintro ⟨r,hr,he,_⟩
    rw [← he]
    exact hr.valid

/-- The reduced subproblem is represented by the single extra test (m,e)=1. -/
theorem typeII_reduced_coordinates (m n : Nat) (t : Triple) :
    (IsII m n t ∧ t.y ≤ t.z ∧ Nat.Coprime m n) ↔
    ∃ r, IsCoordII m n r ∧ Nat.Coprime m r.e ∧ tripleII n r = t ∧
      ∀ s, IsCoordII m n s → tripleII n s = t → s = r := by
  constructor
  · rintro ⟨h,ord,red⟩
    obtain ⟨r,hr,he,hu⟩ := (typeII_coordinates m n t).mp ⟨h,ord⟩
    exact ⟨r,hr,hr.reduced_iff.mp red,he,hu⟩
  · rintro ⟨r,hr,red,he,_⟩
    rw [← he]
    exact ⟨hr.valid.1,hr.valid.2,hr.reduced_iff.mpr red⟩

abbrev OrderedII (m n : Nat) := {t : Triple // IsII m n t ∧ t.y ≤ t.z}
abbrev CoordinatesII (m n : Nat) := {r : CoordII // IsCoordII m n r}

def toOrderedII {m n : Nat} (r : CoordinatesII m n) : OrderedII m n :=
  ⟨tripleII n r.val,r.property.valid⟩

def toCoordinatesII {m n : Nat} (t : OrderedII m n) : CoordinatesII m n :=
  ⟨decodeII n t.val,(decodeII_valid t.property).1⟩

theorem typeII_leftInverse (m n : Nat) :
    Function.LeftInverse (@toCoordinatesII m n) (@toOrderedII m n) := by
  intro r
  exact Subtype.ext (decodeII_tripleII r.property)

theorem typeII_rightInverse (m n : Nat) :
    Function.RightInverse (@toCoordinatesII m n) (@toOrderedII m n) := by
  intro t
  exact Subtype.ext (decodeII_valid t.property).2

theorem typeII_bijection (m n : Nat) :
    Function.Injective (@toOrderedII m n) ∧ Function.Surjective (@toOrderedII m n) :=
  ⟨(typeII_leftInverse m n).injective,(typeII_rightInverse m n).surjective⟩

/-- Exact form of the relation between n and the size of the box. -/
theorem IsCoordII.balance {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    n + r.e + m*r.a*r.a*r.d = m*r.a*r.c*r.d*r.e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ce,ne,_⟩ := h.label
  change r.c*r.e = r.a+r.params.b at ce
  change n+r.e = m*r.a*r.params.b*r.d at ne
  calc
    _ = m*r.a*r.d*(r.a+r.params.b) := by rw [ne]; grind
    _ = _ := by rw [← ce]; grind

/-- This pair includes the cleared inequality n/(macde) >= 1/2 - 1/(macd).
It holds even when macd is small. -/
theorem IsCoordII.size {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    n + r.e ≤ m*r.a*r.c*r.d*r.e ∧
    m*r.a*r.c*r.d*r.e ≤ 2*(n+r.e) := by
  have eq := h.balance
  obtain ⟨_,_,_,_,_,_,_,_,ord,_⟩ := h
  have twice : 2*(m*r.a*r.a*r.d) ≤ m*r.a*r.c*r.d*r.e := by
    calc
      _ = (m*r.a*r.d)*(2*r.a) := by grind
      _ ≤ (m*r.a*r.d)*(r.c*r.e) := Nat.mul_le_mul_left _ ord
      _ = _ := by grind
  omega

theorem IsCoordII.two_le {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    2 ≤ m*r.a*r.c*r.d := by
  have lower := h.size.1
  have hn := h.2.1
  have lt : 1 * r.e < m*r.a*r.c*r.d*r.e := by omega
  exact Nat.lt_of_mul_lt_mul_right lt

/-- Uniform constants for the nonexceptional Type II box. -/
theorem short_edgeII {m n : Nat} {r : CoordII} (h : IsCoordII m n r)
    (big : 3 ≤ m*r.a*r.c*r.d) :
    n < m*r.a*r.c*r.d*r.e ∧ m*r.a*r.c*r.d*r.e ≤ 6*n ∧
    r.e ≤ 2*n ∧ m*r.a*r.a*r.d ≤ 3*n := by
  have bounds := h.size
  have eq := h.balance
  have he := h.2.2.2.2.2.1
  have gt := Nat.mul_le_mul_right r.e big
  omega

theorem IsCoordII.small_eq {m n : Nat} {r : CoordII} (h : IsCoordII m n r)
    (small : m*r.a*r.c*r.d ≤ 2) :
    m*r.a*r.c*r.d = 2 ∧ r.e = n + m*r.a*r.a*r.d ∧
    r.a*r.c ≤ 2 ∧ r.a ≤ 2 ∧ r.c ≤ 2 := by
  have two := h.two_le
  have exactTwo : m*r.a*r.c*r.d = 2 := by omega
  have eq := h.balance
  rw [exactTwo] at eq
  obtain ⟨hm,_,ha,hc,hd,_⟩ := h
  have bound : r.a*r.c ≤ 2 := by
    calc
      _ ≤ m*r.a*r.c := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hm)
      _ ≤ m*r.a*r.c*r.d := Nat.le_mul_of_pos_right _ hd
      _ = _ := exactTwo
  exact ⟨exactTwo,by omega,bound,
    Nat.le_trans (Nat.le_mul_of_pos_right _ hc) bound,
    Nat.le_trans (Nat.le_mul_of_pos_left _ ha) bound⟩

/-- Including the small cases, macde never exceeds 10n. -/
theorem all_edgesII {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    n < m*r.a*r.c*r.d*r.e ∧ m*r.a*r.c*r.d*r.e ≤ 10*n := by
  by_cases small : m*r.a*r.c*r.d ≤ 2
  · obtain ⟨eq,ee,_,ha,_⟩ := h.small_eq small
    have hn := h.2.1
    have hc := h.2.2.2.1
    have k : m*r.a*r.a*r.d ≤ 4 := by
      calc
        _ ≤ m*r.a*r.a*r.d*r.c := Nat.le_mul_of_pos_right _ hc
        _ = (m*r.a*r.c*r.d)*r.a := by grind
        _ ≤ 2*2 := Nat.mul_le_mul small ha
        _ = 4 := rfl
    rw [eq]
    omega
  · have large := short_edgeII h (by omega)
    omega

/-- The product of lower coordinates in the logarithmic domain has
a uniform bound, with and without the exceptional range. -/
theorem IsCoordII.coordinate_bounds {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    r.a ≤ 10*n ∧ r.c ≤ 10*n ∧ r.d ≤ 10*n ∧ r.e ≤ 10*n ∧
    m*r.a*r.a*r.d ≤ 5*n := by
  have prod := (all_edgesII h).2
  have balance := h.balance
  have size := h.size.2
  obtain ⟨hm,_,ha,hc,hd,he,_⟩ := h
  have first := Nat.mul_pos hm ha
  have second := Nat.mul_pos first hc
  have third := Nat.mul_pos second hd
  have p := Nat.le_trans (Nat.le_mul_of_pos_right _ he) prod
  have q := Nat.le_trans (Nat.le_mul_of_pos_right _ hd) p
  have u := Nat.le_trans (Nat.le_mul_of_pos_right _ hc) q
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ hm) u,
    Nat.le_trans (Nat.le_mul_of_pos_left _ first) q,
    Nat.le_trans (Nat.le_mul_of_pos_left _ second) p,
    Nat.le_trans (Nat.le_mul_of_pos_left _ third) prod,by omega⟩

/-- Precisely the ties retained by the weak order y <= z. -/
theorem tie_iffII {m n : Nat} {r : CoordII} (h : IsCoordII m n r) :
    (tripleII n r).y = (tripleII n r).z ↔ r.a = 1 ∧ r.c*r.e = 2 := by
  have lab := h.label
  have ab := (pairwiseII lab.good.1).1
  obtain ⟨_,hn,_,_,hc,hd,_,_,_,ce,_⟩ := lab
  change r.c*r.e = r.a+r.params.b at ce
  change Nat.Coprime r.a r.params.b at ab
  change n*(r.d*r.c*r.a) = n*(r.d*r.c*r.params.b) ↔ _
  constructor
  · intro eq
    have E : r.a = r.params.b :=
      Nat.mul_left_cancel (Nat.mul_pos hd hc) (Nat.mul_left_cancel hn eq)
    rw [Nat.coprime_iff_gcd_eq_one,← E,Nat.gcd_self] at ab
    omega
  · rintro ⟨ha,hce⟩
    have E : r.a = r.params.b := by omega
    rw [E]

/-! Explicit O(X) bounds on the two exceptional sets. The counts below use
lists of distinct original (n,x,y,z) tuples. There is no assumption of
distinctness of any coordinate within a solution. -/

/-- One counted row, including its input denominator. -/
structure EntryII where
  n : Nat
  t : Triple
  deriving DecidableEq, Repr

namespace EntryII

def coord (u : EntryII) : CoordII := decodeII u.n u.t

def Valid (m X : Nat) (u : EntryII) : Prop :=
  u.n ≤ X ∧ IsII m u.n u.t ∧ u.t.y ≤ u.t.z

def Small (m X : Nat) (u : EntryII) : Prop :=
  Valid m X u ∧ m*u.coord.a*u.coord.c*u.coord.d ≤ 2

def Tied (m X : Nat) (u : EntryII) : Prop :=
  Valid m X u ∧ u.t.y = u.t.z

theorem Valid.coord_ok {m X : Nat} {u : EntryII} (h : Valid m X u) :
    IsCoordII m u.n u.coord := (decodeII_valid h.2).1

theorem Valid.recover {m X : Nat} {u : EntryII} (h : Valid m X u) :
    tripleII u.n u.coord = u.t := (decodeII_valid h.2).2

theorem Valid.eq_of_coord {m X : Nat} {u v : EntryII}
    (hu : Valid m X u) (hv : Valid m X v)
    (en : u.n = v.n) (er : u.coord = v.coord) : u = v := by
  have et : u.t = v.t := hu.recover.symm.trans (by rw [en, er]; exact hv.recover)
  cases u
  cases v
  simp only [EntryII.mk.injEq]
  exact ⟨en,et⟩

private theorem coords_ext {r s : CoordII} (ha : r.a = s.a) (hc : r.c = s.c)
    (hd : r.d = s.d) (he : r.e = s.e) : r = s := by
  cases r
  cases s
  simp only [CoordII.mk.injEq]
  exact ⟨ha,hc,hd,he⟩

/-- When macd = 2, the only possible pairs (a,c) are (1,1), (2,1), (1,2).
At a given m,n the pair determines d by the product and e by balance. -/
theorem Small.pairs {m X : Nat} {u : EntryII} (h : Small m X u) :
    (u.coord.a = 1 ∧ u.coord.c = 1) ∨
    (u.coord.a = 2 ∧ u.coord.c = 1) ∨
    (u.coord.a = 1 ∧ u.coord.c = 2) := by
  have hc := h.1.coord_ok
  obtain ⟨_,_,ac,_,_⟩ := hc.small_eq h.2
  have a := hc.2.2.1
  have c := hc.2.2.2.1
  have aa := Nat.le_trans (Nat.le_mul_of_pos_right _ c) ac
  have cc := Nat.le_trans (Nat.le_mul_of_pos_left _ a) ac
  have reject : ¬(u.coord.a = 2 ∧ u.coord.c = 2) := by
    rintro ⟨ha,hc'⟩
    rw [ha,hc'] at ac
    omega
  omega

def smallCode (u : EntryII) : Nat :=
  3*(u.n-1) + (u.coord.a-1) + 2*(u.coord.c-1)

theorem Small.code_lt {m X : Nat} {u : EntryII} (hu : Small m X u) :
    u.smallCode < 3*X := by
  have cases' := hu.pairs
  have hx := hu.1.1
  have hn := hu.1.coord_ok.2.1
  unfold smallCode
  omega

theorem Small.code_inj {m X : Nat} {u v : EntryII}
    (hu : Small m X u) (hv : Small m X v)
    (eq : u.smallCode = v.smallCode) : u = v := by
  have h := hu.1.coord_ok
  have k := hv.1.coord_ok
  have hp := hu.pairs
  have kp := hv.pairs
  have hn := h.2.1
  have kn := k.2.1
  unfold smallCode at eq
  have en : u.n = v.n := by omega
  have ea : u.coord.a = v.coord.a := by omega
  have ec : u.coord.c = v.coord.c := by omega
  obtain ⟨m1,e1,_⟩ := h.small_eq hu.2
  obtain ⟨m2,e2,_⟩ := k.small_eq hv.2
  rw [ea,ec] at m1
  have ed := Nat.mul_left_cancel
    (Nat.mul_pos (Nat.mul_pos k.1 k.2.2.1) k.2.2.2.1) (m1.trans m2.symm)
  have ee : u.coord.e = v.coord.e := by rw [e1,e2,en,ea,ed]
  exact hu.1.eq_of_coord hv.1 en (coords_ext ea ec ed ee)

/-- Ties have a=b=1, ce=2, and md=n+e. -/
theorem Tied.data {m X : Nat} {u : EntryII} (h : Tied m X u) :
    u.coord.a = 1 ∧ u.coord.c*u.coord.e = 2 ∧
      u.n+u.coord.e = m*u.coord.d ∧ 1 ≤ u.coord.e ∧ u.coord.e ≤ 2 := by
  have hc := h.1.coord_ok
  have eq : (tripleII u.n u.coord).y = (tripleII u.n u.coord).z := by
    rw [h.1.recover]
    exact h.2
  obtain ⟨a,ce⟩ := (tie_iffII hc).mp eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ne,_⟩ := hc.label
  have cp := hc.2.2.2.1
  have ep := hc.2.2.2.2.2.1
  have bound := Nat.le_mul_of_pos_left u.coord.e cp
  change u.n+u.coord.e =
    m*u.coord.a*(u.coord.c*u.coord.e-u.coord.a)*u.coord.d at ne
  rw [a,ce] at ne
  simp only [Nat.reduceSub,Nat.mul_one] at ne
  exact ⟨a,ce,ne,ep,by omega⟩

def tieCode (u : EntryII) : Nat := 2*(u.n-1) + (u.coord.e-1)

theorem Tied.code_lt {m X : Nat} {u : EntryII} (hu : Tied m X u) :
    u.tieCode < 2*X := by
  have facts := hu.data
  have hx := hu.1.1
  have hn := hu.1.coord_ok.2.1
  unfold tieCode
  omega

theorem Tied.code_inj {m X : Nat} {u v : EntryII}
    (hu : Tied m X u) (hv : Tied m X v)
    (eq : u.tieCode = v.tieCode) : u = v := by
  obtain ⟨ua,uc,ue,_,_⟩ := hu.data
  obtain ⟨va,vc,ve,_,_⟩ := hv.data
  have hn := hu.1.coord_ok.2.1
  have kn := hv.1.coord_ok.2.1
  unfold tieCode at eq
  have en : u.n = v.n := by omega
  have ee : u.coord.e = v.coord.e := by omega
  rw [ee] at uc
  rw [en,ee] at ue
  have ec := Nat.mul_right_cancel hv.1.coord_ok.2.2.2.2.2.1 (uc.trans vc.symm)
  have ed := Nat.mul_left_cancel hv.1.coord_ok.1 (ue.symm.trans ve)
  exact hu.1.eq_of_coord hv.1 en (coords_ext (ua.trans va.symm) ec ed ee)

end EntryII

/-- Distinct rows with a bounded injective code have a finite count bound. -/
theorem count_by_codeII {α : Type} {P : α → Prop} {M : Nat} (code : α → Nat)
    (bound : ∀ {x}, P x → code x < M)
    (inj : ∀ {x y}, P x → P y → code x = code y → x = y)
    (rows : List α) (nd : rows.Nodup) (valid : ∀ x ∈ rows, P x) :
    rows.length ≤ M := by
  have noDup : (rows.map code).Nodup := by
    induction rows with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
      have tail : ∀ x ∈ l, P x := fun x hx => valid x (List.mem_cons_of_mem a hx)
      apply List.nodup_cons.mpr
      refine ⟨?_,ih nl tail⟩
      intro mem
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
      have ba := inj (tail b hb) (valid a List.mem_cons_self) eq
      exact na (ba ▸ hb)
  have sub : rows.map code ⊆ List.range M := by
    intro k hk
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp hk
    rw [← ea]
    exact List.mem_range.mpr (bound (valid a ha))
  simpa only [List.length_map,List.length_range] using noDup.length_le_of_subset sub

/-- The exceptional rows macd <= 2 cost at most 3X at fixed m. -/
theorem small_rowsII (m X : Nat) (rows : List EntryII)
    (nd : rows.Nodup) (valid : ∀ u ∈ rows, EntryII.Small m X u) :
    rows.length ≤ 3*X :=
  count_by_codeII EntryII.smallCode EntryII.Small.code_lt
    EntryII.Small.code_inj rows nd valid

/-- The diagonal costs at most 2X at fixed m. -/
theorem tied_rowsII (m X : Nat) (rows : List EntryII)
    (nd : rows.Nodup) (valid : ∀ u ∈ rows, EntryII.Tied m X u) :
    rows.length ≤ 2*X :=
  count_by_codeII EntryII.tieCode EntryII.Tied.code_lt
    EntryII.Tied.code_inj rows nd valid

/-! Executable finite lists for the exceptional counts. Each list has a
proved membership equivalence, has no repetitions and satisfies its bound.
No list of solutions is required as input. -/
namespace EntryII

private def validDec (m X : Nat) (u : EntryII) : Decidable (Valid m X u) := by
  unfold Valid IsII
  infer_instance

private abbrev smallDec (m X : Nat) : DecidablePred (Small m X) := fun u => by
  letI := validDec m X u
  unfold Small
  infer_instance

private abbrev tiedDec (m X : Nat) : DecidablePred (Tied m X) := fun u => by
  letI := validDec m X u
  unfold Tied
  infer_instance

private def checkedII (P : EntryII → Prop) [DecidablePred P]
    (code : EntryII → Nat) (back : Nat → EntryII) (i : Nat) : Option EntryII :=
  if P (back i) ∧ code (back i) = i then some (back i) else none

private theorem checkedII_spec (P : EntryII → Prop) [DecidablePred P]
    (code : EntryII → Nat) (back : Nat → EntryII) (i : Nat) (u : EntryII) :
    checkedII P code back i = some u ↔ P u ∧ code u = i ∧ back i = u := by
  unfold checkedII
  split
  · rename_i h
    constructor
    · intro eq
      cases eq
      exact ⟨h.1,h.2,rfl⟩
    · intro w
      rw [w.2.2]
  · rename_i h
    constructor
    · intro eq
      cases eq
    · rintro ⟨pu,ci,hi⟩
      exact False.elim (h (by rw [hi]; exact ⟨pu,ci⟩))

private theorem enumerateII_spec (P : EntryII → Prop) [DecidablePred P]
    (code : EntryII → Nat) (back : Nat → EntryII) (M : Nat)
    (bound : ∀ {u}, P u → code u < M)
    (inv : ∀ {u}, P u → back (code u) = u) :
    let rows := (List.range M).filterMap (checkedII P code back)
    (∀ u, u ∈ rows ↔ P u) ∧ rows.Nodup ∧ rows.length ≤ M := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i,_,h⟩
      exact ((checkedII_spec P code back i u).mp h).1
    · intro hu
      exact ⟨code u,List.mem_range.mpr (bound hu),
        (checkedII_spec P code back (code u) u).mpr ⟨hu,rfl,inv hu⟩⟩
  · apply List.Pairwise.filterMap (R := fun i j => i ≠ j) _ _ List.nodup_range
    intro i j ij u hu v hv uv
    have ei := ((checkedII_spec P code back i u).mp hu).2.1
    have ej := ((checkedII_spec P code back j v).mp hv).2.1
    exact ij (ei.symm.trans ((congrArg code uv).trans ej))
  · simpa only [List.length_range] using
      List.length_filterMap_le (checkedII P code back) (List.range M)

def fromSmallCode (m i : Nat) : EntryII :=
  let n := i / 3 + 1
  let a := if i % 3 = 1 then 2 else 1
  let c := if i % 3 = 2 then 2 else 1
  let d := 2 / (m*a*c)
  let e := n + m*a*a*d
  ⟨n,tripleII n ⟨a,c,d,e⟩⟩

def fromTieCode (m i : Nat) : EntryII :=
  let n := i / 2 + 1
  let e := i % 2 + 1
  ⟨n,tripleII n ⟨1,2/e,(n+e)/m,e⟩⟩

private theorem Small.from_code {m X : Nat} {u : EntryII} (h : Small m X u) :
    fromSmallCode m u.smallCode = u := by
  have hc := h.1.coord_ok
  have hn := hc.2.1
  have pairs := h.pairs
  have en : u.smallCode/3 + 1 = u.n := by unfold smallCode; omega
  have ea : (if u.smallCode % 3 = 1 then 2 else 1) = u.coord.a := by
    unfold smallCode
    split <;> omega
  have ec : (if u.smallCode % 3 = 2 then 2 else 1) = u.coord.c := by
    unfold smallCode
    split <;> omega
  obtain ⟨eq,ee,_⟩ := hc.small_eq h.2
  have ed : 2/(m*u.coord.a*u.coord.c) = u.coord.d :=
    Nat.div_eq_of_eq_mul_right
      (Nat.mul_pos (Nat.mul_pos hc.1 hc.2.2.1) hc.2.2.2.1) eq.symm
  dsimp only [fromSmallCode]
  rw [en,ea,ec,ed,← ee]
  change EntryII.mk u.n (tripleII u.n u.coord) = u
  rw [h.1.recover]

private theorem Tied.from_code {m X : Nat} {u : EntryII} (h : Tied m X u) :
    fromTieCode m u.tieCode = u := by
  obtain ⟨a,ce,ne,_,_⟩ := h.data
  have hc := h.1.coord_ok
  have hn := hc.2.1
  have en : u.tieCode/2 + 1 = u.n := by unfold tieCode; omega
  have ee : u.tieCode%2 + 1 = u.coord.e := by unfold tieCode; omega
  have ec : 2/u.coord.e = u.coord.c :=
    Nat.div_eq_of_eq_mul_left hc.2.2.2.2.2.1 ce.symm
  have ed : (u.n+u.coord.e)/m = u.coord.d :=
    Nat.div_eq_of_eq_mul_right hc.1 ne
  dsimp only [fromTieCode]
  rw [en,ee,ec,ed,← a]
  change EntryII.mk u.n (tripleII u.n u.coord) = u
  rw [h.1.recover]

def smallRows (m X : Nat) : List EntryII :=
  letI := smallDec m X
  (List.range (3*X)).filterMap (checkedII (Small m X) smallCode (fromSmallCode m))

def tiedRows (m X : Nat) : List EntryII :=
  letI := tiedDec m X
  (List.range (2*X)).filterMap (checkedII (Tied m X) tieCode (fromTieCode m))

theorem smallRows_spec (m X : Nat) :
    (∀ u, u ∈ smallRows m X ↔ Small m X u) ∧
    (smallRows m X).Nodup ∧ (smallRows m X).length ≤ 3*X := by
  letI := smallDec m X
  exact enumerateII_spec (Small m X) smallCode (fromSmallCode m) (3*X)
    Small.code_lt Small.from_code

theorem tiedRows_spec (m X : Nat) :
    (∀ u, u ∈ tiedRows m X ↔ Tied m X u) ∧
    (tiedRows m X).Nodup ∧ (tiedRows m X).length ≤ 2*X := by
  letI := tiedDec m X
  exact enumerateII_spec (Tied m X) tieCode (fromTieCode m) (2*X)
    Tied.code_lt Tied.from_code

end EntryII

/-- The two exceptional sets need not be disjoint. This bound counts
their union without relying on a disjointness assumption. -/
theorem exceptional_rowsII (m X : Nat) (rows : List EntryII)
    (nd : rows.Nodup)
    (valid : ∀ u ∈ rows, EntryII.Small m X u ∨ EntryII.Tied m X u) :
    rows.length ≤ 5*X := by
  have s := EntryII.smallRows_spec m X
  have t := EntryII.tiedRows_spec m X
  have sub : rows ⊆ EntryII.smallRows m X ++ EntryII.tiedRows m X := by
    intro u hu
    rw [List.mem_append,s.1,t.1]
    exact valid u hu
  have bound := nd.length_le_of_subset sub
  rw [List.length_append] at bound
  have s' := s.2.2
  have t' := t.2.2
  omega

namespace EntryII

/-- Restore the two fixed positions in the definition of F_II. -/
def swapYZ (u : EntryII) : EntryII := ⟨u.n,⟨u.t.x,u.t.z,u.t.y⟩⟩

theorem swapYZ_twice (u : EntryII) : u.swapYZ.swapYZ = u := rfl

theorem swapYZ_sol {m : Nat} {u : EntryII} (h : IsII m u.n u.t) :
    IsII m u.swapYZ.n u.swapYZ.t := by
  obtain ⟨hm,hn,hx,hy,hz,dy,dz,cop,eq⟩ := h
  refine ⟨hm,hn,hx,hz,hy,dz,dy,cop,?_⟩
  simp only [swapYZ]
  rw [Nat.mul_right_comm (m*u.t.x),Nat.mul_comm u.t.z u.t.y,
    Nat.add_comm u.t.z u.t.y,eq]

def bothOrders (rows : List EntryII) : List EntryII :=
  rows ++ (rows.filter fun u => decide (u.t.y ≠ u.t.z)).map swapYZ

theorem bothOrders_length (rows : List EntryII) :
    (bothOrders rows).length + (rows.filter fun u => decide (u.t.y = u.t.z)).length =
    2*rows.length := by
  simp only [bothOrders,List.length_append,List.length_map]
  induction rows with
  | nil => rfl
  | cons u l ih =>
    by_cases eq : u.t.y = u.t.z <;> simp [eq] at ih ⊢ <;> omega

theorem bothOrders_nodup (rows : List EntryII) (nd : rows.Nodup)
    (ord : ∀ u ∈ rows, u.t.y ≤ u.t.z) : (bothOrders rows).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd,?_,?_⟩
  · apply List.Pairwise.map (R := fun a b => a ≠ b) swapYZ _ (nd.sublist List.filter_sublist)
    intro a b ne h
    exact ne (congrArg swapYZ h)
  · intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hu,ne⟩ := List.mem_filter.mp hu
    have uv := ord u hu
    have vu := ord a ha
    rw [hab] at vu
    exact of_decide_eq_true ne (Nat.le_antisymm uv vu)

/-- The input restriction may be a singleton, a dyadic interval, a residue
class or any other condition on n. Diagonal entries occur only once. -/
theorem bothOrders_mem (m : Nat) (P : Nat → Prop) (rows : List EntryII)
    (spec : ∀ u, u ∈ rows ↔ P u.n ∧ IsII m u.n u.t ∧ u.t.y ≤ u.t.z)
    (u : EntryII) : u ∈ bothOrders rows ↔ P u.n ∧ IsII m u.n u.t := by
  rw [bothOrders,List.mem_append]
  constructor
  · rintro (hu | hu)
    · exact ⟨((spec u).mp hu).1,((spec u).mp hu).2.1⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      obtain ⟨pv,vv,_⟩ := (spec v).mp (List.mem_filter.mp hv).1
      exact ⟨pv,swapYZ_sol vv⟩
  · rintro ⟨pu,vu⟩
    by_cases ord : u.t.y ≤ u.t.z
    · exact Or.inl ((spec u).mpr ⟨pu,vu,ord⟩)
    · have lt := Nat.lt_of_not_ge ord
      right
      exact List.mem_map.mpr ⟨u.swapYZ,List.mem_filter.mpr
        ⟨(spec u.swapYZ).mpr ⟨pu,swapYZ_sol vu,Nat.le_of_lt lt⟩,
        decide_eq_true (Nat.ne_of_lt lt)⟩,rfl⟩

/-- Full fixed-position bound, allowing either order of the last two
denominators. The small-height condition is tested in sorted order. -/
theorem full_exceptional_rows (m X : Nat) (rows : List EntryII)
    (nd : rows.Nodup)
    (valid : ∀ u ∈ rows, Small m X u ∨ Small m X u.swapYZ ∨ Tied m X u) :
    rows.length ≤ 8*X := by
  have s := smallRows_spec m X
  have t := tiedRows_spec m X
  have sub : rows ⊆ smallRows m X ++ (smallRows m X).map swapYZ ++ tiedRows m X := by
    intro u hu
    rw [List.mem_append,List.mem_append,s.1,t.1]
    rcases valid u hu with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨u.swapYZ,(s.1 _).mpr h,rfl⟩))
    · exact Or.inr h
  have bound := nd.length_le_of_subset sub
  rw [List.length_append,List.length_append,List.length_map] at bound
  have sb := s.2.2
  have tb := t.2.2
  omega

end EntryII

/-! Closed examples exercise the definitions and the two explicit maps. -/

example : IsII 4 7 ⟨2,21,42⟩ := by simp [IsII,Nat.Coprime]
example : IsCoordII 4 7 ⟨1,3,1,1⟩ := by simp [IsCoordII,Nat.Coprime]
example : tripleII 7 ⟨1,3,1,1⟩ = ⟨2,21,42⟩ := rfl
example : decodeII 7 ⟨2,21,42⟩ = ⟨1,3,1,1⟩ := by decide
example : IsII 4 7 ⟨2,42,21⟩ := by simp [IsII,Nat.Coprime]
example : ¬(IsII 4 7 ⟨2,42,21⟩ ∧ (42 : Nat) ≤ 21) := by simp

-- A genuine tie. The denominator n may be composite and share a factor with c.
example : IsII 7 6 ⟨1,12,12⟩ := by simp [IsII,Nat.Coprime]
example : IsCoordII 7 6 ⟨1,2,1,1⟩ := by simp [IsCoordII,Nat.Coprime]
-- The input fraction need not be reduced.
example : IsII 4 8 ⟨3,8,24⟩ := by simp [IsII,Nat.Coprime]
example : IsCoordII 4 8 ⟨1,1,1,4⟩ := by simp [IsCoordII,Nat.Coprime]
example : Nat.gcd 4 8 = Nat.gcd 4 4 ∧ Nat.gcd 4 8 ≠ 1 := by decide
-- The constant 10 in the unrestricted size bound occurs for m=n=1.
example : IsCoordII 1 1 ⟨2,1,1,5⟩ := by simp [IsCoordII,Nat.Coprime]
example : tripleII 1 ⟨2,1,1,5⟩ = ⟨6,2,3⟩ := rfl
example : (1*2*1*1*5 : Nat) = 10*1 := rfl
example : IsII 3 1 ⟨1,1,1⟩ := by simp [IsII,Nat.Coprime]
-- The equation alone, or one divisible denominator alone, does not suffice.
example : ¬ IsII 3 2 ⟨2,2,2⟩ := by simp [IsII,Nat.Coprime]
example : ¬ IsII 4 7 ⟨3,14,6⟩ := by simp [IsII,Nat.Coprime]
example : ¬ IsII 4 7 ⟨2,14,21⟩ := by simp [IsII,Nat.Coprime]
example : ¬ IsII 0 0 ⟨0,0,0⟩ := by simp [IsII]
example : ¬ IsCoordII 1 0 ⟨1,1,1,2⟩ := by simp [IsCoordII]

example : EntryII.smallRows 1 0 = [] := by decide
example : EntryII.tiedRows 1 0 = [] := by decide
example : (⟨1,⟨6,2,3⟩⟩ : EntryII) ∈ EntryII.smallRows 1 1 := by decide
example : (⟨6,⟨1,12,12⟩⟩ : EntryII) ∈ EntryII.tiedRows 7 6 := by decide

example : EntryII.bothOrders [⟨7,⟨2,21,42⟩⟩,⟨6,⟨1,12,12⟩⟩] =
    [⟨7,⟨2,21,42⟩⟩,⟨6,⟨1,12,12⟩⟩,⟨7,⟨2,42,21⟩⟩] := by decide

/-! Dependency report for every public theorem in this module. -/
#print axioms realizeII_valid
#print axioms extractII
#print axioms recoverII_realize
#print axioms unique_paramsII
#print axioms typeII_classification
#print axioms gcd_mn_eq_gcd_meII
#print axioms reducedII_iff
#print axioms gcd_ea_eq_gcd_ebII
#print axioms LabelII.good
#print axioms labelsII_iff
#print axioms pairwiseII
#print axioms LabelII.valid
#print axioms LabelII.unique
#print axioms ordered_labelsII
#print axioms sub_equivII
#print axioms coordII_iff_labelII
#print axioms LabelII.params_eq
#print axioms LabelII.coord
#print axioms IsCoordII.label
#print axioms IsCoordII.reduced_iff
#print axioms IsCoordII.valid
#print axioms decodeII_realize
#print axioms decodeII_tripleII
#print axioms decodeII_valid
#print axioms typeII_coordinates
#print axioms typeII_reduced_coordinates
#print axioms typeII_leftInverse
#print axioms typeII_rightInverse
#print axioms typeII_bijection
#print axioms IsCoordII.balance
#print axioms IsCoordII.size
#print axioms IsCoordII.two_le
#print axioms short_edgeII
#print axioms IsCoordII.small_eq
#print axioms all_edgesII
#print axioms IsCoordII.coordinate_bounds
#print axioms tie_iffII
#print axioms EntryII.Valid.coord_ok
#print axioms EntryII.Valid.recover
#print axioms EntryII.Valid.eq_of_coord
#print axioms EntryII.Small.pairs
#print axioms EntryII.Small.code_lt
#print axioms EntryII.Small.code_inj
#print axioms EntryII.Tied.data
#print axioms EntryII.Tied.code_lt
#print axioms EntryII.Tied.code_inj
#print axioms count_by_codeII
#print axioms small_rowsII
#print axioms tied_rowsII
#print axioms EntryII.smallRows_spec
#print axioms EntryII.tiedRows_spec
#print axioms exceptional_rowsII
#print axioms EntryII.swapYZ_twice
#print axioms EntryII.swapYZ_sol
#print axioms EntryII.bothOrders_length
#print axioms EntryII.bothOrders_nodup
#print axioms EntryII.bothOrders_mem
#print axioms EntryII.full_exceptional_rows

end Egyptian
