import SignedBezout

set_option warningAsError true

/-!
Integer progression algebra for the two parameter equations.
All variables, including the progression index, range over Int.
The identities make sense before the positivity and gcd filters on moving rows.
The fixed labels are those of the seven lines in the paper, in that order.
-/
namespace Egyptian.Progressions

/-- Signed Bezout identity. -/
def UnitPair (a b : Int) : Prop := ∃ u v : Int, a*u + b*v = 1

theorem unitPair_iff {a b : Int} : UnitPair a b ↔ Int.gcd a b = 1 := by
  constructor
  · rintro ⟨u,v,h⟩
    have hd : (↑(Int.gcd a b) : Int) ∣ (1:Int) := by
      rw [← h]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left a b))
        (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right a b))
    exact Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hd)
  · intro h
    obtain ⟨u,v,w⟩ := SignedBezout.bezout a b
    exact ⟨u,v,by simpa [h] using w⟩

namespace UnitPair
variable {a b c x : Int}

theorem swap (h : UnitPair a b) : UnitPair b a := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨v,u,by grind⟩

theorem neg (h : UnitPair a b) : UnitPair (-a) b := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨-u,v,by grind⟩

theorem add (h : UnitPair a b) (k : Int) : UnitPair (a+b*k) b := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨u,v-k*u,by grind⟩

theorem factor (h : UnitPair a (b*c)) : UnitPair a b := by
  obtain ⟨u,v,w⟩ := h
  exact ⟨u,c*v,by grind⟩

theorem of_dvd (h : UnitPair a b) (d : c ∣ b) : UnitPair a c := by
  obtain ⟨k,hk⟩ := d
  rw [hk] at h
  exact h.factor

theorem prod (h : UnitPair a b) (j : UnitPair a c) : UnitPair a (b*c) := by
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨s,t,hs⟩ := j
  refine ⟨u + b*v*s,v*t,?_⟩
  calc
    _ = a*u+b*v*(a*s+c*t) := by grind
    _ = 1 := by rw [hs,Int.mul_one,hu]

theorem cancel (h : UnitPair a b) (d : b ∣ a*x) : b ∣ x := by
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨k,hk⟩ := d
  exact ⟨u*k+v*x,by grind⟩
end UnitPair

/-- The progression has exactly the classes C, with a canonical unit origin. -/
def Classes (C : Int → Prop) (M p : Int) : Prop :=
  0 < M ∧ 0 ≤ p ∧ p < M ∧ Int.gcd p M = 1 ∧
  ∀ n : Int, C n ↔ ∃ r : Int, n = p+M*r

private theorem canonical {C : Int → Prop} {M t : Int}
    (hM : 0 < M) (ht : UnitPair t M)
    (cp : ∀ n : Int, C n ↔ ∃ r : Int, n = t+M*r) :
    ∃ p : Int, Classes C M p ∧ C p := by
  let p := t%M
  have he : p+M*(t/M) = t := Int.emod_add_mul_ediv t M
  have up : UnitPair p M := by
    have e : p = t+M*(-(t/M)) := by grind
    rw [e]
    exact ht.add _
  have c : ∀ n : Int, C n ↔ ∃ r : Int, n = p+M*r := by
    intro n
    rw [cp n]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨t/M+r,by grind⟩
    · rintro ⟨r,hr⟩
      exact ⟨r-t/M,by grind⟩
  exact ⟨p,⟨hM,Int.emod_nonneg _ (Int.ne_of_gt hM),Int.emod_lt_of_pos _ hM,
    unitPair_iff.mp up,c⟩,(c p).mpr ⟨0,by grind⟩⟩

private theorem coset {M t : Int} (hM : 0 < M) (ht : UnitPair t M) :
    ∃ p : Int, Classes (fun n => M ∣ n-t) M p ∧ M ∣ p-t := by
  apply canonical hM ht
  intro n
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,by grind⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,by grind⟩

theorem unique_index {C : Int → Prop} {M p : Int} (h : Classes C M p)
    (n r s : Int) (hr : n=p+M*r) (hs : n=p+M*s) : r=s :=
  Int.eq_of_mul_eq_mul_left (Int.ne_of_gt h.1) (by omega)

/-- The algebraic rows. No interval, positivity or gcd tests are hidden. -/
def First (m n a b c d e f : Int) : Prop :=
  b = c*e-a ∧ e*f = m*a^2*d+1 ∧ n = m*a*d*c-f

def Second (m n a b c d e f : Int) : Prop :=
  b = c*e-a ∧ f = m*a*c*d-1 ∧ n = e*f-m*a^2*d

theorem First.aux {m n a b c d e f : Int} (h : First m n a b c d e f) :
    b*f=a*n+c ∧ n*e+1=m*a*b*d ∧ a*n+c=f*b := by
  obtain ⟨hb,he,hn⟩ := h
  grind

theorem Second.aux {m n a b c d e f : Int} (h : Second m n a b c d e f) :
    n+e=m*a*b*d ∧ n+m*a^2*d+e=m*a*d*e*c := by
  obtain ⟨hb,hf,hn⟩ := h
  grind

/-- The four Type I inverse formulas, with exactly the nonzero denominators needed. -/
theorem inverseI {m n a b c d e f : Int} (h : First m n a b c d e f) :
    (m*a*d ≠ 0 → c=(n+f)/(m*a*d)) ∧
    (m*a*c ≠ 0 → d=(n+f)/(m*a*c)) ∧
    (m*c*d ≠ 0 → a=(n+f)/(m*c*d)) ∧
    (m*a*b ≠ 0 → d=(n*e+1)/(m*a*b)) := by
  have hn := h.2.2
  have hi := h.aux.2.1
  refine ⟨?_,?_,?_,?_⟩ <;> intro hm <;> symm <;>
    apply Int.ediv_eq_of_eq_mul_right hm <;> grind

/-- The three Type II inverse formulas. -/
theorem inverseII {m n a b c d e f : Int} (h : Second m n a b c d e f) :
    (m*a*d*e ≠ 0 → c=(n+m*a^2*d+e)/(m*a*d*e)) ∧
    (f ≠ 0 → e=(n+m*a^2*d)/f) ∧
    (m*a*b ≠ 0 → d=(n+e)/(m*a*b)) := by
  have hn := h.2.2
  obtain ⟨hi,hj⟩ := h.aux
  refine ⟨?_,?_,?_⟩ <;> intro hm <;> symm <;>
    apply Int.ediv_eq_of_eq_mul_right hm <;> grind

/-- (i) Fix a,d,f. The free coordinate c has step one. -/
theorem lineI1 {m a d f : Int} (hm : 0 < m) (ha : 0 < a) (hd : 0 < d)
    (hf : 0 < f) (divF : f ∣ m*a^2*d+1) :
    ∃ p c₀ e₀ : Int, Classes (fun n => m*a*d ∣ n+f) (m*a*d) p ∧
      ∀ n b c e : Int, First m n a b c d e f ↔
        ∃ r : Int, n=p+m*a*d*r ∧ c=c₀+r ∧ e=e₀ ∧
          b=c₀*e₀-a+e₀*r := by
  obtain ⟨e₀,he₀⟩ := divF
  have hM := Int.mul_pos (Int.mul_pos hm ha) hd
  have hu : UnitPair (-f) (m*a*d) := ⟨-e₀,-a,by grind⟩
  obtain ⟨p,hp,hh⟩ := coset hM hu
  simp only [Int.sub_neg] at hp hh
  obtain ⟨c₀,hc₀⟩ := hh
  refine ⟨p,c₀,e₀,hp,?_⟩
  intro n b c e
  constructor
  · rintro ⟨hb,he,hn⟩
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨c,by grind⟩
    have hc' : c=c₀+r := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) (by grind)
    have he' : e=e₀ := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hf) (by grind)
    exact ⟨r,hr,hc',he',by grind⟩
  · rintro ⟨r,hr,hc,he,hb⟩
    unfold First
    grind

/-- (ii) The second congruence uses a*n = -c modulo f. -/
theorem lineI2 {m a c f : Int} (hm : 0 < m) (ha : 0 < a) (hc : 0 < c)
    (hf : 0 < f) (hmf : Int.gcd m f = 1) (haf : Int.gcd a f = 1)
    (hcf : Int.gcd c f = 1) :
    ∃ p d₀ e₀ : Int,
      Classes (fun n => m*a*c ∣ n+f ∧ f ∣ a*n+c) (m*a*c*f) p ∧
      ∀ n b d e : Int, First m n a b c d e f ↔
        ∃ r : Int, n=p+m*a*c*f*r ∧ d=d₀+f*r ∧
          e=e₀+m*a^2*r ∧ b=c*e₀-a+c*m*a^2*r := by
  have hm' := (unitPair_iff.mpr hmf).swap
  have ha' := (unitPair_iff.mpr haf).swap
  have hc' := (unitPair_iff.mpr hcf).swap
  have hD := Int.mul_pos (Int.mul_pos hm ha) hc
  have hM := Int.mul_pos hD hf
  have hfa := (hm'.prod ha').prod ha'
  have hfc := (hm'.prod ha').prod hc'
  have hfac := (ha'.prod hfc).swap
  obtain ⟨u,v,hu⟩ := hfa.swap
  let z := m*a*c*(-u)-f
  have hz : a*z+c = f*(c*v-a) := by
    dsimp [z]
    grind
  have hz₁ : UnitPair z (m*a*c) := by
    have eq : z=(-f)+m*a*c*(-u) := by dsimp [z]; grind
    rw [eq]
    exact hfc.neg.add _
  have hz₂ : UnitPair z f := by
    obtain ⟨s,t,hs⟩ := hc'.swap
    exact ⟨-a*s,(c*v-a)*s+t,by grind⟩
  have cl : ∀ n : Int, (m*a*c ∣ n+f ∧ f ∣ a*n+c) ↔
      ∃ r : Int, n=z+m*a*c*f*r := by
    intro n
    constructor
    · rintro ⟨⟨d,hd⟩,⟨j,hj⟩⟩
      have hv : f ∣ a*(m*a*c)*(d+u) := by
        refine ⟨j-(c*v-a),?_⟩
        dsimp [z] at hz
        grind
      obtain ⟨r,hr⟩ := hfac.cancel hv
      exact ⟨r,by dsimp [z]; grind⟩
    · rintro ⟨r,hr⟩
      exact ⟨⟨-u+f*r,by dsimp [z] at hr; grind⟩,⟨c*v-a+a*(m*a*c)*r,by grind⟩⟩
  obtain ⟨p,hp,⟨d₀,hd₀⟩,⟨j,hj⟩⟩ := canonical hM (hz₁.prod hz₂) cl
  clear cl hz₂ hz₁ hz z hu v u hfa hfc hfac hm' ha' hm ha hc hM hmf haf hcf
  have divE : f ∣ c*(m*a^2*d₀+1) := ⟨j+a,by grind⟩
  obtain ⟨e₀,he₀⟩ := hc'.swap.cancel divE
  clear divE hj j hc'
  refine ⟨p,d₀,e₀,hp,?_⟩
  intro n b d e
  constructor
  · intro h
    have hbf := h.aux.2.2
    obtain ⟨hb,he,hn⟩ := h
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨⟨d,by grind⟩,⟨b,hbf⟩⟩
    clear hbf hp
    have hd' : d=d₀+f*r := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hD) (by clear he hb he₀; grind)
    have he' : e=e₀+m*a^2*r := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hf) (by clear hd₀ hn hr hb; rw [hd'] at he; grind)
    exact ⟨r,hr,hd',he',by rw [hb,he']; grind⟩
  · rintro ⟨r,rfl,rfl,rfl,rfl⟩
    unfold First
    grind

/-- (iii) Fix a root t modulo f. It is essential to keep this condition
on the left. The varying a has step f and the quadratic coefficient
of e is m*d*f. -/
theorem lineI3 {m c d f t : Int} (hm : 0 < m) (hc : 0 < c) (hd : 0 < d)
    (hf : 0 < f) (hfc : Int.gcd f (m*c*d) = 1) (ht : f ∣ m*d*t^2+1) :
    ∃ p a₀ e₀ : Int,
      Classes (fun n => m*c*d*f ∣ n-(-f+m*c*d*t)) (m*c*d*f) p ∧
      (∀ n a b e : Int, (First m n a b c d e f ∧ f ∣ a-t) ↔
        ∃ r : Int, n=p+m*c*d*f*r ∧ a=a₀+f*r ∧
          e=e₀+2*m*d*a₀*r+m*d*f*r^2 ∧
          b=c*e₀-a₀+(2*c*m*d*a₀-f)*r+c*m*d*f*r^2) := by
  have hD := Int.mul_pos (Int.mul_pos hm hc) hd
  have hM := Int.mul_pos hD hf
  obtain ⟨w,hw⟩ := ht
  have hF := unitPair_iff.mpr hfc
  have hut : UnitPair f t := ⟨w,-m*d*t,by grind⟩
  have h₁ : UnitPair (-f+m*c*d*t) (m*c*d) := hF.neg.add _
  have h₂ : UnitPair (-f+m*c*d*t) f := by
    have eq : -f+m*c*d*t = m*c*d*t+f*(-1) := by grind
    rw [eq]
    exact (hF.prod hut).swap.add _
  obtain ⟨p,hp,⟨k,hk⟩⟩ := coset hM (h₁.prod h₂)
  clear h₁ h₂ hF hut hM hfc
  let a₀ := t+f*k
  let e₀ := w+m*d*(2*t*k+f*k^2)
  have ha₀ : p=m*c*d*a₀-f := by dsimp [a₀]; grind
  have he₀ : e₀*f=m*a₀^2*d+1 := by dsimp [a₀,e₀]; grind
  have hr₀ : a₀-t=f*k := by dsimp [a₀]; grind
  clear hk hw
  refine ⟨p,a₀,e₀,hp,?_⟩
  intro n a b e
  constructor
  · rintro ⟨⟨hb,he,hn⟩,⟨j,hj⟩⟩
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨j,by clear hb he; grind⟩
    clear hp hj
    have ha : a=a₀+f*r :=
      Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hD) (by clear hb he he₀; grind)
    have he' : e=e₀+2*m*d*a₀*r+m*d*f*r^2 := by
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hf)
      clear hn hr ha₀ hb
      rw [ha] at he
      grind
    exact ⟨r,hr,ha,he',by rw [hb,he',ha]; grind⟩
  · rintro ⟨r,rfl,rfl,rfl,rfl⟩
    refine ⟨⟨by grind,?_,?_⟩,⟨k+r,by grind⟩⟩
    · clear hp ha₀
      grind
    · clear hp he₀
      grind

private theorem unitE {a b c e m : Int} (h : b=c*e-a)
    (hace : Int.gcd a (c*e) = 1) (hme : Int.gcd m e = 1) :
    UnitPair e (m*a*b) := by
  have u : UnitPair a e := (unitPair_iff.mpr hace).of_dvd (Int.dvd_mul_left _ _)
  have w : UnitPair b e := by
    have eq : b = -a + e*c := by grind
    rw [eq]
    exact u.neg.add _
  exact ((unitPair_iff.mpr hme).swap.prod u.swap).prod w.swap

private theorem negInverse {M e : Int} (hM : 0 < M) (he : UnitPair e M) :
    ∃ p : Int, Classes (fun n => M ∣ n*e+1) M p ∧ M ∣ p*e+1 := by
  obtain ⟨u,v,hu⟩ := he
  have unit : UnitPair (-u) M := ⟨-e,v,by grind⟩
  apply canonical hM unit
  intro n
  constructor
  · rintro ⟨j,hj⟩
    have du : M ∣ e*(n+u) := ⟨j-v,by grind⟩
    obtain ⟨r,hr⟩ := UnitPair.cancel (a:=e) (show UnitPair e M from ⟨u,v,hu⟩) du
    exact ⟨r,by grind⟩
  · rintro ⟨r,hr⟩
    exact ⟨v+e*r,by grind⟩

/-- (iv) Fix a,c,e and b=ce-a. The d step is e, the f step is m*a^2. -/
theorem lineI4 {m a b c e : Int} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (h : b=c*e-a) (hace : Int.gcd a (c*e) = 1) (hme : Int.gcd m e = 1) :
    ∃ p d₀ f₀ : Int, Classes (fun n => m*a*b ∣ n*e+1) (m*a*b) p ∧
      ∀ n d f : Int, First m n a b c d e f ↔
        ∃ r : Int, n=p+m*a*b*r ∧ d=d₀+e*r ∧ f=f₀+m*a^2*r := by
  have hM := Int.mul_pos (Int.mul_pos hm ha) hb
  obtain ⟨p,hp,⟨d₀,hd₀⟩⟩ := negInverse hM (unitE h hace hme)
  refine ⟨p,d₀,m*a*c*d₀-p,hp,?_⟩
  intro n d f
  constructor
  · intro row
    have ha' := row.aux.2.1
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨d,ha'⟩
    have hd : d=d₀+e*r :=
      Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) (by clear h row; grind)
    have hn := row.2.2
    exact ⟨r,hr,hd,by rw [hd] at hn; grind⟩
  · rintro ⟨r,rfl,rfl,rfl⟩
    refine ⟨h,?_,?_⟩ <;> grind

/-- (v) Fix a,d,e. The free c has step one. -/
theorem lineII5 {m a d e : Int} (hm : 0 < m) (ha : 0 < a) (hd : 0 < d)
    (he : 0 < e) (hme : Int.gcd (m*a*d) e = 1) :
    ∃ p c₀ : Int, Classes (fun n => m*a*d*e ∣ n-(-m*a^2*d-e)) (m*a*d*e) p ∧
      ∀ n b c f : Int, Second m n a b c d e f ↔
        ∃ r : Int, n=p+m*a*d*e*r ∧ c=c₀+r ∧
          b=c₀*e-a+e*r ∧ f=m*a*c₀*d-1+m*a*d*r := by
  have hD := Int.mul_pos (Int.mul_pos hm ha) hd
  have hM := Int.mul_pos hD he
  have hU := unitPair_iff.mpr hme
  have hA : UnitPair e a := hU.swap.of_dvd ⟨m*d,by grind⟩
  have h₁ : UnitPair (-m*a^2*d-e) (m*a*d) := by
    rw [show -m*a^2*d-e = -e+m*a*d*(-a) by grind]
    exact hU.swap.neg.add _
  have h₂ : UnitPair (-m*a^2*d-e) e := by
    rw [show -m*a^2*d-e = -(m*a*d*a)+e*(-1) by grind]
    exact (hU.swap.prod hA).swap.neg.add _
  obtain ⟨p,hp,⟨c₀,hc₀⟩⟩ := coset hM (h₁.prod h₂)
  refine ⟨p,c₀,hp,?_⟩
  intro n b c f
  constructor
  · intro row
    have hC := row.aux.2
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨c,by grind⟩
    have hc : c=c₀+r := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) (by grind)
    obtain ⟨hb,hf,hn⟩ := row
    exact ⟨r,hr,hc,by grind,by grind⟩
  · rintro ⟨r,rfl,rfl,rfl,rfl⟩
    unfold Second
    grind

/-- (vi) The congruence and integer polynomial identities need no
coprimality restriction on a,c. Positivity of f excludes the degenerate modulus. -/
theorem lineII6 {m a c d f : Int} (hf : 0 < f) (defF : f=m*a*c*d-1) :
    ∃ p e₀ : Int, Classes (fun n => f ∣ n-(-m*a^2*d)) f p ∧
      ∀ n b e : Int, Second m n a b c d e f ↔
        ∃ r : Int, n=p+f*r ∧ e=e₀+r ∧ b=c*e₀-a+c*r := by
  have hD : UnitPair f (m*a*d) := ⟨-1,c,by grind⟩
  have hA : UnitPair f a := hD.of_dvd ⟨m*d,by grind⟩
  have hu : UnitPair (-m*a^2*d) f := by
    rw [show -m*a^2*d = -(m*a*d*a) by grind]
    exact (hD.prod hA).swap.neg
  obtain ⟨p,hp,⟨e₀,he₀⟩⟩ := coset hf hu
  refine ⟨p,e₀,hp,?_⟩
  intro n b e
  constructor
  · rintro ⟨hb,_,hn⟩
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨e,by grind⟩
    have he : e=e₀+r := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hf) (by grind)
    exact ⟨r,hr,he,by grind⟩
  · rintro ⟨r,rfl,rfl,rfl⟩
    unfold Second
    grind

/-- (vii) Fix a,c,e and b=ce-a. The varying d has step one. -/
theorem lineII7 {m a b c e : Int} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (h : b=c*e-a) (hace : Int.gcd a (c*e) = 1) (hme : Int.gcd m e = 1) :
    ∃ p d₀ : Int, Classes (fun n => m*a*b ∣ n+e) (m*a*b) p ∧
      ∀ n d f : Int, Second m n a b c d e f ↔
        ∃ r : Int, n=p+m*a*b*r ∧ d=d₀+r ∧ f=m*a*c*d₀-1+m*a*c*r := by
  have hM := Int.mul_pos (Int.mul_pos hm ha) hb
  obtain ⟨p,hp,hh⟩ := coset hM (unitE h hace hme).neg
  simp only [Int.sub_neg] at hp hh
  obtain ⟨d₀,hd₀⟩ := hh
  refine ⟨p,d₀,hp,?_⟩
  intro n d f
  constructor
  · intro row
    have hD := row.aux.1
    obtain ⟨r,hr⟩ := (hp.2.2.2.2 n).mp ⟨d,hD⟩
    have hd : d=d₀+r := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) (by grind)
    have hf := row.2.1
    exact ⟨r,hr,hd,by grind⟩
  · rintro ⟨r,rfl,rfl,rfl⟩
    unfold Second
    grind

theorem unique_origin {C : Int → Prop} {M p q : Int}
    (hp : Classes C M p) (hq : Classes C M q) : p=q := by
  have cp := (hp.2.2.2.2 p).mpr ⟨0,by grind⟩
  obtain ⟨r,hr⟩ := (hq.2.2.2.2 p).mp cp
  calc
    p = p%M := (Int.emod_eq_of_lt hp.2.1 hp.2.2.1).symm
    _ = (q+M*r)%M := by rw [hr]
    _ = q%M := Int.add_mul_emod_self_left _ _ _
    _ = q := Int.emod_eq_of_lt hq.2.1 hq.2.2.1

/-- A test h | v, v = u+t*r, removes precisely one residue class of r.
Before taking a union over h the class of n is reduced modulo M*h. -/
theorem lift {C : Int → Prop} {M p G t h : Int} (hp : Classes C M p)
    (gM : G ∣ M) (hG : h ∣ G) (hh : 0 < h) (ht : Int.gcd t G = 1)
    (u : Int) :
    ∃ b : Int, 0 ≤ b ∧ b < h ∧
      (∀ r : Int, h ∣ u+t*r ↔ ∃ j : Int, r=b+h*j) ∧
      Int.gcd (p+M*b) (M*h) = 1 ∧
      ∀ n : Int, (∃ r : Int, n=p+M*r ∧ h ∣ u+t*r) ↔
        ∃ j : Int, n=p+M*b+M*h*j := by
  have uh := (unitPair_iff.mpr ht).of_dvd hG
  have uh' := uh
  obtain ⟨z,w,hw⟩ := uh'
  let s := -u*z
  let b := s%h
  have hb : b+h*(s/h)=s := Int.emod_add_mul_ediv s h
  have ub : u+t*b=h*(u*w-t*(s/h)) := by
    have hs : u+t*s=h*(u*w) := by dsimp [s]; grind
    grind
  have iffR : ∀ r : Int, h ∣ u+t*r ↔ ∃ j : Int, r=b+h*j := by
    intro r
    constructor
    · rintro ⟨k,hk⟩
      have d : h ∣ t*(r-b) := ⟨k-(u*w-t*(s/h)),by grind⟩
      obtain ⟨j,hj⟩ := uh.cancel d
      exact ⟨j,by omega⟩
    · rintro ⟨j,rfl⟩
      exact ⟨u*w-t*(s/h)+t*j,by grind⟩
  have hM : h ∣ M := Int.dvd_trans hG gM
  have uM := (unitPair_iff.mpr hp.2.2.2.1).add b
  refine ⟨b,Int.emod_nonneg s (Int.ne_of_gt hh),Int.emod_lt_of_pos s hh,
    iffR,unitPair_iff.mp (uM.prod (uM.of_dvd hM)),?_⟩
  intro n
  constructor
  · rintro ⟨r,hr,hd⟩
    obtain ⟨j,hj⟩ := (iffR r).mp hd
    exact ⟨j,by rw [hr,hj]; grind⟩
  · rintro ⟨j,hj⟩
    exact ⟨b+h*j,by rw [hj]; grind,(iffR _).mpr ⟨j,rfl⟩⟩

/-- Sieve inputs for (i) and (v). -/
theorem lift_one (m a d e : Int) :
    a ∣ m*a*d ∧ a ∣ m*a*d*e ∧ Int.gcd 1 a = 1 :=
  ⟨⟨m*d,by grind⟩,⟨m*d*e,by grind⟩,unitPair_iff.mp ⟨1,0,by grind⟩⟩

/-- Sieve inputs for (iii). -/
theorem lift_f {m c d f : Int} (hfc : Int.gcd f (m*c*d) = 1) :
    c ∣ m*c*d*f ∧ Int.gcd f c = 1 :=
  ⟨⟨m*d*f,by grind⟩,unitPair_iff.mp ((unitPair_iff.mpr hfc).of_dvd ⟨m*d,by grind⟩)⟩

/-- Every Type I row selects exactly one canonical root label in (iii). -/
theorem select_root {m n a b c d e f : Int} (hf : 0 < f) (h : First m n a b c d e f) :
    ∃ t : Int, 0 ≤ t ∧ t < f ∧ f ∣ m*d*t^2+1 ∧ f ∣ a-t ∧
      ∀ s : Int, 0 ≤ s → s < f → f ∣ a-s → s=t := by
  let t := a%f
  have eq : t+f*(a/f)=a := Int.emod_add_mul_ediv a f
  have he := h.2.1
  refine ⟨t, Int.emod_nonneg _ (Int.ne_of_gt hf), Int.emod_lt_of_pos _ hf,
    ⟨e-m*d*(a/f)*(a+t),?_⟩,⟨a/f,by omega⟩,?_⟩
  · calc
      m*d*t^2+1 = e*f - m*d*(a-t)*(a+t) := by grind
      _ = _ := by rw [show a-t=f*(a/f) by omega]; grind
  · rintro s hs hs' ⟨j,hj⟩
    have es : a=s+f*j := by omega
    calc
      s = s%f := (Int.emod_eq_of_lt hs hs').symm
      _ = (s+f*j)%f := (Int.add_mul_emod_self_left _ _ _).symm
      _ = t := by rw [← es]

/-- For g(r)=x+y*r+z*r^2 the integer on the left is M^2*g(-p/M).
The value on the right is required to be strictly positive. -/
def RootValue (p M x y z value : Int) : Prop :=
  M^2*x-M*p*y+p^2*z = value ∧ 0 < value

theorem constant_root {p M x : Int} (hM : 0 < M) (hx : 0 < x) :
    RootValue p M x 0 0 (M^2*x) :=
  ⟨by grind,Int.mul_pos (Int.pow_pos hM) hx⟩

/-- (i) c,b at the rational zero of n. -/
theorem rootsI1 {m a d f p c e : Int}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (hf : 0 < f)
    (h : First m p a (c*e-a) c d e f) :
    let M := m*a*d
    RootValue p M c 1 0 (M*f) ∧ RootValue p M (c*e-a) e 0 M := by
  obtain ⟨_,he,hp⟩ := h
  subst p
  refine ⟨⟨by grind,?_⟩,⟨by grind,?_⟩⟩ <;>
    repeat' first | assumption | apply Int.mul_pos | apply Int.pow_pos

/-- (ii) d,e,b. -/
theorem rootsI2 {m a c f p d e : Int}
    (hm : 0 < m) (ha : 0 < a) (hc : 0 < c) (hf : 0 < f)
    (h : First m p a (c*e-a) c d e f) :
    let M := m*a*c*f
    RootValue p M d f 0 (M*f^2) ∧
    RootValue p M e (m*a^2) 0 (M*(m*a*c+m*a^2*f)) ∧
    RootValue p M (c*e-a) (c*m*a^2) 0 (M*(m*a*c^2)) := by
  obtain ⟨_,he,hp⟩ := h
  subst p
  refine ⟨⟨by grind,?_⟩,⟨by grind,?_⟩,⟨by grind,?_⟩⟩ <;>
    repeat' first | assumption | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos

/-- (iii) a,e,b, including both quadratic terms. -/
theorem rootsI3 {m c d f p a e : Int}
    (hm : 0 < m) (hc : 0 < c) (hd : 0 < d) (hf : 0 < f)
    (h : First m p a (c*e-a) c d e f) :
    let M := m*c*d*f
    RootValue p M a f 0 (M*f^2) ∧
    RootValue p M e (2*m*d*a) (m*d*f) ((m*c*d)^2*f + m*d*f^3) ∧
    RootValue p M (c*e-a) (2*c*m*d*a-f) (c*m*d*f) (M*(m*c^2*d)) := by
  obtain ⟨_,he,hp⟩ := h
  subst p
  refine ⟨⟨by grind,?_⟩,⟨by grind,?_⟩,⟨by grind,?_⟩⟩ <;>
    repeat' first | assumption | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos

/-- (iv) d,f. -/
theorem rootsI4 {m a b c p d e f : Int}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : First m p a b c d e f) :
    let M := m*a*b
    RootValue p M d e 0 M ∧ RootValue p M f (m*a^2) 0 (M*(m*a*c)) := by
  obtain ⟨hf,hd,_⟩ := h.aux
  refine ⟨⟨by clear hf h; grind,?_⟩,⟨by clear hd h; grind,?_⟩⟩ <;>
    repeat' first | assumption | apply Int.mul_pos | apply Int.pow_pos

/-- (v) c,b,f. -/
theorem rootsII5 {m a d e p b c f : Int}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (h : Second m p a b c d e f) :
    let M := m*a*d*e
    RootValue p M c 1 0 (M*(m*a^2*d+e)) ∧
    RootValue p M b e 0 (M*e^2) ∧
    RootValue p M f (m*a*d) 0 (M*(m^2*a^3*d^2)) := by
  obtain ⟨hb,hf,hp⟩ := h
  subst p b f
  refine ⟨⟨by grind,?_⟩,⟨by grind,?_⟩,⟨by grind,?_⟩⟩ <;>
    repeat' first | assumption | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos

/-- (vi) e,b. -/
theorem rootsII6 {m a c d f p b e : Int}
    (hm : 0 < m) (ha : 0 < a) (hd : 0 < d) (hf : 0 < f)
    (h : Second m p a b c d e f) :
    RootValue p f e 1 0 (f*(m*a^2*d)) ∧ RootValue p f b c 0 (f*a) := by
  obtain ⟨hb,he,hp⟩ := h
  subst p b
  refine ⟨⟨by grind,?_⟩,⟨by grind,?_⟩⟩ <;>
    repeat' first | assumption | apply Int.mul_pos | apply Int.pow_pos

/-- (vii) d,f. -/
theorem rootsII7 {m a b c d e f p : Int}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (h : Second m p a b c d e f) :
    let M := m*a*b
    RootValue p M d 1 0 (M*e) ∧ RootValue p M f (m*a*c) 0 (M*(m*a^2)) := by
  have hD := h.aux.1
  obtain ⟨hb',hf,hp⟩ := h
  refine ⟨⟨by clear hp hf hb'; grind,?_⟩,⟨?_,?_⟩⟩
  · repeat' first | assumption | apply Int.mul_pos | apply Int.pow_pos
  · clear hp
    subst b f
    grind
  · repeat' first | assumption | apply Int.mul_pos | apply Int.pow_pos

/-- If the progression hits n=0 and a coordinate zero modulo the same
integer, that integer divides the positive cleared root value. This
implication does not require a prime modulus or inversion modulo it. -/
theorem collision {p M x y z value l r : Int}
    (hv : RootValue p M x y z value)
    (hn : l ∣ p+M*r) (hg : l ∣ x+y*r+z*r^2) :
    0 < value ∧ l ∣ value := by
  obtain ⟨eq,positive⟩ := hv
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hg
  refine ⟨positive,⟨M^2*j-i*(M*y+(M*r-p)*z),?_⟩⟩
  calc
    value = M^2*(x+y*r+z*r^2)-(p+M*r)*(M*y+(M*r-p)*z) := by grind
    _ = _ := by rw [hj,hi]; grind

#print axioms unitPair_iff
#print axioms unique_index
#print axioms First.aux
#print axioms Second.aux
#print axioms inverseI
#print axioms inverseII
#print axioms lineI1
#print axioms lineI2
#print axioms lineI3
#print axioms lineI4
#print axioms lineII5
#print axioms lineII6
#print axioms lineII7
#print axioms unique_origin
#print axioms lift
#print axioms lift_one
#print axioms lift_f
#print axioms select_root
#print axioms constant_root
#print axioms rootsI1
#print axioms rootsI2
#print axioms rootsI3
#print axioms rootsI4
#print axioms rootsII5
#print axioms rootsII6
#print axioms rootsII7
#print axioms collision

end Egyptian.Progressions
