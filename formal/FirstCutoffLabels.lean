import CutBox
import FirstCutoffTail

/-! A linear-range majorant before the c count. In the tuple (t,a,D,h)
the product th is a^2 D + 1. A factor required in h increases the
spacing of D from t to tv, whether or not v and t are coprime. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.Finite Egyptian.BoxPoints Egyptian.DyadicCut Egyptian.SieveTail
set_option maxHeartbeats 1400000

variable {A B F d u v t a D h p : Nat} {l : List Point}

def support (A B F : Nat) (x : Point) : Prop :=
  0 < x.2.1 ∧ x.2.1 ≤ 2*A ∧ F ≤ x.1 ∧ x.1 ≤ 2*F ∧ x.2.2.1 ≤ 2*B ∧
  x.1*x.2.2.2 = x.2.1*x.2.1*x.2.2.1+1

theorem of_contains {x : Span A} {y : Span B} {z : Span F} {w : Point}
    (pa : 0 < A) (hw : contains x y z w) : support A B F w := by
  have bounds {R : Nat} (s : Span R) (r : Nat) (mem : captures s r) :
      R ≤ r ∧ r ≤ 2*R := by
    have a := s.left.lower 0
    have b := s.right.upper 0
    simp only [Nat.pow_zero,Nat.mul_one] at a b
    unfold captures at mem
    omega
  have b := bounds x _ hw.1
  have c := bounds y _ hw.2.1
  have e := bounds z _ hw.2.2.1
  exact ⟨Nat.lt_of_lt_of_le pa b.1,b.2,e.1,e.2,c.2,hw.2.2.2.2⟩

private theorem class_eq {D' h' : Nat} (pt : 0 < t) (pv : 0 < v)
    (eq : t*h = a*a*D+1) (eq' : t*h' = a*a*D'+1)
    (dv : v ∣ h) (dv' : v ∣ h') :
    D % (t*v) = D' % (t*v) := by
  have cp : Nat.Coprime a (t*v) := by
    have d₁ : Nat.gcd a (t*v) ∣ a*a*D :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _)
        (Nat.dvd_trans (Nat.dvd_mul_right a a) (Nat.dvd_mul_right _ _))
    have d₂ : Nat.gcd a (t*v) ∣ a*a*D+1 := by
      rw [← eq]
      exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.mul_dvd_mul_left t dv)
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right d₁).mpr d₂)
  have hit (x y : Nat) (e : t*y = a*a*x+1) (w : v ∣ y) :
      FirstLift.Hits 1 a (t*v) 0 0 x := by
    have g : t*v*(y/v) = a*a*x+1 := by rw [Nat.mul_assoc,Nat.mul_div_cancel' w,e]
    exact ⟨y/v,Nat.pos_of_mul_pos_left (by rw [g];omega),g,Nat.mod_one _,Nat.mod_one _⟩
  obtain ⟨r,_,test⟩ := FirstLift.lift Nat.one_pos (Nat.mul_pos pt pv) cp
    (show FirstLift.Compatible 1 a (t*v) 0 0 by simp [FirstLift.Compatible])
  simpa only [Nat.one_mul] using
    ((test D).mp (hit _ _ eq dv)).trans ((test D').mp (hit _ _ eq' dv')).symm

private def code (v : Nat) (x : Point) := (x.2.1,x.1,x.2.2.1/(x.1*v))

private theorem code_nd (pf : 0 < F) (pv : 0 < v) (nd : l.Nodup)
    (ok : ∀ x ∈ l, support A B F x) (div : ∀ x ∈ l, v ∣ x.2.2.2) :
    (l.map (code v)).Nodup := by
  apply ndmap nd
  rintro ⟨t,a,D,h⟩ hx ⟨t',a',D',h'⟩ hy e
  simp only [code,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,b⟩ := e
  have u := ok _ hx
  have w := ok _ hy
  have pt : 0 < t := Nat.lt_of_lt_of_le pf u.2.2.1
  have c := class_eq pt pv u.2.2.2.2.2 w.2.2.2.2.2 (div _ hx) (div _ hy)
  change D % (t*v) = D' % (t*v) at c
  have E := Nat.mod_add_div D (t*v)
  rw [c,b,Nat.mod_add_div] at E
  subst D'
  have j : h = h' := Nat.eq_of_mul_eq_mul_left pt
    (u.2.2.2.2.2.trans w.2.2.2.2.2.symm)
  rw [j]

private theorem cap (pf : 0 < F) (pd : 0 < d) (pu : 0 < u) (pv : 0 < v)
    (nd : l.Nodup) (ok : ∀ x ∈ l, support A B F x)
    (div : ∀ x ∈ l, d ∣ x.2.1 ∧ u ∣ x.1 ∧ v ∣ x.2.2.2) :
    l.length ≤ (2*A/d) * (2*F/u) * (2*B/(F*v)+1) := by
  let N := 2*B/(F*v)+1
  let rect := cross (mults (2*A) d) fun _ =>
    cross (mults (2*F) u) fun _ => List.range N
  have incl : l.map (code v) ⊆ rect := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    obtain ⟨pa,ba,lt,ut,bd,_⟩ := ok x hx
    obtain ⟨da,dt,_⟩ := div x hx
    have b := Nat.le_trans (Nat.div_le_div_right (c := x.1*v) bd)
      (Nat.div_le_div_left (Nat.mul_le_mul_right v lt) (Nat.mul_pos pf pv))
    exact mem_cross.mpr ⟨(mults_spec pd).mpr ⟨pa,ba,da⟩,mem_cross.mpr
      ⟨(mults_spec pu).mpr ⟨Nat.lt_of_lt_of_le pf lt,ut,dt⟩,List.mem_range.mpr
        (Nat.lt_succ_of_le b)⟩⟩
  have len {α β : Type} (s : List α) (g : List β) :
      (cross s (fun _ => g)).length = s.length*g.length := by
    induction s with
    | nil => simp [cross]
    | cons a s ih =>
      rw [cross,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
        Nat.succ_mul,Nat.add_comm,← ih]
      rfl
  have b := (code_nd pf pv nd ok (fun x e => (div x e).2.2)).length_le_of_subset incl
  simpa only [rect,len,mults,List.length_map,List.length_range,N,Nat.mul_assoc] using b

/-- A simultaneous divisor estimate, with its endpoint term. -/
theorem labels (pf : 0 < F) (pd : 0 < d) (pu : 0 < u) (pv : 0 < v)
    (nd : l.Nodup) (ok : ∀ x ∈ l, support A B F x)
    (div : ∀ x ∈ l, d ∣ x.2.1 ∧ u ∣ x.1 ∧ v ∣ x.2.2.2) :
    d*u*v*l.length ≤ 4*A*(2*B+F*v) := by
  have z := cap pf pd pu pv nd ok div
  have e := Nat.mul_div_le (2*B) (F*v)
  have w : F*v*(2*B/(F*v)+1) ≤ 2*B+F*v := by rw [Nat.mul_succ]; omega
  have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_div_le (2*A) d)
    (Nat.mul_div_le (2*F) u)) w
  apply Nat.le_of_mul_le_mul_left _ pf
  apply Nat.le_trans (Nat.mul_le_mul_left F (Nat.mul_le_mul_left (d*u*v) z))
  grind

/-- true selects f=t, false selects f=h. -/
def factor (side : Bool) (x : Point) := if side then x.1 else x.2.2.2

def marked (side : Bool) (p : Nat) (l : List Point) :=
  l.filter (fun x => flagged p x.2.1 (factor side x))

theorem marked_le (pf : 0 < F) (pp : 0 < p) (side : Bool)
    (fit : F*(if side then 1 else p) ≤ B)
    (nd : l.Nodup) (ok : ∀ x ∈ l, support A B F x) :
    p*(marked side p l).length ≤ 24*(A*B) := by
  let s := l.filter (fun x => decide (p ∣ x.2.1))
  let t := l.filter (fun x => decide (p ∣ factor side x))
  have cover : marked side p l ⊆ s ++ t := by
    intro x hx
    simp only [marked,List.mem_filter,flagged,decide_eq_true_eq] at hx
    simp only [s,t,List.mem_append,List.mem_filter,decide_eq_true_eq]
    grind
  have us : p*s.length ≤ 4*A*(2*B+F*1) := by
    simpa only [Nat.mul_one] using
      labels pf pp Nat.one_pos Nat.one_pos (show s.Nodup from nd.filter _)
        (fun x hx => ok _ (List.mem_filter.mp hx).1)
        (fun x hx => ⟨of_decide_eq_true (List.mem_filter.mp hx).2,Nat.one_dvd _,Nat.one_dvd _⟩)
  have ut : p*t.length ≤ 4*A*(2*B+F*(if side then 1 else p)) := by
    have g : ∀ x ∈ t, support A B F x := fun _ hx => ok _ (List.mem_filter.mp hx).1
    have j : ∀ x ∈ t, p ∣ factor side x := fun _ hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
    have nt : t.Nodup := nd.filter _
    cases side
    · simpa only [Nat.one_mul,Bool.false_eq_true,ite_false] using labels pf Nat.one_pos Nat.one_pos pp nt g
        (fun x hx => ⟨Nat.one_dvd _,Nat.one_dvd _,j x hx⟩)
    · have e := labels pf Nat.one_pos pp Nat.one_pos nt g
        (fun x hx => ⟨Nat.one_dvd _,j x hx,Nat.one_dvd _⟩)
      simpa only [Nat.one_mul,Nat.mul_one,ite_true] using e
  have u := (show (marked side p l).Nodup from nd.filter _).length_le_of_subset cover
  rw [List.length_append] at u
  have v := Nat.mul_le_mul_left p u
  have e := Nat.mul_le_mul_left (4*A) fit
  have small : F ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right F (by split <;> omega)) fit
  have e' := Nat.mul_le_mul_left (4*A) small
  grind

#print axioms of_contains
#print axioms labels
#print axioms marked_le
end Egyptian.FirstCutoff
