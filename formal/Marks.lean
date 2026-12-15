import Local

set_option warningAsError true
set_option autoImplicit false
open MeanDensity

/-!
Local prime-factor marks on the unrestricted finite parameter spaces.
All weights here are counts of points, before any coprimality filtering.
D is the rescaled d-coordinate. U p is the nonzero test on Fin p.
-/
namespace Egyptian.Marks

variable {p : Nat} [NeZero p]

inductive Slot where
  | A | B | V | D | F | N
  deriving DecidableEq

/-- D=4d. In I the fixed u is c and V is e. -/
def hitI (u : Fin p) (i : Slot) : Box p → Prop := fun x =>
  match i with
  | .A => x.a=0
  | .B => u*x.e=x.a
  | .V => x.e=0
  | .D => x.D=0
  | .F => x.f=0
  | .N => x.a*x.D*u=x.f

/-- In II the fixed u is e and V is c. -/
structure Triple (p : Nat) where
  a : Fin p
  c : Fin p
  D : Fin p

def hitII (u : Fin p) (i : Slot) : Triple p → Prop := fun x =>
  match i with
  | .A => x.a=0
  | .B => x.c*u=x.a
  | .V => x.c=0
  | .D => x.D=0
  | .F => x.a*x.c*x.D=1
  | .N => x.a*(x.c*u-x.a)*x.D=u

private theorem unit_iff {a : Fin p} : U p a ↔ a ≠ 0 := by
  constructor
  · intro h eq
    exact h (by rw [eq]; simp)
  · intro h d
    by_cases z : a.val=0
    · exact h (Fin.ext z)
    · have t := Nat.le_of_dvd (show 0 < a.val by omega) d
      omega

omit [NeZero p] in
private theorem units (w : Place p p) : Count (U p (N:=p)) (p-1) := by
  simpa only [Nat.div_self (Nat.lt_trans (by decide : 0<1) w.gt)] using w.unitCount

theorem sizeI (w : Place p p) : Count (fun _ : Box p => True) (p*(p^2-1)) := by
  simpa only [Nat.div_self (Nat.lt_trans (by decide : 0<1) w.gt),Nat.one_pow] using boxCount w

omit [NeZero p] in
theorem sizeII (p : Nat) : Count (fun _ : Triple p => True) (p^3) := by
  rw [show p^3=p*(p*p) by grind]
  refine ((Count.allFin p).prod ((Count.allFin p).prod (Count.allFin p))).projection
    (fun x => (x.a,x.c,x.D)) (fun _ _ => ⟨trivial,trivial,trivial⟩) ?_ ?_
  · rintro ⟨a,c,d⟩ ⟨b,v,w⟩ _ _ h
    simp_all
  · rintro ⟨a,c,d⟩ _
    exact ⟨⟨a,c,d⟩,trivial,rfl⟩

private theorem low (w : Place p p) {x : Box p} (h : x.a=0 ∨ x.D=0) :
    U p x.e ∧ U p x.f := by
  have e := x.quad
  have ef : x.e*x.f=1 := by rcases h with h|h <;> rw [h] at e <;> grind
  exact w.mul.mp (ef.symm ▸ w.one : U p (x.e*x.f))

private theorem high (w : Place p p) {x : Box p} (h : x.e=0 ∨ x.f=0) :
    U p x.a ∧ U p x.D := by
  constructor
  · apply unit_iff.mpr
    intro ha
    have j := low w (x:=x) (.inl ha)
    exact h.elim (unit_iff.mp j.1) (unit_iff.mp j.2)
  · apply unit_iff.mpr
    intro hd
    have j := low w (x:=x) (.inr hd)
    exact h.elim (unit_iff.mp j.1) (unit_iff.mp j.2)

private theorem extI (w : Place p p) {x y : Box p} (ha : U p x.a)
    (ea : x.a=y.a) (ee : x.e=y.e) (ef : x.f=y.f) : x=y := by
  apply Box.ext ea _ ee ef
  apply w.cancel (w.mul.mpr ⟨ha,ha⟩)
  have hx := x.quad
  have hy := y.quad
  grind

private theorem extF (w : Place p p) {x y : Box p} (he : U p x.e)
    (ea : x.a=y.a) (ed : x.D=y.D) (ee : x.e=y.e) : x=y := by
  apply Box.ext ea ed ee
  apply w.cancel he
  have hx := x.quad
  have hy := y.quad
  grind

private theorem aI (w : Place p p) : Count (fun x : Box p => x.a=0) (p*(p-1)) := by
  refine ((Count.allFin p).prod (units w)).projection (fun x => (x.D,x.e))
    (fun x h => ⟨trivial,(low w (x:=x) (.inl h)).1⟩) ?_ ?_
  · intro x y hx hy e
    exact extF w (low w (x:=x) (.inl hx)).1 (hx.trans hy.symm)
      (Prod.mk.inj e).1 (Prod.mk.inj e).2
  · rintro ⟨d,e⟩ ⟨_,he⟩
    obtain ⟨f,hf⟩ := w.solve he 1
    exact ⟨⟨0,d,e,f,by grind⟩,rfl,rfl⟩

private theorem dI (w : Place p p) : Count (fun x : Box p => x.D=0) (p*(p-1)) := by
  refine ((Count.allFin p).prod (units w)).projection (fun x => (x.a,x.e))
    (fun x h => ⟨trivial,(low w (x:=x) (.inr h)).1⟩) ?_ ?_
  · intro x y hx hy e
    exact extF w (low w (x:=x) (.inr hx)).1 (Prod.mk.inj e).1
      (hx.trans hy.symm) (Prod.mk.inj e).2
  · rintro ⟨a,e⟩ ⟨_,he⟩
    obtain ⟨f,hf⟩ := w.solve he 1
    exact ⟨⟨a,0,e,f,by grind⟩,rfl,rfl⟩

private theorem eI (w : Place p p) : Count (fun x : Box p => x.e=0) (p*(p-1)) := by
  refine ((Count.allFin p).prod (units w)).projection (fun x => (x.f,x.a))
    (fun x h => ⟨trivial,(high w (x:=x) (.inl h)).1⟩) ?_ ?_
  · intro x y hx hy e
    exact extI w (high w (x:=x) (.inl hx)).1 (Prod.mk.inj e).2
      (hx.trans hy.symm) (Prod.mk.inj e).1
  · rintro ⟨f,a⟩ ⟨_,ha⟩
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,ha⟩) (-1)
    exact ⟨⟨a,d,0,f,by grind⟩,rfl,rfl⟩

private theorem fI (w : Place p p) : Count (fun x : Box p => x.f=0) (p*(p-1)) := by
  refine ((Count.allFin p).prod (units w)).projection (fun x => (x.e,x.a))
    (fun x h => ⟨trivial,(high w (x:=x) (.inr h)).1⟩) ?_ ?_
  · intro x y hx hy e
    exact extI w (high w (x:=x) (.inr hx)).1 (Prod.mk.inj e).2
      (Prod.mk.inj e).1 (hx.trans hy.symm)
  · rintro ⟨e,a⟩ ⟨_,ha⟩
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,ha⟩) (-1)
    exact ⟨⟨a,d,e,0,by grind⟩,rfl,rfl⟩

private theorem bR (w : Place p p) {u : Fin p} (hu : U p u)
    {x : Box p} (h : u*x.e=x.a) : U p x.a ∧ U p x.e := by
  have he : U p x.e := by
    apply unit_iff.mpr
    intro ez
    exact unit_iff.mp (high w (x:=x) (.inl ez)).1 (by rw [← h,ez]; grind)
  exact ⟨h ▸ w.mul.mpr ⟨hu,he⟩,he⟩

private theorem nR (w : Place p p) {u : Fin p} (hu : U p u)
    {x : Box p} (h : x.a*x.D*u=x.f) :
    U p x.a ∧ U p x.D ∧ U p x.f ∧ u*x.e≠x.a := by
  have hf : U p x.f := by
    apply unit_iff.mpr
    intro fz
    obtain ⟨ha,hd⟩ := high w (x:=x) (.inr fz)
    exact unit_iff.mp (w.mul.mpr ⟨w.mul.mpr ⟨ha,hd⟩,hu⟩) (h.trans fz)
  obtain ⟨ad,_⟩ := w.mul.mp (show U p (x.a*x.D*u) by rw [h]; exact hf)
  obtain ⟨ha,hd⟩ := w.mul.mp ad
  refine ⟨ha,hd,hf,?_⟩
  intro hb
  have q := x.quad
  have no := unit_iff.mp (w.one (N:=p))
  apply no
  calc
    (1 : Fin p) = x.e*x.f-x.a*x.a*x.D := by grind
    _ = 0 := by rw [← h]; grind

private theorem bI (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (fun x : Box p => u*x.e=x.a) (p*(p-1)) := by
  refine ((Count.allFin p).prod (units w)).projection (fun x => (x.D,x.a))
    (fun x h => ⟨trivial,(bR w hu (x:=x) h).1⟩) ?_ ?_
  · intro x y hx hy e
    obtain ⟨ed,ea⟩ := Prod.mk.inj e
    exact extF w (bR w hu (x:=x) hx).2 ea ed (w.cancel hu (hx.trans (ea.trans hy.symm)))
  · rintro ⟨d,a⟩ ⟨_,ha⟩
    obtain ⟨e,he⟩ := w.solve hu a
    have hu' : U p (u*e) := by rw [he]; exact ha
    obtain ⟨f,hf⟩ := w.solve (w.mul.mp hu').2 (1+a*a*d)
    exact ⟨⟨a,d,e,f,hf⟩,he,rfl⟩

private theorem nI (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (fun x : Box p => x.a*x.D*u=x.f) ((p-1)*(p-1)) := by
  refine ((units w).prod (units w)).projection (fun x => (x.a,x.D)) ?_ ?_ ?_
  · intro x h
    have a := nR w hu (x:=x) h
    exact ⟨a.1,a.2.1⟩
  · intro x y hx hy eq
    obtain ⟨ea,ed⟩ := Prod.mk.inj eq
    have ef : x.f=y.f := by grind
    refine Box.ext ea ed (w.cancel (nR w hu (x:=x) hx).2.2.1 ?_) ef
    have q := x.quad
    have r := y.quad
    grind
  · rintro ⟨a,d⟩ ⟨ha,hd⟩
    obtain ⟨e,he⟩ := w.solve (w.mul.mpr ⟨w.mul.mpr ⟨ha,hd⟩,hu⟩) (1+a*a*d)
    exact ⟨⟨a,d,e,a*d*u,by grind⟩,rfl,rfl⟩

def singleI (p : Nat) [NeZero p] (u : Fin p) (i : Slot) : Nat :=
  if i=.N ∧ u≠0 then (p-1)*(p-1) else p*(p-1)

theorem countI (w : Place p p) (u : Fin p) (i : Slot) :
    Count (hitI u i) (singleI p u i) := by
  change Count (fun x => hitI u i x) _
  cases i with
  | A => simpa [hitI,singleI] using aI w
  | D => simpa [hitI,singleI] using dI w
  | V => simpa [hitI,singleI] using eI w
  | F => simpa [hitI,singleI] using fI w
  | B =>
    by_cases h : u=0
    · subst u
      simpa [hitI,singleI,Fin.zero_mul,eq_comm] using aI w
    · simpa [hitI,singleI] using bI w (unit_iff.mpr h)
  | N =>
    by_cases h : u=0
    · subst u
      simpa [hitI,singleI,Fin.mul_zero,eq_comm] using fI w
    · simpa [hitI,singleI,h] using nI w (unit_iff.mpr h)

def pair {α : Type} (E : Slot → α → Prop) (i j : Slot) (x : α) : Prop :=
  E i x ∧ E j x

private theorem swapPair {α : Type} {E : Slot → α → Prop}
    {i j : Slot} {k : Nat} (h : Count (pair E i j) k) : Count (pair E j i) k :=
  h.congr (fun _ => and_comm)

private theorem pairAD (w : Place p p) (u : Fin p) :
    Count (pair (hitI u) .A .D) (p-1) := by
  change Count (fun x : Box p => x.a=0 ∧ x.D=0) _
  refine (units w).projection (fun x => x.e) (fun x h => (low w (x:=x) (.inl h.1)).1) ?_ ?_
  · intro x y hx hy he
    exact extF w (low w (x:=x) (.inl hx.1)).1 (hx.1.trans hy.1.symm)
      (hx.2.trans hy.2.symm) he
  · intro e he
    obtain ⟨f,hf⟩ := w.solve he 1
    exact ⟨⟨0,0,e,f,by grind⟩,⟨rfl,rfl⟩,rfl⟩

private theorem pairBD (w : Place p p) (u : Fin p) :
    Count (pair (hitI u) .B .D) (p-1) := by
  change Count (fun x : Box p => u*x.e=x.a ∧ x.D=0) _
  refine (units w).projection (fun x => x.e) (fun x h => (low w (x:=x) (.inr h.2)).1) ?_ ?_
  · intro x y hx hy he
    exact extF w (low w (x:=x) (.inr hx.2)).1 (by grind) (hx.2.trans hy.2.symm) he
  · intro e he
    obtain ⟨f,hf⟩ := w.solve he 1
    exact ⟨⟨u*e,0,e,f,by grind⟩,⟨rfl,rfl⟩,rfl⟩

private theorem pairBF (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (pair (hitI u) .B .F) (p-1) := by
  change Count (fun x : Box p => u*x.e=x.a ∧ x.f=0) _
  refine (units w).projection (fun x => x.a) (fun x h => (high w (x:=x) (.inr h.2)).1) ?_ ?_
  · intro x y hx hy ha
    exact extI w (high w (x:=x) (.inr hx.2)).1 ha (w.cancel hu (by grind))
      (hx.2.trans hy.2.symm)
  · intro a ha
    obtain ⟨e,he⟩ := w.solve hu a
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,ha⟩) (-1)
    exact ⟨⟨a,d,e,0,by grind⟩,⟨he,rfl⟩,rfl⟩

private theorem pairVF (w : Place p p) (u : Fin p) :
    Count (pair (hitI u) .V .F) (p-1) := by
  change Count (fun x : Box p => x.e=0 ∧ x.f=0) _
  refine (units w).projection (fun x => x.a) (fun x h => (high w (x:=x) (.inl h.1)).1) ?_ ?_
  · intro x y hx hy ha
    exact extI w (high w (x:=x) (.inl hx.1)).1 ha (hx.1.trans hy.1.symm)
      (hx.2.trans hy.2.symm)
  · intro a ha
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,ha⟩) (-1)
    exact ⟨⟨a,d,0,0,by grind⟩,⟨rfl,rfl⟩,rfl⟩

private theorem pairVN (w : Place p p) (u : Fin p) :
    Count (pair (hitI u) .V .N) (p-1) := by
  change Count (fun x : Box p => x.e=0 ∧ x.a*x.D*u=x.f) _
  refine (units w).projection (fun x => x.a) (fun x h => (high w (x:=x) (.inl h.1)).1) ?_ ?_
  · intro x y hx hy ha
    have ax := (high w (x:=x) (.inl hx.1)).1
    have ed : x.D=y.D := by
      apply w.cancel (w.mul.mpr ⟨ax,ax⟩)
      have q := x.quad
      have r := y.quad
      grind
    exact Box.ext ha ed (hx.1.trans hy.1.symm) (by grind)
  · intro a ha
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,ha⟩) (-1)
    exact ⟨⟨a,d,0,a*d*u,by grind⟩,⟨rfl,rfl⟩,rfl⟩

/-- The only occupied off-diagonal pairs of Type I for u nonzero. -/
def twoI (p : Nat) (i j : Slot) : Nat :=
  match i,j with
  | .A,.D | .D,.A | .B,.D | .D,.B | .B,.F | .F,.B
  | .V,.F | .F,.V | .V,.N | .N,.V => p-1
  | _,_ => 0

theorem countPairI (w : Place p p) {u : Fin p} (hu : u ≠ 0)
    (i j : Slot) (ne : i ≠ j) : Count (pair (hitI u) i j) (twoI p i j) := by
  have ub := unit_iff.mpr hu
  have noA (x : Box p) (h : x.a=0) : x.e≠0 ∧ x.f≠0 := by
    have b := low w (x:=x) (.inl h)
    exact ⟨unit_iff.mp b.1,unit_iff.mp b.2⟩
  have noD (x : Box p) (h : x.D=0) : x.e≠0 ∧ x.f≠0 := by
    have b := low w (x:=x) (.inr h)
    exact ⟨unit_iff.mp b.1,unit_iff.mp b.2⟩
  have noB (x : Box p) (h : u*x.e=x.a) : x.a≠0 ∧ x.e≠0 := by
    have b := bR w ub (x:=x) h
    exact ⟨unit_iff.mp b.1,unit_iff.mp b.2⟩
  have noN (x : Box p) (h : x.a*x.D*u=x.f) :
      x.a≠0 ∧ x.D≠0 ∧ x.f≠0 ∧ u*x.e≠x.a := by
    have b := nR w ub (x:=x) h
    exact ⟨unit_iff.mp b.1,unit_iff.mp b.2.1,unit_iff.mp b.2.2.1,b.2.2.2⟩
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noB x h.2).1 h.1)
  · exact Count.empty (fun x h => (noA x h.1).1 h.2)
  · exact pairAD w u
  · exact Count.empty (fun x h => (noA x h.1).2 h.2)
  · exact Count.empty (fun x h => (noN x h.2).1 h.1)
  · exact Count.empty (fun x h => (noB x h.1).1 h.2)
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noB x h.1).2 h.2)
  · exact pairBD w u
  · exact pairBF w ub
  · exact Count.empty (fun x h => (noN x h.2).2.2.2 h.1)
  · exact Count.empty (fun x h => (noA x h.2).1 h.1)
  · exact Count.empty (fun x h => (noB x h.2).2 h.1)
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noD x h.2).1 h.1)
  · exact pairVF w u
  · exact pairVN w u
  · exact swapPair (pairAD w u)
  · exact swapPair (pairBD w u)
  · exact Count.empty (fun x h => (noD x h.1).1 h.2)
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noD x h.1).2 h.2)
  · exact Count.empty (fun x h => (noN x h.2).2.1 h.1)
  · exact Count.empty (fun x h => (noA x h.2).2 h.1)
  · exact swapPair (pairBF w ub)
  · exact swapPair (pairVF w u)
  · exact Count.empty (fun x h => (noD x h.2).2 h.1)
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noN x h.2).2.2.1 h.1)
  · exact Count.empty (fun x h => (noN x h.1).1 h.2)
  · exact Count.empty (fun x h => (noN x h.1).2.2.2 h.2)
  · exact swapPair (pairVN w u)
  · exact Count.empty (fun x h => (noN x h.1).2.1 h.2)
  · exact Count.empty (fun x h => (noN x h.1).2.2.1 h.2)
  · exact (ne rfl).elim

omit [NeZero p] in
private theorem extII {x y : Triple p} (ha : x.a=y.a) (hc : x.c=y.c)
    (hd : x.D=y.D) : x=y := by
  cases x
  cases y
  simp_all

private theorem fR (w : Place p p) {x : Triple p}
    (h : x.a*x.c*x.D=1) : U p x.a ∧ U p x.c ∧ U p x.D := by
  have h' : U p (x.a*x.c*x.D) := by rw [h]; exact w.one
  exact ⟨(w.mul.mp (w.mul.mp h').1).1,(w.mul.mp (w.mul.mp h').1).2,(w.mul.mp h').2⟩

private theorem nS (w : Place p p) {u : Fin p} (hu : U p u)
    {x : Triple p} (h : x.a*(x.c*u-x.a)*x.D=u) :
    U p x.a ∧ U p (x.c*u-x.a) ∧ U p x.D ∧ x.a*x.c*x.D≠1 := by
  have h' : U p (x.a*(x.c*u-x.a)*x.D) := by rw [h]; exact hu
  obtain ⟨ab,d⟩ := w.mul.mp h'
  obtain ⟨a,b⟩ := w.mul.mp ab
  refine ⟨a,b,d,?_⟩
  intro f
  apply unit_iff.mp (w.mul.mpr ⟨w.mul.mpr ⟨a,a⟩,d⟩)
  calc
    x.a*x.a*x.D = (x.a*x.c*x.D)*u - x.a*(x.c*u-x.a)*x.D := by grind
    _ = 0 := by rw [h,f]; grind

private theorem aII (p : Nat) [NeZero p] : Count (fun x : Triple p => x.a=0) (p*p) := by
  refine ((Count.allFin p).prod (Count.allFin p)).projection (fun x => (x.c,x.D))
    (fun _ _ => ⟨trivial,trivial⟩) ?_ ?_
  · intro x y hx hy e
    exact extII (hx.trans hy.symm) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  · rintro ⟨c,d⟩ _
    exact ⟨⟨0,c,d⟩,rfl,rfl⟩

private theorem cII (p : Nat) [NeZero p] : Count (fun x : Triple p => x.c=0) (p*p) := by
  refine ((Count.allFin p).prod (Count.allFin p)).projection (fun x => (x.a,x.D))
    (fun _ _ => ⟨trivial,trivial⟩) ?_ ?_
  · intro x y hx hy e
    exact extII (Prod.mk.inj e).1 (hx.trans hy.symm) (Prod.mk.inj e).2
  · rintro ⟨a,d⟩ _
    exact ⟨⟨a,0,d⟩,rfl,rfl⟩

private theorem dII (p : Nat) [NeZero p] : Count (fun x : Triple p => x.D=0) (p*p) := by
  refine ((Count.allFin p).prod (Count.allFin p)).projection (fun x => (x.a,x.c))
    (fun _ _ => ⟨trivial,trivial⟩) ?_ ?_
  · intro x y hx hy e
    exact extII (Prod.mk.inj e).1 (Prod.mk.inj e).2 (hx.trans hy.symm)
  · rintro ⟨a,c⟩ _
    exact ⟨⟨a,c,0⟩,rfl,rfl⟩

private theorem bII (u : Fin p) : Count (fun x : Triple p => x.c*u=x.a) (p*p) := by
  refine ((Count.allFin p).prod (Count.allFin p)).projection (fun x => (x.c,x.D))
    (fun _ _ => ⟨trivial,trivial⟩) ?_ ?_
  · intro x y hx hy e
    obtain ⟨hc,hd⟩ := Prod.mk.inj e
    exact extII (by grind) hc hd
  · rintro ⟨c,d⟩ _
    exact ⟨⟨c*u,c,d⟩,rfl,rfl⟩

private theorem fII (w : Place p p) :
    Count (fun x : Triple p => x.a*x.c*x.D=1) ((p-1)*(p-1)) := by
  refine ((units w).prod (units w)).projection (fun x => (x.a,x.c)) ?_ ?_ ?_
  · intro x h
    exact ⟨(fR w (x:=x) h).1,(fR w (x:=x) h).2.1⟩
  · intro x y hx hy e
    have h := fR w (x:=x) hx
    obtain ⟨ha,hc⟩ := Prod.mk.inj e
    exact extII ha hc (w.cancel (w.mul.mpr ⟨h.1,h.2.1⟩) (by grind))
  · rintro ⟨a,c⟩ ⟨ha,hc⟩
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,hc⟩) 1
    exact ⟨⟨a,c,d⟩,hd,rfl⟩

private theorem nII (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (fun x : Triple p => x.a*(x.c*u-x.a)*x.D=u) ((p-1)*(p-1)) := by
  refine ((units w).prod (units w)).projection (fun x => (x.a,x.c*u-x.a)) ?_ ?_ ?_
  · intro x h
    exact ⟨(nS w hu (x:=x) h).1,(nS w hu (x:=x) h).2.1⟩
  · intro x y hx hy e
    obtain ⟨ha,hb⟩ := Prod.mk.inj e
    have h := nS w hu (x:=x) hx
    have hc : x.c=y.c := w.cancel hu (by grind)
    exact extII ha hc (w.cancel (w.mul.mpr ⟨h.1,h.2.1⟩) (by grind))
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨c,hc⟩ := w.solve hu (a+b)
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,hb⟩) u
    have eq : c*u-a=b := by grind
    refine ⟨⟨a,c,d⟩,?_,?_⟩
    · change a*(c*u-a)*d=u
      rw [eq,hd]
    · exact Prod.ext rfl eq

private theorem nIIbad (w : Place p p) :
    Count (fun x : Triple p => x.a*(x.c*0-x.a)*x.D=0) (p*p+(p-1)*p) := by
  have h : Count (fun x : Triple p => U p x.a ∧ x.D=0) ((p-1)*p) := by
    refine ((units w).prod (Count.allFin p)).projection (fun x => (x.a,x.c))
      (fun _ h => ⟨h.1,trivial⟩) ?_ ?_
    · intro x y hx hy e
      exact extII (Prod.mk.inj e).1 (Prod.mk.inj e).2 (hx.2.trans hy.2.symm)
    · rintro ⟨a,c⟩ ⟨ha,_⟩
      exact ⟨⟨a,c,0⟩,⟨ha,rfl⟩,rfl⟩
  refine (aII p).join h (fun _ hx hy => unit_iff.mp hy.1 hx) ?_
  intro x
  constructor
  · intro hx
    by_cases ha : x.a=0
    · exact .inl ha
    have a := unit_iff.mpr ha
    have b : U p (x.c*0-x.a) := unit_iff.mpr (by grind)
    exact .inr ⟨a,w.cancel (w.mul.mpr ⟨a,b⟩) (by grind)⟩
  · rintro (hz|⟨_,hz⟩) <;> rw [hz] <;> grind

def singleII (p : Nat) [NeZero p] (u : Fin p) (i : Slot) : Nat :=
  match i with
  | .F => (p-1)*(p-1)
  | .N => if u=0 then p*p+(p-1)*p else (p-1)*(p-1)
  | _ => p*p

theorem countII (w : Place p p) (u : Fin p) (i : Slot) :
    Count (hitII u i) (singleII p u i) := by
  cases i with
  | A => exact aII p
  | B => exact bII u
  | V => exact cII p
  | D => exact dII p
  | F => exact fII w
  | N =>
    change Count _ (if u=0 then _ else _)
    by_cases h : u=0
    · subst u
      rw [ite_eq_left rfl]
      exact nIIbad w
    · rw [ite_eq_right h]
      exact nII w (unit_iff.mpr h)

private theorem avII (u : Fin p) : Count (pair (hitII u) .A .V) p := by
  change Count (fun x : Triple p => x.a=0 ∧ x.c=0) _
  refine (Count.allFin p).projection (fun x => x.D) (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy e
    exact extII (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm) e
  · exact fun d _ => ⟨⟨0,0,d⟩,⟨rfl,rfl⟩,rfl⟩

private theorem abII (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (pair (hitII u) .A .B) p := by
  apply (avII u).congr
  intro x
  change (x.a=0 ∧ x.c=0) ↔ (x.a=0 ∧ x.c*u=x.a)
  exact ⟨fun h => ⟨h.1,by grind⟩,fun h => ⟨h.1,w.cancel hu (by grind)⟩⟩

private theorem bvII (u : Fin p) : Count (pair (hitII u) .B .V) p := by
  apply (avII u).congr
  intro x
  change (x.a=0 ∧ x.c=0) ↔ (x.c*u=x.a ∧ x.c=0)
  grind

private theorem adII (u : Fin p) : Count (pair (hitII u) .A .D) p := by
  change Count (fun x : Triple p => x.a=0 ∧ x.D=0) _
  refine (Count.allFin p).projection (fun x => x.c) (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy e
    exact extII (hx.1.trans hy.1.symm) e (hx.2.trans hy.2.symm)
  · exact fun c _ => ⟨⟨0,c,0⟩,⟨rfl,rfl⟩,rfl⟩

private theorem bdII (u : Fin p) : Count (pair (hitII u) .B .D) p := by
  change Count (fun x : Triple p => x.c*u=x.a ∧ x.D=0) _
  refine (Count.allFin p).projection (fun x => x.c) (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy e
    exact extII (by grind) e (hx.2.trans hy.2.symm)
  · exact fun c _ => ⟨⟨c*u,c,0⟩,⟨rfl,rfl⟩,rfl⟩

private theorem vdII (u : Fin p) : Count (pair (hitII u) .V .D) p := by
  change Count (fun x : Triple p => x.c=0 ∧ x.D=0) _
  refine (Count.allFin p).projection (fun x => x.a) (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy e
    exact extII e (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
  · exact fun a _ => ⟨⟨a,0,0⟩,⟨rfl,rfl⟩,rfl⟩

private theorem bfII (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (pair (hitII u) .B .F) (p-1) := by
  change Count (fun x : Triple p => x.c*u=x.a ∧ x.a*x.c*x.D=1) _
  refine (units w).projection (fun x => x.c)
    (fun x h => (fR w (x:=x) h.2).2.1) ?_ ?_
  · intro x y hx hy e
    have t := fR w (x:=x) hx.2
    have a : x.a=y.a := by grind
    exact extII a e (w.cancel (w.mul.mpr ⟨t.1,t.2.1⟩) (by grind))
  · intro c hc
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨w.mul.mpr ⟨hc,hu⟩,hc⟩) 1
    exact ⟨⟨c*u,c,d⟩,⟨rfl,hd⟩,rfl⟩

private theorem vnII (w : Place p p) {u : Fin p} (hu : U p u) :
    Count (pair (hitII u) .V .N) (p-1) := by
  change Count (fun x : Triple p => x.c=0 ∧ x.a*(x.c*u-x.a)*x.D=u) _
  refine (units w).projection (fun x => x.a)
    (fun x h => (nS w hu (x:=x) h.2).1) ?_ ?_
  · intro x y hx hy e
    have t := nS w hu (x:=x) hx.2
    have c : x.c=y.c := hx.1.trans hy.1.symm
    exact extII e c (w.cancel (w.mul.mpr ⟨t.1,t.2.1⟩) (by grind))
  · intro a ha
    have b : U p (0*u-a) := unit_iff.mpr (by have := unit_iff.mp ha; grind)
    obtain ⟨d,hd⟩ := w.solve (w.mul.mpr ⟨ha,b⟩) u
    exact ⟨⟨a,0,d⟩,⟨rfl,hd⟩,rfl⟩

def twoII (p : Nat) (i j : Slot) : Nat :=
  match i,j with
  | .A,.B | .B,.A | .A,.V | .V,.A | .A,.D | .D,.A
  | .B,.V | .V,.B | .B,.D | .D,.B | .V,.D | .D,.V => p
  | .B,.F | .F,.B | .V,.N | .N,.V => p-1
  | _,_ => 0

theorem countPairII (w : Place p p) {u : Fin p} (hu : u≠0)
    (i j : Slot) (ne : i≠j) : Count (pair (hitII u) i j) (twoII p i j) := by
  have ub := unit_iff.mpr hu
  have noF (x : Triple p) (h : x.a*x.c*x.D=1) : x.a≠0 ∧ x.c≠0 ∧ x.D≠0 := by
    have t := fR w (x:=x) h
    exact ⟨unit_iff.mp t.1,unit_iff.mp t.2.1,unit_iff.mp t.2.2⟩
  have noN (x : Triple p) (h : x.a*(x.c*u-x.a)*x.D=u) :
      x.a≠0 ∧ x.D≠0 ∧ x.c*u≠x.a ∧ x.a*x.c*x.D≠1 := by
    have t := nS w ub (x:=x) h
    have b := unit_iff.mp t.2.1
    exact ⟨unit_iff.mp t.1,unit_iff.mp t.2.2.1,by grind,t.2.2.2⟩
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact abII w ub
  · exact avII u
  · exact adII u
  · exact Count.empty (fun x h => (noF x h.2).1 h.1)
  · exact Count.empty (fun x h => (noN x h.2).1 h.1)
  · exact swapPair (abII w ub)
  · exact (ne rfl).elim
  · exact bvII u
  · exact bdII u
  · exact bfII w ub
  · exact Count.empty (fun x h => (noN x h.2).2.2.1 h.1)
  · exact swapPair (avII u)
  · exact swapPair (bvII u)
  · exact (ne rfl).elim
  · exact vdII u
  · exact Count.empty (fun x h => (noF x h.2).2.1 h.1)
  · exact vnII w ub
  · exact swapPair (adII u)
  · exact swapPair (bdII u)
  · exact swapPair (vdII u)
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noF x h.2).2.2 h.1)
  · exact Count.empty (fun x h => (noN x h.2).2.1 h.1)
  · exact Count.empty (fun x h => (noF x h.1).1 h.2)
  · exact swapPair (bfII w ub)
  · exact Count.empty (fun x h => (noF x h.1).2.1 h.2)
  · exact Count.empty (fun x h => (noF x h.1).2.2 h.2)
  · exact (ne rfl).elim
  · exact Count.empty (fun x h => (noN x h.2).2.2.2 h.1)
  · exact Count.empty (fun x h => (noN x h.1).1 h.2)
  · exact Count.empty (fun x h => (noN x h.1).2.2.1 h.2)
  · exact swapPair (vnII w ub)
  · exact Count.empty (fun x h => (noN x h.1).2.1 h.2)
  · exact Count.empty (fun x h => (noN x h.1).2.2.2 h.2)
  · exact (ne rfl).elim

/-- A common interface for an exact six-slot table at a fixed coordinate.
The bounds are consequences of the two explicit tables below. -/
structure Table (p : Nat) [NeZero p] (X : Type) where
  hit : Fin p → Slot → X → Prop
  total : Nat
  good : Slot → Nat
  bad : Slot → Nat
  both : Slot → Slot → Nat
  allX : Count (fun _ : X => True) total
  unitSlot : ∀ u : Fin p, u≠0 → ∀ i, Count (hit u i) (good i)
  zeroSlot : ∀ i, Count (hit 0 i) (bad i)
  unitPair : ∀ u : Fin p, u≠0 → ∀ i j, i≠j → Count (pair (hit u) i j) (both i j)
  size : total ≤ p^3 ∧ p^3 ≤ total+p
  main : ∀ i, good i ≤ p*p ∧ p*p ≤ good i+2*p
  exceptional : ∀ i, bad i ≤ 2*(p*p)
  zeroN : p*p ≤ bad .N + 2*p
  off : ∀ i j, both i j ≤ p

private theorem sizes (p : Nat) (hp : 1 < p) :
    p*(p^2-1) ≤ p^3 ∧ p^3 ≤ p*(p^2-1)+p := by
  have h : 1 ≤ p^2 := Nat.pow_pos (by omega)
  have eq : p^2 = p^2-1+1 := by omega
  have he : p^3 = p*(p^2-1)+p := by
    calc
      p^3 = p*p^2 := by grind
      _ = _ := by
        conv => lhs; rw [eq]
        grind
  omega

private theorem kernels (p : Nat) (hp : 1 < p) :
    ((p-1)*(p-1) ≤ p*p ∧ p*p ≤ (p-1)*(p-1)+2*p) ∧
    (p*(p-1) ≤ p*p ∧ p*p ≤ p*(p-1)+2*p) := by
  generalize en : p-1=k
  have e : p=k+1 := by omega
  subst p
  grind

def first (w : Place p p) : Table p (Box p) where
  hit := hitI
  total := p*(p^2-1)
  good := fun i => if i=.N then (p-1)*(p-1) else p*(p-1)
  bad := fun _ => p*(p-1)
  both := twoI p
  allX := sizeI w
  unitSlot := by
    intro u hu i
    simpa only [singleI,hu,ne_eq,not_false_eq_true,and_true] using countI w u i
  zeroSlot := by
    intro i
    simpa [singleI] using countI w 0 i
  unitPair := fun _ hu => countPairI w hu
  size := sizes p w.gt
  main := by
    intro i
    split
    · exact (kernels p w.gt).1
    · exact (kernels p w.gt).2
  exceptional := by
    intro i
    have h := (kernels p w.gt).2.1
    omega
  zeroN := (kernels p w.gt).2.2
  off := by
    intro i j
    cases i <;> cases j <;> simp [twoI]

def second (w : Place p p) : Table p (Triple p) where
  hit := hitII
  total := p^3
  good := fun i => match i with
    | .N | .F => (p-1)*(p-1)
    | _ => p*p
  bad := singleII p 0
  both := twoII p
  allX := sizeII p
  unitSlot := by
    intro u hu i
    cases i <;> simpa [singleII,hu] using countII w u _
  zeroSlot := countII w 0
  unitPair := fun _ hu => countPairII w hu
  size := by omega
  main := by
    intro i
    cases i <;> first | exact (kernels p w.gt).1 | exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  exceptional := by
    intro i
    have a := (kernels p w.gt).1.1
    have b := Nat.mul_le_mul_right p (Nat.sub_le p 1)
    cases i <;> simp [singleII] <;> omega
  zeroN := by simp [singleII]; omega
  off := by
    intro i j
    cases i <;> cases j <;> simp [twoII]

/-- At odd primes scaling d by 4 permutes the residue classes and fixes zero. -/
theorem scaleD (w : Place p p) (hp : 2 < p) :
    (∀ d d' : Fin p, 4*d=4*d' → d=d') ∧
    (∀ D : Fin p, ∃ d : Fin p, 4*d=D) ∧ (∀ d : Fin p, 4*d=0 ↔ d=0) := by
  have h2 : U p (2 : Fin p) := by
    apply unit_iff.mpr
    intro h
    have e := congrArg Fin.val h
    change 2%p=0 at e
    rw [Nat.mod_eq_of_lt hp] at e
    omega
  have h4 : U p (4 : Fin p) := by
    rw [show (4 : Fin p)=2*2 by grind]
    exact w.mul.mpr ⟨h2,h2⟩
  exact ⟨fun _ _ => w.cancel h4,w.solve h4,fun d =>
    ⟨fun h => w.cancel h4 (by grind),fun h => by grind⟩⟩

variable {X : Type}

private theorem smaller {P Q : X → Prop} {a b : Nat} (hp : Count P a)
    (hq : Count Q b) (incl : ∀ x, P x → Q x) : a ≤ b := by
  obtain ⟨l,nd,e,rfl⟩ := hp
  obtain ⟨s,_,d,rfl⟩ := hq
  exact nd.length_le_of_subset fun x hx => (d x).mpr (incl x ((e x).mp hx))

private theorem subCount {P Q : X → Prop} {a b : Nat} (hp : Count P a)
    (hq : Count (fun x => P x ∧ Q x) b) : Count (fun x => P x ∧ ¬ Q x) (a-b) := by
  obtain ⟨t,ht⟩ := hp.restrict (S:=fun x => P x ∧ ¬Q x) (fun _ => And.left)
  have eq : a=t+b := hp.unique (ht.join hq (fun _ h g => h.2 g.2) (fun _ => by grind))
  rwa [eq,Nat.add_sub_cancel]

private theorem atZero (E : Fin p → X → Prop) {b : Nat} (h : Count (E 0) b) :
    Count (fun z : Fin p × X => z.1=0 ∧ E z.1 z.2) b := by
  refine h.projection Prod.snd ?_ ?_ (fun x hx => ⟨(0,x),⟨rfl,hx⟩,rfl⟩)
  · exact fun _ hz => hz.1 ▸ hz.2
  · exact fun _ _ hx hy e => Prod.ext (hx.1.trans hy.1.symm) e

private theorem splitCount (w : Place p p) (E : Fin p → X → Prop) {a b : Nat}
    (g : ∀ u, u≠0 → Count (E u) a) (h : Count (E 0) b) :
    Count (fun z : Fin p × X => E z.1 z.2) ((p-1)*a+b) := by
  have j : Count (fun z : Fin p × X => z.1≠0 ∧ E z.1 z.2) ((p-1)*a) := by
    refine (units w).fibres Prod.fst (fun _ hz => unit_iff.mpr hz.1) ?_
    intro u hu
    have un := unit_iff.mp hu
    refine (g u un).projection Prod.snd ?_ ?_ (fun x hx => ⟨(u,x),⟨⟨un,hx⟩,rfl⟩,rfl⟩)
    · exact fun _ hz => hz.2 ▸ hz.1.2
    · exact fun _ _ hx hy e => Prod.ext (hx.2.trans hy.2.symm) e
  exact j.join (atZero E h) (fun _ hx hy => hx.1 hy.1) (fun _ => by grind)

namespace Table

variable (T : Table p X)

/-- The extra coordinate (none) is the formerly fixed u. -/
def full (i : Option Slot) (z : Fin p × X) : Prop :=
  match i with
  | none => z.1=0
  | some j => T.hit z.1 j z.2

def mass (i : Option Slot) : Nat :=
  match i with
  | none => T.total
  | some j => (p-1)*T.good j + T.bad j

theorem fullCount (w : Place p p) (i : Option Slot) : Count (T.full i) (T.mass i) := by
  cases i with
  | none =>
    exact (atZero (p:=p) (fun _ _ => True) T.allX).congr
      (fun _ => by simp [full])
  | some i =>
    exact splitCount w (fun u => T.hit u i) (fun u hu => T.unitSlot u hu i)
      (T.zeroSlot i)

theorem fullPair (w : Place p p) {i j : Option Slot} (ne : i≠j) :
    ∃ k, Count (fun z => T.full i z ∧ T.full j z) k ∧ k ≤ 3*(p*p) := by
  match i,j with
  | none, none => exact False.elim (ne rfl)
  | none, some j =>
    exact ⟨_,atZero (fun u => T.hit u j) (T.zeroSlot j),by have := T.exceptional j; omega⟩
  | some i, none =>
    exact ⟨_,(atZero (fun u => T.hit u i) (T.zeroSlot i)).congr (fun _ => and_comm),
      by have := T.exceptional i; omega⟩
  | some i, some j =>
    have h := T.zeroSlot i
    obtain ⟨k,hk⟩ := h.restrict (S:=pair (T.hit 0) i j) (fun _ => And.left)
    have small := Nat.le_trans (smaller hk h (fun _ => And.left)) (T.exceptional i)
    have le := Nat.mul_le_mul (Nat.sub_le p 1) (T.off i j)
    exact ⟨_,splitCount w (fun u => pair (T.hit u) i j)
      (fun u hu => T.unitPair u hu i j (fun h => ne (congrArg some h))) hk,by omega⟩

end Table

variable {ι : Type}

/-- A finite sample, its marked subsets, and raw bounds at scale B.
B=p^2 in the seven-coordinate sample and p in the fixed-u sample.
All denominators in the probability bounds below are cleared. -/
structure Regular (p n B : Nat) (S : X → Prop) (E : ι → X → Prop) (m : ι → Nat) : Prop where
  population : Count S n
  inside : ∀ i x, E i x → S x
  single : ∀ i, Count (E i) (m i)
  size : p*(p*B) ≤ 2*n ∧ n ≤ p*(p*B) ∧ p*(p*B) ≤ n+2*(p*B)
  main : ∀ i, m i ≤ p*B+B ∧ p*B ≤ m i + 3*B
  off : ∀ i j, i≠j → ∃ k, Count (fun x => E i x ∧ E j x) k ∧ k ≤ 3*B

namespace Regular

variable {q n B : Nat} {S : X → Prop} {E : ι → X → Prop} {m : ι → Nat}
    (H : Regular q n B S E m)
include H

/-- |E[I_i] - 1/q| ≤ 6/q^2 and E[I_i] ≤ 4/q. -/
theorem mean (i : ι) : q*(q*m i) ≤ q*n+6*n ∧ q*n ≤ q*(q*m i)+6*n ∧ q*m i ≤ 4*n := by
  obtain ⟨s,t,v⟩ := H.size
  obtain ⟨x,y⟩ := H.main i
  have u := Nat.mul_le_mul_left q x
  have l := Nat.mul_le_mul_left q y
  have up : q*m i ≤ n+3*(q*B) := by grind
  have lo : n ≤ q*m i+3*(q*B) := by grind
  have h : 1 ≤ q ∨ q=0 := by omega
  rcases h with pos|rfl
  · have e := Nat.mul_le_mul_right (q*B) pos
    have a := Nat.mul_le_mul_left q up
    have b := Nat.mul_le_mul_left q lo
    grind
  · simp

/-- Each off-diagonal joint probability is at most 6/q^2. -/
theorem joint {i j : ι} (ne : i≠j) :
    ∃ k, Count (fun x => E i x ∧ E j x) k ∧ q*(q*k) ≤ 6*n := by
  obtain ⟨k,hk,r⟩ := H.off i j ne
  have h := Nat.mul_le_mul_left q (Nat.mul_le_mul_left q r)
  have s := H.size.1
  exact ⟨k,hk,by grind⟩

/-- A single matrix estimate, including the diagonal:
|Cov(I_i,I_j) - 1_{i=j}/q| ≤ 22/q^2. The witness k is the joint count. -/
theorem covariance [DecidableEq ι] (i j : ι) :
    ∃ k, Count (fun x => E i x ∧ E j x) k ∧
      let a := q*(q*k)*n
      let b := (q*m i)*(q*m j) + (if i=j then q*n*n else 0)
      a ≤ b+22*(n*n) ∧ b ≤ a+22*(n*n) := by
  have prod := Nat.mul_le_mul (H.mean i).2.2 (H.mean j).2.2
  by_cases h : i=j
  · subst j
    refine ⟨_,(H.single i).congr (fun _ => by simp),?_⟩
    have a := Nat.mul_le_mul_right n (H.mean i).1
    have b := Nat.mul_le_mul_right n (H.mean i).2.1
    simp only [ite_true]
    grind
  · obtain ⟨k,hk,e⟩ := H.joint h
    refine ⟨k,hk,?_⟩
    have a := Nat.mul_le_mul_right n e
    simp only [h,ite_false]
    grind

end Regular

namespace Table

variable (T : Table p X)

theorem seven (w : Place p p) :
    Regular p (p*T.total) (p*p) (fun _ => True) T.full T.mass := by
  refine ⟨((Count.allFin p).prod T.allX).congr (fun _ => by simp),fun _ _ _ => trivial,
    T.fullCount w,?_,?_,fun _ _ => T.fullPair w⟩
  · have hp := w.gt
    obtain ⟨s,t⟩ := T.size
    have a := Nat.mul_le_mul_left p s
    have b := Nat.mul_le_mul_left p t
    have c := Nat.mul_le_mul_right (p*p) hp
    have d := Nat.mul_le_mul_right (p*(p*p)) hp
    grind
  · intro i
    cases i with
    | none =>
      have hp := w.gt
      have a := Nat.mul_le_mul_right p hp
      obtain ⟨s,t⟩ := T.size
      unfold mass
      grind
    | some i =>
      obtain ⟨s,t⟩ := T.main i
      have e := T.exceptional i
      have hp := w.gt
      have a := Nat.mul_le_mul_left (p-1) s
      have b := Nat.mul_le_mul_left (p-1) t
      have d : (p-1)+1=p := by omega
      simp only [mass]
      have f : (p-1)*(p*p)+p*p=p*(p*p) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, d]
      have g := Nat.mul_le_mul_right (2*p) (Nat.sub_le p 1)
      grind

theorem six (w : Place p p) {u : Fin p} (hu : u≠0) :
    Regular p T.total p (fun _ => True) (T.hit u) T.good := by
  refine ⟨T.allX,fun _ _ _ => trivial,T.unitSlot u hu,?_,?_,?_⟩
  · have hp := w.gt
    obtain ⟨s,t⟩ := T.size
    have c := Nat.mul_le_mul_right p hp
    have d := Nat.mul_le_mul_right (p*p) hp
    grind
  · intro i
    obtain ⟨s,t⟩ := T.main i
    omega
  · intro i j ne
    exact ⟨_,T.unitPair u hu i j ne,by have := T.off i j; omega⟩

/-- Condition on n nonzero at a fixed residue u. -/
def kept (u : Fin p) (x : X) : Prop := ¬ T.hit u .N x

def leftHit (u : Fin p) (i : {i : Slot // i≠.N}) (x : X) : Prop :=
  T.hit u i.val x ∧ T.kept u x

def leftMass (i : {i : Slot // i≠.N}) : Nat := T.good i.val - T.both i.val .N

private theorem keptCount {u : Fin p} {a : Nat} (h : Count (T.hit u .N) a) :
    Count (T.kept u) (T.total-a) := by
  have g := subCount T.allX (Q:=T.hit u .N) (h.congr (fun _ => by simp))
  exact g.congr (fun _ => by simp [kept])

theorem five (hp : 2 < p) {u : Fin p} (hu : u≠0) :
    Regular p (T.total - T.good .N) p (T.kept u) (T.leftHit u) T.leftMass := by
  refine ⟨T.keptCount (T.unitSlot u hu .N),fun _ _ hx => hx.2,?_,?_,?_,?_⟩
  · intro i
    exact subCount (T.unitSlot u hu i.val) (Q:=T.hit u .N) (T.unitPair u hu i.val .N i.property)
  · obtain ⟨s,t⟩ := T.size
    have m := (T.main .N).1
    have c := Nat.mul_le_mul_right p hp
    have d := Nat.mul_le_mul_right (p*p) hp
    grind
  · intro i
    obtain ⟨s,t⟩ := T.main i.val
    have a := T.off i.val .N
    unfold leftMass
    omega
  · intro i j ne
    have h := T.unitPair u hu i.val j.val (fun e => ne (Subtype.ext e))
    have inc : ∀ x, T.leftHit u i x ∧ T.leftHit u j x → pair (T.hit u) i.val j.val x :=
      fun _ hx => ⟨hx.1.1,hx.2.1⟩
    obtain ⟨k,hk⟩ := h.restrict inc
    have r := Nat.le_trans (smaller hk h inc) (T.off i.val j.val)
    exact ⟨k,hk,by omega⟩

/-- The sieve density g at every fixed u, including 0:
1/p - 6/p^2 ≤ g ≤ 4/p. -/
theorem sieveDensity (w : Place p p) (u : Fin p) :
    ∃ k, Count (T.hit u .N) k ∧ p*T.total ≤ p*(p*k)+6*T.total ∧ p*k ≤ 4*T.total := by
  by_cases h : u=0
  · subst u
    refine ⟨_,T.zeroSlot .N,?_⟩
    obtain ⟨s,t⟩ := T.size
    have hp := w.gt
    have c := Nat.mul_le_mul_right p hp
    have d := Nat.mul_le_mul_right (p*p) hp
    have a := Nat.mul_le_mul_left p (T.exceptional .N)
    have b := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p T.zeroN)
    have f := Nat.mul_le_mul_left p s
    grind
  · exact ⟨_,T.unitSlot u h .N, ((T.six w h).mean .N).2⟩

/-- When u=0 the events may coincide. Keep the weaker 1/p order
for both single events and intersections after excluding n=0. -/
theorem fiveZero (hp : 2 < p) :
    let n := T.total - T.bad .N
    Count (T.kept 0) n ∧ p^3 ≤ 5*n ∧
    ∀ i j, ∃ a b k, Count (T.leftHit 0 i) a ∧ Count (T.leftHit 0 j) b ∧
      Count (fun x => T.leftHit 0 i x ∧ T.leftHit 0 j x) k ∧
      p*a ≤ 10*n ∧ p*b ≤ 10*n ∧ p*k ≤ 10*n ∧
      p*k*n ≤ p*a*b+10*(n*n) ∧ p*a*b ≤ p*k*n+10*(n*n) := by
  let n := T.total - T.bad .N
  have pop : Count (T.kept 0) n := T.keptCount (T.zeroSlot .N)
  have base : p^3 ≤ 5*n := by
    have e := T.exceptional .N
    have t := T.size.2
    have c := Nat.mul_le_mul_right p hp
    have d := Nat.mul_le_mul_right (p*p) hp
    unfold n
    grind
  have one (i : {i : Slot // i≠.N}) : ∃ a, Count (T.leftHit 0 i) a ∧ p*a ≤ 10*n := by
    have h := T.zeroSlot i.val
    have inc : ∀ x, T.leftHit 0 i x → T.hit 0 i.val x := fun _ hx => hx.1
    obtain ⟨a,ha⟩ := h.restrict inc
    have r := Nat.mul_le_mul_left p (Nat.le_trans (smaller ha h inc) (T.exceptional i.val))
    exact ⟨a,ha,by grind⟩
  refine ⟨pop,base,?_⟩
  intro i j
  obtain ⟨a,ha,sa⟩ := one i
  obtain ⟨b,hb,sb⟩ := one j
  have inc : ∀ x, T.leftHit 0 i x ∧ T.leftHit 0 j x → T.leftHit 0 i x := fun _ => And.left
  obtain ⟨k,hk⟩ := ha.restrict inc
  have sk := Nat.le_trans (Nat.mul_le_mul_left p (smaller hk ha inc)) sa
  have bk := Nat.mul_le_mul_right n sk
  have ab := Nat.mul_le_mul sa (smaller hb pop (fun _ hx => hx.2))
  exact ⟨a,b,k,ha,hb,hk,sa,sb,sk,by grind,by grind⟩

end Table

theorem Regular.positive {q n B : Nat} {S : X → Prop} {E : ι → X → Prop} {m : ι → Nat}
    (h : Regular q n B S E m) (hq : 0<q) (hb : 0<B) : 0<n := by
  have z := Nat.mul_pos hq (Nat.mul_pos hq hb)
  have s := h.size.1
  omega

/-- Identification with the original, unscaled polynomials in the paper. -/
def value (a b v d f n : Fin p) : Slot → Fin p
  | .A => a
  | .B => b
  | .V => v
  | .D => d
  | .F => f
  | .N => n

theorem originalI (w : Place p p) (hp : 2 < p) (c : Fin p) (x : Box p)
    (d : Fin p) (eq : x.D = 4*d) :
    x.e*x.f=4*x.a*x.a*d+1 ∧ ∀ i, hitI c i x ↔
      value x.a (c*x.e-x.a) x.e d x.f (4*x.a*c*d-x.f) i=0 := by
  have e := x.quad
  refine ⟨by grind,?_⟩
  intro i
  have t : x.D=0 ↔ d=0 := eq ▸ (scaleD w hp).2.2 d
  cases i <;> simp only [hitI,value] <;> grind

theorem originalII (w : Place p p) (hp : 2 < p) (e : Fin p) (x : Triple p)
    (d : Fin p) (eq : x.D = 4*d) :
    ∀ i, hitII e i x ↔ value x.a (x.c*e-x.a) x.c d (4*x.a*x.c*d-1)
      ((4*x.a*x.c*d-1)*e-4*x.a*x.a*d) i=0 := by
  intro i
  have t : x.D=0 ↔ d=0 := eq ▸ (scaleD w hp).2.2 d
  cases i <;> simp only [hitII,value] <;> grind

#print axioms sizeI
#print axioms sizeII
#print axioms countI
#print axioms countII
#print axioms countPairI
#print axioms countPairII
#print axioms first
#print axioms second
#print axioms scaleD
#print axioms originalI
#print axioms originalII
#print axioms Table.fullCount
#print axioms Table.fullPair
#print axioms Table.seven
#print axioms Table.six
#print axioms Table.five
#print axioms Table.sieveDensity
#print axioms Table.fiveZero
#print axioms Regular.positive
#print axioms Regular.mean
#print axioms Regular.joint
#print axioms Regular.covariance

end Egyptian.Marks
