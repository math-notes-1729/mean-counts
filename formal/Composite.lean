import Local

/-!
CRT for reduced Type I and Type II local rows, after D=m*d.
The gcd tests apply separately at every prime dividing the modulus.
The base inputs m and n are arbitrary natural numbers; only their
images in the respective residue rings enter the two row types.
-/

namespace MeanDensity.Composite

set_option maxHeartbeats 1100000

structure Iso (X Y : Type) where
  toFun : X → Y
  back : Y → X
  left : ∀ x, back (toFun x) = x
  right : ∀ y, toFun (back y) = y

abbrev Full (X : Type) (k : Nat) := Count (fun _ : X => True) k

namespace Iso
variable {X Y Z W : Type}

def symm (e : Iso X Y) : Iso Y X := ⟨e.back,e.toFun,e.right,e.left⟩

def thenIso (e : Iso X Y) (d : Iso Y Z) : Iso X Z :=
  ⟨fun x => d.toFun (e.toFun x),fun z => e.back (d.back z),
   fun x => by rw [d.left,e.left],fun z => by rw [e.right,d.right]⟩

def prod (e : Iso X Y) (d : Iso Z W) : Iso (X × Z) (Y × W) :=
  ⟨fun x => (e.toFun x.1,d.toFun x.2), fun y => (e.back y.1,d.back y.2),
    fun x => by simp [e.left,d.left], fun y => by simp [e.right,d.right]⟩

theorem transport (e : Iso X Y) {k : Nat} (h : Full X k) : Full Y k :=
  h.projection e.back (fun _ _ => trivial)
    (fun x y _ _ eq => (e.right x).symm.trans ((congrArg e.toFun eq).trans (e.right y)))
    (fun x _ => ⟨e.toFun x,trivial,e.left x⟩)

theorem injSurj {k : Nat} {f : X → Y} (a : Full X k) (b : Full Y k)
    (inj : Function.Injective f) : Function.Surjective f := by
  obtain ⟨s,hs,ms,ls⟩ := a
  obtain ⟨t,ht,mt,lt⟩ := b
  have nd : (s.map f).Nodup :=
    List.pairwise_map.mpr (hs.imp fun ne e => ne (inj e))
  intro y
  have h : y ∈ s.map f := by
    apply Classical.byContradiction
    intro bad
    have v := (List.nodup_cons.mpr ⟨bad,nd⟩).length_le_of_subset
      (show y :: s.map f ⊆ t from fun z _ => (mt z).mpr trivial)
    rw [List.length_cons,List.length_map,ls,lt] at v
    omega
  obtain ⟨x,_,e⟩ := List.mem_map.mp h
  exact ⟨x,e⟩

noncomputable def ofInj {k : Nat} (a : Full X k) (b : Full Y k)
    (f : X → Y) (inj : Function.Injective f) : Iso X Y :=
  let inv := fun y => Classical.choose (injSurj a b inj y)
  have r : ∀ y, f (inv y) = y := fun y => Classical.choose_spec (injSurj a b inj y)
  ⟨f,inv,fun x => inj (r (f x)),r⟩

end Iso

theorem productCount {X Y : Type} {u v : Nat} (h : Full X u) (g : Full Y v) :
    Full (X × Y) (u*v) := (h.prod g).congr (fun _ => by simp)

variable {A B N p : Nat}

def down (A : Nat) [NeZero A] (x : Fin N) := Fin.ofNat A x.val

theorem dnat [NeZero A] [NeZero N] (d : A ∣ N) (x : Nat) :
    down A (Fin.ofNat N x) = Fin.ofNat A x :=
  Fin.ext (Nat.mod_mod_of_dvd _ d)

theorem done [NeZero A] [NeZero N] (d : A ∣ N) : down A (1 : Fin N) = 1 :=
  dnat d 1

theorem dadd [NeZero A] (d : A ∣ N) (x y : Fin N) :
    down A (x+y) = down A x + down A y := by
  apply Fin.ext
  unfold down
  rw [Fin.val_ofNat, Fin.val_add, Nat.mod_mod_of_dvd _ d,Fin.val_add,
    Fin.val_ofNat,Fin.val_ofNat,← Nat.add_mod]

theorem dmul [NeZero A] (d : A ∣ N) (x y : Fin N) :
    down A (x*y) = down A x * down A y := by
  apply Fin.ext
  unfold down
  rw [Fin.val_ofNat, Fin.val_mul, Nat.mod_mod_of_dvd _ d,Fin.val_mul,
    Fin.val_ofNat,Fin.val_ofNat,← Nat.mul_mod]

theorem dsub [NeZero A] [NeZero N] (d : A ∣ N) (x y : Fin N) :
    down A (x-y) = down A x - down A y := by
  have e := dadd d (x-y) y
  rw [show x-y+y = x by grind] at e
  grind

theorem eqCRT [NeZero A] [NeZero B] (cop : Nat.Coprime A B) {x y : Fin (A*B)} :
    x = y ↔ down A x = down A y ∧ down B x = down B y := by
  have le : ∀ x y : Fin (A*B), down A x = down A y → down B x = down B y →
      x.val ≤ y.val := by
    intro a b e g
    have d : A ∣ a.val-b.val :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (congrArg Fin.val e))
    have f : B ∣ a.val-b.val :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (congrArg Fin.val g))
    have := Nat.eq_zero_of_dvd_of_lt (cop.mul_dvd_of_dvd_of_dvd d f)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)
    omega
  exact ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,
    fun ⟨h,k⟩ => Fin.ext (Nat.le_antisymm (le _ _ h k) (le _ _ h.symm k.symm))⟩

noncomputable def crt [NeZero A] [NeZero B] (cop : Nat.Coprime A B) :
    Iso (Fin (A*B)) (Fin A × Fin B) :=
  Iso.ofInj (Count.allFin _) (productCount (Count.allFin A) (Count.allFin B))
    (fun x => (down A x,down B x))
    (fun _ _ h => (eqCRT cop).mpr (Prod.mk.inj h))

/-- The test gcd(x,y,N)=1, allowing different unit coordinates
    at different primes of the same modulus. -/
def Apart (x y : Fin N) := Nat.Coprime N (Nat.gcd x.val y.val)

theorem modGcd (n x y : Nat) :
    Nat.gcd n (Nat.gcd (x%n) (y%n)) = Nat.gcd n (Nat.gcd x y) := by
  apply Nat.dvd_antisymm
  · have d := Nat.gcd_dvd_left n (Nat.gcd (x%n) (y%n))
    have g := Nat.gcd_dvd_right n (Nat.gcd (x%n) (y%n))
    exact Nat.dvd_gcd d (Nat.dvd_gcd
      ((Nat.dvd_mod_iff d).mp (Nat.dvd_trans g (Nat.gcd_dvd_left _ _)))
      ((Nat.dvd_mod_iff d).mp (Nat.dvd_trans g (Nat.gcd_dvd_right _ _))))
  · have d := Nat.gcd_dvd_left n (Nat.gcd x y)
    have g := Nat.gcd_dvd_right n (Nat.gcd x y)
    exact Nat.dvd_gcd d (Nat.dvd_gcd
      ((Nat.dvd_mod_iff d).mpr (Nat.dvd_trans g (Nat.gcd_dvd_left _ _)))
      ((Nat.dvd_mod_iff d).mpr (Nat.dvd_trans g (Nat.gcd_dvd_right _ _))))

theorem apartCRT [NeZero A] [NeZero B] (x y : Fin (A*B)) :
    Apart x y ↔ Apart (down A x) (down A y) ∧ Apart (down B x) (down B y) := by
  unfold Apart down
  rw [Nat.coprime_mul_iff_left]
  simp only [Fin.val_ofNat,Nat.Coprime,modGcd]

theorem apartPower (w : Place p N) (x y : Fin N) :
    Apart x y ↔ U p x ∨ U p y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have hx : p ∣ x.val := Classical.byContradiction (fun t => bad (.inl t))
    have hy : p ∣ y.val := Classical.byContradiction (fun t => bad (.inr t))
    have g := Nat.dvd_gcd w.divides (Nat.dvd_gcd hx hy)
    rw [Nat.Coprime.gcd_eq_one h] at g
    exact Nat.ne_of_gt w.gt (Nat.eq_one_of_dvd_one g)
  · intro h
    let d := Nat.gcd x.val y.val
    have hd : ¬ p ∣ d := by
      intro hp
      exact h.elim (fun a => a (Nat.dvd_trans hp (Nat.gcd_dvd_left _ _)))
        (fun b => b (Nat.dvd_trans hp (Nat.gcd_dvd_right _ _)))
    have hc : Nat.Coprime p d := by
      rcases w.prime _ (Nat.gcd_dvd_left p d) with e | e
      · exact e
      · exact absurd (e ▸ Nat.gcd_dvd_right p d) hd
    obtain ⟨i,eq⟩ := w.power
    change Nat.Coprime N d
    exact eq.symm ▸ hc.pow_left (i+1)

/- Each row has exactly its paper coordinates, including f as the name
   of the Type II variable e. No auxiliary coordinate is introduced. -/

structure I (N : Nat) where
  a : Fin N
  f : Fin N
  d : Fin N
  c : Fin N
  e : Fin N

structure II (N : Nat) where
  a : Fin N
  f : Fin N
  d : Fin N
  c : Fin N

def I.good [NeZero N] (m n : Nat) (x : I N) : Prop :=
  let M := Fin.ofNat N m
  let R := Fin.ofNat N n
  x.e*x.f = x.a*x.a*(M*x.d)+1 ∧ R = x.a*(M*x.d)*x.c-x.f ∧
    Apart x.c (x.a*x.f) ∧ Apart M R

def II.good [NeZero N] (m n : Nat) (x : II N) : Prop :=
  let M := Fin.ofNat N m
  let R := Fin.ofNat N n
  R = (M*x.a*x.c*x.d-1)*x.f-M*x.a*x.a*x.d ∧ Apart x.a x.c ∧
    Apart x.f (x.a*x.d) ∧ Apart M R

abbrev RowI (N m n : Nat) [NeZero N] := {x : I N // I.good m n x}
abbrev RowII (N m n : Nat) [NeZero N] := {x : II N // II.good m n x}

def I.reduce (A : Nat) [NeZero A] (x : I N) : I A :=
  ⟨down A x.a,down A x.f,down A x.d,down A x.c,down A x.e⟩

def II.reduce (A : Nat) [NeZero A] (x : II N) : II A :=
  ⟨down A x.a,down A x.f,down A x.d,down A x.c⟩

section CRT
variable [NeZero A] [NeZero B]

theorem I.good_split (h : Nat.Coprime A B) (m n : Nat) (x : I (A*B)) :
    I.good m n x ↔ I.good m n (x.reduce A) ∧ I.good m n (x.reduce B) := by
  have a := Nat.dvd_mul_right A B
  have b := Nat.dvd_mul_left B A
  unfold I.good
  dsimp only [I.reduce]
  rw [eqCRT h,eqCRT h (x := Fin.ofNat (A*B) n),apartCRT,apartCRT]
  simp only [dadd a,dadd b,dmul a,dmul b,dsub a,dsub b,dnat a,dnat b,done a,done b]
  grind only

theorem II.good_split (h : Nat.Coprime A B) (m n : Nat) (x : II (A*B)) :
    II.good m n x ↔ II.good m n (x.reduce A) ∧ II.good m n (x.reduce B) := by
  have a := Nat.dvd_mul_right A B
  have b := Nat.dvd_mul_left B A
  unfold II.good
  dsimp only [II.reduce]
  rw [eqCRT h,apartCRT,apartCRT,apartCRT]
  simp only [dmul a,dmul b,dsub a,dsub b,dnat a,dnat b,done a,done b]
  grind only

noncomputable def glue (h : Nat.Coprime A B) (x : Fin A) (y : Fin B) : Fin (A*B) :=
  (crt h).back (x,y)

theorem getA (h : Nat.Coprime A B) (x : Fin A) (y : Fin B) :
    down A (glue h x y) = x := congrArg Prod.fst ((crt h).right (x,y))

theorem getB (h : Nat.Coprime A B) (x : Fin A) (y : Fin B) :
    down B (glue h x y) = y := congrArg Prod.snd ((crt h).right (x,y))

theorem getAB (h : Nat.Coprime A B) (z : Fin (A*B)) :
    glue h (down A z) (down B z) = z := (crt h).left z

noncomputable def allI (h : Nat.Coprime A B) : Iso (I (A*B)) (I A × I B) where
  toFun := fun x => (x.reduce A,x.reduce B)
  back := fun ⟨x,y⟩ => ⟨glue h x.a y.a,glue h x.f y.f,glue h x.d y.d,
    glue h x.c y.c,glue h x.e y.e⟩
  left := by intro x; simp [I.reduce,getAB]
  right := by rintro ⟨x,y⟩; simp [I.reduce,getA,getB]

noncomputable def allII (h : Nat.Coprime A B) : Iso (II (A*B)) (II A × II B) where
  toFun := fun x => (x.reduce A,x.reduce B)
  back := fun ⟨x,y⟩ => ⟨glue h x.a y.a,glue h x.f y.f,glue h x.d y.d,glue h x.c y.c⟩
  left := by intro x; simp [II.reduce,getAB]
  right := by rintro ⟨x,y⟩; simp [II.reduce,getA,getB]

def restrict {X Y Z : Type} (iso : Iso X (Y × Z))
    (P : X → Prop) (Q : Y → Prop) (R : Z → Prop)
    (test : ∀ x, P x ↔ Q (iso.toFun x).1 ∧ R (iso.toFun x).2) :
    Iso {x // P x} ({y // Q y} × {z // R z}) where
  toFun := fun x => (⟨_,((test _).mp x.property).1⟩,⟨_,((test _).mp x.property).2⟩)
  back := fun ⟨y,z⟩ => ⟨iso.back (y.val,z.val),by
    rw [test,iso.right]; exact ⟨y.property,z.property⟩⟩
  left := fun x => Subtype.ext (iso.left x.val)
  right := fun ⟨y,z⟩ => Prod.ext (Subtype.ext (congrArg Prod.fst (iso.right (y.val,z.val))))
    (Subtype.ext (congrArg Prod.snd (iso.right (y.val,z.val))))

noncomputable def crtI (h : Nat.Coprime A B) (m n : Nat) :
    Iso (RowI (A*B) m n) (RowI A m n × RowI B m n) :=
  restrict (allI h) (I.good m n) (I.good m n) (I.good m n) (I.good_split h m n)

noncomputable def crtII (h : Nat.Coprime A B) (m n : Nat) :
    Iso (RowII (A*B) m n) (RowII A m n × RowII B m n) :=
  restrict (allII h) (II.good m n) (II.good m n) (II.good m n) (II.good_split h m n)

/-- The two inverse identities on each type, including all the gcd tests. -/
theorem rowCRT (h : Nat.Coprime A B) (m n : Nat) :
    (∀ x, (crtI h m n).back ((crtI h m n).toFun x) = x) ∧
    (∀ y, (crtI h m n).toFun ((crtI h m n).back y) = y) ∧
    (∀ x, (crtII h m n).back ((crtII h m n).toFun x) = x) ∧
    (∀ y, (crtII h m n).toFun ((crtII h m n).back y) = y) :=
  ⟨(crtI h m n).left,(crtI h m n).right,(crtII h m n).left,(crtII h m n).right⟩

end CRT

#print axioms rowCRT

/-- Pairings preserve a and the named factor f, in addition to the
    fixed full residue n. -/
def Paired (N m n : Nat) [NeZero N] : Prop :=
  ∃ e : Iso (RowI N m n) (RowII N m n), ∀ x,
    (e.toFun x).val.a = x.val.a ∧ (e.toFun x).val.f = x.val.f

def Dens (N m n k : Nat) [NeZero N] : Prop :=
  Paired N m n ∧ Full (RowI N m n) k ∧ Full (RowII N m n) k

theorem multiply [NeZero A] [NeZero B] (h : Nat.Coprime A B)
    {m n u v : Nat} (a : Dens A m n u) (b : Dens B m n v) :
    Dens (A*B) m n (u*v) := by
  obtain ⟨⟨e,he⟩,ai,aii⟩ := a
  obtain ⟨⟨g,hg⟩,bi,bii⟩ := b
  let left := crtI h m n
  let right := crtII h m n
  refine ⟨⟨(left.thenIso (e.prod g)).thenIso right.symm,?_⟩,
    left.symm.transport (productCount ai bi),
    right.symm.transport (productCount aii bii)⟩
  intro x
  let y := left.toFun x
  change glue h (e.toFun y.1).val.a (g.toFun y.2).val.a = x.val.a ∧
    glue h (e.toFun y.1).val.f (g.toFun y.2).val.f = x.val.f
  rw [(he y.1).1,(hg y.2).1,(he y.1).2,(hg y.2).2]
  exact ⟨getAB h x.val.a,getAB h x.val.f⟩

#print axioms multiply

section Power
variable [NeZero N]

theorem cleanI (w : Place p N) (m n : Nat) (x : I N) :
    I.good m n x ↔
    let M := Fin.ofNat N m
    let R := Fin.ofNat N n
    x.e*x.f = 1+M*x.a*x.a*x.d ∧ R+x.f = M*x.a*x.d*x.c ∧
      (U p x.c ∨ U p x.a ∧ U p x.f) := by
  unfold I.good
  dsimp only
  rw [apartPower w,apartPower w,testsI w]

theorem cleanII (w : Place p N) (m n : Nat) (x : II N) :
    II.good m n x ↔
    let M := Fin.ofNat N m
    let R := Fin.ofNat N n
    R+x.f = M*x.a*x.d*(x.c*x.f-x.a) ∧ (U p x.a ∨ U p x.c) ∧
      (U p x.f ∨ U p M ∧ U p x.a ∧ U p x.d) := by
  unfold II.good
  dsimp only
  rw [apartPower w,apartPower w,apartPower w,testsII w]

def primeI (w : Place p N) (m n : Nat) :
    Iso (RowI N m n) (Left p (Fin.ofNat N m) (Fin.ofNat N n)) where
  toFun := fun x =>
    let t := (cleanI w m n x.val).mp x.property
    ⟨x.val.a,x.val.f,x.val.d,x.val.c,x.val.e,t.1,t.2.1,t.2.2⟩
  back := fun y => ⟨⟨y.a,y.f,y.row.d,y.row.c,y.row.e⟩,(cleanI w m n _).mpr
    ⟨y.row.quad,y.row.line,y.row.good⟩⟩
  left := fun _ => rfl
  right := fun _ => rfl

def primeII (w : Place p N) (m n : Nat) :
    Iso (RowII N m n) (Right p (Fin.ofNat N m) (Fin.ofNat N n)) where
  toFun := fun x =>
    let t := (cleanII w m n x.val).mp x.property
    ⟨x.val.a,x.val.f,x.val.d,x.val.c,t.1,t.2.1,t.2.2⟩
  back := fun y => ⟨⟨y.a,y.f,y.row.d,y.row.c⟩,(cleanII w m n _).mpr
    ⟨y.row.line,y.row.good,y.row.red⟩⟩
  left := fun _ => rfl
  right := fun _ => rfl

private theorem matchedFixed (w : Place p N) (m n a f : Fin N) :
    Nonempty (Iso (IRow p m n a f) (IIRow p m n a f)) := by
  obtain ⟨g,b,_,_,l,r⟩ := localBijection w m n a f
  exact ⟨⟨g,b,l,r⟩⟩

noncomputable def primeRows (w : Place p N) (m n : Fin N) :
    Iso (Left p m n) (Right p m n) :=
  let e := fun a f => Classical.choice (matchedFixed w m n a f)
  ⟨fun x => ⟨x.a,x.f,(e _ _).toFun x.row⟩,
   fun y => ⟨y.a,y.f,(e _ _).back y.row⟩,
   fun x => by simp [Iso.left],fun y => by simp [Iso.right]⟩

theorem powerCount (w : Place p N) (m n : Nat) :
    Dens N m n (localNumber p (Fin.ofNat N m) (Fin.ofNat N n)) := by
  let g := (primeI w m n).thenIso (primeRows w _ _)
  have c := bothCounts w (Fin.ofNat N m) (Fin.ofNat N n)
  exact ⟨⟨g.thenIso (primeII w m n).symm,fun _ => ⟨rfl,rfl⟩⟩,
    (primeI w m n).symm.transport c.1,(primeII w m n).symm.transport c.2⟩

end Power

#print axioms powerCount

/- Build a coprime prime-power decomposition without a factorization oracle. -/

def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem primeFactor (N : Nat) (h : 1 < N) : ∃ p, Prime p ∧ p ∣ N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases pr : Prime N
    · exact ⟨N,pr,Nat.dvd_refl _⟩
    · apply Classical.byContradiction
      intro no
      apply pr
      refine ⟨h,?_⟩
      intro d hd
      by_cases e : d = 1 ∨ d = N
      · exact e
      · have pos : 0 < N := by omega
        have := Nat.pos_of_dvd_of_pos hd pos
        have := Nat.le_of_dvd pos hd
        obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
        exact False.elim (no ⟨p,hp,Nat.dvd_trans hpd hd⟩)

theorem strip (hp : Prime p) (N : Nat) (h : 0 < N) :
    ∃ e b, N = p^e*b ∧ ¬ p ∣ b := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases d : p ∣ N
    · have hp0 : 0 < p := Nat.lt_trans (by decide) hp.1
      obtain ⟨e,b,eq,hb⟩ := ih (N/p) (Nat.div_lt_self h hp.1)
        (Nat.div_pos (Nat.le_of_dvd h d) hp0)
      refine ⟨e+1,b,?_,hb⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← eq,Nat.mul_comm,Nat.div_mul_cancel d]
    · exact ⟨0,N,by simp,d⟩

theorem decompose (N : Nat) (h : 1 < N) :
    ∃ p A B, Place p A ∧ N = A*B ∧ Nat.Coprime A B ∧ 0 < B ∧ B < N := by
  obtain ⟨p,hp,d⟩ := primeFactor N h
  have hp0 : 0 < p := Nat.lt_trans (by decide) hp.1
  have hn : 0 < N := by omega
  obtain ⟨e,b,eq,hb⟩ := strip hp (N/p) (Nat.div_pos (Nat.le_of_dvd hn d) hp0)
  have ne : N=p^(e+1)*b := by
    rw [Nat.pow_succ',Nat.mul_assoc,← eq,Nat.mul_comm,Nat.div_mul_cancel d]
  have cop : Nat.Coprime p b := by
    rcases hp.2 _ (Nat.gcd_dvd_left p b) with g|g
    · exact g
    · exact absurd (g ▸ Nat.gcd_dvd_right p b) hb
  have bp : 0 < b := by
    by_cases bz : b = 0
    · rw [bz,Nat.mul_zero] at ne
      omega
    · omega
  have le : b ≤ N/p := by
    rw [eq]
    exact Nat.le_mul_of_pos_left b (Nat.pow_pos hp0)
  exact ⟨p,p^(e+1),b,⟨hp.1,hp.2,⟨e,rfl⟩⟩,ne,cop.pow_left _,bp,
    Nat.lt_of_le_of_lt le (Nat.div_lt_self hn hp.1)⟩

/-- Any coprime factorization may be used. No ordering of its leaves is required. -/
inductive Factors : Nat → Type
  | one : Factors 1
  | power (p N : Nat) (w : Place p N) : Factors N
  | join {A B : Nat} (a : Factors A) (b : Factors B) (h : Nat.Coprime A B) : Factors (A*B)

theorem place_pos (w : Place p N) : 0 < N := by
  obtain ⟨h,e⟩ := w.power
  rw [e]
  exact Nat.pow_pos (Nat.lt_trans (by decide) w.gt)

theorem Factors.pos (z : Factors N) : 0 < N := by
  induction z with
  | one => decide
  | power p N w => exact place_pos w
  | join _ _ _ a b => exact Nat.mul_pos a b

theorem factorable (N : Nat) (h : 0 < N) : Nonempty (Factors N) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hn : N = 1
    · subst N
      exact ⟨Factors.one⟩
    · obtain ⟨p,A,B,w,e,c,b,l⟩ := decompose N (by omega)
      obtain ⟨y⟩ := ih B l b
      exact e.symm ▸ Nonempty.intro (Factors.join (Factors.power p A w) y c)

/-- A product of explicit prime-power cardinalities, one per leaf. -/
def weight (m n : Nat) : {N : Nat} → Factors N → Nat
  | _, .one => 1
  | _, .power p k w =>
    letI : NeZero k := ⟨Nat.ne_of_gt (place_pos w)⟩
    localNumber p (Fin.ofNat k m) (Fin.ofNat k n)
  | _, .join a b _ => weight m n a * weight m n b

private theorem atOne (x y : Fin 1) : x = y := Fin.ext (by omega)

private theorem apartOne (x y : Fin 1) : Apart x y := Nat.coprime_one_left _

private theorem onlyI (m n : Nat) (x y : RowI 1 m n) : x = y := by
  apply Subtype.ext
  obtain ⟨⟨a,f,d,c,e⟩,h⟩ := x
  obtain ⟨⟨a',f',d',c',e'⟩,h'⟩ := y
  simp only [I.mk.injEq]
  exact ⟨atOne _ _,atOne _ _,atOne _ _,atOne _ _,atOne _ _⟩

private theorem onlyII (m n : Nat) (x y : RowII 1 m n) : x = y := by
  apply Subtype.ext
  obtain ⟨⟨a,f,d,c⟩,h⟩ := x
  obtain ⟨⟨a',f',d',c'⟩,h'⟩ := y
  simp only [II.mk.injEq]
  exact ⟨atOne _ _,atOne _ _,atOne _ _,atOne _ _⟩

theorem oneCount (m n : Nat) : Dens 1 m n 1 := by
  let x : RowI 1 m n :=
    ⟨⟨0,0,0,0,0⟩,atOne _ _,atOne _ _,apartOne _ _,apartOne _ _⟩
  let y : RowII 1 m n :=
    ⟨⟨0,0,0,0⟩,atOne _ _,apartOne _ _,apartOne _ _,apartOne _ _⟩
  let e : Iso (RowI 1 m n) (RowII 1 m n) :=
    ⟨fun _ => y,fun _ => x,fun _ => onlyI m n _ _,fun _ => onlyII m n _ _⟩
  have h : Full (RowI 1 m n) 1 :=
    ⟨[x],by simp,fun z => iff_of_true (List.mem_singleton.mpr (onlyI m n z x)) trivial,rfl⟩
  exact ⟨⟨e,fun _ => ⟨atOne _ _,atOne _ _⟩⟩,h,e.transport h⟩

theorem compositeCount (z : Factors N) (m n : Nat) :
    ∀ [NeZero N], Dens N m n (weight m n z) := by
  induction z with
  | one => intro; exact oneCount _ _
  | power p N w => intro; exact powerCount w _ _
  | @join A B a b h ha hb =>
    intro
    letI : NeZero A := ⟨Nat.ne_of_gt a.pos⟩
    letI : NeZero B := ⟨Nat.ne_of_gt b.pos⟩
    exact multiply h ha hb

#print axioms factorable
#print axioms compositeCount

noncomputable def mass (N m n : Nat) [NeZero N] : Nat :=
  weight m n (Classical.choice (factorable N (Nat.pos_of_neZero N)))

theorem allModuli (N m n : Nat) [NeZero N] : Dens N m n (mass N m n) :=
  compositeCount _ _ _

theorem independent [NeZero N] (z : Factors N) (m n : Nat) :
    weight m n z = mass N m n :=
  (compositeCount z m n).2.1.unique (allModuli N m n).2.1

theorem mass_power [NeZero N] (w : Place p N) (m n : Nat) :
    mass N m n = localNumber p (Fin.ofNat N m) (Fin.ofNat N n) :=
  (allModuli N m n).2.1.unique (powerCount w m n).2.1

theorem mass_mul [NeZero A] [NeZero B] (h : Nat.Coprime A B) (m n : Nat) :
    mass (A*B) m n = mass A m n * mass B m n :=
  (allModuli (A*B) m n).2.1.unique
    (multiply h (allModuli A m n) (allModuli B m n)).2.1

/-- No assumptions of squarefreeness, coprime inputs, or an input factorization. -/
theorem residueBijection (N m n : Nat) [NeZero N] :
    ∃ (f : RowI N m n → RowII N m n) (g : RowII N m n → RowI N m n),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
      (∀ x, (f x).val.a = x.val.a ∧ (f x).val.f = x.val.f) := by
  obtain ⟨e,he⟩ := (allModuli N m n).1
  exact ⟨e.toFun,e.back,e.left,e.right,he⟩

#print axioms allModuli
#print axioms independent
#print axioms mass_power
#print axioms mass_mul
#print axioms residueBijection

/- Recover the original variable D and its divisibility restriction. -/

section Original
variable [NeZero N] {m n : Nat}

private theorem unitNumerator (n : Nat) :
    Apart (Fin.ofNat N 1) (Fin.ofNat N n) := by
  unfold Apart Nat.Coprime
  rw [Fin.val_ofNat,Fin.val_ofNat,modGcd]
  have h : Nat.gcd 1 n = 1 := Nat.eq_one_of_dvd_one (Nat.gcd_dvd_left _ _)
  rw [h]
  exact Nat.eq_one_of_dvd_one (Nat.gcd_dvd_right _ _)

omit [NeZero N] in
private theorem vanish {d : Nat} [NeZero d] {x : Fin N} (h : d ∣ x.val) :
    down d x = 0 := Fin.ext (Nat.mod_eq_zero_of_dvd h)

/-- An unscaled Type I row with m dividing its D automatically has
    gcd(m,n,N)=1. This proof works even when the ring has zero divisors. -/
theorem forced (y : RowI N 1 n) (hy : m ∣ y.val.d.val) :
    Apart (Fin.ofNat N m) (Fin.ofNat N n) := by
  let M := Fin.ofNat N m
  let R := Fin.ofNat N n
  let g := Nat.gcd N (Nat.gcd M.val R.val)
  have dg : g ∣ N := Nat.gcd_dvd_left _ _
  have dg' : g ∣ Nat.gcd M.val R.val := Nat.gcd_dvd_right _ _
  have gm : g ∣ m := (Nat.dvd_mod_iff dg).mp (Nat.dvd_trans dg' (Nat.gcd_dvd_left _ _))
  have gn : g ∣ R.val := Nat.dvd_trans dg' (Nat.gcd_dvd_right _ _)
  letI : NeZero g := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos dg (Nat.pos_of_neZero N))⟩
  have line : R + y.val.f = y.val.a * (Fin.ofNat N 1 * y.val.d) * y.val.c := by
    have eq := y.property.2.1
    unfold R
    grind
  have t := congrArg (down g) line
  simp only [dadd dg,dmul dg,vanish gn,vanish (Nat.dvd_trans gm hy)] at t
  have hf : down g y.val.f = 0 := by
    simpa only [Fin.mul_zero,Fin.zero_mul,Fin.zero_add] using t
  have z := congrArg (down g) y.property.1
  simp only [dadd dg,dmul dg,done dg,hf,vanish (Nat.dvd_trans gm hy)] at z
  have oz : (1 : Fin g) = 0 := by
    simpa only [Fin.mul_zero,Fin.zero_mul,Fin.zero_add] using z.symm
  have one : g ∣ 1 := Nat.dvd_of_mod_eq_zero (congrArg Fin.val oz)
  exact Nat.eq_one_of_dvd_one one

def scaleD (x : RowI N m n) : RowI N 1 n :=
  ⟨⟨x.val.a,x.val.f,Fin.ofNat N m*x.val.d,x.val.c,x.val.e⟩,by
    obtain ⟨q,l,g,_⟩ := x.property
    change x.val.e*x.val.f = x.val.a*x.val.a*(1*(Fin.ofNat N m*x.val.d))+1 ∧
      Fin.ofNat N n = x.val.a*(1*(Fin.ofNat N m*x.val.d))*x.val.c-x.val.f ∧
      Apart x.val.c (x.val.a*x.val.f) ∧ Apart (Fin.ofNat N 1) (Fin.ofNat N n)
    exact ⟨by grind,by grind,g,unitNumerator n⟩⟩

theorem scaleD_dvd (hm : m ∣ N) (x : RowI N m n) : m ∣ (scaleD x).val.d.val := by
  change m ∣ (Fin.ofNat N m * x.val.d).val
  rw [Fin.val_mul,Fin.val_ofNat,Nat.mod_mul_mod,Nat.dvd_mod_iff hm]
  exact Nat.dvd_mul_right _ _

theorem scaleD_fibre (hm : m ∣ N) (y : RowI N 1 n) (hy : m ∣ y.val.d.val) :
    Count (fun x : RowI N m n => scaleD x = y) m := by
  refine (scalarFibre hm _ hy).projection (fun x => x.val.d) ?_ ?_ ?_
  · intro x hx
    exact congrArg (fun z : RowI N 1 n => z.val.d) hx
  · rintro ⟨⟨a,f,d,c,e⟩,t⟩ ⟨⟨a',f',d',c',e'⟩,u⟩ hx hz ed
    have q := congrArg Subtype.val (hx.trans hz.symm)
    simp only [scaleD,I.mk.injEq] at q
    apply Subtype.ext
    exact congrArg id (by simp only [I.mk.injEq]; exact ⟨q.1,q.2.1,ed,q.2.2.2⟩)
  · intro d hd
    have g : I.good m n ⟨y.val.a,y.val.f,d,y.val.c,y.val.e⟩ := by
      have q := y.property.1
      have t := y.property.2.1
      have one : Fin.ofNat N 1 = 1 := rfl
      simp only [one] at q t
      unfold I.good
      dsimp only
      rw [hd]
      exact ⟨by grind,by grind,y.property.2.2.1,forced y hy⟩
    refine ⟨⟨_,g⟩,Subtype.ext ?_,rfl⟩
    change I.mk y.val.a y.val.f (Fin.ofNat N m*d) y.val.c y.val.e = y.val
    rw [hd]

theorem rawCount (hm : m ∣ N) (n : Nat) :
    ∃ j, Count (fun y : RowI N 1 n => m ∣ y.val.d.val) j ∧ j*m = mass N m n := by
  obtain ⟨j,hj⟩ := (allModuli N 1 n).2.1.restrict
    (S := fun y => m ∣ y.val.d.val) (fun _ _ => trivial)
  refine ⟨j,hj,Count.unique ?_ (allModuli N m n).2.1⟩
  exact hj.fibres scaleD (fun x _ => scaleD_dvd hm x)
    (fun y hy => (scaleD_fibre hm y hy).congr (fun _ => by simp))

end Original

#print axioms forced
#print axioms scaleD_fibre
#print axioms rawCount

/- A single arbitrary condition on n can now be imposed on the true
   disjoint union of row spaces. In particular it can specify n mod q. -/

theorem countFamily {X : Type} (T : X → Type) (P : ∀ x, T x → Prop)
    (c : X → Nat) (hc : ∀ x, Count (P x) (c x)) (s : List X) (hs : s.Nodup) :
    Count (fun z : Sigma T => z.1 ∈ s ∧ P z.1 z.2) (s.map c).sum := by
  have block : ∀ x, Count (fun z : Sigma T => z.1 = x ∧ P z.1 z.2) (c x) := by
    intro x
    obtain ⟨l,nd,mem,len⟩ := hc x
    let pair := fun t : T x => Sigma.mk x t
    refine ⟨l.map pair,List.pairwise_map.mpr (nd.imp ?_),?_,by rw [List.length_map,len]⟩
    · intro a b ne eq
      exact ne (by simpa [pair] using eq)
    · rintro ⟨y,t⟩
      constructor
      · intro h
        obtain ⟨z,hz,e⟩ := List.mem_map.mp h
        rw [← e]
        exact ⟨rfl,(mem z).mp hz⟩
      · rintro ⟨e,pt⟩
        change y = x at e
        subst y
        exact List.mem_map.mpr ⟨t,(mem t).mpr pt,rfl⟩
  induction s with
  | nil => exact Count.empty (fun _ h => List.not_mem_nil h.1)
  | cons x s ih =>
    have ⟨hx,ns⟩ := List.nodup_cons.mp hs
    rw [List.map_cons,List.sum_cons]
    refine (block x).join (ih ns) (fun _ a b => hx (a.1 ▸ b.1)) ?_
    intro z
    rw [List.mem_cons]
    grind only

section Progressions

variable [NeZero N]

abbrev FamilyI (N m : Nat) [NeZero N] := Sigma (fun r : Fin N => RowI N m r.val)
abbrev FamilyII (N m : Nat) [NeZero N] := Sigma (fun r : Fin N => RowII N m r.val)

def residues (N q r : Nat) :=
  (List.finRange N).filter (fun n => decide (n.val % q = r % q))

omit [NeZero N] in
theorem residue_list (q r : Nat) (n : Fin N) :
    n ∈ residues N q r ↔ n.val % q = r % q := by
  simp [residues,List.mem_finRange]

noncomputable def progressMass (N m q r : Nat) [NeZero N] :=
  ((residues N q r).map (fun n => mass N m n.val)).sum

/-- Both integer counts and the m-to-one correction using the original D.
    For q dividing N the filter is intrinsic on Z/NZ. -/
theorem progressionCounts {m : Nat} (hm : m ∣ N) (q r : Nat) :
    Count (fun z : FamilyI N m => z.1.val % q = r % q) (progressMass N m q r) ∧
    Count (fun z : FamilyII N m => z.1.val % q = r % q) (progressMass N m q r) ∧
    ∃ j, Count (fun z : FamilyI N 1 => z.1.val % q = r % q ∧ m ∣ z.2.val.d.val) j ∧
         j*m = progressMass N m q r := by
  let s := residues N q r
  have nd : s.Nodup := (List.nodup_finRange _).filter _
  let f := fun x : Fin N => mass N m x.val
  refine ⟨?_,?_,?_⟩
  · have h := countFamily (fun x : Fin N => RowI N m x.val) (fun _ _ => True)
      f (fun x => (allModuli N m x.val).2.1) s nd
    exact h.congr fun z => by simp only [s,residue_list,and_true]
  · have h := countFamily (fun x : Fin N => RowII N m x.val) (fun _ _ => True)
      f (fun x => (allModuli N m x.val).2.2) s nd
    exact h.congr fun z => by simp only [s,residue_list,and_true]
  · obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun x : Fin N => rawCount hm x.val)
    have h := countFamily (fun x : Fin N => RowI N 1 x.val)
      (fun _ y => m ∣ y.val.d.val) g (fun x => (hg x).1) s nd
    have e : ∀ l : List (Fin N), (l.map g).sum*m = (l.map f).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.map_cons,List.sum_cons,Nat.add_mul,(hg x).2,ih,List.map_cons,List.sum_cons]
    exact ⟨_,h.congr (fun z => by simp only [s,residue_list]),e s⟩

theorem familyPairing (N m : Nat) [NeZero N] :
    ∃ e : Iso (FamilyI N m) (FamilyII N m), ∀ x,
      (e.toFun x).1 = x.1 ∧ (e.toFun x).2.val.a = x.2.val.a ∧
      (e.toFun x).2.val.f = x.2.val.f := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun n : Fin N => (allModuli N m n.val).1)
  let e : Iso (FamilyI N m) (FamilyII N m) :=
    ⟨fun x => ⟨x.1,(g x.1).toFun x.2⟩,fun y => ⟨y.1,(g y.1).back y.2⟩,
      by rintro ⟨x,y⟩; simp [Iso.left],by rintro ⟨x,y⟩; simp [Iso.right]⟩
  exact ⟨e,fun x => ⟨rfl,hg x.1 x.2⟩⟩

end Progressions

#print axioms progressionCounts
#print axioms familyPairing

/- Multiplicativity after restricting n to a progression. -/

theorem restrictedI (N m q r : Nat) [NeZero N] :
    Count (fun z : FamilyI N m => z.1.val % q = r % q) (progressMass N m q r) := by
  have h := countFamily (fun x : Fin N => RowI N m x.val) (fun _ _ => True)
    (fun x => mass N m x.val) (fun x => (allModuli N m x.val).2.1)
    (residues N q r) ((List.nodup_finRange _).filter _)
  exact h.congr fun z => by simp only [residue_list,and_true]

theorem singleI {N : Nat} [NeZero N] (m : Nat) (t : Fin N) :
    Count (fun z : FamilyI N m => z.1 = t) (mass N m t.val) := by
  have h := countFamily (fun x : Fin N => RowI N m x.val) (fun _ _ => True)
    (fun x => mass N m x.val) (fun x => (allModuli N m x.val).2.1)
    [t] (by simp)
  rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  exact h.congr fun z => by simp

theorem periodic (N m n : Nat) [NeZero N] : mass N m (n % N) = mass N m n := by
  have e : I.good (N := N) m (n%N) = I.good m n := by
    funext x
    have red : Fin.ofNat N (n%N) = Fin.ofNat N n := Fin.ext (Nat.mod_mod n N)
    unfold I.good
    rw [red]
  have t : RowI N m (n%N) = RowI N m n := congrArg Subtype e
  have h := (allModuli N m (n%N)).2.1
  rw [t] at h
  exact h.unique (allModuli N m n).2.1

theorem weightedFibres {X Y : Type} (f : X → Y) (c : Y → Nat)
    (h : ∀ y, Count (fun x => f x = y) (c y))
    (s : List Y) (nd : s.Nodup) : Count (fun x => f x ∈ s) (s.map c).sum := by
  induction s with
  | nil => exact Count.empty (fun _ => List.not_mem_nil)
  | cons y s ih =>
    obtain ⟨ny,ns⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    exact (h y).join (ih ns) (fun _ e g => ny (e ▸ g)) (fun _ => List.mem_cons)

section AggregateCRT
variable [NeZero A] [NeZero B]

theorem modSplit {q t : Nat} (cop : Nat.Coprime A B) (a : q ∣ A) (b : t ∣ B)
    (n : Fin (A*B)) (r : Nat) :
    n.val % (q*t) = r % (q*t) ↔
    (down A n).val % q = r % q ∧ (down B n).val % t = r % t := by
  letI : NeZero q := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos a (Nat.pos_of_neZero A))⟩
  letI : NeZero t := ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos b (Nat.pos_of_neZero B))⟩
  have h : Nat.Coprime q t :=
    Nat.Coprime.coprime_dvd_left a (Nat.Coprime.coprime_dvd_left b cop.symm).symm
  have e := eqCRT h (x := Fin.ofNat (q*t) n.val) (y := Fin.ofNat (q*t) r)
  rw [dnat (Nat.dvd_mul_right q t),dnat (Nat.dvd_mul_right q t),
      dnat (Nat.dvd_mul_left t q),dnat (Nat.dvd_mul_left t q)] at e
  unfold down
  rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_mod_of_dvd _ a,Nat.mod_mod_of_dvd _ b]
  exact ⟨fun g => ⟨congrArg Fin.val (e.mp (Fin.ext g)).1,
                     congrArg Fin.val (e.mp (Fin.ext g)).2⟩,
    fun ⟨x,y⟩ => congrArg Fin.val (e.mpr ⟨Fin.ext x,Fin.ext y⟩)⟩

theorem jointResidue (cop : Nat.Coprime A B) (m : Nat) (n : Fin (A*B)) :
    Count (fun z : FamilyI A m × FamilyI B m => glue cop z.1.1 z.2.1 = n)
      (mass (A*B) m n.val) := by
  have a : mass A m (down A n).val = mass A m n.val := periodic A m n.val
  have b : mass B m (down B n).val = mass B m n.val := periodic B m n.val
  rw [mass_mul cop,← a,← b]
  refine ((singleI m (down A n)).prod (singleI m (down B n))).congr ?_
  intro z
  rw [eqCRT cop,getA,getB]

theorem progress_mul {q t : Nat} (cop : Nat.Coprime A B) (a : q ∣ A) (b : t ∣ B)
    (m r : Nat) :
    progressMass (A*B) m (q*t) r = progressMass A m q r * progressMass B m t r := by
  have h := weightedFibres (fun z : FamilyI A m × FamilyI B m => glue cop z.1.1 z.2.1)
    (fun n => mass (A*B) m n.val) (jointResidue cop m) (residues (A*B) (q*t) r)
    ((List.nodup_finRange _).filter _)
  apply h.unique
  refine ((restrictedI A m q r).prod (restrictedI B m t r)).congr ?_
  intro z
  rw [residue_list,modSplit cop a b,getA,getB]

end AggregateCRT

#print axioms progress_mul

/-- Link the aggregate exactly to the single-place formulas proved in Local. -/
theorem atPlace [NeZero N] (w : Place p N) (m q r : Nat) :
    Count (fun z : Sigma (Left p (Fin.ofNat N m)) => z.1.val % q = r % q)
      (progressMass N m q r) := by
  have one : ∀ t : Fin N, Full (Left p (Fin.ofNat N m) t) (mass N m t.val) := by
    intro t
    rw [mass_power w, show Fin.ofNat N t.val = t from Fin.ext (Nat.mod_eq_of_lt t.isLt)]
    exact (bothCounts w _ _).1
  have h := countFamily (Left p (Fin.ofNat N m)) (fun _ _ => True)
    (fun t => mass N m t.val) one (residues N q r) ((List.nodup_finRange _).filter _)
  exact h.congr fun _ => by simp only [residue_list,and_true]

theorem progress_power [NeZero N] (w : Place p N) {q : Nat} (hq : q ∣ N) (m r : Nat) :
    progressMass N m q r =
      if q = 1 then totalNumber p (Fin.ofNat N m)
      else N/q * localNumber p (Fin.ofNat N m) (Fin.ofNat N (r%q)) := by
  apply (atPlace w m q r).unique
  split
  · next e =>
    subst q
    exact (bothTotals w (Fin.ofNat N m)).1.congr (fun _ => by simp [Nat.mod_one])
  · next e =>
    have pq : p ∣ q := by
      apply Classical.byContradiction
      intro d
      have cp : Nat.Coprime p q := by
        rcases w.prime _ (Nat.gcd_dvd_left p q) with g|g
        · exact g
        · exact absurd (g ▸ Nat.gcd_dvd_right p q) d
      have u : Nat.Coprime N q := by
        obtain ⟨i,t⟩ := w.power
        rw [t]
        exact cp.pow_left _
      exact e ((Nat.gcd_eq_right hq).symm.trans u.gcd_eq_one)
    exact (progression w (Fin.ofNat N m) pq hq
      (Nat.mod_lt r (Nat.pos_of_dvd_of_pos hq (Nat.pos_of_neZero N)))).1

theorem splitModulus [NeZero A] (cop : Nat.Coprime A B) {q : Nat} (h : q ∣ A*B) :
    Nat.gcd q A * Nat.gcd q B = q := by
  let g := Nat.gcd q A
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_neZero A)
  have gq : g ∣ q := Nat.gcd_dvd_left _ _
  have ga : g ∣ A := Nat.gcd_dvd_right _ _
  have u : Nat.Coprime (q/g) (A/g) := Nat.coprime_div_gcd_div_gcd gp
  have v : q/g ∣ B := by
    apply u.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' gq, Nat.mul_div_cancel' ga]
    exact h
  have gg : Nat.Coprime g B := Nat.Coprime.coprime_dvd_left ga cop
  have t := gg.gcd_mul_right_cancel (q/g)
  rw [Nat.div_mul_cancel gq,Nat.gcd_eq_left v] at t
  rw [t]
  exact Nat.mul_div_cancel' gq

def progressWeight (m r : Nat) : {N : Nat} → Factors N → Nat → Nat
  | _, .one, _ => 1
  | _, .power p k w, q =>
    letI : NeZero k := ⟨Nat.ne_of_gt (place_pos w)⟩
    if q = 1 then totalNumber p (Fin.ofNat k m)
    else k/q * localNumber p (Fin.ofNat k m) (Fin.ofNat k (r%q))
  | _, @Factors.join a b x y _, q =>
    progressWeight m r x (Nat.gcd q a) * progressWeight m r y (Nat.gcd q b)

theorem progress_product (z : Factors N) (m r : Nat) :
    ∀ [NeZero N] (q : Nat), q ∣ N → progressMass N m q r = progressWeight m r z q := by
  induction z with
  | one =>
    intro _ q hq
    have eq := Nat.eq_one_of_dvd_one hq
    subst q
    have l : residues 1 1 r = [(0 : Fin 1)] := by
      have : List.finRange 1 = [(0 : Fin 1)] := by rfl
      simp [residues,this,Nat.mod_one]
    unfold progressMass
    rw [l,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact (allModuli 1 m _).2.1.unique (oneCount m _).2.1
  | power p N w =>
    intro _ q hq
    exact progress_power w hq m r
  | @join A B a b h ha hb =>
    intro _ q hq
    letI : NeZero A := ⟨Nat.ne_of_gt a.pos⟩
    letI : NeZero B := ⟨Nat.ne_of_gt b.pos⟩
    have e := progress_mul h (Nat.gcd_dvd_right q A) (Nat.gcd_dvd_right q B) m r
    rw [splitModulus h hq,ha _ (Nat.gcd_dvd_right _ _),hb _ (Nat.gcd_dvd_right _ _)] at e
    exact e

/-- The finite Euler product, simultaneously counting filtered rows after
    substitution, and with the actual divisibility condition on D. -/
theorem finiteEuler [NeZero N] (z : Factors N) {m q : Nat} (hm : m ∣ N) (hq : q ∣ N)
    (r : Nat) :
    Count (fun x : FamilyI N m => x.1.val % q = r % q) (progressWeight m r z q) ∧
    Count (fun x : FamilyII N m => x.1.val % q = r % q) (progressWeight m r z q) ∧
    ∃ j, Count (fun x : FamilyI N 1 => x.1.val % q = r % q ∧ m ∣ x.2.val.d.val) j ∧
      j*m = progressWeight m r z q := by
  rw [← progress_product z m r q hq]
  exact progressionCounts hm q r

#print axioms progress_power
#print axioms splitModulus
#print axioms progress_product
#print axioms finiteEuler

/- The normalizing variety V_N uses four free coordinate slots before
   imposing its one equation. Reuse the four-coordinate CRT map. -/

def variety [NeZero N] (x : II N) : Prop := x.c*x.f = 1+x.a*x.a*x.d

def boxSlots (N : Nat) [NeZero N] : Iso (Box N) {x : II N // variety x} :=
  ⟨fun y => ⟨⟨y.a,y.f,y.D,y.e⟩,y.quad⟩,
   fun z => ⟨z.val.a,z.val.d,z.val.c,z.val.f,z.property⟩,fun _ => rfl,fun _ => rfl⟩

theorem boxSplit [NeZero A] [NeZero B] (cop : Nat.Coprime A B) (x : II (A*B)) :
    variety x ↔ variety (x.reduce A) ∧ variety (x.reduce B) := by
  have a := Nat.dvd_mul_right A B
  have b := Nat.dvd_mul_left B A
  unfold variety
  dsimp only [II.reduce]
  rw [eqCRT cop]
  simp only [dadd a,dadd b,dmul a,dmul b,done a,done b]

noncomputable def boxCRT [NeZero A] [NeZero B] (cop : Nat.Coprime A B) :
    Iso (Box (A*B)) (Box A × Box B) :=
  ((boxSlots (A*B)).thenIso (restrict (allII cop) variety variety variety
    (boxSplit cop))).thenIso ((boxSlots A).prod (boxSlots B)).symm

def boxWeight : {N : Nat} → Factors N → Nat
  | _, .one => 1
  | _, .power p k _ => k*(k^2-(k/p)^2)
  | _, .join a b _ => boxWeight a * boxWeight b

theorem boxProduct (z : Factors N) : ∀ [NeZero N], Full (Box N) (boxWeight z) := by
  induction z with
  | one =>
    intro
    let y : Box 1 := ⟨0,0,0,0,atOne _ _⟩
    have eq : ∀ x : Box 1, x = y := fun _ =>
      Box.ext (atOne _ _) (atOne _ _) (atOne _ _) (atOne _ _)
    exact ⟨[y],by simp,fun x => iff_of_true (List.mem_singleton.mpr (eq x)) trivial,rfl⟩
  | power p N w => intro; exact boxCount w
  | @join A B a b h ha hb =>
    intro
    letI : NeZero A := ⟨Nat.ne_of_gt a.pos⟩
    letI : NeZero B := ⟨Nat.ne_of_gt b.pos⟩
    exact (boxCRT h).symm.transport (productCount ha hb)

theorem boxPositive (z : Factors N) : 0 < boxWeight z := by
  induction z with
  | one => exact Nat.zero_lt_one
  | power p N w =>
    have h := place_pos w
    have k := Nat.div_lt_self h w.gt
    have e : (N/p)^2 < N^2 := by
      rw [Nat.pow_two,Nat.pow_two]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (N/p) (Nat.le_of_lt k))
        (Nat.mul_lt_mul_of_pos_right k h)
    exact Nat.mul_pos h (Nat.sub_pos_of_lt e)
  | join _ _ _ a b => exact Nat.mul_pos a b

/-- An integer identity of cross-products. With C = #V_N, the Type I
    probability is j/(C*N) and its box factor is C/N^3. Multiplication
    by m gives the same normalized mass E/N^4 as on the Type II side. -/
theorem normalized [NeZero N] (z : Factors N) {m q : Nat} (hm : m ∣ N) (hq : q ∣ N)
    (r : Nat) :
    ∃ C E j, Full (Box N) C ∧ 0 < C ∧
      Count (fun x : FamilyI N 1 => x.1.val % q = r % q ∧ m ∣ x.2.val.d.val) j ∧
      Count (fun x : FamilyII N m => x.1.val % q = r % q) E ∧
      E = progressWeight m r z q ∧
      (j*C*m)*N^4 = E*((C*N)*N^3) := by
  obtain ⟨_,t,j,s,e⟩ := finiteEuler z hm hq r
  refine ⟨_,_,j,boxProduct z,boxPositive z,s,t,rfl,?_⟩
  rw [← e]
  grind

#print axioms boxProduct
#print axioms boxPositive
#print axioms normalized

end MeanDensity.Composite
