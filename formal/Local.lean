import Std

/-!
Pointwise matching of the reduced local equations at every prime power.
The Type I variable D has already been replaced by m*d.
All equations are in Fin N.  The predicate U means nonzero modulo p.
-/

namespace MeanDensity

structure Place (p N : Nat) : Prop where
  gt : 1 < p
  prime : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
  power : ∃ h : Nat, N = p ^ (h + 1)

def U (p : Nat) {N : Nat} (x : Fin N) : Prop := ¬ p ∣ x.val

instance unitDec (p : Nat) {N : Nat} (x : Fin N) : Decidable (U p x) :=
  inferInstanceAs (Decidable (¬ p ∣ x.val))

variable {p N : Nat} {x y z : Fin N}

theorem Place.divides (w : Place p N) : p ∣ N := by
  obtain ⟨h, eq⟩ := w.power
  rw [eq, Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

theorem Place.coprime (w : Place p N) (hx : U p x) : Nat.Coprime p x.val := by
  have g := Nat.gcd_dvd_right p x.val
  rcases w.prime _ (Nat.gcd_dvd_left p x.val) with e | e
  · exact e
  · rw [e] at g
    exact absurd g hx

variable [NeZero N]

theorem Place.one (w : Place p N) : U p (1 : Fin N) := by
  change ¬ p ∣ 1 % N
  rw [Nat.dvd_mod_iff w.divides]
  exact fun h => Nat.not_le_of_lt w.gt (Nat.le_of_dvd (by decide) h)

omit [NeZero N] in
theorem Place.mul (w : Place p N) : U p (x * y) ↔ U p x ∧ U p y := by
  unfold U
  rw [Fin.val_mul, Nat.dvd_mod_iff w.divides]
  constructor
  · exact fun h => ⟨fun a => h (Nat.dvd_trans a (Nat.dvd_mul_right _ _)),
                     fun b => h (Nat.dvd_trans b (Nat.dvd_mul_left _ _))⟩
  · exact fun ⟨a,b⟩ h => b ((w.coprime (x := x) a).dvd_of_dvd_mul_left h)

omit [NeZero N] in
theorem Place.add (w : Place p N) (hy : ¬ U p y) : U p (x + y) ↔ U p x := by
  have d : p ∣ y.val := Classical.byContradiction hy
  unfold U
  rw [Fin.val_add, Nat.dvd_mod_iff w.divides, ← Nat.dvd_add_iff_left d]

theorem Place.sub (w : Place p N) (hx : ¬ U p x) (hy : U p y) : U p (x - y) := by
  intro h
  have hh : ¬ U p (x - y) := fun hu => hu h
  have e : y + (x - y) = x := by grind
  exact hx (e ▸ ((w.add hh).mpr hy) : U p x)

omit [NeZero N] in
private theorem finiteSurj {g : Fin N → Fin N} (hg : Function.Injective g) :
    Function.Surjective g := by
  intro z
  have hn : ((List.finRange N).map g).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange N).imp fun h e => h (hg e))
  have hz : z ∈ (List.finRange N).map g := by
    apply Classical.byContradiction
    intro h
    have le := (List.nodup_cons.mpr ⟨h, hn⟩).length_le_of_subset
      (show z :: (List.finRange N).map g ⊆ List.finRange N from
        fun a _ => List.mem_finRange a)
    simp at le
    omega
  obtain ⟨a, _, e⟩ := List.mem_map.mp hz
  exact ⟨a, e⟩

theorem Place.cancel (w : Place p N) (hx : U p x) (eq : x * y = x * z) : y = z := by
  have cop : Nat.Coprime N x.val := by
    obtain ⟨h, e⟩ := w.power
    exact e.symm ▸ (w.coprime hx).pow_left (h + 1)
  have le : ∀ a b : Fin N, x * a = x * b → a.val ≤ b.val := by
    intro a b hab
    have e := congrArg Fin.val hab
    rw [Fin.val_mul, Fin.val_mul] at e
    have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
    rw [← Nat.mul_sub] at d
    have dd := cop.dvd_of_dvd_mul_left d
    by_cases t : 0 < a.val - b.val
    · have := Nat.le_of_dvd t dd
      omega
    · omega
  exact Fin.ext (Nat.le_antisymm (le y z eq) (le z y eq.symm))

theorem Place.solve (w : Place p N) (hx : U p x) (b : Fin N) :
    ∃ a : Fin N, x * a = b :=
  finiteSurj (g := (x * ·)) (fun _ _ => w.cancel hx) b

/-- The scalar f on the right is the variable called e in Type II. -/
structure IRow (p : Nat) (m n a f : Fin N) where
  d : Fin N
  c : Fin N
  e : Fin N
  quad : e * f = 1 + m * a * a * d
  line : n + f = m * a * d * c
  good : U p c ∨ (U p a ∧ U p f)

structure IIRow (p : Nat) (m n a f : Fin N) where
  d : Fin N
  c : Fin N
  line : n + f = m * a * d * (c * f - a)
  good : U p a ∨ U p c
  red : U p f ∨ (U p m ∧ U p a ∧ U p d)

variable {m n a f : Fin N}

def Match (l : IRow p m n a f) (r : IIRow p m n a f) : Prop :=
  (U p f ∧ l.d = r.d ∧ r.c * f = l.c + a) ∨ (¬ U p f ∧ l.e = r.c)

theorem IRow.rigid (w : Place p N) (l : IRow p m n a f) (hf : ¬ U p f) :
    U p m ∧ U p a ∧ U p l.d ∧ U p l.c := by
  have hh : ¬ U p (l.e * f) := fun h => hf (w.mul.mp h).2
  have v : U p (m * a * a * l.d) := by
    apply Classical.byContradiction
    intro h
    rw [l.quad] at hh
    exact hh ((w.add h).mpr w.one)
  have ⟨⟨⟨hm,ha⟩,_⟩,hd⟩ := (show ((U p m ∧ U p a) ∧ U p a) ∧ U p l.d from by
    simpa only [w.mul] using v)
  exact ⟨hm, ha, hd, l.good.resolve_right (fun h => hf h.2)⟩

omit [NeZero N] in
theorem IIRow.rigid (r : IIRow p m n a f) (hf : ¬ U p f) :
    U p m ∧ U p a ∧ U p r.d := r.red.resolve_left hf

omit [NeZero N] in
theorem Place.linear (w : Place p N) (hf : U p f) (h : x * f = y + a) :
    (U p a ∨ U p x) ↔ (U p y ∨ (U p a ∧ U p f)) := by
  by_cases ha : U p a
  · exact iff_of_true (.inl ha) (.inr ⟨ha,hf⟩)
  · have e := w.add (x := y) ha
    rw [← h, w.mul] at e
    simpa only [ha, hf, false_or, and_true, false_and, or_false] using e

theorem toII (w : Place p N) (l : IRow p m n a f) :
    ∃ r : IIRow p m n a f, Match l r := by
  by_cases hf : U p f
  · obtain ⟨c, eq⟩ := w.solve hf (l.c + a)
    rw [Fin.mul_comm] at eq
    have e : c * f - a = l.c := by grind
    refine ⟨⟨l.d, c, ?_, (w.linear hf eq).mpr l.good, .inl hf⟩, .inl ⟨hf,rfl,eq⟩⟩
    rw [e, l.line]
  · obtain ⟨hm, ha, hd, hc⟩ := l.rigid w hf
    have hu : U p (l.e * f - a) := w.sub (fun h => hf (w.mul.mp h).2) ha
    obtain ⟨d, eq⟩ := w.solve hu (l.d * l.c)
    have hd' : U p d := (w.mul.mp (eq.symm ▸ (w.mul.mpr ⟨hd,hc⟩) :
        U p ((l.e * f - a) * d))).2
    refine ⟨⟨d, l.e, ?_, .inl ha, .inr ⟨hm,ha,hd'⟩⟩, .inr ⟨hf,rfl⟩⟩
    rw [l.line, Fin.mul_assoc (m * a), ← eq, Fin.mul_assoc (m * a) d, Fin.mul_comm d]

theorem toI (w : Place p N) (r : IIRow p m n a f) :
    ∃ l : IRow p m n a f, Match l r := by
  by_cases hf : U p f
  · obtain ⟨e, eq⟩ := w.solve hf (1 + m * a * a * r.d)
    rw [Fin.mul_comm] at eq
    have h : r.c * f = (r.c * f - a) + a := by grind
    exact ⟨⟨r.d, r.c * f - a, e, eq, r.line, (w.linear hf h).mp r.good⟩, .inl ⟨hf,rfl,h⟩⟩
  · obtain ⟨hm, ha, hd⟩ := r.rigid hf
    have hcf : ¬ U p (r.c * f) := fun h => hf (w.mul.mp h).2
    have huu := w.sub hcf ha
    have hma := w.mul.mpr ⟨w.mul.mpr ⟨hm,ha⟩,ha⟩
    obtain ⟨d, eq⟩ := w.solve hma (r.c * f - 1)
    have hd' : U p d := (w.mul.mp (eq.symm ▸ w.sub hcf w.one :
        U p (m * a * a * d))).2
    obtain ⟨c, ec⟩ := w.solve hd' (r.d * (r.c * f - a))
    have hc : U p c := (w.mul.mp (ec.symm ▸ (w.mul.mpr ⟨hd,huu⟩) : U p (d * c))).2
    refine ⟨⟨d, c, r.c, ?_, ?_, .inl hc⟩, .inr ⟨hf,rfl⟩⟩
    · grind
    · rw [r.line, Fin.mul_assoc (m * a) d, ec, Fin.mul_assoc (m * a) r.d]

theorem IRow.ext {l l' : IRow p m n a f}
    (hd : l.d = l'.d) (hc : l.c = l'.c) (he : l.e = l'.e) : l = l' := by
  cases l
  cases l'
  simp_all

omit [NeZero N] in
theorem IIRow.ext {r r' : IIRow p m n a f}
    (hd : r.d = r'.d) (hc : r.c = r'.c) : r = r' := by
  cases r
  cases r'
  simp_all

theorem uniqueI (w : Place p N) {l l' : IRow p m n a f} {r : IIRow p m n a f}
    (h : Match l r) (h' : Match l' r) : l = l' := by
  rcases h with ⟨hf,hd,hc⟩ | ⟨hf,he⟩
  · obtain ⟨_,hd',hc'⟩ := h'.resolve_right (fun t => t.1 hf)
    refine IRow.ext (hd.trans hd'.symm) (by grind) (w.cancel hf ?_)
    rw [Fin.mul_comm f, Fin.mul_comm f, l.quad, l'.quad, hd, hd']
  · obtain ⟨_,he'⟩ := h'.resolve_left (fun t => hf t.1)
    obtain ⟨hm,ha,hd,_⟩ := l.rigid w hf
    have hh := w.mul.mpr ⟨hm,ha⟩
    have ee : l.e = l'.e := he.trans he'.symm
    have dd : l.d = l'.d := by
      apply w.cancel (w.mul.mpr ⟨hh,ha⟩)
      have q := l.quad
      rw [ee,l'.quad] at q
      grind
    refine IRow.ext dd (w.cancel (w.mul.mpr ⟨hh,hd⟩) ?_) ee
    rw [← l.line, dd, ← l'.line]

theorem uniqueII (w : Place p N) {l : IRow p m n a f} {r r' : IIRow p m n a f}
    (h : Match l r) (h' : Match l r') : r = r' := by
  rcases h with ⟨hf,hd,hc⟩ | ⟨hf,he⟩
  · obtain ⟨_,hd',hc'⟩ := h'.resolve_right (fun t => t.1 hf)
    refine IIRow.ext (hd.symm.trans hd') (w.cancel hf ?_)
    rw [Fin.mul_comm f, Fin.mul_comm f, hc, hc']
  · obtain ⟨_,he'⟩ := h'.resolve_left (fun t => hf t.1)
    obtain ⟨hm,ha,_⟩ := r.rigid hf
    have cc := he.symm.trans he'
    have hu : U p (r.c * f - a) := w.sub (fun t => hf (w.mul.mp t).2) ha
    refine IIRow.ext (w.cancel (w.mul.mpr ⟨hm,ha⟩) (w.cancel hu ?_)) cc
    rw [Fin.mul_comm _ (m * a * r.d), Fin.mul_comm _ (m * a * r'.d),
      ← r.line, cc, ← r'.line]

/-- Both inverse identities hold on the actual solution spaces at fixed m,n,a,f. -/
theorem localBijection (w : Place p N) (m n a f : Fin N) :
    ∃ (forward : IRow p m n a f → IIRow p m n a f)
      (backward : IIRow p m n a f → IRow p m n a f),
      (∀ l, Match l (forward l)) ∧ (∀ r, Match (backward r) r) ∧
      (∀ l, backward (forward l) = l) ∧ (∀ r, forward (backward r) = r) := by
  let forward := fun l : IRow p m n a f => Classical.choose (toII w l)
  let backward := fun r : IIRow p m n a f => Classical.choose (toI w r)
  have h : ∀ l, Match l (forward l) := fun l => Classical.choose_spec (toII w l)
  have h' : ∀ r, Match (backward r) r := fun r => Classical.choose_spec (toI w r)
  exact ⟨forward,backward,h,h',fun l => uniqueI w (h' _) (h l),
    fun r => uniqueII w (h _) (h' r)⟩

#print axioms localBijection

/- Counting uses explicit lists without repetitions. -/

def Count {α : Type} (P : α → Prop) (t : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = t

namespace Count
variable {α β : Type} {P Q S : α → Prop} {R : β → Prop} {j k : Nat}

theorem unique (h : Count P j) (g : Count P k) : j = k := by
  obtain ⟨l,hl,e,rfl⟩ := h
  obtain ⟨s,hs,d,rfl⟩ := g
  exact Nat.le_antisymm (hl.length_le_of_subset fun x h => (d x).mpr ((e x).mp h))
    (hs.length_le_of_subset fun x h => (e x).mpr ((d x).mp h))

theorem congr (h : Count P j) (eq : ∀ x, P x ↔ Q x) : Count Q j := by
  obtain ⟨l,hl,e,rfl⟩ := h
  exact ⟨l,hl,fun x => (e x).trans (eq x),rfl⟩

theorem empty (h : ∀ x, ¬ P x) : Count P 0 :=
  ⟨[],List.nodup_nil,fun x => by simp [h x],rfl⟩

theorem join (h : Count P j) (g : Count Q k)
    (sep : ∀ x, P x → Q x → False) (e : ∀ x, S x ↔ P x ∨ Q x) : Count S (j+k) := by
  obtain ⟨l,hl,d,rfl⟩ := h
  obtain ⟨s,hs,b,rfl⟩ := g
  refine ⟨l ++ s,List.nodup_append.mpr ⟨hl,hs,?_⟩,?_,List.length_append⟩
  · intro a ha a' ha' ea
    subst a'
    exact sep a ((d a).mp ha) ((b a).mp ha')
  · intro x
    rw [List.mem_append,d,b,e]

theorem prod (h : Count P j) (g : Count R k) :
    Count (fun t : α × β => P t.1 ∧ R t.2) (j * k) := by
  obtain ⟨l,hl,d,rfl⟩ := h
  obtain ⟨s,hs,b,rfl⟩ := g
  let f := fun a : α => s.map (Prod.mk a)
  have mem : ∀ (t : α × β) (l : List α), t ∈ l.flatMap f ↔ t.1 ∈ l ∧ t.2 ∈ s := by
    rintro ⟨a,v⟩ l
    simp [f]
  have nd : ∀ l : List α, l.Nodup → (l.flatMap f).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ => List.nodup_nil
    | cons a l ih =>
      intro hh
      have ⟨ha,hh'⟩ := List.nodup_cons.mp hh
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨List.pairwise_map.mpr
        (hs.imp fun h eq => h (congrArg Prod.snd eq)),ih hh',?_⟩
      intro v hv v' hv' ev
      subst v'
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      exact ha ((mem _ _).mp hv').1
  refine ⟨l.flatMap f,nd l hl,fun t => by rw [mem,d,b],?_⟩
  suffices ∀ v : List α, (v.flatMap f).length = v.length * s.length from this l
  intro v
  induction v with
  | nil => simp
  | cons a v ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]; simp [f]

theorem projection (h : Count R k) (f : α → β)
    (maps : ∀ x, P x → R (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (surj : ∀ y, R y → ∃ x, P x ∧ f x = y) : Count P k := by
  obtain ⟨l,hl,e,rfl⟩ := h
  have ex : ∀ y : {z // z ∈ l}, ∃ x, P x ∧ f x = y.val :=
    fun y => surj y ((e y).mp y.property)
  let g := fun y => Classical.choose (ex y)
  have hg : ∀ y, P (g y) ∧ f (g y) = y.val := fun y => Classical.choose_spec (ex y)
  have nd : l.attach.Nodup := by
    have h' : (l.attach.map Subtype.val).Nodup := by rw [List.attach_map_subtype_val]; exact hl
    exact (List.pairwise_map.mp h').imp fun h eq => h (congrArg Subtype.val eq)
  refine ⟨l.attach.map g,List.pairwise_map.mpr (nd.imp ?_),?_,by simp⟩
  · intro a b ne eq
    exact ne (Subtype.ext (((hg a).2.symm.trans (congrArg f eq)).trans (hg b).2))
  · intro x
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact (hg y).1
    · intro hx
      let y := (⟨f x,(e (f x)).mpr (maps x hx)⟩ : {z // z ∈ l})
      exact List.mem_map.mpr ⟨y,List.mem_attach l y,
        inj _ _ (hg y).1 hx (hg y).2⟩

theorem allFin (M : Nat) : Count (fun _ : Fin M => True) M :=
  ⟨List.finRange M, List.nodup_finRange _,fun x => iff_of_true (List.mem_finRange x) trivial,
    List.length_finRange⟩

theorem complement {M : Nat} {A : Fin M → Prop} (ha : Count (fun x => ¬ A x) k) :
    Count A (M-k) := by
  classical
  let l := (List.finRange M).filter (fun x => decide (A x))
  have hh : Count A l.length :=
    ⟨l,(List.nodup_finRange M).filter _,fun x => by simp [l,List.mem_finRange],rfl⟩
  have e := (hh.join (S := fun _ => True) ha (fun _ h n => n h)
    (fun x => iff_of_true trivial (Classical.em (A x)))).unique (allFin M)
  rwa [show M - k = l.length by omega]

end Count

omit [NeZero N] in
theorem Place.nonunitCount (w : Place p N) :
    Count (fun x : Fin N => ¬ U p x) (N / p) := by
  have hp := Nat.lt_trans (by decide : 0 < 1) w.gt
  have div : p * (N / p) = N := by rw [Nat.mul_comm,Nat.div_mul_cancel w.divides]
  have h : ∀ x : Fin N, ¬ U p x → x.val = p * (x.val / p) := by
    intro x hx
    rw [Nat.mul_comm,Nat.div_mul_cancel (show p ∣ x.val from Classical.byContradiction hx)]
  let proj := fun x : Fin N => (⟨x.val / p, by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [div, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt⟩ : Fin (N/p))
  refine (Count.allFin (N/p)).projection proj (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy e
    exact Fin.ext ((h x hx).trans ((congrArg (fun z : Fin (N/p) => p * z.val) e).trans
      (h y hy).symm))
  · intro a _
    have lt := Nat.mul_lt_mul_of_pos_left a.isLt hp
    rw [div] at lt
    exact ⟨⟨p*a.val,lt⟩,fun hu => hu (Nat.dvd_mul_right _ _),
      Fin.ext (Nat.mul_div_cancel_left _ hp)⟩

omit [NeZero N] in
theorem Place.unitCount (w : Place p N) : Count (U p (N := N)) (N - N/p) :=
  w.nonunitCount.complement

/-- All left rows for a given residue n. -/
structure Left (p : Nat) (m n : Fin N) where
  a : Fin N
  f : Fin N
  row : IRow p m n a f

/-- All right rows for a given residue n. -/
structure Right (p : Nat) (m n : Fin N) where
  a : Fin N
  f : Fin N
  row : IIRow p m n a f

theorem Left.ext {x y : Left p m n} (ha : x.a = y.a) (hf : x.f = y.f)
    (hd : x.row.d = y.row.d) (hc : x.row.c = y.row.c) (he : x.row.e = y.row.e) :
    x = y := by
  cases x
  cases y
  simp only at *
  subst_vars
  exact congrArg _ (IRow.ext hd hc he)

theorem transfer (w : Place p N) {k : Nat} (h : Count (fun _ : Left p m n => True) k) :
    Count (fun _ : Right p m n => True) k := by
  have pair := localBijection w m n
  let g := fun a f => Classical.choose (pair a f)
  let b := fun a f => Classical.choose (Classical.choose_spec (pair a f))
  have hb : ∀ a f l, b a f (g a f l) = l :=
    fun a f => (Classical.choose_spec (Classical.choose_spec (pair a f))).2.2.1
  have hg : ∀ a f r, g a f (b a f r) = r :=
    fun a f => (Classical.choose_spec (Classical.choose_spec (pair a f))).2.2.2
  let back := fun r : Right p m n => Left.mk r.a r.f (b _ _ r.row)
  let forth := fun l : Left p m n => Right.mk l.a l.f (g _ _ l.row)
  have i : ∀ r, forth (back r) = r := by rintro ⟨a,f,r⟩; simp [forth,back,hg]
  have j : ∀ l, back (forth l) = l := by rintro ⟨a,f,l⟩; simp [forth,back,hb]
  exact h.projection back (fun _ _ => trivial) (fun x y _ _ e =>
    (i x).symm.trans ((congrArg forth e).trans (i y))) (fun y _ => ⟨forth y,trivial,j y⟩)

namespace Left

def A (x : Left p m n) : Prop := ¬ U p x.a
def B (x : Left p m n) : Prop := U p x.a ∧ ¬ U p (m * x.row.d)
def C (x : Left p m n) : Prop := U p x.a ∧ U p (m * x.row.d) ∧ U p x.f
def D (x : Left p m n) : Prop := ¬ U p x.f

theorem low (w : Place p N) (x : Left p m n) (h : ¬ U p (m * x.a * x.row.d)) :
    U p n ∧ U p x.f ∧ (U p x.a ∨ U p x.row.c) := by
  have hf : U p x.f := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨hm,ha,hd,_⟩ := x.row.rigid w bad
    exact h (w.mul.mpr ⟨w.mul.mpr ⟨hm,ha⟩,hd⟩)
  have hn : U p n := by
    apply Classical.byContradiction
    intro bad
    have eq : x.f + n = m * x.a * x.row.d * x.row.c := by
      have := x.row.line
      grind
    have hu := (w.add bad).mpr hf
    rw [eq] at hu
    exact h (w.mul.mp hu).1
  exact ⟨hn,hf,x.row.good.elim .inr (fun z => .inl z.1)⟩

theorem lowEx (w : Place p N) (hn : U p n) (a d c : Fin N)
    (h : ¬ U p (m*a*d)) (ok : U p a ∨ U p c) :
    ∃ x : Left p m n, x.a = a ∧ x.row.d = d ∧ x.row.c = c := by
  let f := m*a*d*c - n
  have hf : U p f := w.sub (fun hu => h (w.mul.mp hu).1) hn
  obtain ⟨e,he⟩ := w.solve hf (1 + m*a*a*d)
  rw [Fin.mul_comm] at he
  have g : U p c ∨ (U p a ∧ U p f) := ok.elim (fun ha => .inr ⟨ha,hf⟩) .inl
  exact ⟨⟨a,f,⟨d,c,e,he,by unfold f; grind,g⟩⟩,rfl,rfl,rfl⟩

theorem lowInj (w : Place p N) {x y : Left p m n} (h : ¬ U p (m * x.a * x.row.d))
    (eq : (x.a,x.row.d,x.row.c) = (y.a,y.row.d,y.row.c)) : x = y := by
  obtain ⟨ha,hd,hc⟩ := (show x.a = y.a ∧ x.row.d = y.row.d ∧ x.row.c = y.row.c by
    simpa only [Prod.mk.injEq] using eq)
  have hf : x.f = y.f := by
    have q := x.row.line
    rw [hd,hc,ha,← y.row.line] at q
    grind
  refine ext ha hf hd hc (w.cancel (x.low w h).2.1 ?_)
  rw [Fin.mul_comm x.f, Fin.mul_comm x.f, x.row.quad, hd, ha, hf, y.row.quad]

theorem aLow (w : Place p N) {x : Left p m n} (ha : A x) : ¬ U p (m*x.a*x.row.d) :=
  fun h => ha (w.mul.mp (w.mul.mp h).1).2

theorem bLow (w : Place p N) {x : Left p m n} (hb : B x) : ¬ U p (m*x.a*x.row.d) :=
  fun h => hb.2 (w.mul.mpr ⟨(w.mul.mp (w.mul.mp h).1).1,(w.mul.mp h).2⟩)

theorem countA (w : Place p N) (m : Fin N) (hn : U p n) :
    Count (A (p := p) (m := m) (n := n)) ((N/p) * (N * (N-N/p))) := by
  refine (w.nonunitCount.prod ((Count.allFin N).prod w.unitCount)).projection
    (fun x => (x.a,x.row.d,x.row.c)) ?_
    (fun _ _ h _ => lowInj w (aLow w h)) ?_
  · intro x hx
    exact ⟨hx,trivial,(x.low w (aLow w hx)).2.2.resolve_left hx⟩
  · rintro ⟨a,d,c⟩ ⟨ha,_,hc⟩
    obtain ⟨x,h1,h2,h3⟩ := lowEx (m := m) w hn a d c
      (fun h => ha (w.mul.mp (w.mul.mp h).1).2) (.inr hc)
    exact ⟨x,show ¬ U p x.a by rwa [h1],by rw [h2,h3,h1]⟩

theorem countB (w : Place p N) (hn : U p n) {j : Nat}
    (h : Count (fun d => ¬ U p (m*d)) j) :
    Count (B (p := p) (m := m) (n := n)) ((N-N/p) * (j * N)) := by
  refine (w.unitCount.prod (h.prod (Count.allFin N))).projection
    (fun x => (x.a,x.row.d,x.row.c)) (fun _ hx => ⟨hx.1,hx.2,trivial⟩)
    (fun _ _ hx _ => lowInj w (bLow w hx)) ?_
  rintro ⟨a,d,c⟩ ⟨ha,hd,_⟩
  obtain ⟨x,h1,h2,h3⟩ := lowEx (m := m) w hn a d c
    (fun hu => hd (w.mul.mpr ⟨(w.mul.mp (w.mul.mp hu).1).1,(w.mul.mp hu).2⟩)) (.inl ha)
  exact ⟨x,by unfold B; rw [h2,h1]; exact ⟨ha,hd⟩,by rw [h2,h3,h1]⟩

theorem countC (w : Place p N) (hm : U p m) (n : Fin N) :
    Count (C (p := p) (m := m) (n := n)) ((N-N/p) * ((N-N/p) * (N-N/p))) := by
  refine (w.unitCount.prod (w.unitCount.prod w.unitCount)).projection
    (fun x => (x.a,x.row.d,x.f)) (fun _ hx => ⟨hx.1,(w.mul.mp hx.2.1).2,hx.2.2⟩) ?_ ?_
  · intro x y hx _ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨ha,hd,hf⟩ := eq
    have hu := w.mul.mpr ⟨w.mul.mpr ⟨hm,hx.1⟩,(w.mul.mp hx.2.1).2⟩
    refine ext ha hf hd (w.cancel hu ?_) (w.cancel hx.2.2 ?_)
    · rw [← x.row.line,hd,hf,ha,← y.row.line]
    · rw [Fin.mul_comm x.f, Fin.mul_comm x.f, x.row.quad,hd,ha,hf,y.row.quad]
  · rintro ⟨a,d,f⟩ ⟨ha,hd,hf⟩
    obtain ⟨e,he⟩ := w.solve hf (1 + m*a*a*d)
    rw [Fin.mul_comm] at he
    obtain ⟨c,hc⟩ := w.solve (w.mul.mpr ⟨w.mul.mpr ⟨hm,ha⟩,hd⟩) (n+f)
    exact ⟨⟨a,f,⟨d,c,e,he,hc.symm,.inr ⟨ha,hf⟩⟩⟩,⟨ha,w.mul.mpr ⟨hm,hd⟩,hf⟩,rfl⟩

theorem high (w : Place p N) {x : Left p m n} (hf : D x) :
    U p m ∧ U p n ∧ U p x.a := by
  obtain ⟨hm,ha,hd,hc⟩ := x.row.rigid w hf
  refine ⟨hm,(w.add hf).mp ?_,ha⟩
  rw [x.row.line]
  exact w.mul.mpr ⟨w.mul.mpr ⟨w.mul.mpr ⟨hm,ha⟩,hd⟩,hc⟩

theorem countD (w : Place p N) (hm : U p m) (hn : U p n) :
    Count (D (p := p) (m := m) (n := n)) ((N-N/p) * (N * (N/p))) := by
  refine (w.unitCount.prod ((Count.allFin N).prod w.nonunitCount)).projection
    (fun x => (x.a,x.row.e,x.f)) (fun _ hx => ⟨(high w hx).2.2,trivial,hx⟩) ?_ ?_
  · intro x y hx _ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨ha,he,hf⟩ := eq
    obtain ⟨_,hu,hd,_⟩ := x.row.rigid w hx
    have hma := w.mul.mpr ⟨hm,hu⟩
    have dd : x.row.d = y.row.d := by
      apply w.cancel (w.mul.mpr ⟨hma,hu⟩)
      have q := x.row.quad
      have q' := y.row.quad
      grind
    refine ext ha hf dd (w.cancel (w.mul.mpr ⟨hma,hd⟩) ?_) he
    rw [← x.row.line,dd,hf,ha,← y.row.line]
  · rintro ⟨a,e,f⟩ ⟨ha,_,hf⟩
    have hma := w.mul.mpr ⟨hm,ha⟩
    obtain ⟨d,eq⟩ := w.solve (w.mul.mpr ⟨hma,ha⟩) (e*f-1)
    have hu : U p (e*f-1) := w.sub (fun t => hf (w.mul.mp t).2) w.one
    rw [← eq] at hu
    obtain ⟨c,hc⟩ := w.solve (w.mul.mpr ⟨hma,(w.mul.mp hu).2⟩) (n+f)
    have uc := (w.add hf).mpr hn
    rw [← hc] at uc
    exact ⟨⟨a,f,⟨d,c,e,by grind,hc.symm,.inl (w.mul.mp uc).2⟩⟩,hf,rfl⟩

theorem combine (w : Place p N) {i j k l : Nat}
    (ha : Count (A (p := p) (m := m) (n := n)) i)
    (hb : Count (B (p := p) (m := m) (n := n)) j)
    (hc : Count (C (p := p) (m := m) (n := n)) k)
    (hd : Count (D (p := p) (m := m) (n := n)) l) :
    Count (fun _ : Left p m n => True) (i + j + (k + l)) := by
  have hab := ha.join hb (S := fun x => ¬ U p (m*x.a*x.row.d)) (fun _ a b => a b.1)
    (fun x => by
      unfold A B
      simp only [w.mul]
      grind)
  have hcd := hc.join hd (S := fun x => U p (m*x.a*x.row.d)) (fun _ c d => d c.2.2)
    (fun x => by
      constructor
      · intro h
        by_cases hf : U p x.f
        · have ⟨⟨hm,hx⟩,hd'⟩ := (show (U p m ∧ U p x.a) ∧ U p x.row.d from by
            simpa only [w.mul] using h)
          exact .inl ⟨hx,w.mul.mpr ⟨hm,hd'⟩,hf⟩
        · exact .inr hf
      · rintro (⟨ha',hmd,_⟩ | hf)
        · exact w.mul.mpr ⟨w.mul.mpr ⟨(w.mul.mp hmd).1,ha'⟩,(w.mul.mp hmd).2⟩
        · obtain ⟨hm,hx,hd',_⟩ := x.row.rigid w hf
          exact w.mul.mpr ⟨w.mul.mpr ⟨hm,hx⟩,hd'⟩)
  exact hab.join hcd (fun _ e f => e f) (fun _ => by grind)

end Left

def localNumber (p : Nat) (m n : Fin N) : Nat :=
  let v := N / p
  let u := N - v
  if U p m then
    if U p n then N^3 - v^3 else u^3
  else
    if U p n then N * (N^2 - v^2) else 0

private theorem size1 (N v : Nat) (hv : v ≤ N) :
    v * (N * (N-v)) + (N-v) * (v * N) +
    ((N-v) * ((N-v) * (N-v)) + (N-v) * (N * v)) = N^3 - v^3 := by
  generalize e : N - v = u
  have h : N = u + v := by omega
  rw [h]
  suffices v * ((u+v) * u) + u * (v * (u+v)) +
      (u * (u * u) + u * ((u+v) * v)) + v^3 = (u+v)^3 by omega
  grind

private theorem size2 (N v : Nat) (hv : v ≤ N) :
    v * (N * (N-v)) + (N-v) * (N * N) = N * (N^2 - v^2) := by
  generalize e : N - v = u
  have h : N = u + v := by omega
  rw [h, Nat.mul_sub]
  suffices v * ((u+v) * u) + u * ((u+v) * (u+v)) +
      (u+v) * v^2 = (u+v) * (u+v)^2 by omega
  grind

theorem leftCount (w : Place p N) (m n : Fin N) :
    Count (fun _ : Left p m n => True) (localNumber p m n) := by
  classical
  have lo := w.nonunitCount
  have hv := Nat.div_le_self N p
  by_cases hn : U p n
  · have ha := Left.countA w m hn
    by_cases hm : U p m
    · have hb := Left.countB (m := m) w hn (lo.congr (fun _ => by simp [w.mul,hm]))
      have h := Left.combine w ha hb (Left.countC w hm n) (Left.countD w hm hn)
      rw [size1 N _ hv] at h
      simpa [localNumber,hm,hn] using h
    · have hb := Left.countB (m := m) w hn
        ((Count.allFin N).congr (fun _ => by simp [w.mul,hm]))
      have hc : Count (Left.C (p := p) (m := m) (n := n)) 0 :=
        Count.empty (fun _ h => hm (w.mul.mp h.2.1).1)
      have hd : Count (Left.D (p := p) (m := m) (n := n)) 0 :=
        Count.empty (fun _ h => hm (Left.high w h).1)
      have h := Left.combine w ha hb hc hd
      rw [size2 N _ hv] at h
      simpa [localNumber,hm,hn] using h
  · have ha : Count (Left.A (p := p) (m := m) (n := n)) 0 :=
      Count.empty (fun x h => hn (x.low w (Left.aLow w h)).1)
    have hb : Count (Left.B (p := p) (m := m) (n := n)) 0 :=
      Count.empty (fun x h => hn (x.low w (Left.bLow w h)).1)
    have hd : Count (Left.D (p := p) (m := m) (n := n)) 0 :=
      Count.empty (fun _ h => hn (Left.high w h).2.1)
    by_cases hm : U p m
    · simpa [localNumber,hm,hn,Nat.pow_succ,Nat.mul_assoc] using
        Left.combine w ha hb (Left.countC w hm n) hd
    · have hc : Count (Left.C (p := p) (m := m) (n := n)) 0 :=
        Count.empty (fun _ h => hm (w.mul.mp h.2.1).1)
      simpa [localNumber,hm,hn] using Left.combine w ha hb hc hd

/-- Exact local counts, before division by N^3 at prescribed n. -/
theorem bothCounts (w : Place p N) (m n : Fin N) :
    Count (fun _ : Left p m n => True) (localNumber p m n) ∧
    Count (fun _ : Right p m n => True) (localNumber p m n) :=
  ⟨leftCount w m n, transfer w (leftCount w m n)⟩

#print axioms bothCounts

/- Exact multiplicities for reduction and dilation. -/

namespace Count
variable {α β : Type} {P S : α → Prop} {R : β → Prop} {j k : Nat}

theorem restrict (h : Count P j) (incl : ∀ x, S x → P x) :
    ∃ t, Count S t := by
  classical
  obtain ⟨l,nd,e,_⟩ := h
  refine ⟨_,l.filter (fun x => decide (S x)),nd.filter _,?_,rfl⟩
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,e]
  exact ⟨And.right,fun hx => ⟨incl _ hx,hx⟩⟩

theorem fibres (h : Count R j) (f : α → β)
    (maps : ∀ x, P x → R (f x))
    (blocks : ∀ y, R y → Count (fun x => P x ∧ f x = y) k) : Count P (j*k) := by
  obtain ⟨l,nd,e,rfl⟩ := h
  have aux : ∀ s : List β, s.Nodup → (∀ y, y ∈ s → R y) →
      Count (fun x => P x ∧ f x ∈ s) (s.length*k) := by
    intro s
    induction s with
    | nil =>
      intro _ _
      rw [List.length_nil,Nat.zero_mul]
      exact empty (fun _ x => List.not_mem_nil x.2)
    | cons y s ih =>
      intro hn hd
      obtain ⟨ny,ns⟩ := List.nodup_cons.mp hn
      have b := blocks y (hd y (List.mem_cons_self))
      have c := ih ns (fun z hz => hd z (List.mem_cons_of_mem _ hz))
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      refine b.join c ?_ ?_
      · intro x hx hy
        exact ny (hx.2 ▸ hy.2)
      · intro x
        simp only [List.mem_cons]
        grind
  exact (aux l nd fun y => (e y).mp).congr fun x =>
    ⟨And.left,fun hx => ⟨hx,(e _).mpr (maps _ hx)⟩⟩

omit [NeZero N] in
theorem residue {M r : Nat} (hm : M ∣ N) (hr : r < M) :
    Count (fun x : Fin N => x.val % M = r) (N/M) := by
  have hp := Nat.zero_lt_of_lt hr
  let proj := fun x : Fin N => (⟨x.val/M,by
    rw [Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hm]
    exact x.isLt⟩ : Fin (N/M))
  refine (allFin (N/M)).projection proj (fun _ _ => trivial) ?_ ?_
  · intro x y hx hy e
    have d : x.val / M = y.val / M := congrArg Fin.val e
    have t := Nat.mod_add_div x.val M
    rw [d,hx,← hy,Nat.mod_add_div] at t
    exact Fin.ext t.symm
  · intro a _
    have lt := Nat.mul_le_mul_left M a.isLt
    rw [Nat.mul_comm M (N/M), Nat.div_mul_cancel hm, Nat.mul_succ] at lt
    have h : M * a.val + r < N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) lt
    refine ⟨⟨M*a.val+r,h⟩,?_,Fin.ext ?_⟩
    · change (M*a.val + r) % M = r
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
    · change (M*a.val + r) / M = a.val
      rw [Nat.mul_add_div hp,Nat.div_eq_of_lt hr,Nat.add_zero]

end Count

theorem scalarFibre {g : Nat} (hg : g ∣ N) (D : Fin N) (hD : g ∣ D.val) :
    Count (fun x : Fin N => Fin.ofNat N g * x = D) g := by
  have hn := Nat.pos_of_neZero N
  have hp : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  have hN := Nat.div_mul_cancel hg
  have hD' := Nat.div_mul_cancel hD
  have hM := Nat.div_pos (Nat.le_of_dvd hn hg) hp
  have e : g * (N / g) = N := by rw [Nat.mul_comm,hN]
  have hlt : D.val / g < N / g := by
    rw [Nat.div_lt_iff_lt_mul hp,hN]
    exact D.isLt
  have h := Count.residue (show N/g ∣ N from ⟨g,hN.symm⟩) hlt
  rw [Nat.div_eq_of_eq_mul_left hM e.symm] at h
  refine h.congr ?_
  intro x
  have v : (Fin.ofNat N g * x).val = g * (x.val % (N/g)) := by
    rw [Fin.val_mul,Fin.val_ofNat,Nat.mod_mul_mod,← Nat.mul_mod_mul_left]
    rw [e]
  have d : g * (D.val / g) = D.val := by rw [Nat.mul_comm,hD']
  constructor
  · intro hx
    exact Fin.ext (v.trans ((congrArg (g * ·) hx).trans d))
  · intro hx
    exact Nat.eq_of_mul_eq_mul_left hp (v.symm.trans ((congrArg Fin.val hx).trans d.symm))

theorem multiplier (w : Place p N) {g : Nat} (hg : g ∣ N) {k : Fin N}
    (hk : U p k) (e : m = Fin.ofNat N g * k) (D : Fin N) (hD : g ∣ D.val) :
    Count (fun d => m * d = D) g := by
  refine (scalarFibre hg D hD).projection (k * ·) ?_ (fun _ _ _ _ => w.cancel hk) ?_
  · intro x hx
    rw [← Fin.mul_assoc,← e,hx]
  · intro y hy
    obtain ⟨x,hx⟩ := w.solve hk y
    exact ⟨x,by rw [e,Fin.mul_assoc,hx,hy],hx⟩

/-- The undivided D in a Type I row is the d-field at coefficient 1. -/
def expand (x : Left p m n) : Left p 1 n :=
  ⟨x.a,x.f,⟨m*x.row.d,x.row.c,x.row.e,by have := x.row.quad; grind,
    by have := x.row.line; grind,x.row.good⟩⟩

theorem expandedCount (w : Place p N) {g : Nat} (hg : g ∣ N) {k : Fin N}
    (hk : U p k) (e : m = Fin.ofNat N g * k) (n : Fin N) :
    ∃ j, Count (fun y : Left p 1 n => g ∣ y.row.d.val) j ∧ j*g = localNumber p m n := by
  obtain ⟨j,hj⟩ := (leftCount w 1 n).restrict
    (S := fun y => g ∣ y.row.d.val) (fun _ _ => trivial)
  refine ⟨j,hj,Count.unique ?_ (leftCount w m n)⟩
  refine hj.fibres expand ?_ ?_
  · intro x _
    change g ∣ (m * x.row.d).val
    subst m
    rw [Fin.mul_assoc,Fin.val_mul,Fin.val_ofNat,Nat.mod_mul_mod,Nat.dvd_mod_iff hg]
    exact Nat.dvd_mul_right _ _
  · intro y hy
    refine (multiplier w hg hk e _ hy).projection (fun x => x.row.d) ?_ ?_ ?_
    · intro x hx
      exact congrArg (fun z => z.row.d) hx.2
    · intro x z hx hz hd
      have eq := hx.2.trans hz.2.symm
      exact Left.ext (congrArg (fun t : Left p 1 n => t.a) eq) (congrArg (fun t : Left p 1 n => t.f) eq) hd
        (congrArg (fun t => t.row.c) eq) (congrArg (fun t => t.row.e) eq)
    · intro d hd
      have q : y.row.e * y.f = 1 + m * y.a * y.a * d := by
        have := y.row.quad
        grind
      have l : n + y.f = m * y.a * d * y.row.c := by
        have := y.row.line
        grind
      let x : Left p m n := ⟨y.a,y.f,⟨d,y.row.c,y.row.e,q,l,y.row.good⟩⟩
      exact ⟨x,⟨trivial,Left.ext rfl rfl hd rfl rfl⟩,rfl⟩

theorem originalCount (w : Place p N) {g k : Nat} (hg : g ∣ N) (hk : ¬ p ∣ k)
    (n : Fin N) :
    ∃ j, Count (fun y : Left p 1 n => g ∣ y.row.d.val) j ∧
      j*g = localNumber p (Fin.ofNat N (g*k)) n := by
  have hu : U p (Fin.ofNat N k) := by
    unfold U
    rwa [Fin.val_ofNat,Nat.dvd_mod_iff w.divides]
  apply expandedCount w hg hu
  apply Fin.ext
  rw [Fin.val_mul,Fin.val_ofNat,Fin.val_ofNat,Fin.val_ofNat,← Nat.mul_mod]

#print axioms originalCount

/- Count the lifts of the prescribed n-class for either family. -/

omit [NeZero N] in
theorem countSum {T : Fin N → Type} {P : Fin N → Prop} {i j : Nat}
    (hj : Count P j) (hi : ∀ n, P n → Count (fun _ : T n => True) i) :
    Count (fun x : Sigma T => P x.1) (j*i) := by
  refine hj.fibres Sigma.fst (fun _ h => h) ?_
  intro n hn
  let pair := fun y : T n => Sigma.mk n y
  obtain ⟨l,nd,mem,len⟩ := hi n hn
  refine ⟨l.map pair,List.pairwise_map.mpr (nd.imp ?_),?_,by rw [List.length_map,len]⟩
  · intro x y ne eq
    exact ne (by simpa [pair] using eq)
  · rintro ⟨a,v⟩
    constructor
    · intro z
      obtain ⟨y,_,e⟩ := List.mem_map.mp z
      rw [← e]
      exact ⟨hn,rfl⟩
    · rintro ⟨_,e⟩
      change a = n at e
      subst a
      exact List.mem_map.mpr ⟨v,(mem v).mpr trivial,rfl⟩

theorem progression (w : Place p N) (m : Fin N) {Q r : Nat}
    (hp : p ∣ Q) (hQ : Q ∣ N) (hr : r < Q) :
    let size := N/Q * localNumber p m (Fin.ofNat N r)
    Count (fun x : Sigma (Left p m) => x.1.val % Q = r) size ∧
    Count (fun x : Sigma (Right p m) => x.1.val % Q = r) size := by
  have h : ∀ x : Fin N, x.val % Q = r →
      localNumber p m x = localNumber p m (Fin.ofNat N r) := by
    intro x hx
    have e : U p (Fin.ofNat N r) ↔ U p x := by
      unfold U
      rw [Fin.val_ofNat,Nat.dvd_mod_iff w.divides,← hx,Nat.dvd_mod_iff hp]
    simp [localNumber,e]
  have hc := Count.residue hQ hr
  constructor
  · exact countSum hc (fun x hx => by rw [← h x hx]; exact (bothCounts w m x).1)
  · exact countSum hc (fun x hx => by rw [← h x hx]; exact (bothCounts w m x).2)

#print axioms progression

/-- Local numerator after summing over all residues n. -/
def totalNumber (p : Nat) (m : Fin N) : Nat :=
  let v := N / p
  let u := N - v
  if U p m then u^2 * N * (N + 2*v) else u * N * (N^2 - v^2)

private theorem totalId (N v : Nat) (hv : v ≤ N) :
    (N-v)*(N^3-v^3) + v*(N-v)^3 = (N-v)^2*N*(N+2*v) := by
  generalize e : N - v = u
  have h : N = u + v := by omega
  rw [h,Nat.mul_sub]
  have f : u*(u+v)^3 + v*u^3 = u*v^3 + u^2*(u+v)*(u+v+2*v) := by grind
  have g : u*v^3 ≤ u*(u+v)^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  omega

omit [NeZero N] in
theorem totalRows (w : Place p N) (m : Fin N) (T : Fin N → Type)
    (rows : ∀ n, Count (fun _ : T n => True) (localNumber p m n)) :
    Count (fun _ : Sigma T => True) (totalNumber p m) := by
  let i := if U p m then N^3 - (N/p)^3 else N * (N^2 - (N/p)^2)
  let j := if U p m then (N-N/p)^3 else 0
  have h : Count (fun x : Sigma T => U p x.1) ((N-N/p) * i) :=
    countSum w.unitCount fun n hn => by simpa [localNumber,i,hn] using rows n
  have k : Count (fun x : Sigma T => ¬ U p x.1) ((N/p)*j) :=
    countSum w.nonunitCount fun n hn => by simpa [localNumber,j,hn] using rows n
  have join := h.join k (S := fun _ => True) (fun _ a b => b a)
    (fun _ => iff_of_true trivial (Classical.em _))
  by_cases hm : U p m
  · simpa [i,j,hm,totalNumber,totalId N (N/p) (Nat.div_le_self _ _)] using join
  · simpa [i,j,hm,totalNumber,Nat.mul_assoc] using join

theorem bothTotals (w : Place p N) (m : Fin N) :
    Count (fun _ : Sigma (Left p m) => True) (totalNumber p m) ∧
    Count (fun _ : Sigma (Right p m) => True) (totalNumber p m) :=
  ⟨totalRows w m _ (fun n => (bothCounts w m n).1),
   totalRows w m _ (fun n => (bothCounts w m n).2)⟩

#print axioms bothTotals

/-- Unrestricted Type II, again with f the Type II variable e.
    The residue n is computed, with no coprimality with m imposed. -/
structure RawII (p : Nat) (m : Fin N) where
  a : Fin N
  d : Fin N
  c : Fin N
  f : Fin N
  n : Fin N
  line : n + f = m * a * d * (c * f - a)
  good : U p a ∨ U p c
  gcd : U p f ∨ (U p a ∧ U p d)

def RawII.atOne (w : Place p N) (x : RawII p m) : Sigma (Right p (1 : Fin N)) :=
  let n' := 1 * x.a * x.d * (x.c * x.f - x.a) - x.f
  ⟨n',x.a,x.f,x.d,x.c,by unfold n'; grind,x.good,
   x.gcd.imp id (fun ha => ⟨w.one,ha⟩)⟩

def RawII.fromOne (m : Fin N) (z : Sigma (Right p (1 : Fin N))) : RawII p m :=
  let r := z.2
  ⟨r.a,r.row.d,r.row.c,r.f,m*r.a*r.row.d*(r.row.c*r.f-r.a)-r.f,by grind,
    r.row.good,r.row.red.imp id (fun h => h.2)⟩

theorem unrestrictedII (w : Place p N) (m : Fin N) :
    Count (fun _ : RawII p m => True) ((N-N/p)^2 * N * (N+2*(N/p))) := by
  have h := (bothTotals w (1 : Fin N)).2
  simp only [totalNumber,ite_eq_left w.one] at h
  have inv : ∀ x : RawII p m, RawII.fromOne m (x.atOne w) = x := by
    rintro ⟨a,d,c,f,n,l,g,t⟩
    simp only [RawII.fromOne,RawII.atOne]
    have q : m*a*d*(c*f-a)-f = n := by grind
    simp [q]
  have inv' : ∀ z : Sigma (Right p (1 : Fin N)), (RawII.fromOne m z).atOne w = z := by
    rintro ⟨n,a,f,d,c,l,g,t⟩
    have q : 1*a*d*(c*f-a)-f = n := by grind
    subst_vars
    simp only [RawII.fromOne,RawII.atOne]
  exact h.projection (RawII.atOne w) (fun _ _ => trivial)
    (fun x y _ _ eq => (inv x).symm.trans ((congrArg (RawII.fromOne m) eq).trans (inv y)))
    (fun z _ => ⟨RawII.fromOne m z,trivial,inv' z⟩)

#print axioms unrestrictedII

/-- Uniform box variety, including the cases a = 0 and f = 0 modulo N. -/
structure Box (N : Nat) [NeZero N] where
  a : Fin N
  D : Fin N
  e : Fin N
  f : Fin N
  quad : e * f = 1 + a * a * D

theorem Box.ext {x y : Box N} (a : x.a = y.a) (d : x.D = y.D) (e : x.e = y.e)
    (f : x.f = y.f) : x = y := by
  cases x
  cases y
  simp_all

theorem boxCount (w : Place p N) :
    Count (fun _ : Box N => True) (N * (N^2 - (N/p)^2)) := by
  have ac : Count (fun x : Box N => U p x.a) ((N-N/p) * (N*N)) := by
    refine (w.unitCount.prod ((Count.allFin N).prod (Count.allFin N))).projection
      (fun x => (x.a,x.e,x.f)) (fun _ hx => ⟨hx,trivial,trivial⟩) ?_ ?_
    · intro x y hx _ eq
      obtain ⟨a,e,f⟩ := (show x.a=y.a ∧ x.e=y.e ∧ x.f=y.f by
        simpa only [Prod.mk.injEq] using eq)
      refine Box.ext a (w.cancel (w.mul.mpr ⟨hx,hx⟩) ?_) e f
      have q := x.quad
      have q' := y.quad
      grind
    · rintro ⟨a,e,f⟩ ⟨ha,_,_⟩
      obtain ⟨D,hD⟩ := w.solve (w.mul.mpr ⟨ha,ha⟩) (e*f-1)
      exact ⟨⟨a,D,e,f,by grind⟩,ha,rfl⟩
  have nc : Count (fun x : Box N => ¬ U p x.a) ((N/p)*(N*(N-N/p))) := by
    have hf : ∀ x : Box N, ¬ U p x.a → U p x.f := by
      intro x hx
      have h : ¬ U p (x.a*x.a*x.D) := fun h => hx (w.mul.mp (w.mul.mp h).1).1
      have hh := (w.add h).mpr w.one
      rw [← x.quad] at hh
      exact (w.mul.mp hh).2
    refine (w.nonunitCount.prod ((Count.allFin N).prod w.unitCount)).projection
      (fun x => (x.a,x.D,x.f)) (fun x hx => ⟨hx,trivial,hf x hx⟩) ?_ ?_
    · intro x y hx _ eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨a,d,f⟩ := eq
      refine Box.ext a d (w.cancel (hf x hx) ?_) f
      rw [Fin.mul_comm x.f,Fin.mul_comm x.f,x.quad,a,d,f,y.quad]
    · rintro ⟨a,D,f⟩ ⟨ha,_,h⟩
      obtain ⟨e,he⟩ := w.solve h (1 + a*a*D)
      rw [Fin.mul_comm] at he
      exact ⟨⟨a,D,e,f,he⟩,ha,rfl⟩
  have total := nc.join ac (S := fun _ => True) (fun _ hx hy => hx hy) (fun _ => by grind)
  rw [size2 N _ (Nat.div_le_self _ _)] at total
  exact total

#print axioms boxCount

/- Recover the local tests exactly as written in the two coordinate systems.
   U p x ∨ U p y is the condition that p does not divide gcd(x,y). -/

theorem testsI (w : Place p N) (m n a d c e f : Fin N) :
    (e*f = 1 + m*a*a*d ∧ n+f = m*a*d*c ∧ (U p c ∨ (U p a ∧ U p f))) ↔
    (e*f = a*a*(m*d)+1 ∧ n = a*(m*d)*c-f ∧
      (U p c ∨ U p (a*f)) ∧ (U p m ∨ U p n)) := by
  rw [w.mul (x := a) (y := f)]
  constructor
  · rintro ⟨q,l,ok⟩
    refine ⟨by grind,by grind,ok,?_⟩
    by_cases hm : U p m
    · exact .inl hm
    · have hx : ¬ U p (m*a*d) := fun h => hm (w.mul.mp (w.mul.mp h).1).1
      let x : Left p m n := ⟨a,f,⟨d,c,e,q,l,ok⟩⟩
      exact .inr (x.low w hx).1
  · rintro ⟨q,l,ok,_⟩
    exact ⟨by grind,by grind,ok⟩

theorem testsII (w : Place p N) (m n a d c f : Fin N) :
    (n+f = m*a*d*(c*f-a) ∧ (U p a ∨ U p c) ∧ (U p f ∨ (U p m ∧ U p a ∧ U p d))) ↔
    (n = (m*a*c*d-1)*f-m*a*a*d ∧ (U p a ∨ U p c) ∧
      (U p f ∨ U p (a*d)) ∧ (U p m ∨ U p n)) := by
  have red : ∀ (h : n+f = m*a*d*(c*f-a)), ¬ U p m → (U p f ↔ U p n) := by
    intro h hm
    have low : ¬ U p (n+f) := by
      rw [h]
      simp [w.mul,hm]
    constructor
    · intro hf
      apply Classical.byContradiction
      intro hn
      have hu := (w.add hn).mpr hf
      exact low ((show f+n = n+f by grind) ▸ hu)
    · intro hn
      apply Classical.byContradiction
      intro hf
      exact low ((w.add hf).mpr hn)
  rw [w.mul (x := a) (y := d)]
  constructor
  · rintro ⟨l,g,r⟩
    refine ⟨by grind,g,r.imp id (fun z => z.2),?_⟩
    by_cases hm : U p m
    · exact .inl hm
    · exact .inr ((red l hm).mp (r.resolve_right (fun z => hm z.1)))
  · rintro ⟨l,g,r,h⟩
    have l' : n+f = m*a*d*(c*f-a) := by grind
    refine ⟨l',g,?_⟩
    rcases h with hm | hn
    · exact r.imp id (fun t => ⟨hm,t⟩)
    · by_cases hm : U p m
      · exact r.imp id (fun t => ⟨hm,t⟩)
      · exact .inl ((red l' hm).mpr hn)

#print axioms testsI
#print axioms testsII
/-- At p dividing the numerator the quotient of the unrestricted factors,
    with the divisibility factor g removed, is exactly (p+1)/(p+2). -/
theorem unrestrictedRatio (w : Place p N) {g k : Nat} (hg : g ∣ N)
    (hk : ¬ p ∣ k) (pg : p ∣ g) :
    ∃ i j : Nat,
      Count (fun z : Sigma (Left p (1 : Fin N)) => g ∣ z.2.row.d.val) i ∧
      Count (fun _ : RawII p (Fin.ofNat N (g*k)) => True) j ∧
      0 < j ∧ (p+2)*(i*g) = (p+1)*j := by
  have hn := Nat.pos_of_neZero N
  have pos := Nat.pos_of_dvd_of_pos hg hn
  have hu := Nat.sub_pos_of_lt (Nat.div_lt_self hn w.gt)
  have hm : ¬ U p (Fin.ofNat N (g*k)) := by
    unfold U
    rw [Fin.val_ofNat,Nat.dvd_mod_iff w.divides]
    exact fun h => h (Nat.dvd_trans pg (Nat.dvd_mul_right _ _))
  obtain ⟨a,_,ha⟩ := originalCount w hg hk (1 : Fin N)
  simp [localNumber,hm,w.one] at ha
  have unit : ∀ n : Fin N, U p n →
      Count (fun y : Left p 1 n => g ∣ y.row.d.val) a := by
    intro n h
    obtain ⟨b,hb,he⟩ := originalCount w hg hk n
    simp [localNumber,hm,h] at he
    rw [Nat.eq_of_mul_eq_mul_right pos (ha.trans he.symm)]
    exact hb
  have no : ∀ n : Fin N, ¬ U p n →
      Count (fun y : Left p 1 n => g ∣ y.row.d.val) 0 := by
    intro n h
    obtain ⟨b,hb,he⟩ := originalCount w hg hk n
    have zero : b*g = 0 := by simpa [localNumber,hm,h] using he
    have bz : b = 0 := Nat.eq_of_mul_eq_mul_right pos (zero.trans (Nat.zero_mul g).symm)
    rwa [bz] at hb
  let T := Sigma (Left p (1 : Fin N))
  let P := fun z : T => g ∣ z.2.row.d.val
  have fibre : ∀ (n : Fin N) (b : Nat),
      Count (fun y : Left p 1 n => g ∣ y.row.d.val) b →
      Count (fun z : T => P z ∧ z.1 = n) b := by
    intro n b h
    obtain ⟨l,nd,mem,len⟩ := h
    let pair := fun y : Left p 1 n => (Sigma.mk n y : T)
    refine ⟨l.map pair,List.pairwise_map.mpr (nd.imp ?_),?_,by rw [List.length_map,len]⟩
    · intro x y ne eq
      exact ne (by simpa [pair,T] using eq)
    · rintro ⟨r,v⟩
      constructor
      · intro z
        obtain ⟨y,hy,e⟩ := List.mem_map.mp z
        rw [← e]
        exact ⟨(mem y).mp hy,rfl⟩
      · rintro ⟨hv,e⟩
        change r=n at e
        subst r
        exact List.mem_map.mpr ⟨v,(mem v).mpr hv,rfl⟩
  have byStatus : ∀ (S : Fin N → Prop) (b c : Nat), Count S c →
      (∀ n, S n → Count (fun y : Left p 1 n => g ∣ y.row.d.val) b) →
      Count (fun z : T => P z ∧ S z.1) (c*b) := by
    intro S b c h hs
    refine h.fibres Sigma.fst (fun _ t => t.2) ?_
    intro n h'
    refine (fibre n b (hs n h')).congr ?_
    intro z
    exact ⟨fun t => ⟨⟨t.1,t.2.symm ▸ h'⟩,t.2⟩,fun t => ⟨t.1.1,t.2⟩⟩
  have h := (byStatus _ _ _ w.unitCount unit).join (S := P)
    (byStatus _ _ _ w.nonunitCount no) (fun _ t s => s.2 t.2) (fun _ => by grind)
  rw [Nat.mul_zero,Nat.add_zero] at h
  refine ⟨_,_,h,unrestrictedII w _,Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos hu) hn) (by omega),?_⟩
  rw [Nat.mul_assoc (N - N/p) a,ha]
  have aux : ∀ M v : Nat, p*v = M → v ≤ M →
      (p+2)*((M-v)*(M*(M^2-v^2))) = (p+1)*((M-v)^2*M*(M+2*v)) := by
    intro M v eq le
    generalize r : M-v = u
    have g1 : M = u+v := by omega
    have g2 : M^2-v^2 = u*(M+v) := by
      have e : M^2 = u*(M+v)+v^2 := by rw [g1]; grind
      omega
    rw [g2]
    have v1 : (p+2)*v = M+2*v := by grind
    have v2 : (p+1)*v = M+v := by grind
    rw [← v1,← v2]
    grind
  exact aux N (N/p) (by rw [Nat.mul_comm,Nat.div_mul_cancel w.divides])
    (Nat.div_le_self _ _)

#print axioms unrestrictedRatio

end MeanDensity
