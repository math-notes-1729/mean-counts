import Ratios
import Intervals
import WindowFacts

/-! Type I, X/2 < n ≤ X. The three outer indices are (a,D,f).
For each index the last parameter c lies in one clipped progression,
with an additional copy for strict order only. -/
namespace Egyptian.FirstWindow
open Egyptian.Finite Egyptian.Boxes

def E (a D f : Nat) := (a*a*D+1)/f
def out (a D f c : Nat) := a*D*c-f

def Base (m a D f : Nat) : Prop :=
  0 < m ∧ 0 < a ∧ 0 < D ∧ 0 < f ∧ m ∣ D ∧ f ∣ a*a*D+1

instance (m a D f : Nat) : Decidable (Base m a D f) := by unfold Base; infer_instance

def lo (X K f : Nat) := (X/2+f)/K
def hi (X K f : Nat) := (X+f)/K
def span (X K f : Nat) := hi X K f - lo X K f
def cut (s : Bool) (a D f : Nat) := (if s then 2*a else 2*a-1)/E a D f
def first (s : Bool) (X a D f : Nat) := max (lo X (a*D) f) (cut s a D f)
def width (s : Bool) (X a D f : Nat) := hi X (a*D) f - first s X a D f

def window (s : Bool) (X a D f : Nat) :=
  List.range' (first s X a D f+1) (width s X a D f)

def accept (m a D f : Nat) (P : Nat → Bool) (c : Nat) :=
  decide (Base m a D f ∧ Nat.Coprime c (a*f)) && P (out a D f c)

def fibre (s : Bool) (m X : Nat) (P : Nat → Bool) (a D f : Nat) :=
  (window s X a D f).filter (accept m a D f P)

def multiplicity (m X : Nat) (P : Nat → Bool) (a D f : Nat) :=
  (fibre false m X P a D f).length + (fibre true m X P a D f).length

variable {m X a D f c e K J : Nat} {s : Bool} {P : Nat → Bool}

theorem base_data (h : Base m a D f) :
    m*(D/m) = D ∧ 0 < D/m ∧ E a D f*f = a*a*D+1 ∧ 0 < E a D f := by
  have dd := Nat.mul_div_cancel' h.2.2.2.2.1
  have ef : E a D f*f = a*a*D+1 := Nat.div_mul_cancel h.2.2.2.2.2
  exact ⟨dd,Nat.pos_of_mul_pos_left (by rw [dd]; exact h.2.2.1),ef,
    Nat.pos_of_mul_pos_right (by rw [ef]; omega)⟩

theorem valid_iff :
    valid m (a,D,f,c) ↔ Base m a D f ∧ 0 < out a D f c ∧
      Nat.Coprime c (a*f) ∧ 2*a ≤ c*E a D f := by
  change (D = m*(D/m) ∧ Label m (out a D f c)
    ⟨a,c*E a D f-a,c,D/m⟩ (E a D f) f) ↔ _
  simp only [Label]
  constructor
  · rintro ⟨eq,hm,hn,ha,_,_,hd,_,hf,_,_,ef,cp,ord⟩
    rw [← eq] at ef
    have fd : f ∣ a*a*D+1 := by rw [← ef]; exact Nat.dvd_mul_left _ _
    have pd : 0 < D := eq.symm ▸ Nat.mul_pos hm hd
    exact ⟨⟨hm,ha,pd,hf,⟨_,eq⟩,fd⟩,hn,cp,ord⟩
  · rintro ⟨h,hn,cp,ord⟩
    obtain ⟨dd,hd,ef,pe⟩ := base_data h
    obtain ⟨hm,ha,_,hf,_⟩ := h
    have pc : 0 < c := Nat.pos_of_mul_pos_right (show 0 < c*E a D f by omega)
    refine ⟨dd.symm,hm,hn,ha,by omega,pc,hd,pe,hf,by omega,?_,?_,cp,ord⟩
    · rw [dd]
      unfold out at *
      omega
    · rw [dd,ef]

theorem raw_endpoints :
    c ∈ window s X a D f ↔ lo X (a*D) f < c ∧ cut s a D f < c ∧ c ≤ hi X (a*D) f := by
  simp only [window,List.mem_range',Nat.one_mul,width,first]
  constructor
  · rintro ⟨i,lt,eq⟩
    omega
  · intro h
    exact ⟨c-(max (lo X (a*D) f) (cut s a D f)+1),by omega,by omega⟩

theorem band_iff :
    lo X D J < e ∧ e ≤ hi X D J ↔ X/2 < D*e-J ∧ D*e-J ≤ X := by
  rw [lo,hi]
  exact WindowFacts.band_iff (X:=X) (D:=D) (J:=J) (e:=e)

theorem cut_iff (ha : 0 < a) (pe : 0 < E a D f) :
    cut s a D f < c ↔ 2*a ≤ c*E a D f ∧ (s = true → 2*a < c*E a D f) := by
  rw [cut,Nat.div_lt_iff_lt_mul pe]
  cases s <;> simp <;> omega

theorem window_iff (h : Base m a D f) :
    c ∈ window s X a D f ↔ X/2 < out a D f c ∧ out a D f c ≤ X ∧
      2*a ≤ c*E a D f ∧ (s = true → 2*a < c*E a D f) := by
  rw [raw_endpoints,cut_iff h.2.1 (base_data h).2.2.2]
  unfold out
  have b := band_iff (D:=a*D) (J:=f) (e:=c) (X:=X)
  grind

theorem mem_fibre :
    c ∈ fibre s m X P a D f ↔ (a,D,f,c) ∈ keys m X (Band.hi P X) ∧
      (s = true → 2*a < c*E a D f) := by
  rw [fibre,List.mem_filter,mem_keys,valid_iff]
  simp only [accept,Band.hi,Bool.and_eq_true,decide_eq_true_eq]
  change (c ∈ window s X a D f ∧ (Base m a D f ∧ Nat.Coprime c (a*f)) ∧
    P (out a D f c) = true) ↔
    ((Base m a D f ∧ 0 < out a D f c ∧ Nat.Coprime c (a*f) ∧ 2*a ≤ c*E a D f) ∧
      out a D f c ≤ X ∧ P (out a D f c) = true ∧ X/2 < out a D f c) ∧ _
  constructor
  · rintro ⟨w,⟨h,cp⟩,p⟩
    obtain ⟨hl,hu,ord,st⟩ := (window_iff h).mp w
    exact ⟨⟨⟨h,by omega,cp,ord⟩,hu,p,hl⟩,st⟩
  · rintro ⟨⟨⟨h,_,cp,ord⟩,hu,p,hl⟩,st⟩
    exact ⟨(window_iff h).mpr ⟨hl,hu,ord,st⟩,⟨h,cp⟩,p⟩

theorem fibre_nd (s : Bool) (m X : Nat) (P : Nat → Bool) (a D f : Nat) :
    (fibre s m X P a D f).Nodup :=
  (List.nodup_range' 1).sublist List.filter_sublist

theorem grid_cap (h : c ∈ fibre s m X P a D f) :
    c ≤ 4*X/(a*D) ∧ f ≤ 3*X := by
  have key := (mem_fibre.mp h).1
  have mg : (a,D,f,c) ∈ grid X := (List.mem_filter.mp key).1
  simp only [grid,mem_cross,mem_pos,List.mem_filter,decide_eq_true_eq] at mg
  exact ⟨mg.2.2.2.2,Nat.le_trans mg.2.2.1.1.2 (Nat.min_le_right _ _)⟩

def strictKey (m : Nat) (k : Key) :=
  decide ((row m k).2.y < (row m k).2.z)

theorem strict_iff (h : (a,D,f,c) ∈ keys m X (Band.hi P X)) :
    strictKey m (a,D,f,c) = true ↔ 2*a < c*E a D f := by
  have v := (mem_keys.mp h).1.2
  have pc : 0 < c := v.2.2.2.2.1
  have pd : 0 < D/m := v.2.2.2.2.2.1
  have ord : 2*a ≤ c*E a D f := ((valid_iff.mp (mem_keys.mp h).1).2.2.2)
  rw [strictKey,decide_eq_true_eq]
  change D/m*c*a < D/m*c*(c*E a D f-a) ↔ 2*a < c*E a D f
  rw [Nat.mul_lt_mul_left (Nat.mul_pos pd pc)]
  omega

/-- Number of rows with their fixed first three coordinates.
The filter is applied to the actual keys, before any relaxation. -/
def slice (m X : Nat) (P : Nat → Bool) (a D f : Nat) :=
  (keys m X (Band.hi P X)).filter fun k => decide (k.1=a ∧ k.2.1=D ∧ k.2.2.1=f)

def chosen (s : Bool) (m : Nat) (l : List Key) :=
  l.filter fun k => !s || strictKey m k

theorem mem_chosen {k : Key} {l : List Key} :
    k ∈ chosen s m l ↔ k ∈ l ∧ (s = true → strictKey m k = true) := by
  cases s <;> simp [chosen]

theorem slice_perm (s : Bool) (m X : Nat) (P : Nat → Bool) (a D f : Nat) :
    (chosen s m (slice m X P a D f)).Perm
      ((fibre s m X P a D f).map fun c => (a,D,f,c)) := by
  have nd : (keys m X (Band.hi P X)).Nodup := (grid_nd X).sublist List.filter_sublist
  have hs : (slice m X P a D f).Nodup := nd.sublist List.filter_sublist
  have nc : (chosen s m (slice m X P a D f)).Nodup := hs.sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup nc
    (ndmap (fibre_nd _ _ _ _ _ _ _) (by intros; simp_all))).mpr
  rintro ⟨a',D',f',c⟩
  rw [mem_chosen,slice,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨h,ea,ec,ed⟩,st⟩
    change a' = a at ea
    change D' = D at ec
    change f' = f at ed
    subst a' D' f'
    exact ⟨c,mem_fibre.mpr ⟨h,fun t => (strict_iff h).mp (st t)⟩,rfl⟩
  · rintro ⟨v,hv,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (show a = a' ∧ D = D' ∧ f = f' ∧ v = c by
      simpa only [Prod.mk.injEq] using h)
    obtain ⟨key,st⟩ := mem_fibre.mp hv
    exact ⟨⟨key,rfl,rfl,rfl⟩,fun t => (strict_iff key).mpr (st t)⟩

def weighted (m : Nat) (l : List Key) :=
  (l.map fun k => weight (row m k).2).sum

theorem weighted_split (m : Nat) (l : List Key) :
    weighted m l = (chosen false m l).length + (chosen true m l).length := by
  unfold weighted chosen
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases h : (row m k).2.y < (row m k).2.z <;>
      simp [weight,strictKey,h] at ih ⊢ <;> omega

theorem weighted_slice (m X : Nat) (P : Nat → Bool) (a D f : Nat) :
    weighted m (slice m X P a D f) = multiplicity m X P a D f := by
  rw [weighted_split,(slice_perm false m X P a D f).length_eq,
    (slice_perm true m X P a D f).length_eq,List.length_map,List.length_map]
  rfl
def factors (X a D : Nat) :=
  (pos (min (a*a*D+1) (3*X))).filter fun f => decide (f ∣ a*a*D+1)

def grouped (s : Bool) (m X : Nat) (P : Nat → Bool) :=
  cross (pos (4*X)) fun a =>
  cross (pos (4*X/a)) fun D =>
  cross (factors X a D) fun f =>
  fibre s m X P a D f

theorem grouped_perm (s : Bool) (m X : Nat) (P : Nat → Bool) :
    (chosen s m (keys m X (Band.hi P X))).Perm (grouped s m X P) := by
  have nk : (keys m X (Band.hi P X)).Nodup := (grid_nd _).sublist List.filter_sublist
  have nc : (chosen s m (keys m X (Band.hi P X))).Nodup := nk.sublist List.filter_sublist
  have ng : (grouped s m X P).Nodup :=
    ndcross (ndpos _) fun _ => ndcross (ndpos _) fun _ =>
      ndcross ((ndpos _).sublist List.filter_sublist) fun _ => fibre_nd _ _ _ _ _ _ _
  apply (List.perm_ext_iff_of_nodup nc ng).mpr
  rintro ⟨a,D,f,c⟩
  rw [mem_chosen,grouped,mem_cross,mem_cross,mem_cross,mem_fibre]
  constructor
  · rintro ⟨h,st⟩
    have mg : (a,D,f,c) ∈ grid X := (List.mem_filter.mp h).1
    simp only [grid,mem_cross] at mg
    exact ⟨mg.1,mg.2.1,mg.2.2.1,h,fun t => (strict_iff h).mp (st t)⟩
  · rintro ⟨_,_,_,h,st⟩
    exact ⟨h,fun t => (strict_iff h).mpr (st t)⟩

def sum3 (X : Nat) (v : Nat → Nat → Nat → Nat) :=
  ((pos (4*X)).map fun a =>
    ((pos (4*X/a)).map fun D =>
      ((factors X a D).map fun f => v a D f).sum).sum).sum

theorem length_grouped (s : Bool) (m X : Nat) (P : Nat → Bool) :
    (grouped s m X P).length =
      sum3 X (fun a D f => (fibre s m X P a D f).length) := by
  simp only [grouped,cross_sum,sum3]

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun i => f i+g i).sum = (l.map f).sum+(l.map g).sum :=
  WindowFacts.sum_map_add l f g

theorem sum3_add (X : Nat) (v g : Nat → Nat → Nat → Nat) :
    sum3 X (fun a D f => v a D f + g a D f) = sum3 X v + sum3 X g := by
  simp only [sum3,sum_map_add]

/-- The full band sum over ordered triples as an explicit three-fold
sum of two integer interval counts. No restriction on the input test. -/
theorem labelSum_eq (m X : Nat) (P : Nat → Bool) :
    Boxes.labelSum m X (Band.hi P X) = sum3 X (multiplicity m X P) := by
  change weighted m (keys m X (Band.hi P X)) =
    sum3 X (fun a D f => (fibre false m X P a D f).length +
      (fibre true m X P a D f).length)
  rw [weighted_split,(grouped_perm false m X P).length_eq,
    (grouped_perm true m X P).length_eq,length_grouped,length_grouped,sum3_add]

theorem solutions_eq (m X : Nat) (P : Nat → Bool) :
    Band.inc P (Boxes.F m) X = sum3 X (multiplicity m X P) :=
  (Boxes.sum_formula m X (Band.hi P X)).trans (labelSum_eq m X P)

theorem reduced_eq (m q r X : Nat) :
    Boxes.labelSum m X (Band.hi (Band.reduced m q r) X) =
      sum3 X (multiplicity m X (Band.reduced m q r)) :=
  labelSum_eq _ _ _

def full (X D J : Nat) := List.range' (lo X D J+1) (span X D J)

theorem mem_full :
    e ∈ full X D J ↔ X/2 < D*e-J ∧ D*e-J ≤ X := by
  rw [← band_iff]
  simp only [full,span,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,lt,eq⟩
    omega
  · intro h
    exact ⟨e-(lo X D J+1),by omega,by omega⟩

theorem full_length (X D J : Nat) : (full X D J).length = span X D J :=
  List.length_range'


theorem out_add (h : X/2 < out a D f c) :
    out a D f c + f = a*D*c := by unfold out at *; omega

theorem progression_step {j : Nat} (h : X/2 < out a D f c) :
    out a D f (c+j) = out a D f c + a*D*j := by
  unfold out at *
  rw [Nat.mul_add]
  omega

theorem strict_interior (h : Base m a D f) (small : f ≤ X/2)
    (hl : X/2 < out a D f c) : 2*a < c*E a D f := by
  have ef := (base_data h).2.2.1
  have large : 2*f < a*D*c := by have eq := out_add hl; omega
  have g := Nat.mul_lt_mul_of_pos_left large h.2.1
  apply Nat.lt_of_mul_lt_mul_right (a:=f)
  calc
    _ = a*(2*f) := by grind
    _ < a*(a*D*c) := g
    _ ≤ c*(a*a*D+1) := by
      rw [Nat.mul_add,Nat.mul_one,show a*(a*D*c) = c*(a*a*D) by grind]
      omega
    _ = _ := by rw [← ef,Nat.mul_assoc]

theorem window_interior (h : Base m a D f) (small : f ≤ X/2) (s : Bool) :
    window s X a D f = full X (a*D) f := by
  have pos := Nat.mul_pos h.2.1 h.2.2.1
  have bound := Nat.lt_mul_div_succ (X/2+f) pos
  have low : X/2 < out a D f (lo X (a*D) f+1) := by unfold out lo; omega
  have gt := strict_interior h small low
  have hx := (cut_iff (s:=s) h.2.1 (base_data h).2.2.2).mpr ⟨Nat.le_of_lt gt,fun _ => gt⟩
  unfold window width first full span
  rw [Nat.max_eq_left (show cut s a D f ≤ lo X (a*D) f by omega)]

theorem width_interior (h : Base m a D f) (small : f ≤ X/2) (s : Bool) :
    width s X a D f = span X (a*D) f := by
  have e := congrArg List.length (window_interior h small s)
  simpa only [window,full,List.length_range'] using e

/-- Exact rounding error, including odd X. -/
theorem span_error (pos : 0 < D) (X J : Nat) :
    2*D*span X D J ≤ X + 2*D ∧ X ≤ 2*D*span X D J + 2*D :=
  WindowFacts.span_error pos X J

theorem width_error (h : Base m a D f) (small : f ≤ X/2) (s : Bool) :
    2*(a*D)*width s X a D f ≤ X + 2*(a*D) ∧
    X ≤ 2*(a*D)*width s X a D f + 2*(a*D) := by
  rw [width_interior h small]
  exact span_error (Nat.mul_pos h.2.1 h.2.2.1) X f

def test (a D f : Nat) (P : Nat → Bool) (c : Nat) :=
  decide (Nat.Coprime c (a*f)) && P (out a D f c)

theorem fibre_eq (h : Base m a D f) (s : Bool) (X : Nat) (P : Nat → Bool) :
    fibre s m X P a D f = (window s X a D f).filter (test a D f P) := by
  unfold fibre
  apply List.filter_congr
  intro c _
  simp [accept,h,test]

theorem interior_count (h : Base m a D f) (small : f ≤ X/2) (P : Nat → Bool) :
    multiplicity m X P a D f =
      2 * Intervals.count (test a D f P) (lo X (a*D) f+1) (span X (a*D) f) := by
  rw [multiplicity,fibre_eq h,fibre_eq h,window_interior h small,window_interior h small,
    Nat.two_mul]
  rfl

def observed (X a D f : Nat) (ok : Nat → Bool) :=
  ((window false X a D f).filter ok).length +
  ((window true X a D f).filter ok).length

theorem multiplicity_eq (h : Base m a D f) (X : Nat) (P : Nat → Bool) :
    multiplicity m X P a D f = observed X a D f (test a D f P) := by
  rw [multiplicity,fibre_eq h,fibre_eq h]
  rfl

def rawTest (a D f : Nat) (P : Nat → Bool) (c : Nat) := P (out a D f c)
def lostTest (a D f : Nat) (P : Nat → Bool) (c : Nat) :=
  decide (¬Nat.Coprime c (a*f)) && P (out a D f c)

theorem gcd_split (h : Base m a D f) (X : Nat) (P : Nat → Bool) :
    observed X a D f (rawTest a D f P) = multiplicity m X P a D f +
      observed X a D f (lostTest a D f P) := by
  have split (l : List Nat) : (l.filter (rawTest a D f P)).length =
      (l.filter (test a D f P)).length + (l.filter (lostTest a D f P)).length := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      unfold test rawTest lostTest at *
      by_cases cp : Nat.Coprime c (a*f) <;> cases ok : P (out a D f c) <;>
        simp [cp,ok,Nat.Coprime] at * <;> omega
  rw [multiplicity_eq h]
  unfold observed
  rw [split,split]
  omega

/-! On the raw progression the reduction test at m is automatic,
even before imposing the coprimality of c with af. -/
theorem coprime_on (h : Base m a D f) (w : c ∈ window s X a D f) :
    Nat.Coprime m (out a D f c) := by
  let g := Nat.gcd m (out a D f c)
  have gd : g ∣ D := Nat.dvd_trans (Nat.gcd_dvd_left _ _) h.2.2.2.2.1
  have gn : g ∣ out a D f c := Nat.gcd_dvd_right _ _
  have ga : g ∣ a*D*c := Nat.dvd_trans gd
    (Nat.dvd_trans (Nat.dvd_mul_left D a) (Nat.dvd_mul_right _ c))
  have nf := out_add ((window_iff h).mp w).1
  have gf : g ∣ f := (Nat.dvd_add_iff_right gn).mpr (nf.symm ▸ ga)
  have gN := Nat.dvd_trans gf h.2.2.2.2.2
  have gaD : g ∣ a*a*D := Nat.dvd_trans gd (Nat.dvd_mul_left _ _)
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right gaD).mpr gN)

theorem gcd_mod_factor {u M : Nat} (d : u ∣ M) (x : Nat) :
    Nat.gcd u (x%M) = Nat.gcd u x :=
  WindowFacts.gcd_mod_factor d x

def representative (M D J x : Nat) := (D*x+(J*M-J))%M

theorem representative_mod {M : Nat} (D J e : Nat) :
    representative M D J (e%M) = representative M D J e :=
  WindowFacts.representative_mod (M:=M) D J e


theorem representative_on {M : Nat} (hm : 0 < M)
    (h : Base m a D f) (w : c ∈ window s X a D f) :
    representative M (a*D) f (c%M) = out a D f c % M := by
  rw [representative_mod,representative,← out_add ((window_iff h).mp w).1,Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hm),Nat.add_mul_mod_self_right]

def rawTable (q r a D f M x : Nat) :=
  decide (representative M (a*D) f x % q = r % q)
def reducedTable (q r a D f M x : Nat) :=
  decide (Nat.Coprime x (a*f)) && rawTable q r a D f M x

theorem rawTable_on {M q : Nat} (hm : 0 < M) (hq : q ∣ M) (r : Nat)
    (h : Base m a D f) (w : c ∈ window s X a D f) :
    rawTest a D f (Band.reduced m q r) c = rawTable q r a D f M (c%M) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rawTest,Band.reduced,rawTable,decide_eq_true_eq,
    representative_on hm h w,Nat.mod_mod_of_dvd _ hq]
  exact ⟨And.left,fun e => ⟨e,coprime_on h w⟩⟩

theorem reducedTable_on {M q : Nat} (hm : 0 < M) (hq : q ∣ M)
    (haf : a*f ∣ M) (r : Nat) (h : Base m a D f) (w : c ∈ window s X a D f) :
    test a D f (Band.reduced m q r) c = reducedTable q r a D f M (c%M) := by
  have cp : Nat.Coprime (c%M) (a*f) ↔ Nat.Coprime c (a*f) := by
    rw [Nat.coprime_comm,Nat.coprime_comm (n:=c)]
    simp only [Nat.Coprime,gcd_mod_factor haf]
  unfold test reducedTable
  rw [← rawTable_on hm hq r h w]
  simp only [cp,rawTest]

def mass (M : Nat) (ok : Nat → Bool) := Intervals.count (fun x => ok (x%M)) 0 M

theorem test_rounding {M : Nat} (hm : 0 < M) (ok : Nat → Bool) (s : Bool)
    (X a D f : Nat) :
    let N := ((window s X a D f).filter (fun c => ok (c%M))).length
    let H := width s X a D f
    let R := mass M ok
    H/M*R ≤ N ∧ N ≤ (H/M+1)*R ∧ M*N ≤ H*R + M*R ∧ H*R ≤ M*N + M*R :=
  Intervals.residue_test M hm ok (first s X a D f+1) (width s X a D f)

theorem observed_congr {u v : Nat → Bool}
    (same : ∀ b x, x ∈ window b X a D f → u x = v x) :
    observed X a D f u = observed X a D f v := by
  rw [observed,observed,List.filter_congr (same false),List.filter_congr (same true)]

def Close (A B E : Nat) := A ≤ B+E ∧ B ≤ A+E

theorem table_error {M : Nat} (hm : 0 < M) (ok : Nat → Bool) (h : Base m a D f)
    (small : f ≤ X/2) :
    let R := mass M ok
    let N := observed X a D f (fun c => ok (c%M))
    Close (a*D*M*N) (X*R) (2*(a*D)*(M+1)*R) := by
  dsimp only
  have ct := (test_rounding hm ok false X a D f).2.2
  have len := width_error h small false
  have wu := Nat.mul_le_mul_right (mass M ok) len.1
  have wl := Nat.mul_le_mul_right (mass M ok) len.2
  have cu := Nat.mul_le_mul_left (2*(a*D)) ct.1
  have cl := Nat.mul_le_mul_left (2*(a*D)) ct.2
  have ww : window true X a D f = window false X a D f := by
    rw [window_interior h small,window_interior h small]
  rw [observed,ww,← Nat.two_mul]
  unfold Close
  grind

theorem raw_error {M q : Nat} (hm : 0 < M) (hq : q ∣ M) (r : Nat)
    (h : Base m a D f) (small : f ≤ X/2) :
    let R := mass M (rawTable q r a D f M)
    let N := observed X a D f (rawTest a D f (Band.reduced m q r))
    Close (a*D*M*N) (X*R) (2*(a*D)*(M+1)*R) := by
  dsimp only
  rw [observed_congr (v:=fun c => rawTable q r a D f M (c%M))
    (fun _ _ w => rawTable_on hm hq r h w)]
  exact table_error hm _ h small

theorem reduced_error {M q : Nat} (hm : 0 < M) (hq : q ∣ M) (haf : a*f ∣ M)
    (r : Nat) (h : Base m a D f) (small : f ≤ X/2) :
    let R := mass M (reducedTable q r a D f M)
    let N := multiplicity m X (Band.reduced m q r) a D f
    Close (a*D*M*N) (X*R) (2*(a*D)*(M+1)*R) := by
  dsimp only
  rw [multiplicity_eq h,observed_congr (v:=fun c => reducedTable q r a D f M (c%M))
    (fun _ _ w => reducedTable_on hm hq haf r h w)]
  exact table_error hm _ h small

example : fibre false 4 7 (fun _ => true) 1 4 5 = [3] := by decide
example : window false 1 1 1 2 = [3] := by decide
example : fibre false 1 1 (fun _ => true) 1 1 2 = [3] := by decide
example : fibre false 1 1 (fun _ => true) 1 1 1 = [2] := by decide
example : fibre false 2 1 (fun _ => true) 1 1 1 = [] := by decide
example : fibre false 3 1 (fun _ => true) 1 3 2 = [1] := by decide
example : fibre true 3 1 (fun _ => true) 1 3 2 = [] := by decide
example : multiplicity 3 1 (fun _ => true) 1 3 2 = 1 := by decide
example : observed 4 1 1 2 (rawTest 1 1 2 (fun _ => true)) = 4 := by decide
example : multiplicity 1 4 (fun _ => true) 1 1 2 = 2 := by decide

/-! Dependency report for every public theorem. -/
#print axioms base_data
#print axioms valid_iff
#print axioms raw_endpoints
#print axioms band_iff
#print axioms cut_iff
#print axioms window_iff
#print axioms mem_fibre
#print axioms fibre_nd
#print axioms grid_cap
#print axioms strict_iff
#print axioms mem_chosen
#print axioms slice_perm
#print axioms weighted_split
#print axioms weighted_slice
#print axioms grouped_perm
#print axioms length_grouped
#print axioms sum_map_add
#print axioms sum3_add
#print axioms labelSum_eq
#print axioms solutions_eq
#print axioms reduced_eq
#print axioms mem_full
#print axioms full_length
#print axioms out_add
#print axioms progression_step
#print axioms strict_interior
#print axioms window_interior
#print axioms width_interior
#print axioms span_error
#print axioms width_error
#print axioms fibre_eq
#print axioms interior_count
#print axioms multiplicity_eq
#print axioms gcd_split
#print axioms coprime_on
#print axioms gcd_mod_factor
#print axioms representative_mod
#print axioms representative_on
#print axioms rawTable_on
#print axioms reducedTable_on
#print axioms test_rounding
#print axioms observed_congr
#print axioms table_error
#print axioms raw_error
#print axioms reduced_error

end Egyptian.FirstWindow
