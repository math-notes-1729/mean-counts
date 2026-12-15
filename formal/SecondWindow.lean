import Ratios
import Intervals
import WindowFacts

/-! Type II on the actual integer band X/2 < n ≤ X.
The weak order and the strict order are counted separately. This gives
exact multiplicity at the diagonal, with no limiting argument. -/
namespace Egyptian.SecondWindow
open Egyptian.Finite
open Egyptian.Second

def K (m a c d : Nat) := m*a*c*d
def shift (m a d : Nat) := m*a*a*d
def out (m a c d e : Nat) := (K m a c d-1)*e - shift m a d

def lo (X D J : Nat) := (X/2+J)/D
def hi (X D J : Nat) := (X+J)/D
def span (X D J : Nat) := hi X D J - lo X D J

def cut (strict : Bool) (a c : Nat) := (if strict then 2*a else 2*a-1)/c
def first (strict : Bool) (m X a c d : Nat) :=
  max (lo X (K m a c d-1) (shift m a d)) (cut strict a c)
def width (strict : Bool) (m X a c d : Nat) :=
  hi X (K m a c d-1) (shift m a d) - first strict m X a c d
def window (strict : Bool) (m X a c d : Nat) :=
  List.range' (first strict m X a c d + 1) (width strict m X a c d)

def accept (m a c d : Nat) (P : Nat → Bool) (e : Nat) :=
  decide (Nat.Coprime a c ∧ Nat.Coprime e (a*d)) && P (out m a c d e)

def fibre (strict : Bool) (m X : Nat) (P : Nat → Bool) (a c d : Nat) :=
  (window strict m X a c d).filter (accept m a c d P)

def multiplicity (m X : Nat) (P : Nat → Bool) (a c d : Nat) :=
  (fibre false m X P a c d).length + (fibre true m X P a c d).length

variable {m X a c d e D J : Nat} {s : Bool} {P : Nat → Bool}

theorem raw_endpoints :
    e ∈ window s m X a c d ↔
      lo X (K m a c d-1) (shift m a d) < e ∧
      cut s a c < e ∧ e ≤ hi X (K m a c d-1) (shift m a d) := by
  simp only [window,List.mem_range',Nat.one_mul,width,first]
  constructor
  · rintro ⟨i,lt,eq⟩
    omega
  · intro h
    exact ⟨e-(max (lo X (K m a c d-1) (shift m a d)) (cut s a c) + 1),by omega,by omega⟩

theorem band_iff :
    lo X D J < e ∧ e ≤ hi X D J ↔ X/2 < D*e-J ∧ D*e-J ≤ X :=
  WindowFacts.band_iff (X:=X) (D:=D) (J:=J) (e:=e)

theorem cut_iff (ha : 0 < a) (hc : 0 < c) :
    cut s a c < e ↔ 2*a ≤ c*e ∧ (s = true → 2*a < c*e) := by
  rw [cut,Nat.div_lt_iff_lt_mul hc,Nat.mul_comm e c]
  cases s <;> simp <;> omega

theorem positive_base (h : 1 < K m a c d) : 0 < m ∧ 0 < a ∧ 0 < c ∧ 0 < d := by
  have t : 0 < m*a*c*d := Nat.lt_trans Nat.zero_lt_one h
  have mac := Nat.pos_of_mul_pos_right t
  have ma := Nat.pos_of_mul_pos_right mac
  exact ⟨Nat.pos_of_mul_pos_right ma,Nat.pos_of_mul_pos_left ma,
    Nat.pos_of_mul_pos_left mac,Nat.pos_of_mul_pos_left t⟩

theorem output_positive (h : 0 < out m a c d e) :
    1 < K m a c d ∧ 0 < m ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧ 0 < e := by
  unfold out at h
  have t : 0 < (K m a c d-1)*e := by omega
  have r := Nat.pos_of_mul_pos_right t
  have k : 1 < K m a c d := by omega
  obtain ⟨pm,pa,pc,pd⟩ := positive_base k
  exact ⟨k,pm,pa,pc,pd,Nat.pos_of_mul_pos_left t⟩

theorem window_iff :
    e ∈ window s m X a c d ↔
      X/2 < out m a c d e ∧ out m a c d e ≤ X ∧
      2*a ≤ c*e ∧ (s = true → 2*a < c*e) := by
  rw [raw_endpoints]
  constructor
  · rintro ⟨low,cx,up⟩
    have b := band_iff.mp ⟨low,up⟩
    obtain ⟨_,_,pa,pc,_,_⟩ := output_positive (m:=m) (a:=a) (c:=c) (d:=d) (e:=e)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) b.1)
    exact ⟨b.1,b.2,(cut_iff pa pc).mp cx⟩
  · rintro ⟨hl,hu,ord⟩
    obtain ⟨_,_,pa,pc,_,_⟩ := output_positive (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
    have b := (band_iff (D:=K m a c d-1) (J:=shift m a d) (X:=X) (e:=e)).mpr ⟨hl,hu⟩
    exact ⟨b.1,(cut_iff pa pc).mpr ord,b.2⟩

theorem out_add (h : e ∈ window s m X a c d) :
    out m a c d e + shift m a d = (K m a c d-1)*e := by
  have b := (window_iff.mp h).1
  unfold out at *
  omega

theorem mem_fibre :
    e ∈ fibre s m X P a c d ↔ (a,c,d,e) ∈ keys m X (Band.hi P X) ∧
      (s = true → 2*a < c*e) := by
  rw [fibre,List.mem_filter,window_iff,mem_keys]
  simp only [accept,Band.hi,Bool.and_eq_true,decide_eq_true_eq]
  change ((X/2 < out m a c d e ∧ out m a c d e ≤ X ∧
      2*a ≤ c*e ∧ (s = true → 2*a < c*e)) ∧
      ((Nat.Coprime a c ∧ Nat.Coprime e (a*d)) ∧ P (out m a c d e) = true)) ↔
    (IsCoordII m (out m a c d e) ⟨a,c,d,e⟩ ∧ out m a c d e ≤ X ∧
      P (out m a c d e) = true ∧ X/2 < out m a c d e) ∧ (s = true → 2*a < c*e)
  constructor
  · rintro ⟨⟨hl,hu,ord,st⟩,⟨ac,ead⟩,hp⟩
    have h := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
    obtain ⟨_,pm,pa,pc,pd,pe⟩ := output_positive h
    exact ⟨⟨⟨pm,h,pa,pc,pd,pe,ac,ead,ord,rfl⟩,hu,hp,hl⟩,st⟩
  · rintro ⟨⟨⟨_,_,_,_,_,_,ac,ead,ord,_⟩,hu,hp,hl⟩,st⟩
    exact ⟨⟨hl,hu,ord,st⟩,⟨ac,ead⟩,hp⟩

theorem fibre_nd (s : Bool) (m X : Nat) (P : Nat → Bool) (a c d : Nat) :
    (fibre s m X P a c d).Nodup :=
  (List.nodup_range' 1).sublist List.filter_sublist

theorem grid_cap (h : e ∈ fibre s m X P a c d) :
    e ≤ 10*X/(a*c*d) := by
  have key := (mem_fibre.mp h).1
  have mg : (a,c,d,e) ∈ grid X := (List.mem_filter.mp key).1
  simp only [grid,mem_cross,mem_pos] at mg
  exact mg.2.2.2.2

def strictKey (m : Nat) (k : Key) :=
  decide ((row m k).2.y < (row m k).2.z)

theorem strict_iff (h : (a,c,d,e) ∈ keys m X (Band.hi P X)) :
    strictKey m (a,c,d,e) = true ↔ 2*a < c*e := by
  have good : IsCoordII m (out m a c d e) ⟨a,c,d,e⟩ := (mem_keys.mp h).1
  obtain ⟨_,pn,_,pc,pd,_,_,_,ord,_⟩ := good
  have pos : 0 < out m a c d e*(d*c) := Nat.mul_pos pn (Nat.mul_pos pd pc)
  rw [strictKey,decide_eq_true_eq]
  change out m a c d e*(d*c*a) < out m a c d e*(d*c*(c*e-a)) ↔ 2*a < c*e
  rw [← Nat.mul_assoc _ (d*c) a,← Nat.mul_assoc _ (d*c) (c*e-a),Nat.mul_lt_mul_left pos]
  omega

/-- Number of rows with their fixed first three coordinates.
The filter is applied to the actual keys, before any relaxation. -/
def slice (m X : Nat) (P : Nat → Bool) (a c d : Nat) :=
  (keys m X (Band.hi P X)).filter fun k => decide (k.1=a ∧ k.2.1=c ∧ k.2.2.1=d)

def chosen (s : Bool) (m : Nat) (l : List Key) :=
  l.filter fun k => !s || strictKey m k

theorem mem_chosen {k : Key} {l : List Key} :
    k ∈ chosen s m l ↔ k ∈ l ∧ (s = true → strictKey m k = true) := by
  cases s <;> simp [chosen]

theorem slice_perm (s : Bool) (m X : Nat) (P : Nat → Bool) (a c d : Nat) :
    (chosen s m (slice m X P a c d)).Perm
      ((fibre s m X P a c d).map fun e => (a,c,d,e)) := by
  have nd : (keys m X (Band.hi P X)).Nodup := (grid_nd X).sublist List.filter_sublist
  have hs : (slice m X P a c d).Nodup := nd.sublist List.filter_sublist
  have nc : (chosen s m (slice m X P a c d)).Nodup := hs.sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup nc
    (ndmap (fibre_nd _ _ _ _ _ _ _) (by intros; simp_all))).mpr
  rintro ⟨a',c',d',e⟩
  rw [mem_chosen,slice,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨h,ea,ec,ed⟩,st⟩
    change a' = a at ea
    change c' = c at ec
    change d' = d at ed
    subst a' c' d'
    exact ⟨e,mem_fibre.mpr ⟨h,fun t => (strict_iff h).mp (st t)⟩,rfl⟩
  · rintro ⟨v,hv,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (show a = a' ∧ c = c' ∧ d = d' ∧ v = e by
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

theorem weighted_slice (m X : Nat) (P : Nat → Bool) (a c d : Nat) :
    weighted m (slice m X P a c d) = multiplicity m X P a c d := by
  rw [weighted_split,(slice_perm false m X P a c d).length_eq,
    (slice_perm true m X P a c d).length_eq,List.length_map,List.length_map]
  rfl

def grouped (s : Bool) (m X : Nat) (P : Nat → Bool) :=
  cross (pos (10*X)) fun a =>
  cross (pos (10*X/a)) fun c =>
  cross (pos (10*X/(a*c))) fun d =>
  fibre s m X P a c d

theorem grouped_perm (s : Bool) (m X : Nat) (P : Nat → Bool) :
    (chosen s m (keys m X (Band.hi P X))).Perm (grouped s m X P) := by
  have nk : (keys m X (Band.hi P X)).Nodup := (grid_nd _).sublist List.filter_sublist
  have nc : (chosen s m (keys m X (Band.hi P X))).Nodup := nk.sublist List.filter_sublist
  have ng : (grouped s m X P).Nodup :=
    ndcross (ndpos _) fun _ => ndcross (ndpos _) fun _ =>
      ndcross (ndpos _) fun _ => fibre_nd _ _ _ _ _ _ _
  apply (List.perm_ext_iff_of_nodup nc ng).mpr
  rintro ⟨a,c,d,e⟩
  rw [mem_chosen,grouped,mem_cross,mem_cross,mem_cross,mem_fibre]
  constructor
  · rintro ⟨h,st⟩
    have mg : (a,c,d,e) ∈ grid X := (List.mem_filter.mp h).1
    simp only [grid,mem_cross] at mg
    exact ⟨mg.1,mg.2.1,mg.2.2.1,h,fun t => (strict_iff h).mp (st t)⟩
  · rintro ⟨_,_,_,h,st⟩
    exact ⟨h,fun t => (strict_iff h).mpr (st t)⟩

def sum3 (X : Nat) (f : Nat → Nat → Nat → Nat) :=
  ((pos (10*X)).map fun a =>
    ((pos (10*X/a)).map fun c =>
      ((pos (10*X/(a*c))).map fun d => f a c d).sum).sum).sum

theorem length_grouped (s : Bool) (m X : Nat) (P : Nat → Bool) :
    (grouped s m X P).length =
      sum3 X (fun a c d => (fibre s m X P a c d).length) := by
  simp only [grouped,cross_sum,sum3]

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun i => f i+g i).sum = (l.map f).sum+(l.map g).sum :=
  WindowFacts.sum_map_add l f g

theorem sum3_add (X : Nat) (f g : Nat → Nat → Nat → Nat) :
    sum3 X (fun a c d => f a c d + g a c d) = sum3 X f + sum3 X g := by
  simp only [sum3,sum_map_add]

/-- The full band sum over ordered triples as an explicit three-fold
sum of two integer interval counts. No restriction on the input test. -/
theorem labelSum_eq (m X : Nat) (P : Nat → Bool) :
    Second.labelSum m X (Band.hi P X) = sum3 X (multiplicity m X P) := by
  change weighted m (keys m X (Band.hi P X)) =
    sum3 X (fun a c d => (fibre false m X P a c d).length +
      (fibre true m X P a c d).length)
  rw [weighted_split,(grouped_perm false m X P).length_eq,
    (grouped_perm true m X P).length_eq,length_grouped,length_grouped,sum3_add]

theorem solutions_eq (m X : Nat) (P : Nat → Bool) :
    Band.inc P (Second.F m) X = sum3 X (multiplicity m X P) :=
  (Second.sum_formula m X (Band.hi P X)).trans (labelSum_eq m X P)

theorem reduced_eq (m q r X : Nat) :
    Second.labelSum m X (Band.hi (Band.reduced m q r) X) =
      sum3 X (multiplicity m X (Band.reduced m q r)) :=
  labelSum_eq _ _ _

/-! The full progression before the ordering cut. -/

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

theorem width_bound (s : Bool) (m X a c d : Nat) :
    width s m X a c d ≤ span X (K m a c d-1) (shift m a d) := by
  unfold width span first
  omega

theorem fibre_le_span (s : Bool) (m X : Nat) (P : Nat → Bool) (a c d : Nat) :
    (fibre s m X P a c d).length ≤ span X (K m a c d-1) (shift m a d) := by
  have h : (fibre s m X P a c d).length ≤ (window s m X a c d).length :=
    List.length_filter_le _ _
  rw [window,List.length_range'] at h
  exact Nat.le_trans h (width_bound _ _ _ _ _ _)

theorem strict_interior (small : shift m a d ≤ X/2)
    (lo' : X/2 < out m a c d e) : 2*a < c*e := by
  have b : 2*shift m a d < (K m a c d-1)*e := by unfold out at lo'; omega
  have k := Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right e (Nat.sub_le (K m a c d) 1))
  apply Nat.lt_of_mul_lt_mul_left (a:=m*a*d)
  calc
    _ = 2*shift m a d := by unfold shift; grind
    _ < K m a c d*e := k
    _ = _ := by unfold K; grind

theorem window_interior (small : shift m a d ≤ X/2) (s : Bool) :
    window s m X a c d = full X (K m a c d-1) (shift m a d) := by
  by_cases k : 1 < K m a c d
  · have pos : 0 < K m a c d - 1 := by omega
    have bound := Nat.lt_mul_div_succ (X/2+shift m a d) pos
    have low : X/2 < out m a c d (lo X (K m a c d-1) (shift m a d)+1) := by
      unfold out lo
      omega
    have gt := strict_interior small low
    obtain ⟨_,pa,pc,_⟩ := positive_base k
    have hx := (cut_iff (s:=s) pa pc).mpr ⟨Nat.le_of_lt gt,fun _ => gt⟩
    unfold window width first full span
    rw [Nat.max_eq_left (show cut s a c ≤ lo X (K m a c d-1) (shift m a d) by omega)]
  · have z : K m a c d-1 = 0 := by omega
    simp [window,width,first,full,span,z,lo,hi]

theorem multiplicity_interior (small : shift m a d ≤ X/2) (P : Nat → Bool) :
    multiplicity m X P a c d =
      2 * Intervals.count (accept m a c d P)
        (lo X (K m a c d-1) (shift m a d)+1)
        (span X (K m a c d-1) (shift m a d)) := by
  rw [multiplicity,fibre,fibre,window_interior small,window_interior small,Nat.two_mul]
  rfl

theorem progression_step {i j : Nat} (h : i ∈ window s m X a c d) :
    out m a c d (i+j) = out m a c d i + (K m a c d-1)*j := by
  have e := out_add h
  unfold out at *
  rw [Nat.mul_add]
  have pos := (window_iff.mp h).1
  unfold out at pos
  omega

theorem progression_inj {i j : Nat} (h : i ∈ window s m X a c d)
    (g : j ∈ window s m X a c d) (eq : out m a c d i = out m a c d j) : i = j := by
  have k := (output_positive (Nat.lt_of_le_of_lt (Nat.zero_le _) (window_iff.mp h).1)).1
  exact Nat.mul_left_cancel (show 0 < K m a c d-1 by omega)
    ((out_add h).symm.trans ((congrArg (· + shift m a d) eq).trans (out_add g)))

/-- Exact rounding error, including odd X. -/
theorem span_error (pos : 0 < D) (X J : Nat) :
    2*D*span X D J ≤ X + 2*D ∧ X ≤ 2*D*span X D J + 2*D :=
  WindowFacts.span_error pos X J

/-! Explicit residue tests. The original predicate need agree with the
table only on the true interval; in particular, subtraction outside it
must not be interpreted as a modular operation. -/

def observed (m X a c d : Nat) (test : Nat → Bool) :=
  ((window false m X a c d).filter test).length +
  ((window true m X a c d).filter test).length

def mass (M : Nat) (ok : Nat → Bool) := Intervals.count (fun x => ok (x%M)) 0 M

theorem test_rounding {M : Nat} (hM : 0 < M) (ok : Nat → Bool)
    (s : Bool) (m X a c d : Nat) :
    let N := ((window s m X a c d).filter (fun x => ok (x%M))).length
    let H := width s m X a c d
    let R := mass M ok
    H/M*R ≤ N ∧ N ≤ (H/M+1)*R ∧ M*N ≤ H*R + M*R ∧ H*R ≤ M*N + M*R :=
  Intervals.residue_test M hM ok (first s m X a c d+1) (width s m X a c d)

theorem exact_rounding {M : Nat} (hM : 0 < M) (ok : Nat → Bool)
    (same : ∀ x ∈ window s m X a c d, accept m a c d P x = ok (x%M)) :
    let N := (fibre s m X P a c d).length
    let H := width s m X a c d
    let R := mass M ok
    H/M*R ≤ N ∧ N ≤ (H/M+1)*R ∧ M*N ≤ H*R + M*R ∧ H*R ≤ M*N + M*R := by
  dsimp only
  rw [fibre,List.filter_congr (q:=fun x => ok (x%M)) same]
  exact test_rounding hM ok s m X a c d

theorem gcd_mod_factor {u M : Nat} (d : u ∣ M) (x : Nat) :
    Nat.gcd u (x%M) = Nat.gcd u x :=
  WindowFacts.gcd_mod_factor d x

theorem reduced_mod {m q M : Nat} (hm : m ∣ M) (hq : q ∣ M) (r x : Nat) :
    Band.reduced m q r (x%M) = Band.reduced m q r x := by
  simp only [Band.reduced,Nat.mod_mod_of_dvd _ hq,Nat.Coprime,gcd_mod_factor hm]

def representative (M D J x : Nat) := (D*x+(J*M-J))%M

theorem representative_mod {M : Nat} (D J e : Nat) :
    representative M D J (e%M) = representative M D J e :=
  WindowFacts.representative_mod (M:=M) D J e

theorem representative_on {M : Nat} (hM : 0 < M) (h : e ∈ window s m X a c d) :
    representative M (K m a c d-1) (shift m a d) (e%M) = out m a c d e % M := by
  rw [representative_mod,representative,← out_add h,Nat.add_assoc,
    Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hM),Nat.add_mul_mod_self_right]

def reducedTable (m q r a c d M x : Nat) :=
  decide (Nat.Coprime a c ∧ Nat.Coprime x (a*d)) &&
    Band.reduced m q r (representative M (K m a c d-1) (shift m a d) x)

theorem reducedTable_on {M q : Nat} (hM : 0 < M)
    (hm : m ∣ M) (hq : q ∣ M) (had : a*d ∣ M) (r : Nat)
    (h : e ∈ window s m X a c d) :
    accept m a c d (Band.reduced m q r) e = reducedTable m q r a c d M (e%M) := by
  have eg : Nat.gcd (e%M) (a*d) = Nat.gcd e (a*d) := by
    rw [Nat.gcd_comm (e%M),gcd_mod_factor had,Nat.gcd_comm]
  simp only [accept,reducedTable,representative_on hM h,reduced_mod hm hq,Nat.Coprime,eg]

theorem reduced_rounding {M q : Nat} (hM : 0 < M)
    (hm : m ∣ M) (hq : q ∣ M) (had : a*d ∣ M) (r X : Nat) (s : Bool) :
    let N := (fibre s m X (Band.reduced m q r) a c d).length
    let H := width s m X a c d
    let R := mass M (reducedTable m q r a c d M)
    H/M*R ≤ N ∧ N ≤ (H/M+1)*R ∧ M*N ≤ H*R + M*R ∧ H*R ≤ M*N + M*R :=
  exact_rounding hM _ (fun _ h => reducedTable_on hM hm hq had r h)

/-! All estimates below are expressed without division, so they remain
meaningful when a table has zero mass. -/

def Close (A B E : Nat) := A ≤ B+E ∧ B ≤ A+E

theorem Close.scale {A B E : Nat} (h : Close A B E) (t : Nat) :
    Close (t*A) (t*B) (t*E) := by
  have u := Nat.mul_le_mul_left t h.1
  have v := Nat.mul_le_mul_left t h.2
  rw [Nat.mul_add] at u v
  exact ⟨u,v⟩

theorem Close.join {A B C E F : Nat} (h : Close A B E) (g : Close B C F) :
    Close A C (E+F) := by
  unfold Close at *
  omega

theorem Close.enlarge {A B E F : Nat} (h : Close A B E) (e : E ≤ F) :
    Close A B F := by unfold Close at *; omega

theorem Close.cancel {A B E t : Nat} (pos : 0 < t)
    (h : Close (t*A) (t*B) (t*E)) : Close A B E := by
  unfold Close at h
  rw [← Nat.mul_add,← Nat.mul_add] at h
  exact ⟨Nat.le_of_mul_le_mul_left h.1 pos,Nat.le_of_mul_le_mul_left h.2 pos⟩

/-- In the uncut window, |H-X/(2k)| ≤ 1+X/(2k(k-1)). -/
theorem length_error {k : Nat} (hk : 1 < k) (X J : Nat) :
    Close (2*k*(k-1)*span X (k-1) J) ((k-1)*X) (X+2*k*(k-1)) := by
  have base : Close (2*(k-1)*span X (k-1) J) X (2*(k-1)) :=
    span_error (by omega) X J
  have mul := base.scale k
  have e : k*X = (k-1)*X+X := by rw [← Nat.succ_mul,show (k-1).succ = k by omega]
  rw [e,show k*(2*(k-1)*span X (k-1) J) = 2*k*(k-1)*span X (k-1) J by grind,
    show k*(2*(k-1)) = 2*k*(k-1) by grind] at mul
  unfold Close at *
  omega

theorem width_interior (small : shift m a d ≤ X/2) (s : Bool) :
    width s m X a c d = span X (K m a c d-1) (shift m a d) := by
  have eq := congrArg List.length (window_interior (c:=c) small s)
  simpa only [window,full,List.length_range'] using eq

theorem width_error (big : 1 < K m a c d) (small : shift m a d ≤ X/2) (s : Bool) :
    let k := K m a c d
    Close (2*k*(k-1)*width s m X a c d) ((k-1)*X) (X+2*k*(k-1)) := by
  dsimp only
  rw [width_interior small]
  exact length_error big _ _

def loss (k M X : Nat) := X + 2*k*(k-1)*(M+1)

private theorem compose_error {k M N R H : Nat}
    (len : Close (2*k*(k-1)*H) ((k-1)*X) (X+2*k*(k-1)))
    (cnt : Close (M*N) (H*R) (M*R)) :
    Close (k*(k-1)*M*(2*N)) ((k-1)*X*R) (loss k M X*R) := by
  have h := cnt.scale (2*k*(k-1))
  have u := len.scale R
  rw [show 2*k*(k-1)*(H*R) = R*(2*k*(k-1)*H) by grind] at h
  have g := h.join u
  rw [show 2*k*(k-1)*(M*N) = k*(k-1)*M*(2*N) by grind,
    show R*((k-1)*X) = (k-1)*X*R by grind,
    show 2*k*(k-1)*(M*R)+R*(X+2*k*(k-1)) = loss k M X*R by unfold loss; grind] at g
  exact g

/-- For any finite table of period M, weighted count N and period
mass R, |N-XR/(kM)| ≤ (2+2/M+X/(k(k-1)M)) R. -/
theorem table_error {M : Nat} (hM : 0 < M) (ok : Nat → Bool)
    (big : 1 < K m a c d) (small : shift m a d ≤ X/2) :
    let k := K m a c d
    let R := mass M ok
    let N := observed m X a c d (fun x => ok (x%M))
    Close (k*(k-1)*M*N) ((k-1)*X*R) (loss k M X*R) := by
  dsimp only
  have cnt := (test_rounding hM ok false m X a c d).2.2
  have e : window true m X a c d = window false m X a c d := by
    rw [window_interior small,window_interior small]
  rw [observed,e,← Nat.two_mul]
  exact compose_error (width_error big small false) cnt

theorem observed_eq {M : Nat} {ok : Nat → Bool}
    (same : ∀ x ∈ window false m X a c d, accept m a c d P x = ok (x%M)) :
    multiplicity m X P a c d = observed m X a c d (fun x => ok (x%M)) := by
  have st : ∀ x ∈ window true m X a c d, accept m a c d P x = ok (x%M) := by
    intro x hx
    obtain ⟨l,h,w,_⟩ := window_iff.mp hx
    exact same x (window_iff.mpr ⟨l,h,w,by simp⟩)
  unfold multiplicity fibre observed
  rw [List.filter_congr (q:=fun x => ok (x%M)) same,
    List.filter_congr (q:=fun x => ok (x%M)) st]

theorem reduced_error {M q : Nat} (hM : 0 < M) (hm : m ∣ M) (hq : q ∣ M)
    (had : a*d ∣ M) (r : Nat) (big : 1 < K m a c d) (small : shift m a d ≤ X/2) :
    let k := K m a c d
    let R := mass M (reducedTable m q r a c d M)
    let N := multiplicity m X (Band.reduced m q r) a c d
    Close (k*(k-1)*M*N) ((k-1)*X*R) (loss k M X*R) := by
  dsimp only
  rw [observed_eq (M:=M) (ok:=reducedTable m q r a c d M)
    (fun _ h => reducedTable_on hM hm hq had r h)]
  exact table_error hM _ big small

/-! Uniform relative error when the period is short in the e direction
and the coefficient is separated from 1 by a growing parameter. -/

theorem loss_small {k M T : Nat} (sep : T ≤ k-1) (room : 2*T*k*(M+1) ≤ X) :
    T*loss k M X ≤ (k-1)*(2*X) := by
  calc
    _ = T*X+(k-1)*(2*T*k*(M+1)) := by unfold loss; grind
    _ ≤ (k-1)*X+(k-1)*X :=
      Nat.add_le_add (Nat.mul_le_mul_right _ sep) (Nat.mul_le_mul_left _ room)
    _ = _ := by grind

theorem relative_error {k M T N R : Nat} (big : 1 < k)
    (sep : T ≤ k-1) (room : 2*T*k*(M+1) ≤ X)
    (h : Close (k*(k-1)*M*N) ((k-1)*X*R) (loss k M X*R)) :
    Close (T*k*M*N) (T*X*R) (2*X*R) := by
  have g := h.scale T
  have b := Nat.mul_le_mul_right R (loss_small sep room)
  rw [Nat.mul_assoc T,Nat.mul_assoc (k-1)] at b
  have e := g.enlarge b
  rw [show T*(k*(k-1)*M*N) = (k-1)*(T*k*M*N) by grind,
      show T*((k-1)*X*R) = (k-1)*(T*X*R) by grind] at e
  exact Close.cancel (by omega : 0 < k-1) e

def Interior (m X a c d M T : Nat) : Prop :=
  shift m a d ≤ X/2 ∧ T ≤ K m a c d-1 ∧ 2*T*K m a c d*(M+1) ≤ X

theorem table_relative {M T : Nat} (hM : 0 < M) (hT : 0 < T)
    (ok : Nat → Bool) (h : Interior m X a c d M T) :
    let R := mass M ok
    let N := observed m X a c d (fun x => ok (x%M))
    Close (T*K m a c d*M*N) (T*X*R) (2*X*R) := by
  obtain ⟨small,sep,room⟩ := h
  have big : 1 < K m a c d := by omega
  exact relative_error big sep room (table_error hM ok big small)

theorem reduced_relative {M T q : Nat} (hM : 0 < M) (hT : 0 < T)
    (hm : m ∣ M) (hq : q ∣ M) (had : a*d ∣ M) (r : Nat)
    (h : Interior m X a c d M T) :
    let R := mass M (reducedTable m q r a c d M)
    let N := multiplicity m X (Band.reduced m q r) a c d
    Close (T*K m a c d*M*N) (T*X*R) (2*X*R) := by
  obtain ⟨small,sep,room⟩ := h
  have big : 1 < K m a c d := by omega
  exact relative_error big sep room (reduced_error hM hm hq had r big small)

/-- The full congruence-and-coprimality predicate has a concrete period,
which can grow with a and d. This statement never treats it as fixed. -/
theorem canonical_error {q : Nat} (hq : 0 < q) (r : Nat)
    (big : 1 < K m a c d) (small : shift m a d ≤ X/2) :
    let M := m*q*(a*d)
    let k := K m a c d
    let R := mass M (reducedTable m q r a c d M)
    let N := multiplicity m X (Band.reduced m q r) a c d
    Close (k*(k-1)*M*N) ((k-1)*X*R) (loss k M X*R) := by
  obtain ⟨pm,pa,_,pd⟩ := positive_base big
  exact reduced_error (Nat.mul_pos (Nat.mul_pos pm hq) (Nat.mul_pos pa pd))
    (Nat.dvd_trans (Nat.dvd_mul_right m q) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (Nat.dvd_mul_left q m) (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_left _ _) r big small

/-! Boundary, parity, diagonal and residue checks. -/
example : window false 1 0 1 2 1 = [] := by decide
example : window false 1 10 1 1 1 = [] := by decide
example : window true 0 15 3 5 1 = [] := by decide
example : window false 7 6 1 2 1 = [1] := by decide
example : window true 7 6 1 2 1 = [] := by decide
example : multiplicity 7 6 (fun _ => true) 1 2 1 = 1 := by decide
example : window true 1 1 2 1 1 = [5] := by decide
example : multiplicity 1 1 (fun _ => true) 2 1 1 = 2 := by decide
example : window false 1 6 1 2 1 = [5,6,7] := by decide
example : window true 1 9 1 2 1 = [6,7,8,9,10] := by decide
example : fibre true 1 9 (Band.reduced 1 3 2) 1 2 1 = [6,9] := by decide
example : multiplicity 1 9 (Band.reduced 1 3 2) 1 2 1 = 4 := by decide
example : mass 3 (reducedTable 1 3 2 1 2 1 3) = 1 := by decide
example : fibre false 4 8 (Band.reduced 4 1 0) 1 1 1 = [3] := by decide
example : fibre false 4 8 (fun _ => true) 1 1 1 = [3,4] := by decide

/-! Dependency report for every public theorem. -/
#print axioms raw_endpoints
#print axioms band_iff
#print axioms cut_iff
#print axioms positive_base
#print axioms output_positive
#print axioms window_iff
#print axioms out_add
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
#print axioms width_bound
#print axioms fibre_le_span
#print axioms strict_interior
#print axioms window_interior
#print axioms multiplicity_interior
#print axioms progression_step
#print axioms progression_inj
#print axioms span_error
#print axioms test_rounding
#print axioms exact_rounding
#print axioms gcd_mod_factor
#print axioms reduced_mod
#print axioms representative_mod
#print axioms representative_on
#print axioms reducedTable_on
#print axioms reduced_rounding
#print axioms Close.scale
#print axioms Close.join
#print axioms Close.enlarge
#print axioms Close.cancel
#print axioms length_error
#print axioms width_interior
#print axioms width_error
#print axioms table_error
#print axioms observed_eq
#print axioms reduced_error
#print axioms loss_small
#print axioms relative_error
#print axioms table_relative
#print axioms reduced_relative
#print axioms canonical_error

end Egyptian.SecondWindow
