import Marks

/-! Joint centered moments on a finite product of uniform lists.
Multiplicity in a list represents mass, including after taking images.
Splits label positions, so repeated coordinate names are allowed. -/

set_option autoImplicit false
set_option warningAsError true
namespace Egyptian.MomentWords
open MeanDensity Egyptian.Marks

variable {A B ι : Type}

def total (xs : List A) (f : A → Rat) : Rat :=
  (xs.map f).sum

def avg (xs : List A) (f : A → Rat) : Rat := total xs f / xs.length

@[simp] theorem total_nil (f : A → Rat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : A) (xs : List A) (f : A → Rat) :
    total (x::xs) f = f x + total xs f := rfl

theorem total_eq (xs : List A) {f g : A → Rat} (h : ∀ x ∈ xs, f x=g x) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_map (xs : List A) (f : A → B) (g : B → Rat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total,Function.comp_def]

theorem total_append (xs ys : List A) (f : A → Rat) :
    total (xs++ys) f = total xs f + total ys f := by simp [total,List.sum_append]

theorem total_flat (xs : List A) (ys : A → List B) (f : B → Rat) :
    total (xs.flatMap ys) f = total xs (fun x => total (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,total_append,ih,total_cons]

theorem total_add (xs : List A) (f g : A → Rat) :
    total xs (fun x => f x+g x) = total xs f + total xs g := by
  induction xs <;> simp only [total_cons,total_nil] <;> grind

theorem total_mul (xs : List A) (c : Rat) (f : A → Rat) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs <;> simp only [total_cons,total_nil] <;> grind

theorem total_const (xs : List A) (c : Rat) :
    total xs (fun _ => c) = (xs.length : Rat)*c := by
  induction xs <;> simp only [total_cons,total_nil,List.length_cons,List.length_nil,
    Rat.natCast_add,Rat.natCast_ofNat] <;> grind

theorem avg_map (xs : List A) (f : A → B) (g : B → Rat) :
    avg (xs.map f) g = avg xs (fun x => g (f x)) := by
  rw [avg,List.length_map,total_map,avg]

theorem avg_const {xs : List A} (hp : 0 < xs.length) (c : Rat) :
    avg xs (fun _ => c) = c := by
  rw [avg,total_const]
  have h := Rat.natCast_pos.mpr hp
  grind

theorem avg_add (xs : List A) (f g : A → Rat) :
    avg xs (fun x => f x+g x) = avg xs f + avg xs g := by
  unfold avg
  rw [total_add]
  grind

theorem avg_mul (xs : List A) (c : Rat) (f : A → Rat) :
    avg xs (fun x => c*f x) = c*avg xs f := by
  unfold avg
  rw [total_mul]
  grind

theorem avg_rmul (xs : List A) (f : A → Rat) (c : Rat) :
    avg xs (fun x => f x*c) = avg xs f*c := by
  rw [show (fun x => f x*c) = (fun x => c*f x) from funext fun _ => by grind,avg_mul]
  grind

theorem avg_total (xs : List A) (ys : List B) (f : A → B → Rat) :
    avg xs (fun x => total ys (f x)) = total ys (fun y => avg xs (fun x => f x y)) := by
  induction ys with
  | nil => simp [avg,total_const]; grind
  | cons a l ih => simp only [total_cons,avg_add,ih]

/-- A site is a finite law for one prime, already centered coordinatewise. -/
structure Site (ι : Type) where
  sample : List (ι → Rat)
  pos : 0 < sample.length
  center : ∀ i, avg sample (fun x => x i) = 0
  rate : Rat
  rate_nonneg : 0 ≤ rate
  bounded : ∀ x ∈ sample, ∀ i, (x i).abs ≤ 1
  first_abs : ∀ i, avg sample (fun x => (x i).abs) ≤ rate

def cross (xs ys : List (ι → Rat)) : List (ι → Rat) :=
  xs.flatMap (fun x => ys.map (fun y i => x i+y i))

theorem len_cross (xs ys : List (ι → Rat)) :
    (cross xs ys).length = xs.length*ys.length := by
  unfold cross
  induction xs with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem avg_cross (xs ys : List (ι → Rat)) (f : (ι → Rat) → Rat)
    (hx : 0<xs.length) (hy : 0<ys.length) :
    avg (cross xs ys) f = avg xs (fun x => avg ys (fun y => f (fun i => x i+y i))) := by
  rw [avg,len_cross,cross,total_flat,Rat.natCast_mul]
  simp only [total_map]
  let g := fun x : ι → Rat => total ys (fun y => f (fun i => x i+y i))
  have e : (fun x => avg ys (fun y => f (fun i => x i+y i))) =
      (fun x => g x * (ys.length : Rat)⁻¹) := by
    funext x
    change g x / (ys.length : Rat) = _
    grind
  rw [e,avg_rmul,avg]
  have a := Rat.natCast_pos.mpr hx
  have b := Rat.natCast_pos.mpr hy
  change total xs g / ((xs.length : Rat) * ys.length) = _
  grind

def draws : List (Site ι) → List (ι → Rat)
  | [] => [fun _ => 0]
  | s::ss => cross s.sample (draws ss)

theorem draws_pos (ss : List (Site ι)) : 0 < (draws ss).length := by
  induction ss with
  | nil => exact Nat.zero_lt_one
  | cons s ss ih => rw [draws,len_cross]; exact Nat.mul_pos s.pos ih

/-- Each binary split records which positions are assigned to the first
prime and which are left to later primes. No deduplication of equal words. -/
def splits : List ι → List (List ι × List ι)
  | [] => [([],[])]
  | i::w => (splits w).map (fun t => (i::t.1,t.2)) ++
      (splits w).map (fun t => (t.1,i::t.2))

theorem splits_length {w : List ι} {t : List ι × List ι} (h : t ∈ splits w) :
    t.1.length + t.2.length = w.length := by
  induction w generalizing t with
  | nil => simp [splits] at h; subst t; rfl
  | cons i w ih =>
    simp only [splits,List.mem_append,List.mem_map] at h
    rcases h with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;> have := ih ha <;> simp only [List.length_cons] <;> omega

def mon (x : ι → Rat) : List ι → Rat
  | [] => 1
  | i::w => x i * mon x w

def moment (xs : List (ι → Rat)) (w : List ι) : Rat := avg xs (fun x => mon x w)

theorem mon_add (x y : ι → Rat) (w : List ι) :
    mon (fun i => x i+y i) w =
      total (splits w) (fun t => mon x t.1 * mon y t.2) := by
  induction w with
  | nil => simp [splits,mon]; grind
  | cons i w ih =>
    rw [mon,ih,splits,total_append,total_map,total_map]
    simp only [mon]
    rw [Rat.add_mul,←total_mul,←total_mul,←total_add,←total_add]
    exact total_eq _ (fun _ _ => by grind)

theorem moment_cross (xs ys : List (ι → Rat)) (hx : 0<xs.length) (hy : 0<ys.length)
    (w : List ι) :
    moment (cross xs ys) w =
      total (splits w) (fun t => moment xs t.1 * moment ys t.2) := by
  rw [moment,avg_cross _ _ _ hx hy]
  simp only [mon_add,avg_total,avg_mul,avg_rmul,moment]

abbrev Block (ι : Type) := Site ι × List ι

/-- The full list of assignments, with multiplicities. With no sites
there is exactly one assignment of the empty word and no other assignment. -/
def allocations : List (Site ι) → List ι → List (List (Block ι))
  | [], [] => [[]]
  | [], _::_ => []
  | s::ss, w => (splits w).flatMap fun t =>
      (allocations ss t.2).map (fun a => (s,t.1)::a)

def weight : List (Block ι) → Rat
  | [] => 1
  | (s,t)::a => moment s.sample t * weight a

theorem expansion (ss : List (Site ι)) (w : List ι) :
    moment (draws ss) w = total (allocations ss w) weight := by
  induction ss generalizing w with
  | nil =>
    cases w <;> simp [draws,moment,avg,total,allocations,weight,mon] <;> grind
  | cons s ss ih =>
    rw [draws,moment_cross _ _ s.pos (draws_pos ss),allocations,total_flat]
    apply total_eq
    intro t _
    rw [ih,total_map,← total_mul]
    rfl

def degree : List (Block ι) → Nat
  | [] => 0
  | (_,t)::a => t.length + degree a

theorem allocated_degree {ss : List (Site ι)} {w : List ι} {a : List (Block ι)}
    (ha : a ∈ allocations ss w) : degree a = w.length := by
  induction ss generalizing w a with
  | nil =>
    cases w with
    | nil => simp [allocations] at ha; subst a; rfl
    | cons => simp [allocations] at ha
  | cons s ss ih =>
    rw [allocations] at ha
    obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp m
    rw [degree,ih hb,splits_length ht]

/-- No singleton, including when repeated coordinate names were split. -/
def survives (a : List (Block ι)) : Prop := ∀ b ∈ a, b.2.length ≠ 1

theorem singleton_zero {a : List (Block ι)} (h : ¬survives a) : weight a=0 := by
  induction a with
  | nil => exact False.elim (h (by simp [survives]))
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    rw [weight]
    by_cases ha : survives a
    · have ht : t.length=1 := by
        by_cases e : t.length=1
        · exact e
        · exact False.elim (h (by
            intro b hb
            rcases List.mem_cons.mp hb with rfl|g
            · exact e
            · exact ha _ g))
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ht
      simp [moment,mon,s.center]
    · rw [ih ha]; grind

def used : List (Block ι) → Nat
  | [] => 0
  | (_,t)::a => (if t.length=0 then 0 else 1) + used a

def paired (a : List (Block ι)) : Prop := ∀ b ∈ a, b.2=[] ∨ b.2.length=2

theorem multiplicities {a : List (Block ι)} (h : survives a) :
    2*used a ≤ degree a ∧ (paired a ↔ 2*used a = degree a) := by
  induction a with
  | nil => simp [degree,used,paired]
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    have g : t.length ≠ 1 := h _ List.mem_cons_self
    have j := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [degree,used]
    have eq : paired ((s,t)::a) ↔ (t=[] ∨ t.length=2) ∧ paired a := by
      simp [paired]
    rw [eq,j.2]
    by_cases e : t=[]
    · simp [e]; omega
    · have pos : 0<t.length := by cases t <;> simp_all
      simp [e, Nat.ne_of_gt pos]
      omega

def cov (s : Site ι) (i j : ι) : Rat := avg s.sample (fun x => x i * x j)

/-- Product of pair covariances on a pairing, with empty blocks omitted. -/
def pairs : List (Block ι) → Rat
  | [] => 1
  | (_,[])::a => pairs a
  | (s,[i,j])::a => cov s i j * pairs a
  | _::_ => 0

theorem pair_product {a : List (Block ι)} (h : paired a) : weight a = pairs a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    rw [weight,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have g : t=[] ∨ t.length=2 := h _ List.mem_cons_self
    rcases g with rfl|ht
    · simp only [pairs,moment,mon,avg_const s.pos]
      grind
    · obtain ⟨i,j,rfl⟩ : ∃ i j, t=[i,j] := by
        cases t with
        | nil => contradiction
        | cons i t =>
          have h1 : t.length=1 := by simpa using ht
          obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp h1
          exact ⟨i,j,rfl⟩
      simp [moment,mon,pairs,cov]

open Classical in
noncomputable def keep (xs : List A) (P : A → Prop) : List A :=
  xs.filter fun x => decide (P x)

theorem mem_keep {xs : List A} {P : A → Prop} {x : A} :
    x ∈ keep xs P ↔ x∈xs ∧ P x := by simp [keep]

theorem keep_total (xs : List A) (P : A → Prop) (f : A → Rat)
    [DecidablePred P] :
    total (keep xs P) f = total xs (fun a => if P a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : P a <;> simp [keep,h] at ih ⊢ <;> grind

noncomputable def pairPart (ss : List (Site ι)) (w : List ι) : Rat :=
  total (keep (allocations ss w) paired) pairs

noncomputable def rest (ss : List (Site ι)) (w : List ι) : List (List (Block ι)) :=
  keep (allocations ss w) (fun a => survives a ∧ 2*used a < w.length)

/-- Exact pairing term and remainder. In the remainder the number of
distinct occupied sites is strictly less than half the order. -/
theorem pairing_expansion (ss : List (Site ι)) (w : List ι) :
    moment (draws ss) w = pairPart ss w + total (rest ss w) weight := by
  classical
  rw [expansion,pairPart,rest,keep_total,keep_total,← total_add]
  apply total_eq
  intro a ha
  have d := allocated_degree ha
  by_cases h : survives a
  · obtain ⟨b,e⟩ := multiplicities h
    by_cases g : paired a
    · have eq := pair_product g
      have le := e.mp g
      have j : ¬(survives a ∧ 2*used a < w.length) := by omega
      simp only [g,ite_true,j,ite_false,eq]; grind
    · have s : 2*used a < w.length := by have := mt e.mpr g; omega
      simp [g,h,s]; grind
  · have g : ¬ paired a := by
      intro r
      apply h
      intro b hb
      rcases r b hb with x|x <;> simp [x]
    simp [h,g,singleton_zero h]
    grind

theorem abs_le {x y : Rat} (l : -y ≤ x) (r : x ≤ y) : x.abs ≤ y := by
  unfold Rat.abs
  split <;> grind

theorem abs_mul (x y : Rat) : (x*y).abs = x.abs * y.abs := by
  rcases (Rat.le_total (a:=0) (b:=x)) with hx|hx <;> rcases (Rat.le_total (a:=0) (b:=y)) with hy|hy
  · rw [Rat.abs_of_nonneg hx,Rat.abs_of_nonneg hy,Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have h := Rat.mul_le_mul_of_nonneg_left hy hx
    rw [Rat.abs_of_nonneg hx,Rat.abs_of_nonpos hy,Rat.abs_of_nonpos (by grind : x*y ≤ 0)]
    grind
  · have h := Rat.mul_le_mul_of_nonneg_right hx hy
    rw [Rat.abs_of_nonpos hx,Rat.abs_of_nonneg hy,Rat.abs_of_nonpos (by grind : x*y ≤ 0)]
    grind
  · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    rw [Rat.abs_of_nonpos hx,Rat.abs_of_nonpos hy,Rat.abs_of_nonneg (by grind : 0 ≤ x*y)]
    grind

theorem abs_add (x y : Rat) : (x+y).abs ≤ x.abs + y.abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

theorem total_bound (xs : List A) (f g : A → Rat)
    (h : ∀ x ∈ xs, (f x).abs ≤ g x) : (total xs f).abs ≤ total xs g := by
  induction xs with
  | nil => simp [Rat.abs]
  | cons x xs ih =>
    rw [total_cons,total_cons]
    apply Rat.le_trans (abs_add _ _)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have a := h x List.mem_cons_self
    grind

theorem avg_bound {xs : List A} (hp : 0<xs.length) (f g : A → Rat)
    (h : ∀ x ∈ xs, (f x).abs ≤ g x) : (avg xs f).abs ≤ avg xs g := by
  have p := Rat.natCast_pos.mpr hp
  apply Rat.le_of_mul_le_mul_right _ p
  have ne : (xs.length : Rat) ≠ 0 := by grind
  have e : (avg xs f).abs * (xs.length : Rat) = (total xs f).abs := by
    have m := abs_mul (avg xs f) (xs.length : Rat)
    rw [Rat.abs_of_nonneg (Rat.le_of_lt p),avg,Rat.div_mul_cancel ne] at m
    exact m.symm
  rw [e,avg,Rat.div_mul_cancel ne]
  exact total_bound xs f g h

theorem mon_small (s : Site ι) {x : ι → Rat} (hx : x∈s.sample) (w : List ι) :
    (mon x w).abs ≤ 1 := by
  induction w with
  | nil => rw [mon,Rat.abs_of_nonneg (by decide : (0:Rat)≤1)]; grind
  | cons i w ih =>
    rw [mon,abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ih Rat.abs_nonneg)
      (by rw [Rat.mul_one]; exact s.bounded _ hx i)

theorem local_bound (s : Site ι) (t : List ι) (ne : t≠[]) :
    (moment s.sample t).abs ≤ s.rate := by
  cases t with
  | nil => contradiction
  | cons i w =>
    refine Rat.le_trans (avg_bound s.pos _ _ ?_) (s.first_abs i)
    intro x hx
    rw [mon,abs_mul]
    have h := Rat.mul_le_mul_of_nonneg_left (mon_small s hx w) (Rat.abs_nonneg (x:=x i))
    rwa [Rat.mul_one] at h

def cost : List (Block ι) → Rat
  | [] => 1
  | (s,t)::a => (if t.length=0 then 1 else s.rate) * cost a

theorem weight_bound (a : List (Block ι)) : (weight a).abs ≤ cost a := by
  induction a with
  | nil => rw [weight,cost,Rat.abs_of_nonneg (by decide : (0:Rat)≤1)]; grind
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    rw [weight,cost,abs_mul]
    have k : (moment s.sample t).abs ≤ if t.length=0 then 1 else s.rate := by
      cases t with
      | nil => simp [moment,mon,avg_const s.pos,Rat.abs]; split <;> grind
      | cons i t => simpa using local_bound s (i::t) (by simp)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ih Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_right k (Rat.le_trans Rat.abs_nonneg ih))

theorem pairing_error (ss : List (Site ι)) (w : List ι) :
    (moment (draws ss) w - pairPart ss w).abs ≤ total (rest ss w) cost := by
  rw [pairing_expansion]
  have h := total_bound (rest ss w) weight cost (fun x _ => weight_bound x)
  rwa [show pairPart ss w + total (rest ss w) weight - pairPart ss w =
    total (rest ss w) weight by grind]

/-! Turning explicit counts into a centered site. -/
noncomputable section
open Classical

variable {S : A → Prop} {p M D : Nat} {E : ι → A → Prop} {m : ι → Nat}

def rows (h : Count S M) : List A := Classical.choose h

theorem rows_spec (h : Count S M) :
    (rows h).Nodup ∧ (∀ x, x ∈ rows h ↔ S x) ∧ (rows h).length = M :=
  Classical.choose_spec h

def flag (P : Prop) : Rat := if P then 1 else 0

theorem indicator_count (h : Count S M) {P : A → Prop} {k : Nat}
    (g : Count P k) (inc : ∀ x, P x → S x) :
    avg (rows h) (fun x => flag (P x)) = (k : Rat)/M := by
  obtain ⟨nd,mem,len⟩ := rows_spec h
  have c : Count P (keep (rows h) P).length := by
    refine ⟨_,nd.filter _,?_,rfl⟩
    intro x
    rw [List.mem_filter,decide_eq_true_eq,mem]
    exact ⟨And.right,fun t => ⟨inc _ t,t⟩⟩
  have z := keep_total (rows h) P (fun _ => 1)
  rw [total_const,c.unique g,Rat.mul_one] at z
  rw [avg,len]
  exact congrArg (fun a : Rat => a / M) z.symm

theorem avg_mono {xs : List A} (hp : 0<xs.length) (f g : A → Rat)
    (h : ∀ x ∈ xs, f x ≤ g x) : avg xs f ≤ avg xs g := by
  have p := Rat.natCast_pos.mpr hp
  have ne : (xs.length : Rat) ≠ 0 := by grind
  apply Rat.le_of_mul_le_mul_right _ p
  rw [avg,avg,Rat.div_mul_cancel ne,Rat.div_mul_cancel ne]
  clear hp p ne
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [total_cons,total_cons]
    grind

def freq (xs : List A) (P : A → Prop) := avg xs (fun x => flag (P x))

theorem frequency {xs : List A} (hp : 0<xs.length) (P : A → Prop) :
    0 ≤ freq xs P ∧ freq xs P ≤ 1 := by
  unfold freq
  constructor
  · rw [← avg_const hp 0]
    apply avg_mono hp
    intro x _
    unfold flag
    split <;> grind
  · rw [← avg_const hp 1]
    apply avg_mono hp
    intro x _
    unfold flag
    split <;> grind

def vector (xs : List A) (E : ι → A → Prop) (x : A) (i : ι) : Rat :=
  flag (E i x) - freq xs (E i)

theorem avg_sub (xs : List A) (f g : A → Rat) :
    avg xs (fun x => f x-g x) = avg xs f - avg xs g := by
  have e : (fun x => f x-g x) = (fun x => f x + (-1)*g x) := funext fun _ => by grind
  rw [e,avg_add,avg_mul]
  grind

def fromEvents (xs : List A) (E : ι → A → Prop) (r : Rat) (hp : 0<xs.length)
    (hr : 0≤r) (h : ∀ i, 2*freq xs (E i) ≤ r) : Site ι where
  sample := xs.map (vector xs E)
  pos := by rwa [List.length_map]
  center := by
    intro i
    rw [avg_map]
    simp only [vector,avg_sub,avg_const hp,freq]
    grind
  rate := r
  rate_nonneg := hr
  bounded := by
    intro x hx i
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,u⟩ := frequency hp (E i)
    apply abs_le <;> unfold vector flag <;> split <;> grind
  first_abs := by
    intro i
    rw [avg_map]
    let f := fun a => flag (E i a)+freq xs (E i)
    refine Rat.le_trans (avg_mono hp _ f ?_) ?_
    · intro x _
      have lo := (frequency hp (E i)).1
      apply abs_le <;> unfold f vector flag <;> split <;> grind
    · unfold f
      rw [avg_add,avg_const hp]
      have t := h i
      unfold freq at *
      grind

theorem event_cov (xs : List A) (E : ι → A → Prop) (r : Rat) (hp : 0<xs.length)
    (hr : 0≤r) (h : ∀ i, 2*freq xs (E i) ≤ r) (i j : ι) :
    cov (fromEvents xs E r hp hr h) i j =
      freq xs (fun x => E i x ∧ E j x) - freq xs (E i)*freq xs (E j) := by
  unfold cov
  simp only [fromEvents,avg_map]
  have e : (fun x => vector xs E x i * vector xs E x j) =
      (fun x => flag (E i x ∧ E j x) - flag (E i x) * freq xs (E j) -
        freq xs (E i) * flag (E j x) + freq xs (E i)*freq xs (E j)) := by
    funext x
    unfold vector flag
    split <;> split <;> split <;> grind
  rw [e,avg_add,avg_sub,avg_sub,avg_mul,avg_rmul,avg_const hp]
  unfold freq
  grind

theorem freq_scaled (p M k : Nat) (hp : 0<p) (hm : 0<M)
    (h : p*k ≤ 4*M) : 2*((k : Rat)/M) ≤ 8/p := by
  have a := Rat.natCast_pos.mpr hp
  have b := Rat.natCast_pos.mpr hm
  have c := Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at c
  apply Rat.le_of_mul_le_mul_right _ a
  apply Rat.le_of_mul_le_mul_right _ b
  rw [Rat.div_mul_cancel (by grind : (p:Rat)≠0),
    show 2*((k:Rat)/M)*p*M=2*(p*k : Rat) by grind]
  grind

theorem rate_pos (p : Nat) (hp : 0<p) : 0 ≤ (8:Rat)/p := by
  have a := Rat.natCast_pos.mpr hp
  apply Rat.le_of_mul_le_mul_right _ a
  rw [Rat.div_mul_cancel (by grind : (p:Rat)≠0)]
  grind

theorem regular_freq (H : Regular p M D S E m) (hp : 0<p) (hd : 0<D) (i : ι) :
    2*freq (rows H.population) (E i) ≤ (8:Rat)/p := by
  unfold freq
  rw [indicator_count H.population (H.single i) (H.inside i)]
  exact freq_scaled _ _ _ hp (H.positive hp hd) (H.mean i).2.2

/-- For the actual Marks tables, each occupied prime costs at most 8/p
in absolute mixed moment, in all positive orders. -/
def regularSite (H : Regular p M D S E m) (hp : 0<p) (hd : 0<D) : Site ι :=
  fromEvents (rows H.population) E (8/p)
    (by rw [(rows_spec _).2.2]; exact H.positive hp hd)
    (rate_pos p hp) (regular_freq H hp hd)

theorem regular_moment (H : Regular p M D S E m) (hp : 0<p) (hd : 0<D)
    {t : List ι} (ne : t≠[]) :
    (moment (regularSite H hp hd).sample t).abs ≤ 8/(p : Rat) :=
  local_bound _ t ne

theorem cov_scale (u v k : Nat) (p M : Nat) (hp : 0<p) (hm : 0<M)
    (δ : Rat) :
    ((k:Rat)/M - ((u:Rat)/M)*((v:Rat)/M) - δ/p) *
      ((p:Rat)*p*(M*M)) =
    (p:Rat)*(p*k)*M - ((p:Rat)*u*(p*v) + δ*p*M*M) := by
  have a := Rat.natCast_pos.mpr hp
  have b := Rat.natCast_pos.mpr hm
  grind

theorem regular_cov [DecidableEq ι] (H : Regular p M D S E m) (hp : 0<p) (hd : 0<D)
    (i j : ι) :
    (cov (regularSite H hp hd) i j - (if i=j then 1 else 0)/(p:Rat)).abs ≤
      22/((p:Rat)*p) := by
  obtain ⟨k,hk,le,ge⟩ := H.covariance i j
  have av := indicator_count H.population hk (fun x hx => H.inside i x hx.1)
  unfold regularSite
  rw [event_cov]
  unfold freq
  rw [av,indicator_count _ (H.single i) (H.inside i),indicator_count _ (H.single j) (H.inside j)]
  have hm := H.positive hp hd
  have a := Rat.natCast_pos.mpr hp
  have b := Rat.natCast_pos.mpr hm
  have a2 := Rat.mul_pos a a
  have c := Rat.mul_pos a2 (Rat.mul_pos b b)
  have x := Rat.natCast_le_natCast.mpr le
  have y := Rat.natCast_le_natCast.mpr ge
  have l : 22/((p:Rat)*p)*((p:Rat)*p*(M*M)) = 22*(M*M : Rat) := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (by grind : (p:Rat)*p ≠ 0)]
  apply abs_le
  · apply Rat.le_of_mul_le_mul_right _ c
    rw [cov_scale _ _ _ _ _ hp hm]
    rw [Rat.neg_mul,l]
    by_cases h : i=j <;> simp [h,Rat.natCast_mul,Rat.natCast_add] at y ⊢ <;> grind
  · apply Rat.le_of_mul_le_mul_right _ c
    rw [cov_scale _ _ _ _ _ hp hm,l]
    by_cases h : i=j <;> simp [h,Rat.natCast_mul,Rat.natCast_add] at x ⊢ <;> grind

end

/-! A uniform estimate on the whole error sum, not just on one allocation. -/
theorem total_mono (xs : List A) (f g : A → Rat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have b := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have c := h _ List.mem_cons_self
    rw [total_cons,total_cons]
    grind

theorem splits_count (w : List ι) : (splits w).length = 2^w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [splits,ih,Nat.pow_succ]; omega

theorem empty_left (w : List ι) (z : Rat) :
    total (splits w) (fun t => if t.1.length=0 then z else 0) = z := by
  induction w with
  | nil => simp [splits]; grind
  | cons i w ih =>
    rw [splits,total_append,total_map,total_map]
    simp only [List.length_cons,Nat.succ_ne_zero,ite_false,total_const,ih]
    grind

theorem splits_bound (w : List ι) (f : List ι × List ι → Rat) (z r : Rat)
    (hr : 0 ≤ r)
    (empty : ∀ t ∈ splits w, t.1.length=0 → f t ≤ z)
    (occ : ∀ t ∈ splits w, t.1.length≠0 → f t ≤ r) :
    total (splits w) f ≤ z + ((2^w.length : Nat):Rat)*r := by
  let g := fun t : List ι × List ι => (if t.1.length=0 then z else 0) + r
  refine Rat.le_trans (total_mono _ f g ?_) ?_
  · intro t ht
    unfold g
    split
    · have := empty t ht (by assumption)
      grind
    · have := occ t ht (by assumption)
      grind
  · unfold g
    rw [total_add,empty_left,total_const,splits_count]
    exact Rat.le_refl

def clipped (h : Nat) (a : List (Block ι)) : Rat :=
  if used a ≤ h then cost a else 0

def budget (R : Nat) (ss : List (Site ι)) : Rat :=
  1 + ((2^R : Nat):Rat) * total ss Site.rate

theorem rate_nonneg (ss : List (Site ι)) : 0 ≤ total ss Site.rate := by
  induction ss with
  | nil => exact Rat.le_refl
  | cons s ss ih =>
    rw [total_cons]
    have h := s.rate_nonneg
    grind

theorem budget_nonneg (R : Nat) (ss : List (Site ι)) : 0 ≤ budget R ss := by
  have z := Rat.mul_nonneg (Rat.natCast_nonneg (a:=2^R)) (rate_nonneg ss)
  unfold budget
  grind

def previous (x : Rat) : Nat → Rat
  | 0 => 0
  | h+1 => x^h

theorem prev_pos {x : Rat} (hx : 0 ≤ x) (h : Nat) : 0 ≤ previous x h := by
  cases h with
  | zero => exact Rat.le_refl
  | succ h => exact Rat.pow_nonneg hx

theorem pow_mono {x y : Rat} (hx : 0≤x) (e : x≤y) (h : Nat) : x^h ≤ y^h := by
  induction h with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ h ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (Rat.le_trans hx e)))

theorem step_power {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Nat) :
    x^h + y*previous x h ≤ (x+y)^h := by
  cases h with
  | zero => rw [previous,Rat.pow_zero,Rat.pow_zero]; grind
  | succ h =>
    rw [previous,Rat.pow_succ,Rat.pow_succ]
    have e := pow_mono hx (by grind : x ≤ x+y) h
    have k := Rat.mul_le_mul_of_nonneg_right e (by grind : 0 ≤ x+y)
    grind

theorem cost_sum (ss : List (Site ι)) (R : Nat) (w : List ι) (hw : w.length ≤ R) (h : Nat) :
    total (allocations ss w) (clipped h) ≤ (budget R ss)^h := by
  induction ss generalizing w h with
  | nil =>
    cases w with
    | nil =>
      have b := budget_nonneg R ([] : List (Site ι))
      have e : budget R ([] : List (Site ι)) = 1 := by simp [budget]; grind
      have k : (1:Rat)^h=1 := by
        induction h with
        | zero => exact Rat.pow_zero _
        | succ h ih => rw [Rat.pow_succ,ih,Rat.mul_one]
      rw [e,k]
      simp [allocations,clipped,used,cost]
      grind
    | cons =>
      rw [allocations,total_nil]
      exact Rat.pow_nonneg (budget_nonneg R _)
  | cons s ss ih =>
    let x := budget R ss
    let y := ((2^R : Nat):Rat)*s.rate
    have hx : 0 ≤ x := budget_nonneg R ss
    have hy : 0 ≤ y := Rat.mul_nonneg Rat.natCast_nonneg s.rate_nonneg
    have hr := Rat.mul_nonneg s.rate_nonneg (prev_pos hx h)
    have eq : budget R (s::ss) = x+y := by
      unfold x y budget
      rw [total_cons]
      grind
    rw [eq,allocations,total_flat]
    refine Rat.le_trans ?_ (step_power hx hy h)
    have len (t : List ι × List ι) (ht : t ∈ splits w) : t.2.length ≤ R := by
      have e := splits_length ht
      omega
    refine Rat.le_trans (splits_bound w _ (x^h) _ hr ?_ ?_) ?_
    · intro t ht et
      rw [total_map]
      have e : (fun a => clipped h ((s,t.1)::a)) = clipped h := by
        funext a
        simp [clipped,used,cost,et]
      rw [e]
      exact ih t.2 (len t ht) h
    · intro t ht nt
      rw [total_map]
      cases h with
      | zero =>
        have e : (fun a => clipped 0 ((s,t.1)::a)) = (fun _ => 0) := by
          funext a
          unfold clipped
          have hn : ¬used ((s,t.1)::a) ≤ 0 := by simp [used,nt]
          simp [hn]
        rw [e,total_const,previous]; grind
      | succ h =>
        have e : (fun a => clipped (h+1) ((s,t.1)::a)) =
            (fun a => s.rate * clipped h a) := by
          funext a
          have iff : used ((s,t.1)::a) ≤ h+1 ↔ used a ≤ h := by
            simp [used,nt]; omega
          simp only [clipped,iff,cost,nt,ite_false]
          split <;> grind
        rw [e,total_mul,previous]
        exact Rat.mul_le_mul_of_nonneg_left (ih t.2 (len t ht) h) s.rate_nonneg
    · have le := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0<2) hw)
      have b := Rat.mul_le_mul_of_nonneg_right le hr
      unfold y
      grind

/-- At order r the entire non-pairing contribution is bounded by
(1 + 2^r sum_s rate(s))^floor((r-1)/2). This includes odd r. -/
theorem error_power (ss : List (Site ι)) (w : List ι) :
    (moment (draws ss) w - pairPart ss w).abs ≤
      (budget w.length ss)^((w.length-1)/2) := by
  classical
  refine Rat.le_trans (pairing_error ss w) ?_
  rw [rest,keep_total]
  apply Rat.le_trans _ (cost_sum ss _ w (Nat.le_refl _) _)
  apply total_mono
  intro a _
  unfold clipped
  have h : 0≤cost a := Rat.le_trans Rat.abs_nonneg (weight_bound a)
  split <;> split <;> first | exact Rat.le_refl | exact h | omega

theorem odd_pairPart (ss : List (Site ι)) (w : List ι) (ho : w.length % 2 = 1) :
    pairPart ss w = 0 := by
  have h : keep (allocations ss w) paired = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha,pa⟩ := mem_keep.mp ha
    have e := allocated_degree ha
    have g : survives a := by
      intro b hb
      rcases pa b hb with x|x <;> simp [x]
    have := (multiplicities g).2.mp pa
    omega
  rw [pairPart,h,total_nil]

/-! Explicit covariance and fourth mixed moment, including an estimate
for replacing the distinct-site pairing sum by unrestricted pairings. -/
theorem empty_moment {xs : List (ι → Rat)} (hp : 0<xs.length) :
    moment xs []=1 := avg_const hp 1

theorem single_moment (s : Site ι) (i : ι) : moment s.sample [i]=0 := by
  simp [moment,mon,s.center]

theorem double_moment (s : Site ι) (i j : ι) : moment s.sample [i,j]=cov s i j := by
  simp [moment,mon,cov]

theorem zero_moment (i : ι) (w : List ι) :
    moment (draws []) (i::w) = 0 := by
  simp [draws,moment,avg,total,mon]
  grind

theorem centered_sum (ss : List (Site ι)) (i : ι) : moment (draws ss) [i] = 0 := by
  induction ss with
  | nil => exact zero_moment _ _
  | cons s ss ih =>
    rw [draws,moment_cross _ _ s.pos (draws_pos ss)]
    simp [splits,single_moment,ih]
    grind

def matrix (ss : List (Site ι)) (i j : ι) := total ss (fun s => cov s i j)

theorem cov_sum (ss : List (Site ι)) (i j : ι) :
    moment (draws ss) [i,j] = matrix ss i j := by
  induction ss with
  | nil => exact zero_moment _ _
  | cons s ss ih =>
    rw [draws,moment_cross _ _ s.pos (draws_pos ss)]
    simp [splits,single_moment,double_moment,centered_sum,empty_moment s.pos,
      empty_moment (draws_pos ss),ih,matrix]
    grind

def wick4 (V : ι → ι → Rat) (i j k l : ι) : Rat :=
  V i j * V k l + V i k * V j l + V i l * V j k

def defect (i j k l : ι) (s : Site ι) :=
  moment s.sample [i,j,k,l] - wick4 (cov s) i j k l

set_option maxHeartbeats 1000000 in
theorem fourth_identity (ss : List (Site ι)) (i j k l : ι) :
    moment (draws ss) [i,j,k,l] - wick4 (matrix ss) i j k l =
      total ss (defect i j k l) := by
  induction ss with
  | nil =>
    rw [zero_moment]
    simp [matrix,wick4]
    grind
  | cons s ss ih =>
    rw [draws,moment_cross _ _ s.pos (draws_pos ss),total_cons,←ih]
    simp [splits,single_moment,double_moment,centered_sum,empty_moment s.pos,
      empty_moment (draws_pos ss),cov_sum,matrix,defect,wick4]
    grind

theorem cov_unit (s : Site ι) (i j : ι) : (cov s i j).abs ≤ 1 := by
  rw [← double_moment]
  have h := avg_bound s.pos (fun x => mon x [i,j]) (fun _ => 1)
    (fun _ hx => mon_small s hx _)
  rwa [avg_const s.pos] at h

theorem cov_product (s : Site ι) (i j k l : ι) :
    (cov s i j * cov s k l).abs ≤ s.rate := by
  rw [abs_mul]
  have h := Rat.mul_le_mul_of_nonneg_left (cov_unit s k l) (Rat.abs_nonneg (x:=cov s i j))
  rw [Rat.mul_one] at h
  apply Rat.le_trans h
  rw [←double_moment]
  exact local_bound _ _ (by simp)

theorem defect_bound (s : Site ι) (i j k l : ι) : (defect i j k l s).abs ≤ 4*s.rate := by
  have a := local_bound s [i,j,k,l] (by simp)
  have b := cov_product s i j k l
  have c := cov_product s i k j l
  have d := cov_product s i l j k
  have e := abs_add (cov s i j * cov s k l) (cov s i k * cov s j l)
  have f := abs_add (cov s i j * cov s k l + cov s i k * cov s j l) (cov s i l * cov s j k)
  have g := abs_add (moment s.sample [i,j,k,l]) (-wick4 (cov s) i j k l)
  have z : ∀ r : Rat, (-r).abs = r.abs := by
    intro r
    unfold Rat.abs
    split <;> split <;> grind
  rw [z] at g
  unfold defect
  rw [show ∀ a b : Rat, a-b=a+ -b by intros; grind]
  apply Rat.le_trans g
  unfold wick4
  grind

theorem fourth_bound (ss : List (Site ι)) (i j k l : ι) :
    (moment (draws ss) [i,j,k,l] - wick4 (matrix ss) i j k l).abs ≤
      4*total ss Site.rate := by
  rw [fourth_identity,← total_mul]
  exact total_bound ss _ _ fun s _ => defect_bound s i j k l

/-! Concrete odd-prime lists for both families in Section 9.
The slots are A,B,V,D,F,N and the formerly fixed coordinate is none. -/
noncomputable section

structure OddPrime where
  p : Nat
  prime : Place p p
  odd : 2 < p

theorem OddPrime.pos (q : OddPrime) : 0 < q.p := Nat.zero_lt_of_lt q.prime.gt

inductive Kind where
  | I | II

abbrev Seven := Option Slot
abbrev Five := {i : Slot // i ≠ .N}

def seven (K : Kind) (q : OddPrime) : Site Seven :=
  letI : NeZero q.p := ⟨Nat.ne_of_gt q.pos⟩
  match K with
  | .I => regularSite ((first q.prime).seven q.prime) q.pos (Nat.mul_pos q.pos q.pos)
  | .II => regularSite ((second q.prime).seven q.prime) q.pos (Nat.mul_pos q.pos q.pos)

theorem seven_rate (K : Kind) (q : OddPrime) : (seven K q).rate = 8/(q.p:Rat) := by
  cases K <;> rfl

theorem seven_cov (K : Kind) (q : OddPrime) (i j : Seven) :
    (cov (seven K q) i j - (if i=j then 1 else 0)/(q.p:Rat)).abs ≤
      22/((q.p:Rat)*q.p) := by
  letI : NeZero q.p := ⟨Nat.ne_of_gt q.pos⟩
  cases K with
  | I => exact regular_cov ((first q.prime).seven q.prime) q.pos (Nat.mul_pos q.pos q.pos) i j
  | II => exact regular_cov ((second q.prime).seven q.prime) q.pos (Nat.mul_pos q.pos q.pos) i j

def harmonic (ps : List OddPrime) := total ps fun q => (1:Rat)/q.p

def squares (ps : List OddPrime) := total ps fun q => (1:Rat)/((q.p:Rat)*q.p)

theorem all_rates (K : Kind) (ps : List OddPrime) :
    total (ps.map (seven K)) Site.rate = 8*harmonic ps := by
  rw [total_map,harmonic,←total_mul]
  exact total_eq _ (fun q _ => by rw [seven_rate]; grind)

theorem total_sub (xs : List A) (f g : A → Rat) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs <;> simp only [total_cons,total_nil] <;> grind

theorem all_cov (K : Kind) (ps : List OddPrime) (i j : Seven) :
    (matrix (ps.map (seven K)) i j - (if i=j then 1 else 0) * harmonic ps).abs ≤
      22*squares ps := by
  rw [matrix,total_map,harmonic,squares,←total_mul,←total_mul,←total_sub]
  apply total_bound
  intro q _
  have h := seven_cov K q i j
  rw [show (if i=j then (1:Rat) else 0)*(1/q.p) = (if i=j then (1:Rat) else 0)/q.p by grind]
  rwa [show 22*(1/((q.p:Rat)*q.p))=22/((q.p:Rat)*q.p) by grind]

theorem seven_error (K : Kind) (ps : List OddPrime) (w : List Seven) :
    let ss := ps.map (seven K)
    (moment (draws ss) w - pairPart ss w).abs ≤
      (1 + ((2^w.length : Nat):Rat)*(8*harmonic ps))^((w.length-1)/2) := by
  have h := error_power (ps.map (seven K)) w
  rwa [budget,all_rates] at h

theorem seven_fourth (K : Kind) (ps : List OddPrime) (i j k l : Seven) :
    let ss := ps.map (seven K)
    (moment (draws ss) [i,j,k,l] - wick4 (matrix ss) i j k l).abs ≤ 32*harmonic ps := by
  have h := fourth_bound (ps.map (seven K)) i j k l
  rw [all_rates,show 4*(8*harmonic ps) = 32*harmonic ps by grind] at h
  exact h

variable {p : Nat} [NeZero p]

def exceptional (T : Table p A) (hp : 2 < p) : Site Five := by
  have h := T.fiveZero hp
  have pp : 0 < (p:Rat) := Rat.natCast_pos.mpr (by omega)
  have hn : 0 < T.total - T.bad .N := by
    have l := h.2.1
    have g : 0 < p^3 := Nat.pow_pos (by omega)
    omega
  refine fromEvents (rows h.1) (T.leftHit 0) (20/p)
    (by rwa [(rows_spec _).2.2]) ?_ ?_
  · apply Rat.le_of_mul_le_mul_right _ pp
    rw [Rat.div_mul_cancel (by grind : (p:Rat)≠0)]
    grind
  · intro i
    obtain ⟨a,_,_,ha,_,_,sa,_⟩ := h.2.2 i i
    unfold freq
    rw [indicator_count _ ha (fun _ hx => hx.2)]
    have b := Rat.natCast_pos.mpr hn
    have c := Rat.natCast_le_natCast.mpr sa
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at c
    apply Rat.le_of_mul_le_mul_right _ pp
    apply Rat.le_of_mul_le_mul_right _ b
    let n : Rat := ↑(T.total - T.bad .N)
    have nn : 0<n := b
    have e : 2*((a:Rat)/n)*p*n=2*(p*a : Rat) := by grind
    rw [Rat.div_mul_cancel (by grind : (p:Rat)≠0),e]
    grind

def conditioned (T : Table p A) (hp : 2 < p) (u : Nat) : Site Five :=
  let v := Fin.ofNat p u
  if h : v=0 then exceptional T hp
  else regularSite (T.five hp h) (by omega) (by omega)

def five (K : Kind) (u : Nat) (q : OddPrime) : Site Five :=
  letI : NeZero q.p := ⟨Nat.ne_of_gt q.pos⟩
  match K with
  | .I => conditioned (first q.prime) q.odd u
  | .II => conditioned (second q.prime) q.odd u

theorem conditioned_bounds (T : Table p A) (hp : 2 < p) (u : Nat) (i j : Five) :
    (conditioned T hp u).rate ≤ 20/(p:Rat) ∧
    (cov (conditioned T hp u) i j - (if i=j then 1 else 0)/(p:Rat)).abs ≤
      22/((p:Rat)*p) + (if p ∣ u then 21/(p:Rat) else 0) := by
  have pp : 0 < (p:Rat) := Rat.natCast_pos.mpr (by omega)
  have pp2 := Rat.mul_pos pp pp
  have sq : 0 ≤ 22/((p:Rat)*p) := by
    apply Rat.le_of_mul_le_mul_right _ pp2
    rw [Rat.div_mul_cancel (by grind : (p:Rat)*p ≠ 0)]
    grind
  unfold conditioned
  dsimp only
  split
  next h =>
    have d : p ∣ u := Nat.dvd_of_mod_eq_zero (by
      rw [Fin.ext_iff,Fin.val_ofNat] at h
      exact h)
    refine ⟨Rat.le_refl,?_⟩
    have c : (cov (exceptional T hp) i j).abs ≤ 20/(p:Rat) := by
      rw [←double_moment]
      exact local_bound _ _ (by simp)
    have y : (-((if i=j then 1 else 0)/(p:Rat))).abs ≤ 1/(p:Rat) := by
      apply abs_le <;> apply Rat.le_of_mul_le_mul_right _ pp <;>
        simp only [Rat.neg_mul,Rat.div_mul_cancel (by grind : (p:Rat)≠0)] <;> split <;> grind
    rw [show ∀ a b : Rat, a-b=a+ -b by intros; grind]
    apply Rat.le_trans (abs_add _ _)
    simp only [d,ite_true]
    have eq : 20/(p:Rat) + 1/p = 21/(p:Rat) := by grind
    grind
  next h =>
    have d : ¬p ∣ u := fun r => h (Fin.ext (Nat.mod_eq_zero_of_dvd r))
    constructor
    · change 8/(p:Rat) ≤ 20/p
      apply Rat.le_of_mul_le_mul_right _ pp
      rw [Rat.div_mul_cancel (by grind : (p:Rat)≠0),Rat.div_mul_cancel (by grind : (p:Rat)≠0)]
      grind
    · simp only [d,ite_false,Rat.add_zero]
      exact regular_cov _ _ _ i j

theorem five_bounds (K : Kind) (u : Nat) (q : OddPrime) (i j : Five) :
    (five K u q).rate ≤ 20/(q.p:Rat) ∧
    (cov (five K u q) i j - (if i=j then 1 else 0)/(q.p:Rat)).abs ≤
      22/((q.p:Rat)*q.p) + (if q.p ∣ u then 21/(q.p:Rat) else 0) := by
  letI : NeZero q.p := ⟨Nat.ne_of_gt q.pos⟩
  cases K with
  | I => exact conditioned_bounds (first q.prime) q.odd u i j
  | II => exact conditioned_bounds (second q.prime) q.odd u i j

def badHarmonic (u : Nat) (ps : List OddPrime) :=
  total ps fun q => if q.p ∣ u then (1:Rat)/q.p else 0

theorem five_rates (K : Kind) (u : Nat) (ps : List OddPrime) :
    total (ps.map (five K u)) Site.rate ≤ 20*harmonic ps := by
  rw [total_map,harmonic,←total_mul]
  apply total_mono
  intro q _
  let a : Five := ⟨.A,by decide⟩
  rw [show 20*(1/(q.p:Rat))=20/(q.p:Rat) by grind]
  exact (five_bounds K u q a a).1

theorem five_cov (K : Kind) (u : Nat) (ps : List OddPrime) (i j : Five) :
    (matrix (ps.map (five K u)) i j - (if i=j then 1 else 0) * harmonic ps).abs ≤
      22*squares ps + 21*badHarmonic u ps := by
  rw [matrix,total_map,harmonic,squares,badHarmonic,←total_mul,←total_mul,←total_mul,
    ←total_sub,←total_add]
  apply total_bound
  intro q _
  rw [show (if i=j then (1:Rat) else 0)*(1/q.p) = (if i=j then (1:Rat) else 0)/q.p by grind]
  rw [show 22*(1/((q.p:Rat)*q.p))=22/((q.p:Rat)*q.p) by grind]
  rw [show 21*(if q.p ∣ u then (1:Rat)/q.p else 0) =
    if q.p ∣ u then (21:Rat)/q.p else 0 by split <;> grind]
  exact (five_bounds K u q i j).2

theorem five_error (K : Kind) (u : Nat) (ps : List OddPrime) (w : List Five) :
    let ss := ps.map (five K u)
    (moment (draws ss) w - pairPart ss w).abs ≤
      (1 + ((2^w.length : Nat):Rat)*(20*harmonic ps))^((w.length-1)/2) := by
  apply Rat.le_trans (error_power _ _)
  apply pow_mono (budget_nonneg _ _)
  unfold budget
  exact Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left (five_rates K u ps) Rat.natCast_nonneg)

theorem five_fourth (K : Kind) (u : Nat) (ps : List OddPrime) (i j k l : Five) :
    let ss := ps.map (five K u)
    (moment (draws ss) [i,j,k,l] - wick4 (matrix ss) i j k l).abs ≤ 80*harmonic ps := by
  apply Rat.le_trans (fourth_bound _ _ _ _ _)
  rw [show 80*harmonic ps=4*(20*harmonic ps) by grind]
  exact Rat.mul_le_mul_of_nonneg_left (five_rates K u ps) (by decide)

end

#print axioms expansion
#print axioms singleton_zero
#print axioms pairing_expansion
#print axioms regular_cov
#print axioms regular_moment
#print axioms cost_sum
#print axioms error_power
#print axioms odd_pairPart
#print axioms cov_sum
#print axioms fourth_identity
#print axioms fourth_bound
#print axioms all_cov
#print axioms seven_error
#print axioms seven_fourth
#print axioms five_cov
#print axioms five_error
#print axioms five_fourth

end Egyptian.MomentWords
