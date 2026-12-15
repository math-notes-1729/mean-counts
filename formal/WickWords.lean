import MomentWords

/-! Wick polynomials on ordered words. Each position is paired exactly once.
The comparison allows different pairs to use the same prime. -/
set_option warningAsError true
set_option autoImplicit false
namespace Egyptian.MomentWords
variable {ι : Type}

def cuts : List ι → List (ι × List ι)
  | [] => []
  | i::w => (i,w)::(cuts w).map (fun t => (t.1,i::t.2))

theorem cut_len {w : List ι} {t : ι × List ι} (h : t∈cuts w) :
    t.2.length + 1 = w.length := by
  induction w generalizing t with
  | nil => contradiction
  | cons i w ih =>
    rw [cuts,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨x,hx,rfl⟩
    · rfl
    · simp only [List.length_cons,ih hx]

theorem cuts_len (w : List ι) : (cuts w).length = w.length := by
  induction w <;> simp_all [cuts]

def remove (w : List ι) (f : ι → List ι → Rat) :=
  total (cuts w) fun t => f t.1 t.2

def shuffle (w : List ι) (g : List ι → List ι → Rat) :=
  total (splits w) fun t => g t.1 t.2

theorem remove_cons (i : ι) (w : List ι) (f : ι → List ι → Rat) :
    remove (i::w) f = f i w + remove w (fun j v => f j (i::v)) := by
  rw [remove,cuts,total_cons,total_map]
  rfl

theorem shuffle_cons (i : ι) (w : List ι) (f : List ι → List ι → Rat) :
    shuffle (i::w) f = shuffle w (fun a b => f (i::a) b) +
      shuffle w (fun a b => f a (i::b)) := by
  rw [shuffle,splits,total_append,total_map,total_map]
  rfl

theorem remove_add (w : List ι) (f g : ι → List ι → Rat) :
    remove w (fun j v => f j v + g j v) = remove w f + remove w g :=
  total_add _ _ _

theorem shuffle_add (w : List ι) (f g : List ι → List ι → Rat) :
    shuffle w (fun a b => f a b + g a b) = shuffle w f + shuffle w g :=
  total_add _ _ _

theorem shuffle_symm (w : List ι) (f : List ι → List ι → Rat) :
    shuffle w (fun a b => f b a) = shuffle w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [shuffle_cons,shuffle_cons,ih (fun a b => f a (i::b)),ih (fun a b => f (i::a) b)]
    grind

theorem shuffle_remove (w : List ι) (f : ι → List ι → List ι → Rat) :
    shuffle w (fun a b => remove a (fun j t => f j t b)) =
      remove w (fun j t => shuffle t (f j)) := by
  induction w generalizing f with
  | nil => simp [remove,shuffle,splits,cuts]; grind
  | cons i w ih =>
    rw [shuffle_cons,remove_cons]
    simp only [remove_cons,shuffle_cons,shuffle_add,remove_add]
    rw [ih (fun j a b => f j (i::a) b),ih (fun j a b => f j a (i::b))]
    grind

def kernel (V : ι → ι → Rat) : Nat → List ι → Rat
  | 0, [] => 1
  | 0, _::_ => 0
  | _+1, [] => 1
  | n+1, i::w => remove w (fun j t => V i j * kernel V n t)

def wick (V : ι → ι → Rat) (w : List ι) := kernel V w.length w

theorem kernel_stable (V : ι → ι → Rat) (n : Nat) (w : List ι) (h : w.length ≤ n) :
    kernel V n w = wick V w := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
   cases n with
   | zero =>
    have e : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    rfl
   | succ n =>
    cases w with
    | nil => rfl
    | cons i w =>
      rw [wick,List.length_cons,kernel,kernel,remove,remove]
      apply total_eq
      intro t ht
      have e := cut_len ht
      rw [ih n (Nat.lt_succ_self n) t.2 (by simp only [List.length_cons] at h; omega)]
      have u : kernel V w.length t.2 = wick V t.2 := by
        have k : w.length ≤ n := by simpa using h
        exact ih w.length (by omega) t.2 (by omega)
      rw [u]

theorem wick_cons (V : ι → ι → Rat) (i : ι) (w : List ι) :
    wick V (i::w) = remove w (fun j t => V i j * wick V t) := by
  rw [wick,List.length_cons,kernel,remove,remove]
  apply total_eq
  intro t ht
  have e := cut_len ht
  rw [kernel_stable V w.length t.2 (by omega)]

theorem remove_rmul (w : List ι) (f : ι → List ι → Rat) (c : Rat) :
    remove w f * c = remove w (fun j t => f j t*c) := by
  rw [Rat.mul_comm,remove,←total_mul,remove]
  exact total_eq _ (fun _ _ => by grind)

theorem wick_half (V W : ι → ι → Rat) (i : ι) (w : List ι) :
    shuffle w (fun a b => wick V (i::a) * wick W b) =
      remove w (fun j t => V i j * shuffle t (fun a b => wick V a * wick W b)) := by
  have h (a b : List ι) : wick V (i::a) * wick W b =
      remove a (fun j t => V i j * (wick V t * wick W b)) := by
    rw [wick_cons,remove_rmul]
    simp only [Rat.mul_assoc]
  simp only [h]
  rw [shuffle_remove w (fun j t b => V i j * (wick V t * wick W b))]
  simp only [shuffle,total_mul]

theorem word_ind {motive : List ι → Prop} (w : List ι)
    (ind : ∀ t, (∀ v : List ι, v.length < t.length → motive v) → motive t) :
    motive w := by
  generalize e : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih => exact ind w fun t ht => ih t.length (by omega) t rfl

theorem wick_add (V W : ι → ι → Rat) (w : List ι) :
    wick (fun i j => V i j + W i j) w =
      shuffle w (fun a b => wick V a * wick W b) := by
  induction w using word_ind with
  | ind w ih =>
    cases w with
    | nil => simp [wick,kernel,shuffle,splits]; grind
    | cons i w =>
      have flip (t : List ι) : shuffle t (fun a b => wick W a * wick V b) =
          shuffle t (fun a b => wick V a * wick W b) := by
        rw [←shuffle_symm t (fun a b => wick V a * wick W b)]
        simp only [Rat.mul_comm]
      have e : shuffle w (fun a b => wick V a * wick W (i::b)) =
          shuffle w (fun a b => wick W (i::a) * wick V b) := by
        rw [←shuffle_symm w (fun a b => wick V a * wick W (i::b))]
        simp only [Rat.mul_comm]
      rw [wick_cons,shuffle_cons,e,wick_half,wick_half]
      simp only [flip]
      rw [←remove_add,remove,remove]
      apply total_eq
      intro t ht
      have h := cut_len ht
      rw [ih t.2 (by simp only [List.length_cons]; omega)]
      grind

def gauss : List (Block ι) → Rat
  | [] => 1
  | (s,t)::a => wick (cov s) t * gauss a

theorem wick_expansion (ss : List (Site ι)) (w : List ι) :
    wick (matrix ss) w = total (allocations ss w) gauss := by
  induction ss generalizing w with
  | nil =>
    cases w with
    | nil => simp [wick,kernel,allocations,gauss]; grind
    | cons i w =>
      rw [wick_cons,allocations,total_nil,remove]
      simp only [matrix,total_nil,Rat.zero_mul,total_const,Rat.mul_zero]
  | cons s ss ih =>
    have h : matrix (s::ss) = (fun i j => cov s i j + matrix ss i j) := rfl
    rw [h,wick_add,shuffle,allocations,total_flat]
    apply total_eq
    intro t _
    rw [ih,total_map,←total_mul]
    rfl

theorem wick_zero (V : ι → ι → Rat) (i : ι) : wick V [i] = 0 := by
  rw [wick_cons]
  rfl

theorem wick_two (V : ι → ι → Rat) (i j : ι) : wick V [i,j] = V i j := by
  rw [wick_cons,remove_cons]
  have e : wick V [] = 1 := rfl
  rw [e]
  simp [remove,cuts]
  grind

theorem gauss_single {a : List (Block ι)} (h : ¬survives a) : gauss a=0 := by
  induction a with
  | nil => exact False.elim (h (by simp [survives]))
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    rw [gauss]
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
      rw [wick_zero,Rat.zero_mul]
    · rw [ih ha,Rat.mul_zero]

theorem gauss_pair {a : List (Block ι)} (h : paired a) : gauss a = pairs a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    rw [gauss,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have g : t=[] ∨ t.length=2 := h _ List.mem_cons_self
    rcases g with rfl|ht
    · rw [pairs,show wick (cov s) [] = 1 from rfl,Rat.one_mul]
    · obtain ⟨i,j,rfl⟩ : ∃ i j, t=[i,j] := by
        cases t with
        | nil => contradiction
        | cons i t =>
          have h1 : t.length=1 := by simpa using ht
          obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp h1
          exact ⟨i,j,rfl⟩
      rw [wick_two,pairs]

theorem gauss_parts (ss : List (Site ι)) (w : List ι) :
    wick (matrix ss) w = pairPart ss w + total (rest ss w) gauss := by
  classical
  rw [wick_expansion,pairPart,rest,keep_total,keep_total,← total_add]
  apply total_eq
  intro a ha
  have d := allocated_degree ha
  by_cases h : survives a
  · obtain ⟨b,e⟩ := multiplicities h
    by_cases g : paired a
    · have eq := gauss_pair g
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
    simp [h,g,gauss_single h]
    grind

theorem factor_le {x y z t : Rat} (l : x.abs ≤ z) (r : y.abs ≤ t) :
    (x*y).abs ≤ z*t := by
  rw [abs_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r Rat.abs_nonneg)
    (Rat.mul_le_mul_of_nonneg_right l (Rat.le_trans Rat.abs_nonneg r))

theorem pow_step {b : Rat} (hb : 1≤b) {m n : Nat} (h : m≤n) : b^m ≤ b^n := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m
    exact Rat.le_refl
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e]; exact Rat.le_refl
    · apply Rat.le_trans (ih (by omega))
      have z := Rat.pow_nonneg (n:=n) (by grind : 0≤b)
      have l := Rat.mul_le_mul_of_nonneg_left hb z
      rwa [Rat.mul_one,←Rat.pow_succ] at l

/-- Every paired block of positive size has at least one covariance
factor that can be bounded by the site rate. The others cost at most 1. -/
theorem wick_local (s : Site ι) (R : Nat) (w : List ι) (h : w.length ≤ R) :
    (wick (cov s) w).abs ≤ ((R:Rat)+1)^w.length ∧
    (w ≠ [] → (wick (cov s) w).abs ≤ ((R:Rat)+1)^w.length*s.rate) := by
  let b := (R:Rat)+1
  have hb : 1≤b := by unfold b; grind
  induction w using word_ind with
  | ind w ih =>
    cases w with
    | nil =>
      refine ⟨?_,fun ne => False.elim (ne rfl)⟩
      rw [show wick (cov s) []=1 from rfl,List.length_nil,Rat.pow_zero,
        Rat.abs_of_nonneg (by decide : (0:Rat)≤1)]
      exact Rat.le_refl
    | cons i w =>
      have est (r : Rat) (hr : 0≤r) (bound : ∀ j, (cov s i j).abs ≤ r) :
          (wick (cov s) (i::w)).abs ≤ b^(i::w).length*r := by
        rw [wick_cons,remove]
        refine Rat.le_trans (total_bound _ _ (fun _ => r*b^w.length) ?_) ?_
        · intro t ht
          have e := cut_len ht
          simp only [List.length_cons] at h
          have k := (ih t.2 (by simp only [List.length_cons]; omega) (by omega)).1
          exact factor_le (bound t.1) (Rat.le_trans k (pow_step hb (by omega)))
        · rw [total_const,cuts_len,List.length_cons,Rat.pow_succ]
          have c := Rat.natCast_le_natCast.mpr (show w.length ≤ R by
            rw [List.length_cons] at h; omega)
          have z : (w.length:Rat)≤b := by unfold b; grind
          have l := Rat.mul_le_mul_of_nonneg_right z
            (Rat.mul_nonneg hr (Rat.pow_nonneg (n:=w.length) (by grind : 0≤b)))
          grind
      constructor
      · have q := est 1 (by decide) (cov_unit s i)
        rwa [Rat.mul_one] at q
      · intro _
        apply est _ s.rate_nonneg
        intro j
        rw [←double_moment]
        exact local_bound _ _ (by simp)

theorem pow_add_rat (x : Rat) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem gauss_cost (R : Nat) (a : List (Block ι)) (ha : degree a≤R) :
    (gauss a).abs ≤ ((R:Rat)+1)^(degree a) * cost a := by
  induction a with
  | nil =>
    rw [degree,cost,gauss,Rat.pow_zero,Rat.mul_one,
      Rat.abs_of_nonneg (by decide : (0:Rat)≤1)]
    exact Rat.le_refl
  | cons b a ih =>
    obtain ⟨s,t⟩ := b
    rw [degree] at ha
    have k := wick_local s R t (by omega)
    have h : (wick (cov s) t).abs ≤ ((R:Rat)+1)^t.length *
        (if t.length=0 then 1 else s.rate) := by
      split
      · rw [Rat.mul_one]; exact k.1
      · apply k.2
        intro e
        subst t
        contradiction
    rw [gauss,degree,pow_add_rat,cost]
    apply Rat.le_trans (factor_le h (ih (by omega)))
    have eq : ∀ x y z u : Rat, x*y*(z*u) = x*z*(y*u) := by intros; grind
    rw [eq]
    exact Rat.le_refl

theorem gauss_bound (ss : List (Site ι)) (w : List ι) :
    (total (rest ss w) gauss).abs ≤
      ((w.length:Rat)+1)^w.length * total (rest ss w) cost := by
  rw [← total_mul]
  apply total_bound
  intro a ha
  have d := allocated_degree (mem_keep.mp ha).1
  have b := gauss_cost w.length a (by omega)
  rwa [d] at b

theorem rest_budget (ss : List (Site ι)) (w : List ι) :
    total (rest ss w) cost ≤ (budget w.length ss)^((w.length-1)/2) := by
  classical
  rw [rest,keep_total]
  apply Rat.le_trans _ (cost_sum ss _ w (Nat.le_refl _) _)
  apply total_mono
  intro a _
  unfold clipped
  have h : 0≤cost a := Rat.le_trans Rat.abs_nonneg (weight_bound a)
  split <;> split <;> first | exact Rat.le_refl | exact h | omega

def constant (r : Nat) : Rat := 1 + ((r:Rat)+1)^r

theorem constant_pos (r : Nat) : 0 ≤ constant r := by
  have e := Rat.pow_nonneg (n:=r) (by grind : 0 ≤ (r:Rat)+1)
  unfold constant
  grind

/-- Full joint Wick approximation. The polynomial uses the actual total
covariance. Its pairs may choose sites independently, even repeatedly. -/
theorem wick_error (ss : List (Site ι)) (w : List ι) :
    (moment (draws ss) w - wick (matrix ss) w).abs ≤
      constant w.length * (budget w.length ss)^((w.length-1)/2) := by
  have e := Rat.mul_le_mul_of_nonneg_left (rest_budget ss w) (constant_pos w.length)
  apply Rat.le_trans _ e
  rw [pairing_expansion,gauss_parts]
  have z : ∀ a b c : Rat, (a+b)-(a+c)=b+ -c := by intros; grind
  rw [z]
  apply Rat.le_trans (abs_add _ _)
  rw [Rat.abs_neg,constant,Rat.add_mul,Rat.one_mul]
  have m := total_bound (rest ss w) weight cost (fun x _ => weight_bound x)
  have g := gauss_bound ss w
  exact Rat.le_trans (Rat.add_le_add_right.mpr m) (Rat.add_le_add_left.mpr g)

theorem seven_wick (K : Kind) (ps : List OddPrime) (w : List Seven) :
    let ss := ps.map (seven K)
    (moment (draws ss) w - wick (matrix ss) w).abs ≤
      constant w.length * (1+((2^w.length : Nat):Rat)*(8*harmonic ps))^((w.length-1)/2) := by
  have h := wick_error (ps.map (seven K)) w
  rwa [budget,all_rates] at h

theorem five_wick (K : Kind) (u : Nat) (ps : List OddPrime) (w : List Five) :
    let ss := ps.map (five K u)
    (moment (draws ss) w - wick (matrix ss) w).abs ≤
      constant w.length * (1+((2^w.length : Nat):Rat)*(20*harmonic ps))^((w.length-1)/2) := by
  apply Rat.le_trans (wick_error _ _)
  apply Rat.mul_le_mul_of_nonneg_left _ (constant_pos _)
  apply pow_mono (budget_nonneg _ _)
  unfold budget
  exact Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left (five_rates K u ps) Rat.natCast_nonneg)

/-! Stability permits replacing the empirical covariance by H times the
identity, uniformly over all entries. -/
def pairingFactor : Nat → Rat
  | 0 => 1
  | 1 => 1
  | r+2 => ((r:Rat)+1)*(2*pairingFactor r)

theorem kernel_step (V : ι → ι → Rat) (w : List ι) (i j : ι)
    (r : Rat) (h : ∀ t ∈ cuts (j::w), (V i t.1 * wick V t.2).abs ≤ r) :
    (wick V (i::j::w)).abs ≤ ((w.length:Rat)+1)*r := by
  rw [wick_cons,remove]
  apply Rat.le_trans (total_bound _ _ (fun _ => r) h)
  rw [total_const,cuts_len,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
  exact Rat.le_refl

set_option maxHeartbeats 650000 in
theorem wick_stability (V W : ι → ι → Rat) (B e : Rat)
    (hb : 0≤B) (he : 0≤e)
    (hv : ∀ i j, (V i j).abs ≤ B) (hw : ∀ i j, (W i j).abs ≤ B)
    (hc : ∀ i j, (V i j - W i j).abs ≤ e) (w : List ι) :
    (wick W w).abs ≤ pairingFactor w.length * B^(w.length/2) ∧
    (wick V w - wick W w).abs * B ≤ pairingFactor w.length * B^(w.length/2) * e := by
  induction w using word_ind with
  | ind w ih =>
    match w with
    | [] =>
      rw [show wick W []=1 from rfl,show wick V []=1 from rfl,List.length_nil,
        pairingFactor,show (0:Nat)/2=0 from rfl,Rat.pow_zero,Rat.abs_of_nonneg (by decide : (0:Rat)≤1),
        Rat.abs_of_nonneg (by grind : (0:Rat)≤1-1)]
      grind
    | [i] =>
      rw [wick_zero,wick_zero]
      rw [show [i].length=1 from rfl,pairingFactor,show (1:Nat)/2=0 from rfl,
        Rat.pow_zero,Rat.abs_of_nonneg Rat.le_refl,Rat.abs_of_nonneg (by grind : (0:Rat)≤0-0)]
      grind
    | i::j::w =>
      let a := pairingFactor w.length * B^(w.length/2)
      have step : pairingFactor (i::j::w).length * B^((i::j::w).length/2) =
          ((w.length:Rat)+1)*(2*(B*a)) := by
        rw [show (i::j::w).length/2=w.length/2+1 by simp; omega,Rat.pow_succ,
          List.length_cons,List.length_cons,pairingFactor]
        unfold a
        grind
      rw [step]
      have tail (t : ι × List ι) (ht : t ∈ cuts (j::w)) :
          (wick W t.2).abs ≤ a ∧ (wick V t.2 - wick W t.2).abs * B ≤ a*e := by
        have g := cut_len ht
        have eq : t.2.length=w.length := Nat.succ.inj g
        have h := ih t.2 (by simp [eq]; omega)
        rwa [eq] at h
      constructor
      · apply kernel_step
        intro t ht
        have h := factor_le (hw i t.1) (tail t ht).1
        have g := Rat.le_trans Rat.abs_nonneg h
        grind
      · rw [wick_cons,wick_cons,remove,remove,← total_sub]
        have scale (x : Rat) : x.abs * B = (B*x).abs := by
          rw [abs_mul,Rat.abs_of_nonneg hb,Rat.mul_comm]
        rw [scale,← total_mul]
        apply Rat.le_trans (total_bound _ _ (fun _ => 2*(B*a*e)) ?_)
        · rw [total_const,cuts_len,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
          grind
        · intro t ht
          have g := tail t ht
          have l := factor_le (hv i t.1) (show (B*(wick V t.2-wick W t.2)).abs ≤ a*e by
            rw [← scale]; exact g.2)
          have r := factor_le (hc i t.1) g.1
          have q := Rat.mul_le_mul_of_nonneg_left r hb
          rw [Rat.mul_comm B,scale] at q
          rw [show B*(V i t.1*wick V t.2 - W i t.1*wick W t.2) =
            V i t.1*(B*(wick V t.2-wick W t.2)) +
            B*((V i t.1-W i t.1)*wick W t.2) by grind]
          apply Rat.le_trans (abs_add _ _)
          grind

theorem wick_scale (V : ι → ι → Rat) (H : Rat) (w : List ι) :
    wick (fun i j => V i j * H) w = H^(w.length/2) * wick V w := by
  induction w using word_ind with
  | ind w ih =>
    match w with
    | [] =>
      rw [List.length_nil,show (0:Nat)/2=0 from rfl,Rat.pow_zero,Rat.one_mul]
      rfl
    | i::w =>
      rw [wick_cons,wick_cons,remove,remove,←total_mul]
      apply total_eq
      intro t ht
      have h := cut_len ht
      have r : t.2.length < (i::w).length := by rw [List.length_cons]; omega
      have e : (i::w).length/2=t.2.length/2+1 := by rw [List.length_cons]; omega
      rw [ih _ r,e,Rat.pow_succ]
      grind

def diagonal [DecidableEq ι] (i j : ι) : Rat := if i=j then 1 else 0

def normalMoment [DecidableEq ι] (w : List ι) := wick diagonal w

/-- Finite rational estimate against the diagonal Wick polynomial.
A power of B is left on the left side to avoid any division or positivity
condition on the harmonic sum, which may even be empty. -/
theorem normal_bound [DecidableEq ι] (ss : List (Site ι)) (w : List ι)
    (H e main : Rat) (he : 0≤e)
    (hc : ∀ i j, (matrix ss i j - diagonal i j * H).abs ≤ e)
    (hm : (moment (draws ss) w - wick (matrix ss) w).abs ≤ main) :
    let B := 1 + H.abs + e
    (moment (draws ss) w - H^(w.length/2)*normalMoment w).abs * B ≤
      main*B + pairingFactor w.length * B^(w.length/2) * e := by
  let B := 1 + H.abs + e
  have hn := Rat.abs_nonneg (x:=H)
  have hb : 0≤B := by unfold B; grind
  have d (i j : ι) : (diagonal i j * H).abs ≤ H.abs := by
    unfold diagonal
    split
    · rw [Rat.one_mul]; exact Rat.le_refl
    · rw [Rat.zero_mul,Rat.abs_of_nonneg Rat.le_refl]; exact hn
  have W (i j : ι) : (diagonal i j * H).abs ≤ B := by
    have l := d i j
    unfold B
    grind
  have V (i j : ι) : (matrix ss i j).abs ≤ B := by
    have a := abs_add (matrix ss i j - diagonal i j * H) (diagonal i j * H)
    rw [show ∀ x y : Rat, x-y+y=x by intros; grind] at a
    have r := hc i j
    have g := d i j
    unfold B
    grind
  have k := (wick_stability (matrix ss) (fun i j => diagonal i j*H) B e hb he V W hc w).2
  rw [wick_scale] at k
  have tr : ∀ x y z : Rat, (x-z).abs ≤ (x-y).abs+(y-z).abs := by
    intro x y z
    have t := abs_add (x-y) (y-z)
    rwa [show x-y+(y-z)=x-z by grind] at t
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (tr _ (wick (matrix ss) w) _) hb)
  rw [Rat.add_mul]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_right hm hb))
    (Rat.add_le_add_left.mpr k)

theorem seven_normal (K : Kind) (ps : List OddPrime) (w : List Seven) :
    let ss := ps.map (seven K)
    let H := harmonic ps
    let e := 22*squares ps
    let B := 1+H.abs+e
    let r := w.length
    (moment (draws ss) w - H^(r/2)*normalMoment w).abs * B ≤
      constant r * (1+((2^r : Nat):Rat)*(8*H))^((r-1)/2) * B +
      pairingFactor r * B^(r/2) * e := by
  have he := Rat.le_trans Rat.abs_nonneg (all_cov K ps none none)
  exact normal_bound _ _ _ _ _ he (all_cov K ps) (seven_wick K ps w)

theorem five_normal (K : Kind) (u : Nat) (ps : List OddPrime) (w : List Five) :
    let ss := ps.map (five K u)
    let H := harmonic ps
    let e := 22*squares ps + 21*badHarmonic u ps
    let B := 1+H.abs+e
    let r := w.length
    (moment (draws ss) w - H^(r/2)*normalMoment w).abs * B ≤
      constant r * (1+((2^r : Nat):Rat)*(20*H))^((r-1)/2) * B +
      pairingFactor r * B^(r/2) * e := by
  let a : Five := ⟨.A,by decide⟩
  have he := Rat.le_trans Rat.abs_nonneg (five_cov K u ps a a)
  exact normal_bound _ _ _ _ _ he (five_cov K u ps) (five_wick K u ps w)

/-- The square reciprocal sum has a uniform elementary bound whenever
the prime values have no repetitions, in any list order. -/
def reciprocalSquare (n : Nat) : Rat := 1/((n:Rat)*n)

theorem rs_pos (n : Nat) (hn : 0<n) : 0 ≤ reciprocalSquare n := by
  have p := Rat.natCast_pos.mpr hn
  have e := Rat.mul_pos p p
  apply Rat.le_of_mul_le_mul_right _ e
  rw [reciprocalSquare,Rat.div_mul_cancel (by grind : (n:Rat)*n≠0)]
  grind

theorem rs_step (n : Nat) : reciprocalSquare (n+2) + 1/((n:Rat)+2) ≤ 1/((n:Rat)+1) := by
  let x := (n:Rat)+2
  let y := (n:Rat)+1
  have e : y+1=x := by unfold x y; grind
  have h : 0<y := by unfold y; grind
  have g : 0<x := by grind
  have f := Rat.mul_pos g g
  rw [reciprocalSquare,Rat.natCast_add,Rat.natCast_ofNat]
  change 1/(x*x) + 1/x ≤ 1/y
  apply Rat.le_of_mul_le_mul_right _ h
  apply Rat.le_of_mul_le_mul_right _ f
  rw [Rat.div_mul_cancel (by grind : y≠0)]
  have eq : (1/(x*x)+1/x)*y*(x*x)=(1+x)*y := by
    rw [show (1/(x*x)+1/x)*y*(x*x) =
      ((1/(x*x))*(x*x)+(1/x)*x*x)*y by grind,
      Rat.div_mul_cancel (by grind : x*x≠0),Rat.div_mul_cancel (by grind : x≠0)]
    grind
  rw [eq,←e]
  grind

def fromTwo (n : Nat) := (List.range n).map (fun i => i+2)

theorem fromTwo_sum (n : Nat) :
    total (fromTwo n) reciprocalSquare + 1/((n:Rat)+1) ≤ 1 := by
  induction n with
  | zero => simp [fromTwo]; grind
  | succ n ih =>
    rw [show fromTwo (n+1) = fromTwo n ++ [n+2] by
      simp [fromTwo,List.range_succ],total_append,total_cons,total_nil,Rat.natCast_add,
      Rat.natCast_ofNat]
    have e := rs_step n
    rw [show (n:Rat)+1+1=(n:Rat)+2 by grind]
    grind

theorem rs_perm {l r : List Nat} (h : l.Perm r) :
    total l reciprocalSquare = total r reciprocalSquare := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [total_cons,total_cons,ih]
  | swap a b l => simp only [total_cons]; grind
  | trans _ _ h g => exact h.trans g

theorem rs_sub {l r : List Nat} (h : l.Nodup) (s : l ⊆ r) (p : ∀ n ∈ r, 0<n) :
    total l reciprocalSquare ≤ total r reciprocalSquare := by
  induction l generalizing r with
  | nil =>
    clear s h
    rw [total_nil]
    induction r with
    | nil => exact Rat.le_refl
    | cons a r ih =>
      have u := rs_pos a (p _ List.mem_cons_self)
      have v := ih (fun x hx => p _ (List.mem_cons_of_mem _ hx))
      rw [total_cons]
      grind
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have m := s (List.mem_cons_self (a:=a) (l:=l))
    rw [rs_perm (List.perm_cons_erase m),total_cons,total_cons]
    apply Rat.add_le_add_left.mpr
    apply ih hl _ (fun x hx => p _ (List.mem_of_mem_erase hx))
    intro n hn
    have ne : n≠a := fun h => ha (h ▸ hn)
    exact (List.mem_erase_of_ne ne).mpr (s (List.mem_cons_of_mem a hn))

theorem squares_le (ps : List OddPrime) (nd : (ps.map OddPrime.p).Nodup) :
    squares ps ≤ 1 := by
  let xs := ps.map OddPrime.p
  obtain ⟨n,h⟩ : ∃ n : Nat, ∀ i ∈ xs, i≤n := by
    suffices g : ∀ l : List Nat, ∃ n : Nat, ∀ i∈l, i≤n from g xs
    intro l
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨a+m,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|u
      · omega
      · have := hm _ u
        omega
  have sub : xs ⊆ fromTwo n := by
    intro a ha
    have b := h a ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    have z := q.odd
    exact List.mem_map.mpr ⟨q.p-2,List.mem_range.mpr (by omega),by omega⟩
  have l := rs_sub nd sub (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    omega)
  rw [total_map] at l
  apply Rat.le_trans l
  have e := fromTwo_sum n
  have g : 0 < (n:Rat)+1 := by grind
  have z : (0:Rat) ≤ 1/((n:Rat)+1) := by
    apply Rat.le_of_mul_le_mul_right _ g
    rw [Rat.div_mul_cancel (by grind : (n:Rat)+1≠0)]
    grind
  grind

theorem normal_recurrence [DecidableEq ι] (i : ι) (w : List ι) :
    normalMoment (i::w) =
      total (cuts w) (fun t => if i=t.1 then normalMoment t.2 else 0) := by
  rw [normalMoment,wick_cons,remove]
  apply total_eq
  intro t _
  unfold normalMoment diagonal
  split <;> grind

theorem cuts_replicate (i : ι) (n : Nat) {t : ι × List ι}
    (h : t ∈ cuts (List.replicate (n+1) i)) :
    t = (i,List.replicate n i) := by
  induction n generalizing t with
  | zero => simpa [cuts,List.replicate_succ] using h
  | succ n ih =>
    rw [List.replicate_succ,cuts,List.mem_cons,List.mem_map] at h
    rcases h with h|⟨a,ha,rfl⟩
    · exact h
    · rw [ih ha,List.replicate_succ]

theorem normal_repeated [DecidableEq ι] (i : ι) (n : Nat) :
    normalMoment (List.replicate (n+2) i) =
      ((n:Rat)+1)*normalMoment (List.replicate n i) := by
  rw [List.replicate_succ,normal_recurrence]
  have h : (n:Rat)+1 = ((cuts (List.replicate (n+1) i)).length:Rat) := by
    rw [cuts_len,List.length_replicate,Rat.natCast_add,Rat.natCast_ofNat]
  rw [h,← total_const]
  apply total_eq
  intro t ht
  rw [cuts_replicate i n ht]
  simp

theorem normal_odd [DecidableEq ι] (w : List ι) (h : w.length%2=1) :
    normalMoment w = 0 := by
  induction w using word_ind with
  | ind w ih =>
    cases w with
    | nil => contradiction
    | cons i w =>
      rw [normal_recurrence]
      have e : total (cuts w) (fun _ => 0) = 0 := by rw [total_const,Rat.mul_zero]
      apply Eq.trans _ e
      apply total_eq
      intro t ht
      have g := cut_len ht
      rw [List.length_cons] at h
      rw [ih t.2 (by rw [List.length_cons]; omega) (by omega)]
      simp

theorem harmonic_nonneg (ps : List OddPrime) : 0 ≤ harmonic ps := by
  unfold harmonic
  induction ps with
  | nil => exact Rat.le_refl
  | cons q ps ih =>
    have h := Rat.natCast_pos.mpr q.pos
    have z : 0 ≤ 1/(q.p:Rat) := by
      apply Rat.le_of_mul_le_mul_right _ h
      rw [Rat.div_mul_cancel (by grind : (q.p:Rat)≠0)]
      grind
    rw [total_cons]
    grind

/-- Uniform finite seven-coordinate estimate for a list of distinct odd primes. -/
theorem distinct_seven (K : Kind) (ps : List OddPrime) (w : List Seven)
    (nd : (ps.map OddPrime.p).Nodup) :
    let ss := ps.map (seven K)
    let H := harmonic ps
    let B := 23+H
    let r := w.length
    (moment (draws ss) w - H^(r/2)*normalMoment w).abs * B ≤
      constant r * (1+((2^r : Nat):Rat)*(8*H))^((r-1)/2) * B +
      pairingFactor r * B^(r/2) * 22 := by
  have eq : 1+(harmonic ps).abs+22=23+harmonic ps := by
    rw [Rat.abs_of_nonneg (harmonic_nonneg ps)]; grind
  have c (i j : Seven) :
      (matrix (ps.map (seven K)) i j - diagonal i j * harmonic ps).abs ≤ 22 := by
    apply Rat.le_trans (all_cov K ps i j)
    have := squares_le ps nd
    grind
  have g := normal_bound _ _ _ _ _ (by decide) c (seven_wick K ps w)
  dsimp only at g
  rwa [eq] at g

theorem distinct_five (K : Kind) (u : Nat) (ps : List OddPrime) (w : List Five)
    (nd : (ps.map OddPrime.p).Nodup) :
    let ss := ps.map (five K u)
    let H := harmonic ps
    let e := 22 + 21*badHarmonic u ps
    let B := 1+H+e
    let r := w.length
    (moment (draws ss) w - H^(r/2)*normalMoment w).abs * B ≤
      constant r * (1+((2^r : Nat):Rat)*(20*H))^((r-1)/2) * B +
      pairingFactor r * B^(r/2) * e := by
  have c (i j : Five) :
      (matrix (ps.map (five K u)) i j - diagonal i j * harmonic ps).abs ≤
        22 + 21*badHarmonic u ps := by
    apply Rat.le_trans (five_cov K u ps i j)
    have := squares_le ps nd
    grind
  let a : Five := ⟨.A,by decide⟩
  have g := normal_bound _ _ _ _ _ (Rat.le_trans Rat.abs_nonneg (c a a)) c (five_wick K u ps w)
  rwa [Rat.abs_of_nonneg (harmonic_nonneg ps)] at g

#print axioms wick_cons
#print axioms wick_add
#print axioms wick_expansion
#print axioms gauss_parts
#print axioms wick_error
#print axioms seven_wick
#print axioms five_wick
#print axioms wick_stability
#print axioms wick_scale
#print axioms normal_bound
#print axioms seven_normal
#print axioms five_normal
#print axioms squares_le
#print axioms normal_recurrence
#print axioms normal_repeated
#print axioms normal_odd
#print axioms distinct_seven
#print axioms distinct_five

end Egyptian.MomentWords
