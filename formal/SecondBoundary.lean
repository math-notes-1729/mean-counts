import SecondWindow

/-! Type II dyadic boundary boxes. All logarithms here are Nat.log2.
No product decomposition of a congruence test is required. -/
namespace Egyptian.SecondBoundary

open Egyptian.Finite Egyptian.Second Egyptian.SecondWindow

def cell (i : Nat) := List.range' (2^i) (2^i)
def side (i j t : Nat) := (2^i)*(2^j)*(2^t)

def matchesBox (i j t : Nat) (k : Key) :=
  decide (k.1.log2 = i ∧ k.2.1.log2 = j ∧ k.2.2.1.log2 = t)

def box (m X : Nat) (P : Nat → Bool) (i j t : Nat) :=
  (keys m X (Band.hi P X)).filter (matchesBox i j t)

def total (m X : Nat) (P : Nat → Bool) (i j t : Nat) :=
  weighted m (box m X P i j t)

variable {m X a c d e i j t : Nat} {P : Nat → Bool}

theorem cell_length (i : Nat) : (cell i).length = 2^i := List.length_range'

theorem mem_cell : a ∈ cell i ↔ 0 < a ∧ a.log2 = i := by
  simp only [cell,List.mem_range',Nat.one_mul]
  have l : 0 < 2^i := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨v,hv,e⟩
    have pa : 0 < a := by omega
    have h := (Nat.le_log2 (Nat.ne_of_gt pa) (k:=i)).mpr (by omega)
    have g := (Nat.log2_lt (Nat.ne_of_gt pa) (k:=i+1)).mpr (by rw [Nat.pow_succ]; omega)
    exact ⟨pa,by omega⟩
  · rintro ⟨pa,rfl⟩
    have h := Nat.log2_self_le (Nat.ne_of_gt pa)
    have g := Nat.lt_log2_self (n:=a)
    rw [Nat.pow_succ] at g
    exact ⟨a-2^a.log2,by omega,by omega⟩

theorem box_nd (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    (box m X P i j t).Nodup := by
  have nk : (keys m X (Band.hi P X)).Nodup := (grid_nd X).sublist List.filter_sublist
  exact nk.sublist List.filter_sublist

theorem mem_box : (a,c,d,e) ∈ box m X P i j t ↔
    (a,c,d,e) ∈ keys m X (Band.hi P X) ∧ a.log2 = i ∧ c.log2 = j ∧ d.log2 = t := by
  simp only [box,List.mem_filter,matchesBox,decide_eq_true_eq]

theorem key_bounds (h : (a,c,d,e) ∈ keys m X (Band.hi P X)) :
    0 < m ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    m*a*c*d*e ≤ 10*X ∧ m*a*a*d ≤ 5*X := by
  have v : IsCoordII m (out m a c d e) ⟨a,c,d,e⟩ := (mem_keys.mp h).1
  have n : out m a c d e ≤ X := (mem_keys.mp h).2.1
  have k := Nat.le_trans (all_edgesII v).2 (Nat.mul_le_mul_left 10 n)
  have w := Nat.le_trans v.coordinate_bounds.2.2.2.2 (Nat.mul_le_mul_left 5 n)
  obtain ⟨pm,_,pa,pc,pd,pe,_⟩ := v
  exact ⟨pm,pa,pc,pd,pe,k,w⟩

theorem box_bounds (h : (a,c,d,e) ∈ box m X P i j t) :
    0 < m ∧ a ∈ cell i ∧ c ∈ cell j ∧ d ∈ cell t ∧ 0 < e ∧
    m*side i j t*e ≤ 10*X ∧ m*(2^(2*i+t)) ≤ 5*X := by
  obtain ⟨hk,rfl,rfl,rfl⟩ := mem_box.mp h
  obtain ⟨pm,pa,pc,pd,pe,k,w⟩ := key_bounds hk
  have la := Nat.log2_self_le (Nat.ne_of_gt pa)
  have lc := Nat.log2_self_le (Nat.ne_of_gt pc)
  have ld := Nat.log2_self_le (Nat.ne_of_gt pd)
  refine ⟨pm,mem_cell.mpr ⟨pa,rfl⟩,mem_cell.mpr ⟨pc,rfl⟩,mem_cell.mpr ⟨pd,rfl⟩,pe,?_,?_⟩
  · unfold side
    rw [← Nat.mul_assoc m,← Nat.mul_assoc m]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m la) lc) ld)) k
  · rw [Nat.two_mul,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc m,← Nat.mul_assoc m]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m la) la) ld) w

theorem side_pow (i j t : Nat) : side i j t = 2^(i+j+t) := by
  rw [side,Nat.pow_add,Nat.pow_add]

theorem log_bounds (h : (a,c,d,e) ∈ box m X P i j t) :
    i+j+t ≤ X.log2+4 ∧ 2*i+t ≤ X.log2+3 := by
  obtain ⟨pm,_,_,_,pe,k,w⟩ := box_bounds h
  have u := Nat.le_trans (Nat.le_mul_of_pos_left _ pm)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ pe) k)
  rw [side_pow] at u
  have v := Nat.le_trans (Nat.le_mul_of_pos_left _ pm) w
  have top := Nat.lt_log2_self (n:=X)
  rw [Nat.pow_succ] at top
  constructor
  · apply Classical.byContradiction
    intro no
    have lower := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show X.log2+5 ≤ i+j+t by omega)
    rw [Nat.pow_add 2 X.log2] at lower
    change 2^X.log2*32 ≤ _ at lower
    omega
  · apply Classical.byContradiction
    intro no
    have lower := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show X.log2+4 ≤ 2*i+t by omega)
    rw [Nat.pow_add 2 X.log2] at lower
    change 2^X.log2*16 ≤ _ at lower
    omega

theorem nonempty_logs (h : box m X P i j t ≠ []) :
    0 < m ∧ i+j+t ≤ X.log2+4 ∧ 2*i+t ≤ X.log2+3 := by
  obtain ⟨⟨a,c,d,e⟩,hx⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr h)
  exact ⟨(box_bounds hx).1,log_bounds hx⟩

theorem outside_empty (h : X.log2+4 < i+j+t ∨ X.log2+3 < 2*i+t) :
    box m X P i j t = [] := by
  apply Classical.byContradiction
  intro ne
  have hx := nonempty_logs ne
  omega

def rectangle (i j t V : Nat) :=
  cross (cell i) fun _ =>
  cross (cell j) fun _ =>
  cross (cell t) fun _ =>
  List.range' 1 V

theorem constant_cross_length {A B : Type} (l : List A) (r : List B) :
    (cross l (fun _ => r)).length = l.length * r.length := by
  rw [cross_sum]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

theorem rectangle_length (i j t V : Nat) :
    (rectangle i j t V).length = side i j t * V := by
  simp only [rectangle,constant_cross_length,cell_length,List.length_range',side,Nat.mul_assoc]

theorem inside_rectangle :
    box m X P i j t ⊆ rectangle i j t (10*X/(m*side i j t)) := by
  rintro ⟨a,c,d,e⟩ h
  obtain ⟨pm,ha,hc,hd,pe,bound,_⟩ := box_bounds h
  have ps : 0 < side i j t := by rw [side_pow]; exact Nat.pow_pos (by decide)
  rw [Nat.mul_comm] at bound
  have up := (Nat.le_div_iff_mul_le (Nat.mul_pos pm ps)).mpr bound
  rw [rectangle,mem_cross,mem_cross,mem_cross,List.mem_range']
  exact ⟨ha,hc,hd,e-1,by omega,by omega⟩

theorem unweighted_bound (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    m * (box m X P i j t).length ≤ 10*X := by
  have le := (box_nd m X P i j t).length_le_of_subset inside_rectangle
  rw [rectangle_length] at le
  have b := Nat.mul_le_mul_left m le
  rw [← Nat.mul_assoc] at b
  exact Nat.le_trans b (Nat.mul_div_le _ _)

theorem weighted_bound (m : Nat) (l : List Key) : weighted m l ≤ 2*l.length := by
  rw [weighted_split]
  have weak : (chosen false m l).length ≤ l.length := List.length_filter_le _ _
  have strong : (chosen true m l).length ≤ l.length := List.length_filter_le _ _
  omega

theorem box_bound (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    m*total m X P i j t ≤ 20*X ∧ total m X P i j t ≤ 20*X := by
  have le := Nat.mul_le_mul_left m (weighted_bound m (box m X P i j t))
  rw [Nat.mul_left_comm] at le
  have e := unweighted_bound m X P i j t
  unfold total
  have b : m*weighted m (box m X P i j t) ≤ 20*X := by omega
  refine ⟨b,?_⟩
  by_cases ne : box m X P i j t ≠ []
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (nonempty_logs ne).1) b
  · have eq : box m X P i j t = [] := Classical.byContradiction ne
    rw [eq]
    exact Nat.zero_le _

def cellSum (i j t : Nat) (f : Nat → Nat → Nat → Nat) :=
  ((cell i).map fun a => ((cell j).map fun c => ((cell t).map fun d => f a c d).sum).sum).sum

def boxFibres (s : Bool) (m X : Nat) (P : Nat → Bool) (i j t : Nat) :=
  cross (cell i) fun a =>
  cross (cell j) fun c =>
  cross (cell t) fun d =>
  fibre s m X P a c d

theorem fibre_perm (s : Bool) (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    (chosen s m (box m X P i j t)).Perm (boxFibres s m X P i j t) := by
  have nd : (chosen s m (box m X P i j t)).Nodup :=
    (box_nd _ _ _ _ _ _).sublist List.filter_sublist
  have nf : (boxFibres s m X P i j t).Nodup :=
    ndcross (List.nodup_range' 1) fun _ => ndcross (List.nodup_range' 1) fun _ =>
      ndcross (List.nodup_range' 1) fun _ => fibre_nd _ _ _ _ _ _ _
  apply (List.perm_ext_iff_of_nodup nd nf).mpr
  rintro ⟨a,c,d,e⟩
  rw [mem_chosen,boxFibres,mem_cross,mem_cross,mem_cross,mem_fibre]
  constructor
  · rintro ⟨h,st⟩
    obtain ⟨_,ha,hc,hd,_⟩ := box_bounds h
    have k := (mem_box.mp h).1
    exact ⟨ha,hc,hd,k,fun w => (strict_iff k).mp (st w)⟩
  · rintro ⟨ha,hc,hd,k,st⟩
    exact ⟨mem_box.mpr ⟨k,(mem_cell.mp ha).2,(mem_cell.mp hc).2,(mem_cell.mp hd).2⟩,
      fun w => (strict_iff k).mpr (st w)⟩

theorem length_fibres (s : Bool) (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    (boxFibres s m X P i j t).length =
      cellSum i j t (fun a c d => (fibre s m X P a c d).length) := by
  simp only [boxFibres,cellSum,cross_sum]

theorem cellSum_add (i j t : Nat) (f g : Nat → Nat → Nat → Nat) :
    cellSum i j t (fun a c d => f a c d + g a c d) = cellSum i j t f + cellSum i j t g := by
  simp only [cellSum,sum_map_add]

theorem total_eq (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    total m X P i j t = cellSum i j t (multiplicity m X P) := by
  change weighted m (box m X P i j t) =
    cellSum i j t (fun a c d => (fibre false m X P a c d).length +
      (fibre true m X P a c d).length)
  rw [weighted_split,(fibre_perm false m X P i j t).length_eq,
    (fibre_perm true m X P i j t).length_eq,length_fibres,length_fibres,cellSum_add]

theorem cell_bound (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    let N := cellSum i j t (multiplicity m X P)
    m*N ≤ 20*X ∧ N ≤ 20*X ∧
      (0 < N → 0 < m ∧ i+j+t ≤ X.log2+4 ∧ 2*i+t ≤ X.log2+3) := by
  dsimp only
  rw [← total_eq]
  have b := box_bound m X P i j t
  refine ⟨b.1,b.2,fun h => nonempty_logs (m:=m) (X:=X) (P:=P) ?_⟩
  intro e
  rw [total,e] at h
  exact Nat.lt_irrefl 0 h

/-! Sufficient scale margins for the whole cell. These are tests on the
three bit indices and the parameters, with no condition on e. -/

def Safe (m X i j t M T : Nat) : Prop :=
  16*m*2^(2*i+t) ≤ X ∧ T < m*side i j t ∧ 16*T*m*side i j t*(M+1) ≤ X

theorem cell_edges (h : a ∈ cell i) : 2^i ≤ a ∧ a < 2*2^i := by
  obtain ⟨pa,rfl⟩ := mem_cell.mp h
  have up := Nat.lt_log2_self (n:=a)
  rw [Nat.pow_succ,Nat.mul_comm] at up
  exact ⟨Nat.log2_self_le (Nat.ne_of_gt pa),up⟩

theorem cell_scales (m : Nat) (ha : a ∈ cell i) (hc : c ∈ cell j) (hd : d ∈ cell t) :
    m*side i j t ≤ K m a c d ∧ K m a c d ≤ 8*m*side i j t ∧
      shift m a d ≤ 8*m*2^(2*i+t) := by
  obtain ⟨la,ua⟩ := cell_edges ha
  obtain ⟨lc,uc⟩ := cell_edges hc
  obtain ⟨ld,ud⟩ := cell_edges hd
  unfold K side shift
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.mul_assoc m,← Nat.mul_assoc m]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m la) lc) ld
  · calc
      _ ≤ m*(2*2^i)*(2*2^j)*(2*2^t) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.le_of_lt ua)) (Nat.le_of_lt uc))
        (Nat.le_of_lt ud)
      _ = _ := by grind
  · calc
      _ ≤ m*(2*2^i)*(2*2^i)*(2*2^t) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.le_of_lt ua)) (Nat.le_of_lt ua))
        (Nat.le_of_lt ud)
      _ = _ := by rw [Nat.two_mul i,Nat.pow_add,Nat.pow_add]; grind

theorem safe_interior {M T : Nat} (h : Safe m X i j t M T)
    (ha : a ∈ cell i) (hc : c ∈ cell j) (hd : d ∈ cell t) :
    Interior m X a c d M T := by
  obtain ⟨paid,large,room⟩ := h
  obtain ⟨lower,upper,b⟩ := cell_scales m ha hc hd
  refine ⟨?_,by omega,?_⟩
  · have e : 2*(8*m*2^(2*i+t)) = 16*m*2^(2*i+t) := by grind
    omega
  · calc
      _ ≤ 2*T*(8*m*side i j t)*(M+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = 16*T*m*side i j t*(M+1) := by grind
      _ ≤ X := room

theorem safe_log {M T r u h : Nat} (pm : 0 < m) (px : 0 < X)
    (smallM : m ≤ 2^r) (period : M+1 ≤ 2^u) (precision : T < 2^h)
    (lower : h ≤ i+j+t) (upperA : 2*i+t+r+4 ≤ X.log2)
    (upperK : i+j+t+h+r+u+4 ≤ X.log2) : Safe m X i j t M T := by
  have base := Nat.log2_self_le (Nat.ne_of_gt px)
  unfold Safe
  rw [side_pow]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 16*2^r*2^(2*i+t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ smallM)
      _ = 2^(2*i+t+r+4) := by
        rw [Nat.pow_add 2 (2*i+t+r),Nat.pow_add 2 (2*i+t)]
        change _ = _*16
        grind
      _ ≤ X := Nat.le_trans (Nat.pow_le_pow_right (by decide) upperA) base
  · exact Nat.lt_of_lt_of_le precision (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) lower) (Nat.le_mul_of_pos_left _ pm))
  · calc
      _ ≤ 16*2^h*2^r*2^(i+j+t)*2^u := Nat.mul_le_mul
        (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt precision)) smallM)) period
      _ = 2^(i+j+t+h+r+u+4) := by
        rw [Nat.pow_add 2 (i+j+t+h+r+u),Nat.pow_add 2 (i+j+t+h+r),
          Nat.pow_add 2 (i+j+t+h),Nat.pow_add 2 (i+j+t)]
        change _ = _*16
        grind
      _ ≤ X := Nat.le_trans (Nat.pow_le_pow_right (by decide) upperK) base

theorem safe_table {M T : Nat} (hM : 0 < M) (hT : 0 < T)
    (h : Safe m X i j t M T) (ha : a ∈ cell i) (hc : c ∈ cell j) (hd : d ∈ cell t)
    (ok : Nat → Bool) :
    let R := mass M ok
    let N := observed m X a c d (fun x => ok (x%M))
    Close (T*K m a c d*M*N) (T*X*R) (2*X*R) :=
  table_relative hM hT ok (safe_interior h ha hc hd)

theorem subbox_bound {l : List Key} (nd : l.Nodup) (sub : l ⊆ box m X P i j t) :
    m*weighted m l ≤ 20*X ∧ weighted m l ≤ 20*X := by
  have le := Nat.le_trans (weighted_bound m l)
    (Nat.mul_le_mul_left 2 (nd.length_le_of_subset sub))
  have u := Nat.mul_le_mul_left m le
  rw [Nat.mul_left_comm] at u
  have g := unweighted_bound m X P i j t
  have b : m*weighted m l ≤ 20*X := by omega
  refine ⟨b,?_⟩
  by_cases ne : box m X P i j t ≠ []
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (nonempty_logs ne).1) b
  · have e : box m X P i j t = [] := Classical.byContradiction ne
    rw [e,List.length_nil] at le
    omega

/-! Closed checks at the diagonal, at small k, and in a safe cell. -/
example : cell 0 = [1] := by decide
example : cell 2 = [4,5,6,7] := by decide
example : cellSum 0 0 0 (multiplicity 3 1 (fun _ => true)) = 1 := by decide
example : cellSum 1 0 0 (multiplicity 1 1 (fun _ => true)) = 2 := by decide
example : cellSum 0 0 0 (multiplicity 4 8 (Band.reduced 4 1 0)) = 2 := by decide
example : cellSum 0 0 0 (multiplicity 4 8 (fun _ => true)) = 4 := by decide
example : total 3 1 (fun _ => true) 0 0 0 = 1 := by
  rw [total_eq]
  decide
example : total 1 1 (fun _ => true) 1 0 0 = 2 := by
  rw [total_eq]
  decide
example : Safe 4 16384 2 1 0 3 8 := by unfold Safe side; decide
example : ¬Safe 4 16383 2 1 0 3 8 := by unfold Safe side; decide
example : total 1 0 (fun _ => true) 0 0 0 = 0 := by decide

/-! Dependency report for every public theorem. -/
#print axioms cell_length
#print axioms mem_cell
#print axioms box_nd
#print axioms mem_box
#print axioms key_bounds
#print axioms box_bounds
#print axioms side_pow
#print axioms log_bounds
#print axioms nonempty_logs
#print axioms outside_empty
#print axioms constant_cross_length
#print axioms rectangle_length
#print axioms inside_rectangle
#print axioms unweighted_bound
#print axioms weighted_bound
#print axioms box_bound
#print axioms fibre_perm
#print axioms length_fibres
#print axioms cellSum_add
#print axioms total_eq
#print axioms cell_bound
#print axioms cell_edges
#print axioms cell_scales
#print axioms safe_interior
#print axioms safe_log
#print axioms safe_table
#print axioms subbox_bound

end Egyptian.SecondBoundary
