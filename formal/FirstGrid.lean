import BandSum

/-! Exact dyadic disintegration of Type I keys, with D=m*d.
The two shifts are part of the index. The domain uses the same strict
upper faces, and the same order of summation, as Volumes.first. -/
set_option autoImplicit false
set_option warningAsError true
namespace Egyptian.FirstGrid

open Egyptian.Finite

def grid (n : Nat) : List (Nat × Nat × Nat) :=
  cross (List.range (2*n)) fun i =>
  cross (List.range (2*n-i)) fun j =>
  List.range (min (2*n) (2*i+j))

theorem grid_nd (n : Nat) : (grid n).Nodup :=
  ndcross List.nodup_range fun _ => ndcross List.nodup_range fun _ => List.nodup_range

theorem grid_length (n : Nat) : (grid n).length = Volumes.first n := by
  simp only [grid,cross_sum,List.length_range]
  rfl

theorem mem_grid {i j t n : Nat} :
    (i,j,t) ∈ grid n ↔ i+j<2*n ∧ t<min (2*n) (2*i+j) := by
  simp only [grid,mem_cross,List.mem_range]
  omega

/-- A key is (a,D,f,c), even when m is not four. -/
def index (k : Boxes.Key) : Nat × Nat × Nat :=
  (k.1.log2+2,k.2.1.log2+1,k.2.2.1.log2)

def matchesBox (i j t : Nat) (k : Boxes.Key) := decide (index k = (i,j,t))

def box (m X : Nat) (P : Nat → Bool) (i j t : Nat) : List Boxes.Key :=
  (Boxes.keys m X (Band.hi P X)).filter (matchesBox i j t)

def total (m X : Nat) (P : Nat → Bool) (i j t : Nat) : Nat :=
  ((box m X P i j t).map fun k => weight (Boxes.row m k).2).sum

variable {m X a D f c i j t : Nat} {P : Nat → Bool}

theorem mem_box :
    (a,D,f,c) ∈ box m X P i j t ↔
      (a,D,f,c) ∈ Boxes.keys m X (Band.hi P X) ∧
      a.log2+2=i ∧ D.log2+1=j ∧ f.log2=t := by
  simp only [box,List.mem_filter,matchesBox,decide_eq_true_eq,index,Prod.mk.injEq]

theorem box_nd (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    (box m X P i j t).Nodup := by
  have nd : (Boxes.keys m X (Band.hi P X)).Nodup :=
    (Boxes.grid_nd X).sublist List.filter_sublist
  exact nd.sublist List.filter_sublist

/-- These elementary bounds apply to the whole search grid before any
validity or interval filter. In particular they include a=D=1, f=2. -/
theorem raw_bounds (h : (a,D,f,c) ∈ Boxes.grid X) :
    0<a ∧ 0<D ∧ 0<f ∧ a*D ≤ 4*X ∧ f ≤ 3*X ∧ f ≤ a*a*D+1 := by
  simp only [Boxes.grid,mem_cross,mem_pos,List.mem_filter,decide_eq_true_eq] at h
  obtain ⟨⟨pa,_⟩,⟨pd,ad⟩,⟨⟨pf,u⟩,_⟩,_⟩ := h
  have l := (Nat.le_div_iff_mul_le pa).mp ad
  rw [Nat.mul_comm] at l
  exact ⟨pa,pd,pf,l,(Nat.le_min.mp u).2,(Nat.le_min.mp u).1⟩

private theorem small_log {r : Nat} (h : 2^r ≤ 4*X) : r ≤ X.log2+2 := by
  have v := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=X)) (by decide : 0<4)
  have e : 4 * 2^(X.log2+1) = 2^(X.log2+3) := by
    rw [show X.log2+3=X.log2+1+2 by omega,Nat.pow_add 2 (X.log2+1),Nat.mul_comm]
  rw [e] at v
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt h v)
  omega

/-- Strictness is retained at the face determined by a^2 D + 1. -/
theorem raw_logs (h : (a,D,f,c) ∈ Boxes.grid X) :
    a.log2 + D.log2 ≤ X.log2+2 ∧ f.log2 ≤ X.log2+2 ∧
    f.log2 ≤ 2*a.log2+D.log2+3 := by
  obtain ⟨pa,pd,pf,ad,fx,fa⟩ := raw_bounds h
  have la := Nat.log2_self_le (Nat.ne_of_gt pa)
  have ld := Nat.log2_self_le (Nat.ne_of_gt pd)
  have lf := Nat.log2_self_le (Nat.ne_of_gt pf)
  refine ⟨small_log ?_,small_log (Nat.le_trans lf (by omega)),?_⟩
  · rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul la ld) ad
  · have ua := Nat.lt_log2_self (n:=a)
    have ud := Nat.lt_log2_self (n:=D)
    have sq := Nat.mul_lt_mul_of_lt_of_le ua (Nat.le_of_lt ua) (Nat.pow_pos (by decide))
    have prod := Nat.mul_lt_mul_of_lt_of_le sq (Nat.le_of_lt ud) (Nat.pow_pos (by decide))
    rw [←Nat.pow_add,←Nat.pow_add] at prod
    have le := Nat.le_trans lf (Nat.le_trans fa prod)
    have b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le
    omega

theorem log_bounds (h : (a,D,f,c) ∈ box m X P i j t) :
    2 ≤ i ∧ 1 ≤ j ∧ i+j ≤ X.log2+5 ∧ t ≤ X.log2+2 ∧ t+2 ≤ 2*i+j := by
  obtain ⟨hk,rfl,rfl,rfl⟩ := mem_box.mp h
  have b := raw_logs (List.mem_filter.mp hk).1
  omega

theorem key_in_grid {k : Boxes.Key} (h : k ∈ Boxes.keys m X (Band.hi P X)) :
    index k ∈ grid (X.log2/2+4) := by
  rcases k with ⟨a,D,f,c⟩
  have b := raw_logs (List.mem_filter.mp h).1
  rw [index,mem_grid]
  change a.log2+2+(D.log2+1)<2*(X.log2/2+4) ∧
    f.log2<min (2*(X.log2/2+4)) (2*(a.log2+2)+(D.log2+1))
  omega

/-- The upper and lower endpoint tests and the user's predicate are
simultaneous tests on the reconstructed denominator of a valid key. -/
theorem mem_box_exact {k : Boxes.Key} :
    k ∈ box m X P i j t ↔
      Boxes.valid m k ∧ X/2 < Boxes.num k ∧ Boxes.num k ≤ X ∧
      P (Boxes.num k) = true ∧ index k = (i,j,t) := by
  simp only [box,List.mem_filter,Boxes.mem_keys,Band.hi,Bool.and_eq_true,
    matchesBox,decide_eq_true_eq]
  grind

theorem box_disjoint {k : Boxes.Key} {i' j' t' : Nat}
    (h : k ∈ box m X P i j t) (g : k ∈ box m X P i' j' t') :
    (i,j,t) = (i',j',t') := by
  have l : index k = (i,j,t) := of_decide_eq_true (List.mem_filter.mp h).2
  have r : index k = (i',j',t') := of_decide_eq_true (List.mem_filter.mp g).2
  exact l.symm.trans r

/-- A key outside the specified triple contributes zero. The weight
comes from the realized row, so a tie still contributes exactly one. -/
def contribution (m : Nat) (u : Nat × Nat × Nat) (k : Boxes.Key) : Nat :=
  if index k = u then weight (Boxes.row m k).2 else 0

theorem filtered_sum (m X : Nat) (P : Nat → Bool) (u : Nat × Nat × Nat) :
    total m X P u.1 u.2.1 u.2.2 =
      ((Boxes.keys m X (Band.hi P X)).map (contribution m u)).sum := by
  rcases u with ⟨i,j,t⟩
  unfold total box
  induction Boxes.keys m X (Band.hi P X) with
  | nil => rfl
  | cons k l ih =>
    by_cases e : index k=(i,j,t) <;> simp [matchesBox,contribution,e] at ih ⊢ <;> exact ih

private theorem add_sums {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs <;> simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] <;> omega

private theorem once (m : Nat) (k : Boxes.Key) (xs : List (Nat × Nat × Nat))
    (nd : xs.Nodup) :
    (xs.map (fun u => contribution m u k)).sum =
      if index k ∈ xs then weight (Boxes.row m k).2 else 0 := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih hl]
    by_cases e : index k=x
    · simp [contribution,e,hx]
    · simp [contribution,e]

theorem partition_sum (m : Nat) (xs : List (Nat × Nat × Nat)) (l : List Boxes.Key)
    (nd : xs.Nodup) (inside : ∀ k ∈ l, index k ∈ xs) :
    (xs.map (fun u => (l.map (contribution m u)).sum)).sum =
      (l.map fun k => weight (Boxes.row m k).2).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    clear inside nd
    induction xs <;> simp_all
  | cons k l ih =>
    have h := inside k List.mem_cons_self
    have tail := ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,add_sums,once m k xs nd,tail,h,ite_true]

/-- All actual Type I labels with X/2 < n ≤ X passing P, exactly once
in their shifted cells and with their original ordering weights. -/
theorem sum_grid (m X : Nat) (P : Nat → Bool) :
    ((grid (X.log2/2+4)).map (fun u => total m X P u.1 u.2.1 u.2.2)).sum =
      Boxes.labelSum m X (Band.hi P X) := by
  let xs := grid (X.log2/2+4)
  let l := Boxes.keys m X (Band.hi P X)
  calc
    _ = (xs.map (fun u => (l.map (contribution m u)).sum)).sum := by
      apply congrArg List.sum
      exact List.map_inj_left.mpr (fun u _ => filtered_sum m X P u)
    _ = _ := partition_sum m xs l (grid_nd _) (fun _ h => key_in_grid h)

example : grid 0 = [] := by decide
example : grid 1 = [(0,1,0),(1,0,0),(1,0,1)] := by decide
example : (1,1,0) ∉ grid 1 := by decide
example : (1,0,2) ∉ grid 2 := by decide
example : index (1,1,2,3) = (2,1,1) := by decide

#print axioms grid_nd
#print axioms grid_length
#print axioms mem_grid
#print axioms mem_box
#print axioms box_nd
#print axioms raw_bounds
#print axioms raw_logs
#print axioms log_bounds
#print axioms key_in_grid
#print axioms mem_box_exact
#print axioms box_disjoint
#print axioms filtered_sum
#print axioms partition_sum
#print axioms sum_grid

end Egyptian.FirstGrid
