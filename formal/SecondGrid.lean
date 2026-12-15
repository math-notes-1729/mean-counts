import SecondBoundary

/-! Shifted Type II grid. Enumerate in the order used by Volumes.second
and return coordinates in the order (log a, log c, log d). -/
namespace Egyptian.SecondGrid
open Egyptian.Finite

private def raw (n : Nat) : List (Nat × Nat × Nat) :=
  cross (List.range n) fun i =>
  cross (List.range (2*n-2*i)) fun t =>
  List.range (2*n-i-t)

private def translate (B : Nat) (x : Nat × Nat × Nat) :=
  (x.1+B,x.2.2+B,x.2.1+B)

def grid (n B : Nat) : List (Nat × Nat × Nat) :=
  (raw n).map (translate B)

theorem grid_nd (n B : Nat) : (grid n B).Nodup := by
  have h : (raw n).Nodup :=
    ndcross List.nodup_range fun _ => ndcross List.nodup_range fun _ => List.nodup_range
  apply ndmap h
  rintro ⟨i,t,j⟩ _ ⟨i',t',j'⟩ _ e
  simp only [translate,Prod.mk.injEq] at *
  omega

theorem grid_length (n B : Nat) : (grid n B).length = Volumes.second n := by
  simp only [grid,List.length_map,raw,cross_sum,List.length_range]
  rfl

theorem mem_grid {i j t n B : Nat} :
    (i,j,t) ∈ grid n B ↔ B ≤ i ∧ B ≤ j ∧ B ≤ t ∧
      2*i+t < 2*n+3*B ∧ i+j+t < 2*n+3*B := by
  rw [grid,List.mem_map]
  constructor
  · rintro ⟨⟨i',t',j'⟩,hx,e⟩
    simp only [raw,mem_cross,List.mem_range] at hx
    simp only [translate,Prod.mk.injEq] at e
    omega
  · intro h
    refine ⟨(i-B,t-B,j-B),?_,?_⟩
    · simp only [raw,mem_cross,List.mem_range]
      omega
    · simp only [translate,Prod.mk.injEq]
      omega

/-- Each key is assigned to its unique triple of bit indices. -/
def index (k : Second.Key) : Nat × Nat × Nat :=
  (k.1.log2,k.2.1.log2,k.2.2.1.log2)

theorem key_in_grid {m X : Nat} {P : Nat → Bool} {k : Second.Key}
    (h : k ∈ Second.keys m X (Band.hi P X)) :
    index k ∈ grid (X.log2/2+4) 0 := by
  rcases k with ⟨a,c,d,e⟩
  have mem : (a,c,d,e) ∈ SecondBoundary.box m X P a.log2 c.log2 d.log2 :=
    SecondBoundary.mem_box.mpr ⟨h,rfl,rfl,rfl⟩
  obtain ⟨hs,hd⟩ := SecondBoundary.log_bounds mem
  change (a.log2,c.log2,d.log2) ∈ _
  rw [mem_grid]
  omega

private theorem map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x+g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem exchange {α β : Type} (l : List α) (r : List β) (f : α → β → Nat) :
    (l.map fun x => (r.map (f x)).sum).sum =
      (r.map fun y => (l.map fun x => f x y).sum).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction r with
    | nil => rfl
    | cons y r ih => simp only [List.map_cons,List.sum_cons,Nat.zero_add]; exact ih
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,map_add,ih]

private theorem hit_sum {α : Type} [DecidableEq α] (l : List α)
    (x : α) (w : Nat) (nd : l.Nodup) :
    (l.map fun u => if x = u then w else 0).sum = if x ∈ l then w else 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨ny,nl⟩ := List.nodup_cons.mp nd
    by_cases e : x = y
    · subst x
      simp [ih nl,ny]
    · simp [e,ih nl]

def contribution (m : Nat) (u : Nat × Nat × Nat) (k : Second.Key) :=
  if index k = u then weight (Second.row m k).2 else 0

theorem filtered_sum (m : Nat) (u : Nat × Nat × Nat) (l : List Second.Key) :
    SecondWindow.weighted m (l.filter (SecondBoundary.matchesBox u.1 u.2.1 u.2.2)) =
      (l.map (contribution m u)).sum := by
  have test (k : Second.Key) :
      SecondBoundary.matchesBox u.1 u.2.1 u.2.2 k = true ↔ index k = u := by
    rcases u with ⟨i,j,t⟩
    simp only [SecondBoundary.matchesBox,decide_eq_true_eq,index,Prod.mk.injEq]
  unfold SecondWindow.weighted
  induction l with
  | nil => rfl
  | cons k l ih =>
    by_cases e : index k = u
    · have h := (test k).mpr e
      simp [h,ih,contribution,e]
    · have h := mt (test k).mp e
      simp [h,ih,contribution,e]

/-- Exchange the sum over box indices with the sum over the real keys.
No key is lost or counted twice, including keys of weight one. -/
theorem sum_grid (m X : Nat) (P : Nat → Bool) :
    ((grid (X.log2/2+4) 0).map (fun u =>
      SecondBoundary.total m X P u.1 u.2.1 u.2.2)).sum =
    Second.labelSum m X (Band.hi P X) := by
  let g := grid (X.log2/2+4) 0
  let l := Second.keys m X (Band.hi P X)
  calc
    _ = (g.map fun u => (l.map (contribution m u)).sum).sum := by
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      exact fun u _ => filtered_sum m u l
    _ = (l.map fun k => (g.map fun u => contribution m u k).sum).sum :=
      exchange g l (contribution m)
    _ = _ := by
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro k hk
      exact (hit_sum g (index k) (weight (Second.row m k).2) (grid_nd _ _)).trans
        (ite_eq_left (key_in_grid hk))

example : grid 0 7 = [] := by decide
example : grid 1 0 = [(0,0,0),(0,1,0),(0,0,1)] := by decide
example : grid 1 2 = [(2,2,2),(2,3,2),(2,2,3)] := by decide
example : (grid 2 3).length = 15 := by decide
example : (2,2,4) ∉ grid 1 2 := by decide
example : (2,4,2) ∉ grid 1 2 := by decide

#print axioms grid_nd
#print axioms grid_length
#print axioms mem_grid
#print axioms key_in_grid
#print axioms filtered_sum
#print axioms sum_grid

end Egyptian.SecondGrid
