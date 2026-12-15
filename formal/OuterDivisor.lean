import FirstWindow
import FirstLift
import FirstGrid
import SecondBoundary

namespace Egyptian.OuterDivisor
open Egyptian.Finite Egyptian.FirstLift Egyptian.FirstWindow Egyptian.FirstGrid
set_option maxHeartbeats 1700000

variable {A B F R m X i j t a D f c : Nat} {P : Nat → Bool}

/-- Here B is the lower end of the D interval, R the lower end of a divisor interval. -/
def rows (A B v : Nat) := triples 1 0 v 0 0 (A-1) A (B-1) B
def labels (A B R : Nat) := cross (List.range' R (16*R)) (rows A B)

theorem count_rows {v : Nat} (pr : 0 < R) (lo : R ≤ v) (rb : R ≤ B) (A : Nat) :
    R*(rows A B v).length ≤ 2*A*B := by
  have pv := Nat.lt_of_lt_of_le pr lo
  have ok : Compatible 1 0 0 0 0 := by unfold Compatible;decide
  have h := (linear_count (by decide) pv ok (by rw [Nat.mod_one,Nat.mod_one])
    (A-1) A (B-1) B).1
  have b : (bases 1 0 v (A-1) A).length ≤ A := by
    unfold bases
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range')
  rw [Nat.one_mul] at h
  change v*(rows A B v).length ≤ _ at h
  have le : v*(rows A B v).length ≤ B*A+v*A := Nat.le_trans h (Nat.add_le_add
    (Nat.mul_le_mul_left B b) (Nat.mul_le_mul_left v b))
  have u := Nat.mul_le_mul_left R le
  have d := Nat.mul_le_mul_right (B*A) lo
  have e := Nat.mul_le_mul_right (v*A) rb
  apply Nat.le_of_mul_le_mul_left _ pv
  grind

theorem count_labels (pr : 0 < R) (rb : R ≤ B) (A : Nat) :
    (labels A B R).length ≤ 32*A*B := by
  have h (l : List Nat) (v : ∀ w ∈ l, R ≤ w) :
      R*(l.map (fun w => (rows A B w).length)).sum ≤ l.length*(2*A*B) := by
    induction l with
    | nil => simp
    | cons w l ih =>
      have t := ih (fun x hx => v x (List.mem_cons_of_mem _ hx))
      have g := count_rows pr (v w List.mem_cons_self) rb A
      rw [List.map_cons,List.length_cons,List.sum_cons,Nat.mul_add,Nat.succ_mul]
      omega
  have e := h (List.range' R (16*R)) (fun w hw => (List.mem_range'_1.mp hw).1)
  rw [List.length_range'] at e
  unfold labels
  rw [cross_sum]
  exact Nat.le_of_mul_le_mul_left (c := R) (by grind) pr

def swap (dual : Bool) (k : Boxes.Key) :=
  let a := k.1
  let D := k.2.1
  let f := k.2.2.1
  let e := E a D f
  if dual then ((e,a,D,f),k.2.2.2) else ((f,a,D,e),k.2.2.2)

theorem injective (dual : Bool) : Function.Injective (swap dual) := by
  rintro ⟨a,D,f,c⟩ ⟨a',D',f',c'⟩
  cases dual <;> simp [swap] <;> grind

theorem edges (h : (a,D,f,c) ∈ box m X P (i+2) (j+1) t) :
    Base m a D f ∧ 2^i ≤ a ∧ a < 2*2^i ∧ 2^j ≤ D ∧ D < 2*2^j ∧
      2^t ≤ f ∧ f < 2*2^t ∧ 0 < c ∧ c ≤ 4*X/(2^i*2^j) := by
  obtain ⟨key,ai,dj,ft⟩ := mem_box.mp h
  have bv := (valid_iff.mp (Boxes.mem_keys.mp key).1).1
  obtain ⟨a0,a1⟩ := SecondBoundary.cell_edges
    (SecondBoundary.mem_cell.mpr ⟨bv.2.1,show a.log2 = i by omega⟩)
  obtain ⟨d0,d1⟩ := SecondBoundary.cell_edges
    (SecondBoundary.mem_cell.mpr ⟨bv.2.2.1,show D.log2 = j by omega⟩)
  obtain ⟨f0,f1⟩ := SecondBoundary.cell_edges (SecondBoundary.mem_cell.mpr ⟨bv.2.2.2.1,ft⟩)
  have cg : (a,D,f,c) ∈ Boxes.grid X := (List.mem_filter.mp key).1
  simp only [Boxes.grid,mem_cross,mem_pos,List.mem_filter,decide_eq_true_eq] at cg
  obtain ⟨pc,cl⟩ := cg.2.2.2
  refine ⟨bv,a0,a1,d0,d1,f0,f1,pc,?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))).mpr
  exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.mul_le_mul a0 d0))
    ((Nat.le_div_iff_mul_le (Nat.mul_pos bv.2.1 bv.2.2.1)).mp cl)

#print axioms count_rows
#print axioms count_labels
#print axioms injective
#print axioms edges
end Egyptian.OuterDivisor
