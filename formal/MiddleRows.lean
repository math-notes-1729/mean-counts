import LinearBoxes
import FirstReduction

/-! Eliminate the c coordinate and all congruence and ordering tests
from the remaining upper-bound problem. -/
namespace Egyptian.OuterDivisor
open Egyptian.Finite Egyptian.FirstGrid Egyptian.FirstWalls Egyptian.Fourth
open Egyptian.SecondBoundary (cell mem_cell)
set_option maxHeartbeats 1700000

def middle (i j t : Nat) :=
  (cross (cell i) (fun _ => cross (cell j) (fun _ => cell t))).filter
    (fun u => decide (u.2.2 ∣ u.1*u.1*u.2.1+1))

def MiddleRows :=
  ∃ C : Nat, ∀ i j t : Nat, j < t → t < 2*i →
    (middle i j t).length ≤ C*(2^i*2^j)

variable {m q r X i j t : Nat} {P : Nat → Bool}

theorem middle_spec {a D f : Nat} :
    (a,D,f) ∈ middle i j t ↔ (0 < a ∧ a.log2 = i) ∧
      (0 < D ∧ D.log2 = j) ∧ (0 < f ∧ f.log2 = t) ∧ f ∣ a*a*D+1 := by
  simp only [middle,List.mem_filter,mem_cross,mem_cell,decide_eq_true_eq]
  grind

theorem middle_nd (i j t : Nat) : (middle i j t).Nodup :=
  (ndcross (List.nodup_range' 1) fun _ =>
    ndcross (List.nodup_range' 1) fun _ => List.nodup_range' 1).sublist List.filter_sublist

theorem to_rows {C : Nat} (h : (middle i j t).length ≤ C*(2^i*2^j))
    (m X : Nat) (P : Nat → Bool) :
    total m X P (i+2) (j+1) t ≤ 8*C*X := by
  let l := box m X P (i+2) (j+1) t
  let g := fun k : Boxes.Key => ((k.1,k.2.1,k.2.2.1),k.2.2.2)
  have nd : (l.map g).Nodup := by
    apply ndmap (box_nd _ _ _ _ _ _)
    rintro ⟨a,D,f,c⟩ _ ⟨a',D',f',c'⟩ _
    simp [g];grind
  have sub : l.map g ⊆ cross (middle i j t) (fun _ => List.range' 1 (4*X/(2^i*2^j))) := by
    intro k hk
    obtain ⟨⟨a,D,f,c⟩,v,rfl⟩ := List.mem_map.mp hk
    obtain ⟨b,_,_,_,_,_,_,pc,cl⟩ := edges v
    obtain ⟨_,u,w,x⟩ := mem_box.mp v
    simp only [g,mem_cross,middle_spec,List.mem_range'_1]
    exact ⟨⟨⟨b.2.1,by omega⟩,⟨b.2.2.1,by omega⟩,⟨b.2.2.2.1,x⟩,b.2.2.2.2.2⟩,by omega,by omega⟩
  have e := nd.length_le_of_subset sub
  rw [List.length_map,SecondBoundary.constant_cross_length,List.length_range'] at e
  have a := Nat.le_trans e (Nat.mul_le_mul_right _ h)
  have b := Nat.mul_le_mul_left C (Nat.mul_div_le (4*X) (2^i*2^j))
  have z : l.length ≤ 4*C*X := by grind
  change FirstWindow.weighted m l ≤ _
  rw [FirstWindow.weighted_split]
  have p : (FirstWindow.chosen false m l).length ≤ l.length := List.length_filter_le _ _
  have u : (FirstWindow.chosen true m l).length ≤ l.length := List.length_filter_le _ _
  grind

theorem empty (h : i < 2 ∨ j < 1) (m X t : Nat) (P : Nat → Bool) :
    total m X P i j t = 0 := by
  have e : box m X P i j t = [] := by
    cases l : box m X P i j t with
    | nil => rfl
    | cons k _ =>
      rcases k with ⟨a,D,f,c⟩
      have g : (a,D,f,c) ∈ box m X P i j t := by rw [l];simp
      have v := log_bounds g
      omega
  rw [total,e]
  rfl

theorem upper (h : MiddleRows) :
    ∃ C : Nat, ∀ m X i j t : Nat, ∀ P : Nat → Bool, total m X P i j t ≤ C*X := by
  obtain ⟨C,e⟩ := h
  refine ⟨256+8*C,fun m X i j t P => ?_⟩
  rw [Nat.add_mul]
  by_cases u : i < 2 ∨ j < 1
  · rw [empty u];omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ i)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ j)
  rw [Nat.add_comm 2 i,Nat.add_comm 1 j]
  by_cases v : t ≤ j
  · exact Nat.le_trans (small_f v m X i P) (Nat.le_add_right _ _)
  by_cases w : 2*i ≤ t
  · exact Nat.le_trans (small_e w m X j P) (Nat.le_add_right _ _)
  exact Nat.le_trans (to_rows (e i j t (by omega) (by omega)) m X P) (Nat.le_add_left _ _)

def InteriorMean (m q r : Nat) := ∀ s : Nat, 2 ≤ s → ∃ B, ∀ Y : Nat, B ≤ Y → ∃ A,
    ∀ X : Nat, A ≤ X → ∀ z ∈ grid (outer X), walls X s z = false →
      Err ↑s (↑q*(↑m*↑(rowValue m q r X z))) (↑X*target m q r Y) ↑X

theorem local_input (h : MiddleRows) (g : InteriorMean m q r) : LocalInput m q r := by
  obtain ⟨C,p⟩ := upper h
  refine ⟨⟨q*(m*C),0,fun X _ z _ => ?_⟩,g⟩
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p m X z.1 z.2.1 z.2.2 _))

#print axioms middle_spec
#print axioms middle_nd
#print axioms to_rows
#print axioms upper
#print axioms local_input
end Egyptian.OuterDivisor
