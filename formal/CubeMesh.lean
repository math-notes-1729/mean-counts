import CubeTagged

namespace Egyptian.CubeMesh
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval (Span flag sum width)
open Egyptian.CubePartition (Tile Region indicator cube origin)
open Egyptian.CubeTagged (Tagged Partition Fine)

def point (s h : Rat) (i : Nat) := s+↑i*h
def seg (s h : Rat) (i : Nat) : Span := ⟨point s h i,point s h (i+1)⟩
def tag (s h t : Rat) (i : Nat) := point s h i + t*h

theorem row (s : Rat) {h : Rat} (p : 0 ≤ h) (m : Nat) (x : Rat) :
    sum (List.range m) (fun i => flag (seg s h i) x) = flag ⟨s,point s h m⟩ x := by
  unfold sum
  induction m with
  | zero => simp only [flag,List.range_zero,List.map_nil,List.sum_nil,point];grind
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) p
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,flag,seg,point,
      Rat.natCast_add]
    grind

def tile (s h t : Rat) (i j k : Nat) : Tile :=
  ⟨⟨seg s h i,seg s h j,seg s h k⟩,⟨tag s h t i,tag s h t j,tag s h t k⟩⟩

def grid (s h t : Rat) (m : Nat) : List Tile :=
  (List.range m).flatMap fun i => (List.range m).flatMap fun j =>
    (List.range m).map (tile s h t i j)

theorem nested {α β : Type} (xs : List α) (g : α → List β) (f : β → Rat) :
    sum (xs.flatMap g) f = sum xs (fun i => sum (g i) f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold sum at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem maps {α β : Type} (xs : List α) (g : α → β) (f : β → Rat) :
    sum (xs.map g) f = sum xs (fun i => f (g i)) := by
  unfold sum;rw [List.map_map];rfl

theorem left (xs : List Nat) (f : Nat → Rat) (c : Rat) :
    sum xs (fun x => c*f x) = c*sum xs f := by
  rw [Rat.mul_comm c (sum xs f),← CubeInterval.sum_mul]
  apply CubeInterval.congr;intro _ _;exact Rat.mul_comm _ _

theorem coverage (s : Rat) {h : Rat} (p : 0 ≤ h) (t : Rat) (m : Nat) (Y : Mat) :
    sum (grid s h t m) (fun a => indicator a.cell Y) =
      indicator ⟨⟨s,point s h m⟩,⟨s,point s h m⟩,⟨s,point s h m⟩⟩ Y := by
  simp only [grid,nested,maps,tile,indicator,left,CubeInterval.sum_mul,row s p]

theorem valid {R h t : Rat} {i m : Nat} (p : 0 ≤ h) (a : 0 ≤ t) (b : t ≤ 1)
    (endp : point (-R) h m = R) (u : i < m) :
    Tagged (seg (-R) h i) (tag (-R) h t i) R := by
  have x := Rat.mul_nonneg (Rat.natCast_nonneg (a:=i)) p
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show i+1 ≤ m from u)) p
  have z := Rat.mul_nonneg a p
  have w := Rat.mul_le_mul_of_nonneg_right b p
  simp only [Tagged,seg,tag,point,Rat.natCast_add] at endp y ⊢
  grind

theorem each {s h t : Rat} {m : Nat} {x : Tile} (hx : x ∈ grid s h t m) :
    ∃ i j k, i < m ∧ j < m ∧ k < m ∧ tile s h t i j k=x := by
  obtain ⟨i,u,v⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,w,y⟩ := List.mem_flatMap.mp v
  obtain ⟨k,b,z⟩ := List.mem_map.mp y
  exact ⟨i,j,k,List.mem_range.mp u,List.mem_range.mp w,List.mem_range.mp b,z⟩

theorem edge (s : Rat) {h : Rat} (p : 0 ≤ h) (i : Nat) : width (seg s h i) = h := by
  simp only [width,seg,point,Rat.natCast_add];grind

#print axioms row
#print axioms coverage
#print axioms valid
end Egyptian.CubeMesh
