import CubePartition

namespace Egyptian.CubePieces
open Egyptian.CubeMean Egyptian.CubeMatrix
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval (sum meet Span)
open Egyptian.CubePartition

theorem half_band (I : Span) (x : Rat) {s : Rat} (p : 0 ≤ s) :
    meet I (band x (2*s)) = meet I (band (x-s) s) + meet I (band (x+s) s) := by
  have a : band (x-s) s = ⟨x-2*s,x⟩ := by unfold band;congr 1 <;> grind
  have b : band (x+s) s = ⟨x,x+2*s⟩ := by unfold band;congr 1 <;> grind
  rw [a,b]
  exact CubeInterval.split_at I (by grind) (by grind)

theorem eight_cells (P : Region) (M : Mat) {s : Rat} (p : 0 ≤ s) (v : Rat) :
    overlap P (cube M (2*s))*v =
      8*avg (fun i j k => overlap P (cube (move M s i j k) s)*v) := by
  have a := half_band P.x M.A p
  have b := half_band P.y M.B p
  have c := half_band P.z M.C p
  simp only [overlap,cube,move,shift,avg,mid,Bool.false_eq_true,↓reduceIte,a,b,c,
    show ∀ x y : Rat, x+ -y=x-y by intro;intro;grind]
  grind

def piece (ps : List Tile) (f : Mat → Rat) (M : Mat) (r : Rat) :=
  sum ps (fun x => overlap x.cell (cube M r)*f x.tag)

theorem divide (ps : List Tile) (f : Mat → Rat) (M : Mat) {s : Rat} (p : 0 ≤ s) :
    piece ps f M (2*s) = 8*avg (fun i j k => piece ps f (move M s i j k) s) := by
  induction ps with
  | nil => unfold piece sum; simp only [List.map_nil,List.sum_nil,constant];grind
  | cons x xs ih =>
    have a := eight_cells x.cell M p (f x.tag)
    have t (Y : Mat) (r : Rat) :
        piece (x::xs) f Y r = overlap x.cell (cube Y r)*f x.tag+piece xs f Y r := by
      unfold piece sum;rw [List.map_cons,List.sum_cons]
    simp only [t]
    rw [a,ih]
    unfold avg mid;grind

theorem near_sum {xs : List Tile} {f g : Tile → Rat} {y e : Rat}
    (p : ∀ x ∈ xs, Near (f x) (g x*y) (g x*e)) :
    Near (sum xs f) (sum xs g*y) (sum xs g*e) := by
  induction xs with
  | nil => simp only [sum,List.map_nil,List.sum_nil,Near];grind
  | cons x xs ih =>
    have a := p x List.mem_cons_self
    have b := ih (fun z hz => p z (List.mem_cons_of_mem _ hz))
    simp only [sum,List.map_cons,List.sum_cons,Near] at a b ⊢
    grind

theorem local_bound (ps : List Tile) {R r : Rat} {M : Mat} (s : Covers ps (cube origin R))
    (p : 0 ≤ r) (h : Box M (R-r)) (f : Mat → Rat) (y e : Rat)
    (v : ∀ x ∈ ps, overlap x.cell (cube M r) ≠ 0 → Near (f x.tag) y e) :
    Near (piece ps f M r) ((2*r)^3*y) ((2*r)^3*e) := by
  unfold piece
  rw [← mass ps s p h]
  apply near_sum
  intro x hx
  by_cases t : overlap x.cell (cube M r)=0
  · rw [t];unfold Near;grind
  · exact ClassError.scale (Rat.mul_nonneg (Rat.mul_nonneg (CubeInterval.nonneg _ _)
      (CubeInterval.nonneg _ _)) (CubeInterval.nonneg _ _)) (v x hx t)

theorem child {M : Mat} {R r : Rat} (p : 0 ≤ r) (h : Box M (R-2*r)) (i j k : Bool) :
    Box (move M r i j k) (R-r) := by
  have a := shifted p M i j k
  simp only [Box,sub,Near] at a h ⊢;grind

#print axioms eight_cells
#print axioms divide
#print axioms local_bound
#print axioms child
end Egyptian.CubePieces
