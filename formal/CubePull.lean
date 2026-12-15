import CubeStretch

namespace Egyptian.CubePull
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval (Span width)
open Egyptian.CubePartition (Region Tile Covers cube origin band)
open Egyptian.CubeTagged (Partition Tagged Fine)
open Egyptian.CubeStretch

def Valid (I : Span) (t : Rat) (J : Span) :=
  J.lo ≤ I.lo ∧ I.lo ≤ t ∧ t ≤ I.hi ∧ I.hi ≤ J.hi

structure Division (D : Region) where
  cells : List Tile
  covers : Covers cells D
  valid : ∀ p ∈ cells, Valid p.cell.x p.tag.A D.x ∧ Valid p.cell.y p.tag.B D.y ∧
    Valid p.cell.z p.tag.C D.z

variable {R a b c : Rat}

theorem stretch_valid (x : 0 < a) {I J : Span} {t : Rat} (h : Valid I t J) :
    Valid (dilate a I) (a*t) (dilate a J) := by
  simpa only [Valid,dilate,order x] using h

def stretch {D : Region} (x : 0 < a) (y : 0 < b) (z : 0 < c) (p : Division D) :
    Division (CubeStretch.scale a b c D) where
  cells := p.cells.map (tile a b c)
  covers := cover_scale x y z p.covers
  valid := by
    intro t ht
    obtain ⟨q,v,rfl⟩ := List.mem_map.mp ht
    have h := p.valid q v
    exact ⟨stretch_valid x h.1,stretch_valid y h.2.1,stretch_valid z h.2.2⟩

theorem coord (I : Span) (t : Rat) : Valid I t (band 0 R) ↔ Tagged I t R := by
  simp only [Valid,Tagged,band];grind

def unitBox (p : Partition R) : Division (cube origin R) where
  cells := p.tiles
  covers := p.covers
  valid := by
    intro t h
    have v := p.valid _ h
    exact ⟨(coord _ _).mpr v.1,(coord _ _).mpr v.2.1,(coord _ _).mpr v.2.2⟩

def push (x : 0 < a) (y : 0 < b) (z : 0 < c) (p : Partition R) : Division (domain R a b c) :=
  stretch x y z (unitBox p)

theorem pull_valid (x : 0 < a) {I : Span} {t : Rat} (h : Valid I t (dilate a (band 0 R))) :
    Tagged (dilate (1/a) I) ((1/a)*t) R := by
  have u := stretch_valid (invpos x) h
  rw [undo_span x] at u
  exact (coord _ _).mp u

def pull (x : 0 < a) (y : 0 < b) (z : 0 < c) (q : Division (domain R a b c)) :
    Partition R where
  tiles := q.cells.map (tile (1/a) (1/b) (1/c))
  covers := by
    have h := cover_scale (invpos x) (invpos y) (invpos z) q.covers
    simpa only [domain,CubeStretch.scale,undo_span x,undo_span y,undo_span z] using h
  valid := by
    intro t ht
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp ht
    have v := q.valid _ h
    exact ⟨pull_valid x v.1,pull_valid y v.2.1,pull_valid z v.2.2⟩

theorem bijective (x : 0 < a) (y : 0 < b) (z : 0 < c) (q : Division (domain R a b c)) :
    (push x y z (pull x y z q)).cells = q.cells := by
  change (q.cells.map (tile (1/a) (1/b) (1/c))).map (tile a b c) = _
  simp only [List.map_map,Function.comp_def,tile_redo x y z]
  exact List.map_id _

theorem reverse (x : 0 < a) (y : 0 < b) (z : 0 < c) (p : Partition R) :
    (pull x y z (push x y z p)).tiles = p.tiles := by
  change (p.tiles.map (tile a b c)).map (tile (1/a) (1/b) (1/c)) = _
  simp only [List.map_map,Function.comp_def,tile_undo x y z]
  exact List.map_id _

def Mesh {D : Region} (q : Division D) (e : Rat) :=
  ∀ t ∈ q.cells, width t.cell.x ≤ e ∧ width t.cell.y ≤ e ∧ width t.cell.z ≤ e

theorem fine (x : 0 < a) (y : 0 < b) (z : 0 < c) (q : Division (domain R a b c))
    {e f : Rat} (m : Mesh q e) (u : e ≤ a*f) (v : e ≤ b*f) (w : e ≤ c*f) :
    Fine (pull x y z q) f := by
  intro t ht
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp ht
  have g {a : Rat} (x : 0 < a) {I : Span} (i : width I ≤ e) (j : e ≤ a*f) :
      width (dilate (1/a) I) ≤ f := by
    rw [width_scale (invpos x)]
    apply Rat.le_of_mul_le_mul_left _ x
    rw [redo x]
    exact Rat.le_trans i j
  have k := m p h
  exact ⟨g x k.1 u,g y k.2.1 v,g z k.2.2 w⟩

#print axioms bijective
#print axioms reverse
#print axioms fine
end Egyptian.CubePull
