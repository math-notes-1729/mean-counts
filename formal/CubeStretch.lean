import CubeMesh

namespace Egyptian.CubeStretch
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval (Span width flag sum)
open Egyptian.CubePartition (Region Tile Covers indicator cube origin band)
open Egyptian.CubeTagged (Partition Tagged Fine)
open Egyptian.Harmonic (posmul)

def dilate (a : Rat) (I : Span) : Span := ⟨a*I.lo,a*I.hi⟩
def scale (a b c : Rat) (P : Region) :=
  Region.mk (dilate a P.x) (dilate b P.y) (dilate c P.z)
def point (a b c : Rat) (Y : Mat) : Mat := ⟨a*Y.A,b*Y.B,c*Y.C⟩
def tile (a b c : Rat) (t : Tile) : Tile := ⟨scale a b c t.cell,point a b c t.tag⟩

def domain (R a b c : Rat) := scale a b c (cube origin R)

theorem order {a : Rat} (p : 0 < a) (x y : Rat) : a*x ≤ a*y ↔ x ≤ y :=
  ⟨fun h => Rat.le_of_mul_le_mul_left h p,fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt p)⟩

theorem strict {a : Rat} (p : 0 < a) (x y : Rat) : a*x < a*y ↔ x < y := by
  rw [← Rat.not_le,order p,Rat.not_le]

theorem flag_scale {a : Rat} (p : 0 < a) (I : Span) (x : Rat) :
    flag (dilate a I) (a*x) = flag I x := by
  simp only [flag,dilate,order p,strict p]

theorem width_scale {a : Rat} (p : 0 < a) (I : Span) :
    width (dilate a I) = a*width I := by
  simp only [width,dilate,order p];split <;> grind

theorem indicator_scale {a b c : Rat} (x : 0 < a) (y : 0 < b) (z : 0 < c) (P : Region) (Y : Mat) :
    indicator (scale a b c P) (point a b c Y) = indicator P Y := by
  simp only [indicator,scale,point,flag_scale x,flag_scale y,flag_scale z]

theorem volume_scale {a b c : Rat} (x : 0 < a) (y : 0 < b) (z : 0 < c) (P : Region) :
    CubePartition.size (scale a b c P) = a*b*c * CubePartition.size P := by
  simp only [CubePartition.size,scale,width_scale x,width_scale y,width_scale z]
  grind

theorem cover_scale {a b c : Rat} (x : 0 < a) (y : 0 < b) (z : 0 < c)
    {ps : List Tile} {D : Region} (h : Covers ps D) :
    Covers (ps.map (tile a b c)) (scale a b c D) := by
  intro Y
  let Z : Mat := ⟨Y.A/a,Y.B/b,Y.C/c⟩
  have t : point a b c Z = Y := by
    unfold point Z
    rw [Rat.mul_comm a,Rat.mul_comm b,Rat.mul_comm c,Rat.div_mul_cancel (Rat.ne_of_gt x),
      Rat.div_mul_cancel (Rat.ne_of_gt y),Rat.div_mul_cancel (Rat.ne_of_gt z)]
  rw [← t,CubeMesh.maps]
  simp only [tile,indicator_scale x y z]
  exact h Z

theorem undo {a : Rat} (x : 0 < a) (t : Rat) : (1/a)*(a*t)=t := by
  rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt x),Rat.one_mul]

theorem redo {a : Rat} (x : 0 < a) (t : Rat) : a*((1/a)*t)=t := by
  rw [← Rat.mul_assoc,Rat.mul_comm a,Rat.div_mul_cancel (Rat.ne_of_gt x),Rat.one_mul]

theorem undo_span {a : Rat} (x : 0 < a) (I : Span) : dilate (1/a) (dilate a I) = I := by
  simp only [dilate,undo x]

theorem redo_span {a : Rat} (x : 0 < a) (I : Span) : dilate a (dilate (1/a) I) = I := by
  simp only [dilate,redo x]

theorem tile_undo {a b c : Rat} (x : 0 < a) (y : 0 < b) (z : 0 < c) (p : Tile) :
    tile (1/a) (1/b) (1/c) (tile a b c p) = p := by
  simp only [tile,scale,point,undo_span x,undo_span y,undo_span z,undo x,undo y,undo z]

theorem tile_redo {a b c : Rat} (x : 0 < a) (y : 0 < b) (z : 0 < c) (p : Tile) :
    tile a b c (tile (1/a) (1/b) (1/c) p) = p := by
  simp only [tile,scale,point,redo_span x,redo_span y,redo_span z,redo x,redo y,redo z]

theorem invpos {x : Rat} (h : 0 < x) : 0 < 1/x := by
  rw [Rat.div_def,Rat.one_mul];exact Rat.inv_pos.mpr h

#print axioms width_scale
#print axioms volume_scale
#print axioms cover_scale
#print axioms tile_undo
#print axioms tile_redo
end Egyptian.CubeStretch
