import CubeMean

namespace Egyptian.CubeLattice
open Egyptian.CubeMean
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.Harmonic (mass join)
open Egyptian.Selberg (S)
abbrev Field3 := Nat → Nat → Nat → Rat

def block (a b c m : Nat) (f : Field3) :=
  mass a m fun i => mass b m fun j => mass c m (f i j)

def side (a m : Nat) (i : Bool) := if i then a+m else a

theorem sum_add (s m : Nat) (f g : Nat → Rat) :
    mass s m (fun i => f i+g i) = mass s m f + mass s m g :=
  Selberg.add _ _ _

theorem split8 (a b c m : Nat) (f : Field3) :
    block a b c (2*m) f = 8*avg (fun i j k =>
      block (side a m i) (side b m j) (side c m k) m f) := by
  rw [show 2*m=m+m by omega]
  simp only [block,avg,mid,side,Bool.false_eq_true,↓reduceIte,join,sum_add]
  grind

theorem line {f : Nat → Rat} {s m : Nat} {x e : Rat}
    (p : ∀ i, s ≤ i → i < s+m → Near (f i) x e) :
    Near (mass s m f) (↑m*x) (↑m*e) := by
  induction m with
  | zero => simp only [Harmonic.empty,Near];grind
  | succ m ih =>
    have u := ih (fun i y z => p i y (by omega))
    have a := p (s+m) (by omega) (by omega)
    rw [Harmonic.last,Rat.natCast_add]
    unfold Near at *
    grind

theorem flat {f : Field3} {a b c m : Nat} {x e : Rat}
    (p : ∀ i j k, a ≤ i → i < a+m → b ≤ j → j < b+m → c ≤ k → k < c+m →
      Near (f i j k) x e) :
    Near (block a b c m f) ((↑m:Rat)^3*x) ((↑m:Rat)^3*e) := by
  rw [show ∀ t : Rat, (↑m:Rat)^3*t=↑m*(↑m*(↑m*t)) by intro;grind,
      show (↑m:Rat)^3*e=↑m*(↑m*(↑m*e)) by grind]
  exact line fun i u v => line fun j w y => line fun k z t => p i j k u v w y z t

theorem eight {f g : Bool → Bool → Bool → Rat} {d e : Rat}
    (p : ∀ i j k, Near (f i j k) (d*g i j k) (d*e)) :
    Near (8*avg f) ((8*d)*avg g) ((8*d)*e) := by
  have a := avg_bound (f:=f) (g:=fun i j k => d*g i j k) (a:=d*e)
    (fun i j k => (p i j k).1)
  have b := avg_bound (g:=f) (f:=fun i j k => d*g i j k) (a:=d*e)
    (fun i j k => (p i j k).2)
  have w : avg (fun i j k => d*g i j k) = d*avg g := by unfold avg mid;grind
  rw [w] at a b
  unfold Near;grind

def coord (h U : Rat) (i : Nat) := (↑i + 1/2)*h - U
def center (h U : Rat) (a m : Nat) := (↑a+↑m)*h-U
def matrix (h U : Rat) (a b c m : Nat) : Mat :=
  ⟨center h U a m,center h U b m,center h U c m⟩
def sample (h U : Rat) (i j k : Nat) : Mat := ⟨coord h U i,coord h U j,coord h U k⟩

theorem coord_dist {h : Rat} (p : 0 ≤ h) (U : Rat) {a m i : Nat} (x : a ≤ i) (y : i < a+2*m) :
    Near (coord h U i) (center h U a m) (↑m*h) := by
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr x) p
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr y) p
  rw [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul] at c
  unfold Near coord center;grind

theorem descend (h U : Rat) (a m : Nat) (i : Bool) :
    center h U (side a (2*m) i) m = center h U a (2*m) + shift (↑m*h) i := by
  cases i <;> simp only [center,side,shift,Bool.false_eq_true,↓reduceIte,Rat.natCast_add,
    Rat.natCast_mul] <;> grind

theorem move_grid (h U : Rat) (a b c m : Nat) (i j k : Bool) :
    matrix h U (side a (2*m) i) (side b (2*m) j) (side c (2*m) k) m =
      move (matrix h U a b c (2*m)) (↑m*h) i j k := by
  simp only [matrix,move,descend]

#print axioms split8
#print axioms flat
#print axioms eight
#print axioms move_grid
end Egyptian.CubeLattice
