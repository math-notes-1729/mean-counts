import CubeRefine

namespace Egyptian.CubePad
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeLattice Egyptian.CubeRefine
open Egyptian.Harmonic (mass join)

theorem erase {f : Nat → Rat} {a m : Nat}
    (z : ∀ i, a ≤ i → i < a+m → f i = 0) : mass a m f = 0 := by
  unfold mass
  rw [← Selberg.zero (List.range' a m)]
  apply Selberg.congr
  intro i hi
  exact z i (List.mem_range'_1.mp hi).1 (List.mem_range'_1.mp hi).2

theorem pad {f : Nat → Rat} {a m n : Nat} (e : a+m+a = n)
    (p : ∀ i, f i ≠ 0 → a ≤ i ∧ i < a+m) : mass 0 n f = mass a m f := by
  have x : mass 0 a f = 0 := erase fun i _ h => by
    apply Classical.byContradiction;intro s;have := p i s;omega
  have y : mass (a+m) a f = 0 := erase fun i h _ => by
    apply Classical.byContradiction;intro s;have := p i s;omega
  subst n
  rw [join,Nat.zero_add,y,join,Nat.zero_add,x,Rat.add_zero,Rat.zero_add]

theorem pad3 {f : Field3} {a m n : Nat} (e : a+m+a = n)
    (p : ∀ i j k, f i j k ≠ 0 → (a ≤ i ∧ i < a+m) ∧ (a ≤ j ∧ j < a+m) ∧ (a ≤ k ∧ k < a+m)) :
    block 0 0 0 n f = block a a a m f := by
  unfold block
  have x (i) (hi : mass 0 n (fun j => mass 0 n (f i j)) ≠ 0) : a ≤ i ∧ i < a+m := by
    apply Classical.byContradiction;intro s;apply hi
    apply erase;intro j _ _;apply erase;intro k _ _;apply Classical.byContradiction
    intro t;exact s (p i j k t).1
  rw [pad e x]
  apply Selberg.congr
  intro i _
  have y (j) (hj : mass 0 n (f i j) ≠ 0) : a ≤ j ∧ j < a+m := by
    apply Classical.byContradiction;intro s;apply hj
    apply erase;intro k _ _;apply Classical.byContradiction
    intro t;exact s (p i j k t).2.1
  rw [pad e y]
  apply Selberg.congr
  intro j _
  exact pad e fun k t => (p i j k t).2.2

theorem index {h U R : Rat} {a m i : Nat} (ph : 0 < h)
    (left : ↑a*h + R = U) (len : 2*R = ↑m*h) (c : Near (coord h U i) 0 R) :
    a ≤ i ∧ i < a+m := by
  unfold Near coord at c
  constructor
  · apply Nat.le_of_not_gt
    intro v
    have e := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show i+1 ≤ a by omega)) (Rat.le_of_lt ph)
    rw [Rat.natCast_add] at e
    grind
  · apply Nat.lt_of_not_ge
    intro v
    have e := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr v) (Rat.le_of_lt ph)
    rw [Rat.natCast_add] at e
    grind

theorem pad_field (w : Weights) (z : Col) (N a m n : Nat) {h U : Rat} (ph : 0 < h)
    (left : ↑a*h+w.R = U) (len : w.R = ↑m*h) (e : a+m=n) :
    total w z N 0 n h U = total w z N a m h U := by
  unfold total
  apply congrArg (fun x => h^3*x)
  apply pad3 (by omega)
  intro i j k t
  have nz : w.phi (N+1) (sample h U i j k) ≠ 0 := by
    intro s;apply t;unfold field kernel density;rw [s];grind
  have b := (w.support _ _ nz).1
  have v : 2*w.R=↑(2*m)*h := by rw [len,Rat.natCast_mul];grind
  exact ⟨index ph left v b.1,index ph left v b.2.1,index ph left v b.2.2⟩

#print axioms pad3
#print axioms index
#print axioms pad_field
end Egyptian.CubePad
