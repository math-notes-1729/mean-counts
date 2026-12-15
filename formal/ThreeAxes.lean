import BoxAverage
import Intervals

/-! Tensor product of three estimates. The weight w can couple
all coordinates, in particular via the fourth-coordinate sieve. -/
namespace Egyptian.Harmonic
open Egyptian.Enclosures
set_option maxHeartbeats 1800000

abbrev Function3 := Nat → Nat → Nat → Rat
structure Table (M : Nat) (w : Function3) : Prop where
  nonneg : ∀ a c d, 0 ≤ w a c d
  A : ∀ a c d, w (a+M) c d = w a c d
  C : ∀ a c d, w a (c+M) d = w a c d
  D : ∀ a c d, w a c (d+M) = w a c d

def total (M : Nat) (w : Function3) :=
  mass 0 M fun a => mass 0 M fun c => mass 0 M (w a c)

def box (M A C D : Nat) (w : Function3) :=
  W M A fun a => W M C fun c => W M D (w a c)

variable {M A C D : Nat} {w : Function3} {L U : Rat}

theorem add_axis {f g : Nat → Rat} {a b : Rat} (s : BoundedBlock M A L U)
    (h : Periodic M f) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (e : ∀ i, A ≤ i → i < A+A → a*f i ≤ g i ∧ g i ≤ b*f i) :
    a*L*mass 0 M f ≤ W M A g ∧ W M A g ≤ b*U*mass 0 M f := by
  have u := weighted_mono (M := M) (A := A) (f := fun i => a*f i) (g := g)
    (fun i l t => (e i l t).1)
  have v := weighted_mono (M := M) (A := A) (g := fun i => b*f i) (f := g)
    (fun i l t => (e i l t).2)
  rw [linear] at u v
  have lo := Rat.mul_le_mul_of_nonneg_left (s f h).1 pa
  have hi := Rat.mul_le_mul_of_nonneg_left (s f h).2 pb
  grind

theorem compare (t : Table M w) (pl : 0 ≤ L) (pu : 0 ≤ U)
    (a : BoundedBlock M A L U) (c : BoundedBlock M C L U)
    (d : BoundedBlock M D L U) :
    L^3*total M w ≤ box M A C D w ∧ box M A C D w ≤ U^3*total M w := by
  let f := fun i j => mass 0 M (w i j)
  have pos (i j : Nat) : 0 ≤ f i j := mass_ge (t.nonneg i j)
  have cp (i : Nat) : Periodic M (f i) := by
    refine ⟨pos i,fun j => ?_⟩
    unfold f
    rw [show w i (j+M) = w i j from funext (t.C i j)]
  have ap : Periodic M (fun i => mass 0 M (f i)) := by
    refine ⟨fun i => mass_ge (pos i),fun i => ?_⟩
    dsimp only [f]
    rw [show w (i+M) = w i from funext fun j => funext (t.A i j)]
  have twice (i : Nat) :
      L*L*mass 0 M (f i) ≤ W M C (fun j => W M D (w i j)) ∧
      W M C (fun j => W M D (w i j)) ≤ U*U*mass 0 M (f i) :=
    add_axis c (cp i) pl pu fun j _ _ => d _ ⟨t.nonneg i j,t.D i j⟩
  have both := add_axis (g := fun i => W M C (fun j => W M D (w i j))) a ap
    (Rat.mul_nonneg pl pl) (Rat.mul_nonneg pu pu) (fun i _ _ => twice i)
  change L*L*L*total M w ≤ box M A C D w ∧ box M A C D w ≤ U*U*U*total M w at both
  grind

def Long (M k A : Nat) := (∃ B, 0 < B ∧ A=2*B) ∧ 2*k*(M+1) ≤ A

theorem uniform_box {k n : Nat} (p : 0 < M) (t : Table M w) (hk : 2 ≤ k)
    (hn : 2*k ≤ n) (a : Long M k A) (c : Long M k C) (d : Long M k D) :
    (lower k n)^3*total M w ≤ box M A C D w ∧
    box M A C D w ≤ (upper k n)^3*total M w := by
  obtain ⟨l,u,v,_⟩ := nonneg_bounds hk hn
  exact compare t l (Rat.le_trans (Rat.le_trans l u) v)
    (block_estimate p a.1 (by omega) a.2 hn)
    (block_estimate p c.1 (by omega) c.2 hn)
    (block_estimate p d.1 (by omega) d.2 hn)

theorem cast_sum (s H : Nat) (f : Nat → Nat) :
    mass s H (fun i => (↑(f i) : Rat)) = ↑(Intervals.S f s H) := by
  unfold mass Selberg.S Intervals.S
  induction List.range' s H with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Rat.natCast_add]

theorem cast_total (f : Nat → Nat → Nat → Nat) (M : Nat) :
    total M (fun i j t => (↑(f i j t) : Rat)) =
      ↑(Intervals.S (fun i => Intervals.S (fun j => Intervals.S (f i j) 0 M) 0 M) 0 M) := by
  unfold total
  simp only [cast_sum]

#print axioms compare
#print axioms uniform_box
#print axioms cast_total
end Egyptian.Harmonic
