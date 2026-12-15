import CubeScale

namespace Egyptian.CubeSqrt
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeRate Egyptian.CubeScale Egyptian.CubeContinuity

def root (x : Rat) (n : Nat) : Rat :=
  ↑(Nat.sqrt (x*(↑(den n):Rat)^2).floor.toNat)*recp (den n)

theorem root_nn (x : Rat) (n : Nat) : 0 ≤ root x n :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (positive _ (pos n)))

theorem bracket {x : Rat} (p : 0 ≤ x) :
    let a := Nat.sqrt x.floor.toNat
    (↑a:Rat)^2 ≤ x ∧ x < (↑a+1:Rat)^2 := by
  have k : 0 ≤ x.floor := Rat.le_floor_iff.mpr (by grind)
  have c := Rat.natCast_le_natCast.mpr (Nat.sqrt_le x.floor.toNat)
  have e : (↑x.floor.toNat : Rat) ≤ x := by
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg k]
    exact Rat.floor_le _
  have u := Rat.natCast_le_natCast.mpr (Nat.lt_succ_sqrt x.floor.toNat)
  have t := Rat.lt_floor_add_one x
  rw [Rat.intCast_add,← Int.toNat_of_nonneg k,Rat.intCast_natCast] at t
  rw [Rat.natCast_mul] at c
  simp only [Nat.succ_eq_add_one,Rat.natCast_add,Rat.natCast_mul] at u
  dsimp only
  grind

theorem enclosure {x : Rat} (p : 0 ≤ x) (n : Nat) :
    (root x n)^2 ≤ x ∧ x < (root x n+recp (den n))^2 := by
  have m := Rat.natCast_pos.mpr (pos n)
  have q := Rat.pow_nonneg (n:=2) (Rat.le_of_lt m)
  have z := bracket (Rat.mul_nonneg p q)
  have r := positive _ (pos n)
  have c := Rat.mul_pos r r
  have a := Rat.mul_le_mul_of_nonneg_right z.1 (Rat.le_of_lt c)
  have b := Rat.mul_lt_mul_of_pos_right z.2 c
  have t : x*(↑(den n):Rat)^2*(recp (den n)*recp (den n))=x := by
    rw [show x*(↑(den n):Rat)^2*(recp (den n)*recp (den n)) =
      x*(recp (den n)*↑(den n))^2 by grind,inverse _ (pos n)];grind
  rw [t] at a b
  unfold root
  grind

theorem error {x H : Rat} (p : 0 ≤ x) (h : x ≤ H) (n : Nat) :
    Near ((root x n)^2) x ((2*H+3)*recp (den n)) := by
  obtain ⟨a,b⟩ := enclosure p n
  have z := Low.sq_nonneg (root x n-1)
  have c := Rat.le_of_lt (positive _ (pos n))
  have u := Rat.mul_le_mul_of_nonneg_right
    (show 2*root x n+recp (den n) ≤ 2*H+3 by have := ClassError.atMostOne (pos n);grind) c
  have t := Rat.mul_nonneg (show 0 ≤ 2*H+3 by grind) c
  unfold Near;grind

def sqrt (f : Seq) : Seq := fun n => root (f n) n
def sq (f : Seq) : Seq := fun n => (f n)^2

theorem square_limit {f : Seq} (p : Away f) (s : CauchyQ f) :
    SameLimit (sq (sqrt f)) f := by
  obtain ⟨c,h,j,a⟩ := p
  obtain ⟨k,y⟩ := s 1
  let H := f k+1
  have z (n : Nat) (hn : j+k ≤ n) :
      Near (sq (sqrt f) n) (f n) ((2*H+3)*recp (den n)) := by
    have v := a n (by omega)
    have u := y n k (by omega) (Nat.le_refl _)
    exact error (by grind : 0 ≤ f n) (by unfold H;grind) n
  have d0 (d : Nat) : ∃ r, ∀ n, r ≤ n →
      Near (↑d*sq (sqrt f) n) (↑d*f n) 1 := by
    let b := ((↑d:Rat)*(2*H+3)).ceil.toNat
    exact ⟨j+k+b,fun n hn => times (z n (by omega)) (by change b ≤ n;omega)⟩
  have b := same_self s
  have self : CauchyQ (sq (sqrt f)) := by
    intro d
    obtain ⟨u,w⟩ := d0 (3*d)
    obtain ⟨v,r⟩ := s (3*d)
    refine ⟨u+v,fun m n hm hn => ?_⟩
    have l := (w m (by omega)).1
    have t := (w n (by omega)).2
    have q := r m n (by omega) (by omega)
    rw [Rat.natCast_mul] at l t q
    grind
  refine ⟨self,s,fun d => ?_⟩
  obtain ⟨u,w⟩ := d0 (2*d)
  obtain ⟨v,r⟩ := b.2.2 (2*d)
  refine ⟨u+v,fun m n hm hn => ?_⟩
  have l := w m (by omega)
  have q := r m n (by omega) (by omega)
  rw [Rat.natCast_mul] at l q
  unfold Near at *;grind

#print axioms enclosure
#print axioms error
#print axioms square_limit
end Egyptian.CubeSqrt
