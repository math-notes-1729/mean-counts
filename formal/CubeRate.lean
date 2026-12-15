import LiPoint
import LowCauchy

namespace Egyptian.CubeRate
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem ceiling (x : Rat) : x ≤ ↑x.ceil.toNat := by
  have a := Rat.intCast_le_intCast.mpr (show x.ceil ≤ (↑x.ceil.toNat : Int) by omega)
  rw [Rat.intCast_natCast] at a
  exact Rat.le_trans Rat.le_ceil a

theorem arch {x : Rat} (h : ∀ d : Nat, ↑d*x ≤ 1) : x ≤ 0 := by
  by_cases p : 0 < x
  · have a := Rat.mul_le_mul_of_nonneg_right (ceiling (2/x)) (Rat.le_of_lt p)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at a
    have := h (2/x).ceil.toNat
    grind
  · grind

theorem small (x : Rat) {n : Nat} (h : x.ceil.toNat ≤ n) : x*recp (den n) ≤ 1 := by
  have a := Rat.le_trans (ceiling x) (Rat.natCast_le_natCast.mpr
    (Nat.le_trans h (Nat.le_of_lt (show n < den n from Nat.lt_two_pow_self))))
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (positive _ (pos n)))
  rwa [Rat.mul_comm (↑(den n)),inverse _ (pos n)] at b

def Geo (f : Nat → Rat) (a : Rat) :=
  ∀ n, Near (f (n+1)) (f n) (a*recp (den n))

variable {f g : Nat → Rat} {a b : Rat}

theorem rest (p : 0 ≤ a) (h : Geo f a) {i j : Nat} (le : i ≤ j) :
    Near (f j) (f i) (2*a*recp (den i)) := by
  have z : Near (f j) (f i) (2*a*recp (den i)-2*a*recp (den j)) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction d with
    | zero => unfold Near;grind
    | succ n ih =>
      have x := h (i+n)
      have e := congrArg (fun t => a*t) (IntegralLog.half (den (i+n)) (pos (i+n)))
      rw [← Nat.add_assoc,twice]
      unfold Near at *
      grind
  have := Rat.mul_nonneg p (Rat.le_of_lt (positive _ (pos j)))
  unfold Near at *;grind

theorem point (p : 0 ≤ a) (q : 0 ≤ b) (u : Geo f a) (v : Geo g b)
    (s : SameLimit f g) (n : Nat) :
    Near (f n) (g n) (2*(a+b)*recp (den n)) := by
  have e (d : Nat) : Near (↑d*f n) (↑d*g n) (1+↑d*(2*(a+b)*recp (den n))) := by
    obtain ⟨k,h⟩ := s.2.2 d
    have w := h (k+n) (k+n) (by omega) (by omega)
    have x := ClassError.scale (Rat.natCast_nonneg (a:=d))
      (rest p u (show n ≤ k+n by omega))
    have y := ClassError.scale (Rat.natCast_nonneg (a:=d))
      (rest q v (show n ≤ k+n by omega))
    unfold Near at *
    grind
  have x : f n - g n - 2*(a+b)*recp (den n) ≤ 0 := by
    apply arch;intro d;have := (e d).1;grind
  have y : g n - f n - 2*(a+b)*recp (den n) ≤ 0 := by
    apply arch;intro d;have := (e d).2;grind
  unfold Near;grind

theorem diagonal (p : CauchyQ f) (q : CauchyQ g)
    (s : ∀ n, Near (f n) (g n) (a*recp (den n))) : SameLimit f g := by
  refine ⟨p,q,fun d => ?_⟩
  obtain ⟨r,h⟩ := (same_self q).2.2 (2*d)
  let x := 2*↑d*a
  refine ⟨r+x.ceil.toNat,fun m n u v => ?_⟩
  have k := h m n (by omega) (by omega)
  have z := small x (show x.ceil.toNat ≤ m by omega)
  have j := ClassError.scale (Rat.natCast_nonneg (a:=d)) (s m)
  rw [Rat.natCast_mul] at k
  unfold x at z
  unfold Near at *
  grind

#print axioms rest
#print axioms point
#print axioms diagonal
end Egyptian.CubeRate
