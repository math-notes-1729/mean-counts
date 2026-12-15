import WindowLimit
import ZetaError

/-! P(1,b) is the inverse of the Cauchy representative of zeta(2).
The two truncation indices are independent. -/
namespace Egyptian.ZetaSieve
open Egyptian.Harmonic Egyptian.ClassError Egyptian.Enclosures
set_option maxHeartbeats 2000000
variable {b m n r : Nat}

theorem core (pb : 0 < b) (h : b*b ≤ n) :
    Near (PrimeCut.product 1 b * zeta n) 1 (recp b) := by
  have g := sieve_error pb h (PrimeCut.valid 1 b) (fun _ hp => (PrimeCut.mem.mp hp).1)
  have a := tail (PrimeCut.primes 1 b) pb
    (Nat.le_trans (Nat.le_mul_of_pos_right _ pb) h)
  rw [survivor pb] at a
  unfold Near PrimeCut.product
  grind

theorem zeta_bounds (pn : 0 < n) : 1 ≤ zeta n ∧ zeta n ≤ 2 := by
  have h := tail [] Nat.one_pos pn
  have j : zeta 1 = 1 := by decide +kernel
  rw [plain,plain,j,invOne] at h
  grind

theorem cauchy : CauchyQ zeta := by
  refine fun d => ⟨d+1,fun m n hm hn => PrimeCut.small (Nat.succ_pos d) (Nat.le_succ _) ?_⟩
  have g := tail [] (Nat.succ_pos d) hm
  have f := tail [] (Nat.succ_pos d) hn
  simp only [plain] at g f
  grind

theorem independent (pb : 0 < b) (bm : b ≤ m) (br : b ≤ r) :
    Near (PrimeCut.product 1 r * zeta m) 1 (4*recp b) := by
  let n := b*b + m
  have mn : m ≤ n := Nat.le_add_left _ _
  have pm := Nat.lt_of_lt_of_le pb bm
  have z := tail [] pm mn
  rw [plain,plain] at z
  have a := core pb (show b*b ≤ n from Nat.le_add_right _ _)
  have g := PrimeCut.tail 1 pb br
  have e := positive r (by omega)
  have y := decreasing pb bm
  have f := zeta_bounds pm
  have u := PrimeCut.unit 1 b
  have h := Rat.le_trans (by grind : (0:Rat) ≤ 1) f.1
  have v := Rat.mul_le_mul_of_nonneg_left z.1 u.1
  have w := WindowLimit.shrink u.1 u.2 (Rat.le_of_lt (positive b pb))
    (show zeta n-zeta m ≤ recp b by grind)
  have t := Rat.mul_le_mul_of_nonneg_right g.1 h
  have d := Rat.mul_le_mul_of_nonneg_right (show PrimeCut.product 1 b - PrimeCut.product 1 r ≤ recp b by grind) h
  have l := Rat.mul_le_mul_of_nonneg_left f.2 (Rat.le_of_lt (positive _ pb))
  have p := positive b pb
  unfold Near at *
  grind

theorem reciprocal (d : Nat) :
    ∃ B, ∀ m r : Nat, B ≤ m → B ≤ r →
      Near (↑d * (PrimeCut.product 1 r * zeta m)) (↑d) 1 := by
  refine ⟨4*d+1,fun m r bm br => ?_⟩
  have g := ClassError.scale (Rat.natCast_nonneg (a:=d)) (independent (Nat.succ_pos _) bm br)
  have u := PrimeCut.small (Nat.succ_pos (4*d)) (Nat.le_succ _) Rat.le_refl
  rw [Rat.natCast_mul] at u
  unfold Near at *
  grind

#print axioms core
#print axioms zeta_bounds
#print axioms cauchy
#print axioms independent
#print axioms reciprocal
end Egyptian.ZetaSieve
