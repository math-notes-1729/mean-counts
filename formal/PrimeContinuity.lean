import PrimeWeighted
import LowCauchy
import WindowLimit

/-! The prescribed normalization at 2, finite maxima (including ties)
and all the sums below are Cauchy representatives. -/
namespace Egyptian.PrimeContinuity
open Egyptian.Enclosures Egyptian.PrimeTransfer Egyptian.PrimeMesh
open Egyptian.PrimeWeighted Egyptian.Low
open Egyptian.LiPoint (Point li midpoint floor integer den)
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {f g : Nat → Rat}

theorem times (a : CauchyQ f) (b : CauchyQ g) : CauchyQ (fun j => f j*g j) :=
  (same_mul (same_self a) (same_self b)).1

theorem minus (a : CauchyQ f) (b : CauchyQ g) : CauchyQ (fun j => f j-g j) :=
  (same_sub (same_self a) (same_self b)).1

theorem plus (a : CauchyQ f) (b : CauchyQ g) : CauchyQ (fun j => f j+g j) := by
  have e : (fun j => f j+g j) = fun j => f j-(0-g j) := by funext;grind
  rw [e]
  exact minus a (minus (cauchy_constant 0) b)

theorem absolute (a : CauchyQ f) : CauchyQ (fun j => (f j).abs) := by
  intro d
  obtain ⟨N,h⟩ := a d
  refine ⟨N,fun m n u v => ?_⟩
  have z := h m n u v
  have w := h n m v u
  have e := abs_bounds.mp (Rat.le_refl (a:=(f n).abs))
  have l := Rat.mul_le_mul_of_nonneg_left e.1 (Rat.natCast_nonneg (a:=d))
  have r := Rat.mul_le_mul_of_nonneg_left e.2 (Rat.natCast_nonneg (a:=d))
  dsimp only
  by_cases p : 0 ≤ f m
  · rw [Rat.abs_of_nonneg p];grind
  · rw [Rat.abs_of_nonpos (by grind : f m ≤ 0)];grind

theorem bigger (a : CauchyQ f) (b : CauchyQ g) :
    CauchyQ (fun j => larger (f j) (g j)) := by
  intro d
  obtain ⟨M,u⟩ := a d
  obtain ⟨N,v⟩ := b d
  refine ⟨M+N,fun m n h k => ?_⟩
  have z := u m n (by omega) (by omega)
  have w := v m n (by omega) (by omega)
  have t : f n ≤ larger (f n) (g n) ∧ g n ≤ larger (f n) (g n) := by
    unfold larger;split <;> grind
  have l := Rat.mul_le_mul_of_nonneg_left t.1 (Rat.natCast_nonneg (a:=d))
  have r := Rat.mul_le_mul_of_nonneg_left t.2 (Rat.natCast_nonneg (a:=d))
  dsimp only
  unfold larger at *
  split <;> grind

theorem maximum (l : List Nat) (v : Nat → Nat → Rat)
    (h : ∀ i ∈ l, CauchyQ fun j => v j i) : CauchyQ fun j => top (v j) l := by
  induction l with
  | nil => exact cauchy_constant 0
  | cons i l ih =>
    exact bigger (h i List.mem_cons_self) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

def logTwo (j : Nat) := Harmonic.hsum (den j+1) (den j)
def offset (j : Nat) := 2 / logTwo j

theorem log_two : CauchyQ logTwo := by
  have a := WindowLimit.integral (a:=1) (by decide)
    (WindowLimit.endpoints (a:=1) (by decide) 1).2
  have e : logTwo = DarbouxWindow.lower 1 1 := by
    funext j; simp [DarbouxWindow.lower,logTwo,den]
  rw [e];exact a

theorem at_two (j : Nat) : 1/2 ≤ logTwo j := LiCell.half (LiPoint.pos j) 0

theorem normalization : CauchyQ offset := by
  intro d
  obtain ⟨N,h⟩ := log_two (8*d)
  refine ⟨N,fun m n u v => ?_⟩
  have w := h n m v u
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at w
  have a := at_two m
  have b := at_two n
  have p : 0 < logTwo m := by grind
  have q : 0 < logTwo n := by grind
  have g := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ 2*logTwo m by grind) (Rat.le_of_lt q)
  have x := Rat.div_mul_cancel (a:=(2:Rat)) (Rat.ne_of_gt p)
  have y := Rat.div_mul_cancel (a:=(2:Rat)) (Rat.ne_of_gt q)
  have c : (offset m - offset n) * (logTwo m * logTwo n) = 2*(logTwo n - logTwo m) := by
    unfold offset
    have f := congrArg (fun z => z*logTwo n) x
    have g' := congrArg (fun z => z*logTwo m) y
    grind
  apply Rat.le_of_mul_le_mul_right _ (Harmonic.posmul p q)
  rw [Rat.mul_assoc,c]
  grind

theorem prefix_value (y q : Nat) : CauchyQ fun j => main (offset j) j y q := by
  unfold main
  by_cases h : y < 2
  · simp only [ite_eq_left h];exact cauchy_constant 0
  simp only [ite_eq_right h]
  exact times (plus normalization (LiPoint.cauchy (integer y))) (cauchy_constant _)

theorem prefix_sum (x : Point) (Q : Nat) :
    CauchyQ fun j => volume x Q (offset j) j := by
  unfold volume total budget prefixMax
  apply cauchy_sum
  intro q _
  apply maximum
  intro y _
  apply maximum
  intro r _
  exact absolute (minus (cauchy_constant _) (prefix_value y q))

theorem interval_error (x : Point) (q : Nat) : CauchyQ fun j => delta x j q := by
  unfold delta PrimeMesh.actual
  apply maximum
  intro r _
  exact absolute (minus (cauchy_constant _)
    (times (minus (LiPoint.cauchy x) (LiPoint.cauchy (midpoint x))) (cauchy_constant _)))

theorem weighted_sum (x : Point) (Q : Nat) (b : Nat → Rat) : CauchyQ (sum x Q b) := by
  unfold sum total
  apply cauchy_sum
  intro q _
  exact times (cauchy_constant _) (interval_error x q)

#print axioms absolute
#print axioms bigger
#print axioms maximum
#print axioms log_two
#print axioms normalization
#print axioms prefix_sum
#print axioms interval_error
#print axioms weighted_sum
end Egyptian.PrimeContinuity
