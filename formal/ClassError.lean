import DarbouxWindow
import HarmonicClass

/-! Local errors for the expansion.  Divisors above B contribute
only the main term, bounded by the reciprocal square. -/
namespace Egyptian.ClassError
open Egyptian.Harmonic Egyptian.HarmonicClass Egyptian.DarbouxWindow
set_option maxHeartbeats 2000000
variable {k i a n B : Nat} {J : Rat}

def Near (x y e : Rat) := x ≤ y+e ∧ y ≤ x+e

theorem diff {x y e u v f : Rat} (h : Near x y e) (g : Near u v f) :
    Near (x-u) (y-v) (e+f) := by
  unfold Near at *
  grind

theorem scale {x y z e : Rat} (p : 0 ≤ z) (h : Near x y e) :
    Near (z*x) (z*y) (z*e) := by
  have a := Rat.mul_le_mul_of_nonneg_left h.1 p
  have b := Rat.mul_le_mul_of_nonneg_left h.2 p
  rw [Rat.mul_add] at a b
  exact ⟨a,b⟩

theorem invOne : recp 1 = 1 := by
  simpa using inverse 1 Nat.one_pos

theorem atMostOne (p : 0 < i) : recp i ≤ 1 := by
  have h := decreasing (Nat.succ_pos 0) p
  rwa [invOne] at h

theorem times {x y : Rat} (p : 0 ≤ x) (h : y ≤ 1) : x*y ≤ x := by
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left h p

theorem no_hits (pa : 0 < a) (fin : a+n ≤ i) (k T : Nat) :
    weighted a n (cell k T i) = 0 := by
  unfold weighted mass
  refine Eq.trans (Selberg.congr (g:=fun _ => 0) ?_) (Selberg.zero _)
  intro x hx
  rw [List.mem_range'_1] at hx
  have nd : ¬ i ∣ x := fun dv =>
    have : i ≤ x := Nat.le_of_dvd (by omega) dv
    by omega
  simp [cell,nd]

def charge (a B j : Nat) :=
  if j ≤ B then recp j * (2 * recp a) else recp j * recp j

theorem single_cost (pa : 0 < a) (len : n ≤ a) (fin : a+n ≤ B)
    (pk : 0 < k) (pi : 0 < i) (cop : Nat.Coprime k i)
    (win : Inside a n J) (T : Nat) :
    Near (recp i * weighted a n (cell k T i))
      (recp i * (J * (recp k * recp i))) (charge a B i) := by
  obtain ⟨pj,bj,err⟩ := bounds pa len win
  have rk := Rat.le_of_lt (positive k pk)
  have ri := Rat.le_of_lt (positive i pi)
  have ra := Rat.le_of_lt (positive a pa)
  have nn := Rat.mul_nonneg rk ri
  have kk := atMostOne pk
  have ii := atMostOne pi
  unfold charge
  split
  next =>
    apply scale ri
    obtain ⟨x,y⟩ := single pk pi cop pa T n
    have lo := Rat.mul_le_mul_of_nonneg_right win.2 nn
    have hi := Rat.mul_le_mul_of_nonneg_right err nn
    have le := times ra (Rat.le_trans (times rk ii) kk)
    rw [Rat.add_mul] at hi
    unfold Near
    grind
  next gt =>
    rw [no_hits pa (by omega)]
    apply scale ri
    have le := times nn bj
    have e := times ri kk
    have g := Rat.mul_nonneg pj nn
    unfold Near
    grind

#print axioms no_hits
#print axioms single_cost
end Egyptian.ClassError
