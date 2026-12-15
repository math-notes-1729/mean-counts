import CriticalPhase
import LowOrder

/-! Compare the order-by-order formula with the single square of side
l*n used in the low-centre energy estimate, including the phase table. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym dot)
open Egyptian.OrbitCRT (cast_mul cast_add)
open MeanDensity.Composite (down dnat)
open Egyptian.Character (two line)
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {l n : Nat} [NeZero l] [NeZero n]

private theorem line_add (s t : Nat) (f : Nat → F) :
    line (s+t) f = line s f + line t (fun i => f (s+i)) := by
  induction t with
  | zero =>
    rw [Nat.add_zero,show line 0 (fun i => f (s+i)) = 0 by rfl,Semiring.add_zero]
  | succ t ih =>
    rw [Nat.add_succ,Character.step,ih,Character.step,Semiring.add_assoc]

theorem line_split (l n : Nat) (f : Nat → F) :
    line (l*n) f = line n (fun i => line l (fun a => f (i+n*a))) := by
  induction l with
  | zero =>
    simp only [Nat.zero_mul,line,List.range_zero,Character.nil,Character.zero]
  | succ l ih =>
    rw [Nat.succ_mul,line_add,ih]
    have e (i : Nat) : line (l+1) (fun a => f (i+n*a)) =
        line l (fun a => f (i+n*a)) + f (l*n+i) := by
      rw [Character.step,Nat.mul_comm n l,Nat.add_comm i (l*n)]
    simp only [e]
    simp only [line,Character.add]

theorem two_split (l n : Nat) (f : Nat → Nat → F) :
    two (l*n) f = two n (fun i j => two l (fun a b => f (i+n*a) (j+n*b))) := by
  unfold two
  simp only [line_split l n]
  apply Character.same
  intro i _
  exact Character.swap _ _ (fun a j => line l (fun b => f (i+n*a) (j+n*b)))

theorem coprime_lift (n i j a b : Nat) :
    Nat.Coprime n (Nat.gcd (i+n*a) (j+n*b)) ↔ Nat.Coprime n (Nat.gcd i j) := by
  have e (d : Nat) :
      d ∣ Nat.gcd n (Nat.gcd (i+n*a) (j+n*b)) ↔ d ∣ Nat.gcd n (Nat.gcd i j) := by
    by_cases h : d ∣ n
    · simp only [Nat.dvd_gcd_iff,Nat.dvd_add_left (Nat.dvd_trans h (Nat.dvd_mul_right n a)),
        Nat.dvd_add_left (Nat.dvd_trans h (Nat.dvd_mul_right n b))]
    · simp only [Nat.dvd_gcd_iff,h,false_and]
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
    Nat.dvd_antisymm ((e _).mp (Nat.dvd_refl _)) ((e _).mpr (Nat.dvd_refl _))]

def flat (χ : Fin (l*n) → F) (M : Mat l) (x : Col l) (u : Vec Int) :=
  two (l*n) (fun a b => if Nat.Coprime n (Nat.gcd a b)
    then inverseTerm χ M x u (column (l*n) a b) else 0)

theorem flat_eq (χ : Fin (l*n) → F) (M : Mat l) (x : Col l) (u : Vec Int) :
    flat χ M x u = orderSum χ M x u := by
  rw [flat,two_split,orderSum]
  apply two_same
  intro i j _ _
  simp only [coprime_lift]
  by_cases h : Nat.Coprime n (Nat.gcd i j)
  · simp only [ite_eq_left h];rfl
  · simp only [ite_eq_right h,two_zero]

omit [Field F] in
/-- An arbitrary projection to a rational phase table agrees with the
critical-length convention. There is no boundedness assumption here. -/
theorem phase_table (χ : Fin (l*n) → F) (p : F → Rat) (a b : Nat)
    (M : Mat l) (w : Col l) :
    p (χ (dual (column (l*n) a b) M w)) =
      Critical.phases l (fun d => p (χ (Fin.ofNat (l*n) (n*d)))) n a b
        M.A.val M.B.val M.C.val w.i.val w.j.val := by
  let d := (a*M.A.val+b*M.B.val)*w.i.val + (a*M.B.val+b*M.C.val)*w.j.val
  have h (x : Fin l) : Fin.ofNat l x.val = x := down_back _
  have t : dot (M.mv (rv l (column (l*n) a b))) w = Fin.ofNat l d := by
    simp only [column,rv,dot,Sym.mv,d,dnat (Nat.dvd_mul_right l n),cast_add,cast_mul,h]
    grind
  change _ = p (χ (Fin.ofNat (l*n) (n*(d%l))))
  rw [dual,t,cast_mul]
  rfl

#print axioms line_split
#print axioms two_split
#print axioms coprime_lift
#print axioms flat_eq
#print axioms phase_table
end Egyptian.Low
