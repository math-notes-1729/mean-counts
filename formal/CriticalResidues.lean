import CriticalEnergy
import CriticalLinearity
import RealSequences

/-! Statement with literal modular representatives and coprimality.
The input f need not be periodic away from the square of representatives. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.ZetaSieve
set_option maxHeartbeats 1700000
variable {L T N : Nat}

def reduce (L : Nat) (f : Test) : Test := fun i j => f (i%L) (j%L)
def primitiveSum (L T : Nat) (f : Test) :=
  mass 1 T (fun k => recp k * recp k * grid L (fun i j =>
    if Nat.Coprime L (Nat.gcd i j) then f (k*i%L) (k*j%L) else 0))

theorem modular (pl : 0 < L) (T : Nat) (f : Test) :
    primitiveSum L T f = coeff L T (reduce L f) := by
  apply Selberg.congr
  intro k _
  simp only [weight,accept,List.all_nil,ite_true]
  apply congrArg (recp k*recp k * ·)
  apply congrArg (grid L)
  funext i j
  simp only [mask,twist,reduce,primitive pl]

theorem grid_reduce (L : Nat) (f : Test) : grid L (reduce L f) = grid L f := by
  apply axis_congr
  intro i hi
  apply axis_congr
  intro j hj
  simp only [reduce,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

theorem bound_exists (pl : 0 < L) (f : Test) :
    ∃ M : Nat, ∀ i j, -(↑M:Rat) ≤ reduce L f i j ∧ reduce L f i j ≤ ↑M := by
  let g : Test := fun i j => magnitude (f i j)
  let M := (grid L g).ceil.toNat
  have u : (grid L g).ceil ≤ (↑M:Int) := by unfold M;omega
  have w := Rat.intCast_le_intCast.mpr u
  rw [Rat.intCast_natCast] at w
  refine ⟨M,fun i j => ?_⟩
  have a := bounded (f:=g) (fun _ _ => (mag _).1) (Nat.mod_lt i pl) (Nat.mod_lt j pl)
  have b := Rat.le_trans a (Rat.le_trans Rat.le_ceil w)
  have c := mag (reduce L f i j)
  change magnitude (reduce L f i j) ≤ ↑M at b
  grind

theorem const_gap (L T N M : Nat) :
    gap L T N (fun _ _ => ↑M) = ↑M * gap L T N (fun _ _ => 1) := by
  induction M with
  | zero => simp [gap_zero]
  | succ M ih =>
    simp only [Rat.natCast_add,show ((1:Nat):Rat) = 1 by rfl]
    rw [gap_add,ih]
    grind

#print axioms modular
#print axioms bound_exists
#print axioms const_gap
end Egyptian.Critical
