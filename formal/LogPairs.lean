import LogSlopes

namespace Egyptian.Harmonic
open Egyptian.Enclosures
set_option maxHeartbeats 1400000

def recp (n : Nat) : Rat := 1/(n:Rat)

theorem inverse (n : Nat) (p : 0 < n) : recp n*↑n = 1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (natpos p))

theorem positive (n : Nat) (p : 0 < n) : 0 < recp n := by
  unfold recp
  rw [Rat.div_def,Rat.one_mul]
  exact Rat.inv_pos.mpr (natpos p)

theorem decreasing {n m : Nat} (hn : 0 < n) (h : n ≤ m) : recp m ≤ recp n := by
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (positive m (by omega)))
  rw [inverse m (by omega)] at e
  apply Rat.le_of_mul_le_mul_right _ (natpos hn)
  rwa [inverse n hn]

def mesh (B i : Nat) := (↑i : Rat)*recp (3*B)
def pair (B i : Nat) := recp (3*B-i) + recp (3*B+i)

theorem small {B i : Nat} (hb : 0 < B) (hi : i ≤ B) :
    0 ≤ mesh B i ∧ mesh B i ≤ 1/3 := by
  have p := positive (3*B) (by omega)
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hi) (Rat.le_of_lt p)
  have e := inverse (3*B) (by omega)
  rw [Rat.natCast_mul] at e
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt p),by unfold mesh;grind⟩

theorem pair_bounds {B i : Nat} (hb : 0 < B) (hi : i ≤ B) :
    0 ≤ pair B i ∧ pair B i * ↑B ≤ 1 := by
  have a := positive (3*B-i) (by omega)
  have b := positive (3*B+i) (by omega)
  have h (k : Nat) (h : 2*B ≤ k) : recp k * ↑B ≤ 1/2 := by
    have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr h)
      (Rat.le_of_lt (positive k (by omega)))
    rw [Rat.natCast_mul,inverse k (by omega)] at t
    grind
  have x := h (3*B-i) (by omega)
  have y := h (3*B+i) (by omega)
  unfold pair
  grind

private theorem pair_scale {B i : Nat} (hb : 0 < B) (hi : i ≤ B) :
    pair B i*(1-mesh B i*mesh B i) = 2*recp (3*B) := by
  have l := inverse (3*B-i) (by omega)
  have r := inverse (3*B+i) (by omega)
  have d := inverse (3*B) (by omega)
  have g := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (by omega : i ≤ 3*B))
  rw [Rat.natCast_add] at g r
  have e : (↑(3*B-i) : Rat) = ↑(3*B) - ↑i := by grind
  rw [e] at l
  have a : recp (3*B-i)*(1-mesh B i) = recp (3*B) := by unfold mesh; grind
  have b : recp (3*B+i)*(1+mesh B i) = recp (3*B) := by unfold mesh; grind
  unfold pair
  grind

theorem pair_deriv {B i : Nat} (hb : 0 < B) (hi : i ≤ B) (n : Nat) :
    slope (mesh B i) n * recp (3*B) =
      pair B i*(1-(mesh B i)^(2*n)) := by
  let x := mesh B i
  have m : 0 ≤ x ∧ x ≤ 1/3 := small hb hi
  have t := Rat.mul_le_mul_of_nonneg_left m.2 m.1
  have p : 0 < 1-x*x := by grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ p
  all_goals
    have l := congrArg (fun u => u * recp (3*B)) (geometry x n)
    have r := congrArg (fun u => u * (1-x^(2*n))) (pair_scale hb hi)
    unfold x at *
    grind

theorem pair_approx {B i : Nat} (hb : 0 < B) (hi : i ≤ B) (n : Nat) :
    let d := slope (mesh B i) n * recp (3*B)
    d ≤ pair B i ∧ (↑(n+1) : Rat)*↑B*(pair B i-d) ≤ 1 := by
  obtain ⟨a,b⟩ := small hb hi
  have p := Rat.pow_nonneg (n := 2*n) a
  obtain ⟨q,r⟩ := pair_bounds hb hi
  have e := Rat.mul_nonneg q p
  have t := Rat.mul_le_mul_of_nonneg_left (residual_power a b n)
    (Rat.mul_nonneg q (Rat.natCast_nonneg (a := B)))
  dsimp only
  rw [pair_deriv hb hi]
  grind

theorem one_cell {B i : Nat} (hb : 0 < B) (hi : i < B) (n : Nat) :
    let d := poly (mesh B (i+1)) n - poly (mesh B i) n
    d ≤ pair B (i+1) ∧ (↑(n+1) : Rat)*↑B*(pair B i-d) ≤ 1 := by
  have e : mesh B (i+1)-mesh B i = recp (3*B) := by unfold mesh;rw [Rat.natCast_add];grind
  have p := positive (3*B) (by omega)
  have u : mesh B i ≤ mesh B (i+1) := by grind
  have t := secant (small hb (Nat.le_of_lt hi)).1 u n
  rw [e] at t
  have f := (pair_approx hb hi n).1
  have g := (pair_approx hb (Nat.le_of_lt hi) n).2
  have l := Rat.mul_le_mul_of_nonneg_left t.1 (Rat.mul_nonneg
    (Rat.natCast_nonneg (a := n+1)) (Rat.natCast_nonneg (a := B)))
  dsimp only
  grind

#print axioms pair_bounds
#print axioms pair_deriv
#print axioms pair_approx
#print axioms one_cell
end Egyptian.Harmonic
