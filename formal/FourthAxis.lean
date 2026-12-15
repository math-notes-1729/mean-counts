import WeightedBox
import SecondBoundary
import PeriodII

namespace Egyptian.Fourth
open Egyptian.Harmonic Egyptian.SecondWindow Egyptian.SecondBoundary
open Egyptian.Enclosures
set_option maxHeartbeats 1600000

def row (M : Nat) (w : PeriodII.W) : Count3 :=
  fun a c d => Intervals.S (w a c d) 0 M

def count (m X : Nat) (w : PeriodII.W) : Count3 :=
  fun a c d => observed m X a c d (fun e => decide (w a c d e = 1))

variable {M X m a c d i j t k : Nat} {w : PeriodII.W}

theorem residue (p : PeriodII.Periodic M w) (a c d x : Nat) :
    w a c d (x%M) = w a c d x := by
  have h (n : Nat) : w a c d (x%M + M*n) = w a c d (x%M) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,p.2.2.2,ih]
  simpa only [Nat.mod_add_div] using (h (x/M)).symm

def Binary (w : PeriodII.W) := ∀ a c d e, w a c d e = 0 ∨ w a c d e = 1

theorem row_close (p : PeriodII.Periodic M w) (b : Binary w) (pm : 0 < M)
    (pk : 0 < k) (h : Interior m X a c d M (2*k)) :
    Close (2*k*K m a c d*M*count m X w a c d) (2*k*X*row M w a c d)
      (2*X*row M w a c d) := by
  let ok := fun e => decide (w a c d e = 1)
  have z : (fun x => ok (x%M)) = ok := by
    funext x
    simp only [ok,residue p]
  have e : SecondWindow.mass M ok = row M w a c d := by
    rw [SecondWindow.mass,z,Intervals.count_eq,row]
    have v : (fun x => if ok x then 1 else 0) = w a c d := by
      funext x
      rcases b a c d x with hx | hx <;> simp [ok,hx]
    rw [v]
  have r := table_relative pm (by omega : 0 < 2*k) ok h
  dsimp only at r
  rw [z,e] at r
  exact r

theorem rows (p : PeriodII.Periodic M w) : Table M (lift (row M w)) := by
  refine ⟨fun _ _ _ => Rat.natCast_nonneg,?_,?_,?_⟩
  · intro a c d
    simp only [lift,row,show w (a+M) c d = w a c d from funext (p.1 a c d)]
  · intro a c d
    simp only [lift,row,show w a (c+M) d = w a c d from funext (p.2.1 a c d)]
  · intro a c d
    simp only [lift,row,show w a c (d+M) = w a c d from funext (p.2.2.1 a c d)]

theorem total_rows (M : Nat) (w : PeriodII.W) :
    Harmonic.total M (lift (row M w)) = ↑(PeriodII.cycle M w) := cast_total _ M

theorem normalize {K F R : Nat} (pk : 0 < k)
    (h : Close (2*k*K*M*F) (2*k*X*R) (2*X*R)) :
    (1-recp k)*↑X*↑R ≤ (↑(K*M*F):Rat) ∧
    (↑(K*M*F):Rat) ≤ (1+recp k)*↑X*↑R := by
  have cast (a b : Nat) (e : a ≤ b) : (↑a:Rat) ≤ ↑b := Rat.natCast_le_natCast.mpr e
  have u := cast _ _ h.1
  have v := cast _ _ h.2
  simp only [Rat.natCast_add,Rat.natCast_mul, Rat.natCast_ofNat] at u v
  have d := inverse k pk
  have h1 := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (positive k pk))
  have h2 := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (positive k pk))
  have e : recp k*2*↑k = 2 := by rw [Rat.mul_comm _ 2,Rat.mul_assoc,d,Rat.mul_one]
  simp only [Rat.mul_add,← Rat.mul_assoc,e] at h1 h2
  simp only [Rat.natCast_mul]
  clear h cast u v d e
  grind

theorem in_cell (h : In (2^i) a) : a ∈ cell i :=
  List.mem_range'.mpr ⟨a-2^i,by unfold In at h;omega,by unfold In at h;omega⟩

#print axioms residue
#print axioms row_close
#print axioms rows
#print axioms total_rows
#print axioms normalize
end Egyptian.Fourth
