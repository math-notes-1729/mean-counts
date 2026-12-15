import FirstBases
import PeriodicMass

/-! The single progression estimate has no minimum interval length. -/
namespace Egyptian.HarmonicClass
open Egyptian.Harmonic Egyptian.Enclosures
set_option maxHeartbeats 1800000
variable {k a n i B : Nat}

def cell (k T i t : Nat) : Rat := if t%k=T%k ∧ i ∣ t then 1 else 0

theorem recip_mul (pk : 0 < k) (hi : 0 < i) :
    recp (k*i) = recp k * recp i := by
  have a := inverse k pk
  have b := inverse i hi
  have c := inverse (k*i) (Nat.mul_pos pk hi)
  have xy : recp k * recp i * ((↑k:Rat) * ↑i) = 1 := by grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ (natpos (Nat.mul_pos pk hi)) <;>
    rw [c,Rat.natCast_mul,xy] <;> exact Rat.le_refl

theorem single (pk : 0 < k) (hi : 0 < i) (cop : Nat.Coprime k i)
    (pa : 0 < a) (T n : Nat) :
    let x := weighted a n (cell k T i)
    let y := hsum a n * (recp k * recp i)
    x ≤ y + recp a ∧ y ≤ x + recp a := by
  obtain ⟨r,hr,eq⟩ := FirstBases.divisor_class pk hi cop T
  have p := Nat.mul_pos pk hi
  have per : Periodic (k*i) (cell k T i) := by
    constructor
    · intro x; unfold cell; split <;> decide
    · intro x; simp only [cell,eq,Nat.add_mod_right]
  have one : mass 0 (k*i) (cell k T i) = 1 := by
    unfold mass
    refine Eq.trans (Selberg.congr (g := fun t => if r=t then (1:Rat) else 0) ?_) ?_
    · intro t ht
      rw [List.mem_range'_1] at ht
      simp only [cell,eq,Nat.mod_eq_of_lt (show t<k*i by omega)]
      split <;> split <;> grind
    exact Selberg.diagonal (List.nodup_range' 1) r (by simp [hr]) 1
  have d := discrepancy p per pa n
  dsimp only [error] at d
  rw [one] at d
  dsimp only
  rw [← recip_mul pk hi]
  have c := inverse (k*i) p
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (natpos p) <;>
    simp only [Rat.add_mul,Rat.mul_assoc,c,Rat.mul_one] <;> grind

#print axioms recip_mul
#print axioms single
end Egyptian.HarmonicClass
