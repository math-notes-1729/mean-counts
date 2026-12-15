import SievedBox

namespace Egyptian.Fourth
open Egyptian.Harmonic Egyptian.Enclosures Egyptian.Density
set_option maxHeartbeats 1500000

structure Err (s x y E : Rat) : Prop where
  up : s*(x-y) ≤ E
  down : s*(y-x) ≤ E

namespace Err
variable {s x y a b e f z : Rat}
theorem add (u : Err s x y e) (v : Err s a b f) : Err s (x+a) (y+b) (e+f) := by
  cases u; cases v; constructor <;> grind

theorem link (u : Err s x y e) (v : Err s y z f) : Err s x z (e+f) := by
  cases u; cases v; constructor <;> grind

theorem scale (u : Err s x y e) (p : 0 ≤ z) : Err s (z*x) (z*y) (z*e) := by
  have v := Rat.mul_le_mul_of_nonneg_left u.up p
  have w := Rat.mul_le_mul_of_nonneg_left u.down p
  constructor <;> grind

theorem relax (u : Err s x y e) (p : e ≤ f) : Err s x y f :=
  ⟨Rat.le_trans u.up p,Rat.le_trans u.down p⟩
end Err

theorem cube_delta {a b : Rat} (p : 0 ≤ a) (ab : a ≤ b) (b2 : b ≤ 2) :
    b^3-a^3 ≤ 12*(b-a) := by
  have q : 0 ≤ b := Rat.le_trans p ab
  have z : 0 ≤ b-a := by grind
  have u := Rat.mul_le_mul_of_nonneg_right ab p
  have v := Rat.mul_le_mul_of_nonneg_left ab q
  have w := Rat.mul_le_mul_of_nonneg_left b2 q
  have t : b*b+b*a+a*a ≤ 12 := by grind
  have r := Rat.mul_le_mul_of_nonneg_right t z
  grind

theorem slopes {k Y : Nat} (pk : 2 ≤ k) (y : 2*k ≤ Y) :
    large k Y - (logApprox 2 Y)^3 ≤ 20*recp k ∧
    (logApprox 2 Y)^3 - small k Y ≤ 20*recp k := by
  obtain ⟨pl,l,u,pu⟩ := nonneg_bounds pk y
  have g := Rat.le_trans pl l
  have r := Rat.le_of_lt (positive k (by omega))
  have a := cube_delta g u pu
  have b := cube_delta pl l (Rat.le_trans u pu)
  have c := Rat.mul_le_mul_of_nonneg_left (power_mono (Rat.le_trans g u) pu 3) r
  have d := Rat.mul_le_mul_of_nonneg_left (power_mono pl (Rat.le_trans l (Rat.le_trans u pu)) 3) r
  have e : upper k Y - logApprox 2 Y = recp k := by unfold upper; grind
  have f : logApprox 2 Y - lower k Y = recp k := by unfold lower; grind
  rw [e] at a
  rw [f] at b
  unfold large small
  clear l u pl pu r g e f
  grind

def target (b q r Y : Nat) := (logApprox 2 Y)^3 * density b q r Y

theorem logarithm {k Y : Nat} (pk : 2 ≤ k) (y : 2*k ≤ Y) :
    1/8 ≤ (logApprox 2 Y)^3 ∧ (logApprox 2 Y)^3 ≤ 8 := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ Y)
  have t := nest (1/3) (by decide +kernel) (by decide +kernel) 0 1 i
  have a : (1:Rat)/2 ≤ horner (1/3) 0 0 1 := by decide +kernel
  have v : logApprox 2 Y = horner (1/3) 0 0 (i+1) := by
    rw [logApprox,show ((2:Rat)-1)/(2+1)=1/3 by decide +kernel,Nat.add_comm i,e]
  have h : 1/2 ≤ logApprox 2 Y := by rw [v];exact Rat.le_trans a t.1
  obtain ⟨_,_,u,pu⟩ := nonneg_bounds pk y
  exact ⟨Rat.le_trans (by decide +kernel : (1:Rat)/8 ≤ (1/2)^3)
    (power_mono (by decide +kernel) h 3),
    Rat.le_trans (power_mono (by grind) (Rat.le_trans u pu) 3) (by decide +kernel)⟩

theorem mass_estimate {k Y : Nat} {x d : Rat}
    (pk : 2 ≤ k) (y : 2*k ≤ Y) (pd : 0 ≤ d) (ud : d ≤ 1)
    {X : Nat} (h : small k Y * ↑X * d ≤ x ∧ x ≤ large k Y * ↑X * d) :
    Err ↑k x (↑X*((logApprox 2 Y)^3*d)) (20*↑X) := by
  have p : (0:Rat) ≤ ↑X := Rat.natCast_nonneg
  have t := Rat.mul_nonneg p pd
  have a := Rat.mul_le_mul_of_nonneg_right (slopes pk y).1 t
  have b := Rat.mul_le_mul_of_nonneg_right (slopes pk y).2 t
  have c := Rat.mul_le_mul_of_nonneg_left ud (Rat.mul_nonneg
    (Rat.le_of_lt (positive k (by omega))) p)
  have r : Err 1 x (↑X*((logApprox 2 Y)^3*d)) (20*recp k*↑X) := by
    constructor <;> grind
  have scale (a b : Rat) (e : 1*(a-b) ≤ 20*recp k*↑X) : (↑k:Rat)*(a-b) ≤ 20*↑X := by
    rw [Rat.one_mul] at e
    have z := Rat.mul_le_mul_of_nonneg_left e (show (0:Rat) ≤ ↑k from Rat.natCast_nonneg)
    rw [← Rat.mul_assoc,← Rat.mul_assoc,Rat.mul_comm (↑k:Rat) 20,Rat.mul_assoc 20,
      Rat.mul_comm (↑k:Rat) (recp k),inverse k (by omega),Rat.mul_one] at z
    exact z
  exact ⟨scale _ _ r.up,scale _ _ r.down⟩

#print axioms slopes
#print axioms logarithm
#print axioms mass_estimate
end Egyptian.Fourth
