import BoxPower
import WindowClasses

/-! Small-factor version of the first range with a power saving,
for arbitrary half-open subboxes with integral endpoints. -/
namespace Egyptian.FirstPowerBox
open MeanDensity MeanDensity.Composite Egyptian.BoxPoints Egyptian.ClassError
open Egyptian.BoxLoss Egyptian.BoxPower Egyptian.WindowClasses Egyptian.WindowLimit
set_option maxHeartbeats 2200000

variable {k : Nat} [NeZero k]
variable {A D F P B C c b u L v H r n : Nat} {f : Nat → Rat}

structure Range (A D F P B C : Nat) : Prop where
  big : 2 ≤ P
  lowA : P ≤ A
  lowF : P ≤ F
  first : P*F ≤ D
  gap : (P*F)*(P*F) ≤ A*A*D
  root : B^4 ≤ P
  next : P < (B+1)^4
  growth : F ≤ P^C

structure Subbox (A D F u L v H r n : Nat) : Prop where
  a : A ≤ u+1
  d : D ≤ v+1
  l : L ≤ A
  h : H ≤ D
  lo : F ≤ r
  hi : r+n ≤ 2*F

def smallerPoints (s : List (Box k)) (u L v H r n : Nat) :=
  (points s u L v H r n).filter (fun x => decide (x.1 < x.2.2.2))

theorem result (w : Range A D F P B C) (i : Subbox A D F u L v H r n)
    (kb : k ≤ B) (hc : Full (Box k) c) {s : List (Box k)} (hs : s.Nodup)
    (hf : Mesh r n f) (cut : 2*F ≤ b) (j : Nat) :
    let l := smallerPoints s u L v H r n
    l.Nodup ∧
    (∀ x, x ∈ l ↔ (BoxPoints.inside u L v H r n x ∧ x.1 < x.2.2.2) ∧
      ∃ z ∈ s, tag z x) ∧
    Near (↑B * ↑l.length) (↑B * mainTerm c s.length H L (f j) (PrimeCut.product 1 b))
      (↑(cost C*(A*D))) := by
  have pk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have pp : 0 < P := Nat.lt_of_lt_of_le (by decide) w.big
  have pf := Nat.lt_of_lt_of_le pp w.lowF
  have pr := Nat.lt_of_lt_of_le pf i.lo
  have pb := Nat.lt_of_lt_of_le pk kb
  have bp : B ≤ P := Nat.le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) _) w.root
  have cutk : k ≤ b := by have := w.lowF; omega
  have t := Nat.mul_le_mul_right F w.big
  have sep := Nat.le_trans (Nat.mul_le_mul t t)
    (Nat.le_trans w.gap (Nat.mul_le_mul (Nat.mul_le_mul i.a i.a) i.d))
  have a := WindowClasses.all pf (cover w.next w.growth) i.lo i.hi hf cut cutk hc hs u L v H j
  dsimp only at a
  dsimp only [smallerPoints]
  rw [ordered pr i.hi sep]
  refine ⟨a.1,?_,?_⟩
  · intro x
    rw [a.2.1]
    exact ⟨fun ⟨e,g⟩ => ⟨⟨e,smaller i.hi sep e⟩,g⟩,fun h => ⟨h.1.1,h.2⟩⟩
  · have g := combined pk pf i.l i.h w.lowA w.lowF w.first
      (Nat.le_trans a.2.2.1 a.2.2.2.1) a.2.2.2.2
    exact rescale pp g (polynomial pk kb w.root C)

#print axioms result
end Egyptian.FirstPowerBox
