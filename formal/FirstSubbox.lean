import SubboxLimit

/-! Finite arbitrary subboxes in the first power range, with Cauchy
representatives and the actual, strictly ordered, duplicate-free points. -/
namespace Egyptian.FirstSubbox
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.ClassError
open Egyptian.BoxPoints Egyptian.FirstPowerBox Egyptian.DyadicCut
set_option maxHeartbeats 2400000
variable {k : Nat} [NeZero k]
variable {A D F B C P c : Nat}

theorem estimate (w : FirstPowerBox.Range A D F P B C)
    (x : Span A) (y : Span D) (z : Span F) (kb : k ≤ B)
    (hc : Full (Box k) c) {s : List (Box k)} (hs : s.Nodup) :
    let l := DyadicCut.rows x y z s
    l.Nodup ∧
    (∀ a, a ∈ l ↔ contains x y z a ∧ ∃ t ∈ s, tag t a) ∧
    Enclosures.CauchyQ (representative x y z s.length c) ∧
    ∀ b j : Nat, 2*F ≤ b →
      Near (↑B * ↑l.length) (↑B * main x y z s.length c b j) (↑((16*C+14)*(A*D))) := by
  have pp : 0 < P := Nat.lt_of_lt_of_le (by decide) w.big
  have pa := Nat.lt_of_lt_of_le pp w.lowA
  have pf := Nat.lt_of_lt_of_le pp w.lowF
  have pd := Nat.lt_of_lt_of_le (Nat.mul_pos pp pf) w.first
  have a := initial x
  have d := initial y
  have t := initial z
  have i : Subbox A D F (x.start-1) (x.steps 0) (y.start-1) (y.steps 0) z.start (z.steps 0) :=
    ⟨by omega,by omega,a.2.2,d.2.2,t.1,t.2.1⟩
  have p := (BoxCoefficient.size hc).1
  have h := (BoxCoefficient.support hc hs).1
  have g := result w i kb hc hs (initial_member z pf) (Nat.le_refl _) 0
  refine ⟨g.1,fun r => ?_,converges x y z pf p h,?_⟩
  · exact (g.2.1 r).trans (and_congr_left' (member x y z pa pd r))
  · intro b j cut
    have u := (result w i kb hc hs (initial_member z pf) cut 0).2.2
    rw [← base x y z] at u
    have q := connect u (transfer w x y z p h b j)
    rw [← Rat.natCast_add,← Nat.add_mul,BoxPower.cost,show 16*C+10+4=16*C+14 by omega] at q
    exact q

theorem first (w : FirstPowerBox.Range A D F P B C)
    (x : Span A) (y : Span D) (z : Span F) (kb : k ≤ B)
    {s : List (Box k)} (hs : s.Nodup) :
    ∃ c, Full (Box k) c ∧ 0 < c ∧ s.length ≤ c ∧ c ≤ k^3 ∧
    let l := DyadicCut.rows x y z s
    l.Nodup ∧
    (∀ a, a ∈ l ↔ contains x y z a ∧ ∃ t ∈ s, tag t a) ∧
    Enclosures.CauchyQ (representative x y z s.length c) ∧
    ∀ i : Nat, Near (↑B * ↑l.length) (↑B * representative x y z s.length c i)
      (↑((16*C+14)*(A*D))) := by
  obtain ⟨f⟩ := factorable k (Nat.pos_of_ne_zero (NeZero.ne k))
  have hc := boxProduct f
  have g := estimate w x y z kb hc hs
  exact ⟨_,hc,boxPositive f,(BoxCoefficient.support hc hs).1,BoxCoefficient.cube f,
    g.1,g.2.1,g.2.2.1,fun i => g.2.2.2 _ i (Nat.le_add_right _ _)⟩

#print axioms estimate
#print axioms first
end Egyptian.FirstSubbox
