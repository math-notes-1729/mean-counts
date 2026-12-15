import BoxCoefficient
import BoxPoints
import WindowLimit

/-! The first linear box estimate for arbitrary sets of compatible classes. -/
namespace Egyptian.WindowClasses
open MeanDensity MeanDensity.Composite Egyptian.BoxPoints Egyptian.ClassError
open Egyptian.WindowLimit Egyptian.WindowCount Egyptian.Harmonic
set_option maxHeartbeats 2000000
variable {k : Nat} [NeZero k] {F u L v H r n q b c : Nat} {f : Nat → Rat}

def mainTerm (c m H L : Nat) (J P : Rat) :=
  (↑m:Rat)*recp c*P*↑(H*L)*J

theorem total (pf : 0 < F) (hq : 2*F ≤ 2^q)
    (lo : F ≤ r) (hi : r+n ≤ 2*F) (hf : Mesh r n f) (cut : 2*F ≤ b)
    (s : List (Box k)) (u L v H j : Nat) :
    Near (↑(points s u L v H r n).length)
      ((↑s.length:Rat)*(↑(H*L)*f j*PrimeCut.value k b))
      ((↑s.length:Rat)*bound k L H F q) := by
  induction s with
  | nil =>
    simp only [points,List.flatMap_nil,List.length_nil,Near]
    grind
  | cons x s ih =>
    have g := box (Nat.pos_of_ne_zero (NeZero.ne k)) pf hq (FirstLift.box_ok x)
      lo hi hf cut u L v H j
    rw [← BoxPoints.length] at g
    change Near (↑(single x u L v H r n ++ points s u L v H r n).length) _ _
    rw [List.length_append,List.length_cons,Rat.natCast_add,Rat.natCast_add]
    unfold Near at *
    grind

theorem all (pf : 0 < F) (hq : 2*F ≤ 2^q) (lo : F ≤ r) (hi : r+n ≤ 2*F)
    (hf : Mesh r n f) (cut : 2*F ≤ b) (large : k ≤ b) (hc : Full (Box k) c)
    {s : List (Box k)} (hs : s.Nodup) (u L v H j : Nat) :
    let l := points s u L v H r n
    l.Nodup ∧ (∀ x, x ∈ l ↔ inside u L v H r n x ∧ ∃ w ∈ s, tag w x) ∧
    s.length ≤ c ∧ c ≤ k^3 ∧
    Near (↑l.length) (mainTerm c s.length H L (f j) (PrimeCut.product 1 b))
      ((↑s.length:Rat)*bound k L H F q) := by
  have p : 0 < r := by omega
  have e := BoxCoefficient.support hc hs
  refine ⟨nd p hs,spec p,e.1,e.2,?_⟩
  have g := total pf hq lo hi hf cut s u L v H j
  rw [BoxCoefficient.normalize hc large] at g
  dsimp only [mainTerm]
  unfold Near at *
  grind

theorem smaller {x : Point} (hi : r+n ≤ 2*F)
    (sep : (2*F)*(2*F) ≤ (u+1)*(u+1)*(v+1))
    (h : inside u L v H r n x) : x.1 < x.2.2.2 := by
  obtain ⟨_,w,ua,_,vd,_,_,eq⟩ := h
  have f := Nat.le_trans (Nat.mul_le_mul (show x.1 ≤ 2*F by omega)
    (show x.1 ≤ 2*F by omega)) sep
  have g : (u+1)*(u+1)*(v+1) ≤ x.2.1*x.2.1*x.2.2.1 := Nat.mul_le_mul (Nat.mul_le_mul ua ua) vd
  by_cases t : x.1 < x.2.2.2
  · exact t
  have := Nat.mul_le_mul_left x.1 (Nat.le_of_not_lt t)
  omega

theorem ordered {s : List (Box k)} (pr : 0 < r) (hi : r+n ≤ 2*F)
    (sep : (2*F)*(2*F) ≤ (u+1)*(u+1)*(v+1)) :
    (points s u L v H r n).filter (fun x => decide (x.1 < x.2.2.2)) =
    points s u L v H r n := by
  apply List.filter_eq_self.mpr
  intro x h
  exact decide_eq_true (smaller hi sep ((spec pr _).mp h).1)

#print axioms total
#print axioms all
#print axioms smaller
#print axioms ordered
end Egyptian.WindowClasses
