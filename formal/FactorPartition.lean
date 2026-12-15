import FactorMass

/-! An exact partition, keeping both the diagonal and the complement.
The two possible ties f=e and y=z enter different tests. -/
namespace Egyptian.FactorLift
open Egyptian.Boxes Egyptian.FirstWindow Egyptian.BoxPoints
set_option maxHeartbeats 1200000

def diagonal (ks : List Key) :=
  ks.filter fun k => decide (k.2.2.1 = cofactor k)

def outside (l : List Point) (ks : List Key) :=
  ks.filter fun k => decide (project k ∉ l ∧ k.2.2.1 ≠ cofactor k)

theorem split (m : Nat) (l : List Point) (p : ∀ x ∈ l, proper x) (ks : List Key) :
    weighted m ks = weighted m (restrict true l ks) + weighted m (restrict false l ks) +
      weighted m (diagonal ks) + weighted m (outside l ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have off : project k ∈ l → k.2.2.1 ≠ cofactor k := by
      intro h
      have u := (p _ h).1
      change min k.2.2.1 (cofactor k) < max k.2.2.1 (cofactor k) at u
      omega
    simp only [restrict,diagonal,outside,weighted] at *
    by_cases h : project k ∈ l
    · have t := off h
      cases e : side k <;> simp [h,t,e] at * <;> omega
    · by_cases t : k.2.2.1 = cofactor k <;> simp [h,t] at * <;> omega

def branch (d : Bool) (m X : Nat) (P : Nat → Bool) (l : List Point) :=
  (l.map fun x => multiplicity m X P x.2.1 x.2.2.1 (factor d x)).sum

theorem band (m X : Nat) (P : Nat → Bool) {l : List Point}
    (n : l.Nodup) (p : ∀ x ∈ l, proper x) :
    let ks := keys m X (Band.hi P X)
    Band.inc P (Boxes.F m) X =
      branch true m X P l + branch false m X P l +
      weighted m (diagonal ks) + weighted m (outside l ks) := by
  dsimp only
  rw [solutions_eq,← labelSum_eq]
  change weighted m (keys m X (Band.hi P X)) = _
  rw [split m l p,weight_all n p,weight_all n p]
  rfl

theorem bin (m X : Nat) (P : Nat → Bool) (i j t : Nat) {l : List Point}
    (n : l.Nodup) (p : ∀ x ∈ l, proper x) :
    let ks := FirstGrid.box m X P i j t
    let keep := FirstGrid.matchesBox i j t
    FirstGrid.total m X P i j t =
      (l.map (massAt true m X P keep)).sum + (l.map (massAt false m X P keep)).sum +
      weighted m (diagonal ks) + weighted m (outside l ks) := by
  dsimp only
  change weighted m (FirstGrid.box m X P i j t) = _
  rw [split m l p,original_bin n p,original_bin n p]

#print axioms split
#print axioms band
#print axioms bin
end Egyptian.FactorLift
