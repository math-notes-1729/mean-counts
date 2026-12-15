import CriticalPrimitive
import ZetaSieve

/-! Transfer a prime condition from the two vector coordinates to
the scalar. Truncating at T instead of T/p gives a one-sided error. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.FactorTree Egyptian.ZetaSieve
set_option maxHeartbeats 1900000
variable {L p T U : Nat} {ps qs : List Nat} {f : Test}

def partialMass (L T : Nat) (ps qs : List Nat) (f : Test) :=
  mass 1 T (fun k => weight qs k * vec L ps (twist k f))

theorem weight_nn (qs : List Nat) {k : Nat} (hk : 0 < k) : 0 ≤ weight qs k := by
  have g := Rat.le_of_lt (positive k hk)
  unfold weight
  split
  · exact Rat.mul_nonneg g g
  · exact Rat.le_refl

theorem monotone (d : Inside ps L) (h : Good L f) (le : T ≤ U) (qs : List Nat) :
    partialMass L T ps qs f ≤ partialMass L U ps qs f := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold partialMass
  rw [join]
  have a : 0 ≤ mass (1+T) u (fun k => weight qs k * vec L ps (twist k f)) := by
    apply sum_nonneg
    intro k hk _
    exact Rat.mul_nonneg (weight_nn qs (by omega))
      (grid_nn (mask_good d (twist_good k h)).pos)
  grind

theorem vector (v : Valid (p::ps) 1) (d : Inside (p::ps) L) (h : Good L f)
    (T : Nat) (qs : List Nat) :
    partialMass L T (p::ps) qs f + recp p * recp p * partialMass L T ps qs (twist p f) =
      partialMass L T ps qs f := by
  unfold partialMass mass
  rw [← Selberg.smul,← Selberg.add]
  apply Selberg.congr
  intro k _
  have t := vector_step v d (twist_good k h)
  have e : twist p (twist k f) = twist k (twist p f) := by
    funext i j
    simp only [twist,← Nat.mul_assoc,Nat.mul_comm k p]
  rw [e] at t
  rw [← t]
  grind

theorem scalar (v : Valid (p::qs) 1) (L T : Nat) (ps : List Nat) (f : Test) :
    partialMass L T ps (p::qs) f + recp p * recp p * partialMass L (T/p) ps qs (twist p f) =
      partialMass L T ps qs f := by
  have pp : 0 < p := Nat.le_of_lt (big (in_tail v).2.1)
  have nd : (multiples p T).Nodup := Finite.ndmap (List.nodup_range' 1)
    (fun _ _ _ _ e => Nat.mul_left_cancel pp e)
  have sub : multiples p T ⊆ List.range' 1 T := fun _ h => ((spec pp).mp h).1
  have e : Selberg.S (multiples p T) (fun k => weight qs k * vec L ps (twist k f)) =
      recp p * recp p * partialMass L (T/p) ps qs (twist p f) := by
    unfold multiples partialMass mass
    rw [← Selberg.smul]
    unfold Selberg.S
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro k hk
    have eq : twist (p*k) f = twist k (twist p f) := by
      funext i j
      simp only [twist,Nat.mul_assoc]
    simp only [Function.comp_apply,eq,scaled v (List.mem_range'_1.mp hk).1,Rat.mul_assoc]
  rw [← e,Selberg.subset_sum (List.nodup_range' 1) nd sub]
  unfold partialMass mass
  rw [← Selberg.add]
  apply Selberg.congr
  intro i hi
  by_cases d : p ∣ i <;> simp [spec pp,hi,d,weight,accept] <;> grind

theorem transfer (v : Valid (p::ps) 1) (w : Valid (p::qs) 1)
    (d : Inside (p::ps) L) (h : Good L f) (T : Nat) :
    partialMass L T (p::ps) qs f ≤ partialMass L T ps (p::qs) f := by
  have a := scalar w L T ps f
  have b := vector v d h T qs
  have g := Rat.le_of_lt (positive p (Nat.le_of_lt (big (in_tail v).2.1)))
  have e := monotone (ps:=ps) (fun _ u => d _ (List.mem_cons_of_mem p u))
    (twist_good p h) (Nat.div_le_self T p) qs
  have c := Rat.mul_le_mul_of_nonneg_left e (Rat.mul_nonneg g g)
  grind

#print axioms vector
#print axioms scalar
#print axioms transfer
end Egyptian.Critical
