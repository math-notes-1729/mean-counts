import FactorMass

/-! On a >= 2 both multiplicities agree, even if f exceeds X/2.
Both windows here retain the order cut. The result only concerns
the accepted keys, not an unsieved or truncated proxy. -/
namespace Egyptian.FactorLift
open Egyptian.BoxPoints Egyptian.FirstWindow Egyptian.Boxes
set_option maxHeartbeats 1200000

theorem strict {m X a D f c : Nat} {P : Nat → Bool} (ha : 2 ≤ a)
    (h : (a,D,f,c) ∈ keys m X (Band.hi P X)) :
    2*a < c*E a D f := by
  have v := (mem_keys.mp h).1
  have o := (valid_iff.mp v).2.2.2
  by_cases g : 2*a = c*E a D f
  · have u : tie m (a,D,f,c) = true := by
      rw [tie,decide_eq_true_eq]
      change a = c*E a D f-a
      omega
    have x : a = 1 := (tie_data v u).1
    omega
  · omega

theorem copies {a : Nat} (ha : 2 ≤ a) (m X : Nat) (P : Nat → Bool) (D f : Nat) :
    (fibre true m X P a D f).Perm (fibre false m X P a D f) := by
  apply (List.perm_ext_iff_of_nodup (fibre_nd _ _ _ _ _ _ _)
    (fibre_nd _ _ _ _ _ _ _)).mpr
  intro c
  rw [mem_fibre,mem_fibre]
  exact ⟨fun v => ⟨v.1,by simp⟩,fun v => ⟨v.1,fun _ => strict ha v.1⟩⟩

theorem double {a : Nat} (ha : 2 ≤ a) (m X : Nat) (P : Nat → Bool) (D f : Nat) :
    multiplicity m X P a D f = 2*(fibre false m X P a D f).length := by
  rw [multiplicity,(copies ha m X P D f).length_eq,Nat.two_mul]

theorem double_test {x : Point} (ha : 2 ≤ x.2.1) (d : Bool) (m X : Nat)
    (P : Nat → Bool) (keep : Key → Bool) :
    massAt d m X P keep x =
    2*((cs d false m X P x).filter fun c => keep (key d x c)).length := by
  dsimp only [massAt,cs]
  rw [((copies ha m X P x.2.2.1 (factor d x)).filter _).length_eq,Nat.two_mul]

theorem double_projection {l : List Point} (n : l.Nodup) (p : ∀ x ∈ l, proper x)
    (ha : ∀ x ∈ l, 2 ≤ x.2.1) (d : Bool) (m X : Nat)
    (P : Nat → Bool) (keep : Key → Bool) :
    weighted m (sliceKeys d m X P l keep) =
      2*((generate d false m X P l).filter keep).length := by
  rw [weighted_projection n p,generated_length,Nat.two_mul]
  clear p n
  induction l with
  | nil => rfl
  | cons x l ih =>
    have g := ih fun y h => ha y (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons,double_test (ha x (by simp)),g,
      List.map_cons,List.sum_cons]
    omega

#print axioms strict
#print axioms copies
#print axioms double
#print axioms double_test
#print axioms double_projection
end Egyptian.FactorLift
