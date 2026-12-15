import CriticalPlane
import FactorTree

/-! Primitive residue pairs via a finite prime filter. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.FactorTree
set_option maxHeartbeats 1600000
variable {L p : Nat} {ps : List Nat} {f : Test}

def visible (ps : List Nat) (i j : Nat) :=
  ps.all (fun q => decide (¬(q ∣ i ∧ q ∣ j)))
def mask (ps : List Nat) (f : Test) : Test :=
  fun i j => if visible ps i j then f i j else 0
def vec (L : Nat) (ps : List Nat) (f : Test) := grid L (mask ps f)
def Inside (ps : List Nat) (L : Nat) := ∀ p ∈ ps, p ∣ L

theorem mask_good (d : Inside ps L) (h : Good L f) : Good L (mask ps f) := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · unfold mask
    split
    · exact h.pos _ _
    · exact Rat.le_refl
  · have e : visible ps (i+L) j = visible ps i j := by
      apply Bool.eq_iff_iff.mpr
      simp only [visible,List.all_eq_true,decide_eq_true_eq]
      exact forall_congr' (fun q => forall_congr' (fun hq => by
        rw [← Nat.dvd_add_iff_left (d q hq)]))
    simp only [mask,h.left,e]
  · have e : visible ps i (j+L) = visible ps i j := by
      apply Bool.eq_iff_iff.mpr
      simp only [visible,List.all_eq_true,decide_eq_true_eq]
      exact forall_congr' (fun q => forall_congr' (fun hq => by
        rw [← Nat.dvd_add_iff_left (d q hq)]))
    simp only [mask,h.right,e]

theorem scale_mask (v : Valid (p::ps) 1) (f : Test) :
    twist p (mask ps f) = mask ps (twist p f) := by
  obtain ⟨w,pr,_,np⟩ := in_tail v
  have r (q) (hq : q ∈ ps) (i) : q ∣ p*i ↔ q ∣ i := by
    have pq := (w.2 _ hq).1
    have e : ¬ q ∣ p := by
      intro dvd
      have t := ((Finite.prime_spec p).mp pr).2 q dvd
      have := big pq
      exact np ((show q=p by omega) ▸ hq)
    exact ⟨fun u => ((Split.cop pq p).mpr e).dvd_of_dvd_mul_left u,
      fun u => Nat.dvd_trans u (Nat.dvd_mul_left _ _)⟩
  funext i j
  have e : visible ps (p*i) (p*j) = visible ps i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [visible,List.all_eq_true,decide_eq_true_eq]
    exact forall_congr' (fun q => forall_congr' (fun hq => by rw [r q hq,r q hq]))
  simp only [twist,mask,e]

theorem vector_step (v : Valid (p::ps) 1) (d : Inside (p::ps) L) (h : Good L f) :
    vec L (p::ps) f + recp p * recp p * vec L ps (twist p f) = vec L ps f := by
  have g := mask_good (ps:=ps) (fun _ u => d _ (List.mem_cons_of_mem p u)) h
  have pp : 0 < p := Nat.le_of_lt (big (in_tail v).2.1)
  unfold vec
  rw [← scale_mask v,← grid_dvd pp (d _ List.mem_cons_self) g,← grid_add]
  apply congrArg (grid L)
  funext i j
  by_cases a : p ∣ i ∧ p ∣ j <;> simp only [mask,both,visible,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,a,not_true_eq_false,not_false_eq_true,false_and,true_and,ite_true,ite_false,Rat.zero_add,Rat.add_zero]
  congr 1 <;> first | rfl | exact Subsingleton.elim _ _

theorem clear (L : Nat) (f : Test) : vec L [] f = grid L f := by
  unfold vec
  apply congrArg (grid L)
  funext i j
  simp [mask,visible]

theorem primitive_count (v : Valid ps 1) (d : Inside ps L) :
    vec L ps (fun _ _ => 1) = ↑L*↑L*euler ps := by
  induction ps with
  | nil =>
    rw [clear,grid_const,show euler [] = 1 by decide +kernel]
    grind
  | cons p ps ih =>
    have b := ih (in_tail v).1 (fun _ u => d _ (List.mem_cons_of_mem _ u))
    have t := vector_step v d (f:=fun _ _ => 1) ⟨fun _ _ => by decide,fun _ _ => rfl,fun _ _ => rfl⟩
    unfold twist at t
    rw [b] at t
    rw [euler_step v]
    grind

#print axioms vector_step
#print axioms primitive_count
end Egyptian.Critical
