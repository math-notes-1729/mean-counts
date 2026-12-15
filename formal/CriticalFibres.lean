import CriticalEnergy
import CriticalLinearity

/-! Sum over all output classes, including nonunits of the modulus.
The same deficit pays for every class together. -/
namespace Egyptian.Critical
open Egyptian.Harmonic
set_option maxHeartbeats 1700000
variable {L T N : Nat} {f : Test}

def fibre (L n a b : Nat) (f : Test) : Test := fun i j =>
  if n*i%L=a ∧ n*j%L=b then f i j else 0
def losses (L T N n : Nat) (f : Test) : Test := fun a b =>
  gap L T N (fibre L n a b f)
def energy (L : Nat) (u : Test) := grid L (fun a b => u a b * u a b)

theorem fibre_good (h : Good L f) (n a b : Nat) : Good L (fibre L n a b f) := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · unfold fibre
    split
    · exact h.pos _ _
    · exact Rat.le_refl
  · simp only [fibre,h.left,Nat.mul_add,Nat.add_mul_mod_self_right]
  · simp only [fibre,h.right,Nat.mul_add,Nat.add_mul_mod_self_right]

theorem all_fibres (pl : 0 < L) (T N n : Nat) (f : Test) :
    grid L (losses L T N n f) = gap L T N f := by
  unfold losses
  rw [grid_gap]
  apply congrArg (gap L T N)
  funext i j
  exact grid_single (Nat.mod_lt _ pl) (Nat.mod_lt _ pl) (f i j)

theorem loss_bound (pl : 0 < L) (pt : 0 < T) (le : T ≤ N) (h : Boxed L f) (n a b : Nat) :
    -losses L T N n (fun _ _ => 1) a b ≤ losses L T N n f a b ∧
      losses L T N n f a b ≤ losses L T N n (fun _ _ => 1) a b := by
  apply trap pl pt le
  · have g : Good L (fun i j => 1+f i j) :=
      ⟨fun i j => by have := h.1 i j;grind,
        fun i j => by rw [h.2.1],fun i j => by rw [h.2.2]⟩
    have v := fibre_good g n a b
    refine Eq.mp (congrArg (Good L) ?_) v
    funext i j
    unfold fibre
    split <;> grind
  · have g : Good L (fun i j => 1-f i j) :=
      ⟨fun i j => by have := h.1 i j;grind,
        fun i j => by rw [h.2.1],fun i j => by rw [h.2.2]⟩
    have v := fibre_good g n a b
    refine Eq.mp (congrArg (Good L) ?_) v
    funext i j
    unfold fibre
    split <;> grind

theorem energy_bound (pl : 0 < L) (pt : 0 < T) (le : T ≤ N) (h : Boxed L f) (n : Nat) :
    energy L (losses L T N n f) ≤ (2*↑L*↑L*recp T)*(2*↑L*↑L*recp T) := by
  apply grid_square (loss_bound pl pt le h n)
  rw [all_fibres pl]
  exact (deficit pl pt le).2

#print axioms all_fibres
#print axioms energy_bound
end Egyptian.Critical
