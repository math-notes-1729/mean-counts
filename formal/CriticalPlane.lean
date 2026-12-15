import CriticalGrid

/-! Two-dimensional residue sums and exact removal of the subgrid
where both coordinates are divisible by the same divisor. -/
namespace Egyptian.Critical
open Egyptian.Harmonic
set_option maxHeartbeats 1600000
abbrev Test := Nat → Nat → Rat
variable {L p k : Nat} {f g : Test}

structure Good (L : Nat) (f : Test) : Prop where
  pos : ∀ i j, 0 ≤ f i j
  left : ∀ i j, f (i+L) j = f i j
  right : ∀ i j, f i (j+L) = f i j

def grid (L : Nat) (f : Test) := axis L (fun i => axis L (f i))
def twist (k : Nat) (f : Test) : Test := fun i j => f (k*i) (k*j)
def both (p : Nat) (f : Test) : Test :=
  fun i j => if p ∣ i ∧ p ∣ j then f i j else 0

theorem axis_nn {u : Nat → Rat} (h : ∀ i, 0 ≤ u i) : 0 ≤ axis L u := by
  apply sum_nonneg
  exact fun i _ _ => h i

theorem grid_nn (h : ∀ i j, 0 ≤ f i j) : 0 ≤ grid L f :=
  axis_nn (fun i => axis_nn (h i))

theorem grid_add (L : Nat) (f g : Test) :
    grid L (fun i j => f i j + g i j) = grid L f + grid L g := by
  simp only [grid,axis_add]

theorem grid_const (L : Nat) (t : Rat) :
    grid L (fun _ _ => t) = ↑L*(↑L*t) := by simp only [grid,axis_const]

theorem axis_per (h : Good L f) : Periodic L (fun i => axis L (f i)) := by
  refine ⟨fun i => axis_nn (h.pos i),fun i => ?_⟩
  exact axis_congr (fun j _ => h.left i j)

theorem add_multi {u : Nat → Rat} (h : ∀ i, u (i+L)=u i) (i k : Nat) :
    u (i+k*L)=u i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]

theorem twist_good (k : Nat) (h : Good L f) : Good L (twist k f) := by
  refine ⟨fun _ _ => h.pos _ _,?_,?_⟩
  · intro i j
    unfold twist
    rw [Nat.mul_add]
    exact add_multi (u:=fun i => f i (k*j)) (fun i => h.left i _) _ k
  · intro i j
    unfold twist
    rw [Nat.mul_add]
    exact add_multi (h.right _) _ k

theorem unit_grid (pl : 0 < L) (cop : Nat.Coprime L k) (h : Good L f) :
    grid L (twist k f) = grid L f := by
  refine Eq.trans (axis_congr ?_) (unit_axis pl cop (axis_per h))
  intro i _
  exact unit_axis pl cop ⟨h.pos _,h.right _⟩

theorem grid_dvd (pp : 0 < p) (d : p ∣ L) (h : Good L f) :
    grid L (both p f) = recp p * recp p * grid L (twist p f) := by
  let u : Test := fun i j => f i (p*j)
  have v : Good L u := ⟨fun _ _ => h.pos _ _,fun _ _ => h.left _ _,by
    intro i j
    unfold u
    rw [Nat.mul_add]
    exact add_multi (h.right _) _ p⟩
  have e (i) : axis L (both p f i) =
      recp p * (if p ∣ i then axis L (u i) else 0) := by
    unfold both
    by_cases a : p ∣ i
    · simp only [a,true_and,ite_true]
      exact axis_dvd pp d ⟨h.pos i,h.right i⟩
    · simp [a,axis_const]
  unfold grid
  simp only [e,axis_scale]
  rw [axis_dvd pp d (axis_per v),Rat.mul_assoc]
  rfl

#print axioms twist_good
#print axioms unit_grid
#print axioms grid_dvd
end Egyptian.Critical
