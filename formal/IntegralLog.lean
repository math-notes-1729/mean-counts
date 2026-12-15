import LogBlock

/-! The Darboux definition of log X for integer X. The j-th mesh has
step 1/2^(j+1). The summand (1/r)/(i/r) is simply 1/i. -/
namespace Egyptian.IntegralLog
open Egyptian.Harmonic Egyptian.Enclosures
set_option maxHeartbeats 1400000

def size (j : Nat) := 2^(j+1)
def width (X j : Nat) := (X-1)*size j
def left (X j : Nat) := hsum (size j) (width X j)
def right (X j : Nat) := hsum (size j+1) (width X j)

variable {s H X j n : Nat}

theorem size_pos (j : Nat) : 0 < size j := Nat.pow_pos (by decide)
theorem size_gt (j : Nat) : j < size j := by
  have h : j+1 < 2^(j+1) := Nat.lt_two_pow_self
  exact Nat.lt_trans (Nat.lt_succ_self _) h

theorem half (s : Nat) (hs : 0 < s) : 2*recp (2*s) = recp s := by
  have e := inverse (2*s) (by omega)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at e
  have h := inverse s hs
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ (natpos hs) <;> grind

theorem doubles (p : 0 < s) (H : Nat) :
    hsum (2*s) (2*H) ≤ hsum s H ∧ hsum (s+1) H ≤ hsum (2*s+1) (2*H) := by
  unfold hsum
  induction H with
  | zero => simp [empty]
  | succ H ih =>
    have a := decreasing (show 0 < 2*(s+H) by omega) (show 2*(s+H) ≤ 2*(s+H)+1 by omega)
    have b := decreasing (show 0 < 2*(s+H)+1 by omega)
      (show 2*(s+H)+1 ≤ 2*(s+1+H) by omega)
    have c := half (s+H) (by omega)
    have d := half (s+1+H) (by omega)
    rw [show 2*H.succ=2*H+1+1 by omega,last,last,last,last,last,last]
    rw [show 2*s+2*H=2*(s+H) by omega,show 2*s+1+2*H=2*(s+H)+1 by omega,
      show 2*s+(2*H+1)=2*(s+H)+1 by omega,
      show 2*s+1+(2*H+1)=2*(s+1+H) by omega]
    grind

theorem refine_mesh (X j : Nat) :
    left X (j+1) ≤ left X j ∧ right X j ≤ right X (j+1) := by
  have a : size (j+1) = 2*size j := by unfold size; rw [Nat.pow_succ,Nat.mul_comm]
  have b : width X (j+1) = 2*width X j := by unfold width; rw [a];grind
  unfold left right
  rw [a,b]
  exact doubles (size_pos j) _

theorem bracket (X j : Nat) :
    right X j ≤ left X j ∧ left X j - right X j ≤ recp (size j) := by
  have p := size_pos j
  have e := (first (size j) (width X j) recp).symm.trans (last _ _ _)
  have a := decreasing p (Nat.le_add_right _ (width X j))
  have b := positive (size j+width X j) (by omega)
  unfold right left hsum
  grind

theorem nested (X : Nat) (h : j ≤ n) : left X n ≤ left X j ∧ right X j ≤ right X n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction i with
  | zero => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ i ih =>
    exact ⟨Rat.le_trans (refine_mesh X (j+i)).1 ih.1,Rat.le_trans ih.2 (refine_mesh X (j+i)).2⟩

theorem separated (X j n : Nat) : right X j ≤ left X n := by
  rcases Nat.le_total j n with h | h
  · exact Rat.le_trans (nested X h).2 (bracket X n).1
  exact Rat.le_trans (bracket X j).1 (nested X h).1

def Darboux (X : Nat) (f : Nat → Rat) :=
  ∀ j, right X j ≤ f j ∧ f j ≤ left X j

theorem mesh_error {f g : Nat → Rat} (hf : Darboux X f) (hg : Darboux X g)
    (d : Nat) (hj : d ≤ j) (hn : d ≤ n) : (↑d:Rat)*(f j-g n) ≤ 1 := by
  have u := Rat.le_trans (hf j).2 (nested X hj).1
  have v := Rat.le_trans (nested X hn).2 (hg n).1
  have e := (bracket X d).2
  have z := Rat.mul_le_mul_of_nonneg_left (show f j-g n ≤ recp (size d) by grind)
    (Rat.natCast_nonneg (a := d))
  have p := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (size_gt d)))
    (Rat.le_of_lt (positive _ (size_pos d)))
  rw [inverse _ (size_pos d)] at p
  grind

theorem integral (X : Nat) : CauchyQ (left X) := by
  have h : Darboux X (left X) := fun j => ⟨(bracket X j).1,Rat.le_refl⟩
  exact fun d => ⟨d,fun _ _ => mesh_error h h d⟩

#print axioms doubles
#print axioms refine_mesh
#print axioms bracket
#print axioms separated
#print axioms mesh_error
#print axioms integral
end Egyptian.IntegralLog
