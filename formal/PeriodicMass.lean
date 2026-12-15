import LogBlock

/-! Periodic harmonic weights with an explicit endpoint discrepancy.
All weights can themselves be weighted sums on the other coordinates. -/
namespace Egyptian.Harmonic
open Egyptian.Selberg
set_option maxHeartbeats 1800000

def Periodic (M : Nat) (w : Nat → Rat) :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, w (i+M) = w i

theorem sum_nonneg {s H : Nat} {w : Nat → Rat} (h : ∀ i, s ≤ i → i < s+H → 0 ≤ w i) :
    0 ≤ mass s H w := by
  induction H with
  | zero => rw [empty];exact Rat.le_refl
  | succ H ih =>
    rw [last]
    have x := ih (fun i si hi => h i si (by omega))
    have y := h (s+H) (by omega) (by omega)
    grind

theorem mass_ge {s H : Nat} {w : Nat → Rat} (h : ∀ i, 0 ≤ w i) :
    0 ≤ mass s H w := sum_nonneg (fun i _ _ => h i)

theorem mass_mono {s H : Nat} {f g : Nat → Rat} (l : ∀ i, s ≤ i → i < s+H → f i ≤ g i) :
    mass s H f ≤ mass s H g := by
  induction H with
  | zero => rw [empty,empty];exact Rat.le_refl
  | succ H ih =>
    rw [last,last]
    have x := ih (fun i si hi => l i si (by omega))
    have y := l (s+H) (by omega) (by omega)
    grind

variable {M : Nat} {w : Nat → Rat}

theorem rotate (h : Periodic M w) (s : Nat) : mass s M w = mass 0 M w := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e := (first s M w).symm.trans (last s M w)
    rw [h.2 s,ih] at e
    grind

theorem repeated (h : Periodic M w) (s k : Nat) :
    mass s (M*k) w = ↑k*mass 0 M w := by
  induction k with
  | zero => rw [Nat.mul_zero,empty];grind
  | succ k ih =>
    rw [Nat.mul_succ,join,rotate h (s+M*k),ih,Rat.natCast_add]
    grind

theorem period_error (p : 0 < M) (h : Periodic M w) (s H : Nat) :
    let T := mass 0 M w
    (↑M:Rat)*mass s H w ≤ ↑H*T + ↑M*T ∧
    (↑H:Rat)*T ≤ ↑M*mass s H w + ↑M*T := by
  have sub (a b : Nat) (le : a ≤ b) : mass s a w ≤ mass s b w := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    have e : 0 ≤ mass (s+a) j w := mass_ge h.1
    rw [join];grind
  have lo := sub _ _ (Nat.mul_div_le H M)
  have hi := sub _ _ (Nat.le_of_lt (Nat.lt_mul_div_succ H p))
  rw [repeated h] at lo hi
  have t := mass_ge (s := 0) (H := M) h.1
  have a := Rat.mul_le_mul_of_nonneg_left lo (Rat.natCast_nonneg (a := M))
  have b := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a := M))
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.mul_div_le H M)) t
  have d := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_mul_div_succ H p))) t
  simp only [Rat.natCast_add,Rat.natCast_mul] at a b c d
  dsimp only
  grind

def weighted (s H : Nat) (f : Nat → Rat) := mass s H (fun i => recp i * f i)
def fluct (s H : Nat) (M : Nat) (w : Nat → Rat) :=
  (↑M:Rat)*mass s H w - ↑H*mass 0 M w

def error (s H M : Nat) (w : Nat → Rat) :=
  (↑M:Rat)*weighted s H w - hsum s H * mass 0 M w

private theorem by_parts (s H M : Nat) (w : Nat → Rat) :
    error s (H+1) M w - recp (s+H+1) * fluct s (H+1) M w =
    error s H M w - recp (s+H) * fluct s H M w +
      (recp (s+H)-recp (s+H+1))*fluct s (H+1) M w := by
  unfold error weighted hsum fluct
  rw [last,last,last,Rat.natCast_add H]
  grind

private theorem bounded {x A y : Rat} (lo : -A ≤ x) (hi : x ≤ A) (p : 0 ≤ y) :
    -(y*A) ≤ y*x ∧ y*x ≤ y*A := by
  have := Rat.mul_le_mul_of_nonneg_left lo p
  have := Rat.mul_le_mul_of_nonneg_left hi p
  grind

theorem discrepancy (p : 0 < M) (h : Periodic M w) {s : Nat} (ps : 0 < s) (H : Nat) :
    let T := (↑M:Rat)*mass 0 M w;
    -(recp s*T) ≤ error s H M w ∧ error s H M w ≤ recp s*T := by
  let T := (↑M:Rat)*mass 0 M w;
  have ft (i : Nat) : -T ≤ fluct s i M w ∧ fluct s i M w ≤ T := by
    have := period_error p h s i
    unfold T fluct;grind
  have bounds (n : Nat) :
      let U := (recp s - recp (s+n))*T
      let V := error s n M w - recp (s+n)*fluct s n M w;
      -U ≤ V ∧ V ≤ U := by
    induction n with
    | zero =>
      simp only [error,weighted,hsum,fluct,empty,Nat.add_zero]
      grind
    | succ n ih =>
      have t := decreasing (by omega : 0 < s+n) (Nat.le_succ (s+n))
      have e := bounded (ft (n+1)).1 (ft (n+1)).2
        (show 0 ≤ recp (s+n)-recp (s+n+1) by grind)
      dsimp only at ih ⊢
      rw [← Nat.add_assoc,by_parts]
      grind
  have a := bounds H
  have b := bounded (ft H).1 (ft H).2 (Rat.le_of_lt (positive (s+H) (by omega)))
  dsimp only at a ⊢
  unfold T at *
  grind

#print axioms rotate
#print axioms repeated
#print axioms period_error
#print axioms discrepancy
end Egyptian.Harmonic
