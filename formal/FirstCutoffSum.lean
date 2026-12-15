import FirstCutoffLabels

/-! Sum over any duplicate-free selection of labels, before taking a
limit. In the short-f direction the medium-prime argument runs all
the way to the last possible c. In the other direction it stops at Z. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.FirstWindow Egyptian.BoxPoints Egyptian.Finite
set_option maxHeartbeats 1600000

variable {A B F X H Y Z m : Nat} {side : Bool} {l : List Point}

def allowed (side : Bool) (m X H : Nat) (x : Point) : Prop :=
  Base m x.2.1 x.2.2.1 (factor side x) ∧
  X ≤ x.2.1*x.2.2.1*H ∧ hi X (x.2.1*x.2.2.1) (factor side x) ≤ H

def count (side : Bool) (m X : Nat) (P : Nat → Bool) (l : List Point) :=
  (l.map fun x => multiplicity m X P x.2.1 x.2.2.1 (factor side x)).sum

def approx (side : Bool) (Y X : Nat) (P : Nat → Bool) (l : List Point) :=
  (l.map fun x => truncated Y X x.2.1 x.2.2.1 (factor side x) P).sum

def loss (side : Bool) (Y X : Nat) (P : Nat → Bool) (l : List Point) :=
  (l.map fun x => gap Y X x.2.1 x.2.2.1 (factor side x) P).sum

theorem approx_eq (g : ∀ x ∈ l, allowed side m X H x)
    (Y : Nat) (P : Nat → Bool) :
    approx side Y X P l = count side m X P l + loss side Y X P l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have t := ih fun y hy => g y (List.mem_cons_of_mem _ hy)
    have z := split (g _ List.mem_cons_self).1 X Y P
    simp only [approx,count,loss,List.map_cons,List.sum_cons] at t ⊢
    omega

theorem loss_step (g : ∀ x ∈ l, allowed side m X H x)
    (ph : 0 < H) (Y : Nat) (P : Nat → Bool) :
    loss side Y X P l ≤ loss side (Y+1) X P l +
      (marked side (Y+1) l).length * (2*(H/(Y+1)+1)) := by
  induction l with
  | nil => simp [loss,marked]
  | cons x l ih =>
    have t := ih fun y hy => g y (List.mem_cons_of_mem _ hy)
    have v := g _ List.mem_cons_self
    have e := step v.1 ph v.2.1 Y P
    rw [split v.1,split v.1] at e
    simp only [loss,marked,List.map_cons,List.sum_cons,List.filter_cons] at t ⊢
    split
    · rename_i c
      simp [c] at e
      rw [List.length_cons,Nat.succ_mul]
      omega
    · rename_i c
      simp [c] at e
      omega

private theorem telescope (G : Nat → Nat) (C : Nat) (le : Y ≤ Z)
    (inc : ∀ j, j < Z → (j+1)*(j+1)*G j ≤ (j+1)*(j+1)*G (j+1)+C) :
    Y*G Y ≤ Y*G Z+C := by
  suffices ∀ k y, y+k=Z → y*G y ≤ y*G Z+C from this (Z-Y) Y (by omega)
  intro k
  induction k with
  | zero =>
    intro y eq
    simp only [Nat.add_zero] at eq
    subst Z
    omega
  | succ k ih =>
    intro y e
    have a := inc y (by omega)
    by_cases w : G y ≤ G (y+1)
    · have t := Nat.mul_le_mul_left y w
      have b := ih (y+1) (by omega)
      by_cases c : G (y+1) ≤ G Z
      · exact Nat.le_trans t (Nat.le_trans (Nat.mul_le_mul_left _ c) (Nat.le_add_right _ _))
      rw [Nat.succ_mul,Nat.succ_mul] at b
      omega
    · have t := Nat.mul_le_mul_left (y+1) (Nat.le_of_not_ge w)
      have b := Nat.mul_le_mul_left y (ih (y+1) (by omega))
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos y)
      grind

private theorem square_cost {n p : Nat} (bound : p*n ≤ 24*(A*B)) (cap : p ≤ H) :
    p*p*(n*(2*(H/p+1))) ≤ 96*(A*B)*H := by
  have u : p*(H/p+1) ≤ 2*H := by
    have := Nat.mul_div_le H p
    rw [Nat.mul_succ]
    omega
  have b := Nat.mul_le_mul bound u
  grind

/-- The sum over Y < p ≤ Z uses no distribution estimate. -/
theorem medium (pf : 0 < F) (ph : 0 < H) (le : Y ≤ Z) (zh : Z ≤ H)
    (fit : F*(if side then 1 else Z) ≤ B) (nd : l.Nodup)
    (ok : ∀ x ∈ l, support A B F x) (g : ∀ x ∈ l, allowed side m X H x)
    (P : Nat → Bool) :
    Y*loss side Y X P l ≤ Y*loss side Z X P l+96*(A*B)*H := by
  apply telescope (fun y => loss side y X P l) _ le
  intro j hj
  have f : F*(if side then 1 else j+1) ≤ B := by
    apply Nat.le_trans _ fit
    exact Nat.mul_le_mul_left _ (by split <;> omega)
  have a := square_cost (marked_le pf (Nat.succ_pos j) side f nd ok) (by omega : j+1 ≤ H)
  have b := Nat.mul_le_mul_left ((j+1)*(j+1)) (loss_step g ph j P)
  rw [Nat.mul_add ((j+1)*(j+1))] at b
  exact Nat.le_trans b (Nat.add_le_add_left a _)

private theorem gap_zero {a D f : Nat} (h : Base m a D f) (hc : hi X (a*D) f ≤ Y)
    (P : Nat → Bool) : gap Y X a D f P = 0 := by
  have e (s : Bool) : (window s X a D f).filter (missed Y a D f P) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c mem
    obtain ⟨w,u⟩ := List.mem_filter.mp mem
    obtain ⟨a₀,_,b⟩ := raw_endpoints.mp w
    obtain ⟨p,_,t,_,d⟩ := ((missed_iff (Nat.mul_pos h.2.1 h.2.2.2.1)).mp u).2
    have := Nat.le_of_dvd (by omega : 0 < c) d
    omega
  simp only [gap,observed,e,List.length_nil,Nat.add_zero]

theorem loss_zero (g : ∀ x ∈ l, allowed side m X H x)
    (le : H ≤ Y) (P : Nat → Bool) : loss side Y X P l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have t := ih fun y hy => g y (List.mem_cons_of_mem _ hy)
    have v := g _ List.mem_cons_self
    unfold loss at t ⊢
    rw [List.map_cons,List.sum_cons,gap_zero v.1 (Nat.le_trans v.2.2 le),t]

def logCap (A B : Nat) := (2*A*(2*A*(2*A)*(2*B)+1)).log2+1

private theorem log_bound {x : Point} (ok : support A B F x) (g : allowed side m X H x) :
    (x.2.1*factor side x).log2 ≤ logCap A B := by
  have b := g.1
  have p := Nat.mul_pos b.2.1 b.2.2.2.1
  have a := ok.2.1
  have d := ok.2.2.2.2.1
  have f := Nat.le_of_dvd (Nat.succ_pos _) b.2.2.2.2.2
  have j := Nat.mul_le_mul a
    (Nat.le_trans f (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul a a) d)))
  have u := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le p j))).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt p)) j)
  exact Nat.le_succ_of_le u

theorem card (pf : 0 < F) (fb : F ≤ B) (nd : l.Nodup)
    (ok : ∀ x ∈ l, support A B F x) : l.length ≤ 12*(A*B) := by
  have u := labels pf Nat.one_pos Nat.one_pos Nat.one_pos nd ok
    (fun _ _ => ⟨Nat.one_dvd _,Nat.one_dvd _,Nat.one_dvd _⟩)
  have v := Nat.mul_le_mul_left A fb
  grind

theorem large (pf : 0 < F) (fb : F ≤ B) (ph : 0 < H) (nd : l.Nodup)
    (ok : ∀ x ∈ l, support A B F x) (g : ∀ x ∈ l, allowed side m X H x)
    (Z : Nat) (P : Nat → Bool) :
    loss side Z X P l ≤ 24*(A*B)*logCap A B*(H/(Z+1)+1) := by
  have u := card pf fb nd ok
  have v : loss side Z X P l ≤ l.length*(2*logCap A B*(H/(Z+1)+1)) := by
    clear u nd
    induction l with
    | nil => simp [loss]
    | cons x l ih =>
      have t := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
        (fun y hy => g y (List.mem_cons_of_mem _ hy))
      have b := g x List.mem_cons_self
      have a := log_bound (ok x List.mem_cons_self) b
      have z := Nat.le_trans (gap_le b.1 ph b.2.1 Z P)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 a))
      unfold loss at t ⊢
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans v (Nat.le_trans (Nat.mul_le_mul_right _ u) (by grind))

/-- One uniform finite bound. In the long-f direction F times Y times
the logarithmic cap must fit under the D-scale B. -/
theorem box_loss (pf : 0 < F) (ph : 0 < H) (py : 0 < Y)
    (fit : F*(if side then 1 else Y*logCap A B) ≤ B) (nd : l.Nodup)
    (ok : ∀ x ∈ l, support A B F x) (g : ∀ x ∈ l, allowed side m X H x)
    (P : Nat → Bool) :
    Y*loss side Y X P l ≤ 144*(A*B)*H := by
  by_cases ge : H ≤ Y
  · rw [loss_zero g ge,Nat.mul_zero]
    omega
  have r : 0 < logCap A B := Nat.succ_pos _
  have yz := Nat.le_mul_of_pos_right Y r
  by_cases e : H ≤ Y*logCap A B
  · have z : F*(if side then 1 else H) ≤ B :=
      Nat.le_trans (Nat.mul_le_mul_left F (by split <;> omega)) fit
    have t := medium pf ph (by omega : Y ≤ H) (Nat.le_refl _) z nd ok g P
    rw [loss_zero g (Nat.le_refl _)] at t
    grind
  have fb := Nat.le_trans (Nat.le_mul_of_pos_right F (by split <;> omega)) fit
  have t := medium pf ph yz (Nat.le_of_not_ge e) fit nd ok g P
  have j := Nat.mul_le_mul_left Y (large pf fb ph nd ok g (Y*logCap A B) P)
  have cost : Y*logCap A B*(H/(Y*logCap A B+1)+1) ≤ 2*H := by
    have w := Nat.mul_div_le H (Y*logCap A B+1)
    grind
  have b := Nat.mul_le_mul_left (24*(A*B)) cost
  grind

#print axioms approx_eq
#print axioms loss_step
#print axioms medium
#print axioms loss_zero
#print axioms card
#print axioms large
#print axioms box_loss
end Egyptian.FirstCutoff
