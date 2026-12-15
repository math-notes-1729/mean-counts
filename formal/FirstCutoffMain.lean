import FirstCutoffBox

/-! Combine the exact sum of multiplicities with the weighted finite
residue average. All quantities in the comparison are rational. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.FirstWindow Egyptian.BoxPoints Egyptian.DyadicCut Egyptian.Density
open Egyptian.Harmonic Egyptian.ClassError
set_option maxHeartbeats 1700000

variable {A B F X Y m q a D f H : Nat} {side : Bool} {l : List Point}
variable {x : Span A} {y : Span B} {z : Span F}

/-- Fraction of c residues passing the finite tests. -/
def rate (Y q r a D f : Nat) : Rat :=
  ↑(residues Y q r a D f) * recp (modulus Y)

theorem residues_le (Y q r a D f : Nat) : residues Y q r a D f ≤ modulus Y := by
  unfold residues FirstWindow.mass Intervals.count
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range')

theorem rate_bounds (Y q r a D f : Nat) : 0 ≤ rate Y q r a D f ∧ rate Y q r a D f ≤ 1 := by
  have v := Rat.le_of_lt (positive _ (modulus_pos Y))
  have w := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (residues_le Y q r a D f)) v
  rw [Rat.mul_comm (↑(modulus Y) : Rat),inverse _ (modulus_pos Y)] at w
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg v,w⟩

def term (Y q r X a D f : Nat) : Rat := ↑X*recp a*recp D*rate Y q r a D f

def weightedMain (side : Bool) (Y q r X : Nat) (l : List Point) :=
  (l.map fun w => term Y q r X w.2.1 w.2.2.1 (factor side w)).sum

private theorem unscale {k n t E b : Nat} {v : Rat} (pk : 0 < k)
    (bal : ↑k*v = (↑t:Rat)) (h : Close (k*n) t E) (hb : E ≤ k*b) :
    Near ↑n v ↑b := by
  have u := Rat.natCast_le_natCast.mpr (Nat.le_trans h.1 (Nat.add_le_add_left hb t))
  have w := Rat.natCast_le_natCast.mpr (Nat.le_trans h.2 (Nat.add_le_add_left hb (k*n)))
  simp only [Rat.natCast_mul,Rat.natCast_add] at u w
  have p : (0:Rat) < ↑k := Rat.natCast_lt_natCast.mpr pk
  constructor <;> apply Rat.le_of_mul_le_mul_left _ p <;> grind

theorem term_error (hq : q ∣ modulus Y) (r : Nat) (h : Base m a D f) (small : f ≤ X/2) :
    Near ↑(truncated Y X a D f (Band.reduced m q r)) (term Y q r X a D f)
      ↑(2*(modulus Y+1)) := by
  have p := Nat.mul_pos (Nat.mul_pos h.2.1 h.2.2.1) (modulus_pos Y)
  refine unscale p ?_ (rounded hq r h small) ?_
  · have e := inverse _ h.2.1
    have d := inverse _ h.2.2.1
    have k := inverse _ (modulus_pos Y)
    simp only [term,rate,Rat.natCast_mul]
    grind
  · have v := Nat.mul_le_mul_left (2*(a*D)*(modulus Y+1)) (residues_le Y q r a D f)
    grind

theorem sum_error (hq : q ∣ modulus Y) (r : Nat)
    (g : ∀ w ∈ l, allowed side m X H w)
    (small : ∀ w ∈ l, factor side w ≤ X/2) :
    Near ↑(approx side Y X (Band.reduced m q r) l) (weightedMain side Y q r X l)
      ↑(l.length*(2*(modulus Y+1))) := by
  induction l with
  | nil => simp [approx,weightedMain,Near]; grind
  | cons w l ih =>
    have t := ih (fun u hu => g u (List.mem_cons_of_mem _ hu))
      (fun u hu => small u (List.mem_cons_of_mem _ hu))
    have e := term_error hq r (g w List.mem_cons_self).1 (small w List.mem_cons_self)
    unfold approx weightedMain Near at t ⊢
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      Rat.natCast_add,Rat.natCast_add]
    unfold Near at e
    grind

private theorem combine {R T E U V X Y : Nat} {W : Rat} (eq : R = T+E)
    (s : Y*E ≤ 288*X) (h : Near ↑R W ↑U) (cap : U ≤ V) :
    ↑T ≤ W+↑V ∧ (↑Y:Rat)*W ≤ ↑Y*((↑T:Rat)+↑V)+↑(288*X) := by
  have e := congrArg (fun n : Nat => (n:Rat)) eq
  rw [Rat.natCast_add] at e
  have u := Rat.natCast_le_natCast.mpr cap
  have t := Rat.natCast_le_natCast.mpr s
  rw [Rat.natCast_mul] at t
  have pe := Rat.natCast_nonneg (a:=E)
  unfold Near at h
  have v := Rat.mul_le_mul_of_nonneg_left (show W ≤ (↑T:Rat)+↑V+↑E by grind)
    (Rat.natCast_nonneg (a:=Y))
  grind

/-- Directional errors. The upper bound for the actual count pays
only for period rounding. The lower bound also pays for the sieve. -/
theorem comparison (pm : 0 < m) (pa : 0 < A) (pb : 0 < B) (pf : 0 < F) (py : 0 < Y)
    (qx : A*B ≤ X) (fit : F*(if side then 1 else Y*logCap A B) ≤ B)
    (nd : l.Nodup) (ok : ∀ w ∈ l, contains x y z w)
    (small : ∀ w ∈ selected m l, factor side w ≤ X/2)
    (hq : q ∣ modulus Y) (r : Nat) :
    let s := selected m l
    let T := count side m X (Band.reduced m q r) s
    let W := weightedMain side Y q r X s
    let V := 24*(A*B)*(modulus Y+1)
    ↑T ≤ W+↑V ∧ (↑Y:Rat)*W ≤ ↑Y*((↑T:Rat)+↑V)+↑(288*X) := by
  have sf (w) (e : w ∈ selected m l) : factor side w ≤ X :=
    Nat.le_trans (small w e) (Nat.div_le_self _ _)
  have v := finite_box pm pa pb pf py qx fit nd ok sf (Band.reduced m q r)
  have g (w) (hw : w ∈ selected m l) : allowed side m X (height X A B) w :=
    allowed_of_contains pm pa pb pf qx (ok w (mem_selected.mp hw).1)
      (mem_selected.mp hw).2 (sf w hw)
  have p : 0 < Y*logCap A B := Nat.mul_pos py (Nat.succ_pos _)
  have fb : F ≤ B :=
    Nat.le_trans (Nat.le_mul_of_pos_right F (by split <;> omega)) fit
  have c := card pf fb (selected_nd m nd)
    (fun w hw => of_contains pa (ok w (mem_selected.mp hw).1))
  apply combine v.1 v.2 (sum_error hq r g small)
  have b := Nat.mul_le_mul_right (2*(modulus Y+1)) c
  grind

/-- The fixed-period error is absorbed by an explicit height condition. -/
theorem estimate (pm : 0 < m) (pa : 0 < A) (pb : 0 < B) (pf : 0 < F) (py : 0 < Y)
    (room : Y*(A*B)*(modulus Y+1) ≤ X)
    (fit : F*(if side then 1 else Y*logCap A B) ≤ B)
    (nd : l.Nodup) (ok : ∀ w ∈ l, contains x y z w)
    (small : ∀ w ∈ selected m l, factor side w ≤ X/2)
    (hq : q ∣ modulus Y) (r : Nat) :
    let s := selected m l
    Near (↑Y * ↑(count side m X (Band.reduced m q r) s))
      (↑Y * weightedMain side Y q r X s) ↑(312*X) := by
  have qx := Nat.le_trans (Nat.le_mul_of_pos_left (A*B) py)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) room)
  obtain ⟨u,v⟩ := comparison pm pa pb pf py qx fit nd ok small hq r
  have b := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a:=Y))
  have t := Rat.natCast_le_natCast.mpr room
  have px := Rat.natCast_nonneg (a:=X)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at v b t ⊢
  constructor <;> grind

#print axioms residues_le
#print axioms rate_bounds
#print axioms term_error
#print axioms sum_error
#print axioms comparison
#print axioms estimate
end Egyptian.FirstCutoff
