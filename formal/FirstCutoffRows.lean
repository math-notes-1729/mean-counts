import FirstCutoffMain

/-! Interface to the frozen half-open subboxes. The main term is a
finite sum over classes in V_(Y!), with the m | D filter in the
coefficient and the harmonic weight 1/(aD) on each integer point. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.BoxPoints Egyptian.DyadicCut Egyptian.Density Egyptian.Harmonic
open MeanDensity
set_option maxHeartbeats 1600000

variable {A B F X Y m q k : Nat} {side : Bool} {l : List Point}
variable {x : Span A} {y : Span B} {z : Span F} {w : Point}

/-- The membership and uniqueness facts need no power saving. -/
theorem rows_spec [NeZero k] (pa : 0 < A) (pb : 0 < B) (pf : 0 < F)
    (x : Span A) (y : Span B) (z : Span F) (s : List (Box k)) (w : Point) :
    w ∈ DyadicCut.rows x y z s ↔ contains x y z w ∧ ∃ b ∈ s, tag b w := by
  have t := Nat.lt_of_lt_of_le pf (initial z).1
  rw [DyadicCut.rows,FirstPowerBox.smallerPoints,List.mem_filter,
    BoxPoints.spec t,decide_eq_true_eq,← DyadicCut.member x y z pa pb]
  grind only

theorem rows_nd [NeZero k] (pf : 0 < F)
    (x : Span A) (y : Span B) (z : Span F) {s : List (Box k)} (nd : s.Nodup) :
    (DyadicCut.rows x y z s).Nodup :=
  (BoxPoints.nd (Nat.lt_of_lt_of_le pf (initial z).1) nd).filter _

/-- Box.e is always the short coordinate t in the frozen point tag.
On the branch f=t it therefore carries the residue of f. -/
def classRate (side : Bool) (m q r : Nat) (b : Box (modulus Y)) : Rat :=
  if m ∣ b.D.val then rate Y q r b.a.val b.D.val (if side then b.e.val else b.f.val)
  else 0

theorem tagged (hm : m ∣ modulus Y) (side : Bool) (q r : Nat)
    {b : Box (modulus Y)} (hw : tag b w) :
    (if m ∣ w.2.2.1 then rate Y q r w.2.1 w.2.2.1 (factor side w) else 0) =
      classRate side m q r b := by
  have eq : m ∣ w.2.2.1 ↔ m ∣ b.D.val := by rw [← hw.2.2.1,Nat.dvd_mod_iff hm]
  have f : factor side w % modulus Y = (if side then b.e.val else b.f.val) := by
    cases side
    · exact hw.2.2.2
    · exact hw.1
  unfold classRate rate
  rw [← residues_mod Y q r w.2.1 w.2.2.1 (factor side w),hw.2.1,hw.2.2.1,f]
  simp only [eq]

def harmonicSum (l : List Point) : Rat :=
  (l.map fun w => recp w.2.1 * recp w.2.2.1).sum

theorem one_class (hm : m ∣ modulus Y) (side : Bool) (q r X : Nat)
    {b : Box (modulus Y)} (g : ∀ w ∈ l, tag b w) :
    weightedMain side Y q r X (selected m l) =
      ↑X*(classRate side m q r b * harmonicSum l) := by
  induction l with
  | nil => simp [selected,weightedMain,harmonicSum,Rat.mul_zero]
  | cons w l ih =>
    have t := ih (fun u hu => g u (List.mem_cons_of_mem _ hu))
    have e := tagged hm side q r (g w List.mem_cons_self)
    unfold weightedMain selected harmonicSum at t ⊢
    by_cases d : m ∣ w.2.2.1
    · rw [ite_eq_left d] at e
      simp only [List.filter_cons,decide_eq_true_eq,d,ite_true,List.map_cons,List.sum_cons,term] at t ⊢
      grind
    · rw [ite_eq_right d] at e
      simp only [List.filter_cons,decide_eq_true_eq,d,ite_false,List.map_cons,List.sum_cons] at t ⊢
      grind

def classSum (side : Bool) (m q r : Nat) (x : Span A) (y : Span B) (z : Span F)
    (s : List (Box (modulus Y))) : Rat :=
  (s.map fun b => classRate side m q r b * harmonicSum (DyadicCut.rows x y z [b])).sum

theorem main_classes (hm : m ∣ modulus Y) (pa : 0 < A) (pb : 0 < B) (pf : 0 < F)
    (side : Bool) (q r X : Nat) (x : Span A) (y : Span B) (z : Span F)
    (s : List (Box (modulus Y))) :
    weightedMain side Y q r X (selected m (DyadicCut.rows x y z s)) =
    ↑X*classSum side m q r x y z s := by
  induction s with
  | nil =>
    simp [selected,weightedMain,classSum,DyadicCut.rows,FirstPowerBox.smallerPoints,
      BoxPoints.points,Rat.mul_zero]
  | cons b s ih =>
    have first : ∀ u ∈ DyadicCut.rows x y z [b], tag b u := by
      intro u hu
      simpa only [List.mem_singleton,exists_eq_left] using
        ((rows_spec pa pb pf _ _ _ _ _).mp hu).2
    have c := one_class hm side q r X first
    have e : DyadicCut.rows x y z (b :: s) =
        DyadicCut.rows x y z [b] ++ DyadicCut.rows x y z s := by
      simp only [DyadicCut.rows,FirstPowerBox.smallerPoints,BoxPoints.points,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_append]
    unfold weightedMain selected at c ih ⊢
    unfold classSum at ih ⊢
    rw [e,List.filter_append,List.map_append,List.sum_append,c,ih,List.map_cons,
      List.sum_cons,Rat.mul_add]

/-- Direct form for any nodup set of residue classes. The estimate is
for the sum as a whole, without a factor equal to the number of classes. -/
theorem rows_estimate (pm : 0 < m) (pa : 0 < A) (pb : 0 < B) (pf : 0 < F) (py : 0 < Y)
    (room : Y*(A*B)*(modulus Y+1) ≤ X)
    (fit : F*(if side then 1 else Y*logCap A B) ≤ B)
    (small : inner side A B F X) (hm : m ∣ modulus Y) (hq : q ∣ modulus Y)
    (r : Nat) (x : Span A) (y : Span B) (z : Span F)
    {s : List (Box (modulus Y))} (nd : s.Nodup) :
    let l := selected m (DyadicCut.rows x y z s)
    ClassError.Near (↑Y * ↑(count side m X (Band.reduced m q r) l))
      (↑Y * (↑X * classSum side m q r x y z s)) ↑(312*X) := by
  have ok (u) (hu : u ∈ DyadicCut.rows x y z s) : contains x y z u :=
    ((rows_spec pa pb pf _ _ _ _ _).mp hu).1
  have sf (u) (hu : u ∈ selected m (DyadicCut.rows x y z s)) : factor side u ≤ X/2 :=
    small_of_inner pf (of_contains pa (ok u (mem_selected.mp hu).1)) small
  have b := estimate pm pa pb pf py room fit (rows_nd pf x y z nd) ok sf hq r
  dsimp only at b ⊢
  rwa [main_classes hm pa pb pf] at b

#print axioms rows_spec
#print axioms rows_nd
#print axioms tagged
#print axioms one_class
#print axioms main_classes
#print axioms rows_estimate
end Egyptian.FirstCutoff
