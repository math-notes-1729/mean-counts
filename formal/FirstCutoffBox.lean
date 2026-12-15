import FirstCutoffSum

/-! The first linear range with integer endpoints, for either orientation.
Subsets are arbitrary and the divisibility m | D is an explicit filter. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.FirstWindow Egyptian.BoxPoints Egyptian.DyadicCut Egyptian.Density
set_option maxHeartbeats 1400000

variable {A B F X Y m q a D f : Nat} {side : Bool} {l : List Point}
variable {x : Span A} {y : Span B} {z : Span F} {w : Point}

def selected (m : Nat) (l : List Point) :=
  l.filter fun w => decide (m ∣ w.2.2.1)

theorem mem_selected : w ∈ selected m l ↔ w ∈ l ∧ m ∣ w.2.2.1 := by
  simp only [selected,List.mem_filter,decide_eq_true_eq]

theorem selected_nd (m : Nat) (nd : l.Nodup) : (selected m l).Nodup := nd.filter _

/-- The height 2X/(AB) is a bound on c itself when f ≤ X. -/
def height (X A B : Nat) := 2*X/(A*B)

theorem height_bounds (q0 : 0 < A*B) (qx : A*B ≤ X) :
    0 < height X A B ∧ X ≤ A*B*height X A B ∧ A*B*height X A B ≤ 2*X := by
  have v := Nat.lt_mul_div_succ (2*X) q0
  rw [Nat.mul_succ] at v
  unfold height
  have h := Nat.mul_div_le (2*X) (A*B)
  exact ⟨Nat.pos_of_mul_pos_left (by omega : 0 < A*B*(2*X/(A*B))),by omega,h⟩

theorem allowed_of_contains (pm : 0 < m) (pa : 0 < A) (pb : 0 < B) (pf : 0 < F)
    (qx : A*B ≤ X) (hw : contains x y z w) (md : m ∣ w.2.2.1)
    (sf : factor side w ≤ X) : allowed side m X (height X A B) w := by
  have a : A ≤ w.2.1 := Nat.le_trans (by simpa using x.left.lower 0) hw.1.1
  have b : B ≤ w.2.2.1 := Nat.le_trans (by simpa using y.left.lower 0) hw.2.1.1
  have t : F ≤ w.1 := Nat.le_trans (by simpa using z.left.lower 0) hw.2.2.1.1
  have pos := Nat.lt_of_lt_of_le pf t
  have p : 0 < factor side w := by
    unfold factor
    split
    · exact pos
    · exact Nat.lt_trans pos hw.2.2.2.1
  have d : factor side w ∣ w.2.1*w.2.1*w.2.2.1+1 := by
    rw [← hw.2.2.2.2]
    unfold factor
    split
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left _ _
  have ab := Nat.mul_le_mul a b
  have qb := Nat.mul_pos pa pb
  have hb := height_bounds qb qx
  refine ⟨⟨pm,Nat.lt_of_lt_of_le pa a,Nat.lt_of_lt_of_le pb b,p,md,d⟩,
    Nat.le_trans hb.2.1 (Nat.mul_le_mul_right _ ab),?_⟩
  exact Nat.le_trans (Nat.div_le_div_right (show X+factor side w ≤ 2*X by omega))
    (Nat.div_le_div_left ab qb)

/-- A sufficient interior condition using only the scale parameters. -/
def inner (side : Bool) (A B F X : Nat) :=
  if side then 2*F ≤ X/2 else 2*A*(2*A)*(2*B)+1 ≤ F*(X/2)

theorem small_of_inner (pf : 0 < F) (hw : support A B F w)
    (h : inner side A B F X) : factor side w ≤ X/2 := by
  unfold inner at h
  unfold factor
  split
  · rename_i e
    rw [ite_eq_left e] at h
    exact Nat.le_trans hw.2.2.2.1 h
  · rename_i e
    rw [ite_eq_right e] at h
    apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_lt_of_le pf hw.2.2.1)
    rw [hw.2.2.2.2.2]
    have a := hw.2.1
    exact Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul a a) hw.2.2.2.2.1))
      (Nat.le_trans h (Nat.mul_le_mul_right _ hw.2.2.1))

/-- No restriction on P. No equidistribution or unproved box bound. -/
theorem finite_box (pm : 0 < m) (pa : 0 < A) (pb : 0 < B) (pf : 0 < F) (py : 0 < Y)
    (qx : A*B ≤ X) (fit : F*(if side then 1 else Y*logCap A B) ≤ B)
    (nd : l.Nodup) (ok : ∀ w ∈ l, contains x y z w)
    (sf : ∀ w ∈ selected m l, factor side w ≤ X) (P : Nat → Bool) :
    let s := selected m l
    approx side Y X P s = count side m X P s + loss side Y X P s ∧
    Y*loss side Y X P s ≤ 288*X := by
  have hb := height_bounds (Nat.mul_pos pa pb) qx
  have g (w) (hw : w ∈ selected m l) : allowed side m X (height X A B) w :=
    allowed_of_contains pm pa pb pf qx (ok w (mem_selected.mp hw).1)
      (mem_selected.mp hw).2 (sf w hw)
  have t := box_loss pf hb.1 py fit (selected_nd m nd)
    (fun u hu => of_contains pa (ok u (mem_selected.mp hu).1)) g P
  refine ⟨approx_eq g Y P,Nat.le_trans t ?_⟩
  have e := Nat.mul_le_mul_left 144 hb.2.2
  grind

#print axioms mem_selected
#print axioms selected_nd
#print axioms height_bounds
#print axioms allowed_of_contains
#print axioms small_of_inner
#print axioms finite_box
end Egyptian.FirstCutoff
