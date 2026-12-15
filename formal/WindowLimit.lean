import EulerTail

/-! Both mesh and prime cutoff can tend to infinity independently.
The representative chosen inside each Darboux interval is immaterial. -/
namespace Egyptian.WindowLimit
open Egyptian.Harmonic Egyptian.ClassError Egyptian.DarbouxWindow
open Egyptian.Enclosures Egyptian.WindowCount Egyptian.FirstLift
set_option maxHeartbeats 1800000
variable {a n b j m k F A T d z q : Nat} {f g : Nat → Rat}

def Mesh (a n : Nat) (f : Nat → Rat) : Prop :=
  ∀ i, lower a n i ≤ f i ∧ f i ≤ upper a n i

theorem endpoints (pa : 0 < a) (n : Nat) :
    Mesh a n (upper a n) ∧ Mesh a n (lower a n) := by
  have h (i : Nat) : lower a n i ≤ upper a n i :=
    (bracket (Nat.mul_pos pa (Nat.pow_pos (show 0 < 2 by decide) (n:=i))) (n*2^i)).1.1
  exact ⟨fun i => ⟨h i,Rat.le_refl⟩,fun i => ⟨Rat.le_refl,h i⟩⟩

theorem inside (pa : 0 < a) (h : Mesh a n f) (i : Nat) : Inside a n (f i) :=
  ⟨Rat.le_trans (enclose pa n i).2.1.1 (h i).1,
    Rat.le_trans (h i).2 (enclose pa n i).1.2⟩

theorem mesh_diff (pa : 0 < a) (hf : Mesh a n f) (hg : Mesh a n g)
    (bj : b ≤ j) (bm : b ≤ m) : f j-g m ≤ recp (a*2^b) := by
  have x := Rat.le_trans (hf j).2 (nest pa n bj).1
  have y := Rat.le_trans (nest pa n bm).2 (hg m).1
  have w := (enclose pa n b).2.2
  grind

theorem mesh_size (pa : 0 < a) (b : Nat) : b < a*2^b :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ pa)

theorem integral (pa : 0 < a) (hf : Mesh a n f) : CauchyQ f := by
  refine fun d => ⟨d,fun _ _ u v => ?_⟩
  exact PrimeCut.small (by have := mesh_size pa d; omega) (Nat.le_of_lt (mesh_size pa d))
    (mesh_diff pa hf hf u v)

theorem shrink {x y e r : Rat} (p : 0 ≤ r) (u : r ≤ 1) (pe : 0 ≤ e) (h : x-y ≤ e) :
    r*x-r*y ≤ e := by
  have g := Rat.mul_le_mul_of_nonneg_left h p
  have t := times pe u
  grind

theorem inv_cube (pk : 0 < k) {x y e : Rat} (pe : 0 ≤ e) (h : x-y ≤ e) :
    recp k*(recp k*(recp k*x))-recp k*(recp k*(recp k*y)) ≤ e := by
  have p := Rat.le_of_lt (positive _ pk)
  have u := atMostOne pk
  exact shrink p u pe (shrink p u pe (shrink p u pe h))

theorem joint (pk : 0 < k) (pa : 0 < a) (len : n ≤ a) (pb : 0 < b)
    (hf : Mesh a n f) (hg : Mesh a n g) {r s : Nat}
    (bj : b ≤ j) (bm : b ≤ m) (br : b ≤ r) (bs : b ≤ s) :
    f j*PrimeCut.value k r - g m*PrimeCut.value k s ≤ 2*recp b := by
  have v := bounds pa len (inside pa hg m)
  have w := Rat.le_of_lt (positive b pb)
  have x := Rat.le_trans (mesh_diff pa hf hg bj bm)
    (decreasing pb (Nat.le_of_lt (mesh_size pa b)))
  have q := PrimeCut.unit k r
  have y := shrink q.1 q.2 w x
  have a₁ := (PrimeCut.tail k pb br).1
  have a₂ := (PrimeCut.tail k pb bs).2
  have t := positive s (by omega)
  have d := shrink v.1 v.2.1 w (show PrimeCut.product k r-PrimeCut.product k s ≤ recp b by grind)
  have e := inv_cube pk (show 0 ≤ 2*recp b by grind)
    (show f j*PrimeCut.product k r-g m*PrimeCut.product k s ≤ 2*recp b by grind)
  unfold PrimeCut.value
  grind

theorem limit (pk : 0 < k) (pa : 0 < a) (len : n ≤ a)
    (hf : Mesh a n f) : CauchyQ (fun i => f i*PrimeCut.value k i) := by
  refine fun d => ⟨2*d+1, fun i l u v => ?_⟩
  have h := joint pk pa len (Nat.succ_pos _) hf hf u v u v
  have e := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=d))
  have t := PrimeCut.small (Nat.succ_pos (2*d)) (Nat.le_succ _) Rat.le_refl
  rw [Rat.natCast_mul] at t
  grind

theorem box (pk : 0 < k) (pf : 0 < F) (hq : 2*F ≤ 2^q)
    (ok : Compatible k A T d z) (lo : F ≤ a) (hi : a+n ≤ 2*F)
    (hf : Mesh a n f) (cut : 2*F ≤ b) (u L v H j : Nat) :
    Near (↑(count k A T d z u L v H a n))
      ((↑(H*L):Rat)*f j*PrimeCut.value k b) (bound k L H F q) := by
  have h := PrimeCut.full b
  rw [← PrimeCut.factorization pk]
  exact window pk pf hq ok lo hi (inside (by omega) hf j)
    ⟨h.1,fun i pi le => h.2 i pi (Nat.le_trans le cut)⟩ u L v H

#print axioms endpoints
#print axioms integral
#print axioms joint
#print axioms limit
#print axioms box
end Egyptian.WindowLimit
