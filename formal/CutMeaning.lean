import RationalCut

/-! The boundary strips have negligible length. The log representative
lies between inner and outer rectangle sums with a common limit. -/
namespace Egyptian.CutMeaning
open Egyptian.Harmonic Egyptian.ClassError Egyptian.DyadicCut
set_option maxHeartbeats 2200000
variable {A d u v : Nat}

def inner (s : Span A) (j : Nat) :=
  hsum (s.left.grid j+1) (s.steps j-1)
def outer (s : Span A) (j : Nat) :=
  s.log j + recp (A*2^j)

theorem rectangles (pa : 0 < A) (s : Span A) (j : Nat) :
    inner s j ≤ s.log j ∧ s.log j ≤ outer s j ∧
    outer s j-inner s j ≤ 2*recp (A*2^j) := by
  have a := Nat.mul_pos pa (Nat.pow_pos (show 0 < 2 by decide) (n:=j))
  have v := positive _ a
  have g := decreasing a (s.left.lower j)
  have p := positive _ (Nat.lt_of_lt_of_le a (s.left.lower j))
  unfold inner outer Span.log hsum
  cases (s.steps j) with
  | zero => simp only [Nat.zero_sub,empty];grind
  | succ n => rw [first,Nat.succ_sub_one];grind

theorem same_integral (pa : 0 < A) (s : Span A) (d : Nat) :
    ∃ J, ∀ i j : Nat, J ≤ i → J ≤ j →
    (↑d:Rat)*(outer s i - inner s j) ≤ 1 := by
  let b := 6*d+1
  have h : 6*d ≤ A*2^b := Nat.le_trans (Nat.le_succ _)
    (Nat.le_of_lt (WindowLimit.mesh_size pa b))
  have p := Nat.mul_pos pa (Nat.pow_pos (show 0 < 2 by decide) (n:=b))
  refine ⟨b,fun i j bi bj => ?_⟩
  have a := monotone pa s.right bi
  have c := monotone pa s.right bj
  have u := monotone pa s.left bi
  have v := monotone pa s.left bj
  rw [difference s i,difference s b] at a
  rw [difference s j,difference s b] at c
  have t := (rectangles pa s j).2.2
  unfold outer at *
  have x := decreasing p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bi))
  have y := decreasing p (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bj))
  have r := PrimeCut.small p h Rat.le_refl
  rw [Rat.natCast_mul] at r
  have e := Rat.mul_le_mul_of_nonneg_left
    (show s.log i + recp (A*2^i)-inner s j ≤ 6*recp (A*2^b) by grind)
    (Rat.natCast_nonneg (a:=d))
  grind

theorem width (p : 0 < d) (l : A*d ≤ u) (o : u ≤ v) (h : v ≤ 2*A*d) (j : Nat) :
    Near ((RationalCut.interval p l o h).len j) (↑(v-u)*recp d) (recp (2^j)) := by
  let a := RationalCut.ceil (u*2^j) d
  let b := RationalCut.ceil (v*2^j) d
  have z : a ≤ b := (RationalCut.interval p l o h).order j
  have a₁ : u*2^j ≤ a*d := RationalCut.covers p _
  have b₁ : v*2^j ≤ b*d := RationalCut.covers p _
  have a₂ : a*d < u*2^j+d := RationalCut.slack p _
  have b₂ : b*d < v*2^j+d := RationalCut.slack p _
  have y := Nat.mul_le_mul_right (2^j) o
  have e := Nat.mul_le_mul_right d z
  have x : (b-a)*d ≤ (v-u)*2^j + d := by rw [Nat.sub_mul,Nat.sub_mul];omega
  have w : (v-u)*2^j ≤ (b-a)*d + d := by rw [Nat.sub_mul,Nat.sub_mul];omega
  have pj := Nat.pow_pos (show 0<2 by decide) (n:=j)
  have c := Rat.mul_nonneg (Rat.le_of_lt (positive _ p)) (Rat.le_of_lt (positive _ pj))
  have f := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr x) c
  have g := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr w) c
  have t := inverse _ pj
  have q := inverse _ p
  simp only [Rat.natCast_add,Rat.natCast_mul] at f g
  change Near (↑(b-a)*recp (2^j)) _ _
  unfold Near
  grind

#print axioms rectangles
#print axioms same_integral
#print axioms width
end Egyptian.CutMeaning
