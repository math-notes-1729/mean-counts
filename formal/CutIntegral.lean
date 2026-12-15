import DyadicCut

/-! Moving both endpoints in a dyadic Darboux sum. The intermediate
primitive is measured from the left end of the ambient box. -/
namespace Egyptian.DyadicCut
open Egyptian.Harmonic Egyptian.ClassError
set_option maxHeartbeats 2200000
variable {A j m s h i : Nat}

def prim (x : Cut A) (j : Nat) := hsum (A*2^j) (x.grid j-A*2^j)

theorem short (p : 0 < i) (l : i ≤ s) (h : Nat) :
    0 ≤ hsum s h ∧ hsum s h ≤ recp i * ↑h := by
  refine ⟨sum_nonneg (by intro j sj _;exact Rat.le_of_lt (positive _ (by omega))),?_⟩
  have u : mass s h recp ≤ mass s h (fun _ => recp i) :=
    Selberg.mono fun j hj => decreasing p (Nat.le_trans l (List.mem_range'_1.mp hj).1)
  have e : mass s h (fun _ => recp i) = recp i * ↑h := by
    clear u
    induction h with
    | zero => simp [empty]
    | succ h ih => rw [last,ih,Rat.natCast_add]; grind
  rwa [e] at u

theorem move (p : 0 < s) (x y d : Nat) (lo : s*2^d ≤ y)
    (hi : y ≤ x*2^d) (dist : x*2^d < y+2^d) :
    let z := hsum (s*2^d) (y-s*2^d)
    z ≤ hsum s (x-s) ∧ hsum s (x-s) ≤ z+2*recp s := by
  have pd := Nat.pow_pos (show 0<2 by decide) (n:=d)
  have u := short (Nat.mul_pos p pd) lo (x*2^d-y)
  have c := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (show x*2^d-y ≤ 2^d by omega))
    (Rat.le_of_lt (positive _ (Nat.mul_pos p pd)))
  have w := inverse _ pd
  have a := Rat.le_trans u.2 c
  rw [HarmonicClass.recip_mul p pd,Rat.mul_assoc,w,Rat.mul_one] at a
  have z := (DarbouxWindow.enclose p (x-s) d).1
  have b := (DarbouxWindow.bracket p (x-s)).2
  have e : DarbouxWindow.upper s (x-s) d =
      hsum (s*2^d) (y-s*2^d) + hsum y (x*2^d-y) := by
    unfold DarbouxWindow.upper hsum
    rw [Nat.sub_mul,show x*2^d-s*2^d=(y-s*2^d)+(x*2^d-y) by omega,
      join,Nat.add_sub_of_le lo]
  unfold DarbouxWindow.Inside at z
  rw [e] at z
  dsimp only
  grind

theorem monotone (p : 0 < A) (x : Cut A) (le : j ≤ m) :
    prim x m ≤ prim x j ∧ prim x j ≤ prim x m+2*recp (A*2^j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have e : A*2^(j+d)=(A*2^j)*2^d := by rw [Nat.pow_add,Nat.mul_assoc]
  have a := x.lower (j+d)
  rw [e] at a
  have h := x.zoom j d
  unfold prim
  rw [e]
  exact move (Nat.mul_pos p (Nat.pow_pos (by decide))) _ _ _ a h.1 h.2

theorem difference (s : Span A) (j : Nat) :
    prim s.right j = prim s.left j + s.log j := by
  have l := s.left.lower j
  have h := s.order j
  unfold prim Span.log Span.steps hsum
  rw [show s.right.grid j-A*2^j=(s.left.grid j-A*2^j)+(s.right.grid j-s.left.grid j)
    by omega,join,Nat.add_sub_of_le l]

theorem log_gap (p : 0 < A) (s : Span A) (le : j ≤ m) :
    Near (s.log m) (s.log j) (2*recp (A*2^j)) := by
  have u := monotone p s.left le
  have v := monotone p s.right le
  rw [difference s m,difference s j] at v
  unfold Near
  grind

#print axioms move
#print axioms monotone
#print axioms difference
#print axioms log_gap
end Egyptian.DyadicCut
