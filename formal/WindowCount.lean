import WindowMean

/-! The actual first-linear-range count, on all half-open subintervals.
The count is NOT multiplied by k in the conclusion. -/
namespace Egyptian.WindowCount
open Egyptian.Harmonic Egyptian.HarmonicTail Egyptian.ClassError
open Egyptian.FirstLift Egyptian.DarbouxWindow Egyptian.WindowMean
set_option maxHeartbeats 2200000

variable {F M a n k T A d z q : Nat} {J : Rat}

def keep (a n t : Nat) := decide (a ≤ t ∧ t < a+n)

theorem restrict_sum (lo : F ≤ a) (hi : a+n ≤ 2*F) (f : Nat → Rat) :
    mass F F (fun t => if keep a n t then f t else 0) = mass a n f := by
  let g := fun t => if keep a n t then f t else 0
  have l : mass F (a-F) g = 0 := by
    unfold mass
    refine Eq.trans (Selberg.congr (g:=fun _ => 0) ?_) (Selberg.zero _)
    intro t ht
    rw [List.mem_range'_1] at ht
    simp [g,keep,show ¬a ≤ t by omega]
  have r : mass (a+n) (2*F-(a+n)) g = 0 := by
    unfold mass
    refine Eq.trans (Selberg.congr (g:=fun _ => 0) ?_) (Selberg.zero _)
    intro t ht
    rw [List.mem_range'_1] at ht
    simp [g,keep,show ¬t < a+n by omega]
  have mid : mass a n g = mass a n f := by
    apply Selberg.congr
    intro t ht
    rw [List.mem_range'_1] at ht
    simp [g,keep,ht.1,ht.2]
  have cut := join F (a-F) (n+(2*F-(a+n))) g
  rw [show a-F+(n+(2*F-(a+n)))=F by omega,show F+(a-F)=a by omega,
    l,join,r,mid,Rat.zero_add,Rat.add_zero] at cut
  exact cut

def count (k A T d z u L v H a n : Nat) :=
  Intervals.S (LinearBlock.row k A T d z u L v H) a n

theorem rounding (pk : 0 < k) (pf : 0 < F) (hq : 2*F ≤ 2^q)
    (ok : Compatible k A T d z) (lo : F ≤ a) (hi : a+n ≤ 2*F) (u L v H : Nat) :
    Near ((↑k:Rat) * ↑(count k A T d z u L v H a n))
      ((↑(H*L):Rat)*weighted a n (factorsWeight k T)) (↑(LinearBlock.err k L H F q)) := by
  have h := LinearBlock.restricted (keep a n) pk pf hq ok u L v H
  have e : (↑(Intervals.S (fun t => if keep a n t then
      LinearBlock.row k A T d z u L v H t else 0) F F):Rat) =
      ↑(count k A T d z u L v H a n) := by
    unfold count
    rw [← cast_sum,← cast_sum]
    simp only [apply_ite (fun x : Nat => (x:Rat))]
    exact restrict_sum lo hi _
  have f : weighted F F (fun t => if keep a n t then factorsWeight k T t else 0) =
      weighted a n (factorsWeight k T) := by
    unfold weighted
    rw [← restrict_sum lo hi (fun t => recp t * factorsWeight k T t)]
    apply Selberg.congr
    intro t _
    by_cases zt : keep a n t = true <;> simp [zt,Rat.mul_zero]
  dsimp only at h
  rw [e,f] at h
  exact h

def coefficient (k M : Nat) := recp k * LinearBlock.density k M

def bound (k L H F q : Nat) :=
  recp k * ((↑(LinearBlock.err k L H F q):Rat) +
    ↑(H*L) * (recp k * (recp F * (2*(↑(q+1):Rat)+1))))

theorem chain {x y w e f b : Rat} (h : Near x y e) (g : Near y w f) (le : f ≤ b) :
    Near x w (e+b) := by
  unfold Near at *
  grind

theorem window (pk : 0 < k) (pf : 0 < F) (hq : 2*F ≤ 2^q)
    (ok : Compatible k A T d z) (lo : F ≤ a) (hi : a+n ≤ 2*F)
    (win : Inside a n J) (smooth : Large (2*F) M) (u L v H : Nat) :
    Near (↑(count k A T d z u L v H a n))
      ((↑(H*L):Rat)*J*coefficient k M) (bound k L H F q) := by
  have c := rounding pk pf hq ok lo hi u L v H
  have w := mean pk (show 0 < a by omega) (show n ≤ a by omega) hi win smooth T
  have hh := Rat.natCast_nonneg (a := H*L)
  have m := ClassError.scale hh w
  have e := Rat.mul_le_mul_of_nonneg_left (error_bound pk pf lo hq) hh
  have g := ClassError.scale (Rat.le_of_lt (positive _ pk)) (chain c m e)
  rw [← Rat.mul_assoc,inverse k pk,Rat.one_mul] at g
  unfold bound coefficient
  rw [show (↑(H*L):Rat)*J*(recp k * LinearBlock.density k M) =
    recp k * (↑(H*L)*(J*LinearBlock.density k M)) by grind]
  exact g

#print axioms restrict_sum
#print axioms rounding
#print axioms window
end Egyptian.WindowCount
