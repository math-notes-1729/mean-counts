import MatrixPhase

/-! Explicit translations on both sides of (bg). The phase shifts
are nonzero residues, independent of the original summation index. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive dot vec_eq sym_eq)
open Egyptian.OrbitCRT (cast_zero)
open MeanDensity.Composite
set_option maxHeartbeats 1600000

variable {N g l n : Nat} [NeZero N] [NeZero g] [NeZero l] [NeZero n]

def shiftM (t : Fin N) (S M : Mat N) : Mat N :=
  ⟨M.A+t*S.A,M.B+t*S.B,M.C+t*S.C⟩

def shiftV (t : Fin N) (u w : Col N) : Col N := ⟨w.i+t*u.i,w.j+t*u.j⟩

theorem shiftM_inj (t : Fin N) (S : Mat N) : Function.Injective (shiftM t S) := by
  intro M T h
  simp only [shiftM,Sym.mk.injEq] at h
  apply sym_eq <;> grind

theorem shiftV_inj (t : Fin N) (u : Col N) : Function.Injective (shiftV t u) := by
  intro w z h
  simp only [shiftV,Vec.mk.injEq] at h
  apply vec_eq <;> grind

omit [NeZero N] in
theorem rm_shift (d : g ∣ N) {t : Fin N} (e : down g t = 0) (S M : Mat N) :
    rm g (shiftM t S M) = rm g M := by
  apply sym_eq <;> simp only [rm,shiftM,dadd d,dmul d,e] <;> grind

theorem shift_preserves {v : Col n} {M₀ : Mat l} (S : Mat (l*n))
    {M : Mat (l*n)} (h : lifts M₀ v M) :
    lifts M₀ v (shiftM (jump (l*n) (Nat.gcd l n)) S M) := by
  rw [lifts,rm_shift (Nat.dvd_mul_right l n) (jump_left (Nat.gcd_dvd_right l n)),
    rm_shift (Nat.dvd_mul_left n l) (jump_right (Nat.gcd_dvd_left l n))]
  exact h

omit [NeZero n] in
theorem shifted_root {x w : Col l} (u : Col l) (h : roots n x w) :
    roots n x (shiftV (jump l (Nat.gcd l n)) u w) := by
  letI : NeZero (Nat.gcd l n) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero _))⟩
  have d := Nat.gcd_dvd_left l n
  have t : jump l (Nat.gcd l n)*Fin.ofNat l n = 0 := by
    rw [jump_zero d,dnat d,cast_zero]
    exact Nat.gcd_dvd_right _ _
  unfold roots at h ⊢
  rw [← h]
  apply vec_eq <;> simp only [scale,shiftV] <;> grind

theorem shift_original (k : Col (l*n)) (x : Col l) (t : Fin (l*n)) (S M : Mat (l*n)) :
    original k x (shiftM t S M) = original k x M + t*original k x S := by
  simp only [original,shiftM,dot,Sym.mv]
  grind

theorem shift_dual (k : Col (l*n)) (M₀ : Mat l) (t : Fin l) (u w : Col l) :
    dual k M₀ (shiftV t u w) =
      dual k M₀ w + Fin.ofNat (l*n) n * down (l*n) (t * dot (M₀.mv (rv l k)) u) := by
  unfold dual
  rw [show ∀ a b c : Fin (l*n), a*b+a*c=a*(b+c) by intros; grind]
  apply embed_congr
  have d := Nat.dvd_mul_right l n
  rw [down_down d,down_back,dadd d,down_down d,down_down d,down_back,down_back]
  simp only [dot,shiftV]
  grind

private theorem separate (x : Col g) (ne : x ≠ zero g) : ∃ u, dot x u ≠ 0 := by
  by_cases hi : x.i = 0
  · refine ⟨⟨0,1⟩,fun e => ne (vec_eq hi ?_)⟩
    change x.i*0+x.j*1=0 at e
    change x.j=0
    grind
  · refine ⟨⟨1,0⟩,fun e => hi ?_⟩
    change x.i*1+x.j*0=0 at e
    grind

/-- A translation of the old summation set by (ln/g) S. -/
theorem move_original {k : Col (l*n)} (hv : Primitive (rv n k)) (x : Col l)
    (bad : ¬ divides (Nat.gcd l n) x) :
    ∃ S : Mat (l*n), jump (l*n) (Nat.gcd l n) * original k x S ≠ 0 := by
  let g := Nat.gcd l n
  letI : NeZero g := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero _))⟩
  have dl := Nat.dvd_mul_right l n
  have gn : g ∣ n := Nat.gcd_dvd_right _ _
  have gl : g ∣ l := Nat.gcd_dvd_left _ _
  have d := Nat.dvd_trans gl dl
  have u : Primitive (rv g k) := by
    have t := rv_primitive gn hv
    rwa [rv_rv gn] at t
  obtain ⟨b,hb⟩ := separate (rv g x) (fun h => bad ((divides_iff _).mpr h))
  obtain ⟨f,_,_⟩ := Orbit.primitive_matrices u b
  let T := (f 0).val
  have t : T.mv (rv g k) = b := (f 0).property
  refine ⟨rm (l*n) T,?_⟩
  change jump (l*n) g * original k x (rm (l*n) T) ≠ 0
  rw [Ne,jump_zero d,original,down_dot d,rv_mv d,rm_rm d,rm_self,t,rv_rv d,Orbit.dot_comm]
  exact hb

/-- A translation of the new summation set by (l/g) u. -/
theorem move_dual (k : Col (l*n)) (M₀ : Mat l) (bad : ¬ admissible M₀ (rv n k)) :
    ∃ u : Col l, Fin.ofNat (l*n) n * down (l*n)
      (jump l (Nat.gcd l n) * dot (M₀.mv (rv l k)) u) ≠ 0 := by
  let g := Nat.gcd l n
  letI : NeZero g := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero _))⟩
  have gl : g ∣ l := Nat.gcd_dvd_left _ _
  have d := Nat.dvd_mul_right l n
  obtain ⟨b,hb⟩ := separate (rv g (M₀.mv (rv l k))) (fun e =>
    bad ((admissible_phase M₀ k).mpr ((divides_iff _).mpr e)))
  refine ⟨rv l b,?_⟩
  change Fin.ofNat (l*n) n * down (l*n) (jump l g * dot (M₀.mv (rv l k)) (rv l b)) ≠ 0
  rw [Ne,embed_zero,down_down d,down_back,jump_zero gl,down_dot gl,rv_rv gl,rv_self]
  exact hb

#print axioms shiftM_inj
#print axioms shiftV_inj
#print axioms rm_shift
#print axioms shift_preserves
#print axioms shifted_root
#print axioms shift_original
#print axioms shift_dual
#print axioms move_original
#print axioms move_dual
end Egyptian.MatrixCentre
