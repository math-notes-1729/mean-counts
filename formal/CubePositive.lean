import CubeExample
import CubeIntegral

/-! A uniform lower bound for the original tent example. Two fixed
depth-four subcubes survive every subsequent subdivision. -/
namespace Egyptian.CubePositive
open Egyptian.CubeMean Egyptian.CubeWeights Egyptian.CubeMatrix
open Egyptian.CubeIntegral Egyptian.CubeExample
open Egyptian.ClassError (Near)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Harmonic (recp positive)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Low (SameLimit)
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The closed block is the union of two depth-four cubes. -/
def Block (Y : Mat) : Prop :=
  15/16 ≤ Y.A ∧ Y.A ≤ 9/8 ∧ -3/16 ≤ Y.B ∧ Y.B ≤ 3/16 ∧
  15/16 ≤ Y.C ∧ Y.C ≤ 9/8

private theorem abs_bound {x r : Rat} (a : -r ≤ x) (b : x ≤ r) : x.abs ≤ r := by
  by_cases t : 0 ≤ x
  · rwa [Rat.abs_of_nonneg t]
  rw [Rat.abs_of_nonpos (by grind : x ≤ 0)]
  grind

private theorem max_bound {x y r : Rat} (a : x ≤ r) (b : y ≤ r) :
    max x y ≤ r := by
  rw [Rat.max_def]
  split <;> assumption

private theorem matrix_part {Y : Mat} (h : Block Y) : 1/4 ≤ tent (md Y) := by
  unfold Block at h
  have a : md Y ≤ 3/16 := by
    unfold md
    exact max_bound (abs_bound (by grind) (by grind))
      (max_bound (abs_bound (by grind) (by grind)) (abs_bound (by grind) (by grind)))
  have b := (vals 0 (1-4*md Y)).2
  unfold tent
  grind

private theorem determinant {Y : Mat} (h : Block Y) :
    27/32 ≤ Y.det ∧ Y.det ≤ 81/64 ∧ -3/16 ≤ Y.C-Y.det ∧ Y.C-Y.det ≤ 3/16 := by
  unfold Block at h
  have a := Rat.mul_nonneg (show 0 ≤ Y.A-15/16 by grind) (show 0 ≤ Y.C-15/16 by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 9/8-Y.A by grind) (show 0 ≤ Y.C by grind)
  have c := Rat.mul_nonneg (show 0 ≤ 3/16-Y.B by grind) (show 0 ≤ 3/16+Y.B by grind)
  have d : 0 ≤ Y.B * Y.B := by
    by_cases t : 0 ≤ Y.B
    · exact Rat.mul_nonneg t t
    have e : 0 ≤ -Y.B := by grind
    have := Rat.mul_nonneg e e
    grind
  have f := Rat.mul_nonneg (show 0 ≤ Y.A-15/16 by grind) (show 0 ≤ Y.C by grind)
  unfold Orbit.Sym.det
  grind

private theorem column_part {Y : Mat} (h : Block Y) :
    1/9 ≤ tent (vd (solve Y ⟨1,0⟩)) := by
  obtain ⟨lo,_,c,d⟩ := determinant h
  have p : 0 < Y.det := by grind
  have r := Rat.div_mul_cancel (a:=Y.C) (Rat.ne_of_gt p)
  have s := Rat.div_mul_cancel (a:=-Y.B) (Rat.ne_of_gt p)
  unfold Block at h
  have a : 7/9 ≤ Y.C/Y.det := Rat.le_of_mul_le_mul_right (by grind) p
  have b : Y.C/Y.det ≤ 11/9 := Rat.le_of_mul_le_mul_right (by grind) p
  have e : -2/9 ≤ -Y.B/Y.det := Rat.le_of_mul_le_mul_right (by grind) p
  have f : -Y.B/Y.det ≤ 2/9 := Rat.le_of_mul_le_mul_right (by grind) p
  have v : vd (solve Y ⟨1,0⟩) ≤ 2/9 := by
    simp only [vd,solve,inv,Orbit.Sym.mv,Rat.mul_zero,Rat.mul_one,Rat.add_zero]
    exact max_bound (abs_bound (by grind) (by grind)) (abs_bound (by grind) f)
  have u := (vals 0 (1-4*vd (solve Y ⟨1,0⟩))).2
  unfold tent
  grind

private theorem product_bound {a b c d : Rat} (p : 0 ≤ a) (q : 0 ≤ b)
    (u : a ≤ c) (v : b ≤ d) : a*b ≤ c*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u q)
    (Rat.mul_le_mul_of_nonneg_left v (Rat.le_trans p u))

theorem kernel_lower {Y : Mat} (h : Block Y) (n : Nat) :
    16/729 ≤ kernel sample ⟨1,0⟩ n Y := by
  obtain ⟨lo,hi,_⟩ := determinant h
  have p : 0 < Y.det := by grind
  have r : 64/81 ≤ 1/Y.det := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  have a := product_bound (by decide +kernel) (by decide +kernel) (matrix_part h) r
  have b := product_bound (by decide +kernel) (by decide +kernel) a (column_part h)
  exact Rat.le_trans (by decide +kernel) b

theorem kernel_nonneg (z : Col) (n : Nat) (Y : Mat) : 0 ≤ kernel sample z n Y := by
  unfold kernel density
  by_cases h : sample.phi n Y = 0
  · rw [h,Rat.zero_mul,Rat.zero_mul]
    exact Rat.le_refl
  have p := (sample.support n Y h).2.1
  have r : 0 < 1/Y.det := by rw [Rat.div_def,Rat.one_mul]; exact Rat.inv_pos.mpr p
  exact Rat.mul_nonneg
    (Rat.mul_nonneg (vals 0 (1-4*md Y)).1 (Rat.le_of_lt r))
    (vals 0 (1-4*vd (solve Y z))).1

/-- A pointwise bound at the final depth suffices on the entire
closed parent cube. No regularity or positivity elsewhere is needed. -/
theorem subcube {R c : Rat} (p : 0 ≤ R) (f : Test) (d n : Nat) (M : Mat)
    (h : ∀ Z : Mat, Box (sub Z M) (R*recp (den n)) → c ≤ f (n+d) Z) :
    c ≤ run R f d n M := by
  induction d generalizing n M with
  | zero =>
    have r := Rat.mul_nonneg p (Rat.le_of_lt (positive _ (pos n)))
    exact h M (by simp only [Box,sub,Near]; grind)
  | succ d ih =>
    have t (i j k : Bool) : c ≤ run R f d (n+1) (node R n M i j k) := by
      apply ih
      intro Z z
      rw [show n+1+d = n+(d+1) by omega]
      apply h
      have r := Rat.mul_nonneg p (Rat.le_of_lt (positive _ (pos (n+1))))
      have e := shifted r M i j k
      have half : 2*(R*recp (den (n+1))) = R*recp (den n) := by
        rw [twice,← IntegralLog.half (den n) (pos n)]
        grind
      simp only [node,Box,sub,Near] at z e ⊢
      grind
    rw [run]
    unfold step
    have u := avg_bound (a:=0) (f:=fun _ _ _ => c)
      (g:=fun i j k => run R f d (n+1) (node R n M i j k))
      (fun i j k => by rw [Rat.add_zero]; exact t i j k)
    rwa [constant,Rat.add_zero] at u

private theorem mid_floor {f : Bool → Rat} {c : Rat}
    (h : ∀ i, c ≤ f i) : c ≤ mid f := by
  have := h true
  have := h false
  unfold mid
  grind

private theorem mid_side {f : Bool → Rat} {c : Rat} (i : Bool)
    (p : ∀ j, 0 ≤ f j) (h : c ≤ f i) : c/2 ≤ mid f := by
  have := p true
  have := p false
  unfold mid
  cases i <;> grind

private theorem run_nn {R : Rat} {f : Test} (p : ∀ n Y, 0 ≤ f n Y)
    (d n : Nat) (Y : Mat) : 0 ≤ run R f d n Y := by
  have t := monotone R (fun _ _ => 0) f d (fun _ => 0)
    (fun n Z => by rw [Rat.add_zero]; exact p n Z) n Y
  rwa [const_run,Rat.add_zero] at t

/-- Credit one specified child of an octant split. -/
theorem one_child {R c : Rat} {f : Test} (p : ∀ n Y, 0 ≤ f n Y)
    (d n : Nat) (Y : Mat) (i j k : Bool)
    (h : c ≤ run R f d (n+1) (node R n Y i j k)) :
    c/8 ≤ run R f (d+1) n Y := by
  have u (x y z : Bool) : 0 ≤ run R f d (n+1) (node R n Y x y z) :=
    run_nn p _ _ _
  rw [run]
  unfold step avg
  rw [show c/8 = c/2/2/2 by grind]
  apply mid_side i (fun x => mid_floor fun y => mid_floor (u x y))
  apply mid_side j (fun y => mid_floor (u i y))
  exact mid_side k (u i j) h

/-- Both signs of the off-diagonal entry are used at the first split. -/
theorem two_children {R c : Rat} {f : Test} (p : ∀ n Y, 0 ≤ f n Y)
    (d n : Nat) (Y : Mat) (i k : Bool)
    (h : ∀ j, c ≤ run R f d (n+1) (node R n Y i j k)) :
    c/4 ≤ run R f (d+1) n Y := by
  have u (x y z : Bool) : 0 ≤ run R f d (n+1) (node R n Y x y z) :=
    run_nn p _ _ _
  rw [run]
  unfold step avg
  rw [show c/4 = c/2/2 by grind]
  apply mid_side i (fun x => mid_floor fun y => mid_floor (u x y))
  exact mid_floor fun j => mid_side k (u i j) (h j)

private def m1 (b : Bool) := node (3/2) 0 ⟨0,0,0⟩ true b true
private def m2 (b : Bool) := node (3/2) 1 (m1 b) true (!b) true
private def m3 (b : Bool) := node (3/2) 2 (m2 b) false (!b) false
private def m4 (b : Bool) := node (3/2) 3 (m3 b) true (!b) true

private theorem centers (b : Bool) :
    (m4 b).A = 33/32 ∧ ((m4 b).B = 3/32 ∨ (m4 b).B = -3/32) ∧
    (m4 b).C = 33/32 := by
  cases b <;> decide +kernel

private theorem fourth (b : Bool) (d : Nat) :
    16/729 ≤ run (3/2) (kernel sample ⟨1,0⟩) d 4 (m4 b) := by
  apply subcube (by decide +kernel)
  intro Z h
  apply kernel_lower
  rw [show (3/2:Rat)*recp (den 4) = 3/32 by decide +kernel] at h
  have t := centers b
  simp only [Box,sub,Near] at h
  unfold Block
  grind

private theorem third (b : Bool) (d : Nat) :
    (16/729)/8 ≤ run (3/2) (kernel sample ⟨1,0⟩) d 3 (m3 b) := by
  cases d with
  | zero =>
    have t : Block (m3 b) := by unfold Block; cases b <;> decide +kernel
    exact Rat.le_trans (by decide +kernel) (kernel_lower t 3)
  | succ d =>
    exact one_child (kernel_nonneg _) d 3 (m3 b) true (!b) true (fourth b d)

theorem mean_lower (j : Nat) (hj : 3 ≤ j) :
    (16/729)/8/8/8/4 ≤ result (3/2) (kernel sample ⟨1,0⟩) j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le hj
  rw [show j = d+1+1+1 by omega]
  unfold result
  apply two_children (kernel_nonneg _) (d+1+1) 0 ⟨0,0,0⟩ true true
  intro b
  apply one_child (kernel_nonneg _) (d+1) 1 (m1 b) true (!b) true
  exact one_child (kernel_nonneg _) d 2 (m2 b) false (!b) false (third b d)

/-- At the unit scales, the volume is 27 and the two subcubes have
joint relative volume 2/8^4. This also holds as a bound at depth three. -/
theorem integral_lower (j : Nat) (hj : 3 ≤ j) :
    1/3456 ≤ integral sample 1 1 1 ⟨1,0⟩ j := by
  have t := mean_lower j hj
  have v : volume sample = 27 := by decide +kernel
  have u : output 1 (1*1) ⟨1,0⟩ = ⟨1,0⟩ := by
    simp only [output,Orbit.Vec.mk.injEq]
    decide +kernel
  unfold integral
  rw [u,v,show sample.R = 3/2 by rfl]
  grind

/-- Even another representative of this limit stays uniformly positive
eventually. This uses the project's two-index notion of equality. -/
theorem positive_rep {g : Nat → Rat}
    (h : SameLimit (integral sample 1 1 1 ⟨1,0⟩) g) :
    ∃ N, ∀ n, N ≤ n → 1/6912 ≤ g n := by
  obtain ⟨N,t⟩ := h.2.2 6912
  refine ⟨N,fun n hn => ?_⟩
  have e := (t (N+3) n (by omega) hn).1
  have p := integral_lower (N+3) (by omega)
  rw [Rat.natCast_ofNat] at e
  grind

theorem sample_nonzero :
    CauchyQ (integral sample 1 1 1 ⟨1,0⟩) ∧
    ¬ SameLimit (integral sample 1 1 1 ⟨1,0⟩) (fun _ => 0) := by
  refine ⟨CubeIntegral.limit _ _ _ _ _,fun h => ?_⟩
  obtain ⟨N,t⟩ := positive_rep h
  have e := t N (Nat.le_refl N)
  exact (by decide +kernel : ¬ (1/6912:Rat) ≤ 0) e

/-! Why finite tests alone do not suffice. We vary only the amplitude
of the first tent, preserving all five constants of the sample. -/

structure Amplitude where
  val : Nat → Rat
  size : ∀ n, 0 < val n ∧ val n ≤ 1
  change : ∀ n, Near (val (n+1)) (val n) (4*recp (den n))

private theorem spatial (Y Z : Mat) {e : Rat} (h : Box (sub Y Z) e) :
    Near (tent (md Y)) (tent (md Z)) (4*e) := by
  simp only [Box,sub,Near] at h
  have t : Near (md Y) (md Z) e :=
    mx (shift_abs (by unfold Near; grind) 1)
      (mx (move_abs (by unfold Near; grind)) (shift_abs (by unfold Near; grind) 1))
  unfold tent
  apply mx <;> unfold Near at * <;> grind

def scaled (a : Amplitude) : Weights := { sample with
  phi := fun n Y => a.val n * tent (md Y)
  matrix := by
    intro n Y
    have p := a.size n
    have s := ClassError.scale (Rat.le_of_lt p.1)
      (tent_size (x:=md Y) (Rat.le_trans Rat.abs_nonneg (vals _ _).1))
    change Near (a.val n * tent (md Y)) 0 1
    unfold Near at *
    grind
  support := by
    intro n Y h
    apply matrix_support
    intro e
    exact h (by rw [e,Rat.mul_zero])
  reg_m := by
    intro n Y Z e h
    change Near (a.val (n+1)*tent (md Y)) (a.val n*tent (md Z)) (4*(recp (den n)+e))
    have p := a.size (n+1)
    have t := CubeMatrix.mul (a:=a.val (n+1)) (H:=1) (by unfold Near; grind)
      (spatial Y Z h)
    have u := CubeMatrix.mul (tent_size (x:=md Z)
      (Rat.le_trans Rat.abs_nonneg (vals _ _).1)) (a.change n)
    unfold Near at *
    grind }

private theorem factor_run (R : Rat) (g : Test) (a : Nat → Rat) (d n : Nat) (M : Mat) :
    run R (fun j Y => a j * g j Y) d n M = a (n+d)*run R g d n M := by
  induction d generalizing n M with
  | zero => rfl
  | succ d ih =>
    rw [run,run]
    unfold step
    simp only [ih,show n+1+d=n+(d+1) by omega]
    unfold avg mid
    grind

theorem scaled_integral (a : Amplitude) (B T ρ : Rat) (u : Orbit.Vec Int) (j : Nat) :
    integral (scaled a) B T ρ u j = a.val j * integral sample B T ρ u j := by
  have e (z : Col) : kernel (scaled a) z = fun n Y => a.val n * kernel sample z n Y := by
    funext n Y
    change (a.val n * tent (md Y) * (1/Y.det)) * tent (vd (solve Y z)) =
      a.val n * (tent (md Y) * (1/Y.det) * tent (vd (solve Y z)))
    grind
  unfold integral result
  rw [e, factor_run,Nat.zero_add,show volume (scaled a) = volume sample by rfl,
    show (scaled a).R = sample.R by rfl]
  grind

theorem scaled_lower (a : Amplitude) (j : Nat) (h : 3 ≤ j) :
    0 < integral (scaled a) 1 1 1 ⟨1,0⟩ j := by
  rw [scaled_integral]
  have s := integral_lower j h
  exact Harmonic.posmul (a.size j).1 (by grind)

private theorem amp_bounds {N : Nat} (h : 3 ≤ N) :
    0 < 8*recp (den N) ∧ 8*recp (den N) ≤ 1 := by
  have q : den 3 ≤ den N := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have t := Harmonic.decreasing (pos 3) q
  rw [show recp (den 3) = 1/8 by decide +kernel] at t
  exact ⟨Harmonic.posmul (by decide) (positive _ (pos N)),by grind⟩

def fixed (N : Nat) (h : 3 ≤ N) : Amplitude where
  val _ := 8 * recp (den N)
  size _ := amp_bounds h
  change n := by
    have t := positive _ (pos n)
    unfold Near
    grind

def fading (N : Nat) (h : 3 ≤ N) : Amplitude where
  val j := 8 * recp (den (max N j))
  size _ := amp_bounds (by omega)
  change n := by
    have p := positive _ (pos n)
    by_cases e : n < N
    · rw [Nat.max_eq_left (by omega : n+1 ≤ N),Nat.max_eq_left (by omega : n ≤ N)]
      unfold Near
      grind
    rw [Nat.max_eq_right (by omega : N ≤ n+1),Nat.max_eq_right (by omega : N ≤ n),
      twice]
    have t := IntegralLog.half (den n) (pos n)
    unfold Near
    grind

/-- Agreement holds for every matrix, column, scale and output in the prefix. -/
theorem shared_prefix (N : Nat) (h : 3 ≤ N) (j : Nat) (t : j ≤ N) :
    (scaled (fixed N h)).phi j = (scaled (fading N h)).phi j ∧
    (scaled (fixed N h)).psi j = (scaled (fading N h)).psi j ∧
    ∀ B T ρ u, integral (scaled (fixed N h)) B T ρ u j =
      integral (scaled (fading N h)) B T ρ u j := by
  have e : (fixed N h).val j = (fading N h).val j := by
    simp only [fixed,fading,Nat.max_eq_left t]
  refine ⟨?_,rfl,fun B T ρ u => ?_⟩
  · funext Y
    change (fixed N h).val j * tent (md Y) = (fading N h).val j * tent (md Y)
    rw [e]
  · rw [scaled_integral,scaled_integral,e]

/-- At N=3 the shared prefix is exactly that of the original sample. -/
theorem sample_prefix (j : Nat) (t : j ≤ 3) :
    (scaled (fading 3 (by decide))).phi j = sample.phi j ∧
    (scaled (fading 3 (by decide))).psi j = sample.psi j ∧
    ∀ B T ρ u, integral (scaled (fading 3 (by decide))) B T ρ u j =
      integral sample B T ρ u j := by
  have e : (fading 3 (by decide)).val j = 1 := by
    simp only [fading,Nat.max_eq_left t]
    decide +kernel
  refine ⟨?_,rfl,fun B T ρ u => ?_⟩
  · funext Y
    change (fading 3 (by decide)).val j * tent (md Y) = tent (md Y)
    rw [e,Rat.one_mul]
  · rw [scaled_integral,e,Rat.one_mul]

private theorem fades (N : Nat) (h : 3 ≤ N) :
    SameLimit (fading N h).val (fun _ => 0) := by
  have t (d : Nat) : ∃ R, ∀ m k : Nat, R ≤ m → R ≤ k →
      Near (↑d*(fading N h).val m) (↑d*0) 1 := by
    refine ⟨8*d,fun m _ hm _ => ?_⟩
    have u := Rat.natCast_le_natCast.mpr
      (show 8*d ≤ den (max N m) from Nat.le_trans (by omega : 8*d ≤ max N m)
       (Nat.le_of_lt (show max N m < den (max N m) from Nat.lt_two_pow_self)))
    have v := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (positive _ (pos (max N m))))
    rw [Harmonic.inverse _ (pos _),Rat.natCast_mul,Rat.natCast_ofNat] at v
    have p := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d))
      (Rat.le_of_lt (fading N h |>.size m).1)
    simp only [fading,Near] at p ⊢
    grind
  have e := Critical.both_cauchy (a:=(fading N h).val) (b:=fun _ => 0) t
  exact ⟨e.1,e.2,t⟩

theorem fading_zero (N : Nat) (h : 3 ≤ N) (B T ρ : Rat) (u : Orbit.Vec Int) :
    SameLimit (integral (scaled (fading N h)) B T ρ u) (fun _ => 0) := by
  have e := Low.same_mul (fades N h)
    (Low.same_self (CubeIntegral.limit sample B T ρ u))
  have t := funext (scaled_integral (fading N h) B T ρ u)
  rw [t]
  simpa only [Rat.zero_mul] using e

theorem fixed_nonzero (N : Nat) (h : 3 ≤ N) :
    ¬ SameLimit (integral (scaled (fixed N h)) 1 1 1 ⟨1,0⟩) (fun _ => 0) := by
  intro t
  have e := Low.same_mul (Low.same_self (Low.cauchy_constant (1/(8*recp (den N))))) t
  have k (m : Nat) : 1/(8*recp (den N)) * integral (scaled (fixed N h)) 1 1 1 ⟨1,0⟩ m =
      integral sample 1 1 1 ⟨1,0⟩ m := by
    rw [scaled_integral,← Rat.mul_assoc,show (fixed N h).val m = 8*recp (den N) by rfl,
      Rat.div_mul_cancel (Rat.ne_of_gt (amp_bounds h).1),Rat.one_mul]
  apply sample_nonzero.2
  simpa only [k,Rat.mul_zero] using e

/-- For each prescribed prefix, two admissible examples can have
identical data through that depth, and positive integrals at every depth
from three on, yet only the second has limit zero at the test output. -/
theorem finite_obstruction (N : Nat) (h : 3 ≤ N) :
    ∃ w v : Weights,
      (w.R,w.S,w.D,w.H,w.L) = (sample.R,sample.S,sample.D,sample.H,sample.L) ∧
      (v.R,v.S,v.D,v.H,v.L) = (sample.R,sample.S,sample.D,sample.H,sample.L) ∧
      (∀ j, j ≤ N → w.phi j = v.phi j ∧ w.psi j = v.psi j ∧
        ∀ B T ρ u, integral w B T ρ u j = integral v B T ρ u j) ∧
      (∀ j, 3 ≤ j → 0 < integral w 1 1 1 ⟨1,0⟩ j ∧ 0 < integral v 1 1 1 ⟨1,0⟩ j) ∧
      (¬ SameLimit (integral w 1 1 1 ⟨1,0⟩) (fun _ => 0)) ∧
      (∀ B T ρ u, SameLimit (integral v B T ρ u) (fun _ => 0)) :=
  ⟨scaled (fixed N h),scaled (fading N h),rfl,rfl,shared_prefix N h,
    fun j t => ⟨scaled_lower _ j t,scaled_lower _ j t⟩,fixed_nonzero N h,fading_zero N h⟩

#print axioms kernel_lower
#print axioms kernel_nonneg
#print axioms subcube
#print axioms one_child
#print axioms two_children
#print axioms mean_lower
#print axioms integral_lower
#print axioms positive_rep
#print axioms sample_nonzero
#print axioms scaled_integral
#print axioms scaled_lower
#print axioms shared_prefix
#print axioms sample_prefix
#print axioms fading_zero
#print axioms fixed_nonzero
#print axioms finite_obstruction
end Egyptian.CubePositive
