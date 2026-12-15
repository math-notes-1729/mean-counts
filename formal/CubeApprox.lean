import CubeIntegral

/-! Rational layers for weights given by pointwise Cauchy representatives.
Only the limit inequalities use the original pair of sample sequences.
Each sample index is chosen separately. No uniform modulus is required. -/
namespace Egyptian.CubeApprox
open Egyptian.CubeMean (Mat)
open Egyptian.CubeMatrix (Col Box Small Close sub)
open Egyptian.CubeWeights (Weights)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.ClassError (Near)
open Egyptian.Harmonic (recp positive inverse posmul)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit)
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A closed inequality on limits with arbitrarily small rational slack.
The tail may depend on both points as well as on the slack. -/
def LimitNear (f g : Nat → Rat) (b : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i, N ≤ i → Near (f i) (g i) (b+ε)

private theorem choose_scale {ε : Rat} (p : 0 < ε) :
    ∃ d : Nat, 0 < (↑d : Rat) ∧ 1 ≤ (↑d : Rat)*ε := by
  let x := 1/ε
  let d := x.ceil.toNat
  have a := Rat.intCast_le_intCast.mpr (show x.ceil ≤ (↑d:Int) by unfold d; omega)
  rw [Rat.intCast_natCast] at a
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans Rat.le_ceil a) (Rat.le_of_lt p)
  unfold x at b
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at b
  refine ⟨d,?_,b⟩
  have z : 0 < x := by
    unfold x
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr p
  have : x ≤ (↑d : Rat) := Rat.le_trans Rat.le_ceil a
  grind

theorem tail_at {f : Nat → Rat} (hf : CauchyQ f) {ε : Rat} (p : 0 < ε) :
    ∃ N : Nat, ∀ m i, N ≤ m → N ≤ i → Near (f m) (f i) ε := by
  obtain ⟨d,hd,u⟩ := choose_scale p
  obtain ⟨N,t⟩ := hf d
  refine ⟨N,fun m i hm hi => ?_⟩
  have a := t m i hm hi
  have b := t i m hi hm
  unfold Near
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hd <;> grind

theorem same_near {f g : Nat → Rat} (h : SameLimit f g) : LimitNear f g 0 := by
  intro ε p
  obtain ⟨d,hd,u⟩ := choose_scale p
  obtain ⟨N,t⟩ := h.2.2 d
  refine ⟨N,fun i hi => ?_⟩
  have v := t i i hi hi
  unfold Near at *
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hd <;> grind

theorem chain {f g h : Nat → Rat} {a b : Rat}
    (u : LimitNear f g a) (v : LimitNear g h b) : LimitNear f h (a+b) := by
  intro ε p
  obtain ⟨N,t⟩ := u (ε/2) (by grind)
  obtain ⟨M,s⟩ := v (ε/2) (by grind)
  refine ⟨N+M,fun i hi => ?_⟩
  have x := t i (by omega)
  have y := s i (by omega)
  unfold Near at *
  grind

/-- A single common index is sufficient even when the representatives
have no common rate of convergence. -/
theorem independent {f g : Nat → Rat} {b : Rat} (hf : CauchyQ f) :
    LimitNear f g b ↔ ∀ ε : Rat, 0 < ε → ∃ N : Nat,
      ∀ i j, N ≤ i → N ≤ j → Near (f i) (g j) (b+ε) := by
  constructor
  · intro h ε p
    obtain ⟨M,u⟩ := tail_at hf (show 0 < ε/2 by grind)
    obtain ⟨N,t⟩ := h (ε/2) (by grind)
    refine ⟨M+N,fun i j hi hj => ?_⟩
    have x := u i j (by omega) (by omega)
    have y := t j (by omega)
    unfold Near at *
    grind
  · intro h ε p
    obtain ⟨N,t⟩ := h ε p
    exact ⟨N,fun i hi => t i i hi hi⟩

theorem zero_iff {f g : Nat → Rat} (hf : CauchyQ f) (hg : CauchyQ g) :
    LimitNear f g 0 ↔ SameLimit f g := by
  refine ⟨fun h => ⟨hf,hg,?_⟩,same_near⟩
  intro d
  obtain ⟨N,t⟩ := (independent hf).mp h _ (positive _ (Nat.succ_pos d))
  refine ⟨N,fun i j hi hj => ?_⟩
  have u := ClassError.scale (Rat.natCast_nonneg (a:=d)) (t i j hi hj)
  have w := inverse _ (Nat.succ_pos d)
  have p := positive _ (Nat.succ_pos d)
  have v := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_succ d)) (Rat.le_of_lt p)
  rw [Rat.mul_comm (↑d.succ),w] at v
  unfold Near at *
  grind

theorem reverse_near {f g : Nat → Rat} {b : Rat} (h : LimitNear f g b) :
    LimitNear g f b := by
  intro ε p
  obtain ⟨N,t⟩ := h ε p
  exact ⟨N,fun i hi => ⟨(t i hi).2,(t i hi).1⟩⟩

/-- The input conditions depend only on the represented values. -/
theorem congr_near {f g u v : Nat → Rat} {b : Rat}
    (hf : SameLimit f u) (hg : SameLimit g v) : LimitNear f g b ↔ LimitNear u v b := by
  have x := same_near hf
  have y := same_near hg
  constructor
  · intro h
    simpa only [Rat.zero_add,Rat.add_zero] using chain (chain (reverse_near x) h) y
  · intro h
    simpa only [Rat.zero_add,Rat.add_zero] using chain (chain x h) (reverse_near y)

/-- The fallback scale is used only to sample sequences when L = 0.
The output Lipschitz constant itself will still be zero in that case. -/
def rate (L : Rat) := if 0 < L then L else 1

def radius (L : Rat) (n : Nat) := rate L * recp (den n) / 8

theorem radius_pos (L : Rat) (n : Nat) : 0 < radius L n := by
  have x : 0 < rate L := by unfold rate; split <;> grind
  have y := posmul x (positive _ (pos n))
  unfold radius
  grind

theorem radius_half (L : Rat) (n : Nat) :
    2 * radius L (n+1) = radius L n := by
  have v := congrArg (fun x => rate L * x) (IntegralLog.half (den n) (pos _))
  unfold radius
  rw [twice]
  grind

/-- Select a tail index and shrink the value towards zero by twice the radius. -/
noncomputable def index (L : Rat) (n : Nat) {f : Nat → Rat} (hf : CauchyQ f) :=
  Classical.choose (tail_at hf (radius_pos L n))

def shrink (a r : Rat) : Rat :=
  if 2*r < a then a-2*r else if a < -(2*r) then a+2*r else 0

noncomputable def layer (L : Rat) {f : Nat → Rat} (hf : CauchyQ f) (n : Nat) : Rat :=
  shrink (f (index L n hf)) (radius L n)

theorem error (L : Rat) {f : Nat → Rat} (hf : CauchyQ f) (n i : Nat)
    (hi : index L n hf ≤ i) : Near (layer L hf n) (f i) (3*radius L n) := by
  have a := Classical.choose_spec (tail_at hf (radius_pos L n))
    (index L n hf) i (Nat.le_refl _) hi
  have b := radius_pos L n
  unfold layer shrink
  unfold Near at *
  split
  · grind
  · split <;> grind

theorem layer_bound (L : Rat) {f : Nat → Rat} (hf : CauchyQ f) {H : Rat}
    (p : 0 ≤ H) (h : LimitNear f (fun _ => 0) H) (n : Nat) :
    Near (layer L hf n) 0 H := by
  obtain ⟨N,v⟩ := h _ (radius_pos L n)
  let i := N+index L n hf
  have a := v i (by unfold i; omega)
  have b := Classical.choose_spec (tail_at hf (radius_pos L n))
    (index L n hf) i (Nat.le_refl _) (by unfold i index; omega)
  unfold layer shrink
  unfold Near at *
  split
  · grind
  · split <;> grind

theorem layer_zero (L : Rat) {f : Nat → Rat} (hf : CauchyQ f)
    (h : LimitNear f (fun _ => 0) 0) (n : Nat) : layer L hf n = 0 := by
  have u := layer_bound L hf (Rat.le_refl (a:=0)) h n
  unfold Near at u
  grind

theorem radius_small (L : Rat) (d : Nat) :
    ∃ N : Nat, ∀ n, N ≤ n → 6*(↑d : Rat)*radius L n ≤ 1 := by
  let b := (↑d : Rat)*rate L
  let N := b.ceil.toNat
  have a := Rat.intCast_le_intCast.mpr (show b.ceil ≤ (↑N : Int) by unfold N; omega)
  rw [Rat.intCast_natCast] at a
  refine ⟨N,fun n hn => ?_⟩
  have c : N ≤ den n := Nat.le_trans hn (Nat.le_of_lt (show n < den n from Nat.lt_two_pow_self))
  have x := Rat.le_trans (Rat.le_trans Rat.le_ceil a) (Rat.natCast_le_natCast.mpr c)
  have v := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt (positive _ (pos n)))
  rw [Rat.mul_comm (↑(den n)), inverse _ (pos n)] at v
  unfold b at v
  unfold radius
  grind

/-- Both indices vary independently in this equality of limits. -/
theorem layer_limit (L : Rat) {f : Nat → Rat} (hf : CauchyQ f) :
    SameLimit (layer L hf) f := by
  have z : ∀ d : Nat, ∃ R : Nat, ∀ m n, R ≤ m → R ≤ n →
      Near ((↑d : Rat)*layer L hf m) ((↑d : Rat)*f n) 1 := by
    intro d
    obtain ⟨R,t⟩ := radius_small L d
    obtain ⟨N,h⟩ := hf (2*d)
    refine ⟨R+N,fun m n hm hn => ?_⟩
    let j := N+index L m hf
    have a := ClassError.scale (Rat.natCast_nonneg (a:=d))
      (error L hf m j (by unfold j; omega))
    have b := h j n (by unfold j; omega) (by omega)
    have c := h n j (by omega) (by unfold j; omega)
    rw [Rat.natCast_mul] at b c
    have e := t m (by omega)
    unfold Near at *
    grind
  exact ⟨(Critical.both_cauchy z).1,hf,z⟩

/-- A synchronous inequality on the limits gives the required comparison
of two different levels, without comparing their chosen indices. -/
theorem layer_step {L e : Rat} (p : 0 < L) {f g : Nat → Rat}
    (hf : CauchyQ f) (hg : CauchyQ g) (h : LimitNear f g (L*e)) (n : Nat) :
    Near (layer L hf (n+1)) (layer L hg n) (L*(recp (den n)+e)) := by
  have u := radius_pos L n
  obtain ⟨N,t⟩ := h _ u
  let j := N + index L (n+1) hf + index L n hg
  have a := error L hf (n+1) j (by unfold j; omega)
  have b := error L hg n j (by unfold j; omega)
  have c := t j (by unfold j; omega)
  have d := radius_half L n
  have v : 8 * radius L n = L*recp (den n) := by
    unfold radius rate
    rw [ite_eq_left p]
    grind
  unfold Near at *
  grind

/-- Limit data. The input sequences need not vanish exactly outside
the support and need not respect the bound at any finite precision. -/
structure Data where
  R : Rat
  S : Rat
  D : Rat
  H : Rat
  L : Rat
  r : 0 < R
  s : 0 ≤ S
  d : 0 ≤ D
  h : 0 ≤ H
  l : 0 ≤ L
  phi : Mat → Nat → Rat
  psi : Col → Nat → Rat
  phi_cauchy : ∀ Y, CauchyQ (phi Y)
  psi_cauchy : ∀ v, CauchyQ (psi v)
  matrix : ∀ Y, LimitNear (phi Y) (fun _ => 0) H
  column : ∀ v, LimitNear (psi v) (fun _ => 0) H
  support : ∀ Y, ¬ (Box Y R ∧ 0 < Y.det ∧ 1/Y.det ≤ D) →
    LimitNear (phi Y) (fun _ => 0) 0
  range_col : ∀ v, ¬ Small v S → LimitNear (psi v) (fun _ => 0) 0
  lip_m : ∀ Y Z e, Box (sub Y Z) e → LimitNear (phi Y) (phi Z) (L*e)
  lip_v : ∀ v w e, Close v w e → LimitNear (psi v) (psi w) (L*e)

/- With L = 0, compare each point to a single point outside the support. -/
private theorem matrix_zero (a : Data) (h : a.L = 0) (Y : Mat) :
    LimitNear (a.phi Y) (fun _ => 0) 0 := by
  let Z : Mat := ⟨0,0,0⟩
  let e := Critical.magnitude Y.A + Critical.magnitude Y.B + Critical.magnitude Y.C
  have b : Box (sub Y Z) e := by
    have x := Critical.mag Y.A
    have y := Critical.mag Y.B
    have z := Critical.mag Y.C
    simp only [Box,sub,Near,e,Z]
    grind
  have out : ¬ (Box Z a.R ∧ 0 < Z.det ∧ 1/Z.det ≤ a.D) := by
    intro m
    have v := m.2.1
    simp only [Z,Orbit.Sym.det] at v
    grind
  have q := chain (a.lip_m Y Z e b) (a.support Z out)
  rw [h,Rat.zero_mul,Rat.zero_add] at q
  exact q

private theorem column_zero (a : Data) (h : a.L = 0) (v : Col) :
    LimitNear (a.psi v) (fun _ => 0) 0 := by
  let w : Col := ⟨a.S+1,0⟩
  let e := Critical.magnitude (v.i-(a.S+1)) + Critical.magnitude v.j
  have b : Close v w e := by
    have x := Critical.mag (v.i-(a.S+1))
    have y := Critical.mag v.j
    simp only [Close,w,e,Near]
    grind
  have out : ¬ Small w a.S := by
    simp only [Small,w,Near]
    grind
  have q := chain (a.lip_v v w e b) (a.range_col w out)
  rw [h,Rat.zero_mul,Rat.zero_add] at q
  exact q

private theorem step {L e : Rat} (p : 0 ≤ L) {f g : Nat → Rat}
    (hf : CauchyQ f) (hg : CauchyQ g) (h : LimitNear f g (L*e))
    (zero : L = 0 → LimitNear g (fun _ => 0) 0) (n : Nat) :
    Near (layer L hf (n+1)) (layer L hg n) (L*(recp (den n)+e)) := by
  by_cases u : 0 < L
  · exact layer_step u hf hg h n
  have l : L = 0 := by grind
  have z := chain h (zero l)
  rw [l,Rat.zero_mul,Rat.zero_add] at z
  rw [layer_zero L hf z,layer_zero L hg (zero l),l,Rat.zero_mul]
  unfold Near
  grind

/-- The original bounds, support parameters and Lipschitz constant are preserved. -/
noncomputable def weights (a : Data) : Weights where
  R := a.R
  S := a.S
  D := a.D
  H := a.H
  L := a.L
  r := a.r
  s := a.s
  d := a.d
  h := a.h
  l := a.l
  phi n Y := layer a.L (a.phi_cauchy Y) n
  psi n v := layer a.L (a.psi_cauchy v) n
  matrix n Y := layer_bound a.L (a.phi_cauchy Y) a.h (a.matrix Y) n
  column n v := layer_bound a.L (a.psi_cauchy v) a.h (a.column v) n
  support n Y nz := Classical.byContradiction fun bad =>
    nz (layer_zero a.L (a.phi_cauchy Y) (a.support Y bad) n)
  range_col n v nz := Classical.byContradiction fun bad =>
    nz (layer_zero a.L (a.psi_cauchy v) (a.range_col v bad) n)
  reg_m n Y Z e b := step a.l (a.phi_cauchy Y) (a.phi_cauchy Z)
    (a.lip_m Y Z e b) (fun h => matrix_zero a h Z) n
  reg_v n v w e b := step a.l (a.psi_cauchy v) (a.psi_cauchy w)
    (a.lip_v v w e b) (fun h => column_zero a h w) n

theorem matrix_limit (a : Data) (Y : Mat) :
    SameLimit (fun n => (weights a).phi n Y) (a.phi Y) :=
  layer_limit a.L (a.phi_cauchy Y)

theorem column_limit (a : Data) (v : Col) :
    SameLimit (fun n => (weights a).psi n v) (a.psi v) :=
  layer_limit a.L (a.psi_cauchy v)

theorem matrix_outside (a : Data) (n : Nat) (Y : Mat)
    (h : ¬ (Box Y a.R ∧ 0 < Y.det ∧ 1/Y.det ≤ a.D)) : (weights a).phi n Y = 0 :=
  layer_zero a.L (a.phi_cauchy Y) (a.support Y h) n

theorem column_outside (a : Data) (n : Nat) (v : Col)
    (h : ¬ Small v a.S) : (weights a).psi n v = 0 :=
  layer_zero a.L (a.psi_cauchy v) (a.range_col v h) n

/-- Existential interface, with no relaxation of any of the five constants. -/
theorem realize (a : Data) : ∃ w : Weights,
    w.R = a.R ∧ w.S = a.S ∧ w.D = a.D ∧ w.H = a.H ∧ w.L = a.L ∧
    (∀ Y, SameLimit (fun n => w.phi n Y) (a.phi Y)) ∧
    (∀ v, SameLimit (fun n => w.psi n v) (a.psi v)) ∧
    (∀ n Y, ¬ (Box Y a.R ∧ 0 < Y.det ∧ 1/Y.det ≤ a.D) → w.phi n Y = 0) ∧
    (∀ n v, ¬ Small v a.S → w.psi n v = 0) :=
  ⟨weights a,rfl,rfl,rfl,rfl,rfl,matrix_limit a,column_limit a,
    matrix_outside a,column_outside a⟩

/-- Identification at a fixed rational matrix and output, not an exchange
of a pointwise limit with the changing quadrature grid. -/
theorem kernel_limit (a : Data) (z : Col) (Y : Mat) :
    SameLimit (fun n => CubeWeights.kernel (weights a) z n Y)
      (fun i => a.phi Y i * (1/Y.det) * a.psi (CubeMatrix.solve Y z) i) :=
  Low.same_mul (Low.same_mul (matrix_limit a Y)
    (Low.same_self (Low.cauchy_constant (1/Y.det)))) (column_limit a (CubeMatrix.solve Y z))

theorem integral_cauchy (a : Data) (B T ρ : Rat) (u : Orbit.Vec Int) :
    CauchyQ (CubeIntegral.integral (weights a) B T ρ u) :=
  CubeIntegral.limit (weights a) B T ρ u

#print axioms tail_at
#print axioms same_near
#print axioms chain
#print axioms independent
#print axioms zero_iff
#print axioms reverse_near
#print axioms congr_near
#print axioms radius_pos
#print axioms radius_half
#print axioms error
#print axioms layer_bound
#print axioms layer_zero
#print axioms radius_small
#print axioms layer_limit
#print axioms layer_step
#print axioms weights
#print axioms matrix_limit
#print axioms column_limit
#print axioms matrix_outside
#print axioms column_outside
#print axioms realize
#print axioms kernel_limit
#print axioms integral_cauchy
end Egyptian.CubeApprox
