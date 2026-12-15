import MatrixLifts

/-! The arguments of the two phase factors, as actual residues modulo
l*n. Use the full numerator k of gamma = k/(l*n), so translating a
centre by a multiple of 1/l is retained. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive dot vec_eq sym_eq)
open Egyptian.OrbitCRT (cast_zero cast_add cast_mul)
open MeanDensity.Composite
set_option maxHeartbeats 1600000

variable {l n g N : Nat} [NeZero l] [NeZero n] [NeZero g] [NeZero N]

theorem rv_self (x : Col n) : rv n x = x := vec_eq (down_back _) (down_back _)
theorem rm_self (M : Mat n) : rm n M = M := sym_eq (down_back _) (down_back _) (down_back _)

theorem down_dot (d : g ∣ n) (x y : Col n) :
    down g (dot x y) = dot (rv g x) (rv g y) := by
  simp only [dot,rv,dadd d,dmul d]

/-- Translation step in a cyclic group. -/
def jump (N g : Nat) [NeZero N] : Fin N := Fin.ofNat N (N/g)

theorem jump_zero (d : g ∣ N) (x : Fin N) :
    jump N g * x = 0 ↔ down g x = 0 := by
  have nz := Nat.pos_of_neZero N
  have p := Nat.div_pos (Nat.le_of_dvd nz d) (Nat.pos_of_neZero g)
  have e : jump N g * x = Fin.ofNat N ((N/g)*x.val) := by
    rw [cast_mul,show Fin.ofNat N x.val = x from down_back _]; rfl
  rw [e,cast_zero,down,cast_zero]
  have a : N/g*g = N := Nat.div_mul_cancel d
  constructor
  · intro h
    exact Nat.dvd_of_mul_dvd_mul_left p (show N/g*g ∣ N/g*x.val by rw [a];exact h)
  · intro h
    have z := Nat.mul_dvd_mul_left (N/g) h
    rwa [a] at z

omit [NeZero g] in
theorem jump_left (h : g ∣ n) :
    down l (jump (l*n) g) = 0 := by
  rw [jump,dnat (Nat.dvd_mul_right l n),cast_zero,Nat.mul_div_assoc l h]
  exact Nat.dvd_mul_right _ _

omit [NeZero g] in
theorem jump_right (h : g ∣ l) :
    down n (jump (l*n) g) = 0 := by
  rw [jump,dnat (Nat.dvd_mul_left n l),cast_zero,Nat.mul_comm l n,Nat.mul_div_assoc n h]
  exact Nat.dvd_mul_right _ _

/-- Multiplication by n embeds additive residues modulo l into those modulo l*n. -/
theorem embed_zero (x : Fin (l*n)) :
    Fin.ofNat (l*n) n*x = 0 ↔ down l x = 0 := by
  have e := jump_zero (Nat.dvd_mul_right l n) x
  rwa [jump,Nat.mul_div_cancel_left _ (Nat.pos_of_neZero _)] at e

theorem embed_congr {a b : Fin (l*n)} (h : down l a = down l b) :
    Fin.ofNat (l*n) n*a = Fin.ofNat (l*n) n*b := by
  have e := (embed_zero (a-b)).mpr (by rw [dsub (Nat.dvd_mul_right l n),h];grind)
  grind

theorem product_congr {a b c : Fin (l*n)} (p : down n a = 0) (h : down l b = down l c) :
    a*b = a*c := by
  have e : a*(b-c) = 0 := by
    have v : down l (b-c) = 0 := by rw [dsub (Nat.dvd_mul_right l n),h]; grind
    have w : Fin.ofNat (l*n) (a.val*(b-c).val) = 0 := by
      rw [cast_zero,Nat.mul_comm a.val]
      exact Nat.mul_dvd_mul ((cast_zero (b-c).val).mp v) ((cast_zero a.val).mp p)
    rw [cast_mul] at w
    change down (l*n) a * down (l*n) (b-c) = 0 at w
    rwa [down_back,down_back] at w
  grind

def roots (n : Nat) (x w : Col l) : Prop := scale n w = x

/-- Dot with M k rather than k with M x, using symmetry. -/
def original (k : Col (l*n)) (x : Col l) (M : Mat (l*n)) :=
  dot (M.mv k) (rv (l*n) x)

def dual (k : Col (l*n)) (M₀ : Mat l) (w : Col l) :=
  Fin.ofNat (l*n) n * down (l*n) (dot (M₀.mv (rv l k)) w)

theorem original_dot (k : Col (l*n)) (x : Col l) (M : Mat (l*n)) :
    original k x M = dot k (M.mv (rv (l*n) x)) := by
  unfold original
  rw [Orbit.dot_comm k]
  exact M.pair_comm _ _

theorem dual_dot (k : Col (l*n)) (M₀ : Mat l) (w : Col l) :
    dual k M₀ w = Fin.ofNat (l*n) n * down (l*n) (dot (rv l k) (M₀.mv w)) := by
  unfold dual
  rw [Orbit.dot_comm (rv l k),show dot (M₀.mv (rv l k)) w = dot (M₀.mv w) (rv l k)
    from M₀.pair_comm _ _]

/-- The two phases agree for every simultaneous choice of an old
matrix and a new root. This does not require primitivity. -/
theorem phase_equal {k : Col (l*n)} {x w : Col l} {M₀ : Mat l} {M : Mat (l*n)}
    (h : lifts M₀ (rv n k) M) (r : roots n x w) : original k x M = dual k M₀ w := by
  have dl := Nat.dvd_mul_right l n
  have dn := Nat.dvd_mul_left n l
  have a : rv n (M.mv k) = zero n := by rw [rv_mv dn,h.2]
  have b : rv l (rv (l*n) x) = rv l (scale n (rv (l*n) w)) := by
    rw [rv_scale dl,rv_rv dl,rv_rv dl,rv_self,rv_self]
    exact r.symm
  have t : original k x M = dot (M.mv k) (scale n (rv (l*n) w)) := by
    unfold original dot
    rw [product_congr (a := (M.mv k).i) (b := (rv (l*n) x).i)
      (c := (scale n (rv (l*n) w)).i) (congrArg Vec.i a) (congrArg Vec.i b),
      product_congr (a := (M.mv k).j) (b := (rv (l*n) x).j)
      (c := (scale n (rv (l*n) w)).j) (congrArg Vec.j a) (congrArg Vec.j b)]
  have d : down l (dot (M.mv k) (rv (l*n) w)) =
      down l (down (l*n) (dot (M₀.mv (rv l k)) w)) := by
    rw [down_dot dl,rv_mv dl,h.1,rv_rv dl,rv_self,down_down dl,down_back]
  rw [t,dual,← embed_congr d]
  simp only [dot,scale]
  grind

theorem admissible_phase (M₀ : Mat l) (k : Col (l*n)) :
    admissible M₀ (rv n k) ↔ divides (Nat.gcd l n) (M₀.mv (rv l k)) := by
  letI : NeZero (Nat.gcd l n) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero _))⟩
  rw [admissible_iff rfl,divides_iff,rv_mv (Nat.gcd_dvd_left l n),
    rv_rv (Nat.gcd_dvd_right l n),rv_rv (Nat.gcd_dvd_left l n)]

#print axioms rv_self
#print axioms rm_self
#print axioms down_dot
#print axioms jump_zero
#print axioms jump_left
#print axioms jump_right
#print axioms embed_zero
#print axioms embed_congr
#print axioms product_congr
#print axioms original_dot
#print axioms dual_dot
#print axioms phase_equal
#print axioms admissible_phase
end Egyptian.MatrixCentre
