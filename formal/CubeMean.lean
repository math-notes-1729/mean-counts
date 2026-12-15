import ClassError
import LiPoint
import Orbit

namespace Egyptian.CubeMean
open Egyptian.Orbit (Sym)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Mat := Sym Rat
abbrev Test := Nat → Mat → Rat
def mid (f : Bool → Rat) := (f false + f true)/2
def avg (f : Bool → Bool → Bool → Rat) := mid fun i => mid fun j => mid (f i j)
def shift (r : Rat) (b : Bool) := if b then r else -r
def move (M : Mat) (r : Rat) (i j k : Bool) : Mat :=
  ⟨M.A+shift r i,M.B+shift r j,M.C+shift r k⟩
def node (R : Rat) (n : Nat) (M : Mat) (i j k : Bool) :=
  move M (R * recp (den (n+1))) i j k
def step (R : Rat) (f : Test) : Test := fun n M =>
  avg fun i j k => f (n+1) (node R n M i j k)
def run (R : Rat) (f : Test) : Nat → Test
  | 0 => f
  | n+1 => step R (run R f n)
def result (R : Rat) (f : Test) (j : Nat) := run R f j 0 ⟨0,0,0⟩
def Stable (R L : Rat) (f : Test) : Prop :=
  ∀ n M i j k, Near (f (n+1) (node R n M i j k)) (f n M) (L*recp (den n))

theorem mid_bound {f g : Bool → Rat} {a : Rat} (h : ∀ b, f b ≤ g b+a) :
    mid f ≤ mid g+a := by
  have := h true
  have := h false
  unfold mid
  grind

theorem avg_bound {f g : Bool → Bool → Bool → Rat} {a : Rat}
    (h : ∀ i j k, f i j k ≤ g i j k + a) : avg f ≤ avg g + a :=
  mid_bound (fun i => mid_bound (fun j => mid_bound (h i j)))

theorem constant (x : Rat) : avg (fun _ _ _ => x) = x := by
  unfold avg mid; grind

theorem monotone (R : Rat) (f g : Test) (d : Nat) (a : Nat → Rat)
    (h : ∀ n M, f n M ≤ g n M + a n) (n : Nat) (M : Mat) :
    run R f d n M ≤ run R g d n M + a (n+d) := by
  induction d generalizing n M with
  | zero => exact h n M
  | succ d ih =>
    rw [run,run];unfold step
    apply avg_bound
    intro i j k
    rw [show n+d.succ = n+1+d by omega]
    exact ih (n+1) _

theorem const_run (R c : Rat) (d n : Nat) (M : Mat) :
    run R (fun _ _ => c) d n M = c := by
  induction d generalizing n M with
  | zero => rfl
  | succ d ih =>
    rw [run];unfold step
    simp only [ih];exact constant c

theorem bounded (R H : Rat) (f : Test) (h : ∀ n M, Near (f n M) 0 H) (j : Nat) :
    Near (result R f j) 0 H := by
  have a := monotone R f (fun _ _ => 0) j (fun _ => H) (fun n M => (h n M).1) 0 ⟨0,0,0⟩
  have b := monotone R (fun _ _ => 0) f j (fun _ => H) (fun n M => (h n M).2) 0 ⟨0,0,0⟩
  rw [const_run] at a b
  exact ⟨a,b⟩

theorem more (R : Rat) (f : Test) (j : Nat) : run R f (j+1) = run R (step R f) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run,ih];rfl

theorem increment {R L : Rat} {f : Test} (h : Stable R L f) (j : Nat) :
    Near (result R f (j+1)) (result R f j) (L*recp (den j)) := by
  have z (n M) : Near (step R f n M) (f n M) (L*recp (den n)) := by
    have a := avg_bound (f:=fun i j k => f (n+1) (node R n M i j k))
      (g:=fun _ _ _ => f n M) (a:=L*recp (den n)) (fun i j k => (h n M i j k).1)
    have b := avg_bound (g:=fun i j k => f (n+1) (node R n M i j k))
      (f:=fun _ _ _ => f n M) (a:=L*recp (den n)) (fun i j k => (h n M i j k).2)
    rw [constant] at a b
    exact ⟨a,b⟩
  unfold result;rw [more]
  have a := monotone R (step R f) f j (fun n => L*recp (den n)) (fun n M => (z n M).1) 0 ⟨0,0,0⟩
  have b := monotone R f (step R f) j (fun n => L*recp (den n)) (fun n M => (z n M).2) 0 ⟨0,0,0⟩
  rw [Nat.zero_add] at a b
  exact ⟨a,b⟩

theorem tail {R L : Rat} {f : Test} (h : Stable R L f) {j n : Nat} (le : j ≤ n) :
    Near (result R f n) (result R f j) (2*L*recp (den j)-2*L*recp (den n)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => unfold Near;grind
  | succ d ih =>
    have x := increment h (j+d)
    have e := IntegralLog.half (den (j+d)) (pos _)
    have a := congrArg (fun t => L*t) e
    rw [← Nat.add_assoc,twice]
    unfold Near at *
    grind

theorem convergent {R L : Rat} {f : Test} (p : 0 ≤ L) (h : Stable R L f) :
    CauchyQ (result R f) := by
  intro d
  let b := 4*L*↑d
  let j := b.ceil.toNat
  have a := Rat.intCast_le_intCast.mpr (show b.ceil ≤ (↑j:Int) by unfold j;omega)
  rw [Rat.intCast_natCast] at a
  have u := Rat.le_trans (Rat.le_trans Rat.le_ceil a)
    (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (show j < den j from Nat.lt_two_pow_self)))
  have w := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (positive _ (pos j)))
  rw [Rat.mul_comm (↑(den j)),inverse _ (pos j)] at w
  refine ⟨j,fun m n y z => ?_⟩
  have x := (tail h y).1
  have v := (tail h z).2
  have t (k) := Rat.mul_nonneg p (Rat.le_of_lt (positive _ (pos k)))
  have g := t m
  have r := t n
  have e := Rat.mul_le_mul_of_nonneg_left
    (show result R f m-result R f n ≤ 4*L*recp (den j) by grind)
    (Rat.natCast_nonneg (a:=d))
  unfold b at w;grind

#print axioms bounded
#print axioms increment
#print axioms tail
#print axioms convergent
end Egyptian.CubeMean
