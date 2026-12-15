import Partition

/-! Grid counts for the two real domains of Section 2. The grid has
spacing 1/(2*n). At a nontrivial upper face we use strict inequalities.
We compute the full Ehrhart polynomials along these even meshes. -/
namespace Egyptian.Volumes
open Egyptian.Dyadic Egyptian.Partition
set_option maxHeartbeats 1800000

def first (n : Nat) := total (fun a =>
  total (fun d => min (2*n) (2*a+d)) (2*n-a)) (2*n)
def second (n : Nat) := total (fun a =>
  total (fun d => 2*n-a-d) (2*n-2*a)) n

private theorem add {f g : Nat → Nat} (k : Nat) :
    total f k + total g k = total (fun a => f a + g a) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [step,step,step,← ih]; omega

private theorem sum_const (c k : Nat) : total (fun _ => c) k = c*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [step,ih,Nat.mul_succ]

private theorem mul (c : Nat) (f : Nat → Nat) (k : Nat) :
    c * total f k = total (fun a => c*f a) k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [step,step,Nat.mul_add,ih]

private theorem extend (f : Nat → Nat) {k m : Nat} (h : k ≤ m)
    (e : ∀ i, k ≤ i → f i = 0) : total f m = total f k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  induction l with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc,step,ih (by omega),e _ (by omega),Nat.add_zero]

private theorem triangular {k m : Nat} (h : k ≤ m) :
    2*total (fun i => m-i) k + k*k = (2*m+1)*k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have a := ih (by omega)
    rw [step]
    have b : m-k+k=m := by omega
    grind

def missing (n a : Nat) := total (fun d => 2*n-(2*a+d)) (2*n-a)

theorem complement (n : Nat) :
    2*(first n + total (missing n) (2*n)) = 2*n*(2*n)*(2*n+1) := by
  have row (a : Nat) :
      total (fun d => min (2*n) (2*a+d)) (2*n-a) + missing n a = 2*n*(2*n-a) := by
    rw [missing,add,← sum_const (2*n) (2*n-a)]
    apply congr_total
    intro d _
    omega
  have t := triangular (m := 2*n) (k := 2*n) (by omega)
  rw [first,add,congr_total (g := fun a => 2*n*(2*n-a)) (fun i _ => row i),← mul]
  grind

private theorem exact_row {a n : Nat} (h : a ≤ n) :
    missing n a = (n-a)*(2*(n-a)+1) := by
  unfold missing
  rw [extend _ (show 2*(n-a) ≤ 2*n-a by omega) (fun i hi => by omega),
      congr_total (g := fun i => 2*(n-a)-i) (fun i _ => by omega)]
  have t := triangular (m := 2*(n-a)) (k := 2*(n-a)) (by omega)
  grind

private theorem head (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [step,ih,step (fun i => f (i+1))]; omega

theorem deficit (n : Nat) : 6 * total (missing n) (2*n) = n*(n+1)*(4*n+5) := by
  have short (m : Nat) : total (missing m) (2*m) = total (missing m) m := by
    apply extend _ (by omega)
    intro i hi
    unfold missing
    rw [congr_total (g := fun _ => 0) (fun d _ => by omega),sum_const,Nat.zero_mul]
  rw [short]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [head,exact_row (by omega : 0 ≤ n+1)]
    have h : total (fun i => missing (n+1) (i+1)) n = total (missing n) n := by
      apply congr_total
      intro i hi
      rw [exact_row (by omega : i+1 ≤ n+1),exact_row (by omega : i ≤ n),Nat.add_sub_add_right]
    rw [h,Nat.sub_zero]
    grind

theorem typeI_grid (n : Nat) : 6*first n + 5*n = 20*n*n*n + 3*n*n := by
  have a := complement n
  have b := deficit n
  grind

theorem typeII_grid (n : Nat) : 2*second n = n*(n+1)*(2*n+1) := by
  have row (a : Nat) (ha : a < n) :
      total (fun d => 2*n-a-d) (2*n-2*a) = (2*n+1)*(n-a) := by
    have t := triangular (m := 2*n-a) (k := 2*n-2*a) (by omega)
    have b : 2*n-a = n+(n-a) := by omega
    have c : 2*n-2*a = 2*(n-a) := by omega
    rw [b,c] at t ⊢
    clear b c ha
    grind
  rw [second,congr_total (g := fun i => (2*n+1)*(n-i)) row,← mul]
  have t := triangular (m := n) (k := n) (by omega)
  grind

/-- |f/g - p/q| ≤ 1/k eventually, with a nonvanishing denominator. -/
def Tends (f g : Nat → Nat) (p q : Nat) :=
  0 < q ∧ ∀ k : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n →
    0 < g n ∧ k*(q*f n) ≤ k*(p*g n) + q*g n ∧
    k*(p*g n) ≤ k*(q*f n) + q*g n

def cells (n : Nat) := 8*n*n*n

theorem limits : Tends first cells 5 12 ∧ Tends second cells 1 8 ∧
    Tends first second 10 3 := by
  have tail (k n : Nat) (h : 42*k+1 ≤ n) :
      0 < cells n ∧ 0 < second n ∧
      k*(12*first n) ≤ k*(5*cells n) + 12*cells n ∧
      k*(5*cells n) ≤ k*(12*first n) + 12*cells n ∧
      k*(8*second n) ≤ k*(1*cells n) + 8*cells n ∧
      k*(1*cells n) ≤ k*(8*second n) + 8*cells n ∧
      k*(3*first n) ≤ k*(10*second n) + 3*second n ∧
      k*(10*second n) ≤ k*(3*first n) + 3*second n := by
    have pos : 0 < n := by omega
    have hn := Nat.mul_pos pos pos
    have pn := Nat.mul_pos hn pos
    have b := typeII_grid n
    have b' : 2*second n = 2*(n*n*n)+3*(n*n)+n := by grind
    have a := Nat.mul_le_mul_right (n*n) (by omega : 42*k ≤ n)
    have c := Nat.mul_le_mul_left (k*n) (by omega : 1 ≤ n)
    have i : k*(12*first n)+10*(k*n)=k*(5*cells n)+6*(k*n*n) := by
      have t := congrArg (k * ·) (typeI_grid n)
      unfold cells
      grind
    have j : k*(8*second n)=k*(1*cells n)+12*(k*n*n)+4*(k*n) := by
      have t := congrArg (k * ·) b'
      unfold cells
      grind
    have aa : 42*(k*n*n) ≤ n*n*n := by grind
    have cc : k*n ≤ k*n*n := by grind
    have v : cells n = 8*(n*n*n) := by unfold cells; grind
    simp only [Nat.mul_left_comm k] at i j ⊢
    omega
  exact ⟨⟨by decide, fun k => ⟨42*k+1,fun n h => by
    obtain ⟨a,_,b,c,_⟩ := tail k n h; exact ⟨a,b,c⟩⟩⟩,
    ⟨by decide, fun k => ⟨42*k+1,fun n h => by
    obtain ⟨a,_,_,_,b,c,_⟩ := tail k n h; exact ⟨a,b,c⟩⟩⟩,
    ⟨by decide, fun k => ⟨42*k+1,fun n h => by
    obtain ⟨_,a,_,_,_,_,b,c⟩ := tail k n h; exact ⟨a,b,c⟩⟩⟩⟩

#print axioms limits
#print axioms complement
#print axioms deficit
#print axioms typeI_grid
#print axioms typeII_grid
end Egyptian.Volumes
