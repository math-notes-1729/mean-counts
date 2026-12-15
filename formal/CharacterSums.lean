import Std

/-! Finite additive characters with values in an arbitrary field.
Only their order and addition law are required. -/
namespace Egyptian.Character
open Lean.Grind
set_option maxHeartbeats 1800000
variable {R : Type} [Field R] {n d : Nat}

structure Exact (n : Nat) (χ : Nat → R) : Prop where
  add : ∀ i j, χ (i+j) = χ i * χ j
  unit : ∀ i, χ i = 1 ↔ n ∣ i

def sum (s : List Nat) (f : Nat → R) := (s.map f).sum
def line (m : Nat) (f : Nat → R) := sum (List.range m) f

@[simp] theorem nil (f : Nat → R) : sum [] f = 0 := rfl
@[simp] theorem cons (i : Nat) (s : List Nat) (f : Nat → R) :
    sum (i::s) f = f i + sum s f := by simp [sum]

theorem same {s : List Nat} {f g : Nat → R} (h : ∀ i ∈ s, f i=g i) :
    sum s f = sum s g := congrArg List.sum (List.map_inj_left.mpr h)

theorem append (s t : List Nat) (f : Nat → R) : sum (s++t) f = sum s f + sum t f := by
  induction s with
  | nil => simp only [List.nil_append,nil];grind
  | cons i l ih => rw [List.cons_append,cons,ih,cons];grind

theorem perm {s t : List Nat} (h : s.Perm t) (f : Nat → R) : sum s f = sum t f := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [cons,cons,ih]
  | swap => simp only [cons];grind
  | trans _ _ ih jh => exact ih.trans jh

theorem add (s : List Nat) (f g : Nat → R) :
    sum s (fun i => f i + g i) = sum s f + sum s g := by
  induction s with
  | nil => simp only [nil];grind
  | cons i l ih => rw [cons,ih,cons,cons];grind

theorem scale (s : List Nat) (c : R) (f : Nat → R) :
    sum s (fun i => c*f i) = c*sum s f := by
  induction s with
  | nil => simp only [nil];grind
  | cons i l ih => rw [cons,ih,cons];grind

theorem zero (s : List Nat) : sum s (fun _ => (0:R)) = 0 := by
  induction s with
  | nil => rfl
  | cons i l ih => rw [cons,ih];grind

theorem swap (s t : List Nat) (f : Nat → Nat → R) :
    sum s (fun i => sum t (f i)) = sum t (fun j => sum s (fun i => f i j)) := by
  induction s with
  | nil => simp only [nil,zero]
  | cons i l ih => simp only [cons,ih,add]

theorem step (m : Nat) (f : Nat → R) : line (m+1) f = line m f + f m := by
  unfold line
  rw [List.range_succ,append,cons,nil]
  grind

theorem geometric {χ : Nat → R} (h : Exact n χ) (c m : Nat) (u : n ∣ c*m)
    (b : ¬n ∣ c) : line m (fun x => χ (c*x)) = 0 := by
  have e (a : Nat) :
      (χ c-1)*line a (fun x => χ (c*x)) = χ (c*a) - 1 := by
    induction a with
    | zero =>
      have z := (h.unit 0).mpr (Nat.dvd_zero _)
      rw [Nat.mul_zero,show line 0 (fun x => χ (c*x)) = 0 by rfl]
      grind
    | succ a ih =>
      rw [step,Nat.mul_succ,h.add]
      grind
  have g := e m
  rw [(h.unit _).mpr u] at g
  have v : χ c ≠ 1 := fun a => b ((h.unit _).mp a)
  grind

#print axioms swap
#print axioms geometric
end Egyptian.Character
