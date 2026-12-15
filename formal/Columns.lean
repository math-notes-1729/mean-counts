import Partition
import FiniteMoment

/-! The Cauchy step of Section 5 on actual columns. A column fixes
(a,D,f), leaving c as the variable in the prime progression. -/
namespace Egyptian.Columns
open Egyptian.Finite Egyptian.Boxes Egyptian.Partition Egyptian.Dyadic
set_option maxHeartbeats 1600000

abbrev Col := Nat × Nat × Nat
def project (k : Key) : Col := (k.1,k.2.1,k.2.2.1)
def unique : List Col → List Col
  | [] => []
  | t::ts => if t ∈ unique ts then unique ts else t::unique ts

theorem unique_spec (l : List Col) :
    (unique l).Nodup ∧ ∀ x, x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons t l ih =>
    rw [unique]
    split
    · rename_i h
      refine ⟨ih.1,?_⟩
      intro x
      rw [List.mem_cons]
      exact ⟨fun m => .inr ((ih.2 x).mp m),
        fun m => m.elim (by rintro rfl; exact h) ((ih.2 _).mpr)⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,fun x => by rw [List.mem_cons,List.mem_cons,ih.2]⟩

def colList (xs : List Key) := unique (xs.map project)
def height (xs : List Key) (q : Col) := ((xs.map project).count q)
def sum (xs : List Col) (f : Col → Nat) := (xs.map f).sum

private theorem sum_of_counts {l r : List Col} (nd : l.Nodup) (sub : r ⊆ l) :
    sum l (fun x => r.count x) = r.length := by
  induction r with
  | nil =>
    clear sub
    induction l with
    | nil => rfl
    | cons a l ih =>
      have := ih (List.nodup_cons.mp nd).2
      unfold sum at *
      rw [List.map_cons,List.sum_cons,this]; rfl
  | cons x xs ih =>
    have mem : x ∈ l := sub (by simp)
    have h : xs ⊆ l := fun _ ha => sub (List.mem_cons_of_mem _ ha)
    have eq := ih h
    have add : ∀ v : List Col, sum v (fun a => (x::xs).count a) =
        sum v (fun a => xs.count a) + v.count x := by
      intro v
      induction v with
      | nil => rfl
      | cons y v s =>
        unfold sum at *
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,s,
          List.count_cons,List.count_cons]
        by_cases b : x=y
        · subst y; simp; omega
        · simp [b,Ne.symm b]; omega
    rw [add,eq,List.length_cons]
    have one : l.count x = 1 := by
      clear sub h ih eq
      induction l with
      | nil => contradiction
      | cons a t ind =>
        obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
        rw [List.count_cons]
        by_cases he : a=x
        · subst x; rw [List.count_eq_zero_of_not_mem na]; simp
        · have ht := (List.mem_cons.mp mem).resolve_left (Ne.symm he)
          simp [ind nt ht,he]
    rw [one]

theorem height_total (xs : List Key) : sum (colList xs) (height xs) = xs.length := by
  have u := unique_spec (xs.map project)
  exact (sum_of_counts (r := xs.map project) u.1 (fun a h => (u.2 a).mpr h)).trans
    (List.length_map _)

/-- The column multiplicities can be used without rational square roots. -/
theorem cauchy (xs : List Col) (f : Col → Nat) :
    sum xs f * sum xs f ≤ xs.length * sum xs (fun x => f x*f x) :=
  FiniteMoment.cauchy xs f

def phi (q : Nat) := ((pos q).filter (fun i => decide (Nat.Coprime q i))).length
def W (r : Nat) (x : Col) := let q := x.1*x.2.1; 2^r*q / phi q
def strip (X i r : Nat) := select (nearKeys X i) (fun k => cap X (j k)) r

def NearInputs (X i r C : Nat) :=
  let xs := strip X i r
  let l := colList xs
  l.length*2^r ≤ C*X*(r+1) ∧
  sum l (fun q => W r q*W r q) ≤ C*X*2^r*L X ∧
  ∀ q ∈ l, (r+1)*height xs q ≤ C*W r q

private theorem compare_squares (l : List Col) (f g : Col → Nat) (u v : Nat)
    (h : ∀ q ∈ l, u*f q ≤ v*g q) :
    u*u*sum l (fun q => f q*f q) ≤ v*v*sum l (fun q => g q*g q) := by
  induction l with
  | nil => simp [sum]
  | cons x l ih =>
    have a := Nat.mul_self_le_mul_self (h x (by simp))
    have b := ih (fun y hy => h y (by simp [hy]))
    unfold sum at *
    simp only [List.map_cons,List.sum_cons]
    grind

theorem near_bound {X i r C : Nat} (h : NearInputs X i r C) :
    (r+1)*((costs X).near i r*(costs X).near i r) ≤ (C*C*X)*(C*C*X)*L X := by
  let xs := strip X i r
  let l := colList xs
  obtain ⟨n,m,b⟩ := h
  have q := cauchy l (height xs)
  rw [height_total] at q
  have p := compare_squares l (height xs) (W r) (r+1) C b
  have pp := Nat.le_trans p (Nat.mul_le_mul_left (C*C) m)
  have u := Nat.mul_le_mul n pp
  have w := Nat.mul_le_mul_left (2^r*((r+1)*(r+1))) q
  change (r+1)*(xs.length *xs.length) ≤ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := r))
      (Nat.succ_pos r))
  change l.length * 2^r * _ ≤ _ at u
  grind

#print axioms height_total
#print axioms cauchy
#print axioms near_bound
end Egyptian.Columns
