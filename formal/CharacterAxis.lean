import CharacterSums
import Finite

/-! Geometric cancellation over a subgroup of the two-dimensional grid. -/
namespace Egyptian.Character
open Lean.Grind
set_option maxHeartbeats 1900000
variable {R : Type} [Field R] {n d u v : Nat} {χ : Nat → R}

theorem filter (l : List Nat) (P : Nat → Bool) (f : Nat → R) :
    sum l (fun i => if P i then f i else 0) = sum (l.filter P) f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons,ih,List.filter_cons]
    split
    · rw [cons]
    · grind

theorem divisible (pd : 0 < d) (h : d ∣ n) (f : Nat → R) :
    line n (fun i => if d ∣ i then f i else 0) = line (n/d) (fun i => f (d*i)) := by
  let p := fun i => decide (d ∣ i)
  have nd : ((List.range (n/d)).map (d*·)).Nodup :=
    Finite.ndmap List.nodup_range (fun _ _ _ _ e => Nat.mul_left_cancel pd e)
  have eq : ((List.range n).filter p).Perm ((List.range (n/d)).map (d*·)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.sublist List.filter_sublist) nd).mpr
    intro i
    simp only [List.mem_filter,p,List.mem_map,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨h1,j,rfl⟩
      exact ⟨j,Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_div_cancel' h];exact h1),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have t := Nat.mul_lt_mul_of_pos_left hj pd
      rw [Nat.mul_div_cancel' h] at t
      exact ⟨t,Nat.dvd_mul_right _ _⟩
  have a := (filter (List.range n) p f).trans (perm eq f)
  simp only [p,decide_eq_true_eq] at a
  unfold line
  rw [a]
  simp only [sum,List.map_map,Function.comp_def]

def restricted (n d u : Nat) (χ : Nat → R) :=
  line n (fun i => if d ∣ i then χ (u*i) else 0)

theorem single (h : Exact n χ) (pn : 0 < n) (u : Nat) : restricted n n u χ = 1 := by
  unfold restricted
  rw [divisible pn (Nat.dvd_refl _),Nat.div_self pn]
  have z := (h.unit 0).mpr (Nat.dvd_zero _)
  rw [show 1 = 0+1 by rfl,step]
  simp only [line,List.range_zero,nil,Nat.mul_zero,z]
  grind

theorem cancel (h : Exact n χ) (pd : 0 < d) (div : d ∣ n)
    (ne : ¬ n ∣ u*d) : restricted n d u χ = 0 := by
  unfold restricted
  rw [divisible pd div]
  simp only [← Nat.mul_assoc]
  exact geometric h _ _ (by rw [Nat.mul_assoc,Nat.mul_div_cancel' div];exact Nat.dvd_mul_left _ _) ne

theorem pair (h : Exact n χ) (pn : 0 < n) (pr : Nat.Coprime n (Nat.gcd u v))
    (pd : 0 < d) (div : d ∣ n) :
    restricted n d u χ * restricted n d v χ = if n=d then 1 else 0 := by
  by_cases eq : n=d
  · subst d
    rw [single h pn,single h pn,ite_eq_left rfl]
    grind
  rw [ite_eq_right eq]
  by_cases a : n ∣ u*d
  · have b : ¬n ∣ v*d := by
      intro b
      rw [Nat.mul_comm] at a b
      have e := Nat.dvd_gcd a b
      rw [Nat.gcd_mul_left,Nat.mul_comm] at e
      exact eq (Nat.dvd_antisymm (pr.dvd_of_dvd_mul_left e) div)
    rw [cancel h pd div b]
    grind
  · rw [cancel h pd div a]
    grind

#print axioms divisible
#print axioms pair
end Egyptian.Character
