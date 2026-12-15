import CharacterSums
import CriticalPrimitive
import MobiusExpansion

/-! Inclusion-exclusion over the product of the distinct prime divisors.
The coefficients live in the same field as the character. -/
namespace Egyptian.Character
open Lean.Grind Egyptian.FactorTree Egyptian.Ramanujan
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] {ps : List Nat} {p i j n d : Nat}

noncomputable def sign (R : Type) [Field R] (n : Nat) : R :=
  if Selberg.mu n = 1 then 1 else -1

noncomputable def mobius (R : Type) [Field R] (n : Nat) : R :=
  if n ∈ terms (FirstDensity.factors 1 n) then sign R n else 0

theorem step_sign (pr : Finite.prime p = true) (pd : 0 < d) :
    sign R (p*d) = -sign R d := by
  unfold sign
  rw [peel_sign pr]
  rcases Selberg.mu_sign d pd with a|a <;> rw [a] <;>
    simp only [show - (1:Rat) ≠ 1 by decide,show - - (1:Rat) = 1 by decide,
      ite_true,ite_false] <;> grind

theorem cop (v : Valid (p::ps) 1) (u : d ∈ terms ps) : Nat.Coprime p d := by
  obtain ⟨w,pr,_,ne⟩ := in_tail v
  exact (Split.cop pr _).mpr (fun a => ne (prime_in w pr u a))

theorem divides (v : Valid ps 1) (h : Critical.Inside ps n) (u : d ∈ terms ps) :
    d ∣ n := by
  induction ps generalizing d with
  | nil => simp [terms] at u; rw [u];exact Nat.one_dvd _
  | cons p ps ih =>
    have a {d} := ih (d:=d) (in_tail v).1 (fun _ t => h _ (List.mem_cons_of_mem p t))
    rw [terms,List.mem_append,List.mem_map] at u
    rcases u with e|⟨t,ht,rfl⟩
    · exact a e
    · exact (cop v ht).mul_dvd_of_dvd_of_dvd (h p List.mem_cons_self) (a ht)

noncomputable def piece (i j : Nat) (x : R) (d : Nat) :=
  if d ∣ i ∧ d ∣ j then sign R d * x else 0

theorem split_piece (v : Valid (p::ps) 1) (u : d ∈ terms ps) (i j : Nat) (x : R) :
    piece i j x (p*d) = if p ∣ i ∧ p ∣ j then -piece i j x d else 0 := by
  have c := cop v u
  have e (t) : p*d ∣ t ↔ p ∣ t ∧ d ∣ t :=
    ⟨fun a => ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) a,
      Nat.dvd_trans (Nat.dvd_mul_left _ _) a⟩,fun a => c.mul_dvd_of_dvd_of_dvd a.1 a.2⟩
  unfold piece
  simp only [e,step_sign (in_tail v).2.1 (FactorTree.pos (in_tail v).1 u)]
  split <;> split <;> grind

theorem sieve (v : Valid ps 1) (i j : Nat) (x : R) :
    sum (terms ps) (piece i j x) = if Critical.visible ps i j then x else 0 := by
  induction ps with
  | nil =>
    simp only [terms,cons,nil,piece,sign,Selberg.mu,Selberg.extW_one,Nat.one_dvd,
      and_self,ite_true,Critical.visible,List.all_nil]
    grind
  | cons p ps ih =>
    have u := ih (in_tail v).1
    rw [terms,append]
    have e : sum ((terms ps).map (p*·)) (piece i j x) =
        sum (terms ps) (fun d => if p ∣ i ∧ p ∣ j then -piece i j x d else 0) := by
      unfold sum
      rw [List.map_map]
      apply congrArg List.sum
      exact List.map_inj_left.mpr (fun _ h => split_piece v h i j x)
    rw [e,← add]
    have w : Critical.visible (p::ps) i j = true ↔
        ¬(p ∣ i ∧ p ∣ j) ∧ Critical.visible ps i j = true := by
      simp only [Critical.visible,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    by_cases a : p ∣ i ∧ p ∣ j
    · rw [ite_eq_right (fun b => (w.mp b).1 a)]
      refine Eq.trans (same ?_) (zero _)
      intro d _
      rw [ite_eq_left a]
      grind
    · have b : Critical.visible (p::ps) i j = Critical.visible ps i j :=
        Bool.eq_iff_iff.mpr (by rw [w];exact ⟨fun t => t.2,fun t => ⟨a,t⟩⟩)
      rw [b,← u]
      apply same
      intro d _
      rw [ite_eq_right a]
      grind

#print axioms divides
#print axioms sieve
end Egyptian.Character
