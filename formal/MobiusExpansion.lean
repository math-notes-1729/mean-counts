import MobiusSupport
import PeriodIITail
import PrimeCut

/-! Finite inclusion and exclusion over all distinct available primes. -/
namespace Egyptian.Ramanujan
open Egyptian.FactorTree Egyptian.FirstDensity Egyptian.Finite
open Egyptian.Harmonic Egyptian.HarmonicClass Egyptian.Selberg
set_option maxHeartbeats 1800000
variable {ps : List Nat} {k p n L D N : Nat}

theorem cutoff_spec (pn : 0 < n) (le : n ≤ N) :
    n ∈ terms (PrimeCut.primes L N) ↔ Nat.Coprime L n ∧ SqFree n := by
  have v := PrimeCut.valid L N
  constructor
  · intro h
    refine ⟨Nat.Coprime.symm ?_,sf v h⟩
    rw [PeriodII.cop_tests pn]
    intro p pr d
    exact (PrimeCut.mem.mp (prime_in v pr h d.1)).2.2 d.2
  · rintro ⟨c,s⟩
    apply support pn s
    intro p pr d
    exact PrimeCut.mem.mpr ⟨Nat.le_trans (Nat.le_of_dvd pn d) le,pr,fun u =>
      (PeriodII.cop_tests pn).mp c.symm p pr ⟨d,u⟩⟩

theorem peel_sign (pr : prime p = true) (n : Nat) :
    mu (p*n) = -mu n := by
  unfold mu
  rw [peel _ p pr]
  grind

theorem expand (v : Valid ps k) :
    S (terms ps) (fun d => mu d * (recp d * recp d)) = euler ps := by
  induction ps with
  | nil =>
    simp [terms,mu,extW_one,ClassError.invOne,show euler [] = 1 by decide +kernel,
      Rat.add_zero]
  | cons p ps ih =>
    obtain ⟨w,pr,_⟩ := in_tail v
    let f := fun d => mu d * (recp d * recp d)
    have x : S ((terms ps).map (p*·)) f = -(recp p*recp p) * S (terms ps) f := by
      rw [← Selberg.smul]
      unfold S
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro d hd
      have pd := FactorTree.pos w hd
      have pp : 0 < p := Nat.le_of_lt (big pr)
      simp only [Function.comp_apply,f,peel_sign pr,recip_mul pp pd]
      grind
    have y : S (terms (p::ps)) f = S (terms ps) f + S ((terms ps).map (p*·)) f := by
      simp only [terms,S,List.map_append,List.sum_append]
    change S (terms (p::ps)) f = _
    have a : S (terms ps) f = euler ps := ih w
    rw [y,x,a,euler_step v]
    grind

noncomputable def series (L n : Nat) :=
  if Nat.Coprime L n then mob n * (recp n * recp n) else 0

theorem replace (pn : 0 < n) (le : n ≤ N) (L : Nat) :
    series L n = if n ∈ terms (PrimeCut.primes L N) then mu n * (recp n * recp n) else 0 := by
  unfold series mob
  by_cases c : Nat.Coprime L n <;> by_cases h : SqFree n <;>
    simp [cutoff_spec pn le,mob_support pn,c,h]

#print axioms cutoff_spec
#print axioms expand
#print axioms replace
end Egyptian.Ramanujan
