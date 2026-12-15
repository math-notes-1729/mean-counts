import MobiusExpansion

/-! Uniform error for truncating the signed reciprocal-square sum.
The omitted squarefree products are a subset of all positive integers
above the given cutoff. -/
namespace Egyptian.Ramanujan
open Egyptian.Harmonic Egyptian.Selberg Egyptian.FactorTree Egyptian.ClassError
set_option maxHeartbeats 2000000
variable {D N L n : Nat}

noncomputable def partialSum (L D : Nat) := mass 1 D (series L)
noncomputable def onTree (ps : List Nat) (n : Nat) :=
  if n ∈ terms ps then mu n * (recp n * recp n) else 0

theorem interval (ps : List Nat) {k : Nat} (v : Valid ps k) (D : Nat) :
    ∃ m, mass 1 (D+m) (onTree ps) = euler ps := by
  refine ⟨(terms ps).sum,?_⟩
  have sub : terms ps ⊆ List.range' 1 (D+(terms ps).sum) := by
    intro d hd
    have a := FactorTree.pos v hd
    have aux (l : List Nat) (w : d ∈ l) : d ≤ l.sum := by
      induction l with
      | nil => simp at w
      | cons x l ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp w with rfl|u
        · omega
        · have := ih u; omega
    have b := aux _ hd
    exact List.mem_range'_1.mpr ⟨a,by omega⟩
  rw [← expand v,subset_sum (List.nodup_range' 1) (unique v) sub]
  rfl

theorem err (ps : List Nat) (pd : 0 < D) (m : Nat) :
    Near (mass (D+1) m (onTree ps)) 0 (recp D) := by
  have e := ChargeBound.tail pd m
  have t := positive (D+m) (by omega)
  have h (i : Nat) (p : 0 < i) : Near (onTree ps i) 0 (recp i*recp i) := by
    have u := Rat.le_of_lt (positive i p)
    have a := Rat.mul_nonneg u u
    have b := mu_sign i p
    unfold onTree Near
    split
    · rcases b with b|b <;> rw [b] <;> grind
    · grind
  have a : mass (D+1) m (onTree ps) ≤ mass (D+1) m (fun i => recp i*recp i) := by
    apply mass_mono
    intro i hi _
    have b := (h i (by omega)).1
    grind
  have b : (-1)*mass (D+1) m (onTree ps) ≤ mass (D+1) m (fun i => recp i*recp i) := by
    unfold mass
    rw [← Selberg.smul]
    apply mass_mono
    intro i hi _
    have b := (h i (by omega)).2
    grind
  unfold Near
  grind

theorem truncated (L : Nat) (pd : 0 < D) (le : D ≤ N) :
    Near (partialSum L D) (PrimeCut.product L N) (recp D) := by
  obtain ⟨m,u⟩ := interval _ (PrimeCut.valid L N) D
  rw [Harmonic.join,Nat.add_comm 1 D] at u
  have e := err (PrimeCut.primes L N) pd m
  have a : partialSum L D = mass 1 D (onTree (PrimeCut.primes L N)) := by
    apply Selberg.congr
    intro n hn
    rw [List.mem_range'_1] at hn
    exact replace hn.1 (by omega : n ≤ N) L
  unfold Near at *
  unfold PrimeCut.product
  grind

#print axioms interval
#print axioms truncated
end Egyptian.Ramanujan
