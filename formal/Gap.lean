import Series

/-! Arithmetic of the limiting coefficient, using Cauchy representatives.
A strict inequality is witnessed by a positive fixed gap on a tail. -/
namespace Egyptian.Enclosures
set_option maxHeartbeats 2000000

theorem approx_cauchy : CauchyQ areaApprox := by
  intro d
  have bound (p : Rat) (a : 0 ≤ (p-1)/(p+1)) (b : (p-1)/(p+1) ≤ 9/10) :
      ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        (↑d : Rat)*(logApprox p m-logApprox p n) ≤ 1/100 := by
    obtain ⟨i,h⟩ := logarithm_cauchy _ a b (100*d)
    refine ⟨i,fun m n hm hn => ?_⟩
    have g := h m n hm hn
    rw [Rat.natCast_mul] at g
    unfold logApprox
    grind
  obtain ⟨a,h₂⟩ := bound 2 (by decide +kernel) (by decide +kernel)
  obtain ⟨b,h₃⟩ := bound 3 (by decide +kernel) (by decide +kernel)
  obtain ⟨c,h₅⟩ := bound 5 (by decide +kernel) (by decide +kernel)
  obtain ⟨e,h₇⟩ := bound 7 (by decide +kernel) (by decide +kernel)
  obtain ⟨f,h₁₃⟩ := bound 13 (by decide +kernel) (by decide +kernel)
  obtain ⟨g,h₁₇⟩ := bound 17 (by decide +kernel) (by decide +kernel)
  obtain ⟨i,h₁₉⟩ := bound 19 (by decide +kernel) (by decide +kernel)
  refine ⟨a+b+c+e+f+g+i,?_⟩
  intro m n hm hn
  have x₂ := h₂ m n (by omega) (by omega)
  have x₃ := h₃ n m (by omega) (by omega)
  have x₅ := h₅ m n (by omega) (by omega)
  have x₇ := h₇ m n (by omega) (by omega)
  have x₁₃ := h₁₃ n m (by omega) (by omega)
  have x₁₇ := h₁₇ n m (by omega) (by omega)
  have x₁₉ := h₁₉ n m (by omega) (by omega)
  simp only [areaApprox, combine]
  grind

def StrictBelow (a b : Nat → Rat) :=
  ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → a m + ε ≤ b n

/-- Real comparison stated on Cauchy representatives, without rounding
a limit or assuming the value of any of the logarithms. -/
theorem coefficient :
    CauchyQ areaApprox ∧ CauchyQ cubic ∧
    StrictBelow (fun _ => 0) cubic ∧
    StrictBelow (fun i => 9*areaApprox i) (fun j => (3976484/1000000)*(7*cubic j)) := by
  refine ⟨approx_cauchy,cubic_cauchy,⟨1,by decide +kernel,2048,?_⟩,
    ⟨1/10000000,by decide +kernel,2048,?_⟩⟩
  · intro m n _ hn
    change (0:Rat) + 1 ≤ cubic n
    exact Rat.le_trans (by decide +kernel) (zeta_floor n hn)
  · intro m n hm hn
    exact separated m n (by omega) hn

#print axioms approx_cauchy
#print axioms coefficient
end Egyptian.Enclosures
