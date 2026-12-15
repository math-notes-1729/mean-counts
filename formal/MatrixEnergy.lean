import MatrixBG
import MatrixMass

/-! A refinement for a fixed centre. Pairing a character with the
opposite phase gives an exact identity over all classes. In the
complex specialization this product is the squared modulus. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Lean.Grind
open Egyptian.Orbit (Primitive Vec vec_eq)
open MeanDensity (Count)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1600000

variable {l n : Nat} [NeZero l] [NeZero n]

omit [NeZero l] in
theorem support_count {g : Nat} (d : g ∣ l) (p : 0 < g) :
    Count (fun x : Col l => divides g x) ((l/g)^2) := by
  have c := Count.residue d p
  rw [Nat.pow_two]
  refine (c.prod c).projection (fun x => (x.i,x.j)) ?_ ?_ ?_
  · intro x e
    exact ⟨Nat.mod_eq_zero_of_dvd e.1,Nat.mod_eq_zero_of_dvd e.2⟩
  · intro x y _ _ e
    exact vec_eq (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rintro ⟨u,v⟩ e
    exact ⟨⟨u,v⟩,⟨Nat.dvd_of_mod_eq_zero e.1,Nat.dvd_of_mod_eq_zero e.2⟩,rfl⟩

section Ring
variable {R : Type} [CommRing R] {k : Col (l*n)} {χ : Fin (l*n) → R}

theorem phase_product (hχ : Character χ) (hv : Primitive (rv n k))
    (M₀ : Mat l) (x : Col l) :
    matrixSum χ k M₀ x * matrixSum (fun a => χ (-a)) k M₀ x =
      if admissible M₀ (rv n k) then
        (if divides (Nat.gcd l n) x then Nat.cast ((n*(Nat.gcd l n)^2)^2) else 0)
      else 0 := by
  by_cases a : admissible M₀ (rv n k)
  · rw [ite_eq_left a]
    by_cases b : divides (Nat.gcd l n) x
    · rw [ite_eq_left b]
      have p := Nat.gcd_pos_of_pos_left n (Nat.pos_of_neZero l)
      have e := new_length n x
      rw [ite_eq_left b] at e
      obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos
        (show 0 < (new n x).length by rw [e]; exact Nat.pow_pos p)
      have fixed (f : Fin (l*n) → R) :
          matrixSum f k M₀ x = Nat.cast (n*(Nat.gcd l n)^2) * f (dual k M₀ w) := by
        unfold matrixSum
        rw [sum_single (f := fun M => f (original k x M)) (s := old M₀ (rv n k))
          (f (dual k M₀ w)) (fun _ h => congrArg f (phase_equal (mem_old.mp h) (mem_new.mp hw))),
          old_length hv,ite_eq_left a]
      have u (j : Fin (l*n)) : χ j * χ (-j) = 1 := by
        rw [← hχ.add,show j + -j = 0 by grind,hχ.one]
      rw [fixed χ,fixed (fun a => χ (-a)),Semiring.natCast_pow]
      have y := u (dual k M₀ w)
      grind
    · rw [ite_eq_right b,cancel_matrix hχ hv b,Semiring.zero_mul]
  · have e := List.eq_nil_of_length_eq_zero ((old_length hv M₀).trans (ite_eq_right a))
    rw [ite_eq_right a,matrixSum,e,List.map_nil,List.sum_nil,Semiring.zero_mul]

private theorem sum_supported {α : Type} (s : List α) (nd : s.Nodup) (full : ∀ a, a ∈ s)
    {p : α → Prop} [DecidablePred p] {j : Nat} (c : Count p j) (z : R) :
    (s.map fun x => if p x then z else 0).sum = Nat.cast j*z := by
  let t := s.filter fun x => decide (p x)
  have ct : Count p t.length := ⟨t,nd.filter _,fun x => by simp [t,full],rfl⟩
  rw [← ct.unique c,← sum_single (s := t) (fun _ => z) z (fun _ _ => rfl)]
  unfold t
  clear ct nd full
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    split
    · rw [List.map_cons,List.sum_cons,ih]
    · rw [ih,Semiring.add_comm,Semiring.add_zero]

private theorem total_count {l n g : Nat} (d : g ∣ l) (e : l^3/g^2*g^2 = l^3) :
    l^3/g^2*((l/g)^2*(n*g^2)^2) = l^5*n^2 := by
  calc
    _ = (l^3/g^2*g^2)*((l/g*g)^2*n^2) := by grind
    _ = _ := by rw [e,Nat.div_mul_cancel d];grind

/-- The sum of the products before division by the two denominators. -/
theorem paired_sum (hχ : Character χ) (hv : Primitive (rv n k)) :
    ((matrices l).map fun M₀ => ((columns l).map fun x =>
      matrixSum χ k M₀ x * matrixSum (fun a => χ (-a)) k M₀ x).sum).sum =
      Nat.cast (l^5*n^2) := by
  let g := Nat.gcd l n
  have d := Nat.gcd_dvd_left l n
  have s := support_count d (Nat.gcd_pos_of_pos_left n (Nat.pos_of_neZero l))
  have inner (M₀ : Mat l) :
      ((columns l).map fun x =>
        matrixSum χ k M₀ x * matrixSum (fun a => χ (-a)) k M₀ x).sum =
      if admissible M₀ (rv n k) then
        Nat.cast ((l/g)^2) * Nat.cast ((n*g^2)^2) else 0 := by
    simp only [phase_product hχ hv]
    by_cases a : admissible M₀ (rv n k)
    · simp only [ite_eq_left a]
      exact sum_supported (columns l) (columns_nd _) mem_columns s _
    · simp only [ite_eq_right a]
      rw [sum_single _ 0 (fun _ _ => rfl),Semiring.mul_zero]
  have e := classes_exact l hv
  rw [classes_length l hv] at e
  simp only [inner]
  rw [sum_supported (matrices l) (matrices_nd _) mem_matrices (admissible_count l hv),
    ← Semiring.natCast_mul, ← Semiring.natCast_mul,total_count d e]

end Ring

section Field
variable {F : Type} [Field F] {k : Col (l*n)} {χ : Fin (l*n) → F}

private theorem sum_factor {α : Type} (s : List α) (f : α → F) (z : F) :
    (s.map fun a => f a * z).sum = (s.map f).sum * z := by
  induction s with
  | nil => rw [List.map_nil,List.map_nil,List.sum_nil,Semiring.zero_mul]
  | cons x s ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Semiring.right_distrib]

def coefficient (χ : Fin (l*n) → F) (k : Col (l*n)) (M₀ : Mat l) (x : Col l) :=
  matrixSum χ k M₀ x / Nat.cast (l^2*(l*n)^3)

private theorem divide_twice (d t : F) : d * ((d*t)⁻¹ * (d*t)⁻¹) = 1 / (d*(t*t)) := by
  rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.inv_mul,Field.inv_mul,Field.inv_mul]
  by_cases h : d = 0
  · rw [h,Field.inv_zero];grind
  · have s := Field.mul_inv_cancel h
    grind

/-- Exact opposite-phase product of the normalized coefficients, at a
single fixed centre. No class average or order average is implicit. -/
theorem coefficient_energy (hχ : Character χ) (hv : Primitive (rv n k)) :
    ((matrices l).map fun M₀ => ((columns l).map fun x =>
      coefficient χ k M₀ x * coefficient (fun a => χ (-a)) k M₀ x).sum).sum =
      1 / Nat.cast (l^5*n^4) := by
  let b : F := Nat.cast (l^2*(l*n)^3)
  have e (M₀ : Mat l) (x : Col l) :
      coefficient χ k M₀ x * coefficient (fun a => χ (-a)) k M₀ x =
      (matrixSum χ k M₀ x * matrixSum (fun a => χ (-a)) k M₀ x) * (b⁻¹*b⁻¹) := by
    simp only [coefficient,Field.div_eq_mul_inv,b]
    grind
  simp only [e,sum_factor,paired_sum hχ hv]
  unfold b
  rw [show l^2*(l*n)^3 = l^5*n^2*n by grind,show l^5*n^4 = l^5*n^2*(n*n) by grind,
    Semiring.natCast_mul (l^5*n^2) n,Semiring.natCast_mul (l^5*n^2) (n*n),
    Semiring.natCast_mul n n]
  exact divide_twice _ _

end Field

#print axioms support_count
#print axioms phase_product
#print axioms paired_sum
#print axioms coefficient_energy
end Egyptian.MatrixCentre
