import Packing
import PeriodicMass

/-! Complete residue sums in one coordinate. Zero is included, also
at modulus one. The summands need only be nonnegative and periodic. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.Selberg
set_option maxHeartbeats 1800000

variable {L p k i j : Nat}
def axis (L : Nat) (f : Nat → Rat) := mass 0 L f

theorem axis_const (L : Nat) (t : Rat) : axis L (fun _ => t) = ↑L*t := by
  induction L with
  | zero => simp [axis,empty]
  | succ L ih =>
    unfold axis at *
    rw [last,ih,Rat.natCast_add]
    grind

theorem axis_congr {f g : Nat → Rat} (h : ∀ i, i < L → f i = g i) :
    axis L f = axis L g := by
  apply Selberg.congr
  intro i hi
  rw [List.mem_range'_1] at hi
  exact h i (by omega)

theorem axis_add (L : Nat) (f g : Nat → Rat) :
    axis L (fun x => f x + g x) = axis L f + axis L g := Selberg.add _ _ _

theorem axis_scale (L : Nat) (u : Rat) (f : Nat → Rat) :
    axis L (fun x => u*f x) = u*axis L f := Selberg.smul _ _ _

theorem periodic_mod {f : Nat → Rat} (h : Periodic L f) (x : Nat) :
    f (x%L) = f x := by
  have g (i : Nat) : f (x%L+L*i) = f (x%L) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,← Nat.add_assoc,h.2,ih]
  have w := g (x/L)
  rw [Nat.mod_add_div] at w
  exact w.symm

theorem unit_order (cop : Nat.Coprime L k) (hi : i < L) (le : j ≤ i)
    (e : k*i%L=k*j%L) : i = j := by
  have d : L ∣ k*(i-j) := by
    rw [Nat.mul_sub]
    have a := Nat.mod_add_div (k*i) L
    have b := Nat.mod_add_div (k*j) L
    rw [← a,← b,e,Nat.add_sub_add_left]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have w := cop.dvd_of_dvd_mul_left d
  by_cases h : 0 < i-j
  · have := Nat.le_of_dvd h w
    omega
  omega

theorem perm (pl : 0 < L) (cop : Nat.Coprime L k) :
    ((List.range' 0 L).map fun i => k*i%L).Perm (List.range' 0 L) := by
  let l := (List.range' 0 L).map fun i => k*i%L
  have n : l.Nodup := by
    apply Finite.ndmap (List.nodup_range' 1)
    intro i h j g e
    rw [List.mem_range'_1] at h g
    rcases Nat.le_total i j with u|u
    · exact (unit_order cop (by omega) u e.symm).symm
    · exact unit_order cop (by omega) u e
  have t : l ⊆ List.range' 0 L := by
    intro i h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [List.mem_range'_1,Nat.mod_lt _ pl]
  apply (List.perm_ext_iff_of_nodup n (List.nodup_range' 1)).mpr
  intro i
  refine ⟨fun h => t h,fun h => ?_⟩
  apply Classical.byContradiction
  intro bad
  have u : (i::l).Nodup := List.nodup_cons.mpr ⟨bad,n⟩
  have a := u.length_le_of_subset (show i::l ⊆ List.range' 0 L by
    intro j w
    rcases List.mem_cons.mp w with rfl|v
    · exact h
    · exact t v)
  simp [l] at a
  omega

theorem unit_axis (pl : 0 < L) (cop : Nat.Coprime L k) {f : Nat → Rat} (v : Periodic L f) :
    axis L (fun i => f (k*i)) = axis L f := by
  have t := same_sum f (perm pl cop)
  unfold S at t
  rw [List.map_map] at t
  refine Eq.trans (axis_congr (g := fun i => f (k*i%L)) (fun i _ => (periodic_mod v (k*i)).symm)) t

theorem axis_dvd (pp : 0 < p) (div : p ∣ L) {f : Nat → Rat} (h : Periodic L f) :
    axis L (fun i => if p ∣ i then f i else 0) =
      recp p * axis L (fun j => f (p*j)) := by
  have e := Nat.mul_div_cancel' div
  let l := (List.range' 0 (L/p)).map (p*·)
  have spec (i) : i ∈ l ↔ i ∈ List.range' 0 L ∧ p ∣ i := by
    simp only [l,List.mem_map,List.mem_range'_1,Nat.zero_add]
    constructor
    · rintro ⟨j,⟨_,hj⟩,rfl⟩
      have t := Nat.mul_lt_mul_of_pos_left hj pp
      rw [e] at t
      exact ⟨⟨Nat.zero_le _,t⟩,Nat.dvd_mul_right _ _⟩
    · rintro ⟨⟨_,hi⟩,j,rfl⟩
      have t : j < L/p := Nat.lt_of_mul_lt_mul_left (by rw [e];exact hi)
      exact ⟨j,⟨Nat.zero_le _,t⟩,rfl⟩
  have nd : l.Nodup := Finite.ndmap (List.nodup_range' 1)
    (fun _ _ _ _ u => Nat.mul_left_cancel pp u)
  have sub : l ⊆ List.range' 0 L := fun _ u => ((spec _).mp u).1
  have a : axis L (fun i => if p ∣ i then f i else 0) = S l f := by
    rw [subset_sum (List.nodup_range' 1) nd sub]
    apply Selberg.congr
    intro i hi
    simp only [spec,hi,true_and]
  have b : Periodic (L/p) (fun j => f (p*j)) := by
    refine ⟨fun _ => h.1 _,fun j => ?_⟩
    simp only [Nat.mul_add,e,h.2]
  have c := repeated b 0 p
  rw [Nat.div_mul_cancel div] at c
  rw [a,axis,c,← Rat.mul_assoc,inverse p pp,Rat.one_mul]
  unfold mass S
  simp only [l,List.map_map,Function.comp_def]

#print axioms axis_dvd
#print axioms axis_const
#print axioms periodic_mod
#print axioms unit_order
#print axioms perm
#print axioms unit_axis
end Egyptian.Critical
