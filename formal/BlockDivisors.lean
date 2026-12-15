import FirstBases
import SieveTail

/-! Count divisors on an entire dyadic interval by switching summation
and grouping the smaller index into dyadic blocks. -/
namespace Egyptian.BlockDivisors
open Egyptian.Intervals Egyptian.FirstBases
set_option maxHeartbeats 1200000

theorem compare {s H : Nat} {f g : Nat → Nat}
    (h : ∀ i, s ≤ i → i < s+H → f i ≤ g i) : S f s H ≤ S g s H := by
  unfold S
  have aux (l : List Nat) (all : ∀ i ∈ l, f i ≤ g i) :
      (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (all i List.mem_cons_self)
        (ih fun x hx => all x (List.mem_cons_of_mem _ hx))
  apply aux
  intro i hi
  rw [List.mem_range'_1] at hi
  exact h i hi.1 hi.2

theorem uniform {s H : Nat} {f : Nat → Nat} (C : Nat)
    (le : ∀ i, s ≤ i → i < s+H → f i ≤ C) : S f s H ≤ H*C := by
  have h := compare (g := fun _ => C) le
  simpa [S,List.map_const',List.sum_replicate_nat] using h

theorem exchange (s H u K : Nat) (w : Nat → Nat → Nat) :
    S (fun i => S (w i) u K) s H =
    S (fun j => S (fun i => w i j) s H) u K := by
  unfold S
  induction List.range' s H with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    induction List.range' u K with
    | nil => rfl
    | cons j r h =>
      simp only [List.map_cons,List.sum_cons]
      omega

theorem harmonic (B n : Nat) : S (fun d => B/d) 1 (2^n) ≤ B*(n+1) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,join]
    have h : S (fun d => B/d) (1+2^n) (2^n) ≤ B :=
      Nat.le_trans (uniform (B/2^n) fun d hd _ => Nat.div_le_div_left (by omega)
        (by exact Nat.pow_pos (by decide))) (Nat.mul_div_le _ _)
    rw [Nat.mul_succ B (n+1)]
    exact Nat.add_le_add ih h

def tau (t : Nat) := (dvs t).length

theorem dyadic {F q : Nat} (pf : 0 < F) (h : 2*F ≤ 2^q) :
    S tau F F ≤ 2*F*(q+1) := by
  let w := fun t d : Nat => if decide (d ∣ t) then 1 else 0
  have a : S tau F F ≤ S (fun t => S (w t) 1 (2^q)) F F := by
    apply compare
    intro t ht lt
    unfold w
    rw [← count_eq]
    apply (dnd _).length_le_of_subset
    intro d hd
    have dt := (dv (Nat.lt_of_lt_of_le pf ht)).mp hd
    have p := Nat.pos_of_dvd_of_pos dt (by omega)
    have le := Nat.le_of_dvd (by omega) dt
    simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    exact ⟨⟨p,by omega⟩,dt⟩
  rw [exchange] at a
  refine Nat.le_trans a (Nat.le_trans (compare ?_) (harmonic (2*F) q))
  intro d hd _
  unfold w
  rw [← count_eq]
  have nd : ((List.range' F F).filter (fun t => decide (d ∣ t))).Nodup :=
    (List.nodup_range' 1).filter _
  have sub : (List.range' F F).filter (fun t => decide (d ∣ t)) ⊆
      SieveTail.mults (2*F) d := by
    intro t ht
    simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq] at ht
    exact (SieveTail.mults_spec hd).mpr ⟨by omega,by omega,ht.2⟩
  simpa only [count,SieveTail.mults,List.length_map,List.length_range] using
    nd.length_le_of_subset sub

#print axioms compare
#print axioms uniform
#print axioms exchange
#print axioms harmonic
#print axioms dyadic
end Egyptian.BlockDivisors
