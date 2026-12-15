import LowCompletion

/-! Sum the completion cost over the entire l^5 table. Compatibility
reduces the cost to at most l^3 nonzero rows for each primitive output. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.Orbit (Vec)
open Egyptian.Critical (magnitude mag)
open Egyptian.Harmonic (recp positive inverse)
set_option maxHeartbeats 2000000
variable {l D N : Nat} [NeZero l] {u : Vec Int} {I B : Rat}

noncomputable def cost (D N : Nat) (u : Vec Int) (I : Rat) (z : Row l) : Rat :=
  (cut D u I z - target N u I z)^2

noncomputable def classCost (l D N : Nat) [NeZero l] (u : Vec Int) (I : Rat) : Rat :=
  ((table l).map (cost D N u I)).sum

noncomputable def totalCost (l D N : Nat) [NeZero l] (s : List (Vec Int))
    (I : Vec Int → Rat) : Rat :=
  (s.map fun u => classCost l D N u (I u)).sum

theorem sum_bound {α : Type} (s : List α) {f : α → Rat} {b : Rat}
    (h : ∀ x ∈ s, f x ≤ b) :
    (s.map f).sum ≤ ↑s.length*b := by
  induction s with
  | nil => simp [Rat.zero_mul]
  | cons a s ih =>
    have p := h a List.mem_cons_self
    have q := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add]
    grind

theorem support_cost (l D N : Nat) [NeZero l] (u : Vec Int) (I : Rat) :
    classCost l D N u I = ((support l u).map (cost D N u I)).sum := by
  unfold classCost support
  induction table l with
  | nil => rfl
  | cons z s ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,decide_eq_true_eq]
    split
    next => rw [List.map_cons,List.sum_cons]
    next h =>
      have zero : cost D N u I z = 0 := by
        unfold fits at h
        unfold cost cut target value mainFactor
        rw [ite_eq_right h]
        grind
      rw [zero,Rat.zero_add]

/-- A cutoff below one has no positive orders. Keep its completion
cost instead of evaluating 1/D at D = 0. -/
theorem all_cuts (ln : l ≤ N) (dn : D ≤ N)
    (bound : magnitude I ≤ B) (u : Vec Int) (z : Row l) :
    ClassError.Near (cut D u I z) (target N u I z)
      (8*B*recp (l^3)*recp (max 1 D)) := by
  by_cases pd : 0 < D
  · rw [Nat.max_eq_right pd]
    exact per_class pd ln dn bound u z
  have pn := Nat.lt_of_lt_of_le (Nat.pos_of_neZero l) ln
  have w : 1 ≤ Critical.zL l N := Critical.positive_zeta (Nat.pos_of_neZero _) pn
  have v : 0 < Critical.zL l N := by grind
  have e := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt v)
  have h : ClassError.Near (Ramanujan.partialSum l 0) (1 / Critical.zL l N) 8 := by
    rw [show Ramanujan.partialSum l 0 = 0 by rfl]
    constructor <;> apply Rat.le_of_mul_le_mul_right _ v <;> rw [Rat.add_mul] <;> grind
  rw [show D = 0 by omega,show max 1 0 = 1 by decide,ClassError.invOne,
    show 8*B*recp (l^3)*1 = B*recp (l^3)*8 by grind]
  exact class_transfer h bound u z

theorem row_bound (ln : l ≤ N) (dn : D ≤ N)
    (bound : magnitude I ≤ B) (u : Vec Int) (z : Row l) :
    cost D N u I z ≤ (8*B*recp (l^3)*recp (max 1 D))^2 := by
  have e := all_cuts ln dn bound u z
  let t := 8*B*recp (l^3)*recp (max 1 D)
  have b : -t ≤ cut D u I z - target N u I z ∧ cut D u I z - target N u I z ≤ t := by
    unfold ClassError.Near at e
    unfold t
    grind
  have a := Critical.sq_bound b Rat.le_refl
  unfold cost t at *
  grind

theorem class_bound (ln : l ≤ N) (dn : D ≤ N)
    (hu : Prim u) (bound : magnitude I ≤ B) :
    classCost l D N u I ≤ 64 * B^2 * recp (l^3) * (recp (max 1 D))^2 := by
  rw [support_cost]
  refine Rat.le_trans (sum_bound (support l u) (fun z _ => row_bound ln dn bound u z)) ?_
  have a := Rat.natCast_le_natCast.mpr (support_le l hu)
  have p : 0 ≤ (8*B*recp (l^3)*recp (max 1 D))^2 := by
    have pd : 0 < max 1 D := by omega
    have b := Rat.le_trans (mag _).1 bound
    have h := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 8 by decide) b)
      (Rat.le_of_lt (positive (l^3) (Nat.pow_pos (Nat.pos_of_neZero l))))) (Rat.le_of_lt (positive _ pd))
    have q := Rat.mul_nonneg h h
    grind
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a p) ?_
  have r := inverse (l^3) (Nat.pow_pos (Nat.pos_of_neZero _))
  rw [show (↑(l^3):Rat) * (8*B*recp (l^3)*recp (max 1 D))^2 =
    (recp (l^3) * ↑(l^3)) * (64 * B^2 * recp (l^3) * (recp (max 1 D))^2) by grind,r,Rat.one_mul]
  exact Rat.le_refl

theorem total_bound (ln : l ≤ N) (dn : D ≤ N)
    (s : List (Vec Int)) (I : Vec Int → Rat)
    (prim : ∀ u ∈ s, Prim u) (bound : ∀ u ∈ s, magnitude (I u) ≤ B) :
    totalCost l D N s I ≤ ↑s.length * (64 * B^2 * recp (l^3) * (recp (max 1 D))^2) :=
  sum_bound s (fun u h => class_bound ln dn (prim u h) (bound u h))

#print axioms sum_bound
#print axioms support_cost
#print axioms all_cuts
#print axioms row_bound
#print axioms class_bound
#print axioms total_bound
end Egyptian.Low
