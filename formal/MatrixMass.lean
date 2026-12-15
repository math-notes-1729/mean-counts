import MatrixLists

/-! The phase-free bound and its exact squared sum over all l^5 classes.
This is the rational mass obtained by replacing every phase by 1. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Primitive)
set_option maxHeartbeats 1800000

variable {l n : Nat} [NeZero l] [NeZero n]

def phaseFree (M₀ : Mat l) (v : Col n) : Rat :=
  ↑(old M₀ v).length / ↑(l^2*(l*n)^3)

def squared (l : Nat) [NeZero l] (v : Col n) : Rat :=
  ((matrices l).map fun M₀ =>
    ((columns l).map fun _ => (phaseFree M₀ v)^2).sum).sum

private theorem clear {b : Nat} {u : Rat} {a : Nat} (hb : 0 < b)
    (e : u * ↑b = ↑a) : u = (↑a:Rat)/↑b := by
  have p : 0 < (↑b:Rat) := Rat.natCast_lt_natCast.mpr hb
  have d := Rat.div_mul_cancel (a := (↑a:Rat)) (Rat.ne_of_gt p)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind

private theorem ratio (l n g : Nat) [NeZero l] [NeZero n] :
    (↑(n*g^2):Rat) / ↑(l^2*(l*n)^3) = ↑(g^2)/↑(l^5*n^2) := by
  have a := Nat.pos_of_neZero l
  have b := Nat.pos_of_neZero n
  symm
  apply clear (Nat.mul_pos (Nat.pow_pos a) (Nat.pow_pos (Nat.mul_pos a b)))
  have p : 0 < (↑(l^5*n^2):Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.mul_pos (Nat.pow_pos a) (Nat.pow_pos b))
  rw [show l^2*(l*n)^3 = l^5*n^2*n by grind,Rat.natCast_mul (l^5*n^2),
    ← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.natCast_mul,Rat.mul_comm]

theorem phase_free {v : Col n} (hv : Primitive v) (M₀ : Mat l) :
    phaseFree M₀ v =
      if admissible M₀ v then (↑((Nat.gcd l n)^2):Rat)/↑(l^5*n^2) else 0 := by
  unfold phaseFree
  rw [old_length hv]
  split
  · exact ratio _ _ _
  · simp only [Rat.natCast_ofNat,Rat.div_def,Rat.zero_mul]

private theorem constant {α : Type} (s : List α) (u : Rat) :
    (s.map fun _ => u).sum = ↑s.length*u := by
  induction s with
  | nil => simp [Rat.zero_mul]
  | cons x s ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    grind

private theorem indicated {α : Type} (s : List α) (p : α → Prop) [DecidablePred p]
    (u : Rat) :
    (s.map fun x => if p x then u else 0).sum =
      ↑(s.filter fun x => decide (p x)).length*u := by
  induction s with
  | nil => simp [Rat.zero_mul]
  | cons x s ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,decide_eq_true_eq]
    by_cases h : p x
    · rw [ite_eq_left h,ite_eq_left h,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
      grind
    · rw [ite_eq_right h,ite_eq_right h,Rat.zero_add]

theorem classes_exact (l : Nat) [NeZero l] {v : Col n} (hv : Primitive v) :
    (classes l v).length * (Nat.gcd l n)^2 = l^3 := by
  rw [classes_length _ hv]
  apply Nat.div_mul_cancel
  have d := Nat.gcd_dvd_left l n
  rw [Nat.pow_succ l 2,Nat.pow_two,Nat.pow_two]
  exact Nat.dvd_trans (Nat.mul_dvd_mul d d) (Nat.dvd_mul_right _ _)

private theorem box_ratio {l n g j : Nat} [NeZero l] [NeZero n]
    (e : j*g^2 = l^3) :
    (↑j:Rat)*(↑(l^2)*((↑(g^2):Rat)/↑(l^5*n^2))^2) = ↑(g^2)/↑(l^5*n^4) := by
  have a := Nat.pos_of_neZero l
  have b := Nat.pos_of_neZero n
  have p : 0 < (↑(l^5*n^2):Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.mul_pos (Nat.pow_pos a) (Nat.pow_pos b))
  have c := congrArg (fun t : Nat => (↑t:Rat)) (show j*l^2*g^2=l^5 by
    rw [show j*l^2*g^2=j*g^2*l^2 by grind,e];grind)
  let U : Rat := ↑(g^2)/↑(l^5*n^2)
  have z : U * ↑(l^5*n^2) = (↑(g^2):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have h : (↑j:Rat)*↑(l^2)*U*↑(n^2)=1 := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ p
    all_goals
      rw [Rat.one_mul,show (↑j:Rat)*↑(l^2)*U*↑(n^2)*↑(l^5*n^2) =
        ↑(j*l^2)*(U*↑(l^5*n^2))*↑(n^2) by rw [Rat.natCast_mul j];grind,z,
        ← Rat.natCast_mul,c,← Rat.natCast_mul]
      exact Rat.le_refl
  apply clear (Nat.mul_pos (Nat.pow_pos a) (Nat.pow_pos b))
  rw [show l^5*n^4 = l^5*n^2*n^2 by grind,Rat.natCast_mul (l^5*n^2)]
  change (↑j:Rat)*(↑(l^2)*U^2)*(↑(l^5*n^2)*↑(n^2)) = ↑(g^2)
  calc
    _ = (↑j*↑(l^2)*U*↑(n^2))*(U*↑(l^5*n^2)) := by grind
    _ = _ := by rw [h,z,Rat.one_mul]

theorem squared_sum (l : Nat) [NeZero l] {v : Col n} (hv : Primitive v) :
    squared l v = (↑((Nat.gcd l n)^2):Rat)/↑(l^5*n^4) := by
  let u : Rat := ↑((Nat.gcd l n)^2)/↑(l^5*n^2)
  have e : (fun M₀ : Mat l => ((columns l).map fun _ => (phaseFree M₀ v)^2).sum) =
      (fun M₀ => if admissible M₀ v then (↑(l^2):Rat)*u^2 else 0) := by
    funext M
    rw [constant,columns_length,phase_free hv]
    split
    · rfl
    · grind
  unfold squared
  rw [e,indicated]
  exact box_ratio (classes_exact l hv)

#print axioms phase_free
#print axioms classes_exact
#print axioms squared_sum
end Egyptian.MatrixCentre
