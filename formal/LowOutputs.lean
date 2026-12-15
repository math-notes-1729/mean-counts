import LowResidues

/-! Count signed primitive outputs with no dependence on the aspect
ratio. Only four primitive vectors can lie on the two axes. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.Orbit (Vec vec_eq)
set_option maxHeartbeats 2000000

private def index (x : Int) : Nat :=
  if x < 0 then 2*x.natAbs-1 else 2*x.natAbs-2

private theorem index_lt {x : Int} {a : Nat} (p : x ≠ 0) (b : x.natAbs ≤ a) :
    index x < 2*a := by unfold index;split <;> omega

private theorem index_inj {x y : Int} (p : x ≠ 0) (q : y ≠ 0) (e : index x = index y) :
    x = y := by unfold index at e;split at e <;> split at e <;> omega

private def code (a : Nat) (u : Vec Int) : Nat :=
  if u.i = 0 then index u.j else if u.j = 0 then 2+index u.i
  else 4+(index u.i+(2*a)*index u.j)

private theorem x_axis {u : Vec Int} (p : Prim u) (e : u.i = 0) :
    u.j ≠ 0 ∧ index u.j < 2 := by
  have h := p.gcd_eq_one
  rw [e,Int.natAbs_zero,Nat.gcd_zero_left] at h
  exact ⟨by omega,index_lt (by omega) (Nat.le_of_eq h)⟩

private theorem y_axis {u : Vec Int} (p : Prim u) (e : u.j = 0) :
    u.i ≠ 0 ∧ index u.i < 2 := by
  have h := p.gcd_eq_one
  rw [e,Int.natAbs_zero,Nat.gcd_zero_right] at h
  exact ⟨by omega,index_lt (by omega) (Nat.le_of_eq h)⟩

private theorem code_lt {a b : Nat} {u : Vec Int} (p : Prim u)
    (h : u.i.natAbs ≤ a) (k : u.j.natAbs ≤ b) : code a u < 4+4*(a*b) := by
  unfold code
  split
  next e => have := x_axis p e;omega
  next ne =>
    split
    next e => have := y_axis p e;omega
    next nf =>
      have w := index_lt ne h
      have r := Nat.mul_le_mul_left (2*a) (index_lt nf k)
      rw [Nat.mul_succ,show 2*a*(2*b) = 4*(a*b) by grind] at r
      omega

private theorem mixed_inj {a i j r s : Nat} (h : i < a) (k : j < a)
    (e : i+a*r = j+a*s) : i = j ∧ r = s := by
  have t := congrArg (fun z => z % a) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k] at t
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

private theorem code_inj {a : Nat} {u v : Vec Int} (p : Prim u) (q : Prim v)
    (h : u.i.natAbs ≤ a) (k : v.i.natAbs ≤ a) (e : code a u = code a v) : u = v := by
  unfold code at e
  by_cases x : u.i = 0
  · obtain ⟨nu,t⟩ := x_axis p x
    rw [ite_eq_left x] at e
    split at e
    next y => exact vec_eq (x.trans y.symm) (index_inj nu (x_axis q y).1 e)
    next => split at e <;> omega
  rw [ite_eq_right x] at e
  by_cases y : v.i = 0
  · have := x_axis q y
    rw [ite_eq_left y] at e
    split at e <;> omega
  rw [ite_eq_right y] at e
  split at e
  next s =>
    have := y_axis p s
    split at e
    next t => exact vec_eq (index_inj x y (Nat.add_left_cancel e)) (s.trans t.symm)
    next => omega
  next s =>
    split at e
    next t => have := y_axis q t;omega
    next t =>
      have r := mixed_inj (index_lt x h) (index_lt y k) (Nat.add_left_cancel e)
      exact vec_eq (index_inj x y r.1) (index_inj s t r.2)

theorem box_count (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    {a b : Nat} (h : ∀ u ∈ s, u.i.natAbs ≤ a) (k : ∀ u ∈ s, u.j.natAbs ≤ b) :
    s.length ≤ 4+4*(a*b) := by
  have w := Finite.ndmap (f:=code a) nd (fun u hu v hv =>
    code_inj (p u hu) (p v hv) (h u hu) (h v hv))
  have t : s.map (code a) ⊆ List.range (4+4*(a*b)) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (code_lt (p u hu) (h u hu) (k u hu))
  have r := w.length_le_of_subset t
  rwa [List.length_map,List.length_range] at r

private theorem maximum {α : Type} {s : List α} (f : α → Nat) (ne : s ≠ []) :
    ∃ u ∈ s, ∀ v ∈ s, f v ≤ f u := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    by_cases e : s = []
    · subst s;exact ⟨x,List.mem_cons_self,fun v hv => by simp at hv;rw [hv];exact Nat.le_refl _⟩
    obtain ⟨y,hy,w⟩ := ih e
    by_cases b : f x ≤ f y
    · refine ⟨y,List.mem_cons_of_mem _ hy,fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl|h
      · exact b
      · exact w _ h
    · refine ⟨x,List.mem_cons_self,fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_trans (w _ h) (by omega)

/-- Pairwise support is enough, including for a very thin rectangle. -/
theorem output_count (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    {V : Rat} (pos : 0 ≤ V)
    (rect : ∀ u ∈ s, ∀ v ∈ s, (↑u.i.natAbs:Rat) * ↑v.j.natAbs ≤ V) :
    (↑s.length:Rat) ≤ 4+4*V := by
  by_cases e : s = []
  · subst s;simp only [List.length_nil];grind
  obtain ⟨u,hu,h⟩ := maximum (fun z => z.i.natAbs) e
  obtain ⟨v,hv,k⟩ := maximum (fun z => z.j.natAbs) e
  have a := Rat.natCast_le_natCast.mpr (box_count s nd p h k)
  have b := rect u hu v hv
  simp only [Rat.natCast_add,Rat.natCast_mul] at a
  grind

#print axioms box_count
#print axioms output_count
end Egyptian.Low
