import Std

namespace Egyptian.CubeInterval
set_option autoImplicit false
set_option maxHeartbeats 1900000

structure Span where
  lo : Rat
  hi : Rat

def width (I : Span) : Rat := if I.lo ≤ I.hi then I.hi-I.lo else 0
def flag (I : Span) (x : Rat) : Rat := if I.lo ≤ x ∧ x < I.hi then 1 else 0
def midpt (I : Span) (t : Rat) := I.lo < t ∧ t < I.hi
def lower (I J : Span) := if I.lo ≤ J.lo then J.lo else I.lo
def upper (I J : Span) := if I.hi ≤ J.hi then I.hi else J.hi
def meet (I J : Span) : Rat := width ⟨lower I J,upper I J⟩

theorem nonneg (I J : Span) : 0 ≤ meet I J := by
  unfold meet width;split <;> grind

theorem split_at (I : Span) {a b t : Rat} (p : a ≤ t) (q : t ≤ b) :
    meet I ⟨a,b⟩ = meet I ⟨a,t⟩ + meet I ⟨t,b⟩ := by
  simp only [meet,width,lower,upper];grind

theorem constant (I J : Span) (a : ¬ midpt J I.lo) (b : ¬ midpt J I.hi) :
    meet I J = flag I J.lo * width J := by
  unfold midpt at *
  simp only [meet,width,lower,upper,flag];grind

theorem contained {I J : Span} (p : I.lo ≤ J.lo) (q : J.hi ≤ I.hi) :
    meet I J = width J := by
  simp only [meet,width,lower,upper];grind

theorem witness {I J : Span} (p : meet I J ≠ 0) :
    (I.lo ≤ lower I J ∧ lower I J < I.hi) ∧
    (J.lo ≤ lower I J ∧ lower I J < J.hi) := by
  simp only [meet,width,lower,upper] at *
  grind

variable {α : Type}
def sum (xs : List α) (f : α → Rat) := (xs.map f).sum

theorem congr {xs : List α} {f g : α → Rat} (h : ∀ x ∈ xs, f x=g x) :
    sum xs f = sum xs g := by unfold sum;rw [List.map_inj_left.mpr h]

theorem sum_add (xs : List α) (f g : α → Rat) :
    sum xs (fun x => f x+g x) = sum xs f + sum xs g := by
  unfold sum
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];grind

theorem sum_mul (xs : List α) (f : α → Rat) (c : Rat) :
    sum xs (fun x => f x*c) = sum xs f * c := by
  unfold sum
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];grind

theorem lift (xs : List α) (I : α → Span) (g : α → Rat) (D : Span) (b : Rat)
    (p : ∀ t, sum xs (fun x => g x*flag (I x) t) = b*flag D t) (J : Span) :
    sum xs (fun x => g x*meet (I x) J) = b*meet D J := by
  let endpt := fun t => t=D.lo ∨ t=D.hi ∨ ∃ x ∈ xs, t=(I x).lo ∨ t=(I x).hi
  let E := D.lo::D.hi::(xs.map (fun x => (I x).lo) ++ xs.map (fun x => (I x).hi))
  have cover : ∀ t, endpt t → midpt J t → t ∈ E := by
    intro t h _
    simp only [E,List.mem_cons,List.mem_append,List.mem_map]
    rcases h with u|u|⟨x,hx,u|u⟩
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr (.inl ⟨x,hx,u.symm⟩))
    · exact .inr (.inr (.inr ⟨x,hx,u.symm⟩))
  have base (Q : Span) (no : ∀ t, endpt t → ¬ midpt Q t) :
      sum xs (fun x => g x*meet (I x) Q) = b*meet D Q := by
    have k (x) (hx : x ∈ xs) : g x*meet (I x) Q = g x*flag (I x) Q.lo*width Q := by
      rw [constant _ _ (no _ (.inr (.inr ⟨x,hx,.inl rfl⟩)))
          (no _ (.inr (.inr ⟨x,hx,.inr rfl⟩))),Rat.mul_assoc]
    rw [congr k,sum_mul,p,constant D Q (no _ (.inl rfl)) (no _ (.inr (.inl rfl))),Rat.mul_assoc]
  clear_value E
  induction E generalizing J with
  | nil => exact base J fun t h u => List.not_mem_nil (cover t h u)
  | cons t es ih =>
    by_cases h : midpt J t
    · have left : ∀ v, endpt v → midpt ⟨J.lo,t⟩ v → v ∈ es := by
        intro v a c
        unfold midpt at *
        exact (List.mem_cons.mp (cover v a (by grind))).resolve_left (by grind)
      have right : ∀ v, endpt v → midpt ⟨t,J.hi⟩ v → v ∈ es := by
        intro v a c
        unfold midpt at *
        exact (List.mem_cons.mp (cover v a (by grind))).resolve_left (by grind)
      have a := Rat.le_of_lt h.1
      have b' := Rat.le_of_lt h.2
      simp only [split_at _ a b',Rat.mul_add,sum_add,ih _ left,ih _ right]
    · exact ih J fun v a c => (List.mem_cons.mp (cover v a c)).resolve_left (by intro e;subst v;contradiction)

#print axioms split_at
#print axioms constant
#print axioms lift
end Egyptian.CubeInterval
