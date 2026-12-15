import TypeI

/-! Duplicate-free finite sums. No use of an assumed finiteness result. -/
namespace Egyptian.Finite
variable {A B : Type}

def cross (xs : List A) (ys : A → List B) :=
  xs.flatMap fun x => (ys x).map fun y => (x,y)

@[simp] theorem mem_cross {xs : List A} {ys : A → List B} {x : A} {y : B} :
    (x,y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys x := by
  simp [cross]

theorem ndmap {xs : List A} {f : A → B} (hx : xs.Nodup)
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb ne h => ne (hf a ha b hb h)) hx

theorem ndcross {xs : List A} {ys : A → List B} (hx : xs.Nodup)
    (hy : ∀ x, (ys x).Nodup) : (cross xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact ndmap (hy a) (by intros; simp_all)
  · apply List.Pairwise.imp _ hx
    intro a b h u hu v hv eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact h (congrArg Prod.fst eq)

def pos (N : Nat) := (List.range (N+1)).filter (fun i => decide (0 < i))

@[simp] theorem mem_pos {i N : Nat} : i ∈ pos N ↔ 0 < i ∧ i ≤ N := by
  simp [pos]; omega

theorem ndpos (N : Nat) : (pos N).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem eq_len {u v : List A} (hu : u.Nodup) (hv : v.Nodup)
    (h : ∀ a, a ∈ u ↔ a ∈ v) : u.length = v.length :=
  ((List.perm_ext_iff_of_nodup hu hv).mpr h).length_eq

theorem mono_sum {xs : List A} {f g : A → Nat}
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Each tag contributes exactly as many rows as its fibre. -/
theorem cross_sum (xs : List A) (ys : A → List B) :
    (cross xs ys).length = (xs.map fun x => (ys x).length).sum := by
  simp [cross,List.length_flatMap]

def flip (t : Triple) : Triple := ⟨t.x,t.z,t.y⟩
@[simp] theorem flip_flip (t : Triple) : flip (flip t) = t := rfl

/-- Recover both orders, adding a second row only for a strict inequality. -/
def both (rows : List (Nat × Triple)) :=
  rows ++ ((rows.filter fun r => decide (r.2.y < r.2.z)).map fun r => (r.1,flip r.2))

theorem mem_both {rows : List (Nat × Triple)} {n : Nat} {t : Triple} :
    (n,t) ∈ both rows ↔ (n,t) ∈ rows ∨ (n,flip t) ∈ rows ∧ t.z < t.y := by
  simp only [both, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨⟨k,u⟩,⟨hu,ht⟩,eq⟩)
    · exact .inl h
    · change (k,flip u) = (n,t) at eq
      cases eq
      exact .inr ⟨hu,ht⟩
  · rintro (h | ⟨h,lt⟩)
    · exact .inl h
    · exact .inr ⟨(n,flip t),⟨h,lt⟩,rfl⟩

theorem both_nd {rows : List (Nat × Triple)} (nd : rows.Nodup)
    (ord : ∀ r ∈ rows, r.2.y ≤ r.2.z) : (both rows).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd,ndmap (nd.sublist List.filter_sublist) ?_,?_⟩
  · rintro ⟨k,s⟩ _ ⟨l,t⟩ _ e
    cases Prod.mk.inj e with
    | intro h g =>
      exact Prod.ext h (congrArg flip g)
  · rintro r hr u hu eq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    subst r
    exact Nat.not_le_of_gt (of_decide_eq_true (List.mem_filter.mp hs).2) (ord _ hr)

def weight (t : Triple) := 1 + (if t.y < t.z then 1 else 0 : Nat)

theorem both_len (rows : List (Nat × Triple)) :
    (both rows).length = (rows.map fun r => weight r.2).sum := by
  simp only [both,List.length_append,List.length_map]
  induction rows with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a.2.y < a.2.z <;>
      simp [h, weight] at * <;> omega

/-- Trial division here gives a computable specification, not a cost claim. -/
def prime (p : Nat) : Bool :=
  decide (1 < p) && (pos p).all (fun k => decide (k ∣ p → k = 1 ∨ k = p))

theorem prime_spec (p : Nat) : prime p = true ↔
    1 < p ∧ ∀ k : Nat, k ∣ p → k = 1 ∨ k = p := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_pos]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun k hk => h k ⟨?_,Nat.le_of_dvd (by omega) hk⟩ hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ => omega
  · exact fun ⟨hp,h⟩ => ⟨hp,fun k _ => h k⟩

def domain (X : Nat) (accept : Nat → Bool) := (pos X).filter accept

@[simp] theorem mem_domain {X n : Nat} {accept : Nat → Bool} :
    n ∈ domain X accept ↔ (0 < n ∧ n ≤ X) ∧ accept n = true := by
  simp [domain]

theorem nd_domain (X : Nat) (accept : Nat → Bool) : (domain X accept).Nodup :=
  (ndpos X).sublist List.filter_sublist

#print axioms prime_spec
#print axioms both_nd
#print axioms both_len
end Egyptian.Finite
