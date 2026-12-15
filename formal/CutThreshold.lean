import DyadicCut

/-! Existence of grid representatives for arbitrary increasing endpoint
predicates that agree under refinement. No computability assumption. -/
namespace Egyptian.DyadicCut
set_option maxHeartbeats 2000000
variable {A : Nat}

structure Threshold (A : Nat) where
  right : Nat → Nat → Prop
  low : ∀ j i, right j i → A*2^j ≤ i
  high : ∀ j, right j (2*A*2^j)
  mono : ∀ j i t, i ≤ t → right j i → right j t
  stable : ∀ j i, right (j+1) (2*i) ↔ right j i

theorem least {p : Nat → Prop} {m : Nat} (h : p m) :
    ∃ r, p r ∧ ∀ t, p t → r ≤ t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases u : ∃ i, i < m ∧ p i
    · obtain ⟨i,a,b⟩ := u
      exact ih i a b
    · exact ⟨m,h,fun t v => Nat.le_of_not_lt (fun w => u ⟨t,w,v⟩)⟩

theorem threshold (x : Threshold A) :
    ∃ z : Cut A, ∀ j i, z.grid j ≤ i ↔ x.right j i := by
  have e (j : Nat) := least (x.high j)
  let g := fun j => Classical.choose (e j)
  have h (j : Nat) : x.right j (g j) ∧ ∀ t, x.right j t → g j ≤ t :=
    Classical.choose_spec (e j)
  have v (j : Nat) : g (j+1) ≤ 2*g j ∧ 2*g j ≤ g (j+1)+1 := by
    refine ⟨(h _).2 _ ((x.stable j _).mpr (h j).1),?_⟩
    by_cases u : g j=0
    · omega
    by_cases d : g (j+1) ≤ 2*(g j-1)
    · have a := (x.stable j (g j-1)).mp (x.mono _ _ _ d (h (j+1)).1)
      have := (h j).2 _ a
      omega
    · omega
  refine ⟨⟨g,fun j => x.low j _ (h j).1,fun j => (h j).2 _ (x.high j),v⟩,?_⟩
  exact fun j i => ⟨fun hi => x.mono j _ i hi (h j).1,(h j).2 i⟩

theorem span (x y : Threshold A) (order : ∀ j i, y.right j i → x.right j i) :
    ∃ z : Span A, ∀ j i, (z.left.grid j ≤ i ∧ i < z.right.grid j) ↔
      (x.right j i ∧ ¬ y.right j i) := by
  obtain ⟨u,a⟩ := threshold x
  obtain ⟨v,b⟩ := threshold y
  have h (j : Nat) : u.grid j ≤ v.grid j :=
    (a _ _).mpr (order j _ ((b _ _).mp (Nat.le_refl _)))
  refine ⟨⟨u,v,h⟩,?_⟩
  intro j i
  change u.grid j ≤ i ∧ i < v.grid j ↔ _
  rw [← Nat.not_le,a,b]

#print axioms threshold
#print axioms span
end Egyptian.DyadicCut
