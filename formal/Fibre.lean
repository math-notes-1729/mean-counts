import Boxes

/-! Exact reduction of the prime sum with variable numerator to one
weighted label sum. F counts ordered solutions, never parameter tuples. -/
namespace Egyptian.Boxes
open Egyptian.Finite

theorem flip_sol {m n : Nat} {t : Triple} (h : IsI m n t) : IsI m n (flip t) := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := h
  refine ⟨a,b,c,e,d,f,?_,?_⟩
  · change Nat.Coprime n (t.z*t.y)
    rwa [Nat.mul_comm]
  · simp only [Finite.flip]
    rw [Nat.mul_right_comm (m*t.x), Nat.mul_comm t.z, Nat.add_comm t.z]
    exact i

def rows (m X : Nat) (accept : Nat → Bool) := both (oriented m X accept)

theorem rows_nd (m X : Nat) (accept : Nat → Bool) :
    (rows m X accept).Nodup := by
  apply both_nd (oriented_nd m X accept)
  rintro ⟨n,t⟩ h
  exact (mem_oriented.mp h).2.1

theorem mem_rows {m X n : Nat} {accept : Nat → Bool} {t : Triple} :
    (n,t) ∈ rows m X accept ↔ IsI m n t ∧ n ≤ X ∧ accept n = true := by
  rw [rows,mem_both,mem_oriented,mem_oriented]
  constructor
  · rintro (⟨h,_,a,b⟩ | ⟨⟨h,_,a,b⟩,_⟩)
    · exact ⟨h,a,b⟩
    · exact ⟨flip_sol h,a,b⟩
  · rintro ⟨h,a,b⟩
    rcases Nat.lt_or_ge t.z t.y with lt | le
    · exact .inr ⟨⟨flip_sol h,Nat.le_of_lt lt,a,b⟩,lt⟩
    · exact .inl ⟨h,le,a,b⟩

def solutions (m n : Nat) :=
  (rows m n (fun i => decide (i=n))).map Prod.snd

theorem spec {m n : Nat} {t : Triple} : t ∈ solutions m n ↔ IsI m n t := by
  constructor
  · intro h
    obtain ⟨⟨i,u⟩,hr,eq⟩ := List.mem_map.mp h
    obtain ⟨sol,_,ht⟩ := mem_rows.mp hr
    have := of_decide_eq_true ht
    change u = t at eq
    subst i t
    exact sol
  · intro h
    exact List.mem_map.mpr ⟨(n,t),mem_rows.mpr ⟨h, Nat.le_refl n, by simp⟩,rfl⟩

theorem solutions_nd (m n : Nat) : (solutions m n).Nodup := by
  apply ndmap (rows_nd _ _ _)
  rintro ⟨k,s⟩ hs ⟨l,t⟩ ht e
  have a : k=n := of_decide_eq_true (mem_rows.mp hs).2.2
  have b : l=n := of_decide_eq_true (mem_rows.mp ht).2.2
  exact Prod.ext (a.trans b.symm) e

def F (m n : Nat) := (solutions m n).length

/-- Independent characterization by the length of ANY exact enumeration. -/
theorem cardinality (m n : Nat) (l : List Triple) (nd : l.Nodup)
    (exactly : ∀ t, t ∈ l ↔ IsI m n t) : F m n = l.length :=
  eq_len (solutions_nd m n) nd fun t => spec.trans (exactly t).symm

theorem attains (m n : Nat) (hm : 0 < m) : F m n ≤ F 1 n := by
  have nd : ((solutions m n).map (scale m)).Nodup :=
    ndmap (solutions_nd m n) fun _ _ _ _ eq => scale_injective hm eq
  have sub : (solutions m n).map (scale m) ⊆ solutions 1 n := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact spec.mpr (scale_valid (spec.mp hs))
  have := nd.length_le_of_subset sub
  rwa [List.length_map] at this

/-- Ties give one row. Strictly ordered ends give the original and its flip. -/
def labelSum (m X : Nat) (accept : Nat → Bool) :=
  ((keys m X accept).map fun k => weight (row m k).2).sum

theorem sum_formula (m X : Nat) (accept : Nat → Bool) :
    ((domain X accept).map (F m)).sum = labelSum m X accept := by
  have e : (cross (domain X accept) (solutions m)).length =
      (rows m X accept).length := by
    apply eq_len (ndcross (nd_domain _ _) (solutions_nd _)) (rows_nd _ _ _)
    rintro ⟨n,t⟩
    rw [mem_cross,mem_domain,spec,mem_rows]
    exact ⟨fun ⟨⟨⟨_,b⟩,a⟩,h⟩ => ⟨h,b,a⟩,fun ⟨h,b,a⟩ => ⟨⟨⟨h.2.1,b⟩,a⟩,h⟩⟩
  rw [cross_sum,rows,both_len,oriented,List.map_map] at e
  exact e

def primeSum (X : Nat) (choose : Nat → Nat) :=
  ((domain X prime).map (fun p => F (choose p) p)).sum

theorem prime_max (X : Nat) :
    (∀ choose : Nat → Nat, (∀ p ∈ domain X prime, 0 < choose p) →
      primeSum X choose ≤ labelSum 1 X prime) ∧
    primeSum X (fun _ => 1) = labelSum 1 X prime := by
  refine ⟨?_,sum_formula _ _ _⟩
  intro choose hc
  rw [← sum_formula]
  exact mono_sum fun p hp => attains _ p (hc p hp)

theorem four (X : Nat) : primeSum X (fun _ => 4) = labelSum 4 X prime :=
  sum_formula _ _ _

#print axioms spec
#print axioms solutions_nd
#print axioms cardinality
#print axioms attains
#print axioms sum_formula
#print axioms prime_max
#print axioms four
end Egyptian.Boxes
