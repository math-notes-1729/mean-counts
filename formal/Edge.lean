import Boxes

/-! Uniform finite costs of the exceptional edge and the diagonal.
These estimates apply before the use of any sieve, for any selector. -/
namespace Egyptian.Boxes
open Egyptian.Finite

def edge (k : Key) := decide (k.1*k.1*k.2.1 < 2)
def tie (m : Nat) (k : Key) := decide ((param m k).a = (param m k).b)

theorem edge_data {m : Nat} {k : Key} (h : valid m k) (hE : edge k = true) :
    k.1 = 1 ∧ k.2.1 = 1 ∧ k.2.2.1 ≤ 2 ∧ k.2.2.2 = num k + k.2.2.1 := by
  obtain ⟨hm,_,ha,_,_,hd,he,_,_,nf,ef,_⟩ := h.2
  change 0 < k.1 at ha
  have dp : 0 < k.2.1 := h.1.symm ▸ (Nat.mul_pos hm hd)
  have small := of_decide_eq_true hE
  have au := Nat.le_mul_of_pos_right k.1 ha
  have ab := Nat.le_mul_of_pos_right (k.1*k.1) dp
  have db := Nat.le_mul_of_pos_left k.2.1 (Nat.mul_pos ha ha)
  have a : k.1 = 1 := by omega
  have d : k.2.1 = 1 := by omega
  rw [← h.1] at nf ef
  change num k + k.2.2.1 = k.1*k.2.1*k.2.2.2 at nf
  change cofactor k * k.2.2.1 = k.1*k.1*k.2.1+1 at ef
  rw [a,d] at nf ef
  have := Nat.le_mul_of_pos_left k.2.2.1 he
  exact ⟨a,d,by omega,by simpa using nf.symm⟩

theorem tie_data {m : Nat} {k : Key} (h : valid m k) (ht : tie m k = true) :
    k.1 = 1 ∧ k.2.1 = num k * cofactor k + 1 ∧
    cofactor k ≤ 2 ∧ k.2.2.2 * cofactor k = 2 ∧
    num k + k.2.2.1 = k.2.1 * k.2.2.2 := by
  have hp := ((labels_iff _ _ _).mpr ⟨_,_,h.2⟩).1
  obtain ⟨_,_,_,_,_,_,cp,_⟩ := hp
  have same := of_decide_eq_true ht
  rw [← same] at cp
  have ha := (Nat.coprime_self _).mp cp
  obtain ⟨_,_,_,_,hc,_,_,_,ce,nf,ef,_⟩ := h.2
  have eq := (label_products _ _ _ _ _ _ _ ce nf ef).2
  rw [← same,ha] at ce
  rw [← same,ha,← h.1, Nat.one_mul] at eq
  rw [ha,← h.1, Nat.one_mul] at nf
  have := Nat.le_mul_of_pos_left (cofactor k) hc
  exact ⟨ha,eq.symm,by omega,ce,nf⟩

private theorem size_pos (X : Nat) : (pos X).length = X := by
  induction X with
  | zero => rfl
  | succ x ih =>
    unfold pos at *
    rw [List.range_succ, List.filter_append,List.length_append,ih]
    simp

private theorem at_most_two (X : Nat) (l : List Key) (g : Key → Nat)
    (nd : l.Nodup) (into : ∀ k ∈ l, 0 < num k ∧ num k ≤ X ∧ 0 < g k ∧ g k ≤ 2)
    (inj : ∀ u ∈ l, ∀ v ∈ l, num u = num v → g u = g v → u = v) :
    l.length ≤ 2*X := by
  let dest := cross (pos X) (fun _ => pos 2)
  let send := fun k => (num k,g k)
  have hm : (l.map send).Nodup := by
    apply ndmap nd
    intro u hu v hv eq
    exact inj u hu v hv (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have sub : l.map send ⊆ dest := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,c,d,e⟩ := into k hk
    exact mem_cross.mpr ⟨mem_pos.mpr ⟨a,c⟩,mem_pos.mpr ⟨d,e⟩⟩
  have count : ∀ xs : List Nat, (cross xs fun _ => pos 2).length = 2*xs.length := by
    intro xs
    rw [cross_sum]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,size_pos]
      omega
  have hl := hm.length_le_of_subset sub
  rw [List.length_map,show dest.length = _ from count (pos X), size_pos] at hl
  exact hl

theorem edge_bound (m X : Nat) (accept : Nat → Bool) :
    ((keys m X accept).filter edge).length ≤ 2*X := by
  apply at_most_two _ _ (fun k => k.2.2.1)
    (((grid_nd X).sublist List.filter_sublist).sublist List.filter_sublist)
  · intro k hk
    obtain ⟨a,b⟩ := List.mem_filter.mp hk
    obtain ⟨ok,le,_⟩ := mem_keys.mp a
    obtain ⟨_,hn,_,_,_,_,_,hf,_⟩ := ok.2
    exact ⟨hn,le,hf,(edge_data ok b).2.2.1⟩
  · intro u hu v hv hn hf
    obtain ⟨l,r⟩ := List.mem_filter.mp hu
    obtain ⟨s,t⟩ := List.mem_filter.mp hv
    obtain ⟨a,d,_,c⟩ := edge_data (mem_keys.mp l).1 r
    obtain ⟨b,e,_,g⟩ := edge_data (mem_keys.mp s).1 t
    exact Prod.ext (a.trans b.symm) (Prod.ext (d.trans e.symm)
      (Prod.ext hf (by rw [c,g,hn,hf])))

theorem tie_bound (m X : Nat) (accept : Nat → Bool) :
    ((keys m X accept).filter (tie m)).length ≤ 2*X := by
  apply at_most_two _ _ cofactor
    (((grid_nd X).sublist List.filter_sublist).sublist List.filter_sublist)
  · intro k hk
    obtain ⟨a,b⟩ := List.mem_filter.mp hk
    obtain ⟨ok,le,_⟩ := mem_keys.mp a
    obtain ⟨_,hn,_,_,_,_,he,_⟩ := ok.2
    exact ⟨hn,le,he,(tie_data ok b).2.2.1⟩
  · intro u hu v hv hn he
    obtain ⟨l,r⟩ := List.mem_filter.mp hu
    obtain ⟨s,t⟩ := List.mem_filter.mp hv
    have ok := (mem_keys.mp l).1
    obtain ⟨a,d,_,c,h⟩ := tie_data ok r
    obtain ⟨b,e,_,g,j⟩ := tie_data (mem_keys.mp s).1 t
    have hd : u.2.1 = v.2.1 := by rw [d,e,he,hn]
    have hp := ok.2.2.2.2.2.2.2.1
    rw [← he] at g
    have hc := Nat.mul_right_cancel hp (c.trans g.symm)
    rw [hd,hc,hn] at h
    exact Prod.ext (a.trans b.symm) (Prod.ext hd
      (Prod.ext (Nat.add_left_cancel (h.trans j.symm)) hc))

#print axioms edge_bound
#print axioms tie_bound
end Egyptian.Boxes
