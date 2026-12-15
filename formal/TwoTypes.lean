import TypeII
import PrimeSplit

/-! Type II sums and the unconditioned three-position count at primes. -/
namespace Egyptian.Second
open Egyptian.Finite
abbrev Key := Nat × Nat × Nat × Nat

def pack (r : CoordII) : Key := (r.a,r.c,r.d,r.e)
def coord (k : Key) : CoordII := ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩

def grid (X : Nat) :=
  cross (pos (10*X)) fun a =>
  cross (pos (10*X/a)) fun c =>
  cross (pos (10*X/(a*c))) fun d =>
  pos (10*X/(a*c*d))

theorem grid_nd (X : Nat) : (grid X).Nodup :=
  ndcross (ndpos _) fun _ => ndcross (ndpos _) fun _ =>
    ndcross (ndpos _) fun _ => ndpos _

theorem complete {m n X : Nat} {r : CoordII} (h : IsCoordII m n r) (hn : n ≤ X) :
    pack r ∈ grid X := by
  have b := (all_edgesII h).2
  obtain ⟨hm,_,ha,hc,hd,he,_⟩ := h
  have bound : r.a*r.c*r.d*r.e ≤ 10*X := by
    apply Nat.le_trans (Nat.le_mul_of_pos_left _ hm)
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.le_trans b (Nat.mul_le_mul_left _ hn)
  have l1 := Nat.le_trans (Nat.le_mul_of_pos_right _ he) bound
  have l2 := Nat.le_trans (Nat.le_mul_of_pos_right _ hd) l1
  have l3 := Nat.le_trans (Nat.le_mul_of_pos_right _ hc) l2
  have ac := Nat.mul_pos ha hc
  simp only [pack,grid,mem_cross,mem_pos]
  refine ⟨⟨ha,l3⟩,⟨hc,(Nat.le_div_iff_mul_le ha).mpr ?_⟩,
    ⟨hd,(Nat.le_div_iff_mul_le ac).mpr ?_⟩,he,
    (Nat.le_div_iff_mul_le (Nat.mul_pos ac hd)).mpr ?_⟩
  · rwa [Nat.mul_comm]
  · rwa [Nat.mul_comm]
  · rwa [Nat.mul_comm]

def num (m : Nat) (r : CoordII) := (m*r.a*r.c*r.d-1)*r.e - m*r.a*r.a*r.d

theorem output {m n : Nat} {r : CoordII} (h : IsCoordII m n r) : num m r = n :=
  h.2.2.2.2.2.2.2.2.2.symm

instance (m n : Nat) (r : CoordII) : Decidable (IsCoordII m n r) := by
  unfold IsCoordII
  infer_instance

def keys (m X : Nat) (accept : Nat → Bool) :=
  (grid X).filter fun k =>
    let n := num m (coord k)
    decide (IsCoordII m n (coord k) ∧ n ≤ X) && accept n

def row (m : Nat) (k : Key) :=
  let n := num m (coord k)
  (n, tripleII n (coord k))

theorem mem_keys {m X : Nat} {accept : Nat → Bool} {k : Key} :
    k ∈ keys m X accept ↔ IsCoordII m (num m (coord k)) (coord k) ∧
      num m (coord k) ≤ X ∧ accept (num m (coord k)) = true := by
  simp only [keys,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,⟨h,a⟩,b⟩ => ⟨h,a,b⟩,fun ⟨h,a,b⟩ => ⟨complete h a,⟨h,a⟩,b⟩⟩

def oriented (m X : Nat) (accept : Nat → Bool) := (keys m X accept).map (row m)

theorem oriented_nd (m X : Nat) (accept : Nat → Bool) : (oriented m X accept).Nodup := by
  apply ndmap ((grid_nd X).sublist List.filter_sublist)
  intro a ha b hb eq
  have recov : ∀ k ∈ keys m X accept, pack (decodeII (row m k).1 (row m k).2) = k := by
    intro k hk
    simp only [row,decodeII_tripleII (mem_keys.mp hk).1]
    rfl
  exact (recov a ha).symm.trans (by rw [eq,recov b hb])

theorem mem_oriented {m X n : Nat} {accept : Nat → Bool} {t : Triple} :
    (n,t) ∈ oriented m X accept ↔
    IsII m n t ∧ t.y ≤ t.z ∧ n ≤ X ∧ accept n = true := by
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨ok,le,sel⟩ := mem_keys.mp hk
    exact ⟨ok.valid.1,ok.valid.2,le,sel⟩
  · rintro ⟨sol,h,le,sel⟩
    obtain ⟨r,hr,e,_⟩ := (typeII_coordinates m n t).mp ⟨sol,h⟩
    apply List.mem_map.mpr
    refine ⟨pack r, mem_keys.mpr ?_, ?_⟩
    · change IsCoordII m (num m r) r ∧ num m r ≤ X ∧ accept (num m r) = true
      rw [output hr]
      exact ⟨hr,le,sel⟩
    · change (num m r, tripleII (num m r) r) = (n,t)
      rw [output hr,e]

theorem flipped {m n : Nat} {t : Triple} (h : IsII m n t) : IsII m n (Finite.flip t) := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  refine ⟨a,b,c,e,d,g,f,i,?_⟩
  simp only [Finite.flip]
  rw [Nat.mul_right_comm (m*t.x),Nat.mul_comm t.z,Nat.add_comm t.z]
  exact j

def rows (m X : Nat) (accept : Nat → Bool) := both (oriented m X accept)
theorem rows_nd (m X : Nat) (accept : Nat → Bool) : (rows m X accept).Nodup := by
  apply both_nd (oriented_nd m X accept)
  rintro ⟨n,t⟩ h
  exact (mem_oriented.mp h).2.1

theorem mem_rows {m X n : Nat} {accept : Nat → Bool} {t : Triple} :
    (n,t) ∈ rows m X accept ↔ IsII m n t ∧ n ≤ X ∧ accept n = true := by
  rw [rows,mem_both,mem_oriented,mem_oriented]
  constructor
  · rintro (⟨h,_,a,b⟩ | ⟨⟨h,_,a,b⟩,_⟩)
    · exact ⟨h,a,b⟩
    · exact ⟨flipped h,a,b⟩
  · rintro ⟨h,a,b⟩
    rcases Nat.lt_or_ge t.z t.y with lt | le
    · exact .inr ⟨⟨flipped h,Nat.le_of_lt lt,a,b⟩,lt⟩
    · exact .inl ⟨h,le,a,b⟩

def solutions (m n : Nat) :=
  (rows m n (fun i => decide (i=n))).map Prod.snd

theorem spec {m n : Nat} {t : Triple} : t ∈ solutions m n ↔ IsII m n t := by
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

#print axioms complete
#print axioms spec
#print axioms solutions_nd
#print axioms sum_formula
end Egyptian.Second

namespace Egyptian.Split
open Egyptian.Finite

theorem second_iff {p : Nat} (hp : prime p = true) (t : Triple) :
    t ∈ Second.solutions 4 p ↔ Full p t ∧ posII p t := by
  rw [Second.spec,IsII,cop hp]
  unfold Full posII
  grind

def base (p : Nat) := Boxes.solutions 4 p ++ Second.solutions 4 p
def allRows (p : Nat) := orbit (base p)
def f (p : Nat) := (allRows p).length

theorem base_iff {p : Nat} (hp : prime p = true) (t : Triple) :
    t ∈ base p ↔ fixed p t := by
  rw [base, List.mem_append,Boxes.spec,I_iff hp,second_iff hp]
  unfold fixed
  grind

theorem all_spec {p : Nat} (hp : prime p = true) :
    (allRows p).Nodup ∧ ∀ t, t ∈ allRows p ↔ Full p t := by
  refine ⟨orbit_nd ?_ (base_iff hp), orbit_spec hp (base_iff hp)⟩
  apply List.nodup_append.mpr
  refine ⟨Boxes.solutions_nd _ _, Second.solutions_nd _ _,?_⟩
  rintro a h b g rfl
  exact ((second_iff hp _).mp g).2.1 (((I_iff hp _).mp (Boxes.spec.mp h)).2.1)

theorem pointwise {p : Nat} (hp : prime p = true) :
    f p = 3*(Boxes.F 4 p + Second.F 4 p) :=
  full_count hp _ _ (Second.solutions_nd _ _) (all_spec hp).1 (second_iff hp) (all_spec hp).2

theorem cumulative (X : Nat) :
    ((domain X prime).map f).sum =
    3 * (Boxes.labelSum 4 X prime + Second.labelSum 4 X prime) := by
  rw [← Boxes.sum_formula,← Second.sum_formula]
  suffices aux : ∀ l : List Nat, (∀ p ∈ l, prime p = true) →
      (l.map f).sum = 3 * ((l.map (Boxes.F 4)).sum + (l.map (Second.F 4)).sum) from
    aux _ fun _ hp => (mem_domain.mp hp).2
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro h
    have step := ih (fun q g => h q (by simp [g]))
    simp only [List.map_cons,List.sum_cons,step,pointwise (h p (by simp))]
    omega

#print axioms all_spec
#print axioms pointwise
#print axioms cumulative
end Egyptian.Split
