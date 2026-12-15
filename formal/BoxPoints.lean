import WindowCount

/-! The list is a literal list of integer points, with no residue
labels attached. Its length counts each point once. -/
namespace Egyptian.BoxPoints
open Egyptian.FirstLift Egyptian.Finite MeanDensity
set_option maxHeartbeats 1800000
variable {k : Nat} [NeZero k] {u L v H r n t a D h : Nat}
abbrev Point := Nat × Nat × Nat × Nat

def tag (b : Box k) (x : Point) : Prop :=
  x.1%k = b.e.val ∧ x.2.1%k = b.a.val ∧ x.2.2.1%k = b.D.val ∧ x.2.2.2%k = b.f.val

def inside (u L v H r n : Nat) (x : Point) : Prop :=
  r ≤ x.1 ∧ x.1 < r+n ∧ u < x.2.1 ∧ x.2.1 ≤ u+L ∧
  v < x.2.2.1 ∧ x.2.2.1 ≤ v+H ∧ 0 < x.2.2.2 ∧
  x.1*x.2.2.2 = x.2.1*x.2.1*x.2.2.1+1

def rows (b : Box k) (u L v H t : Nat) :=
  if t%k = b.e.val then triples k b.a.val t b.D.val b.f.val u L v H else []

def single (b : Box k) (u L v H r n : Nat) : List Point :=
  cross (List.range' r n) (rows b u L v H)

def points (s : List (Box k)) (u L v H r n : Nat) : List Point :=
  s.flatMap (fun b => single b u L v H r n)

theorem unique {b c : Box k} {x : Point} (f : tag b x) (g : tag c x) : b = c :=
  Box.ext (Fin.ext (f.2.1.symm.trans g.2.1)) (Fin.ext (f.2.2.1.symm.trans g.2.2.1))
    (Fin.ext (f.1.symm.trans g.1)) (Fin.ext (f.2.2.2.symm.trans g.2.2.2))

theorem single_nd (b : Box k) (u L v H r n : Nat) : (single b u L v H r n).Nodup := by
  refine ndcross (List.nodup_range' 1) ?_
  intro t
  unfold rows
  split
  · exact triples_nd _ _ _ _ _ _ _ _ _
  · exact List.nodup_nil

theorem single_spec {b : Box k} (pr : 0 < r) (x : Point) :
    x ∈ single b u L v H r n ↔ inside u L v H r n x ∧ tag b x := by
  rcases x with ⟨t,a,D,h⟩
  rw [single,mem_cross,List.mem_range'_1]
  by_cases ht : 0 < t
  · simp only [inside,tag,rows]
    split
    · rw [triples_spec ht,Row,Nat.mod_eq_of_lt b.a.isLt,Nat.mod_eq_of_lt b.D.isLt,
        Nat.mod_eq_of_lt b.f.isLt]
      grind
    · simp only [List.not_mem_nil];grind
  · simp only [inside]
    omega

theorem spec {s : List (Box k)} (pr : 0 < r) (x : Point) :
    x ∈ points s u L v H r n ↔ inside u L v H r n x ∧ ∃ b ∈ s, tag b x := by
  simp only [points,List.mem_flatMap,single_spec pr]
  grind

theorem nd {s : List (Box k)} (pr : 0 < r) (hs : s.Nodup) :
    (points s u L v H r n).Nodup := by
  induction s with
  | nil => simp [points]
  | cons b s ih =>
    obtain ⟨e,w⟩ := List.nodup_cons.mp hs
    change (single b u L v H r n ++ points s u L v H r n).Nodup
    refine List.nodup_append.mpr ⟨single_nd _ _ _ _ _ _ _,ih w,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨c,hc,tg⟩ := ((spec pr _).mp hy).2
    exact e ((unique ((single_spec pr _).mp hx).2 tg).symm ▸ hc)

theorem length (b : Box k) (u L v H r n : Nat) :
    (single b u L v H r n).length =
    WindowCount.count k b.a.val b.e.val b.D.val b.f.val u L v H r n := by
  rw [single,cross_sum]
  unfold WindowCount.count Intervals.S
  have eq : (fun t => (rows b u L v H t).length) =
      LinearBlock.row k b.a.val b.e.val b.D.val b.f.val u L v H := by
    funext t
    rw [rows,LinearBlock.row,Nat.mod_eq_of_lt b.e.isLt]
    split <;> rfl
  rw [eq]

#print axioms single_spec
#print axioms spec
#print axioms nd
#print axioms length
end Egyptian.BoxPoints
