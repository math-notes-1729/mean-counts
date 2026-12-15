import MatrixPhase

/-! Literal duplicate-free residue lists for both sums and for the
matrix classes. The centre numerator is k and the order condition
is primitivity of its reduction modulo n. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive vec_eq sym_eq)
open Egyptian.Finite (cross ndmap ndcross)
open MeanDensity
set_option maxHeartbeats 1200000

def columns (N : Nat) :=
  (cross (List.finRange N) (fun _ => List.finRange N)).map
    (fun z => Vec.mk z.1 z.2)

def matrices (N : Nat) :=
  (cross (List.finRange N) (fun _ =>
    cross (List.finRange N) (fun _ => List.finRange N))).map
    (fun z => Sym.mk z.1 z.2.1 z.2.2)

theorem columns_nd (N : Nat) : (columns N).Nodup := by
  refine ndmap (ndcross (List.nodup_finRange _) (fun _ => List.nodup_finRange _)) ?_
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e
  simpa only [Vec.mk.injEq,Prod.mk.injEq] using e

theorem matrices_nd (N : Nat) : (matrices N).Nodup := by
  refine ndmap (ndcross (List.nodup_finRange _) (fun _ =>
    ndcross (List.nodup_finRange _) (fun _ => List.nodup_finRange _))) ?_
  rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ e
  simpa only [Sym.mk.injEq,Prod.mk.injEq] using e

theorem mem_columns {N : Nat} (x : Col N) : x ∈ columns N :=
  List.mem_map.mpr ⟨(x.i,x.j),Finite.mem_cross.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩

theorem mem_matrices {N : Nat} (M : Mat N) : M ∈ matrices N :=
  List.mem_map.mpr ⟨(M.A,M.B,M.C),Finite.mem_cross.mpr
    ⟨List.mem_finRange _,Finite.mem_cross.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩⟩,rfl⟩

theorem columns_length (N : Nat) : (columns N).length = N^2 := by
  have u : Count (fun _ : Col N => True) (columns N).length :=
    ⟨_,columns_nd _,fun x => iff_true_intro (mem_columns x),rfl⟩
  apply u.unique
  rw [Nat.pow_two]
  refine ((Count.allFin N).prod (Count.allFin N)).projection
    (fun x => (x.i,x.j)) (fun _ _ => ⟨trivial,trivial⟩) ?_ ?_
  · intro x y _ _ e
    exact vec_eq (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rintro ⟨a,b⟩ _
    exact ⟨⟨a,b⟩,trivial,rfl⟩

theorem matrices_length (N : Nat) : (matrices N).length = N^3 := by
  have u : Count (fun _ : Mat N => True) (matrices N).length :=
    ⟨_,matrices_nd _,fun x => iff_true_intro (mem_matrices x),rfl⟩
  apply u.unique
  rw [show N^3=N*(N*N) by grind]
  refine ((Count.allFin N).prod ((Count.allFin N).prod (Count.allFin N))).projection
    (fun x => (x.A,x.B,x.C)) (fun _ _ => ⟨trivial,trivial,trivial⟩) ?_ ?_
  · intro x y _ _ e
    simp only [Prod.mk.injEq] at e
    exact sym_eq e.1 e.2.1 e.2.2
  · rintro ⟨a,b,c⟩ _
    exact ⟨⟨a,b,c⟩,trivial,rfl⟩

variable {l n : Nat} [NeZero l] [NeZero n]

instance (d : Nat) (v : Col n) : Decidable (divides d v) := by
  unfold divides
  infer_instance

instance (M₀ : Mat l) (v : Col n) : Decidable (admissible M₀ v) := by
  unfold admissible
  infer_instance

instance (M₀ : Mat l) (v : Col n) (M : Mat (l*n)) : Decidable (lifts M₀ v M) := by
  unfold lifts
  infer_instance

instance (n : Nat) (x w : Col l) : Decidable (roots n x w) := by
  unfold roots
  infer_instance

def old (M₀ : Mat l) (v : Col n) :=
  (matrices (l*n)).filter (fun M => decide (lifts M₀ v M))

def new (n : Nat) (x : Col l) :=
  (columns l).filter (fun w => decide (roots n x w))

def classes (l : Nat) [NeZero l] (v : Col n) :=
  (matrices l).filter (fun M => decide (admissible M v))

theorem mem_old {M₀ : Mat l} {v : Col n} {M : Mat (l*n)} :
    M ∈ old M₀ v ↔ lifts M₀ v M := by simp [old,mem_matrices]

omit [NeZero n] in
theorem mem_new {x w : Col l} : w ∈ new n x ↔ roots n x w := by
  simp [new,mem_columns]

theorem mem_classes {M₀ : Mat l} {v : Col n} :
    M₀ ∈ classes l v ↔ admissible M₀ v := by simp [classes,mem_matrices]

theorem old_nd (M₀ : Mat l) (v : Col n) : (old M₀ v).Nodup := (matrices_nd _).filter _
theorem new_nd (n : Nat) (x : Col l) : (new n x).Nodup := (columns_nd _).filter _
theorem classes_nd (l : Nat) [NeZero l] (v : Col n) :
    (classes l v).Nodup := (matrices_nd _).filter _

theorem old_length {v : Col n} (hv : Primitive v) (M₀ : Mat l) :
    (old M₀ v).length = if admissible M₀ v then n*(Nat.gcd l n)^2 else 0 := by
  have c : Count (lifts M₀ v) (old M₀ v).length := ⟨_,old_nd _ _,fun _ => mem_old,rfl⟩
  split
  · exact c.unique (lift_count hv _ ‹_›)
  · exact c.unique (lift_empty ‹_›)

omit [NeZero n] in
theorem new_length (n : Nat) (x : Col l) :
    (new n x).length = if divides (Nat.gcd l n) x then (Nat.gcd l n)^2 else 0 := by
  have c : Count (fun w => roots n x w) (new n x).length := ⟨_,new_nd _ _,fun _ => mem_new,rfl⟩
  apply c.unique
  rw [Nat.gcd_comm]
  split
  · exact scale_count _ _ ‹_›
  · rename_i h
    exact Count.empty (fun w e => h ((show scale n w = x from e) ▸ scale_divides n w))

theorem classes_length (l : Nat) [NeZero l] {v : Col n} (hv : Primitive v) :
    (classes l v).length = l^3/(Nat.gcd l n)^2 :=
  Count.unique ⟨_,classes_nd l v,fun _ => mem_classes,rfl⟩ (admissible_count l hv)

#print axioms columns_nd
#print axioms matrices_nd
#print axioms mem_columns
#print axioms mem_matrices
#print axioms columns_length
#print axioms matrices_length
#print axioms mem_old
#print axioms mem_new
#print axioms mem_classes
#print axioms old_nd
#print axioms new_nd
#print axioms classes_nd
#print axioms old_length
#print axioms new_length
#print axioms classes_length
end Egyptian.MatrixCentre
