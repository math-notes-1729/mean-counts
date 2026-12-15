import LowResidues

/-! Actual class support for a primitive integer output. Every primitive
column has exactly l matrices above it. The complete table has l^5 rows. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive wedge)
open Egyptian.OrbitCRT (columnMod)
open Egyptian.Finite (cross mem_cross ndcross)
open MeanDensity (Count)
set_option maxHeartbeats 1700000
variable {l : Nat} [NeZero l]

abbrev Row (l : Nat) := Mat l × Col l

def table (l : Nat) := cross (matrices l) (fun _ => columns l)

def fits (u : Vec Int) (z : Row l) := z.1.mv z.2 = columnMod l u

instance (u : Vec Int) (z : Row l) : Decidable (fits u z) := by
  unfold fits
  infer_instance

def support (l : Nat) [NeZero l] (u : Vec Int) :=
  (table l).filter fun z => decide (fits u z)

def inputs (l : Nat) :=
  (columns l).filter fun x => decide (Nat.Coprime l (Nat.gcd x.i.val x.j.val))

theorem table_nd (l : Nat) : (table l).Nodup :=
  ndcross (matrices_nd _) (fun _ => columns_nd _)

omit [NeZero l] in
theorem mem_table (z : Row l) : z ∈ table l :=
  mem_cross.mpr ⟨mem_matrices _,mem_columns _⟩

theorem table_size (l : Nat) : (table l).length = l^5 := by
  have a : Count (fun _ : Mat l => True) (l^3) :=
    ⟨_,matrices_nd _,fun M => iff_true_intro (mem_matrices M),matrices_length _⟩
  have b : Count (fun _ : Col l => True) (l^2) :=
    ⟨_,columns_nd _,fun x => iff_true_intro (mem_columns x),columns_length _⟩
  have c : Count (fun _ : Row l => True ∧ True) (table l).length :=
    ⟨_,table_nd _,fun z => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => mem_table z⟩,rfl⟩
  rw [c.unique (a.prod b),← Nat.pow_add]

theorem primitive_input {M : Mat l} {x : Col l} (h : Primitive (M.mv x)) : Primitive x := by
  obtain ⟨w,p⟩ := h
  refine ⟨⟨M.C*w.i-M.B*w.j,M.A*w.j-M.B*w.i⟩,?_⟩
  simp only [wedge,Sym.mv] at p ⊢
  grind

theorem input_count (l : Nat) [NeZero l] :
    Count (fun x : Col l => Primitive x) (inputs l).length := by
  refine ⟨inputs l,(columns_nd _).filter _,fun x => ?_,rfl⟩
  simp [inputs,mem_columns,prim_iff]

theorem mem_support {u : Vec Int} {z : Row l} : z ∈ support l u ↔ fits u z := by
  simp [support,mem_table]

theorem support_exact (l : Nat) [NeZero l] {u : Vec Int} (hu : Prim u) :
    (support l u).length = (inputs l).length*l := by
  have actual : Count (fun z : Row l => fits u z) (support l u).length :=
    ⟨_,(table_nd _).filter _,fun _ => mem_support,rfl⟩
  apply actual.unique
  refine (input_count l).fibres Prod.snd ?_ ?_
  · intro z h
    apply primitive_input (M:=z.1)
    exact (show z.1.mv z.2 = columnMod l u from h).symm ▸ signed_prim l hu
  intro x hx
  refine (mv_count hx (columnMod l u)).projection Prod.fst ?_ ?_ ?_
  · rintro ⟨M,y⟩ ⟨e,rfl⟩
    exact e
  · intro z t ez et e
    exact Prod.ext e (ez.2.trans et.2.symm)
  · intro M e
    exact ⟨(M,x),⟨e,rfl⟩,rfl⟩

theorem support_le (l : Nat) [NeZero l] {u : Vec Int} (hu : Prim u) :
    (support l u).length ≤ l^3 := by
  have h : (inputs l).length ≤ (columns l).length := List.length_filter_le _ _
  rw [columns_length] at h
  rw [support_exact l hu,Nat.pow_succ l 2]
  exact Nat.mul_le_mul_right _ h

#print axioms table_nd
#print axioms mem_table
#print axioms table_size
#print axioms primitive_input
#print axioms input_count
#print axioms mem_support
#print axioms support_exact
#print axioms support_le
end Egyptian.Low
