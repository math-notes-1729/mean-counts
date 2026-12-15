import SecondBoundary

/-! The eleven strips in the logarithmic coordinates of Type I.
N is the outer bit length, and B is the half-width in index units. -/
namespace Egyptian.FirstWalls
open Egyptian.Finite
set_option maxHeartbeats 2600000

abbrev Index := Nat × Nat × Nat
def near (B a b : Nat) := decide (a ≤ b+B ∧ b ≤ a+B)
def strips (N B : Nat) (z : Index) :=
  (fun z : Index => near B (z.1) (0)) z ||
  (fun z : Index => near B (z.2.1) (0)) z ||
  (fun z : Index => near B (z.2.2) (0)) z ||
  (fun z : Index => near B (z.1+z.2.1) (N)) z ||
  (fun z : Index => near B (z.2.2) (N)) z ||
  (fun z : Index => near B (z.2.2) (2*z.1+z.2.1)) z ||
  (fun z : Index => near B (z.2.2) (z.1)) z ||
  (fun z : Index => near B (z.2.2) (z.2.1)) z ||
  (fun z : Index => near B (z.2.2) (z.1+z.2.1)) z ||
  (fun z : Index => near B (z.2.2) (2*z.1)) z ||
  (fun z : Index => near B (2*z.2.2) (2*z.1+z.2.1)) z

def num (xs : List Index) (p : Index → Bool) := (xs.filter p).length

theorem union (xs : List Index) (p q : Index → Bool) :
    num xs (fun z => p z || q z) ≤ num xs p + num xs q := by
  unfold num
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases e : p x <;> cases f : q x <;> simp [e,f] <;> omega

def packed (N B : Nat) := cross (List.range N) fun _ =>
  cross (List.range N) fun _ => List.range (2*B+1)

theorem capacity (N B : Nat) : (packed N B).length = N*(N*(2*B+1)) := by
  simp only [packed,SecondBoundary.constant_cross_length,List.length_range]

def Narrow (xs : List Index) (p : Index → Bool) (N B : Nat) :=
  num xs p ≤ N*(N*(2*B+1))

def Inside (N : Nat) (z : Index) := z.1 < N ∧ z.2.1 < N ∧ z.2.2 < N

theorem pack {xs : List Index} {p : Index → Bool} {N B : Nat}
    (nd : xs.Nodup) (inside : ∀ z ∈ xs, Inside N z) (f : Index → Index)
    (sub : ∀ z, Inside N z → p z = true → f z ∈ packed N B)
    (inj : ∀ z z', p z = true → p z' = true → f z = f z' → z = z') :
    Narrow xs p N B := by
  have a : ((xs.filter p).map f).Nodup := by
    apply ndmap (nd.sublist List.filter_sublist)
    intro z hz w hw
    exact inj z w (List.mem_filter.mp hz).2 (List.mem_filter.mp hw).2
  have b : (xs.filter p).map f ⊆ packed N B := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    obtain ⟨h,e⟩ := List.mem_filter.mp hz
    exact sub z (inside z h) e
  unfold Narrow num
  simpa only [List.length_map,capacity] using a.length_le_of_subset b

theorem count {N : Nat} {xs : List Index}
    (nd : xs.Nodup) (inside : ∀ z ∈ xs, Inside N z) (B : Nat) :
    num xs (strips N B) ≤ 11*(N*(N*(2*B+1))) := by
  have s0 : Narrow xs (fun z : Index => near B (z.1) (0)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (j,t,(i)+B-(0)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s1 : Narrow xs (fun z : Index => near B (z.2.1) (0)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,t,(j)+B-(0)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s2 : Narrow xs (fun z : Index => near B (z.2.2) (0)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(0)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s3 : Narrow xs (fun z : Index => near B (z.1+z.2.1) (N)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (j,t,(i+j)+B-(N)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s4 : Narrow xs (fun z : Index => near B (z.2.2) (N)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(N)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s5 : Narrow xs (fun z : Index => near B (z.2.2) (2*z.1+z.2.1)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(2*i+j)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s6 : Narrow xs (fun z : Index => near B (z.2.2) (z.1)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(i)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s7 : Narrow xs (fun z : Index => near B (z.2.2) (z.2.1)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(j)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s8 : Narrow xs (fun z : Index => near B (z.2.2) (z.1+z.2.1)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(i+j)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s9 : Narrow xs (fun z : Index => near B (z.2.2) (2*z.1)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(t)+B-(2*i)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  have s10 : Narrow xs (fun z : Index => near B (2*z.2.2) (2*z.1+z.2.1)) N B := by
    apply pack nd inside (fun ⟨i,j,t⟩ => (i,j,(2*t)+B-(2*i+j)))
    · rintro ⟨i,j,t⟩
      simp only [Inside,near,decide_eq_true_eq,packed,mem_cross,List.mem_range]
      omega
    · rintro ⟨i,j,t⟩ ⟨i',j',t'⟩
      simp only [near,decide_eq_true_eq,Prod.mk.injEq]
      omega
  unfold Narrow at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  unfold strips
  have plus {p q : Index → Bool} {a b : Nat} (x : num xs p ≤ a) (y : num xs q ≤ b) :
      num xs (fun z => p z || q z) ≤ a+b := Nat.le_trans (union xs p q) (Nat.add_le_add x y)
  exact Nat.le_trans (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (s0) s1) s2) s3) s4) s5) s6) s7) s8) s9) s10) (by omega)

#print axioms pack
#print axioms count
end Egyptian.FirstWalls
