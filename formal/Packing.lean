import DivisorSieve
namespace Egyptian.Selberg
open Egyptian.Finite
set_option maxHeartbeats 1200000

/-- Squarefreeness stated without a prime factorization interface. -/
def SquarefreeList (l : List Nat) := ∀ a b, a*b ∈ l → Nat.Coprime a b
def multiples (l : List Nat) (i : Nat) := l.filter fun j => decide (i ∣ j)
def image (l : List Nat) (i u : Nat) := (multiples l i).map (fun j => j/u)
def slot (i k : Nat) := i / Nat.gcd i k

/-- The dropped divisor can be read back from the image. -/
theorem recover_slot {l : List Nat} (sf : SquarefreeList l)
    {i u k : Nat} (pu : 0 < u) (pi : 0 < i)
    (du : u ∣ i) (hk : k ∈ image l i u) : slot i k = u := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  obtain ⟨mem,d⟩ := List.mem_filter.mp hj
  obtain ⟨v,hv⟩ : i ∣ j := of_decide_eq_true d
  subst j
  have cp := Nat.Coprime.coprime_dvd_left du (sf i v mem)
  obtain ⟨r,hr⟩ := du
  have rp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ pi : 0 < u*r)
  subst i
  unfold slot
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ pu,Nat.mul_comm u r,
    Nat.gcd_mul_left,cp.gcd_eq_one,Nat.mul_one,Nat.mul_div_cancel_left _ rp]

theorem mono {l : List Nat} {f g : Nat → Rat} (h : ∀ i ∈ l, f i ≤ g i) :
    S l f ≤ S l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    rw [cons,cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (h a (by simp)))
      (Rat.add_le_add_left.mpr (ih fun _ hb => h _ (by simp [hb])))

theorem subset_sum {l r : List Nat} (nd : l.Nodup) (nr : r.Nodup) (sub : r ⊆ l)
    (b : Nat → Rat) :
    S r b = S l (fun k => if k ∈ r then b k else 0) := by
  have e : r.Perm (l.filter fun k => decide (k ∈ r)) := by
    apply (List.perm_ext_iff_of_nodup nr (nd.sublist List.filter_sublist)).mpr
    intro a
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  rw [same_sum b e,restrict_sum]
  simp only [decide_eq_true_eq]

theorem packed_row {l : List Nat} (nd : l.Nodup) (cl : Closed l)
    (b : Nat → Rat) (mul : ∀ a c, a*c ∈ l → b (a*c) = b a*b c)
    (hb : ∀ a ∈ l, 0 < b a) (i u : Nat) (hu : u ∈ divs l i) :
    (b u)⁻¹ * tail l b i =
      S l (fun k => if k ∈ image l i u then b k else 0) := by
  have dl := (List.mem_filter.mp hu).1
  have du : u ∣ i := of_decide_eq_true (List.mem_filter.mp hu).2
  have dv : ∀ j ∈ multiples l i, u ∣ j :=
    fun _ hj => Nat.dvd_trans du (of_decide_eq_true (List.mem_filter.mp hj).2)
  have ni : (image l i u).Nodup := by
    apply ndmap (nd.sublist List.filter_sublist)
    intro j h k g eq
    rw [← Nat.div_mul_cancel (dv j h),eq,Nat.div_mul_cancel (dv k g)]
  have sub : image l i u ⊆ l := by
    intro k hk
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp hk
    exact cl j (List.mem_filter.mp h).1 _ (Nat.div_dvd_of_dvd (dv j h))
  have et : tail l b i = S (multiples l i) b := by
    rw [tail,multiples,restrict_sum]
    apply congr
    intro j _
    by_cases g : i ∣ j <;> simp [I,g,Rat.one_mul,Rat.zero_mul]
  rw [← subset_sum nd ni sub b,et,← smul]
  have a : S (image l i u) b = S (multiples l i) (fun j => b (j/u)) := by
    simp only [image,S,List.map_map,Function.comp_def]
  rw [a]
  apply congr
  intro j hj
  have e := Nat.div_mul_cancel (dv _ hj)
  have jm := (List.mem_filter.mp hj).1
  have be := mul (j/u) u (by rwa [e])
  rw [e] at be
  rw [be,Rat.mul_comm (b (j/u)), ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt (hb _ dl)),Rat.one_mul]

theorem packing {l : List Nat} (nd : l.Nodup) (cl : Closed l) (sf : SquarefreeList l)
    (pos : ∀ x ∈ l, 0 < x) (b : Nat → Rat) (mul : ∀ a c, a*c ∈ l → b (a*c) = b a*b c)
    (hb : ∀ a ∈ l, 0 < b a) (i : Nat) (hi : i ∈ l) :
    S (divs l i) (fun u => (b u)⁻¹)*tail l b i ≤ S l b := by
  let C := fun u k => if k ∈ image l i u then b k else (0:Rat)
  have e : S (divs l i) (fun u => (b u)⁻¹)*tail l b i =
      S (divs l i) (fun u => S l (C u)) := by
    rw [Rat.mul_comm,← smul]
    apply congr
    intro u hu
    rw [Rat.mul_comm]
    exact packed_row nd cl b mul hb _ _ hu
  rw [e,commute _ _ C]
  apply mono
  intro k hk
  have hs : slot i k ∈ divs l i := by
    have d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left i k)
    exact List.mem_filter.mpr ⟨cl i hi _ d,decide_eq_true d⟩
  have ds : (divs l i).Nodup := nd.sublist List.filter_sublist
  apply Rat.le_trans _ (show S (divs l i) (fun u => if slot i k = u then b k else 0) ≤ b k
    by rw [diagonal ds _ hs]; exact Rat.le_refl)
  apply mono
  intro u hu
  have du : u ∣ i := of_decide_eq_true (List.mem_filter.mp hu).2
  by_cases mem : k ∈ image l i u
  · have h := recover_slot sf (pos u (cl i hi _ du)) (pos i hi) du mem
    rw [ite_eq_left h]
    simp only [C,ite_eq_left mem]
    exact Rat.le_refl
  · simp only [C,ite_eq_right mem]
    split
    · exact Rat.le_of_lt (hb _ hk)
    · exact Rat.le_refl

theorem coeff_bound {l : List Nat} (nd : l.Nodup) (cl : Closed l) (sf : SquarefreeList l)
    (pos : ∀ x ∈ l, 0 < x) (mu b g : Nat → Rat)
    (mul : ∀ a c, a*c ∈ l → b (a*c) = b a*b c)
    (sign : ∀ i ∈ l, mu i = 1 ∨ mu i = -1)
    (hb : ∀ a ∈ l, 0 < b a) (hg : ∀ a ∈ l, 0 < g a) (G : 0 < S l b)
    (loc : ∀ a ∈ l, g a * S (divs l a) (fun d => (b d)⁻¹) = 1)
    (i : Nat) (hi : i ∈ l) : -1 ≤ coeff l mu b g i ∧ coeff l mu b g i ≤ 1 := by
  have gpos := hg i hi
  have B := Rat.mul_le_mul_of_nonneg_left (packing nd cl sf pos b mul hb i hi) (Rat.le_of_lt gpos)
  rw [← Rat.mul_assoc,loc _ hi,Rat.one_mul] at B
  have nonneg : 0 ≤ tail l b i := by
    have h : S l (fun _ => 0) ≤ tail l b i := by
      apply mono
      intro j hj
      by_cases d : i ∣ j
      · rw [I,ite_eq_left d,Rat.one_mul]; exact Rat.le_of_lt (hb _ hj)
      · rw [I,ite_eq_right d,Rat.zero_mul]; exact Rat.le_refl
    rwa [zero] at h
  have pp := Rat.mul_pos G gpos
  have e : coeff l mu b g i * (S l b*g i) = mu i * tail l b i :=
    Rat.div_mul_cancel (Rat.ne_of_gt pp)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ pp <;> rw [e] <;>
    rcases sign i hi with h|h <;> rw [h] <;> grind

#print axioms recover_slot
#print axioms packing
#print axioms coeff_bound
end Egyptian.Selberg
