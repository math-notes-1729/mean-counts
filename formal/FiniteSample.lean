import Finite

/-!
Finite sampling on the torus. An interval is centred at a numerator a.
Grid points are m*i with i taken modulo Q. The common denominator is m*Q.
For upper bounds the unfolded count retains all integer translations.
-/
namespace Egyptian.FiniteSample
open Egyptian.Finite

def line (a : Int) (r m : Nat) : List Int :=
  let u := (a+r)/m
  let v := ((r : Int)-a)/m
  (List.range (u+v+1).toNat).map (fun i : Nat => i-v)

theorem line_nd (a : Int) (r m : Nat) : (line a r m).Nodup := by
  apply ndmap List.nodup_range
  intro i _ j _ eq
  omega

variable {m Q r s : Nat}

theorem line_spec (a i : Int) (r : Nat) (hm : 0 < m) :
    i ∈ line a r m ↔ (i*m-a).natAbs ≤ r := by
  have pos : (0 : Int) < m := by omega
  have e : (i*m-a).natAbs ≤ r ↔ i ≤ (a+r)/m ∧ -i ≤ ((r : Int)-a)/m := by
    rw [Int.le_ediv_iff_mul_le pos,Int.le_ediv_iff_mul_le pos,Int.neg_mul]
    omega
  rw [e]
  simp only [line,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨(i+((r : Int)-a)/m).toNat,by omega,by omega⟩

/-- The error in replacing length by area is at most one sample.
The interval may be empty. -/
theorem line_count (a : Int) (r : Nat) (hm : 0 < m) :
    2*r < (line a r m).length*m+m ∧ (line a r m).length*m ≤ 2*r+m := by
  have pos : (0 : Int) < m := by omega
  have nz : (m : Int) ≠ 0 := by omega
  let x := a+r
  let y := (r : Int)-a
  have ex := Int.ediv_mul_add_emod x m
  have ey := Int.ediv_mul_add_emod y m
  have x₀ := Int.emod_nonneg x nz
  have x₁ := Int.emod_lt_of_pos x pos
  have y₀ := Int.emod_nonneg y nz
  have y₁ := Int.emod_lt_of_pos y pos
  have plus : x+y = (r : Int)+r := by unfold x y; omega
  have non : 0 ≤ x/m+y/m+1 := by
    by_cases h : x/m+y/m+1 < 0
    · have b := Int.mul_le_mul_of_nonneg_right (show x/m+y/m ≤ -2 by omega)
        (Int.natCast_nonneg m)
      rw [Int.add_mul,Int.neg_mul,Int.two_mul] at b
      omega
    · omega
  have len : ((line a r m).length : Int) = x/m+y/m+1 := by
    simp only [line,List.length_map,List.length_range]
    exact Int.toNat_of_nonneg non
  have lift : (((line a r m).length*m : Nat) : Int) =
      (x/m)*m + (y/m)*m + m := by
    rw [Int.natCast_mul,len,Int.add_mul,Int.add_mul,Int.one_mul]
  omega

theorem line_bounds (a : Int) (hm : 0 < m) (hr : m ≤ r) :
    r ≤ (line a r m).length*m ∧ (line a r m).length*m ≤ 3*r := by
  have := line_count a r hm
  omega

def period (a : Int) (r m Q : Nat) := (line a r m).map (fun i => i % (Q : Int))

theorem period_nd (a : Int) (hm : 0 < m) (room : 2*r < Q*m) :
    (period a r m Q).Nodup := by
  apply ndmap (line_nd a r m)
  intro i hi j hj eq
  have d : (Q : Int) ∣ i-j := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  obtain ⟨k,hk⟩ := d
  have si := (line_spec a i r hm).mp hi
  have sj := (line_spec a j r hm).mp hj
  have e : ((i*m-a)-(j*m-a)).natAbs ≤ r+r := by omega
  rw [show (i*m-a)-(j*m-a) = (i-j)*m by rw [Int.sub_mul]; omega,
      hk,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at e
  by_cases h : k = 0
  · rw [h,Int.mul_zero] at hk
    omega
  · have t := Nat.mul_le_mul_right m
      (Nat.le_mul_of_pos_right Q (Int.natAbs_pos.mpr h))
    omega

theorem period_spec (a i : Int) (r : Nat) (hm : 0 < m) (hq : 0 < Q) :
    i ∈ period a r m Q ↔ 0 ≤ i ∧ i < Q ∧
      ∃ z : Int, (i*m-a+z*(Q*m : Nat)).natAbs ≤ r := by
  have pos : (0 : Int) < Q := by omega
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    refine ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos,j/Q,?_⟩
    have id : j % Q * (m : Int)-a+j/Q*(Q*m : Nat) = j*m-a := by
      rw [Int.natCast_mul,← Int.mul_assoc (j/Q)]
      have t := congrArg (fun n : Int => n*m) (Int.ediv_mul_add_emod j Q)
      simp only [Int.add_mul] at t
      omega
    rw [id]
    exact (line_spec _ _ _ hm).mp hj
  · rintro ⟨lo,hi,z,dist⟩
    refine List.mem_map.mpr ⟨i+z*Q, (line_spec _ _ _ hm).mpr ?_, ?_⟩
    · rw [show (i+z*Q)*m-a=i*m-a+z*(Q*m : Nat) by rw [Int.natCast_mul]; grind]
      exact dist
    · rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt lo hi]

def rect (a b : Int) (r s m Q : Nat) :=
  cross (period a r m Q) (fun _ => period b s m Q)

def unfolded (a b : Int) (r s m : Nat) :=
  cross (line a r m) (fun _ => line b s m)

private theorem area {A : Type} (u v : List A) :
    (cross u (fun _ => v)).length = u.length * v.length := by
  rw [cross_sum,List.map_const',List.sum_replicate_nat]

theorem rect_mem (a b i j : Int) (r s : Nat) (hm : 0 < m) (hq : 0 < Q) :
    (i,j) ∈ rect a b r s m Q ↔
      (0 ≤ i ∧ i < Q ∧ ∃ z : Int, (i*m-a+z*(Q*m : Nat)).natAbs ≤ r) ∧
      (0 ≤ j ∧ j < Q ∧ ∃ z : Int, (j*m-b+z*(Q*m : Nat)).natAbs ≤ s) := by
  rw [rect,mem_cross,period_spec a i r hm hq,period_spec b j s hm hq]

theorem grid_lower (a b : Int) (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s)
    (xr : 2*r < Q*m) (ys : 2*s < Q*m) :
    (rect a b r s m Q).Nodup ∧ r*s ≤ (rect a b r s m Q).length*m^2 := by
  refine ⟨ndcross (period_nd a hm xr) (fun _ => period_nd b hm ys), ?_⟩
  rw [rect,area]
  simp only [period,List.length_map,Nat.pow_two]
  have d := Nat.mul_le_mul (line_bounds a hm hr).1 (line_bounds b hm hs).1
  rw [show (line a r m).length * (line b s m).length * (m*m) =
    (line a r m).length*m*((line b s m).length*m) by grind]
  exact d

/-- Also valid for an unfolded rectangle spanning several periods. -/
theorem grid_upper (a b : Int) (r s : Nat) (hm : 0 < m) :
    (unfolded a b r s m).Nodup ∧
    (unfolded a b r s m).length*m^2 ≤ (2*r+m)*(2*s+m) := by
  refine ⟨ndcross (line_nd a r m) (fun _ => line_nd b s m),?_⟩
  rw [unfolded,area,Nat.pow_two]
  rw [show (line a r m).length * (line b s m).length * (m*m) =
    (line a r m).length*m*((line b s m).length*m) by grind]
  exact Nat.mul_le_mul (line_count a r hm).2 (line_count b s hm).2

/-- Grid of order L*D. The pair of indices (j,b) represents j+b/D
after multiplication of the sample by L. -/
def splitIndex (D : Nat) (p : Nat × Nat) := D*p.1 + p.2

theorem split_eq {D i j b : Nat} (p : 0 < D) (h : b < D) :
    splitIndex D (j,b) = i ↔ i/D = j ∧ i%D = b := by
  constructor
  · rintro rfl
    simp only [splitIndex,Nat.mul_add_div p,Nat.div_eq_of_lt h,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt h,true_and]
  · rintro ⟨rfl,rfl⟩
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div i D)

theorem split_perm (L D : Nat) (pd : 0 < D) :
    (((cross (List.range L) (fun _ => List.range D)).map (splitIndex D))).Perm
      (List.range (L*D)) := by
  have nd := ndcross (xs := List.range L) (ys := fun _ => List.range D)
    List.nodup_range (fun _ => List.nodup_range)
  have inj : ((cross (List.range L) (fun _ => List.range D)).map (splitIndex D)).Nodup := by
    apply ndmap nd
    rintro ⟨i,b⟩ h ⟨j,c⟩ g e
    have e₁ := (split_eq pd (List.mem_range.mp (mem_cross.mp h).2)).mp e
    have e₂ := (split_eq (j:=j) pd (List.mem_range.mp (mem_cross.mp g).2)).mp rfl
    exact Prod.ext (e₁.1.symm.trans e₂.1) (e₁.2.symm.trans e₂.2)
  apply (List.perm_ext_iff_of_nodup inj List.nodup_range).mpr
  intro i
  rw [List.mem_range,← Nat.div_lt_iff_lt_mul pd]
  constructor
  · intro e
    obtain ⟨⟨j,b⟩,inb,eq⟩ := List.mem_map.mp e
    obtain ⟨lo,hi⟩ := mem_cross.mp inb
    rw [((split_eq pd (List.mem_range.mp hi)).mp eq).1]
    exact List.mem_range.mp lo
  · intro e
    exact List.mem_map.mpr ⟨(i/D,i%D),mem_cross.mpr
      ⟨List.mem_range.mpr e,List.mem_range.mpr (Nat.mod_lt _ pd)⟩,
      (split_eq pd (Nat.mod_lt _ pd)).mpr ⟨rfl,rfl⟩⟩

/-- Exact weighted sum, one coordinate at a time. -/
theorem split_sum (L D : Nat) (pd : 0 < D) (f : Nat → Nat) :
    ((List.range (L*D)).map f).sum =
    ((cross (List.range L) (fun _ => List.range D)).map (fun x => f (D*x.1+x.2))).sum := by
  have h := ((split_perm L D pd).symm.map f).sum_nat
  rw [List.map_map] at h
  exact h

#print axioms line_spec
#print axioms line_count
#print axioms rect_mem
#print axioms grid_lower
#print axioms grid_upper
#print axioms split_perm
#print axioms split_sum

end Egyptian.FiniteSample
