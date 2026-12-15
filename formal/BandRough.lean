import BandMain

/-! Bound the rough harmonic moment without any prime product estimate.
Multiplication by all integers through z gives disjoint copies. -/
namespace Egyptian.RoughMean
open Egyptian.BandCharge Egyptian.Finite Egyptian.Selberg Egyptian.BalancedPacket
set_option autoImplicit false
set_option maxHeartbeats 1800000

def inv (b : Nat) : Rat := (↑b:Rat)⁻¹
def products (bs rs : List Nat) := (cross bs (fun _ => rs)).map fun x => x.1*x.2

theorem multiply (bs rs : List Nat) :
    S (products bs rs) inv = S bs inv * S rs inv := by
  induction bs with
  | nil => simp [products,cross,Rat.zero_mul]
  | cons b bs ih =>
    have split : products (b::bs) rs = rs.map (fun r => b*r) ++ products bs rs := by
      simp [products,cross,Function.comp_def]
    rw [split,Selberg.join,ih,Selberg.cons,Rat.add_mul]
    have a : S (rs.map fun r => b*r) inv = S rs (fun r => inv b * inv r) := by
      unfold S inv
      simp only [List.map_map,Function.comp_def,Rat.natCast_mul,Rat.inv_mul_rev]
      simp only [Rat.mul_comm (↑b:Rat)⁻¹]
    rw [a,smul]

theorem products_nd {bs rs : List Nat} (nb : bs.Nodup) (nr : rs.Nodup)
    (c : ∀ b ∈ bs, ∀ r ∈ rs, Nat.Coprime b r)
    (p : ∀ b ∈ bs, 0 < b) : (products bs rs).Nodup := by
  apply ndmap (ndcross nb (fun _ => nr))
  rintro ⟨b,r⟩ a ⟨d,t⟩ e h
  obtain ⟨hb,hr⟩ := mem_cross.mp a
  obtain ⟨hd,ht⟩ := mem_cross.mp e
  change b*r=d*t at h
  have eq : b = d := Nat.dvd_antisymm
    ((c b hb t ht).dvd_of_dvd_mul_right (h ▸ Nat.dvd_mul_right b r))
    ((c d hd r hr).dvd_of_dvd_mul_right (h.symm ▸ Nat.dvd_mul_right d t))
  subst d
  rw [Nat.eq_of_mul_eq_mul_left (p b hb) h]

theorem inv_nn {a : Nat} (h : 0 < a) : 0 ≤ inv a :=
  Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr h))

theorem product_bound (z T : Nat) :
    S (pos z) inv * S (rough T z) inv ≤ S (pos (z*T)) inv := by
  have nr : (rough T z).Nodup := (ndpos _).filter _
  have c : ∀ b ∈ pos z, ∀ r ∈ rough T z, Nat.Coprime b r := by
    intro b hb r hr
    obtain ⟨p,s⟩ := mem_pos.mp hb
    exact cop (smooth_iff.mpr ⟨p,s,fun _ d _ => Nat.le_trans (Nat.le_of_dvd p d) s⟩) hr
  have nd := products_nd (ndpos z) nr c (fun _ hb => (mem_pos.mp hb).1)
  have sub : products (pos z) (rough T z) ⊆ pos (z*T) := by
    intro n hn
    obtain ⟨⟨b,r⟩,e,rfl⟩ := List.mem_map.mp hn
    obtain ⟨hb,hr⟩ := mem_cross.mp e
    obtain ⟨a,u⟩ := mem_pos.mp hb
    obtain ⟨g,v,_⟩ := rough_spec.mp hr
    exact mem_pos.mpr ⟨Nat.mul_pos a g,Nat.mul_le_mul u v⟩
  rw [← multiply,subset_sum (ndpos _) nd sub]
  apply Selberg.mono
  intro a ha
  split
  · exact Rat.le_refl
  · exact inv_nn (mem_pos.mp ha).1

theorem half {m : Nat} (h : 0 < m) :
    (1/2:Rat) ≤ S (List.range' (1+m) m) inv := by
  have a : ∀ k ∈ List.range' (1+m) m, inv (2*m) ≤ inv k := by
    intro k hk
    have u := List.mem_range'_1.mp hk
    simpa only [inv,Harmonic.recp,Rat.div_def,Rat.one_mul] using
      Harmonic.decreasing (n:=k) (m:=2*m) (by omega) (by omega)
  have v := lower _ _ _ a
  rw [List.length_range',inv,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm,
    ← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h)),Rat.one_mul] at v
  simpa only [Rat.natCast_ofNat,Rat.div_def,Rat.one_mul] using v

theorem low (s : Nat) :
    (↑s:Rat) * (1/2:Rat) ≤ S (pos (2^s)) inv := by
  have e : (pos (2^s)).Perm (List.range' 1 (2^s)) := by
    apply (List.perm_ext_iff_of_nodup (ndpos _) List.nodup_range').mpr
    intro n
    rw [mem_pos,List.mem_range'_1]
    omega
  rw [Selberg.same_sum inv e]
  clear e
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    have l := half (m:=2^s) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ,Nat.mul_two,← List.range'_append_1,Selberg.join,Rat.natCast_add,
      Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr l)

theorem reciprocal (s t : Nat) :
    ((↑s:Rat)*(1/2:Rat)) * S (rough (2^t) (2^s)) inv ≤ ↑(s+t+1) := by
  have u := product_bound (2^s) (2^t)
  rw [← Nat.pow_add] at u
  have b : 0 ≤ S (rough (2^t) (2^s)) inv :=
    s_nn (fun _ h => inv_nn (rough_spec.mp h).1)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (low s) b)
    (Rat.le_trans u (BalancedMoment.harmonic _))

def ratio (s t : Nat) : Rat := (↑s*(1/2:Rat))⁻¹ * ↑(s+t+1)

theorem bound {s : Nat} (h : 0 < s) (t j : Nat) :
    S (rough (2^t) (2^s)) (weight j) ≤ ratio s t ^ (2^j) := by
  have p := Rat.mul_pos (Rat.natCast_pos.mpr h) (by decide +kernel : (0:Rat) < 1/2)
  have a := Rat.mul_le_mul_of_nonneg_left (reciprocal s t) (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul] at a
  have b : 0 ≤ S (rough (2^t) (2^s)) inv :=
    s_nn (fun _ hr => inv_nn (rough_spec.mp hr).1)
  exact Rat.le_trans (rough_moment _ _ _) (MomentWords.pow_mono b a _)

/-- A linear ratio hypothesis avoids expanding large fixed exponents. -/
theorem bounded {s t C : Nat} (h : 0 < s) (e : 2*(s+t+1) ≤ s*C) (j : Nat) :
    S (rough (2^t) (2^s)) (weight j) ≤ (↑C:Rat) ^ (2^j) := by
  have a : (↑s:Rat)*(1/2:Rat)*↑C ≥ ↑(s+t+1) := by
    apply Rat.le_of_mul_le_mul_left _ (by decide : (0:Rat) < 2)
    have u := Rat.natCast_le_natCast.mpr e
    rw [Rat.natCast_mul,Rat.natCast_mul s C,Rat.natCast_ofNat] at u
    have v : (2:Rat)*(1/2)=1 := by decide +kernel
    grind
  have r := Rat.le_trans (reciprocal s t) a
  have b : 0 ≤ S (rough (2^t) (2^s)) inv :=
    s_nn (fun _ hr => inv_nn (rough_spec.mp hr).1)
  exact Rat.le_trans (rough_moment _ _ _) (MomentWords.pow_mono b (Rat.le_of_mul_le_mul_left r
    (Rat.mul_pos (Rat.natCast_pos.mpr h) (by decide +kernel : (0:Rat) < 1/2))) _)

theorem parameter {n d t c : Nat} (p : 0 < d) (h : d ≤ n) (size : t ≤ c*n) (j : Nat) :
    S (rough (2^t) (2^(n/d))) (weight j) ≤ (↑(4*(c+2)*d:Nat):Rat) ^ (2^j) := by
  have a := Nat.div_pos h p
  apply bounded a
  have b : n ≤ 2*(n/d)*d := by
    have u := Nat.lt_mul_div_succ n p
    have v := Nat.le_mul_of_pos_left d a
    rw [Nat.mul_succ,Nat.mul_comm d (n/d)] at u
    rw [Nat.mul_assoc]
    omega
  have z := Nat.div_le_self n d
  have f : n/d+t+1 ≤ (c+2)*n := by rw [Nat.add_mul];omega
  have g := Nat.le_trans f (Nat.mul_le_mul_left _ b)
  rw [show n/d*(4*(c+2)*d)=2*((c+2)*(2*(n/d)*d)) by grind]
  exact Nat.mul_le_mul_left 2 g

#print axioms products_nd
#print axioms product_bound
#print axioms reciprocal
#print axioms bound
#print axioms parameter
end Egyptian.RoughMean
