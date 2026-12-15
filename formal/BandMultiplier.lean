import BandRough
import BandTail

/-! A weighted multiplication estimate for the next step of Lemma 5.1.
    Development after dev.5. No new axioms or external imports. -/
namespace Egyptian.BandStep
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BandPair Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {b r X y Y : Nat} {bs : List BandPair.Band}

def miss (X y Y : Nat) := (pos X).filter (fun b => !(hit b (y,Y)))

theorem separate (hb : b ∈ miss X y Y) (hr : r ∈ rough Y y) :
    Nat.Coprime b r := by
  obtain ⟨h,n⟩ := List.mem_filter.mp hb
  have p := (mem_pos.mp h).1
  obtain ⟨a,t,v⟩ := rough_spec.mp hr
  unfold Nat.Coprime
  have g := Nat.gcd_pos_of_pos_left r p
  by_cases s : 1 < Nat.gcd b r
  · obtain ⟨d,pr,dv'⟩ := MeanDensity.Composite.primeFactor _ s
    have e := (prime_spec d).mpr pr
    have dr := Nat.dvd_trans dv' (Nat.gcd_dvd_right b r)
    have u : hit b (y,Y) = true := (hit_iff p).mpr
      ⟨d,Nat.dvd_trans dv' (Nat.gcd_dvd_left b r),e,v d dr e,Nat.le_trans (Nat.le_of_dvd a dr) t⟩
    simp [u] at n
  · omega

theorem stable (pb : 0 < b) (pr : 0 < r) (le : r ≤ Y) (hi : ∀ c ∈ bs, Y ≤ c.1) :
    BandPair.count (b*r) bs = BandPair.count b bs := by
  unfold BandPair.count
  induction bs with
  | nil => rfl
  | cons c cs ih =>
    have e : hit (b*r) c = hit b c := by
      apply Bool.eq_iff_iff.mpr
      rw [hit_iff (Nat.mul_pos pb pr),hit_iff pb]
      constructor
      · rintro ⟨p,d,a,l,u⟩
        have nd : ¬p ∣ r := fun z => Nat.not_lt_of_ge
          (Nat.le_trans (Nat.le_of_dvd pr z) (Nat.le_trans le (hi c List.mem_cons_self))) l
        exact ⟨p,((Split.cop a r).mpr nd).dvd_of_dvd_mul_right d,a,l,u⟩
      · rintro ⟨p,d,a,l,u⟩
        exact ⟨p,Nat.dvd_trans d (Nat.dvd_mul_right b r),a,l,u⟩
    rw [List.filter_cons,List.filter_cons,e]
    have f := ih (fun a h => hi a (List.mem_cons_of_mem _ h))
    split <;> simp only [List.length_cons,f]

theorem weighted {xs rs : List Nat} (px : ∀ b ∈ xs, 0 < b)
    (range : ∀ r ∈ rs, 0 < r ∧ r ≤ Y) (hi : ∀ c ∈ bs, Y ≤ c.1) :
    S (products xs rs) (factor bs) = S xs (factor bs) * S rs inv := by
  induction xs with
  | nil => simp [products,cross,Rat.zero_mul]
  | cons b xs ih =>
    have split : products (b::xs) rs = rs.map (fun r => b*r) ++ products xs rs := by
      simp [products,cross,Function.comp_def]
    rw [split,Selberg.join,ih (fun a h => px a (List.mem_cons_of_mem _ h)),Selberg.cons,
      Rat.add_mul]
    have e : S (rs.map fun r => b*r) (factor bs) = S rs (fun r => factor bs b * inv r) := by
      unfold S
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro r hr
      have a := stable (px b List.mem_cons_self) (range r hr).1 (range r hr).2 hi
      simp only [Function.comp_def,factor,discountWeight,inv,a,Rat.natCast_mul,Rat.inv_mul_rev,
        Rat.mul_assoc]
      rw [Rat.mul_comm (↑r:Rat)⁻¹]
    rw [e,smul]

theorem avoidance (X y Y : Nat) (hi : ∀ c ∈ bs, Y ≤ c.1) :
    S (miss X y Y) (factor bs) * S (rough Y y) inv ≤ S (pos (X*Y)) (factor bs) := by
  have nb : (miss X y Y).Nodup := (ndpos _).filter _
  have nr : (rough Y y).Nodup := (ndpos _).filter _
  have p : ∀ b ∈ miss X y Y, 0 < b := fun b h => (mem_pos.mp (List.mem_filter.mp h).1).1
  have t : ∀ r ∈ rough Y y, 0 < r ∧ r ≤ Y :=
    fun r h => ⟨(rough_spec.mp h).1,(rough_spec.mp h).2.1⟩
  have nd := products_nd nb nr (fun _ h _ k => separate h k) p
  have sub : products (miss X y Y) (rough Y y) ⊆ pos (X*Y) := by
    intro n hn
    obtain ⟨⟨b,r⟩,e,rfl⟩ := List.mem_map.mp hn
    obtain ⟨hb,hr⟩ := mem_cross.mp e
    obtain ⟨a,u⟩ := mem_pos.mp (List.mem_filter.mp hb).1
    exact mem_pos.mpr ⟨Nat.mul_pos a (t r hr).1,Nat.mul_le_mul u (t r hr).2⟩
  rw [← weighted p t hi,subset_sum (ndpos _) nd sub]
  apply Selberg.mono
  intro a ha
  split
  · exact Rat.le_refl
  · exact Rat.mul_nonneg (nn _ _) (inv_nn (mem_pos.mp ha).1)

theorem split_cost (xs : List Nat) (bs : List BandPair.Band) (c : BandPair.Band) :
    3 * S xs (factor (c::bs)) =
      2 * S xs (factor bs) + S (xs.filter (fun b => !(hit b c))) (factor bs) := by
  have q : (3:Rat)*(2/3)=2 := by decide +kernel
  induction xs with
  | nil => simp [S,Rat.zero_add]
  | cons b xs ih =>
    rw [Selberg.cons,Selberg.cons,List.filter_cons,Rat.mul_add,Rat.mul_add,ih]
    cases e : hit b c
    · have t : factor (c::bs) b = factor bs b := by
        simp [factor,discountWeight,BandPair.count,e]
      simp only [Bool.not_false,ite_true,Selberg.cons,t]
      grind
    · have t : factor (c::bs) b = factor bs b * (2/3) := by
        simp only [factor,discountWeight,BandPair.count,List.filter_cons,e,ite_true,List.length_cons,
          Rat.pow_succ]
        grind
      simp only [Bool.not_true,Bool.false_eq_true,ite_false,t]
      grind

theorem positive {xs : List Nat} (h : ∀ b ∈ xs, 0 < b) (bs : List BandPair.Band) :
    0 ≤ S xs (factor bs) :=
  s_nn (fun b hb => Rat.mul_nonneg (nn _ _) (inv_nn (h b hb)))

theorem enlarge {xs : List Nat} (nd : xs.Nodup) (sub : xs ⊆ pos X) (bs : List BandPair.Band) :
    S xs (factor bs) ≤ S (pos X) (factor bs) := by
  rw [subset_sum (ndpos _) nd sub]
  apply Selberg.mono
  intro a ha
  split
  · exact Rat.le_refl
  · exact Rat.mul_nonneg (nn _ _) (inv_nn (mem_pos.mp ha).1)

theorem one_band (X y Y : Nat) (h : 0 < Y) (hi : ∀ c ∈ bs, Y ≤ c.1)
    (mass : 2 ≤ S (rough Y y) inv) :
    S (pos X) (factor ((y,Y)::bs)) ≤ (5/6:Rat) * S (pos (X*Y)) (factor bs) := by
  have p : 0 ≤ S (miss X y Y) (factor bs) :=
    positive (fun _ h => (mem_pos.mp (List.mem_filter.mp h).1).1) _
  have a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left mass p) (avoidance X y Y hi)
  have sub : pos X ⊆ pos (X*Y) := by
    intro b hb
    obtain ⟨u,v⟩ := mem_pos.mp hb
    exact mem_pos.mpr ⟨u,Nat.le_trans v (Nat.le_mul_of_pos_right X h)⟩
  have t := enlarge (ndpos X) sub bs
  have e := split_cost (pos X) bs (y,Y)
  change 3 * _ = 2 * _ + S (miss X y Y) (factor bs) at e
  have f : (6:Rat)*(5/6)=5 := by decide +kernel
  grind

theorem cover_cost (Y y : Nat) :
    S (pos Y) inv ≤ S (smooth Y y) inv * S (rough Y y) inv := by
  have nb : (smooth Y y).Nodup := (ndpos _).filter _
  have nr : (rough Y y).Nodup := (ndpos _).filter _
  have nd := products_nd nb nr (fun _ h _ k => cop h k) (fun _ h => (smooth_iff.mp h).1)
  have sub : pos Y ⊆ products (smooth Y y) (rough Y y) := by
    intro n hn
    obtain ⟨a,t⟩ := mem_pos.mp hn
    obtain ⟨M,R,f,s,h⟩ := BandCharge.extract a y
    have d : M ∣ n := f ▸ Nat.dvd_mul_right M R
    have e : R ∣ n := f ▸ Nat.dvd_mul_left R M
    have m : M ∈ smooth Y y := smooth_iff.mpr
      ⟨Nat.pos_of_dvd_of_pos d a,Nat.le_trans (Nat.le_of_dvd a d) t,s⟩
    have r : R ∈ rough Y y := rough_spec.mpr
      ⟨Nat.pos_of_dvd_of_pos e a,Nat.le_trans (Nat.le_of_dvd a e) t,h⟩
    exact List.mem_map.mpr ⟨(M,R),mem_cross.mpr ⟨m,r⟩,f⟩
  rw [← multiply,subset_sum nd (ndpos _) sub]
  apply Selberg.mono
  intro n hn
  split
  · exact Rat.le_refl
  · obtain ⟨⟨b,r⟩,e,rfl⟩ := List.mem_map.mp hn
    obtain ⟨hb,hr⟩ := mem_cross.mp e
    exact inv_nn (Nat.mul_pos (smooth_iff.mp hb).1 (rough_spec.mp hr).1)

theorem mass_of_cap (Y y : Nat) (p : 0 < Y)
    (h : S (smooth Y y) inv * 2 ≤ S (pos Y) inv) :
    2 ≤ S (rough Y y) inv := by
  have sub : [1] ⊆ smooth Y y := by
    intro n e
    rw [List.mem_singleton.mp e]
    exact smooth_iff.mpr ⟨by decide,p,one_smooth y⟩
  have a : S [1] inv ≤ S (smooth Y y) inv := by
    have nd : (smooth Y y).Nodup := (ndpos _).filter _
    rw [subset_sum nd (by simp) sub]
    apply Selberg.mono
    intro n e
    split
    · exact Rat.le_refl
    · exact inv_nn (smooth_iff.mp e).1
  have f : 0 < S [1] inv := by decide +kernel
  have b : 0 < S (smooth Y y) inv := by grind
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h (cover_cost Y y))
    (Rat.le_of_lt (Rat.inv_pos.mpr b))
  rwa [← Rat.mul_assoc,← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt b),Rat.one_mul,
      Rat.one_mul] at q

theorem later {W : Nat} (g : Sparse W bs) : ∀ c ∈ bs, W ≤ c.1 := by
  induction bs generalizing W with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨u,v,t⟩ := g
    intro c hc
    rcases List.mem_cons.mp hc with rfl|h
    · exact u
    · by_cases p : 0 < W
      · exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le p (Nat.le_trans u v)))
          (ih t c h)
      · omega

def expand : Nat → List BandPair.Band → Nat
  | X, [] => X
  | X, c::cs => expand (X*c.2) cs

def Caps (bs : List BandPair.Band) : Prop :=
  ∀ c ∈ bs, S (smooth c.2 c.1) inv * 2 ≤ S (pos c.2) inv

theorem all_bands {W : Nat} (X : Nat) (p : 0 < W) (g : Sparse W bs) (cap : Caps bs) :
    S (pos X) (factor bs) ≤ (5/6:Rat)^bs.length * S (pos (expand X bs)) inv := by
  induction bs generalizing W X with
  | nil =>
    simp only [expand,List.length_nil,Rat.pow_zero,Rat.one_mul]
    have a : factor [] = inv := by
      funext b
      simp [factor,discountWeight,BandPair.count,inv,Rat.one_mul]
    rw [a]
    exact Rat.le_refl
  | cons c bs ih =>
    obtain ⟨u,v,t⟩ := g
    have pc := Nat.lt_of_lt_of_le p (Nat.le_trans u v)
    have l : ∀ d ∈ bs, c.2 ≤ d.1 :=
      fun d h => Nat.le_trans (Nat.le_mul_of_pos_left _ p) (later t d h)
    have m := mass_of_cap _ _ pc (cap c List.mem_cons_self)
    have a := one_band X c.1 c.2 pc l m
    have b := ih (X*c.2) (Nat.mul_pos p pc) t (fun d h => cap d (List.mem_cons_of_mem _ h))
    rw [expand,List.length_cons,Rat.pow_succ,Rat.mul_comm _ (5/6:Rat),Rat.mul_assoc]
    exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left b (by decide +kernel))

theorem smooth_bound {W : Nat} (X z : Nat) (p : 0 < W) (g : Sparse W bs) (cap : Caps bs) :
    S (smooth X z) (factor bs) ≤ (5/6:Rat)^bs.length * S (pos (expand X bs)) inv :=
  Rat.le_trans (enlarge ((ndpos _).filter _) (fun _ h => (List.mem_filter.mp h).1) bs)
    (all_bands X p g cap)

def Concentrated (k : Nat) : Prop :=
  S (smooth (2^(256*k)) (2^k)) inv ≤ 2 * S (pos (2^(16*k))) inv

theorem cap_of_concentration {k : Nat} (p : 0 < k) (a : Concentrated k) :
    S (smooth (2^(256*k)) (2^k)) inv * 2 ≤ S (pos (2^(256*k))) inv := by
  unfold Concentrated at a
  have b : S (pos (2^(16*k))) inv ≤ ↑(16*k+1) := BalancedMoment.harmonic _
  have c := low (256*k)
  have d : (1:Rat) ≤ ↑k := by
    simpa using (Rat.natCast_le_natCast.mpr (show 1 ≤ k from p))
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at b c
  have e : (2:Rat)*(1/2)=1 := by decide +kernel
  grind

theorem caps_geometric {k : Nat} (p : 0 < k) (m : Nat)
    (h : ∀ v < m, Concentrated (1024^v*k)) :
    Caps (geometric 256 1024 k m) := by
  intro c hc
  obtain ⟨v,e⟩ := List.mem_iff_getElem?.mp hc
  have i : v < m := by
    rw [← geometric_length 256 1024 k m]
    exact List.getElem?_eq_some_iff.mp e |>.choose
  rw [geometric_at _ _ _ i] at e
  cases e
  exact cap_of_concentration (Nat.mul_pos (Nat.pow_pos (by decide)) p) (h v i)

theorem geometric_bound {k : Nat} (p : 0 < k) (X z m : Nat)
    (h : ∀ v < m, Concentrated (1024^v*k)) :
    S (smooth X z) (factor (geometric 256 1024 k m)) ≤
      (5/6:Rat)^m * S (pos (expand X (geometric 256 1024 k m))) inv := by
  have e := smooth_bound X z (Nat.pow_pos (by decide : 0 < 2))
    (geometric_sparse (by decide : 1 ≤ 256) (by decide : 256+1 ≤ 1024) (Nat.le_refl k) m)
    (caps_geometric p m h)
  rwa [geometric_length] at e

#print axioms separate
#print axioms stable
#print axioms weighted
#print axioms avoidance
#print axioms split_cost
#print axioms positive
#print axioms enlarge
#print axioms one_band
#print axioms cover_cost
#print axioms mass_of_cap
#print axioms later
#print axioms all_bands
#print axioms smooth_bound
#print axioms cap_of_concentration
#print axioms caps_geometric
#print axioms geometric_bound
end Egyptian.BandStep
