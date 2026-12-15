import BandCharge
import BalancedMoment

/-! Split the main contribution into a smooth weighted divisor sum and a
rough harmonic moment, keeping separate choices of window in every row. -/
namespace Egyptian.BandCharge
open Egyptian.BandPair Egyptian.BalancedPacket
open Egyptian.Selberg Egyptian.FirstBases Egyptian.BlockDivisors
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Egyptian.BalancedSum
open Egyptian.Finite

variable {i j z M R b : Nat} {x : Pair}

theorem item_nn (b r : Nat) (x : Pair) : 0 ≤ item b 62 x r := by
  unfold item
  split
  · exact Rat.natCast_nonneg
  · exact Rat.le_refl

theorem packet_cost (large : 20 ≤ i+j) (hx : x ∈ grid (2^i) (2^j))
    (fac : M*R = number x) (hr : ∀ p, p ∣ R → prime p = true → z < p) (d : b ∣ M) :
    (tau R : Rat) ≤ ↑(2^60:Nat) * S (rough (2^((i+j)/4)) z) (item b 62 x) := by
  obtain ⟨a,D⟩ := x
  obtain ⟨u,v⟩ := mem_cross.mp hx
  have ha := (List.mem_range'_1.mp u).2
  have hd := (List.mem_range'_1.mp v).2
  have pn : 0 < number (a,D) := Nat.succ_pos _
  have dn : R ∣ number (a,D) := fac ▸ Nat.dvd_mul_left R M
  have pr := Nat.pos_of_dvd_of_pos dn pn
  have s := BalancedPacket.actual (i:=i) (j:=j) (a:=a) (D:=D) (l:=R)
    (by omega) (by omega) large dn
  refine Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_self_pow (by decide) _) s)) ?_
  rw [Rat.natCast_mul,BalancedMoment.cast_sum]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  let T := 2^((i+j)/4)
  change S (packets R T) (fun r => ↑(tau r ^ 62)) ≤ _
  have nr : (packets R T).Nodup := (dnd _).filter _
  have nt : (rough T z).Nodup := (ndpos _).filter _
  rw [subset_sum nt nr (rough_packets pr hr)]
  apply Selberg.mono
  intro r _
  split
  · rename_i e
    have dr := (dv pr).mp (List.mem_filter.mp e).1
    have div : b*r ∣ number (a,D) := fac ▸ Nat.mul_dvd_mul d dr
    rw [item,ite_eq_left div]
    exact Rat.le_refl
  · exact item_nn _ _ _

def multiplier (bs : List BandPair.Band) (rs : List Nat) (x : Pair) (b : Nat) : Rat :=
  discountWeight bs b * S rs (item b 62 x)

theorem s_nn {l : List Nat} {f : Nat → Rat} (h : ∀ r ∈ l, 0 ≤ f r) : 0 ≤ S l f := by
  rw [← Selberg.zero l]
  exact Selberg.mono h

theorem multiplier_nn (bs : List BandPair.Band) (rs : List Nat) (x : Pair) (b : Nat) :
    0 ≤ multiplier bs rs x b :=
  Rat.mul_nonneg (nn _ _) (s_nn (fun r _ => item_nn _ r _))

theorem point {i j M R w z : Nat} {bs : List BandPair.Band} {x : Pair} {xs ls : List Nat}
    (large : 20 ≤ i+j) (hx : x ∈ grid (2^i) (2^j))
    (fac : M*R = number x) (hr : ∀ p, p ∣ R → prime p = true → z < p)
    (gap : Sparse (2^w) bs) (nd : xs.Nodup) (sub : xs ⊆ dvs (number x))
    (hw : narrow w xs) (nl : ls.Nodup) (cover : dvs M ⊆ ls) :
    (xs.length:Rat) ≤ ↑(2^60:Nat) * S ls (multiplier bs (rough (2^((i+j)/4)) z) x) := by
  have pn : 0 < number x := Nat.succ_pos _
  refine Rat.le_trans (charge pn fac gap nd sub hw) ?_
  rw [Rat.mul_comm _ (↑(tau R):Rat),← smul,subset_sum nl (dnd _) cover,← smul]
  apply Selberg.mono
  intro b hb
  split
  · rename_i e
    have d := (dv (Nat.pos_of_dvd_of_pos (show M ∣ number x from ⟨R,fac.symm⟩) pn)).mp e
    have a := Rat.mul_le_mul_of_nonneg_left (packet_cost large hx fac hr d) (nn bs b)
    unfold multiplier
    rw [Rat.mul_comm (↑(tau R):Rat),← Rat.mul_assoc,Rat.mul_comm (↑(2^60:Nat):Rat),Rat.mul_assoc]
    exact a
  · exact Rat.mul_nonneg Rat.natCast_nonneg (multiplier_nn _ _ _ _)

def factor (bs : List BandPair.Band) (b : Nat) : Rat :=
  discountWeight bs b * (↑b:Rat)⁻¹

theorem column {A B b : Nat} (bs : List BandPair.Band) (rs : List Nat)
    (pb : 0 < b) (s : b ≤ B)
    (v : ∀ r ∈ rs, 0 < r ∧ Nat.Coprime b r ∧ b*r ≤ max A B) :
    total (grid A B) (fun x => multiplier bs rs x b) ≤
      (↑(6*A*B) * S rs (weight 63)) * factor bs b := by
  unfold multiplier factor
  rw [scalar]
  have e := combined pb s rs v 62
  have p := Rat.natCast_pos.mpr pb
  have a := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul] at a
  have u := Rat.mul_le_mul_of_nonneg_left a (nn bs b)
  change discountWeight bs b * _ ≤ discountWeight bs b * ((↑b:Rat)⁻¹ * (↑(6*A*B)*S rs (weight 63))) at u
  grind

theorem sum_columns {A B : Nat} (bs : List BandPair.Band) {ls rs : List Nat}
    (h : ∀ b ∈ ls, 0 < b ∧ b ≤ B ∧ ∀ r ∈ rs, 0 < r ∧ Nat.Coprime b r ∧ b*r ≤ max A B) :
    total (grid A B) (fun x => S ls (multiplier bs rs x)) ≤
      (↑(6*A*B) * S rs (weight 63)) * S ls (factor bs) := by
  rw [BalancedSum.flip,← smul]
  apply Selberg.mono
  intro b hb
  have v := h b hb
  exact column bs rs v.1 v.2.1 v.2.2

def Smooth (b z : Nat) : Prop := ∀ p, p ∣ b → prime p = true → p ≤ z
def smooth (H z : Nat) := (pos H).filter fun b => (dvs b).all fun p =>
  !(prime p) || decide (p ≤ z)

theorem smooth_iff {b H z : Nat} :
    b ∈ smooth H z ↔ 0 < b ∧ b ≤ H ∧ Smooth b z := by
  simp only [smooth,List.mem_filter,mem_pos,List.all_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,h⟩,q⟩
    refine ⟨p,h,fun a d e => ?_⟩
    exact (q a ((dv p).mpr d)).resolve_left (by simp [e])
  · rintro ⟨p,h,q⟩
    refine ⟨⟨p,h⟩,fun a d => ?_⟩
    cases e : prime a with
    | false => exact .inl rfl
    | true => exact .inr (q a ((dv p).mp d) e)

theorem cop {H T z b r : Nat} (hb : b ∈ smooth H z) (hr : r ∈ rough T z) :
    Nat.Coprime b r := by
  obtain ⟨p,_,q⟩ := smooth_iff.mp hb
  obtain ⟨_,_,v⟩ := rough_spec.mp hr
  unfold Nat.Coprime
  have a := Nat.gcd_pos_of_pos_left r p
  by_cases s : 1 < Nat.gcd b r
  · obtain ⟨d,pr,dv⟩ := MeanDensity.Composite.primeFactor _ s
    have e := (prime_spec d).mpr pr
    exact False.elim (Nat.not_lt_of_ge (q d (Nat.dvd_trans dv (Nat.gcd_dvd_left b r)) e)
      (v d (Nat.dvd_trans dv (Nat.gcd_dvd_right b r)) e))
  · omega

def Small (H z N : Nat) : Prop :=
  ∃ M R, M*R = N ∧ M ≤ H ∧ Smooth M z ∧ (∀ p, p ∣ R → prime p = true → z < p)

theorem cover {H z M : Nat} (pm : 0 < M) (h : M ≤ H) (s : Smooth M z) :
    dvs M ⊆ smooth H z := by
  intro b hb
  have d := (dv pm).mp hb
  exact smooth_iff.mpr ⟨Nat.pos_of_dvd_of_pos d pm,Nat.le_trans (Nat.le_of_dvd pm d) h,
    fun p hp => s p (Nat.dvd_trans hp d)⟩

def sample (f : Nat → Nat → Nat → Bool) (x : Pair) := selected f x.1 x.2
noncomputable def mainCount (f : Nat → Nat → Nat → Bool) (H z : Nat) (x : Pair) : Rat := by
  classical
  exact if Small H z (number x) then ↑(sample f x).length else 0

theorem main_point {i j w H z : Nat} {f : Nat → Nat → Nat → Bool} {bs : List BandPair.Band}
    {x : Pair} (large : 20 ≤ i+j) (hx : x ∈ grid (2^i) (2^j))
    (hw : narrow w (sample f x)) (sep : Sparse (2^w) bs) :
    mainCount f H z x ≤ ↑(2^60:Nat) *
      S (smooth H z) (multiplier bs (rough (2^((i+j)/4)) z) x) := by
  unfold mainCount
  split
  · rename_i yes
    obtain ⟨M,R,fac,h,s,r⟩ := yes
    have pn : 0 < number x := Nat.succ_pos _
    have pm := Nat.pos_of_dvd_of_pos (show M ∣ number x from ⟨R,fac.symm⟩) pn
    exact point large hx fac r sep (selected_nd f x.1 x.2) (fun _ a => (List.mem_filter.mp a).1) hw
      ((ndpos _).filter _) (cover pm h s)
  · exact Rat.mul_nonneg Rat.natCast_nonneg (s_nn (fun _ _ => multiplier_nn _ _ _ _))

/-- Finite product bound for all samples whose smooth part is at most H. -/
theorem main {i j w H z : Nat} {bs : List BandPair.Band} {f : Nat → Nat → Nat → Bool}
    (large : 20 ≤ i+j) (sep : Sparse (2^w) bs)
    (size : H ≤ 2^j) (room : H*2^((i+j)/4) ≤ max (2^i) (2^j))
    (hw : ∀ x ∈ grid (2^i) (2^j), narrow w (sample f x)) :
    total (grid (2^i) (2^j)) (mainCount f H z) ≤ ↑(2^60:Nat) *
      (↑(6*2^i*2^j:Nat) * S (rough (2^((i+j)/4)) z) (weight 63) *
        S (smooth H z) (factor bs)) := by
  refine Rat.le_trans (many (fun x hx => main_point (H:=H) (z:=z) large hx (hw x hx) sep)) ?_
  rw [scalar]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  apply sum_columns
  intro b hb
  obtain ⟨p,s,_⟩ := smooth_iff.mp hb
  refine ⟨p,Nat.le_trans s size,?_⟩
  intro r hr
  obtain ⟨q,t,_⟩ := rough_spec.mp hr
  exact ⟨q,cop hb hr,Nat.le_trans (Nat.mul_le_mul s t) room⟩

#print axioms packet_cost
#print axioms point
#print axioms sum_columns
#print axioms main
end Egyptian.BandCharge
