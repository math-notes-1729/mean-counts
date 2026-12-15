import Fibre

/-! Full ordered count at a prime, including p = 2. Positions, not
denominator values, are permuted. There are no distinctness hypotheses. -/
namespace Egyptian.Split
open Egyptian.Finite
def Full (p : Nat) (t : Triple) : Prop :=
  0 < p ∧ 0 < t.x ∧ 0 < t.y ∧ 0 < t.z ∧
  4*t.x*t.y*t.z = p*(t.y*t.z+t.x*(t.y+t.z))

def rot (t : Triple) : Triple := ⟨t.y,t.z,t.x⟩
def posI (p : Nat) (t : Triple) : Prop := p ∣ t.x ∧ ¬p ∣ t.y ∧ ¬p ∣ t.z
def posII (p : Nat) (t : Triple) : Prop := ¬p ∣ t.x ∧ p ∣ t.y ∧ p ∣ t.z
def fixed (p : Nat) (t : Triple) := Full p t ∧ (posI p t ∨ posII p t)

theorem turn {p : Nat} {t : Triple} (h : Full p t) : Full p (rot t) := by
  obtain ⟨hp,hx,hy,hz,e⟩ := h
  refine ⟨hp,hy,hz,hx,?_⟩
  simp only [rot]
  calc
    _ = 4*t.x*t.y*t.z := by grind
    _ = _ := e
    _ = _ := by grind

theorem cop {p : Nat} (hp : prime p = true) (n : Nat) :
    Nat.Coprime p n ↔ ¬p ∣ n := by
  obtain ⟨gt,pr⟩ := (prime_spec p).mp hp
  constructor
  · intro h hd
    have k := Nat.dvd_gcd (Nat.dvd_refl p) hd
    rw [h.gcd_eq_one] at k
    have := Nat.dvd_one.mp k
    omega
  · intro h
    rcases pr _ (Nat.gcd_dvd_left p n) with h1|h2
    · exact h1
    · have g := Nat.gcd_dvd_right p n
      rw [h2] at g
      contradiction

theorem one_divides {p : Nat} {t : Triple} (hp : prime p = true) (h : Full p t) :
    p ∣ t.x ∨ p ∣ t.y ∨ p ∣ t.z := by
  obtain ⟨_,_,_,_,e⟩ := h
  by_cases dx : p ∣ t.x
  · exact .inl dx
  by_cases dy : p ∣ t.y
  · exact .inr (.inl dy)
  by_cases dz : p ∣ t.z
  · exact .inr (.inr dz)
  have d : p ∣ 4*t.x*t.y*t.z := by rw [e]; exact Nat.dvd_mul_right _ _
  have d4 := ((cop hp _).mpr dx).dvd_of_dvd_mul_right
    (((cop hp _).mpr dy).dvd_of_dvd_mul_right (((cop hp _).mpr dz).dvd_of_dvd_mul_right d))
  have d2 : p ∣ 2 := by
    by_cases a : p ∣ 2
    · exact a
    · exact ((cop hp _).mpr a).dvd_of_dvd_mul_right (show p ∣ 2*2 from d4)
  have gt := ((prime_spec p).mp hp).1
  have pe : p=2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) d2) gt
  subst p
  have odd : ∀ a : Nat, ¬2 ∣ a → a % 2 = 1 := by
    intro a ha
    exact (Nat.mod_two_eq_zero_or_one a).resolve_left (fun h => ha (Nat.dvd_iff_mod_eq_zero.mpr h))
  have E : 2*t.x*t.y*t.z = t.y*t.z+t.x*(t.y+t.z) := by
    apply Nat.mul_left_cancel (show 0 < 2 by decide)
    rw [← e]
    grind
  have contr := congrArg (fun i => i%2) E
  have left : 2*t.x*t.y*t.z % 2 = 0 := by
    rw [Nat.mul_mod, Nat.mul_mod (2*t.x), Nat.mul_mod 2]
    simp
  have right : (t.y*t.z+t.x*(t.y+t.z))%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod t.x, Nat.add_mod t.y,
        odd _ dx,odd _ dy,odd _ dz]
  exact False.elim (by omega)

theorem not_all {p : Nat} {t : Triple} (h : Full p t) :
    ¬(p ∣ t.x ∧ p ∣ t.y ∧ p ∣ t.z) := by
  obtain ⟨_,hx,hy,hz,e⟩ := h
  rintro ⟨a,b,c⟩
  have u := Nat.mul_le_mul_right (t.y*t.z) (Nat.le_of_dvd hx a)
  have v := Nat.mul_le_mul_right (t.x*t.z) (Nat.le_of_dvd hy b)
  have w := Nat.mul_le_mul_right (t.x*t.y) (Nat.le_of_dvd hz c)
  have pp := Nat.mul_pos (Nat.mul_pos hx hy) hz
  grind

theorem alternatives {p : Nat} (hp : prime p = true) (t : Triple) :
    Full p t ↔ fixed p t ∨ fixed p (rot t) ∨ fixed p (rot (rot t)) := by
  constructor
  · intro h
    have a := one_divides hp h
    have b := not_all h
    have c := turn h
    have d := turn c
    unfold fixed
    rw [and_iff_right h, and_iff_right c, and_iff_right d]
    simp only [posI,posII,rot]
    grind
  · rintro (h | h | h)
    · exact h.1
    · exact turn (turn h.1)
    · exact turn h.1

theorem separated {p : Nat} {t : Triple} (h : fixed p t) : ¬ fixed p (rot t) := by
  intro h'
  have a := h.2
  have b := h'.2
  simp only [posI,posII,rot] at a b
  grind

theorem I_iff {p : Nat} (hp : prime p = true) (t : Triple) :
    IsI 4 p t ↔ Full p t ∧ posI p t := by
  rw [IsI,Nat.coprime_mul_iff_right,cop hp,cop hp]
  unfold Full posI
  grind

def orbit (l : List Triple) := l ++ l.map rot ++ l.map (fun t => rot (rot t))

theorem orbit_spec {p : Nat} (hp : prime p = true)
    {l : List Triple} (hl : ∀ t, t ∈ l ↔ fixed p t) (t : Triple) :
    t ∈ orbit l ↔ Full p t := by
  rw [alternatives hp,orbit,List.mem_append,List.mem_append,List.mem_map,List.mem_map]
  constructor
  · rintro ((h|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩)
    · exact .inl ((hl t).mp h)
    · exact .inr (.inr ((hl _).mp hs))
    · exact .inr (.inl ((hl _).mp hs))
  · rintro (h | h | h)
    · exact .inl (.inl ((hl _).mpr h))
    · exact .inr ⟨rot t,(hl _).mpr h,rfl⟩
    · exact .inl (.inr ⟨rot (rot t),(hl _).mpr h,rfl⟩)

theorem orbit_nd {p : Nat} {l : List Triple} (nd : l.Nodup)
    (hl : ∀ t, t ∈ l ↔ fixed p t) : (orbit l).Nodup := by
  have no : ∀ t ∈ l, rot t ∉ l := fun _ h g => separated ((hl _).mp h) ((hl _).mp g)
  have inj : ∀ x y, rot x = rot y → x = y :=
    fun _ _ h => congrArg (fun t => rot (rot t)) h
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨nd,ndmap nd (fun a _ b _ => inj a b),?_⟩,
    ndmap nd (fun _ _ _ _ eq => congrArg rot eq),?_⟩
  · rintro a ha b hb eq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    subst a
    exact no _ hc ha
  · rintro a ha b hb eq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    subst a
    rcases List.mem_append.mp ha with h|h
    · exact no _ h hc
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp h
      have := inj _ _ he
      subst d
      exact no _ hc hd

/-- No normalization factor is assumed. Given the exact Type II rows,
the full ordered count is three times the sum of the two counts. -/
theorem full_count {p : Nat} (hp : prime p = true) (ii all : List Triple)
    (ni : ii.Nodup) (na : all.Nodup)
    (hi : ∀ t, t ∈ ii ↔ Full p t ∧ posII p t)
    (ha : ∀ t, t ∈ all ↔ Full p t) :
    all.length = 3*(Boxes.F 4 p + ii.length) := by
  let l := Boxes.solutions 4 p ++ ii
  have hl : ∀ t, t ∈ l ↔ fixed p t := by
    intro t
    rw [List.mem_append,Boxes.spec,I_iff hp,hi]
    unfold fixed
    grind
  have nd : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Boxes.solutions_nd _ _, ni,?_⟩
    rintro a h b g rfl
    exact ((hi _).mp g).2.1 (((I_iff hp _).mp (Boxes.spec.mp h)).2.1)
  have eq := eq_len na (orbit_nd nd hl) (fun t => (ha t).trans (orbit_spec hp hl t).symm)
  rw [eq]
  simp only [orbit,List.length_append,List.length_map,l,Boxes.F]
  omega

#print axioms one_divides
#print axioms not_all
#print axioms alternatives
#print axioms full_count
end Egyptian.Split
