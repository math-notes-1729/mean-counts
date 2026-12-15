import Orbit
import SieveWeights

/-!
Section 4, squarefree intersections. Transport the exact class counts
of Orbit to the rational weights from SieveWeights. All counts here are
finite and unweighted. No analytic error estimate is assumed or deduced.
-/
namespace Egyptian.OrbitCRT
open Egyptian.Orbit Egyptian.Selberg Egyptian.Finite

variable {k p q : Nat}

theorem prime_equiv (p : Nat) : prime p = true ↔ PrimeMod p := prime_spec p

/-- The convention on c is unambiguous even when c=0. -/
theorem cast_zero [NeZero k] (c : Nat) : Fin.ofNat k c = 0 ↔ k ∣ c := by
  constructor
  · intro e
    exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val e)
  · intro d
    exact Fin.ext (Nat.mod_eq_zero_of_dvd d)

theorem cast_add [NeZero k] (a b : Nat) :
    Fin.ofNat k (a+b) = Fin.ofNat k a + Fin.ofNat k b :=
  Fin.ext (Nat.add_mod a b k)

theorem cast_mul [NeZero k] (a b : Nat) :
    Fin.ofNat k (a*b) = Fin.ofNat k a * Fin.ofNat k b :=
  Fin.ext (Nat.mul_mod a b k)

def red (p : Nat) [NeZero p] (x : Fin k) : Fin p := Fin.ofNat p x.val

theorem red_nat [NeZero k] [NeZero p] (d : p ∣ k) (a : Nat) :
    red p (Fin.ofNat k a) = Fin.ofNat p a :=
  Fin.ext (Nat.mod_mod_of_dvd a d)

theorem red_one [NeZero k] [NeZero p] (d : p ∣ k) : red p (1 : Fin k) = 1 :=
  red_nat d 1

theorem red_add [NeZero k] [NeZero p] (d : p ∣ k) (x y : Fin k) :
    red p (x+y) = red p x + red p y :=
  Fin.ext ((Nat.mod_mod_of_dvd _ d).trans (Nat.add_mod _ _ _))

theorem red_mul [NeZero k] [NeZero p] (d : p ∣ k) (x y : Fin k) :
    red p (x*y) = red p x * red p y :=
  Fin.ext ((Nat.mod_mod_of_dvd _ d).trans (Nat.mul_mod _ _ _))

private theorem sub_dvd {m n d : Nat} (h : m % d = n % d) : d ∣ m-n := by
  have a := Nat.mod_add_div m d
  have b := Nat.mod_add_div n d
  have e : m-n = d*(m/d)-d*(n/d) := by omega
  rw [e]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem reduce_inj [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    {x y : Fin (p*q)} (hp : red p x = red p y) (hq : red q x = red q y) : x = y := by
  have a : x.val % p = y.val % p := congrArg Fin.val hp
  have b : x.val % q = y.val % q := congrArg Fin.val hq
  have e := cp.mul_dvd_of_dvd_of_dvd (sub_dvd a) (sub_dvd b)
  have f := cp.mul_dvd_of_dvd_of_dvd (sub_dvd a.symm) (sub_dvd b.symm)
  have u := Nat.eq_zero_of_dvd_of_lt e (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)
  have v := Nat.eq_zero_of_dvd_of_lt f (Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt)
  exact Fin.ext (by omega)

/-- Surjectivity by injectivity and exact sizes on both sides. -/
theorem reduce_onto [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    (x : Fin p) (y : Fin q) : ∃ z : Fin (p*q), red p z = x ∧ red q z = y := by
  let f : Fin (p*q) → Fin p × Fin q := fun z => (red p z,red q z)
  let S := (List.finRange (p*q)).map f
  have inj : Function.Injective f := by
    intro a b e
    exact reduce_inj cp (congrArg Prod.fst e) (congrArg Prod.snd e)
  have nd : S.Nodup :=
    List.Pairwise.map (R:=fun a b => a ≠ b) f
      (fun _ _ ne h => ne (inj h)) (List.nodup_finRange _)
  obtain ⟨L,mem,_,len⟩ := (Count.allFin p).prod (Count.allFin q)
  have hit : (x,y) ∈ S := by
    apply Classical.byContradiction
    intro h
    have larger := List.nodup_cons.mpr (And.intro h nd)
    have sub : (x,y) :: S ⊆ L := fun z _ => (mem z).mpr ⟨trivial,trivial⟩
    have le := larger.length_le_of_subset sub
    simp only [S,List.length_cons,List.length_map,List.length_finRange,len] at le
    omega
  obtain ⟨z,_,e⟩ := List.mem_map.mp hit
  exact ⟨z,congrArg Prod.fst e,congrArg Prod.snd e⟩

def proj (p : Nat) [NeZero p] (l : Orbit.Label (Fin k)) : Orbit.Label (Fin p) :=
  ⟨red p l.a, red p l.D, red p l.t, red p l.h⟩

theorem proj_inj [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    {l r : Orbit.Label (Fin (p*q))} (hp : proj p l = proj p r) (hq : proj q l = proj q r) :
    l = r := by
  cases l
  cases r
  simp only [proj,Orbit.Label.mk.injEq] at hp hq ⊢
  exact ⟨reduce_inj cp hp.1 hq.1, reduce_inj cp hp.2.1 hq.2.1,
    reduce_inj cp hp.2.2.1 hq.2.2.1,reduce_inj cp hp.2.2.2 hq.2.2.2⟩

theorem proj_onto [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    (l : Orbit.Label (Fin p)) (r : Orbit.Label (Fin q)) :
    ∃ z : Orbit.Label (Fin (p*q)), proj p z = l ∧ proj q z = r := by
  obtain ⟨a,al,ar⟩ := reduce_onto cp l.a r.a
  obtain ⟨D,Dl,Dr⟩ := reduce_onto cp l.D r.D
  obtain ⟨t,tl,tr⟩ := reduce_onto cp l.t r.t
  obtain ⟨h,hl,hr⟩ := reduce_onto cp l.h r.h
  exact ⟨⟨a,D,t,h⟩,by simp only [proj,al,Dl,tl,hl],by simp only [proj,ar,Dr,tr,hr]⟩

theorem valid_mod [NeZero p] [NeZero k] (d : p ∣ k) (l : Orbit.Label (Fin k)) :
    (proj p l).Valid ↔ red p (l.t*l.h) = red p (1+l.a*l.a*l.D) := by
  simp only [proj,Orbit.Label.Valid,red_mul d,red_add d,red_one d]

theorem valid_product [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    (l : Orbit.Label (Fin (p*q))) :
    l.Valid ↔ (proj p l).Valid ∧ (proj q l).Valid := by
  rw [valid_mod (Nat.dvd_mul_right p q),valid_mod (Nat.dvd_mul_left q p)]
  exact ⟨fun e => ⟨congrArg (red p) e,congrArg (red q) e⟩,
    fun h => reduce_inj cp h.1 h.2⟩

def hit (c : Nat) (useH : Bool) [NeZero k] (l : Orbit.Label (Fin k)) : Prop :=
  Fin.ofNat k c*l.a*l.D = if useH then l.h else l.t

def bad (c : Nat) (useH : Bool) [NeZero k] (l : Orbit.Label (Fin k)) : Prop :=
  Forbidden (Fin.ofNat k c) useH l

theorem hit_mod [NeZero p] [NeZero k] (d : p ∣ k) (c : Nat) (useH : Bool)
    (l : Orbit.Label (Fin k)) :
    hit c useH (proj p l) ↔
      red p (Fin.ofNat k c*l.a*l.D) = red p (if useH then l.h else l.t) := by
  cases useH <;> simp only [hit,proj,red_mul d,red_nat d] <;> rfl

theorem bad_product [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    (c : Nat) (useH : Bool) (l : Orbit.Label (Fin (p*q))) :
    bad c useH l ↔ bad c useH (proj p l) ∧ bad c useH (proj q l) := by
  change l.Valid ∧ hit c useH l ↔
    ((proj p l).Valid ∧ hit c useH (proj p l)) ∧ ((proj q l).Valid ∧ hit c useH (proj q l))
  rw [valid_product cp,hit_mod (Nat.dvd_mul_right p q),hit_mod (Nat.dvd_mul_left q p)]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨⟨a,congrArg (red p) h⟩,⟨b,congrArg (red q) h⟩⟩
  · rintro ⟨⟨a,h⟩,⟨b,g⟩⟩
    exact ⟨⟨a,b⟩,reduce_inj cp h g⟩

theorem count_product [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    {P : Orbit.Label (Fin p) → Prop} {Q : Orbit.Label (Fin q) → Prop}
    {T : Orbit.Label (Fin (p*q)) → Prop} {m n : Nat}
    (h : Count P m) (j : Count Q n)
    (equiv : ∀ l, T l ↔ P (proj p l) ∧ Q (proj q l)) : Count T (m*n) := by
  apply (h.prod j).via (fun l => (proj p l,proj q l))
  · exact fun l hl => (equiv l).mp hl
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨z,ea,eb⟩ := proj_onto cp a b
    refine ⟨z,(equiv z).mpr ?_,Prod.ext ea eb⟩
    rw [ea,eb]
    exact ⟨ha,hb⟩
  · exact fun _ _ _ _ e => proj_inj cp (congrArg Prod.fst e) (congrArg Prod.snd e)

/-! Count ratios at one prime and at one, then multiply them by CRT.
Using the same Rat-valued g as the finite upper sieve avoids any
independence assumption for distinct support elements. -/

def Density (c : Nat) (useH : Bool) (k : Nat) [NeZero k] : Prop :=
  ∃ total removed : Nat, Count (Orbit.Label.Valid (R:=Fin k)) total ∧
    Count (bad (k:=k) c useH) removed ∧ 0 < total ∧
      (removed : Rat) = (total : Rat) * g c k

theorem local_count [NeZero p] (pr : prime p = true) (c : Nat) :
    (forbiddenCount p (Fin.ofNat p c) : Rat) =
      ((p*(p-1)*(p+1) : Nat) : Rat) * localG c p := by
  have gt := ((prime_spec p).mp pr).1
  have gt' : (1 : Rat) < ↑p := Rat.natCast_lt_natCast.mpr gt
  have add : (((p-1 : Nat) : Rat)+1) = ↑p := by
    rw [← Rat.natCast_ofNat (a:=1),← Rat.natCast_add,Nat.sub_add_cancel (by omega)]
  have pos : (0 : Rat) < ↑p+1 := by grind
  unfold forbiddenCount localG
  by_cases d : p ∣ c
  · rw [ite_eq_left ((cast_zero c).mpr d),ite_eq_left d]
    have eq := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt pos)
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  · rw [ite_eq_right (mt (cast_zero c).mp d),ite_eq_right d]
    have pos' := Rat.mul_pos (show (0 : Rat) < ↑p by grind) pos
    have eq := Rat.div_mul_cancel (a:=(p:Rat)-1) (Rat.ne_of_gt pos')
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem density_prime [NeZero p] (pr : prime p = true) (c : Nat) (useH : Bool) :
    Density c useH p := by
  have hp := (prime_equiv p).mp pr
  refine ⟨_,_,hp.count_labels,hp.count_forbidden (Fin.ofNat p c) useH,?_,?_⟩
  · have gt := hp.1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · rw [g,extW_prime _ pr]
    exact local_count pr c

private theorem mod_one_eq (l : Orbit.Label (Fin 1)) :
    l = ⟨0,0,0,0⟩ := by
  cases l
  simp only [Orbit.Label.mk.injEq]
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

theorem density_one (c : Nat) (useH : Bool) : Density c useH 1 := by
  let l : Orbit.Label (Fin 1) := ⟨0,0,0,0⟩
  have eq (x y : Fin 1) : x = y := Fin.ext (by omega)
  have ok : l.Valid := eq _ _
  have b : bad c useH l := ⟨ok,eq _ _⟩
  refine ⟨1,1,Count.singleton ok (fun x _ => mod_one_eq x),
    Count.singleton b (fun x _ => mod_one_eq x),by decide,?_⟩
  rw [g,extW_one,Rat.mul_one]

theorem density_product [NeZero p] [NeZero q] (cp : Nat.Coprime p q)
    {c : Nat} {useH : Bool} (a : Density c useH p) (b' : Density c useH q) :
    Density c useH (p*q) := by
  obtain ⟨t,b,ct,cb,pt,eq⟩ := a
  obtain ⟨u,d,cu,cd,pu,er⟩ := b'
  refine ⟨t*u,b*d,count_product cp ct cu (valid_product cp),
    count_product cp cb cd (bad_product cp c useH),Nat.mul_pos pt pu,?_⟩
  rw [Rat.natCast_mul,Rat.natCast_mul,eq,er]
  unfold g
  rw [extW_mul]
  grind

def SqFree (d : Nat) : Prop := ∀ a b : Nat, d = a*b → Nat.Coprime a b

theorem sqfree_divisor (sf : SqFree k) (d : q ∣ k) : SqFree q := by
  rintro a b rfl
  obtain ⟨r,e⟩ := d
  exact (Nat.coprime_mul_iff_right.mp (sf a (b*r) (e.trans (Nat.mul_assoc _ _ _)))).1

private theorem strip_prime {i m : Nat} (sf : SqFree i) (pr : prime p = true)
    (pm : p ∣ m) (d : i ∣ p*m) : i ∣ m := by
  by_cases h : p ∣ i
  · obtain ⟨r,e⟩ := h
    have cp := sf p r e
    have pp := ((prime_spec p).mp pr).1
    rw [e] at d ⊢
    exact cp.mul_dvd_of_dvd_of_dvd pm (Nat.dvd_of_mul_dvd_mul_left (by omega) d)
  · exact ((Split.cop pr i).mpr h).symm.dvd_of_dvd_mul_left d

theorem sqfree_lcm {i j : Nat} (pi : 0 < i) (pj : 0 < j)
    (si : SqFree i) (sj : SqFree j) : SqFree (Nat.lcm i j) := by
  intro a b e
  have pos := Nat.lcm_pos pi pj
  have hab : 0 < a*b := e ▸ pos
  have gp := Nat.gcd_pos_of_pos_right a (Nat.pos_of_mul_pos_left hab)
  apply Classical.byContradiction
  intro no
  have ne : Nat.gcd a b ≠ 1 := no
  obtain ⟨r,pr,dr⟩ := factor_prime (Nat.gcd a b) (by omega)
  have gt := ((prime_spec r).mp pr).1
  have da := Nat.dvd_trans dr (Nat.gcd_dvd_left _ _)
  have db := Nat.dvd_trans dr (Nat.gcd_dvd_right _ _)
  obtain ⟨v,av⟩ := da
  have lv : Nat.lcm i j = r*(v*b) := by rw [e,av,Nat.mul_assoc]
  have rv : r ∣ v*b := Nat.dvd_trans db (Nat.dvd_mul_left b v)
  have di := Nat.dvd_lcm_left i j
  have dj := Nat.dvd_lcm_right i j
  rw [lv] at di dj pos
  have d := Nat.lcm_dvd (strip_prime si pr rv di) (strip_prime sj pr rv dj)
  rw [lv] at d
  have hv := Nat.pos_of_mul_pos_left pos
  have le := Nat.le_of_dvd hv d
  have lt := Nat.mul_lt_mul_of_pos_right gt hv
  omega

theorem support_lcm {P Z i j : Nat} (hi : i ∈ support P Z) (hj : j ∈ support P Z) :
    0 < Nat.lcm i j ∧ SqFree (Nat.lcm i j) := by
  obtain ⟨_,pi,si,_⟩ := mem_support.mp hi
  obtain ⟨_,pj,sj,_⟩ := mem_support.mp hj
  exact ⟨Nat.lcm_pos pi pj,sqfree_lcm pi pj si sj⟩

theorem density_sqfree (c : Nat) (useH : Bool) (k : Nat) [nz : NeZero k]
    (sf : SqFree k) : Density c useH k := by
  revert nz
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro nz
    have hk := Nat.pos_of_ne_zero (NeZero.ne k)
    by_cases e : k = 1
    · subst k
      exact density_one c useH
    obtain ⟨r,pr,⟨s,eq⟩⟩ := factor_prime k (by omega)
    have gt := ((prime_spec r).mp pr).1
    have sp : 0 < s := Nat.pos_of_mul_pos_left (show 0 < r*s by omega)
    have lt : s < k := by
      have h := Nat.mul_lt_mul_of_pos_right gt sp
      omega
    have ds : s ∣ k := by rw [eq]; exact Nat.dvd_mul_left _ _
    letI : NeZero r := ⟨by omega⟩
    letI : NeZero s := ⟨by omega⟩
    have res := density_product (sf r s eq) (density_prime pr c useH)
      (ih s lt (sqfree_divisor sf ds))
    subst k
    exact res

/-! Simultaneous hits at i and j. The indices may overlap. Test the
same class at both moduli via canonical representatives of its entries. -/

def hitAt (i c : Nat) (useH : Bool) (l : Orbit.Label (Fin k)) : Prop :=
  (c*l.a.val*l.D.val) % i = (if useH then l.h.val else l.t.val) % i

def intersection (i j c : Nat) (useH : Bool) (l : Orbit.Label (Fin k)) : Prop :=
  hitAt i c useH l ∧ hitAt j c useH l

theorem simultaneous (i j x y : Nat) :
    x % i = y % i ∧ x % j = y % j ↔ x % (Nat.lcm i j) = y % (Nat.lcm i j) := by
  constructor
  · rintro ⟨a,b⟩
    rcases Nat.le_total x y with le|le
    · have d := Nat.lcm_dvd (sub_dvd a.symm) (sub_dvd b.symm)
      calc
        _ = (y-x+x) % Nat.lcm i j := by
          rw [Nat.add_mod (y-x),Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod]
        _ = _ := by rw [Nat.sub_add_cancel le]
    · have d := Nat.lcm_dvd (sub_dvd a) (sub_dvd b)
      calc
        _ = (x-y+y) % Nat.lcm i j := by rw [Nat.sub_add_cancel le]
        _ = _ := by
          rw [Nat.add_mod (x-y),Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod]
  · intro e
    have aux (d : Nat) (hd : d ∣ Nat.lcm i j) : x % d = y % d := by
      rw [← Nat.mod_mod_of_dvd x hd,e,Nat.mod_mod_of_dvd y hd]
    exact ⟨aux i (Nat.dvd_lcm_left i j),aux j (Nat.dvd_lcm_right i j)⟩

theorem hitAt_iff [NeZero k] (c : Nat) (useH : Bool) (l : Orbit.Label (Fin k)) :
    hitAt k c useH l ↔ hit c useH l := by
  have lift (x : Fin k) : Fin.ofNat k x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have e : Fin.ofNat k (c*l.a.val*l.D.val) = Fin.ofNat k c*l.a*l.D := by
    rw [cast_mul,cast_mul,lift,lift]
  have f : Fin.ofNat k (if useH then l.h.val else l.t.val) =
      if useH then l.h else l.t := by
    cases useH <;> exact lift _
  unfold hit
  rw [← e,← f]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem intersection_iff {i j : Nat} [NeZero (Nat.lcm i j)]
    (c : Nat) (useH : Bool) (l : Orbit.Label (Fin (Nat.lcm i j))) :
    intersection i j c useH l ↔ hit c useH l :=
  (simultaneous i j _ _).trans (hitAt_iff c useH l)

theorem intersection_bad {i j : Nat} [NeZero (Nat.lcm i j)]
    (c : Nat) (useH : Bool) {l : Orbit.Label (Fin (Nat.lcm i j))} (v : l.Valid) :
    intersection i j c useH l ↔ bad c useH l := by
  rw [intersection_iff]
  exact ⟨fun h => ⟨v,h⟩,And.right⟩

def natLabel (k : Nat) [NeZero k] (a D t h : Nat) : Orbit.Label (Fin k) :=
  ⟨Fin.ofNat k a,Fin.ofNat k D,Fin.ofNat k t,Fin.ofNat k h⟩

theorem natLabel_valid [NeZero k] {a D t h : Nat} (th : t*h = 1+a*a*D) :
    (natLabel k a D t h).Valid := by
  have eq := congrArg (Fin.ofNat k) th
  rw [cast_mul,cast_add,cast_mul,cast_mul] at eq
  exact eq

/-- An additive input equation is essential; a truncated difference alone
would identify negative inputs with zero. -/
theorem nat_hit [NeZero k] {a D t h c n : Nat} (useH : Bool)
    (eq : n + (if useH then h else t) = c*a*D) :
    hit c useH (natLabel k a D t h) ↔ k ∣ n := by
  have e := congrArg (Fin.ofNat k) eq
  rw [cast_add,cast_mul,cast_mul] at e
  have f : Fin.ofNat k (if useH then h else t) =
      if useH then Fin.ofNat k h else Fin.ofNat k t := by cases useH <;> rfl
  rw [f] at e
  unfold hit
  simp only [natLabel]
  rw [← e,← cast_zero]
  grind

theorem nat_intersection {i j : Nat} [NeZero (Nat.lcm i j)] {a D t h c n : Nat}
    (useH : Bool) (eq : n + (if useH then h else t) = c*a*D) :
    intersection i j c useH (natLabel (Nat.lcm i j) a D t h) ↔ i ∣ n ∧ j ∣ n := by
  rw [intersection_iff,nat_hit useH eq]
  exact ⟨fun d => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) d,
    Nat.dvd_trans (Nat.dvd_lcm_right _ _) d⟩,fun h => Nat.lcm_dvd h.1 h.2⟩

theorem nat_bad [NeZero k] {a D t h c n : Nat} (useH : Bool)
    (th : t*h = 1+a*a*D) (eq : n + (if useH then h else t) = c*a*D) :
    bad c useH (natLabel k a D t h) ↔ k ∣ n := by
  rw [← nat_hit useH eq]
  exact ⟨And.right,fun he => ⟨natLabel_valid th,he⟩⟩

theorem fixed_counts [NeZero k] {c : Nat} {useH : Bool} (density : Density c useH k)
    {u z : Vec (Fin k)} (uz : dot u z = 1) :
    ∃ total removed : Nat, Count (AtClass u z) total ∧
      Count (fun w => AtClass u z w ∧ bad c useH w.label) removed ∧
      0 < total ∧ (removed : Rat) = (total : Rat) * g c k := by
  obtain ⟨N,B,tn,bn,pos,eq⟩ := density
  refine ⟨N,B,?_,count_classes uz bn (fun _ h => h.1),pos,eq⟩
  apply (count_classes uz tn (fun _ h => h)).iff_pred
  intro w
  exact ⟨And.left,fun h => ⟨h,Row.label_valid (class_good uz ⟨w,h⟩)⟩⟩

def PairClass {i j : Nat} [NeZero (Nat.lcm i j)]
    (u z : Vec (Fin (Nat.lcm i j))) (c : Nat) (useH : Bool)
    (w : Row (Fin (Nat.lcm i j))) : Prop :=
  AtClass u z w ∧ intersection i j c useH w.label

/-- Direct interface for the support indices of the finite sieve. There
is no coprimality assumption on i,j, and lcm(i,j) need not be ≤ Z. -/
theorem support_counts {P Z i j : Nat} (hi : i ∈ support P Z) (hj : j ∈ support P Z)
    [NeZero (Nat.lcm i j)] (c : Nat) (useH : Bool)
    {u z : Vec (Fin (Nat.lcm i j))} (uz : dot u z = 1) :
    ∃ total removed : Nat, Count (AtClass u z) total ∧
      Count (PairClass (i:=i) (j:=j) u z c useH) removed ∧
      0 < total ∧ (removed : Rat) = (total : Rat) * g c (Nat.lcm i j) := by
  obtain ⟨N,B,tn,bn,pos,eq⟩ :=
    fixed_counts (density_sqfree c useH _ (support_lcm hi hj).2) uz
  refine ⟨N,B,tn,bn.iff_pred ?_,pos,eq⟩
  intro w
  constructor
  · rintro ⟨h,ok⟩
    exact ⟨h,(intersection_bad c useH ok.1).mpr ok⟩
  · rintro ⟨h,cond⟩
    have v := Row.label_valid (class_good uz (⟨w,h⟩ : Classes u z))
    exact ⟨h,(intersection_bad c useH v).mp cond⟩

theorem support_ratio {P Z i j : Nat} (hi : i ∈ support P Z) (hj : j ∈ support P Z)
    [NeZero (Nat.lcm i j)] (c : Nat) (useH : Bool)
    {u z : Vec (Fin (Nat.lcm i j))} (uz : dot u z = 1)
    {N B : Nat} (total : Count (AtClass u z) N)
    (removed : Count (PairClass (i:=i) (j:=j) u z c useH) B) :
    0 < N ∧ (B : Rat) / (N : Rat) = g c (Nat.lcm i j) := by
  obtain ⟨n,b,tn,bn,pos,eq⟩ := support_counts hi hj c useH uz
  rw [total.unique tn,removed.unique bn]
  refine ⟨pos,?_⟩
  rw [eq,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))]

/-- A rational kernel determined by counts of actual intersections.
Only the two index arguments lie in support; both choices of f are
allowed. The witness classes need not be the same for different pairs. -/
def Realizes (c : Nat) (useH : Bool) (i j : Nat) (r : Rat) : Prop :=
  ∃ _nz : NeZero (Nat.lcm i j), ∃ u z : Vec (Fin (Nat.lcm i j)), dot u z = 1 ∧
    ∃ N B : Nat, Count (AtClass u z) N ∧
      Count (PairClass (i:=i) (j:=j) u z c useH) B ∧ r = (B : Rat)/(N : Rat)

theorem realizes_iff {P Z i j : Nat} (hi : i ∈ support P Z) (hj : j ∈ support P Z)
    (c : Nat) (useH : Bool) (r : Rat) :
    Realizes c useH i j r ↔ r = g c (Nat.lcm i j) := by
  constructor
  · rintro ⟨nz,u,z,uz,N,B,tn,bn,rfl⟩
    exact (support_ratio hi hj c useH uz tn bn).2
  · intro e
    letI nz : NeZero (Nat.lcm i j) := ⟨Nat.ne_of_gt (support_lcm hi hj).1⟩
    let u : Vec (Fin (Nat.lcm i j)) := ⟨1,0⟩
    have uz : dot u u = 1 := by simp only [dot,u]; grind
    obtain ⟨N,B,tn,bn,_,_⟩ := support_counts hi hj c useH uz
    exact ⟨nz,u,u,uz,N,B,tn,bn,e.trans (support_ratio hi hj c useH uz tn bn).2.symm⟩

theorem realized_form {c P Z : Nat} {useH : Bool} (hz : 0 < Z)
    (K : Nat → Nat → Rat)
    (actual : ∀ i ∈ support P Z, ∀ j ∈ support P Z, Realizes c useH i j (K i j)) :
    let l := support P Z
    let w := coeff l mu (b c) (g c)
    form l w K = (S l (b c))⁻¹ := by
  let l := support P Z
  let w := coeff l mu (b c) (g c)
  have e : form l w K = form l w (fun i j => g c (Nat.lcm i j)) := by
    apply Selberg.congr
    intro i hi
    apply Selberg.congr
    intro j hj
    rw [(realizes_iff hi hj c useH (K i j)).mp (actual i hi j hj)]
  exact e.trans (sieve_law c P Z hz).2.2.2

theorem sieve_intersections (c P Z : Nat) (useH : Bool) (hz : 0 < Z) :
    ∃ K : Nat → Nat → Rat,
      (∀ i ∈ support P Z, ∀ j ∈ support P Z, Realizes c useH i j (K i j)) ∧
      form (support P Z) (coeff (support P Z) mu (b c) (g c)) K =
        (S (support P Z) (b c))⁻¹ := by
  let K := fun i j => g c (Nat.lcm i j)
  have actual : ∀ i ∈ support P Z, ∀ j ∈ support P Z, Realizes c useH i j (K i j) :=
    fun _ hi _ hj => (realizes_iff hi hj c useH _).mpr rfl
  exact ⟨K,actual,realized_form hz K actual⟩

theorem positive_difference {a D t h c n : Nat} (useH : Bool) (hn : 0 < n)
    (eq : n = c*a*D - (if useH then h else t)) :
    n + (if useH then h else t) = c*a*D := by omega

/-! A row may contain negative matrix entries. Reduce signed integers,
commuting the reduction with matrix multiplication and label extraction. -/

section Signed
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

def columnMod (k : Nat) [NeZero k] (v : Vec Int) : Vec (Fin k) :=
  ⟨Int.cast v.i,Int.cast v.j⟩

def rowMod (k : Nat) [NeZero k] (w : Row Int) : Row (Fin k) :=
  ⟨⟨Int.cast w.M.A,Int.cast w.M.B,Int.cast w.M.C⟩,columnMod k w.x,columnMod k w.z⟩

def labelMod (k : Nat) [NeZero k] (l : Orbit.Label Int) : Orbit.Label (Fin k) :=
  ⟨Int.cast l.a,Int.cast l.D,Int.cast l.t,Int.cast l.h⟩

theorem rowMod_u [NeZero k] (w : Row Int) :
    (rowMod k w).u = columnMod k w.u := by
  simp only [rowMod,columnMod,Row.u,Sym.mv,Ring.intCast_add,Ring.intCast_mul]

theorem rowMod_class [NeZero k] (w : Row Int) :
    AtClass (columnMod k w.u) (columnMod k w.z) (rowMod k w) := ⟨rowMod_u w,rfl⟩

theorem rowMod_dot [NeZero k] {w : Row Int} (hw : w.Good) :
    dot (columnMod k w.u) (columnMod k w.z) = 1 := by
  have e := congrArg (fun v : Int => (Int.cast v : Fin k)) (show dot w.u w.z = 1 from hw)
  simp only [columnMod,dot,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_one] at *
  exact e

theorem rowMod_label [NeZero k] (w : Row Int) :
    (rowMod k w).label = labelMod k w.label := by
  simp only [rowMod,columnMod,labelMod,Row.label,wedge,Sym.val,Sym.pair,Sym.mv,
    Sym.det,dot,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_sub,Ring.intCast_neg]

theorem cast_nat_fin [NeZero k] (a : Nat) : (Int.cast (a : Int) : Fin k) = Fin.ofNat k a := by
  rw [Ring.intCast_natCast]
  rfl

theorem int_hit [NeZero k] {l : Orbit.Label Int} {c n : Nat} (useH : Bool)
    (eq : (n : Int) = (c : Int)*l.a*l.D - (if useH then l.h else l.t)) :
    hit c useH (labelMod k l) ↔ k ∣ n := by
  have e := congrArg (fun v : Int => (Int.cast v : Fin k)) eq
  have lift : (Int.cast (if useH then l.h else l.t) : Fin k) =
      if useH then Int.cast l.h else Int.cast l.t := by cases useH <;> rfl
  rw [cast_nat_fin,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_mul,cast_nat_fin,lift] at e
  rw [← cast_zero]
  simp only [hit,labelMod]
  grind

theorem integral_intersection {i j : Nat} [NeZero (Nat.lcm i j)] {w : Row Int}
    {c n : Nat} (useH : Bool)
    (eq : (n : Int) = (c : Int)*w.label.a*w.label.D -
      (if useH then w.label.h else w.label.t)) :
    PairClass (i:=i) (j:=j) (columnMod (Nat.lcm i j) w.u)
      (columnMod (Nat.lcm i j) w.z) c useH (rowMod (Nat.lcm i j) w) ↔ i ∣ n ∧ j ∣ n := by
  rw [PairClass,intersection_iff,rowMod_label,int_hit useH eq]
  exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h.2,
    Nat.dvd_trans (Nat.dvd_lcm_right _ _) h.2⟩,
    fun h => ⟨rowMod_class _,Nat.lcm_dvd h.1 h.2⟩⟩

end Signed

noncomputable def pairI {i j : Nat} [NeZero (Nat.lcm i j)]
    (u z : Vec (Fin (Nat.lcm i j))) (c : Nat) (useH : Bool)
    (w : Row (Fin (Nat.lcm i j))) : Rat := by
  classical
  exact if PairClass (i:=i) (j:=j) u z c useH w then 1 else 0

theorem integral_indicator {i j : Nat} [NeZero (Nat.lcm i j)] {w : Row Int}
    {c n : Nat} (useH : Bool)
    (eq : (n : Int) = (c : Int)*w.label.a*w.label.D -
      (if useH then w.label.h else w.label.t)) :
    pairI (i:=i) (j:=j) (columnMod (Nat.lcm i j) w.u)
      (columnMod (Nat.lcm i j) w.z) c useH (rowMod (Nat.lcm i j) w) =
      I i n * I j n := by
  classical
  by_cases a : i ∣ n <;> by_cases d : j ∣ n <;>
    simp [pairI,integral_intersection useH eq,I,a,d] <;> decide +kernel

theorem row_support_counts {P Z i j : Nat} (hi : i ∈ support P Z) (hj : j ∈ support P Z)
    [NeZero (Nat.lcm i j)] {w : Row Int} (hw : w.Good) (c : Nat) (useH : Bool) :
    let u := columnMod (Nat.lcm i j) w.u
    let z := columnMod (Nat.lcm i j) w.z
    ∃ total removed : Nat, Count (AtClass u z) total ∧
      Count (PairClass (i:=i) (j:=j) u z c useH) removed ∧
      0 < total ∧ (removed : Rat) = (total : Rat) * g c (Nat.lcm i j) :=
  support_counts hi hj c useH (rowMod_dot hw)

/-- Pointwise subtraction of the finite main term in the notation of
the upper sieve. This does not bound either side. -/
theorem main_term_eq {P Z i j : Nat} (hi : i ∈ support P Z) (hj : j ∈ support P Z)
    [NeZero (Nat.lcm i j)] (c : Nat) (useH : Bool)
    {u z : Vec (Fin (Nat.lcm i j))} (uz : dot u z = 1)
    {N B : Nat} (total : Count (AtClass u z) N)
    (removed : Count (PairClass (i:=i) (j:=j) u z c useH) B) (mass M : Rat) :
    mass - M * ((B : Rat)/(N : Rat)) = mass - M*g c (Nat.lcm i j) := by
  rw [(support_ratio hi hj c useH uz total removed).2]

/-! Closed checks. 6 and 10 overlap at 2. At c=15 the CRT calculation
must use one prime not dividing c and two primes dividing c. -/
section Checks

private theorem pr2 : prime 2 = true := by decide
private theorem pr3 : prime 3 = true := by decide
private theorem pr5 : prime 5 = true := by decide
private theorem cp35 : Nat.Coprime 3 5 := rfl
private theorem cp215 : Nat.Coprime 2 (3*5) := rfl

example : Nat.lcm 6 10 = 30 := by decide
example : g 15 (Nat.lcm 6 10) = 1/144 := by
  change g 15 (2*(3*5)) = _
  rw [g,peel _ 2 pr2,peel _ 3 pr3,extW_prime _ pr5]
  unfold localG
  decide +kernel

example : Count (Orbit.Label.Valid (R:=Fin 30)) 17280 := by
  have a := ((prime_equiv 2).mp pr2).count_labels
  have b := ((prime_equiv 3).mp pr3).count_labels
  have d := ((prime_equiv 5).mp pr5).count_labels
  have e := count_product cp35 b d (valid_product cp35)
  exact count_product cp215 a e (valid_product cp215)

example (useH : Bool) : Count (bad (k:=30) 15 useH) 120 := by
  have a := ((prime_equiv 2).mp pr2).count_forbidden (Fin.ofNat 2 15) useH
  have b := ((prime_equiv 3).mp pr3).count_forbidden (Fin.ofNat 3 15) useH
  have d := ((prime_equiv 5).mp pr5).count_forbidden (Fin.ofNat 5 15) useH
  have e := count_product cp35 b d (bad_product cp35 15 useH)
  exact count_product cp215 a e (bad_product cp215 15 useH)

private def testRow : Row Int :=
  (Orbit.Label.mk 1 1 1 2 : Orbit.Label Int).star.change (shear (-2))

example : testRow.M = ⟨1,-1,2⟩ := by decide
example : testRow.label = ⟨1,1,1,2⟩ := by decide
example : testRow.Good := by unfold Row.Good; decide
example : hit 31 false (rowMod 30 testRow).label := by unfold hit; decide
example : ¬hit 31 true (rowMod 30 testRow).label := by unfold hit; decide
example : intersection 6 10 31 false (rowMod 30 testRow).label := by
  unfold intersection hitAt
  decide
example : ¬intersection 6 10 31 true (rowMod 30 testRow).label := by
  unfold intersection hitAt
  decide

local instance : NeZero (Nat.lcm 6 10) := ⟨by decide⟩

example : pairI (i:=6) (j:=10) (columnMod 30 testRow.u) (columnMod 30 testRow.z)
    31 false (rowMod 30 testRow) = 1 := by
  refine (integral_indicator (i:=6) (j:=10) (w:=testRow) (c:=31) (n:=30) false (by decide)).trans ?_
  unfold I
  decide +kernel

example : pairI (i:=6) (j:=10) (columnMod 30 testRow.u) (columnMod 30 testRow.z)
    31 true (rowMod 30 testRow) = 0 := by
  refine (integral_indicator (i:=6) (j:=10) (w:=testRow) (c:=31) (n:=29) true (by decide)).trans ?_
  unfold I
  decide +kernel

example : ¬hit 1 true (natLabel 6 1 1 1 2) := by unfold hit; decide
example : (1*1*1-2 : Nat) = 0 := by decide
example : g 15 1 = 1 := extW_one _

end Checks

/-! Dependency report for all public theorems. -/
#print axioms prime_equiv
#print axioms cast_zero
#print axioms cast_add
#print axioms cast_mul
#print axioms red_nat
#print axioms red_one
#print axioms red_add
#print axioms red_mul
#print axioms reduce_inj
#print axioms reduce_onto
#print axioms proj_inj
#print axioms proj_onto
#print axioms valid_mod
#print axioms valid_product
#print axioms hit_mod
#print axioms bad_product
#print axioms count_product
#print axioms local_count
#print axioms density_prime
#print axioms density_one
#print axioms density_product
#print axioms sqfree_divisor
#print axioms sqfree_lcm
#print axioms support_lcm
#print axioms density_sqfree
#print axioms simultaneous
#print axioms hitAt_iff
#print axioms intersection_iff
#print axioms intersection_bad
#print axioms natLabel_valid
#print axioms nat_hit
#print axioms nat_intersection
#print axioms nat_bad
#print axioms fixed_counts
#print axioms support_counts
#print axioms support_ratio
#print axioms realizes_iff
#print axioms realized_form
#print axioms sieve_intersections
#print axioms positive_difference
#print axioms rowMod_u
#print axioms rowMod_class
#print axioms rowMod_dot
#print axioms rowMod_label
#print axioms cast_nat_fin
#print axioms int_hit
#print axioms integral_intersection
#print axioms integral_indicator
#print axioms row_support_counts
#print axioms main_term_eq

end Egyptian.OrbitCRT
