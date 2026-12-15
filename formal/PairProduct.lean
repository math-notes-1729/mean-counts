import DivisorAverage

/-! Compatible progressions in a full square. Both coordinates are lifted at
each excluded prime. No squarefreeness of the period or the modulus is needed. -/
namespace Egyptian.PairProduct
open Egyptian.Finite Egyptian.FirstBases Egyptian.FirstDensity
open Egyptian.HarmonicTail
set_option maxHeartbeats 2000000

def net (ps : List Nat) (k A T t a : Nat) :=
  zone k A T a t && ps.all (fun p => decide (¬(p ∣ a ∧ p ∣ t)))
def pairs (ps : List Nat) (k A T M : Nat) :=
  Intervals.S (count M (net ps k A T)) 0 M
def num (ps : List Nat) := (ps.map fun p => p*p-1).prod

variable {k M A T t a d z p r u : Nat} {ps : List Nat}

theorem net_eq (pm : 0 < M) (ok : FirstLift.Compatible k A T d z) :
    net (factors k M) k A T = finiteTest k A T M := by
  funext t a
  apply Bool.eq_iff_iff.mpr
  simp only [net,finiteTest,zone,clean,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,mem pm]
  refine ⟨fun ⟨e,h⟩ => ⟨e,?_⟩,fun ⟨_,h⟩ => ⟨by assumption,fun p hp g => ?_⟩⟩
  · by_cases co : Nat.Coprime (a.gcd M) (t%M)
    · exact co
    unfold Nat.Coprime at co
    have hg := Nat.gcd_pos_of_pos_left (t%M) (Nat.gcd_pos_of_pos_right a pm)
    obtain ⟨v,pv,hv⟩ := Selberg.factor_prime ((a.gcd M).gcd (t%M)) (by omega)
    have w := Nat.dvd_trans hv (Nat.gcd_dvd_left _ _)
    have da := Nat.dvd_trans w (Nat.gcd_dvd_left _ _)
    have dm := Nat.dvd_trans w (Nat.gcd_dvd_right _ _)
    have dt := (Nat.dvd_mod_iff dm).mp (Nat.dvd_trans hv (Nat.gcd_dvd_right _ _))
    have c := excluded (FirstLift.change_class ok rfl e.2) dt e.1 da
    exact False.elim (h v ⟨dm,pv,(Split.cop pv k).mp c.symm⟩ ⟨da,dt⟩)
  · exact (Split.cop hp.2.1 (t%M)).mp
      (Nat.Coprime.coprime_dvd_left (Nat.dvd_gcd g.1 hp.1) h)
      ((Nat.dvd_mod_iff hp.1).mpr g.2)

theorem partition (ea : ∀ x, (x%k = A%k ∧ p ∣ x) ↔ x%(k*p) = r)
    (et : ∀ t, (t%k = T%k ∧ p ∣ t) ↔ t%(k*p) = u)
    (hr : r < k*p) (hu : u < k*p) (ps : List Nat) (M : Nat) :
    pairs ps k A T M = pairs (p::ps) k A T M + pairs ps (k*p) r u M := by
  have row (t) : count M (net ps k A T) t = count M (net (p::ps) k A T) t +
      count M (net ps (k*p) r u) t := by
    have yes (a) : net ps (k*p) r u t a = true ↔
        net ps k A T t a = true ∧ (p ∣ a ∧ p ∣ t) := by
      simp only [net,zone,Bool.and_eq_true,decide_eq_true_eq,Nat.mod_eq_of_lt hr,
        Nat.mod_eq_of_lt hu,← ea,← et]
      grind
    have no (a) : net (p::ps) k A T t a = true ↔
        net ps k A T t a = true ∧ ¬(p ∣ a ∧ p ∣ t) := by
      simp [net]
      grind
    unfold count Intervals.count
    induction List.range' 1 M with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons,yes,no]
      split <;> split <;> split <;> grind
  unfold pairs Intervals.S
  induction List.range' 0 M with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,row t]
    omega

theorem empty_square (pk : 0 < k) (dv : k ∣ M) (A T : Nat) :
    k*k*pairs [] k A T M = M*M := by
  have row (t) : count M (net [] k A T) t =
      (if test [] k T t then 1 else 0)*FirstDensity.mass [] k A M := by
    by_cases h : t%k=T%k
    · have b : net [] k A T t = test [] k A := by funext x; simp [net,zone,test,h]
      have c : test [] k T t = true := by simp [test,h]
      unfold count
      rw [c, b]
      simp only [ite_true,Nat.one_mul]
      unfold FirstDensity.mass
      let w := fun x => if test [] k A x then 1 else 0
      have cyc (x) : w (x+M) = w x := by simp [w,test,mod_step dv]
      rw [Intervals.count_eq,Intervals.count_eq]
      exact Intervals.rotate cyc 1
    · have b : net [] k A T t = fun _ => false := by funext x; simp [net,zone,h]
      unfold count
      simp [b,Intervals.count,test,h]
  have v : pairs [] k A T M = FirstDensity.mass [] k T M * FirstDensity.mass [] k A M := by
    unfold pairs
    unfold FirstDensity.mass
    rw [Intervals.count_eq (test [] k T)]
    unfold Intervals.S
    induction List.range' 0 M with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul,row t,ih]
      rfl
  rw [v]
  have a := FirstDensity.empty pk dv A
  have b := FirstDensity.empty pk dv T
  calc
    _ = (k * FirstDensity.mass [] k T M) * (k * FirstDensity.mass [] k A M) := by ac_rfl
    _ = _ := by rw [a,b]

theorem product (pk : 0 < k) (dv : k ∣ M) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, p ∣ M ∧ prime p = true ∧ ¬p ∣ k) (A T : Nat) :
    (k * den ps)*(k * den ps)*pairs ps k A T M = M*M*num ps := by
  induction ps generalizing k A T with
  | nil =>
    simp only [den,num,List.map_nil,List.prod_nil,Nat.mul_one]
    exact empty_square pk dv A T
  | cons p ps ih =>
    obtain ⟨dp,hp,cp⟩ := pr p List.mem_cons_self
    have gt := ((prime_spec p).mp hp).1
    have pp : 0 < p := by omega
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    have lower (x) (hx : x ∈ ps) := pr x (List.mem_cons_of_mem _ hx)
    have new (x) (hx : x ∈ ps) : x ∣ M ∧ prime x = true ∧ ¬ x ∣ k*p := by
      obtain ⟨dvx,px,cx⟩ := lower x hx
      refine ⟨dvx,px,fun h => ?_⟩
      have g := ((Split.cop px k).mpr cx).dvd_of_dvd_mul_left h
      rcases ((prime_spec _).mp hp).2 x g with eq|eq
      · have := ((prime_spec _).mp px).1
        omega
      exact notin (eq ▸ hx)
    have co := ((Split.cop hp k).mpr cp).symm
    obtain ⟨r,hr,er⟩ := divisor_class pk pp co A
    obtain ⟨u,hu,eu⟩ := divisor_class pk pp co T
    have x := ih pk dv tail lower A T
    have y := ih (Nat.mul_pos pk pp) (co.mul_dvd_of_dvd_of_dvd dv dp) tail new r u
    rw [partition er eu hr hu ps M] at x
    have w := congrArg (p*p * ·) x
    have b : 1 ≤ p*p := Nat.mul_pos pp pp
    have e := congrArg (fun n => M*M*(n*num ps)) (Nat.sub_add_cancel b)
    rw [show den (p::ps) = p * den ps by rfl,show num (p::ps) = (p*p-1)*num ps by rfl]
    clear x
    grind

/-- The actual rectangular period, including t = 0 and a = M.
    The denominator has square powers even if M itself is squarefree. -/
theorem table (pk : 0 < k) (pm : 0 < M) (dv : k ∣ M) (ok : FirstLift.Compatible k A T d z) :
    (↑(Q k M):Rat)*↑(Q k M)*Z k A T M = ↑M*↑M*↑(num (factors k M)) := by
  have v := product (ps := factors k M) pk dv ((dnd M).filter (fun p => prime p && decide (¬p ∣ k)))
    (fun _ h => (mem pm).mp h) A T
  unfold pairs at v
  rw [net_eq pm ok] at v
  have c := congrArg (fun n : Nat => (↑n:Rat)) v
  simp only [Rat.natCast_mul] at c
  unfold Z approxWeight Q
  rw [Harmonic.cast_sum,Rat.natCast_mul]
  exact c

#print axioms net_eq
#print axioms partition
#print axioms empty_square
#print axioms product
#print axioms table

end Egyptian.PairProduct
