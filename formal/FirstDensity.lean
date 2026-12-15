import FirstBases
import FirstLift

/-! An exact Euler factor for the compatible a-class in the first linear range. -/
namespace Egyptian.FirstDensity
open Egyptian.Finite Egyptian.FirstBases Egyptian.Intervals
set_option maxHeartbeats 1800000

def factors (k t : Nat) :=
  (dvs t).filter (fun p => prime p && decide (¬p ∣ k))
def den (ps : List Nat) : Nat := ps.prod
def top (ps : List Nat) : Nat := (ps.map (· - 1)).prod
def test (ps : List Nat) (k A x : Nat) :=
  decide (x%k = A%k) && ps.all (fun p => decide (¬p ∣ x))
def mass (ps : List Nat) (k A M : Nat) := count (test ps k A) 0 M

variable {t k M A p r d z : Nat} {ps : List Nat}

theorem mem (pt : 0 < t) :
    p ∈ factors k t ↔ p ∣ t ∧ prime p = true ∧ ¬p ∣ k := by
  simp only [factors,List.mem_filter,dv pt,Bool.and_eq_true,decide_eq_true_eq]

theorem valid (pt : 0 < t) (ok : FirstLift.Compatible k A t d z) :
    test (factors k t) k A = good k t A := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [test,good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,mem pt]
  refine ⟨fun ⟨e,h⟩ => ⟨e,?_⟩,fun ⟨e,h⟩ => ⟨e,fun p hp => ?_⟩⟩
  · by_cases g : Nat.gcd x t = 1
    · exact g
    have a := Nat.gcd_pos_of_pos_right x pt
    obtain ⟨u,pu,du⟩ := Selberg.factor_prime (Nat.gcd x t) (by omega)
    have dx := Nat.dvd_trans du (Nat.gcd_dvd_left x t)
    have dt := Nat.dvd_trans du (Nat.gcd_dvd_right x t)
    have c := excluded ok dt e dx
    exact False.elim (h u ⟨dt,pu,(Split.cop pu k).mp c.symm⟩ dx)
  · exact (Split.cop hp.2.1 x).mp (Nat.Coprime.coprime_dvd_left hp.1 h.symm)

theorem split (e : ∀ x, (x%k = A%k ∧ p ∣ x) ↔ x%(k*p) = r) (hr : r < k*p)
    (ps : List Nat) (M : Nat) :
    mass ps k A M = mass (p::ps) k A M + mass ps (k*p) r M := by
  have u (x) : test (p::ps) k A x = true ↔ test ps k A x = true ∧ ¬p ∣ x := by
    simp [test];grind
  have v (x) : test ps (k*p) r x = true ↔ test ps k A x = true ∧ p ∣ x := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,Nat.mod_eq_of_lt hr,← e]
    grind
  unfold mass count
  induction List.range' 0 M with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons,u,v]
    split <;> split <;> split <;> grind

theorem empty (pk : 0 < k) (dv : k ∣ M) (A : Nat) : k*mass [] k A M = M := by
  have eq (x) : test [] k A x = true ↔ x%k = A%k := by simp [test]
  have step (x) : test [] k A (x+k) = test [] k A x := by simp [test]
  have one : count (test [] k A) 0 k = 1 := by
    have nd : ((List.range' 0 k).filter (test [] k A)).Nodup := (List.nodup_range' 1).filter _
    have sub : ∀ x, x ∈ (List.range' 0 k).filter (test [] k A) ↔ x ∈ [A%k] := by
      intro x
      rw [List.mem_filter,List.mem_range'_1,eq,List.mem_singleton,Nat.zero_add]
      constructor
      · rintro ⟨⟨_,h⟩,b⟩
        rwa [Nat.mod_eq_of_lt h] at b
      · rintro rfl
        exact ⟨⟨Nat.zero_le _,Nat.mod_lt _ pk⟩,Nat.mod_eq_of_lt (Nat.mod_lt _ pk)⟩
    exact ((List.perm_ext_iff_of_nodup nd (by simp)).mpr sub).length_eq
  obtain ⟨j,rfl⟩ := dv
  let w := fun i => if test [] k A i then 1 else 0
  have cyc (x : Nat) : w (x+k) = w x := by simp only [w,step]
  rw [count_eq] at one
  change S w 0 k = 1 at one
  unfold mass
  rw [count_eq,complete cyc,one,Nat.mul_one]

theorem product (pk : 0 < k) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, prime p = true ∧ ¬p ∣ k)
    (dm : k * den ps ∣ M) (A : Nat) :
    k * den ps * mass ps k A M = M * top ps := by
  induction ps generalizing k A with
  | nil =>
    simp only [den,top,List.map_nil,List.prod_nil,Nat.mul_one] at *
    exact empty pk dm A
  | cons p ps ih =>
    obtain ⟨hp,cp⟩ := pr p List.mem_cons_self
    have gt := ((prime_spec p).mp hp).1
    have pp : 0 < p := by omega
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    have lower (x) (hx : x ∈ ps) := pr x (List.mem_cons_of_mem _ hx)
    have new (x) (hx : x ∈ ps) : prime x = true ∧ ¬ x ∣ k*p := by
      obtain ⟨px,cx⟩ := lower x hx
      refine ⟨px,fun h => ?_⟩
      have d := ((Split.cop px k).mpr cx).dvd_of_dvd_mul_left h
      rcases ((prime_spec _).mp hp).2 x d with g|g
      · have := ((prime_spec _).mp px).1
        omega
      exact notin (g ▸ hx)
    have denE : den (p::ps) = p*den ps := rfl
    have topE : top (p::ps) = (p-1)*top ps := rfl
    rw [denE,← Nat.mul_assoc] at dm
    obtain ⟨r,hr,e⟩ := divisor_class pk pp ((Split.cop hp k).mpr cp).symm A
    have x := ih pk tail lower (Nat.dvd_trans
      (Nat.mul_dvd_mul_right (Nat.dvd_mul_right k p) (den ps)) dm) A
    have y := ih (Nat.mul_pos pk pp) tail new dm r
    have z := split e hr ps M
    rw [z] at x
    have w := congrArg (p * ·) x
    rw [denE,topE]
    have t := congrArg (fun n => M * (n * top ps)) (Nat.sub_add_cancel (by omega : 1 ≤ p))
    grind

def Q (k t : Nat) := k*den (factors k t)
def W (k t : Nat) := top (factors k t)

theorem Q_pos (pk : 0 < k) (pt : 0 < t) : 0 < Q k t := by
  have aux (l : List Nat) (h : ∀ p ∈ l, p ∣ t) : 0 < den l := by
    induction l with
    | nil => exact Nat.one_pos
    | cons p ps ih =>
      exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (h p List.mem_cons_self) pt)
        (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
  exact Nat.mul_pos pk (aux _ (fun _ h => ((mem pt).mp h).1))

theorem full_density (pk : 0 < k) (pt : 0 < t) (ok : FirstLift.Compatible k A t d z)
    (dm : Q k t ∣ M) :
    Q k t * B k t A (List.range' 0 M) = M*W k t := by
  have a := product pk ((dnd t).filter (fun p => prime p && decide (¬p ∣ k)))
    (fun _ h => ((mem pt).mp h).2) dm A
  change Q k t*mass (factors k t) k A M = _ at a
  rw [mass, valid pt ok] at a
  exact a

theorem base_density (pk : 0 < k) (pt : 0 < t) (ok : FirstLift.Compatible k A t d z)
    (u L : Nat) :
    let b := (FirstLift.bases k A t u L).length
    let E := Q k t * (dvs t).length
    Q k t*b ≤ L*W k t + E ∧ L*W k t ≤ Q k t*b + E := by
  let M := k*t*Q k t
  have pm := Nat.mul_pos (Nat.mul_pos pk pt) (Q_pos pk pt)
  have e := full_density pk pt ok (Nat.dvd_mul_left (Q k t) (k*t))
  obtain ⟨r,v⟩ := B_bound pt pk (Nat.dvd_mul_right (k*t) (Q k t)) A u L
  have a := Nat.mul_le_mul_left (Q k t) r
  have b := Nat.mul_le_mul_left (Q k t) v
  have c := congrArg (L * ·) e
  dsimp only
  rw [show (FirstLift.bases k A t u L).length = B k t A (List.range' (u+1) L) by rfl]
  clear e r v
  constructor <;> apply Nat.le_of_mul_le_mul_left _ pm <;> grind

/-- Actual (a,D,h) in the prescribed classes, t fixed. The density is
(1/k²t) times the product of (1-1/p) for p dividing t and not k. -/
theorem triple_density (pk : 0 < k) (pt : 0 < t) (ok : FirstLift.Compatible k A t d z)
    (u L s H : Nat) :
    let n := (FirstLift.triples k A t d z u L s H).length
    let b := (FirstLift.bases k A t u L).length
    let E := Q k t * (H*(dvs t).length+k*t*b)
    Q k t*(k*t)*n ≤ H*L*W k t+E ∧ H*L*W k t ≤ Q k t*(k*t)*n+E := by
  obtain ⟨a,b⟩ := base_density pk pt ok u L
  obtain ⟨c,e⟩ := FirstLift.linear_count pk pt ok rfl u L s H
  have y := Nat.mul_le_mul_left H a
  have w := Nat.mul_le_mul_left H b
  have i := Nat.mul_le_mul_left (Q k t) c
  have j := Nat.mul_le_mul_left (Q k t) e
  dsimp only
  clear a b c e
  grind

#print axioms Q_pos
#print axioms full_density
#print axioms base_density
#print axioms triple_density
#print axioms valid
#print axioms split
#print axioms product
end Egyptian.FirstDensity
