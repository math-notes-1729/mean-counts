import Composite
import ProductLimit

/-! Normalization of actual congruence rows, including non-squarefree
moduli. Each prime occurs once in the normalized product. -/
namespace Egyptian.Density
open Egyptian.Finite MeanDensity MeanDensity.Composite
set_option maxHeartbeats 3000000
variable {p N A B : Nat}

private theorem cast_sub {a b : Nat} (h : b ≤ a) :
    (↑(a-b) : Rat) = (↑a : Rat)-↑b := by
  have e := congrArg (fun i : Nat => (i : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at e
  grind

private theorem dividePrime {a b : Nat} (h : prime p = true) :
    p ∣ a*b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro d
    rcases ((prime_spec p).mp h).2 _ (Nat.gcd_dvd_left p a) with e|e
    · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left e d)
    · exact Or.inl (e ▸ Nat.gcd_dvd_right p a)
  · rintro (k|k)
    · exact Nat.dvd_trans k (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans k (Nat.dvd_mul_left _ _)

private theorem onlyPrime {l : Nat} (w : Place p N) (h : prime l = true)
    (d : l ∣ N) : l = p := by
  obtain ⟨n,hn⟩ := w.power
  rw [hn] at d
  clear hn
  have h1 : l ∣ p := by
    induction n with
    | zero => simpa using d
    | succ n ih =>
      rw [Nat.pow_succ,dividePrime h] at d
      exact d.elim (fun t => ih t) id
  exact (w.prime _ h1).resolve_left (by have := ((prime_spec l).mp h).1; omega)

def tree (m q r : Nat) : {N : Nat} → Factors N → Rat
  | _, .one => 1
  | _, .power p _ _ => term m q r p
  | _, .join x y _ => tree m q r x * tree m q r y

theorem leaf (w : Place p N) (m q r : Nat) :
    (↑(Nat.gcd q N) : Rat) * ↑(progressWeight m r (.power p N w) (Nat.gcd q N)) =
      (↑N : Rat)^4 * term m q r p := by
  letI : NeZero N := ⟨Nat.ne_of_gt (place_pos w)⟩
  let k := Nat.gcd q N
  have hk : k ∣ N := Nat.gcd_dvd_right _ _
  have hp : prime p = true := (prime_spec p).mpr ⟨w.gt,w.prime⟩
  have hp' : (0:Rat) < ↑p := Rat.natCast_lt_natCast.mpr (Nat.lt_trans (by decide) w.gt)
  have equiv : k = 1 ↔ ¬ p ∣ q := by
    constructor
    · intro a b
      have d : p ∣ k := Nat.dvd_gcd b w.divides
      rw [a] at d
      have := Nat.le_of_dvd (by decide : 0 < 1) d
      exact Nat.not_le_of_lt w.gt this
    · intro b
      have co : Nat.Coprime p q := by
        rcases w.prime _ (Nat.gcd_dvd_left p q) with t|t
        · exact t
        · exact absurd (t ▸ Nat.gcd_dvd_right p q) b
      obtain ⟨s,e⟩ := w.power
      unfold k
      rw [e]
      exact (co.symm.pow_right _).gcd_eq_one
  have val : U p (Fin.ofNat N m) ↔ ¬p ∣ m := by
    simp only [U,Fin.val_ofNat,Nat.dvd_mod_iff w.divides]
  have cv : (↑(N / p) : Rat) = 1/(↑p : Rat)*↑N := by
    have he := congrArg (fun i : Nat => (i : Rat)) (Nat.mul_div_cancel' w.divides)
    simp only [Rat.natCast_mul] at he
    have a := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hp')
    rw [← he,← Rat.mul_assoc,a,Rat.one_mul]
  have vl := Nat.div_le_self N p
  have c := cast_sub vl
  have s := cast_sub (Nat.pow_le_pow_left vl 2)
  have u := cast_sub (Nat.pow_le_pow_left vl 3)
  have base : (↑k : Rat)*↑(N/k) = ↑N := by
    rw [← Rat.natCast_mul,Nat.mul_div_cancel' hk]
  by_cases pq : p ∣ q
  · have ne : k ≠ 1 := fun f => equiv.mp f pq
    have hv : U p (Fin.ofNat N (r % k)) ↔ ¬p ∣ r := by
      have z : p ∣ k := Nat.dvd_gcd pq w.divides
      simp only [U,Fin.val_ofNat,Nat.dvd_mod_iff w.divides,Nat.dvd_mod_iff z]
    change (↑k : Rat) * ↑(progressWeight m r _ k) = _
    simp only [progressWeight,ne,ite_false,localNumber,term,hp,pq,ite_true,val,hv,
      Rat.natCast_mul, ← Rat.mul_assoc,base]
    by_cases pm : p ∣ m <;> by_cases pr : p ∣ r <;>
      simp only [pm,pr,not_true_eq_false,not_false_eq_true,ite_true,ite_false,
        Rat.natCast_mul,Rat.natCast_pow,c,s,u,cv] <;> grind
  · have eq := equiv.mpr pq
    change (↑k : Rat) * ↑(progressWeight m r _ k) = _
    rw [eq]
    simp only [progressWeight,totalNumber,term,hp,pq,ite_true,ite_false,val,generic]
    by_cases pm : p ∣ m <;>
      simp only [pm,not_true_eq_false,not_false_eq_true,ite_true,ite_false,
        Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,c,s,cv] <;> grind

theorem normal (z : Factors N) (m q r : Nat) :
    (↑(Nat.gcd q N) : Rat) * ↑(progressWeight m r z (Nat.gcd q N)) =
      (↑N : Rat)^4 * tree m q r z := by
  induction z with
  | one => simp [tree,progressWeight]; decide +kernel
  | power p k w => exact leaf w m q r
  | @join A B a b h ha hb =>
    letI : NeZero A := ⟨Nat.ne_of_gt a.pos⟩
    have k := splitModulus h (Nat.gcd_dvd_right q (A*B))
    have x : Nat.gcd (Nat.gcd q (A*B)) A = Nat.gcd q A := by
      rw [Nat.gcd_assoc,Nat.gcd_eq_right (Nat.dvd_mul_right _ _)]
    have y : Nat.gcd (Nat.gcd q (A*B)) B = Nat.gcd q B := by
      rw [Nat.gcd_assoc,Nat.gcd_eq_right (Nat.dvd_mul_left _ _)]
    rw [x,y] at k
    rw [progressWeight,x,y,← k,tree]
    simp only [Rat.natCast_mul]
    have j := congrArg (fun r' => r' * ((↑(Nat.gcd q B) : Rat) *
      ↑(progressWeight m r b (Nat.gcd q B)))) ha
    rw [hb] at j
    grind

def mask (f : Nat → Rat) (N p : Nat) := if prime p = true ∧ p ∣ N then f p else 1

private theorem two (f : Nat → Rat) (h : Nat.Coprime A B) (Y : Nat) :
    partialProduct (mask f (A*B)) Y =
      partialProduct (mask f A) Y * partialProduct (mask f B) Y := by
  induction Y with
  | zero => simp [partialProduct]
  | succ y ih =>
    have e : mask f (A*B) (y+1) = mask f A (y+1)*mask f B (y+1) := by
      by_cases pr : prime (y+1) = true
      · have ne (a : y+1 ∣ A) (b : y+1 ∣ B) : False := by
          have t := Nat.dvd_gcd a b
          rw [h.gcd_eq_one] at t
          exact Nat.not_le_of_lt ((prime_spec _).mp pr).1 (Nat.le_of_dvd (by decide) t)
        simp only [mask,pr,true_and,dividePrime pr]
        split <;> split <;> split <;> grind
      · simp [mask,pr]
    rw [partialProduct,ih,e,partialProduct,partialProduct]
    grind

def Smooth (N Y : Nat) := ∀ p, prime p = true → p ∣ N → p ≤ Y

theorem tree_cutoff (z : Factors N) (m q r Y : Nat) (h : Smooth N Y) :
    tree m q r z = partialProduct (mask (term m q r) N) Y := by
  induction z with
  | one =>
    have a (l : Nat) : mask (term m q r) 1 l = 1 := by
      unfold mask
      split
      next t => exact False.elim (Nat.not_le_of_lt ((prime_spec _).mp t.1).1
        (Nat.le_of_dvd (by decide) t.2))
      next => rfl
    clear h
    induction Y with
    | zero => rfl
    | succ i ih => rw [partialProduct,a,Rat.mul_one,ih]
  | power p N w =>
    have pr := (prime_spec p).mpr ⟨w.gt,w.prime⟩
    have prop (j : Nat) : partialProduct (mask (term m q r) N) j =
        if p ≤ j then term m q r p else 1 := by
      induction j with
      | zero => simp [partialProduct,show ¬p ≤ 0 by have := w.gt; omega]
      | succ j ih =>
        rw [partialProduct,ih]
        by_cases eq : j+1=p
        · have ne : ¬ p ≤ j := by omega
          simp [mask,eq,ne,pr,w.divides]
        · have ne : ¬ (prime (j+1) = true ∧ j+1 ∣ N) :=
            fun a => eq (onlyPrime w a.1 a.2)
          rw [mask,ite_eq_right ne,Rat.mul_one]
          split <;> split <;> first | rfl | omega
    rw [prop,ite_eq_left (h p pr w.divides),tree]
  | @join A B a b cop ha hb =>
    rw [tree,two _ cop,ha (fun p hp d => h p hp (Nat.dvd_trans d (Nat.dvd_mul_right _ _))),
      hb (fun p hp d => h p hp (Nat.dvd_trans d (Nat.dvd_mul_left _ _)))]

def modulus : Nat → Nat
  | 0 => 1
  | y+1 => modulus y * (y+1)

theorem modulus_pos (Y : Nat) : 0 < modulus Y := by
  induction Y with
  | zero => decide
  | succ y ih => exact Nat.mul_pos ih (Nat.succ_pos _)

instance (Y : Nat) : NeZero (modulus Y) := ⟨Nat.ne_of_gt (modulus_pos Y)⟩

theorem divides_factorial {i Y : Nat} (hi : 0 < i) (h : i ≤ Y) : i ∣ modulus Y := by
  induction Y with
  | zero => omega
  | succ y ih =>
    rw [modulus]
    by_cases eq : i=y+1
    · rw [eq]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem factorial_smooth (Y : Nat) : Smooth (modulus Y) Y := by
  intro p hp d
  induction Y with
  | zero =>
    have t := Nat.le_of_dvd (modulus_pos 0) d
    have := ((prime_spec p).mp hp).1
    rw [modulus] at t
    omega
  | succ y ih =>
    rw [modulus,dividePrime hp] at d
    exact d.elim (fun a => Nat.le_succ_of_le (ih a)) (Nat.le_of_dvd (Nat.succ_pos _))

theorem exact_mass [NeZero N] {q Y : Nat} (hq : q ∣ N) (m r : Nat)
    (h : Smooth N Y) (cs : ∀ p, prime p = true → p ≤ Y → p ∣ N) :
    (↑q : Rat) * ↑(progressMass N m q r) =
      (↑N : Rat)^4 * density m q r Y := by
  obtain ⟨z⟩ := factorable N (Nat.pos_of_neZero N)
  have g := normal z m q r
  rw [Nat.gcd_eq_left hq,← progress_product z m r q hq,tree_cutoff z m q r Y h] at g
  have e : ∀ y, y ≤ Y →
      partialProduct (mask (term m q r) N) y = density m q r y := by
    intro y hy
    unfold density
    induction y with
    | zero => rfl
    | succ y ih =>
      have f : mask (term m q r) N (y+1) = term m q r (y+1) := by
        by_cases a : prime (y+1) = true
        · simp [mask,a,cs _ a hy]
        · simp [mask,term,a]
      rw [partialProduct,ih (by omega),f,partialProduct]
  rwa [e Y (by omega)] at g

/-- Counting filtered residue rows in the factorial tower. -/
noncomputable def rows (m q r Y : Nat) := progressMass (modulus Y) m q r
noncomputable def rowDensity (m q r Y : Nat) :=
  (↑q : Rat) * ↑(rows m q r Y) / (↑(modulus Y) : Rat)^4

theorem actual_rows {m Y : Nat} (hm : 0 < m) (hy : m ≤ Y) (q r : Nat) :
    Count (fun x : FamilyI (modulus Y) m => x.1.val % q = r % q) (rows m q r Y) ∧
    Count (fun x : FamilyII (modulus Y) m => x.1.val % q = r % q) (rows m q r Y) ∧
    ∃ j, Count (fun x : FamilyI (modulus Y) 1 => x.1.val % q = r % q ∧
      m ∣ x.2.val.d.val) j ∧ j*m = rows m q r Y :=
  progressionCounts (divides_factorial hm hy) q r

theorem row_eq {q Y : Nat} (hq : 0 < q) (hy : q ≤ Y) (m r : Nat) :
    rowDensity m q r Y = density m q r Y := by
  have h := exact_mass (divides_factorial hq hy) m r (factorial_smooth Y)
    (fun p pr hp => divides_factorial (by have := ((prime_spec p).mp pr).1; omega) hp)
  have nz : (↑(modulus Y) : Rat)^4 ≠ 0 := by
    rw [← Rat.natCast_pow]
    exact Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (Nat.pow_pos (modulus_pos Y)))
  rw [rowDensity,rows,h]
  rw [Rat.div_def,Rat.mul_comm _ (density m q r Y),Rat.mul_assoc,Rat.mul_inv_cancel _ nz,Rat.mul_one]

theorem rows_limit {m q r : Nat} (hm : 0 < m) (hq : 0 < q)
    (h : Nat.gcd (Nat.gcd m q) r = 1) :
    Egyptian.Enclosures.CauchyQ (rowDensity m q r) ∧
    Egyptian.Enclosures.StrictBelow (fun _ => 0) (rowDensity m q r) := by
  obtain ⟨a,ε,b,B,c⟩ := euler_limit hm hq h
  constructor
  · intro d
    obtain ⟨T,u⟩ := a d
    refine ⟨q+T,fun i j hi hj => ?_⟩
    rw [row_eq hq (by omega : q ≤ i),row_eq hq (by omega : q ≤ j)]
    exact u i j (by omega) (by omega)
  · refine ⟨ε,b,q+B,fun i j hi hj => ?_⟩
    rw [row_eq hq (by omega : q ≤ j)]
    exact c i j (by omega) (by omega)

#print axioms exact_mass
#print axioms actual_rows
#print axioms row_eq
#print axioms rows_limit
#print axioms normal
#print axioms tree_cutoff
#print axioms leaf
end Egyptian.Density
