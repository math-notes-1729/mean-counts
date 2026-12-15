import BalancedPacket

/-! Adjacent exponent pairs in a multiplicative divisor window.
Read the selected primes from small to large. Projecting one pair to
the remaining divisors enlarges the width by at most one prime factor,
regardless of its multiplicity in the original integer. -/
namespace Egyptian.BandPair
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
open Egyptian.BalancedPacket (selected narrow selected_nd selected_iff)
set_option autoImplicit false

variable {p M e N W i j d : Nat} {S ps : List Nat}

/-- The current multiplier includes the product of the primes already removed. -/
def Separated : Nat → List Nat → Prop
  | _, [] => True
  | W, p :: ps => W < p ∧ Separated (W*p) ps

def Occupied (N : Nat) (ps : List Nat) : Prop :=
  ∀ p ∈ ps, prime p = true ∧ p ∣ N

def Window (W : Nat) (S : List Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ W*y

theorem above (h : Separated W ps) (m : p ∈ ps) : W < p := by
  induction ps generalizing W with
  | nil => simp at m
  | cons q qs ih =>
    obtain ⟨lo,rest⟩ := h
    rcases List.mem_cons.mp m with rfl | b
    · exact lo
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right W (by omega : 0 < q)) (ih rest b)

/-- No extra distinctness condition is needed. -/
theorem distinct (a : 0 < W) (h : Separated W ps) : ps.Nodup := by
  induction ps generalizing W with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    obtain ⟨lo,rest⟩ := h
    refine List.nodup_cons.mpr ⟨fun m => ?_,ih (Nat.mul_pos a (by omega)) rest⟩
    exact Nat.not_le_of_gt (above rest m) (Nat.le_mul_of_pos_left p a)

private theorem exp_le (hp : 0 < p) (free : ¬p ∣ M)
    (h : p^i ∣ p^e*M) : i ≤ e := by
  apply Nat.le_of_not_gt
  intro bad
  have s := Nat.dvd_trans (Nat.pow_dvd_pow p (show e+1 ≤ i by omega)) h
  rw [Nat.pow_succ] at s
  exact free (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) s)

/-- Actual divisors correspond exactly to the allowed exponent and residual choices. -/
theorem factor_iff (pr : prime p = true) (m : 0 < M) (free : ¬p ∣ M) :
    d ∣ p^e*M ↔ ∃ i u, i ≤ e ∧ u ∣ M ∧ d = p^i*u := by
  have pp : 0 < p := Nat.le_of_lt ((prime_spec _).mp pr).1
  constructor
  · intro h
    obtain ⟨i,u,rfl,fu⟩ := MeanDensity.Composite.strip ((prime_spec _).mp pr) d
      (Nat.pos_of_dvd_of_pos h (Nat.mul_pos (Nat.pow_pos pp) m))
    refine ⟨i,u,exp_le pp free (Nat.dvd_trans (Nat.dvd_mul_right _ _) h),?_,rfl⟩
    exact (((Split.cop pr _).mpr fu).symm.pow_right e).dvd_of_dvd_mul_left
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) h)
  · rintro ⟨i,u,le,dv',rfl⟩
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p le) dv'

theorem tau_factor (pr : prime p = true) (m : 0 < M) (free : ¬p ∣ M) (e : Nat) :
    tau (p^e*M) = (e+1)*tau M := by
  have pp : 0 < p := Nat.le_of_lt ((prime_spec _).mp pr).1
  let rows := cross (List.range (e+1)) (fun _ => dvs M)
  let value := fun a : Nat × Nat => p^a.1*a.2
  have nd : (rows.map value).Nodup := by
    apply ndmap (ndcross List.nodup_range (fun _ => dnd M))
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    change p^i*x = p^j*y at eq
    have fx : ¬p ∣ x := fun h => free (Nat.dvd_trans h ((dv m).mp (mem_cross.mp hx).2))
    have fy : ¬p ∣ y := fun h => free (Nat.dvd_trans h ((dv m).mp (mem_cross.mp hy).2))
    have u : i ≤ j := exp_le pp fy (by rw [← eq]; exact Nat.dvd_mul_right _ _)
    have v : j ≤ i := exp_le pp fx (by rw [eq]; exact Nat.dvd_mul_right _ _)
    obtain rfl := Nat.le_antisymm u v
    exact Prod.ext rfl (Nat.mul_left_cancel (Nat.pow_pos pp) eq)
  have same : (dvs (p^e*M)).length = (rows.map value).length := by
    apply eq_len (dnd _) nd
    intro d
    rw [dv (Nat.mul_pos (Nat.pow_pos pp) m),factor_iff pr m free,List.mem_map]
    constructor
    · rintro ⟨i,u,le,h,rfl⟩
      exact ⟨(i,u),mem_cross.mpr ⟨List.mem_range.mpr (by omega),(dv m).mpr h⟩,rfl⟩
    · rintro ⟨⟨i,u⟩,h,rfl⟩
      obtain ⟨a,b⟩ := mem_cross.mp h
      exact ⟨i,u,Nat.le_of_lt_succ (List.mem_range.mp a),(dv m).mp b,rfl⟩
  simpa only [tau,rows,List.length_map,cross_sum,List.map_const',List.sum_replicate_nat,
    List.length_range] using same

/-- Pair 2j with 2j+1. If 2j is the final exponent, the higher
candidate cannot occur in S because every member divides the sample. -/
def bucket (S : List Nat) (p M j : Nat) : List Nat :=
  (dvs M).filter fun u => decide (p^(2*j)*u ∈ S ∨ p*(p^(2*j)*u) ∈ S)

theorem bucket_iff {u : Nat} (m : 0 < M) :
    u ∈ bucket S p M j ↔ u ∣ M ∧ (p^(2*j)*u ∈ S ∨ p*(p^(2*j)*u) ∈ S) := by
  simp only [bucket,List.mem_filter,dv m,decide_eq_true_eq]

theorem exclusive (h : Window W S) (lt : W < p) {x : Nat}
    (px : 0 < x) (a : x ∈ S) : p*x ∉ S :=
  fun b => Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt px) (h _ b _ a)

/-- Projection of one exponent pair costs a single factor p in the width. -/
theorem bucket_window (h : Window W S) (pp : 0 < p) (m : 0 < M) (j : Nat) :
    Window (W*p) (bucket S p M j) := by
  have span : ∀ u ∈ bucket S p M j,
      ∃ x ∈ S, p^(2*j)*u ≤ x ∧ x ≤ p*(p^(2*j)*u) := by
    intro u hu
    have le := Nat.le_mul_of_pos_left (p^(2*j)*u) pp
    rcases ((bucket_iff m).mp hu).2 with a|b
    · exact ⟨_,a,Nat.le_refl _,le⟩
    · exact ⟨_,b,le,Nat.le_refl _⟩
  intro u hu v hv
  obtain ⟨x,hx,lo,_⟩ := span u hu
  obtain ⟨y,hy,_,hi⟩ := span v hv
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pp : 0 < p^(2*j))
  exact Nat.le_trans (Nat.le_trans lo (h x hx y hy))
    (Nat.le_trans (Nat.mul_le_mul_left W hi) (Nat.le_of_eq (by ac_rfl)))

private def recover (S : List Nat) (p : Nat) (a : Nat × Nat) : Nat :=
  let z := p^(2*a.1)*a.2
  if z ∈ S then z else p*z

/-- Each selected divisor is recovered from its unique pair and residual.
Coverage suffices for the bound, so no arbitrary inverse is required. -/
theorem pair_count (pr : prime p = true) (lt : W < p) (m : 0 < M) (free : ¬p ∣ M)
    (nd : S.Nodup) (sub : S ⊆ dvs (p^e*M)) (h : Window W S) :
    S.length ≤ ((List.range (e/2+1)).map fun j => (bucket S p M j).length).sum := by
  let rows := cross (List.range (e/2+1)) (bucket S p M)
  have pp : 0 < p := by omega
  have cover : S ⊆ rows.map (recover S p) := by
    intro d hd
    obtain ⟨i,u,le,du,rfl⟩ := (factor_iff pr m free).mp
      ((dv (Nat.mul_pos (Nat.pow_pos pp) m)).mp (sub hd))
    let j := i/2
    have r : j ∈ List.range (e/2+1) := List.mem_range.mpr (by unfold j; omega)
    have cases' : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
    apply List.mem_map.mpr
    refine ⟨(j,u),?_,?_⟩
    · apply mem_cross.mpr
      refine ⟨r,(bucket_iff m).mpr ⟨du,?_⟩⟩
      rcases cases' with a|a
      · exact Or.inl (by rwa [← a])
      · rw [a,Nat.pow_succ',Nat.mul_assoc] at hd
        exact Or.inr hd
    · change (if p^(2*j)*u ∈ S then p^(2*j)*u else p*(p^(2*j)*u)) = p^i*u
      rcases cases' with a|a
      · rw [← a,ite_eq_left hd]
      · rw [a,Nat.pow_succ',Nat.mul_assoc] at hd ⊢
        have px := Nat.mul_pos (Nat.pow_pos pp : 0 < p^(2*j)) (Nat.pos_of_dvd_of_pos du m)
        exact ite_eq_right (fun b => exclusive h lt px b hd)
  have le := nd.length_le_of_subset cover
  simpa only [rows,List.length_map,cross_sum] using le


private theorem sum_bound {A B : Nat} (xs : List Nat) (f : Nat → Nat)
    (b : ∀ j, A * f j ≤ B) : A * (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (b j)

private theorem remaining (hw : 0 < W) (pp : 0 < p) (sep : Separated (W*p) ps)
    (occ : Occupied (p^e*M) (p::ps)) : Occupied M ps := by
  intro q hq
  obtain ⟨pr,dq⟩ := occ q (List.mem_cons_of_mem _ hq)
  have lt : p < q := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hw) (above sep hq)
  have no : ¬ q ∣ p := fun u => Nat.not_le_of_gt lt (Nat.le_of_dvd pp u)
  exact ⟨pr,(((Split.cop pr p).mpr no).pow_right e).dvd_of_dvd_mul_left dq⟩

/-- The ratio of group count to exponent count peaks at multiplicity two. -/
theorem pair_ratio (pos : 0 < e) : 3*(e/2+1) ≤ 2*(e+1) := by omega

/-- One discount for each selected prime, with its full multiplicity in N. -/
theorem discount (n : 0 < N) (hw : 0 < W) (sep : Separated W ps)
    (occ : Occupied N ps) (nd : S.Nodup) (sub : S ⊆ dvs N) (h : Window W S) :
    3^ps.length * S.length ≤ 2^ps.length * tau N := by
  induction ps generalizing W N S with
  | nil => simpa only [List.length_nil,Nat.pow_zero,Nat.one_mul,tau]
      using nd.length_le_of_subset sub
  | cons p ps ih =>
    obtain ⟨lt,rest⟩ := sep
    have pp : 0 < p := by omega
    obtain ⟨pr,dp⟩ := occ p List.mem_cons_self
    obtain ⟨e,M,rfl,free⟩ := MeanDensity.Composite.strip ((prime_spec _).mp pr) N n
    have m : 0 < M := Nat.pos_of_mul_pos_left n
    have pe : 0 < e := by
      cases e with
      | zero => simp only [Nat.pow_zero,Nat.one_mul] at dp; exact False.elim (free dp)
      | succ => exact Nat.succ_pos _
    have tail := remaining hw pp rest occ
    have step (j : Nat) :
        3^ps.length * (bucket S p M j).length ≤ 2^ps.length * tau M :=
      ih m (Nat.mul_pos hw pp) rest tail ((dnd M).filter _)
        (fun _ b => (List.mem_filter.mp b).1) (bucket_window h pp m j)
    have total := sum_bound (List.range (e/2+1)) (fun j => (bucket S p M j).length) step
    rw [List.length_range] at total
    have count := pair_count pr lt m free nd sub h
    have bound := Nat.le_trans (Nat.mul_le_mul_left (3^ps.length) count) total
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc,tau_factor pr m free,Nat.pow_succ']
    apply Nat.le_trans (Nat.mul_le_mul_left 3 bound)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (pair_ratio pe)) (Nat.le_of_eq (by ac_rfl))

/-- The selector and hence the window may vary with both sample coordinates. -/
theorem actual {a D w : Nat} {f : Nat → Nat → Nat → Bool}
    (h : narrow w (selected f a D)) (sep : Separated (2^w) ps)
    (occ : Occupied (a*a*D+1) ps) :
    3^ps.length * (selected f a D).length ≤ 2^ps.length * tau (a*a*D+1) :=
  discount (Nat.succ_pos _) (Nat.pow_pos (by decide)) sep occ (selected_nd f a D)
    (fun _ m => (dv (Nat.succ_pos _)).mpr (selected_iff.mp m).1) h

#print axioms above
#print axioms distinct
#print axioms factor_iff
#print axioms tau_factor
#print axioms bucket_iff
#print axioms exclusive
#print axioms bucket_window
#print axioms pair_count
#print axioms pair_ratio
#print axioms discount
#print axioms actual
end Egyptian.BandPair
