import Columns

/-! Prime-sum reduction. Every input below is a property of an explicitly
defined finite list. There is no constant, theorem or axiom asserting
that the analytic inputs have been discharged. -/
namespace Egyptian.Columns
open Egyptian.Finite Egyptian.Boxes Egyptian.Dyadic Egyptian.Partition
set_option maxHeartbeats 1600000

theorem column_data {X i r : Nat} {k : Key} (hk : k ∈ strip X i r) :
    let q := k.1*k.2.1
    let f := k.2.2.1
    0 < q ∧ Nat.Coprime q f ∧ prime (num k) = true ∧ X/2 < num k ∧ num k ≤ X ∧
    num k + f = q*k.2.2.2 ∧ cap X (j k) = r := by
  obtain ⟨h1,h2⟩ := List.mem_filter.mp hk
  have h3 := (List.mem_filter.mp h1).1
  have h4 := (List.mem_filter.mp h3).1
  have h5 := (List.mem_filter.mp h4).1
  have h6 := (List.mem_filter.mp h5).1
  obtain ⟨ok,le,pr⟩ := mem_keys.mp h6
  simp only [half,Bool.and_eq_true,decide_eq_true_eq] at pr
  obtain ⟨hm,_,ha,_,_,hd,_,_,_,nf,ef,_⟩ := ok.2
  rw [← ok.1] at nf ef
  have hd' : 0 < k.2.1 := ok.1.symm ▸ (Nat.mul_pos hm hd)
  have cp : Nat.Coprime (k.1*k.2.1) (cofactor k*k.2.2.1) := by
    change cofactor k*k.2.2.1 = k.1*k.1*k.2.1+1 at ef
    rw [Nat.coprime_iff_gcd_eq_one,ef,Nat.mul_assoc,Nat.add_comm, Nat.gcd_add_mul_right_right,
      Nat.gcd_one_right]
  exact ⟨Nat.mul_pos ha hd',(Nat.coprime_mul_iff_right.mp cp).2,pr.1,pr.2,le,nf,of_decide_eq_true h2⟩

theorem unique_prime {X i r : Nat} {u v : Key}
    (hu : u ∈ strip X i r) (hv : v ∈ strip X i r)
    (hp : project u = project v) (eq : num u = num v) : u = v := by
  have ⟨a,_,_,_,_,h,_⟩ := column_data hu
  have ⟨_,_,_,_,_,g,_⟩ := column_data hv
  obtain ⟨ha,hd,hf⟩ : u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 := by
    simpa only [project,Prod.mk.injEq] using hp
  rw [← ha,← hd,← hf,←eq] at g
  exact Prod.ext ha (Prod.ext hd (Prod.ext hf (Nat.mul_left_cancel a (h.symm.trans g))))

def AnalyticInputs (C X : Nat) :=
  (costs X).exceptional ≤ C * mass X ∧
  (∀ i < L X, ∀ r < L X, NearInputs X i r C) ∧
  (∀ i < L X, ∀ s < L X, ∀ r < s+1, (s+1)*(costs X).far i s r ≤ C*X)

theorem transfer {C X : Nat} (h : AnalyticInputs C X) :
    BoxBounds (C*C) X := by
  have l : C ≤ C*C := by
    cases C with
    | zero => decide
    | succ c => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ⟨Nat.le_trans h.1 (Nat.mul_le_mul_right _ l),
    fun i hi r hr => near_bound (h.2.1 i hi r hr),
    fun i hi s hs r hr => Nat.le_trans (h.2.2 i hi s hs r hr) (Nat.mul_le_mul_right _ l)⟩

/-- Finite exceptions to the three asymptotic estimates cost an explicit
constant, bounded by their sum. -/
theorem absorb (M : Nat) :
    ∃ C, ∀ X < M, 0 < X → BoxBounds C X := by
  have big : ∀ N, ∃ B, ∀ i < N, ∀ r < N, ∀ t < N,
      (costs N).exceptional ≤ B ∧
      (r+1)*((costs N).near i r*(costs N).near i r) ≤ B ∧
      (r+1)*(costs N).far i r t ≤ B := by
    intro N
    let k := (sample N).length
    have nle : ∀ i, (rowA N i).length ≤ k := by
      intro i
      exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
    have nr : ∀ i r, (costs N).near i r ≤ k :=
      fun i r => Nat.le_trans (List.length_filter_le _ _)
        (Nat.le_trans (List.length_filter_le _ _) (nle i))
    have fr : ∀ i r t, (costs N).far i r t ≤ k :=
      fun i r t => Nat.le_trans (List.length_filter_le _ _)
        (Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (List.length_filter_le _ _) (nle i)))
    refine ⟨k+N*(k*k)+N*k,?_⟩
    intro i _ r hr t _
    have e : (costs N).exceptional ≤ k := List.length_filter_le _ _
    have q := Nat.mul_le_mul (show r+1 ≤ N from hr) (Nat.mul_self_le_mul_self (nr i r))
    have v := Nat.mul_le_mul (show r+1 ≤ N from hr) (fr i r t)
    omega
  induction M with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ M ih =>
    obtain ⟨B,hB⟩ := big M
    obtain ⟨D,hD⟩ := ih
    refine ⟨D+B,?_⟩
    intro X hx px
    by_cases hm : X < M
    · obtain ⟨e,n,f⟩ := hD X hm px
      have c : D ≤ D+B := by omega
      have v := Nat.mul_le_mul_right X c
      exact ⟨Nat.le_trans e (Nat.mul_le_mul_right _ c),
        fun i hi r hr => Nat.le_trans (n i hi r hr)
          (Nat.mul_le_mul_right _ (Nat.mul_self_le_mul_self v)),
        fun i hi s hs t ht => Nat.le_trans (f i hi s hs t ht) v⟩
    have h : X=M := by omega
    subst X
    have lg : L M ≤ M := by
      have e : ∀ n : Nat, n < 2^n := by
        intro n
        induction n with
        | zero => decide
        | succ n ih => rw [Nat.pow_succ]; omega
      exact (Nat.log2_lt (by omega : M ≠ 0)).mpr (e M)
    have sl : 0 < L M := Nat.succ_pos _
    have q : B ≤ (D+B)*M :=
      Nat.le_trans (by omega : B ≤ D+B) (Nat.le_mul_of_pos_right _ px)
    have sm := Nat.mul_pos (Nat.mul_pos px sl) sl
    have sq : ∀ n : Nat, n ≤ n*n := by
      intro n; cases n with
      | zero => decide
      | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have u : B ≤ (D+B)*M*((D+B)*M)*L M :=
      Nat.le_trans q (Nat.le_trans (sq _)
        (Nat.le_mul_of_pos_right _ sl))
    refine ⟨Nat.le_trans (hB 0 px 0 px 0 px).1
      (Nat.le_trans (by omega : B ≤ D+B) (Nat.le_mul_of_pos_right _ sm)),?_,?_⟩
    · intro i hi r hr
      exact Nat.le_trans (hB i (by omega) r (by omega) 0 px).2.1 u
    · intro i hi s hs t ht
      exact Nat.le_trans (hB i (by omega) s (by omega) t (by omega)).2.2 q
theorem upper {C M : Nat} (h : ∀ X, M ≤ X → AnalyticInputs C X) :
    ∃ K : Nat, ∀ X : Nat, ∀ choose : Nat → Nat, (∀ p ∈ domain X prime, 0 < choose p) →
      primeSum X choose ≤ K * mass X := by
  obtain ⟨D,d⟩ := absorb M
  refine ⟨2*(8*(C*C+D)+4),?_⟩
  intro X choose hc
  apply from_actual_boxes (C := C*C+D) _ X choose hc
  intro x px
  obtain ⟨k,u,t⟩ : ∃ k, k ≤ C*C+D ∧ BoxBounds k x := by
    rcases Nat.lt_or_ge x M with lo|hi
    · exact ⟨D, by omega, d x lo px⟩
    · exact ⟨C*C, by omega, transfer (h x hi)⟩
  obtain ⟨e,n,f⟩ := t
  have v := Nat.mul_le_mul_right x u
  exact ⟨Nat.le_trans e (Nat.mul_le_mul_right _ u),
    fun i hi r hr => Nat.le_trans (n i hi r hr)
      (Nat.mul_le_mul_right _ (Nat.mul_self_le_mul_self v)),
    fun i hi s hs t ht => Nat.le_trans (f i hi s hs t ht) v⟩

#print axioms column_data
#print axioms unique_prime
#print axioms absorb
#print axioms upper
end Egyptian.Columns
