import PrimeDistribution

/-! Arbitrary lists of residues with signed rational coefficients.
The same residue can occur several times. Nonunits are handled in the
model and in the actual count instead of being removed by hypothesis. -/
namespace Egyptian.PrimeRows
open Egyptian.Finite Egyptian.PrimeTransfer Egyptian.PrimeMesh
open Egyptian.PrimeWeighted Egyptian.PrimeContinuity Egyptian.PrimeLimit
open Egyptian.LiPoint (Point floor)
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Row := Nat × Rat
abbrev Table := Nat → List Row

def model (x : Point) (q r j : Nat) :=
  if Nat.gcd r q = 1 then actual x j q else 0
def residue (x : Point) (q r j : Nat) :=
  (↑(interval q (r%q) (floor x)) : Rat) - model x q r j
def cost (T : Table) (q : Nat) := ((T q).map (fun t => t.2.abs)).sum
def group (x : Point) (T : Table) (q j : Nat) :=
  ((T q).map fun t => t.2 * residue x q t.1 j).sum
def discrepancy (x : Point) (Q : Nat) (T : Table) (j : Nat) :=
  total (pos Q) (fun q => group x T q j)

theorem nonunit {q r N : Nat} (p : 0 < q) (h : q ≤ N/2) (u : Nat.gcd r q ≠ 1) :
    interval q (r%q) N = 0 := by
  have e : domain N (Band.hi (inClass q (r%q)) N) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n hn
    simp only [mem_domain,Band.hi,inClass,Bool.and_eq_true,decide_eq_true_eq] at hn
    have a := (Split.cop hn.2.1.1 q).mpr (fun d => by have := Nat.le_of_dvd p d;omega)
    apply u
    rw [Nat.gcd_comm,Nat.gcd_rec,← hn.2.1.2,← Nat.gcd_rec,Nat.gcd_comm]
    exact a.gcd_eq_one
  unfold interval Band.inc Band.count
  rw [e];rfl

theorem single {x : Point} {q : Nat} (r j : Nat) (p : 0 < q) (h : q ≤ floor x/2) :
    (residue x q r j).abs ≤ delta x j q := by
  unfold residue model
  by_cases a : Nat.gcd r q = 1
  · rw [ite_eq_left a]
    apply le_top
    simp only [units,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ p,by rw [← Nat.gcd_rec,Nat.gcd_comm];exact a⟩
  rw [ite_eq_right a,nonunit p h a,abs_bounds]
  have : 0 ≤ delta x j q := top_nn _ _
  grind

theorem scale {b v z : Rat} (h : v.abs ≤ z) : (b*v).abs ≤ b.abs*z := by
  have t := abs_bounds.mp h
  rw [abs_bounds]
  by_cases p : 0 ≤ b
  · have a := Rat.mul_le_mul_of_nonneg_left t.1 p
    have c := Rat.mul_le_mul_of_nonneg_left t.2 p
    rw [Rat.abs_of_nonneg p];grind
  · have n : 0 ≤ -b := by grind
    have a := Rat.mul_le_mul_of_nonneg_left t.1 n
    have c := Rat.mul_le_mul_of_nonneg_left t.2 n
    rw [Rat.abs_of_nonpos (by grind : b ≤ 0)];grind

theorem triangle {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ a ∈ l, (f a).abs ≤ g a) : (l.map f).sum.abs ≤ (l.map g).sum := by
  induction l with
  | nil => rw [abs_bounds];simp
  | cons a l ih =>
    have t := abs_bounds.mp (h a List.mem_cons_self)
    have v := abs_bounds.mp (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))
    rw [abs_bounds,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    grind

theorem dominated {x : Point} {Q : Nat} (h : Q ≤ floor x/2) (T : Table) (j : Nat) :
    (discrepancy x Q T j).abs ≤ sum x Q (cost T) j := by
  unfold discrepancy sum total
  apply triangle
  intro q hq
  obtain ⟨a,b⟩ := mem_pos.mp hq
  have e (l : List Row) : (l.map fun t => t.2.abs).sum * delta x j q =
      (l.map fun t => t.2.abs*delta x j q).sum := by
    induction l with
    | nil => simp
    | cons t l ih => simp only [List.map_cons,List.sum_cons];grind
  unfold group cost
  rw [e]
  apply triangle
  exact fun t _ => scale (single t.1 j a (Nat.le_trans b h))

theorem continuous (x : Point) (Q : Nat) (T : Table) :
    Enclosures.CauchyQ (discrepancy x Q T) := by
  unfold discrepancy total
  apply Low.cauchy_sum
  intro q _
  unfold group
  apply Low.cauchy_sum
  intro t _
  apply times (Low.cauchy_constant _)
  unfold residue model actual
  apply minus (Low.cauchy_constant _)
  by_cases c : Nat.gcd t.1 q = 1
  · simp only [ite_eq_left c]
    exact times (minus (LiPoint.cauchy _) (LiPoint.cauchy _)) (Low.cauchy_constant _)
  simp only [ite_eq_right c]
  exact Low.cauchy_constant 0

theorem half_range {N Q s : Nat} (p : 4 ≤ N) (ps : 0 < s) (h : Q^(2*s)*N ≤ N^s) :
    Q ≤ N/2 := by
  have z := LogSaving.reflect ps (show (Q^2)^s ≤ N^s by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < N)) h)
  by_cases g : Q ≤ 1
  · omega
  have := Nat.mul_le_mul_left Q (show 2 ≤ Q by omega)
  rw [show Q^2=Q*Q by grind] at z
  omega

theorem transfer (bv : PrimeSaving.PrefixDistribution) {s : Nat} (ps : 0 < s)
    (A D : Nat) (C : Rat) (hc : 1 ≤ C) :
    ∃ N₀ : Nat, ∃ K : Rat, 0 < K ∧ ∀ (x : Point) (Q : Nat) (T : Table),
      N₀ ≤ floor x → Q^(2*s)*floor x ≤ (floor x)^s →
      moment Q (cost T) ≤ C*PrimeSaving.ell (floor x) D →
      Below (fun j => (PrimeSaving.ell (floor x) A*discrepancy x Q T j).abs)
        (fun _ => K*↑(floor x)) := by
  obtain ⟨n,k,hk,u⟩ := PrimeDistribution.saving bv ps A D C hc
  refine ⟨4+n,k,hk,fun x Q T hn rng m => ?_⟩
  have a := (u x Q (cost T) (by omega) rng m).1
  have h := half_range (show 4 ≤ floor x by omega) ps rng
  refine ⟨absolute (times (Low.cauchy_constant _) (continuous _ _ _)),a.2.1,fun d => ?_⟩
  obtain ⟨J,z⟩ := a.2.2 d
  refine ⟨J,fun j i w v => ?_⟩
  have p := z j i w v
  have g := scale (b:=PrimeSaving.ell (floor x) A) (dominated h T j)
  rw [Rat.abs_of_nonneg (PrimeSaving.ell_nn _ _)] at g
  have y := (abs_bounds.mp (Rat.le_refl (a:=(PrimeSaving.ell (floor x) A*
    sum x Q (cost T) j).abs))).2
  have l := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans g y) (Rat.natCast_nonneg (a:=d))
  grind

#print axioms nonunit
#print axioms dominated
#print axioms continuous
#print axioms transfer
end Egyptian.PrimeRows
