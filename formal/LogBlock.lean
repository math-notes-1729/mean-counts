import LogPairs
import Selberg
namespace Egyptian.Harmonic
open Egyptian.Enclosures Egyptian.Selberg
set_option maxHeartbeats 1800000

def mass (s H : Nat) (f : Nat → Rat) := S (List.range' s H) f

theorem join (s a b : Nat) (f : Nat → Rat) :
    mass s (a+b) f = mass s a f + mass (s+a) b f := by
  simp [mass,← List.range'_append_1,S]

theorem first (s k : Nat) (f : Nat → Rat) :
    mass s (k+1) f = f s + mass (s+1) k f := by
  simp [mass,List.range'_succ]

theorem last (s k : Nat) (f : Nat → Rat) :
    mass s (k+1) f = mass s k f + f (s+k) := by
  rw [mass,List.range'_1_concat]
  simp [mass,S,Rat.add_zero]

theorem empty (s : Nat) (f : Nat → Rat) : mass s 0 f = 0 := rfl

def hsum (s H : Nat) := mass s H recp
def block (A : Nat) := hsum A A
def symmetric (B i : Nat) := hsum (3*B-i) (2*i)

theorem widen {B i : Nat} (hi : i < B) :
    symmetric B (i+1) = recp (3*B-(i+1))+symmetric B i+recp (3*B+i) := by
  unfold symmetric hsum
  rw [show 2*(i+1)=2*i+1+1 by omega,last,first,
     show 3*B-(i+1)+(2*i+1)=3*B+i by omega,
     show 3*B-(i+1)+1=3*B-i by omega]

theorem zero_poly (n : Nat) : poly 0 n = 0 := by
  rw [← horner_eq]
  cases n with
  | zero => rfl
  | succ n => rw [horner];simp [Rat.div_def,Rat.add_zero]

theorem period_partial {B : Nat} (hb : 0 < B) (n i : Nat) (hi : i ≤ B) :
    poly (mesh B i) n ≤ symmetric B i ∧
    (↑(n+1):Rat)*↑B*(symmetric B i - poly (mesh B i) n -
      recp (3*B-i) + recp (3*B)) ≤ ↑i := by
  induction i with
  | zero =>
    rw [show mesh B 0=0 by unfold mesh;grind,zero_poly,show symmetric B 0=0 from rfl,Nat.sub_zero]
    grind
  | succ i ih =>
    specialize ih (by omega)
    obtain ⟨x,y⟩ := one_cell hb hi n
    have g := decreasing (by omega : 0 < 3*B+i) (show 3*B+i ≤ 3*B+(i+1) by omega)
    rw [widen hi,Rat.natCast_add i]
    unfold pair at x y
    grind

/-- The true block of 2B reciprocal weights is between the partial
logarithm and that logarithm plus 1/(n+1)+1/(2B). -/
theorem dyadic_block {B : Nat} (hb : 0 < B) (n : Nat) :
    logApprox 2 n ≤ block (2*B) ∧
    block (2*B) ≤ logApprox 2 n + recp (n+1) + recp (2*B) := by
  have meshEnd : mesh B B = 1/3 := by
    have e := inverse (3*B) (by omega)
    rw [Rat.natCast_mul] at e
    unfold mesh
    grind
  obtain ⟨x,y⟩ := period_partial hb n B (Nat.le_refl _)
  rw [meshEnd,← at_third,show symmetric B B = block (2*B) by
    unfold symmetric block;rw [show 3*B-B=2*B by omega]] at x y
  rw [show 3*B-B=2*B by omega] at y
  refine ⟨x,?_⟩
  have a := positive (3*B) (by omega)
  have t := inverse (n+1) (by omega)
  have v := natpos hb
  have m := natpos (Nat.succ_pos n)
  have u : (↑(n+1):Rat)*(block (2*B)-logApprox 2 n-recp (2*B)+recp (3*B)) ≤ 1 :=
    Rat.le_of_mul_le_mul_right (by grind) v
  have w : block (2*B)-logApprox 2 n-recp (2*B)+recp (3*B) ≤ recp (n+1) :=
    Rat.le_of_mul_le_mul_right (by grind) m
  grind

theorem block_pow (j n : Nat) :
    logApprox 2 n ≤ block (2^(j+1)) ∧
      block (2^(j+1)) ≤ logApprox 2 n + recp (n+1) + recp (2^(j+1)) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact dyadic_block (Nat.pow_pos (by decide)) _

theorem block_convergence (k : Nat) :
    ∀ j n : Nat, 2*k ≤ j → 2*k ≤ n →
      logApprox 2 n ≤ block (2^(j+1)) ∧
      (↑k:Rat)*(block (2^(j+1))-logApprox 2 n) ≤ 1 := by
  intro j n hj hn
  have big : j < 2^(j+1) := by
    clear hj
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ]
      omega
  have tiny (d : Nat) (hd : 2*k < d) : (↑k:Rat)*recp d ≤ 1/2 := by
    have s := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hd)) (Rat.le_of_lt (positive d (by omega)))
    rw [Rat.natCast_mul] at s
    have e := inverse d (by omega)
    grind
  have a := tiny (n+1) (by omega)
  have b := tiny (2^(j+1)) (by omega)
  obtain ⟨d,e⟩ := block_pow j n
  have g := Rat.mul_le_mul_of_nonneg_left e (Rat.natCast_nonneg (a := k))
  exact ⟨d,by grind⟩

#print axioms period_partial
#print axioms dyadic_block
#print axioms block_pow
#print axioms block_convergence
end Egyptian.Harmonic
