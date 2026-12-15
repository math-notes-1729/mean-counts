import RectCover
import LogReadings

/-! Darboux version of Lemma 5.1, arbitrary positive integer starting points. -/
namespace Egyptian.LogWindows
open Egyptian.IntegralLog Egyptian.Harmonic Egyptian.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {X n m y i j t : Nat}

open Egyptian.RectCover Egyptian.LogReadings
open Egyptian.BalancedPacket (selected selected_iff narrow)
set_option exponentiation.threshold 1100

def widthAt (n : Nat) := 2^(n.log2/2-2)

theorem width_size (n : Nat) (p : 0 < n) (h : 8 ≤ n.log2) :
    4 ≤ widthAt n ∧ 16*(widthAt n)^2 ≤ n := by
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n.log2/2-2 by omega),?_⟩
  rw [widthAt,show (16:Nat)=2^4 by decide,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 4+(n.log2/2-2)*2 ≤ n.log2))
    (Nat.log2_self_le (Nat.ne_of_gt p))

theorem width_lower (n W : Nat) (h : 2*(W+16) ≤ n.log2) :
    64*W*n < (widthAt n)^3 := by
  have a : W ≤ 2^W := Nat.le_of_lt Nat.lt_two_pow_self
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 64 a) (Nat.le_of_lt (Nat.lt_log2_self (n:=n)))
  apply Nat.lt_of_le_of_lt b
  rw [widthAt,show (64:Nat)=2^6 by decide,← Nat.pow_add,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem start (M W : Nat) : ∃ X₀, ∀ X ≥ X₀, 2 ≤ X ∧ M ≤ L X ∧
    8192 ≤ (L X).log2 ∧ 2*(W+16) ≤ (L X).log2 := by
  let k := max 8192 (2*(W+16))
  let b := max M (2^k)
  refine ⟨max 2 (2^b),?_⟩
  intro X h
  have px : 0 < X := by omega
  have y := (Nat.le_log2 (Nat.ne_of_gt px)).mpr (show 2^b ≤ X by omega)
  have z : b ≤ L X := Nat.le_trans y (Nat.le_succ _)
  have l := (Nat.le_log2 (show L X ≠ 0 by unfold L;omega)).mpr
    (show 2^k ≤ L X by omega)
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem target {q u : Nat} (hx : 2 ≤ X)
    (h : u^1000 ≤ (32*q)^1000*(L X)^999) (r : Nat) :
    (↑u:Rat)^1000 ≤ (↑(128*q:Nat):Rat)^1000*(right X r)^999 := by
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_pow] at a
  have b := Harmonic.power_mono Rat.natCast_nonneg (LogReadings.binary hx r) 999
  rw [CommonLog.mul_power] at b
  have t := Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left b (Rat.pow_nonneg Rat.natCast_nonneg))
  rw [← Rat.mul_assoc] at t
  have p : 0 ≤ right X r := sum_nonneg
    (fun _ _ _ => Rat.le_of_lt (Harmonic.positive _ (by omega)))
  apply Rat.le_trans t
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg p)
  rw [show 128*q = 32*q*4 by omega,Rat.natCast_mul (32*q) 4,Rat.natCast_ofNat,CommonLog.mul_power]
  exact Rat.mul_le_mul_of_nonneg_left
    (MomentWords.pow_step (by decide +kernel) (by decide)) (Rat.pow_nonneg Rat.natCast_nonneg)

/-- L = log X, J = log L. Use right rectangles for lower readings,
left rectangles for upper readings. Mesh choices can be independent. -/
def Windows (X A B W : Nat) (f : Pick) :=
  ∀ a D, A ≤ a → a ≤ 2*A → B ≤ D → D ≤ 2*B →
    ∀ d ∈ selected f a D, ∀ e ∈ selected f a D, ∀ r, close X W d e r

theorem convert {A B W : Nat} {f : Pick} (l : 8192 ≤ (L X).log2)
    (wide : 2*(W+16) ≤ (L X).log2) (win : Windows X A B W f) :
    ∀ a D, A ≤ a → a ≤ 2*A → B ≤ D → D ≤ 2*B →
      narrow (widthAt (L X)) (selected f a D) := by
  intro a D la ua lb ub d hd e he
  have pe := Nat.pos_of_dvd_of_pos (selected_iff.mp he).1 (Nat.succ_pos _)
  exact ratio pe (width_size (L X) (Nat.succ_pos _) (Nat.le_trans (by decide) l)).1 (width_lower _ W wide)
    (win a D la ua lb ub d hd e he 0)

def Scale (X A B C : Nat) :=
  ∀ r, right A r + right B r ≤ ↑C * left X r

def Interior (X A B : Nat) :=
  ∀ r, right X r ≤ left (min A B) r * (upperLogLog X r)^10

theorem logarithmic (C W : Nat) : ∃ X₀, ∀ X ≥ X₀, ∀ A B u v : Nat, ∀ f : Pick,
    2 ≤ A → 2 ≤ B → u ≤ A+1 → v ≤ B+1 →
    Scale X A B C → Interior X A B → Windows X A B W f →
    ∀ r, (↑(rect f A B u v):Rat)^1000 ≤
      (↑(128*(A*B):Nat):Rat)^1000 * (right X r)^999 := by
  obtain ⟨M,h⟩ := integer_boxes (2*C+2)
  obtain ⟨X₀,h₀⟩ := start M W
  refine ⟨X₀,?_⟩
  intro X big A B u v f a b l w sc s win r
  obtain ⟨p,t,k,e⟩ := h₀ X big
  have z := LogReadings.side p (show 2 ≤ min A B by omega) k (s 0)
  have mono {x y : Nat} (u : 2 ≤ x) (v : x ≤ y) : x.log2 ≤ y.log2 :=
    (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le (by omega : x ≠ 0)) v)
  have eq : (min A B).log2 = min A.log2 B.log2 := by
    rcases Nat.le_total A B with m|m
    · rw [Nat.min_eq_left m,Nat.min_eq_left (mono a m)]
    · rw [Nat.min_eq_right m,Nat.min_eq_right (mono b m)]
  rw [eq] at z
  exact target p (h _ t A B u v (widthAt (L X)) f (by omega) (by omega) l w
    (LogReadings.scale a b (sc 0)) z (width_size (L X) (Nat.succ_pos _) (Nat.le_trans (by decide) k)).2
    (convert k e win)) r

#print axioms width_size
#print axioms width_lower
#print axioms start
#print axioms target
#print axioms convert
#print axioms logarithmic
end Egyptian.LogWindows
