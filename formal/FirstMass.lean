import CellAccuracy
import FirstGrid
import FirstVolume
import IntegerMean

namespace Egyptian.FirstWalls
open Egyptian.Fourth Egyptian.Dyadic Egyptian.FirstGrid
set_option maxHeartbeats 1700000

variable {s X N H C q m V G : Nat} {t : Rat}

theorem crude (p : 0 ≤ t) (u : t ≤ 8) (v : q*(m*V) ≤ C*X) :
    Err ↑s (↑q*(↑m*↑V)) (↑X*t) (↑X + ↑s*((↑C+8)*↑X)) := by
  have b := Rat.natCast_le_natCast.mpr v
  have a := Rat.natCast_nonneg (a := q*(m*V))
  have x := Rat.natCast_nonneg (a := X)
  have z := Rat.natCast_nonneg (a := s)
  have c := Rat.natCast_nonneg (a := C*X)
  have d := Rat.mul_le_mul_of_nonneg_left u x
  have e := Rat.mul_nonneg x p
  simp only [Rat.natCast_mul] at a b c
  constructor <;> apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (b := (↑C+8)*↑X) (by grind) z) <;> grind

theorem accumulate (l : List Index) (bad : Index → Bool) (f : Index → Nat)
    (p : 0 ≤ t) (u : t ≤ 8)
    (h : ∀ a ∈ l, q*(m*f a) ≤ C*X)
    (g : ∀ a ∈ l, bad a = false → Err ↑s (↑q*(↑m*↑(f a))) (↑X*t) ↑X) :
    Err ↑s (↑q*(↑m*↑(l.map f).sum)) (↑l.length*(↑X*t))
      (↑l.length*↑X + ↑(s*num l bad)*((↑C+8)*↑X)) := by
  unfold num
  induction l with
  | nil => simp;constructor <;> grind
  | cons a l ih =>
    have z := ih (fun x hx => h x (by simp [hx])) (fun x hx => g x (by simp [hx]))
    cases e : bad a
    · have y := (g a (by simp) e).add z
      simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
      clear h g ih z
      cases y; constructor <;> grind
    · have y := (crude (s := s) p u (h a (by simp))).add z
      simp only [List.filter_cons,e,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at y ⊢
      clear h g ih z
      cases y; constructor <;> grind

theorem shrink (a : H ≤ 8*N) (b : s*G ≤ 220*N) (C X : Nat) :
    (↑H:Rat)*↑X + ↑(s*G)*((↑C+8)*↑X) ≤ (8+220*(↑C+8))*↑(X*N) := by
  have u := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right X a)
  have v := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right ((C+8)*X) b)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at u v ⊢
  grind

theorem adjust (a : 5*N ≤ 12*H) (b : s*(12*H) ≤ s*(5*N)+426*N)
    (p : 0 ≤ t) (u : t ≤ 8) (X : Nat) :
    Err ↑s (12*(↑H*(↑X*t))) (↑(X*N)*(5*t)) (3408*↑(X*N)) := by
  have z := Rat.mul_nonneg (Rat.natCast_nonneg (a := X)) p
  have x := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left s a)) z
  have y := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr b) z
  have d := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a := X*N))
  have e := Rat.natCast_nonneg (a := X*N)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at x y d e ⊢
  constructor <;> grind

def cost (C : Nat) : Rat := 12*(8+220*(↑C+8))+3408
def walls (X s : Nat) := strips (2*outer X) ((2*outer X)/s)
def value (m X : Nat) (P : Nat → Bool) (z : Index) := total m X P z.1 z.2.1 z.2.2

theorem sum_first {P : Nat → Bool} (px : 12 ≤ L X) (ps : s ≤ L X)
    (p : 0 ≤ t) (u : t ≤ 8)
    (h : ∀ z ∈ grid (outer X), q*(m*value m X P z) ≤ C*X)
    (g : ∀ z ∈ grid (outer X), walls X s z = false →
      Err ↑s (↑q*(↑m*↑(value m X P z))) (↑X*t) ↑X) :
    Err ↑s (12*(↑q*(↑m*↑(Boxes.labelSum m X (Band.hi P X)))))
      (↑(IntegerMean.W X)*(5*t)) (cost C*↑(IntegerMean.W X)) := by
  have sub : ∀ z ∈ grid (outer X), Inside (2*outer X) z := by
    rintro ⟨i,j,t⟩ hz
    obtain ⟨a,b⟩ := mem_grid.mp hz
    exact ⟨show i < 2*outer X by omega,show j < 2*outer X by omega,(Nat.lt_min.mp b).1⟩
  have l := count_small px ps (grid_nd _) sub
  have a := accumulate _ _ _ p u h g
  rw [grid_length] at a
  obtain ⟨b,c,d⟩ := geometry px ps
  have r := ((a.relax (shrink d l C X)).scale (by decide +kernel : (0:Rat) ≤ 12)).link
    (adjust b c p u X)
  rw [← sum_grid,show IntegerMean.W X = X*(L X)^3 by unfold IntegerMean.W; grind]
  exact r.relax (by unfold cost;grind)

#print axioms accumulate
#print axioms shrink
#print axioms adjust
#print axioms sum_first
end Egyptian.FirstWalls
