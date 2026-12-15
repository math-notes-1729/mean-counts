import FirstWalls
import GridMargins

namespace Egyptian.FirstWalls
open Egyptian.Fourth Egyptian.Volumes Egyptian.Dyadic
set_option maxHeartbeats 1800000

variable {X n l s : Nat}

theorem cube_gap (a : n ≤ l) (b : l ≤ 2*n) (c : 2*n ≤ l+7) :
    l^3 ≤ 8*n^3 ∧ 8*n^3 ≤ l^3+84*l^2 := by
  have x := Nat.pow_le_pow_left b 3
  have y := Nat.mul_le_mul b (Nat.le_refl l)
  have z := Nat.mul_le_mul a a
  have w := Nat.mul_le_mul_right l a
  have v := Nat.mul_le_mul_right (4*n*n+2*n*l+l*l) c
  grind

theorem first_size (p : 8 ≤ n) (a : n ≤ l) (b : l ≤ 2*n) (c : 2*n ≤ l+7) :
    5*l^3 ≤ 12*first n ∧ 12*first n ≤ 5*l^3+426*l^2 ∧ first n ≤ 8*l^3 := by
  obtain ⟨x,y⟩ := cube_gap a b c
  have e := typeI_grid n
  have i := Nat.mul_le_mul a a
  have j := Nat.mul_le_mul_right n p
  have k := Nat.mul_le_mul_right (n*n) p
  have t := Nat.pow_le_pow_left a 3
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] at *
  omega

theorem geometry (p : 12 ≤ L X) (ps : s ≤ L X) :
    let H := first (outer X)
    5*(L X)^3 ≤ 12*H ∧ s*(12*H) ≤ s*(5*(L X)^3)+426*(L X)^3 ∧
    H ≤ 8*(L X)^3 := by
  have z : 8 ≤ outer X ∧ outer X ≤ L X ∧ L X ≤ 2*outer X ∧ 2*outer X ≤ L X+7 := by
    unfold outer L at *
    omega
  obtain ⟨a,b,c⟩ := first_size z.1 z.2.1 z.2.2.1 z.2.2.2
  have g := Nat.mul_le_mul_right ((L X)^2) ps
  have v := Nat.mul_le_mul_left s b
  exact ⟨a,by grind,c⟩

theorem walls_cost (a : n ≤ l) (p : s ≤ l) :
    s*(11*((2*n)*((2*n)*(2*((2*n)/s)+1)))) ≤ 220*l^3 := by
  have v := Nat.mul_div_le (2*n) s
  have e : s*(2*((2*n)/s)+1) ≤ 5*l := by grind
  have f := Nat.mul_le_mul e (Nat.mul_le_mul a a)
  grind

theorem count_small {xs : List Index} (p : 12 ≤ L X) (ps : s ≤ L X)
    (nd : xs.Nodup) (inside : ∀ z ∈ xs, Inside (2*outer X) z) :
    s*num xs (strips (2*outer X) ((2*outer X)/s)) ≤ 220*(L X)^3 := by
  have a : outer X ≤ L X := by unfold outer L at *;omega
  exact Nat.le_trans (Nat.mul_le_mul_left s (count nd inside _)) (walls_cost a ps)

#print axioms geometry
#print axioms walls_cost
#print axioms count_small
end Egyptian.FirstWalls
