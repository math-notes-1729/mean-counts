import CubeRound

namespace Egyptian.CubeFinite
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeIntegral (integral inside bound zero_outside)
open Egyptian.Orbit (Vec)
open Egyptian.CubeRound (upper sharpen)
open Egyptian.Low (Rect totalCost classCost)

theorem vanishes (l D n : Nat) [NeZero l] (u : Vec Int) : classCost l D n u 0 = 0 := by
  have h (z : Low.Row l) : Low.cost D n u 0 z = 0 := by
    unfold Low.cost Low.cut Low.target Low.value
    grind
  have z (t : List (Low.Row l)) : (t.map (Low.cost D n u 0)).sum = 0 := by
    induction t with
    | nil => rfl
    | cons z t ih => rw [List.map_cons,List.sum_cons,h,ih,Rat.zero_add]
  exact z _

theorem trim (w : Weights) {ρ B T : Rat} (pr : 0 < ρ) (q : 0 < B*T)
    (l D j : Nat) [NeZero l] (s : List (Vec Int)) :
    totalCost l D j s (fun u => integral w B T ρ u j) =
    totalCost l D j (s.filter (inside w B T ρ)) (fun u => integral w B T ρ u j) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    unfold totalCost at *
    rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
    split
    · rfl
    next h =>
      have no : ¬Rect ρ (2*w.R*w.S*(B*T)) u := by
        intro a;apply h;exact decide_eq_true a
      dsimp only
      rw [zero_outside w pr q no,vanishes,Rat.zero_add]

theorem finite (w : Weights) {l D n : Nat} [NeZero l] {ρ B T K : Rat}
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u)
    (ln : l ≤ n) (dn : D ≤ n) (b : 0 ≤ B) (pk : 0 ≤ K) (pr : 0 < ρ)
    (unit : 1 ≤ B*T) (h : B ≤ (↑D+1)*(K*↑l)) :
    totalCost l D n s (fun u => integral w B T ρ u n) ≤ upper w l D B T K := by
  let t := s.filter (inside w B T ρ)
  have rect : ∀ u ∈ t, Rect ρ (2*w.R*w.S*(B*T)) u := by
    intro u hu
    unfold Rect;exact of_decide_eq_true (List.mem_filter.mp hu).2
  rw [trim w pr (by grind : 0 < B*T)]
  have a := Low.scaled_cost ln dn t (fun u => integral w B T ρ u n) (nd.filter _)
    (fun u hu => p u (List.mem_filter.mp hu).1) pr unit rect (fun u _ => bound w b T ρ u n)
  exact Rat.le_trans a (sharpen w b pk h)

#print axioms vanishes
#print axioms trim
#print axioms finite
end Egyptian.CubeFinite
