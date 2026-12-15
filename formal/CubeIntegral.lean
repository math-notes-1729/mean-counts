import CubeKernel
import LowRadius

namespace Egyptian.CubeIntegral
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.Orbit (Vec Sym)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.ClassError (Near)
open Egyptian.Low (Rect)
open Egyptian.Critical (magnitude)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def output (ρ U : Rat) (u : Vec Int) : Col := ⟨ρ*↑u.i/U,↑u.j/(U*ρ)⟩
def volume (w : Weights) := (2*w.R)^3
def cost (w : Weights) := volume w * height w
def integral (w : Weights) (B T ρ : Rat) (u : Vec Int) (j : Nat) :=
  (B*volume w)*result w.R (kernel w (output ρ (B*T) u)) j

theorem volume_nn (w : Weights) : 0 ≤ volume w :=
  Rat.pow_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt w.r))

theorem limit (w : Weights) (B T ρ : Rat) (u : Vec Int) :
    CauchyQ (integral w B T ρ u) :=
  (Low.same_mul (Low.same_self (Low.cauchy_constant _))
    (Low.same_self (convergent (budget_nn w) (stable w _)))).1

theorem bound (w : Weights) {B : Rat} (h : 0 ≤ B) (T ρ : Rat) (u : Vec Int) (j : Nat) :
    magnitude (integral w B T ρ u j) ≤ cost w * B := by
  have e := bounded w.R (height w) _ (size_kernel w (output ρ (B*T) u)) j
  have s := ClassError.scale (Rat.mul_nonneg h (volume_nn w)) e
  unfold Near at s
  unfold magnitude integral cost
  split <;> grind

theorem unsigned {a r : Rat} {i : Int} (h : Near (a*↑i) 0 r) :
    a*↑i.natAbs ≤ r := by
  unfold Near at h
  by_cases u : 0 ≤ i
  · rw [← Rat.intCast_natCast,Int.natAbs_of_nonneg u];grind
  have e : (↑i.natAbs : Int) = -i := by omega
  rw [← Rat.intCast_natCast,e,Rat.intCast_neg];grind

theorem physical {ρ U : Rat} {u : Vec Int} {c : Rat} (p : 0 < ρ) (q : 0 < U)
    (h : Small (output ρ U u) c) : Rect ρ (c*U) u := by
  have r := Harmonic.posmul q p
  have a := ClassError.scale (Rat.le_of_lt q) h.1
  have b := ClassError.scale (Rat.le_of_lt r) h.2
  simp only [output] at a b
  rw [Rat.mul_comm U (_/U),Rat.div_mul_cancel (Rat.ne_of_gt q)] at a
  rw [Rat.mul_comm (U*ρ) (_/(U*ρ)),Rat.div_mul_cancel (Rat.ne_of_gt r)] at b
  unfold Near at a b
  refine ⟨unsigned (by unfold Near;grind),?_⟩
  have y := unsigned (a:=1) (i:=u.j) (r:=c*U*ρ) (by unfold Near;grind)
  rwa [Rat.one_mul] at y

theorem zero_outside (w : Weights) {ρ B T : Rat} {u : Vec Int}
    (p : 0 < ρ) (q : 0 < B*T) (h : ¬ Rect ρ (2*w.R*w.S*(B*T)) u) (j : Nat) :
    integral w B T ρ u j = 0 := by
  have e : kernel w (output ρ (B*T) u) = fun _ _ => 0 := by
    funext n Y
    by_cases v : kernel w (output ρ (B*T) u) n Y = 0
    · exact v
    exact False.elim (h (physical p q (CubeKernel.support _ _ _ _ v)))
  unfold integral result
  rw [e,const_run,Rat.mul_zero]

def inside (w : Weights) (B T ρ : Rat) (u : Vec Int) :=
  decide (ρ*↑u.i.natAbs ≤ 2*w.R*w.S*(B*T) ∧
    (↑u.j.natAbs:Rat) ≤ 2*w.R*w.S*(B*T)*ρ)

theorem trim (w : Weights) {ρ B T : Rat} (pr : 0 < ρ) (q : 0 < B*T)
    (l D j : Nat) [NeZero l] (s : List (Vec Int)) :
    Low.paperCost l D j s (fun u => integral w B T ρ u j) =
    Low.paperCost l D j (s.filter (inside w B T ρ)) (fun u => integral w B T ρ u j) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    unfold Low.paperCost at *
    rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
    split
    · rfl
    next h =>
      have no : ¬Rect ρ (2*w.R*w.S*(B*T)) u := by
        intro a;apply h;exact decide_eq_true a
      have t (z : Low.Row l) :
          (Low.cut D u 0 z - Low.paper j u 0 z)^2 = 0 := by
        rw [Low.paper_value]
        unfold Low.cut Low.value
        grind
      have k (a : List (Low.Row l)) :
          (a.map fun z => (Low.cut D u 0 z - Low.paper j u 0 z)^2).sum = 0 := by
        induction a with
        | nil => rfl
        | cons z a wh => rw [List.map_cons,List.sum_cons,t,wh,Rat.zero_add]
      dsimp only
      rw [zero_outside w pr q no,k,Rat.zero_add]

theorem low_order {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    (w : Weights) {l : Nat} [NeZero l] {ρ B T K : Rat}
    {χ : Low.Family l F} (hχ : Low.ValidThrough χ (Low.cutoff (Low.radius l B K)))
    (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Low.Prim u)
    (pk : 0 < K) (kb : K ≤ B) (pr : 0 < ρ) (unit : 1 ≤ B*T) :
    let D := Low.cutoff (Low.radius l B K)
    let I := integral w B T ρ
    (∀ n, Low.fieldCost χ D n s (fun u => I u n) =
      Low.evalQ F (Low.paperCost l D n s (fun u => I u n))) ∧
    CauchyQ (fun n => Low.paperCost l D n s (fun u => I u n)) ∧
    ∀ d : Nat, ∃ j, ∀ n, j ≤ n →
      (↑d:Rat) * (Low.paperCost l D n s (fun u => I u n) -
        1024*(1+(2*w.R*w.S)^2)*(cost w)^2 * K*B^3*T^2) ≤ 1 := by
  have q : 0 < B*T := by grind
  let t := s.filter (inside w B T ρ)
  have rect : ∀ u ∈ t, Rect ρ (2*w.R*w.S*(B*T)) u := by
    intro u hu
    unfold Rect
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  have a := Low.at_radius (J:=0) hχ t (integral w B T ρ) (nd.filter _)
    (fun u hu => p u (List.mem_filter.mp hu).1) pk kb pr unit rect
    (fun u _ => limit w B T ρ u) (fun n _ u _ => bound w (by grind) T ρ u n)
  refine ⟨fun n => Low.cost_identification hχ n s p _,?_,?_⟩
  · unfold CauchyQ
    simp only [trim w pr q l _ _ s]
    exact a.2.1
  · intro d
    obtain ⟨j,v⟩ := a.2.2 d
    refine ⟨j,fun n hn => ?_⟩
    rw [trim w pr q]
    exact v n hn

#print axioms limit
#print axioms bound
#print axioms physical
#print axioms zero_outside
#print axioms trim
#print axioms low_order
end Egyptian.CubeIntegral
