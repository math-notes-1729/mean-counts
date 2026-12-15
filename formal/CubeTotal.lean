import CubeOutputs
import CubeRiemann

namespace Egyptian.CubeTotal
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeReal (Scales weight)
open Egyptian.CubeOutputs (all exact_table unique_table)
open Egyptian.CubeScale (Seq)
open Egyptian.Orbit (Vec)
open Egyptian.Low (Prim paperCost)
open Egyptian.CubeRiemann (converge)
open Egyptian.CubePoint (reverse)

def keep (I : Vec Int → Rat) (u : Vec Int) := decide (I u ≠ 0)

theorem filter_zero (l D n : Nat) [NeZero l] (I : Vec Int → Rat) (s : List (Vec Int)) :
    paperCost l D n s I = paperCost l D n (s.filter (keep I)) I := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    unfold paperCost at *
    rw [List.filter_cons,List.map_cons,List.sum_cons,ih]
    split
    · rfl
    next h =>
      have e : I u = 0 := by unfold keep at h;grind
      have t (z : Low.Row l) :
          (Low.cut D u (I u) z - Low.paper n u (I u) z)^2 = 0 := by
        rw [e,Low.paper_value]
        unfold Low.cut Low.value
        grind
      have k (a : List (Low.Row l)) :
          (a.map fun z => (Low.cut D u (I u) z - Low.paper n u (I u) z)^2).sum = 0 := by
        induction a with
        | nil => rfl
        | cons z a wh => rw [List.map_cons,List.sum_cons,t,wh,Rat.zero_add]
      rw [k,Rat.zero_add]

def Complete (s : List (Vec Int)) (I : Vec Int → Rat) :=
  s.Nodup ∧ (∀ u ∈ s, Prim u) ∧ (∀ u, Prim u → I u ≠ 0 → u ∈ s)

theorem invariant {I : Vec Int → Rat} {s t : List (Vec Int)}
    (a : Complete s I) (b : Complete t I) (l D n : Nat) [NeZero l] :
    paperCost l D n s I = paperCost l D n t I := by
  have h : (s.filter (keep I)).Perm (t.filter (keep I)) := by
    apply (List.perm_ext_iff_of_nodup (a.1.filter _) (b.1.filter _)).mpr
    intro u
    simp only [List.mem_filter,keep,decide_eq_true_eq]
    exact ⟨fun ⟨p,q⟩ => ⟨b.2.2 u (a.2.1 u p) q,q⟩,fun ⟨p,q⟩ => ⟨a.2.2 u (b.2.1 u p) q,q⟩⟩
  rw [filter_zero l D n I s,filter_zero l D n I t]
  exact MatrixCentre.perm_add (List.Perm.map _ h)

theorem eventually (w : Weights) (x : Scales) :
    ∃ A N, ∀ M, A ≤ M → ∀ n, N ≤ n → Complete (all M) (fun u => weight w x u n) := by
  obtain ⟨A,N,p⟩ := CubeOutputs.support w x
  refine ⟨A,N,fun M h n j => ⟨unique_table _,fun _ hx => (exact_table.mp hx).1,?_⟩⟩
  intro u a v
  have t := exact_table.mp (p n j u a v)
  exact exact_table.mpr ⟨a,by omega,by omega⟩

theorem eventual_eq {f g : Seq} {J : Nat} (s : CauchyQ g) (h : ∀ n, J ≤ n → f n = g n) :
    SameLimit f g := by
  apply converge s
  intro d
  obtain ⟨r,t⟩ := (same_self s).2.2 d
  refine ⟨r+J,fun m n a b => ?_⟩
  rw [h m (by omega)]
  exact t m n (by omega) (by omega)

noncomputable def sumAll (w : Weights) (x : Scales) (l D : Nat) [NeZero l] (n : Nat) :=
  CubeReal.price w x l D (all n) n

theorem stabilization (w : Weights) (x : Scales) (l D : Nat) [NeZero l] :
    ∃ A, ∀ M, A ≤ M → SameLimit (sumAll w x l D) (CubeReal.price w x l D (all M)) := by
  obtain ⟨A,N,p⟩ := eventually w x
  refine ⟨A,fun M h => eventual_eq (J:=A+N)
    (CubeReal.real_cost (CubeReal.reflexive w) (CubeReal.self x) l D (all M)).1 ?_⟩
  intro n hn
  exact invariant (p n (by omega) n (by omega)) (p M h n (by omega)) l D n

theorem complete_limit (w : Weights) (x : Scales) (l D : Nat) [NeZero l]
    {s : Nat → List (Vec Int)} {J : Nat}
    (h : ∀ n, J ≤ n → Complete (s n) (fun u => weight w x u n)) :
    SameLimit (fun n => CubeReal.price w x l D (s n) n) (sumAll w x l D) := by
  obtain ⟨A,N,p⟩ := eventually w x
  obtain ⟨m,e⟩ := stabilization w x l D
  refine eventual_eq (J:=A+N+J) (e m (Nat.le_refl _)).1 ?_
  intro n hn
  exact invariant (h n (by omega)) (p n (by omega) n (by omega)) l D n

#print axioms filter_zero
#print axioms invariant
#print axioms eventually
#print axioms stabilization
#print axioms complete_limit
end Egyptian.CubeTotal
