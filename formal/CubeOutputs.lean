import CubeReal

namespace Egyptian.CubeOutputs
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeReal (Scales weight)
open Egyptian.CubeIntegral (integral)
open Egyptian.Orbit (Vec)
open Egyptian.Low (Prim)
open Egyptian.Finite (cross mem_cross ndcross ndmap)

def encode (A : Nat) (u : Nat × Nat) : Vec Int :=
  ⟨(u.1:Int) - (A:Int),(u.2:Int) - (A:Int)⟩

def all (A : Nat) :=
  let d := List.range (2*A+1)
  ((cross d (fun _ => d)).map (encode A)).filter
    (fun u => decide (Nat.Coprime u.i.natAbs u.j.natAbs))

theorem exact_table {A : Nat} {u : Vec Int} : u ∈ all A ↔
    Prim u ∧ u.i.natAbs ≤ A ∧ u.j.natAbs ≤ A := by
  unfold all
  rw [List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨⟨i,j⟩,h,rfl⟩,p⟩
    obtain ⟨a,b⟩ := mem_cross.mp h
    rw [List.mem_range] at a b
    refine ⟨by unfold Prim;exact of_decide_eq_true p,?_⟩
    simp only [encode];omega
  · rintro ⟨p,a,b⟩
    refine ⟨⟨((u.i+(A:Int)).toNat,(u.j+(A:Int)).toNat),mem_cross.mpr
      ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩,?_⟩,decide_eq_true p⟩
    apply Orbit.vec_eq <;> simp only [encode] <;> omega

theorem unique_table (A : Nat) : (all A).Nodup := by
  unfold all
  refine List.Pairwise.filter _ ?_
  apply ndmap (ndcross List.nodup_range (fun _ => List.nodup_range))
  rintro ⟨i,j⟩ _ ⟨a,b⟩ _ e
  simp only [encode,Vec.mk.injEq,Prod.mk.injEq] at *
  omega

theorem upper {f : Nat → Rat} (p : CauchyQ f) :
    ∃ H : Rat, ∃ j, ∀ n, j ≤ n → f n ≤ H := by
  obtain ⟨i,a⟩ := p 1
  refine ⟨f i+1,i,fun n hn => ?_⟩
  have := a n i hn (Nat.le_refl i)
  grind

theorem lattice {c H L ρ U : Rat} {u : Vec Int} (pc : 0 < c)
    (lo : c ≤ ρ) (hi : ρ ≤ L) (h : U ≤ H) (b : Low.Rect ρ U u) :
    u.i.natAbs ≤ (H/c).ceil.toNat ∧ u.j.natAbs ≤ (H*L).ceil.toNat := by
  have x := Rat.mul_le_mul_of_nonneg_right lo (Rat.natCast_nonneg (a:=u.i.natAbs))
  have t : 0 ≤ U := Rat.le_trans (Rat.mul_nonneg (show 0 ≤ ρ by grind) Rat.natCast_nonneg) b.1
  have y := Rat.mul_le_mul_of_nonneg_left hi t
  have z := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ L by grind)
  have v : (↑u.i.natAbs:Rat) ≤ H/c := by
    apply Rat.le_of_mul_le_mul_right _ pc
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pc)]
    have := b.1;grind
  refine ⟨Rat.natCast_le_natCast.mp (Rat.le_trans v (CubeRate.ceiling _)),?_⟩
  apply Rat.natCast_le_natCast.mp
  exact Rat.le_trans (Rat.le_trans b.2 (Rat.le_trans y z)) (CubeRate.ceiling _)

theorem support (w : Weights) (x : Scales) :
    ∃ A N : Nat, ∀ n, N ≤ n → ∀ u, Prim u → weight w x u n ≠ 0 → u ∈ all A := by
  obtain ⟨c,p,j,a⟩ := x.pos
  obtain ⟨L,i,b⟩ := upper x.r
  obtain ⟨H,k,h⟩ := upper (same_mul (same_self (cauchy_constant (2*w.R*w.S)))
    (same_mul (same_self x.b) (same_self x.t))).1
  obtain ⟨m,g⟩ := x.unit
  refine ⟨(H/c).ceil.toNat+(H*L).ceil.toNat,i+j+k+m,fun n hn u hu nz => ?_⟩
  have l := a n (by omega)
  have v := g n (by omega)
  have r : Low.Rect (x.rho n) (2*w.R*w.S*(x.B n*x.T n)) u := by
    apply Classical.byContradiction
    intro s
    exact nz (CubeIntegral.zero_outside w (by grind) (by grind) s n)
  have z := lattice p l (b n (by omega)) (h n (by omega)) r
  exact exact_table.mpr ⟨hu,by omega,by omega⟩

#print axioms exact_table
#print axioms unique_table
#print axioms support
end Egyptian.CubeOutputs
