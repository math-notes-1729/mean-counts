import CubePad

namespace Egyptian.CubeCommon
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeLattice Egyptian.CubeRefine Egyptian.CubePoint
open Egyptian.CubeIntegral (volume)
open Egyptian.Harmonic (posmul)

theorem rational {r : Rat} (p : 0 < r) :
    r = ↑r.num.toNat * recp r.den := by
  have z := Rat.num_divInt_den r
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at z
  rw [← Rat.intCast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.le_of_lt p))]
  unfold recp
  rw [Rat.div_def,Rat.one_mul,← Rat.div_def,z]

theorem common {R U : Rat} (p : 0 < R) (q : 0 < U) (le : R ≤ U) :
    ∃ a b : Nat, ∃ t : Rat, 0 < t ∧ R=↑a*t ∧ U=↑b*t ∧ a ≤ b := by
  let t := recp R.den * recp U.den
  have h : 0 < t := posmul (positive _ R.den_pos) (positive _ U.den_pos)
  have e : R = ↑(R.num.toNat * U.den)*t := by
    rw [Rat.natCast_mul];unfold t
    have := congrArg (fun x => ↑R.num.toNat*recp R.den*x) (inverse U.den U.den_pos)
    have := rational p
    grind
  have f : U = ↑(U.num.toNat * R.den)*t := by
    rw [Rat.natCast_mul];unfold t
    have := congrArg (fun x => ↑U.num.toNat*recp U.den*x) (inverse R.den R.den_pos)
    have := rational q
    grind
  refine ⟨_,_,t,h,e,f,?_⟩
  apply Rat.natCast_le_natCast.mp
  by_cases s : (↑(U.num.toNat * R.den) : Rat) < ↑(R.num.toNat * U.den)
  · have := Rat.mul_lt_mul_of_pos_right s h;grind
  · grind

def wide (w : Weights) (U : Rat) (le : w.R ≤ U) : Weights :=
  { w with
    R := U
    r := by have := w.r;grind
    support := fun n Y nz => by
      obtain ⟨b,d⟩ := w.support _ _ nz
      refine ⟨?_,d⟩
      unfold Box Near at *
      grind }

theorem scaled (p n : Nat) (t : Rat) :
    ↑(p*den n)*(t*recp (den n))=↑p*t := by
  rw [Rat.natCast_mul]
  have := congrArg (fun x => ↑p*t*x) (inverse _ (pos n))
  grind

theorem error (w : Weights) (z : Col) {U : Rat} (le : w.R ≤ U) (N : Nat) :
    Near (quad w z N) (quad (wide w U le) z N)
      ((volume w*budget w+volume (wide w U le)*budget (wide w U le))*recp (den N)) := by
  let v := wide w U le
  obtain ⟨p,q,t,pt,r,s,k⟩ := common w.r v.r le
  let h := t*recp (den N)
  let a := q*den N - p*den N
  have ah : a+p*den N=q*den N := Nat.sub_add_cancel (Nat.mul_le_mul_right (den N) k)
  have ph : 0 < h := posmul pt (positive _ (pos N))
  have b : w.R=↑(p*den N)*h := by unfold h;rw [scaled];exact r
  have c : v.R=↑(q*den N)*h := by unfold h;rw [scaled];exact s
  have d : ↑a*h+w.R=v.R := by rw [b,c,← Rat.add_mul,← Rat.natCast_add,ah]
  have x := estimate w z N p a (Rat.le_of_lt ph) v.R b d
  have y := estimate v z N q 0 (Rat.le_of_lt ph) v.R c (by grind)
  have eq := CubePad.pad_field w z N a (p*den N) (q*den N) ph d b ah
  change total v z N 0 (q*den N) h v.R = _ at eq
  rw [eq] at y
  change Near (quad w z N) (quad v z N)
    ((volume w*budget w+volume v*budget v)*recp (den N))
  unfold Near at x y ⊢;grind

theorem enlarge (w : Weights) (z : Col) {U : Rat} (le : w.R ≤ U) :
    SameLimit (quad w z) (quad (wide w U le) z) :=
  CubeRate.diagonal (quad_limit w z) (quad_limit _ _) (error w z le)

#print axioms common
#print axioms error
#print axioms enlarge
end Egyptian.CubeCommon
