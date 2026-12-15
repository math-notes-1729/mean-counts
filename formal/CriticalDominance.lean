import CriticalTransfer
import PeriodIITail
import ZetaError

/-! Domination of the finite primitive dilation average by the
coprime scalar average on the entire residue square. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.FactorTree Egyptian.ZetaSieve Egyptian.FirstDensity
set_option maxHeartbeats 1700000
variable {L p T : Nat} {ps qs : List Nat} {f : Test}

theorem inside (pl : 0 < L) : Inside (factors 1 L) L :=
  fun _ hx => ((FirstDensity.mem pl).mp hx).1

theorem accepted (pl : 0 < L) (k : Nat) :
    accept (factors 1 L) k = true ↔ Nat.Coprime L k := by
  rw [PeriodII.cop_tests pl]
  simp only [accept,List.all_eq_true,decide_eq_true_eq,FirstDensity.mem pl]
  constructor
  · intro a p pr u
    exact a p ⟨u.1,pr,fun h => Nat.ne_of_gt (big pr) (Nat.eq_one_of_dvd_one h)⟩ u.2
  · intro a p h d
    exact a p h.2.1 ⟨h.1,d⟩

theorem primitive (pl : 0 < L) (i j : Nat) :
    visible (factors 1 L) i j = true ↔ Nat.Coprime L (Nat.gcd i j) := by
  rw [← accepted pl]
  simp only [visible,accept,List.all_eq_true,decide_eq_true_eq]
  exact forall_congr' (fun p => forall_congr' (fun _ => not_congr
    ⟨fun h => Nat.dvd_gcd h.1 h.2,fun d =>
      ⟨Nat.dvd_trans d (Nat.gcd_dvd_left _ _),Nat.dvd_trans d (Nat.gcd_dvd_right _ _)⟩⟩))

theorem sweep (h : Good L f) (v : Valid ps 1) (w : Valid qs 1)
    (d : Inside ps L) (dis : ∀ p ∈ ps, p ∉ qs) (T : Nat) :
    partialMass L T ps qs f ≤ partialMass L T [] (ps.reverse ++ qs) f := by
  induction ps generalizing qs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨vv,pr,pu,ne⟩ := in_tail v
    have ww : Valid (p::qs) 1 :=
      ⟨List.nodup_cons.mpr ⟨dis p List.mem_cons_self,w.1⟩,by
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hu
        · exact ⟨pr,pu⟩
        · exact w.2 _ hu⟩
    have ds : ∀ q ∈ ps, q ∉ p::qs := by
      intro q hq ha
      rcases List.mem_cons.mp ha with rfl|hu
      · exact ne hq
      · exact dis q (List.mem_cons_of_mem p hq) hu
    have a := ih vv ww (fun _ u => d _ (List.mem_cons_of_mem p u)) ds
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact Rat.le_trans (transfer v ww d h T) a

theorem finish (pl : 0 < L) (h : Good L f) (T : Nat) :
    partialMass L T [] (factors 1 L).reverse f =
      sifted (factors 1 L) T * grid L f := by
  unfold partialMass sifted Harmonic.mass
  rw [Rat.mul_comm,← Selberg.smul]
  apply Selberg.congr
  intro k _
  have e : accept (factors 1 L).reverse k = accept (factors 1 L) k := by
    apply Bool.eq_iff_iff.mpr
    simp only [accept,List.all_eq_true,List.mem_reverse]
  rw [clear,weight,weight,e]
  split
  next a => rw [unit_grid pl ((accepted pl k).mp a) h,Rat.mul_comm]
  next => grind

def coeff (L T : Nat) (f : Test) := partialMass L T (factors 1 L) [] f
def main (L N : Nat) (f : Test) := sifted (factors 1 L) N * grid L f
def gap (L T N : Nat) (f : Test) := main L N f - coeff L T f

theorem dominate (pl : 0 < L) (h : Good L f) (pt : 0 < T) {N : Nat} (le : T ≤ N) :
    0 ≤ gap L T N f := by
  have a := sweep h (factors_valid 1 pl) (qs:=[]) (by simp [Valid])
    (inside pl) (by simp) T
  rw [List.append_nil,finish pl h] at a
  have b := Rat.mul_le_mul_of_nonneg_right (tail (factors 1 L) pt le).1 (grid_nn (L:=L) h.pos)
  unfold gap main coeff
  grind

#print axioms primitive
#print axioms dominate
end Egyptian.Critical
