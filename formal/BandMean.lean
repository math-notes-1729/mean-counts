import BandTail
import FiniteMoment

/-! Combine the smooth/rough split, linear count and second moment on the
actual integer box. All choices of short window are local to the sample. -/
namespace Egyptian.BandCharge
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BalancedSum
open Egyptian.BalancedPacket (selected narrow selected_nd rough weight)
open Egyptian.BlockDivisors Egyptian.BandPair
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem sum_tail {H z A B : Nat} (q : H*z ≤ B) :
    total (grid A B) (fun x => S (tail H z) (hitTerm x)) ≤
      ↑(2*A*B) * S (tail H z) (fun d => (↑d:Rat)⁻¹) := by
  rw [BalancedSum.flip,← smul]
  apply Selberg.mono
  intro d hd
  obtain ⟨p,e,_⟩ := tail_iff.mp hd
  exact tail_one (by omega) (Nat.le_trans e q)

noncomputable def bad (H z : Nat) (x : Pair) : Bool := by
  classical
  exact decide (¬ Small H z (number x))

theorem exceptional_count {H z A B : Nat} (h : 1 ≤ H) (q : H*z ≤ B) :
    (↑((grid A B).filter (bad H z)).length:Rat) ≤
       ↑(2*A*B) * S (tail H z) (fun d => (↑d:Rat)⁻¹) := by
  classical
  refine Rat.le_trans ?_ (sum_tail q)
  generalize grid A B = xs
  unfold total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rename_i e
      have b : ¬Small H z (number x) := of_decide_eq_true e
      have l := tail_hit h x b
      rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
      grind
    · have l : 0 ≤ S (tail H z) (hitTerm x) := s_nn (fun d _ => hitTerm_nn _ d)
      grind

def allCount (f : Nat → Nat → Nat → Bool) (x : Pair) := (sample f x).length

noncomputable def loss (f : Nat → Nat → Nat → Bool) (H z : Nat) (xs : List Pair) :=
  ((xs.filter (bad H z)).map (allCount f)).sum

theorem decomposition (f : Nat → Nat → Nat → Bool) (H z : Nat) (xs : List Pair) :
    total xs (fun x => ↑(allCount f x)) =
      total xs (mainCount f H z) + ↑(loss f H z xs) := by
  classical
  unfold total loss
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    rw [List.filter_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases a : Small H z (number x)
    · have e : bad H z x = false := by simp [bad,a]
      have b : mainCount f H z x = ↑(allCount f x) := by simp [mainCount,a,allCount]
      rw [e,b,ite_eq_right (by decide : ¬ false = true),ih,Rat.add_assoc]
    · have e : bad H z x = true := by simp [bad,a]
      have b : mainCount f H z x = 0 := by simp [mainCount,a]
      rw [e,b,ite_eq_left rfl,List.map_cons,List.sum_cons,Rat.natCast_add,ih]
      grind

theorem cast_total (xs : List Pair) (f : Pair → Nat) :
    (↑(xs.map f).sum : Rat) = total xs (fun x => ↑(f x)) := by
  unfold total
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.map_cons,List.sum_cons,Rat.natCast_add,ih,List.map_cons,List.sum_cons]

theorem loss_bound {i j H z : Nat} (large : 20 ≤ i+j) (h : 1 ≤ H) (q : H*z ≤ 2^j)
    (f : Nat → Nat → Nat → Bool) :
    (↑(loss f H z (grid (2^i) (2^j))):Rat)^2 ≤
      (↑(2*2^i*2^j:Nat) * S (tail H z) (fun d => (↑d:Rat)⁻¹)) *
      (↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) * (↑((i+j)/4+1):Rat)^(2^63))) := by
  let xs := grid (2^i) (2^j)
  have b : ∀ x ∈ xs, allCount f x ≤ tau (number x) := by
    intro x _
    exact (selected_nd f x.1 x.2).length_le_of_subset
      (show sample f x ⊆ dvs (number x) from fun _ a => (List.mem_filter.mp a).1)
  have t := Rat.natCast_le_natCast.mpr
    (FiniteMoment.restricted xs (bad H z) _ _ b)
  rw [Rat.natCast_pow,Rat.natCast_mul,cast_total xs (fun x => tau (number x)^2)] at t
  have a := exceptional_count (A:=2^i) h q
  have c := BalancedMoment.second_moment i j large
  refine Rat.le_trans t (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left c Rat.natCast_nonneg) ?_)
  exact Rat.mul_le_mul_of_nonneg_right a
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.pow_nonneg Rat.natCast_nonneg)))

theorem mass_eq (f : Nat → Nat → Nat → Bool) (i j : Nat) :
    (↑(BalancedPacket.mass f i j):Rat) =
      total (grid (2^i) (2^j)) (fun x => ↑(allCount f x)) := by
  rw [← cast_total]
  unfold BalancedPacket.mass Intervals.S grid cross
  congr 1
  generalize List.range' (2^i) (2^i) = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      List.map_map,Function.comp_def,allCount,sample] at *
    rw [ih]

theorem narrow_grid {f : Nat → Nat → Nat → Bool} {w i j : Nat}
    (hw : ∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j → narrow w (selected f a D)) :
    ∀ x ∈ grid (2^i) (2^j), narrow w (sample f x) := by
  rintro ⟨a,D⟩ hx
  obtain ⟨u,v⟩ := mem_cross.mp hx
  obtain ⟨a₀,a₁⟩ := List.mem_range'_1.mp u
  obtain ⟨d₀,d₁⟩ := List.mem_range'_1.mp v
  exact hw a D a₀ (by omega) d₀ (by omega)

theorem window_estimate {i j w H z : Nat} {bs : List BandPair.Band} {f : Nat → Nat → Nat → Bool}
    (large : 20 ≤ i+j) (sep : Sparse (2^w) bs) (h : 1 ≤ H) (size : H ≤ 2^j)
    (hz : H*z ≤ 2^j) (room : H*2^((i+j)/4) ≤ max (2^i) (2^j))
    (hw : ∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j → narrow w (selected f a D)) :
    ∃ err : Nat,
      (↑(BalancedPacket.mass f i j):Rat) ≤
        ↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) *
          S (rough (2^((i+j)/4)) z) (weight 63) * S (smooth H z) (factor bs)) + ↑err ∧
      (↑err:Rat)^2 ≤
        (↑(2*2^i*2^j:Nat) * S (tail H z) (fun d => (↑d:Rat)⁻¹)) *
        (↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) * (↑((i+j)/4+1):Rat)^(2^63))) := by
  refine ⟨loss f H z (grid (2^i) (2^j)),?_,loss_bound large h hz f⟩
  rw [mass_eq,decomposition f H z]
  exact Rat.add_le_add_right.mpr (main large sep size room (narrow_grid hw))

#print axioms exceptional_count
#print axioms loss_bound
#print axioms mass_eq
#print axioms window_estimate
end Egyptian.BandCharge
