import BalancedSum
import WindowMean
import MomentWords

namespace Egyptian.BalancedMoment
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Egyptian.Selberg
open Egyptian.BalancedSum
open Egyptian.BalancedPacket (packets)
open Egyptian.Harmonic (hsum recp)

theorem harmonic (q : Nat) : S (pos (2^q)) (fun r => (↑r:Rat)⁻¹) ≤ ↑(q+1) := by
  have h : (pos (2^q)).Perm (List.range' 1 (2^q)) := by
    apply (List.perm_ext_iff_of_nodup (ndpos _) List.nodup_range').mpr
    intro n;rw [mem_pos,List.mem_range'_1];omega
  have a := WindowMean.harmonic_bound q
  unfold hsum Harmonic.mass recp at a
  rw [Selberg.same_sum _ h]
  simpa only [Rat.div_def,Rat.one_mul] using a

theorem growth (d q : Nat) :
    S (pos (2^q)) (BalancedPacket.weight d) ≤ (↑(q+1):Rat)^(2^d) := by
  have s : Closed (pos (2^q)) := by
    intro x hx i e
    obtain ⟨u,v⟩ := mem_pos.mp hx
    exact mem_pos.mpr ⟨Nat.pos_of_dvd_of_pos e u,Nat.le_trans (Nat.le_of_dvd u e) v⟩
  have h := BalancedPacket.moment (ndpos _) s (fun _ p => (mem_pos.mp p).1) d
  have t : 0 ≤ S (pos (2^q)) (fun r => (↑r:Rat)⁻¹) := by
    rw [← Selberg.zero (pos (2^q))]
    apply Selberg.mono
    intro i hi
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (mem_pos.mp hi).1))
  exact Rat.le_trans h (MomentWords.pow_mono t (harmonic q) _)

theorem cast_sum (xs : List Nat) (f : Nat → Nat) :
    (↑(xs.map f).sum:Rat) = S xs (fun x => ↑(f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,Selberg.cons,Rat.natCast_add,ih]

theorem point {i j : Nat} (large : 20 ≤ i+j) (x : Pair) (hx : x ∈ grid (2^i) (2^j)) :
    (↑(tau (number x)^2):Rat) ≤ ↑(2^60:Nat)*S (pos (2^((i+j)/4))) (item 1 62 x) := by
  obtain ⟨a,D⟩ := x
  obtain ⟨u,v⟩ := mem_cross.mp hx
  have ha := (List.mem_range'_1.mp u).2
  have hd := (List.mem_range'_1.mp v).2
  have h := BalancedPacket.actual (i:=i) (j:=j) (a:=a) (D:=D) (by omega) (by omega)
    large (Nat.dvd_refl _)
  let T := 2^((i+j)/4)
  let N := number (a,D)
  have pn : 0 < N := Nat.succ_pos _
  have sub : packets N T ⊆ pos T := by
    intro r hr
    obtain ⟨w,e⟩ := List.mem_filter.mp hr
    exact mem_pos.mpr ⟨Nat.pos_of_dvd_of_pos ((dv pn).mp w) pn,of_decide_eq_true e⟩
  have nd : (packets N T).Nodup := (dnd _).filter _
  refine Rat.le_trans (Rat.natCast_le_natCast.mpr h) ?_
  rw [Rat.natCast_mul,cast_sum]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  change S (packets N T) (fun r => ↑(tau r ^ 62)) ≤ _
  rw [subset_sum (ndpos _) nd sub]
  apply Selberg.mono
  intro r hr
  unfold item
  rw [Nat.one_mul]
  by_cases e : r ∈ packets N T
  · have a' := (dv pn).mp (List.mem_filter.mp e).1
    rw [ite_eq_left e,ite_eq_left a'];exact Rat.le_refl
  · rw [ite_eq_right e]
    split
    · exact Rat.natCast_nonneg
    · exact Rat.le_refl

theorem level (i j : Nat) : 2^((i+j)/4) ≤ max (2^i) (2^j) := by
  by_cases h : j ≤ i
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show (i+j)/4 ≤ i by omega))
      (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show (i+j)/4 ≤ j by omega))
      (Nat.le_max_right _ _)

theorem aggregate (i j d : Nat) :
    total (grid (2^i) (2^j)) (fun x => S (pos (2^((i+j)/4))) (item 1 d x)) ≤
      ↑(6*2^i*2^j:Nat) * (↑((i+j)/4+1):Rat)^(2^(d+1)) := by
  have s := combined (A:=2^i) (B:=2^j) (b:=1) (by decide) (Nat.pow_pos (by decide))
    (pos (2^((i+j)/4))) (fun r hr => ⟨(mem_pos.mp hr).1,Nat.coprime_one_left _,
      by rw [Nat.one_mul];exact Nat.le_trans (mem_pos.mp hr).2 (level i j)⟩) d
  change 1*_ ≤ _ at s
  rw [Rat.one_mul] at s
  exact Rat.le_trans s (Rat.mul_le_mul_of_nonneg_left (growth _ _) Rat.natCast_nonneg)

theorem second_moment (i j : Nat) (h : 20 ≤ i+j) :
    total (grid (2^i) (2^j)) (fun x => (↑(tau (number x)^2):Rat)) ≤
      ↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) * (↑((i+j)/4+1):Rat)^(2^63)) := by
  refine Rat.le_trans (many (point h)) ?_
  rw [scalar]
  exact Rat.mul_le_mul_of_nonneg_left (aggregate i j 62) Rat.natCast_nonneg

#print axioms growth
#print axioms point
#print axioms aggregate
#print axioms second_moment
end Egyptian.BalancedMoment
