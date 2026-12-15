import ChargeMean
import BalancedMoment
import FiniteMoment
import PublicPrefix

/-! Section 9. Lift a base label moment through the sum over M dividing k.
All weights in the table are counted in absolute value, including repeats. -/
namespace Egyptian.LabelLift
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
open Egyptian.Selberg Egyptian.BalancedPacket Egyptian.SmoothMean
open Egyptian.PrimeRows Egyptian.PrimeWeighted
set_option autoImplicit false
set_option maxHeartbeats 2000000

def base (Q j : Nat) (m : Nat → Nat) :=
  S (pos Q) fun d => (↑(m d*m d):Rat) * weight j d

theorem support (Q : Nat) : SmoothMean.Closed (pos Q) := by
  intro k hk
  obtain ⟨p,u⟩ := mem_pos.mp hk
  exact ⟨p,fun d h => mem_pos.mpr
    ⟨Nat.pos_of_dvd_of_pos h p,Nat.le_trans (Nat.le_of_dvd p h) u⟩⟩

theorem fiber {Q d : Nat} (hd : 0 < d) (j : Nat) :
    S ((pos Q).filter fun k => decide (d ∣ k)) (weight j) ≤
      weight j d * S (pos Q) (weight j) := by
  have inc := quotients_sub (support Q) d
  have bound := minor (quotient_nd (ndpos Q) d) (ndpos Q) inc
    (fun _ h => weight_nn j (mem_pos.mp h).1)
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left bound (weight_nn j hd))
  rw [← smul]
  unfold quotients S
  rw [List.map_map]
  change S _ _ ≤ S _ _
  apply Selberg.mono
  intro k hk
  have div := of_decide_eq_true (List.mem_filter.mp hk).2
  have pd := (mem_pos.mp (List.mem_filter.mp hk).1).1
  have a := weight_mul j hd (Nat.div_pos (Nat.le_of_dvd pd div) hd)
  rw [Nat.mul_div_cancel' div] at a
  exact a

theorem convolution (Q j : Nat) (m : Nat → Nat) :
    S (pos Q) (fun k => S (dvs k) (fun d => (↑(m d*m d):Rat) * weight j k)) ≤
      base Q j m * S (pos Q) (weight j) := by
  let term := fun k d : Nat => if d ∣ k then (↑(m d*m d):Rat) * weight j k else 0
  have eq (k : Nat) (h : k ∈ pos Q) :
      S (dvs k) (fun d => (↑(m d*m d):Rat) * weight j k) = S (pos Q) (term k) := by
    have p := (mem_pos.mp h).1
    have sub : dvs k ⊆ pos Q := fun d hd => (support Q k h).2 d ((dv p).mp hd)
    rw [subset_sum (ndpos Q) (dnd k) sub]
    simp only [term,dv p]
  rw [Selberg.congr eq,commute,Rat.mul_comm,base,← smul]
  apply Selberg.mono
  intro d hd
  have u := Rat.mul_le_mul_of_nonneg_left (fiber (Q:=Q) (mem_pos.mp hd).1 j)
    (Rat.natCast_nonneg (a:=m d*m d))
  rw [← smul,restrict_sum] at u
  simp only [decide_eq_true_eq] at u
  rw [Rat.mul_comm (S (pos Q) (weight j)),Rat.mul_assoc]
  exact u

def mult (m : Nat → Nat) (k : Nat) := ((dvs k).map m).sum
def cap (m : Nat → Nat) (k : Nat) := tau k^2 * mult m k

theorem square (m : Nat → Nat) (k : Nat) :
    cap m k * cap m k ≤ tau k^5 * ((dvs k).map fun d => m d*m d).sum := by
  have h := FiniteMoment.cauchy (dvs k) m
  have v := Nat.mul_le_mul_left (tau k^4) h
  unfold cap mult
  change _ ≤ tau k^4 * (tau k * _) at v
  rw [← Nat.mul_assoc (tau k^4) (tau k),← Nat.pow_succ] at v
  apply Nat.le_trans _ v
  rw [show (4:Nat)=2+2 from rfl,Nat.pow_add]
  exact Nat.le_of_eq (by grind)

theorem point (m : Nat → Nat) {k : Nat} (p : 0 < k) :
    (↑(cap m k * cap m k):Rat) * (↑k:Rat)⁻¹ ≤
      S (dvs k) (fun d => (↑(m d*m d):Rat) * weight 5 k) := by
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (square m k))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr p)))
  rw [Rat.natCast_mul (tau k^5),BalancedMoment.cast_sum] at v
  rw [Rat.mul_comm (↑(tau k^5):Rat),Rat.mul_assoc,Rat.mul_comm (S (dvs k) _),← smul] at v
  apply Rat.le_trans v
  apply Selberg.mono
  intro d _
  rw [BalancedPacket.weight,Rat.mul_comm]
  exact Rat.le_refl

theorem lift (Q : Nat) (m : Nat → Nat) :
    moment Q (fun k => ↑(cap m k)) ≤ base Q 5 m * S (pos Q) (weight 5) := by
  apply Rat.le_trans _ (convolution Q 5 m)
  apply Selberg.mono
  intro k hk
  rw [Rat.div_def,← Rat.natCast_mul]
  exact point m (mem_pos.mp hk).1

theorem cost_pos (T : Table) (k : Nat) : 0 ≤ cost T k := by
  unfold PrimeRows.cost
  induction T k with
  | nil => exact Rat.le_refl
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons]
    apply Rat.add_nonneg _ ih
    by_cases t : 0 ≤ x.2
    · rwa [Rat.abs_of_nonneg t]
    rw [Rat.abs_of_nonpos (by grind : x.2 ≤ 0)]
    grind

theorem weighted {Q : Nat} {T : Table} {m : Nat → Nat} {c : Rat}
    (h : ∀ k ∈ pos Q, cost T k ≤ c * ↑(cap m k)) :
    moment Q (cost T) ≤ c*c * (base Q 5 m * S (pos Q) (weight 5)) := by
  have nn : 0 ≤ c*c := by
    by_cases a : 0 ≤ c
    · exact Rat.mul_nonneg a a
    have y := Rat.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ -c by grind)
    grind
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (lift Q m) nn)
  change S (pos Q) _ ≤ c*c*S (pos Q) _
  rw [← smul]
  apply Selberg.mono
  intro k hk
  have e := h k hk
  have a := cost_pos T k
  have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e a)
    (Rat.mul_le_mul_of_nonneg_left e (Rat.le_trans a e))
  have v := Rat.mul_le_mul_of_nonneg_right t
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (mem_pos.mp hk).1)))
  rw [Rat.div_def,Rat.div_def]
  apply Rat.le_trans v
  grind

open Egyptian.Dyadic (L)
open Egyptian.PrimeSaving (ell)

theorem size {N Q : Nat} (h : Q^2 ≤ N) : Q ≤ 2^N.log2 := by
  have v := Nat.lt_log2_self (n:=N)
  rw [Nat.pow_succ] at v
  have q : Q ≤ 2^N.log2 := by
    by_cases z : Q < 2
    · have := Nat.pow_pos (n:=N.log2) (by decide : 0 < 2)
      omega
    have t := Nat.mul_le_mul_left Q (Nat.le_of_not_lt z)
    rw [Nat.pow_two] at h
    omega
  exact q

theorem upto {N Q : Nat} (q : Q ≤ 2^N.log2) (j : Nat) :
    S (pos Q) (weight j) ≤ ell N (2^j) := by
  have sub : pos Q ⊆ pos (2^N.log2) := by
    intro k hk
    obtain ⟨a,b⟩ := mem_pos.mp hk
    exact mem_pos.mpr ⟨a,Nat.le_trans b q⟩
  have r := minor (ndpos _) (ndpos _) sub (fun _ hk => weight_nn j (mem_pos.mp hk).1)
  apply Rat.le_trans r
  rw [ell,L,Rat.natCast_pow]
  exact BalancedMoment.growth j N.log2

theorem harmonic {N Q : Nat} (h : Q^2 ≤ N) :
    S (pos Q) (weight 5) ≤ ell N 32 := upto (size h) 5

theorem merge (N b d : Nat) : ell N (b+d) = ell N b * ell N d := by
  rw [ell,ell,ell,Nat.pow_add,Rat.natCast_mul]

theorem polynomial {N Q b d : Nat} {T : Table} {m : Nat → Nat} {c e : Rat}
    (range : Q^2 ≤ N)
    (source : base Q 5 m ≤ e * ell N d)
    (bound : ∀ k ∈ pos Q, cost T k ≤ c * ell N b * ↑(cap m k)) :
    moment Q (cost T) ≤ c*c*e * ell N (b+b+d+32) := by
  have pn := BandCharge.s_nn (l:=pos Q) (fun _ h => weight_nn 5 (mem_pos.mp h).1)
  have nn : 0 ≤ base Q 5 m :=
    BandCharge.s_nn (fun _ h => Rat.mul_nonneg Rat.natCast_nonneg (weight_nn 5 (mem_pos.mp h).1))
  have a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right source pn)
    (Rat.mul_le_mul_of_nonneg_left (harmonic range) (Rat.le_trans nn source))
  have k : 0 ≤ (c*ell N b)*(c*ell N b) := by
    by_cases t : 0 ≤ c*ell N b
    · exact Rat.mul_nonneg t t
    have := Rat.mul_nonneg (show 0 ≤ -(c*ell N b) by grind)
      (show 0 ≤ -(c*ell N b) by grind)
    grind
  apply Rat.le_trans (weighted bound)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a k)
  rw [merge,merge N (b+b),merge N b b]
  grind

open Egyptian.LiPoint (Point floor)
open Egyptian.PrimeLimit (Below)
open Egyptian.PrimeTransfer (total)

/-- The moment and both consequences hold under the exact bound on label costs.
    The base count m is chosen after the table. No uniformity in m is needed. -/
theorem transfer (bv : PrimeSaving.PrefixDistribution) {s : Nat} (ps : 0 < s)
    (A b d : Nat) (c e : Rat) (hc : 1 ≤ c*c*e) :
    ∃ N₀ : Nat, ∃ K : Rat, 0 < K ∧ ∀ (x : Point) (Q : Nat) (T : Table) (m : Nat → Nat),
      N₀ ≤ floor x → Q^(2*s)*floor x ≤ (floor x)^s →
      base Q 5 m ≤ e * ell (floor x) d →
      (∀ k ∈ pos Q, cost T k ≤ c * ell (floor x) b * ↑(cap m k)) →
      Below (fun j => (ell (floor x) A*discrepancy x Q T j).abs)
        (fun _ => K*↑(floor x)) ∧
      (ell (floor x) A * total (pos Q) (cost T)).abs ≤ c*c*e * ↑(floor x) := by
  obtain ⟨n,K,p,h⟩ := PrimeRows.transfer bv ps A (b+b+d+32) _ hc
  obtain ⟨n',_,_,u⟩ := PrimeDistribution.saving bv ps A (b+b+d+32) _ hc
  refine ⟨n+n'+1,K,p,fun x Q T m hn r g t => ?_⟩
  have z := LogSaving.reflect ps (show (Q^2)^s ≤ (floor x)^s by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < floor x)) r)
  have a := polynomial z g t
  exact ⟨h x Q T (by omega) r a,(u x Q (cost T) (by omega) r a).2⟩

/-- Direct divisor multiplicities. The exponent j is arbitrary. -/
theorem direct {Q N r : Nat} {m : Nat → Nat} (j : Nat)
    (q : Q^2 ≤ N) (h : ∀ k ∈ pos Q, m k ≤ tau k^r) :
    base Q j m ≤ ell N (2^(r+r+j)) := by
  apply Rat.le_trans _ (upto (size q) (r+r+j))
  apply Selberg.mono
  intro k hk
  have l := Nat.mul_le_mul (h k hk) (h k hk)
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr l)
    (weight_nn j (mem_pos.mp hk).1)
  apply Rat.le_trans t
  rw [BalancedPacket.weight,BalancedPacket.weight,Nat.pow_add,Nat.pow_add,
    Rat.natCast_mul (tau k^r * tau k^r),Rat.mul_assoc]
  exact Rat.le_refl

theorem plus_one {N Q : Nat} (p : 4 ≤ N) (q : Q^2 ≤ N) : Q+1 ≤ 2^N.log2 := by
  have b : 2^2 ≤ 2^N.log2 :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (by omega : N ≠ 0)).mpr p)
  by_cases u : Q ≤ 3
  · omega
  have h := Nat.mul_le_mul_left Q (show 3 ≤ Q by omega)
  rw [Nat.pow_two] at q
  have a := Nat.lt_log2_self (n:=N)
  rw [Nat.pow_succ] at a
  omega

theorem shift_sum (j Q : Nat) :
    S (pos Q) (fun k => weight j (k+1)) ≤ S (pos (Q+1)) (weight j) := by
  let l := (pos Q).map (fun k => k+1)
  have n : l.Nodup := ndmap (ndpos Q) (fun _ _ _ _ eq => Nat.succ.inj eq)
  have u : l ⊆ pos (Q+1) := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    exact mem_pos.mpr ⟨Nat.succ_pos _,Nat.succ_le_succ (mem_pos.mp ha).2⟩
  have v := minor n (ndpos _) u (fun _ h => weight_nn j (mem_pos.mp h).1)
  unfold l S at v
  rw [List.map_map] at v
  exact v

theorem cross (a b : Nat) : a*b ≤ a*a + b*b := by
  rcases Nat.le_total a b with h|h
  · exact Nat.le_trans (Nat.mul_le_mul_right b h) (Nat.le_add_left _ _)
  exact Nat.le_trans (Nat.mul_le_mul_left a h) (Nat.le_add_right _ _)

theorem move {k : Nat} (p : 0 < k) :
    (↑k:Rat)⁻¹ ≤ 2*(↑(k+1:Nat):Rat)⁻¹ := by
  have a := Harmonic.decreasing (Nat.succ_pos k) (show k+1 ≤ 2*k by omega)
  have v := Rat.mul_le_mul_of_nonneg_left a (by decide : (0:Rat) ≤ 2)
  rw [IntegralLog.half _ p] at v
  simpa only [Harmonic.recp,Rat.div_def,Rat.one_mul] using v

theorem shift_point {k r : Nat} {m : Nat → Nat} (p : 0 < k) (j : Nat)
    (h : m k ≤ tau (k+1)^r) :
    (↑(m k*m k):Rat) * weight j k ≤
      2 * weight (r+r+(r+r)) (k+1) + weight (j+j) k := by
  have t : m k*m k*tau k^j ≤ tau (k+1)^(r+r+(r+r)) + tau k^(j+j) := by
    simp only [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)) (cross _ _)
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr t)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr p)))
  rw [BalancedPacket.weight,← Rat.mul_assoc,← Rat.natCast_mul]
  apply Rat.le_trans v
  rw [Rat.natCast_add,Rat.add_mul]
  apply Rat.add_le_add_right.mpr
  have a := Rat.mul_le_mul_of_nonneg_left (move p)
    (Rat.natCast_nonneg (a:=tau (k+1)^(r+r+(r+r))))
  apply Rat.le_trans a
  rw [BalancedPacket.weight]
  grind

theorem mono_ell {a b : Nat} (N : Nat) (h : a ≤ b) : ell N a ≤ ell N b :=
  Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (Nat.succ_pos _) h)

/-- Shifted divisor multiplicities, including the r = 2 case for 4acd-1. -/
theorem shifted {Q N r : Nat} {m : Nat → Nat} (j : Nat)
    (p : 4 ≤ N) (q : Q^2 ≤ N) (h : ∀ k ∈ pos Q, m k ≤ tau (k+1)^r) :
    base Q j m ≤ 3 * ell N (max (2^(r+r+(r+r))) (2^(j+j))) := by
  have a := Rat.le_trans (shift_sum (r+r+(r+r)) Q) (upto (plus_one p q) _)
  have b := upto (size q) (j+j)
  have v := Rat.le_trans a (mono_ell N (Nat.le_max_left _ (2^(j+j))))
  have u := Rat.le_trans b (mono_ell N (Nat.le_max_right (2^(r+r+(r+r))) _))
  apply Rat.le_trans (Selberg.mono (l:=pos Q)
    (fun k hk => shift_point (mem_pos.mp hk).1 j (h k hk)))
  rw [Selberg.add,smul]
  grind

#print axioms support
#print axioms fiber
#print axioms convolution
#print axioms square
#print axioms point
#print axioms lift
#print axioms cost_pos
#print axioms weighted
#print axioms size
#print axioms upto
#print axioms harmonic
#print axioms merge
#print axioms polynomial
#print axioms transfer
#print axioms direct
#print axioms plus_one
#print axioms shift_sum
#print axioms cross
#print axioms move
#print axioms shift_point
#print axioms mono_ell
#print axioms shifted
end Egyptian.LabelLift
