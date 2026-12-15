import BandRough
import BandTail

/-! Finite prime weights. Use ceil(log₂ p), including p=2, and count multiplicities. -/
namespace Egyptian.SmoothMean
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p q s z d b X : Nat}

def bits (p : Nat) := (p-1).log2 + 1
def primes (z : Nat) := (pos z).filter prime

theorem bit_range (hp : 1 < p) : p ≤ 2^bits p ∧ 2^bits p ≤ p^2 := by
  have a := Nat.lt_log2_self (n:=p-1)
  have b := Nat.log2_self_le (n:=p-1) (by omega)
  unfold bits
  refine ⟨by omega,?_⟩
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.mul_le_mul (by omega : 2^(p-1).log2 ≤ p) hp

theorem bit_upper (hp : 1 < p) (h : p ≤ 2^s) : bits p ≤ s := by
  have k := Nat.log2_self_le (n:=p-1) (by omega)
  unfold bits
  apply Classical.byContradiction
  intro hs
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ (p-1).log2 by omega)
  omega

theorem prime_mem : p ∈ primes z ↔ prime p = true ∧ p ≤ z := by
  rw [primes,List.mem_filter,mem_pos]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · exact fun h => ⟨⟨Nat.le_of_lt ((prime_spec _).mp h.1).1,h.2⟩,h.1⟩

theorem primes_nd (z : Nat) : (primes z).Nodup := (ndpos _).filter _

def mult (p d : Nat) : Nat :=
  if h : 1 < p ∧ 0 < d ∧ p ∣ d then mult p (d/p) + 1 else 0
termination_by d
decreasing_by exact Nat.div_lt_self h.2.1 h.1

theorem mult_zero (nd : ¬p ∣ d) : mult p d = 0 := by
  rw [mult, dite_eq_right (fun h => nd h.2.2)]

theorem mult_step (hp : 1 < p) (hd : 0 < d) : mult p (p*d) = mult p d + 1 := by
  have a : 0 < p := by omega
  rw [mult, dite_eq_left ⟨hp,Nat.mul_pos a hd,Nat.dvd_mul_right p d⟩,Nat.mul_div_cancel_left _ a]

theorem mult_other (hp : prime p = true) (hq : prime q = true) (ne : p ≠ q) (hd : 0 < d) :
    mult p (q*d) = mult p d := by
  have pp := ((prime_spec _).mp hp).1
  have pq := ((prime_spec _).mp hq).1
  have cop : Nat.Coprime p q := by
    refine (Split.cop hp q).mpr (fun t => ?_)
    rcases ((prime_spec _).mp hq).2 p t with h|h <;> omega
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases dv : p ∣ d
    · obtain ⟨u,rfl⟩ := dv
      have a := Nat.pos_of_mul_pos_left hd
      have r := ih u (by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right pp a) a
      rw [Nat.mul_left_comm,mult_step pp (Nat.mul_pos (by omega) a),mult_step pp a,r]
    · rw [mult_zero (fun x => dv (cop.dvd_of_dvd_mul_left x)),mult_zero dv]

def bill (d p : Nat) := bits p * mult p d
def cost (z d : Nat) := ((primes z).map (bill d)).sum

theorem charge_step (hq : prime q = true) (le : q ≤ z) (hd : 0 < d) :
    cost z (q*d) = bits q + cost z d := by
  have aux (xs : List Nat) (nd : xs.Nodup) (sub : xs ⊆ primes z) :
      (xs.map (bill (q*d))).sum =
        (if q ∈ xs then bits q else 0) + (xs.map (bill d)).sum := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
      have u := ih tail (fun a h => sub (List.mem_cons_of_mem _ h))
      have hp := (prime_mem.mp (sub (List.mem_cons_self (a:=p)))).1
      simp only [List.map_cons,List.sum_cons,u,List.mem_cons]
      by_cases e : p = q
      · subst p
        simp only [bill,mult_step ((prime_spec _).mp hq).1 hd,Nat.mul_add,Nat.mul_one]
        grind
      · simp only [bill,mult_other hp hq e hd]
        grind
  have m := prime_mem.mpr ⟨hq,le⟩
  simpa only [cost,ite_eq_left m] using aux (primes z) (primes_nd z) (fun _ h => h)

theorem cost_range (hd : 0 < d) (sm : Smooth d z) :
    d ≤ 2^cost z d ∧ 2^cost z d ≤ d^2 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases l : 1 < d
    · obtain ⟨q,pr,⟨u,rfl⟩⟩ := MeanDensity.Composite.primeFactor d l
      have a := Nat.pos_of_mul_pos_left hd
      have hq := (prime_spec _).mpr pr
      have su : Smooth u z := fun p dv => sm p (Nat.dvd_trans dv (Nat.dvd_mul_left u q))
      have r := ih u (by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right pr.1 a) a su
      have t := bit_range pr.1
      rw [charge_step hq (sm q (Nat.dvd_mul_right q u) hq) a,Nat.pow_add,Nat.mul_pow]
      exact ⟨Nat.mul_le_mul t.1 r.1,Nat.mul_le_mul t.2 r.2⟩
    · have e : d = 1 := by omega
      subst d
      have u : ((primes z).map (bill 1)) = (primes z).map (fun _ => 0) := by
        apply List.map_congr_left
        intro p hp
        have pp := ((prime_spec _).mp (prime_mem.mp hp).1).1
        have nd : ¬p ∣ 1 := fun h => Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h) pp
        simp [bill,mult_zero nd]
      have v (xs : List Nat) : (xs.map (fun _ => (0:Nat))).sum = 0 := by
        induction xs <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
      simp [cost,u,v]

theorem small_smooth (hd : 0 < d) (h : d ≤ z) : Smooth d z :=
  fun _ dv _ => Nat.le_trans (Nat.le_of_dvd hd dv) h

theorem cost_le (hd : 0 < d) (h : d ≤ 2^s) : cost (2^s) d ≤ 2*s := by
  have t := Nat.le_trans (cost_range hd (small_smooth hd h)).2 (Nat.pow_le_pow_left h 2)
  rw [← Nat.pow_mul,Nat.mul_comm s] at t
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp t

#print axioms bit_range
#print axioms bit_upper
#print axioms prime_mem
#print axioms primes_nd
#print axioms mult_zero
#print axioms mult_step
#print axioms mult_other
#print axioms charge_step
#print axioms cost_range
#print axioms small_smooth
#print axioms cost_le
end Egyptian.SmoothMean
