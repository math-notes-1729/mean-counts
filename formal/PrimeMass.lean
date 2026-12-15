import PrimeBits
import ZetaSieve

/-! Charge each multiple to the prime dividing it, keeping floors. -/
namespace Egyptian.SmoothMean
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p q s z d b X : Nat}

def rate (p : Nat) : Rat := (↑(bits p) : Rat) * inv p

theorem minor {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) (sub : xs ⊆ ys)
    {f : Nat → Rat} (nn : ∀ a ∈ ys, 0 ≤ f a) : S xs f ≤ S ys f := by
  rw [subset_sum ny nx sub]
  apply Selberg.mono
  intro a ha
  split
  · exact Rat.le_refl
  · exact nn _ ha

theorem multiples_cost (hp : prime p = true) (z : Nat) :
    (↑(bits p) : Rat)*↑(z/p) ≤ S (List.range' 1 z) (fun d => ↑(bill d p)) := by
  have pr := ((prime_spec _).mp hp).1
  have pp : 0 < p := by omega
  have nd : (ZetaSieve.multiples p z).Nodup :=
    ndmap (List.nodup_range' 1) (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pp e)
  have sub : ZetaSieve.multiples p z ⊆ List.range' 1 z :=
    fun _ h => ((ZetaSieve.spec pp).mp h).1
  have h : ∀ d ∈ ZetaSieve.multiples p z, (↑(bits p):Rat) ≤ ↑(bill d p) := by
    intro d hd
    obtain ⟨a,⟨r,rfl⟩⟩ := (ZetaSieve.spec pp).mp hd
    have u := (List.mem_range'_1.mp a).1
    have v := Nat.pos_of_mul_pos_left (show 0 < p*r by omega)
    rw [bill,mult_step pr v]
    exact Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have a := lower _ _ _ h
  rw [ZetaSieve.multiples,List.length_map,List.length_range'] at a
  exact Rat.le_trans a (minor nd (List.nodup_range' 1) sub (fun _ _ => Rat.natCast_nonneg))

theorem floor_bound (pp : 0 < p) (le : p ≤ z) :
    z ≤ 2 * (z/p) * p := by
  have a := Nat.div_add_mod z p
  have b := Nat.mod_lt z pp
  have c := Nat.le_mul_of_pos_right p (Nat.div_pos le pp)
  rw [Nat.mul_comm _ p,← Nat.mul_assoc,Nat.mul_comm p 2,Nat.mul_assoc]
  omega

theorem rate_cost (hp : prime p = true) (le : p ≤ z) :
    (↑z:Rat) * rate p ≤ 2 * S (List.range' 1 z) (fun d => ↑(bill d p)) := by
  have pp : 0 < p := Nat.le_of_lt ((prime_spec _).mp hp).1
  have a : (↑z:Rat) ≤ (↑(2 * (z/p) * p):Rat) := Rat.natCast_le_natCast.mpr (floor_bound pp le)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at a
  have i := Rat.mul_le_mul_of_nonneg_right a (inv_nn pp)
  unfold inv at i
  rw [Rat.mul_assoc _ (↑p:Rat),Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pp)),Rat.mul_one] at i
  have b := Rat.mul_le_mul_of_nonneg_right i (Rat.natCast_nonneg (a:=bits p))
  have c := multiples_cost hp z
  unfold rate inv
  grind

theorem upper_cost (s : Nat) :
    S (List.range' 1 (2^s)) (fun d => ↑(cost (2^s) d)) ≤ (↑(2^s:Nat):Rat) * ↑(2*s:Nat) := by
  have a : ∀ xs : List Nat, (∀ d ∈ xs, 0 < d ∧ d ≤ 2^s) →
      S xs (fun d => ↑(cost (2^s) d)) ≤ ↑xs.length * ↑(2*s:Nat) := by
    intro xs
    induction xs with
    | nil => simp
    | cons d xs ih =>
      intro h
      obtain ⟨hd,le⟩ := h d List.mem_cons_self
      have b := Rat.natCast_le_natCast.mpr (cost_le hd le)
      have c := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      rw [Selberg.cons,List.length_cons,Rat.natCast_add,Rat.add_mul,Rat.natCast_ofNat,Rat.one_mul]
      grind
  have u := a (List.range' 1 (2^s)) (fun _ h => by have v := List.mem_range'_1.mp h; omega)
  rwa [List.length_range'] at u

theorem prime_budget (s : Nat) : S (primes (2^s)) rate ≤ 4 * (↑s:Rat) := by
  let z := 2^s
  let r := List.range' 1 z
  have a := Selberg.mono (l:=primes z) (f:=fun p => (↑z:Rat)*rate p)
    (g:=fun p => 2*S r (fun d => ↑(bill d p)))
    (fun p h => rate_cost (prime_mem.mp h).1 (prime_mem.mp h).2)
  rw [smul,smul,commute] at a
  have eq : (fun d => S (primes z) (fun p => (↑(bill d p):Rat))) =
      (fun d => (↑(cost z d):Rat)) := by
    funext d
    exact (BalancedMoment.cast_sum (primes z) (bill d)).symm
  rw [eq] at a
  have b : S r (fun d => ↑(cost z d)) ≤ (↑z:Rat) * ↑(2*s:Nat) := upper_cost s
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at b
  have c : (↑z:Rat) * S (primes z) rate ≤ (↑z:Rat)*(4*↑s) := by grind
  have p := Rat.natCast_pos.mpr (show 0 < z from Nat.pow_pos (by decide))
  have d := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [← Rat.mul_assoc,← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.one_mul,
    Rat.one_mul] at d
  exact d

#print axioms minor
#print axioms multiples_cost
#print axioms floor_bound
#print axioms rate_cost
#print axioms upper_cost
#print axioms prime_budget
end Egyptian.SmoothMean
