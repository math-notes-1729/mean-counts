import FactorTree

/-! Elementary Euler product at 2. Exact removal of one new prime
from a finite sum over positive integers. -/
namespace Egyptian.ZetaSieve
open Egyptian.Harmonic Egyptian.HarmonicClass Egyptian.FactorTree
set_option maxHeartbeats 2000000
variable {ps : List Nat} {p i n : Nat}

def accept (ps : List Nat) (i : Nat) := ps.all (fun q => decide (¬ q ∣ i))
def weight (ps : List Nat) (i : Nat) : Rat :=
  if accept ps i then recp i * recp i else 0
def sifted (ps : List Nat) (n : Nat) := mass 1 n (weight ps)
def zeta (n : Nat) := mass 1 n (fun i => recp i*recp i)

theorem scaled (v : Valid (p::ps) 1) (pi : 0 < i) :
    weight ps (p*i) = recp p*recp p*weight ps i := by
  obtain ⟨w,pr,_,np⟩ := in_tail v
  have h : accept ps (p*i) = accept ps i := by
    apply Bool.eq_iff_iff.mpr
    simp only [accept,List.all_eq_true,decide_eq_true_eq]
    refine ⟨fun f q h d => f q h (Nat.dvd_trans d (Nat.dvd_mul_left _ _)),?_⟩
    intro f q h d
    have pq := (w.2 _ h).1
    have e : ¬ q ∣ p := by
      intro dvd
      have t := ((Finite.prime_spec p).mp pr).2 q dvd
      have := big pq
      exact np ((show q=p by omega) ▸ h)
    exact f q h (((Split.cop pq p).mpr e).dvd_of_dvd_mul_left d)
  rw [weight,weight,h,recip_mul (Nat.le_of_lt (big pr)) pi]
  split <;> grind

def multiples (p n : Nat) := (List.range' 1 (n/p)).map (p*·)

theorem spec (pp : 0 < p) :
    i ∈ multiples p n ↔ i ∈ List.range' 1 n ∧ p ∣ i := by
  simp only [multiples,List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨j,⟨hj,hu⟩,rfl⟩
    have t := Nat.mul_le_mul_left p (show j ≤ n/p by omega)
    have e := Nat.mul_div_le n p
    have a := Nat.mul_pos pp hj
    exact ⟨⟨a,by omega⟩,Nat.dvd_mul_right _ _⟩
  · rintro ⟨⟨hi,hu⟩,j,rfl⟩
    have t := (Nat.le_div_iff_mul_le pp).mpr (show j*p ≤ n by rw [Nat.mul_comm];omega)
    have e : 0 < j := by cases j <;> simp_all
    exact ⟨j,⟨e,by omega⟩,rfl⟩

theorem removed (v : Valid (p::ps) 1) (n : Nat) :
    Selberg.S (multiples p n) (weight ps) = recp p * recp p * sifted ps (n/p) := by
  unfold multiples sifted mass
  rw [← Selberg.smul]
  unfold Selberg.S
  rw [List.map_map]
  apply congrArg List.sum
  exact List.map_inj_left.mpr (fun _ h => scaled v (List.mem_range'_1.mp h).1)

theorem sieve (v : Valid (p::ps) 1) (n : Nat) :
    sifted (p::ps) n + recp p*recp p*sifted ps (n/p) = sifted ps n := by
  have pp : 0 < p := Nat.le_of_lt (big (in_tail v).2.1)
  have nd : (multiples p n).Nodup := Finite.ndmap (List.nodup_range' 1)
    (fun _ _ _ _ e => Nat.mul_left_cancel pp e)
  have sub : multiples p n ⊆ List.range' 1 n := fun _ h => ((spec pp).mp h).1
  rw [← removed v,Selberg.subset_sum (List.nodup_range' 1) nd sub]
  unfold sifted mass
  rw [← Selberg.add]
  apply Selberg.congr
  intro i h
  by_cases d : p ∣ i <;> simp [spec pp,h,d,weight,accept] <;> grind

#print axioms spec
#print axioms scaled
#print axioms removed
#print axioms sieve
end Egyptian.ZetaSieve
