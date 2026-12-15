import CutThreshold

namespace Egyptian.BalancedRoots
open Egyptian.Finite Egyptian.FirstBases
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {x y z D E r b : Nat}

theorem unit_factor {a c : Nat} (h : r ∣ a*c+1) : Nat.Coprime r a := by
  apply Nat.eq_one_of_dvd_one
  exact (Nat.dvd_add_iff_right
    (Nat.dvd_trans (Nat.gcd_dvd_right r a) (Nat.dvd_mul_right a c))).mpr
    (Nat.dvd_trans (Nat.gcd_dvd_left r a) h)

theorem same_mod (h : x%b=y%b) : b ∣ x-y := by
  have t := Nat.mod_add_div x b
  have v := Nat.mod_add_div y b
  rw [h] at t
  rw [show x-y=b*(x/b)-b*(y/b) by omega,← Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

theorem change_base (h : x%b=y%b) (a : b ∣ x*x*D+1) : b ∣ y*y*D+1 := by
  rw [Nat.dvd_iff_mod_eq_zero] at a ⊢
  rw [Nat.add_mod,Nat.mul_mod (x*x),Nat.mul_mod x,h] at a
  rwa [Nat.add_mod,Nat.mul_mod (y*y),Nat.mul_mod y]

theorem linear (h : x%b=y%b) (a : b ∣ x*x*D+1) (v : b ∣ y*y*E+1) :
    b ∣ D-E := by
  have k := change_base h a
  have q := Nat.dvd_sub k v
  rw [show y*y*D+1-(y*y*E+1)=y*y*D-y*y*E by omega,← Nat.mul_sub] at q
  exact (unit_factor v).dvd_of_dvd_mul_left q

theorem minus (a : r ∣ x*x*D+1) (v : r ∣ y*y*D+1) (h : y ≤ x) :
    r ∣ (x+y)*(x-y) := by
  have c : Nat.Coprime r D := unit_factor (a:=D) (c:=y*y) (by rw [Nat.mul_comm];exact v)
  have q := Nat.dvd_sub a v
  rw [show x*x*D+1-(y*y*D+1)=x*x*D-y*y*D by omega,← Nat.sub_mul] at q
  have e : (x+y)*(x-y) = x*x-y*y := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    have t : (y+k)*(y+k)= (y+k+y)*k+y*y := by grind
    omega
  rw [e]
  exact c.dvd_of_dvd_mul_right q

def key (r y x : Nat) := Nat.gcd (x+y) r

theorem reduce (a : r ∣ x*x*D+1) (v : r ∣ y*y*D+1) (h : y ≤ x) :
    r ∣ key r y x * (x-y) := by
  unfold key
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (minus a v h) (Nat.dvd_mul_right _ _)

theorem collision (a : r ∣ x*x*D+1) (u : r ∣ z*z*D+1) (v : r ∣ y*y*D+1)
    (p : y ≤ x) (q : y ≤ z) (e : key r y x = key r y z) :
    r ∣ 2*(x-z) := by
  have m := reduce a v p
  have n := reduce u v q
  rw [← e] at n
  have j := Nat.dvd_sub m n
  rw [← Nat.mul_sub,show x-y-(z-y)=x-z by omega] at j
  have s : key r y x ∣ x-z := by
    have t : key r y x ∣ z+y := by rw [e];exact Nat.gcd_dvd_left _ _
    have b := Nat.dvd_sub (Nat.gcd_dvd_left (x+y) r) t
    rwa [show x+y-(z+y)=x-z by omega] at b
  have l : r ∣ (x+y)*(x-z) := Nat.dvd_trans j
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.dvd_refl _))
  have k : r ∣ (x-y)*(x-z) := by
    rw [Nat.mul_comm]
    exact Nat.dvd_trans m (Nat.mul_dvd_mul s (Nat.dvd_refl _))
  have t := Nat.dvd_sub l k
  rw [← Nat.sub_mul,show x+y-(x-y)=2*y by omega,show 2*y*(x-z)=y*(2*(x-z)) by grind] at t
  have co : Nat.Coprime r y := unit_factor (c:=y*D) (by rw [← Nat.mul_assoc];exact v)
  exact co.dvd_of_dvd_mul_left t

noncomputable def base (r D : Nat) : Nat :=
  open Classical in
  if h : ∃ y : Nat, r ∣ y*y*D+1 then
    Classical.choose (DyadicCut.least (p:=fun t => r ∣ t*t*D+1) (Classical.choose_spec h))
  else 0

theorem chosen (h : r ∣ x*x*D+1) : r ∣ base r D * base r D * D+1 ∧ base r D ≤ x := by
  have e : ∃ y : Nat, r ∣ y*y*D+1 := ⟨_,h⟩
  have w := Classical.choose_spec
    (DyadicCut.least (p:=fun t => r ∣ t*t*D+1) (Classical.choose_spec e))
  unfold base
  rw [dite_eq_left e]
  exact ⟨w.1,w.2 x h⟩

theorem spacing (co : Nat.Coprime b r) (a : b*r ∣ x*x*D+1) (u : b*r ∣ z*z*D+1)
    (h : x%b=z%b) (e : key r (base r D) x = key r (base r D) z) :
    b*r ∣ 2*(x-z) := by
  have i := Nat.dvd_trans (Nat.dvd_mul_left r b) a
  have j := Nat.dvd_trans (Nat.dvd_mul_left r b) u
  exact co.mul_dvd_of_dvd_of_dvd (Nat.dvd_trans (same_mod h) (Nat.dvd_mul_left _ _))
    (collision i j (chosen i).1 (chosen i).2 (chosen j).2 e)

#print axioms linear
#print axioms collision
#print axioms chosen
#print axioms spacing
end Egyptian.BalancedRoots
