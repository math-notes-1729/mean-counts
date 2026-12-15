import ClassError
import FactorTree

/-! Expansion by distinct primes. Each branch either keeps the current
divisor i or replaces it by i*p. The same recursion computes the
main term and adds the unsigned errors. -/
namespace Egyptian.DivisorExpansion
open Egyptian.Harmonic Egyptian.HarmonicClass Egyptian.FactorTree
open Egyptian.Finite Egyptian.ClassError Egyptian.DarbouxWindow
set_option maxHeartbeats 2200000

variable {ps : List Nat} {k i a n B p : Nat} {J : Rat}

def sum (ps : List Nat) (k T i a n : Nat) :=
  recp i * weighted a n (fun t => cell k T i t * live ps t)
def main (ps : List Nat) (k i : Nat) (J : Rat) :=
  recp i * (J * (recp k * recp i)) * euler ps
def cost (ps : List Nat) (i a B : Nat) :=
  Selberg.S (terms ps) (fun j => charge a B (i*j))

theorem aux (v : Valid (p::ps) (k*i)) (cp : Nat.Coprime k i) :
    Nat.Coprime k (i*p) ∧ Valid ps (k*(i*p)) ∧ Nat.Coprime i p := by
  obtain ⟨w,pr,nd,no⟩ := in_tail v
  have h := ((Split.cop pr (k*i)).mpr nd)
  rw [Nat.coprime_mul_iff_right] at h
  refine ⟨Nat.coprime_mul_iff_right.mpr ⟨cp,h.1.symm⟩,⟨w.1,?_⟩,h.2.symm⟩
  intro x hx
  obtain ⟨px,nx⟩ := w.2 x hx
  refine ⟨px,fun d => ?_⟩
  rw [← Nat.mul_assoc] at d
  have hd := ((Split.cop px (k*i)).mpr nx).dvd_of_dvd_mul_left d
  rcases ((prime_spec _).mp pr).2 x hd with e|e
  · have := big px
    omega
  · exact no (e ▸ hx)

theorem split_cell (v : Valid (p::ps) (k*i)) (c : Nat.Coprime i p) (T t : Nat) :
    cell k T i t * live (p::ps) t =
    cell k T i t * live ps t - recp p * (cell k T (i*p) t * live ps t) := by
  have iff : i*p ∣ t ↔ i ∣ t ∧ p ∣ t :=
    ⟨fun d => ⟨Nat.dvd_trans (Nat.dvd_mul_right i p) d,
      Nat.dvd_trans (Nat.dvd_mul_left p i) d⟩,
     fun ⟨u,w⟩ => c.mul_dvd_of_dvd_of_dvd u w⟩
  rw [live_step v]
  simp only [cell,iff]
  split <;> split <;> split <;> grind

theorem split_sum (v : Valid (p::ps) (k*i)) (pi : 0 < i) (c : Nat.Coprime i p)
    (T a n : Nat) :
    sum (p::ps) k T i a n = sum ps k T i a n - sum ps k T (i*p) a n := by
  have pp : 0 < p := Nat.le_of_lt (big (in_tail v).2.1)
  let f := fun t => recp t * (cell k T i t * live ps t)
  let g := fun t => recp t * (cell k T (i*p) t * live ps t)
  have step : (fun t => recp t * (cell k T i t * live (p::ps) t)) =
      (fun t => f t + (-recp p) * g t) := by
    funext t
    rw [split_cell v c]
    unfold f g
    grind
  unfold sum weighted mass
  rw [step,Selberg.add,Selberg.smul,recip_mul pi pp]
  unfold f g
  grind

theorem split_main (v : Valid (p::ps) (k*i)) (pi : 0 < i) (J : Rat) :
    main (p::ps) k i J = main ps k i J - main ps k (i*p) J := by
  have pp : 0 < p := Nat.le_of_lt (big (in_tail v).2.1)
  unfold main
  rw [euler_step v,recip_mul pi pp]
  grind

theorem split_cost (p i a B : Nat) (ps : List Nat) :
    cost (p::ps) i a B = cost ps i a B + cost ps (i*p) a B := by
  unfold cost
  rw [terms,Selberg.join]
  simp only [Selberg.S,List.map_map,Function.comp_def,Nat.mul_assoc]

theorem tree (v : Valid ps (k*i)) (pk : 0 < k) (pi : 0 < i) (cp : Nat.Coprime k i)
    (pa : 0 < a) (len : n ≤ a) (fin : a+n ≤ B) (win : Inside a n J) (T : Nat) :
    Near (sum ps k T i a n) (main ps k i J) (cost ps i a B) := by
  induction ps generalizing i with
  | nil =>
    simpa [sum,main,cost,live,FactorTree.unit,terms,euler,FirstDensity.top,
       FirstDensity.den,PairProduct.num,invOne,Rat.add_zero] using
       (single_cost pa len fin pk pi cp win T)
  | cons p ps ih =>
    obtain ⟨cop,v',c⟩ := aux v cp
    have pp : 0 < p := Nat.le_of_lt (big (in_tail v).2.1)
    rw [split_sum v pi c,split_main v pi,split_cost]
    exact diff (ih (in_tail v).1 pi cp) (ih v' (Nat.mul_pos pi pp) cop)

#print axioms split_cell
#print axioms split_sum
#print axioms split_main
#print axioms tree
end Egyptian.DivisorExpansion
