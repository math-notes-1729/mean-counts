import CriticalNormalized

/-! Exact finite label set for the low-order Fourier coefficient tail.
A centre of order n is represented by (a,b)/(Ln), gcd(a,b,n)=1. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.Enclosures
set_option maxHeartbeats 2200000
abbrev Family := Nat → Nat → Nat → Nat → Nat → Nat → Test
variable {L D N n : Nat} {F : Family}

def Bounded (L : Nat) (F : Family) := ∀ n a b r s t, Boxed L (F n a b r s t)
def byCentre (L D N n a b : Nat) (F : Family) :=
  if Nat.Coprime n (Nat.gcd a b) then
    axis L (fun r => axis L (fun s => axis L (fun t =>
      energy L (discrepancy L D N n (F n a b r s t)))))
  else 0
def byOrder (L D N n : Nat) (F : Family) :=
  grid (L*n) (fun a b => byCentre L D N n a b F)
def allOrders (L D N : Nat) (F : Family) :=
  mass 1 D (fun n => byOrder L D N n F)

theorem axis_bound {u : Nat → Rat} {a e : Rat} (h : ∀ i, a*u i ≤ e) :
    a*axis L u ≤ ↑L*e := by
  rw [← axis_scale,← axis_const]
  apply mass_mono
  exact fun i _ _ => h i

theorem centre_bound (pl : 0 < L) (pn : 0 < n) (h : n ≤ D) (le : D ≤ N) (v : Bounded L F)
    (a b : Nat) :
    (↑(base L n * D) * ↑(base L n * D)) * byCentre L D N n a b F ≤
      ↑L*(↑L*(↑L*16)) := by
  unfold byCentre
  split
  · exact axis_bound (fun r => axis_bound (fun s => axis_bound (fun t =>
      fixed_matrix pl pn h le (v n a b r s t))))
  · rw [Rat.mul_zero]
    have t := natpos pl
    exact Rat.le_of_lt (Rat.mul_pos t (Rat.mul_pos t (Rat.mul_pos t (by decide))))

theorem order_bound (pl : 0 < L) (pn : 0 < n) (h : n ≤ D) (le : D ≤ N) (v : Bounded L F) :
    (↑L*↑D*↑D)*byOrder L D N n F ≤ 16 := by
  have y := axis_bound (L:=L*n) (fun a => axis_bound (L:=L*n)
    (fun b => centre_bound pl pn h le v a b))
  change (↑(base L n * D) * ↑(base L n * D)) * byOrder L D N n F ≤ _ at y
  have r := natpos (Nat.mul_pos pl pn)
  have l := natpos pl
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos r (Rat.mul_pos r (Rat.mul_pos l (Rat.mul_pos l l))))
  unfold base at y
  simp only [Rat.natCast_mul] at y ⊢
  grind

theorem mass_const (i m : Nat) (x : Rat) : mass i m (fun _ => x) = ↑m*x := by
  induction m with
  | zero => simp [empty]
  | succ m ih =>
    rw [last,ih,Rat.natCast_add]
    grind

theorem total (pl : 0 < L) (le : D ≤ N) (v : Bounded L F) :
    ↑L*↑D*allOrders L D N F ≤ 16 := by
  by_cases p : D=0
  · simp [p]
    decide
  have w : (↑L*↑D*↑D)*allOrders L D N F ≤ ↑D*16 := by
    unfold allOrders mass
    rw [← Selberg.smul,← mass_const 1 D 16]
    apply mass_mono
    intro i hi ui
    exact order_bound pl hi (by omega) le v
  exact Rat.le_of_mul_le_mul_left (by grind) (natpos (show 0 < D by omega))

#print axioms centre_bound
#print axioms order_bound
#print axioms total
end Egyptian.Critical
