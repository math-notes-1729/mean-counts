import RealSequences

/-! Operations on rational representatives needed to allow the
integral itself to be a Cauchy sequence. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.ClassError (Near)
open Egyptian.Critical (both_cauchy scale_signed magnitude mag)
open Egyptian.Enclosures (CauchyQ)
set_option maxHeartbeats 2200000
variable {f g r s : Nat → Rat}

theorem same_self (hf : CauchyQ f) : SameLimit f f := by
  refine ⟨hf,hf,fun d => ?_⟩
  obtain ⟨R,h⟩ := hf d
  refine ⟨R,fun m n rm rn => ?_⟩
  have a := h m n rm rn
  have b := h n m rn rm
  unfold Near
  grind

theorem cauchy_constant (a : Rat) : CauchyQ (fun _ => a) := by
  exact fun _ => ⟨0,fun _ _ _ _ => by grind⟩

private theorem eventual (hf : CauchyQ f) :
    ∃ R A : Nat, ∀ n, R ≤ n → magnitude (f n) ≤ ↑A := by
  obtain ⟨R,h⟩ := hf 1
  let b := magnitude (f R) + 1
  let A := b.ceil.toNat
  have u := Rat.intCast_le_intCast.mpr (show b.ceil ≤ (↑A:Int) by unfold A;omega)
  rw [Rat.intCast_natCast] at u
  have a := Rat.le_trans Rat.le_ceil u
  refine ⟨R,A,fun n hn => ?_⟩
  have fwd := h n R hn (Nat.le_refl _)
  have back := h R n (Nat.le_refl _) hn
  have m := mag (f R)
  unfold b at a
  unfold magnitude
  split <;> grind

theorem same_mul (h : SameLimit f g) (k : SameLimit r s) :
    SameLimit (fun n => f n * r n) (fun n => g n * s n) := by
  obtain ⟨R,A,ha⟩ := eventual h.1
  obtain ⟨S,B,hb⟩ := eventual k.2.1
  have e : ∀ d : Nat, ∃ U, ∀ m n : Nat, U ≤ m → U ≤ n →
      Near (↑d * (f m * r m)) (↑d * (g n * s n)) 1 := by
    intro d
    let Z := A+B+1
    obtain ⟨V,a⟩ := h.2.2 (Z*d)
    obtain ⟨W,b⟩ := k.2.2 (Z*d)
    refine ⟨R+S+V+W,fun m n rm rn => ?_⟩
    have p := scale_signed (a m n (by omega) (by omega)) (s n)
    have q := scale_signed (b m n (by omega) (by omega)) (f m)
    have c := ha m (by omega)
    have t := hb n (by omega)
    have pos : 0 < (↑Z:Rat) := Rat.natCast_lt_natCast.mpr (Nat.succ_pos _)
    have le : (↑A:Rat)+↑B ≤ ↑Z := by unfold Z;rw [Rat.natCast_add,Rat.natCast_add];grind
    rw [Rat.natCast_mul] at p q
    unfold Near at *
    constructor <;> apply Rat.le_of_mul_le_mul_left _ pos <;> grind
  have a := both_cauchy (a:=fun n => f n * r n) (b:=fun n => g n * s n) e
  exact ⟨a.1,a.2,e⟩

theorem same_sub (h : SameLimit f g) (k : SameLimit r s) :
    SameLimit (fun n => f n - r n) (fun n => g n - s n) := by
  have e : ∀ d : Nat, ∃ U, ∀ m n : Nat, U ≤ m → U ≤ n →
      Near (↑d * (f m - r m)) (↑d * (g n - s n)) 1 := by
    intro d
    obtain ⟨V,a⟩ := h.2.2 (2*d)
    obtain ⟨W,b⟩ := k.2.2 (2*d)
    refine ⟨V+W,fun m n rm rn => ?_⟩
    have p := a m n (by omega) (by omega)
    have q := b m n (by omega) (by omega)
    rw [Rat.natCast_mul] at p q
    unfold Near at *
    grind
  have a := both_cauchy (a:=fun n => f n - r n) (b:=fun n => g n - s n) e
  exact ⟨a.1,a.2,e⟩

theorem cauchy_sum {α : Type} (xs : List α) {v : Nat → α → Rat}
    (hv : ∀ x ∈ xs, CauchyQ (fun n => v n x)) :
    CauchyQ (fun n => (xs.map (v n)).sum) := by
  induction xs with
  | nil => exact cauchy_constant 0
  | cons x xs ih =>
    intro d
    obtain ⟨U,p⟩ := hv x List.mem_cons_self (2*d)
    obtain ⟨V,q⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (2*d)
    refine ⟨U+V,fun m n hm hn => ?_⟩
    have a := p m n (by omega) (by omega)
    have b := q m n (by omega) (by omega)
    rw [Rat.natCast_mul] at a b
    simp only [List.map_cons,List.sum_cons]
    grind

theorem cauchy_square (h : CauchyQ f) : CauchyQ (fun n => (f n)^2) := by
  have e : (fun n => (f n)^2) = (fun n => f n * f n) := by funext;grind
  rw [e]
  exact (same_mul (same_self h) (same_self h)).1

#print axioms same_self
#print axioms cauchy_constant
#print axioms same_mul
#print axioms same_sub
#print axioms cauchy_sum
#print axioms cauchy_square
end Egyptian.Low
