import Volumes

/-! The transfer from estimates on (X/2,X] to the ratio for all n ≤ X.
This step needs no regularity of the sequence of main terms. -/
namespace Egyptian.Band
open Egyptian.Finite Egyptian.Volumes
set_option maxHeartbeats 1500000

def hi (P : Nat → Bool) (X n : Nat) := P n && decide (X/2 < n)
def count (P : Nat → Bool) (f : Nat → Nat) (X : Nat) := ((domain X P).map f).sum
def inc (P : Nat → Bool) (f : Nat → Nat) (X : Nat) := count (hi P X) f X

theorem split (P : Nat → Bool) (f : Nat → Nat) (X : Nat) :
    count P f X = count P f (X/2) + inc P f X := by
  have h : (domain X P).Perm (domain (X/2) P ++ domain X (hi P X)) := by
    have nd : (domain (X/2) P ++ domain X (hi P X)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd_domain _ _,nd_domain _ _,?_⟩
      intro a ha b hb eq
      simp only [mem_domain,hi,Bool.and_eq_true,decide_eq_true_eq] at ha hb
      omega
    apply (List.perm_ext_iff_of_nodup (nd_domain X P) nd).mpr
    intro n
    simp only [List.mem_append,mem_domain,hi,Bool.and_eq_true,decide_eq_true_eq]
    have := Nat.div_le_self X 2
    grind
  have permSum : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
    intro l r pr
    induction pr with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ ia ib => exact ia.trans ib
  simpa [count,inc] using permSum (h.map f)

theorem growth {P : Nat → Bool} {g : Nat → Nat} {N : Nat}
    (h : ∀ X, N ≤ X → 0 < inc P g X) (k : Nat) :
    ∃ B, ∀ X : Nat, B ≤ X → k ≤ count P g X := by
  induction k with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨B,e⟩ := ih
    refine ⟨2*B+N,?_⟩
    intro X hx
    have p := e (X/2) (by omega)
    have b := h X (by omega)
    rw [split]
    omega

private theorem finite (f : Nat → Nat) (N : Nat) : ∃ B, ∀ i < N, f i ≤ B := by
  induction N with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+f n,fun i hi => ?_⟩
    by_cases e : i=n
    · rw [e];omega
    · have := h i (by omega);omega

theorem cumulative {P : Nat → Bool} {f g : Nat → Nat} {p q : Nat}
    (u : Tends (inc P f) (inc P g) p q) :
    Tends (count P f) (count P g) p q := by
  refine ⟨u.1,?_⟩
  intro k
  obtain ⟨N,a⟩ := u.2 (2*k)
  obtain ⟨D,d⟩ := finite (fun i => 2*k*(q*count P f i)+2*k*(p*count P g i)) (N+1)
  have full (X : Nat) :
      2*k*(q*count P f X) ≤ 2*k*(p*count P g X)+q*count P g X+D ∧
      2*k*(p*count P g X) ≤ 2*k*(q*count P f X)+q*count P g X+D := by
    induction X using Nat.strongRecOn with
    | ind X ih =>
      by_cases h : X < N+1
      · have t := d X h
        omega
      · obtain ⟨_,b,c⟩ := a X (by omega)
        have s := ih (X/2) (by omega)
        rw [split,split P g X]
        simp only [Nat.mul_add]
        omega
  obtain ⟨B,b⟩ := growth (P := P) (g := g) (N := N) (fun X hx => (a X hx).1) (D+1)
  refine ⟨B,fun X hx => ?_⟩
  have le := b X hx
  have t := Nat.le_mul_of_pos_left (count P g X) u.1
  have s := full X
  simp only [Nat.mul_assoc] at s ⊢
  omega

#print axioms split
#print axioms growth
#print axioms cumulative
end Egyptian.Band
