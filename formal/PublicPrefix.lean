import PrefixAdapter
import PrimeRows

/-! A sufficient input for the signed interval result. Each modulus
gets a majorant, valid for all reduced residues and endpoints from two.
This file does not assert that such majorants satisfy the analytic bound. -/
namespace Egyptian.PublicPrefix
open Egyptian.Finite Egyptian.PrimeTransfer Egyptian.PrimeMesh Egyptian.PrimeContinuity
open Egyptian.PrimeWeighted Egyptian.PrimeLimit Egyptian.PrimeRows
open Egyptian.LiPoint (Point floor)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def ap (x q l : Nat) := ((List.range (x+1)).filter fun p =>
    prime p && decide (p%q=l%q)).length

theorem exact_count {q r : Nat} (x : Nat) (p : r < q) : ap x q r = count q r x := by
  have lists : (List.range (x+1)).filter (fun n => prime n && decide (n%q=r%q)) =
      domain x (inClass q r) := by
    rw [domain,pos,List.filter_filter]
    apply congrArg (fun f : Nat → Bool => (List.range (x+1)).filter f)
    funext n
    simp only [inClass,Nat.mod_eq_of_lt p]
    by_cases h : prime n = true
    · have a : 0 < n := Nat.lt_trans (by decide : 0 < 1) ((prime_spec _).mp h).1
      simp [a]
    simp [h]
  unfold ap count Band.count
  rw [lists]
  generalize domain x (inClass q r) = xs
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [List.length_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

def Majorizes (N T j : Nat) (b : Nat → Rat) :=
  ∀ q, 0 < q → q ≤ T → 0 ≤ b q ∧
    ∀ y, 2 ≤ y → y ≤ N → ∀ r, r < q → Nat.Coprime r q →
      ((↑(ap y q r):Rat) - main (offset j) j y q).abs ≤ b q

theorem below {N T j : Nat} {b : Nat → Rat} (h : Majorizes N T j b) :
    PrefixAdapter.raw N T (main (offset j) j) ≤ total (pos T) b := by
  apply Selberg.mono
  intro q hq
  obtain ⟨l,u⟩ := mem_pos.mp hq
  obtain ⟨z,w⟩ := h q l u
  apply top_le _ _ _ z
  intro y hy
  apply top_le _ _ _ z
  intro r hr
  by_cases d : y < 2
  · rw [PrefixAdapter.zero_count d,main,ite_eq_left d]
    rw [show ((↑(0:Nat):Rat)-0).abs = 0 by decide +kernel]
    exact z
  obtain ⟨r1,r2⟩ := List.mem_filter.mp hr
  have s := List.mem_range.mp r1
  rw [← exact_count y s]
  exact w y (by omega) (Nat.le_of_lt_succ (List.mem_range.mp hy)) r s (of_decide_eq_true r2)

def Envelope : Prop :=
  ∀ A : Nat, 0 < A → ∃ B C M : Nat, ∀ N ≥ M, 2 ≤ N →
    ∃ T : Nat, (∃ i, (↑N:Rat) < ↑((T+1)^2:Nat)*(IntegralLog.left N i)^B) ∧
      ∃ J, ∀ j ≥ J, ∃ b, Majorizes N T j b ∧
        (IntegralLog.left N j)^A * total (pos T) b ≤ ↑(C*N:Nat)

theorem source (p : Envelope) : PrefixAdapter.StandardMesh := by
  intro A a
  obtain ⟨B,C,M,h⟩ := p A a
  refine ⟨B,C,M,fun N n z => ?_⟩
  obtain ⟨T,c,J,v⟩ := h N n z
  refine ⟨T,fun j => main (offset j) j,c,fun _ _ _ _ _ _ => rfl,fun d => ⟨J,?_⟩⟩
  intro j k
  obtain ⟨b,r,t⟩ := v j k
  have l := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (below r)
    (Rat.pow_nonneg (CommonLog.positive N j))) t
  have u := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a:=d))
  grind

theorem rows (p : Envelope) {s : Nat} (ps : 0 < s)
    (A D : Nat) (C : Rat) (hc : 1 ≤ C) :
    ∃ N₀ : Nat, ∃ K : Rat, 0 < K ∧ ∀ (x : Point) (Q : Nat) (T : Table),
      N₀ ≤ floor x → Q^(2*s)*floor x ≤ (floor x)^s →
      moment Q (cost T) ≤ C*PrimeSaving.ell (floor x) D →
      Below (fun j => (PrimeSaving.ell (floor x) A*discrepancy x Q T j).abs)
        (fun _ => K*↑(floor x)) :=
  PrimeRows.transfer (PrefixAdapter.to_project (source p)) ps A D C hc

#print axioms exact_count
#print axioms below
#print axioms source
#print axioms rows
end Egyptian.PublicPrefix
