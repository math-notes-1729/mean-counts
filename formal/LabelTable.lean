import LabelLift

/-! Section 9, lines 1943–2000. Lists retain repeated rows with either sign.
    For a fixed label and (h,d₁), all choices of point indicators share a budget.
    Empty blocks encode incompatible combinations. -/
namespace Egyptian.LabelTable
open Egyptian.Finite Egyptian.FirstBases Egyptian.BlockDivisors
open Egyptian.PrimeRows Egyptian.PrimeWeighted Egyptian.LabelLift
open Egyptian.PrimeSaving (ell)
open Egyptian.LiPoint (Point floor)
open Egyptian.PrimeLimit (Below)
open Egyptian.PrimeTransfer (total)
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Triple := Nat × Nat × Nat
def product (u : Nat) (x : Triple) : Nat := u*x.1*x.2.1*x.2.2
def valid (u z : Nat) (l : List Triple) :=
  l.Nodup ∧ ∀ x ∈ l, product u x = z

theorem triples {u z : Nat} {l : List Triple} (pz : 0 < z)
    (v : valid u z l) : l.length ≤ tau z^2 := by
  let f := fun x : Triple => (x.1,x.2.1)
  have nd : (l.map f).Nodup := by
    apply ndmap v.1
    rintro ⟨a,c,d⟩ hx ⟨a',c',d'⟩ hy eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have e : u*a*c*d = z := v.2 _ hx
    have g : u*a*c*d' = z := v.2 _ hy
    have p : 0 < u*a*c := Nat.pos_of_dvd_of_pos (show u*a*c ∣ z from ⟨d,e.symm⟩) pz
    rw [Nat.eq_of_mul_eq_mul_left p (e.trans g.symm)]
  let grid := fun xs : List Nat => xs.flatMap (fun a => (dvs z).map (fun c => (a,c)))
  have len (xs : List Nat) : (grid xs).length = xs.length * (dvs z).length := by
    induction xs with
    | nil => simp [grid]
    | cons a xs ih =>
      unfold grid at *
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_map,ih,
        Nat.succ_mul,Nat.add_comm]
  have sub : l.map f ⊆ grid (dvs z) := by
    intro y hy
    obtain ⟨⟨a,c,d⟩,h,rfl⟩ := List.mem_map.mp hy
    have e : u*a*c*d = z := v.2 _ h
    have ha : a ∣ z := by
      rw [← e]
      exact ⟨u*c*d, by grind⟩
    have hc : c ∣ z := by
      rw [← e]
      exact ⟨u*a*d, by grind⟩
    exact List.mem_flatMap.mpr ⟨a,(dv pz).mpr ha,List.mem_map.mpr ⟨c,(dv pz).mpr hc,rfl⟩⟩
  have h := nd.length_le_of_subset sub
  rw [List.length_map,len] at h
  rw [Nat.pow_two]
  exact h

variable {ι : Type}
def count (l : Nat → List ι) (M : Nat) := (l M).length

/-- Lines (ii) and (v), for any selection of distinct labels with product M. -/
theorem ordinary {u Q N : Nat} {l : Nat → List Triple}
    (q : Q^2 ≤ N) (h : ∀ M ∈ pos Q, valid u M (l M)) (j : Nat) :
    base Q j (count l) ≤ ell N (2^(2+2+j)) := by
  exact direct (m:=count l) (r:=2) j q (fun M hM => triples (mem_pos.mp hM).1 (h M hM))

/-- Line (vi). The label list may be restricted by any further conditions. -/
theorem minus_one {u Q N : Nat} {l : Nat → List Triple}
    (p : 4 ≤ N) (q : Q^2 ≤ N) (h : ∀ M ∈ pos Q, valid u (M+1) (l M)) (j : Nat) :
    base Q j (count l) ≤ 3 * ell N (max (2^8) (2^(j+j))) := by
  exact shifted (m:=count l) (r:=2) j p q (fun M hM => triples (Nat.succ_pos M) (h M hM))

def mass (l : List Row) := (l.map fun t => t.2.abs).sum

theorem bound (xs : List ι) (g : ι → List Row) (u : ι → Nat) (R : Rat)
    (h : ∀ a ∈ xs, mass (g a) ≤ ↑(u a)*R) :
    mass (xs.flatMap g) ≤ ↑((xs.map u).sum)*R := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have v := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have z := h a (by simp)
    unfold mass at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      Rat.natCast_add,Rat.add_mul]
    exact Rat.le_trans (Rat.add_le_add_right.mpr z) (Rat.add_le_add_left.mpr v)

theorem copies (xs : List ι) (g : ι → List Row) (R : Rat)
    (h : ∀ a ∈ xs, mass (g a) ≤ R) :
    mass (xs.flatMap g) ≤ ↑xs.length*R := by
  have t : (xs.map (fun _ => 1 : ι → Nat)).sum = xs.length := by
    clear h
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
  rw [← t]
  exact bound xs g (fun _ => 1) R (fun a ha => by simpa using h a ha)

abbrev Blocks (α : Type) := Nat → Nat → α → Nat → Nat → List Row

def table (l : Nat → List ι) (F : Blocks ι) : Table := fun k =>
  (dvs k).flatMap fun M =>
    (l M).flatMap fun x =>
      (dvs k).flatMap fun h =>
        (dvs k).flatMap fun d => F k M x h d

def budget (l : Nat → List ι) (F : Blocks ι) (Q : Nat) (R : Rat) :=
  ∀ k ∈ pos Q, ∀ M ∈ dvs k, ∀ x ∈ l M, ∀ h ∈ dvs k, ∀ d ∈ dvs k,
    mass (F k M x h d) ≤ R

theorem aggregate {Q : Nat} {l : Nat → List ι} {F : Blocks ι} {R : Rat}
    (t : budget l F Q R) (k : Nat) (hk : k ∈ pos Q) :
    cost (table l F) k ≤ R * ↑(cap (count l) k) := by
  let v := (↑(tau k):Rat) * (↑(tau k) * R)
  have e : R * ↑(cap (count l) k) = ↑(mult (count l) k) * v := by
    unfold cap v
    rw [Nat.pow_two,Rat.natCast_mul,Rat.natCast_mul]
    grind
  rw [e]
  unfold cost table
  apply bound (dvs k) _ (count l) v
  intro M hM
  apply copies (l M)
  intro x hx
  apply copies (dvs k)
  intro h hh
  apply copies (dvs k)
  exact t k hk M hM x hx h hh

theorem moment_of_blocks {N Q b d : Nat} {l : Nat → List ι} {F : Blocks ι} {c e : Rat}
    (range : Q^2 ≤ N) (source : base Q 5 (count l) ≤ e * ell N d)
    (t : budget l F Q (c * ell N b)) :
    moment Q (cost (table l F)) ≤ c*c*e * ell N (b+b+d+32) :=
  polynomial range source (aggregate t)

/-- The common upper bound for (ii), (v), (vi) costs no analytic input. -/
def family (u Q : Nat) (l : Nat → List Triple) :=
  (∀ M ∈ pos Q, valid u M (l M)) ∨ (∀ M ∈ pos Q, valid u (M+1) (l M))

theorem source {N Q u : Nat} {l : Nat → List Triple}
    (p : 4 ≤ N) (q : Q^2 ≤ N) (h : family u Q l) :
    base Q 5 (count l) ≤ 3 * ell N 1024 := by
  rcases h with h|h
  · have a := ordinary q h 5
    have b := mono_ell N (by decide : 2^(2+2+5) ≤ 1024)
    have n : 0 ≤ ell N 1024 := Rat.natCast_nonneg
    exact Rat.le_trans a (Rat.le_trans b (by grind))
  exact minus_one p q h 5

theorem three_moments {N Q b u : Nat} {l : Nat → List Triple} {F : Blocks Triple} {c : Rat}
    (p : 4 ≤ N) (q : Q^2 ≤ N) (h : family u Q l)
    (t : budget l F Q (c * ell N b)) :
    moment Q (cost (table l F)) ≤ c*c*3 * ell N (b+b+1024+32) :=
  moment_of_blocks q (source p q h) t

theorem three_transfer (input : PublicPrefix.Envelope) {s : Nat} (ps : 0 < s)
    (A b : Nat) (c : Rat) (hc : 1 ≤ c*c*3) :
    ∃ N₀ : Nat, ∃ K : Rat, 0 < K ∧ ∀ (x : Point) (Q u : Nat)
        (l : Nat → List Triple) (F : Blocks Triple),
      N₀ ≤ floor x → Q^(2*s)*floor x ≤ (floor x)^s → family u Q l →
      budget l F Q (c * ell (floor x) b) →
      Below (fun j => (ell (floor x) A*discrepancy x Q (table l F) j).abs)
        (fun _ => K*↑(floor x)) ∧
      (ell (floor x) A * total (pos Q) (cost (table l F))).abs ≤ c*c*3 * ↑(floor x) := by
  obtain ⟨n,K,p,h⟩ :=
    LabelLift.transfer (PrefixAdapter.to_project (PublicPrefix.source input)) ps A b 1024 c 3 hc
  refine ⟨n+4,K,p,fun x Q u l F hn r g t => ?_⟩
  have z := LogSaving.reflect ps (show (Q^2)^s ≤ (floor x)^s by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < floor x)) r)
  exact h x Q (table l F) (count l) (by omega) r (source (by omega) z g) (aggregate t)


/-- The first moment appearing in the h-tail and in Section 7. -/
def first (Q j : Nat) (l : Nat → List ι) :=
  total (pos Q) fun M => (↑(count l M):Rat) * BalancedPacket.weight j M

theorem first_le (Q j : Nat) (l : Nat → List ι) :
    first Q j l ≤ base Q j (count l) := by
  apply Selberg.mono
  intro M hM
  apply Rat.mul_le_mul_of_nonneg_right _ (BalancedPacket.weight_nn j (mem_pos.mp hM).1)
  apply Rat.natCast_le_natCast.mpr
  by_cases z : count l M = 0
  · rw [z,Nat.zero_mul]
    exact Nat.le_refl _
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)

theorem first_three {N Q u : Nat} {l : Nat → List Triple}
    (p : 4 ≤ N) (q : Q^2 ≤ N) (h : family u Q l) :
    first Q 2 l ≤ 3 * ell N 256 := by
  apply Rat.le_trans (first_le Q 2 l)
  rcases h with h|h
  · have a := ordinary q h 2
    have b := mono_ell N (by decide : 2^(2+2+2) ≤ 256)
    have n : 0 ≤ ell N 256 := Rat.natCast_nonneg
    exact Rat.le_trans a (Rat.le_trans b (by grind))
  exact minus_one p q h 2

#print axioms triples
#print axioms ordinary
#print axioms minus_one
#print axioms bound
#print axioms copies
#print axioms aggregate
#print axioms moment_of_blocks
#print axioms source
#print axioms three_moments
#print axioms three_transfer
#print axioms first_le
#print axioms first_three
end Egyptian.LabelTable
