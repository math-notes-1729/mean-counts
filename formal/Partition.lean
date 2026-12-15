import Dyadic

/-! An actual disjoint partition of the Type I prime keys, including
explicit space for the two possible overflow scales. Logarithms in
this file are floors in base two. -/
namespace Egyptian.Partition
open Egyptian.Finite Egyptian.Boxes Egyptian.Dyadic
set_option maxHeartbeats 1000000

def select (xs : List Key) (idx : Key → Nat) (i : Nat) :=
  xs.filter fun k => decide (idx k = i)
def bucket (xs : List Key) (idx : Key → Nat) (i : Nat) := (select xs idx i).length

theorem cut (xs : List Key) (test : Key → Bool) :
    xs.length = (xs.filter test).length + (xs.filter fun k => !(test k)).length := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases h : test k <;> simp [h] <;> omega

theorem partial_count (xs : List Key) (idx : Key → Nat) (N : Nat) :
    total (bucket xs idx) N = (xs.filter fun k => decide (idx k < N)).length := by
  induction N with
  | zero =>
    simp [total]
    induction xs with
    | nil => rfl
    | cons k xs h => simp [← h]
  | succ n ih =>
    rw [step,ih,bucket,select]
    clear ih
    induction xs with
    | nil => rfl
    | cons x l h =>
      rcases Nat.lt_trichotomy (idx x) n with a|a|a
      · have b : idx x ≠ n := by omega
        have c : idx x < n+1 := by omega
        simp [a,b,c]; omega
      · simp [a]; omega
      · have b : idx x ≠ n := by omega
        have c : ¬idx x < n+1 := by omega
        have d : ¬idx x < n := by omega
        simp [b,c,d]; omega

theorem full_count (xs : List Key) (idx : Key → Nat) (N : Nat)
    (h : ∀ k ∈ xs, idx k < N) : total (bucket xs idx) N = xs.length := by
  rw [partial_count,List.filter_eq_self.mpr (fun k hk => decide_eq_true (h k hk))]

theorem congr_total {f g : Nat → Nat} {N : Nat} (eq : ∀ i < N, f i = g i) :
    total f N = total g N := by
  unfold total
  rw [List.map_inj_left.mpr (fun i hi => eq i (List.mem_range.mp hi))]

def a (k : Key) := k.1.log2
def d (k : Key) := k.2.1.log2
def j (k : Key) := k.2.2.2.log2
def t (k : Key) := (min k.2.2.1 (cofactor k)).log2
def dist (k : Key) := if t k < max (a k) (d k) then max (a k) (d k) - t k
  else (2*a k + d k - 2*t k)/2

/-- Exceptional ranges with harmless enlarged numerical cutoffs. -/
def trim (X : Nat) (k : Key) := decide
  (min (a k) (d k) * (L (L X))^10 < 1024 * L X ∨
   (max (a k) (d k) ≤ t k ∧ (dist k)^3 ≤ 8*L X))
def far (k : Key) := decide (16*(j k+1) < dist k)
def cap (X r : Nat) := min r X.log2

def sample (X : Nat) := (keys 1 X (half X)).filter fun k => !(edge k)
def main (X : Nat) := (sample X).filter fun k => !(trim X k)
def rowA (X i : Nat) := select (main X) (fun k => cap X (a k)) i
def nearKeys (X i : Nat) := (rowA X i).filter fun k => !(far k)
def farKeys (X i : Nat) := (rowA X i).filter far
def shell (X i s : Nat) := select (farKeys X i) (fun k => cap X (dist k)) s

def costs (X : Nat) : Costs X where
  exceptional := ((sample X).filter (trim X)).length
  near i := bucket (nearKeys X i) (fun k => cap X (j k))
  far i s := bucket (shell X i s) (fun k => cap X (j k))

theorem cap_lt (X r : Nat) : cap X r < L X := by unfold cap L; omega
theorem shell_room {X i s : Nat} {k : Key} (h : k ∈ shell X i s) : cap X (j k) < s+1 := by
  obtain ⟨h1,h2⟩ := List.mem_filter.mp h
  have f : 16*(j k+1) < dist k := of_decide_eq_true (List.mem_filter.mp h1).2
  have eq : cap X (dist k) = s := of_decide_eq_true h2
  unfold cap at *
  omega

theorem row_size (X i : Nat) :
    total ((costs X).near i) (L X) +
      total (fun s => total ((costs X).far i s) (s+1)) (L X) = (rowA X i).length := by
  have near : total ((costs X).near i) (L X) = (nearKeys X i).length :=
    full_count _ _ _ fun _ _ => cap_lt _ _
  have farE : total (fun s => total ((costs X).far i s) (s+1)) (L X) =
      (farKeys X i).length := by
    apply Eq.trans _ (full_count (farKeys X i) (fun k => cap X (dist k)) (L X)
      (fun _ _ => cap_lt _ _))
    apply congr_total
    intro s _
    exact full_count (shell X i s) _ _ (fun _ hk => shell_room hk)
  rw [near,farE,Nat.add_comm]
  exact (cut _ far).symm

theorem partition (X : Nat) :
    band X = (costs X).exceptional + total (fun i =>
      total ((costs X).near i) (L X) +
      total (fun s => total ((costs X).far i s) (s+1)) (L X)) (L X) := by
  have e := congr_total (N := L X) (fun i _ => row_size X i)
  rw [e]
  have q : total (fun i => (rowA X i).length) (L X) = (main X).length :=
    full_count _ _ _ (fun _ _ => cap_lt _ _)
  rw [q]
  exact cut (sample X) (trim X)

private theorem bit_bound {n X : Nat} (hn : 0 < n) (le : n ≤ 4*X) :
    n.log2 ≤ X.log2 + 2 := by
  have h : X ≠ 0 := by omega
  have top := (Nat.log2_lt (k := X.log2+1) h).mp (Nat.lt_succ_self _)
  have b : n < 2^((X.log2+1)+2) := by rw [Nat.pow_add]; omega
  have := (Nat.log2_lt (by omega : n ≠ 0)).mpr b
  omega

theorem bounded_loss {X : Nat} {k : Key} (hk : k ∈ sample X) :
    a k ≤ cap X (a k)+2 ∧ j k ≤ cap X (j k)+2 ∧ dist k ≤ cap X (dist k)+2 := by
  have inG := (List.mem_filter.mp (List.mem_filter.mp hk).1).1
  rcases k with ⟨u,v,f,w⟩
  simp only [grid,mem_cross,mem_pos] at inG
  have au := bit_bound inG.1.1 inG.1.2
  have dv := bit_bound inG.2.1.1 (Nat.le_trans inG.2.1.2 (Nat.div_le_self _ _))
  have jw := bit_bound inG.2.2.2.1 (Nat.le_trans inG.2.2.2.2 (Nat.div_le_self _ _))
  unfold cap dist
  refine ⟨by simp only [a]; omega,by simp only [j]; omega,?_⟩
  split <;> simp only [a,d] at * <;> omega

/-- Explicit remaining arithmetic questions, evaluated on the actual
finite partition. The terminal summation requires no covering premise. -/
def BoxBounds (C X : Nat) :=
  let N := L X
  let b := costs X
  b.exceptional ≤ C * mass X ∧
  (∀ i < N, ∀ r < N, (r+1)*(b.near i r*b.near i r) ≤ (C*X)*(C*X)*N) ∧
  (∀ i < N, ∀ s < N, ∀ r < s+1, (s+1)*b.far i s r ≤ C*X)

theorem from_actual_boxes {C : Nat} (h : ∀ X : Nat, 0 < X → BoxBounds C X)
    (X : Nat) (choose : Nat → Nat) (hc : ∀ p ∈ domain X prime, 0 < choose p) :
    primeSum X choose ≤ 2*(8*C+4)*mass X :=
  order_from_boxes (C := C) (fun x hx => ⟨costs x,Nat.le_of_eq (partition x),h x hx⟩) X choose hc

-- Here the true a exponent is 2 but the last storage cell is 1.
example : valid 1 (4,1,1,1) ∧ num (4,1,1,1) = 3 ∧
    a (4,1,1,1) = 2 ∧ cap 3 (a (4,1,1,1)) = 1 := by decide +kernel

#print axioms partition
#print axioms bounded_loss
#print axioms from_actual_boxes
end Egyptian.Partition
