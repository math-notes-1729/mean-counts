import Finite

/-!
Finite radius enlargement for labelled point multisets.
The final result uses two periodic integer cell coordinates. The input list
is not required to be duplicate-free. Every pair of occurrences is counted.
-/

namespace Egyptian.CentrePairs

open Egyptian.Finite

variable {A : Type}

private def total (xs : List A) (f : A → Nat) := (xs.map f).sum

private theorem add_total (xs : List A) (f g : A → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  unfold total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem zero_sum (xs : List A) : (xs.map (fun _ => 0 : A → Nat)).sum = 0 := by
  induction xs <;> simp_all

private theorem swap (xs ys : List A) (f : A → A → Nat) :
    total xs (fun i => total ys (f i)) =
      total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => simp [total, zero_sum]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun i => total ys (f i)) =
      total ys (fun j => f x j + total xs (fun i => f i j))
    rw [add_total, ih]

def degree (xs : List A) (e : A → A → Bool) (i : A) : Nat :=
  (xs.map fun j => if e i j then 1 else 0).sum

def pairs (xs : List A) (e : A → A → Bool) : Nat :=
  (xs.map (degree xs e)).sum

theorem transpose (xs : List A) (e : A → A → Bool) :
    pairs xs e = pairs xs (fun i j => e j i) :=
  swap xs xs (fun i j => if e i j then 1 else 0)

private theorem deg_le {xs : List A} {e f : A → A → Bool} {i j : A}
    (h : ∀ k, e i k → f j k) : degree xs e i ≤ degree xs f j := by
  apply mono_sum
  intro k _
  by_cases a : e i k
  · simp [a, h k a]
  · simp [a]

private theorem split {xs : List A} {e f g : A → A → Bool}
    (h : ∀ i j, e i j → f i j ∨ g i j) :
    pairs xs e ≤ pairs xs f + pairs xs g := by
  change pairs xs e ≤ total xs (degree xs f) + total xs (degree xs g)
  rw [← add_total]
  apply mono_sum
  intro i _
  change degree xs e i ≤ total xs (fun j => if f i j then 1 else 0) +
    total xs (fun j => if g i j then 1 else 0)
  rw [← add_total]
  apply mono_sum
  intro j _
  by_cases a : e i j
  · rcases h i j a with b | b <;> simp [a,b]
  · simp [a]

/-- A tile may be directed. Its outgoing and incoming neighbours must
each be close to one another. Charge edges to a row or to a column. -/
theorem tile (xs : List A) (e s : A → A → Bool)
    (row : ∀ i j k, e i j → e i k → s j k)
    (col : ∀ i j k, e j i → e k i → s j k) :
    pairs xs e ≤ 2 * pairs xs s := by
  let t := fun i j => e j i
  let cheap := fun (f : A → A → Bool) i j =>
    decide (degree xs f i ≤ degree xs s i) && f i j
  have bound (f : A → A → Bool) : pairs xs (cheap f) ≤ pairs xs s := by
    apply mono_sum
    intro i _
    by_cases d : degree xs f i ≤ degree xs s i
    · exact Nat.le_trans (deg_le (fun k a => (Bool.and_eq_true_iff.mp a).2)) d
    · apply deg_le
      intro k a
      simp [cheap,d] at a
  rw [Nat.two_mul]
  refine Nat.le_trans (split (f := cheap e) (g := fun i j => cheap t j i) ?_)
    (Nat.add_le_add (bound e) ?_)
  · intro i j a
    by_cases d : degree xs e i ≤ degree xs s i
    · exact Or.inl (by simp [cheap, d, a])
    · have a₁ : degree xs t j ≤ degree xs s i :=
        deg_le (fun k b => col j i k a b)
      have a₂ : degree xs e i ≤ degree xs s j :=
        deg_le (fun k b => row i j k a b)
      have b : degree xs t j ≤ degree xs s j := by omega
      exact Or.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true b, a⟩)
  · rw [← transpose xs (cheap t)]
    exact bound t

theorem cover {I : Type} (xs : List A) (bins : List I)
    (f : I → A → A → Bool) (s : A → A → Bool)
    (row : ∀ z i j k, f z i j → f z i k → s j k)
    (col : ∀ z i j k, f z j i → f z k i → s j k)
    (b : A → A → Bool) (hb : ∀ i j, b i j → ∃ z ∈ bins, f z i j) :
    pairs xs b ≤ bins.length * (2 * pairs xs s) := by
  induction bins generalizing b with
  | nil =>
    have no : ∀ i j, b i j = false := by
      intro i j
      by_cases h : b i j
      · obtain ⟨_,a,_⟩ := hb i j h
        simp at a
      · simpa using h
    have emp : degree xs b = fun _ => 0 := by
      funext i
      simp [degree, no, zero_sum]
    simp [pairs, emp, zero_sum]
  | cons z zs ih =>
    let rest := fun i j => b i j && !(f z i j)
    have hr : ∀ i j, rest i j → ∃ t ∈ zs, f t i j := by
      intro i j h
      obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨t,c,e⟩ := hb i j a
      rcases List.mem_cons.mp c with rfl | c
      · simp [e] at d
      · exact ⟨t,c,e⟩
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine Nat.le_trans (split (f := f z) (g := rest) ?_)
      (Nat.add_le_add (tile xs _ _ (row z) (col z)) (ih rest hr))
    intro i j h
    by_cases a : f z i j
    · exact .inl a
    · exact .inr (by simp [rest,h,a])

private def bins (r : Nat) :=
  cross (List.range (2*r+1)) (fun _ => List.range (2*r+1))

private theorem bins_length (r : Nat) : (bins r).length = (2*r+1)^2 := by
  rw [bins, cross_sum]
  simp only [List.length_range]
  rw [List.map_const',List.sum_replicate_nat,List.length_range,Nat.pow_two]

private theorem dsub {n a b c : Int} (x : n ∣ a) (y : n ∣ b) (e : a - b = c) :
    n ∣ c := e ▸ Int.dvd_sub x y

variable {L : Type} [DecidableEq L]

/-- Periods are measured in cells. The label can include both the matrix
class and the column character. It need not specify a unique occurrence. -/
def offset (label : A → L) (x y : A → Int) (w h u v : Int) (i j : A) : Bool :=
  decide (label i = label j ∧ w ∣ x j - x i - u ∧ h ∣ y j - y i - v)

/-- Given a cover by wrapped offsets in [-r,r]^2, enlarge the close-pair
bound with no dependence on the periods or the number of labels. -/
theorem torus (xs : List A) (label : A → L) (x y : A → Int) (w h : Int)
    (r : Nat) (wide close : A → A → Bool)
    (within : ∀ i j, label i = label j → w ∣ x j - x i → h ∣ y j - y i → close i j)
    (reach : ∀ i j, wide i j → label i = label j ∧
      ∃ u v : Int, -(r : Int) ≤ u ∧ u ≤ r ∧ -(r : Int) ≤ v ∧ v ≤ r ∧
        w ∣ x j - x i - u ∧ h ∣ y j - y i - v) :
    pairs xs wide ≤ (2*r+1)^2 * (2 * pairs xs close) := by
  let f (z : Nat × Nat) := offset label x y w h ((z.1 : Int) - r) ((z.2 : Int) - r)
  rw [← bins_length]
  apply cover xs (bins r) f close
  · intro z i j k a b
    obtain ⟨ei, xi, yi⟩ := of_decide_eq_true a
    obtain ⟨ej, xj, yj⟩ := of_decide_eq_true b
    apply within j k (ei.symm.trans ej)
    · exact dsub xj xi (by omega)
    · exact dsub yj yi (by omega)
  · intro z i j k a b
    obtain ⟨ei, xi, yi⟩ := of_decide_eq_true a
    obtain ⟨ej, xj, yj⟩ := of_decide_eq_true b
    apply within j k (ei.trans ej.symm)
    · exact dsub xi xj (by omega)
    · exact dsub yi yj (by omega)
  · intro i j a
    obtain ⟨eq, u,v,h₁,h₂,h₃,h₄,dx,dy⟩ := reach i j a
    refine ⟨((u + r).toNat, (v + r).toNat), ?_, ?_⟩
    · simp only [bins, mem_cross, List.mem_range]
      omega
    · simp only [f, offset, decide_eq_true_eq]
      rw [show ((u + r).toNat : Int) - r = u by omega,
          show ((v + r).toNat : Int) - r = v by omega]
      exact ⟨eq,dx,dy⟩

/-- Test a displacement on a circle of period w*s, with radius r*s.
The modulus is taken after shifting the interval to start at zero. -/
def wrapped (w s : Int) (r : Nat) (a b : Int) : Bool :=
  decide ((b - a + r * s) % (w*s) ≤ r * s + r * s)

theorem wrapped_iff {w s a b : Int} (hw : 0 < w) (hs : 0 < s) (r : Nat) :
    wrapped w s r a b ↔
      ∃ k : Int, -(r * s) ≤ b - a - w*k*s ∧ b - a - w*k*s ≤ r * s := by
  have hp := Int.mul_pos hw hs
  simp only [wrapped,decide_eq_true_eq]
  let z := b - a + r * s
  constructor
  · intro h
    refine ⟨z / (w*s), ?_⟩
    rw [Int.mul_comm w (z / (w*s)), Int.mul_assoc]
    have h₁ := Int.ediv_mul_add_emod z (w*s)
    have h₂ := Int.emod_nonneg z (show w*s ≠ 0 by omega)
    dsimp [z] at *
    omega
  · rintro ⟨k,hl,hu⟩
    rw [Int.mul_comm w k, Int.mul_assoc] at hl hu
    change z % (w*s) ≤ _
    rw [← Int.sub_mul_emod_self_right z k (w*s)]
    by_cases h : z - k*(w*s) < w*s
    · rw [Int.emod_eq_of_lt (by dsimp [z]; omega) h]
      dsimp [z]
      omega
    · have ht := Int.emod_lt_of_pos (z - k*(w*s)) hp
      dsimp [z] at *
      omega

private theorem same {w s a b : Int} (hw : 0 < w) (hs : 0 < s)
    (h : w ∣ b/s - a/s) : wrapped w s 1 a b := by
  obtain ⟨k,hk⟩ := h
  apply (wrapped_iff hw hs 1).mpr
  refine ⟨k, ?_⟩
  rw [← hk, Int.sub_mul, Int.natCast_one, Int.one_mul]
  have h₁ := Int.ediv_mul_add_emod a s
  have h₂ := Int.ediv_mul_add_emod b s
  have h₃ := Int.emod_nonneg a (show s ≠ 0 by omega)
  have h₄ := Int.emod_nonneg b (show s ≠ 0 by omega)
  have h₅ := Int.emod_lt_of_pos a hs
  have h₆ := Int.emod_lt_of_pos b hs
  omega

private theorem steps {w s a b : Int} (hw : 0 < w) (hs : 0 < s) {r : Nat}
    (h : wrapped w s r a b) :
    ∃ u : Int, -(r : Int) ≤ u ∧ u ≤ r ∧ w ∣ b/s - a/s - u := by
  obtain ⟨k,hl,hu⟩ := (wrapped_iff hw hs r).mp h
  let u := b/s - a/s - w*k
  have h₁ := Int.ediv_mul_add_emod a s
  have h₂ := Int.ediv_mul_add_emod b s
  have h₃ := Int.emod_nonneg a (show s ≠ 0 by omega)
  have h₄ := Int.emod_nonneg b (show s ≠ 0 by omega)
  have h₅ := Int.emod_lt_of_pos a hs
  have h₆ := Int.emod_lt_of_pos b hs
  have h₇ : u*s = b/s*s - a/s*s - w*k*s := by
    simp only [u, Int.sub_mul]
  have h₈ : -(r : Int) - 1 < u := by
    apply (Int.mul_lt_mul_right hs).mp
    rw [Int.sub_mul, Int.neg_mul, Int.one_mul]
    omega
  have h₉ : u < (r : Int) + 1 := by
    apply (Int.mul_lt_mul_right hs).mp
    rw [Int.add_mul, Int.one_mul]
    omega
  exact ⟨u, by omega, by omega, k, by dsimp [u]; omega⟩

def box (label : A → L) (x y : A → Int) (w h s t : Int) (r : Nat) (i j : A) : Bool :=
  decide (label i = label j) && wrapped w s r (x i) (x j) && wrapped h t r (y i) (y j)

/-- Exact integer torus estimate. The periods are w*s and h*t. The half
widths r*s and r*t may exceed either period. For rational points a/q,b/q
on the unit torus one may use coordinates w*a,h*b and s=t=q. -/
theorem enlarge (xs : List A) (label : A → L) (x y : A → Int)
    {w h s t : Int} (hw : 0 < w) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (r : Nat) :
    pairs xs (box label x y w h s t r) ≤
      (2*r+1)^2 * (2 * pairs xs (box label x y w h s t 1)) := by
  apply torus xs label (fun i => x i / s) (fun i => y i / t) w h r
  · intro i j eq dx dy
    simp only [box, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨⟨eq,same hw hs dx⟩,same hh ht dy⟩
  · intro i j e
    simp only [box, Bool.and_eq_true_iff, decide_eq_true_eq] at e
    obtain ⟨u,lu,ru,du⟩ := steps hw hs e.1.2
    obtain ⟨v,lv,rv,dv⟩ := steps hh ht e.2
    exact ⟨e.1.1,u,v,lu,ru,lv,rv,du,dv⟩

/-- Least nonnegative distance between two positions on a circle. -/
def gap (p a b : Int) := min ((b - a) % p) (p - (b - a) % p)

theorem gap_nonneg {p : Int} (hp : 0 < p) (a b : Int) : 0 ≤ gap p a b := by
  have ha := Int.emod_nonneg (b - a) (show p ≠ 0 by omega)
  have hb := Int.emod_lt_of_pos (b - a) hp
  unfold gap
  omega

theorem gap_le {w s a b : Int} (hw : 0 < w) (hs : 0 < s) (r : Nat) :
    gap (w*s) a b ≤ r * s ↔ wrapped w s r a b := by
  rw [wrapped_iff hw hs r]
  let p := w*s
  let q := (b-a)/p
  have hp : 0 < p := Int.mul_pos hw hs
  have hl := Int.emod_nonneg (b-a) (show p ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos (b-a) hp
  have eq : q*p + (b-a)%p = b-a := Int.ediv_mul_add_emod (b-a) p
  change min ((b-a)%p) (p-(b-a)%p) ≤ _ ↔ _
  constructor
  · intro h
    by_cases e : (b-a)%p ≤ r*s
    · refine ⟨q, ?_⟩
      rw [Int.mul_comm w q, Int.mul_assoc]
      change -(r*s) ≤ b-a-q*p ∧ b-a-q*p ≤ r*s
      omega
    · refine ⟨q+1, ?_⟩
      rw [Int.mul_comm w (q+1), Int.mul_assoc]
      change -(r*s) ≤ b-a-(q+1)*p ∧ b-a-(q+1)*p ≤ r*s
      rw [Int.add_mul, Int.one_mul]
      omega
  · rintro ⟨k,e,f⟩
    rw [Int.mul_comm w k, Int.mul_assoc] at e f
    change -(r*s) ≤ b-a-k*p at e
    change b-a-k*p ≤ r*s at f
    by_cases cmp : k ≤ q
    · have t := Int.mul_le_mul_of_nonneg_right cmp (show 0 ≤ p by omega)
      omega
    · have t := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ k by omega) (show 0 ≤ p by omega)
      rw [Int.add_mul,Int.one_mul] at t
      omega

/-- The two integer weights and the squared radius may have a common
denominator cleared. The periods here are full coordinate periods. -/
def disk (label : A → L) (x y : A → Int) (p q a b radiusSq : Int) (i j : A) : Bool :=
  let u := gap p (x i) (x j)
  let v := gap q (y i) (y j)
  decide (label i = label j ∧ a*(u*u) + b*(v*v) ≤ radiusSq)

theorem pairs_mono {e f : A → A → Bool} (xs : List A)
    (h : ∀ i j, e i j → f i j) : pairs xs e ≤ pairs xs f :=
  mono_sum (fun i _ => deg_le (h i))

private theorem force_side {a x y : Int} (ha : 0 < a) (hy : 0 ≤ y)
    (h : a*(x*x) ≤ a*(y*y)) : x ≤ y := by
  by_cases e : x ≤ y
  · exact e
  · have h₁ := Int.mul_le_mul_of_nonneg_right (show y ≤ x by omega) hy
    have h₂ := Int.mul_lt_mul_of_pos_left (show y < x by omega) (show 0 < x by omega)
    have h₃ := Int.mul_lt_mul_of_pos_left (show y*y < x*x by omega) ha
    omega

/-- An inner disk contains the unit box. The larger disk lies inside the
r-fold box. No assumption on the distribution or distinctness of points. -/
theorem enlargeDisk (xs : List A) (label : A → L) (x y : A → Int)
    {w h s t a b : Int} (hw : 0 < w) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (r : Nat) (c2 R2 : Int)
    (inner : a*(s*s) + b*(t*t) ≤ c2)
    (outerX : R2 ≤ a*((r*s)*(r*s))) (outerY : R2 ≤ b*((r*t)*(r*t))) :
    pairs xs (disk label x y (w*s) (h*t) a b R2) ≤
      (2*r+1)^2 * (2 * pairs xs (disk label x y (w*s) (h*t) a b c2)) := by
  refine Nat.le_trans (pairs_mono xs ?_) (Nat.le_trans
    (enlarge xs label x y hw hh hs ht r)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pairs_mono xs ?_))))
  · intro i j e
    simp only [disk, decide_eq_true_eq] at e
    simp only [box, Bool.and_eq_true_iff, decide_eq_true_eq, ← gap_le hw hs, ← gap_le hh ht]
    have u := gap_nonneg (Int.mul_pos hw hs) (x i) (x j)
    have v := gap_nonneg (Int.mul_pos hh ht) (y i) (y j)
    have ux := Int.mul_nonneg (show 0 ≤ a by omega) (Int.mul_nonneg u u)
    have vy := Int.mul_nonneg (show 0 ≤ b by omega) (Int.mul_nonneg v v)
    refine ⟨⟨e.1, force_side ha (Int.mul_nonneg (Int.natCast_nonneg r)
      (show 0 ≤ s by omega)) ?_⟩, force_side hb (Int.mul_nonneg (Int.natCast_nonneg r)
      (show 0 ≤ t by omega)) ?_⟩ <;> omega
  · intro i j e
    simp only [box, Bool.and_eq_true_iff, decide_eq_true_eq, ← gap_le hw hs,
      ← gap_le hh ht, Int.natCast_one, Int.one_mul] at e
    simp only [disk, decide_eq_true_eq]
    have u := gap_nonneg (Int.mul_pos hw hs) (x i) (x j)
    have v := gap_nonneg (Int.mul_pos hh ht) (y i) (y j)
    have ux := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul e.1.2 e.1.2 u (show 0 ≤ s by omega)) (show 0 ≤ a by omega)
    have vy := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul e.2 e.2 v (show 0 ≤ t by omega)) (show 0 ≤ b by omega)
    exact ⟨e.1.1, by omega⟩

/-- For fractions with common denominator q, allow different numbers
of cells on the two axes. The integer r is measured in cells. -/
theorem rationalDisks (xs : List A) (label : A → L) (x y : A → Int)
    {w h q : Int} (hw : 0 < w) (hh : 0 < h) (hq : 0 < q) (r : Nat) :
    let d := disk label (fun i => w * x i) (fun i => h * y i) (w*q) (h*q) 1 1
    pairs xs (d ((r*q)*(r*q))) ≤ (2*r+1)^2 * (2 * pairs xs (d (2*(q*q)))) := by
  apply enlargeDisk xs label _ _ hw hh hq hq (by decide) (by decide) r
  · rw [Int.one_mul]
    omega
  · rw [Int.one_mul]
    omega
  · rw [Int.one_mul]
    omega

-- Wrapped y-positions 29/30 and 1/30 from the finite controls, with one
-- repeated occurrence. Squared distance is compared after clearing 30^2.
example : pairs [29,1,29] (disk (fun _ => ()) (fun _ => 4) id
    30 30 1024 1024 8100) = 9 := by decide

example : pairs [29,1,29] (disk (fun _ => ()) (fun _ => 16) id
    30 30 256 4096 8100) = 5 := by decide

example : pairs [29,1,29] (disk id (fun _ => 4) id
    30 30 1024 1024 8100) = 5 := by decide

#print axioms tile
#print axioms cover
#print axioms torus
#print axioms wrapped_iff
#print axioms enlarge
#print axioms gap_le
#print axioms enlargeDisk
#print axioms rationalDisks

end Egyptian.CentrePairs
