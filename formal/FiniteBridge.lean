import FiniteGap
import FiniteSample
import FiniteFibre

/-! Bridges between the rational torus, grid counts, and labelled claims. -/
namespace Egyptian.FiniteBridge
open Egyptian.FiniteGap Egyptian.FiniteSample Egyptian.FiniteFibre

def sample (m : Nat) (u : V) : V := (u.1*m,u.2*m)

def onGrid (Q : Nat) (u : V) := 0 ≤ u.1 ∧ u.1 < Q ∧ 0 ≤ u.2 ∧ u.2 < Q

variable {m Q a b k C r l D N₁ N₂ : Nat}

theorem inscribed (g u : V) (hm : 0 < m) (hq : 0 < Q) (ax : a ≤ r)
    (by' : k*b ≤ r) (mem : u ∈ rect g.1 g.2 a b m Q) :
    onGrid Q u ∧ Near k (Q*m) r g (sample m u) := by
  obtain ⟨⟨p₁,h₁,i,dx⟩,⟨p₂,h₂,j,dy⟩⟩ := (rect_mem g.1 g.2 u.1 u.2 a b hm hq).mp mem
  let v : V := (g.1-i*(Q*m : Nat),g.2-j*(Q*m : Nat))
  refine ⟨⟨p₁,h₁,p₂,h₂⟩,v,⟨(-i,-j),?_⟩,?_⟩
  · apply Prod.ext <;> simp only [v,sub,times] <;> grind
  · have eq : sub v (sample m u) =
        (-(u.1*m-g.1+i*(Q*m : Nat)), -(u.2*m-g.2+j*(Q*m : Nat))) := by
      apply Prod.ext <;> simp only [v,sub,sample] <;> omega
    rw [eq]
    simp only [size,Int.natAbs_neg]
    exact Nat.max_le.mpr ⟨Nat.le_trans dx ax,Nat.le_trans (Nat.mul_le_mul_left _ dy) by'⟩

/-- Each target pair has many distinct sample indices. Both translated
phase windows hold throughout the first rectangle. The arithmetic gap
is simultaneous for every small denominator and every numerator. -/
theorem support {M M' : Mat} {g g' z z' : V}
    (bm : Bounds k C M) (bm' : Bounds k C M') (hm : 0 < m) (hq : 0 < Q)
    (ha : m ≤ a) (hb : m ≤ b) (ax : a ≤ r) (by' : k*b ≤ r)
    (xroom : 2*a < Q*m) (yroom : 2*b < Q*m)
    (cg : Centre l (Q*m) M g z) (cg' : Centre l (Q*m) M' g' z')
    (label : Same l z' z) (pair : Near k (Q*m) r g' g)
    (high : High l (Q*m) D g) (aspect : N₁ ≤ k*N₂)
    (space : 20*N₂*C*(r+r) ≤ Q*m) (gapRoom : 4*C*(l*D)*r ≤ Q*m) :
    let ps := rect g.1 g.2 a b m Q
    ps.Nodup ∧ a*b ≤ ps.length*m^2 ∧
    ∀ u ∈ ps, onGrid Q u ∧ Near k (Q*m) r g (sample m u) ∧
      Window M l (Q*m) N₁ N₂ (sample m u) z ∧
      Window M' l (Q*m) N₁ N₂ (sample m u) z ∧
      ∀ h, 0 < h → h ≤ D → ∀ j : V,
        Q*m ≤ 4*C*size k (sub (times (l*h) (sample m u)) (times (Q*m) j)) := by
  obtain ⟨nd,num⟩ := grid_lower g.1 g.2 hm ha hb xroom yroom
  refine ⟨nd,num,?_⟩
  intro u hu
  obtain ⟨grid,ball⟩ := inscribed g u hm hq ax by' hu
  obtain ⟨first,second⟩ := both bm bm' cg cg' label ball pair aspect space
  exact ⟨grid,ball,first,second,fun _ hp hd j => sample_gap bm cg high ball hp hd gapRoom j⟩

/-- Rectangular count for signed relative differences. The indices
X,Y bound the two difference numerators on the l*lcm(h,k) grid. -/
theorem overlap {h : Nat} (pl : 0 < l) (ph : 0 < h) (pk : 0 < k) (X Y : Nat) :
    ∃ f : List (ShortColumns.Col × ShortColumns.Col), f.Nodup ∧
      f.length ≤ (l * Nat.gcd h k)^2 * (2*X+1) * (2*Y+1) ∧
      0 < l * Nat.lcm h k ∧
      ∀ u v, (u,v) ∈ f ↔
        (∃ t : Int, t.natAbs ≤ X ∧ Diff l h k t u) ∧
        (∃ t : Int, t.natAbs ≤ Y ∧ Diff l h k t v) := by
  obtain ⟨f,nd,len,pos,mem⟩ := rectangle pl ph pk (line 0 X 1) (line 0 Y 1)
    (line_nd ..) (line_nd ..)
  refine ⟨f,nd,?_,pos,?_⟩
  · have x := (line_count 0 X (m:=1) (by decide)).2
    have y := (line_count 0 Y (m:=1) (by decide)).2
    rw [Nat.mul_one] at x y
    rw [len]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ x) y
  · intro u v
    rw [mem]
    simp only [line_spec _ _ _ (show 0 < 1 by decide),Int.natCast_one,
      Int.mul_one,Int.sub_zero]

/-- A pair has two actual matrices, two lifted centres and their integer
witnesses. The key of a term in the positive square only keeps the two
matrices, the common character and the sample index. -/
structure Hit where
  M : Mat
  N : Mat
  g : V
  h : V
  z : V
  t : V

def res (l : Nat) (x : V) : V := (x.1 % l, x.2 % l)

theorem res_iff {u v : V} : res l u = res l v ↔ Same l u v := by
  simp only [res,Prod.mk.injEq,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero,Same,sub,times]
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨(i,j),hi,hj⟩
  · rintro ⟨⟨i,j⟩,hi,hj⟩
    exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩

def matClass (l : Nat) (M : Mat) : Int × Int × Int := (M.a % l,M.b % l,M.c % l)

structure Valid (l q k C D r : Nat) (x : Hit) : Prop where
  bm : Bounds k C x.M
  bn : Bounds k C x.N
  cg : Centre l q x.M x.g x.z
  ch : Centre l q x.N x.h x.t
  matrix : matClass l x.M = matClass l x.N
  label : res l x.z = res l x.t
  first : High l q D x.g
  second : High l q D x.h
  pair : Near k q r x.h x.g

/-- At most one choice of lifts per ordered pair in the input. -/
def Representatives (q : Nat) (xs : List Hit) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.M = y.M → x.N = y.N →
    Same q x.g y.g → Same q x.h y.h → x = y

abbrev Slot := Mat × Mat × V × V
def key (l : Nat) (u : Hit × V) : Slot := (u.1.M,u.1.N,res l u.1.z,u.2)
def rows (xs : List Hit) (a b m Q : Nat) :=
  Finite.cross xs (fun x => rect x.g.1 x.g.2 a b m Q)
def slots (xs : List Hit) (l a b m Q : Nat) := (rows xs a b m Q).map (key l)

private theorem tag_self (l : Nat) (z : V) : Same l z (res l z) := by
  exact res_iff.mp (by simp [res])

private theorem tag_other {s t : V} (e : res l s = res l t) :
    Same l t (res l s) := by
  rw [e]
  exact tag_self _ _

private theorem clash {x y : Hit} {p : V}
    (pl : 0 < l) (room : 4*C*r < Q*m)
    (vx : Valid l (Q*m) k C D r x) (vy : Valid l (Q*m) k C D r y)
    (eq : key l (x,p) = key l (y,p))
    (nu : Near k (Q*m) r x.g (sample m p)) (nv : Near k (Q*m) r y.g (sample m p)) :
    Same (Q*m) x.g y.g ∧ Same (Q*m) x.h y.h := by
  simp only [key,Prod.mk.injEq] at eq
  obtain ⟨em,en,ez,_⟩ := eq
  have ci : Centre l (Q*m) x.M y.g y.z := by rw [em]; exact vy.cg
  have cj : Centre l (Q*m) x.N y.h y.t := by rw [en]; exact vy.ch
  exact no_double pl vx.bm vx.bn vx.cg vx.ch ci cj
    (tag_self l x.z) (tag_other vx.label) (tag_other ez) (tag_other (ez.trans vy.label))
    nu vx.pair nv vy.pair room

/-- Global injectivity is derived from geometry, without assuming a
priori that a matrix has at most one high centre. -/
theorem slot_nd (xs : List Hit) (nd : xs.Nodup) (rep : Representatives (Q*m) xs)
    (valid : ∀ x ∈ xs, Valid l (Q*m) k C D r x)
    (hm : 0 < m) (hq : 0 < Q) (pl : 0 < l)
    (ha : m ≤ a) (hb : m ≤ b) (ax : a ≤ r) (by' : k*b ≤ r)
    (xr : 2*a < Q*m) (ys : 2*b < Q*m) (room : 4*C*r < Q*m) :
    (slots xs l a b m Q).Nodup := by
  apply Finite.ndmap (Finite.ndcross nd (fun x => (grid_lower x.g.1 x.g.2 hm ha hb xr ys).1))
  rintro ⟨x,p⟩ hx ⟨y,t⟩ hy eq
  have ep : p = t := congrArg (fun s : Slot => s.2.2.2) eq
  subst t
  obtain ⟨ix,px⟩ := Finite.mem_cross.mp hx
  obtain ⟨iy,py⟩ := Finite.mem_cross.mp hy
  have nu := (inscribed x.g p hm hq ax by' px).2
  have nv := (inscribed y.g p hm hq ax by' py).2
  obtain ⟨eg,eh⟩ := clash pl room (valid x ix) (valid y iy) eq nu nv
  have em : x.M = y.M := congrArg Prod.fst eq
  have en : x.N = y.N := congrArg (fun s : Slot => s.2.1) eq
  exact Prod.ext (rep x ix y iy em en eg eh) rfl

theorem enough (xs : List Hit) (l : Nat) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (xr : 2*a < Q*m) (ys : 2*b < Q*m) :
    xs.length * (a*b) ≤ (slots xs l a b m Q).length * m^2 := by
  simp only [slots, List.length_map,rows,Finite.cross_sum]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add (grid_lower x.g.1 x.g.2 hm ha hb xr ys).2 ih

/-- Every counted term lies in the original restricted sampling set
once the inscribed rectangles have been included in that set. -/
def Eligible (xs : List Hit) (l m Q N₁ N₂ a b : Nat) (s : Slot) :=
  onGrid Q s.2.2.2 ∧ matClass l s.1 = matClass l s.2.1 ∧
  (∃ x ∈ xs, s = key l (x,s.2.2.2) ∧ s.2.2.2 ∈ rect x.g.1 x.g.2 a b m Q) ∧
  Window s.1 l (Q*m) N₁ N₂ (sample m s.2.2.2) s.2.2.1 ∧
  Window s.2.1 l (Q*m) N₁ N₂ (sample m s.2.2.2) s.2.2.1

theorem eligible (xs : List Hit) (valid : ∀ x ∈ xs, Valid l (Q*m) k C D r x)
    (hm : 0 < m) (hq : 0 < Q) (ax : a ≤ r) (by' : k*b ≤ r)
    (aspect : N₁ ≤ k*N₂) (space : 20*N₂*C*(r+r) ≤ Q*m) :
    ∀ s ∈ slots xs l a b m Q, Eligible xs l m Q N₁ N₂ a b s := by
  intro s hs
  obtain ⟨⟨x,u⟩,h,rfl⟩ := List.mem_map.mp hs
  obtain ⟨ix,px⟩ := Finite.mem_cross.mp h
  have v := valid x ix
  obtain ⟨grid,ball⟩ := inscribed x.g u hm hq ax by' px
  exact ⟨grid,v.matrix,⟨x,ix,rfl,px⟩,
    window v.bm v.cg (tag_self _ _) (widen ball (Nat.le_add_right _ r)) aspect space,
    window v.bn v.ch (tag_other v.label) (near_trans v.pair ball) aspect space⟩

/-- Cardinality lower bound in the positive square. Every entry of the
returned list has a concrete matrix pair, common character and sample.
The Fejer lower bound itself is a separate analytic statement. -/
theorem positive_slots (xs : List Hit) (nd : xs.Nodup) (rep : Representatives (Q*m) xs)
    (valid : ∀ x ∈ xs, Valid l (Q*m) k C D r x)
    (hm : 0 < m) (hq : 0 < Q) (pl : 0 < l)
    (ha : m ≤ a) (hb : m ≤ b) (ax : a ≤ r) (by' : k*b ≤ r)
    (xr : 2*a < Q*m) (ys : 2*b < Q*m) (room : 4*C*r < Q*m)
    (aspect : N₁ ≤ k*N₂) (space : 20*N₂*C*(r+r) ≤ Q*m) :
    ∃ ledger : List Slot, ledger.Nodup ∧ xs.length*(a*b) ≤ ledger.length*m^2 ∧
      ∀ s ∈ ledger, Eligible xs l m Q N₁ N₂ a b s :=
  ⟨slots xs l a b m Q,slot_nd xs nd rep valid hm hq pl ha hb ax by' xr ys room,
    enough xs l hm ha hb xr ys,eligible xs valid hm hq ax by' aspect space⟩

#print axioms inscribed
#print axioms support
#print axioms overlap
#print axioms res_iff
#print axioms slot_nd
#print axioms positive_slots

end Egyptian.FiniteBridge
