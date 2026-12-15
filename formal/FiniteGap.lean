import Std

/-!
Rational torus geometry for finite sampling. Every point and sample
uses the same positive denominator q. This need not be the grid order.
No separation is imposed between centres of different matrices.
-/
namespace Egyptian.FiniteGap

abbrev V := Int × Int
structure Mat where
  a : Int
  b : Int
  c : Int

def act (M : Mat) (v : V) : V :=
  (M.a*v.1 + M.b*v.2, M.b*v.1 + M.c*v.2)
def det (M : Mat) := M.a*M.c - M.b*M.b
def times (n : Nat) (v : V) : V := (n*v.1, n*v.2)
def sub (u v : V) : V := (u.1-v.1, u.2-v.2)
def add (u v : V) : V := (u.1+v.1, u.2+v.2)
def zero : V := (0,0)

/-- The norm of a numerator, in units of the first coordinate. -/
def size (k : Nat) (v : V) := max v.1.natAbs (k*v.2.natAbs)
def image (k : Nat) (v : V) := max (k*v.1.natAbs) v.2.natAbs

structure Bounds (k C : Nat) (M : Mat) : Prop where
  pos : 0 < k
  a : k*M.a.natAbs ≤ C
  b : M.b.natAbs ≤ C
  c : M.c.natAbs ≤ C*k
  regular : det M ≠ 0

/-- l M (g/q) equals the integer vector z. The frequency label is z mod l. -/
def Centre (l q : Nat) (M : Mat) (g z : V) := times l (act M g) = times q z
def Same (q : Nat) (g g' : V) := ∃ j : V, sub g g' = times q j
def Near (k q r : Nat) (g p : V) :=
  ∃ u : V, Same q u g ∧ size k (sub u p) ≤ r

/-- The order of l*g/q is greater than D iff no h in [1,D] clears it. -/
def Clears (l q h : Nat) (g : V) := ∃ j : V, times (l*h) g = times q j
def High (l q D : Nat) (g : V) := ∀ h, 0 < h → h ≤ D → ¬ Clears l q h g
def Order (l q n : Nat) (g : V) :=
  0 < n ∧ Clears l q n g ∧ ∀ h, 0 < h → Clears l q h g → n ≤ h

variable {k C q l r D h n : Nat} {M : Mat} {g z p : V}

theorem high_iff (ord : Order l q n g) : High l q D g ↔ D < n := by
  constructor
  · intro high
    by_cases a : n ≤ D
    · exact False.elim (high n ord.1 a ord.2.1)
    · omega
  · intro a h hp hd hc
    have := ord.2.2 h hp hc
    omega

private theorem null (hd : det M ≠ 0) {v : V} (h0 : act M v = zero) : v = zero := by
  have ha : M.a*v.1 + M.b*v.2 = 0 := congrArg Prod.fst h0
  have hb : M.b*v.1 + M.c*v.2 = 0 := congrArg Prod.snd h0
  have ex : det M * v.1 = 0 := by
    rw [show det M*v.1 = M.c*(M.a*v.1+M.b*v.2)-M.b*(M.b*v.1+M.c*v.2) by
          unfold det; grind, ha, hb]
    simp
  have ey : det M * v.2 = 0 := by
    rw [show det M*v.2 = M.a*(M.b*v.1+M.c*v.2)-M.b*(M.a*v.1+M.b*v.2) by
          unfold det; grind, ha, hb]
    simp
  exact Prod.ext ((Int.mul_eq_zero.mp ex).resolve_left hd)
    ((Int.mul_eq_zero.mp ey).resolve_left hd)

private theorem diag {u v : V} (e : sub u v = zero) : u = v := by
  exact Prod.ext (Int.sub_eq_zero.mp (congrArg Prod.fst e))
    (Int.sub_eq_zero.mp (congrArg Prod.snd e))

private theorem scale_size (k n : Nat) (x : V) : size k (times n x) = n * size k x := by
  simp only [size,times,Int.natAbs_mul,Int.natAbs_natCast]
  rw [Nat.mul_left_comm k n, Nat.mul_max_mul_left]

private theorem triangle (k : Nat) (x y z : V) :
    size k (sub x z) ≤ size k (sub x y) + size k (sub y z) := by
  have t (a b c : Int) : (a-c).natAbs ≤ (a-b).natAbs + (b-c).natAbs := by
    have := Int.natAbs_add_le (a-b) (b-c)
    rwa [show a-b+(b-c) = a-c by omega] at this
  have a := t x.1 y.1 z.1
  have b := Nat.mul_le_mul_left k (t x.2 y.2 z.2)
  rw [Nat.mul_add] at b
  simp only [size,sub]
  omega

private theorem symmetry (k : Nat) (x y : V) : size k (sub x y) = size k (sub y x) := by
  have t (a b : Int) : (a-b).natAbs = (b-a).natAbs := by
    rw [show a-b = -(b-a) by omega, Int.natAbs_neg]
  simp only [size,sub]
  rw [t x.1, t x.2]

theorem push (b : Bounds k C M) (x : V) : image k (act M x) ≤ 2*C*size k x := by
  have hx : x.1.natAbs ≤ size k x := Nat.le_max_left _ _
  have hy : k*x.2.natAbs ≤ size k x := Nat.le_max_right _ _
  have ax := Nat.mul_le_mul b.a hx
  have by' := Nat.mul_le_mul b.b hy
  have bx := Nat.mul_le_mul b.b hx
  have cy := Nat.le_trans (Nat.mul_le_mul_right x.2.natAbs b.c)
    (show C*k*x.2.natAbs ≤ C*size k x by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C hy)
  have i := Nat.mul_le_mul_left k (Int.natAbs_add_le (M.a*x.1) (M.b*x.2))
  have j := Int.natAbs_add_le (M.b*x.1) (M.c*x.2)
  simp only [Int.natAbs_mul, Nat.mul_add] at i j
  rw [Nat.mul_assoc] at ax
  rw [Nat.mul_left_comm] at by'
  rw [Nat.mul_assoc 2]
  simp only [image,act]
  omega

/-- A nonzero image on the q-grid forces a gap. -/
theorem gap (b : Bounds k C M) {x y : V} (ne : x ≠ zero)
    (e : act M x = times q y) : q ≤ 2*C*size k x := by
  have low : q ≤ image k (times q y) := by
    have pos := b.pos
    have ny : y ≠ zero := by
      intro h0
      rw [h0, show times q zero = zero by simp [times,zero]] at e
      exact ne (null b.regular e)
    have one : 1 ≤ k*y.1.natAbs ∨ 1 ≤ y.2.natAbs := by
      by_cases h1 : y.1 = 0
      · have : y.2 ≠ 0 := fun h2 => ny (Prod.ext h1 h2)
        exact .inr (Int.natAbs_pos.mpr this)
      · exact .inl (Nat.mul_pos pos (Int.natAbs_pos.mpr h1))
    simp only [image,times,Int.natAbs_mul,Int.natAbs_natCast]
    rw [Nat.mul_left_comm k q]
    rcases one with h1 | h2
    · exact Nat.le_trans (Nat.le_mul_of_pos_right _ h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.le_mul_of_pos_right _ h2) (Nat.le_max_right _ _)
  rw [← e] at low
  exact Nat.le_trans low (push b x)

private theorem shift_centre {u : V} (cg : Centre l q M g z) (su : Same q u g) :
    ∃ w, Centre l q M u w ∧ Same l w z := by
  obtain ⟨v,hv⟩ := su
  have ex : u.1-g.1 = q*v.1 := congrArg Prod.fst hv
  have ey : u.2-g.2 = q*v.2 := congrArg Prod.snd hv
  have eu : u = add g (times q v) := Prod.ext (show u.1 = g.1 + q*v.1 by omega)
    (show u.2 = g.2 + q*v.2 by omega)
  refine ⟨add z (times l (act M v)), ?_, act M v, ?_⟩
  · unfold Centre
    rw [eu, show times l (act M (add g (times q v))) =
      add (times l (act M g)) (times q (times l (act M v))) by
        apply Prod.ext <;> simp only [act,add,times] <;> grind, cg]
    apply Prod.ext <;> simp only [act,add,times] <;> grind
  · apply Prod.ext <;> simp only [sub,add] <;> omega

private theorem shift_high {u : V} (high : High l q D g) (su : Same q u g) :
    High l q D u := by
  obtain ⟨v,hv⟩ := su
  intro h hp hd hh
  obtain ⟨j,hj⟩ := hh
  apply high h hp hd
  refine ⟨sub j (times (l*h) v), ?_⟩
  rw [show times q (sub j (times (l*h) v)) =
    sub (times q j) (times (l*h) (times q v)) by
      apply Prod.ext <;> simp only [sub,times] <;> grind, ← hj, ← hv]
  apply Prod.ext <;> simp only [sub,times] <;> grind

/-- The grid obstruction at the exact centre, for every numerator j. -/
theorem centre_gap (b : Bounds k C M) (cg : Centre l q M g z)
    (high : High l q D g) (hp : 0 < h) (hd : h ≤ D) (j : V) :
    q ≤ 2*C*size k (sub (times (l*h) g) (times q j)) := by
  apply gap b (y := sub (times h z) (act M j))
  · intro e
    exact high h hp hd ⟨j,diag e⟩
  · rw [show act M (sub (times (l*h) g) (times q j)) =
      sub (times h (times l (act M g))) (times q (act M j)) by
        apply Prod.ext <;> simp only [sub,times,act,Int.natCast_mul] <;> grind, cg]
    apply Prod.ext <;> simp only [sub,times,act] <;> grind

/-- A sample p/q in a high neighbourhood misses the entire small-denominator
grid. The distance here still includes the factor l*h*q. -/
theorem sample_gap (b : Bounds k C M) (cg : Centre l q M g z)
    (high : High l q D g) (near : Near k q r g p) (hp : 0 < h) (hd : h ≤ D)
    (room : 4*C*(l*D)*r ≤ q) (j : V) :
    q ≤ 4*C*size k (sub (times (l*h) p) (times q j)) := by
  obtain ⟨u,su,nu⟩ := near
  obtain ⟨w,cw,_⟩ := shift_centre cg su
  have lo := centre_gap b cw (shift_high high su) hp hd j
  have e := triangle k (times (l*h) u) (times (l*h) p) (times q j)
  rw [show sub (times (l*h) u) (times (l*h) p) = times (l*h) (sub u p) by
    apply Prod.ext <;> simp only [times,sub,Int.mul_sub], scale_size] at e
  have ub := Nat.le_trans lo (Nat.mul_le_mul_left (2*C) e)
  have t := Nat.le_trans (Nat.mul_le_mul_left (4*C)
    (Nat.mul_le_mul (Nat.mul_le_mul_left l hd) nu)) (show 4*C*(l*D*r) ≤ q by
      rw [← Nat.mul_assoc]; exact room)
  rw [Nat.mul_add] at ub
  simp only [Nat.mul_assoc] at ub t ⊢
  omega

/-- If an aligned candidate is also in the H-shell (in cleared units),
then its column content h must pass the small-denominator cut. -/
theorem cut {R W : Nat} (b : Bounds k C M) (cg : Centre l q M g z)
    (high : High l q D g) (near : Near k q r g p) (hp : 0 < h)
    (room : 4*C*(l*D)*r ≤ q) (j : V)
    (shell : R * size k (sub (times (l*h) p) (times q j)) ≤ W*(l*h)*q)
    (pq : 0 < q) : D < h ∨ R ≤ 4*C*W*l*h := by
  by_cases hd : h ≤ D
  · have t := sample_gap b cg high near hp hd room j
    have s := Nat.mul_le_mul_left R t
    rw [Nat.mul_left_comm R] at s
    have a := Nat.le_trans s (Nat.mul_le_mul_left (4*C) shell)
    right
    apply Nat.le_of_mul_le_mul_right _ pq
    simpa only [Nat.mul_assoc] using a
  · exact .inl (by omega)

private theorem same_sub {a b c d : V} (ab : Same q a b) (cd : Same q c d)
    (bd : Same q b d) : Same q a c := by
  obtain ⟨x,hx⟩ := ab
  obtain ⟨y,hy⟩ := cd
  obtain ⟨z,hz⟩ := bd
  refine ⟨add (sub x y) z, ?_⟩
  rw [show times q (add (sub x y) z) =
    add (sub (times q x) (times q y)) (times q z) by
      apply Prod.ext <;> simp only [times,add,sub] <;> grind, ← hx, ← hy, ← hz]
  apply Prod.ext <;> simp only [add,sub] <;> omega

private theorem refl_same (q : Nat) (a : V) : Same q a a :=
  ⟨zero, by simp [zero,sub,times]⟩

theorem near_trans {a b c : V} {s : Nat} (ab : Near k q r a b) (bc : Near k q s b c) :
    Near k q (r+s) a c := by
  obtain ⟨u,hu,du⟩ := ab
  obtain ⟨v,hv,dv⟩ := bc
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  refine ⟨add u (sub v b), ⟨add m n, ?_⟩, ?_⟩
  · rw [show times q (add m n) = add (times q m) (times q n) by
      apply Prod.ext <;> simp only [times,add,Int.mul_add], ← hm, ← hn]
    apply Prod.ext <;> simp only [add,sub] <;> omega
  · have e := triangle k (add u (sub v b)) v c
    rw [show sub (add u (sub v b)) v = sub u b by
      apply Prod.ext <;> simp only [add,sub] <;> omega] at e
    exact Nat.le_trans e (Nat.add_le_add du dv)

private theorem image_diff {u v w t : V} (pl : 0 < l)
    (cu : Centre l q M u w) (cv : Centre l q M v t) (st : Same l w t) :
    ∃ j, act M (sub u v) = times q j := by
  obtain ⟨m,hm⟩ := st
  have e : times l (act M (sub u v)) = times l (times q m) := by
    rw [show times l (act M (sub u v)) =
      sub (times l (act M u)) (times l (act M v)) by
        apply Prod.ext <;> simp only [times,act,sub] <;> grind, cu, cv]
    rw [show sub (times q w) (times q t) = times q (sub w t) by
      apply Prod.ext <;> simp only [times,sub,Int.mul_sub], hm]
    apply Prod.ext <;> simp only [times] <;> grind
  have hl : (l : Int) ≠ 0 := by omega
  exact ⟨m,Prod.ext (Int.eq_of_mul_eq_mul_left hl (congrArg Prod.fst e))
    (Int.eq_of_mul_eq_mul_left hl (congrArg Prod.snd e))⟩

/-- At one sample and one fixed matrix and column character, at most
one centre modulo integer translations can be this close. -/
theorem unique {g' z' : V} (b : Bounds k C M) (pl : 0 < l)
    (cg : Centre l q M g z) (cg' : Centre l q M g' z') (label : Same l z z')
    (a : Near k q r g p) (a' : Near k q r g' p) (room : 4*C*r < q) :
    Same q g g' := by
  obtain ⟨u,su,nu⟩ := a
  obtain ⟨v,sv,nv⟩ := a'
  obtain ⟨w,cw,sw⟩ := shift_centre cg su
  obtain ⟨t,ct,st⟩ := shift_centre cg' sv
  obtain ⟨m,hm⟩ := image_diff pl cw ct (same_sub sw st label)
  have small := triangle k u p v
  rw [symmetry k p v] at small
  have eq : u = v := by
    by_cases e : sub u v = zero
    · exact diag e
    · have ub := Nat.mul_le_mul_left (2*C) (Nat.le_trans small (Nat.add_le_add nu nv))
      have lo := Nat.le_trans (gap b e hm) ub
      rw [Nat.mul_add, Nat.mul_assoc 2] at lo
      rw [Nat.mul_assoc 4] at room
      omega
  rw [eq] at su
  obtain ⟨m,hm⟩ := su
  obtain ⟨n,hn⟩ := sv
  refine ⟨sub n m, ?_⟩
  rw [show times q (sub n m) = sub (times q n) (times q m) by
    apply Prod.ext <;> simp only [times,sub,Int.mul_sub], ← hn, ← hm]
  apply Prod.ext <;> simp only [sub] <;> omega

/-- A label determines the signed error used by the two Fejer factors. -/
theorem phase {tag : V} (b : Bounds k C M) (cg : Centre l q M g z)
    (label : Same l z tag) (near : Near k q r g p) :
    ∃ j, image k (sub (sub (times l (act M p)) (times q tag)) (times (l*q) j))
      ≤ l*(2*C*r) := by
  obtain ⟨u,su,nu⟩ := near
  obtain ⟨w,cw,sw⟩ := shift_centre cg su
  obtain ⟨j,hj⟩ := same_sub sw (refl_same l tag) label
  refine ⟨j, ?_⟩
  have e : sub (sub (times l (act M p)) (times q tag)) (times (l*q) j) =
      times l (act M (sub p u)) := by
    rw [show times (l*q) j = times q (times l j) by
      apply Prod.ext <;> simp only [times,Int.natCast_mul] <;> grind, ← hj]
    rw [show times l (act M (sub p u)) =
        sub (times l (act M p)) (times l (act M u)) by
          apply Prod.ext <;> simp only [times,act,sub] <;> grind, cw]
    apply Prod.ext <;> simp only [times,sub] <;> grind
  have sm (x : V) : image k (times l x) = l * image k x := by
    simp only [image,times,Int.natAbs_mul,Int.natAbs_natCast]
    rw [Nat.mul_left_comm k l, Nat.mul_max_mul_left]
  rw [e, sm]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (push b _) (Nat.mul_le_mul_left _ (by rw [symmetry]; exact nu))

/-- A translated integer certificate for both phase windows
|| (M p/q - tag/l)_i || <= 1/(10 N_i). -/
def Window (M : Mat) (l q N₁ N₂ : Nat) (p tag : V) : Prop :=
  ∃ j : V, let e := sub (sub (times l (act M p)) (times q tag)) (times (l*q) j)
           10*N₁*e.1.natAbs ≤ l*q ∧ 10*N₂*e.2.natAbs ≤ l*q

theorem window {tag : V} {N₁ N₂ : Nat} (b : Bounds k C M) (cg : Centre l q M g z)
    (label : Same l z tag) (near : Near k q r g p) (aspect : N₁ ≤ k*N₂)
    (room : 20*N₂*C*r ≤ q) : Window M l q N₁ N₂ p tag := by
  obtain ⟨j,d⟩ := phase b cg label near
  refine ⟨j, ?_⟩
  let e := sub (sub (times l (act M p)) (times q tag)) (times (l*q) j)
  have dx : k * e.1.natAbs ≤ l*(2*C*r) := Nat.le_trans (Nat.le_max_left _ _) d
  have dy : e.2.natAbs ≤ l*(2*C*r) := Nat.le_trans (Nat.le_max_right _ _) d
  have t : 10*N₂*(l*(2*C*r)) ≤ l*q := by
    rw [show 10*N₂*(l*(2*C*r)) = l*(20*N₂*C*r) by grind]
    exact Nat.mul_le_mul_left l room
  change 10*N₁*e.1.natAbs ≤ l*q ∧ 10*N₂*e.2.natAbs ≤ l*q
  constructor
  · have h := Nat.mul_le_mul_right e.1.natAbs (Nat.mul_le_mul_left 10 aspect)
    rw [show 10*(k*N₂)*e.1.natAbs = 10*N₂*(k*e.1.natAbs) by grind] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ dx) t)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ dy) t

theorem widen {s : Nat} (ng : Near k q r g p) (hrs : r ≤ s) : Near k q s g p := by
  obtain ⟨u,hu,du⟩ := ng
  exact ⟨u,hu,Nat.le_trans du hrs⟩

/-- A close pair receives its mass from the ball of the first centre.
The second factor requires twice the radius. -/
theorem both {M' : Mat} {g' z' : V} {N₁ N₂ : Nat}
    (b : Bounds k C M) (b' : Bounds k C M') (cg : Centre l q M g z)
    (cg' : Centre l q M' g' z') (label : Same l z' z)
    (near : Near k q r g p) (pair : Near k q r g' g)
    (aspect : N₁ ≤ k*N₂) (room : 20*N₂*C*(r+r) ≤ q) :
    Window M l q N₁ N₂ p z ∧ Window M' l q N₁ N₂ p z :=
  ⟨window b cg (refl_same l z) (widen near (Nat.le_add_right _ r)) aspect room,
   window b' cg' label (near_trans pair near) aspect room⟩

/-- At fixed M, M' and column label, two claims at a sample point
must come from the same ordered pair on the torus. -/
theorem no_double {M' : Mat} {u v i j a d f t tag : V}
    (pl : 0 < l) (b : Bounds k C M) (b' : Bounds k C M')
    (cu : Centre l q M u a) (cv : Centre l q M' v d)
    (ci : Centre l q M i f) (cj : Centre l q M' j t)
    (la : Same l a tag) (ld : Same l d tag) (lf : Same l f tag) (lt : Same l t tag)
    (nu : Near k q r u p) (nv : Near k q r v u)
    (ni : Near k q r i p) (nj : Near k q r j i) (room : 4*C*r < q) :
    Same q u i ∧ Same q v j := by
  have first := unique b pl cu ci (same_sub la lf (refl_same l tag)) nu ni room
  -- Re-centre at the first point. Only the phase window needs radius 2*r.
  have step : Near k q 0 i u := ⟨u,first,by simp [size,sub]⟩
  exact ⟨first, unique b' pl cv cj (same_sub ld lt (refl_same l tag))
    nv (near_trans nj step) room⟩

#print axioms high_iff
#print axioms push
#print axioms centre_gap
#print axioms sample_gap
#print axioms cut
#print axioms unique
#print axioms both
#print axioms no_double

end Egyptian.FiniteGap
