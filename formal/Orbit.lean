import Std

/-!
Section 4. Oriented bases, the integral orbit and the local classes.

A basis P is stored by columns. Its passive action is
  (M,x,z) ↦ (Pᵀ M P, adj(P) x, adj(P) z)
when det P = 1. The column u is always M x. No division is used.
The algebra works over any commutative ring, including Int and Fin k
for every positive k. In particular no cancellation of a or t is needed.
-/

namespace Egyptian.Orbit
open Lean.Grind

structure Vec (R : Type) where
  i : R
  j : R
  deriving DecidableEq, Repr

structure Basis (R : Type) where
  p : Vec R
  q : Vec R
  deriving DecidableEq, Repr

structure Sym (R : Type) where
  A : R
  B : R
  C : R
  deriving DecidableEq, Repr

structure Label (R : Type) where
  a : R
  D : R
  t : R
  h : R
  deriving DecidableEq, Repr

structure Row (R : Type) where
  M : Sym R
  x : Vec R
  z : Vec R
  deriving DecidableEq, Repr

variable {R : Type} [CommRing R]

def dot (x y : Vec R) : R := x.i*y.i + x.j*y.j
def wedge (x y : Vec R) : R := x.i*y.j - x.j*y.i
def rot (x : Vec R) : Vec R := ⟨-x.j,x.i⟩
def lin (s : R) (x : Vec R) (t : R) (y : Vec R) : Vec R :=
  ⟨s*x.i+t*y.i,s*x.j+t*y.j⟩

def Basis.det (P : Basis R) : R := wedge P.p P.q
def Basis.Oriented (P : Basis R) : Prop := P.det = 1
def Basis.act (P : Basis R) (x : Vec R) : Vec R := lin x.i P.p x.j P.q
def Basis.trans (P : Basis R) (u : Vec R) : Vec R := ⟨dot P.p u,dot P.q u⟩
def Basis.adj (P : Basis R) : Basis R :=
  ⟨⟨P.q.j,-P.p.j⟩,⟨-P.q.i,P.p.i⟩⟩
def Basis.mul (P Q : Basis R) : Basis R := ⟨P.act Q.p,P.act Q.q⟩
def Basis.one : Basis R := ⟨⟨1,0⟩,⟨0,1⟩⟩

def Sym.mv (M : Sym R) (x : Vec R) : Vec R :=
  ⟨M.A*x.i+M.B*x.j,M.B*x.i+M.C*x.j⟩
def Sym.pair (M : Sym R) (x z : Vec R) : R := dot (M.mv x) z
def Sym.val (M : Sym R) (x : Vec R) : R := M.pair x x
def Sym.det (M : Sym R) : R := M.A*M.C-M.B*M.B
def Sym.pull (M : Sym R) (P : Basis R) : Sym R :=
  ⟨M.val P.p,M.pair P.p P.q,M.val P.q⟩

omit [CommRing R] in
theorem vec_eq {x y : Vec R} (hi : x.i = y.i) (hj : x.j = y.j) : x = y := by
  cases x
  cases y
  exact Vec.mk.injEq .. |>.mpr ⟨hi,hj⟩

omit [CommRing R] in
theorem basis_eq {P Q : Basis R} (hp : P.p = Q.p) (hq : P.q = Q.q) : P = Q := by
  cases P
  cases Q
  exact Basis.mk.injEq .. |>.mpr ⟨hp,hq⟩

omit [CommRing R] in
theorem sym_eq {M N : Sym R} (ha : M.A = N.A) (hb : M.B = N.B) (hc : M.C = N.C) :
    M = N := by
  cases M
  cases N
  simp only [Sym.mk.injEq]
  exact ⟨ha,hb,hc⟩

theorem dot_comm (x y : Vec R) : dot x y = dot y x := by
  unfold dot
  grind

theorem Basis.act_mul (P Q : Basis R) (x : Vec R) :
    (P.mul Q).act x = P.act (Q.act x) := by
  apply vec_eq <;> simp only [mul,act,lin] <;> grind

theorem Basis.mul_assoc (P Q S : Basis R) : (P.mul Q).mul S = P.mul (Q.mul S) :=
  basis_eq (P.act_mul Q S.p) (P.act_mul Q S.q)

theorem Basis.one_act (x : Vec R) : one.act x = x := by
  apply vec_eq <;> simp only [one,act,lin] <;> grind

theorem Basis.one_mul (P : Basis R) : one.mul P = P :=
  basis_eq (one_act P.p) (one_act P.q)

theorem Basis.mul_one (P : Basis R) : P.mul one = P := by
  apply basis_eq <;> apply vec_eq <;> simp only [one,mul,act,lin] <;> grind

theorem Basis.det_mul (P Q : Basis R) : (P.mul Q).det = P.det*Q.det := by
  simp only [det,wedge,mul,act,lin]
  grind

theorem Basis.adj_adj (P : Basis R) : P.adj.adj = P := by
  apply basis_eq <;> apply vec_eq <;> simp only [adj] <;> grind

theorem Basis.adj_mul (P Q : Basis R) : (P.mul Q).adj = Q.adj.mul P.adj := by
  apply basis_eq <;> apply vec_eq <;> simp only [adj,mul,act,lin] <;> grind

theorem Basis.Oriented.adj {P : Basis R} (hp : P.Oriented) : P.adj.Oriented := by
  simp only [Oriented,det,Basis.adj,wedge] at *
  grind

theorem Basis.Oriented.mul {P Q : Basis R} (hp : P.Oriented) (hq : Q.Oriented) :
    (P.mul Q).Oriented := by
  unfold Oriented at *
  rw [det_mul,hp,hq]
  grind

theorem Basis.Oriented.left {P : Basis R} (hp : P.Oriented) : P.adj.mul P = one := by
  unfold Oriented det wedge at hp
  apply basis_eq <;> apply vec_eq <;> simp only [one,Basis.adj,Basis.mul,act,lin] <;> grind

theorem Basis.Oriented.right {P : Basis R} (hp : P.Oriented) : P.mul P.adj = one := by
  have hh := hp.adj.left
  rwa [adj_adj] at hh

theorem Basis.Oriented.cancel {P : Basis R} (hp : P.Oriented) (x : Vec R) :
    P.act (P.adj.act x) = x := by
  rw [← act_mul,hp.right,one_act]

theorem Basis.Oriented.cancel' {P : Basis R} (hp : P.Oriented) (x : Vec R) :
    P.adj.act (P.act x) = x := by
  rw [← act_mul,hp.left,one_act]

theorem Basis.dot_trans (P : Basis R) (u x : Vec R) :
    dot (P.trans u) x = dot u (P.act x) := by
  simp only [trans,dot,act,lin]
  grind

theorem Basis.rot_trans (P : Basis R) (u : Vec R) :
    rot (P.trans u) = P.adj.act (rot u) := by
  apply vec_eq <;> simp only [trans,dot,adj,act,lin,rot] <;> grind

theorem Basis.wedge_act (P : Basis R) (x z : Vec R) :
    wedge (P.act x) (P.act z) = P.det * wedge x z :=
  det_mul P ⟨x,z⟩

theorem Sym.pair_comm (M : Sym R) (x z : Vec R) : M.pair x z = M.pair z x := by
  simp only [pair,dot,mv]
  grind

theorem Sym.pull_mv (M : Sym R) (P : Basis R) (x : Vec R) :
    (M.pull P).mv x = P.trans (M.mv (P.act x)) := by
  apply vec_eq <;> simp only [pull,val,pair,dot,mv,Basis.act,lin,Basis.trans] <;> grind

theorem Sym.pull_pair (M : Sym R) (P : Basis R) (x z : Vec R) :
    (M.pull P).pair x z = M.pair (P.act x) (P.act z) := by
  rw [pair,pull_mv,Basis.dot_trans]
  rfl

theorem Sym.pull_comp (M : Sym R) (P Q : Basis R) :
    (M.pull P).pull Q = M.pull (P.mul Q) :=
  sym_eq (M.pull_pair P Q.p Q.p) (M.pull_pair P Q.p Q.q) (M.pull_pair P Q.q Q.q)

theorem Sym.pull_one (M : Sym R) : M.pull Basis.one = M := by
  apply sym_eq <;> simp only [pull,val,pair,dot,mv,Basis.one] <;> grind

/-- The two-dimensional Gram determinant, with no unimodularity assumption. -/
theorem gram (M : Sym R) (x z : Vec R) :
    M.val x * M.val z - M.pair x z * M.pair x z =
    wedge x z * wedge x z * M.det := by
  simp only [Sym.val,Sym.pair,dot,Sym.mv,wedge,Sym.det]
  grind

theorem Sym.det_pull (M : Sym R) (P : Basis R) :
    (M.pull P).det = P.det * P.det * M.det := gram M P.p P.q

theorem Sym.det_oriented (M : Sym R) {P : Basis R} (hp : P.Oriented) :
    (M.pull P).det = M.det := by
  unfold Basis.Oriented at hp
  rw [det_pull,hp]
  grind

/-- The rotated covector gives the complementary column without a quotient. -/
theorem Sym.rot_pair (M : Sym R) (x z : Vec R) :
    M.pair x (rot (M.mv z)) = -(wedge x z)*M.det := by
  simp only [pair,dot,mv,rot,wedge,det]
  grind

theorem Sym.rot_val (M : Sym R) (z : Vec R) :
    M.val (rot (M.mv z)) = M.val z*M.det := by
  simp only [val,pair,dot,mv,rot,det]
  grind

def Label.Valid (l : Label R) : Prop := l.t*l.h = 1+l.a*l.a*l.D

def Row.u (w : Row R) : Vec R := w.M.mv w.x
def Row.Good (w : Row R) : Prop := dot w.u w.z = 1
def Row.label (w : Row R) : Label R :=
  ⟨-wedge w.x w.z,w.M.det,w.M.val w.x,w.M.val w.z⟩

def Row.change (w : Row R) (P : Basis R) : Row R :=
  ⟨w.M.pull P,P.adj.act w.x,P.adj.act w.z⟩

theorem Row.label_valid {w : Row R} (hw : w.Good) : w.label.Valid := by
  have he : w.M.pair w.x w.z = 1 := hw
  have hg := gram w.M w.x w.z
  rw [he] at hg
  simp only [Label.Valid,label]
  grind

theorem Row.change_one (w : Row R) : w.change Basis.one = w := by
  have h : (Basis.one (R:=R)).adj = Basis.one := by
    apply basis_eq <;> apply vec_eq <;> simp only [Basis.one,Basis.adj] <;> grind
  simp only [change,Sym.pull_one,h,Basis.one_act]

theorem Row.change_comp (w : Row R) (P Q : Basis R) :
    (w.change P).change Q = w.change (P.mul Q) := by
  simp only [change,Sym.pull_comp,Basis.adj_mul,Basis.act_mul]

theorem Row.change_u (w : Row R) {P : Basis R} (hp : P.Oriented) :
    (w.change P).u = P.trans w.u := by
  simp only [change,u,Sym.pull_mv,hp.cancel]

theorem Row.change_good {w : Row R} {P : Basis R} (hw : w.Good) (hp : P.Oriented) :
    (w.change P).Good := by
  unfold Good
  rw [change_u w hp,Basis.dot_trans]
  change dot w.u (P.act (P.adj.act w.z)) = 1
  rw [hp.cancel]
  exact hw

theorem Row.change_label (w : Row R) {P : Basis R} (hp : P.Oriented) :
    (w.change P).label = w.label := by
  have hd : P.adj.det = 1 := hp.adj
  simp only [change,label,Sym.val,Sym.pull_pair,hp.cancel,Sym.det_oriented _ hp,
    Basis.wedge_act,hd,Semiring.one_mul]

def Label.star (l : Label R) : Row R :=
  ⟨⟨l.t,l.a*l.D,l.D*l.h⟩,⟨1,0⟩,⟨l.h,-l.a⟩⟩

theorem Label.star_u (l : Label R) : l.star.u = ⟨l.t,l.a*l.D⟩ := by
  apply vec_eq <;> simp only [Row.u,star,Sym.mv] <;> grind

theorem Label.star_good {l : Label R} (h : l.Valid) : l.star.Good := by
  rw [Row.Good,star_u]
  unfold Valid at h
  simp only [dot,star]
  grind

theorem Label.star_label {l : Label R} (h : l.Valid) : l.star.label = l := by
  unfold Valid at h
  have hd : l.t*(l.D*l.h)-l.a*l.D*(l.a*l.D) = l.D := by grind
  have hz : l.star.M.mv l.star.z = ⟨1,0⟩ := by
    apply vec_eq <;> simp only [star,Sym.mv] <;> grind
  have hh : l.star.M.val l.star.z = l.h := by
    rw [Sym.val,Sym.pair,hz]
    simp only [dot,star]
    grind
  have ht : l.star.M.val l.star.x = l.t := by
    change dot l.star.u l.star.x = l.t
    rw [star_u]
    simp only [dot,star]
    grind
  have ha : -(wedge l.star.x l.star.z) = l.a := by
    simp only [star,wedge]
    grind
  unfold Row.label
  rw [ha,hh,ht]
  change Label.mk l.a (l.t*(l.D*l.h)-l.a*l.D*(l.a*l.D)) l.t l.h = l
  rw [hd]

def Row.frame (w : Row R) : Basis R := ⟨w.x,rot (w.M.mv w.z)⟩

theorem Row.frame_oriented {w : Row R} (hw : w.Good) : w.frame.Oriented := by
  have eq : dot (w.M.mv w.z) w.x = 1 := (w.M.pair_comm w.z w.x).trans hw
  simp only [frame,Basis.Oriented,Basis.det,wedge,rot,dot] at *
  grind

theorem Row.frame_z (w : Row R) :
    w.frame.adj.act w.z = ⟨w.label.h,-w.label.a⟩ := by
  apply vec_eq <;>
    simp only [Basis.adj,Basis.act,lin,frame,label,wedge,rot,Sym.val,Sym.pair,dot] <;> grind

theorem Row.frame_x (w : Row R) (hw : w.Good) : w.frame.adj.act w.x = ⟨1,0⟩ := by
  have h := (frame_oriented hw).left
  exact congrArg Basis.p h

/-- hx - z = a J(Mz). In particular the integral divisibility asserted
in the paper follows without dividing by a, even if a is zero. -/
theorem Row.hx_sub_z {w : Row R} (hw : w.Good) :
    lin w.label.h w.x (-1) w.z = lin w.label.a (rot (w.M.mv w.z)) 0 w.x := by
  have eq := (frame_oriented hw).cancel w.z
  rw [w.frame_z] at eq
  have hi := congrArg Vec.i eq
  have hj := congrArg Vec.j eq
  apply vec_eq <;> simp only [Basis.act,frame,lin] at * <;> grind

theorem Row.frame_pull (w : Row R) : w.M.pull w.frame = w.label.star.M := by
  apply sym_eq
  · rfl
  · exact w.M.rot_pair w.x w.z
  · exact (w.M.rot_val w.z).trans (CommRing.mul_comm _ _)

/-- One change of oriented basis recovers the stated representative. -/
theorem Row.canonical {w : Row R} (hw : w.Good) : w.change w.frame = w.label.star := by
  unfold change
  rw [frame_pull,w.frame_x hw,w.frame_z]
  rfl

theorem Row.from_star {w : Row R} (hw : w.Good) :
    w.label.star.change w.frame.adj = w := by
  rw [← canonical hw,change_comp,(frame_oriented hw).right,change_one]

theorem Row.frame_change (w : Row R) {P : Basis R} (hp : P.Oriented) :
    (w.change P).frame = P.adj.mul w.frame := by
  apply basis_eq
  · rfl
  · simp only [frame,change,Sym.pull_mv,hp.cancel,Basis.rot_trans,Basis.mul]

def Row.transition (w v : Row R) : Basis R := w.frame.mul v.frame.adj

theorem Row.transition_oriented {w v : Row R} (hw : w.Good) (hv : v.Good) :
    (w.transition v).Oriented := (frame_oriented hw).mul (frame_oriented hv).adj

theorem Row.transition_eq {w v : Row R} (hw : w.Good) (hv : v.Good)
    (eq : w.label = v.label) : w.change (w.transition v) = v := by
  rw [transition,← change_comp,canonical hw,eq,from_star hv]

theorem Row.transition_unique {w v : Row R} {P : Basis R}
    (hw : w.Good) (hp : P.Oriented) (eq : w.change P = v) : P = w.transition v := by
  rw [← eq,transition,frame_change _ hp,Basis.adj_mul,Basis.adj_adj,← Basis.mul_assoc,
    (frame_oriented hw).right,Basis.one_mul]

theorem Row.free {w : Row R} {P : Basis R} (hw : w.Good) (hp : P.Oriented)
    (eq : w.change P = w) : P = Basis.one :=
  (transition_unique hw hp eq).trans (frame_oriented hw).right

/-- Complete orbit invariant, including uniqueness of the change of basis. -/
theorem one_free_orbit {w v : Row R} (hw : w.Good) (hv : v.Good) :
    w.label = v.label ↔
      ∃ P, P.Oriented ∧ w.change P = v ∧
        ∀ Q, Q.Oriented → w.change Q = v → Q = P := by
  constructor
  · intro eq
    exact ⟨w.transition v,Row.transition_oriented hw hv,Row.transition_eq hw hv eq,
      fun _ hq he => Row.transition_unique hw hq he⟩
  · rintro ⟨P,hp,rfl,_⟩
    exact (w.change_label hp).symm

/-- For a prescribed label the representative is a point of the fibre,
and every point of the fibre comes from it by exactly one basis change. -/
theorem orbit_fibre {l : Label R} (hl : l.Valid) (w : Row R) :
    (w.Good ∧ w.label = l) ↔
      ∃ P, P.Oriented ∧ l.star.change P = w ∧
        ∀ Q, Q.Oriented → l.star.change Q = w → Q = P := by
  constructor
  · rintro ⟨hw,h⟩
    exact (one_free_orbit (Label.star_good hl) hw).mp ((Label.star_label hl).trans h.symm)
  · rintro ⟨P,hp,rfl,_⟩
    exact ⟨Row.change_good (Label.star_good hl) hp,
      (l.star.change_label hp).trans (Label.star_label hl)⟩

theorem integral_orbit (a D t h : Int) (eq : t*h = 1+a*a*D) (w : Row Int) :
    (dot (w.M.mv w.x) w.z = 1 ∧ w.label = ⟨a,D,t,h⟩) ↔
      ∃ P : Basis Int, P.det = 1 ∧ (Label.mk a D t h).star.change P = w ∧
        ∀ Q : Basis Int, Q.det = 1 → (Label.mk a D t h).star.change Q = w → Q = P :=
  orbit_fibre (l:=⟨a,D,t,h⟩) eq w

/-- Shear of the second basis vector along the first. -/
def shear (s : R) : Basis R := ⟨⟨1,0⟩,⟨s,1⟩⟩

theorem shear_oriented (s : R) : (shear s).Oriented := by
  simp only [shear,Basis.Oriented,Basis.det,wedge]
  grind

theorem shear_formula (M : Sym R) (s : R) :
    M.pull (shear s) = ⟨M.A,M.B+s*M.A,M.C+2*s*M.B+s*s*M.A⟩ := by
  apply sym_eq <;> simp only [Sym.pull,Sym.val,Sym.pair,Sym.mv,dot,shear] <;> grind

theorem shear_injective {w : Row R} (hw : w.Good) :
    Function.Injective (fun s => w.change (shear s)) := by
  intro s t eq
  have ee := Row.transition_unique hw (shear_oriented s) eq
  have et := Row.transition_unique hw (shear_oriented t) (v:=w.change (shear t)) rfl
  exact congrArg (fun P => P.q.i) (ee.trans et.symm)

/-! The class bijection for fixed u and z. Work in the basis
(z,Ju), which is always oriented. The full Gram matrix in this basis
has entries (h,-aD,tD); this needs neither CRT nor a unit case split. -/

def baseUZ (u z : Vec R) : Basis R := ⟨z,rot u⟩

theorem baseUZ_oriented {u z : Vec R} (uz : dot u z = 1) :
    (baseUZ u z).Oriented := by
  simp only [baseUZ,Basis.Oriented,Basis.det,wedge,rot,dot] at *
  grind

def Label.normal (l : Label R) : Row R :=
  ⟨⟨l.h,-l.a*l.D,l.t*l.D⟩,⟨l.t,l.a⟩,⟨1,0⟩⟩

theorem Label.normal_u {l : Label R} (hl : l.Valid) :
    l.normal.u = ⟨1,0⟩ := by
  unfold Valid at hl
  apply vec_eq <;> simp only [normal,Row.u,Sym.mv] <;> grind

theorem Label.normal_good {l : Label R} (hl : l.Valid) : l.normal.Good := by
  rw [Row.Good,normal_u hl]
  simp only [normal,dot]
  grind

theorem Label.normal_label {l : Label R} (hl : l.Valid) : l.normal.label = l := by
  have hh : l.normal.M.val l.normal.z = l.h := by
    simp only [normal,Sym.val,Sym.pair,Sym.mv,dot]
    grind
  have ht : l.normal.M.val l.normal.x = l.t := by
    change dot l.normal.u l.normal.x = l.t
    rw [normal_u hl]
    simp only [normal,dot]
    grind
  have ha : -(wedge l.normal.x l.normal.z) = l.a := by
    simp only [normal,wedge]
    grind
  have hd : l.normal.M.det = l.D := by
    unfold Valid at hl
    simp only [normal,Sym.det]
    grind
  unfold Row.label
  rw [ha,hd,ht,hh]

theorem Row.normal_pull (w : Row R) :
    w.M.pull (baseUZ w.u w.z) = w.label.normal.M := by
  apply sym_eq
  · rfl
  · have h := w.M.rot_pair w.z w.x
    change w.M.pair w.z (rot (w.M.mv w.x)) = -(-wedge w.x w.z)*w.M.det
    rw [h]
    unfold wedge
    grind
  · exact w.M.rot_val w.x

theorem Row.normal_x (w : Row R) :
    (baseUZ w.u w.z).adj.act w.x = ⟨w.label.t,w.label.a⟩ := by
  apply vec_eq <;>
    simp only [baseUZ,Basis.adj,Basis.act,lin,rot,label,u,Sym.val,Sym.pair,dot,wedge] <;>
    grind

theorem Row.normal_z {w : Row R} (hw : w.Good) :
    (baseUZ w.u w.z).adj.act w.z = ⟨1,0⟩ :=
  congrArg Basis.p (baseUZ_oriented (u:=w.u) (z:=w.z) hw).left

theorem Row.to_normal {w : Row R} (hw : w.Good) :
    w.change (baseUZ w.u w.z) = w.label.normal := by
  unfold change
  rw [normal_pull,normal_x,normal_z hw]
  rfl

def Label.place (l : Label R) (u z : Vec R) : Row R :=
  l.normal.change (baseUZ u z).adj

theorem Label.place_x (l : Label R) (u z : Vec R) :
    (l.place u z).x = lin l.t z l.a (rot u) := by
  simp only [place,Row.change,Basis.adj_adj]
  rfl

theorem Label.place_z (l : Label R) (u z : Vec R) :
    (l.place u z).z = z := by
  simp only [place,Row.change,Basis.adj_adj]
  apply vec_eq <;> simp only [normal,baseUZ,Basis.act,lin] <;> grind

theorem Label.place_u {l : Label R} {u z : Vec R} (hl : l.Valid) (uz : dot u z = 1) :
    (l.place u z).u = u := by
  rw [place,Row.change_u _ (baseUZ_oriented uz).adj,normal_u hl]
  apply vec_eq <;> simp only [baseUZ,Basis.adj,Basis.trans,dot,rot] <;> grind

theorem Label.place_label {l : Label R} {u z : Vec R} (hl : l.Valid) (uz : dot u z = 1) :
    (l.place u z).label = l := by
  rw [place,Row.change_label _ (baseUZ_oriented uz).adj,normal_label hl]

theorem Row.place_inverse {w : Row R} (hw : w.Good) :
    w.label.place w.u w.z = w := by
  have ho : (baseUZ w.u w.z).Oriented := baseUZ_oriented hw
  rw [Label.place,← to_normal hw,change_comp,ho.right,change_one]

theorem Row.x_eq {w : Row R} (hw : w.Good) :
    w.x = lin w.label.t w.z w.label.a (rot w.u) := by
  exact (congrArg Row.x (place_inverse hw)).symm.trans (Label.place_x _ _ _)

abbrev Classes (u z : Vec R) := {w : Row R // w.u = u ∧ w.z = z}
abbrev V (R : Type) [CommRing R] := {l : Label R // l.Valid}

theorem class_good {u z : Vec R} (uz : dot u z = 1) (w : Classes u z) : w.val.Good := by
  rw [Row.Good,w.property.1,w.property.2,uz]

def readClass {u z : Vec R} (uz : dot u z = 1) (w : Classes u z) : V R :=
  ⟨w.val.label,Row.label_valid (class_good uz w)⟩

def makeClass {u z : Vec R} (uz : dot u z = 1) (l : V R) : Classes u z :=
  ⟨l.val.place u z,Label.place_u l.property uz,Label.place_z _ _ _⟩

theorem class_left {u z : Vec R} (uz : dot u z = 1) :
    Function.LeftInverse (makeClass uz) (readClass uz) := by
  intro w
  apply Subtype.ext
  change w.val.label.place u z = w.val
  have he := Row.place_inverse (class_good uz w)
  rwa [w.property.1,w.property.2] at he

theorem class_right {u z : Vec R} (uz : dot u z = 1) :
    Function.RightInverse (makeClass uz) (readClass uz) := by
  intro l
  exact Subtype.ext (Label.place_label l.property uz)

theorem class_bijection {u z : Vec R} (uz : dot u z = 1) :
    Function.Injective (readClass uz) ∧ Function.Surjective (readClass uz) :=
  ⟨(class_left uz).injective,(class_right uz).surjective⟩

/-- In particular the class result holds for composite moduli as well. -/
theorem residue_bijection {k : Nat} [NeZero k] {u z : Vec (Fin k)} (uz : dot u z = 1) :
    Function.Injective (readClass uz) ∧ Function.Surjective (readClass uz) :=
  class_bijection uz

/-! Fix x as well. Primitivity means there exists a column y with det(x,y)=1.
Every solution has such a column, and the last Gram entry in this basis
parametrizes all symmetric matrices in the fibre. -/

def Primitive (x : Vec R) : Prop := ∃ y : Vec R, wedge x y = 1

theorem primitive_of_class {u z : Vec R} (uz : dot u z = 1) (w : Classes u z) :
    Primitive w.val.x :=
  ⟨w.val.frame.q,Row.frame_oriented (class_good uz w)⟩

theorem Basis.trans_inj {P : Basis R} (hp : P.Oriented) :
    Function.Injective P.trans := by
  have e (u : Vec R) : P.adj.trans (P.trans u) = u := by
    unfold Oriented det wedge at hp
    apply vec_eq <;> simp only [trans,adj,dot] <;> grind
  intro u v he
  rw [← e u,← e v,he]

def Basis.matrix (P : Basis R) (u : Vec R) (s : R) : Sym R :=
  (Sym.mk (dot P.p u) (dot P.q u) s).pull P.adj

theorem Basis.matrix_pull {P : Basis R} (hp : P.Oriented) (u : Vec R) (s : R) :
    (P.matrix u s).pull P = ⟨dot P.p u,dot P.q u,s⟩ := by
  rw [matrix,Sym.pull_comp,hp.left,Sym.pull_one]

theorem Basis.matrix_ok {P : Basis R} (hp : P.Oriented) (u : Vec R) (s : R) :
    (P.matrix u s).mv P.p = u := by
  apply trans_inj hp
  have h := matrix_pull hp u s
  have ha := congrArg Sym.A h
  have hb := congrArg Sym.B h
  change dot ((P.matrix u s).mv P.p) P.p = dot P.p u at ha
  change dot ((P.matrix u s).mv P.p) P.q = dot P.q u at hb
  apply vec_eq
  · exact (dot_comm _ _).trans ha
  · exact (dot_comm _ _).trans hb

theorem Basis.matrix_recovers {P : Basis R} (hp : P.Oriented) {u : Vec R}
    {M : Sym R} (mx : M.mv P.p = u) : P.matrix u (M.val P.q) = M := by
  have h : M.pull P = ⟨dot P.p u,dot P.q u,M.val P.q⟩ := by
    apply sym_eq
    · change dot (M.mv P.p) P.p = dot P.p u
      rw [mx,dot_comm]
    · change dot (M.mv P.p) P.q = dot P.q u
      rw [mx,dot_comm]
    · rfl
  rw [matrix,← h,Sym.pull_comp,hp.right,Sym.pull_one]

def Basis.inFibre {P : Basis R} (hp : P.Oriented) (u : Vec R) (s : R) :
    {M : Sym R // M.mv P.p = u} := ⟨P.matrix u s,matrix_ok hp u s⟩

theorem matrix_bijection {P : Basis R} (hp : P.Oriented) (u : Vec R) :
    Function.Injective (Basis.inFibre hp u) ∧ Function.Surjective (Basis.inFibre hp u) := by
  constructor
  · intro s t eq
    have h := congrArg (fun m => m.val.pull P) eq
    change (P.matrix u s).pull P = (P.matrix u t).pull P at h
    rw [Basis.matrix_pull hp,Basis.matrix_pull hp] at h
    exact congrArg Sym.C h
  · intro M
    exact ⟨M.val.val P.q,Subtype.ext (Basis.matrix_recovers hp M.property)⟩

theorem primitive_matrices {x : Vec R} (hx : Primitive x) (u : Vec R) :
    ∃ f : R → {M : Sym R // M.mv x = u}, Function.Injective f ∧ Function.Surjective f := by
  obtain ⟨y,hy⟩ := hx
  have hp : (Basis.mk x y).Oriented := hy
  exact ⟨Basis.inFibre hp u,matrix_bijection hp u⟩

/-! Finite counting in the prime case. A count is witnessed by an exhaustive
list without duplicates. The following elementary rules use only Std. -/

def Count {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ L : List α, (∀ x, x ∈ L ↔ P x) ∧ L.Nodup ∧ L.length = n

namespace Count
variable {α β : Type} {P Q : α → Prop} {m n : Nat}

theorem iff_pred (h : Count P n) (eq : ∀ x, P x ↔ Q x) : Count Q n := by
  obtain ⟨L,mem,nd,len⟩ := h
  exact ⟨L,fun x => (mem x).trans (eq x),nd,len⟩

theorem disjoint_add (h : Count P m) (k : Count Q n) (dis : ∀ x, P x → Q x → False) :
    Count (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨L,mem,nd,len⟩ := h
  obtain ⟨K,mek,nk,lek⟩ := k
  refine ⟨L ++ K,fun x => ?_,List.nodup_append.mpr ⟨nd,nk,?_⟩,?_⟩
  · rw [List.mem_append,mem,mek]
  · rintro x hx y hy rfl
    exact dis x ((mem x).mp hx) ((mek x).mp hy)
  · rw [List.length_append,len,lek]

theorem singleton {x : α} (h : P x) (u : ∀ y, P y → y = x) : Count P 1 := by
  refine ⟨[x],fun y => ?_,by simp,rfl⟩
  rw [List.mem_singleton]
  exact ⟨fun e => e.symm ▸ h,u y⟩

theorem fibre {S : β → Prop} (base : Count S n) (f : α → β)
    (maps : ∀ x, P x → S (f x))
    (each : ∀ y, S y → Count (fun x => P x ∧ f x = y) m) : Count P (n*m) := by
  obtain ⟨L,mem,nd,rfl⟩ := base
  have aux (l : List β) (nl : l.Nodup) (sub : ∀ y ∈ l, S y) :
      Count (fun x => P x ∧ f x ∈ l) (l.length*m) := by
    induction l with
    | nil => exact ⟨[],by simp,List.nodup_nil,by simp⟩
    | cons y l ih =>
      obtain ⟨ny,nl⟩ := List.nodup_cons.mp nl
      have tail := ih nl (fun z hz => sub z (List.mem_cons_of_mem y hz))
      have head := each y (sub y List.mem_cons_self)
      have joined := head.disjoint_add tail (by
        rintro x ⟨_,eq⟩ ⟨_,h⟩
        exact ny (eq ▸ h))
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact joined.iff_pred (by intro x; rw [List.mem_cons]; grind)
  apply (aux L nd (fun y hy => (mem y).mp hy)).iff_pred
  exact fun x => ⟨And.left, fun h => ⟨h,(mem _).mpr (maps x h)⟩⟩

theorem via {S : β → Prop} (base : Count S n) (f : α → β)
    (maps : ∀ x, P x → S (f x))
    (onto : ∀ y, S y → ∃ x, P x ∧ f x = y)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) : Count P n := by
  have one (y : β) (hy : S y) : Count (fun x => P x ∧ f x = y) 1 := by
    obtain ⟨x,hx,eq⟩ := onto y hy
    exact singleton (x:=x) ⟨hx,eq⟩ fun z hz => inj z x hz.1 hx (hz.2.trans eq.symm)
  simpa only [Nat.mul_one] using base.fibre f maps one

theorem prod {S : β → Prop} (h : Count P m) (k : Count S n) :
    Count (fun xy : α × β => P xy.1 ∧ S xy.2) (m*n) := by
  apply h.fibre Prod.fst (fun _ hx => hx.1)
  intro x hx
  apply k.via Prod.snd (fun _ hxy => hxy.1.2)
  · exact fun y hy => ⟨(x,y),⟨⟨hx,hy⟩,rfl⟩,rfl⟩
  · exact fun a b ha hb e => Prod.ext (ha.2.trans hb.2.symm) e

theorem allFin (k : Nat) : Count (fun _ : Fin k => True) k :=
  ⟨List.finRange k,fun x => iff_true_intro (List.mem_finRange x),
    List.nodup_finRange k,List.length_finRange⟩

theorem nonzeroFin (k : Nat) [NeZero k] :
    Count (fun x : Fin k => x ≠ 0) (k-1) := by
  refine ⟨(List.finRange k).erase 0,fun x => ?_,(List.nodup_finRange k).erase _,?_⟩
  · rw [(List.nodup_finRange k).mem_erase_iff]
    exact ⟨And.left,fun h => ⟨h,List.mem_finRange x⟩⟩
  · rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]

end Count

def AtClass (u z : Vec R) (w : Row R) : Prop := w.u = u ∧ w.z = z

theorem count_classes {u z : Vec R} (uz : dot u z = 1)
    {P : Label R → Prop} {n : Nat} (h : Count P n)
    (ok : ∀ l, P l → l.Valid) :
    Count (fun w => AtClass u z w ∧ P w.label) n := by
  apply h.via Row.label (fun _ hw => hw.2)
  · intro l hl
    have e := Label.place_label (ok l hl) uz
    exact ⟨l.place u z,⟨⟨Label.place_u (ok l hl) uz,l.place_z u z⟩,e.symm ▸ hl⟩,e⟩
  · intro w v hw hv e
    have eq : (⟨w,hw.1⟩ : Classes u z) = ⟨v,hv.1⟩ :=
      (class_bijection uz).1 (Subtype.ext e)
    exact congrArg Subtype.val eq

/-! Std has no Nat.Prime dependency here. Use the usual divisor definition. -/
def PrimeMod (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

variable {p : Nat} [NeZero p]

theorem PrimeMod.one_ne_zero (hp : PrimeMod p) : (1 : Fin p) ≠ 0 := by
  apply Fin.ne_of_val_ne
  change 1 % p ≠ 0
  rw [Nat.mod_eq_of_lt hp.1]
  decide

theorem PrimeMod.coprime (hp : PrimeMod p) {x : Fin p} (hx : x ≠ 0) :
    Nat.Coprime p x.val := by
  rcases hp.2 _ (Nat.gcd_dvd_left p x.val) with h | h
  · exact h
  · have d := Nat.gcd_dvd_right p x.val
    rw [h] at d
    exact False.elim (hx (Fin.ext (Nat.eq_zero_of_dvd_of_lt d x.isLt)))

theorem PrimeMod.mul_zero (hp : PrimeMod p) {x y : Fin p} (hx : x ≠ 0)
    (eq : x*y = 0) : y = 0 := by
  have v := congrArg Fin.val eq
  rw [Fin.val_mul,Fin.val_zero] at v
  have dy := (hp.coprime hx).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero v)
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt dy y.isLt)

theorem PrimeMod.cancel (hp : PrimeMod p) {x y z : Fin p} (hx : x ≠ 0)
    (eq : x*y = x*z) : y = z := by
  have h := hp.mul_zero (y:=y-z) hx (by grind)
  grind

theorem PrimeMod.mul_ne (hp : PrimeMod p) {x y : Fin p} (hx : x ≠ 0) (hy : y ≠ 0) :
    x*y ≠ 0 := fun h => hy (hp.mul_zero hx h)

theorem PrimeMod.solve (hp : PrimeMod p) {x : Fin p} (hx : x ≠ 0) (b : Fin p) :
    ∃ y, x*y = b := by
  let L := (List.finRange p).map (fun y => x*y)
  have nd : L.Nodup := by
    apply List.Pairwise.map (R:=fun y z => y ≠ z) _ _ (List.nodup_finRange p)
    exact fun _ _ ne h => ne (hp.cancel hx h)
  have mem : b ∈ L := by
    apply Classical.byContradiction
    intro nb
    have h := List.nodup_cons.mpr (And.intro nb nd)
    have sub : b :: L ⊆ List.finRange p := fun y _ => List.mem_finRange y
    have le := h.length_le_of_subset sub
    simp only [L,List.length_cons,List.length_map,List.length_finRange] at le
    omega
  obtain ⟨y,_,he⟩ := List.mem_map.mp mem
  exact ⟨y,he⟩

theorem PrimeMod.count_a_zero (hp : PrimeMod p) :
    Count (fun l : Label (Fin p) => l.Valid ∧ l.a = 0) ((p-1)*p) := by
  apply ((Count.nonzeroFin p).prod (Count.allFin p)).via (fun l => (l.t,l.D))
  · rintro l ⟨v,e⟩
    refine ⟨?_,trivial⟩
    intro t0
    apply hp.one_ne_zero
    unfold Label.Valid at v
    change l.t = 0 at t0
    grind
  · rintro ⟨t,D⟩ ⟨ht,_⟩
    obtain ⟨h,eq⟩ := hp.solve ht 1
    refine ⟨⟨0,D,t,h⟩,⟨?_,rfl⟩,rfl⟩
    change t*h = 1+0*0*D
    grind
  · rintro ⟨a,D,t,h⟩ ⟨a',D',t',h'⟩ ⟨v,ea⟩ ⟨v',ea'⟩ eq
    simp only [Label.Valid,Prod.mk.injEq,Label.mk.injEq] at *
    have hn := hp.one_ne_zero
    have nt : t ≠ 0 := by grind
    exact ⟨by grind,eq.2,eq.1,hp.cancel nt (by grind)⟩

theorem PrimeMod.count_a_ne (hp : PrimeMod p) :
    Count (fun l : Label (Fin p) => l.Valid ∧ l.a ≠ 0) ((p-1)*(p*p)) := by
  apply ((Count.nonzeroFin p).prod ((Count.allFin p).prod (Count.allFin p))).via
    (fun l => (l.a,l.t,l.h))
  · exact fun _ h => ⟨h.2,trivial,trivial⟩
  · rintro ⟨a,t,h⟩ ⟨ha,_,_⟩
    obtain ⟨D,eq⟩ := hp.solve (hp.mul_ne ha ha) (t*h-1)
    refine ⟨⟨a,D,t,h⟩,⟨?_,ha⟩,rfl⟩
    change t*h = 1+a*a*D
    grind
  · rintro ⟨a,D,t,h⟩ ⟨a',D',t',h'⟩ ⟨v,ha⟩ ⟨v',_⟩ eq
    simp only [Label.Valid,Prod.mk.injEq,Label.mk.injEq] at *
    exact ⟨eq.1,hp.cancel (hp.mul_ne ha ha) (by grind),eq.2.1,eq.2.2⟩

/-- |V_p| = p(p-1)(p+1) = p^3(1-p^(-2)). -/
theorem PrimeMod.count_labels (hp : PrimeMod p) :
    Count (fun l : Label (Fin p) => l.Valid) (p*(p-1)*(p+1)) := by
  have e : p*(p-1)*(p+1) = (p-1)*p+(p-1)*(p*p) := by grind
  rw [e]
  apply (hp.count_a_zero.disjoint_add hp.count_a_ne
    (fun _ a b => b.2 a.2)).iff_pred
  intro l
  grind

theorem PrimeMod.count_all_classes (hp : PrimeMod p)
    {u z : Vec (Fin p)} (uz : dot u z = 1) :
    Count (AtClass u z) (p*(p-1)*(p+1)) := by
  apply (count_classes uz hp.count_labels (fun _ h => h)).iff_pred
  intro w
  exact ⟨And.left,fun h => ⟨h,Row.label_valid (class_good uz ⟨w,h⟩)⟩⟩

/-- First take f=t and v=h. Exchanging the two factors is an involution. -/
def Label.Bad (c : R) (l : Label R) : Prop := l.Valid ∧ c*l.a*l.D = l.t

theorem bad_equation {c : R} {l : Label R} (b : l.Bad c) :
    c*(l.t*l.h-1) = l.a*l.t := by
  obtain ⟨h,he⟩ := b
  unfold Label.Valid at h
  grind

theorem PrimeMod.bad_a_ne (hp : PrimeMod p) {c : Fin p} {l : Label (Fin p)}
    (b : l.Bad c) : l.a ≠ 0 := by
  obtain ⟨v,e⟩ := b
  unfold Label.Valid at v
  have hn := hp.one_ne_zero
  grind

theorem bad_t_ne {c : R} {l : Label R}
    (hc : c ≠ 0) (b : l.Bad c) : l.t ≠ 0 := by
  have e := bad_equation b
  grind

theorem PrimeMod.count_bad_nonzero (hp : PrimeMod p) {c : Fin p} (hc : c ≠ 0) :
    Count (Label.Bad c) ((p-1)*(p-1)) := by
  apply ((Count.nonzeroFin p).prod (Count.nonzeroFin p)).via (fun l => (l.a,l.t))
  · exact fun _ b => ⟨hp.bad_a_ne b,bad_t_ne hc b⟩
  · rintro ⟨a,t⟩ ⟨ha,ht⟩
    obtain ⟨D,eq⟩ := hp.solve (hp.mul_ne hc ha) t
    obtain ⟨h,eh⟩ := hp.solve ht (1+a*a*D)
    exact ⟨⟨a,D,t,h⟩,⟨eh,eq⟩,rfl⟩
  · rintro ⟨a,D,t,h⟩ ⟨a',D',t',h'⟩ b b' eq
    have ha := hp.bad_a_ne b
    have ht := bad_t_ne hc b
    simp only [Label.Bad,Label.Valid,Prod.mk.injEq,Label.mk.injEq] at *
    have dd := hp.cancel (y:=D) (z:=D') (hp.mul_ne hc ha) (by grind)
    exact ⟨eq.1,dd,eq.2,hp.cancel ht (by grind)⟩

theorem PrimeMod.count_bad_zero (hp : PrimeMod p) :
    Count (Label.Bad (0 : Fin p)) ((p-1)*p) := by
  apply ((Count.nonzeroFin p).prod (Count.allFin p)).via (fun l => (l.a,l.h))
  · exact fun _ b => ⟨hp.bad_a_ne b,trivial⟩
  · rintro ⟨a,h⟩ ⟨ha,_⟩
    obtain ⟨D,eq⟩ := hp.solve (hp.mul_ne ha ha) (-1)
    refine ⟨⟨a,D,0,h⟩,?_,rfl⟩
    simp only [Label.Bad,Label.Valid]
    grind
  · rintro ⟨a,D,t,h⟩ ⟨a',D',t',h'⟩ b b' eq
    have ha := hp.bad_a_ne b
    simp only [Label.Bad,Label.Valid,Prod.mk.injEq,Label.mk.injEq] at *
    exact ⟨eq.1,hp.cancel (hp.mul_ne ha ha) (by grind),by grind,eq.2⟩

def Label.swap (l : Label R) : Label R := ⟨l.a,l.D,l.h,l.t⟩

theorem Label.swap_valid (l : Label R) : l.swap.Valid ↔ l.Valid := by
  simp only [Valid,swap]
  grind

def Forbidden (c : R) (useH : Bool) (l : Label R) : Prop :=
  l.Valid ∧ c*l.a*l.D = if useH then l.h else l.t

theorem count_either {c : R} {n : Nat} (h : Count (Label.Bad c) n) (useH : Bool) :
    Count (Forbidden c useH) n := by
  cases useH
  · exact h
  · apply h.via Label.swap
    · exact fun l hl => ⟨l.swap_valid.mpr hl.1,hl.2⟩
    · exact fun l hl => ⟨l.swap,⟨l.swap_valid.mpr hl.1,hl.2⟩,rfl⟩
    · exact fun _ _ _ _ eq => congrArg Label.swap eq

def forbiddenCount (p : Nat) (c : Fin p) [NeZero p] : Nat :=
  if c = 0 then (p-1)*p else (p-1)*(p-1)

theorem PrimeMod.count_forbidden (hp : PrimeMod p) (c : Fin p) (useH : Bool) :
    Count (Forbidden c useH) (forbiddenCount p c) := by
  apply count_either
  unfold forbiddenCount
  split
  · rename_i h
    rw [h]
    exact hp.count_bad_zero
  · rename_i h
    exact hp.count_bad_nonzero h

theorem PrimeMod.count_forbidden_classes (hp : PrimeMod p)
    {u z : Vec (Fin p)} (uz : dot u z = 1) (c : Fin p) (useH : Bool) :
    Count (fun w => AtClass u z w ∧ Forbidden c useH w.label) (forbiddenCount p c) :=
  count_classes uz (hp.count_forbidden c useH) (fun _ h => h.1)

/-- The proportions with denominators cleared. Both class counts are actual
finite cardinalities. When c=0 the fraction is 1/(p+1); otherwise it is
(p-1)/(p(p+1)). The Boolean selects the complementary factor h or t. -/
theorem prime_proportion (hp : PrimeMod p)
    {u z : Vec (Fin p)} (uz : dot u z = 1) (c : Fin p) (useH : Bool) :
    ∃ total bad : Nat, Count (AtClass u z) total ∧
      Count (fun w => AtClass u z w ∧ Forbidden c useH w.label) bad ∧ 0 < total ∧
      (c = 0 → bad*(p+1) = total) ∧ (c ≠ 0 → bad*(p*(p+1)) = total*(p-1)) := by
  refine ⟨_,_,hp.count_all_classes uz,hp.count_forbidden_classes uz c useH,?_,?_,?_⟩
  · have pos := hp.1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · intro hc
    rw [forbiddenCount,ite_eq_left hc]
    grind
  · intro hc
    rw [forbiddenCount,ite_eq_right hc]
    grind

/-! General modulus. Count primitive columns by sieving out the common
prime divisors of their two entries and the modulus. -/

section PrimitiveColumns
attribute [local instance] Semiring.natCast

private theorem gcd_lin (a b : Nat) :
    ∃ s t : R, (Nat.cast a)*s + (Nat.cast b)*t = Nat.cast (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 n =>
    refine ⟨0,1,?_⟩
    rw [Nat.gcd_zero_left]
    grind
  | H1 m n _ ih =>
    obtain ⟨s,t,e⟩ := ih
    refine ⟨t-Nat.cast (n/m)*s,s,?_⟩
    have h := congrArg (fun w : Nat => (Nat.cast w : R)) (Nat.mod_add_div n m)
    rw [Semiring.natCast_add,Semiring.natCast_mul] at h
    rw [Nat.gcd_rec]
    grind

variable {k : Nat} [NeZero k]

theorem primitive_of_gcd (x : Vec (Fin k))
    (h : Nat.gcd (Nat.gcd x.i.val x.j.val) k = 1) : Primitive x := by
  obtain ⟨s,t,e⟩ := gcd_lin (R:=Fin k) x.i.val x.j.val
  obtain ⟨u,v,d⟩ := gcd_lin (R:=Fin k) (Nat.gcd x.i.val x.j.val) k
  have cast (a : Fin k) : (Nat.cast a.val : Fin k) = a :=
    Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have ck : (Nat.cast k : Fin k) = 0 := Fin.ext (Nat.mod_self k)
  rw [cast,cast] at e
  rw [h,ck,Semiring.natCast_one,← e] at d
  refine ⟨⟨-(t*u),s*u⟩,?_⟩
  simp only [wedge]
  grind

theorem primitive_avoids {x : Vec (Fin k)} (hx : Primitive x) {q : Nat}
    (hq : PrimeMod q) (qk : q ∣ k) : ¬(q ∣ x.i.val ∧ q ∣ x.j.val) := by
  obtain ⟨y,h⟩ := hx
  intro hd
  have e : x.i*y.j + x.j*(-y.i) = 1 := by
    unfold wedge at h
    grind
  have vl := congrArg Fin.val e
  rw [Fin.val_add,Fin.val_mul,Fin.val_mul] at vl
  have m := Nat.dvd_mod_iff (m:=x.i.val*y.j.val) qk
  have n := Nat.dvd_mod_iff (m:=x.j.val*(-y.i).val) qk
  have s := Nat.dvd_add (m.mpr (Nat.dvd_trans hd.1 (Nat.dvd_mul_right _ _)))
    (n.mpr (Nat.dvd_trans hd.2 (Nat.dvd_mul_right _ _)))
  have one := (Nat.dvd_mod_iff qk).mpr s
  rw [vl] at one
  change q ∣ 1 % k at one
  have qq := Nat.dvd_one.mp ((Nat.dvd_mod_iff qk).mp one)
  have gt := hq.1
  omega

end PrimitiveColumns

private theorem prime_divisor (d : Nat) (hd : 1 < d) : ∃ q, PrimeMod q ∧ q ∣ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : ∀ b, b ∣ d → b = 1 ∨ b = d
    · exact ⟨d,⟨hd,h⟩,Nat.dvd_refl _⟩
    · apply Classical.byContradiction
      intro no
      apply h
      intro b bd
      by_cases e : b = 1
      · exact Or.inl e
      by_cases f : b = d
      · exact Or.inr f
      have pos := Nat.pos_of_dvd_of_pos bd (by omega)
      obtain ⟨q,hq,qb⟩ := ih b (Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) bd) f)
        (by omega)
      exact False.elim (no ⟨q,hq,Nat.dvd_trans qb bd⟩)

def Avoid {k : Nat} (L : List Nat) (x : Vec (Fin k)) : Prop :=
  ∀ q ∈ L, ¬(q ∣ x.i.val ∧ q ∣ x.j.val)

noncomputable def primeDivisors (k : Nat) : List Nat := by
  classical
  exact (List.range (k+1)).filter fun q => decide (PrimeMod q ∧ q ∣ k)

theorem primeDivisors_mem {k : Nat} (hk : 0 < k) (q : Nat) :
    q ∈ primeDivisors k ↔ PrimeMod q ∧ q ∣ k := by
  classical
  rw [primeDivisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hk h.2),h⟩⟩

theorem primeDivisors_nodup (k : Nat) : (primeDivisors k).Nodup := by
  unfold primeDivisors
  exact List.nodup_range.sublist List.filter_sublist

theorem primitive_iff_avoid {k : Nat} [NeZero k] (x : Vec (Fin k)) :
    Primitive x ↔ Avoid (primeDivisors k) x := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  constructor
  · intro hx q hq
    obtain ⟨pr,d⟩ := (primeDivisors_mem hk q).mp hq
    exact primitive_avoids hx pr d
  · intro avoid
    apply primitive_of_gcd
    let g := Nat.gcd x.i.val x.j.val
    have pos := Nat.gcd_pos_of_pos_right g hk
    change Nat.gcd g k = 1
    apply Classical.byContradiction
    intro ne
    obtain ⟨q,hq,d⟩ := prime_divisor (Nat.gcd g k) (by omega)
    have qk := Nat.dvd_trans d (Nat.gcd_dvd_right _ _)
    have qg := Nat.dvd_trans d (Nat.gcd_dvd_left _ _)
    exact avoid q ((primeDivisors_mem hk q).mpr ⟨hq,qk⟩)
      ⟨Nat.dvd_trans qg (Nat.gcd_dvd_left _ _),Nat.dvd_trans qg (Nat.gcd_dvd_right _ _)⟩

theorem Count.unique {α : Type} {P : α → Prop} {m n : Nat}
    (a : Count P m) (b : Count P n) : m = n := by
  obtain ⟨l,ml,nl,rfl⟩ := a
  obtain ⟨r,mr,nr,rfl⟩ := b
  exact Nat.le_antisymm
    (nl.length_le_of_subset fun x h => (mr x).mpr ((ml x).mp h))
    (nr.length_le_of_subset fun x h => (ml x).mpr ((mr x).mp h))

theorem Count.subset {α : Type} {P Q : α → Prop} {n : Nat}
    (a : Count P n) (le : ∀ x, Q x → P x) : ∃ m, Count Q m := by
  classical
  obtain ⟨l,ml,nl,_⟩ := a
  let r := l.filter fun x => decide (Q x)
  refine ⟨r.length,r,fun x => ?_,nl.sublist List.filter_sublist,rfl⟩
  rw [List.mem_filter,decide_eq_true_eq,ml]
  exact ⟨And.right,fun h => ⟨le x h,h⟩⟩

theorem count_vectors (k : Nat) : Count (fun _ : Vec (Fin k) => True) (k*k) := by
  apply ((Count.allFin k).prod (Count.allFin k)).via (fun x => (x.i,x.j))
  · exact fun _ _ => ⟨trivial,trivial⟩
  · exact fun y _ => ⟨⟨y.1,y.2⟩,trivial,rfl⟩
  · intro x y _ _ e
    exact vec_eq (congrArg Prod.fst e) (congrArg Prod.snd e)

omit [NeZero p] in
theorem PrimeMod.coprime_other {q : Nat} (hp : PrimeMod p) (hq : PrimeMod q)
    (ne : p ≠ q) : Nat.Coprime q p := by
  rcases hq.2 _ (Nat.gcd_dvd_left q p) with h | h
  · exact h
  · have d := Nat.gcd_dvd_right q p
    rw [h] at d
    rcases hp.2 q d with q1 | qp
    · have gt := hq.1
      omega
    · exact False.elim (ne qp.symm)

section Sieve
variable {k r s : Nat}

def scaleFin (h : k = r*s) (hr : 0 < r) (x : Fin s) : Fin k :=
  ⟨r*x.val,by rw [h]; exact Nat.mul_lt_mul_of_pos_left x.isLt hr⟩

def scaleVec (h : k = r*s) (hr : 0 < r) (x : Vec (Fin s)) : Vec (Fin k) :=
  ⟨scaleFin h hr x.i,scaleFin h hr x.j⟩

theorem scale_inj (h : k = r*s) (hr : 0 < r) : Function.Injective (scaleVec h hr) := by
  intro x y e
  exact vec_eq
    (Fin.ext (Nat.mul_left_cancel hr (congrArg (fun v => v.i.val) e)))
    (Fin.ext (Nat.mul_left_cancel hr (congrArg (fun v => v.j.val) e)))

theorem scale_onto (h : k = r*s) (hr : 0 < r) (x : Fin k) (d : r ∣ x.val) :
    ∃ y : Fin s, scaleFin h hr y = x := by
  have lt : x.val/r < s := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [Nat.mul_div_cancel' d,← h]
    exact x.isLt
  exact ⟨⟨x.val/r,lt⟩,Fin.ext (Nat.mul_div_cancel' d)⟩

def Both (r : Nat) (x : Vec (Fin k)) : Prop := r ∣ x.i.val ∧ r ∣ x.j.val

theorem avoid_scale (h : k = r*s) (hr : PrimeMod r) {L : List Nat}
    (cop : ∀ q ∈ L, Nat.Coprime q r) (x : Vec (Fin s)) :
    Avoid L (scaleVec h (Nat.lt_trans Nat.zero_lt_one hr.1) x) ↔ Avoid L x := by
  have aux (q : Nat) (mem : q ∈ L) (b : Nat) : q ∣ r*b ↔ q ∣ b :=
    ⟨(cop q mem).dvd_of_dvd_mul_left,fun d => Nat.dvd_trans d (Nat.dvd_mul_left _ _)⟩
  constructor
  · intro ok q mem bad
    exact ok q mem ⟨(aux q mem _).mpr bad.1,(aux q mem _).mpr bad.2⟩
  · intro ok q mem bad
    exact ok q mem ⟨(aux q mem _).mp bad.1,(aux q mem _).mp bad.2⟩

theorem count_removed (h : k = r*s) (hr : PrimeMod r) {L : List Nat}
    (cop : ∀ q ∈ L, Nat.Coprime q r) {n : Nat}
    (small : Count (Avoid (k:=s) L) n) :
    Count (fun x : Vec (Fin k) => Avoid L x ∧ Both r x) n := by
  have rp := Nat.lt_trans Nat.zero_lt_one hr.1
  have aux (x : Vec (Fin s)) : Both r (scaleVec h rp x) :=
    ⟨Nat.dvd_mul_right r x.i.val,Nat.dvd_mul_right r x.j.val⟩
  have via : Count (fun x : Vec (Fin k) => Avoid L x ∧ Both r x) n := by
    obtain ⟨l,ml,nd,len⟩ := small
    refine ⟨l.map (scaleVec h rp),fun x => ?_,?_,by rw [List.length_map,len]⟩
    · rw [List.mem_map]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨(avoid_scale h hr cop y).mpr ((ml y).mp hy),aux y⟩
      · rintro ⟨ok,d⟩
        obtain ⟨i,ei⟩ := scale_onto h rp x.i d.1
        obtain ⟨j,ej⟩ := scale_onto h rp x.j d.2
        have e : scaleVec h rp ⟨i,j⟩ = x := vec_eq ei ej
        exact ⟨⟨i,j⟩,(ml _).mpr ((avoid_scale h hr cop _).mp (e.symm ▸ ok)),e⟩
    · exact List.Pairwise.map (R:=fun x y => x ≠ y) _
        (fun _ _ ne eq => ne (scale_inj h rp eq)) nd
  exact via

def numer : List Nat → Nat
  | [] => 1
  | q::L => (q*q-1)*numer L

def denom : List Nat → Nat
  | [] => 1
  | q::L => (q*q)*denom L

private theorem sieve_arithmetic {n a b N D : Nat}
    (hr : 1 < r) (h : k = r*s) (step : n+b = a)
    (big : a*D = k*k*N) (small : b*D = s*s*N) :
    n*(r*r*D) = k*k*((r*r-1)*N) := by
  have pos : 1 ≤ r*r := Nat.mul_pos (by omega) (by omega)
  have e := Nat.sub_add_cancel pos
  have bb : b*(r*r*D) = k*k*N := by
    calc
      _ = r*r*(b*D) := by grind
      _ = _ := by rw [small,h]; grind
  apply Nat.add_right_cancel (m:=k*k*N)
  calc
    _ = n*(r*r*D) + b*(r*r*D) := by rw [bb]
    _ = r*r*((n+b)*D) := by grind
    _ = k*k*((r*r-1+1)*N) := by rw [step,big,e]; grind
    _ = _ := by grind

theorem sieve_count (L : List Nat) (nd : L.Nodup)
    (fac : ∀ q ∈ L, PrimeMod q ∧ q ∣ k) :
    ∃ n, Count (Avoid (k:=k) L) n ∧ n*denom L = k*k*numer L := by
  induction L generalizing k with
  | nil =>
    exact ⟨k*k,(count_vectors k).iff_pred (by simp [Avoid]),rfl⟩
  | cons r L ih =>
    obtain ⟨nr,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hr,rk⟩ := fac r List.mem_cons_self
    obtain ⟨s,h⟩ := rk
    have tail : ∀ q ∈ L, PrimeMod q ∧ q ∣ k :=
      fun q hq => fac q (List.mem_cons_of_mem r hq)
    have cop : ∀ q ∈ L, Nat.Coprime q r := by
      intro q hq
      exact hr.coprime_other (tail q hq).1 (fun e => nr (e.symm ▸ hq))
    have rest : ∀ q ∈ L, PrimeMod q ∧ q ∣ s := by
      intro q hq
      obtain ⟨pr,qk⟩ := tail q hq
      rw [h] at qk
      exact ⟨pr,(cop q hq).dvd_of_dvd_mul_left qk⟩
    obtain ⟨a,ca,ea⟩ := ih nd tail
    obtain ⟨b,cb,eb⟩ := ih nd rest
    have removed := count_removed h hr cop cb
    have keep (x : Vec (Fin k)) : Avoid (r::L) x ↔ Avoid L x ∧ ¬Both r x := by
      simp only [Avoid,Both,List.mem_cons]
      grind
    obtain ⟨n,cn⟩ := ca.subset (Q:=Avoid (r::L)) (fun x hx => ((keep x).mp hx).1)
    have sum := cn.disjoint_add removed (fun x hx bad => ((keep x).mp hx).2 bad.2)
    have add : n+b = a := Count.unique (sum.iff_pred (Q:=Avoid L) (by
      intro x
      rw [keep]
      grind)) ca
    exact ⟨n,cn,sieve_arithmetic hr.1 h add ea eb⟩

end Sieve

theorem primitive_count (k : Nat) [NeZero k] :
    ∃ n, Count (Primitive (R:=Fin k)) n ∧
      n*denom (primeDivisors k) = k*k*numer (primeDivisors k) := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨n,cn,e⟩ := sieve_count (k:=k) (primeDivisors k) (primeDivisors_nodup k)
    (fun q hq => (primeDivisors_mem pos q).mp hq)
  exact ⟨n,cn.iff_pred (fun x => (primitive_iff_avoid x).symm),e⟩

theorem count_class_fibre {k : Nat} [NeZero k] (u z x : Vec (Fin k)) (hx : Primitive x) :
    Count (fun w => AtClass u z w ∧ w.x = x) k := by
  obtain ⟨y,h⟩ := hx
  let P : Basis (Fin k) := ⟨x,y⟩
  have hp : P.Oriented := h
  apply (Count.allFin k).via (fun w => w.M.val y)
  · exact fun _ _ => trivial
  · intro s _
    refine ⟨⟨P.matrix u s,x,z⟩,⟨⟨Basis.matrix_ok hp u s,rfl⟩,rfl⟩,?_⟩
    exact congrArg Sym.C (Basis.matrix_pull hp u s)
  · rintro ⟨M,x₁,z₁⟩ ⟨N,x₂,z₂⟩ ⟨⟨um,zm⟩,xm⟩ ⟨⟨un,zn⟩,xn⟩ e
    change x₁ = x at xm
    change x₂ = x at xn
    change z₁ = z at zm
    change z₂ = z at zn
    subst x₁ x₂ z₁ z₂
    have em := Basis.matrix_recovers hp (M:=M) (u:=u) um
    have en := Basis.matrix_recovers hp (M:=N) (u:=u) un
    have eq : M = N := em.symm.trans ((congrArg (P.matrix u) e).trans en)
    rw [eq]

theorem count_labels_from_classes {u z : Vec R} (uz : dot u z = 1) {n : Nat}
    (h : Count (AtClass u z) n) : Count (Label.Valid (R:=R)) n := by
  apply h.via (fun l => l.place u z)
  · exact fun l hl => ⟨Label.place_u hl uz,l.place_z u z⟩
  · intro w hw
    have ok := class_good uz (⟨w,hw⟩ : Classes u z)
    have ww : w.Good := ok
    have back := Row.place_inverse ww
    rw [hw.1,hw.2] at back
    exact ⟨w.label,Row.label_valid ww,back⟩
  · intro l r hl hr e
    exact (Label.place_label hl uz).symm.trans
      ((congrArg Row.label e).trans (Label.place_label hr uz))

/-- For every positive k, both finite sets have cardinality N with
N ∏_{q|k} q² = k³ ∏_{q|k} (q²-1), the products running over distinct
prime divisors. The zero ring (k = 1) has one class. -/
theorem class_product {k : Nat} [NeZero k] {u z : Vec (Fin k)} (uz : dot u z = 1) :
    ∃ N, Count (AtClass u z) N ∧ Count (Label.Valid (R:=Fin k)) N ∧
      N * denom (primeDivisors k) = k*k*k * numer (primeDivisors k) := by
  obtain ⟨n,cn,eq⟩ := primitive_count k
  have total : Count (AtClass u z) (n*k) :=
    cn.fibre Row.x (fun w hw => primitive_of_class uz ⟨w,hw⟩) (count_class_fibre u z)
  refine ⟨n*k,total,count_labels_from_classes uz total,?_⟩
  calc
    _ = (n*denom (primeDivisors k))*k := by grind
    _ = _ := by rw [eq]; grind

theorem label_product (k : Nat) [NeZero k] :
    ∃ N, Count (Label.Valid (R:=Fin k)) N ∧
      N * denom (primeDivisors k) = k*k*k * numer (primeDivisors k) := by
  let v : Vec (Fin k) := ⟨1,0⟩
  have h : dot v v = 1 := by simp only [v,dot]; grind
  obtain ⟨N,_,hn,e⟩ := class_product h
  exact ⟨N,hn,e⟩

/-! Reduction over the integers. A minimum of the trace over unimodular
bases exists because the form is positive. The unit shears force the
off-diagonal bound. This avoids assuming a reduction algorithm. -/

def Positive (M : Sym Int) : Prop := 0 < M.A ∧ 0 < M.det

def Reduced (M : Sym Int) : Prop :=
  2*(M.B.natAbs : Int) ≤ M.A ∧ M.A ≤ M.C

private theorem square_nn (x : Int) : 0 ≤ x*x := by
  by_cases h : x < 0
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · exact Int.mul_nonneg (by omega) (by omega)

private theorem square_pos {x : Int} (h : x ≠ 0) : 0 < x*x := by
  have z := square_nn x
  have ne := Int.mul_ne_zero h h
  omega

theorem Label.positive_star {l : Label Int} (v : l.Valid) (t : 0 < l.t) (d : 0 < l.D) :
    Positive l.star.M := by
  have e : l.star.M.det = l.D := congrArg Label.D (Label.star_label v)
  exact ⟨t,by rw [e]; exact d⟩

theorem Sym.complete_square (M : Sym R) (x : Vec R) :
    M.A*M.val x = (M.A*x.i+M.B*x.j)*(M.A*x.i+M.B*x.j)+M.det*(x.j*x.j) := by
  simp only [val,pair,mv,dot,det]
  grind

theorem Positive.value {M : Sym Int} (h : Positive M) {x : Vec Int}
    (nz : x ≠ ⟨0,0⟩) : 0 < M.val x := by
  apply Int.pos_of_mul_pos_right _ h.1
  rw [Sym.complete_square]
  by_cases j : x.j = 0
  · have i : x.i ≠ 0 := by
      intro e
      exact nz (vec_eq e j)
    have ne := Int.mul_ne_zero (Int.ne_of_gt h.1) i
    simpa [j] using square_pos ne
  · have pos := Int.mul_pos h.2 (square_pos j)
    have nn := square_nn (M.A*x.i+M.B*x.j)
    omega

theorem Positive.pull {M : Sym Int} (h : Positive M) {P : Basis Int} (hp : P.Oriented) :
    Positive (M.pull P) := by
  refine ⟨h.value (x:=P.p) ?_,by rw [M.det_oriented hp]; exact h.2⟩
  intro e
  simp [Basis.Oriented,Basis.det,wedge,e] at hp

theorem Positive.last {M : Sym Int} (h : Positive M) : 0 < M.C := by
  have nn := square_nn M.B
  have d := h.2
  unfold Sym.det at d
  exact Int.pos_of_mul_pos_right (by omega) h.1

private theorem least_basis (f : Basis Int → Nat) :
    ∃ P : Basis Int, P.Oriented ∧ ∀ Q : Basis Int, Q.Oriented → f P ≤ f Q := by
  have aux (n : Nat) (hn : ∃ P : Basis Int, P.Oriented ∧ f P = n) :
      ∃ P : Basis Int, P.Oriented ∧ ∀ Q : Basis Int, Q.Oriented → f P ≤ f Q := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨P,hp,h⟩ := hn
      by_cases small : ∃ Q : Basis Int, Q.Oriented ∧ f Q < n
      · obtain ⟨Q,hq,lt⟩ := small
        exact ih _ lt ⟨Q,hq,rfl⟩
      · refine ⟨P,hp,fun Q hq => ?_⟩
        have ge : ¬f Q < n := fun lt => small ⟨Q,hq,lt⟩
        omega
  exact aux _ ⟨Basis.one,rfl,rfl⟩

def turn : Basis Int := ⟨⟨0,1⟩,⟨-1,0⟩⟩

theorem turn_oriented : turn.Oriented := rfl

theorem turn_formula (M : Sym Int) : M.pull turn = ⟨M.C,-M.B,M.A⟩ := by
  apply sym_eq <;> simp only [Sym.pull,Sym.val,Sym.pair,Sym.mv,dot,turn] <;> grind

def trace (M : Sym Int) : Int := M.A + M.C

theorem reduced_basis {M : Sym Int} (h : Positive M) :
    ∃ P : Basis Int, P.Oriented ∧ Positive (M.pull P) ∧ Reduced (M.pull P) := by
  obtain ⟨P,hp,least⟩ := least_basis fun Q => (trace (M.pull Q)).toNat
  have best (Q : Basis Int) (hq : Q.Oriented) : trace (M.pull P) ≤ trace (M.pull Q) := by
    have e := least Q hq
    have a := (h.pull hq).1
    have c := (h.pull hq).last
    unfold trace at *
    omega
  have select : ∃ Q : Basis Int, Q.Oriented ∧ (M.pull Q).A ≤ (M.pull Q).C ∧
      trace (M.pull Q) = trace (M.pull P) := by
    by_cases e : (M.pull P).A ≤ (M.pull P).C
    · exact ⟨P,hp,e,rfl⟩
    · refine ⟨P.mul turn,hp.mul turn_oriented,?_⟩
      rw [← Sym.pull_comp,turn_formula]
      simp only [trace]
      omega
  obtain ⟨Q,hq,diag,tr⟩ := select
  have lower (s : Int) :
      trace (M.pull Q) ≤ trace ((M.pull Q).pull (shear s)) := by
    rw [tr,Sym.pull_comp]
    exact best _ (hq.mul (shear_oriented s))
  have plus := lower 1
  have minus := lower (-1)
  simp [trace,shear_formula] at plus minus
  exact ⟨Q,hq,h.pull hq,by omega,diag⟩

theorem Reduced.coercive {M : Sym Int} (h : Positive M) (red : Reduced M)
    (x : Vec Int) : M.A*(x.i*x.i+x.j*x.j) ≤ 2*M.val x := by
  have a := h.1
  have bound := red.1
  have tail := Int.mul_nonneg (Int.sub_nonneg_of_le red.2) (square_nn x.j)
  by_cases pos : 0 ≤ x.i*x.j
  · have cross := Int.mul_nonneg (a:=M.A+2*M.B) (by omega) pos
    have sq := Int.mul_nonneg (Int.le_of_lt a) (square_nn (x.i-x.j))
    have e : 2*M.val x = M.A*(x.i*x.i+x.j*x.j)+M.A*((x.i-x.j)*(x.i-x.j))+
        2*((M.A+2*M.B)*(x.i*x.j))+2*((M.C-M.A)*(x.j*x.j)) := by
      simp only [Sym.val,Sym.pair,Sym.mv,dot]
      grind
    omega
  · have cross := Int.mul_nonneg (a:=M.A-2*M.B) (b:=-(x.i*x.j)) (by omega) (by omega)
    have sq := Int.mul_nonneg (Int.le_of_lt a) (square_nn (x.i+x.j))
    have e : 2*M.val x = M.A*(x.i*x.i+x.j*x.j)+M.A*((x.i+x.j)*(x.i+x.j))+
        2*((M.A-2*M.B)*(-(x.i*x.j)))+2*((M.C-M.A)*(x.j*x.j)) := by
      simp only [Sym.val,Sym.pair,Sym.mv,dot]
      grind
    omega

theorem Reduced.shortest {M : Sym Int} (h : Positive M) (red : Reduced M)
    (x : Vec Int) (ne : x ≠ ⟨0,0⟩) : M.A ≤ M.val x := by
  by_cases i : x.i = 0
  · have j : x.j ≠ 0 := fun he => ne (vec_eq i he)
    have e : M.val x = M.C*(x.j*x.j) := by
      simp only [Sym.val,Sym.pair,Sym.mv,dot,i]
      grind
    have ge := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x.j*x.j from square_pos j)
      (Int.le_of_lt h.last)
    have diag := red.2
    omega
  by_cases j : x.j = 0
  · have e : M.val x = M.A*(x.i*x.i) := by
      simp only [Sym.val,Sym.pair,Sym.mv,dot,j]
      grind
    have ge := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x.i*x.i from square_pos i)
      (Int.le_of_lt h.1)
    omega
  have xi := square_pos i
  have xj := square_pos j
  have ge := Int.mul_le_mul_of_nonneg_left (show 2 ≤ x.i*x.i+x.j*x.j by omega)
    (Int.le_of_lt h.1)
  have coerc := red.coercive h x
  omega

theorem reduced_shortest {M : Sym Int} (h : Positive M) :
    ∃ P : Basis Int, P.Oriented ∧ Reduced (M.pull P) ∧ P.p ≠ ⟨0,0⟩ ∧
      ∀ x : Vec Int, x ≠ ⟨0,0⟩ → M.val P.p ≤ M.val x := by
  obtain ⟨P,hp,pos,red⟩ := reduced_basis h
  refine ⟨P,hp,red,?_,?_⟩
  · intro e
    simp [Basis.Oriented,Basis.det,wedge,e] at hp
  · intro x ne
    have nz : P.adj.act x ≠ ⟨0,0⟩ := by
      intro e
      have eq := hp.cancel x
      rw [e] at eq
      apply ne
      rw [← eq]
      apply vec_eq <;> simp [Basis.act,lin]
    have le := red.shortest pos _ nz
    rw [Sym.val,Sym.pull_pair,hp.cancel] at le
    exact le

theorem Reduced.det_bounds {M : Sym Int} (h : Positive M) (red : Reduced M) :
    3*(M.A*M.A) ≤ 3*(M.A*M.C) ∧ 3*(M.A*M.C) ≤ 4*M.det ∧ M.det ≤ M.A*M.C := by
  have a := h.1
  have bound := red.1
  have diag := Int.mul_le_mul_of_nonneg_left red.2 (Int.le_of_lt a)
  have sq := square_nn M.B
  have diff := Int.mul_nonneg (a:=M.A+2*M.B) (b:=M.A-2*M.B) (by omega) (by omega)
  have e : (M.A+2*M.B)*(M.A-2*M.B) = M.A*M.A-4*(M.B*M.B) := by grind
  unfold Sym.det
  omega

theorem Reduced.shear_bounds {M : Sym Int} (h : Positive M) (red : Reduced M)
    {s K : Int} (hs : 0 ≤ s) (lt : s < K) :
    (M.pull (shear s)).A = M.A ∧
    ((M.pull (shear s)).B.natAbs : Int) ≤ K*M.A ∧
    M.C ≤ (M.pull (shear s)).C ∧ (M.pull (shear s)).C ≤ M.C+K*K*M.A ∧
    (M.pull (shear s)).det = M.det := by
  have ha := h.1
  have hb := red.1
  have sa := Int.mul_nonneg hs (Int.le_of_lt ha)
  have sk := Int.mul_le_mul_of_nonneg_right (show s+1 ≤ K by omega) (Int.le_of_lt ha)
  rw [Int.add_mul,Int.one_mul] at sk
  have ka := Int.mul_nonneg (a:=K) (by omega) (Int.le_of_lt ha)
  have top : 2*s*M.B+s*s*M.A ≤ K*K*M.A := by
    calc
      _ = s*(2*M.B+s*M.A) := by grind
      _ ≤ s*(K*M.A) := Int.mul_le_mul_of_nonneg_left (by omega) hs
      _ ≤ K*(K*M.A) := Int.mul_le_mul_of_nonneg_right (by omega) ka
      _ = _ := by grind
  have low : 0 ≤ 2*s*M.B+s*s*M.A := by
    by_cases z : s = 0
    · simp [z]
    · have ge := Int.mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) (Int.le_of_lt ha)
      rw [Int.one_mul] at ge
      have bound := Int.mul_nonneg (b:=2*M.B+s*M.A) hs (by omega)
      have eq : 2*s*M.B+s*s*M.A = s*(2*M.B+s*M.A) := by grind
      omega
  have d := M.det_oriented (shear_oriented s)
  refine ⟨?_,?_,?_,?_,d⟩ <;> rw [shear_formula] <;> simp only <;> omega

/-- Exactly K distinct integral rows with the original label. -/
theorem shear_family {w : Row Int} (hw : w.Good) (K : Nat) :
    ∃ f : Fin K → Row Int, Function.Injective f ∧
      ∀ s, (f s).Good ∧ (f s).label = w.label ∧
        (f s).M = w.M.pull (shear (s.val : Int)) := by
  refine ⟨fun s => w.change (shear (s.val : Int)),?_,?_⟩
  · intro i j eq
    have h := shear_injective hw (a₁:=(i.val : Int)) (a₂:=(j.val : Int)) eq
    exact Fin.ext (by omega)
  · exact fun s => ⟨Row.change_good hw (shear_oriented _),
      w.change_label (shear_oriented _),rfl⟩

theorem Row.local_grams {w : Row R} (hw : w.Good) :
    (Basis.mk w.x w.z).det = -w.label.a ∧
    w.M.pull ⟨w.x,w.z⟩ = ⟨w.label.t,1,w.label.h⟩ ∧
    (Basis.mk w.x (rot w.u)).det = w.label.t ∧
    w.M.pull ⟨w.x,rot w.u⟩ = ⟨w.label.t,0,w.label.t*w.label.D⟩ := by
  refine ⟨?_,sym_eq rfl hw rfl,?_,sym_eq rfl ?_ (w.M.rot_val w.x)⟩
  · simp only [Basis.det,label]
    grind
  · simp only [Basis.det,wedge,rot,label,Sym.val,Sym.pair,dot,u]
    grind
  · change dot w.u (rot w.u) = 0
    simp only [dot,rot]
    grind

theorem Row.positive {w : Row Int} (hw : w.Good)
    (t : 0 < w.label.t) (d : 0 < w.label.D) : Positive w.M := by
  have h := Label.positive_star (label_valid hw) t d
  have p := h.pull (frame_oriented hw).adj
  have e := congrArg Row.M (from_star hw)
  exact e ▸ (show Positive (w.label.star.change w.frame.adj).M from p)

/-! Closed checks on entries, signs, the degenerate a=0 case, composite
moduli, distinct factor choices and the empty prime product. -/

section Examples

private def lZ : Label Int := ⟨2,5,3,7⟩

example : lZ.Valid := rfl
example : lZ.star.M = ⟨3,10,35⟩ := by decide
example : lZ.star.u = ⟨3,10⟩ := by decide
example : lZ.star.z = ⟨7,-2⟩ := by decide
example : (lZ.star.change (shear (-3))).M = ⟨3,1,2⟩ := by decide
example : (lZ.star.change (shear (-3))).z = ⟨1,-2⟩ := by decide
example : (lZ.star.change ((shear (-3)).mul turn)).M = ⟨2,-1,3⟩ := by decide
example : (lZ.star.change ((shear (-3)).mul turn)).label = lZ := by decide
example : ((Label.mk 0 5 1 1 : Label Int).star.change (shear 4)).label = ⟨0,5,1,1⟩ :=
  by decide
example : ¬(Label.mk 2 5 3 6 : Label Int).Valid := by unfold Label.Valid; decide
example : ¬(Basis.mk ⟨0,1⟩ ⟨1,0⟩ : Basis Int).Oriented := by unfold Basis.Oriented; decide

private def l6 : Label (Fin 6) := ⟨2,2,3,3⟩
private def v6 : Vec (Fin 6) := ⟨1,0⟩

example : l6.Valid := by unfold Label.Valid; decide
example : (l6.place v6 v6).M = ⟨3,2,0⟩ := by decide
example : (l6.place v6 v6).x = ⟨3,2⟩ := by decide
example : (l6.place v6 v6).u = v6 := by decide
example : (l6.place v6 v6).label = l6 := by decide
example : (l6.place v6 v6).z = v6 := by decide

private theorem two_prime : PrimeMod 2 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have le := Nat.le_of_dvd (by decide : 0 < 2) hd
  have pos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
  omega

example : Count (Label.Valid (R:=Fin 2)) 6 := two_prime.count_labels
example : Count (Forbidden (0 : Fin 2) false) 2 := two_prime.count_forbidden 0 false
example : Count (Forbidden (1 : Fin 2) true) 1 := two_prime.count_forbidden 1 true
example : Count (Label.Valid (R:=Fin 1)) 1 := by
  have e : primeDivisors 1 = [] := by
    cases he : primeDivisors 1 with
    | nil => rfl
    | cons q l =>
      have mem : q ∈ primeDivisors 1 := by rw [he]; exact List.mem_cons_self
      obtain ⟨pr,d⟩ := (primeDivisors_mem (by decide : 0 < 1) q).mp mem
      have one := Nat.dvd_one.mp d
      have gt := pr.1
      omega
  obtain ⟨n,h,eq⟩ := label_product 1
  simp [e,numer,denom] at eq
  exact eq ▸ h

end Examples

/-! All public theorems, in source order. -/
#print axioms vec_eq
#print axioms basis_eq
#print axioms sym_eq
#print axioms dot_comm
#print axioms Basis.act_mul
#print axioms Basis.mul_assoc
#print axioms Basis.one_act
#print axioms Basis.one_mul
#print axioms Basis.mul_one
#print axioms Basis.det_mul
#print axioms Basis.adj_adj
#print axioms Basis.adj_mul
#print axioms Basis.Oriented.adj
#print axioms Basis.Oriented.mul
#print axioms Basis.Oriented.left
#print axioms Basis.Oriented.right
#print axioms Basis.Oriented.cancel
#print axioms Basis.Oriented.cancel'
#print axioms Basis.dot_trans
#print axioms Basis.rot_trans
#print axioms Basis.wedge_act
#print axioms Sym.pair_comm
#print axioms Sym.pull_mv
#print axioms Sym.pull_pair
#print axioms Sym.pull_comp
#print axioms Sym.pull_one
#print axioms gram
#print axioms Sym.det_pull
#print axioms Sym.det_oriented
#print axioms Sym.rot_pair
#print axioms Sym.rot_val
#print axioms Row.label_valid
#print axioms Row.change_one
#print axioms Row.change_comp
#print axioms Row.change_u
#print axioms Row.change_good
#print axioms Row.change_label
#print axioms Label.star_u
#print axioms Label.star_good
#print axioms Label.star_label
#print axioms Row.frame_oriented
#print axioms Row.frame_z
#print axioms Row.frame_x
#print axioms Row.hx_sub_z
#print axioms Row.frame_pull
#print axioms Row.canonical
#print axioms Row.from_star
#print axioms Row.frame_change
#print axioms Row.transition_oriented
#print axioms Row.transition_eq
#print axioms Row.transition_unique
#print axioms Row.free
#print axioms one_free_orbit
#print axioms orbit_fibre
#print axioms integral_orbit
#print axioms shear_oriented
#print axioms shear_formula
#print axioms shear_injective
#print axioms baseUZ_oriented
#print axioms Label.normal_u
#print axioms Label.normal_good
#print axioms Label.normal_label
#print axioms Row.normal_pull
#print axioms Row.normal_x
#print axioms Row.normal_z
#print axioms Row.to_normal
#print axioms Label.place_x
#print axioms Label.place_z
#print axioms Label.place_u
#print axioms Label.place_label
#print axioms Row.place_inverse
#print axioms Row.x_eq
#print axioms class_good
#print axioms class_left
#print axioms class_right
#print axioms class_bijection
#print axioms residue_bijection
#print axioms primitive_of_class
#print axioms Basis.trans_inj
#print axioms Basis.matrix_pull
#print axioms Basis.matrix_ok
#print axioms Basis.matrix_recovers
#print axioms matrix_bijection
#print axioms primitive_matrices
#print axioms Count.iff_pred
#print axioms Count.disjoint_add
#print axioms Count.singleton
#print axioms Count.fibre
#print axioms Count.via
#print axioms Count.prod
#print axioms Count.allFin
#print axioms Count.nonzeroFin
#print axioms count_classes
#print axioms PrimeMod.one_ne_zero
#print axioms PrimeMod.coprime
#print axioms PrimeMod.mul_zero
#print axioms PrimeMod.cancel
#print axioms PrimeMod.mul_ne
#print axioms PrimeMod.solve
#print axioms PrimeMod.count_a_zero
#print axioms PrimeMod.count_a_ne
#print axioms PrimeMod.count_labels
#print axioms PrimeMod.count_all_classes
#print axioms bad_equation
#print axioms PrimeMod.bad_a_ne
#print axioms bad_t_ne
#print axioms PrimeMod.count_bad_nonzero
#print axioms PrimeMod.count_bad_zero
#print axioms Label.swap_valid
#print axioms count_either
#print axioms PrimeMod.count_forbidden
#print axioms PrimeMod.count_forbidden_classes
#print axioms prime_proportion
#print axioms primitive_of_gcd
#print axioms primitive_avoids
#print axioms primeDivisors_mem
#print axioms primeDivisors_nodup
#print axioms primitive_iff_avoid
#print axioms Count.unique
#print axioms Count.subset
#print axioms count_vectors
#print axioms PrimeMod.coprime_other
#print axioms scale_inj
#print axioms scale_onto
#print axioms avoid_scale
#print axioms count_removed
#print axioms sieve_count
#print axioms primitive_count
#print axioms count_class_fibre
#print axioms count_labels_from_classes
#print axioms class_product
#print axioms label_product
#print axioms Label.positive_star
#print axioms Sym.complete_square
#print axioms Positive.value
#print axioms Positive.pull
#print axioms Positive.last
#print axioms turn_oriented
#print axioms turn_formula
#print axioms reduced_basis
#print axioms Reduced.coercive
#print axioms Reduced.shortest
#print axioms reduced_shortest
#print axioms Reduced.det_bounds
#print axioms Reduced.shear_bounds
#print axioms shear_family
#print axioms Row.local_grams
#print axioms Row.positive

end Egyptian.Orbit
