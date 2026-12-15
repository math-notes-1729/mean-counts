import EulerRows
import Intervals
import TwoTypes

/-!
The four-coordinate periodic sieve for Type II. A key is (a,c,d,e).
The subtractions in the periodic polynomial are in Fin N, even for
representatives with a zero coordinate. On a positive integer row the
polynomial agrees with Second.num modulo N.
-/
namespace Egyptian.PeriodII

open Egyptian.Finite Egyptian.Density Egyptian.Intervals
open MeanDensity MeanDensity.Composite
set_option maxHeartbeats 1400000

abbrev Key := Second.Key
abbrev W := Nat → Nat → Nat → Nat → Nat

def point (N : Nat) [NeZero N] (a c d e : Nat) : II N :=
  ⟨Fin.ofNat N a,Fin.ofNat N e,Fin.ofNat N d,Fin.ofNat N c⟩

def value {N : Nat} [NeZero N] (m : Nat) (x : II N) : Fin N :=
  (Fin.ofNat N m*x.a*x.c*x.d-1)*x.f - Fin.ofNat N m*x.a*x.a*x.d

def pass {N : Nat} [NeZero N] (m q r : Nat) (x : II N) : Prop :=
  Apart x.a x.c ∧ Apart x.f (x.a*x.d) ∧
  Apart (Fin.ofNat N m) (value m x) ∧ (value m x).val % q = r % q

instance passDec {N : Nat} [NeZero N] (m q r : Nat) (x : II N) : Decidable (pass m q r x) := by
  unfold pass Apart
  infer_instance

def period (N : Nat) [NeZero N] (m q r : Nat) : W :=
  fun a c d e => if pass m q r (point N a c d e) then 1 else 0

/-- The precise factorial cutoff. -/
def sieve (m q r Y : Nat) : W := period (modulus Y) m q r

/-- Here m has no effect on the local tests. The true integer n in
    the interval condition will still be computed at the given m. -/
def unrestricted (Y : Nat) : W := sieve 1 1 0 Y

def Periodic (N : Nat) (w : W) :=
  (∀ a c d e, w (a+N) c d e = w a c d e) ∧
  (∀ a c d e, w a (c+N) d e = w a c d e) ∧
  (∀ a c d e, w a c (d+N) e = w a c d e) ∧
  (∀ a c d e, w a c d (e+N) = w a c d e)

variable {N : Nat} [NeZero N]

theorem periodic (N : Nat) [NeZero N] (m q r : Nat) :
    Periodic N (period N m q r) := by
  have step (x : Nat) : Fin.ofNat N (x+N) = Fin.ofNat N x :=
    Fin.ext (Nat.add_mod_right _ _)
  unfold Periodic period point
  simp only [step,and_self,forall_const]

theorem zero_one (N : Nat) [NeZero N] (m q r a c d e : Nat) :
    period N m q r a c d e = 0 ∨ period N m q r a c d e = 1 := by
  unfold period
  split <;> simp

theorem pass_iff (N : Nat) [NeZero N] (m q r a c d e : Nat) :
    period N m q r a c d e = 1 ↔ pass m q r (point N a c d e) := by
  simp only [period]
  split <;> simp_all

def onKey (w : W) (k : Key) := w k.1 k.2.1 k.2.2.1 k.2.2.2

def within (N : Nat) (k : Key) : Prop :=
  k.1 < N ∧ k.2.1 < N ∧ k.2.2.1 < N ∧ k.2.2.2 < N

def forget {m : Nat} (z : FamilyII N m) : Key :=
  (z.2.val.a.val,z.2.val.c.val,z.2.val.d.val,z.2.val.f.val)

private theorem back (x : Fin N) : Fin.ofNat N x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem row_value {m : Nat} (z : FamilyII N m) :
    z.1 = value m z.2.val := (back z.1).symm.trans z.2.property.1

theorem forget_inj {m : Nat} : Function.Injective (forget (N := N) (m := m)) := by
  intro z z' he
  simp only [forget,Prod.mk.injEq] at he
  have hv : z.2.val = z'.2.val := by
    have ext : ∀ x y : II N, x.a.val=y.a.val → x.c.val=y.c.val →
        x.d.val=y.d.val → x.f.val=y.f.val → x=y := by
      rintro ⟨a,f,d,c⟩ ⟨a',f',d',c'⟩ ha hc hd hf
      exact II.mk.injEq _ _ _ _ _ _ _ _ |>.mpr
        ⟨Fin.ext ha,Fin.ext hf,Fin.ext hd,Fin.ext hc⟩
    exact ext _ _ he.1 he.2.1 he.2.2.1 he.2.2.2
  have ht := (row_value z).trans ((congrArg (value m) hv).trans (row_value z').symm)
  obtain ⟨t,x⟩ := z
  obtain ⟨u,y⟩ := z'
  change t = u at ht
  subst u
  exact congrArg (Sigma.mk t) (Subtype.ext hv)

theorem image_iff (m q r : Nat) (k : Key) :
    (within N k ∧ onKey (period N m q r) k = 1) ↔
    ∃ z : FamilyII N m, z.1.val % q = r % q ∧ forget z = k := by
  constructor
  · rintro ⟨⟨a,c,d,e⟩,hp⟩
    rw [onKey, pass_iff] at hp
    let x := point N k.1 k.2.1 k.2.2.1 k.2.2.2
    have good : II.good m (value m x).val x :=
      ⟨back _,hp.1,hp.2.1,by rw [back];exact hp.2.2.1⟩
    refine ⟨⟨value m x,x,good⟩,hp.2.2.2,?_⟩
    simp only [forget,x,point,Fin.val_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c,
      Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z.2.val.a.isLt,z.2.val.c.isLt,z.2.val.d.isLt,z.2.val.f.isLt⟩,?_⟩
    rw [onKey,pass_iff]
    have h := z.2.property.2
    simp only [point,forget,back]
    have v := row_value z
    refine ⟨h.1,h.2.1,?_,?_⟩
    · have p := h.2.2
      rw [back] at p
      exact (congrArg (Apart (Fin.ofNat N m)) v).mp p
    · exact (congrArg (fun t : Fin N => t.val % q) v).symm.trans hz

theorem keyCount (N : Nat) [NeZero N] (m q r : Nat) :
    Count (fun k => within N k ∧ onKey (period N m q r) k = 1)
      (progressMass N m q r) := by
  have h : Count (fun z : FamilyII N m => z.1.val % q = r % q) (progressMass N m q r) := by
    have b := countFamily (fun x : Fin N => RowII N m x.val) (fun _ _ => True)
      (fun x => mass N m x.val) (fun x => (allModuli N m x.val).2.2)
      (residues N q r) ((List.nodup_finRange _).filter _)
    exact b.congr fun _ => by simp only [residue_list,and_true]
  obtain ⟨l,nd,mem,len⟩ := h
  refine ⟨l.map forget,ndmap nd (fun _ _ _ _ h => forget_inj h),?_,by rw [List.length_map,len]⟩
  intro k
  refine Iff.trans ?_ (image_iff (N := N) m q r k).symm
  simp only [List.mem_map,mem]

#print axioms keyCount

/-- Nested unweighted sums over half-open integer intervals. -/
def box (w : W) (a c d e A C D E : Nat) : Nat :=
  S (fun i => S (fun j => S (fun k => S (w i j k) e E) d D) c C) a A

def cycle (N : Nat) (w : W) := box w 0 0 0 0 N N N N

def rect (a c d e A C D E : Nat) : List Key :=
  cross (List.range' a A) fun _ =>
    cross (List.range' c C) fun _ =>
      cross (List.range' d D) fun _ => List.range' e E

theorem rect_nd (a c d e A C D E : Nat) :
    (rect a c d e A C D E).Nodup :=
  ndcross (List.nodup_range') fun _ => ndcross (List.nodup_range') fun _ =>
    ndcross (List.nodup_range') fun _ => List.nodup_range'

theorem mem_rect {a c d e A C D E : Nat} {k : Key} :
    k ∈ rect a c d e A C D E ↔
    a ≤ k.1 ∧ k.1 < a+A ∧ c ≤ k.2.1 ∧ k.2.1 < c+C ∧
    d ≤ k.2.2.1 ∧ k.2.2.1 < d+D ∧ e ≤ k.2.2.2 ∧ k.2.2.2 < e+E := by
  obtain ⟨i,j,u,v⟩ := k
  have spec (l h x : Nat) : x ∈ List.range' l h ↔ l ≤ x ∧ x < l+h := by
    rw [List.mem_range']
    constructor
    · rintro ⟨q,t,rfl⟩
      simp only [Nat.one_mul]
      omega
    · rintro ⟨hl,hh⟩
      exact ⟨x-l,by omega,by rw [Nat.one_mul];omega⟩
  simp only [rect,mem_cross,spec,and_assoc]

theorem sumCross {X Y : Type} (xs : List X) (ys : X → List Y) (f : X × Y → Nat) :
    ((cross xs ys).map f).sum =
    (xs.map fun x => ((ys x).map fun y => f (x,y)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    unfold cross at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,ih,
      List.map_cons,List.sum_cons,Function.comp_def]

theorem sum_rect (w : W) (a c d e A C D E : Nat) :
    ((rect a c d e A C D E).map (onKey w)).sum = box w a c d e A C D E := by
  simp only [rect,sumCross,onKey,box,S]

theorem cycle_exact (N : Nat) [NeZero N] (m q r : Nat) :
    cycle N (period N m q r) = progressMass N m q r := by
  let s := rect 0 0 0 0 N N N N
  let w := onKey (period N m q r)
  have equiv (k : Key) : k ∈ s ↔ within N k := by
    simp [s,mem_rect,within]
  have len : Count (fun k => within N k ∧ w k = 1)
      (s.filter (fun k => decide (w k = 1))).length := by
    refine ⟨_,(rect_nd _ _ _ _ _ _ _ _).filter _,?_,rfl⟩
    intro k
    simp only [List.mem_filter,decide_eq_true_eq]
    exact and_congr (equiv k) Iff.rfl
  have eq (l : List Key) :
      (l.map w).sum = (l.filter (fun k => decide (w k = 1))).length := by
    induction l with
    | nil => rfl
    | cons k v ih =>
      have t : w k = 0 ∨ w k = 1 := zero_one N m q r _ _ _ _
      rcases t with t|t <;> simp [t,ih,Nat.add_comm]
  rw [cycle,← sum_rect]
  exact (eq s).trans (len.unique (keyCount N m q r))

theorem cycle_rows (m q r Y : Nat) :
    cycle (modulus Y) (sieve m q r Y) = rows m q r Y :=
  cycle_exact _ _ _ _

theorem cycle_density (m q r Y : Nat) :
    (↑q : Rat) * ↑(cycle (modulus Y) (sieve m q r Y)) / (↑(modulus Y) : Rat)^4 =
      rowDensity m q r Y := by rw [cycle_rows];rfl

theorem cycle_euler {q Y : Nat} (hq : q ∣ modulus Y) (m r : Nat) :
    (↑q : Rat) * ↑(cycle (modulus Y) (sieve m q r Y)) =
      (↑(modulus Y) : Rat)^4 * density m q r Y := by
  rw [cycle_rows]
  exact exact_mass hq m r (factorial_smooth Y)
    (fun p pr hp => divides_factorial (by have := ((prime_spec p).mp pr).1;omega) hp)

theorem raw_cycle (Y : Nat) :
    (↑(cycle (modulus Y) (unrestricted Y)) : Rat) =
      (↑(modulus Y) : Rat)^4 * density 1 1 0 Y := by
  simpa only [unrestricted,Rat.natCast_ofNat,Rat.one_mul] using
    cycle_euler (q := 1) (Nat.one_dvd (modulus Y)) 1 0

#print axioms periodic
#print axioms cycle_exact
#print axioms cycle_rows
#print axioms cycle_density
#print axioms cycle_euler
#print axioms raw_cycle

theorem scaleS (t s k : Nat) (w : Nat → Nat) :
    S (fun i => t*w i) s k = t*S w s k := by
  unfold S
  induction List.range' s k with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]

/-- Periodicity survives summing any later coordinates. -/
theorem repeated {N : Nat} {w : W} (h : Periodic N w)
    (a c d e A C D E : Nat) :
    box w a c d e (N*A) (N*C) (N*D) (N*E) =
      A*C*D*E * cycle N w := by
  have dper (i j u : Nat) :
      S (w i j (u+N)) 0 N = S (w i j u) 0 N :=
    congrArg (fun f => S f 0 N) (funext (h.2.2.1 i j u))
  have cper (i v : Nat) :
      S (fun u => S (w i (v+N) u) 0 N) 0 N = S (fun u => S (w i v u) 0 N) 0 N := by
    rw [show w i (v+N) = w i v by funext u t;exact h.2.1 i v u t]
  have aper (x : Nat) :
      S (fun v => S (fun u => S (w (x+N) v u) 0 N) 0 N) 0 N =
      S (fun v => S (fun u => S (w x v u) 0 N) 0 N) 0 N := by
    rw [show w (x+N) = w x by funext v u t; exact h.1 x v u t]
  have e0 (i j k : Nat) : S (w i j k) e (N*E) = E * S (w i j k) 0 N :=
    complete (h.2.2.2 i j k) e E
  have d0 (i j : Nat) : S (fun k => S (w i j k) 0 N) d (N*D) =
      D * S (fun k => S (w i j k) 0 N) 0 N :=
    complete (w := fun k => S (w i j k) 0 N) (dper i j) d D
  have c0 (i : Nat) : S (fun j => S (fun k => S (w i j k) 0 N) 0 N) c (N*C) =
      C * S (fun j => S (fun k => S (w i j k) 0 N) 0 N) 0 N :=
    complete (w := fun j => S (fun k => S (w i j k) 0 N) 0 N) (cper i) c C
  have a0 := complete (w := fun i => S (fun j => S (fun k => S (w i j k) 0 N) 0 N) 0 N)
    aper a A
  unfold cycle box
  simp only [e0,scaleS,d0,c0,a0]
  grind

theorem translated (N : Nat) [NeZero N] (m q r a c d e : Nat) :
    box (period N m q r) a c d e N N N N = progressMass N m q r := by
  simpa only [Nat.mul_one,Nat.one_mul,cycle_exact] using
    repeated (periodic N m q r) a c d e 1 1 1 1

theorem real_period (m q r Y a c d e : Nat) :
    let M := modulus Y
    box (sieve m q r Y) a c d e M M M M = rows m q r Y :=
  translated _ _ _ _ _ _ _ _

#print axioms repeated
#print axioms translated
#print axioms real_period

end Egyptian.PeriodII
