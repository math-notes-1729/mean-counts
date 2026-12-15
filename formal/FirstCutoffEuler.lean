import FirstCutoffRows

/-! Sum of the actual finite c rates over all quadratic classes.
First recover the row with unscaled D. The m-to-one correction comes
only after the restriction m | D. Both orientations use the same proof. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.Density Egyptian.Harmonic
open MeanDensity
open MeanDensity.Composite (Apart FamilyI)
set_option maxHeartbeats 1400000

namespace Euler

variable {Y m q r : Nat}

private theorem back {N : Nat} [NeZero N] (v : Fin N) :
    Fin.ofNat N v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)

/-- Residue of the numerator, with the minus sign interpreted in Fin N. -/
def num {N : Nat} [NeZero N] (b : Box N) (c : Nat) : Fin N :=
  b.a * b.D * Fin.ofNat N c - b.f

/-- Ordinary orientation, f carried by Box.f. -/
def places (m q r : Nat) (b : Box (modulus Y)) :=
  if m ∣ b.D.val then
    (List.range' 0 (modulus Y)).filter
      (fun c => table Y q r b.a.val b.D.val b.f.val (c % modulus Y))
  else []

theorem places_nd (m q r : Nat) (b : Box (modulus Y)) :
    (places m q r b).Nodup := by
  unfold places
  split
  · exact (List.nodup_range' 1).filter _
  · exact List.nodup_nil

theorem places_iff (m q r : Nat) (b : Box (modulus Y)) (c : Nat) :
    c ∈ places m q r b ↔
    c < modulus Y ∧ m ∣ b.D.val ∧
      Apart (Fin.ofNat (modulus Y) c) (b.a*b.f) ∧ (num b c).val % q = r % q := by
  unfold places
  split
  next d =>
    rw [List.mem_filter,List.mem_range'_1,Nat.zero_add]
    by_cases h : c < modulus Y
    · rw [Nat.mod_eq_of_lt h]
      dsimp only [table]
      rw [decide_eq_true_eq]
      simp only [clean,← PeriodII.apart_nat,PeriodII.fmul,back,num]
      grind only
    · grind only
  next d => simp [d]

/-- Projection from the original D-family. The numerator is recoverable. -/
def key {N : Nat} [NeZero N] (z : FamilyI N 1) : Box N × Nat :=
  let v := z.2.val
  (⟨v.a,v.d,v.e,v.f,by
    have h := z.2.property.1
    change v.e*v.f = v.a*v.a*(1*v.d)+1 at h
    rw [h,Fin.one_mul]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_add,Nat.add_comm]⟩, v.c.val)

theorem key_num {N : Nat} [NeZero N] (z : FamilyI N 1) :
    num (key z).1 (key z).2 = z.1 := by
  have h := z.2.property.2.1
  change Fin.ofNat N z.1.val = z.2.val.a*(1*z.2.val.d)*z.2.val.c-z.2.val.f at h
  rw [back,Fin.one_mul] at h
  simp only [num,key,back,h]

theorem key_injective {N : Nat} [NeZero N] : Function.Injective (key (N:=N)) := by
  intro u v e
  have n := (key_num u).symm.trans
    ((congrArg (fun z => num z.1 z.2) e).trans (key_num v))
  have b := congrArg Prod.fst e
  have c : u.2.val.c = v.2.val.c := Fin.ext (congrArg Prod.snd e)
  have g : u.2.val = v.2.val := by
    obtain ⟨i,⟨⟨a,f,d,x,t⟩,p⟩⟩ := u
    obtain ⟨j,⟨⟨a',f',d',x',t'⟩,p'⟩⟩ := v
    exact (Composite.I.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr
      ⟨congrArg Box.a b,congrArg Box.f b,congrArg Box.D b,c,congrArg Box.e b⟩
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  change i = j at n
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext g)

/-- The last Apart test for m=1 is automatic, including for N=1. -/
private theorem unit {N : Nat} [NeZero N] (n : Nat) :
    Apart (Fin.ofNat N 1) (Fin.ofNat N n) :=
  (PeriodII.apart_m (Nat.one_dvd _) n).mpr (Nat.coprime_one_left n)

theorem recover (m q r : Nat) (b : Box (modulus Y)) {c : Nat} (h : c ∈ places m q r b) :
    ∃ z : FamilyI (modulus Y) 1, (z.1.val % q = r % q ∧ m ∣ z.2.val.d.val) ∧
      key z = (b,c) := by
  obtain ⟨lt,d,a,t⟩ := (places_iff m q r b c).mp h
  let n := num b c
  let v : Composite.I (modulus Y) := ⟨b.a,b.f,b.D,Fin.ofNat (modulus Y) c,b.e⟩
  have g : Composite.I.good 1 n.val v := by
    change b.e*b.f = b.a*b.a*(1*b.D)+1 ∧
      Fin.ofNat (modulus Y) n.val = b.a*(1*b.D)*Fin.ofNat (modulus Y) c-b.f ∧
      Apart (Fin.ofNat (modulus Y) c) (b.a*b.f) ∧
      Apart (Fin.ofNat (modulus Y) 1) (Fin.ofNat (modulus Y) n.val)
    refine ⟨?_,?_,a,unit _⟩
    · rw [Fin.one_mul,b.quad]
      apply Fin.ext
      rw [Fin.val_add,Fin.val_add,Nat.add_comm]
    · rw [back,Fin.one_mul]; rfl
  refine ⟨⟨n,v,g⟩,⟨t,d⟩,?_⟩
  apply Prod.ext
  · exact Box.ext rfl rfl rfl rfl
  · exact Nat.mod_eq_of_lt lt

/-- The residue test on n at m is forced, even for nonsquarefree N. -/
theorem unit_at_m (hm : m ∣ modulus Y) (b : Box (modulus Y)) {c : Nat}
    (h : c ∈ places m q r b) : Nat.Coprime m (num b c).val := by
  obtain ⟨z,⟨_,d⟩,e⟩ := recover m q r b h
  have a := (PeriodII.apart_m hm z.1.val).mp (Composite.forced z.2 d)
  have u := key_num z
  rw [e] at u
  exact (congrArg (fun n => Nat.Coprime m n.val) u).mpr a

theorem family (m q r : Nat) {s : List (Box (modulus Y))}
    (nd : s.Nodup) (full : ∀ b, b ∈ s) :
    Count (fun z : FamilyI (modulus Y) 1 => z.1.val % q = r % q ∧ m ∣ z.2.val.d.val)
      (s.map (fun b => (places m q r b).length)).sum := by
  let a := Finite.cross s (places m q r)
  have h : Count (fun w => w ∈ a) (s.map (fun b => (places m q r b).length)).sum :=
    ⟨a,Finite.ndcross nd (places_nd m q r),fun _ => Iff.rfl,Finite.cross_sum _ _⟩
  refine h.projection key ?_ (fun _ _ _ _ e => key_injective e) ?_
  · intro z hz
    refine Finite.mem_cross.mpr ⟨full _,(places_iff _ _ _ _ _).mpr ?_⟩
    refine ⟨z.2.val.c.isLt,hz.2,?_,?_⟩
    · change Apart (Fin.ofNat (modulus Y) z.2.val.c.val) (z.2.val.a*z.2.val.f)
      rw [back]
      exact z.2.property.2.2.1
    · change (num (key z).1 (key z).2).val % q = r % q
      rw [key_num z]
      exact hz.1
  · rintro ⟨b,c⟩ hc
    exact recover m q r b (Finite.mem_cross.mp hc).2

/-- The point tag stores t in Box.e. Exchange e and f exactly when
the numerator uses the short coordinate. -/
def orient {N : Nat} [NeZero N] (side : Bool) (b : Box N) : Box N :=
  if side then ⟨b.a,b.D,b.f,b.e,by rw [Fin.mul_comm,b.quad]⟩ else b

theorem orient_twice {N : Nat} [NeZero N] (side : Bool) (b : Box N) :
    orient side (orient side b) = b := by
  cases side <;> rfl

theorem rate_count (side : Bool) (m q r : Nat) (b : Box (modulus Y)) :
    (↑(modulus Y) : Rat) * classRate side m q r b =
      ↑(places m q r (orient side b)).length := by
  have swap : classRate side m q r b = classRate false m q r (orient side b) := by
    cases side <;> rfl
  rw [swap]
  generalize orient side b = d
  unfold classRate places
  by_cases h : m ∣ d.D.val
  · rw [ite_eq_left h,ite_eq_left h]
    change (↑(modulus Y) : Rat) * (↑(residues Y q r d.a.val d.D.val d.f.val) *
      recp (modulus Y)) = ↑(residues Y q r d.a.val d.D.val d.f.val)
    have a := inverse _ (modulus_pos Y)
    grind
  · rw [ite_eq_right h,ite_eq_right h,List.length_nil,Rat.mul_zero]
    rfl

theorem sum_count (side : Bool) (m q r : Nat) (s : List (Box (modulus Y))) :
    (↑(modulus Y) : Rat) * (s.map (classRate side m q r)).sum =
      ↑(((s.map (orient side)).map (fun b => (places m q r b).length)).sum) := by
  induction s with
  | nil => simp [Rat.mul_zero]
  | cons b s ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.map_cons,List.sum_cons,
      Rat.natCast_add,Rat.mul_add,rate_count,ih]

theorem family_oriented (side : Bool) (m q r : Nat) {s : List (Box (modulus Y))}
    (nd : s.Nodup) (full : ∀ b, b ∈ s) :
    Count (fun z : FamilyI (modulus Y) 1 => z.1.val % q = r % q ∧ m ∣ z.2.val.d.val)
      ((s.map (orient side)).map (fun b => (places m q r b).length)).sum := by
  apply family
  · exact Finite.ndmap nd (fun x _ y _ e =>
      (orient_twice side x).symm.trans ((congrArg (orient side) e).trans (orient_twice side y)))
  · exact fun b => List.mem_map.mpr ⟨orient side b,full _,orient_twice side b⟩

-- Individual classes need not have equal weights in the two directions.
private def sample : Box (modulus 3) := ⟨1,2,1,3,by decide⟩
example : places 2 3 0 (orient false sample) = [] := by decide
example : places 2 3 0 (orient true sample) = [2,5] := by decide
example : places 3 3 0 (orient true sample) = [] := by decide

#print axioms places_nd
#print axioms places_iff
#print axioms key_num
#print axioms key_injective
#print axioms recover
#print axioms unit_at_m
#print axioms family
#print axioms orient_twice
#print axioms rate_count
#print axioms sum_count
#print axioms family_oriented
end Euler

variable {Y m q : Nat}

/-- Exact finite identity on canonical numerator representatives. The
identity itself allows arbitrary q. To interpret the test on integer
outputs or substitute the Euler product one also uses q dividing Y!. -/
theorem classRate_sum (hm : m ∣ modulus Y) (side : Bool) (q r : Nat)
    {s : List (Box (modulus Y))} (nd : s.Nodup) (full : ∀ b, b ∈ s) :
    (↑m : Rat) * ↑(modulus Y) * (s.map (classRate side m q r)).sum =
      ↑(Density.rows m q r Y) := by
  obtain ⟨j,h,e⟩ := (Composite.progressionCounts hm q r).2.2
  have a := (Euler.family_oriented side m q r nd full).unique h
  rw [Rat.mul_assoc,Euler.sum_count,a,Rat.mul_comm,← Rat.natCast_mul,e]
  rfl

/-- Direct Euler normalization when q divides the period. -/
theorem classRate_euler (hm : m ∣ modulus Y) (hq : q ∣ modulus Y)
    (side : Bool) (r : Nat) {s : List (Box (modulus Y))}
    (nd : s.Nodup) (full : ∀ b, b ∈ s) :
    (↑q : Rat) * (↑m * ↑(modulus Y) * (s.map (classRate side m q r)).sum) =
      (↑(modulus Y) : Rat)^4 * Density.density m q r Y := by
  rw [classRate_sum hm side q r nd full]
  apply Density.exact_mass hq m r (factorial_smooth Y)
  intro p hp hy
  have g := ((Finite.prime_spec p).mp hp).1
  exact divides_factorial (by omega) hy

#print axioms classRate_sum
#print axioms classRate_euler
end Egyptian.FirstCutoff
