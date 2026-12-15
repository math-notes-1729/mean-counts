import OrbitCRT
import Composite

/-! Finite arithmetic for the low-order centres of Theorem 3.1.
Matrices have coordinates (11,12,22) and all vector coordinates are residues.
No coprimality between the two moduli is assumed. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive vec_eq sym_eq)
open Egyptian.OrbitCRT (cast_zero cast_mul cast_add)
open MeanDensity MeanDensity.Composite
set_option maxHeartbeats 1400000

abbrev Col (n : Nat) := Vec (Fin n)
abbrev Mat (n : Nat) := Sym (Fin n)

def rv (d : Nat) [NeZero d] {n : Nat} (v : Col n) : Col d := ⟨down d v.i,down d v.j⟩
def rm (d : Nat) [NeZero d] {n : Nat} (M : Mat n) : Mat d :=
  ⟨down d M.A,down d M.B,down d M.C⟩
def zero (n : Nat) [NeZero n] : Col n := ⟨0,0⟩
def divides {n : Nat} (d : Nat) (v : Col n) := d ∣ v.i.val ∧ d ∣ v.j.val

variable {l n g : Nat} [NeZero l] [NeZero n] [NeZero g]

def scale (a : Nat) (x : Col n) : Col n :=
  ⟨Fin.ofNat n a * x.i,Fin.ofNat n a * x.j⟩

def neg (x : Col n) : Col n := ⟨-x.i,-x.j⟩

theorem down_zero (g n : Nat) [NeZero g] [NeZero n] : down g (0 : Fin n) = 0 :=
  Fin.ext (Nat.zero_mod _)

omit [NeZero n] in
theorem down_down (d : g ∣ l) (x : Fin n) : down g (down l x) = down g x :=
  Fin.ext (Nat.mod_mod_of_dvd _ d)

theorem down_back (x : Fin n) : down n x = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

omit [NeZero n] in
theorem rv_rv (d : g ∣ l) (x : Col n) : rv g (rv l x) = rv g x :=
  vec_eq (down_down d _) (down_down d _)

omit [NeZero n] in
theorem rm_rm (d : g ∣ l) (M : Mat n) : rm g (rm l M) = rm g M :=
  sym_eq (down_down d _) (down_down d _) (down_down d _)

theorem rv_zero (g n : Nat) [NeZero g] [NeZero n] : rv g (zero n) = zero g :=
  vec_eq (down_zero _ _) (down_zero _ _)

theorem rv_mv (d : g ∣ n) (M : Mat n) (v : Col n) :
    rv g (M.mv v) = (rm g M).mv (rv g v) := by
  apply vec_eq <;> simp only [rv,rm,Sym.mv,dadd d,dmul d]

theorem rv_scale (d : g ∣ n) (a : Nat) (v : Col n) :
    rv g (scale a v) = scale a (rv g v) := by
  apply vec_eq <;> simp only [rv,scale,dmul d,dnat d]

omit [NeZero n] in
theorem divides_iff (v : Col n) : divides g v ↔ rv g v = zero g := by
  simp only [divides,rv,zero,Vec.mk.injEq,down,cast_zero]

theorem divides_neg (d : g ∣ n) (v : Col n) : divides g (neg v) ↔ divides g v := by
  have f (x : Fin n) : down g (-x) = -(down g x) := by
    rw [show -x = 0-x by grind,dsub d,down_zero]
    grind
  rw [divides_iff,divides_iff]
  simp only [rv,neg,zero,Vec.mk.injEq,f]
  grind

theorem rv_primitive (d : g ∣ n) {v : Col n} (h : Primitive v) : Primitive (rv g v) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨rv g w,?_⟩
  have e := congrArg (down g) hw
  simp only [Orbit.wedge,dsub d,dmul d,done d] at e
  exact e

/-- Every output column of a primitive input has exactly n symmetric preimages. -/
theorem mv_count {v : Col n} (h : Primitive v) (u : Col n) :
    Count (fun M : Mat n => M.mv v = u) n := by
  obtain ⟨f,inj,sur⟩ := Orbit.primitive_matrices h u
  refine ⟨(List.finRange n).map (fun t => (f t).val),?_,?_,by simp⟩
  · exact Finite.ndmap (List.nodup_finRange _) (fun _ _ _ _ e => inj (Subtype.ext e))
  · intro M
    rw [List.mem_map]
    constructor
    · rintro ⟨t,_,rfl⟩
      exact (f t).property
    · intro e
      obtain ⟨t,ht⟩ := sur ⟨M,e⟩
      exact ⟨t,List.mem_finRange _,congrArg Subtype.val ht⟩

private theorem bez (n : Nat) [NeZero n] (a b : Nat) :
    ∃ s t : Fin n, Fin.ofNat n a*s + Fin.ofNat n b*t = Fin.ofNat n (Nat.gcd a b) := by
  induction a,b using Nat.gcd.induction with
  | H0 k =>
    refine ⟨0,1,?_⟩
    rw [Nat.gcd_zero_left]
    grind
  | H1 a b _ ih =>
    obtain ⟨s,t,e⟩ := ih
    refine ⟨t-Fin.ofNat n (b/a)*s,s,?_⟩
    have h := congrArg (Fin.ofNat n) (Nat.mod_add_div b a)
    rw [cast_add,cast_mul] at h
    rw [Nat.gcd_rec]
    grind

private theorem multiplier (a n : Nat) [NeZero n] :
    ∃ u : Fin n, Fin.ofNat n a * u = Fin.ofNat n (Nat.gcd a n) := by
  obtain ⟨s,t,e⟩ := bez n a n
  rw [(cast_zero n).mpr (Nat.dvd_refl n)] at e
  exact ⟨s,by grind⟩

/-- The scalar equation works over composite rings and with zero multiplier. -/
theorem scalar_count (a : Nat) (y : Fin n) (h : Nat.gcd a n ∣ y.val) :
    Count (fun x : Fin n => Fin.ofNat n a*x = y) (Nat.gcd a n) := by
  obtain ⟨s,b⟩ := multiplier a n
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_left a n
  have c : Fin.ofNat n a = Fin.ofNat n (Nat.gcd a n) * Fin.ofNat n t := by
    rw [← cast_mul,← ht]
  obtain ⟨k,hk⟩ := h
  have w : Fin.ofNat n (Nat.gcd a n) * Fin.ofNat n k = y := by
    rw [← cast_mul,← hk]
    exact down_back _
  let z := s * Fin.ofNat n k
  have u : Fin.ofNat n a*z = y := by unfold z; rw [← Fin.mul_assoc,b,w]
  have p := scalarFibre (Nat.gcd_dvd_right a n) (0 : Fin n) (Nat.dvd_zero _)
  refine p.projection (fun x => x-z) ?_ ?_ ?_
  · intro x e
    rw [← b]
    grind
  · intro x y _ _ e
    grind
  · intro x e
    refine ⟨x+z,?_,by grind⟩
    have q : Fin.ofNat n a * x = 0 := by rw [c]; grind
    grind

theorem scale_count (a : Nat) (y : Col n) (h : divides (Nat.gcd a n) y) :
    Count (fun x : Col n => scale a x = y) ((Nat.gcd a n)^2) := by
  have g := (scalar_count a y.i h.1).prod (scalar_count a y.j h.2)
  rw [Nat.pow_two]
  refine g.projection (fun x => (x.i,x.j)) ?_ ?_ ?_
  · intro x e
    exact ⟨congrArg Vec.i e,congrArg Vec.j e⟩
  · intro x z _ _ e
    exact vec_eq (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rintro ⟨i,j⟩ h
    exact ⟨⟨i,j⟩,vec_eq h.1 h.2,rfl⟩

theorem scale_divides (a : Nat) (x : Col n) : divides (Nat.gcd a n) (scale a x) := by
  have b (t : Fin n) : Nat.gcd a n ∣ (Fin.ofNat n a*t).val := by
    rw [Fin.val_mul,Fin.val_ofNat,Nat.mod_mul_mod,Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)]
    exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)
  exact ⟨b _,b _⟩

omit [NeZero n] in
theorem rm_count (d : g ∣ n) (M : Mat g) :
    Count (fun T : Mat n => rm g T = M) ((n/g)^3) := by
  have c := (Count.residue d M.A.isLt).prod
    ((Count.residue d M.B.isLt).prod (Count.residue d M.C.isLt))
  rw [show (n/g)^3 = (n/g)*(n/g*(n/g)) by grind]
  refine c.projection (fun T => (T.A,T.B,T.C)) ?_ ?_ ?_
  · intro T e
    exact ⟨congrArg Fin.val (congrArg Sym.A e),congrArg Fin.val (congrArg Sym.B e),
      congrArg Fin.val (congrArg Sym.C e)⟩
  · intro T S _ _ e
    simp only [Prod.mk.injEq] at e
    exact sym_eq e.1 e.2.1 e.2.2
  · rintro ⟨a,b,c⟩ h
    exact ⟨⟨a,b,c⟩,sym_eq (Fin.ext h.1) (Fin.ext h.2.1) (Fin.ext h.2.2),rfl⟩

#print axioms down_zero
#print axioms down_down
#print axioms down_back
#print axioms rv_rv
#print axioms rm_rm
#print axioms rv_zero
#print axioms rv_mv
#print axioms rv_scale
#print axioms divides_iff
#print axioms divides_neg
#print axioms rv_primitive
#print axioms mv_count
#print axioms scalar_count
#print axioms scale_count
#print axioms scale_divides
#print axioms rm_count
end Egyptian.MatrixCentre
