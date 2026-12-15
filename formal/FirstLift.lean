import Finite
import Intervals
import Local
import Progressions

/-!
Type I, the first linear range. All congruences are ordinary remainders.
Neither t nor a nor the specified pair of residues must be units modulo k.
-/
namespace Egyptian.FirstLift
open Egyptian.Progressions Egyptian.Intervals

set_option maxHeartbeats 1200000

/-- Solve the inhomogeneous equation over Z first. The residue pair (d,z)
    is ordered as (D,h). The direction (t,b) is primitive before reduction. -/
theorem lattice {k t b d z : Int} (hk : k ≠ 0) (ht : t ≠ 0)
    (co : UnitPair b t) (ok : k ∣ t*z - (b*d+1)) :
    ∃ x y : Int, ∀ D h : Int,
      (t*h = b*D+1 ∧ k ∣ D-d ∧ k ∣ h-z) ↔
      ∃ r : Int, D = x+k*t*r ∧ h = y+k*b*r := by
  obtain ⟨s,hs⟩ := ok
  obtain ⟨u,v,uv⟩ := co
  let x := d+k*u*s
  let y := z-k*v*s
  have base : t*y = b*x+1 := by
    have q := congrArg (fun w => k*s*w) uv
    unfold x y
    grind
  refine ⟨x,y,fun D h => ?_⟩
  constructor
  · rintro ⟨eq,⟨i,hi⟩,⟨j,hj⟩⟩
    have ex : D = x+k*(i-u*s) := by unfold x; grind
    have ey : h = y+k*(j+v*s) := by unfold y; grind
    have link : b*(i-u*s) = t*(j+v*s) := by
      apply Int.eq_of_mul_eq_mul_left hk
      rw [ex,ey] at eq
      grind
    obtain ⟨r,hr⟩ := UnitPair.cancel (show UnitPair b t from ⟨u,v,uv⟩)
      (show t ∣ b*(i-u*s) from ⟨_,link⟩)
    have qr : j+v*s = b*r := by
      apply Int.eq_of_mul_eq_mul_left ht
      rw [← link,hr]
      ac_rfl
    refine ⟨r,?_,?_⟩
    · rw [ex,hr,Int.mul_assoc k t]
    · rw [ey,qr,Int.mul_assoc k b]
  · rintro ⟨r,rfl,rfl⟩
    refine ⟨by grind,⟨u*s+t*r,?_⟩,⟨-v*s+b*r,?_⟩⟩
    · unfold x
      grind
    · unfold y
      grind

theorem congr_int (x y k : Nat) :
    x%k = y%k ↔ (k : Int) ∣ (x:Int) - (y:Int) := by
  rw [← Int.natCast_inj,Int.natCast_emod,Int.natCast_emod,
      Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]

def Compatible (k a t d z : Nat) := (t*z)%k = (a*a*d+1)%k

def Row (k a t d z D h : Nat) :=
  0 < h ∧ t*h = a*a*D+1 ∧ D%k = d%k ∧ h%k = z%k

def Hits (k a t d z D : Nat) := ∃ h, Row k a t d z D h

variable {k a t d z D h : Nat}

theorem one_h (pt : 0 < t) (r : Row k a t d z D h) :
    (a*a*D+1)/t = h := Nat.div_eq_of_eq_mul_right pt r.2.1.symm

theorem cast_hits (pt : 0 < t) :
    Hits k a t d z D ↔ ∃ y : Int, (t:Int)*y = ↑(a*a)*(D:Int)+1 ∧
      (k:Int) ∣ (D:Int)-d ∧ (k:Int) ∣ y-z := by
  constructor
  · rintro ⟨h,_,e,d1,z1⟩
    refine ⟨h,?_,(congr_int _ _ _).mp d1,(congr_int _ _ _).mp z1⟩
    exact_mod_cast e
  · rintro ⟨y,e,d1,z1⟩
    have py : 0 < y := by
      apply Int.pos_of_mul_pos_right (a := (t:Int)) _ (Int.natCast_pos.mpr pt)
      rw [e,← Int.natCast_mul]
      omega
    have ey : (y.toNat:Int) = y := by omega
    refine ⟨y.toNat,by omega,?_,(congr_int _ _ _).mpr d1,(congr_int _ _ _).mpr ?_⟩
    · rw [← Int.natCast_inj,Int.natCast_mul,ey,Int.natCast_add,Int.natCast_mul]
      exact e
    · rwa [ey]

/-- The canonical nonnegative residue. Zero is allowed, with its first
    positive representative at k*t. The statement even permits D = 0. -/
theorem lift (pk : 0 < k) (pt : 0 < t) (co : Nat.Coprime a t)
    (ok : Compatible k a t d z) :
    ∃ R : Nat, R < k*t ∧ ∀ D : Nat, Hits k a t d z D ↔ D%(k*t) = R := by
  have u : UnitPair (↑(a*a)) (↑t) := by
    rw [unitPair_iff,Int.gcd_natCast_natCast]
    exact (co.mul_left co).gcd_eq_one
  have b := (congr_int (t*z) (a*a*d+1) k).mp ok
  rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul] at b
  obtain ⟨x,y,l⟩ := lattice (k := ↑k) (t := ↑t) (b := ↑(a*a)) (d := ↑d) (z := ↑z)
    (by omega) (by omega) u b
  let M : Int := (k:Int)*t
  have p : 0 < M := Int.mul_pos (by omega) (by omega)
  have low := Int.emod_nonneg x (Int.ne_of_gt p)
  have hi := Int.emod_lt_of_pos x p
  have cast : ↑(k*t) = M := Int.natCast_mul k t
  refine ⟨(x%M).toNat,by omega,fun D => ?_⟩
  rw [cast_hits pt]
  have eq : D%(k*t) = (x%M).toNat ↔ M ∣ (D:Int)-x := by
    rw [← Int.natCast_inj,Int.natCast_emod,cast,show ((x%M).toNat:Int) = x%M by omega,
      Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]
  rw [eq]
  constructor
  · rintro ⟨h,r⟩
    obtain ⟨q,e,_⟩ := (l _ _).mp r
    exact ⟨q,by unfold M;omega⟩
  · rintro ⟨q,e⟩
    exact ⟨_,(l _ _).mpr ⟨q,by unfold M at e;omega,rfl⟩⟩

#print axioms lattice
#print axioms cast_hits
#print axioms lift

/-- Executable membership test, reconstructing h exactly. -/
def test (k a t d z D : Nat) : Bool :=
  let h := (a*a*D+1)/t
  decide (0 < h ∧ t*h = a*a*D+1 ∧ D%k = d%k ∧ h%k = z%k)

theorem test_iff (pt : 0 < t) :
    test k a t d z D = true ↔ Hits k a t d z D := by
  simp only [test,decide_eq_true_eq]
  refine ⟨fun e => ⟨_,e⟩,?_⟩
  rintro ⟨h,r⟩
  rw [one_h pt r]
  exact r

theorem unique_lift (pk : 0 < k) (pt : 0 < t) (co : Nat.Coprime a t)
    (ok : Compatible k a t d z) :
    ∃ R : Nat, R < k*t ∧ (∀ D, 0 < D → (Hits k a t d z D ↔ D%(k*t) = R)) ∧
      ∀ S : Nat, S < k*t → (∀ D, 0 < D → (Hits k a t d z D ↔ D%(k*t) = S)) → S = R := by
  obtain ⟨R,b,c⟩ := lift pk pt co ok
  refine ⟨R,b,fun D _ => c D,?_⟩
  intro S _ hs
  have pos : 0 < R+k*t := by omega
  have e : (R+k*t)%(k*t) = R := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt b]
  exact ((hs _ pos).mp ((c _).mpr e)).symm.trans e

/-- A completely arbitrary Boolean test for one residue. -/
theorem single_class {M R : Nat} {f : Nat → Bool} (lt : R < M)
    (eq : ∀ x, f x = true ↔ x%M = R) (s H : Nat) :
    H/M ≤ count f s H ∧ count f s H ≤ H/M+1 ∧
    M*count f s H ≤ H+M ∧ H ≤ M*count f s H+M := by
  have one : count f 0 M = 1 := by
    have nd : ((List.range' 0 M).filter f).Nodup := (List.nodup_range' 1).filter _
    have sub : ∀ x, x ∈ (List.range' 0 M).filter f ↔ x ∈ [R] := by
      intro x
      rw [List.mem_filter,List.mem_range'_1,eq,List.mem_singleton,Nat.zero_add]
      constructor
      · rintro ⟨⟨_,h⟩,w⟩
        rwa [Nat.mod_eq_of_lt h] at w
      · rintro rfl
        exact ⟨⟨Nat.zero_le _,lt⟩,Nat.mod_eq_of_lt lt⟩
    exact ((List.perm_ext_iff_of_nodup nd (by simp)).mpr sub).length_eq
  let w := fun i => if f i then 1 else 0
  have periodic (i : Nat) : w (i+M) = w i := by
    simp only [w,eq,Nat.add_mod_right]
  rw [count_eq] at one ⊢
  have k := interval (show 0 < M by omega) periodic s H
  change S w 0 M = 1 at one
  simpa only [one,Nat.mul_one] using k

def pairs (k a t d z s H : Nat) : List (Nat × Nat) :=
  ((List.range' s H).filter (test k a t d z)).map fun D => (D,(a*a*D+1)/t)

theorem pairs_nd (k a t d z s H : Nat) : (pairs k a t d z s H).Nodup :=
  Finite.ndmap ((List.nodup_range' 1).filter _) fun _ _ _ _ e => congrArg Prod.fst e

theorem pairs_spec (pt : 0 < t) (s H : Nat) :
    (D,h) ∈ pairs k a t d z s H ↔ s ≤ D ∧ D < s+H ∧ Row k a t d z D h := by
  simp only [pairs,List.mem_map,List.mem_filter,List.mem_range'_1,test_iff pt,Prod.mk.injEq]
  constructor
  · rintro ⟨D,⟨⟨lo,hi⟩,y,r⟩,rfl,rfl⟩
    rw [one_h pt r]
    exact ⟨lo,hi,r⟩
  · rintro ⟨lo,hi,r⟩
    exact ⟨D,⟨⟨lo,hi⟩,h,r⟩,rfl,one_h pt r⟩

/-- Multiply by k*t to state the error bound without division.
    The enumeration counts distinct positive pairs, not just candidates. -/
theorem interval_pairs (pk : 0 < k) (pt : 0 < t) (co : Nat.Coprime a t)
    (ok : Compatible k a t d z) (s H : Nat) :
    let n := (pairs k a t d z (s+1) H).length
    H/(k*t) ≤ n ∧ n ≤ H/(k*t)+1 ∧ k*t*n ≤ H+k*t ∧ H ≤ k*t*n+k*t := by
  obtain ⟨R,b,c⟩ := lift pk pt co ok
  have j := single_class (f := test k a t d z) b (fun i => (test_iff pt).trans (c i)) (s+1) H
  dsimp only
  rw [pairs,List.length_map]
  exact j

#print axioms one_h
#print axioms test_iff
#print axioms unique_lift
#print axioms single_class
#print axioms pairs_nd
#print axioms pairs_spec
#print axioms interval_pairs

/-- Compatibility depends only on the prescribed residues of a and t. -/
theorem change_class {a₀ t₀ : Nat} (ok : Compatible k a₀ t₀ d z)
    (ca : a%k = a₀%k) (ct : t%k = t₀%k) : Compatible k a t d z := by
  have u : (t*z)%k = (t₀*z)%k := by rw [Nat.mul_mod,ct,← Nat.mul_mod]
  have v : (a*a)%k = (a₀*a₀)%k := by rw [Nat.mul_mod,ca,← Nat.mul_mod]
  have w : (a*a*d)%k = (a₀*a₀*d)%k := by rw [Nat.mul_mod,v,← Nat.mul_mod]
  unfold Compatible
  rw [u,Nat.add_mod,w,← Nat.add_mod]
  exact ok

/-- The actual finite variety with t in the e slot and h in the f slot. -/
theorem box_ok [NeZero k] (b : MeanDensity.Box k) :
    Compatible k b.a.val b.e.val b.D.val b.f.val := by
  have e := congrArg Fin.val b.quad
  simp only [Fin.val_mul,Fin.val_add,show (1:Fin k).val = 1%k from rfl] at e
  unfold Compatible
  rw [e,Nat.mod_mul_mod,Nat.add_comm,Nat.mod_add_mod,Nat.add_mod_mod]

/-- Exactly the a values still to be counted in the first linear range. -/
def bases (k a₀ t u L : Nat) :=
  (List.range' (u+1) L).filter (fun a => decide (a%k = a₀%k ∧ Nat.Coprime a t))

theorem mem_bases {a₀ u L : Nat} :
    a ∈ bases k a₀ t u L ↔ u < a ∧ a ≤ u+L ∧ a%k = a₀%k ∧ Nat.Coprime a t := by
  rw [bases,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  omega

def triples (k a₀ t d z u L s H : Nat) :=
  Finite.cross (bases k a₀ t u L) fun a => pairs k a t d z (s+1) H

theorem triples_nd (k a₀ t d z u L s H : Nat) :
    (triples k a₀ t d z u L s H).Nodup :=
  Finite.ndcross ((List.nodup_range' 1).filter _) fun _ => pairs_nd _ _ _ _ _ _ _

theorem triples_spec {a₀ u L s H : Nat} (pt : 0 < t) :
    (a,D,h) ∈ triples k a₀ t d z u L s H ↔
      u < a ∧ a ≤ u+L ∧ a%k = a₀%k ∧ s < D ∧ D ≤ s+H ∧ Row k a t d z D h := by
  rw [triples,Finite.mem_cross,mem_bases,pairs_spec pt]
  constructor
  · rintro ⟨⟨lo,hi,ac,_⟩,dl,dh,v⟩
    exact ⟨lo,hi,ac,dl,by omega,v⟩
  · rintro ⟨lo,hi,ac,dl,dh,v⟩
    have c : Nat.Coprime a t := by
      let g := Nat.gcd a t
      have b : g ∣ a*a*D := Nat.dvd_trans (Nat.gcd_dvd_left _ _)
        (Nat.dvd_trans (Nat.dvd_mul_right a a) (Nat.dvd_mul_right _ _))
      have q : g ∣ a*a*D+1 := v.2.1 ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.dvd_mul_right t h)
      exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right b).mpr q)
    exact ⟨⟨lo,hi,ac,c⟩,dl,by omega,v⟩

/-- Summing the interval discrepancy over exactly the admissible a values. -/
theorem linear_count {a₀ t₀ : Nat} (pk : 0 < k) (pt : 0 < t)
    (ok : Compatible k a₀ t₀ d z) (ct : t%k = t₀%k) (u L s H : Nat) :
    let B := (bases k a₀ t u L).length
    let N := (triples k a₀ t d z u L s H).length
    k*t*N ≤ H*B + k*t*B ∧ H*B ≤ k*t*N + k*t*B := by
  dsimp only
  rw [triples,Finite.cross_sum]
  have h : ∀ a ∈ bases k a₀ t u L, a%k = a₀%k ∧ Nat.Coprime a t :=
    fun a b => (mem_bases.mp b).2.2
  generalize bases k a₀ t u L = l at h ⊢
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ca,c⟩ := h _ List.mem_cons_self
    obtain ⟨p,q⟩ := ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))
    obtain ⟨r,v⟩ := (interval_pairs pk pt c (change_class ok ca ct) s H).2.2
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

#print axioms change_class
#print axioms box_ok
#print axioms triples_nd
#print axioms triples_spec
#print axioms linear_count

end Egyptian.FirstLift
