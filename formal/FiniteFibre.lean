import Cubic
import Progressions
import Finite

/-!
Exact fibres for differences of two rational grids. The first centre
runs through one period, the second through all relative translates.
-/
namespace Egyptian.FiniteFibre
open Egyptian.ShortColumns Egyptian.Finite

/-- Put a solution of u*j - v*i = t into the first u-strip. -/
theorem base (y : Col) (prim : Primitive y) (pos : 0 < y.a) (t : Int) :
    ∃ z : Col, det y z = t ∧ 0 ≤ z.a ∧ z.a < y.a := by
  obtain ⟨a,b,e⟩ := Egyptian.Progressions.unitPair_iff.mpr prim
  let w : Col := ⟨-b*t, a*t⟩
  have dt : det y w = t := by
    change y.a*(a*t) - y.b*(-b*t) = t
    rw [show y.a*(a*t)-y.b*(-b*t) = (y.a*a+y.b*b)*t by grind,e]
    simp
  let z := move w y (-(w.a / y.a))
  have same : det y z = det y w :=
    (determinant_fibre prim w z).mpr ⟨_,rfl⟩
  have first : z.a = w.a % y.a := by
    change w.a+y.a*(-(w.a/y.a)) = _
    rw [Int.mul_neg]
    have := Int.emod_add_mul_ediv w.a y.a
    omega
  refine ⟨z,same.trans dt,?_⟩
  rw [first]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩

def fibre (y z : Col) (s : Nat) :=
  (List.range s).map fun i : Nat => move z y i

theorem fibre_nd (y z : Col) (s : Nat) (pos : 0 < y.a) :
    (fibre y z s).Nodup := by
  apply ndmap List.nodup_range
  intro i _ j _ eq
  have a : z.a + y.a*i = z.a + y.a*j := congrArg Col.a eq
  have b := Int.eq_of_mul_eq_mul_left (show y.a ≠ 0 by omega) (Int.add_left_cancel a)
  omega

theorem fibre_spec (y z w : Col) (s : Nat) (prim : Primitive y) (pos : 0 < y.a)
    (lo : 0 ≤ z.a) (hi : z.a < y.a) :
    w ∈ fibre y z s ↔ 0 ≤ w.a ∧ w.a < y.a*s ∧ det y w = det y z := by
  constructor
  · intro e
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp e
    have le : (i : Int)+1 ≤ s := by have := List.mem_range.mp hi'; omega
    have h := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ y.a by omega)
    rw [Int.mul_add, Int.mul_one] at h
    have non := Int.mul_nonneg (show 0 ≤ y.a by omega) (Int.natCast_nonneg i)
    exact ⟨show 0 ≤ z.a + y.a*i by omega,show z.a + y.a*i < y.a*s by omega,
      (determinant_fibre prim z _).mpr ⟨i, rfl⟩⟩
  · rintro ⟨l,u,d⟩
    obtain ⟨i,rfl⟩ := (determinant_fibre prim z w).mp d
    change 0 ≤ z.a + y.a*i at l
    change z.a + y.a*i < y.a*s at u
    have il : 0 ≤ i := by
      by_cases p : i < 0
      · have h := Int.mul_le_mul_of_nonneg_left (show i ≤ -1 by omega)
          (show 0 ≤ y.a by omega)
        rw [Int.mul_neg,Int.mul_one] at h
        omega
      · omega
    have iu := (Int.mul_lt_mul_left pos).mp (show y.a*i < y.a*s by omega)
    exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),
      by rw [Int.toNat_of_nonneg il]⟩

/-- For every signed difference, all preimages in a half-open strip
occur exactly once. This also covers t=0, negative t, and u=1. -/
theorem strip (y : Col) (prim : Primitive y) (pos : 0 < y.a) (s : Nat) (t : Int) :
    ∃ f : List Col, f.Nodup ∧ f.length = s ∧
      ∀ w, w ∈ f ↔ 0 ≤ w.a ∧ w.a < y.a*s ∧ det y w = t := by
  obtain ⟨z,d,l,u⟩ := base y prim pos t
  refine ⟨fibre y z s, fibre_nd y z s pos, by simp [fibre], ?_⟩
  intro w
  rw [fibre_spec y z w s prim pos l u, d]

def factors (h k : Nat) : Col :=
  ⟨(h / Nat.gcd h k : Nat), (k / Nat.gcd h k : Nat)⟩

theorem factors_ok {h k : Nat} (ph : 0 < h) :
    Primitive (factors h k) ∧ 0 < (factors h k).a ∧
    (factors h k).a * (Nat.gcd h k : Int) = h ∧
    (factors h k).b * (Nat.gcd h k : Int) = k := by
  have pg := Nat.gcd_pos_of_pos_left k ph
  have a := Nat.div_mul_cancel (Nat.gcd_dvd_left h k)
  have b := Nat.div_mul_cancel (Nat.gcd_dvd_right h k)
  have cop := Nat.coprime_div_gcd_div_gcd pg
  have hp : 0 < h / Nat.gcd h k := by
    have e := Nat.div_pos (Nat.le_of_dvd ph (Nat.gcd_dvd_left h k)) pg
    exact e
  simp only [Primitive,factors,Int.gcd,Int.natAbs_natCast,← Int.natCast_mul,a,b]
  exact ⟨cop,by omega,trivial,trivial⟩

/-- Signed grid difference j/(l*k) - i/(l*h) = t/(l*lcm(h,k)),
after cancelling l*gcd(h,k) in the common denominator. -/
def Diff (l h k : Nat) (t : Int) (z : Col) :=
  0 ≤ z.a ∧ z.a < (l*h : Nat) ∧
    (l*h : Nat)*z.b - (l*k : Nat)*z.a = (l * Nat.gcd h k : Nat)*t

theorem denominators (l h k : Nat) :
    (l*h)*(l*k) = (l * Nat.gcd h k)*(l * Nat.lcm h k) := by
  rw [show l * Nat.gcd h k * (l * Nat.lcm h k) =
       l*l*(Nat.gcd h k * Nat.lcm h k) by grind,Nat.gcd_mul_lcm]
  grind

theorem difference {l h k : Nat} (pl : 0 < l) (ph : 0 < h) (t : Int) (z : Col) :
    Diff l h k t z ↔ 0 ≤ z.a ∧ z.a < (l*h : Nat) ∧ det (factors h k) z = t := by
  obtain ⟨_,_,a,b⟩ := factors_ok (k:=k) ph
  have nz : ((l * Nat.gcd h k : Nat) : Int) ≠ 0 :=
    Int.ne_of_gt (Int.natCast_pos.mpr (Nat.mul_pos pl (Nat.gcd_pos_of_pos_left k ph)))
  have eq : (l*h : Nat)*z.b - (l*k : Nat)*z.a =
      (l * Nat.gcd h k : Nat)*det (factors h k) z := by
    simp only [Int.natCast_mul,det]
    rw [show (l : Int)*h*z.b = (l : Int)*((factors h k).a * (Nat.gcd h k : Int))*z.b
        by rw [a],
        show (l : Int)*k*z.a = (l : Int)*((factors h k).b * (Nat.gcd h k : Int))*z.a
        by rw [b]]
    grind
  unfold Diff
  rw [eq]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨Int.eq_of_mul_eq_mul_left nz,congrArg _⟩

theorem one_axis {l h : Nat} (k : Nat) (pl : 0 < l) (ph : 0 < h) (t : Int) :
    ∃ f : List Col, f.Nodup ∧ f.length = l * Nat.gcd h k ∧
      ∀ z, z ∈ f ↔ Diff l h k t z := by
  obtain ⟨a,b,eq,_⟩ := factors_ok (k:=k) ph
  obtain ⟨f,nd,len,mem⟩ := strip _ a b (l * Nat.gcd h k) t
  refine ⟨f,nd,len,fun z => ?_⟩
  rw [mem,difference pl ph, show (factors h k).a * (l * Nat.gcd h k : Nat) =
    ((l*h : Nat):Int) by
      rw [Int.natCast_mul,Int.mul_left_comm,eq,Int.natCast_mul]]

/-- Disjoint union over any list of admissible differences. Relative
translations are counted even if the box is larger than a period. -/
theorem axis {l h : Nat} (k : Nat) (pl : 0 < l) (ph : 0 < h)
    (ts : List Int) (nd : ts.Nodup) :
    ∃ f : List Col, f.Nodup ∧ f.length = ts.length * (l * Nat.gcd h k) ∧
      ∀ z, z ∈ f ↔ ∃ t ∈ ts, Diff l h k t z := by
  induction ts with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons t ts ih =>
    obtain ⟨notin,ds⟩ := List.nodup_cons.mp nd
    obtain ⟨f,nf,lf,mf⟩ := one_axis k pl ph t
    obtain ⟨u,nu,lu,mu⟩ := ih ds
    refine ⟨f++u,?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨nf,nu,?_⟩
      intro x hx y hy e
      subst y
      obtain ⟨s,hs,d⟩ := (mu x).mp hy
      have a := ((difference pl ph t x).mp ((mf x).mp hx)).2.2
      have b := ((difference pl ph s x).mp d).2.2
      exact notin ((a.symm.trans b).symm ▸ hs)
    · rw [List.length_append,lf,lu,List.length_cons,Nat.succ_mul,Nat.add_comm]
    · intro z
      rw [List.mem_append,mf,mu]
      simp

/-- The two-dimensional multiplicity of each permitted difference is
(l*gcd(h,k))^2, with no coprimality assumption on the grid denominators. -/
theorem rectangle {l h k : Nat} (pl : 0 < l) (ph : 0 < h) (pk : 0 < k)
    (xs ys : List Int) (nx : xs.Nodup) (ny : ys.Nodup) :
    ∃ f : List (Col × Col), f.Nodup ∧
      f.length = (l * Nat.gcd h k)^2 * xs.length * ys.length ∧
      0 < l * Nat.lcm h k ∧
      ∀ u v, (u,v) ∈ f ↔
        (∃ t ∈ xs, Diff l h k t u) ∧ (∃ t ∈ ys, Diff l h k t v) := by
  obtain ⟨a,na,la,ma⟩ := axis k pl ph xs nx
  obtain ⟨b,nb,lb,mb⟩ := axis k pl ph ys ny
  refine ⟨cross a (fun _ => b),ndcross na (fun _ => nb),?_,
    Nat.mul_pos pl (Nat.lcm_pos ph pk),?_⟩
  · rw [cross_sum,List.map_const',List.sum_replicate_nat,la,lb,Nat.pow_two]
    grind
  · intro u v
    rw [mem_cross,ma,mb]

#print axioms strip
#print axioms denominators
#print axioms difference
#print axioms one_axis
#print axioms rectangle

end Egyptian.FiniteFibre
