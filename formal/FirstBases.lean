import Squarefree
import Composite
import Intervals

/-! The prescribed a class with the actual gcd condition and with a divisor test.
This module depends only on the base modules. -/
namespace Egyptian.FirstBases
open Egyptian.Intervals MeanDensity.Composite

def good (k t A x : Nat) := decide (x%k = A%k ∧ Nat.Coprime x t)

theorem period (k t A x : Nat) : good k t A (x+k*t) = good k t A x := by
  have e : Nat.gcd (x+k*t) t = Nat.gcd x t := by
    rw [Nat.gcd_comm,Nat.gcd_rec,Nat.add_mul_mod_self_right,← Nat.gcd_rec,Nat.gcd_comm]
  simp only [good,Nat.add_mul_mod_self_left,Nat.coprime_iff_gcd_eq_one,e]

/-- The actual count in the a interval is periodic, with an explicit
    one-period bound; no equidistribution assumption. -/
theorem periodic_bound {k t : Nat} (pk : 0 < k) (pt : 0 < t) (A u L : Nat) :
    let R := count (good k t A) 0 (k*t)
    let B := ((List.range' (u+1) L).filter
      fun a => decide (a%k = A%k ∧ Nat.Coprime a t)).length
    k*t*B ≤ L*R+k*t*R ∧ L*R ≤ k*t*B+k*t*R := by
  change k*t*count (good k t A) (u+1) L ≤ _ ∧
    _ ≤ k*t*count (good k t A) (u+1) L + _
  simp only [count_eq]
  exact (interval (w := fun i => if good k t A i then 1 else 0) (Nat.mul_pos pk pt)
    (fun x => by rw [period]) (u+1) L).2.2

/-- For each divisor i coprime to k, the two tests in the Mobius sum
    describe exactly one class modulo k*i. -/
theorem divisor_class {k i : Nat} (pk : 0 < k) (pi' : 0 < i)
    (co : Nat.Coprime k i) (A : Nat) :
    ∃ r : Nat, r < k*i ∧ ∀ x, (x%k = A%k ∧ i ∣ x) ↔ x%(k*i) = r := by
  letI : NeZero k := ⟨Nat.ne_of_gt pk⟩
  letI : NeZero i := ⟨Nat.ne_of_gt pi'⟩
  let v := (Fin.ofNat k A, (0 : Fin i))
  let r := (crt co).back v
  have w : (down k r, down i r) = v := (crt co).right v
  refine ⟨r.val,r.isLt,fun x => ?_⟩
  have e := eqCRT co (x := Fin.ofNat (k*i) x) (y := r)
  rw [dnat (Nat.dvd_mul_right k i),dnat (Nat.dvd_mul_left i k),
      (Prod.mk.inj w).1,(Prod.mk.inj w).2] at e
  rw [Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun ⟨a,b⟩ => congrArg Fin.val (e.mpr ⟨Fin.ext a,Fin.ext b⟩),
    fun y => ⟨congrArg Fin.val (e.mp (Fin.ext y)).1,congrArg Fin.val (e.mp (Fin.ext y)).2⟩⟩

/-- Common factors of i and k make a contribution of zero if the original
    class is compatible. No coprimality of t with k is required. -/
theorem excluded {k t A d z i x : Nat} (ok : (t*z)%k = (A*A*d+1)%k)
    (it : i ∣ t) (cl : x%k = A%k) (ix : i ∣ x) : Nat.Coprime k i := by
  let g := Nat.gcd k i
  have gk : g ∣ k := Nat.gcd_dvd_left _ _
  have gi : g ∣ i := Nat.gcd_dvd_right _ _
  have gx := Nat.dvd_trans gi ix
  have ga : g ∣ A := (Nat.dvd_mod_iff gk).mp (cl ▸ (Nat.dvd_mod_iff gk).mpr gx)
  have gt := Nat.dvd_trans gi it
  have gh : g ∣ t*z := Nat.dvd_trans gt (Nat.dvd_mul_right _ _)
  have gz : g ∣ A*A*d+1 := (Nat.dvd_mod_iff gk).mp (ok ▸ (Nat.dvd_mod_iff gk).mpr gh)
  have b : g ∣ A*A*d := Nat.dvd_trans ga
    (Nat.dvd_trans (Nat.dvd_mul_right A A) (Nat.dvd_mul_right _ _))
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right b).mpr gz)

#print axioms periodic_bound
#print axioms divisor_class
#print axioms excluded

end Egyptian.FirstBases

namespace Egyptian.FirstBases
open Egyptian.Finite Egyptian.Intervals
set_option maxHeartbeats 1500000

def dvs (n : Nat) := (pos n).filter fun d => decide (d ∣ n)

theorem dv {x n : Nat} (pn : 0 < n) : x ∈ dvs n ↔ x ∣ n := by
  rw [dvs,List.mem_filter,mem_pos,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h pn,Nat.le_of_dvd pn h⟩,h⟩⟩

theorem dnd (n : Nat) : (dvs n).Nodup := (ndpos _).filter _

theorem dv_bounds {p n : Nat} (hp : 1 < p) (hn : 0 < n) :
    (dvs n).length ≤ (dvs (p*n)).length ∧
    (¬ p ∣ n → (dvs n).length+(dvs n).length ≤ (dvs (p*n)).length) := by
  have pp : 0 < p := by omega
  have big := Nat.mul_pos pp hn
  have sub : dvs n ⊆ dvs (p*n) := fun x hx =>
    (dv big).mpr (Nat.dvd_trans ((dv hn).mp hx) (Nat.dvd_mul_left n p))
  refine ⟨(dnd _).length_le_of_subset sub,fun no => ?_⟩
  let s := dvs n ++ (dvs n).map (fun i => p*i)
  have nd : s.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨dnd _,ndmap (dnd _) (fun _ _ _ _ he => Nat.mul_left_cancel pp he),?_⟩
    intro a ha b hb h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact no (Nat.dvd_trans (show p ∣ a by rw [h];exact Nat.dvd_mul_right _ _) ((dv hn).mp ha))
  have ssub : s ⊆ dvs (p*n) := by
    intro x hx
    rcases List.mem_append.mp hx with l|r
    · exact sub l
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp r
    exact (dv big).mpr (Nat.mul_dvd_mul_left p ((dv hn).mp hi))
  simpa only [s,List.length_append,List.length_map] using nd.length_le_of_subset ssub

def B (k t A : Nat) (l : List Nat) := (l.filter (good k t A)).length

theorem B_split {p k n A r : Nat} (pr : prime p = true)
    (e : ∀ x, (x%k = A%k ∧ p ∣ x) ↔ x%(k*p) = r) (hr : r < k*p) (l : List Nat) :
    B k n A l = B k (p*n) A l + B (k*p) n r l := by
  have split (x : Nat) : good k (p*n) A x = true ↔
      good k n A x = true ∧ ¬ p ∣ x := by
    have cp : Nat.Coprime x p ↔ ¬p ∣ x := Nat.coprime_comm.trans (Split.cop pr x)
    simp only [good,decide_eq_true_eq,Nat.coprime_mul_iff_right,cp]
    grind only
  have rest (x : Nat) : good (k*p) n r x = true ↔
      good k n A x = true ∧ p ∣ x := by
    simp only [good,decide_eq_true_eq,Nat.mod_eq_of_lt hr,← e]
    grind only
  unfold B
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filter_cons,split,rest]
    split <;> split <;> split <;> grind

#print axioms dv_bounds
#print axioms B_split


theorem B_bound {t k M : Nat} (pt : 0 < t) (pk : 0 < k) (dvM : k*t ∣ M)
    (A u L : Nat) :
    let n := B k t A (List.range' (u+1) L)
    let R := B k t A (List.range' 0 M)
    let E := M*(dvs t).length
    M*n ≤ L*R + E ∧ L*R ≤ M*n + E := by
  dsimp only
  induction t using Nat.strongRecOn generalizing k A with
  | ind t ih =>
    by_cases one : t = 1
    · subst t
      rw [Nat.mul_one] at dvM
      obtain ⟨j,rfl⟩ := dvM
      have spec (x : Nat) : good k 1 A x = true ↔ x%k = A%k := by
        simp [good]
      have step (x : Nat) : good k 1 A (x+k) = good k 1 A x := by
        simpa only [Nat.mul_one] using period k 1 A x
      have exactOne : count (good k 1 A) 0 k = 1 := by
        have nd := (List.nodup_range' (s:=0) (n:=k) 1).filter (good k 1 A)
        have e : ∀ x, x ∈ (List.range' 0 k).filter (good k 1 A) ↔ x ∈ [A%k] := by
          intro x
          rw [List.mem_filter,List.mem_range'_1,Nat.zero_add,spec,List.mem_singleton]
          constructor
          · rintro ⟨⟨_,lt⟩,eq⟩
            rwa [Nat.mod_eq_of_lt lt] at eq
          · rintro rfl
            exact ⟨⟨Nat.zero_le _,Nat.mod_lt _ pk⟩,Nat.mod_eq_of_lt (Nat.mod_lt _ pk)⟩
        exact ((List.perm_ext_iff_of_nodup nd (by simp)).mpr e).length_eq
      let w := fun x => if good k 1 A x then 1 else 0
      have cyc (x : Nat) : w (x+k) = w x := by simp only [w,step]
      rw [count_eq] at exactOne
      change S w 0 k = 1 at exactOne
      have h := (interval pk cyc (u+1) L).2.2
      rw [exactOne,Nat.mul_one,Nat.mul_one] at h
      have d : (dvs 1).length = 1 := by decide
      unfold B
      change k*j*count (good k 1 A) (u+1) L ≤ L*count (good k 1 A) 0 (k*j) + _ ∧
        L*count (good k 1 A) 0 (k*j) ≤ k*j*count (good k 1 A) (u+1) L + _
      have z : count (good k 1 A) 0 (k*j) = j := by
        rw [count_eq]
        change S w 0 (k*j) = j
        rw [complete cyc,exactOne,Nat.mul_one]
      rw [z,d,Nat.mul_one,count_eq]
      have x := Nat.mul_le_mul_left j h.1
      have y := Nat.mul_le_mul_left j h.2
      unfold w at *
      grind
    obtain ⟨p,pr,⟨n,rfl⟩⟩ := Selberg.factor_prime t (by omega)
    have pp := ((prime_spec _).mp pr).1
    have pn := Nat.pos_of_mul_pos_left pt
    have lt : n < p*n := by simpa using Nat.mul_lt_mul_of_pos_right pp pn
    have md : k*n ∣ M := Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left n p)) dvM
    have h := ih n lt pn pk md A
    have db := dv_bounds pp pn
    have mono := Nat.mul_le_mul_left M db.1
    by_cases zero : p ∣ k ∧ p ∣ A
    · have nil (l : List Nat) : B k (p*n) A l = 0 := by
        unfold B
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro x _ hx
        simp only [good,decide_eq_true_eq,Nat.coprime_mul_iff_right] at hx
        have v := (Nat.dvd_mod_iff (m:=x) zero.1).mp
          (hx.1.symm ▸ (Nat.dvd_mod_iff zero.1).mpr zero.2)
        exact (Split.cop pr x).mp hx.2.1.symm v
      simp only [nil,Nat.mul_zero]
      omega
    by_cases omitP : p ∣ k ∨ p ∣ n
    · have eq : good k (p*n) A = good k n A := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [good,decide_eq_true_eq,Nat.coprime_mul_iff_right]
        refine ⟨fun s => ⟨s.1,s.2.2⟩,fun s => ⟨s.1,?_,s.2⟩⟩
        rcases omitP with v|v
        · apply Nat.Coprime.symm
          apply (Split.cop pr x).mpr
          intro f
          exact zero ⟨v,(Nat.dvd_mod_iff v).mp (s.1 ▸ (Nat.dvd_mod_iff v).mpr f)⟩
        · exact Nat.Coprime.coprime_dvd_right v s.2
      unfold B at h ⊢
      rw [eq]
      omega
    have np : ¬ p ∣ n := fun v => omitP (.inr v)
    have cop := ((Split.cop pr k).mpr (fun f => omitP (.inl f))).symm
    obtain ⟨r,hr,e⟩ := divisor_class pk (by omega) cop A
    have h2 := ih n lt pn (Nat.mul_pos pk (show 0 < p by omega))
      (by rw [Nat.mul_assoc]; exact dvM) r
    have b1 := B_split (n:=n) pr e hr (List.range' (u+1) L)
    have b2 := B_split (n:=n) pr e hr (List.range' 0 M)
    rw [b1,b2,Nat.mul_add,Nat.mul_add L] at h
    have be := Nat.mul_le_mul_left M (db.2 np)
    rw [Nat.mul_add] at be
    omega

#print axioms B_bound

end Egyptian.FirstBases
