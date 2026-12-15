import HarmonicClass
import LinearBlock

/-! Distinct squarefree products and the rational Euler factors.
We expand the coprimality test recursively, without any assumption
on a global Möbius function. -/
namespace Egyptian.FactorTree
open Egyptian.Harmonic Egyptian.HarmonicTail Egyptian.HarmonicClass
open Egyptian.Finite Egyptian.FirstDensity
set_option maxHeartbeats 1800000

variable {ps : List Nat} {k p t i M : Nat}

def Valid (ps : List Nat) (k : Nat) :=
  ps.Nodup ∧ ∀ p ∈ ps, prime p = true ∧ ¬ p ∣ k

theorem factors_valid (k : Nat) (pm : 0 < M) : Valid (factors k M) k :=
  ⟨(FirstBases.dnd M).filter _, fun _ h => ((mem pm).mp h).2⟩

theorem big (pr : prime p = true) : 1 < p := ((prime_spec p).mp pr).1

theorem in_tail (v : Valid (p::ps) k) :
    Valid ps k ∧ prime p = true ∧ ¬ p ∣ k ∧ p ∉ ps := by
  obtain ⟨nd,h⟩ := v
  obtain ⟨a,b⟩ := List.nodup_cons.mp nd
  exact ⟨⟨b,fun x hx => h _ (List.mem_cons_of_mem _ hx)⟩,
    (h _ List.mem_cons_self).1,(h _ List.mem_cons_self).2,a⟩

def terms : List Nat → List Nat
  | [] => [1]
  | p::ps => terms ps ++ (terms ps).map (p * ·)

theorem prime_in (v : Valid ps k) (pr : prime p = true)
    (h : i ∈ terms ps) (d : p ∣ i) : p ∈ ps := by
  induction ps generalizing i with
  | nil =>
    simp [terms] at h
    have e := Nat.dvd_one.mp (h ▸ d : p ∣ 1)
    have := big pr
    omega
  | cons q ps ih =>
    obtain ⟨w,pq,_⟩ := in_tail v
    rw [terms,List.mem_append,List.mem_map] at h
    rcases h with a|⟨j,hj,rfl⟩
    · exact List.mem_cons_of_mem _ (ih w a d)
    by_cases a : p ∣ q
    · have f := ((prime_spec q).mp pq).2 p a
      have b := big pr
      exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih w hj (((Split.cop pr q).mpr a).dvd_of_dvd_mul_left d))

theorem unique (v : Valid ps k) : (terms ps).Nodup := by
  induction ps with
  | nil => simp [terms]
  | cons p ps ih =>
    obtain ⟨w,pr,_,np⟩ := in_tail v
    have pp := big pr
    have nd := ih w
    rw [terms,List.nodup_append]
    refine ⟨nd,ndmap nd (fun _ _ _ _ eq => Nat.mul_left_cancel (by omega : 0 < p) eq),?_⟩
    intro a ha b hb e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    subst a
    exact np (prime_in w pr ha (Nat.dvd_mul_right _ _))

theorem pos (v : Valid ps k) (h : i ∈ terms ps) : 0 < i := by
  induction ps generalizing i with
  | nil => simp [terms] at h;omega
  | cons p ps ih =>
    obtain ⟨w,pr,_⟩ := in_tail v
    rw [terms,List.mem_append,List.mem_map] at h
    rcases h with hi|⟨j,hj,rfl⟩
    · exact ih w hi
    exact Nat.mul_pos (Nat.le_of_lt (big pr)) (ih w hj)

def euler (ps : List Nat) := (↑(PairProduct.num ps):Rat)*recp (den ps)*recp (den ps)
def unit (ps : List Nat) := (↑(top ps):Rat)*recp (den ps)
def live (ps : List Nat) (t : Nat) := unit (ps.filter (fun p => decide (p ∣ t)))

theorem denpos (v : Valid ps k) : 0 < den ps := by
  induction ps with
  | nil => exact Nat.one_pos
  | cons p ps ih =>
    obtain ⟨w,pr,_⟩ := in_tail v
    exact Nat.mul_pos (Nat.le_of_lt (big pr)) (ih w)

theorem natpred (p : Nat) (pp : 0 < p) : (↑(p-1):Rat) = ↑p-1 := by
  have h := congrArg (fun n : Nat => (↑n:Rat)) (Nat.sub_add_cancel pp)
  rw [Rat.natCast_add] at h
  grind

theorem euler_step (v : Valid (p::ps) k) :
    euler (p::ps) = (1-recp p * recp p) * euler ps := by
  obtain ⟨w,pr,_⟩ := in_tail v
  have pp : 0 < p := Nat.le_of_lt (big pr)
  have inv := inverse p pp
  unfold euler
  rw [show den (p::ps) = p*den ps by rfl,recip_mul pp (denpos w),
    show PairProduct.num (p::ps) = (p*p-1)*PairProduct.num ps by rfl,
    Rat.natCast_mul,natpred _ (Nat.mul_pos pp pp),Rat.natCast_mul]
  grind

theorem live_step (v : Valid (p::ps) k) (t : Nat) :
    live (p::ps) t = if p ∣ t then (1-recp p)*live ps t else live ps t := by
  obtain ⟨w,pr,_⟩ := in_tail v
  have pp : 0 < p := Nat.le_of_lt (big pr)
  have inv := inverse p pp
  let l := ps.filter (fun p => decide (p ∣ t))
  have vl : Valid l k := ⟨w.1.filter _, fun _ hx => w.2 _ (List.mem_filter.mp hx).1⟩
  by_cases h : p ∣ t
  · simp only [live,List.filter_cons,decide_eq_true_eq,h,ite_true]
    change unit (p::l) = (1-recp p)*unit l
    unfold unit
    rw [show den (p::l) = p*den l by rfl,recip_mul pp (denpos vl),
      show top (p::l) = (p-1)*top l by rfl,Rat.natCast_mul,natpred p pp]
    grind
  · simp [live,h]

theorem perm_prod {a b : List Nat} (h : a.Perm b) : a.prod = b.prod := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.prod_cons,ih]
  | swap => simp only [List.prod_cons]; grind
  | trans _ _ u v => exact u.trans v

theorem as_weight (pk : 0 < k) (pm : 0 < M) (pt : 0 < t) (dv : t ∣ M)
    (T : Nat) :
    factorsWeight k T t = recp k * (cell k T 1 t * live (factors k M) t) := by
  have e : unit ((factors k M).filter (fun p => decide (p ∣ t))) = unit (factors k t) := by
    have h : ((factors k M).filter (fun p => decide (p ∣ t))).Perm (factors k t) := by
      apply (List.perm_ext_iff_of_nodup ((factors_valid k pm).1.filter _) (factors_valid k pt).1).mpr
      intro x
      simp only [List.mem_filter,mem pm,mem pt,decide_eq_true_eq]
      exact ⟨fun ⟨⟨_,h⟩,d⟩ => ⟨d,h⟩,fun ⟨d,h⟩ => ⟨⟨Nat.dvd_trans d dv,h⟩,d⟩⟩
    unfold unit top den
    rw [perm_prod (h.map (· - 1)),perm_prod h]
  unfold factorsWeight cell live FirstDensity.W Q
  rw [e,recip_mul pk (denpos (factors_valid k pt))]
  unfold unit
  simp only [Nat.one_dvd,and_true]
  split <;> grind

theorem density_eq (pk : 0 < k) (pm : 0 < M) :
    LinearBlock.density k M = recp k * (recp k * euler (factors k M)) := by
  unfold LinearBlock.density Q euler
  rw [recip_mul pk (denpos (factors_valid k pm))]
  grind

#print axioms as_weight
#print axioms density_eq
#print axioms unique
#print axioms euler_step
#print axioms live_step
end Egyptian.FactorTree
