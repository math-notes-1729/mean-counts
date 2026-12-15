import BalancedRoots
import SecondBoundary

namespace Egyptian.BalancedBox
open Egyptian.Finite Egyptian.FirstBases
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Egyptian.BalancedRoots (spacing key base linear)
open Egyptian.SecondBoundary (constant_cross_length)
variable {A B b r x y v : Nat}

def hits (A B v : Nat) :=
  (cross (List.range' A A) (fun _ => List.range' B B)).filter
    (fun t => decide (v ∣ t.1*t.1*t.2+1))

theorem hit : (x,y) ∈ hits A B v ↔ A ≤ x ∧ x < A+A ∧ B ≤ y ∧ y < B+B ∧ v ∣ x*x*y+1 := by
  simp only [hits,List.mem_filter,mem_cross,List.mem_range'_1,decide_eq_true_eq]
  grind

theorem hit_nd (A B v : Nat) : (hits A B v).Nodup :=
  (ndcross List.nodup_range' (fun _ => List.nodup_range')).filter _

theorem narrow (p : 0 < v) (h : x/v = y/v) (d : v ∣ x-y) : x ≤ y := by
  have a := Nat.lt_mul_div_succ x p
  rw [h,Nat.mul_succ] at a
  have u := Nat.mul_div_le y v
  by_cases e : y < x
  · have := Nat.le_of_dvd (by omega) d;omega
  · omega

theorem same_strip (p : 0 < v) (u : A ≤ x) (w : A ≤ y)
    (h : (x-A)/v = (y-A)/v) (d : v ∣ x-y) (e : v ∣ y-x) : x=y := by
  have f := narrow p h (by rwa [show x-A-(y-A)=x-y by omega])
  have g := narrow p h.symm (by rwa [show y-A-(x-A)=y-x by omega])
  omega

theorem small {t : Nat} (h : x ≤ t) : x/v < t/v+1 :=
  Nat.lt_succ_of_le (Nat.div_le_div_right h)

theorem encode {α : Type} (A B v : Nat) (f : Nat × Nat → α) (ys : List α)
    (p : ∀ t ∈ hits A B v, f t ∈ ys)
    (i : ∀ t ∈ hits A B v, ∀ u ∈ hits A B v, f t=f u → t=u) :
    (hits A B v).length ≤ ys.length := by
  have nd := ndmap (hit_nd A B v) i
  have sub : (hits A B v).map f ⊆ ys := by
    intro x hx
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp hx
    exact p a b
  simpa only [List.length_map] using nd.length_le_of_subset sub

theorem linear_side (p : 0 < v) (h : v ≤ B) (A : Nat) :
    v*(hits A B v).length ≤ 2*A*B := by
  let code := fun t : Nat × Nat => (t.1,(t.2-B)/v)
  let ys := cross (List.range' A A) (fun _ => List.range (B/v+1))
  have w : (hits A B v).length ≤ ys.length := by
    apply encode A B v code
    · rintro ⟨a,D⟩ m
      obtain ⟨x,y,j,k,_⟩ := hit.mp m
      exact mem_cross.mpr ⟨List.mem_range'_1.mpr ⟨x,y⟩,List.mem_range.mpr (small (by omega))⟩
    · rintro ⟨a,D⟩ m ⟨u,E⟩ n e
      obtain ⟨_,_,x,_,s⟩ := hit.mp m
      obtain ⟨_,_,y,_,t⟩ := hit.mp n
      simp only [code,Prod.mk.injEq] at e ⊢
      obtain ⟨rfl,g⟩ := e
      exact ⟨rfl,same_strip p x y g (linear rfl s t) (linear rfl t s)⟩
  unfold ys at w
  rw [constant_cross_length,List.length_range',List.length_range] at w
  have z := Nat.mul_le_mul_left v w
  have u : v*(B/v+1) ≤ 2*B := by rw [Nat.mul_succ];have := Nat.mul_div_le B v;omega
  have := Nat.mul_le_mul_left A u
  grind

noncomputable def code (A B b r : Nat) (t : Nat × Nat) :=
  (t.1%b,(t.2-B)/b,key r (base r t.2) t.1,(2*(t.1-A))/(b*r))

def target (A B b r : Nat) :=
  cross (List.range b) (fun _ => cross (List.range (B/b+1)) (fun _ =>
    cross (dvs r) (fun _ => List.range ((2*A)/(b*r)+1))))

theorem lands (pb : 0 < b) (pr : 0 < r) (t : Nat × Nat) (h : t ∈ hits A B (b*r)) :
    code A B b r t ∈ target A B b r := by
  obtain ⟨x,y⟩ := t
  obtain ⟨_,a,_,d,_⟩ := hit.mp h
  refine mem_cross.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ pb),mem_cross.mpr
    ⟨List.mem_range.mpr (small (by omega)),mem_cross.mpr ⟨?_,List.mem_range.mpr (small (by omega))⟩⟩⟩
  exact (dv pr).mpr (Nat.gcd_dvd_right _ _)

theorem inject (pb : 0 < b) (pr : 0 < r) (co : Nat.Coprime b r)
    (t : Nat × Nat) (h : t ∈ hits A B (b*r)) (u : Nat × Nat) (k : u ∈ hits A B (b*r))
    (e : code A B b r t = code A B b r u) : t=u := by
  obtain ⟨x,D⟩ := t
  obtain ⟨y,E⟩ := u
  obtain ⟨a,_,d,_,s⟩ := hit.mp h
  obtain ⟨c,_,v,_,t⟩ := hit.mp k
  simp only [code,Prod.mk.injEq] at e
  obtain ⟨m,g,f,l⟩ := e
  have p := Nat.dvd_trans (Nat.dvd_mul_right b r) s
  have q := Nat.dvd_trans (Nat.dvd_mul_right b r) t
  have de := same_strip pb d v g (linear m p q) (linear m.symm q p)
  subst E
  have i := spacing co s t m f
  have j := spacing co t s m.symm f.symm
  have z := Nat.mul_pos pb pr
  have l₁ := narrow z l (by rwa [show 2*(x-A)-2*(y-A)=2*(x-y) by omega])
  have l₂ := narrow z l.symm (by rwa [show 2*(y-A)-2*(x-A)=2*(y-x) by omega])
  have : x=y := by omega
  rw [this]

#print axioms hit
#print axioms linear_side
#print axioms lands
#print axioms inject
end Egyptian.BalancedBox
