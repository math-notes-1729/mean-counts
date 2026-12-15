import FirstWindow
import BoxPoints

/-! Exact transfer of a list of factor pairs to the original Type I keys.
The Boolean d is true when f is the smaller factor. The independent
Boolean s denotes a strict second copy, as in FirstWindow.fibre. -/
namespace Egyptian.FactorLift
open Egyptian.Finite Egyptian.Boxes Egyptian.FirstWindow Egyptian.BoxPoints
set_option maxHeartbeats 1500000

def proper (x : Point) :=
  x.1 < x.2.2.2 ∧ x.1*x.2.2.2 = x.2.1*x.2.1*x.2.2.1+1

def project (k : Key) : Point :=
  let f := k.2.2.1
  let e := cofactor k
  (min f e,k.1,k.2.1,max f e)

def side (k : Key) := decide (k.2.2.1 < cofactor k)
def factor (d : Bool) (x : Point) := if d then x.1 else x.2.2.2
def key (d : Bool) (x : Point) (c : Nat) : Key :=
  (x.2.1,x.2.2.1,factor d x,c)

variable {x : Point} {d s : Bool} {k : Key} {m X : Nat} {P : Nat → Bool}
variable {l : List Point}

theorem back (p : proper x) (d : Bool) (c : Nat) :
    project (key d x c) = x ∧ side (key d x c) = d := by
  rcases x with ⟨t,a,D,h⟩
  change t < h ∧ t*h = a*a*D+1 at p
  have u : 0 < t := Nat.pos_of_mul_pos_right (by rw [p.2];omega : 0 < t*h)
  have v : 0 < h := by omega
  have e : (a*a*D+1)/t = h := Nat.div_eq_of_eq_mul_right u p.2.symm
  have f : (a*a*D+1)/h = t := Nat.div_eq_of_eq_mul_left v p.2.symm
  cases d <;> simp [project,side,key,factor,cofactor,e,f] <;> omega

theorem recover (k : Key) : key (side k) (project k) k.2.2.2 = k := by
  rcases k with ⟨a,D,f,c⟩
  simp [project,side,key,factor]
  split <;> omega

def cs (d s : Bool) (m X : Nat) (P : Nat → Bool) (x : Point) :=
  fibre s m X P x.2.1 x.2.2.1 (factor d x)

def generate (d s : Bool) (m X : Nat) (P : Nat → Bool) (l : List Point) :=
  (cross l (cs d s m X P)).map fun u => key d u.1 u.2

def restrict (d : Bool) (l : List Point) (ks : List Key) :=
  ks.filter fun k => decide (project k ∈ l ∧ side k = d)

theorem generate_nd (n : l.Nodup) (p : ∀ x ∈ l, proper x) :
    (generate d s m X P l).Nodup := by
  apply ndmap (ndcross n (fun _ => fibre_nd _ _ _ _ _ _ _))
  rintro ⟨x,c⟩ h ⟨y,b⟩ w eq
  change key d x c = key d y b at eq
  have hx := (back (p x (mem_cross.mp h).1) d c).1
  have hy := (back (p y (mem_cross.mp w).1) d b).1
  rw [eq,hy] at hx
  exact Prod.ext hx.symm (congrArg (fun z : Key => z.2.2.2) eq)

theorem key_fibre :
    k.2.2.2 ∈ fibre s m X P k.1 k.2.1 k.2.2.1 ↔
      k ∈ chosen s m (keys m X (Band.hi P X)) := by
  rcases k with ⟨a,D,f,c⟩
  rw [mem_chosen,mem_fibre]
  exact ⟨fun ⟨h,t⟩ => ⟨h,fun e => (strict_iff h).mpr (t e)⟩,
    fun ⟨h,t⟩ => ⟨h,fun e => (strict_iff h).mp (t e)⟩⟩

theorem transfer (n : l.Nodup) (p : ∀ x ∈ l, proper x) (d s : Bool)
    (m X : Nat) (P : Nat → Bool) :
    (generate d s m X P l).Perm
      (restrict d l (chosen s m (keys m X (Band.hi P X)))) := by
  have nd : (keys m X (Band.hi P X)).Nodup := (grid_nd X).sublist List.filter_sublist
  have nc : (chosen s m (keys m X (Band.hi P X))).Nodup := nd.sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup (generate_nd n p) (nc.sublist List.filter_sublist)).mpr
  intro k
  simp only [generate,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨x,c⟩,w,rfl⟩
    obtain ⟨h,v⟩ := mem_cross.mp w
    obtain ⟨a,b⟩ := back (p x h) d c
    exact ⟨key_fibre.mp v,a.symm ▸ h,b⟩
  · rintro ⟨h,w,rfl⟩
    refine ⟨(project k,k.2.2.2),mem_cross.mpr ⟨w,?_⟩,recover k⟩
    have v := key_fibre.mpr h
    have f : factor (side k) (project k) = k.2.2.1 :=
      congrArg (fun z : Key => z.2.2.1) (recover k)
    rw [cs,f]
    exact v

#print axioms back
#print axioms recover
#print axioms generate_nd
#print axioms key_fibre
#print axioms transfer
end Egyptian.FactorLift
