import Finite

/-! A finite divisor sum with c as the innermost progression.
Keys store (a,D,f,c). Both b and e are reconstructed, not summed. -/
namespace Egyptian.Boxes
open Egyptian.Finite
abbrev Key := Nat × Nat × Nat × Nat

def encode (m : Nat) (p : Params) (f : Nat) : Key :=
  (p.a, m*p.d, f, p.c)

def num (k : Key) := k.1 * k.2.1 * k.2.2.2 - k.2.2.1
def cofactor (k : Key) := (k.1*k.1*k.2.1 + 1) / k.2.2.1
def param (m : Nat) (k : Key) : Params :=
  ⟨k.1, k.2.2.2 * cofactor k - k.1, k.2.2.2, k.2.1/m⟩

def valid (m : Nat) (k : Key) : Prop :=
  k.2.1 = m*(param m k).d ∧ Label m (num k) (param m k) (cofactor k) k.2.2.1

instance (m : Nat) (k : Key) : Decidable (valid m k) := by
  unfold valid Label
  infer_instance

theorem decode {m n e f : Nat} {p : Params} (h : Label m n p e f) :
    num (encode m p f) = n ∧ cofactor (encode m p f) = e ∧
    param m (encode m p f) = p := by
  rcases p with ⟨a,b,c,d⟩
  simp only [Label] at h
  obtain ⟨hm,_,_,_,_,_,_,hf,ce,nf,ef,_⟩ := h
  have hn : num (encode m ⟨a,b,c,d⟩ f) = n := by
    change a*(m*d)*c-f = n
    omega
  have he : cofactor (encode m ⟨a,b,c,d⟩ f) = e :=
    Nat.div_eq_of_eq_mul_left hf ef.symm
  refine ⟨hn, he, ?_⟩
  rw [param,he]
  simp [encode, Nat.mul_div_cancel_left _ hm, ce]

theorem encode_valid {m n e f : Nat} {p : Params} (h : Label m n p e f) :
    valid m (encode m p f) := by
  obtain ⟨hn,he,hp⟩ := decode h
  unfold valid
  rw [hp, hn, he]
  exact ⟨rfl,h⟩

theorem recover {m : Nat} {k : Key} (ok : valid m k) :
    encode m (param m k) k.2.2.1 = k := by
  unfold encode
  rw [← ok.1]
  rfl

/-- Includes the exceptional edge a = D = 1, where f divides 2. -/
theorem size {m n e f : Nat} {p : Params} (h : Label m n p e f) :
    p.a*(m*p.d)*p.c ≤ 4*n ∧ f ≤ 3*n := by
  obtain ⟨_,hn,_,_,_,_,he,_,_,nf,ef,_,ord⟩ := h
  have H : p.a*(m*p.d)*p.c ≤ 4*n := by
    by_cases big : 2 ≤ p.a*p.a*(m*p.d)
    · exact short_edge _ _ _ _ _ _ big ord nf ef
    · have := Nat.le_mul_of_pos_left f he
      omega
  omega

def grid (X : Nat) : List Key :=
  cross (pos (4*X)) fun a =>
  cross (pos (4*X/a)) fun D =>
  cross ((pos (min (a*a*D+1) (3*X))).filter fun f => decide (f ∣ a*a*D+1)) fun _ =>
  pos (4*X/(a*D))

theorem grid_nd (X : Nat) : (grid X).Nodup :=
  ndcross (ndpos _) fun _ => ndcross (ndpos _) fun _ =>
    ndcross ((ndpos _).sublist List.filter_sublist) fun _ => ndpos _

theorem complete {m n e f X : Nat} {p : Params} (h : Label m n p e f) (le : n ≤ X) :
    encode m p f ∈ grid X := by
  obtain ⟨bnd,fb⟩ := size h
  obtain ⟨hm,_,ha,_,hc,hd,he,hf,_,_,ef,_⟩ := h
  have hD := Nat.mul_pos hm hd
  have had := Nat.mul_pos ha hD
  have h0 := Nat.le_trans bnd (Nat.mul_le_mul_left 4 le)
  have h1 := Nat.le_trans (Nat.le_mul_of_pos_right _ hc) h0
  have h2 := Nat.le_trans (Nat.le_mul_of_pos_right _ hD) h1
  have dv : f ∣ p.a*p.a*(m*p.d)+1 := by rw [← ef]; exact Nat.dvd_mul_left _ _
  simp only [encode,grid,mem_cross,mem_pos,List.mem_filter,decide_eq_true_eq]
  refine ⟨⟨ha,h2⟩,⟨hD,(Nat.le_div_iff_mul_le ha).mpr ?_⟩,
    ⟨⟨hf,Nat.le_min.mpr ⟨Nat.le_of_dvd (by omega) dv,by omega⟩⟩,dv⟩,
    hc,(Nat.le_div_iff_mul_le had).mpr ?_⟩
  · rwa [Nat.mul_comm]
  · rwa [Nat.mul_comm]

def keys (m X : Nat) (accept : Nat → Bool) :=
  (grid X).filter fun k => decide (valid m k ∧ num k ≤ X) && accept (num k)

theorem mem_keys {m X : Nat} {accept : Nat → Bool} {k : Key} :
    k ∈ keys m X accept ↔ valid m k ∧ num k ≤ X ∧ accept (num k) = true := by
  simp only [keys,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨ok,h⟩,a⟩
    exact ⟨ok,h,a⟩
  · rintro ⟨ok,h,a⟩
    have hk := complete ok.2 h
    rw [recover ok] at hk
    exact ⟨hk,⟨ok,h⟩,a⟩

def row (m : Nat) (k : Key) := (num k, realize (num k) (param m k))

theorem row_inj {m : Nat} {u v : Key} (hu : valid m u) (hv : valid m v)
    (eq : row m u = row m v) : u = v := by
  obtain ⟨hn,ht⟩ := Prod.mk.inj eq
  have a := hu.2
  rw [hn] at a ht
  have good := ((labels_iff _ _ _).mpr ⟨_,_,a⟩).1
  have good' := ((labels_iff _ _ _).mpr ⟨_,_,hv.2⟩).1
  have hp := unique_params good good' ht
  rw [hp] at a
  obtain ⟨_,_,_,_,_,_,_,_,_,nf,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,nf',_⟩ := hv.2
  have ff := Nat.add_left_cancel (nf.trans nf'.symm)
  exact (recover hu).symm.trans (by rw [hp,ff,recover hv])

def oriented (m X : Nat) (accept : Nat → Bool) := (keys m X accept).map (row m)

theorem oriented_nd (m X : Nat) (accept : Nat → Bool) :
    (oriented m X accept).Nodup :=
  ndmap ((grid_nd X).sublist List.filter_sublist)
    fun _ ha _ hb => row_inj (mem_keys.mp ha).1 (mem_keys.mp hb).1

theorem mem_oriented {m X n : Nat} {accept : Nat → Bool} {t : Triple} :
    (n,t) ∈ oriented m X accept ↔
    IsI m n t ∧ t.y ≤ t.z ∧ n ≤ X ∧ accept n = true := by
  constructor
  · intro h
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨ok,le,test⟩ := mem_keys.mp hk
    obtain ⟨g,ord⟩ := (labels_iff _ _ _).mpr ⟨_,_,ok.2⟩
    exact ⟨realize_valid _ _ _ g, Nat.mul_le_mul_left _ ord, le,test⟩
  · rintro ⟨sol,ord,le,test⟩
    obtain ⟨p,e,f,lab,eq,_⟩ := (ordered_labels m n t).mp ⟨sol,ord⟩
    obtain ⟨hn,_,hp⟩ := decode lab
    apply List.mem_map.mpr
    refine ⟨encode m p f,mem_keys.mpr ⟨encode_valid lab,?_,?_⟩,?_⟩
    · rwa [hn]
    · rwa [hn]
    · rw [row,hp,hn,eq]

#print axioms size
#print axioms mem_keys
#print axioms oriented_nd
#print axioms mem_oriented
end Egyptian.Boxes
