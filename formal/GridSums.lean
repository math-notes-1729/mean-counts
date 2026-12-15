import CellAccuracy

namespace Egyptian.Fourth
open Egyptian.Dyadic
set_option maxHeartbeats 1700000

theorem perm_sum {l r : List Nat} (pr : l.Perm r) : l.sum = r.sum := by
  induction pr with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ia ib => exact ia.trans ib

theorem split_total {α : Type} (f : α → Nat) (m b : Nat) (h : ∀ a, m*f a ≤ b)
    (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum ∧
    m*(l.map f).sum + b*(l.filter p).length ≤ m*((l.filter p).map f).sum+b*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x
    cases e : p x <;> simp only [List.filter_cons,e,ite_true,Bool.false_eq_true,
      ite_false,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ] <;> omega

theorem sub_total {α : Type} [DecidableEq α] (f : α → Nat) (m b : Nat)
    (h : ∀ a, m*f a ≤ b) {l r : List α} (nl : l.Nodup) (nr : r.Nodup) (sub : l ⊆ r) :
    (l.map f).sum ≤ (r.map f).sum ∧
    m*(r.map f).sum + b*l.length ≤ m*(l.map f).sum+b*r.length := by
  let p : α → Bool := fun x => decide (x ∈ l)
  have e : (r.filter p).Perm l := by
    apply (List.perm_ext_iff_of_nodup (nr.sublist List.filter_sublist) nl).mpr
    intro x
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun i => i.2,fun i => ⟨sub i,i⟩⟩
  have s := split_total f m b h p r
  rwa [e.length_eq,perm_sum (e.map f)] at s

theorem total_err {α : Type} (f : α → Nat) (l : List α) {m q s : Nat} {x b : Rat}
    (e : ∀ a ∈ l, Err ↑s (↑q*(↑m*↑(f a))) x b) :
    Err ↑s (↑q*(↑m*↑(l.map f).sum)) (↑l.length*x) (↑l.length*b) := by
  induction l with
  | nil => simp; constructor <;> grind
  | cons a l ih =>
    have z := (e a (by simp)).add (ih (fun u hu => e u (by simp [hu])))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,
      Rat.mul_add,Rat.add_mul,Rat.one_mul]
    rw [Rat.add_comm _ x,Rat.add_comm _ b]
    exact z

variable {X G H m q s U V N : Nat}

theorem gap (e : U ≤ V) (a : m*V + (20*X)*G ≤ m*U+(20*X)*H)
    (b : s*(8*H) ≤ s*(8*G)+N) :
    Err ↑s (8*(↑q*(↑m*↑V))) (8*(↑q*(↑m*↑U))) (20*↑q*↑(X*N)) := by
  have c := Nat.mul_le_mul_left (8*s) a
  have d := Nat.mul_le_mul_left (20*X) b
  have t : s*(8*(m*V)) ≤ s*(8*(m*U))+20*(X*N) := by grind
  have cast := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left q t)
  have u := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left (s*8*q*m) e)
  have v := Rat.natCast_nonneg (a := 20*q*(X*N))
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at cast u v ⊢
  clear c d t a b
  constructor <;> grind

theorem missing (a : 8*G ≤ N) (b : N ≤ 8*H) (c : s*(8*H) ≤ s*(8*G)+N)
    (X : Nat) {t : Rat} (p : 0 ≤ t) (u : t ≤ 8) :
    Err ↑s (8*(↑G*(↑X*t))) (↑(X*N)*t) (8*↑(X*N)) := by
  have d := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left (s*X) a)
  have e := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left X (Nat.le_trans
    (Nat.mul_le_mul_left s b) c))
  have v := Rat.mul_le_mul_of_nonneg_right d p
  have w := Rat.mul_le_mul_of_nonneg_right e p
  have y := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a := X*N))
  have z := Rat.natCast_nonneg (a := X*N)
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at v w y z ⊢
  clear d e c b a
  constructor <;> grind

theorem combine (a : 8*G ≤ N) (b : N ≤ 8*H) (c : s*(8*H) ≤ s*(8*G)+N)
    (uv : U ≤ V) (bd : m*V+(20*X)*G ≤ m*U+(20*X)*H)
    {t : Rat} (p : 0 ≤ t) (u : t ≤ 8)
    (r : Err ↑s (↑q*(↑m*↑U)) (↑G*(↑X*t)) (↑G*(21*↑X))) :
    Err ↑s (8*(↑q*(↑m*↑V))) (↑(X*N)*t) ((29+20*↑q)*↑(X*N)) := by
  have e := (gap (q := q) uv bd c).link (r.scale (by decide +kernel : (0:Rat) ≤ 8))
  apply (e.link (missing a b c X p u)).relax
  have f := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left X a)
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at f ⊢
  grind

#print axioms sub_total
#print axioms total_err
#print axioms gap
#print axioms missing
#print axioms combine
end Egyptian.Fourth
