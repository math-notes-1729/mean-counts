import WindowSaving

/-! Extend from dyadic boxes to arbitrary integer starting points and partial boxes. -/
namespace Egyptian.RectCover
open Egyptian.LogBlocks
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {N J C R i j s k w : Nat}

open Egyptian.Intervals Egyptian.BalancedPacket
set_option exponentiation.threshold 1100
abbrev Pick := Nat → Nat → Nat → Bool

def rect (f : Pick) (a b u v : Nat) :=
  S (fun x => S (fun y => (selected f x y).length) b v) a u
def focus (A B : Nat) (f : Pick) : Pick := fun a D d =>
  decide (A ≤ a ∧ a ≤ 2*A ∧ B ≤ D ∧ D ≤ 2*B) && f a D d

theorem inside {f g : Nat → Nat} {a b u v : Nat}
    (l : b ≤ a) (h : a+u ≤ b+v)
    (cmp : ∀ x, a ≤ x → x < a+u → f x ≤ g x) : S f a u ≤ S g b v := by
  have m : S f a u ≤ S g a u := by
    unfold S
    have aux : ∀ xs : List Nat, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
      intro xs
      induction xs with
      | nil => exact fun _ => Nat.le_refl _
      | cons x xs ih =>
        intro t
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (t x List.mem_cons_self) (ih (fun i e => t i (List.mem_cons_of_mem _ e)))
    exact aux _ (fun _ e => (List.mem_range'_1.mp e).elim (cmp _))
  have eq : v = a-b+(u+(b+v-(a+u))) := by omega
  conv => rhs; rw [eq,join,show b+(a-b)=a by omega,join]
  omega

theorem reduce {f : Pick} {A B u v : Nat} (pa : 0 < A) (pb : 0 < B)
    (a : u ≤ A+1) (b : v ≤ B+1) :
    rect f A B u v ≤ rect (focus A B f) (2^A.log2) (2^B.log2)
      (2^A.log2+2^(A.log2+1)) (2^B.log2+2^(B.log2+1)) := by
  have la := Nat.log2_self_le (Nat.ne_of_gt pa)
  have lb := Nat.log2_self_le (Nat.ne_of_gt pb)
  have ha := Nat.lt_log2_self (n:=A)
  have hb := Nat.lt_log2_self (n:=B)
  rw [Nat.pow_succ] at ha hb
  apply inside la (by rw [Nat.pow_succ]; omega)
  intro x p q
  apply inside lb (by rw [Nat.pow_succ]; omega)
  intro y r s
  have eq : focus A B f x y = f x y := by
    funext d
    simp [focus,show A ≤ x ∧ x ≤ 2*A ∧ B ≤ y ∧ y ≤ 2*B by omega]
  simp [selected,eq]

theorem narrow_focus {f : Pick} {A B : Nat}
    (hw : ∀ a D, A ≤ a → a ≤ 2*A → B ≤ D → D ≤ 2*B → narrow w (selected f a D))
    (a D : Nat) : narrow w (selected (focus A B f) a D) := by
  by_cases h : A ≤ a ∧ a ≤ 2*A ∧ B ≤ D ∧ D ≤ 2*B
  · have e : focus A B f a D = f a D := by funext d; simp [focus,h]
    simpa only [selected,e] using hw a D h.1 h.2.1 h.2.2.1 h.2.2.2
  · intro d hd
    simp [selected_iff,focus,h] at hd

theorem four (f : Pick) (i j : Nat) :
    rect f (2^i) (2^j) (2^i+2^(i+1)) (2^j+2^(j+1)) =
      (mass f i j + mass f i (j+1)) + (mass f (i+1) j + mass f (i+1) (j+1)) := by
  have split (x : Nat) :
      S (fun y => (selected f x y).length) (2^j) (2^j+2^(j+1)) =
        S (fun y => (selected f x y).length) (2^j) (2^j) +
        S (fun y => (selected f x y).length) (2^(j+1)) (2^(j+1)) := by
    rw [join,← Nat.mul_two,← Nat.pow_succ]
  have add (g h : Nat → Nat) (a u : Nat) :
      S (fun x => g x+h x) a u = S g a u + S h a u := by
    unfold S
    generalize List.range' a u = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons];omega
  unfold rect mass
  rw [join,← Nat.mul_two,← Nat.pow_succ]
  simp only [split,add]

theorem four_cost {a b c d t P n : Nat}
    (a₁ : a^n ≤ t^n*P) (b₁ : b^n ≤ t^n*P)
    (c₁ : c^n ≤ t^n*P) (d₁ : d^n ≤ t^n*P) :
    (a+b+(c+d))^n ≤ (4*t)^n*P := by
  let r := max (max a b) (max c d)
  have e : r=a ∨ r=b ∨ r=c ∨ r=d := by omega
  have u : r^n ≤ t^n*P := by rcases e with h|h|h|h <;> rw [h] <;> assumption
  have v := Nat.pow_le_pow_left (show a+b+(c+d) ≤ 4*r by omega) n
  rw [Nat.mul_pow] at v
  rw [Nat.mul_pow 4 t,Nat.mul_assoc]
  exact Nat.le_trans v (Nat.mul_le_mul_left _ u)

theorem padded {A B : Nat} {f : Pick}
    (hx : 0 < A) (hy : 0 < B)
    (h : ∀ i j, A.log2 ≤ i → i ≤ A.log2+1 → B.log2 ≤ j → j ≤ B.log2+1 →
      (mass f i j)^1000 ≤ (2*(2^i*2^j))^1000*N^999) :
    (rect f (2^A.log2) (2^B.log2) (2^A.log2+2^(A.log2+1)) (2^B.log2+2^(B.log2+1)))^1000 ≤
      (32*(A*B))^1000*N^999 := by
  have a : 2^(A.log2+1) ≤ 2*A := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hx))
  have b : 2^(B.log2+1) ≤ 2*B := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hy))
  have z : ∀ i j, A.log2 ≤ i → i ≤ A.log2+1 → B.log2 ≤ j → j ≤ B.log2+1 →
      (mass f i j)^1000 ≤ (8*(A*B))^1000*N^999 := by
    intro i j l u v w
    have t := Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_right (by decide) u) a)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) w) b)
    have e : 2*(2^i*2^j) ≤ 8*(A*B) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 t)
      exact Nat.le_of_eq (by grind)
    exact Nat.le_trans (h i j l u v w) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e 1000))
  rw [four,show 32*(A*B)=4*(8*(A*B)) by omega]
  apply four_cost <;> apply z <;> omega

theorem integer_boxes (C : Nat) :
    ∃ M, ∀ N ≥ M, ∀ A B u v w : Nat, ∀ f : Pick,
    0 < A → 0 < B → u ≤ A+1 → v ≤ B+1 →
    A.log2+1+(B.log2+1) ≤ C*N → N ≤ min A.log2 B.log2 * N.log2^11 →
    16*w^2 ≤ N →
    (∀ a D, A ≤ a → a ≤ 2*A → B ≤ D → D ≤ 2*B → narrow w (selected f a D)) →
    (rect f A B u v)^1000 ≤ (32*(A*B))^1000*N^999 := by
  obtain ⟨M,h⟩ := WindowScale.short_windows C
  refine ⟨M,?_⟩
  intro N big A B u v w f pa pb len wid scale side cut win
  apply Nat.le_trans (Nat.pow_le_pow_left (reduce pa pb len wid) 1000)
  apply padded pa pb
  intro i j a b c d
  have t := Nat.mul_le_mul_right (N.log2^11)
    (show min A.log2 B.log2 ≤ min i j by omega)
  exact h N big i j w _ (by omega) (Nat.le_trans side t) cut
    (fun x y _ _ _ _ => narrow_focus win x y)

#print axioms inside
#print axioms reduce
#print axioms narrow_focus
#print axioms four
#print axioms four_cost
#print axioms padded
#print axioms integer_boxes
end Egyptian.RectCover
