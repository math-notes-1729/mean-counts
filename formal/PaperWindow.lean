import LogEnvelope
import TypeI

/-! Link the estimate to an actual Type I row. A pair's log interval
may have any location. Only the upper bound on its length is uniform. -/
namespace Egyptian.PaperWindow
open Egyptian.IntegralLog Egyptian.BalancedPacket Egyptian.LogEnvelope
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1100

variable {X Y W A B u v : Nat} {f : RectCover.Pick}

/-- The endpoints can be any outward enclosures on each mesh. -/
def Intervals (Y A B u v W : Nat) (f : RectCover.Pick) :=
  ∀ a D, A ≤ a → a < A+u → B ≤ D → D < B+v → ∀ r,
    ∃ l h : Rat, l ≤ h ∧ (h-l)^3 ≤ ↑W * left Y r ∧
      ∀ d ∈ selected f a D, l ≤ left d r ∧ right d r ≤ h

theorem windows (p : Intervals Y A B u v W f) : Chosen Y A B u v W f := by
  intro a D aa ax bd bx d hd e he j
  obtain ⟨l,h,_,w,t⟩ := p a D aa ax bd bx j
  have v := (t d hd).2
  have b := (t e he).1
  rcases (Rat.le_total : right d j ≤ left e j ∨ left e j ≤ right d j) with z|z
  · exact Or.inl z
  · exact Or.inr (Rat.le_trans (Harmonic.power_mono
      (by grind : 0 ≤ right d j-left e j) (by grind : right d j-left e j ≤ h-l) 3) w)

def Row (Y A B : Nat) :=
  ∃ (m n : Nat) (p : Params), n ≤ Y ∧ A ≤ p.a ∧ B ≤ m*p.d ∧ Good m n p ∧ p.a ≤ p.b

theorem area (a : 2 ≤ A) (b : 2 ≤ B) (h : Row Y A B) : A*B ≤ 4*Y := by
  obtain ⟨m,n,p,y,l,t,u,v⟩ := h
  obtain ⟨e,z,_,_,_,_,pc,_,_,_,_,nf,ef,_,ord⟩ := (labels_iff m n p).mp ⟨u,v⟩
  have large : 2 ≤ p.a*p.a*(m*p.d) :=
    Nat.le_trans (by decide : 2 ≤ 2*2*2)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans a l) (Nat.le_trans a l)) (Nat.le_trans b t))
  exact size_from_row l t pc (short_edge _ _ _ _ _ _ large ord nf ef) y

theorem estimate (W : Nat) : ∃ M, ∀ X ≥ M, ∀ Y, X ≤ Y → Y ≤ 2*X →
    ∀ A B u v : Nat, ∀ f : RectCover.Pick, 2 ≤ A → 2 ≤ B → u ≤ A+1 → v ≤ B+1 →
    Row Y A B → Fits X Y A B → Intervals Y A B u v W f →
    ∀ r, (↑(RectCover.rect f A B u v):Rat)^1000 ≤
      (↑(256*(A*B):Nat):Rat)^1000 * (right X r)^999 := by
  obtain ⟨M,h⟩ := LogEnvelope.balanced W
  exact ⟨M,fun X x Y l t A B u v f a b len wid z s i =>
    h X x Y l t A B u v f a b len wid (area a b z) s (windows i)⟩

theorem extreme (g : Nat → Rat) (xs : List Nat) (ne : xs ≠ []) :
    ∃ d ∈ xs, ∀ e ∈ xs, g e ≤ g d := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x,List.mem_cons_self,by intro e he; simp at he; rw [he]; exact Rat.le_refl⟩
    obtain ⟨d,m,h⟩ := ih empty
    rcases (Rat.le_total : g x ≤ g d ∨ g d ≤ g x) with u|u
    · refine ⟨d,List.mem_cons_of_mem _ m,?_⟩
      intro e he
      rcases List.mem_cons.mp he with a|b
      · rw [a];exact u
      · exact h e b
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro e he
      rcases List.mem_cons.mp he with a|b
      · rw [a];exact Rat.le_refl
      · exact Rat.le_trans (h e b) u

theorem equivalent : Intervals Y A B u v W f ↔ Chosen Y A B u v W f := by
  refine ⟨windows,?_⟩
  intro h a D aa ax bd bx j
  have zero := Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (CommonLog.positive Y j)
  have eq (x : Rat) : (x-x)^3 = 0 := by rw [show x-x = 0 by grind]; decide +kernel
  by_cases e : selected f a D = []
  · exact ⟨0,0,Rat.le_refl,by rw [eq]; exact zero,by simp [e]⟩
  obtain ⟨d,hd,hi⟩ := extreme (fun k => right k j) _ e
  obtain ⟨b,hb,lo⟩ := extreme (fun k => -left k j) _ e
  have l (k : Nat) (hk : k ∈ selected f a D) : left b j ≤ left k j := by
    have p : -left k j ≤ -left b j := lo k hk
    grind
  have close := h a D aa ax bd bx d hd b hb j
  rcases (Rat.le_total : right d j ≤ left b j ∨ left b j ≤ right d j) with le|le
  · exact ⟨left b j,left b j,Rat.le_refl,by rw [eq]; exact zero,fun k hk =>
      ⟨l k hk,Rat.le_trans (hi k hk) le⟩⟩
  refine ⟨left b j,right d j,le,?_,fun k hk => ⟨l k hk,hi k hk⟩⟩
  rcases close with t|t
  · rw [Rat.le_antisymm t le]
    rw [eq]; exact zero
  exact t

#print axioms windows
#print axioms area
#print axioms estimate
#print axioms extreme
#print axioms equivalent
end Egyptian.PaperWindow
