import LogWindows

/-! Enclose an arbitrary real cutoff between X and Y. Lower and upper logarithm meshes can be chosen independently. -/
namespace Egyptian.LogEnvelope
open Egyptian.IntegralLog Egyptian.Harmonic Egyptian.Dyadic
set_option maxRecDepth 4096
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {X n m y i j t : Nat}

open Egyptian.LogReadings Egyptian.RectCover
open Egyptian.BalancedPacket (selected selected_iff)
set_option exponentiation.threshold 1100
variable {A B X Y W C : Nat}

theorem grow {a b n : Nat} (pa : 0 < a) (h : a ≤ 2^n*b) :
    L a ≤ L b + n := by
  have t := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=b)) (Nat.pow_pos (n:=n) (by decide : 0 < 2))
  rw [← Nat.pow_add] at t
  have v := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt pa)) h) t
  have w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp v
  unfold L
  omega

theorem size_from_row {x y c n : Nat} (pa : A ≤ x) (pb : B ≤ y)
    (pc : 0 < c) (key : x*y*c ≤ 4*n) (cut : n ≤ Y) : A*B ≤ 4*Y :=
  Nat.le_trans (Nat.mul_le_mul pa pb)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ pc) (Nat.le_trans key (Nat.mul_le_mul_left 4 cut)))

theorem size_pair (pa : 0 < A) (pb : 0 < B) (area : A*B ≤ 4*Y) :
    A.log2+1+(B.log2+1) ≤ 6*L Y := by
  have a := grow (n:=2) pa (Nat.le_trans (Nat.le_mul_of_pos_right A pb) area)
  have b := grow (n:=2) pb (Nat.le_trans (Nat.le_mul_of_pos_left B pa) area)
  unfold L at *
  omega

theorem binary (x : 2 ≤ X) (y : 0 < Y) (u : Y ≤ 2*X) (r : Nat) :
    (↑(L Y):Rat) ≤ 8*right X r := by
  have a := grow (n:=1) y u
  have b := Rat.natCast_le_natCast.mpr (show L Y ≤ 2*L X by
    have v : 1 ≤ L X := Nat.succ_pos _
    omega)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at b
  have h := LogReadings.binary x r
  grind

theorem side (x : 2 ≤ X) (y : 0 < Y) (u : Y ≤ 2*X) (a : 2 ≤ A)
    (h : 16384 ≤ (L Y).log2)
    (cmp : right X i ≤ left A j * (upperLogLog Y t)^10) :
    L Y ≤ A.log2 * (L Y).log2^11 := by
  have v := Harmonic.power_mono (outer Y t).1 (outer Y t).2 10
  have b := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left v (CommonLog.positive A j))
    (Rat.mul_le_mul_of_nonneg_right (CommonLog.upper A j)
      (Rat.pow_nonneg Rat.natCast_nonneg))
  have g := Rat.le_trans (binary x y u i)
    (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans cmp b) (by decide +kernel))
  have l : L Y ≤ 8 * (L A * (L (L Y))^10) := by
    apply Rat.natCast_le_natCast.mp
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow] using g
  have ap := (Nat.le_log2 (show A ≠ 0 by omega)).mpr (show 2^1 ≤ A by omega)
  have z := Nat.mul_le_mul_left 8 (Nat.mul_le_mul (show L A ≤ 2*A.log2 by unfold L;omega)
    (Nat.pow_le_pow_left (show L (L Y) ≤ 2*(L Y).log2 by change (L Y).log2+1 ≤ _;omega) 10))
  apply Nat.le_trans (Nat.le_trans l z)
  rw [Nat.mul_pow,Nat.pow_succ _ 10]
  have r := Nat.mul_le_mul_left (A.log2 * (L Y).log2^10) h
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans r (Nat.le_of_eq (by grind)))

theorem target {q u : Nat} (hx : 2 ≤ X) (py : 0 < Y) (xy : Y ≤ 2*X)
    (h : u^1000 ≤ (32*q)^1000*(L Y)^999) (r : Nat) :
    (↑u:Rat)^1000 ≤ (↑(256*q:Nat):Rat)^1000*(right X r)^999 := by
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_pow] at a
  have b := Harmonic.power_mono Rat.natCast_nonneg (binary hx py xy r) 999
  rw [CommonLog.mul_power] at b
  have t := Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left b (Rat.pow_nonneg Rat.natCast_nonneg))
  rw [← Rat.mul_assoc] at t
  have p : 0 ≤ right X r := sum_nonneg
    (fun _ _ _ => Rat.le_of_lt (Harmonic.positive _ (by omega)))
  apply Rat.le_trans t
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg p)
  rw [show 256*q = 32*q*8 by omega,Rat.natCast_mul (32*q) 8,Rat.natCast_ofNat,CommonLog.mul_power]
  exact Rat.mul_le_mul_of_nonneg_left
    (MomentWords.pow_step (by decide +kernel) (by decide)) (Rat.pow_nonneg Rat.natCast_nonneg)

def active (A B u v : Nat) (f : Pick) : Pick := fun a D d =>
  decide (A ≤ a ∧ a < A+u ∧ B ≤ D ∧ D < B+v) && f a D d

def Fits (X Y A B : Nat) :=
  ∀ r, right X r ≤ left (min A B) r * (upperLogLog Y r)^10

def Chosen (Y A B u v W : Nat) (f : Pick) :=
  ∀ a D, A ≤ a → a < A+u → B ≤ D → D < B+v →
    ∀ d ∈ selected f a D, ∀ e ∈ selected f a D, ∀ r, close Y W d e r

theorem restrict_pick (f : Pick) (A B u v : Nat) :
    RectCover.rect f A B u v ≤ RectCover.rect (active A B u v f) A B u v := by
  unfold RectCover.rect
  apply inside (Nat.le_refl _) (Nat.le_refl _)
  intro a la ha
  apply inside (Nat.le_refl _) (Nat.le_refl _)
  intro d ld hd
  have e : active A B u v f a d = f a d := by
    funext n
    simp [active,la,ha,ld,hd]
  simp [selected,e]

theorem restrict_window {f : Pick} {u v : Nat} (h : Chosen Y A B u v W f) :
    LogWindows.Windows Y A B W (active A B u v f) := by
  intro a D _ _ _ _ d hd e he r
  have m := (selected_iff.mp hd)
  have n := (selected_iff.mp he)
  simp only [active,Bool.and_eq_true,decide_eq_true_eq] at m n
  obtain ⟨ld,⟨l,p,b,u⟩,td⟩ := m
  exact h a D l p b u d (selected_iff.mpr ⟨ld,td⟩) e (selected_iff.mpr ⟨n.1,n.2.2⟩) r

theorem threshold (W : Nat) : 16384 ≤ 2*(W+8192+16) ∧ 2*(W+16) ≤ 2*(W+8192+16) :=
  ⟨Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_left 8192 W) (Nat.le_add_right _ 16)),
   Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩

theorem on_boxes (C W : Nat) : ∃ M, ∀ X ≥ M, ∀ Y, X ≤ Y → Y ≤ 2*X →
    ∀ A B u v : Nat, ∀ f : Pick, 2 ≤ A → 2 ≤ B → u ≤ A+1 → v ≤ B+1 →
    A.log2+1+(B.log2+1) ≤ C*L Y → Fits X Y A B → Chosen Y A B u v W f →
    ∀ r, (↑(RectCover.rect f A B u v):Rat)^1000 ≤
      (↑(256*(A*B):Nat):Rat)^1000 * (right X r)^999 := by
  obtain ⟨M,h⟩ := integer_boxes C
  obtain ⟨X₀,h₀⟩ := LogWindows.start M (W+8192)
  refine ⟨X₀,?_⟩
  intro X big Y l t A B u v f a b len wid sc s win r
  have px := (h₀ X big).1
  obtain ⟨py,g,k,e⟩ := h₀ Y (Nat.le_trans big l)
  have j : 0 < Y := by omega
  have z := side px j t (show 2 ≤ min A B by omega) (Nat.le_trans (threshold W).1 e) (s 0)
  have mono {x y : Nat} (u : 2 ≤ x) (v : x ≤ y) : x.log2 ≤ y.log2 :=
    (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le (by omega : x ≠ 0)) v)
  have eq : (min A B).log2 = min A.log2 B.log2 := by
    rcases Nat.le_total A B with m|m
    · rw [Nat.min_eq_left m,Nat.min_eq_left (mono a m)]
    · rw [Nat.min_eq_right m,Nat.min_eq_right (mono b m)]
  rw [eq] at z
  apply target px j t
  apply Nat.le_trans (Nat.pow_le_pow_left (restrict_pick f A B u v) 1000)
  exact h _ g A B u v (LogWindows.widthAt (L Y)) _ (by omega) (by omega) len wid sc z
    (LogWindows.width_size (L Y) (Nat.succ_pos _) (Nat.le_trans (by decide) k)).2
    (LogWindows.convert k (Nat.le_trans (threshold W).2 e) (restrict_window win))

theorem balanced (W : Nat) : ∃ M, ∀ X ≥ M, ∀ Y, X ≤ Y → Y ≤ 2*X →
    ∀ A B u v : Nat, ∀ f : Pick, 2 ≤ A → 2 ≤ B → u ≤ A+1 → v ≤ B+1 →
    A*B ≤ 4*Y → Fits X Y A B → Chosen Y A B u v W f →
    ∀ r, (↑(RectCover.rect f A B u v):Rat)^1000 ≤
      (↑(256*(A*B):Nat):Rat)^1000 * (right X r)^999 := by
  obtain ⟨M,h⟩ := on_boxes 6 W
  exact ⟨M,fun X x Y l t A B u v f a b len wid z =>
    h X x Y l t A B u v f a b len wid (size_pair (by omega) (by omega) z)⟩

#print axioms grow
#print axioms size_from_row
#print axioms size_pair
#print axioms binary
#print axioms side
#print axioms target
#print axioms restrict_pick
#print axioms restrict_window
#print axioms threshold
#print axioms on_boxes
#print axioms balanced
end Egyptian.LogEnvelope
