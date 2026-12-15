import FirstDensity
import HarmonicTail

namespace Egyptian.HarmonicTail
open Egyptian.Harmonic Egyptian.FirstDensity
set_option maxHeartbeats 2000000

variable {k t M H F T A d z Y s n : Nat}

def factorsWeight (k T t : Nat) : Rat :=
  if t%k=T%k then ↑(FirstDensity.W k t)*recp (Q k t) else 0

def approxWeight (k A T M t : Nat) : Rat := ↑(count M (finiteTest k A T M) t)
def Z (k A T M : Nat) := Harmonic.mass 0 M (approxWeight k A T M)

theorem supply (pk : 0 < k) (pm : 0 < M) (N : Nat) :
    ∃ H, 0 < H ∧ M ∣ H ∧ ∀ t, 0 < t → t ≤ N → k*t ∣ H ∧ Q k t ∣ H := by
  induction N with
  | zero => exact ⟨M,pm,Nat.dvd_refl _,by intros;omega⟩
  | succ n ih =>
    obtain ⟨H,p,d,h⟩ := ih
    let L := k*(n+1)*Q k (n+1)
    have pl := Nat.mul_pos (Nat.mul_pos pk (Nat.succ_pos n)) (Q_pos pk (Nat.succ_pos n))
    refine ⟨H*L,Nat.mul_pos p pl,Nat.dvd_trans d (Nat.dvd_mul_right _ _),fun t pt le => ?_⟩
    by_cases e : t=n+1
    · subst t
      exact ⟨Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _),
        Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)⟩
    obtain ⟨a,b⟩ := h t pt (by omega)
    exact ⟨Nat.dvd_trans a (Nat.dvd_mul_right _ _),Nat.dvd_trans b (Nat.dvd_mul_right _ _)⟩

theorem exact_row (pk : 0 < k) (pt : 0 < t) (ok : FirstLift.Compatible k A T d z)
    (dv : k*t ∣ H) (qd : Q k t ∣ H) :
    (↑(count H (exactTest k A T) t):Rat) = ↑H*factorsWeight k T t := by
  unfold factorsWeight
  split
  next ht =>
    have c := FirstLift.change_class ok rfl ht
    have r := full_density pk pt c qd
    have e : exactTest k A T t = FirstBases.good k t A := by
      funext x
      simp [exactTest,zone,ht,FirstBases.good]
    have eq : count H (exactTest k A T) t = FirstBases.B k t A (List.range' 0 H) := by
      unfold count
      rw [e]
      change Intervals.count _ 1 H = Intervals.count (FirstBases.good k t A) 0 H
      obtain ⟨j,rfl⟩ := dv
      let w := fun x => if FirstBases.good k t A x then 1 else 0
      have per (x) : w (x+k*t) = w x := by simp only [w,FirstBases.period]
      rw [Intervals.count_eq,Intervals.count_eq,Intervals.complete per,Intervals.complete per]
    rw [eq]
    have g := congrArg (fun u : Nat => (↑u:Rat)) r
    simp only [Rat.natCast_mul] at g
    rw [← Rat.mul_assoc,← g,Rat.mul_comm (↑(Q k t):Rat),Rat.mul_assoc,
      Rat.mul_comm (↑(Q k t):Rat),inverse _ (Q_pos pk pt),Rat.mul_one]
  next ht =>
    have e : exactTest k A T t = fun _ => false := by funext a; simp [exactTest,zone,ht]
    simp [count,Intervals.count,e]

theorem mod_step (dv : k ∣ M) (x : Nat) : (x+M)%k = x%k := by
  obtain ⟨j,rfl⟩ := dv
  rw [Nat.add_mul_mod_self_left]

theorem per (dv : k ∣ M) (A T : Nat) : Periodic M (approxWeight k A T M) := by
  refine ⟨fun _ => Rat.natCast_nonneg,fun t => ?_⟩
  have e : finiteTest k A T M (t+M) = finiteTest k A T M t := by
    funext x
    simp only [finiteTest,zone,clean,mod_step dv,Nat.add_mod_right]
  unfold approxWeight count
  rw [e]

theorem finite_row (dv : k ∣ M) (A T t j : Nat) :
    (↑(count (M*j) (finiteTest k A T M) t):Rat) =
      ↑j * approxWeight k A T M t := by
  let w := fun a => if finiteTest k A T M t a then 1 else 0
  have p (a) : w (a+M) = w a := by
    have g : (a+M).gcd M = a.gcd M := by
      rw [Nat.gcd_comm,Nat.gcd_rec,Nat.add_mod_right,← Nat.gcd_rec,Nat.gcd_comm]
    have t1 : finiteTest k A T M t (a+M) = finiteTest k A T M t a := by
      simp only [finiteTest,zone,clean,mod_step dv,g]
    exact congrArg (fun b : Bool => if b then 1 else 0) t1
  unfold approxWeight count
  rw [Intervals.count_eq,Intervals.count_eq,Intervals.complete p,Rat.natCast_mul]
  exact congrArg (fun x : Nat => (↑j:Rat)*↑x) (Intervals.rotate p 1).symm

theorem scores (pk : 0 < k) (dv : k ∣ M) (ok : FirstLift.Compatible k A T d z)
    (j : Nat) (supplyH : ∀ t, 0 < t → t ≤ 2*F → k*t ∣ M*j ∧ Q k t ∣ M*j) :
    score F (M*j) (finiteTest k A T M) = ↑j * weighted F F (approxWeight k A T M) ∧
    score F (M*j) (exactTest k A T) = ↑(M*j) * weighted F F (factorsWeight k T) := by
  unfold score weighted Harmonic.mass
  constructor
  · rw [← Selberg.smul]
    apply Selberg.congr
    intro t _
    dsimp only
    rw [finite_row dv]
    grind
  · rw [← Selberg.smul]
    apply Selberg.congr
    intro t ht
    rw [List.mem_range'_1] at ht
    obtain ⟨a,b⟩ := supplyH t (by omega) (by omega)
    dsimp only
    rw [exact_row pk (by omega) ok a b]
    grind

/-- The harmonic progression sum for the exact coprime Euler factor.
The comparison depends only on the small period M. -/
theorem divisor_average (pk : 0 < k) (pm : 0 < M) (dv : k ∣ M)
    (smooth : ∀ d, 0 < d → d ≤ Y → d ∣ M)
    (ok : FirstLift.Compatible k A T d z) (ps : 0 < s) (pn : 2*s ≤ n)
    (long : Long M s F) :
    let S := weighted F F (factorsWeight k T)
    let V := Z k A T M
    (↑M:Rat)^2*S ≤ upper s n*V ∧ (↑Y:Rat)*(lower s n*V - (↑M:Rat)^2*S) ≤ 2*(↑M:Rat)^2 := by
  have pf : 0 < F := by obtain ⟨b,p,e⟩ := long.1; omega
  obtain ⟨H,ph,⟨j,rfl⟩,h⟩ := supply pk pm (2*F)
  have pj := natpos (Nat.pos_of_mul_pos_left ph)
  obtain ⟨a,b⟩ := scores pk dv ok j h
  have e := cost pf smooth (M*j) k A T
  rw [a,b,Rat.natCast_mul] at e
  let v := weighted F F (approxWeight k A T M)
  let x := weighted F F (factorsWeight k T)
  have g : 0 ≤ v - ↑M*x ∧ (↑Y:Rat)*(v - ↑M*x) ≤ 2*↑M := by
    unfold v x
    clear a b
    constructor <;> apply Rat.le_of_mul_le_mul_left _ pj <;> grind
  have u := block_estimate pm long.1 ps long.2 pn _ (per dv A T)
  change lower s n*Z k A T M ≤ ↑M*v ∧ (↑M:Rat)*v ≤ upper s n*Z k A T M at u
  have l := Rat.mul_le_mul_of_nonneg_left u.1 (Rat.natCast_nonneg (a := Y))
  have w := Rat.mul_nonneg (Rat.natCast_nonneg (a := M)) g.1
  have y := Rat.mul_le_mul_of_nonneg_left g.2 (Rat.natCast_nonneg (a := M))
  clear a b e h
  change (↑M:Rat)^2*x ≤ upper s n*Z k A T M ∧
    (↑Y:Rat)*(lower s n*Z k A T M - (↑M:Rat)^2*x) ≤ 2*(↑M:Rat)^2
  grind

#print axioms divisor_average
#print axioms supply
#print axioms exact_row
#print axioms per
#print axioms finite_row
#print axioms scores
end Egyptian.HarmonicTail
