import BlockDivisors
import PairProduct

/-! A block of actual (t,a,D,h), with t ranging in [F,2F).
The error includes both the progression endpoints and the divisor sum. -/
namespace Egyptian.LinearBlock
open Egyptian.Harmonic Egyptian.HarmonicTail
open Egyptian.FirstDensity (Q_pos triple_density Q factors)
open Egyptian.FirstLift Egyptian.BlockDivisors
set_option maxHeartbeats 2000000

variable {k M A T d z F Y H L s n q t : Nat}

def row (k A T d z u L v H t : Nat) :=
  if t%k = T%k then (triples k A t d z u L v H).length else 0

def actual (k A T d z u L v H F : Nat) :=
  Intervals.S (row k A T d z u L v H) F F

def err (k L H F q : Nat) := k*L*F + 2*H*(q+1)

private theorem shift {a b : Rat} (c : Rat) (h : a ≤ b) : c+a ≤ c+b := by grind

private theorem unscale {R N W b D : Nat} (p : 0 < R) (pf : 0 < F)
    (ht : F ≤ t) (hb : b ≤ L)
    (a : R*(k*t)*N ≤ H*L*W + R*(H*D+k*t*b))
    (c : H*L*W ≤ R*(k*t)*N + R*(H*D+k*t*b)) :
    let x : Rat := ↑(k*N)
    let y := (↑(H*L):Rat)*(recp t * (↑W*recp R))
    let e := (↑(H*D):Rat)*recp F+↑(k*L)
    x ≤ y+e ∧ y ≤ x+e := by
  have pt := Nat.lt_of_lt_of_le pf ht
  have m1 := Rat.natCast_le_natCast.mpr a
  have m2 := Rat.natCast_le_natCast.mpr c
  have it := inverse t pt
  have ir := inverse R p
  have g := Rat.mul_le_mul_of_nonneg_left (decreasing pf ht)
    (Rat.natCast_nonneg (a := H*D))
  have j := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left k hb)
  have e : (↑(H*D):Rat)*recp t + ↑(k*b) ≤ (↑(H*D):Rat)*recp F + ↑(k*L) :=
    by grind
  clear g j
  dsimp only
  constructor <;> refine Rat.le_trans ?_ (shift _ e) <;>
    apply Rat.le_of_mul_le_mul_left _ (natpos (Nat.mul_pos p pt)) <;>
    simp only [Rat.natCast_add,Rat.natCast_mul] at * <;> grind

theorem point (pk : 0 < k) (pf : 0 < F) (ht : F ≤ t)
    (ok : Compatible k A T d z) (u L v H : Nat) :
    let x : Rat := ↑(k * row k A T d z u L v H t)
    let y := (↑(H*L):Rat)*(recp t * factorsWeight k T t)
    let e := (↑(H*tau t):Rat)*recp F+↑(k*L)
    x ≤ y+e ∧ y ≤ x+e := by
  dsimp only [row,factorsWeight]
  split
  next ht' =>
    have pt := Nat.lt_of_lt_of_le pf ht
    obtain ⟨a,b⟩ := triple_density pk pt (change_class ok rfl ht') u L v H
    have j : (bases k A t u L).length ≤ L := by
      simpa only [bases,List.length_range'] using
        (List.length_filter_le (fun a => decide (a%k = A%k ∧ Nat.Coprime a t))
          (List.range' (u+1) L))
    exact unscale (Q_pos pk pt) pf ht j a b
  next =>
    have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := H*tau t))
      (Rat.le_of_lt (positive F pf))
    have g := Rat.natCast_nonneg (a := k*L)
    have := Rat.add_nonneg h g
    grind

private theorem total_const (l : List Nat) (c : Rat) :
    Selberg.S l (fun _ => c) = ↑l.length*c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [Selberg.cons,ih,List.length_cons,Rat.natCast_add]
    grind

theorem total_error (pf : 0 < F) (h : 2*F ≤ 2^q) (k L H : Nat) :
    mass F F (fun t => (↑(H*tau t):Rat)*recp F+↑(k*L)) ≤ ↑(err k L H F q) := by
  have a := Rat.natCast_le_natCast.mpr (dyadic pf h)
  have b := Rat.mul_le_mul_of_nonneg_left a
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := H)) (Rat.le_of_lt (positive F pf)))
  have i := inverse F pf
  have e : (fun t => (↑(H*tau t):Rat)*recp F+↑(k*L)) =
      (fun t => ((↑H:Rat)*recp F)*↑(tau t)+↑(k*L)) := by
    funext t
    rw [Rat.natCast_mul]
    grind
  rw [e,mass,Selberg.add,Selberg.smul,total_const,List.length_range']
  have c := cast_sum F F tau
  unfold mass at c
  rw [c,err,Rat.natCast_add]
  have eq : ↑H * recp F * (↑(2*F*(q+1)):Rat) = ↑(2*H*(q+1)) := by
    simp only [Rat.natCast_mul]
    grind
  rw [eq] at b
  rw [show (↑F:Rat)*↑(k*L) = ↑(k*L*F) by rw [Rat.natCast_mul (k*L) F,Rat.mul_comm]]
  grind

/-- The error after summing the actual triple counts over any subset of one t block. -/
theorem restricted (keep : Nat → Bool) (pk : 0 < k) (pf : 0 < F) (h : 2*F ≤ 2^q)
    (ok : Compatible k A T d z) (u L v H : Nat) :
    let x := (↑k:Rat)*↑(Intervals.S (fun t => if keep t then row k A T d z u L v H t else 0) F F)
    let y := (↑(H*L):Rat)*weighted F F (fun t => if keep t then factorsWeight k T t else 0)
    let e : Rat := ↑(err k L H F q)
    x ≤ y+e ∧ y ≤ x+e := by
  let a := fun t => (↑k:Rat)*↑(if keep t then row k A T d z u L v H t else 0)
  let b := fun t => (↑(H*L):Rat)*(recp t * (if keep t then factorsWeight k T t else 0))
  let c := fun t => (↑(H*tau t):Rat)*recp F+↑(k*L)
  have p (t) (ht : t ∈ List.range' F F) :
      a t ≤ b t+c t ∧ b t ≤ a t+c t := by
    rw [List.mem_range'_1] at ht
    have w := point pk pf ht.1 ok u L v H
    dsimp only at w
    rw [Rat.natCast_mul k] at w
    dsimp only [a,b,c]
    cases keep t
    · have hc := Rat.add_nonneg (Rat.mul_nonneg
        (Rat.natCast_nonneg (a := H*tau t)) (Rat.le_of_lt (positive F pf)))
        (Rat.natCast_nonneg (a := k*L))
      grind
    · exact w
  have m : mass F F a ≤ mass F F (fun t => b t+c t) :=
    Selberg.mono (fun t ht => (p t ht).1)
  have r : mass F F b ≤ mass F F (fun t => a t+c t) :=
    Selberg.mono (fun t ht => (p t ht).2)
  have x : mass F F a = (↑k:Rat)*↑(Intervals.S (fun t => if keep t then row k A T d z u L v H t else 0) F F) := by
    unfold a mass
    rw [Selberg.smul,← cast_sum]
    rfl
  have y : mass F F b = (↑(H*L):Rat)*weighted F F (fun t => if keep t then factorsWeight k T t else 0) :=
    Selberg.smul _ _ _
  have e : mass F F c ≤ ↑(err k L H F q) := total_error pf h k L H
  dsimp only
  rw [← x,← y]
  unfold mass at *
  rw [Selberg.add] at m r
  exact ⟨Rat.le_trans m (shift _ e),Rat.le_trans r (shift _ e)⟩


/-- The error after summing the actual triple counts over one t block. -/
theorem sum_bound (pk : 0 < k) (pf : 0 < F) (h : 2*F ≤ 2^q)
    (ok : Compatible k A T d z) (u L v H : Nat) :
    let x := (↑k:Rat)*↑(actual k A T d z u L v H F)
    let y := (↑(H*L):Rat)*weighted F F (factorsWeight k T)
    let e : Rat := ↑(err k L H F q)
    x ≤ y+e ∧ y ≤ x+e := by
  exact restricted (fun _ => true) pk pf h ok u L v H

def density (k M : Nat) : Rat :=
  ↑(PairProduct.num (factors k M)) * recp (Q k M) * recp (Q k M)

theorem normalized (pk : 0 < k) (pm : 0 < M) (dv : k ∣ M)
    (ok : Compatible k A T d z) :
    Z k A T M = (↑M:Rat)^2 * density k M := by
  have x := PairProduct.table pk pm dv ok
  have i := inverse (Q k M) (Q_pos pk pm)
  have e := congrArg (fun w : Rat => w * recp (Q k M) * recp (Q k M)) x
  unfold density
  grind

theorem main_sum (pk : 0 < k) (pm : 0 < M) (dv : k ∣ M)
    (py : 0 < Y) (smooth : ∀ j, 0 < j → j ≤ Y → j ∣ M)
    (ok : Compatible k A T d z) (ps : 0 < s) (pn : 2*s ≤ n)
    (long : Long M s F) :
    let x := weighted F F (factorsWeight k T)
    lower s n*density k M - 2*recp Y ≤ x ∧ x ≤ upper s n*density k M := by
  obtain ⟨a,b⟩ := divisor_average pk pm dv smooth ok ps pn long
  rw [normalized pk pm dv ok] at a b
  have i := inverse Y py
  have c := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (positive _ py))
  have h : (0:Rat) < (↑M:Rat)^2 := by
    rw [show (↑M:Rat)^2 = ↑M*↑M by grind]
    exact Rat.mul_pos (natpos pm) (natpos pm)
  dsimp only
  constructor
  · apply Rat.le_of_mul_le_mul_left _ h
    have eq : recp Y * (↑Y * (lower s n*((↑M:Rat)^2*density k M) -
        (↑M:Rat)^2*weighted F F (factorsWeight k T))) =
        lower s n*((↑M:Rat)^2*density k M) - (↑M:Rat)^2*weighted F F (factorsWeight k T) := by
      rw [← Rat.mul_assoc,i,Rat.one_mul]
    rw [eq] at c
    grind
  · apply Rat.le_of_mul_le_mul_left _ h
    grind

/-- No input estimate for the triples or the periodic mass remains.
The bound is on k times the number of triples summed over t. -/
theorem block (pk : 0 < k) (pm : 0 < M) (dv : k ∣ M)
    (py : 0 < Y) (smooth : ∀ j, 0 < j → j ≤ Y → j ∣ M)
    (ok : Compatible k A T d z) (ps : 0 < s) (pn : 2*s ≤ n)
    (long : Long M s F) (hq : 2*F ≤ 2^q) (u L v H : Nat) :
    let x := (↑k:Rat)*↑(actual k A T d z u L v H F)
    let e : Rat := ↑(err k L H F q)
    let lo := (↑(H*L):Rat)*(lower s n*density k M - 2*recp Y)
    let hi := (↑(H*L):Rat)*(upper s n*density k M)
    lo ≤ x+e ∧ x ≤ hi+e := by
  have pf : 0 < F := by obtain ⟨b,h,hb⟩ := long.1; omega
  obtain ⟨a,b⟩ := main_sum pk pm dv py smooth ok ps pn long
  obtain ⟨c,e⟩ := sum_bound pk pf hq ok u L v H
  have r := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := H*L))
  have j := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a := H*L))
  dsimp only
  exact ⟨Rat.le_trans r e,Rat.le_trans c (by grind)⟩

#print axioms point
#print axioms total_error
#print axioms restricted
#print axioms sum_bound
#print axioms normalized
#print axioms main_sum
#print axioms block
end Egyptian.LinearBlock
