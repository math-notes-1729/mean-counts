import CharacterAxis
import CharacterSieve
import CriticalDominance

/-! The primitive two-dimensional Ramanujan sum at a primitive
frequency. This calculation works for composite orders and order one. -/
namespace Egyptian.Character
open Lean.Grind Egyptian.FactorTree Egyptian.FirstDensity
set_option maxHeartbeats 1800000
variable {R : Type} [Field R] {n d u v : Nat} {χ : Nat → R}

theorem diagonal {l : List Nat} (nd : l.Nodup) (a : Nat) (x : R) :
    sum l (fun i => if a=i then x else 0) = if a ∈ l then x else 0 := by
  induction l with
  | nil => simp only [nil,List.not_mem_nil,ite_false]
  | cons y l ih =>
    obtain ⟨ne,w⟩ := List.nodup_cons.mp nd
    rw [cons,ih w]
    by_cases e : a=y
    · subst y
      rw [ite_eq_left rfl,ite_eq_right ne,ite_eq_left List.mem_cons_self]
      grind
    · simp only [List.mem_cons,e,false_or,ite_false]
      grind

def two (n : Nat) (f : Nat → Nat → R) := line n (fun i => line n (f i))

theorem product (n : Nat) (f g : Nat → R) :
    two n (fun i j => f i * g j) = line n f * line n g := by
  unfold two line
  simp only [scale]
  have a : (fun i => f i * sum (List.range n) g) =
      (fun i => sum (List.range n) g * f i) := by funext i;grind
  rw [a,scale]
  grind

theorem distribute (n : Nat) (c : R) (f : Nat → Nat → R) :
    two n (fun i j => c*f i j) = c*two n f := by
  simp only [two,line,scale]

theorem exchange (n : Nat) (l : List Nat) (f : Nat → Nat → Nat → R) :
    two n (fun i j => sum l (f i j)) =
      sum l (fun a => two n (fun i j => f i j a)) := by
  unfold two line
  rw [swap l (List.range n) (fun a i => sum (List.range n) (fun j => f i j a))]
  apply same
  intro i _
  exact swap _ _ (f i)

theorem term (h : Exact n χ) (pn : 0 < n) (pr : Nat.Coprime n (Nat.gcd u v))
    (pd : 0 < d) (div : d ∣ n) :
    two n (fun i j => piece i j (χ (u*i+v*j)) d) =
      if n=d then sign R n else 0 := by
  have e : (fun i j => piece i j (χ (u*i+v*j)) d) =
      (fun i j => sign R d *
       ((if d ∣ i then χ (u*i) else 0)*(if d ∣ j then χ (v*j) else 0))) := by
    funext i j
    unfold piece
    rw [h.add]
    split <;> split <;> split <;> grind
  rw [e,distribute,product]
  change sign R d * (restricted n d u χ * restricted n d v χ) = _
  rw [pair h pn pr pd div]
  split <;> grind

def primitiveSum (n u v : Nat) (χ : Nat → R) :=
  two n (fun i j => if Nat.Coprime n (Nat.gcd i j) then χ (u*i+v*j) else 0)

theorem ramanujan (h : Exact n χ) (pn : 0 < n) (pr : Nat.Coprime n (Nat.gcd u v)) :
    primitiveSum n u v χ = mobius R n := by
  let ps := factors 1 n
  have w : Valid ps 1 := factors_valid 1 pn
  have b : (fun i j => if Nat.Coprime n (Nat.gcd i j) then χ (u*i+v*j) else 0) =
      (fun i j => sum (terms ps) (piece i j (χ (u*i+v*j)))) := by
    funext i j
    rw [sieve w]
    simp only [ps,Critical.primitive pn]
  unfold primitiveSum
  rw [b,exchange]
  refine Eq.trans (same ?_) (diagonal (unique w) n (sign R n))
  intro d hd
  exact term h pn pr (FactorTree.pos w hd) (divides w (Critical.inside pn) hd)

theorem rational_value (pn : 0 < n) : mobius Rat n = Ramanujan.mob n := by
  unfold mobius Ramanujan.mob sign
  rcases Selberg.mu_sign n pn with t|t <;> rw [t] <;> split <;> grind

#print axioms term
#print axioms ramanujan
#print axioms rational_value
end Egyptian.Character
