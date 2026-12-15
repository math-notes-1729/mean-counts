import FirstWindow
import PeriodIITail

/-! Type I in the half band. The omitted rows are actual integer rows,
counted with the two order windows. The local table has period Y! in
each coordinate, independently of the size of af. -/
set_option autoImplicit false
namespace Egyptian.FirstCutoff
open Egyptian.FirstWindow Egyptian.Finite Egyptian.Density
set_option maxHeartbeats 1200000

variable {m X a D f c q Y : Nat} {s : Bool} {P : Nat → Bool}

def clean (Y a f c : Nat) := Nat.Coprime (modulus Y) (Nat.gcd c (a*f))

instance (Y a f c : Nat) : Decidable (clean Y a f c) := by
  unfold clean
  infer_instance

theorem clean_iff (Y a f c : Nat) :
    clean Y a f c ↔ ∀ p, prime p = true → p ≤ Y → ¬ (p ∣ c ∧ p ∣ a*f) :=
  PeriodII.small_tests _ _ _

def keep (Y a D f : Nat) (P : Nat → Bool) (c : Nat) :=
  decide (clean Y a f c) && rawTest a D f P c

def missed (Y a D f : Nat) (P : Nat → Bool) (c : Nat) :=
  decide (clean Y a f c) && lostTest a D f P c

def truncated (Y X a D f : Nat) (P : Nat → Bool) :=
  observed X a D f (keep Y a D f P)

def gap (Y X a D f : Nat) (P : Nat → Bool) :=
  observed X a D f (missed Y a D f P)

theorem missed_iff (pf : 0 < a*f) :
    missed Y a D f P c = true ↔ keep Y a D f P c = true ∧
      ∃ p, prime p = true ∧ Y < p ∧ p ∣ a*f ∧ p ∣ c := by
  simp only [missed,keep,lostTest,rawTest,Bool.and_eq_true,decide_eq_true_eq,
    clean_iff,Nat.coprime_comm (n:=c),PeriodII.cop_tests pf]
  constructor
  · rintro ⟨hy,ne,ok⟩
    refine ⟨⟨hy,ok⟩,?_⟩
    apply Classical.byContradiction
    intro no
    apply ne
    intro p hp e
    by_cases b : p ≤ Y
    · exact hy p hp b ⟨e.2,e.1⟩
    · exact no ⟨p,hp,by omega,e⟩
  · rintro ⟨⟨hy,ok⟩,p,hp,_,e⟩
    exact ⟨hy,fun t => t p hp e,ok⟩

theorem split (h : Base m a D f) (X Y : Nat) (P : Nat → Bool) :
    truncated Y X a D f P = multiplicity m X P a D f + gap Y X a D f P := by
  have part (l : List Nat) :
      (l.filter (keep Y a D f P)).length =
        (l.filter (test a D f P)).length + (l.filter (missed Y a D f P)).length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases e : Nat.Coprime x (a*f)
      · have g : clean Y a f x := by
          unfold clean
          rw [e.gcd_eq_one]
          exact Nat.coprime_one_right _
        cases z : P (out a D f x) <;>
          simp [keep,missed,rawTest,lostTest,test,g,e.gcd_eq_one,Nat.Coprime,z] at ih ⊢ <;> omega
      · have ne : Nat.gcd x (a*f) ≠ 1 := e
        by_cases g : clean Y a f x <;> cases z : P (out a D f x) <;>
          simp [keep,missed,rawTest,lostTest,test,g,ne,Nat.Coprime,z] at ih ⊢ <;> omega
  rw [multiplicity_eq h]
  unfold truncated gap observed
  rw [part,part]
  omega

theorem sandwich (h : Base m a D f) (X Y : Nat) (P : Nat → Bool) :
    multiplicity m X P a D f ≤ truncated Y X a D f P ∧
    truncated Y X a D f P ≤ observed X a D f (rawTest a D f P) ∧
    gap Y X a D f P ≤ observed X a D f (lostTest a D f P) := by
  have sub (l : List Nat) : (l.filter (missed Y a D f P)).length ≤
      (l.filter (lostTest a D f P)).length := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons,missed,Bool.and_eq_true] at ih ⊢
      grind
  have aux : gap Y X a D f P ≤ observed X a D f (lostTest a D f P) :=
    Nat.add_le_add (sub _) (sub _)
  rw [split h,gcd_split h]
  omega

/-- The subtraction takes place in the residue ring, even at zero. -/
def table (Y q r a D f c : Nat) : Bool :=
  let j := Fin.ofNat (modulus Y)
  decide (clean Y a f c ∧ (j a*j D*j c-j f).val % q = r % q)

theorem table_mod (Y q r a D f c : Nat) :
    let N := modulus Y
    table Y q r (a%N) (D%N) (f%N) (c%N) = table Y q r a D f c := by
  have eq (x : Nat) : Fin.ofNat (modulus Y) (x % modulus Y) =
      Fin.ofNat (modulus Y) x := Fin.ext (Nat.mod_mod _ _)
  dsimp only [table]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [clean,← PeriodII.apart_nat,PeriodII.fmul,eq]

theorem table_on (hq : q ∣ modulus Y) (r : Nat) (h : Base m a D f)
    (w : c ∈ window s X a D f) :
    keep Y a D f (Band.reduced m q r) c = table Y q r a D f (c % modulus Y) := by
  have e := congrArg (Fin.ofNat (modulus Y)) (out_add ((window_iff h).mp w).1)
  simp only [PeriodII.fadd,PeriodII.fmul] at e
  have v : Fin.ofNat (modulus Y) a * Fin.ofNat (modulus Y) D *
      Fin.ofNat (modulus Y) c - Fin.ofNat (modulus Y) f =
      Fin.ofNat (modulus Y) (out a D f c) := by grind
  have eq : table Y q r a D f (c % modulus Y) = table Y q r a D f c :=
    (show table Y q r a D f (c % modulus Y) =
      table Y q r (a%modulus Y) (D%modulus Y) (f%modulus Y) (c%modulus Y) by
        simpa only [Nat.mod_mod] using (table_mod Y q r a D f (c%modulus Y)).symm).trans
      (table_mod Y q r a D f c)
  rw [eq,keep,rawTable_on (modulus_pos Y) hq r h w]
  apply Bool.eq_iff_iff.mpr
  simp only [table,Bool.and_eq_true,decide_eq_true_eq,v,Fin.val_ofNat,rawTable,
    representative_on (modulus_pos Y) h w]

def residues (Y q r a D f : Nat) := mass (modulus Y) (table Y q r a D f)

theorem residues_mod (Y q r a D f : Nat) :
    let N := modulus Y
    residues Y q r (a%N) (D%N) (f%N) = residues Y q r a D f := by
  unfold residues mass
  dsimp only
  rw [show (fun c => table Y q r (a%modulus Y) (D%modulus Y) (f%modulus Y)
      (c%modulus Y)) = (fun c => table Y q r a D f (c%modulus Y)) by
    funext c
    simpa only [Nat.mod_mod] using table_mod Y q r a D f (c%modulus Y)]

theorem rounded (hq : q ∣ modulus Y) (r : Nat) (h : Base m a D f) (small : f ≤ X/2) :
    let N := modulus Y
    let R := residues Y q r a D f
    Close (a*D*N*truncated Y X a D f (Band.reduced m q r))
      (X*R) (2*(a*D)*(N+1)*R) := by
  unfold truncated
  rw [observed_congr (v:=fun c => table Y q r a D f (c%modulus Y))
    (fun _ _ w => table_on hq r h w)]
  exact table_error (modulus_pos Y) _ h small

-- A tie, a negative residue representative, and a missed prime.
example : truncated 2 1 1 3 2 (Band.reduced 3 1 0) = 1 := by decide
example : table 2 2 1 1 1 1 0 = true := by decide
example : truncated 2 4 1 2 3 (Band.reduced 2 2 1) = 2 := by decide
example : gap 2 4 1 2 3 (Band.reduced 2 2 1) = 2 := by decide
example : truncated 3 4 1 2 3 (Band.reduced 2 2 1) = 0 := by decide
example : multiplicity 2 4 (Band.reduced 2 2 1) 1 2 3 = 0 := by decide

#print axioms clean_iff
#print axioms missed_iff
#print axioms split
#print axioms sandwich
#print axioms table_mod
#print axioms table_on
#print axioms residues_mod
#print axioms rounded
end Egyptian.FirstCutoff
