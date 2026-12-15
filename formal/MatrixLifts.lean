import MatrixResidue

/-! Actual symmetric residues modulo l*n. The low and high digits
are an exact parametrization even if l and n have common factors. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive vec_eq sym_eq)
open Egyptian.OrbitCRT (cast_zero cast_add cast_mul)
open MeanDensity MeanDensity.Composite
set_option maxHeartbeats 1400000

variable {l n : Nat} [NeZero l] [NeZero n]

def admissible (M₀ : Mat l) (v : Col n) :=
  divides (Nat.gcd l n) ((rm n M₀).mv v)

def lifts (M₀ : Mat l) (v : Col n) (M : Mat (l*n)) :=
  rm l M = M₀ ∧ (rm n M).mv v = zero n

def pack (a : Fin l) (b : Fin n) : Fin (l*n) :=
  ⟨a.val + l*b.val,by
    have t := Nat.mul_le_mul_left l b.isLt
    rw [Nat.mul_succ] at t
    have := a.isLt
    omega⟩

def high (a : Fin (l*n)) : Fin n :=
  ⟨a.val/l,Nat.div_lt_of_lt_mul a.isLt⟩

omit [NeZero n] in
theorem low_pack (a : Fin l) (b : Fin n) : down l (pack a b) = a := by
  apply Fin.ext
  change (a.val+l*b.val)%l = a.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]

omit [NeZero n] in
theorem high_pack (a : Fin l) (b : Fin n) : high (pack a b) = b := by
  apply Fin.ext
  change (a.val+l*b.val)/l = b.val
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_neZero _),Nat.div_eq_of_lt a.isLt,Nat.zero_add]

omit [NeZero n] in
theorem pack_back (a : Fin (l*n)) : pack (down l a) (high a) = a :=
  Fin.ext (Nat.mod_add_div a.val l)

omit [NeZero l] in
theorem pack_mod (a : Fin l) (b : Fin n) :
    down n (pack a b) = down n a + Fin.ofNat n l*b := by
  change Fin.ofNat n (a.val+l*b.val) = _
  rw [cast_add,cast_mul,show Fin.ofNat n b.val = b from down_back b]
  rfl

def assemble (M₀ : Mat l) (T : Mat n) : Mat (l*n) :=
  ⟨pack M₀.A T.A,pack M₀.B T.B,pack M₀.C T.C⟩

def digit (M : Mat (l*n)) : Mat n := ⟨high M.A,high M.B,high M.C⟩

omit [NeZero n] in
theorem low_assemble (M₀ : Mat l) (T : Mat n) : rm l (assemble M₀ T) = M₀ :=
  sym_eq (low_pack _ _) (low_pack _ _) (low_pack _ _)

omit [NeZero n] in
theorem high_assemble (M₀ : Mat l) (T : Mat n) : digit (assemble M₀ T) = T :=
  sym_eq (high_pack _ _) (high_pack _ _) (high_pack _ _)

omit [NeZero n] in
theorem assemble_back (M : Mat (l*n)) : assemble (rm l M) (digit M) = M :=
  sym_eq (pack_back _) (pack_back _) (pack_back _)

/-- No inverses are used in the change of variables. -/
theorem lift_iff {M₀ : Mat l} {M : Mat (l*n)} (low : rm l M = M₀) (v : Col n) :
    (rm n M).mv v = zero n ↔ scale l ((digit M).mv v) = neg ((rm n M₀).mv v) := by
  have eq : M = assemble M₀ (digit M) := by rw [← low,assemble_back]
  conv => lhs; rw [eq]
  simp only [rm,assemble,pack_mod,Sym.mv,scale,neg,zero,Vec.mk.injEq]
  grind

theorem necessary {M₀ : Mat l} {M : Mat (l*n)} {v : Col n} (h : lifts M₀ v M) :
    admissible M₀ v := by
  letI : NeZero (Nat.gcd l n) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero _))⟩
  apply (divides_neg (Nat.gcd_dvd_right l n) _).mp
  rw [← (lift_iff h.1 v).mp h.2]
  exact scale_divides _ _

private theorem digits_count {v : Col n} (hv : Primitive v) (M₀ : Mat l)
    (h : admissible M₀ v) :
    Count (fun T : Mat n => scale l (T.mv v) = neg ((rm n M₀).mv v))
      (n * (Nat.gcd l n)^2) := by
  letI : NeZero (Nat.gcd l n) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_neZero _))⟩
  have e := scale_count l _ ((divides_neg (Nat.gcd_dvd_right l n) _).mpr h)
  rw [Nat.mul_comm]
  refine e.fibres (fun T => T.mv v) (fun _ a => a) ?_
  intro u hu
  exact (mv_count hv u).congr (fun _ => ⟨fun g => ⟨g.symm ▸ hu,g⟩,And.right⟩)

/-- The first count in lines 438-440, with all three entries modulo l*n. -/
theorem lift_count {v : Col n} (hv : Primitive v) (M₀ : Mat l) (h : admissible M₀ v) :
    Count (lifts M₀ v) (n * (Nat.gcd l n)^2) := by
  refine (digits_count hv M₀ h).projection digit ?_ ?_ ?_
  · intro M g
    exact (lift_iff g.1 v).mp g.2
  · intro M N g w e
    have p : rm l M = rm l N := g.1.trans w.1.symm
    exact (assemble_back M).symm.trans (by rw [p,e,assemble_back])
  · intro T t
    exact ⟨assemble M₀ T,⟨low_assemble _ _,(lift_iff (low_assemble _ _) v).mpr
      (by rw [high_assemble];exact t)⟩,high_assemble _ _⟩

theorem lift_empty {v : Col n} {M₀ : Mat l} (h : ¬admissible M₀ v) :
    Count (lifts M₀ v) 0 :=
  Count.empty (fun _ u => h (necessary u))

omit [NeZero l] in
theorem admissible_iff {g : Nat} [NeZero g] (eg : g = Nat.gcd l n)
    (M₀ : Mat l) (v : Col n) :
    admissible M₀ v ↔ (rm g M₀).mv (rv g v) = zero g := by
  have d : g ∣ n := eg.symm ▸ Nat.gcd_dvd_right l n
  rw [admissible,← eg,divides_iff,rv_mv d,rm_rm d]

private theorem exact_size {l g : Nat} (d : g ∣ l) (p : 0 < g) :
    g*(l/g)^3 = l^3/g^2 := by
  symm
  apply Nat.div_eq_of_eq_mul_left (Nat.pow_pos p)
  have h := Nat.mul_div_cancel' d
  calc
    l^3 = (g*(l/g))^3 := congrArg (· ^ 3) h.symm
    _ = _ := by grind

/-- Count the admissible low-digit matrices themselves. -/
theorem admissible_count (l : Nat) [NeZero l] {v : Col n} (hv : Primitive v) :
    Count (fun M₀ : Mat l => admissible M₀ v) (l^3/(Nat.gcd l n)^2) := by
  have pg := Nat.gcd_pos_of_pos_left n (Nat.pos_of_neZero l)
  letI : NeZero (Nat.gcd l n) := ⟨Nat.ne_of_gt pg⟩
  have hn := Nat.gcd_dvd_right l n
  have hl := Nat.gcd_dvd_left l n
  have g := mv_count (rv_primitive hn hv) (zero _)
  rw [← exact_size hl pg]
  refine g.fibres (rm (Nat.gcd l n)) (fun M h => (admissible_iff rfl M v).mp h) ?_
  intro T ht
  refine (rm_count hl T).congr (fun M => ⟨fun e => ⟨?_,e⟩,And.right⟩)
  rw [admissible_iff rfl,e]
  exact ht

#print axioms low_pack
#print axioms high_pack
#print axioms pack_back
#print axioms pack_mod
#print axioms low_assemble
#print axioms high_assemble
#print axioms assemble_back
#print axioms lift_iff
#print axioms necessary
#print axioms lift_count
#print axioms lift_empty
#print axioms admissible_iff
#print axioms admissible_count
end Egyptian.MatrixCentre
