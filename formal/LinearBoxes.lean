import OuterDivisor

namespace Egyptian.OuterDivisor
open Egyptian.Finite Egyptian.FirstLift Egyptian.FirstWindow Egyptian.FirstGrid
set_option maxHeartbeats 1800000

variable {A B F R m X i j t a D f c e : Nat} {P : Nat → Bool}

theorem label_in {v w : Nat} (pa : 0 < A) (pb : 0 < B) (_pr : 0 < R)
    (a0 : A ≤ a) (a1 : a < 2*A) (b0 : B ≤ D) (b1 : D < 2*B)
    (l : R ≤ v) (u : v < R+16*R) (pw : 0 < w) (eq : v*w = a*a*D+1) :
    (v,a,D,w) ∈ labels A B R := by
  have pv : 0 < v := by omega
  rw [labels,mem_cross,List.mem_range'_1,rows,triples_spec pv]
  exact ⟨⟨l,u⟩,by omega,by omega,by rw [Nat.mod_one,Nat.mod_one],by omega,by omega,
    pw,eq,by rw [Nat.mod_one,Nat.mod_one],by rw [Nat.mod_one,Nat.mod_one]⟩

theorem mass_bound (dual : Bool) (pr : 0 < R) (rb : R ≤ 2^j)
    (h : ∀ k ∈ box m X P (i+2) (j+1) t,
      (swap dual k).1 ∈ labels (2^i) (2^j) R) :
    total m X P (i+2) (j+1) t ≤ 256*X := by
  let l := box m X P (i+2) (j+1) t
  have nd : (l.map (swap dual)).Nodup :=
    ndmap (box_nd _ _ _ _ _ _) (fun _ _ _ _ e => injective dual e)
  have sub : l.map (swap dual) ⊆ cross (labels (2^i) (2^j) R)
      (fun _ => List.range' 1 (4*X/(2^i*2^j))) := by
    intro k hk
    obtain ⟨⟨a,D,f,c⟩,g,rfl⟩ := List.mem_map.mp hk
    have x := (edges g).2.2.2.2.2.2.2
    have y : (swap dual (a,D,f,c)).2 ∈ List.range' 1 (4*X/(2^i*2^j)) := by
      rw [List.mem_range'_1]
      cases dual <;> simp only [swap,ite_true,Bool.false_eq_true,ite_false] <;> omega
    exact mem_cross.mpr ⟨h _ g,y⟩
  have b := nd.length_le_of_subset sub
  rw [List.length_map,SecondBoundary.constant_cross_length,List.length_range'] at b
  have u := Nat.le_trans b (Nat.mul_le_mul_right _ (count_labels pr rb _))
  have v := Nat.mul_div_le (4*X) (2^i*2^j)
  have z : l.length ≤ 128*X := by grind
  change weighted m l ≤ _
  rw [weighted_split]
  have p : (chosen false m l).length ≤ l.length := List.length_filter_le _ _
  have q : (chosen true m l).length ≤ l.length := List.length_filter_le _ _
  omega

theorem small_f (h : t ≤ j) (m X i : Nat) (P : Nat → Bool) :
    total m X P (i+2) (j+1) t ≤ 256*X := by
  apply mass_bound false (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_le_pow_right (by decide) h)
  rintro ⟨a,D,f,c⟩ hx
  obtain ⟨b,a0,a1,d0,d1,f0,f1,_⟩ := edges hx
  obtain ⟨_,_,eq,pe⟩ := base_data b
  rw [Nat.mul_comm] at eq
  exact label_in (v := f) (R := 2^t) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide)) a0 a1 d0 d1 f0 (by omega) pe eq

def lowerE (A B F : Nat) := (A*A*B)/(2*F)+1

theorem lower_le (h : A*A ≤ F) (p : 0 < B) (q : 0 < F) : lowerE A B F ≤ B := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*F)).mpr
  have u := Nat.mul_le_mul_right B h
  have v := Nat.mul_pos p q
  grind

theorem bounds_e (pf : 0 < F) (pe : 0 < e) (eq : e*f = a*a*D+1)
    (a0 : A ≤ a) (a1 : a < 2*A) (b0 : B ≤ D) (b1 : D < 2*B)
    (f0 : F ≤ f) (f1 : f < 2*F) :
    lowerE A B F ≤ e ∧ e < lowerE A B F + 16*lowerE A B F := by
  have d := Nat.mul_le_mul (Nat.mul_le_mul a0 a0) b0
  have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt a1) (Nat.le_of_lt a1))
    (Nat.le_of_lt b1)
  have x := Nat.mul_le_mul_left e f0
  have y := Nat.mul_lt_mul_of_pos_left f1 pe
  have l : lowerE A B F ≤ e :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*F)).mpr (by grind)
  have v := Nat.lt_mul_div_succ (A*A*B) (by omega : 0 < 2*F)
  change A*A*B < 2*F*lowerE A B F at v
  refine ⟨l,Nat.lt_of_mul_lt_mul_right (a := F) ?_⟩
  show e*F < (lowerE A B F + 16*lowerE A B F)*F
  have := Nat.zero_le (lowerE A B F*F)
  grind

theorem small_e (h : 2*i ≤ t) (m X j : Nat) (P : Nat → Bool) :
    total m X P (i+2) (j+1) t ≤ 256*X := by
  have u : 2^i*2^i ≤ 2^t := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply mass_bound true (Nat.succ_pos _) (lower_le u (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide)))
  rintro ⟨a,D,f,c⟩ hx
  obtain ⟨b,a0,a1,d0,d1,f0,f1,_⟩ := edges hx
  obtain ⟨_,_,eq,pe⟩ := base_data b
  have z := bounds_e (Nat.pow_pos (by decide)) pe eq a0 a1 d0 d1 f0 f1
  exact label_in (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.succ_pos _) a0 a1 d0 d1 z.1 z.2 b.2.2.2.1 eq

#print axioms mass_bound
#print axioms small_f
#print axioms bounds_e
#print axioms small_e
end Egyptian.OuterDivisor
