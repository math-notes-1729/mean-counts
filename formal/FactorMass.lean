import FactorLift
import FirstGrid

/-! An arbitrary test on the original key can be applied after lifting.
In particular, a bin in the original f is not a bin in min(e,f). -/
namespace Egyptian.FactorLift
open Egyptian.Finite Egyptian.Boxes Egyptian.FirstWindow Egyptian.BoxPoints
set_option maxHeartbeats 1400000

variable {l : List Point}

def sliceKeys (d : Bool) (m X : Nat) (P : Nat → Bool) (l : List Point)
    (keep : Key → Bool) :=
  (restrict d l (keys m X (Band.hi P X))).filter keep

def massAt (d : Bool) (m X : Nat) (P : Nat → Bool) (keep : Key → Bool)
    (x : Point) :=
  let count := fun s => ((cs d s m X P x).filter fun c => keep (key d x c)).length
  count false + count true

theorem selected (n : l.Nodup) (p : ∀ x ∈ l, proper x) (d s : Bool)
    (m X : Nat) (P : Nat → Bool) (keep : Key → Bool) :
    (chosen s m (sliceKeys d m X P l keep)).Perm ((generate d s m X P l).filter keep) := by
  have e := ((transfer n p d s m X P).filter keep).symm
  have w : chosen s m (sliceKeys d m X P l keep) =
      (restrict d l (chosen s m (keys m X (Band.hi P X)))).filter keep := by
    simp only [chosen,sliceKeys,restrict,List.filter_filter]
    congr 1
    funext k
    simp [Bool.and_comm,Bool.and_assoc]
  rw [w]
  exact e

theorem generated_length (d s : Bool) (m X : Nat) (P : Nat → Bool)
    (keep : Key → Bool) (l : List Point) :
    ((generate d s m X P l).filter keep).length =
      (l.map fun x => ((cs d s m X P x).filter fun c => keep (key d x c)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have w : generate d s m X P (x::l) =
        ((cs d s m X P x).map (key d x)) ++ generate d s m X P l := by
      simp [generate,cross,Function.comp_def]
    rw [w,List.filter_append,List.length_append,ih,List.map_cons,List.sum_cons]
    rw [List.filter_map,List.length_map]
    rfl

theorem weighted_projection (n : l.Nodup) (p : ∀ x ∈ l, proper x) (d : Bool)
    (m X : Nat) (P : Nat → Bool) (keep : Key → Bool) :
    weighted m (sliceKeys d m X P l keep) =
      (l.map (massAt d m X P keep)).sum := by
  rw [weighted_split,(selected n p d false m X P keep).length_eq,
    (selected n p d true m X P keep).length_eq,generated_length,generated_length]
  clear n p
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons] at *
    rw [← ih]
    simp only [massAt]
    omega

theorem weight_all (n : l.Nodup) (p : ∀ x ∈ l, proper x) (d : Bool)
    (m X : Nat) (P : Nat → Bool) :
    weighted m (restrict d l (keys m X (Band.hi P X))) =
      (l.map fun x => multiplicity m X P x.2.1 x.2.2.1 (factor d x)).sum := by
  have all (a : Type) (t : List a) : t.filter (fun _ => true) = t := by
    induction t <;> simp_all
  have e := weighted_projection n p d m X P (fun _ => true)
  have v : massAt d m X P (fun _ => true) =
      fun x => multiplicity m X P x.2.1 x.2.2.1 (factor d x) := by
    funext x
    simp only [massAt,all,cs,multiplicity]
  rwa [sliceKeys,all,v] at e

theorem original_bin (n : l.Nodup) (p : ∀ x ∈ l, proper x) (d : Bool)
    (m X : Nat) (P : Nat → Bool) (i j t : Nat) :
    weighted m (restrict d l (FirstGrid.box m X P i j t)) =
      (l.map (massAt d m X P (FirstGrid.matchesBox i j t))).sum := by
  rw [← weighted_projection n p]
  simp only [sliceKeys,restrict,FirstGrid.box,List.filter_filter]
  congr 2
  funext k
  exact Bool.and_comm _ _

#print axioms selected
#print axioms generated_length
#print axioms weighted_projection
#print axioms weight_all
#print axioms original_bin
end Egyptian.FactorLift
