import MatchingBasic

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {N m : ℕ} (E : Fin m → Finset (Fin N))
variable {S : Finset (Fin m)} (hS : Perfect E S)

noncomputable def matchedLabel (v : Fin N) : Fin m :=
  (hS v).choose

theorem matchedLabel_mem (v : Fin N) : matchedLabel E hS v ∈ S ∧ v ∈ E (matchedLabel E hS v) :=
  (hS v).choose_spec.1

theorem matchedLabel_unique {v : Fin N} {j : Fin m} (hj : j ∈ S) (hv : v ∈ E j) :
    matchedLabel E hS v = j :=
  ((hS v).choose_spec.2 j ⟨hj,hv⟩).symm

def exceptional (i : Fin m) : Prop :=
  ∃ v ∈ E i, ∃ w ∈ E i, v ≠ w ∧ matchedLabel E hS v = matchedLabel E hS w

theorem exceptional_iff_not_injective (i : Fin m) :
    exceptional E hS i ↔ ¬Set.InjOn (matchedLabel E hS) (↑(E i) : Set (Fin N)) := by
  classical
  simp only [exceptional,Set.InjOn,Finset.mem_coe,not_forall,not_imp]
  tauto

noncomputable def distant (i : Fin m) (v : Fin N) : Finset (Fin N) :=
  ((E i).erase v).biUnion fun w => E (matchedLabel E hS w)

theorem distant_card {r : ℕ} (uniform : ∀ i, (E i).card = r)
    {i : Fin m} {v : Fin N} (hv : v ∈ E i) (good : ¬exceptional E hS i) :
    (distant E hS i v).card = (r-1)*r := by
  have inj := not_not.mp (mt (exceptional_iff_not_injective E hS i).mpr good)
  have disjoint : (↑((E i).erase v) : Set (Fin N)).PairwiseDisjoint
    (fun w => E (matchedLabel E hS w)) := by
    intro u hu w hw ne
    apply edgeOf_disjoint E hS (matchedLabel_mem E hS u).1 (matchedLabel_mem E hS w).1
    exact fun eq => ne (inj (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hw) eq)
  rw [distant,Finset.card_biUnion disjoint]
  simp [uniform,Finset.card_erase_of_mem hv]

theorem distant_disjoint {i : Fin m} {v : Fin N} (hv : v ∈ E i)
    (good : ¬exceptional E hS i) :
    Disjoint (distant E hS i v) (E (matchedLabel E hS v)) := by
  have inj := not_not.mp (mt (exceptional_iff_not_injective E hS i).mpr good)
  apply Finset.disjoint_left.mpr
  intro w hw hm
  obtain ⟨u,hu,hw⟩ := Finset.mem_biUnion.mp hw
  have eq := matchedLabel_unique E hS (matchedLabel_mem E hS v).1 hm
  have eq' := matchedLabel_unique E hS (matchedLabel_mem E hS u).1 hw
  have same := inj (Finset.mem_of_mem_erase hu) hv (eq'.symm.trans eq)
  exact (Finset.ne_of_mem_erase hu) same

def Incident (v : Fin N) : Finset (Fin m) :=
  Finset.univ.filter (fun i => v ∈ E i)

noncomputable def BadIncident (v : Fin N) : Finset (Fin m) :=
  (Incident E v).filter (exceptional E hS)

noncomputable def GoodIncident (v : Fin N) : Finset (Fin m) :=
  (Incident E v).filter fun i => ¬exceptional E hS i

variable {q : ℕ}

def eligible (z : Fin N → Fin q) (v : Fin N) (B : Finset (Fin N)) :=
  ∀ w ∈ B, z w ≤ z v

noncomputable def positiveCap (z : Fin N → Fin q) (v : Fin N) : ℝ :=
  if eligible z v ((E (matchedLabel E hS v)).erase v) then
    1 + (BadIncident E hS v).card +
      ((GoodIncident E hS v).filter (fun i => eligible z v (distant E hS i v))).card
  else 1

theorem pos_cap (z : Fin N → Fin q) (v : Fin N) : 0 < positiveCap E hS z v := by
  unfold positiveCap
  split <;> positivity

end LabeledMatching
