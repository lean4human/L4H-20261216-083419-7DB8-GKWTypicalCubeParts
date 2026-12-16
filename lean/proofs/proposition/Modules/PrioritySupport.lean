import PriorityGeometry

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators
variable {N m q : ℕ} (E : Fin m → Finset (Fin N))

theorem prefix_agreement {S R : Finset (Fin m)} {I : List (Fin N)}
    (hs : transcript (fun v P => edgeOf E P v) I R =
      transcript (fun v P => edgeOf E P v) I S) :
    ∀ v ∈ I, edgeOf E R v = edgeOf E S v := by
  induction I with
  | nil => simp
  | cons x xs ih =>
    intro v hv
    have both := List.cons.inj hs
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact both.1
    · exact ih both.2 v h

theorem candidate_available
    {S R : Finset (Fin m)} (hS : Perfect E S) (hR : Perfect E R)
    (z : Fin N → Fin q) (v : Fin N) (I : List (Fin N))
    (agreement : ∀ w ∈ I, edgeOf E R w = edgeOf E S w)
    (earlier : ∀ w, z v < z w → w ∈ I)
    {i : Fin m} (hi : edgeOf E R v = some i) :
    i ∈ BadIncident E hS v ∪ ((GoodIncident E hS v).filter fun j => eligible z v (distant E hS j v)) := by
  obtain ⟨hRi,hvi⟩ := (edgeOf_eq E hR).mp hi
  have inc : i ∈ Incident E v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvi⟩
  by_cases bad : exceptional E hS i
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inc,bad⟩)
  apply Finset.mem_union_right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨inc,bad⟩,?_⟩
  intro x hx
  by_contra hh
  have hIx := earlier x (lt_of_not_ge hh)
  obtain ⟨w,hw,hit⟩ := Finset.mem_biUnion.mp hx
  let j := matchedLabel E hS w
  have jS : j ∈ S := (matchedLabel_mem E hS w).1
  have ej := (edgeOf_eq E hS).mpr ⟨jS,hit⟩
  have jR : j ∈ R := ((edgeOf_eq E hR).mp ((agreement x hIx).trans ej)).1
  have eq := Option.some.inj (((edgeOf_eq E hR).mpr ⟨jR,(matchedLabel_mem E hS w).2⟩).symm.trans
    ((edgeOf_eq E hR).mpr ⟨hRi,Finset.mem_of_mem_erase hw⟩))
  have dis := not_not.mp (mt (exceptional_iff_not_injective E hS i).mpr bad)
  have eq2 : matchedLabel E hS v = j := by
    exact matchedLabel_unique E hS jS (eq.symm ▸ hvi)
  exact (Finset.ne_of_mem_erase hw) (dis (Finset.mem_of_mem_erase hw) hvi eq2.symm)

noncomputable def pointCapacity (z : Fin N → Fin q) (v : Fin N)
    (S : Finset (Fin m)) : ℝ :=
  if h : Perfect E S then positiveCap E h z v else 1

theorem finite_prefix_bound
    (z : Fin N → Fin q) (v : Fin N) (I : List (Fin N))
    (earlier : ∀ w, z v < z w → w ∈ I) {S : Finset (Fin m)}
    (hS : Perfect E S) :
    ((((matchings E).filter fun R => transcript (fun w P => edgeOf E P w) I R =
       transcript (fun w P => edgeOf E P w) I S).image (fun R => edgeOf E R v)).card:ℝ)
        ≤ pointCapacity E z v S := by
  let F := (matchings E).filter fun R => transcript (fun w P => edgeOf E P w) I R =
      transcript (fun w P => edgeOf E P w) I S
  let j := matchedLabel E hS v
  have main R (hR : R ∈ F) : Perfect E R := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2
  have same R (hR : R ∈ F) : ∀ w ∈ I, edgeOf E R w = edgeOf E S w :=
    prefix_agreement E (Finset.mem_filter.mp hR).2
  rw [pointCapacity,dite_eq_left hS]
  by_cases cover : ∃ w ∈ I, w ∈ E j
  · obtain ⟨w,hw,he⟩ := cover
    have bound : (F.image fun R => edgeOf E R v) ⊆ {some j} := by
      intro o ho
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp ho
      have e := (edgeOf_eq E hS).mpr ⟨(matchedLabel_mem E hS v).1,he⟩
      have hj := (edgeOf_eq E (main R hR)).mp ((same R hR w hw).trans e)
      rw [(edgeOf_eq E (main R hR)).mpr ⟨hj.1,(matchedLabel_mem E hS v).2⟩]
      exact Finset.mem_singleton_self _
    have c : ((F.image fun R => edgeOf E R v).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card bound).trans_eq (Finset.card_singleton _)
    exact c.trans (by unfold positiveCap; split <;> linarith [Nat.cast_nonneg (α := ℝ) (BadIncident E hS v).card, Nat.cast_nonneg (α := ℝ) ((GoodIncident E hS v).filter (fun i => eligible z v (distant E hS i v))).card])
  · have openVertex : ∀ w ∈ I, w ∉ E j := fun w hw hit => cover ⟨w,hw,hit⟩
    have eligibleV : eligible z v ((E j).erase v) := by
      intro w hw
      by_contra hh
      exact openVertex w (earlier w (lt_of_not_ge hh)) (Finset.mem_of_mem_erase hw)
    let B := BadIncident E hS v
    let G := (GoodIncident E hS v).filter fun j => eligible z v (distant E hS j v)
    have inclusion : F.image (fun R => edgeOf E R v) ⊆ (B ∪ G).image some := by
      intro o ho
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨i,eq,_,_⟩ := edgeOf_mem E (main R hR) v
      rw [eq]
      exact Finset.mem_image_of_mem some
        (candidate_available E hS (main R hR) z v I (same R hR) earlier eq)
    have bound : (F.image (fun R => edgeOf E R v)).card ≤ B.card+G.card :=
      (Finset.card_le_card inclusion).trans (Finset.card_image_le.trans (Finset.card_union_le B G))
    rw [positiveCap,ite_eq_left eligibleV]
    have h : ((F.image (fun R => edgeOf E R v)).card:ℝ) ≤ (B.card:ℝ)+G.card := by
      exact_mod_cast bound
    linarith

end LabeledMatching
