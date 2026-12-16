import CompanionDefinitions
import FiniteEntropy

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {N m : ℕ} (E : Fin m → Finset (Fin N))

def Perfect (S : Finset (Fin m)) : Prop := ∀ v : Fin N, ∃! i, i ∈ S ∧ v ∈ E i

noncomputable def matchings : Finset (Finset (Fin m)) :=
  Finset.univ.filter (Perfect E)

noncomputable def edgeOf (S : Finset (Fin m)) (v : Fin N) : Option (Fin m) :=
  if h : ∃ i, i ∈ S ∧ v ∈ E i then some h.choose else none

theorem edgeOf_mem {S : Finset (Fin m)} (h : Perfect E S) (v : Fin N) :
    ∃ i, edgeOf E S v = some i ∧ i ∈ S ∧ v ∈ E i := by
  obtain ⟨i,hi,unique⟩ := h v
  have ex : ∃ i, i ∈ S ∧ v ∈ E i := ⟨i,hi⟩
  exact ⟨ex.choose,by simp [edgeOf,ex],ex.choose_spec⟩

theorem edgeOf_eq {S : Finset (Fin m)} (h : Perfect E S) {v : Fin N} {i : Fin m} :
    edgeOf E S v = some i ↔ i ∈ S ∧ v ∈ E i := by
  obtain ⟨j,eq,hit⟩ := edgeOf_mem E h v
  rw [eq,Option.some.injEq]
  obtain ⟨k,_,uk⟩ := h v
  constructor
  · rintro rfl
    exact hit
  · intro hi
    exact (uk j hit).trans (uk i hi).symm

theorem edgeOf_disjoint {S : Finset (Fin m)} (h : Perfect E S)
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    Disjoint (E i) (E j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have ei := (edgeOf_eq E h).mpr ⟨hi,hv⟩
  have ej := (edgeOf_eq E h).mpr ⟨hj,hw⟩
  exact ne (Option.some.inj (ei.symm.trans ej))

theorem matching_card {r : ℕ} (uniform : ∀ i, (E i).card = r)
    {S : Finset (Fin m)} (h : Perfect E S) : S.card*r = N := by
  have cover : S.biUnion E = Finset.univ := by
    ext v
    obtain ⟨i,hi,_⟩ := h v
    exact ⟨fun _ => Finset.mem_univ _,fun _ => Finset.mem_biUnion.mpr ⟨i,hi⟩⟩
  have disj : (S : Set (Fin m)).PairwiseDisjoint E := by
    intro i hi j hj ne
    exact edgeOf_disjoint E h hi hj ne
  have hc := congrArg Finset.card cover
  rw [Finset.card_biUnion disj] at hc
  simpa [uniform] using hc

theorem matching_inj {r : ℕ} (hr : 0 < r) (uniform : ∀ i, (E i).card = r)
    {I : List (Fin N)} (all : ∀ v, v ∈ I) :
    Set.InjOn (transcript (fun v S => edgeOf E S v) I) (matchings E : Set (Finset (Fin m))) := by
  intro S hS R hR eq
  have s := (Finset.mem_filter.mp hS).2
  have t := (Finset.mem_filter.mp hR).2
  have labelEq (v : Fin N) : edgeOf E S v = edgeOf E R v := by
    have inner : ∀ (i : List (Fin N)), transcript (fun v S => edgeOf E S v) i S =
        transcript (fun v S => edgeOf E S v) i R → ∀ v ∈ i, edgeOf E S v = edgeOf E R v := by
      intro i
      induction i with
      | nil => simp
      | cons x xs ih =>
        intro er v hv
        have es := List.cons.inj er
        rcases List.mem_cons.mp hv with rfl | hv
        · exact es.1
        · exact ih es.2 v hv
    exact inner I eq v (all v)
  ext i
  have pos : 0 < (E i).card := by rw [uniform]; exact hr
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  constructor
  · intro hi
    exact ((edgeOf_eq E t).mp ((labelEq v).symm.trans ((edgeOf_eq E s).mpr ⟨hi,hv⟩))).1
  · intro hi
    exact ((edgeOf_eq E s).mp ((labelEq v).trans ((edgeOf_eq E t).mpr ⟨hi,hv⟩))).1

end LabeledMatching
