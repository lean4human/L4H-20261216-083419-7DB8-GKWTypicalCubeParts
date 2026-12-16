import ResidualBalance
import FiberBound

namespace SquarePacking

open Finset Set CubePartitions
open scoped Classical

variable {d b : ℕ}

theorem neighbor_other_side {u v : V d} (h : u ∈ neighbors v) :
    gkwSide u ≠ gkwSide v := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact side_flip v i

theorem neighbors_symm {u v : V d} : u ∈ neighbors v ↔ v ∈ neighbors u := by
  rw [mem_neighbors,mem_neighbors]
  have e : {i | u i ≠ v i} = {i | v i ≠ u i} := by
    ext i
    exact ne_comm
  rw [e]

noncomputable def parityIndex (B : Packing d) (side b : ℕ)
    (h : (onSide (clear B) side).ncard = b) : Fin b ≃ onSide (clear B) side := by
  have count := (Set.fintypeCard_eq_ncard _).trans h
  exact (Fintype.equivFinOfCardEq count).symm

noncomputable def residualEdges (B : Packing d)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) :
    Finset (Fin b × Fin b) :=
  Finset.univ.filter fun e => (R e.2 : V d) ∈ neighbors (L e.1)

theorem residual_row (B : Packing d)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) (i : Fin b) :
    ((residualEdges B L R).filter (fun e => e.1 = i)).card = gkwDeg (clear B) (L i) := by
  have degree := neighbor_vacancy_eq_degree (L i) B
  rw [vacancies_as_card] at degree
  have eqNat : ((neighbors (L i)).filter fun v => v ∈ clear B).card =
      gkwDeg (clear B) (L i) := by exact_mod_cast degree
  rw [← eqNat]
  refine Finset.card_bij (fun e _ => (R e.2 : V d)) ?_ ?_ ?_
  · intro e he
    obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨eq ▸ (Finset.mem_filter.mp he).2,(R e.2).2.1⟩
  · intro e he f hf eq
    apply Prod.ext
    · exact (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
    · exact R.injective (Subtype.ext eq)
  · intro u hu
    obtain ⟨here,clearU⟩ := Finset.mem_filter.mp hu
    have opp := neighbor_other_side here
    rw [(L i).2.2] at opp
    have side : gkwSide u = 1 := by have := side_lt_two u; omega
    let j := R.symm ⟨u,clearU,side⟩
    have rid : (R j : V d) = u := congrArg Subtype.val (R.apply_symm_apply _)
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨?_,rfl⟩,rid⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rid ▸ here⟩

theorem residual_col (B : Packing d)
    (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) (j : Fin b) :
    ((residualEdges B L R).filter (fun e => e.2 = j)).card = gkwDeg (clear B) (R j) := by
  have degree := neighbor_vacancy_eq_degree (R j) B
  rw [vacancies_as_card] at degree
  have eqNat : ((neighbors (R j)).filter fun v => v ∈ clear B).card =
      gkwDeg (clear B) (R j) := by exact_mod_cast degree
  rw [← eqNat]
  refine Finset.card_bij (fun e _ => (L e.1 : V d)) ?_ ?_ ?_
  · intro e he
    obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
    have link := neighbors_symm.mp (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨eq ▸ link,(L e.1).2.1⟩
  · intro e he f hf eq
    apply Prod.ext
    · exact L.injective (Subtype.ext eq)
    · exact (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
  · intro u hu
    obtain ⟨here,clearU⟩ := Finset.mem_filter.mp hu
    have opp := neighbor_other_side here
    rw [(R j).2.2] at opp
    have side : gkwSide u = 0 := by have := side_lt_two u; omega
    let i := L.symm ⟨u,clearU,side⟩
    have lid : (L i : V d) = u := congrArg Subtype.val (L.apply_symm_apply _)
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨?_,rfl⟩,lid⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lid ▸ neighbors_symm.mp here⟩

theorem degree_upper (B : Packing d) (v : V d) : gkwDeg (clear B) v ≤ d := by
  have e := neighbor_vacancy_eq_degree v B
  rw [vacancies_as_card] at e
  have eqNat : ((neighbors v).filter fun w => w ∈ clear B).card = gkwDeg (clear B) v :=
    by exact_mod_cast e
  rw [← eqNat]
  exact (Finset.card_filter_le _ _).trans_eq (neighbors_card v)

end SquarePacking
