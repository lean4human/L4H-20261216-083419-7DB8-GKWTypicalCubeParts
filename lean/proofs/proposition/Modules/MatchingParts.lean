import DeficitBound

namespace SquarePacking

open Finset Set CubePartitions
open scoped Classical

variable {d b : ℕ} {B : Packing d}

theorem pair_is_cube {u v : V d} (link : v ∈ neighbors u) :
    gkwCube ({u,v} : Set (V d)) 1 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp link
  refine ⟨{i},u,by simp,?_⟩
  ext w
  change (w ∈ ({u, flip u i} : Set (V d))) ↔ w ∈ cubeAt {i} u
  constructor
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact center_mem
    · rw [Set.mem_singleton_iff] at h
      subst w
      exact flip_mem_cube center_mem (Finset.mem_singleton_self i)
  · intro hw
    by_cases same : w i = u i
    · left
      funext j
      by_cases jEq : j = i
      · rwa [jEq]
      · exact hw j (by simpa using jEq)
    · right
      apply Set.mem_singleton_iff.mpr
      funext j
      by_cases jEq : j = i
      · subst j
        rw [flip_eq]
        exact (rev_eq_of_ne (Ne.symm same)).symm
      · rw [flip_ne _ jEq]
        exact hw j (by simpa using jEq)

theorem singleton_is_cube (u : V d) : gkwCube ({u} : Set (V d)) 0 := by
  refine ⟨∅,u,rfl,?_⟩
  ext v
  simp [funext_iff]

def partEdge (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (e : Fin b × Fin b) : Set (V d) := {(L e.1 : V d),(R e.2 : V d)}

theorem mixed_side_ne (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (i j : Fin b) : (L i : V d) ≠ (R j : V d) := by
  intro eq
  have hl := (L i).2.2
  have hr := (R j).2.2
  rw [eq,hr] at hl
  omega

theorem partEdge_ncard (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (e : Fin b × Fin b) : (partEdge L R e).ncard = 2 := by
  unfold partEdge
  rw [Set.ncard_insert_of_notMem,Set.ncard_singleton]
  simpa using mixed_side_ne L R e.1 e.2

theorem partEdge_injective (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1) :
    Function.Injective (partEdge L R) := by
  intro e f h
  have l : (L e.1 : V d) ∈ partEdge L R f := h ▸ Set.mem_insert _ _
  have r : (R e.2 : V d) ∈ partEdge L R f := h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases Set.mem_insert_iff.mp l with le | le
  · rcases Set.mem_insert_iff.mp r with re | re
    · exact (mixed_side_ne L R f.1 e.2 re.symm).elim
    · exact Prod.ext (L.injective (Subtype.ext le))
        (R.injective (Subtype.ext (Set.mem_singleton_iff.mp re)))
  · exact (mixed_side_ne L R e.1 f.2 (Set.mem_singleton_iff.mp le)).elim

theorem partEdge_disjoint (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    {S : Finset (Fin b × Fin b)} (matchS : NearPerfect.isMatching S)
    {e f : Fin b × Fin b} (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f) :
    Disjoint (partEdge L R e) (partEdge L R f) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases Set.mem_insert_iff.mp hx with eL | eR <;>
    rcases Set.mem_insert_iff.mp hy with fL | fR
  · exact hne (matchS e he f hf (Or.inl (L.injective (Subtype.ext (eL.symm.trans fL)))))
  · exact mixed_side_ne L R e.1 f.2 (eL.symm.trans (Set.mem_singleton_iff.mp fR))
  · exact mixed_side_ne L R f.1 e.2 (fL.symm.trans (Set.mem_singleton_iff.mp eR))
  · have eq := (Set.mem_singleton_iff.mp eR).symm.trans (Set.mem_singleton_iff.mp fR)
    exact hne (matchS e he f hf (Or.inr (R.injective (Subtype.ext eq))))

theorem partEdge_clear (L : Fin b ≃ onSide (clear B) 0) (R : Fin b ≃ onSide (clear B) 1)
    (e : Fin b × Fin b) : partEdge L R e ⊆ clear B := by
  intro v hv
  rcases Set.mem_insert_iff.mp hv with eq | eq
  · exact eq.symm ▸ (L e.1).2.1
  · exact (Set.mem_singleton_iff.mp eq).symm ▸ (R e.2).2.1

end SquarePacking
