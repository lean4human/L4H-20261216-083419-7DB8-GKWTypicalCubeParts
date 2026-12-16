import Glue

namespace CubeLayers

open Set
open scoped Classical

def slice {k r : ℕ} (C : Set (V (k+r))) (y : V r) : Set (V k) :=
  {x | Fin.append x y ∈ C}

theorem slice_column {k r : ℕ} (x : V k) (y : V r) :
    slice (column x) y = {x} := by
  ext a
  exact (append_column a x y).trans Set.mem_singleton_iff.symm

theorem slice_layer {k r : ℕ} (B : Set (V k)) (y w : V r) :
    slice (layer B w) y = if y = w then B else ∅ := by
  ext x
  change Fin.append x y ∈ layer B w ↔ _
  rw [append_layer]
  by_cases h : y = w <;> simp [h]

theorem slice_glue {k r : ℕ} {D : Set ℕ} {S : Set (V k)}
    {P : V r → Set (Set (V k))}
    (valid : ∀ y, P y ∈ gkwPartitions 2 k (insert 0 D) univ)
    (same : ∀ y, singletonVerts (P y) = S) (y : V r) :
    {B | B.Nonempty ∧ ∃ C ∈ glue S P, B = slice C y} = P y := by
  ext B
  constructor
  · rintro ⟨pos,C,hC,rfl⟩
    rcases hC with ⟨x,hx,rfl⟩ | ⟨w,W,hW,_,rfl⟩
    · rw [slice_column]
      have h : x ∈ singletonVerts (P y) := by rw [same y]; exact hx
      exact h
    · by_cases eq : y = w
      · subst w
        rwa [slice_layer, ite_eq_left rfl]
      · rw [slice_layer, ite_eq_right eq] at pos
        exact (not_nonempty_empty pos).elim
  · intro hB
    obtain ⟨j,_,cube⟩ := (valid y).1 B hB
    refine ⟨cube_nonempty cube, ?_⟩
    by_cases h : ∃ x, B = {x}
    · obtain ⟨x,rfl⟩ := h
      exact ⟨column x, Or.inl ⟨x,same y ▸ hB,rfl⟩,(slice_column x y).symm⟩
    · refine ⟨layer B y, Or.inr ⟨y,B,hB,h,rfl⟩, ?_⟩
      rw [slice_layer, ite_eq_left rfl]

end CubeLayers
