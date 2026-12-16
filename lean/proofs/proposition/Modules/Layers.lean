import CompanionDefinitions

namespace CubeLayers

open Set Finset
open scoped Classical

abbrev V := GKWPoint 2

def layer {k r : ℕ} (B : Set (V k)) (y : V r) : Set (V (k+r)) :=
  {z | ((Fin.appendEquiv k r).symm z).1 ∈ B ∧ ((Fin.appendEquiv k r).symm z).2 = y}

def column {k r : ℕ} (x : V k) : Set (V (k+r)) :=
  {z | ((Fin.appendEquiv k r).symm z).1 = x}

theorem append_layer {k r : ℕ} (B : Set (V k)) (x : V k) (y v : V r) :
    Fin.append x y ∈ layer B v ↔ x ∈ B ∧ y = v := by
  change ((Fin.appendEquiv k r).symm ((Fin.appendEquiv k r) (x,y))).1 ∈ B ∧
    ((Fin.appendEquiv k r).symm ((Fin.appendEquiv k r) (x,y))).2 = v ↔ _
  rw [Equiv.symm_apply_apply]

theorem append_column {k r : ℕ} (x u : V k) (y : V r) :
    Fin.append x y ∈ column u ↔ x = u := by
  change ((Fin.appendEquiv k r).symm ((Fin.appendEquiv k r) (x,y))).1 = u ↔ _
  rw [Equiv.symm_apply_apply]

theorem append_eq {k r : ℕ} (z : V (k+r)) :
    Fin.append ((Fin.appendEquiv k r).symm z).1 ((Fin.appendEquiv k r).symm z).2 = z := by
  exact (Fin.appendEquiv k r).apply_symm_apply z

theorem layer_cube {k r j : ℕ} {B : Set (V k)} (hB : gkwCube B j) (v : V r) :
    gkwCube (layer B v) j := by
  obtain ⟨S,a,sz,rfl⟩ := hB
  refine ⟨S.map (Fin.castAddEmb r),Fin.append a v,by simp [sz],?_⟩
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k r).surjective z
  change Fin.append x y ∈ layer _ v ↔
    ∀ i, i ∉ S.map (Fin.castAddEmb r) → Fin.append x y i = Fin.append a v i
  rw [append_layer]
  constructor
  · rintro ⟨hx,rfl⟩ j hj
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      exact hx j (fun h => hj (Finset.mem_map.mpr ⟨j,h,rfl⟩))
    | right j => simp
  · intro h
    refine ⟨fun i hi => ?_, funext (fun i => ?_)⟩
    · have notFree : Fin.castAdd r i ∉ S.map (Fin.castAddEmb r) := by
        intro f
        obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp f
        exact hi (((Fin.castAddEmb r).injective eq) ▸ hj)
      simpa using h (Fin.castAdd r i) notFree
    · have notFree : Fin.natAdd k i ∉ S.map (Fin.castAddEmb r) := by
        intro f
        obtain ⟨j,_,eq⟩ := Finset.mem_map.mp f
        have vals := congrArg Fin.val eq
        change j.val = k + i.val at vals
        omega
      simpa using h (Fin.natAdd k i) notFree

theorem column_cube {k r : ℕ} (u : V k) : gkwCube (column (r := r) u) r := by
  let zero : V r := fun _ => 0
  let S := (Finset.univ : Finset (Fin r)).map (Fin.natAddEmb k)
  refine ⟨S, Fin.append u zero, by simp [S],?_⟩
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k r).surjective z
  change Fin.append x y ∈ column u ↔
    ∀ i, i ∉ S → Fin.append x y i = Fin.append u zero i
  rw [append_column]
  constructor
  · rintro rfl j hj
    induction j using Fin.addCases with
    | left j => simp
    | right j => exact (hj (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim
  · intro h
    funext i
    have notFree : Fin.castAdd r i ∉ S := by
      intro f
      obtain ⟨j,_,eq⟩ := Finset.mem_map.mp f
      have vals := congrArg Fin.val eq
      change k + j.val = i.val at vals
      omega
    simpa using h (Fin.castAdd r i) notFree

theorem cube_nonempty {k j : ℕ} {B : Set (V k)} (h : gkwCube B j) : B.Nonempty := by
  obtain ⟨S,a,_,rfl⟩ := h
  exact ⟨a,fun _ _ => rfl⟩

theorem cube_zero {k : ℕ} {B : Set (V k)} : gkwCube B 0 ↔ ∃ x, B = {x} := by
  constructor
  · rintro ⟨S,a,h,rfl⟩
    refine ⟨a,?_⟩
    rw [Finset.card_eq_zero.mp h]
    ext x
    simp [funext_iff]
  · rintro ⟨a,rfl⟩
    refine ⟨∅,a,rfl,?_⟩
    ext x
    simp [funext_iff]

end CubeLayers
