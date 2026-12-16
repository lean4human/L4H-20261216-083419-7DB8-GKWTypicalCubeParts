import CubeDirections

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d : ℕ} {A : Set (Vertex d)} {P : Set (Set (Vertex d))}

theorem part_subset (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {B : Set (Vertex d)}
    (hb : B ∈ P) : B ⊆ A := by
  intro x hx
  rw [← hp.2.2]
  exact Set.mem_sUnion.mpr ⟨B,hb,hx⟩

theorem parts_unique (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {B C : Set (Vertex d)}
    (hb : B ∈ P) (hc : C ∈ P) {x : Vertex d} (hx : x ∈ B) (hy : x ∈ C) : B = C := by
  by_contra ne
  exact Set.disjoint_left.mp (hp.2.1 hb hc ne) hx hy

theorem exists_part (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d}
    (hx : x ∈ A) : ∃ B ∈ P, x ∈ B := by
  rw [← hp.2.2] at hx
  exact Set.mem_sUnion.mp hx

noncomputable def part (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d}
    (hx : x ∈ A) : Set (Vertex d) := (exists_part hp hx).choose

theorem part_mem (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d} (hx : x ∈ A) :
    part hp hx ∈ P := (exists_part hp hx).choose_spec.1

theorem mem_part (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d} (hx : x ∈ A) :
    x ∈ part hp hx := (exists_part hp hx).choose_spec.2

theorem part_eq (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d} (hx : x ∈ A)
    {B : Set (Vertex d)} (hB : B ∈ P) (h : x ∈ B) : part hp hx = B :=
  parts_unique hp (part_mem hp hx) hB (mem_part hp hx) h

theorem positive_shape (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {B : Set (Vertex d)}
    (hB : B ∈ P) {x : Vertex d} (hx : x ∈ B) (active : {x} ∉ P) :
    ∃ S : Finset (Fin d), S.Nonempty ∧ S.card ≤ 2 ∧ B = cubeAt S x := by
  obtain ⟨r,hr,S,a,hS,rfl⟩ := hp.1 B hB
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by simpa using hr
  have rpos : r ≠ 0 := by
    intro hz
    have zero : S.card = 0 := hS.trans hz
    obtain ⟨b,eq⟩ := cube_dimension_zero.mp ⟨S,a,zero,rfl⟩
    have ex : x = b := by simpa [eq] using hx
    exact active (by simpa [eq, ex] using hB)
  refine ⟨S,Finset.card_pos.mp (by omega),by omega, recenter hx⟩

noncomputable def oddAnchor (B : Set (Vertex d)) (h : ∃ u ∈ B, gkwSide u = 1) : Vertex d :=
  h.choose

theorem anchor_spec {B : Set (Vertex d)} (h : ∃ u ∈ B, gkwSide u = 1) :
    oddAnchor B h ∈ B ∧ gkwSide (oddAnchor B h) = 1 := h.choose_spec

theorem positive_odd {B : Set (Vertex d)}
    (shape : ∃ S : Finset (Fin d), S.Nonempty ∧ S.card ≤ 2 ∧ B = cubeAt S a) :
    ∃ u ∈ B, gkwSide u = 1 := by
  obtain ⟨S,nonempty,_,rfl⟩ := shape
  exact cube_has_odd a nonempty

theorem direction_exists (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d}
    (hx : x ∈ A) (even : gkwSide x = 0) (active : {x} ∉ P) :
    ∃ i : Fin d, flip x i =
      oddAnchor (part hp hx) (positive_odd (positive_shape hp (part_mem hp hx) (mem_part hp hx) active)) := by
  let B := part hp hx
  have shape := positive_shape hp (part_mem hp hx) (mem_part hp hx) active
  let a := oddAnchor B (positive_odd shape)
  have facts := anchor_spec (positive_odd shape)
  obtain ⟨S,_,small,eq⟩ := shape
  have xm : x ∈ cubeAt S x := center_mem
  have am : a ∈ cubeAt S x := eq ▸ facts.1
  have card := Finset.card_le_card (differences_subset_free xm am)
  have opposite : gkwSide x ≠ gkwSide a := by rw [even, facts.2]; decide
  exact (one_difference_of_parity (card.trans small) opposite).exists

noncomputable def direction (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d}
    (hx : x ∈ A) (even : gkwSide x = 0) (active : {x} ∉ P) : Fin d :=
  (direction_exists hp hx even active).choose

theorem direction_flip (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {x : Vertex d}
    (hx : x ∈ A) (even : gkwSide x = 0) (active : {x} ∉ P) :
    flip x (direction hp hx even active) =
      oddAnchor (part hp hx) (positive_odd (positive_shape hp (part_mem hp hx) (mem_part hp hx) active)) :=
  (direction_exists hp hx even active).choose_spec

end CubePartitions
