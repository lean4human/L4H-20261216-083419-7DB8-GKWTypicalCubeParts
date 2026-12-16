import LargeGeometry
import CubeEncoding

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d : ℕ}

abbrev Parts (d : ℕ) := Set (Set (Vertex d))

def largeParts (P : Parts d) : Parts d := {C ∈ P | ∃ r ≥ 3, gkwCube C r}

theorem largeShape {Q : Parts d} (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r)
    {C : Set (Vertex d)} (hC : C ∈ Q) :
    ∃ S : Finset (Fin d), ∃ a : Vertex d, 3 ≤ S.card ∧ C = cubeAt S a := by
  obtain ⟨r,hr,S,a,hS,hC'⟩ := large C hC
  exact ⟨S,a,hS ▸ hr,hC'⟩

theorem largeOdd {C : Set (Vertex d)} (shape : ∃ r ≥ 3, gkwCube C r) :
    ∃ u ∈ C, gkwSide u = 1 := by
  obtain ⟨r,hr,S,a,hS,rfl⟩ := shape
  exact cube_has_odd a (Finset.card_pos.mp (by omega))

noncomputable def anchor {Q : Parts d} (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r)
    (C : ↥Q) : Vertex d := oddAnchor C.1 (largeOdd (large C C.2))

theorem anchor_mem {Q : Parts d} (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r)
    (C : ↥Q) : anchor large C ∈ C.1 ∧ gkwSide (anchor large C) = 1 :=
  anchor_spec (largeOdd (large C C.2))

noncomputable def coordinateRecords {Q : Parts d}
    (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r) (C : ↥Q) :
    Finset (Vertex d × Fin d) :=
  Finset.univ.filter fun e => e.1 = flip (anchor large C) e.2 ∧ e.1 ∈ C.1

theorem shape_with_anchor {Q : Parts d} (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r) (C : ↥Q) :
    ∃ S : Finset (Fin d), 3 ≤ S.card ∧ C.1 = cubeAt S (anchor large C) := by
  obtain ⟨S,a,hS,hw⟩ := largeShape large C.2
  exact ⟨S,hS,hw.trans (recenter (hw ▸ (anchor_mem large C).1))⟩

theorem records_description {Q : Parts d} (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r)
    (C : ↥Q) {S : Finset (Fin d)} (shape : C.1 = cubeAt S (anchor large C))
    (v : Vertex d) (i : Fin d) :
    (v,i) ∈ coordinateRecords large C ↔ v = flip (anchor large C) i ∧ i ∈ S := by
  simp only [coordinateRecords,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [shape]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,(free_iff (a := anchor large C) center_mem i).mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,flip_mem_cube center_mem h⟩

theorem records_card {Q : Parts d} (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r)
    (C : ↥Q) {S : Finset (Fin d)} (shape : C.1 = cubeAt S (anchor large C)) :
    (coordinateRecords large C).card = S.card := by
  let f : Fin d ↪ Vertex d × Fin d :=
    ⟨fun i => (flip (anchor large C) i,i), fun _ _ h => congrArg Prod.snd h⟩
  have eq : coordinateRecords large C = S.map f := by
    ext ⟨v,i⟩
    rw [records_description large C shape, Finset.mem_map]
    constructor
    · rintro ⟨rfl,hi⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨j,hj,h⟩
      have eqij : j = i := congrArg Prod.snd h
      subst j
      exact ⟨(congrArg Prod.fst h).symm,hj⟩
  rw [eq,Finset.card_map]

noncomputable def allRecords (Q : Parts d) (large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r) :
    Finset (Vertex d × Fin d) := (Finset.univ : Finset ↥Q).biUnion (coordinateRecords large)

theorem allRecords_mem {Q : Parts d} {large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r}
    {v : Vertex d} {i : Fin d} (h : (v,i) ∈ allRecords Q large) :
    ∃ C : ↥Q, v ∈ C.1 ∧ v = flip (anchor large C) i := by
  obtain ⟨C,_,hC⟩ := Finset.mem_biUnion.mp h
  obtain ⟨_,eq,hv⟩ := Finset.mem_filter.mp hC
  exact ⟨C,hv,eq⟩

theorem record_even {Q : Parts d} {large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r}
    {v : Vertex d} {i : Fin d} (h : (v,i) ∈ allRecords Q large) :
    v ∈ parityPart (⋃₀ Q) 0 := by
  obtain ⟨C,hv,eq⟩ := allRecords_mem h
  exact ⟨Set.mem_sUnion_of_mem hv C.2,eq.symm ▸ side_even_of_odd (i := i) (anchor_mem large C).2⟩

theorem flip_coordinate_injective (a : Vertex d) :
    Function.Injective (flip a) := by
  intro i j eq
  by_contra h
  have ev := congrFun eq i
  rw [flip_eq,flip_ne a h] at ev
  exact rev_ne _ ev

theorem records_single_valued {Q : Parts d} {large : ∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r}
    (disjoint : Q.Pairwise Disjoint)
    {v : Vertex d} {i j : Fin d}
    (hi : (v,i) ∈ allRecords Q large) (hj : (v,j) ∈ allRecords Q large) : i = j := by
  obtain ⟨C,hC,ei⟩ := allRecords_mem hi
  obtain ⟨D,hD,ej⟩ := allRecords_mem hj
  have eq : C = D := by
    apply Subtype.ext
    by_contra different
    exact Set.disjoint_left.mp (disjoint C.2 D.2 different) hC hD
  subst D
  exact flip_coordinate_injective _ (ei.symm.trans ej)

end CubePartitions
