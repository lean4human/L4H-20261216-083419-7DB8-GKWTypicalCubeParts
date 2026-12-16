import PartitionBlocks
import Pairings
import LabelTransfer

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d k : ℕ} {A : Set (V d)}

def labelParts (L : labels A k) : Finset (Part d) :=
  match L with
  | Sum.inl B => B.1
  | Sum.inr (C,_) => {C.1}

theorem mem_label_support (L : labels A k) (v : V d) :
    v ∈ labelSupport A L ↔ ∃ C ∈ labelParts L, v ∈ C := by
  rcases L with B | ⟨C,i⟩
  · exact Set.mem_sUnion
  · simp [labelSupport,labelParts]

abbrev liftData (P : Set (Part d)) (k : ℕ) :=
  ↥(pairings (blocks P 1)) × (↥(blocks P 2) → Fin k)

noncomputable def pairLabel {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (H : ↥(pairings (blocks P 1))) (B : ↥H.1) : labels A k := by
  refine Sum.inl ⟨B.1,?_⟩
  have data := ((Finset.mem_filter.mp H.2).2).1 B.1 B.2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨data.2.trans (block_sub valid),data.1⟩,?_⟩
  intro C hC D hD ne
  exact valid.2.1 (blocks_mem.mp (data.2 hC)).1 (blocks_mem.mp (data.2 hD)).1 ne

noncomputable def squareLabel {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (g : ↥(blocks P 2) → Fin k) (C : ↥(blocks P 2)) : labels A k :=
  Sum.inr (⟨C.1,block_sub valid C.2⟩,g C)

noncomputable def lifted {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) : Finset (labels A k) :=
  (Finset.univ.image (pairLabel valid data.1)) ∪ (Finset.univ.image (squareLabel valid data.2))

theorem parts_lifted_edge {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) {C : Part d} (hc : C ∈ blocks P 1) :
    ∃! L, L ∈ lifted valid data ∧ C ∈ labelParts L := by
  have h := (Finset.mem_filter.mp data.1.2).2
  obtain ⟨B,hB,unique⟩ := h.2 C hc
  let B' : ↥data.1.1 := ⟨B,hB.1⟩
  refine ⟨pairLabel valid data.1 B',⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),hB.2⟩,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL.1 with left | right
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp left
    have eq : X.1 = B := unique X.1 ⟨X.2,hL.2⟩
    exact congrArg (pairLabel valid data.1) (Subtype.ext eq)
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp right
    have eq : C = X.1 := Finset.mem_singleton.mp hL.2
    exact (Finset.disjoint_left.mp blocks_disjoint hc (eq ▸ X.2)).elim

theorem parts_lifted_square {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) {C : Part d} (hc : C ∈ blocks P 2) :
    ∃! L, L ∈ lifted valid data ∧ C ∈ labelParts L := by
  refine ⟨squareLabel valid data.2 ⟨C,hc⟩,
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),Finset.mem_singleton_self _⟩,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL.1 with left | right
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp left
    have h := (Finset.mem_filter.mp data.1.2).2
    exact (Finset.disjoint_left.mp blocks_disjoint ((h.1 X.1 X.2).2 hL.2) hc).elim
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp right
    have eq : C = X.1 := Finset.mem_singleton.mp hL.2
    exact congrArg (squareLabel valid data.2) (Subtype.ext eq.symm)

theorem parts_lifted_subset {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) {L : labels A k} (hL : L ∈ lifted valid data) {C : Part d}
    (hC : C ∈ labelParts L) : C ∈ P := by
  rcases Finset.mem_union.mp hL with left | right
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp left
    have h := (Finset.mem_filter.mp data.1.2).2
    exact (blocks_mem.mp ((h.1 X.1 X.2).2 hC)).1
  · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp right
    have eq : C = X.1 := Finset.mem_singleton.mp hC
    rw [eq]
    exact (blocks_mem.mp X.2).1

theorem lifted_block {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) {C : Part d} (hC : C ∈ P) :
    ∃! L, L ∈ lifted valid data ∧ C ∈ labelParts L :=
  (part_pos_dim valid hC).elim
    (fun e => parts_lifted_edge valid data (blocks_mem.mpr ⟨hC,e⟩))
    (fun s => parts_lifted_square valid data (blocks_mem.mpr ⟨hC,s⟩))

theorem lifted_perfect {P : Set (Part d)} (valid : P ∈ gkwPartitions 2 d {1,2} A)
    (data : liftData P k) : lifted valid data ∈ perfectLabels k A := by
  apply (Finset.mem_filter_univ _).mpr
  intro v
  have hv : v.1 ∈ ⋃₀ P := by rw [valid.2.2]; exact v.2
  obtain ⟨C,hC,hv⟩ := Set.mem_sUnion.mp hv
  obtain ⟨L,hL,unique⟩ := lifted_block valid data hC
  refine ⟨L,⟨hL.1,(mem_label_support L v).mpr ⟨C,hL.2,hv⟩⟩,?_⟩
  intro R hR
  obtain ⟨D,hD,hv'⟩ := (mem_label_support R v).mp hR.2
  have eq : C = D := by
    by_contra ne
    exact Set.disjoint_left.mp (valid.2.1 hC (parts_lifted_subset valid data hR.1 hD) ne) hv hv'
  exact unique R ⟨hR.1,eq.symm ▸ hD⟩

end SquareCount
