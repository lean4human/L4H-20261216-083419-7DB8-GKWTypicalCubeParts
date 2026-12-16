import UniformLabels

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d b s : ℕ} {A : Set (V d)} {P : Set (Part d)}

def counted (A : Set (V d)) (s : ℕ) : Set (Set (Part d)) :=
  {P ∈ gkwPartitions 2 d {1,2} A | gkwCount P 2 = s}

noncomputable def blocks (P : Set (Part d)) (r : ℕ) : Finset (Part d) :=
  Finset.univ.filter fun C => C ∈ P ∧ gkwCube C r

theorem blocks_mem {C : Part d} {r : ℕ} :
    C ∈ blocks P r ↔ C ∈ P ∧ gkwCube C r := by
  unfold blocks
  exact Finset.mem_filter_univ C

theorem cube_dimension_unique {C : Part d} {i j : ℕ}
    (left : gkwCube C i) (right : gkwCube C j) : i = j := by
  obtain ⟨S,a,hS,hA⟩ := left
  obtain ⟨T,b,hT,hB⟩ := right
  have eq : cubeAt S a = cubeAt T b := hA.symm.trans hB
  exact hS.symm.trans ((congrArg Finset.card (cube_free_unique eq)).trans hT)

theorem part_pos_dim (h : P ∈ gkwPartitions 2 d {1,2} A) {C : Part d} (mem : C ∈ P) :
    gkwCube C 1 ∨ gkwCube C 2 := by
  obtain ⟨r,hr,hc⟩ := h.1 C mem
  have eq : r = 1 ∨ r = 2 := by simpa using hr
  rcases eq with rfl | rfl
  · exact Or.inl hc
  · exact Or.inr hc

theorem blocks_cover (h : P ∈ gkwPartitions 2 d {1,2} A) :
    (↑(blocks P 1) : Set (Part d)) ∪ ↑(blocks P 2) = P := by
  ext C
  simp only [Set.mem_union,Finset.mem_coe,blocks_mem]
  exact ⟨fun h => h.elim And.left And.left,fun hC =>
    (part_pos_dim h hC).elim (fun e => Or.inl ⟨hC,e⟩) (fun e => Or.inr ⟨hC,e⟩)⟩

theorem blocks_disjoint : Disjoint (blocks P 1) (blocks P 2) := by
  apply Finset.disjoint_left.mpr
  intro C h1 h2
  have e := cube_dimension_unique (blocks_mem.mp h1).2 (blocks_mem.mp h2).2
  omega

theorem block_sub {r : ℕ} (valid : P ∈ gkwPartitions 2 d {1,2} A) : blocks P r ⊆ cubes A r := by
  intro C hC
  obtain ⟨p,cube⟩ := blocks_mem.mp hC
  have sa : C ⊆ A := fun _ hit => valid.2.2 ▸ Set.mem_sUnion_of_mem hit p
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cube,sa⟩

theorem square_card (h : P ∈ counted A s) : (blocks P 2).card = s := by
  have eq : (↑(blocks P 2) : Set (Part d)) = {C ∈ P | gkwCube C 2} := by
    ext C
    exact blocks_mem
  have c := congrArg Set.ncard eq
  rw [Set.ncard_coe_finset] at c
  exact c.trans h.2

theorem edge_card (h : P ∈ counted A s) (bal : gkwBalanced A b) :
    (blocks P 1).card + 2*s = b := by
  let U := (blocks P 1) ∪ (blocks P 2)
  let ev (C : Part d) := (Set.toFinite (parityPart C 0)).toFinset
  have coeU : (↑U : Set (Part d)) = P := by
    rw [Finset.coe_union]
    exact blocks_cover h.1
  have Pdis : (↑U : Set (Part d)).PairwiseDisjoint ev := by
    rw [coeU]
    intro C hC D hD ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hv' : v ∈ parityPart C 0 := by simpa [ev] using hv
    have hw' : v ∈ parityPart D 0 := by simpa [ev] using hw
    exact Set.disjoint_left.mp (h.1.2.1 hC hD ne) hv'.1 hw'.1
  have cover : (↑(U.biUnion ev) : Set (V d)) = parityPart A 0 := by
    ext v
    simp only [Finset.mem_coe,Finset.mem_biUnion,ev,Set.Finite.mem_toFinset]
    change (∃ C ∈ U, v ∈ C ∧ gkwSide v = 0) ↔ v ∈ A ∧ gkwSide v = 0
    constructor
    · rintro ⟨C,hC,hv,hpar⟩
      exact ⟨h.1.2.2 ▸ Set.mem_sUnion_of_mem hv (coeU ▸ (show C ∈ (↑U : Set _) from hC)),hpar⟩
    · rintro ⟨a,e⟩
      obtain ⟨C,hC,hv⟩ := Set.mem_sUnion.mp (h.1.2.2.symm ▸ a)
      have mem : C ∈ (↑U : Set (Part d)) := coeU.symm ▸ hC
      exact ⟨C,mem,hv,e⟩
  have each (r : ℕ) (hr : 0 < r) (C : Part d) (hc : C ∈ blocks P r) :
      (ev C).card = 2^(r-1) :=
    (Set.ncard_eq_toFinset_card _).symm.trans (parity_cube hr (blocks_mem.mp hc).2 0 (by decide))
  have eq : (U.biUnion ev).card = b :=
    (Set.ncard_coe_finset _).symm.trans ((congrArg Set.ncard cover).trans (bal 0 (by decide)))
  rw [Finset.card_biUnion Pdis,Finset.sum_union blocks_disjoint,
    Finset.sum_congr rfl (each 1 (by decide)),Finset.sum_congr rfl (each 2 (by decide)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul,nsmul_eq_mul,square_card h] at eq
  simpa [mul_comm] using eq

end SquareCount
