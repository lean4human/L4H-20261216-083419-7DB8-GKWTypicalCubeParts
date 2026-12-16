import PartitionBlocks

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d b s : ℕ} {A : Set (V d)} {P : Set (Part d)}

theorem delete_edge_valid (h : P ∈ counted A s) {C : Part d} (hc : C ∈ blocks P 1) :
    P \ {C} ∈ counted (A\C) s := by
  have ⟨mem,cube⟩ := blocks_mem.mp hc
  have cover : ⋃₀ (P \ {C}) = A \ C := by
    ext v
    constructor
    · rintro ⟨B,hB,hv⟩
      have a : v ∈ A := h.1.2.2 ▸ Set.mem_sUnion_of_mem hv hB.1
      exact ⟨a,fun hit => Set.disjoint_left.mp
        (h.1.2.1 hB.1 mem (by simpa using hB.2)) hv hit⟩
    · rintro ⟨hv,hnot⟩
      have inside : v ∈ ⋃₀ P := h.1.2.2.symm ▸ hv
      obtain ⟨B,hB,hm⟩ := Set.mem_sUnion.mp inside
      exact Set.mem_sUnion_of_mem hm ⟨hB,by
        intro singleton
        exact hnot (Set.mem_singleton_iff.mp singleton ▸ hm)⟩
  have eq : {B ∈ P \ {C} | gkwCube B 2} = {B ∈ P | gkwCube B 2} := by
    ext B
    constructor
    · rintro ⟨hB,h2⟩
      exact ⟨hB.1,h2⟩
    · rintro ⟨hB,h2⟩
      refine ⟨⟨hB,?_⟩,h2⟩
      intro hn
      have he := Set.mem_singleton_iff.mp hn
      have bad : (1:ℕ) = 2 := cube_dimension_unique cube (he ▸ h2)
      omega
  exact ⟨⟨fun B hB => h.1.1 B hB.1,h.1.2.1.mono Set.sdiff_subset,cover⟩,
    (congrArg Set.ncard eq).trans h.2⟩

theorem delete_edge_balanced (bal : gkwBalanced A b) {C : Part d} (hc : C ∈ cubes A 1) :
    gkwBalanced (A\C) (b-1) := by
  obtain ⟨_,cube,sub⟩ := Finset.mem_filter.mp hc
  have sides := parity_cube (by decide : 0 < 1) cube
  intro j hj
  have sub' : parityPart C j ⊆ parityPart A j := fun v hv => ⟨sub hv.1,hv.2⟩
  have eq : parityPart (A\C) j = parityPart A j \ parityPart C j := by
    ext v
    change ((v ∈ A ∧ v ∉ C) ∧ gkwSide v = j) ↔ (v ∈ A ∧ gkwSide v = j) ∧
      ¬(v ∈ C ∧ gkwSide v = j)
    tauto
  change (parityPart (A\C) j).ncard = _
  rw [eq,Set.ncard_sdiff sub']
  exact congrArg₂ (· - ·) (bal j hj) (sides j hj)

theorem odd_count (bal : gkwBalanced A b) (odd : ¬Even b)
    (B : ℝ) (pos : 0 ≤ B)
    (after : ∀ C ∈ cubes A 1, ((counted (A\C) s).ncard:ℝ) ≤ B) :
    ((counted A s).ncard:ℝ) ≤ (b:ℝ)*d*B := by
  let F := counted A s
  have nonempty (P : ↥F) : (blocks P.1 1).Nonempty := by
    apply Finset.card_pos.mp
    have h := edge_card P.2 bal
    by_contra! no
    have z : (blocks P.1 1).card = 0 := by omega
    exact odd ⟨s,by omega⟩
  let C (P : ↥F) : ↥(cubes A 1) :=
    ⟨(nonempty P).choose,block_sub P.2.1 (nonempty P).choose_spec⟩
  let Y (e : ↥(cubes A 1)) := ↥(counted (A\e.1) s)
  let f (P : ↥F) : Σ e : ↥(cubes A 1), Y e :=
    ⟨C P,⟨P.1 \ { (C P).1 },delete_edge_valid P.2 (nonempty P).choose_spec⟩⟩
  have inj : Function.Injective f := by
    intro P Q eq
    have e : C P = C Q := congrArg Sigma.fst eq
    have pq : P.1 \ {(C P).1} = Q.1 \ {(C Q).1} := congrArg (fun p => p.2.1) eq
    have p : (C P).1 ∈ P.1 := (blocks_mem.mp (nonempty P).choose_spec).1
    have q : (C Q).1 ∈ Q.1 := (blocks_mem.mp (nonempty Q).choose_spec).1
    rw [← e] at pq q
    apply Subtype.ext
    calc
      P.1 = (P.1 \ {(C P).1}) ∪ {(C P).1} := (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr p)).symm
      _ = (Q.1 \ {(C P).1}) ∪ {(C P).1} := congrArg (fun X => X ∪ {(C P).1}) pq
      _ = Q.1 := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr q)
  have size := Fintype.card_le_of_injective f inj
  rw [Set.fintypeCard_eq_ncard,Fintype.card_sigma] at size
  have cast : (F.ncard:ℝ) ≤ ∑ C : ↥(cubes A 1), (Fintype.card (Y C):ℝ) := by exact_mod_cast size
  refine cast.trans ((Finset.sum_le_sum (fun C _ =>
    (show (Fintype.card (Y C):ℝ) ≤ B by rw [Set.fintypeCard_eq_ncard]; exact after C.1 C.2))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
  apply mul_le_mul_of_nonneg_right _ pos
  exact_mod_cast edges_bound bal

end SquareCount
