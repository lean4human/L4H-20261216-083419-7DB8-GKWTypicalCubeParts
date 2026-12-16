import ResidualGeometry

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

theorem neighbor_vacancy_eq_degree (v : V d) (B : Packing d) :
    vacancyCount (neighbors v) B = gkwDeg (clear B) v := by
  rw [vacancies_as_card,gkwDeg]
  congr 1
  have eq : (↑((neighbors v).filter fun u => u ∈ clear B) : Set (V d)) =
      {w ∈ clear B | {i | w i ≠ v i}.ncard = 1} := by
    ext u
    simp only [Finset.mem_coe,Finset.mem_filter,mem_neighbors,Set.mem_ofPred_eq]
    exact and_comm
  rw [← eq,Set.ncard_coe_finset]

theorem vacancy_total (B : Packing d) (valid : gkwPack ∅ B) (hd : 1 ≤ d) :
    vacancyCount Finset.univ B = 2*gkwN d - 4*B.ncard := by
  rw [vacancies_as_card]
  have coe : (↑((Finset.univ : Finset (V d)).filter fun u => u ∈ clear B) : Set (V d)) =
      clear B := by ext u; simp
  have nVac :
      ((Finset.univ : Finset (V d)).filter fun u => u ∈ clear B).card = (clear B).ncard := by
    exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard coe)
  let s := (Set.toFinite B).toFinset
  let f := fun F : Set (V d) => (Set.toFinite F).toFinset
  have union : (↑(s.biUnion f) : Set (V d)) = ⋃₀ B := by
    ext v
    constructor
    · intro h
      obtain ⟨F,hF,hv⟩ := Finset.mem_biUnion.mp h
      exact Set.mem_sUnion_of_mem ((Set.Finite.mem_toFinset _).mp hv)
        ((Set.Finite.mem_toFinset _).mp hF)
    · intro h
      obtain ⟨F,hF,hv⟩ := Set.mem_sUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨F,(Set.Finite.mem_toFinset _).mpr hF,
        (Set.Finite.mem_toFinset _).mpr hv⟩
  have pairwise : (↑s : Set (Set (V d))).PairwiseDisjoint f := by
    intro F hF G hG ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp
      (valid.1 ((Set.Finite.mem_toFinset _).mp hF) ((Set.Finite.mem_toFinset _).mp hG) ne)
      ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy)
  have cardUnion : (⋃₀ B).ncard = B.ncard*4 := by
    rw [← union,Set.ncard_coe_finset,Finset.card_biUnion pairwise]
    have every (F) (hF : F ∈ s) : (f F).card = 4 := by
      rw [← Set.ncard_eq_toFinset_card]
      have cube := (valid.2 F ((Set.Finite.mem_toFinset _).mp hF)).1
      rcases cube with ⟨S,v,hs,eq⟩
      exact cube_square_card ⟨S,v,hs,eq⟩ (by rw [eq]; exact fun _ _ => rfl)
    rw [Finset.sum_congr rfl every,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Set.ncard_eq_toFinset_card]
  have cubeCard : Nat.card (V d) = 2^d := by
    rw [Nat.card_eq_fintype_card]
    simp [V,GKWPoint]
  have nsum : (clear B).ncard + B.ncard*4 = 2^d := by
    unfold clear
    rw [Set.ncard_compl,← cardUnion, cubeCard]
    exact Nat.sub_add_cancel (cubeCard ▸ (by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _)))
  have castSum : ((clear B).ncard:ℝ) + (B.ncard:ℝ)*4 = (2:ℝ)^d := by exact_mod_cast nsum
  have expo : (2:ℝ)^d = 2*gkwN d := by
    unfold gkwN
    conv_lhs => rw [show d = (d-1)+1 by omega,pow_succ']
  rw [nVac]
  linarith

theorem population_card (hd : 1 ≤ d) :
    ((Finset.univ : Finset (V d)).card : ℝ) = 2*gkwN d := by
  rw [Finset.card_univ]
  have eq : Fintype.card (V d) = 2^d := by simp [V,GKWPoint]
  rw [eq]
  push_cast
  unfold gkwN
  conv_lhs => rw [show d = (d-1)+1 by omega,pow_succ']

end SquarePacking
