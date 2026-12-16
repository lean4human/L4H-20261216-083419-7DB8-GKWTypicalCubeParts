import LowerFromFamily
import FewSingletons

namespace CubeLower

open Set Filter Topology CubeLayers
open scoped Classical

theorem from_few_singletons :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      0 < gkwF 2 d {1,2} ∧
      gkwN d*(Real.log d-1+gkwGamma) -
        C*gkwN d*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ) ≤
          Real.log (gkwF 2 d {1,2}) := by
  apply eventual_lower
  obtain ⟨C,K,hC,hK,fam⟩ := few_singletons
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [fam] with k h
  obtain ⟨A,sub,nonempty,small,large⟩ := h
  refine ⟨A,sub,nonempty,?_,large⟩
  intro P hp
  let S (j : ℕ) : Set (V k) := {v | {v} ∈ P ∧ gkwSide v = j}
  have union : S 0 ∪ S 1 = singletonVerts P := by
    ext v
    change ({v} ∈ P ∧ gkwSide v = 0) ∨ ({v} ∈ P ∧ gkwSide v = 1) ↔ {v} ∈ P
    have b : gkwSide v < 2 := Nat.mod_lt (∑ i, (v i).val) (by decide : 0 < 2)
    have side : gkwSide v = 0 ∨ gkwSide v = 1 := by omega
    tauto
  have dis : Disjoint (S 0) (S 1) :=
    Set.disjoint_left.mpr (by rintro _ ⟨_,even⟩ ⟨_,odd⟩; omega)
  rw [← union,Set.ncard_union_eq dis,Nat.cast_add]
  have a : ((S 0).ncard:ℝ) ≤ C*gkwN k*radius k := small P hp 0 (by decide)
  have b : ((S 1).ncard:ℝ) ≤ C*gkwN k*radius k := small P hp 1 (by decide)
  nlinarith only [a,b]

end CubeLower
