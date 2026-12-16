import Mean
import SingletonSupport

namespace CubeLower

open CubeLayers Set Finset
open scoped Classical

theorem log_singleton_support {k : ℕ} (A : Family k) (hA : A.Nonempty)
    (x t : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (card : ∀ P ∈ A, ((singletonVerts P).ncard : ℝ) ≤ t) :
    Real.log ({S | 0 < a A S}.ncard : ℝ) ≤ (2:ℝ)^k*x + t*Real.log x⁻¹ := by
  let supported : Finset (Set (V k)) := Finset.univ.filter fun S => 0 < a A S
  let B := supported.image fun S => (Set.toFinite S).toFinset
  have inj : Set.InjOn (fun S : Set (V k) => (Set.toFinite S).toFinset) (↑supported) := by
    intro S _ T _ h
    simpa using congrArg (fun X : Finset (V k) => (X : Set (V k))) h
  have cards : B.card = {S | 0 < a A S}.ncard := by
    change (supported.image _).card = _
    rw [Finset.card_image_of_injOn inj,← Set.ncard_coe_finset]
    congr 1
    ext S
    simp [supported]
  have hb : B.Nonempty := (exists_positive_fiber hA).image _
  have sized (S : Finset (V k)) (hS : S ∈ B) : (S.card:ℝ) ≤ t := by
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hS
    have pos : 0 < a A Y := (Finset.mem_filter.mp hY).2
    have nz : 0 < (fiber A Y).ncard := by unfold a at pos; exact_mod_cast pos
    obtain ⟨P,hp,eq⟩ := (Set.ncard_pos (Set.toFinite _)).mp nz
    rw [← Set.ncard_eq_toFinset_card,← eq]
    exact card P hp
  have h := log_of_small_sets B hb x t hx hx1 sized
  have full : (Fintype.card (V k) : ℝ) = (2:ℝ)^k := by
    have hc : Fintype.card (V k) = 2^k := by simp [CubeLayers.V]
    exact_mod_cast hc
  simpa only [cards,full] using h

theorem log_layer_bound {k : ℕ} (hk : 2 ≤ k) (A : Family k) (hA : A.Nonempty)
    (sub : A ⊆ gkwPartitions 2 k {0,1,2} Set.univ) :
    0 < gkwF 2 (k+1) {1,2} ∧
    2*Real.log A.ncard - Real.log ({S | 0 < a A S}.ncard : ℝ) ≤
      Real.log (gkwF 2 (k+1) {1,2}) := by
  let D : Set ℕ := {1,2}
  have hD : D ⊆ Set.Icc 1 k := by
    intro i hi
    simp [D] at hi
    rcases hi with rfl | rfl <;> exact ⟨by omega,by omega⟩
  have path := glue_count (r := 1) (D := D) A sub
  have h := (weight_bound A hA (2^1) (by decide)).trans path
  change (A.ncard:ℝ)^(2^1:ℕ) / ({S | 0 < a A S}.ncard:ℝ)^(2^1-1:ℕ) ≤
    gkwF 2 (k+1) (insert 1 D) at h
  have eq : insert 1 D = D := by simp [D]
  rw [eq] at h
  norm_num at h
  have ac : 0 < (A.ncard:ℝ) := by exact_mod_cast (Set.ncard_pos (Set.toFinite A)).mpr hA
  let support := Finset.univ.filter fun S => 0 < a A S
  have support_pos : 0 < ({S | 0 < a A S}.ncard:ℝ) := by
    have eq : (↑support : Set (Set (V k))) = {S | 0 < a A S} := by ext S; simp [support]
    rw [← eq, Set.ncard_coe_finset]
    exact_mod_cast Finset.card_pos.mpr (exists_positive_fiber hA)
  have pos : 0 < (A.ncard:ℝ)^2 / ({S | 0 < a A S}.ncard:ℝ) :=
    div_pos (pow_pos ac _) support_pos
  refine ⟨pos.trans_le h,?_⟩
  have log_h := Real.log_le_log pos h
  rw [Real.log_div (pow_pos ac _).ne' support_pos.ne',Real.log_pow] at log_h
  simpa [D] using log_h

end CubeLower
