import LayerCount

namespace CubeLayers

open Set Finset
open scoped Classical

theorem exists_positive_fiber {k : ℕ} {A : Family k} (positive : A.Nonempty) :
    (Finset.univ.filter (fun S => 0 < a A S)).Nonempty := by
  obtain ⟨P, hp⟩ := positive
  have fp : (fiber A (singletonVerts P)).Nonempty := ⟨P,hp,rfl⟩
  exact ⟨singletonVerts P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    unfold a
    exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr fp)⟩⟩

theorem fiber_sum {k : ℕ} (A : Family k) :
    ∑ S : Set (V k), a A S = (A.ncard : ℝ) := by
  let C := (Set.toFinite A).toFinset
  have total := Finset.card_eq_sum_card_fiberwise (f := singletonVerts)
    (s := C) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have term (S : Set (V k)) : (C.filter (fun P => singletonVerts P = S)).card = (fiber A S).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp [C, fiber]
  simp_rw [term] at total
  rw [← Set.ncard_eq_toFinset_card] at total
  unfold a
  exact_mod_cast total.symm

theorem weight_bound {k : ℕ} (A : Family k) (positive : A.Nonempty) (m : ℕ)
    (mpos : 0 < m) :
    (A.ncard : ℝ)^m / ({S | 0 < a A S}.ncard : ℝ)^(m-1) ≤ ∑ S : Set (V k), a A S ^ m := by
  let U := Finset.univ.filter (fun S => 0 < a A S)
  let K : ℝ := U.card
  have Kpos : 0 < K := by
    change 0 < (U.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr (exists_positive_fiber positive)
  have cardK : ({S | 0 < a A S}.ncard : ℝ) = K := by
    have s : (↑U : Set (Set (V k))) = {S | 0 < a A S} := by ext S; simp [U]
    rw [← s, Set.ncard_coe_finset]
  rw [cardK]
  have total : ∑ S ∈ U, a A S = (A.ncard : ℝ) := by
    rw [← fiber_sum A]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ out
    have nonpos : ¬0 < a A S := fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have nonneg : 0 ≤ a A S := by unfold a; positivity
    linarith
  have weights : ∑ S ∈ U, K⁻¹ = 1 := by rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ Kpos.ne']
  have h := Real.pow_arith_mean_le_arith_mean_pow U (fun _ => K⁻¹) (a A)
    (fun _ _ => by positivity) weights (fun _ _ => by unfold a; positivity) m
  simp only [← Finset.mul_sum, total,mul_pow,inv_pow] at h
  rw [← div_eq_inv_mul, ← div_eq_inv_mul] at h
  have scaled : (A.ncard : ℝ)^m ≤ (∑ S ∈ U, a A S ^ m) / K * K^m :=
    (div_le_iff₀ (pow_pos Kpos _)).mp h
  have power : K^m = K * K^(m-1) := by
    calc
      K^m = K^((m-1)+1) := congrArg (fun n : ℕ => K^n) (by omega)
      _ = _ := pow_succ' _ _
  rw [power, ← mul_assoc, div_mul_cancel₀ _ Kpos.ne'] at scaled
  exact ((div_le_iff₀ (pow_pos Kpos _)).mpr scaled).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by unfold a; positivity))

end CubeLayers
