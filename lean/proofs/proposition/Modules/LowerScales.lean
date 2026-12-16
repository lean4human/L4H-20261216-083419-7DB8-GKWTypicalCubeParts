import CompanionDefinitions

namespace CubeLower

open Filter Topology

noncomputable def radius (d : ℕ) : ℝ := (Real.log d / d)^(1/3:ℝ)

theorem log_next {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k+1:ℕ) - Real.log k ≤ (k:ℝ)⁻¹ := by
  push_cast
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hpos : 0 < 1+(k:ℝ)⁻¹ := by positivity
  have eq : (k:ℝ)+1 = (k:ℝ)*(1+(k:ℝ)⁻¹) := by field_simp
  rw [eq, Real.log_mul kp.ne' hpos.ne']
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem radius_cubic {d : ℕ} (hd : 0 < d) : radius d ^ 3 = Real.log d / d := by
  have h : 0 ≤ Real.log d / (d:ℝ) := by
    exact div_nonneg (Real.log_natCast_nonneg d) (by positivity)
  unfold radius
  rw [← Real.rpow_natCast,← Real.rpow_mul h]
  norm_num

theorem radius_between {k : ℕ} (hk : 2 ≤ k) (hlog : 1 ≤ Real.log k) :
    0 < radius k ∧ radius k ≤ 1 ∧ (k:ℝ)⁻¹ ≤ radius k := by
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have logp : 0 < Real.log k := by linarith
  have pos : 0 < radius k := Real.rpow_pos_of_pos (div_pos logp kpos) _
  have small : radius k ≤ 1 := by
    unfold radius
    apply Real.rpow_le_one (by positivity) _ (by norm_num)
    exact (div_le_one kpos).mpr (by linarith [Real.log_le_sub_one_of_pos kpos])
  have cube : radius k^3 ≤ radius k := by
    calc
      radius k^3 = radius k * radius k^2 := pow_succ' _ _
      _ ≤ radius k*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ pos.le small) pos.le
      _ = radius k := mul_one _
  have le : (k:ℝ)⁻¹ ≤ radius k^3 := by
    rw [radius_cubic (by omega),← one_div]
    exact div_le_div_of_nonneg_right hlog kpos.le
  exact ⟨pos,small,le.trans cube⟩

theorem radius_next {k : ℕ} (hk : 2 ≤ k) (hlog : 1 ≤ Real.log k) :
    radius k * Real.log k ≤
      2 * ((k+1:ℕ):ℝ)^(-(1/3:ℝ)) * (Real.log (k+1:ℕ))^(4/3:ℝ) := by
  let l := Real.log (k:ℝ)
  let L := Real.log (k+1:ℕ)
  let d : ℝ := ((k+1:ℕ):ℝ)
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have dp : 0 < d := by unfold d; positivity
  have lle : l ≤ L := Real.log_le_log kp (by exact_mod_cast Nat.le_succ k)
  have lpos : 0 < l := by dsimp [l]; linarith
  have Lpos : 0 < L := lpos.trans_le lle
  have dk : d ≤ 2*(k:ℝ) := by
    dsimp [d]
    push_cast
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ratio : l/(k:ℝ) ≤ (2*L)/d := by
    apply (div_le_div_iff₀ kp dp).2
    exact (mul_le_mul_of_nonneg_left dk lpos.le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right lle kp.le])
  have p := Real.rpow_le_rpow (by positivity : 0 ≤ l/(k:ℝ)) ratio (by norm_num : 0 ≤ (1/3:ℝ))
  have hp : radius k ≤ 2*(L^(1/3:ℝ)*d^(-(1/3:ℝ))) := by
    change (l/(k:ℝ))^(1/3:ℝ) ≤ _
    refine p.trans ?_
    rw [Real.div_rpow (by positivity) dp.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) Lpos.le,
      Real.rpow_neg dp.le,div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  change radius k*l ≤ 2*d^(-(1/3:ℝ))*L^(4/3:ℝ)
  calc
    _ ≤ (2*(L^(1/3:ℝ)*d^(-(1/3:ℝ))))*L :=
      mul_le_mul hp lle lpos.le (by positivity)
    _ = _ := by
      have hh : L^(1/3:ℝ)*L = L^(4/3:ℝ) := by
        rw [← Real.rpow_add_one Lpos.ne']
        congr 1
        norm_num
      calc
        _ = (2*d^(-(1/3:ℝ)))*(L^(1/3:ℝ)*L) := by ring
        _ = _ := by rw [hh]

end CubeLower
