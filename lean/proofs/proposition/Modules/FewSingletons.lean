import CompanionDefinitions
import CombineLog
import ResidualDegreeBound
import PartitionLogBound
import GoodPackingMass
import MatchingFamily

open Filter Topology
open scoped Classical

theorem few_singletons :
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ d : ℕ in atTop,
    ∃ A ⊆ gkwPartitions 2 d {0,1,2} Set.univ, A.Nonempty ∧
      (∀ P ∈ A, ∀ j : ℕ, j < 2 →
        ({v : GKWPoint 2 d | {v} ∈ P ∧ gkwSide v = j}.ncard : ℝ) ≤ C * gkwN d * gkwRho d) ∧
      gkwN d * (Real.log d - 1 + gkwGamma) - K * gkwN d * gkwRho d * Real.log d ≤
        Real.log A.ncard := by
  obtain ⟨C,hC,deg⟩ := SquarePacking.residual_degree_bound
  obtain ⟨K,hK,logBound⟩ := SquarePacking.partition_log_bound
  let J := SquarePacking.singletonAllowance C
  refine ⟨J,K+6+4*J,?_,?_,?_⟩
  · unfold J SquarePacking.singletonAllowance
    positivity
  · unfold J SquarePacking.singletonAllowance
    positivity
  have large : ∀ᶠ d : ℕ in atTop, 3 ≤ Real.log d :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 3)
  have small : ∀ᶠ d : ℕ in atTop, gkwRho d ≤ 1 :=
    SquarePacking.rho_tendsto_zero.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [Filter.eventually_ge_atTop (3:ℕ),large,small,deg,logBound] with d hd hlog hr deg logBound
  have ppos : 0 < gkwP := by linarith [SquarePacking.gkwP_bounds.1]
  have tpos : 0 < gkwC := by
    have h := SquarePacking.c_formula
    have p : 0 < (gkwP^2)⁻¹ := inv_pos.mpr (pow_pos ppos 2)
    linarith
  have dpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have qpos : 0 < (d.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ d)
  have one : (1:ℝ) ≤ (d.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ d)
  have aPos : 0 < SquarePacking.activity d gkwC := div_pos tpos qpos
  have aLe : SquarePacking.activity d gkwC ≤ 1 :=
    (div_le_one qpos).mpr (SquarePacking.activity_cap.trans one)
  have half := SquarePacking.good_packing_mass C tpos deg
  obtain ⟨packPos,packLog⟩ := SquarePacking.packing_log_lower gkwC C tpos aPos aLe half
  have lowerPack := SquarePacking.loss_of_packing_log d (by omega) hlog hr tpos K C hK.le logBound packLog
  obtain ⟨A,sub,smallS,cnt⟩ := SquarePacking.matching_family d (by omega) C hC.le hlog hr
  have pA : 0 < (A.ncard:ℝ) := lt_of_lt_of_le (mul_pos packPos (Real.exp_pos _)) cnt
  refine ⟨A,sub,(Set.ncard_pos (Set.toFinite A)).mp (by exact_mod_cast pA),smallS,?_⟩
  have logCount := Real.log_le_log (mul_pos packPos (Real.exp_pos _)) cnt
  rw [Real.log_mul packPos.ne' (Real.exp_ne_zero _),Real.log_exp] at logCount
  rw [Real.log_mul ppos.ne' dpos.ne'] at logCount
  unfold gkwGamma
  unfold gkwAlpha at lowerPack ⊢
  linear_combination lowerPack + logCount
