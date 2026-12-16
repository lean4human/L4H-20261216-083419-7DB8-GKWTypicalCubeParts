import DegreeConcentration

namespace SquarePacking

open Finset Set Filter Topology
open scoped Classical

variable {d : ℕ}

theorem rho_tendsto_zero : Tendsto gkwRho atTop (𝓝 0) := by
  have log := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have raised := (Real.continuous_rpow_const (q := (1/3:ℝ))).continuousAt.tendsto.comp log
  change Tendsto (fun d : ℕ => (Real.log (d:ℝ) / (d:ℝ))^((1/3):ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def, id_eq, Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using raised

theorem rho_cube (d : ℕ) (h : 1 ≤ Real.log (d:ℝ)) :
    0 < gkwRho d ∧ gkwRho d ^ 3 = Real.log (d:ℝ) / d := by
  have dpos : 0 < (d:ℝ) := by
    have hn : d ≠ 0 := by intro e; simp [e] at h; linarith
    exact_mod_cast Nat.pos_of_ne_zero hn
  have pos : 0 < Real.log (d:ℝ) / d := div_pos (by linarith) dpos
  refine ⟨Real.rpow_pos_of_pos pos _,?_⟩
  unfold gkwRho
  rw [← Real.rpow_natCast, ← Real.rpow_mul pos.le, show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,
    Real.rpow_one]

theorem moment_rho (m K ρ : ℝ) (hm : 0 ≤ m) (lower : 1 ≤ m * ρ^3) :
    m + 4*(K*ρ^3)*m^2 ≤ (1+4*K)*ρ*(m*ρ)^2 := by
  have e := mul_le_mul_of_nonneg_left lower hm
  nlinarith only [e]

theorem size_bad_probability (hd : 2 ≤ d) (t ε ρ K : ℝ) (ht : 0 ≤ t)
    (hp : gkwP ∈ Set.Icc 0 1) (rho : 0 < ρ) (eps : 0 ≤ ε)
    (e : ε = K*ρ^3) (geom : 1 ≤ (d:ℝ)*ρ^3)
    (joint : ∀ U : Set (V d), U.ncard ≤ 3 → |expect t (jointInd U)-gkwP^U.ncard| ≤ ε) :
    expect (d := d) t (fun B => indicator
      (gkwN d*ρ < |(B.ncard:ℝ)-gkwAlpha*gkwN d|)) ≤ (1+4*K)*ρ := by
  let m := 2*gkwN d
  have mp : 0 < m := by dsimp [m]; unfold gkwN; positivity
  have n : (d:ℝ) ≤ gkwN d := by
    have k : d - 1 < 2^(d-1) := Nat.lt_two_pow_self
    unfold gkwN
    exact_mod_cast (show d ≤ 2^(d-1) by omega)
  have dm : (d:ℝ) ≤ m := by linarith only [n,mp]
  have ge : 1 ≤ m*ρ^3 := geom.trans (mul_le_mul_of_nonneg_right dm (pow_nonneg rho.le _))
  have mom := second_moment t gkwP ε ht hp eps joint ∅ (by simp) Finset.univ (by simp)
  simp only [joint_empty,one_mul] at mom
  rw [population_card (d := d) (by omega)] at mom
  change expect t (fun B => (vacancyCount Finset.univ B-m*gkwP)^2) ≤ m+4*ε*m^2 at mom
  have point (B : Packing d) (hB : B ∈ packs ∅) :
      (m*ρ)^2 * indicator (gkwN d*ρ < |(B.ncard:ℝ)-gkwAlpha*gkwN d|) ≤
        (vacancyCount Finset.univ B-m*gkwP)^2 := by
    have identity : vacancyCount Finset.univ B - m*gkwP = -4*((B.ncard:ℝ)-gkwAlpha*gkwN d) := by
      rw [vacancy_total B (mem_packs.mp hB) (by omega)]
      dsimp [m]
      unfold gkwAlpha
      ring
    by_cases bad : gkwN d*ρ < |(B.ncard:ℝ)-gkwAlpha*gkwN d|
    · rw [indicator,ite_eq_left bad,mul_one, ← sq_abs (vacancyCount Finset.univ B-m*gkwP)]
      apply pow_le_pow_left₀ (mul_nonneg mp.le rho.le)
      rw [identity,abs_mul,show |(-4:ℝ)| = 4 by norm_num]
      have width : 0 ≤ gkwN d*ρ := by unfold gkwN; positivity
      dsimp [m]
      nlinarith only [bad,width]
    · rw [indicator,ite_eq_right bad,mul_zero]
      positivity
  have integrated := expect_mono t ht point
  rw [expect_scale] at integrated
  have hfinal := integrated.trans (mom.trans (e ▸ moment_rho m K ρ mp.le ge))
  exact le_of_mul_le_mul_left (hfinal.trans_eq (mul_comm _ _)) (sq_pos_of_pos (mul_pos mp rho))

end SquarePacking
