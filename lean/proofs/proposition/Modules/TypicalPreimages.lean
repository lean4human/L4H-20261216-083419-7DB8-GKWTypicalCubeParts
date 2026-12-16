import TypicalCoverage

namespace CubeTypical

open CubePartitions Set Finset Filter Topology
open scoped Classical BigOperators

noncomputable def preimageRatio (K : ℝ) (d : ℕ) : ℝ :=
  K*(d:ℝ)^(-(1/4:ℝ))*(Real.log 2+2*Real.log d)+(d:ℝ)^(-(1:ℝ))

theorem preimage_ratio_zero {K : ℝ} :
    Tendsto (preimageRatio K) atTop (𝓝 0) := by
  have prod : Tendsto (fun d : ℕ => (d:ℝ)^(-(1/4:ℝ))*Real.log (d:ℝ)) atTop (𝓝 0) := by
    have upper := (rpow_zero (show (0:ℝ) < 1/8 by norm_num)).const_mul 8
    rw [mul_zero] at upper
    apply squeeze_zero' ?_ ?_ upper
    · filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with d hd
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hd))
    · filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with d hd
      have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
      have h : Real.log (d:ℝ) ≤ 8*(d:ℝ)^(1/8:ℝ) := by
        linarith only [Real.log_natCast_le_rpow_div d (show (0:ℝ) < 1/8 by norm_num)]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      rw [← mul_left_comm,← Real.rpow_add dp]
      norm_num
  have u := (rpow_zero (show (0:ℝ) < 1/4 by norm_num)).const_mul (K*Real.log 2)
  have v := prod.const_mul (2*K)
  have z := rpow_zero (show (0:ℝ) < 1 by norm_num)
  have both := (u.add v).add z
  simp only [mul_zero,add_zero] at both
  refine both.congr' (Eventually.of_forall fun d => ?_)
  unfold preimageRatio
  ring

theorem preimages_tilt {d : ℕ} (hd : 1 ≤ d) {K : ℝ} :
    (∑ T ∈ (Finset.range ⌈K*gkwN d*(d:ℝ)^(-(1/4:ℝ))⌉₊).filter (· ≤ 2^(d-1)),
      ((2^(d-1)).choose T:ℝ) * ((2:ℝ)^T * (d:ℝ)^(3*T/4:ℕ))) ≤
        Real.exp (gkwN d*preimageRatio K d) := by
  let n : ℕ := 2^(d-1)
  let x := K*gkwN d*(d:ℝ)^(-(1/4:ℝ))
  let S := (Finset.range ⌈x⌉₊).filter (· ≤ n)
  let A := Real.log 2+2*Real.log d
  let w := (d:ℝ)^(-(1:ℝ))
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := zero_lt_one.trans_le d1
  have w0 : 0 ≤ w := by unfold w; positivity
  have A0 : 0 ≤ A := by
    unfold A
    exact add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg (by norm_num) (Real.log_nonneg d1))
  have n_eq : (n:ℝ) = gkwN d := by unfold n gkwN; push_cast; rfl
  have sum : (∑ t ∈ Finset.range (n+1), (n.choose t:ℝ)*w^t) = (1+w)^n := by
    rw [add_comm 1 w,add_pow]
    apply Finset.sum_congr rfl
    intro t _
    rw [one_pow,mul_one,mul_comm]
  have f : (∑ T ∈ S, (n.choose T:ℝ)*((2:ℝ)^T*(d:ℝ)^(3*T/4:ℕ))) ≤
      Real.exp (x*A)*(1+w)^n := by
    rw [← sum,Finset.mul_sum]
    calc
      _ ≤ ∑ T ∈ S, Real.exp (x*A)*((n.choose T:ℝ)*w^T) := by
        apply Finset.sum_le_sum
        intro T hT
        have t_le : (T:ℝ) ≤ x := (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hT).1)).le
        have exp : (2:ℝ)^T*(d:ℝ)^(3*T/4:ℕ) ≤ Real.exp ((T:ℝ)*A)*w^T := by
          have hnat : 3*T/4 ≤ T := by omega
          have hpow := pow_le_pow_right₀ d1 hnat
          refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
          unfold A w
          rw [Real.rpow_def_of_pos dp,← Real.exp_nat_mul,← Real.exp_add,
            ← Real.exp_log (show (0:ℝ)<(2:ℝ)^T by positivity),
            ← Real.exp_log (pow_pos dp T),Real.log_pow,Real.log_pow,← Real.exp_add]
          congr 1
          ring
        have e := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right t_le A0)) (pow_nonneg w0 T)
        exact (mul_le_mul_of_nonneg_left (exp.trans e) (Nat.cast_nonneg _)).trans_eq (by ring)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2))
        (fun t _ _ => by positivity)
  refine f.trans ?_
  have p1 : 0 < 1+w := by positivity
  rw [← Real.exp_log (pow_pos p1 n),Real.log_pow,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have log : Real.log (1+w) ≤ w := by linarith [Real.log_le_sub_one_of_pos p1]
  have h := mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (α := ℝ) n)
  rw [n_eq] at h ⊢
  unfold preimageRatio
  dsimp [x,A]
  change _ ≤ gkwN d*(K*(d:ℝ)^(-(1/4:ℝ))*(Real.log 2+2*Real.log d)+w)
  linarith only [h]

end CubeTypical
