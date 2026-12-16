import TiltedBinomial
import TailScales
import CoverageTotal
import SubsetBound
import CompleteLower

namespace CubeTail

open Filter Topology Set Finset CubePartitions
open scoped Classical BigOperators

theorem coverage_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      let x := gkwN d*(d:ℝ)^(-(1/4:ℝ))
      (∑ T ∈ Finset.Icc ⌈K*x⌉₊ (2^(d-1)), gkwFT d T) / gkwF 2 d Set.univ ≤
        Real.exp (-c*x) := by
  obtain ⟨L,hL,lower⟩ := CubeLower.from_few_singletons
  obtain ⟨U,hU,upper⟩ := large_bound_from_subset vertex_subset_bound
  let B := 2 * Real.exp (1-gkwGamma)
  let S := (24:ℝ)^(4/3:ℝ)
  let K := (U+L*S+2*B+1)/Real.log 2
  have Bp : 0 < B := by unfold B; positivity
  have Sp : 0 < S := by unfold S; positivity
  have log2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have Kp : 0 < K := by unfold K; positivity
  have K_eq : K*Real.log 2 = U+L*S+2*B+1 :=
    div_mul_cancel₀ _ log2.ne'
  refine ⟨K,1,Kp,by norm_num,?_⟩
  filter_upwards [lower,upper,Filter.eventually_ge_atTop (1:ℕ)] with d lo hi hd
  let n : ℕ := 2^(d-1)
  let a := gkwN d*(Real.log d-1+gkwGamma)
  let e := (d:ℝ)^(-(1/3:ℝ))
  let r := (d:ℝ)^(-(1/4:ℝ))
  let x := gkwN d*r
  let w := B*r
  let m : ℕ := ⌈K*x⌉₊
  let err := L*gkwN d*e*(Real.log d)^(4/3:ℝ)
  let v := U*gkwN d*e
  let q := Real.exp (a+v)
  let f := gkwF 2 d Set.univ
  change (∑ T ∈ Finset.Icc m n,gkwFT d T) / f ≤ Real.exp (-(1:ℝ)*x)
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have np : 0 < gkwN d := by unfold gkwN; positivity
  have rn : 0 ≤ r := by unfold r; positivity
  have wp : 0 ≤ w := mul_nonneg Bp.le rn
  have n_eq : (n:ℝ) = gkwN d := by unfold n gkwN; push_cast; rfl
  have sub := f_partition_mono (d := d) (Set.subset_univ ({1,2} : Set ℕ))
  have fp : 0 < f := lo.1.trans_le sub
  have flo : Real.exp (a-err) ≤ f :=
    ((Real.le_log_iff_exp_le lo.1).mp lo.2).trans sub
  have term (T : ℕ) (hT : T ∈ Finset.Icc m n) :
      gkwFT d T ≤ q*((n.choose T:ℝ)*w^T) :=
    (hi T (Finset.mem_Icc.mp hT).2).trans_eq (mul_assoc _ _ _)
  have sum_bd : (∑ T ∈ Finset.Icc m n,gkwFT d T) ≤
      Real.exp (a+v+(2*(n:ℝ)*w-(m:ℝ)*Real.log 2)) := by
    calc
      _ ≤ ∑ T ∈ Finset.Icc m n,q*((n.choose T:ℝ)*w^T) :=
        Finset.sum_le_sum term
      _ = q*(∑ T ∈ Finset.Icc m n,(n.choose T:ℝ)*w^T) :=
        (Finset.mul_sum ..).symm
      _ ≤ q*Real.exp (2*(n:ℝ)*w-(m:ℝ)*Real.log 2) :=
        mul_le_mul_of_nonneg_left (tilted_binomial n m w wp) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have small : e ≤ r :=
    Real.rpow_le_rpow_of_exponent_le d1 (by norm_num)
  have v_bd : v ≤ U*x := by
    unfold v x
    exact (mul_le_mul_of_nonneg_left small (mul_nonneg hU.le np.le)).trans_eq
      (mul_assoc _ _ _)
  have err_bd : err ≤ L*S*x := by
    have scale := log_scale d1
    change e*(Real.log d)^(4/3:ℝ) ≤ S*r at scale
    have h := mul_le_mul_of_nonneg_left scale (mul_nonneg hL.le np.le)
    dsimp [err,x]
    linarith only [h]
  have threshold := mul_le_mul_of_nonneg_right (Nat.le_ceil (K*x)) log2.le
  change K*x*Real.log 2 ≤ (m:ℝ)*Real.log 2 at threshold
  have threshold' : (U+L*S+2*B+1)*x ≤ (m:ℝ)*Real.log 2 := by
    calc
      _ = K*x*Real.log 2 := by rw [← K_eq]; ring
      _ ≤ _ := threshold
  have nw : 2*(n:ℝ)*w = 2*B*x := by rw [n_eq]; dsimp [w,x]; ring
  have exponents : a+v+(2*(n:ℝ)*w-(m:ℝ)*Real.log 2) ≤ a-err+(-(1:ℝ)*x) := by
    rw [nw]
    linarith only [v_bd,err_bd,threshold']
  apply (div_le_iff₀ fp).mpr
  calc
    (∑ T ∈ Finset.Icc m n,gkwFT d T) ≤ Real.exp (a-err+(-(1:ℝ)*x)) :=
      sum_bd.trans (Real.exp_le_exp.mpr exponents)
    _ = Real.exp (-(1:ℝ)*x)*Real.exp (a-err) := by
      rw [Real.exp_add,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left flo (Real.exp_pos _).le

end CubeTail
