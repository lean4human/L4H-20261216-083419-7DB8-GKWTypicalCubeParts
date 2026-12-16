import CompanionDefinitions
import UniformExponent

open Filter Topology
open scoped Classical

theorem square_count_bound :
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (A : Set (GKWPoint 2 d)) (b s : ℕ), gkwBalanced A b → 2*d ≤ b → 2*s ≤ b →
      let m := ({P ∈ gkwPartitions 2 d {1,2} A | gkwCount P 2 = s}.ncard : ℝ)
      let e := C * ((b : ℝ)*(d : ℝ)^(-(1/3:ℝ)) + Real.log b)
      m ≤ Real.exp (b*(Real.log d - 1 + gkwPsi q ((s:ℝ)/b)) + e) ∧
      m ≤ Real.exp (b*(Real.log d - 1 + gkwGamma) - ((s:ℝ)-gkwAlpha*b)^2/b + e) := by
  intro q hq
  obtain ⟨C,hC,hqBound⟩ := SquareCount.uniform_exponent q hq
  obtain ⟨D,hD,hpBound⟩ := SquareCount.uniform_exponent gkwP SquareCount.binary_parameter.1
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hqBound,hpBound,Filter.eventually_ge_atTop (1:ℕ)] with d hqD hpD hd A b s bal hbd hbs
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have br : 0 ≤ (b:ℝ)*(d:ℝ)^(-(1/3:ℝ)) + Real.log b :=
    add_nonneg (by positivity) (Real.log_nonneg b1)
  have x0 : 0 ≤ (s:ℝ)/b := by positivity
  have x1 : (s:ℝ)/b ≤ 1/2 := by
    apply (div_le_iff₀ bp).2
    have h : 2*(s:ℝ) ≤ b := by exact_mod_cast hbs
    linarith
  have cut := mul_le_mul_of_nonneg_left (SquareCount.psi_max x0 x1) bp.le
  have loss : (b:ℝ)*((s:ℝ)/b-gkwAlpha)^2 = ((s:ℝ)-gkwAlpha*b)^2/b := by
    field_simp
  have eC := mul_le_mul_of_nonneg_right (show C ≤ C+D by linarith) br
  have eD := mul_le_mul_of_nonneg_right (show D ≤ C+D by linarith) br
  constructor
  · refine (hqD A b s bal hbd hbs).trans (Real.exp_le_exp.mpr ?_)
    unfold SquareCount.exponent
    linarith only [eC]
  · refine (hpD A b s bal hbd hbs).trans (Real.exp_le_exp.mpr ?_)
    unfold SquareCount.exponent
    nlinarith only [cut,loss,eD]
