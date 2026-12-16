import VacancyContraction

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

theorem step_nonneg (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ step s x := by
  unfold step
  positivity

theorem step_parameter (s t x : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : x ∈ Set.Icc 0 1) : step s x ≤ step t x + (t-s) := by
  have tx : 0 ≤ t := hs.trans hst
  have xp : 0 ≤ x^3 := pow_nonneg hx.1 _
  have xle : x^3 ≤ 1 := by simpa using pow_le_pow_left₀ hx.1 hx.2 3
  have sp : 0 < 1+s*x^3 := by positivity
  have tp : 0 < 1+t*x^3 := by positivity
  have pair : 1 ≤ (1+s*x^3)*(1+t*x^3) := by
    have s0 : 0 ≤ s*x^3 := mul_nonneg hs xp
    have t0 : 0 ≤ t*x^3 := mul_nonneg tx xp
    calc
      1 = (1:ℝ)*1 := by ring
      _ ≤ (1+s*x^3)*(1+t*x^3) := mul_le_mul (by linarith) (by linarith) (by norm_num) sp.le
  have diff : step s x - step t x = ((t-s)*x^3) / ((1+s*x^3)*(1+t*x^3)) := by
    unfold step
    field_simp
    ring
  have hdiff : step s x - step t x ≤ t-s := calc
    _ = _ := diff
    _ ≤ (t-s)*x^3 := (div_le_iff₀ (mul_pos sp tp)).mpr <| le_mul_of_one_le_right
        (mul_nonneg (sub_nonneg.mpr hst) xp) pair
    _ ≤ t-s := by
      simpa using mul_le_mul_of_nonneg_left xle (sub_nonneg.mpr hst)
  linarith only [hdiff]

theorem bounds_from_products (weights : Finset (Set (V d))) (P : ℝ)
    (value : Set (V d) → Fin 3 → ℝ)
    (z t s p e : ℝ) (hz : 0 ≤ z) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hp : p ∈ Set.Icc 0 1) (fixed : step t p = p) (he : 0 ≤ e)
    (scaled : z * weights.card = s)
    (formula : P⁻¹ = 1 + z * ∑ F ∈ weights, ∏ j : Fin 3, value F j)
    (bounds : ∀ F ∈ weights, ∀ j, value F j ∈ Set.Icc 0 1 ∧ |value F j-p| ≤ e) :
    |P-p| ≤ (9/10 : ℝ)*e+(t-s) := by
  let low := max 0 (p-e)
  let high := min 1 (p+e)
  have lowInt : low ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,
    max_le (by norm_num) (by linarith [hp.2])⟩
  have highInt : high ∈ Set.Icc (0:ℝ) 1 := ⟨le_min (by norm_num) (by linarith [hp.1]),
    min_le_left _ _⟩
  have lp : low ≤ p := max_le hp.1 (by linarith)
  have ph : p ≤ high := le_min hp.2 (by linarith)
  have hlow : |low-p| ≤ e := by
    rw [abs_of_nonpos (sub_nonpos.mpr lp)]
    linarith only [le_max_right 0 (p-e)]
  have hhigh : |high-p| ≤ e := by
    rw [abs_of_nonneg (sub_nonneg.mpr ph)]
    linarith only [min_le_right 1 (p+e)]
  have lowVal (F) (hF : F ∈ weights) (j : Fin 3) : low ≤ value F j := by
    obtain ⟨h,err⟩ := bounds F hF j
    exact max_le h.1 (by linarith only [(abs_le.mp err).1])
  have highVal (F) (hF : F ∈ weights) (j : Fin 3) : value F j ≤ high := by
    obtain ⟨h,err⟩ := bounds F hF j
    exact le_min h.2 (by linarith only [(abs_le.mp err).2])
  have prodLo (F) (hF : F ∈ weights) : low^3 ≤ ∏ j : Fin 3, value F j := by
    rw [Fin.prod_univ_three, pow_succ, pow_two]
    exact mul_le_mul
      (mul_le_mul (lowVal F hF 0) (lowVal F hF 1) lowInt.1 (bounds F hF 0).1.1)
      (lowVal F hF 2) lowInt.1 (mul_nonneg (bounds F hF 0).1.1 (bounds F hF 1).1.1)
  have prodHi (F) (hF : F ∈ weights) : (∏ j : Fin 3, value F j) ≤ high^3 := by
    rw [Fin.prod_univ_three, pow_succ, pow_two]
    exact mul_le_mul
      (mul_le_mul (highVal F hF 0) (highVal F hF 1) (bounds F hF 1).1.1 highInt.1)
      (highVal F hF 2) (bounds F hF 2).1.1 (mul_nonneg highInt.1 highInt.1)
  have totalLo : s*low^3 ≤ z * ∑ F ∈ weights, ∏ j : Fin 3, value F j := by
    rw [← scaled, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum prodLo) hz
  have totalHi : z * (∑ F ∈ weights, ∏ j : Fin 3, value F j) ≤ s*high^3 := by
    rw [← scaled, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum prodHi) hz
  have widen : s*high^3 ≤ t*high^3 := mul_le_mul_of_nonneg_right hst (pow_nonneg highInt.1 _)
  have pinv : 0 < P⁻¹ := by
    rw [formula]
    have nonneg : 0 ≤ s*low^3 := by have := lowInt.1; positivity
    linarith only [nonneg,totalLo]
  have atP : step t high ≤ P ∧ P ≤ step s low := by
    constructor
    · unfold step
      rw [← inv_inv P]
      exact inv_anti₀ pinv (by rw [formula]; linarith only [totalHi,widen])
    · unfold step
      rw [← inv_inv P]
      have pos : 0 < 1+s*low^3 := by have := lowInt.1; positivity
      exact inv_anti₀ pos (by rw [formula]; linarith only [totalLo])
  have loError := step_contraction t high p ⟨hs.trans hst,ht⟩ highInt hp
  have hiError := step_contraction t low p ⟨hs.trans hst,ht⟩ lowInt hp
  have boundHi := step_parameter s t low hs hst lowInt
  rw [fixed] at loError hiError
  have helo := (abs_le.mp loError).1
  have hehi := (abs_le.mp hiError).2
  exact abs_le.mpr ⟨by nlinarith only [helo,hhigh,atP.1,sub_nonneg.mpr hst],
    by nlinarith only [hehi,hlow,atP.2,boundHi]⟩

end SquarePacking
