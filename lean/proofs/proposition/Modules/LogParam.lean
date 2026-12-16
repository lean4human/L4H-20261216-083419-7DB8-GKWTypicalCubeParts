import UniformVacancy
import SquareIncidence

namespace SquarePacking

open Set Filter Finset
open scoped Classical

variable {d : ℕ}

noncomputable def param (x : ℝ) : ℝ := (1-x)/x^4

noncomputable def primitive (x : ℝ) : ℝ := -2 * Real.log x - (3/2)*(1-x)

theorem gkwP_bounds : (1/2:ℝ) ≤ gkwP ∧ gkwP ≤ 1 := by
  have hs := Real.sqrt_nonneg 3
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold gkwP
  constructor <;> nlinarith

theorem param_range (x : ℝ) (hx : x ∈ Set.Icc gkwP 1) : param x ∈ Set.Icc 0 gkwC := by
  have p := gkwP_bounds
  have xpos : 0 < x := by linarith [hx.1,p.1]
  have ppos : 0 < gkwP := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hx.2) (pow_nonneg xpos.le _),?_⟩
  unfold param gkwC
  exact div_le_div₀ (sub_nonneg.mpr p.2) (by linarith [hx.1])
    (pow_pos ppos _) (pow_le_pow_left₀ ppos.le hx.1 _)

theorem param_root (x : ℝ) (hx : 0 < x) : x + param x*x^4 = 1 := by
  unfold param
  rw [div_mul_cancel₀ _ (pow_pos hx 4).ne']
  ring

theorem root_unique (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x+t*x^4 = 1) (ey : y+t*y^4 = 1) : x = y := by
  have ordered (a b : ℝ) (ha : 0 ≤ a) (ab : a < b) : a+t*a^4 < b+t*b^4 :=
    add_lt_add_of_lt_of_le ab (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ab.le _) ht)
  rcases lt_trichotomy x y with h | h | h
  · have contra := ordered x y hx h
    linarith only [contra, ex, ey]
  · exact h
  · have contra := ordered y x hy h
    linarith only [contra, ex, ey]

theorem param_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt param ((3*x-4)/x^5) x := by
  have base := ((hasDerivAt_id x).const_sub (1:ℝ)).div
    ((hasDerivAt_id x).fun_pow 4) (pow_pos hx 4).ne'
  convert base using 1
  · rfl
  · norm_num [id]
    field_simp
    ring

theorem primitive_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt primitive ((3/2:ℝ)-2/x) x := by
  have h := (((hasDerivAt_id x).log hx.ne').const_mul (-2:ℝ)).sub
    (((hasDerivAt_id x).const_sub (1:ℝ)).const_mul (3/2:ℝ))
  convert h using 1
  · rfl
  · simp only [id]
    ring

theorem param_deriv_bound (x : ℝ) (hx : x ∈ Set.Icc gkwP 1) :
    |(3*x-4)/x^5| ≤ 128 := by
  have half : (1/2:ℝ) ≤ x := gkwP_bounds.1.trans hx.1
  have xpos : 0 < x := by linarith
  have nonpos : 3*x-4 ≤ 0 := by linarith [hx.2]
  have lower : (1/32:ℝ) ≤ x^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (1/2)) half 5
    calc
      (1/32:ℝ) = (1/2:ℝ)^5 := by norm_num
      _ ≤ _ := h
  rw [abs_div,abs_of_nonpos nonpos,abs_of_pos (pow_pos xpos _),div_le_iff₀ (pow_pos xpos _)]
  linarith

end SquarePacking
