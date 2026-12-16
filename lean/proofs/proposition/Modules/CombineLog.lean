import PerPackingBound

namespace SquarePacking

open Filter Set
open scoped Classical

theorem c_formula : 2*gkwC = (gkwP^2)⁻¹ := by
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have base : 0 < gkwP := by linarith [gkwP_bounds.1]
  have h : gkwP^2 = 2*(1-gkwP) := by unfold gkwP; nlinarith only [sq]
  unfold gkwC
  field_simp
  linear_combination -h

theorem choose_log (d : ℕ) (hd : 2 ≤ d) (tpos : 0 < gkwC) :
    2*Real.log d+2*Real.log gkwP-2/(d:ℝ) ≤ Real.log ((d.choose 2:ℝ)/gkwC) ∧
      Real.log ((d.choose 2:ℝ)/gkwC) ≤ 2*Real.log d := by
  have hp : 0 < gkwP := by linarith [gkwP_bounds.1]
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have dm : 0 < (d:ℝ)-1 := by linarith
  have choose : (d.choose 2:ℝ)*2 = (d:ℝ)*((d:ℝ)-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast (show d.choose 2 * 2 = d*(d-1) by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq d 1)
  have arg : ((d.choose 2:ℝ)/gkwC) = ((d:ℝ)*gkwP)^2 * (((d:ℝ)-1)/(d:ℝ)) := by
    have c := c_formula
    have c' : 2*gkwC*gkwP^2 = 1 := by rw [c,inv_mul_cancel₀ (pow_pos hp _).ne']
    field_simp
    linear_combination choose/2 - ((d:ℝ)*((d:ℝ)-1))/2*c'
  have part : 0 < ((d:ℝ)-1)/(d:ℝ) := div_pos dm dp
  have a : Real.log (((d:ℝ)-1)/(d:ℝ)) ≤ 0 := by
    have h := (div_le_one dp).mpr (by linarith : (d:ℝ)-1 ≤ d)
    simpa using Real.log_le_log part h
  have b : -2/(d:ℝ) ≤ Real.log (((d:ℝ)-1)/(d:ℝ)) := by
    have he := Real.log_le_sub_one_of_pos (div_pos dp dm)
    rw [← inv_div,Real.log_inv,inv_div] at he
    have err : (d:ℝ)/((d:ℝ)-1)-1 ≤ 2/(d:ℝ) := by
      have aux : (d:ℝ)/((d:ℝ)-1)-1 = 1/((d:ℝ)-1) := by field_simp; ring
      rw [aux,div_le_div_iff₀ dm dp]
      linarith
    nlinarith only [he,err, show -2/(d:ℝ) = -(2/(d:ℝ)) by ring]
  have lp : Real.log gkwP ≤ 0 := by simpa using Real.log_le_log hp gkwP_bounds.2
  rw [arg, Real.log_mul (pow_pos (mul_pos dp hp) 2).ne' part.ne',Real.log_pow,
    Real.log_mul dp.ne' hp.ne']
  push_cast
  constructor
  · nlinarith only [b, show -2/(d:ℝ) = -(2/(d:ℝ)) by ring]
  · linarith only [a,lp]

theorem loss_of_packing_log (d : ℕ) (hd : 2 ≤ d) (hlog : 3 ≤ Real.log (d:ℝ))
    (rho : gkwRho d ≤ 1) (tpos : 0 < gkwC) (K C : ℝ) (K0 : 0 ≤ K)
    (logBound : |Real.log (gkwI (d := d) ∅ gkwC) -
      gkwN d * (-2 * Real.log gkwP - (3/2)*(1-gkwP))| ≤ K*gkwN d*Real.log d/d)
    (countBound : Real.log (gkwI (d := d) ∅ gkwC) - Real.log 2 +
      (gkwAlpha*gkwN d-gkwN d*gkwRho d)*Real.log ((d.choose 2:ℝ)/gkwC) ≤
      Real.log (goodPacks d C).card) :
    gkwN d * (-2 * Real.log gkwP - (3/2)*(1-gkwP)) +
      gkwAlpha*gkwN d*(2*Real.log d+2*Real.log gkwP) -
      (K+4)*gkwN d*gkwRho d*Real.log d ≤ Real.log (goodPacks d C).card := by
  obtain ⟨dp,rp,_,nr,inv⟩ := scale_bounds d hd (by linarith) rho
  have Np : 0 ≤ gkwN d := by unfold gkwN; positivity
  have lp : 0 ≤ Real.log (d:ℝ) := by linarith
  have alphaLo : 0 ≤ gkwAlpha := by unfold gkwAlpha; linarith [gkwP_bounds.2]
  have alphaHi : gkwAlpha ≤ 1/2 := by unfold gkwAlpha; linarith [gkwP_bounds.1]
  obtain ⟨cLo,cHi⟩ := choose_log d hd tpos
  have main := mul_le_mul_of_nonneg_left cLo (mul_nonneg alphaLo Np)
  have high := mul_le_mul_of_nonneg_left cHi (mul_nonneg Np rp.le)
  have first := (abs_le.mp logBound).1
  have ratio := mul_le_mul_of_nonneg_left inv (show 0 ≤ K*gkwN d*Real.log d by positivity)
  have ratio' := mul_le_mul_of_nonneg_left inv Np
  have alpha := mul_le_mul_of_nonneg_right alphaHi (show 0 ≤ gkwN d*(2/(d:ℝ)) by positivity)
  have alpha' : gkwAlpha*gkwN d*(2/(d:ℝ)) ≤ gkwN d*gkwRho d := by
    have h : (1/2:ℝ)*(gkwN d*(2/(d:ℝ))) = gkwN d*(1/(d:ℝ)) := by ring
    linarith only [alpha,ratio',h]
  have width := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log (d:ℝ) by linarith) (mul_nonneg Np rp.le)
  have unit := le_trans nr (show gkwN d*gkwRho d ≤ gkwN d*gkwRho d*Real.log d by simpa using width)
  nlinarith only [main,high,first,ratio,alpha',width,unit,Real.log_two_lt_d9,countBound,
    show K*gkwN d*Real.log d/d = K*gkwN d*Real.log d*(1/(d:ℝ)) by ring,
    show gkwAlpha*gkwN d*(2*Real.log d+2*Real.log gkwP-2/(d:ℝ)) =
      gkwAlpha*gkwN d*(2*Real.log d+2*Real.log gkwP) - gkwAlpha*gkwN d*(2/(d:ℝ)) by ring]

end SquarePacking
