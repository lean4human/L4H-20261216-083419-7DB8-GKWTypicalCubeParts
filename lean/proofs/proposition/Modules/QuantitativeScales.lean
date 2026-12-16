import GoodPackingCount
import SizeConcentration

namespace SquarePacking

open Set Finset Filter Topology
open scoped Classical

theorem scale_bounds (d : ℕ) (hd : 2 ≤ d) (hlog : 1 ≤ Real.log (d:ℝ))
    (hρ : gkwRho d ≤ 1) :
    0 < (d:ℝ) ∧ 0 < gkwRho d ∧ 1 ≤ (d:ℝ)*gkwRho d ∧
      1 ≤ gkwN d*gkwRho d ∧ 1/(d:ℝ) ≤ gkwRho d := by
  obtain ⟨rpos,cube⟩ := rho_cube d hlog
  have dpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have n : (d:ℝ) ≤ gkwN d := by
    have k : d - 1 < 2^(d-1) := Nat.lt_two_pow_self
    unfold gkwN
    exact_mod_cast (show d ≤ 2^(d-1) by omega)
  have cubeLe : gkwRho d ^ 3 ≤ gkwRho d := by
    have p := pow_le_one₀ rpos.le hρ (n := 2)
    have b := mul_le_mul_of_nonneg_left p rpos.le
    rw [mul_one, ← pow_succ'] at b
    exact b
  have lower := mul_le_mul_of_nonneg_left cubeLe dpos.le
  rw [cube,mul_div_cancel₀ _ dpos.ne'] at lower
  have e := hlog.trans lower
  refine ⟨dpos,rpos,e,e.trans (mul_le_mul_of_nonneg_right n rpos.le),?_⟩
  apply (div_le_iff₀ dpos).mpr
  simpa only [mul_comm] using e

theorem ceil_ratio_bound (L q : ℕ) (hq : 0 < q) :
    (((L+q-1)/q:ℕ):ℝ) ≤ (L:ℝ)/(q:ℝ)+1 := by
  have h := Nat.div_mul_le_self (L+q-1) q
  have up : ((L+q-1)/q)*q ≤ L+q := h.trans (Nat.sub_le _ _)
  have up' : (((L+q-1)/q:ℕ):ℝ)*q ≤ (L:ℝ)+q := by exact_mod_cast up
  have pos : 0 < (q:ℝ) := by exact_mod_cast hq
  apply (le_div_iff₀ pos).2 at up'
  simpa [add_div,pos.ne'] using up'

theorem q_bounds (d : ℕ) (hd : 2 ≤ d) (ρ : ℝ) (hr : 0 ≤ ρ) (hρ : ρ ≤ 1) :
    let q := ⌈gkwP*(d:ℝ) + d*ρ⌉₊
    0 < q ∧ (d:ℝ)/2 ≤ q ∧ gkwP*d+d*ρ ≤ q ∧
      (q:ℝ) ≤ gkwP*d+d*ρ+1 ∧ (q:ℝ) ≤ 3*d := by
  let q := ⌈gkwP*(d:ℝ) + d*ρ⌉₊
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have h := gkwP_bounds
  have dlo := mul_le_mul_of_nonneg_right h.1 dp
  have dhi := mul_le_mul_of_nonneg_right h.2 dp
  have rhi := mul_le_mul_of_nonneg_left hρ dp
  have rn := mul_nonneg dp hr
  have lo : gkwP*(d:ℝ)+d*ρ ≤ (q:ℝ) := Nat.le_ceil _
  have hi : (q:ℝ) < gkwP*(d:ℝ)+d*ρ+1 := Nat.ceil_lt_add_one (by linarith)
  have p : 0 < (q:ℝ) := by linarith
  exact ⟨by exact_mod_cast p, by linarith,lo,hi.le,by linarith⟩

theorem residual_side_bounds {d : ℕ} (hd : 1 ≤ d) (B : Packing d) (valid : gkwPack ∅ B)
    (size : |(B.ncard:ℝ)-gkwAlpha*gkwN d| ≤ gkwN d*gkwRho d) :
    let b := 2^(d-1)-2*B.ncard
    (b:ℝ) ≤ gkwN d ∧ gkwP*gkwN d - 2*gkwN d*gkwRho d ≤ b := by
  let b := 2^(d-1)-2*B.ncard
  have cover := vacancy_total B valid hd
  have two : (2:ℝ)*B.ncard ≤ gkwN d := by
    have nn : 0 ≤ vacancyCount Finset.univ B := by
      rw [vacancies_as_card]
      positivity
    linarith
  have twoNat : 2*B.ncard ≤ 2^(d-1) := by
    unfold gkwN at two
    exact_mod_cast two
  change (b:ℝ) ≤ gkwN d ∧ gkwP*gkwN d - 2*gkwN d*gkwRho d ≤ b
  dsimp [b]
  rw [Nat.cast_sub twoNat]
  push_cast
  change gkwN d-2*B.ncard ≤ gkwN d ∧ gkwP*gkwN d-2*gkwN d*gkwRho d ≤ gkwN d-2*B.ncard
  constructor
  · have p : 0 ≤ (B.ncard:ℝ) := by positivity
    linarith
  · have h := (abs_le.mp size).2
    unfold gkwAlpha at h
    nlinarith only [h]

end SquarePacking
