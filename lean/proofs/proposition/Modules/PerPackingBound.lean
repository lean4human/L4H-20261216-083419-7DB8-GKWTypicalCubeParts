import QuantitativeScales
import DeficitBound
import NearPerfectBound

namespace SquarePacking

open Finset Set
open scoped Classical

noncomputable def qChoice (d : ℕ) : ℕ := ⌈gkwP*(d:ℝ)+d*gkwRho d⌉₊
noncomputable def defect (b q m : ℕ) : ℕ := (b*q-m+q-1)/q
noncomputable def singletonAllowance (C : ℝ) : ℝ := 7+8*C

noncomputable def goodMatchings (d : ℕ) (C : ℝ) (hd : 1 ≤ d) (B : ↥(goodPacks d C)) :=
  let b := 2^(d-1)-2*B.1.ncard
  let L := parityIndex B.1 0 b (residual_balanced B.1 (goodPacks_valid B.2) hd 0 (by decide))
  let R := parityIndex B.1 1 b (residual_balanced B.1 (goodPacks_valid B.2) hd 1 (by decide))
  let E := trimmedEdges B.1 L R ((d:ℝ)*gkwRho d)
  NearPerfect.near E (defect b (qChoice d) E.card)

theorem matching_bounds (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (C0 : 0 ≤ C)
    (hlog : 3 ≤ Real.log (d:ℝ)) (hr : gkwRho d ≤ 1) (B : ↥(goodPacks d C)) :
    let b := 2^(d-1)-2*B.1.ncard
    let L := parityIndex B.1 0 b (residual_balanced B.1 (goodPacks_valid B.2) (by omega) 0 (by decide))
    let R := parityIndex B.1 1 b (residual_balanced B.1 (goodPacks_valid B.2) (by omega) 1 (by decide))
    let E := trimmedEdges B.1 L R ((d:ℝ)*gkwRho d)
    ((defect b (qChoice d) E.card:ℕ):ℝ) ≤ singletonAllowance C*gkwN d*gkwRho d ∧
    Real.exp (gkwP*gkwN d*(Real.log (gkwP*d)-1) -
      (2+4*singletonAllowance C)*gkwN d*gkwRho d*Real.log d) ≤
      ((goodMatchings d C (by omega) B).card : ℝ) := by
  let b := 2^(d-1)-2*B.1.ncard
  let L := parityIndex B.1 0 b (residual_balanced B.1 (goodPacks_valid B.2) (by omega) 0 (by decide))
  let R := parityIndex B.1 1 b (residual_balanced B.1 (goodPacks_valid B.2) (by omega) 1 (by decide))
  let r := (d:ℝ)*gkwRho d
  let E := trimmedEdges B.1 L R r
  let q := qChoice d
  let a := defect b q E.card
  have l1 : 1 ≤ Real.log (d:ℝ) := by linarith
  obtain ⟨dp,rhop,r1,nrho1,_⟩ := scale_bounds d hd l1 hr
  have rnon : 0 ≤ r := mul_nonneg dp.le rhop.le
  obtain ⟨qpos,qd,qlo,qhi,qup⟩ := q_bounds d hd (gkwRho d) rhop.le hr
  change 0 < q at qpos
  change (d:ℝ)/2 ≤ (q:ℝ) at qd
  change gkwP*d+r ≤ (q:ℝ) at qlo
  change (q:ℝ) ≤ gkwP*d+r+1 at qhi
  change (q:ℝ) ≤ 3*d at qup
  have positiveQ : 0 < (q:ℝ) := by exact_mod_cast qpos
  obtain ⟨pack,size,degree⟩ := (Finset.mem_filter.mp B.2).2
  have degreeBound : badDegreeCount r B.1 ≤ C*gkwN d*gkwRho d := degree
  have degreeNonneg : 0 ≤ badDegreeCount r B.1 := Nat.cast_nonneg _
  have sides := residual_side_bounds (by omega) B.1 pack size
  change (b:ℝ) ≤ gkwN d ∧ _ at sides
  have nnon : 0 ≤ gkwN d := by unfold gkwN; positivity
  have deficit := trimmed_deficit B.1 L R r q rnon qlo qhi
  have bCost := mul_le_mul sides.1 (show 2*r+1 ≤ 3*r by linarith only [r1])
    (by linarith only [r1]) nnon
  have dCost := mul_le_mul degreeBound (show (q:ℝ)+d ≤ 4*d by linarith only [qup])
    (by positivity) (by positivity)
  have debt : ((b*q-E.card:ℕ):ℝ) ≤ (3+4*C)*(gkwN d*gkwRho d)*d := by
    change ((b*q-E.card:ℕ):ℝ) ≤ _ at deficit
    dsimp [r] at bCost dCost deficit
    linear_combination deficit + bCost + dCost
  have allowance : (a:ℝ) ≤ singletonAllowance C*gkwN d*gkwRho d := by
    have half := mul_le_mul_of_nonneg_left qd (show 0 ≤ 2*(3+4*C)*(gkwN d*gkwRho d) by positivity)
    have divLe : ((b*q-E.card:ℕ):ℝ)/(q:ℝ) ≤ 2*(3+4*C)*(gkwN d*gkwRho d) := by
      apply (div_le_iff₀ positiveQ).mpr
      calc
        _ ≤ _ := debt
        _ ≤ _ := by nlinarith only [half]
    have h := ceil_ratio_bound (b*q-E.card) q qpos
    change (a:ℝ) ≤ ((b*q-E.card:ℕ):ℝ)/(q:ℝ)+1 at h
    unfold singletonAllowance
    nlinarith only [h,divLe,nrho1]
  change (a:ℝ) ≤ _ ∧ _
  refine ⟨allowance,?_⟩
  have lowerCount := NearPerfect.nearBound b q qpos E
    (trimmed_row B.1 L R r q qlo) (trimmed_col B.1 L R r q qlo)
  have logPpos : 0 < gkwP := by linarith [gkwP_bounds.1]
  have pLo : (-1:ℝ) ≤ Real.log gkwP := by
    have lo := Real.log_le_log (by norm_num : (0:ℝ)<1/2) gkwP_bounds.1
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at lo
    linarith only [lo,Real.log_two_lt_d9]
  have pHi : Real.log gkwP ≤ 0 := by simpa using Real.log_le_log logPpos gkwP_bounds.2
  let h := Real.log (gkwP*d)-1
  have h0 : 0 ≤ h := by
    dsimp [h]
    rw [Real.log_mul logPpos.ne' dp.ne']
    linarith
  have hLe : h ≤ Real.log d := by
    dsimp [h]
    rw [Real.log_mul logPpos.ne' dp.ne']
    linarith
  have logQ : h ≤ Real.log (q:ℝ)-1 := by
    have b := Real.log_le_log (mul_pos logPpos dp) (show gkwP*d ≤ (q:ℝ) by linarith only [qlo,rnon])
    dsimp [h]
    linarith only [b]
  have logQup : 1+Real.log (q:ℝ) ≤ 4*Real.log d := by
    have k := Real.log_le_log positiveQ qup
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) dp.ne'] at k
    linarith only [k, Real.log_three_lt_d9,hlog]
  have part1 : gkwP*gkwN d*h - 2*gkwN d*gkwRho d*Real.log d ≤
      (b:ℝ)*(Real.log (q:ℝ)-1) := by
    have base := mul_le_mul_of_nonneg_right sides.2 h0
    have err := mul_le_mul_of_nonneg_left hLe (show 0 ≤ 2*gkwN d*gkwRho d by positivity)
    have q := mul_le_mul_of_nonneg_left logQ (show 0 ≤ (b:ℝ) by positivity)
    linear_combination base + err + q
  have part2 : (a:ℝ)*(1+Real.log (q:ℝ)) ≤
      4*singletonAllowance C*gkwN d*gkwRho d*Real.log d := by
    have cc : 0 ≤ singletonAllowance C*gkwN d*gkwRho d := by unfold singletonAllowance; positivity
    have t : 0 ≤ 1+Real.log (q:ℝ) := by
      have qq : 1 ≤ (q:ℝ) := by exact_mod_cast qpos
      linarith only [Real.log_nonneg qq]
    calc
      _ ≤ (singletonAllowance C*gkwN d*gkwRho d)*(4*Real.log d) :=
        mul_le_mul allowance logQup t cc
      _ = _ := by ring
  have neg : -(a:ℝ)*(1+Real.log q) = -((a:ℝ)*(1+Real.log q)) := by ring
  have expLeft : ((q:ℝ)/Real.exp 1)^b * Real.exp (-(a:ℝ)*(1+Real.log q)) =
      Real.exp ((b:ℝ)*(Real.log (q:ℝ)-1)-(a:ℝ)*(1+Real.log q)) := by
    rw [Real.exp_sub,
      show (b:ℝ)*(Real.log (q:ℝ)-1) = (b:ℝ)*Real.log (q:ℝ)-(b:ℝ)*1 by ring,
      Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log positiveQ,div_pow,neg,Real.exp_neg,div_eq_mul_inv]
    rfl
  change ((q:ℝ)/Real.exp 1)^b * Real.exp (-(a:ℝ)*(1+Real.log q)) ≤
      ((goodMatchings d C (by omega) B).card:ℝ) at lowerCount
  rw [expLeft] at lowerCount
  refine (Real.exp_le_exp.mpr ?_).trans lowerCount
  dsimp [h] at part1
  linear_combination part1 + part2

end SquarePacking
