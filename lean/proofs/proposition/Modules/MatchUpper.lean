import LabelTransfer
import UniformFour

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

theorem matching_upper {d b : ℕ} {A : Set (V d)} (bal : gkwBalanced A b)
    (q : ℝ) (hq : 0 < q) (hd : 0 < d) (hbd : d ≤ b)
    (large : 2*(13+6*q) ≤ d) :
    let k := ⌊q*b⌋₊
    let K := (b:ℝ)*(d:ℝ)^2*(1+q/2)
    ((perfectLabels k A).card:ℝ) ≤
      Real.exp ((b:ℝ)/2*(Real.log K-3) +
        20*(13+6*q)^(1/3:ℝ)*(b:ℝ)*(d:ℝ)^(-(1/3:ℝ))) := by
  intro k K
  let D := b*d+d*d+k*(d-1)
  have bp : 0 < (b:ℝ) := by exact_mod_cast hd.trans_le hbd
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have bd : (d:ℝ) ≤ b := by exact_mod_cast hbd
  have kfloor : (k:ℝ) ≤ q*b := Nat.floor_le (by positivity)
  have Kpos : 0 < K := by unfold K; positivity
  have Klo : (b:ℝ)*(d:ℝ)^2 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hq.le (show 0 ≤ (b:ℝ)*(d:ℝ)^2 by positivity)]
  have Dhi : (D:ℝ) ≤ (2+q)*(b:ℝ)*d := by
    have a := mul_le_mul_of_nonneg_right bd dp.le
    have bb := mul_le_mul_of_nonneg_right kfloor dp.le
    have sub : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have hc := mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg (α := ℝ) k)
    dsimp [D]
    push_cast
    nlinarith only [a,bb,hc]
  have δhi : (1+6*(D:ℝ))/K ≤ (13+6*q)/(d:ℝ) := by
    apply (div_le_div_iff₀ Kpos dp).2
    have m1 := mul_le_mul_of_nonneg_right Dhi dp.le
    have m2 := mul_le_mul_of_nonneg_left Klo (show 0 ≤ 13+6*q by positivity)
    have m3 : (d:ℝ) ≤ (b:ℝ)*(d:ℝ)^2 := by
      have d2 : (1:ℝ) ≤ (b:ℝ)*d := one_le_mul_of_one_le_of_one_le (d1.trans bd) d1
      nlinarith only [mul_le_mul_of_nonneg_right d2 dp.le]
    nlinarith only [m1,m2,m3]
  have small : (1+6*(D:ℝ))/K ≤ 1/2 := δhi.trans ((div_le_iff₀ dp).2 (by linarith))
  have degree (v : ↥A) : (matchingDegree (liftLabel (A := A) (k := k)) v : ℝ) ≤ K := by
    have same : matchingDegree (liftLabel (A := A) (k := k)) v = (labelsAt k A v.1).card := by
      unfold matchingDegree
      congr 1
      ext L
      simp only [Finset.mem_filter_univ,liftLabel,labelsAt]
    rw [same]
    have nat := label_degree (k := k) bal v.1
    have cast : ((labelsAt k A v.1).card:ℝ) ≤ (b:ℝ)*d*d+k*(d.choose 2:ℝ) := by exact_mod_cast nat
    have c : (d.choose 2:ℝ) ≤ (d:ℝ)^2/2 := by
      rw [Nat.cast_choose_two]
      nlinarith only [dp.le]
    have kc := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) k)
    have bc := mul_le_mul_of_nonneg_right kfloor (show 0 ≤ (d:ℝ)^2/2 by positivity)
    unfold K
    nlinarith only [cast,kc,bc]
  have codeg (v w : ↥A) (ne : v ≠ w) :
      matchingCodegree (liftLabel (A := A) (k := k)) v w ≤ D := by
    have same : matchingCodegree (liftLabel (A := A) (k := k)) v w = (pairLabels k A v.1 w.1).card := by
      unfold matchingCodegree
      congr 1
      ext L
      simp only [Finset.mem_filter,liftLabel,pairLabels,Finset.mem_univ,true_and]
      rfl
    rw [same]
    exact label_codegree (A := A) (b := b) (k := k) bal v.1 w.1 (fun eq => ne (Subtype.ext eq))
  have count := count_on_finite_types (α := ↥A) (β := labels A k) liftLabel liftLabel_card K Kpos D
    degree codeg small LabeledMatching.four_uniform_bound
  have vertices : Fintype.card ↥A = 2*b := by
    rw [← Nat.card_eq_fintype_card]
    exact vertex_count bal
  have same : (Finset.univ.filter fun S : Finset (labels A k) =>
      ∀ v : ↥A, ∃! L, L ∈ S ∧ v ∈ liftLabel L) = perfectLabels k A := by
    ext S
    simp only [perfectLabels,Finset.mem_filter_univ,liftLabel]
  rw [same,vertices] at count
  have δp : 0 ≤ (1+6*(D:ℝ))/K := by positivity
  have power := Real.rpow_le_rpow δp δhi (by norm_num : 0 ≤ (1/3:ℝ))
  rw [Real.div_rpow (by positivity) dp.le,
    div_eq_mul_inv ((13+6*q)^(1/3:ℝ)),← Real.rpow_neg dp.le] at power
  have err := mul_le_mul_of_nonneg_left power (show 0 ≤ (20:ℝ)*b by positivity)
  calc
    _ ≤ _ := count
    _ = Real.exp ((b:ℝ)/2*(Real.log K-3) +
        20*(b:ℝ)*((1+6*(D:ℝ))/K)^(1/3:ℝ)) := by
      rw [Real.rpow_def_of_pos (div_pos Kpos (Real.exp_pos _)),Real.log_div Kpos.ne'
        (Real.exp_ne_zero _),Real.log_exp,← Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith only [err]

end SquareCount
