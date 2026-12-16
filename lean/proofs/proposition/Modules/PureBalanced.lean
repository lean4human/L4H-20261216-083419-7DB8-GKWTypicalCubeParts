import SubsetScales
import SquareCountBound

namespace SquareCount

open CubePartitions Set Finset Filter Topology
open scoped Classical BigOperators

noncomputable def leading (d : ℕ) : ℝ := Real.log d - 1 + gkwGamma

noncomputable def errScale (d : ℕ) : ℝ := gkwN d*(d:ℝ)^(-(1/3:ℝ))

theorem pure_balanced_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ (A : Set (V d)) (b : ℕ),
      gkwBalanced A b → ((gkwPartitions 2 d {1,2} A).ncard:ℝ) ≤
        Real.exp ((b:ℝ)*leading d + C*errScale d) := by
  obtain ⟨C,hC,ev⟩ := square_count_bound gkwP binary_parameter.1
  let K := 2*C+2+2*|1-gkwGamma|
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (7:ℕ),ev] with d hd h A b bal
  obtain ⟨sc,logSc⟩ := cube_scales d hd
  change (d:ℝ) ≤ errScale d at sc
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have er : 0 ≤ errScale d := dp.le.trans sc
  by_cases hbd : 2*d ≤ b
  · have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have big := balanced_le_N (by omega : 1 ≤ d) bal
    let P := gkwPartitions 2 d {1,2} A
    let c := (b:ℝ)*leading d + 2*C*errScale d
    have maps : Set.MapsTo (fun P : Set (Set (V d)) => gkwCount P 2) P (↑(Finset.range (b+1))) := by
      intro Q hQ
      have hc := edge_card (show Q ∈ counted A (gkwCount Q 2) from ⟨hQ,rfl⟩) bal
      apply Finset.mem_range.mpr
      change gkwCount Q 2 < b+1
      omega
    have hparts := fibers_bounded P (fun P => gkwCount P 2) (Finset.range (b+1)) maps
        (Real.exp c) (by
      intro s hs
      by_cases valid : 2*s ≤ b
      · have est := (h A b s bal hbd valid).2
        have ex : (b:ℝ)*(d:ℝ)^(-(1/3:ℝ)) ≤ errScale d :=
          mul_le_mul_of_nonneg_right big (by positivity)
        have ey := (Real.log_le_log bp big).trans (logSc.trans sc)
        have econ := mul_le_mul_of_nonneg_left (add_le_add ex ey) hC.le
        change ((counted A s).ncard:ℝ) ≤ Real.exp c
        refine est.trans (Real.exp_le_exp.mpr ?_)
        have loss : 0 ≤ ((s:ℝ)-gkwAlpha*b)^2/b := by positivity
        change _ ≤ (b:ℝ)*leading d + 2*C*errScale d
        unfold leading
        linarith only [econ,loss]
      · have em : {Q ∈ P | gkwCount Q 2 = s} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro Q hQ
          have hc := edge_card (show Q ∈ counted A s from hQ) bal
          omega
        rw [em,Set.ncard_empty,Nat.cast_zero]
        exact (Real.exp_pos _).le)
    have b1 : 0 < (b:ℝ)+1 := by positivity
    have lelog : Real.log ((b:ℝ)+1) ≤ 2*errScale d := by
      have one : (1:ℝ) ≤ gkwN d := by unfold gkwN; exact one_le_pow₀ (by norm_num)
      have le : (b:ℝ)+1 ≤ 2*gkwN d := by linarith
      have h := Real.log_le_log b1 le
      rw [Real.log_mul (by norm_num) (show gkwN d ≠ 0 by positivity)] at h
      have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      linarith only [h,l,logSc,sc,d1]
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_one] at hparts
    refine hparts.trans ?_
    have e : (b:ℝ)+1 = Real.exp (Real.log ((b:ℝ)+1)) := (Real.exp_log b1).symm
    nth_rw 1 [e]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [c,K]
    nlinarith only [lelog,mul_nonneg (abs_nonneg (1-gkwGamma)) er]
  · have h := balanced_bound bal
    have cast : ((gkwPartitions 2 d {1,2} A).ncard:ℝ) ≤ (d:ℝ)^b := by exact_mod_cast h
    refine cast.trans ?_
    rw [← Real.exp_log (pow_pos dp b),Real.log_pow]
    apply Real.exp_le_exp.mpr
    have bBound : (b:ℝ) ≤ 2*errScale d := by
      have hh : (b:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast (show b ≤ 2*d by omega)
      linarith only [hh,sc]
    have abs := le_abs_self (1-gkwGamma)
    have l1 := mul_le_mul_of_nonneg_left abs (Nat.cast_nonneg (α := ℝ) b)
    have l2 := mul_le_mul_of_nonneg_right bBound (abs_nonneg (1-gkwGamma))
    have l3 := mul_nonneg (show 0 ≤ 2*C+2 by positivity) er
    dsimp [K,leading]
    nlinarith only [l1,l2,l3]

end SquareCount
