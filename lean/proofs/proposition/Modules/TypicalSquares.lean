import TypicalLimit
import TypicalDeletion
import PureBalanced

namespace CubeTypical

open CubePartitions SquareCount Set Finset Filter Topology
open scoped Classical BigOperators

theorem square_deviation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (A : Set (Vertex d)) (b : ℕ) (δ : ℝ), 0 < δ → gkwBalanced A b →
      gkwN d/2 ≤ (b:ℝ) →
      ({P ∈ gkwPartitions 2 d {1,2} A |
        δ*gkwN d ≤ |(gkwCount P 2:ℝ)-gkwAlpha*b|}.ncard:ℝ) ≤
          Real.exp (b*leading d+C*errScale d-δ^2*gkwN d) := by
  obtain ⟨C,hC,h⟩ := square_count_bound gkwP binary_parameter.1
  refine ⟨2*C+2,by positivity,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (7:ℕ)] with d h hd A b δ hδ bal big
  have hd1 : 1 ≤ d := by omega
  have sc := cube_scales d hd
  have bp : 0 < (b:ℝ) := lt_of_lt_of_le (by unfold gkwN; positivity) big
  have bN := balanced_le_N hd1 bal
  have n0 : 0 ≤ gkwN d := by unfold gkwN; positivity
  have n4 : 2*(d:ℝ) ≤ (gkwN d)/2 := by
    have h := cube_quadratic d hd
    have hn : (d:ℝ)^2 ≤ gkwN d := by unfold gkwN; exact_mod_cast h
    have d7 : (7:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [d7,hn,sq_nonneg ((d:ℝ)-2)]
  have bd : 2*d ≤ b := by
    have hc := n4.trans big
    exact_mod_cast hc
  let P := {P ∈ gkwPartitions 2 d {1,2} A | δ*gkwN d ≤ |(gkwCount P 2:ℝ)-gkwAlpha*b|}
  let a := (b:ℝ)*leading d + 2*C*errScale d - δ^2*gkwN d
  have cnt := fibers_bounded P (fun P : Parts d => gkwCount P 2) (Finset.range (b+1))
    (by
      intro Q hQ
      have hc := edge_card (show Q ∈ counted A (gkwCount Q 2) from ⟨hQ.1,rfl⟩) bal
      change gkwCount Q 2 ∈ Finset.range (b+1)
      exact Finset.mem_range.mpr (by omega))
    (Real.exp a) (by
      intro s _
      let F := {Q ∈ P | gkwCount Q 2 = s}
      by_cases empty : F.Nonempty
      · obtain ⟨Q,hQ⟩ := empty
        have rel : δ*gkwN d ≤ |(s:ℝ)-gkwAlpha*b| := by
          rw [← hQ.2]
          exact hQ.1.2
        have hs : 2*s ≤ b := by
          have ec := edge_card (show Q ∈ counted A s from ⟨hQ.1.1,hQ.2⟩) bal
          omega
        have sub : F ⊆ counted A s := fun Q hQ => ⟨hQ.1.1,hQ.2⟩
        have hs' := (h A b s bal bd hs).2
        have ds : (b:ℝ)*(d:ℝ)^(-(1/3:ℝ)) ≤ errScale d :=
          mul_le_mul_of_nonneg_right bN (by positivity)
        have ls : Real.log b ≤ errScale d := (Real.log_le_log bp bN).trans (sc.2.trans sc.1)
        have e := mul_le_mul_of_nonneg_left (add_le_add ds ls) hC.le
        have sq1 := pow_le_pow_left₀ (mul_nonneg hδ.le n0) rel 2
        rw [sq_abs] at sq1
        have sq2 := mul_le_mul_of_nonneg_left bN (mul_nonneg (sq_nonneg δ) n0)
        have pen : δ^2*gkwN d ≤ ((s:ℝ)-gkwAlpha*b)^2/b := by
          apply (le_div_iff₀ bp).mpr
          exact sq2.trans (by nlinarith only [sq1])
        refine (show (F.ncard:ℝ) ≤ (counted A s).ncard by exact_mod_cast Set.ncard_le_ncard sub)
          |>.trans (hs'.trans (Real.exp_le_exp.mpr ?_))
        dsimp [a,leading]
        linarith only [e,pen]
      · change (F.ncard:ℝ) ≤ _
        rw [Set.not_nonempty_iff_eq_empty.mp empty,Set.ncard_empty,Nat.cast_zero]
        exact Real.exp_nonneg _)
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one] at cnt
  refine cnt.trans ?_
  have n1 : (1:ℝ) ≤ gkwN d := by unfold gkwN; exact one_le_pow₀ (by norm_num)
  have log : Real.log ((b:ℝ)+1) ≤ 2*errScale d := by
    have h := Real.log_le_log (show 0 < (b:ℝ)+1 by positivity)
      (show (b:ℝ)+1 ≤ 2*gkwN d by linarith)
    rw [Real.log_mul (by norm_num) (show gkwN d ≠ 0 by positivity)] at h
    have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd1
    unfold errScale
    linarith only [h,l,sc.1,sc.2,d1]
  nth_rw 1 [← Real.exp_log (show 0 < (b:ℝ)+1 by positivity)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [a]
  linarith only [log]

end CubeTypical
