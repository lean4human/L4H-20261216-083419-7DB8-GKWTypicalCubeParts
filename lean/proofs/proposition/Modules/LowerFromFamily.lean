import LayerLower
import LowerScales

namespace CubeLower

open Set Filter Topology CubeLayers
open scoped Classical

theorem lift_lower {k : ℕ} (hk : 2 ≤ k) (hlog : 1 ≤ Real.log k)
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (A : Family k) (hA : A.Nonempty)
    (sub : A ⊆ gkwPartitions 2 k {0,1,2} Set.univ)
    (small : ∀ P ∈ A, ((singletonVerts P).ncard : ℝ) ≤ 2*C*gkwN k*radius k)
    (large : gkwN k*(Real.log k-1+gkwGamma) - K*gkwN k*radius k*Real.log k ≤
      Real.log A.ncard) :
    0 < gkwF 2 (k+1) {1,2} ∧
    gkwN (k+1)*(Real.log (k+1:ℕ)-1+gkwGamma) -
      2*(K+C+2)*gkwN (k+1)*((k+1:ℕ):ℝ)^(-(1/3:ℝ)) *
        (Real.log (k+1:ℕ))^(4/3:ℝ) ≤ Real.log (gkwF 2 (k+1) {1,2}) := by
  obtain ⟨rp,rle,rinv⟩ := radius_between hk hlog
  obtain ⟨pos,lift⟩ := log_layer_bound hk A hA sub
  refine ⟨pos,?_⟩
  let n := gkwN k
  let N := gkwN (k+1)
  let l := Real.log k
  let L := Real.log (k+1:ℕ)
  let rad := radius k
  let d : ℝ := ((k+1:ℕ):ℝ)
  have np : 0 < n := by unfold n gkwN; positivity
  have lp : 0 ≤ l := by dsimp [l]; linarith
  have hfull : (2:ℝ)^k = 2*n := by
    unfold n gkwN
    conv_lhs => rw [show k = (k-1)+1 by omega]
    rw [pow_succ']
  have nN : N = 2*n := by unfold N gkwN; simpa using hfull
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have inv_le : rad⁻¹ ≤ (k:ℝ) := by
    dsimp [rad]
    rwa [inv_le_comm₀ rp kpos]
  have log_inv := Real.log_le_log (inv_pos.mpr rp) inv_le
  have support := log_singleton_support A hA rad (2*C*n*rad) rp rle small
  rw [hfull] at support
  have support_bound : Real.log ({S | 0 < a A S}.ncard : ℝ) ≤
      (2+2*C)*n*rad*l := by
    have h1 : 2*n*rad ≤ 2*n*rad*l := le_mul_of_one_le_right (by positivity) hlog
    have h2 := mul_le_mul_of_nonneg_left log_inv (show 0 ≤ 2*C*n*rad by positivity)
    nlinarith only [support,h1,h2]
  have lead : N*(L-1+gkwGamma) ≤ N*(l-1+gkwGamma) + N*rad*l := by
    have δ := (log_next hk).trans (rinv.trans (le_mul_of_one_le_right rp.le hlog))
    nlinarith only [mul_le_mul_of_nonneg_left δ (show 0 ≤ N by rw [nN]; positivity)]
  have combined : N*(L-1+gkwGamma) - (K+C+2)*N*rad*l ≤
      Real.log (gkwF 2 (k+1) {1,2}) := by
    rw [nN] at lead ⊢
    change n*(l-1+gkwGamma)-K*n*rad*l ≤ Real.log A.ncard at large
    nlinarith only [lead, large, support_bound, lift]
  have err : (K+C+2)*N*(rad*l) ≤ (K+C+2)*N*(2*d^(-(1/3:ℝ))*L^(4/3:ℝ)) :=
    mul_le_mul_of_nonneg_left (radius_next hk hlog) (by rw [nN]; positivity)
  change N*(L-1+gkwGamma) - 2*(K+C+2)*N*d^(-(1/3:ℝ))*L^(4/3:ℝ) ≤ _
  nlinarith only [combined,err]

theorem eventual_lower
    (few : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ k : ℕ in atTop,
      ∃ A : Family k, A ⊆ gkwPartitions 2 k {0,1,2} Set.univ ∧ A.Nonempty ∧
        (∀ P ∈ A, ((singletonVerts P).ncard : ℝ) ≤ 2*C*gkwN k*radius k) ∧
        gkwN k*(Real.log k-1+gkwGamma) - K*gkwN k*radius k*Real.log k ≤
          Real.log A.ncard) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      0 < gkwF 2 d {1,2} ∧
      gkwN d*(Real.log d-1+gkwGamma) -
        C*gkwN d*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ) ≤ Real.log (gkwF 2 d {1,2}) := by
  obtain ⟨C,K,hC,hK,ev⟩ := few
  refine ⟨2*(K+C+2),by positivity,?_⟩
  have logEv : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  have obs := (ev.and logEv).and (Filter.eventually_ge_atTop (2:ℕ))
  rw [Filter.eventually_atTop] at obs ⊢
  obtain ⟨start,hstart⟩ := obs
  refine ⟨start+1,fun d hd => ?_⟩
  have he : d-1+1 = d := by omega
  obtain ⟨⟨⟨A,sub,nonempty,small,large⟩,lg⟩,dim⟩ := hstart (d-1) (by omega)
  simpa only [he] using lift_lower dim lg C K hC.le hK.le A nonempty sub small large

end CubeLower
