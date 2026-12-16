import OddExponent
import Penalty

namespace SquareCount

open CubePartitions Set Finset Filter Topology
open scoped Classical

noncomputable def errorCoeff (q : ℝ) : ℝ := 20*(13+6*q)^(1/3:ℝ)

theorem uniform_exponent (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (A : Set (V d)) (b s : ℕ), gkwBalanced A b → 2*d ≤ b → 2*s ≤ b →
      ((counted A s).ncard:ℝ) ≤ Real.exp
        (exponent q d b s + C*((b:ℝ)*(d:ℝ)^(-(1/3:ℝ)) + Real.log b)) := by
  let K := errorCoeff q
  let L := Real.log 2
  let B := 1+2/q
  let C := K+4+(B+2)/L
  have Kp : 0 < K := by unfold K errorCoeff; positivity
  have Lp : 0 < L := Real.log_pos (by norm_num)
  have Bp : 0 < B := by unfold B; positivity
  have Cpos : 0 < C := by unfold C; positivity
  refine ⟨C,Cpos,?_⟩
  have dim : ∀ᶠ d : ℕ in atTop, 2*(13+6*q) ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  have labels : ∀ᶠ d : ℕ in atTop, 2/q ≤ (d:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ),dim,labels] with d hd large dFloor A b s bal two hs
  have hb : 2 ≤ b := by omega
  have hlog : L ≤ Real.log b := Real.log_le_log (by norm_num)
    (show (2:ℝ) ≤ b by exact_mod_cast hb)
  have floor (n : ℕ) (hn : d ≤ n) : 2 ≤ q*(n:ℝ) := by
    have h := (div_le_iff₀ hq).mp (dFloor.trans (show (d:ℝ) ≤ n by exact_mod_cast hn))
    simpa [mul_comm] using h
  let err (n : ℕ) := (n:ℝ)*(d:ℝ)^(-(1/3:ℝ))
  have zer : 0 ≤ err b := by unfold err; positivity
  have clim : B+2 ≤ ((B+2)/L)*Real.log b := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (B+2)/L by positivity)
    rwa [div_mul_cancel₀ _ Lp.ne'] at h
  have error : K*err b+ (7/2:ℝ)*Real.log b+B+2 ≤ C*(err b+Real.log b) := by
    have bn : 0 ≤ Real.log b := Lp.le.trans hlog
    have non := mul_nonneg (show 0 ≤ (B+2)/L by positivity) zer
    have ke := mul_nonneg Kp.le bn
    dsimp [C]
    nlinarith only [clim,bn,non,ke,zer]
  by_cases even : Even b
  · obtain ⟨m,hm⟩ := even
    let t := m-s
    have bm : b = 2*(t+s) := by dsimp [t]; omega
    have h := even_main q hq hd (show d ≤ b by omega) bm bal large (floor b (by omega))
    have bn := Lp.le.trans hlog
    refine h.trans (Real.exp_le_exp.mpr ?_)
    dsimp [B,K,errorCoeff,err,exponent] at error ⊢
    linarith only [error,bn]
  · let a := b-1
    have eo : Even a := by
      have h : b % 2 = 1 := by
        by_contra! no
        have r : b%2 = 0 := by omega
        exact even ⟨b/2,by omega⟩
      exact ⟨a/2,by dsimp [a]; omega⟩
    obtain ⟨m,hm⟩ := eo
    let t := m-s
    have sa : 2*s ≤ a := by
      by_contra! h
      exact even ⟨s,by dsimp [a] at h; omega⟩
    have ba : a = 2*(t+s) := by dsimp [t]; omega
    let z := exponent q d a s+K*err a+Real.log a+B
    have bound : ∀ D ∈ cubes A 1, ((counted (A\D) s).ncard:ℝ) ≤ Real.exp z := by
      intro D hD
      have h := even_main q hq hd (show d ≤ a by dsimp [a]; omega)
        ba (delete_edge_balanced bal hD) large (floor a (by dsimp [a]; omega))
      refine h.trans_eq ?_
      dsimp [z,exponent,K,errorCoeff,err,B]
      congr 1
      ring
    have count := odd_count bal even (Real.exp z) (Real.exp_pos z).le bound
    have dp : 0 < (d:ℝ) := by exact_mod_cast hd
    have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by dsimp [a]; omega)
    have hlog' : Real.log a ≤ Real.log b := Real.log_le_log ap (by exact_mod_cast Nat.sub_le b 1)
    have dlog : Real.log d ≤ Real.log b := Real.log_le_log dp (show (d:ℝ) ≤ b by
      exact_mod_cast (show d ≤ b by omega))
    have de := exponent_delete q hq hd hb sa
    have leErr : K*err a ≤ K*err b := by
      apply mul_le_mul_of_nonneg_left _ Kp.le
      unfold err
      exact mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast Nat.sub_le b 1) (by positivity)
    refine count.trans ?_
    have expEq : (b:ℝ)*d*Real.exp z = Real.exp (Real.log b+Real.log d+z) := by
      rw [Real.exp_add (Real.log b + Real.log d) z, Real.exp_add (Real.log b) (Real.log d),
        Real.exp_log bp,Real.exp_log dp]
    rw [expEq]
    apply Real.exp_le_exp.mpr
    change Real.log b+Real.log d+z ≤ exponent q d b s+C*(err b+Real.log b)
    change exponent q d a s ≤ exponent q d b s+(Real.log b+3)/2 at de
    dsimp only [z]
    nlinarith only [de,leErr,hlog',dlog,error]

end SquareCount
