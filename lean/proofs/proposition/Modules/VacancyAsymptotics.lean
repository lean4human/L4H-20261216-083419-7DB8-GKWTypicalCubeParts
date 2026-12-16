import VacancyDepth

namespace SquarePacking

open Set Filter
open scoped Classical

variable {d : ℕ}

theorem truncation_estimate (hd : 2 ≤ d) (logLarge : 1 ≤ Real.log d)
    (t p : ℝ) (ht : t ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1)
    (fixed : step t p = p) (U : Set (V d)) (hU : U.ncard ≤ 3) (v : V d) (hv : v ∉ U) :
    |gkwVac t U v-p| ≤ 1000 * Real.log d / d := by
  let x := Real.log (d:ℝ)
  let k := ⌈10*x⌉₊
  let N := 3+4*k
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have xp : 0 ≤ x := (show 1 ≤ x from logLarge).trans' (by norm_num)
  have kle : (k:ℝ) < 10*x + 1 := Nat.ceil_lt_add_one (by positivity)
  have kge : 10*x ≤ (k:ℝ) := Nat.le_ceil (10*x)
  have Nle : (N:ℝ) ≤ 47*x := by
    dsimp [N]
    push_cast
    linarith [show 1 ≤ x from logLarge]
  have pexp : (9/10 : ℝ)^k ≤ 1/(d:ℝ) := calc
    _ ≤ (Real.exp (-(1/10)))^k := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp (-(1/10:ℝ))]) _
    _ = Real.exp ((k:ℝ) * (-(1/10))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    _ = 1/(d:ℝ) := by rw [Real.exp_neg, show x = Real.log d from rfl, Real.exp_log dp, one_div]
  have bound := vacancy_error_at_depth hd t p ht hp fixed N k U (by dsimp [N]; omega) v hv
  calc
    _ ≤ (9/10 : ℝ)^k + 10*(2*N/(d:ℝ)) := bound
    _ ≤ 1/(d:ℝ) + 10*(2*N/(d:ℝ)) := add_le_add_left pexp _
    _ = (1+20*N)/(d:ℝ) := by ring
    _ ≤ (1000*x)/(d:ℝ) := (div_le_div_iff_of_pos_right dp).mpr (by
      linarith only [Nle, show 1 ≤ x from logLarge])

theorem joint_vacancy_estimate (t p ε : ℝ) (ht : 0 ≤ t) (hp : p ∈ Set.Icc 0 1)
    (err : 0 ≤ ε) (single : ∀ U : Set (V d), U.ncard ≤ 3 → ∀ v ∉ U, |gkwVac t U v-p| ≤ ε)
    (S : Set (V d)) (hS : S.ncard ≤ 4) :
    |gkwI S t/gkwI (d := d) ∅ t-p^S.ncard| ≤ S.ncard * ε := by
  have emptyPos := (partition_positive (∅ : Set (V d)) t ht).ne'
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    simp [div_self emptyPos]
  | @insert v U hv _ ih =>
    have U3 : U.ncard ≤ 3 := by
      rw [Set.ncard_insert_of_notMem hv] at hS
      omega
    have U4 : U.ncard ≤ 4 := U3.trans (by decide)
    let prior := gkwI U t / gkwI (d := d) ∅ t
    let value := gkwVac t U v
    have valueUnit := vacancy_mem_unit U v t ht
    have cancel : gkwI (insert v U) t / gkwI (d := d) ∅ t = value * prior := by
      dsimp [value,prior,gkwVac]
      exact (div_mul_div_cancel₀ (partition_positive U t ht).ne').symm
    rw [Set.ncard_insert_of_notMem hv, cancel, pow_succ']
    have powerUnit : p^U.ncard ≤ 1 := pow_le_one₀ hp.1 hp.2
    have powerNonneg : 0 ≤ p^U.ncard := pow_nonneg hp.1 _
    have decomp : value*prior - p*p^U.ncard =
        value*(prior-p^U.ncard)+(value-p)*p^U.ncard := by ring
    rw [decomp]
    calc
      _ ≤ |value*(prior-p^U.ncard)|+|(value-p)*p^U.ncard| := abs_add_le ..
      _ = value*|prior-p^U.ncard|+|value-p| *p^U.ncard := by
        rw [abs_mul, abs_mul, abs_of_nonneg valueUnit.1, abs_of_nonneg powerNonneg]
      _ ≤ 1*(U.ncard*ε)+ ε*1 := add_le_add
        (mul_le_mul valueUnit.2 (ih U4) (abs_nonneg _) (by norm_num))
        (mul_le_mul (single U U3 v hv) powerUnit powerNonneg err)
      _ = ((U.ncard+1:ℕ):ℝ)*ε := by push_cast; ring

end SquarePacking
