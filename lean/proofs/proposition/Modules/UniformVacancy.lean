import CompanionDefinitions
import VacancyAsymptotics

def LocalVacancyStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in Filter.atTop, ∀ t ∈ Set.Icc 0 gkwC,
    ∃ p ∈ Set.Ioc (0:ℝ) 1, p+t*p^4 = 1 ∧
    (∀ U : Set (GKWPoint 2 d), U.ncard ≤ 3 → ∀ v ∉ U,
      |gkwVac t U v - p| ≤ C * Real.log d / d) ∧
    (∀ S : Set (GKWPoint 2 d), 1 ≤ S.ncard → S.ncard ≤ 4 →
      |gkwI S t / gkwI (d := d) ∅ t - p^S.ncard| ≤ C * Real.log d / d)

theorem SquarePacking.uniform_vacancy : LocalVacancyStatement := by
  refine ⟨4000, by norm_num, ?_⟩
  have logLarge : ∀ᶠ d : ℕ in Filter.atTop, 1 ≤ Real.log d :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ),logLarge] with d hd logd
  intro t ht
  obtain ⟨p,hp,eq,fixed⟩ := SquarePacking.fixed_point t ht.1
  have unitP : p ∈ Set.Icc 0 1 := ⟨hp.1.le,hp.2⟩
  have unitT : t ∈ Set.Icc 0 1 := ⟨ht.1,ht.2.trans SquarePacking.activity_cap⟩
  have single := SquarePacking.truncation_estimate hd logd t p unitT unitP fixed
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have logNonneg : 0 ≤ Real.log d := (by norm_num : (0:ℝ) ≤ 1).trans logd
  have err : 0 ≤ 1000 * Real.log d / d := by positivity
  refine ⟨p,hp,eq,?_,?_⟩
  · intro U hU v hv
    exact (single U hU v hv).trans ((div_le_div_iff_of_pos_right dp).mpr (by linarith))
  · intro S _ hS
    have bound := SquarePacking.joint_vacancy_estimate t p (1000 * Real.log d / d)
      ht.1 unitP err single S hS
    have card : (S.ncard:ℝ) ≤ 4 := by exact_mod_cast hS
    calc
      _ ≤ S.ncard * (1000 * Real.log d / d) := bound
      _ ≤ 4 * (1000 * Real.log d / d) := mul_le_mul_of_nonneg_right card err
      _ = _ := by ring
