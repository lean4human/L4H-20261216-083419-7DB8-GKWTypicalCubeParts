import CompanionDefinitions
import PackingTail
import LogParam

open Filter Topology
open scoped Classical

theorem SquarePacking.residual_degree_bound :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    let good := fun B : Set (Set (GKWPoint 2 d)) =>
      let A := (⋃₀ B)ᶜ
      |(B.ncard:ℝ) - gkwAlpha * gkwN d| ≤ gkwN d * gkwRho d ∧
      ({v ∈ A | (d:ℝ) * gkwRho d < |(gkwDeg A v : ℝ) - gkwP*d|}.ncard : ℝ) ≤
        C * gkwN d * gkwRho d
    (∑ B : Set (Set (GKWPoint 2 d)), if gkwPack ∅ B ∧ good B then
      (gkwC / Nat.choose d 2)^B.ncard else 0) / gkwI (d := d) ∅ gkwC ≥ 1/2 := by
  obtain ⟨K,Kpos,eventual⟩ := (SquarePacking.uniform_vacancy :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop, ∀ t ∈ Set.Icc 0 gkwC,
      ∃ p ∈ Set.Ioc (0:ℝ) 1, p+t*p^4 = 1 ∧
      (∀ U : Set (GKWPoint 2 d), U.ncard ≤ 3 → ∀ v ∉ U,
        |gkwVac t U v-p| ≤ K * Real.log d / d) ∧
      (∀ S : Set (GKWPoint 2 d), 1 ≤ S.ncard → S.ncard ≤ 4 →
        |gkwI S t / gkwI (d := d) ∅ t-p^S.ncard| ≤ K * Real.log d / d))
  let C := 8*(1+4*K)
  refine ⟨C, by dsimp [C]; positivity,?_⟩
  have logLarge : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log d :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  have small : ∀ᶠ d : ℕ in atTop, gkwRho d ≤ (1/4)/(1+4*K) :=
    SquarePacking.rho_tendsto_zero.eventually (eventually_le_nhds (by positivity))
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ),logLarge,small,eventual] with d hd hlog hr estimates
  let ρ := gkwRho d
  let ε := K*ρ^3
  obtain ⟨rho,hcube⟩ := SquarePacking.rho_cube d hlog
  have geom : 1 ≤ (d:ℝ)*ρ^3 := by
    have dpos : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    change 1 ≤ (d:ℝ)*(gkwRho d)^3
    rw [hcube, mul_div_cancel₀ _ dpos]
    exact hlog
  have hP : gkwP ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by linarith [SquarePacking.gkwP_bounds.1],SquarePacking.gkwP_bounds.2⟩
  have unitP : gkwP ∈ Set.Icc (0:ℝ) 1 := ⟨hP.1.le,hP.2⟩
  have hC := SquarePacking.param_range gkwP ⟨le_rfl,hP.2⟩
  change gkwC ∈ Set.Icc 0 gkwC at hC
  obtain ⟨p,hp,root,_,joint⟩ := estimates gkwC hC
  have r : gkwP+gkwC*gkwP^4 = 1 := SquarePacking.param_root _ hP.1
  have eq := SquarePacking.root_unique gkwC p gkwP hC.1 hp.1.le hP.1.le root r
  subst p
  have eps : 0 ≤ ε := mul_nonneg Kpos.le (pow_nonneg rho.le _)
  have packedJoint (U : Set (GKWPoint 2 d)) (hU : U.ncard ≤ 3) :
      |SquarePacking.expect gkwC (SquarePacking.jointInd U)-gkwP^U.ncard| ≤ ε := by
    by_cases empty : U = ∅
    · subst U
      rw [SquarePacking.expect_congr gkwC SquarePacking.joint_empty, SquarePacking.expect_one gkwC hC.1,
        Set.ncard_empty,pow_zero,sub_self,abs_zero]
      exact eps
    · rw [SquarePacking.expect_joint]
      have positive : 1 ≤ U.ncard := by
        obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr empty
        have b := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hv)
        rw [Set.ncard_singleton] at b
        exact b
      have b := joint U positive (hU.trans (by decide))
      convert b using 1
      change K*(gkwRho d)^3 = _
      rw [hcube]
      ring
  have first := SquarePacking.size_bad_probability hd gkwC ε ρ K hC.1 unitP rho eps rfl geom packedJoint
  have first' : SquarePacking.expect (d := d) gkwC
      (fun B => SquarePacking.indicator
        (gkwN d*ρ < |(B.ncard:ℝ)-gkwAlpha*gkwN d|)) ≤ 1/4 := by
    apply first.trans
    have q : 0 < 1+4*K := by positivity
    simpa only [mul_comm] using (le_div_iff₀ q).mp hr
  have second := SquarePacking.degree_bad_expect d gkwC ε ρ hC.1 unitP rho eps packedJoint
    ((1+4*K)*ρ) (SquarePacking.moment_rho d K ρ (Nat.cast_nonneg _) geom) (by omega)
  have second' : SquarePacking.expect (d := d) gkwC (SquarePacking.badDegreeCount (d*ρ)) ≤
      C*gkwN d*ρ/4 := by
    apply second.trans_eq
    dsimp [C]
    ring
  have both := SquarePacking.union_tail d gkwC C ρ hC.1 rho (by dsimp [C]; positivity) first' second'
  rw [SquarePacking.expect_good] at both
  dsimp only
  convert both using 2
  apply Finset.sum_congr rfl
  intro B _
  split_ifs <;> first | rfl | contradiction
