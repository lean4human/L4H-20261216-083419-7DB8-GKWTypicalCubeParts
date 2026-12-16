import TypicalUnrestricted
import CompleteLower

namespace CubeTypical

open CubePartitions SquareCount Set Finset Filter Topology
open scoped Classical BigOperators

theorem partition_mono {d : ℕ} {D E : Set ℕ} (h : D ⊆ E) :
    gkwPartitions 2 d D (univ : Set (Vertex d)) ⊆ gkwPartitions 2 d E univ := by
  intro P hP
  refine ⟨?_,hP.2⟩
  intro C hC
  obtain ⟨r,hr,hc⟩ := hP.1 C hC
  exact ⟨r,h hr,hc⟩

theorem no_large {d : ℕ} {P : Parts d}
    (hP : P ∈ gkwPartitions 2 d {0,1,2} univ) : gkwCovered P (Set.Ici 3) = 0 := by
  unfold gkwCovered
  have eq : {v | ∃ B ∈ P, v ∈ B ∧ ∃ r ∈ Set.Ici 3, gkwCube B r} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro v ⟨B,hB,_,r,hr,rc⟩
    obtain ⟨s,hs,sc⟩ := hP.1 B hB
    have bounds : s = 0 ∨ s = 1 ∨ s = 2 := by simpa using hs
    have ge : 3 ≤ r := hr
    have same := cube_dimension_unique sc rc
    omega
  rw [eq,Set.ncard_empty]

theorem bad_vanishes (D : Set ℕ) (hD : D = {1,2} ∨ D = {0,1,2} ∨ D = univ)
    (δ : ℝ) (δp : 0 < δ) (δ1 : δ ≤ 1) :
    Tendsto (fun d => gkwProb (d := d) (q := 2) D (bad δ)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hlo⟩ := CubeLower.from_few_singletons
  obtain ⟨η,hη,hsmall⟩ := small_bad_count δ δp δ1
  obtain ⟨u,c,hu,hc,hfull⟩ := full_bad_bound δ δp δ1
  let k := min η u / 2
  have kp : 0 < k := by unfold k; positivity
  have kη : 2*k ≤ η := by dsimp [k]; linarith only [min_le_left η u]
  have ku : 2*k ≤ u := by dsimp [k]; linarith only [min_le_right η u]
  have hincl : ({1,2} : Set ℕ) ⊆ D := by
    rcases hD with rfl | rfl | rfl
    · exact le_rfl
    · exact fun x hx => Set.mem_insert_of_mem _ hx
    · exact Set.subset_univ _
  have limit := (exp_neg_N kp).add (exp_neg_cube hc)
  rw [add_zero] at limit
  apply squeeze_zero' (Eventually.of_forall fun d => by unfold gkwProb gkwF; positivity) ?_ limit
  filter_upwards [hlo,hsmall,hfull,(error_ratio hL.le).eventually_lt_const kp] with d lo sm fu le
  let n := gkwN d
  let f := gkwF 2 d D
  let a := n*leading d
  have np : 0 < n := by unfold n gkwN; positivity
  have m := f_partition_mono (d := d) hincl
  have fp : 0 < f := lo.1.trans_le m
  have lo_exp : Real.exp (a-k*n) ≤ f := by
    apply LE.le.trans _ m
    apply (Real.le_log_iff_exp_le lo.1).mp
    have err := mul_le_mul_of_nonneg_left le.le np.le
    have hb := lo.2
    change gkwN d*(Real.log d-1+gkwGamma)-k*gkwN d ≤ Real.log (gkwF 2 d {1,2})
    change gkwN d*(L*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ)) ≤ gkwN d*k at err
    linarith only [err,hb]
  let E : ℝ := Real.exp (-c*n*(d:ℝ)^(-(1/4:ℝ)))
  have exp_main : Real.exp (a-2*k*n) ≤ Real.exp (-k*n)*f := by
    calc
      _ = Real.exp (-k*n)*Real.exp (a-k*n) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lo_exp (Real.exp_nonneg _)
  have count : ({P ∈ gkwPartitions 2 d D univ | bad δ P}.ncard:ℝ) ≤
      Real.exp (a-2*k*n)+f*E := by
    rcases hD with rfl | rfl | rfl
    · have small : ({1,2} : Set ℕ) ⊆ {0,1,2} := fun _ hx => Set.mem_insert_of_mem _ hx
      have sub : {P ∈ gkwPartitions 2 d {1,2} univ | bad δ P} ⊆
          {P ∈ gkwPartitions 2 d {0,1,2} univ | smallBad δ P} := by
        intro P hp
        have valid := partition_mono small hp.1
        have cov := no_large valid
        refine ⟨valid,hp.2.resolve_right ?_⟩
        rw [cov,Nat.cast_zero]
        exact (mul_pos δp np).not_ge
      have s : ({P ∈ gkwPartitions 2 d {1,2} univ | bad δ P}.ncard:ℝ) ≤
          ({P ∈ gkwPartitions 2 d {0,1,2} univ | smallBad δ P}.ncard:ℝ) := by
        exact_mod_cast Set.ncard_le_ncard sub
      exact (s.trans sm).trans ((Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right kη np.le])).trans
        (le_add_of_nonneg_right (mul_nonneg fp.le (Real.exp_nonneg _))))
    · have sub : {P ∈ gkwPartitions 2 d {0,1,2} univ | bad δ P} ⊆
          {P ∈ gkwPartitions 2 d {0,1,2} univ | smallBad δ P} := by
        intro P hp
        have cov := no_large hp.1
        refine ⟨hp.1,hp.2.resolve_right ?_⟩
        rw [cov,Nat.cast_zero]
        exact (mul_pos δp np).not_ge
      have s : ({P ∈ gkwPartitions 2 d {0,1,2} univ | bad δ P}.ncard:ℝ) ≤
          ({P ∈ gkwPartitions 2 d {0,1,2} univ | smallBad δ P}.ncard:ℝ) := by
        exact_mod_cast Set.ncard_le_ncard sub
      exact (s.trans sm).trans ((Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right kη np.le])).trans
        (le_add_of_nonneg_right (mul_nonneg fp.le (Real.exp_nonneg _))))
    · have ord : Real.exp (n*leading d-u*n) ≤ Real.exp (a-2*k*n) := by
        apply Real.exp_le_exp.mpr
        dsimp [a]
        linarith only [mul_le_mul_of_nonneg_right ku np.le]
      exact fu.trans (add_le_add ord le_rfl)
  change ({P ∈ gkwPartitions 2 d D univ | bad δ P}.ncard:ℝ)/f ≤ Real.exp (-k*n)+E
  apply (div_le_iff₀ fp).mpr
  calc
    _ ≤ Real.exp (a-2*k*n)+f*E := count
    _ ≤ Real.exp (-k*n)*f + f*E := add_le_add exp_main le_rfl
    _ = (Real.exp (-k*n)+E)*f := by ring

end CubeTypical
