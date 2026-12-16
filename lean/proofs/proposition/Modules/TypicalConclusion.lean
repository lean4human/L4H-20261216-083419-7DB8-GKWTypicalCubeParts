import TypicalProbability

namespace CubeTypical

open CubePartitions Set Filter Topology
open scoped Classical

def typical {d : ℕ} (ε : ℝ) (P : Parts d) : Prop :=
  |(gkwCount P 2:ℝ)/gkwN d-gkwAlpha| < ε ∧
  |(gkwCount P 1:ℝ)/gkwN d-gkwP| < ε ∧
  (gkwCount P 0:ℝ)/gkwN d < ε ∧
  (gkwCovered P (Set.Ici 3):ℝ)/gkwN d < ε

theorem typical_if_not_bad {d : ℕ} (hd : 1 ≤ d) {D : Set ℕ} {P : Parts d}
    (valid : P ∈ gkwPartitions 2 d D Set.univ) {ε δ : ℝ} (close : 3*δ < ε)
    (δp : 0 < δ) (good : ¬bad δ P) : typical ε P := by
  let n := gkwN d
  have np : 0 < n := by unfold n gkwN; positivity
  have s0 : |(gkwCount P 2:ℝ)-gkwAlpha*n| < δ*n :=
    lt_of_not_ge (fun h => good (Or.inl (Or.inl h)))
  have u0 : (gkwCount P 0:ℝ) < δ*n :=
    lt_of_not_ge (fun h => good (Or.inl (Or.inr h)))
  have w0 : (gkwCovered P (Set.Ici 3):ℝ) < δ*n :=
    lt_of_not_ge (fun h => good (Or.inr h))
  let s := (gkwCount P 2:ℝ)/n
  let e := (gkwCount P 1:ℝ)/n
  let u := (gkwCount P 0:ℝ)/n
  let w := (gkwCovered P (Set.Ici 3):ℝ)/n
  have sδ : |s-gkwAlpha| < δ := by
    have t := (div_lt_iff₀ np).mpr s0
    have eq : s-gkwAlpha = ((gkwCount P 2:ℝ)-gkwAlpha*n)/n := by
      dsimp [s]
      field_simp
    rwa [eq,abs_div,abs_of_pos np]
  have uδ : u < δ := (div_lt_iff₀ np).mpr u0
  have wδ : w < δ := (div_lt_iff₀ np).mpr w0
  have uu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) np.le
  have ww : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) np.le
  have eq : 2*e+4*s+u+w = 2 := by
    have h : (2:ℝ)*gkwCount P 1+4*gkwCount P 2+gkwCount P 0+gkwCovered P (Set.Ici 3) =
      2*((2^(d-1):ℕ):ℝ) := by exact_mod_cast conservation hd valid
    have conv : ((2^(d-1):ℕ):ℝ) = n := by unfold n gkwN; push_cast; rfl
    rw [conv] at h
    dsimp [e,s,u,w]
    field_simp
    linarith only [h]
  have pα : gkwP = 1-2*gkwAlpha := by unfold gkwAlpha; ring
  have ds := abs_lt.mp sδ
  have de : |e-gkwP| < ε := by
    apply abs_lt.mpr
    rw [pα]
    constructor <;> linarith only [eq,ds.1,ds.2,uδ,wδ,uu,ww,close]
  exact ⟨sδ.trans (by linarith),de,uδ.trans (by linarith),wδ.trans (by linarith)⟩

theorem typical_limit (D : Set ℕ) (hD : D = {1,2} ∨ D = {0,1,2} ∨ D = univ)
    (ε : ℝ) (εp : 0 < ε) :
    Tendsto (fun d => gkwProb (d := d) (q := 2) D (typical ε)) atTop (𝓝 1) := by
  let δ := min (1:ℝ) (ε/4)
  have δp : 0 < δ := by unfold δ; positivity
  have δ1 : δ ≤ 1 := min_le_left _ _
  have close : 3*δ < ε := by unfold δ; linarith only [min_le_right (1:ℝ) (ε/4),εp]
  have h := bad_vanishes D hD δ δp δ1
  have incl : ({1,2} : Set ℕ) ⊆ D := by
    rcases hD with rfl | rfl | rfl
    · exact le_rfl
    · exact fun _ hx => Set.mem_insert_of_mem _ hx
    · exact Set.subset_univ _
  obtain ⟨C,_,lower⟩ := CubeLower.from_few_singletons
  have vanishes : Tendsto (fun d => 1-gkwProb (d := d) (q := 2) D (typical ε)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ h
    · filter_upwards [lower] with d lo
      let F := gkwPartitions 2 d D (univ : Set (Vertex d))
      let G := {P ∈ F | typical ε P}
      have fp : 0 < gkwF 2 d D :=
        lo.1.trans_le (f_partition_mono (d := d) incl)
      have sub : G ⊆ F := fun _ h => h.1
      have card : (G.ncard:ℝ) ≤ F.ncard := by exact_mod_cast Set.ncard_le_ncard sub
      change 0 ≤ 1-(G.ncard:ℝ)/gkwF 2 d D
      apply sub_nonneg.mpr
      apply (div_le_iff₀ fp).mpr
      simpa only [one_mul,gkwF] using card
    · filter_upwards [lower,Filter.eventually_ge_atTop (1:ℕ)] with d lo hd
      let F := gkwPartitions 2 d D (univ : Set (Vertex d))
      let G := {P ∈ F | typical ε P}
      let E := {P ∈ F | bad δ P}
      let f := gkwF 2 d D
      have fp : 0 < f := lo.1.trans_le (f_partition_mono (d := d) incl)
      have gsub : G ⊆ F := fun _ h => h.1
      have esc : F \ G ⊆ E := by
        intro P hp
        refine ⟨hp.1,?_⟩
        by_contra ng
        exact hp.2 ⟨hp.1,typical_if_not_bad hd hp.1 close δp ng⟩
      have card : (F.ncard:ℝ)-(G.ncard:ℝ) ≤ E.ncard := by
        have k := Set.ncard_le_ncard esc
        rw [Set.ncard_sdiff gsub] at k
        have h : (((F.ncard-G.ncard:ℕ):ℝ)) ≤ E.ncard := by exact_mod_cast k
        rwa [Nat.cast_sub (Set.ncard_le_ncard gsub)] at h
      change 1-(G.ncard:ℝ)/f ≤ (E.ncard:ℝ)/f
      rw [← div_self fp.ne',← sub_div]
      exact div_le_div_of_nonneg_right card fp.le
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub vanishes
  rw [sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun d => ?_)
  dsimp
  ring

end CubeTypical
