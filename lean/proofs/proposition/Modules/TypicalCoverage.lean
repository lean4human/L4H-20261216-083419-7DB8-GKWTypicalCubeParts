import TypicalSmall
import TailBound

namespace CubeTypical

open CubePartitions Set Finset Filter Topology
open scoped Classical BigOperators

noncomputable def coverageIndex {d : ℕ} (P : Parts d) : ℕ :=
  (parityPart (⋃₀ largeParts P) 0).ncard

theorem index_spec {d : ℕ} {P : Parts d}
    (hP : P ∈ gkwPartitions 2 d Set.univ Set.univ) :
    P ∈ CountingFamily d (coverageIndex P) :=
  ⟨hP,coverage_balanced (hP.2.1.mono (fun _ h => h.1)) (fun _ h => h.2)⟩

theorem index_bounded {d : ℕ} (hd : 0 < d) (P : Parts d) :
    coverageIndex P ≤ 2^(d-1) := by
  have le : coverageIndex P ≤ (parityPart (Set.univ : Set (Vertex d)) 0).ncard :=
    Set.ncard_le_ncard (fun _ h => ⟨Set.mem_univ _,h.2⟩)
  exact le.trans_eq (full_parity hd 0 (by decide))

theorem coverage_eq {d : ℕ} {P : Parts d}
    (hP : P ∈ gkwPartitions 2 d Set.univ Set.univ) :
    gkwCovered P (Set.Ici 3) = 2*coverageIndex P := by
  have card := SquareCount.total_of_balanced (index_spec hP).2
  exact (congrArg Set.ncard (large_cover_eq P)).trans card

theorem count_over_cover {d : ℕ} (S : Set (Parts d)) (J : Finset ℕ)
    (maps : ∀ P ∈ S, coverageIndex P ∈ J) (G : ℕ → ℝ)
    (fiber : ∀ T ∈ J, ({P ∈ S | coverageIndex P = T}.ncard:ℝ) ≤ G T) :
    (S.ncard:ℝ) ≤ ∑ T ∈ J,G T := by
  let F := (Set.toFinite S).toFinset
  have mp : (↑F : Set (Parts d)).MapsTo coverageIndex (↑J : Set ℕ) := by
    intro P hP
    exact maps P (by simpa [F] using hP)
  have h := Finset.card_eq_sum_card_fiberwise mp
  have eq (T : ℕ) :
      (F.filter (fun P => coverageIndex P = T)).card = {P ∈ S | coverageIndex P = T}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext P
    simp [F]
  simp_rw [eq] at h
  have cast : (S.ncard:ℝ) = ∑ T ∈ J, ({P ∈ S | coverageIndex P = T}.ncard:ℝ) := by
    rw [Set.ncard_eq_toFinset_card S]
    exact_mod_cast h
  rw [cast]
  exact Finset.sum_le_sum fiber

theorem tail_count {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ({P ∈ gkwPartitions 2 d Set.univ Set.univ | m ≤ coverageIndex P}.ncard:ℝ) ≤
      ∑ T ∈ Finset.Icc m (2^(d-1)),gkwFT d T := by
  apply count_over_cover
  · intro P hP
    exact Finset.mem_Icc.mpr ⟨hP.2,index_bounded hd P⟩
  · intro T _
    have subset : {P ∈ {P ∈ gkwPartitions 2 d Set.univ Set.univ | m ≤ coverageIndex P} |
        coverageIndex P = T} ⊆ CountingFamily d T := by
      intro P hP
      have spec := index_spec hP.1.1
      rwa [hP.2] at spec
    rw [counting_target]
    exact_mod_cast Set.ncard_le_ncard subset

theorem small_cover_count {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (E : Parts d → Prop) :
    ({P ∈ gkwPartitions 2 d Set.univ Set.univ | coverageIndex P < m ∧ E (unpack P)}.ncard:ℝ) ≤
      ({Q ∈ gkwPartitions 2 d {0,1,2} Set.univ | E Q}.ncard:ℝ) *
        ∑ T ∈ (Finset.range m).filter (· ≤ 2^(d-1)),
          ((2^(d-1)).choose T:ℝ) * ((2:ℝ)^T * (d:ℝ)^(3*T/4:ℕ)) := by
  let S := {P ∈ gkwPartitions 2 d Set.univ Set.univ | coverageIndex P < m ∧ E (unpack P)}
  let J := (Finset.range m).filter (· ≤ 2^(d-1))
  let A := {Q ∈ gkwPartitions 2 d {0,1,2} Set.univ | E Q}
  let w (T : ℕ) := ((2^(d-1)).choose T:ℝ)*((2:ℝ)^T*(d:ℝ)^(3*T/4:ℕ))
  change (S.ncard:ℝ) ≤ (A.ncard:ℝ)*∑ T ∈ J,w T
  rw [Finset.mul_sum]
  apply count_over_cover S J
  · intro P hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hP.2.1,index_bounded (by omega) P⟩
  · intro T _
    let F := {P ∈ S | coverageIndex P = T}
    have mp : Set.MapsTo unpack F A := by
      intro P hP
      exact ⟨unpack_valid hP.1.1,hP.1.2.2⟩
    apply fiber_sum_card F unpack A mp
    intro Q _
    have subset : {P ∈ F | unpack P = Q} ⊆ {P ∈ CountingFamily d T | unpack P = Q} := by
      intro P hP
      have spec := index_spec hP.1.1.1
      rw [hP.1.2] at spec
      exact ⟨spec,hP.2⟩
    exact (show (({P ∈ F | unpack P = Q}).ncard:ℝ) ≤
      ({P ∈ CountingFamily d T | unpack P = Q}).ncard by exact_mod_cast Set.ncard_le_ncard subset).trans
      (unpack_fiber hd Q)

end CubeTypical
