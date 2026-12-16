import Vacancy

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

noncomputable def allSquares (d : ℕ) : Finset (Set (V d)) :=
  Finset.univ.filter (fun F => gkwCube F 2)

@[simp] theorem mem_allSquares {F : Set (V d)} :
    F ∈ allSquares d ↔ gkwCube F 2 := by simp [allSquares]

theorem hasDeriv_partition (U : Set (V d)) (t : ℝ) :
    HasDerivAt (gkwI U)
      ((∑ B ∈ packs U, B.ncard * activity d t ^ (B.ncard-1)) / (d.choose 2:ℝ)) t := by
  unfold gkwI
  suffices HasDerivAt (fun u => ∑ B ∈ packs U, activity d u ^ B.ncard)
      ((∑ B ∈ packs U, B.ncard * activity d t ^ (B.ncard-1)) / (d.choose 2:ℝ)) t by
    convert this using 1
    funext u
    exact partition_as_sum U u
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro B _
  have base : HasDerivAt (activity d) (1 / (d.choose 2:ℝ)) t :=
    (hasDerivAt_id t).div_const _
  convert base.fun_pow B.ncard using 1
  ring

private theorem empty_pack_member (F : Set (V d)) {B : Packing d}
    (p : gkwPack ∅ B) (h : F ∈ B) :
    gkwPack F (B \ {F}) := by
  refine ⟨p.1.mono Set.sdiff_subset,?_⟩
  rintro G ⟨g,gne⟩
  exact ⟨(p.2 G g).1,p.1 g h (fun eq => gne (Set.mem_singleton_iff.mpr eq))⟩

private theorem empty_pack_extend (F : Set (V d)) (cube : gkwCube F 2)
    {B : Packing d} (p : gkwPack F B) :
    F ∉ B ∧ gkwPack ∅ (insert F B) := by
  obtain ⟨S,v,card,eq⟩ := cube
  have hv : v ∈ F := by rw [eq]; exact fun _ _ => rfl
  have perm : gkwPack ((∅ : Set (V d)) ∪ F) B := by simpa only [Set.empty_union] using p
  exact square_insert ⟨⟨S,v,card,eq⟩,hv,by simp⟩ perm

theorem marked_sum (t : ℝ) :
    (∑ B ∈ packs (∅ : Set (V d)), B.ncard * activity d t ^ (B.ncard-1)) =
      ∑ F ∈ allSquares d, gkwI F t := by
  let P := packs (∅ : Set (V d))
  change (∑ B ∈ P, B.ncard * activity d t ^ (B.ncard-1)) = _
  simp only [partition_as_sum]
  rw [Finset.sum_sigma']
  have lhs :
      (∑ B ∈ P, B.ncard * activity d t ^ (B.ncard-1)) =
        ∑ pair ∈ P.sigma (fun B => (Set.toFinite B).toFinset), activity d t ^ (pair.1.ncard-1) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro B _
    simp only [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card]
  rw [lhs]
  refine Finset.sum_bij (fun pair _ => ⟨pair.2,pair.1 \ {pair.2}⟩) ?_ ?_ ?_ ?_
  · rintro ⟨B,F⟩ h
    obtain ⟨hB,hF⟩ := Finset.mem_sigma.mp h
    have p := mem_packs.mp hB
    have member := (Set.Finite.mem_toFinset _).mp hF
    exact Finset.mem_sigma.mpr ⟨mem_allSquares.mpr (p.2 F member).1,
      mem_packs.mpr (empty_pack_member F p member)⟩
  · rintro ⟨B,F⟩ h ⟨C,G⟩ k eq
    obtain ⟨_,hF⟩ := Finset.mem_sigma.mp h
    obtain ⟨_,hG⟩ := Finset.mem_sigma.mp k
    have fg : F = G := congrArg Sigma.fst eq
    subst G
    have remaining : B \ {F} = C \ {F} := congrArg (fun p : Σ _ : Set (V d), Packing d => p.2) eq
    have restored (X : Packing d) (hx : F ∈ X) : insert F (X \ {F}) = X :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hx)
    have bc : B = C := by
      rw [← restored B ((Set.Finite.mem_toFinset _).mp hF), ← restored C ((Set.Finite.mem_toFinset _).mp hG), remaining]
    subst C
    rfl
  · rintro ⟨F,B⟩ h
    obtain ⟨hF,hB⟩ := Finset.mem_sigma.mp h
    obtain ⟨absent,p⟩ := empty_pack_extend F (mem_allSquares.mp hF) (mem_packs.mp hB)
    refine ⟨⟨insert F B,F⟩, Finset.mem_sigma.mpr ⟨mem_packs.mpr p,?_⟩,?_⟩
    · apply (Set.Finite.mem_toFinset _).mpr
      exact Set.mem_insert _ _
    have erased : insert F B \ {F} = B := by
      rw [Set.insert_sdiff_of_mem _ (Set.mem_singleton _), Set.sdiff_singleton_eq_self absent]
    exact congrArg (fun X : Packing d => (⟨F,X⟩ : Σ _ : Set (V d), Packing d)) erased
  · rintro ⟨B,F⟩ h
    obtain ⟨_,hF⟩ := Finset.mem_sigma.mp h
    rw [Set.ncard_sdiff_singleton_of_mem ((Set.Finite.mem_toFinset _).mp hF)]

theorem hasDeriv_partition_log (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun u => Real.log (gkwI (d := d) ∅ u))
      ((∑ F ∈ allSquares d, gkwI F t / gkwI (d := d) ∅ t) / (d.choose 2:ℝ)) t := by
  have base := (hasDeriv_partition (∅ : Set (V d)) t).log (partition_positive _ t ht).ne'
  rw [marked_sum] at base
  rw [← Finset.sum_div, div_right_comm]
  exact base

end SquarePacking
