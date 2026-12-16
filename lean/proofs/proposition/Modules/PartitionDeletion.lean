import PackingDeletion

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

noncomputable def activity (d : ℕ) (t : ℝ) : ℝ := t / Nat.choose d 2

noncomputable def packs (U : Set (V d)) : Finset (Packing d) :=
  Finset.univ.filter (gkwPack U)

noncomputable def squares (U : Set (V d)) (v : V d) : Finset (Set (V d)) :=
  Finset.univ.filter (around U v)

@[simp] theorem mem_packs {U : Set (V d)} {B : Packing d} :
    B ∈ packs U ↔ gkwPack U B := by simp [packs]

@[simp] theorem mem_squares {U : Set (V d)} {v : V d} {F : Set (V d)} :
    F ∈ squares U v ↔ around U v F := by simp [squares]

theorem partition_as_sum (U : Set (V d)) (t : ℝ) :
    gkwI U t = ∑ B ∈ packs U, activity d t ^ B.ncard := by
  simp [gkwI, packs, activity, Finset.sum_filter]

theorem partition_positive (U : Set (V d)) (t : ℝ) (ht : 0 ≤ t) :
    0 < gkwI U t := by
  rw [partition_as_sum]
  have h0 : (∅ : Packing d) ∈ packs U := by
    refine mem_packs.mpr ⟨?_, ?_⟩
    · simp [Set.Pairwise]
    · simp
  have bound := Finset.single_le_sum
    (f := fun B : Packing d => activity d t ^ B.ncard)
    (fun B _ => pow_nonneg (div_nonneg ht (Nat.cast_nonneg _)) _) h0
  simp only [Set.ncard_empty, pow_zero] at bound
  exact lt_of_lt_of_le zero_lt_one bound

theorem avoiding_packs (U : Set (V d)) (v : V d) :
    (packs U).filter (fun B => ¬packed v B) = packs (insert v U) := by
  ext B
  simp [pack_avoid_insert]

theorem covered_sum (U : Set (V d)) (v : V d) (t : ℝ) :
    (∑ B ∈ (packs U).filter (packed v), activity d t ^ B.ncard) =
      ∑ F ∈ squares U v, activity d t * gkwI (U ∪ F) t := by
  simp only [partition_as_sum, Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun pair _ => insert pair.1 pair.2) ?_ ?_ ?_ ?_
  · rintro ⟨F,B⟩ hp
    obtain ⟨hF,hB⟩ := Finset.mem_sigma.mp hp
    have square := mem_squares.mp hF
    exact Finset.mem_filter.mpr ⟨mem_packs.mpr (square_insert square (mem_packs.mp hB)).2,
      ⟨F,Set.mem_insert _ _,square.2.1⟩⟩
  · rintro ⟨F,B⟩ hp ⟨G,C⟩ hq eq
    obtain ⟨hF,hB⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hG,hC⟩ := Finset.mem_sigma.mp hq
    have squareF := mem_squares.mp hF
    have squareG := mem_squares.mp hG
    have hpack := square_insert squareF (mem_packs.mp hB)
    change insert F B = insert G C at eq
    have inG : G ∈ insert F B := eq ▸ Set.mem_insert G C
    have fg := covering_part_unique hpack.2 (Set.mem_insert F B) inG squareF.2.1 squareG.2.1
    subst G
    have erase (X : Packing d) (h : F ∉ X) : insert F X \ {F} = X := by
      rw [Set.insert_sdiff_of_mem _ (Set.mem_singleton _), Set.sdiff_singleton_eq_self h]
    have both := congrArg (fun X : Packing d => X \ {F}) eq
    change insert F B \ {F} = insert F C \ {F} at both
    rw [erase _ hpack.1, erase _ (square_insert squareG (mem_packs.mp hC)).1] at both
    change B = C at both
    subst C
    rfl
  · intro B covered
    obtain ⟨valid,F,here,inF⟩ := Finset.mem_filter.mp covered
    obtain ⟨square,remaining⟩ := square_remove (mem_packs.mp valid) here inF
    refine ⟨⟨F,B \ {F}⟩, Finset.mem_sigma.mpr ⟨mem_squares.mpr square,mem_packs.mpr remaining⟩, ?_⟩
    exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem here)
  · rintro ⟨F,B⟩ hp
    obtain ⟨hF,hB⟩ := Finset.mem_sigma.mp hp
    have absent := (square_insert (mem_squares.mp hF) (mem_packs.mp hB)).1
    rw [Set.ncard_insert_of_notMem absent, pow_succ']

theorem partition_deletion (U : Set (V d)) (v : V d) (t : ℝ) :
    gkwI U t = gkwI (insert v U) t +
      ∑ F ∈ squares U v, activity d t * gkwI (U ∪ F) t := by
  rw [← covered_sum, partition_as_sum U, ← Finset.sum_filter_add_sum_filter_not _ (packed v),
    avoiding_packs, ← partition_as_sum, add_comm]

end SquarePacking
