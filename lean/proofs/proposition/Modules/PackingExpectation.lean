import UniformVacancy

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

def clear (B : Packing d) : Set (V d) := (⋃₀ B)ᶜ

noncomputable def jointInd (U : Set (V d)) (B : Packing d) : ℝ :=
  if U ⊆ clear B then 1 else 0

noncomputable def expect (t : ℝ) (f : Packing d → ℝ) : ℝ :=
  (∑ B ∈ packs (∅ : Set (V d)), activity d t ^ B.ncard * f B) /
    gkwI (d := d) ∅ t

theorem clear_iff {B : Packing d} {U : Set (V d)} :
    U ⊆ clear B ↔ ∀ F ∈ B, Disjoint F U := by
  constructor
  · intro h F hF
    refine Set.disjoint_left.mpr fun x hx hU => ?_
    exact h hU (Set.mem_sUnion_of_mem hx hF)
  · intro h x hx hem
    obtain ⟨F,hF,memF⟩ := Set.mem_sUnion.mp hem
    exact Set.disjoint_left.mp (h F hF) memF hx

theorem valid_and_clear {B : Packing d} {U : Set (V d)} :
    gkwPack U B ↔ gkwPack ∅ B ∧ U ⊆ clear B := by
  rw [clear_iff]
  constructor
  · intro p
    exact ⟨⟨p.1,fun F hF => ⟨(p.2 F hF).1,by simp⟩⟩,fun F hF => (p.2 F hF).2⟩
  · rintro ⟨p,h⟩
    exact ⟨p.1,fun F hF => ⟨(p.2 F hF).1,h F hF⟩⟩

theorem expect_joint (t : ℝ) (U : Set (V d)) :
    expect t (jointInd U) = gkwI U t / gkwI (d := d) ∅ t := by
  have filt : (packs (∅ : Set (V d))).filter (fun B => U ⊆ clear B) = packs U := by
    ext B
    simp [valid_and_clear (U := U)]
  unfold expect
  congr 1
  rw [partition_as_sum, ← filt, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : U ⊆ clear B <;> simp [jointInd,h]

theorem expect_congr (t : ℝ) {f g : Packing d → ℝ} (h : ∀ B, f B = g B) :
    expect t f = expect t g := congrArg (expect t) (funext h)

theorem expect_mono (t : ℝ) (ht : 0 ≤ t) {f g : Packing d → ℝ}
    (h : ∀ B ∈ packs (∅ : Set (V d)), f B ≤ g B) : expect t f ≤ expect t g := by
  unfold expect
  apply (div_le_div_iff_of_pos_right (partition_positive _ t ht)).mpr
  exact Finset.sum_le_sum fun B hB =>
    mul_le_mul_of_nonneg_left (h B hB) (pow_nonneg (div_nonneg ht (Nat.cast_nonneg _)) _)

theorem expect_add (t : ℝ) (f g : Packing d → ℝ) :
    expect t (fun B => f B+g B) = expect t f+expect t g := by
  simp only [expect,mul_add,Finset.sum_add_distrib,add_div]

theorem expect_sub (t : ℝ) (f g : Packing d → ℝ) :
    expect t (fun B => f B-g B) = expect t f-expect t g := by
  simp only [expect,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem expect_scale (t c : ℝ) (f : Packing d → ℝ) :
    expect t (fun B => c*f B) = c*expect t f := by
  unfold expect
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_sum (t : ℝ) {ι : Type*} (S : Finset ι) (f : ι → Packing d → ℝ) :
    expect t (fun B => ∑ i ∈ S, f i B) = ∑ i ∈ S, expect t (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem expect_one (t : ℝ) (ht : 0 ≤ t) : expect (d := d) t (fun _ => 1) = 1 := by
  simp only [expect,mul_one, ← partition_as_sum, div_self (partition_positive _ t ht).ne']

theorem jointInd_unit (U : Set (V d)) (B : Packing d) : jointInd U B ∈ Set.Icc (0:ℝ) 1 := by
  unfold jointInd
  split <;> norm_num

theorem jointInd_mul (U W : Set (V d)) (B : Packing d) :
    jointInd U B * jointInd W B = jointInd (U ∪ W) B := by
  by_cases h : U ⊆ clear B <;> by_cases k : W ⊆ clear B <;>
    simp [jointInd,Set.union_subset_iff,h,k]

end SquarePacking
