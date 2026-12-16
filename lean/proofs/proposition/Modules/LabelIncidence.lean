import UniformLabels

namespace SquareCount

open CubePartitions Set Finset
open scoped Classical BigOperators

variable {d k b : ℕ} {A : Set (V d)}

noncomputable def labelsAt (k : ℕ) (A : Set (V d)) (v : V d) : Finset (labels A k) :=
  Finset.univ.filter (fun L => v ∈ labelSupport A L)

theorem edge_pair_degree (v : V d) :
    ((edgePairs A).filter fun P => v ∈ support P).card ≤ d*(cubes A 1).card := by
  have sub : ((edgePairs A).filter fun P => v ∈ support P) ⊆
      ((through A 1 v) ×ˢ (cubes A 1)).image (fun p => ({p.1,p.2} : Finset _)) := by
    intro P hp
    obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hp
    obtain ⟨e,f,he,hf,_,_,rfl⟩ := pair_shape hv
    rw [support_pair] at hv'
    rcases hv' with h | h
    · exact Finset.mem_image.mpr ⟨(e,f),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨he,h⟩,hf⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨(f,e),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hf,h⟩,he⟩,Finset.pair_comm _ _⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product] at h
  exact h.trans (Nat.mul_le_mul_right _ (by simpa using through_bound A 1 v))

theorem edge_pair_codegree (v w : V d) (ne : v ≠ w) :
    ((edgePairs A).filter fun P => v ∈ support P ∧ w ∈ support P).card ≤
      (cubes A 1).card + d*d := by
  let one := (((through A 1 v).filter fun e => w ∈ e) ×ˢ cubes A 1).image
    (fun p => ({p.1,p.2} : Finset _))
  let two := (through A 1 v ×ˢ through A 1 w).image
    (fun p => ({p.1,p.2} : Finset _))
  have sub : ((edgePairs A).filter fun P => v ∈ support P ∧ w ∈ support P) ⊆ one ∪ two := by
    intro P hp
    obtain ⟨hp,hv,hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨e,f,he,hf,_,_,rfl⟩ := pair_shape hp
    rw [support_pair] at hv hw
    rcases hv with ev | fv <;> rcases hw with ew | fw
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e,f),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,ev⟩,ew⟩,hf⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e,f),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨he,ev⟩,Finset.mem_filter.mpr ⟨hf,fw⟩⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f,e),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hf,fv⟩,Finset.mem_filter.mpr ⟨he,ew⟩⟩,Finset.pair_comm _ _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(f,e),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,fv⟩,fw⟩,he⟩,Finset.pair_comm _ _⟩)
  have one_le : one.card ≤ (cubes A 1).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h : ((through A 1 v).filter fun e => w ∈ e).card ≤ 1 := by
      simpa using through_pair_bound A 1 ne
    exact (Nat.mul_le_mul_right _ h).trans_eq (one_mul _)
  have two_le : two.card ≤ d*d := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (by simpa using through_bound A 1 v) (by simpa using through_bound A 1 w)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add one_le two_le))

theorem card_subtype_filter {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) :
    ((Finset.univ : Finset ↥s).filter fun x => p x.1).card = (s.filter p).card := by
  let e : ↥((Finset.univ : Finset ↥s).filter fun x => p x.1) ≃ ↥(s.filter p) :=
    { toFun := fun x => ⟨x.1.1,Finset.mem_filter.mpr ⟨x.1.2,(Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun y => ⟨⟨y.1,(Finset.mem_filter.mp y.2).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp y.2).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem label_filter_card (k : ℕ) (test : Set (V d) → Prop) :
    (Finset.univ.filter fun L : labels A k => test (labelSupport A L)).card =
      ((edgePairs A).filter fun P => test (support P)).card +
        ((cubes A 2).filter test).card*k := by
  let L := (Finset.univ : Finset ↥(edgePairs A)).filter fun P => test (support P.1)
  let C := (Finset.univ : Finset ↥(cubes A 2)).filter fun Q => test Q.1
  let R : Finset (↥(cubes A 2) × Fin k) := C ×ˢ Finset.univ
  have eq : (Finset.univ.filter fun L : labels A k => test (labelSupport A L)) =
      L.disjSum R := by
    ext x
    cases x with
    | inl P => rw [Finset.mem_filter_univ]; simp [L,labelSupport]
    | inr Q =>
      obtain ⟨Q,i⟩ := Q
      rw [Finset.mem_filter_univ]
      simp [R,C,labelSupport]
  rw [eq,Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  rw [card_subtype_filter (edgePairs A) (fun P => test (support P)),
    card_subtype_filter (cubes A 2) test]

end SquareCount
