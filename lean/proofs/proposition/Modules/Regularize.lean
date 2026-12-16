import Marginals

namespace NearPerfect

open Finset
open scoped Classical

theorem fill_capacity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℕ) (q : ℕ) (le : ∑ i, r i ≤ Fintype.card κ * q) :
    ∃ A : ι → κ → ℕ, (∀ i, ∑ j, A i j = r i) ∧ (∀ j, ∑ i, A i j ≤ q) := by
  let r' : Option ι → ℕ := fun i => i.elim (Fintype.card κ*q - ∑ i, r i) r
  have eq : (∑ i, r' i) = ∑ _j : κ, q := by
    rw [Fintype.sum_option,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    dsimp [r']
    omega
  obtain ⟨B,rb,cb⟩ := matrix_with_marginals r' (fun _ : κ => q) eq
  refine ⟨fun i j => B (some i) j,fun i => rb (some i),?_⟩
  intro j
  have h := cb j
  rw [Fintype.sum_option] at h
  change (∑ i, B (some i) j) ≤ q
  omega

noncomputable def oldMatrix {b : ℕ} (E : Finset (Fin b × Fin b)) : Fin b → Fin b → ℕ :=
  fun i j => if (i,j) ∈ E then 1 else 0

theorem old_row {b : ℕ} (E : Finset (Fin b × Fin b)) (i : Fin b) :
    ∑ j, oldMatrix E i j = (E.filter fun e => e.1 = i).card := by
  unfold oldMatrix
  rw [Finset.sum_boole,Nat.cast_id]
  refine Finset.card_bij (fun j _ => (i,j)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩
  · intro x _ y _ h
    exact congrArg Prod.snd h
  · rintro ⟨j,k⟩ h
    obtain ⟨mem,rfl⟩ := Finset.mem_filter.mp h
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,rfl⟩

theorem old_col {b : ℕ} (E : Finset (Fin b × Fin b)) (j : Fin b) :
    ∑ i, oldMatrix E i j = (E.filter fun e => e.2 = j).card := by
  unfold oldMatrix
  rw [Finset.sum_boole,Nat.cast_id]
  refine Finset.card_bij (fun i _ => (i,j)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · rintro ⟨i,k⟩ h
    obtain ⟨mem,rfl⟩ := Finset.mem_filter.mp h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,rfl⟩

theorem old_total {b : ℕ} (E : Finset (Fin b × Fin b)) :
    (∑ i, ∑ j, oldMatrix E i j) = E.card := by
  rw [← Finset.sum_product Finset.univ Finset.univ (fun e : Fin b × Fin b => oldMatrix E e.1 e.2)]
  simp only [oldMatrix,Finset.univ_product_univ,Finset.sum_boole,Nat.cast_id]
  exact congrArg Finset.card (by ext e; simp)

theorem ceiling_budget (L q : ℕ) (hq : 0 < q) :
    L ≤ ((L+q-1)/q)*q := by
  have eq := Nat.div_add_mod (L+q-1) q
  have mod := Nat.mod_lt (L+q-1) hq
  rw [Nat.mul_comm] at eq
  omega

theorem regularize (b q : ℕ) (hq : 0 < q) (E : Finset (Fin b × Fin b))
    (row : ∀ i, (E.filter fun e => e.1=i).card ≤ q)
    (col : ∀ j, (E.filter fun e => e.2=j).card ≤ q) :
    let a := (b*q-E.card+q-1)/q
    ∃ A : Matrix (Fin b ⊕ Fin a) (Fin b ⊕ Fin a) ℕ,
      (∀ i j, A (Sum.inl i) (Sum.inl j) = oldMatrix E i j) ∧
      (∀ i, ∑ j, A i j = q) ∧ (∀ j, ∑ i, A i j = q) := by
  let a := (b*q-E.card+q-1)/q
  let r := fun i => q - ∑ j, oldMatrix E i j
  let c := fun j => q - ∑ i, oldMatrix E i j
  have rLe (i : Fin b) : (∑ j, oldMatrix E i j) ≤ q := by rw [old_row]; exact row i
  have cLe (j : Fin b) : (∑ i, oldMatrix E i j) ≤ q := by rw [old_col]; exact col j
  have rSum : ∑ i, r i = b*q-E.card := by
    dsimp [r]
    rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => rLe i),old_total]
    simp [Finset.sum_const]
  have cSum : ∑ j, c j = b*q-E.card := by
    dsimp [c]
    rw [Finset.sum_tsub_distrib Finset.univ (fun j _ => cLe j),Finset.sum_comm,old_total]
    simp [Finset.sum_const]
  have cap : b*q-E.card ≤ Fintype.card (Fin a)*q := by
    rw [Fintype.card_fin]
    exact ceiling_budget _ _ hq
  obtain ⟨L,lr,lc⟩ := fill_capacity (κ := Fin a) r q (rSum ▸ cap)
  obtain ⟨R,rr,rc⟩ := fill_capacity (κ := Fin a) c q (cSum ▸ cap)
  let nrow := fun x : Fin a => q - ∑ j, R j x
  let ncol := fun y : Fin a => q - ∑ i, L i y
  have totals : ∑ x, nrow x = ∑ y, ncol y := by
    dsimp [nrow,ncol]
    rw [Finset.sum_tsub_distrib Finset.univ (fun x _ => rc x),Finset.sum_tsub_distrib Finset.univ (fun y _ => lc y)]
    rw [Finset.sum_comm (f := fun x j => R j x),Finset.sum_comm (f := fun y i => L i y)]
    simp only [rr,lr,cSum,rSum]
  obtain ⟨W,wr,wc⟩ := matrix_with_marginals nrow ncol totals
  let A : Matrix (Fin b ⊕ Fin a) (Fin b ⊕ Fin a) ℕ := fun i j =>
    match i,j with
    | Sum.inl i, Sum.inl j => oldMatrix E i j
    | Sum.inl i, Sum.inr j => L i j
    | Sum.inr i, Sum.inl j => R j i
    | Sum.inr i, Sum.inr j => W i j
  refine ⟨A,fun _ _ => rfl,?_,?_⟩
  · intro i
    rw [Fintype.sum_sum_type]
    cases i with
    | inl i =>
        change (∑ j,oldMatrix E i j) + ∑ j,L i j = _
        rw [lr]
        exact Nat.add_sub_of_le (rLe i)
    | inr i =>
        change (∑ j,R j i) + ∑ j,W i j = _
        rw [wr]
        exact Nat.add_sub_of_le (rc i)
  · intro j
    rw [Fintype.sum_sum_type]
    cases j with
    | inl j =>
        change (∑ i,oldMatrix E i j) + ∑ i,R j i = _
        rw [rr]
        exact Nat.add_sub_of_le (cLe j)
    | inr j =>
        change (∑ i,L i j) + ∑ i,W i j = _
        rw [wc]
        exact Nat.add_sub_of_le (lc j)

end NearPerfect
