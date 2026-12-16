import LargeRecovery

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d : ℕ}

def LargeCollections (A : Set (Vertex d)) : Set (Parts d) :=
  {Q | (∀ C ∈ Q, ∃ r ≥ 3, gkwCube C r) ∧ Q.Pairwise Disjoint ∧ parityPart (⋃₀ Q) 0 = A}

noncomputable def codeDomain (A : Set (Vertex d)) (Q : LargeCollections A) :
    Finset (Vertex d) := (allRecords Q.1 Q.2.1).image Prod.fst

theorem code_card {A : Set (Vertex d)} (Q : LargeCollections A) :
    (codeDomain A Q).card = (allRecords Q.1 Q.2.1).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  rcases x with ⟨v,i⟩
  rcases y with ⟨w,j⟩
  change v = w at eq
  subst w
  exact Prod.ext rfl (records_single_valued Q.2.2.1 hx hy)

theorem code_subset {A : Set (Vertex d)} (Q : LargeCollections A) :
    codeDomain A Q ⊆ (Set.toFinite A).toFinset := by
  intro v hv
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  rcases e with ⟨v,i⟩
  have inside := record_even he
  rw [Q.2.2.2] at inside
  simpa using inside

noncomputable def label {A : Set (Vertex d)} (Q : LargeCollections A)
    (v : ↥(codeDomain A Q)) : Fin d :=
  (Finset.mem_image.mp v.2).choose.2

theorem label_mem {A : Set (Vertex d)} (Q : LargeCollections A)
    (v : ↥(codeDomain A Q)) : (v.1,label Q v) ∈ allRecords Q.1 Q.2.1 := by
  obtain ⟨mem,eq⟩ := (Finset.mem_image.mp v.2).choose_spec
  rw [← eq]
  exact mem

theorem code_recovers {A : Set (Vertex d)} (Q : LargeCollections A) :
    (allRecords Q.1 Q.2.1 : Set (Vertex d × Fin d)) =
      Set.range (fun v : ↥(codeDomain A Q) => (v.1,label Q v)) := by
  ext ⟨v,i⟩
  constructor
  · intro hi
    let j : ↥(codeDomain A Q) := ⟨v,Finset.mem_image.mpr ⟨(v,i),hi,rfl⟩⟩
    exact ⟨j,Prod.ext rfl (records_single_valued Q.2.2.1 (label_mem Q j) hi)⟩
  · rintro ⟨j,h⟩
    rw [← h]
    exact label_mem Q j

noncomputable def recordSpace {α : Type*} [DecidableEq α] (U : Finset α) (d m : ℕ) :=
  Σ S : {S : Finset α // S ∈ U.powerset.filter (fun S => S.card ≤ m)}, ↥S.1 → Fin d

theorem card_record_space {α : Type*} [DecidableEq α] (U : Finset α) (d m : ℕ) :
    Nat.card (recordSpace U d m) ≤ 2^U.card * d^m ∨ d = 0 := by
  by_cases hd : d = 0
  · exact Or.inr hd
  left
  unfold recordSpace
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  have each : ∀ S : {S : Finset α // S ∈ U.powerset.filter (fun S => S.card ≤ m)},
      d^S.1.card ≤ d^m := fun S =>
    Nat.pow_le_pow_right (Nat.pos_of_ne_zero hd) (Finset.mem_filter.mp S.2).2
  calc
    _ ≤ ∑ _S : {S : Finset α // S ∈ U.powerset.filter (fun S => S.card ≤ m)}, d^m :=
      Finset.sum_le_sum fun S _ => each S
    _ = (U.powerset.filter fun S => S.card ≤ m).card*d^m := by simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [← Finset.card_powerset]
      exact Finset.card_filter_le _ _

theorem collections_bound {A : Set (Vertex d)} (hd : 0 < d) :
    (LargeCollections A).ncard ≤ 2^A.ncard * d^(3*A.ncard/4) := by
  let T := (Set.toFinite A).toFinset
  let m := 3*A.ncard/4
  let encode (Q : LargeCollections A) : recordSpace T d m :=
    ⟨⟨codeDomain A Q,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (code_subset Q),by
        have s := records_size (large := Q.2.1) Q.2.2.1
        have tgt := congrArg Set.ncard Q.2.2.2
        have hc := code_card Q
        dsimp [m]
        omega⟩⟩,label Q⟩
  have injective : Function.Injective encode := by
    intro Q R eq
    apply Subtype.ext
    have eq' : (allRecords Q.1 Q.2.1 : Set (Vertex d × Fin d)) =
        (allRecords R.1 R.2.1 : Set (Vertex d × Fin d)) := by
      rw [code_recovers,code_recovers]
      change (fun x : recordSpace T d m =>
        Set.range (fun v : ↥x.1.1 => (v.1,x.2 v))) (encode Q) =
        (fun x : recordSpace T d m =>
        Set.range (fun v : ↥x.1.1 => (v.1,x.2 v))) (encode R)
      rw [eq]
    exact records_injective Q.2.2.1 R.2.2.1 (Finset.coe_injective eq')
  let _ : Finite (recordSpace T d m) := by unfold recordSpace; infer_instance
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective encode injective).trans ?_
  have bound := (card_record_space T d m).resolve_right hd.ne'
  rwa [← Set.ncard_eq_toFinset_card] at bound

end CubePartitions
