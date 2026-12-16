import PriorityOrder

namespace LabeledMatching

open Finset Set
open scoped Classical BigOperators

variable {N q : ℕ}

noncomputable def slice (v : Fin N) (x : Fin q) : Finset (Fin N → Fin q) :=
  Finset.univ.filter fun z => z v = x

theorem box_card (v : Fin N) (x : Fin q) (U : Finset (Fin N)) (hv : v ∉ U) :
    ((slice v x).filter fun z => eligible z v U).card =
      (x.val+1)^U.card * q^(N-1-U.card) := by
  let B (i : Fin N) : Finset (Fin q) :=
    if i = v then {x} else if i ∈ U then Finset.Iic x else Finset.univ
  have eq : (slice v x).filter (fun z => eligible z v U) = Fintype.piFinset B := by
    ext z
    simp only [slice,Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨atV,all⟩ i
      by_cases h : i = v
      · subst i
        simp [B,atV]
      · by_cases hU : i ∈ U
        · simpa [B,h,hU,atV] using all i hU
        · simp [B,h,hU]
    · intro all
      have hv' : z v = x := by simpa [B] using all v
      refine ⟨hv',?_⟩
      intro w hw
      have ne : w ≠ v := fun eq => hv (eq ▸ hw)
      simpa [B,ne,hw,hv'] using all w
  rw [eq,Fintype.card_piFinset]
  have each (i : Fin N) : (B i).card =
      (if i ∈ U then x.val+1 else 1) * (if i ∈ insert v U then 1 else q) := by
    by_cases h : i = v
    · subst i
      simp [B,hv]
    · by_cases hU : i ∈ U
      · simp [B,h,hU,Fin.card_Iic]
      · simp [B,h,hU]
  simp_rw [each,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_mem_eq]
  have second : (∏ i : Fin N, if i ∈ insert v U then 1 else q) =
      ∏ _i ∈ (insert v U)ᶜ, q := by
    symm
    rw [← Finset.prod_ite_mem_eq]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ insert v U
    · have non : i ∉ (insert v U)ᶜ := fun hi => Finset.mem_compl.mp hi h
      rw [ite_eq_right non,ite_eq_left h]
    · have yes : i ∈ (insert v U)ᶜ := Finset.mem_compl.mpr h
      rw [ite_eq_left yes,ite_eq_right h]
  rw [second,Finset.prod_const,Finset.prod_const,Finset.card_compl,Fintype.card_fin,
    Finset.card_insert_of_notMem hv]
  congr 2
  omega

theorem eligible_union {z : Fin N → Fin q} {v : Fin N} {U V : Finset (Fin N)} :
    eligible z v (U ∪ V) ↔ eligible z v U ∧ eligible z v V := by
  unfold eligible
  simp only [Finset.mem_union]
  exact ⟨fun h => ⟨fun w hw => h w (Or.inl hw),fun w hw => h w (Or.inr hw)⟩,
    fun ⟨h,g⟩ w hw => hw.elim (h w) (g w)⟩

theorem box_ratio (v : Fin N) (x : Fin q) (U : Finset (Fin N)) (hv : v ∉ U) :
    (((slice v x).filter fun z => eligible z v U).card : ℝ) / (q:ℝ)^N =
      (((x.val:ℝ)+1)/q)^U.card / q := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from Nat.zero_lt_of_lt x.isLt)
  have card : (insert v U).card ≤ N := by simpa using Finset.card_le_card (Finset.subset_univ (insert v U))
  rw [Finset.card_insert_of_notMem hv] at card
  have sum : U.card + (N-1-U.card) + 1 = N := by omega
  rw [box_card v x U hv,Nat.cast_mul, Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_pow,div_pow]
  have factor : (q:ℝ)^N = (q:ℝ)^U.card*(q:ℝ)^(N-1-U.card)*q := by
    calc
      _ = (q:ℝ)^(U.card+(N-1-U.card)+1) := congrArg (fun n : ℕ => (q:ℝ)^n) sum.symm
      _ = _ := by rw [pow_succ,pow_add]
  rw [factor]
  have hq := qp.ne'
  field_simp

end LabeledMatching
