import PackingExpectation

namespace SquarePacking

open Set Finset
open scoped Classical

variable {d : ℕ}

noncomputable def centered (p : ℝ) (v : V d) (B : Packing d) : ℝ :=
  jointInd {v} B-p

theorem centered_covariance (t p ε : ℝ) (hp : p ∈ Set.Icc 0 1)
    (eps : 0 ≤ ε) (joint : ∀ U : Set (V d), U.ncard ≤ 3 →
      |expect t (jointInd U) - p^U.ncard| ≤ ε)
    (S : Set (V d)) (hS : S.ncard ≤ 1) (u v : V d) (hu : u ∉ S) (hv : v ∉ S)
    (ne : u ≠ v) :
    expect t (fun B => jointInd S B * (centered p u B * centered p v B)) ≤ 4*ε := by
  have mult (a : V d) (U : Set (V d)) (B : Packing d) :
      jointInd U B * jointInd {a} B = jointInd (insert a U) B := by
    rw [jointInd_mul]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    exact or_comm
  have h : v ∉ insert u S := by
    intro mem
    rcases Set.mem_insert_iff.mp mem with eq | mem
    · exact ne eq.symm
    · exact hv mem
  have rewrite (B : Packing d) :
      jointInd S B * (centered p u B * centered p v B) =
        jointInd (insert v (insert u S)) B -
          p*jointInd (insert u S) B - p*jointInd (insert v S) B +
          p^2*jointInd S B := by
    rw [← mult v (insert u S), ← mult u S, ← mult v S]
    unfold centered
    ring
  rw [expect_congr t rewrite, expect_add, expect_sub, expect_sub,
    expect_scale, expect_scale, expect_scale]
  have mU := Set.ncard_insert_of_notMem hu
  have mV := Set.ncard_insert_of_notMem hv
  have mUV := Set.ncard_insert_of_notMem h
  have a := joint (insert v (insert u S)) (by omega)
  have b := joint (insert u S) (by omega)
  have c := joint (insert v S) (by omega)
  have e := joint S (hS.trans (by decide))
  rw [mUV,mU,pow_succ,pow_succ] at a
  rw [mU,pow_succ] at b
  rw [mV,pow_succ] at c
  have lowB := mul_le_mul_of_nonneg_left (abs_le.mp b).1 hp.1
  have lowC := mul_le_mul_of_nonneg_left (abs_le.mp c).1 hp.1
  have upE := mul_le_mul_of_nonneg_left (abs_le.mp e).2 (sq_nonneg p)
  have aE := mul_le_mul_of_nonneg_right hp.2 eps
  have bE := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.1 hp.2 (n := 2)) eps
  nlinarith only [(abs_le.mp a).2, lowB,lowC,upE,aE,bE]

theorem centered_diagonal (t p : ℝ) (ht : 0 ≤ t) (hp : p ∈ Set.Icc 0 1)
    (S : Set (V d)) (v : V d) :
    expect t (fun B => jointInd S B * (centered p v B * centered p v B)) ≤ 1 := by
  rw [← expect_one (d := d) t ht]
  apply expect_mono t ht
  intro B _
  have u := jointInd_unit {v} B
  have s := jointInd_unit S B
  have absBound : |centered p v B| ≤ 1 := by
    unfold centered
    exact abs_le.mpr ⟨by linarith [u.1,hp.2],by linarith [u.2,hp.1]⟩
  calc
    _ ≤ 1*(centered p v B * centered p v B) :=
      mul_le_mul_of_nonneg_right s.2 (mul_self_nonneg _)
    _ ≤ 1 := by
      rw [one_mul, ← pow_two, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) absBound

noncomputable def vacancyCount (vertices : Finset (V d)) (B : Packing d) : ℝ :=
  ∑ v ∈ vertices, jointInd {v} B

theorem second_moment (t p ε : ℝ) (ht : 0 ≤ t) (hp : p ∈ Set.Icc 0 1)
    (eps : 0 ≤ ε) (joint : ∀ U : Set (V d), U.ncard ≤ 3 →
      |expect t (jointInd U) - p^U.ncard| ≤ ε)
    (S : Set (V d)) (hS : S.ncard ≤ 1)
    (vertices : Finset (V d)) (avoidS : ∀ v ∈ vertices, v ∉ S) :
    expect t (fun B => jointInd S B * (vacancyCount vertices B - vertices.card*p)^2) ≤
      vertices.card + 4*ε*vertices.card^2 := by
  have decomposed (B : Packing d) :
      jointInd S B * (vacancyCount vertices B - vertices.card*p)^2 =
        ∑ u ∈ vertices, ∑ v ∈ vertices,
          jointInd S B * (centered p u B * centered p v B) := by
    have eq : vacancyCount vertices B - vertices.card*p = ∑ v ∈ vertices, centered p v B := by
      simp [vacancyCount,centered,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [eq,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum,Finset.mul_sum]
  rw [expect_congr t decomposed,expect_sum]
  calc
    _ = ∑ u ∈ vertices, ∑ v ∈ vertices,
        expect t (fun B => jointInd S B * (centered p u B * centered p v B)) := by
      exact Finset.sum_congr rfl fun _ _ => expect_sum t _ _
    _ ≤ ∑ u ∈ vertices, ∑ v ∈ vertices, ((if u = v then (1:ℝ) else 0) + 4*ε) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      by_cases huv : u = v
      · subst v
        rw [ite_eq_left rfl]
        linarith only [centered_diagonal t p ht hp S u,eps]
      · simp only [ite_eq_right huv, zero_add]
        exact centered_covariance t p ε hp eps joint S hS u v (avoidS u hu) (avoidS v hv) huv
    _ = _ := by
      have diag (u : V d) (hu : u ∈ vertices) :
          (∑ v ∈ vertices, if u = v then (1:ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ h
          exact ite_eq_right h.symm
        · exact fun nope => (nope hu).elim
      have inner (u : V d) (hu : u ∈ vertices) :
          (∑ v ∈ vertices, ((if u = v then (1:ℝ) else 0) + 4*ε)) =
            1 + vertices.card*(4*ε) := by
        rw [Finset.sum_add_distrib,diag u hu,Finset.sum_const,nsmul_eq_mul]
      rw [Finset.sum_congr rfl inner,Finset.sum_const,nsmul_eq_mul]
      ring

end SquarePacking
