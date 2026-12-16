import FiberBound

theorem NearPerfect.nearBound (b q : ℕ) (hq : 0 < q) (E : Finset (Fin b × Fin b))
    (rows : ∀ i, (E.filter fun e => e.1 = i).card ≤ q)
    (cols : ∀ j, (E.filter fun e => e.2 = j).card ≤ q) :
    let a := (b*q-E.card+q-1)/q
    ((q:ℝ)/Real.exp 1)^b * Real.exp (-(a:ℝ)*(1+Real.log q)) ≤ (NearPerfect.near E a).card := by
  let a := (b*q-E.card+q-1)/q
  have qNat : 0 < q := hq
  obtain ⟨A,old,row,col⟩ := NearPerfect.regularize b q qNat E rows cols
  have lower := NearPerfect.count_lower A q qNat row col
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at lower
  have upper : (Fintype.card (NearPerfect.Lifted A):ℝ) ≤
      ((NearPerfect.near E a).card:ℝ) * (q:ℝ)^(2*a) := by
    exact_mod_cast NearPerfect.count_upper E A old q row col
  have qpos : 0 < (q:ℝ) := by exact_mod_cast qNat
  have epos : 0 < Real.exp 1 := Real.exp_pos 1
  have eq : ((q:ℝ)/Real.exp 1)^(b+a) / (q:ℝ)^(2*a) =
      ((q:ℝ)/Real.exp 1)^b * Real.exp (-(a:ℝ)*(1+Real.log q)) := by
    have neg : -(a:ℝ)*(1+Real.log q) = -((a:ℝ)*(1+Real.log q)) := by ring
    rw [pow_add,neg,Real.exp_neg,Real.exp_nat_mul, Real.exp_add,Real.exp_log qpos,
      mul_pow,div_pow,show 2*a = a+a by omega,pow_add]
    field_simp
    rw [← mul_pow,div_mul_cancel₀ _ epos.ne']
  have h := (div_le_iff₀ (pow_pos qpos (2*a))).mpr (lower.trans upper)
  rw [eq] at h
  exact h
