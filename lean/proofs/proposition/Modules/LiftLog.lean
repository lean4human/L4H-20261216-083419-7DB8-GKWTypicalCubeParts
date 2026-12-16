import LiftMultiplicity

namespace SquareCount

open Finset Real
open scoped Nat

theorem log_pairing_count (t b : ℕ) (htb : t ≤ b) (hb : 1 ≤ b) :
    (t:ℝ)*Real.log (2*(t:ℝ)) - t - Real.log b - 1 ≤
      Real.log (Nat.doubleFactorial (2*t-1)) := by
  by_cases h : t = 0
  · subst t
    have lb := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
    simpa [Nat.doubleFactorial] using (show -Real.log (b:ℝ)-1 ≤ 0 by linarith)
  have tp : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have part : (2*t).factorial = Nat.doubleFactorial (2*t-1)* (2^t*t.factorial) := by
    have eq : 2*t-1+1 = 2*t := by omega
    have a := Nat.factorial_eq_mul_doubleFactorial (2*t-1)
    rw [eq,Nat.doubleFactorial_two_mul] at a
    exact a.trans (mul_comm _ _)
  have top := Real.le_sum_log_nat (2*t)
  rw [Real.sum_log_eq_log_factorial] at top
  have bottom := Real.sum_log_le (x := (t:ℝ)) (by exact_mod_cast Nat.pos_of_ne_zero h)
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at bottom
  rw [part] at top
  push_cast at top
  have factors :
      Real.log ((Nat.doubleFactorial (2*t-1):ℝ)*((2:ℝ)^t*t.factorial)) =
        Real.log (Nat.doubleFactorial (2*t-1))+(t:ℝ)*Real.log 2+Real.log t.factorial := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (x := (2:ℝ)^t) (by positivity) (by positivity),Real.log_pow]
    ring
  rw [factors] at top
  have l : Real.log (2*(t:ℝ)) = Real.log 2 + Real.log t :=
    Real.log_mul (by norm_num) tp.ne'
  have lb := Real.log_le_log tp (show (t:ℝ) ≤ b by exact_mod_cast htb)
  rw [l] at top ⊢
  linarith only [top,bottom,lb]

theorem log_floor_labels (q : ℝ) (hq : 0 < q) {b s : ℕ} (h : 2 ≤ q*b)
    (hs : s ≤ b) :
    (s:ℝ)*(Real.log b+Real.log q)-2/q ≤ Real.log (((⌊q*b⌋₊:ℕ):ℝ)^s) := by
  let x := q*(b:ℝ)
  let k := ⌊x⌋₊
  have xp : 0 < x := by dsimp [x]; linarith
  have closeness : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have positive : 0 < (k:ℝ) := by dsimp [x] at closeness; linarith
  have half : x/2 ≤ (k:ℝ) := by dsimp [x] at closeness ⊢; linarith
  have low := Real.one_sub_inv_le_log_of_pos (div_pos positive xp)
  rw [inv_div,Real.log_div positive.ne' xp.ne'] at low
  have lower : -(2/x) ≤ 1 - x/(k:ℝ) := by
    have eq : 1-x/(k:ℝ) = -((x-k)/(k:ℝ)) := by field_simp; ring
    rw [eq,neg_le_neg_iff]
    apply (div_le_div_iff₀ positive xp).2
    have p := mul_le_mul_of_nonneg_right (show x-(k:ℝ) ≤ 1 by linarith) xp.le
    nlinarith only [p,half]
  have effect := mul_le_mul_of_nonneg_left (lower.trans low) (Nat.cast_nonneg (α := ℝ) s)
  have bp : 0 < (b:ℝ) := by
    by_contra! non
    have z : (b:ℝ) = 0 := le_antisymm non (by positivity)
    rw [z,mul_zero] at h
    norm_num at h
  have l : Real.log x = Real.log b + Real.log q := by
    unfold x
    rw [Real.log_mul hq.ne' bp.ne',add_comm]
  rw [l] at effect
  have err : (s:ℝ)*(2/x) ≤ 2/q := by
    have e := mul_le_mul_of_nonneg_right (show (s:ℝ) ≤ b by exact_mod_cast hs)
      (show 0 ≤ 2/x by positivity)
    refine e.trans_eq ?_
    dsimp [x]
    field_simp
  change (s:ℝ)*(Real.log b+Real.log q)-2/q ≤ Real.log ((k:ℝ)^s)
  have ps : (s:ℝ) * Real.log (k:ℝ) = Real.log ((k:ℝ)^s) := (Real.log_pow _ _).symm
  linarith only [effect,err,ps]

end SquareCount
