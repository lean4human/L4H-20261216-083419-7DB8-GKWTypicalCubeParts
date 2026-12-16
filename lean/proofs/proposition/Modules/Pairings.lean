import Mathlib

namespace SquareCount

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

def Paired (U : Finset α) (H : Finset (Finset α)) : Prop :=
  (∀ B ∈ H, B.card = 2 ∧ B ⊆ U) ∧
    ∀ x ∈ U, ∃! B, B ∈ H ∧ x ∈ B

noncomputable def pairings (U : Finset α) : Finset (Finset (Finset α)) :=
  Finset.univ.filter (Paired U)

omit [DecidableEq α] in
theorem pairings_empty : pairings (∅ : Finset α) = {∅} := by
  ext H
  have forward (h : Paired ∅ H) : H = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hb
    obtain ⟨h2,sub⟩ := h.1 B hb
    have hz := Finset.card_le_card sub
    rw [Finset.card_empty,h2] at hz
    omega
  simp only [pairings,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨forward,fun eq => eq.symm ▸ by simp [Paired]⟩

omit [Fintype α] in
theorem add_pair {U : Finset α} {u v : α} {B : Finset (Finset α)}
    (hu : u ∈ U) (hv : v ∈ U) (ne : u ≠ v)
    (hB : Paired ((U.erase u).erase v) B) :
    Paired U (insert ({u,v}:Finset α) B) := by
  have noFirst (Q : Finset α) (hq : Q ∈ B) : u ∉ Q := by
    intro hit
    exact Finset.notMem_erase u U (Finset.mem_of_mem_erase ((hB.1 Q hq).2 hit))
  have noSecond (Q : Finset α) (hq : Q ∈ B) : v ∉ Q := by
    intro hit
    exact Finset.notMem_erase v _ ((hB.1 Q hq).2 hit)
  constructor
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · refine ⟨by simp [ne],?_⟩
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact ⟨(hB.1 Q hQ).1,(hB.1 Q hQ).2.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
  · intro x hx
    by_cases hit : x ∈ ({u,v}:Finset α)
    · refine ⟨{u,v},⟨Finset.mem_insert_self _ _,hit⟩,?_⟩
      intro Q hQ
      rcases Finset.mem_insert.mp hQ.1 with eq | h
      · exact eq
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hit
        rcases hit with rfl | rfl
        · exact (noFirst Q h hQ.2).elim
        · exact (noSecond Q h hQ.2).elim
    · have nu : x ≠ u := fun e => hit (e ▸ Finset.mem_insert_self _ _)
      have nv : x ≠ v := fun e => hit (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨Q,hQ,unique⟩ := hB.2 x (Finset.mem_erase.mpr ⟨nv,Finset.mem_erase.mpr ⟨nu,hx⟩⟩)
      refine ⟨Q,⟨Finset.mem_insert_of_mem hQ.1,hQ.2⟩,?_⟩
      intro R hR
      rcases Finset.mem_insert.mp hR.1 with eq | hR'
      · exact (hit (eq ▸ hR.2)).elim
      · exact unique R ⟨hR',hR.2⟩

theorem pairings_growth (U : Finset α) (u : α) (hu : u ∈ U) :
    (∑ v ∈ U.erase u, (pairings ((U.erase u).erase v)).card) ≤ (pairings U).card := by
  let X := (U.erase u).sigma fun v => pairings ((U.erase u).erase v)
  let f (x : α × Finset (Finset α)) := insert ({u,x.1}:Finset α) x.2
  let lift (x : Σ _v : α, Finset (Finset α)) := f (x.1,x.2)
  have maps : ∀ x ∈ X, lift x ∈ pairings U := by
    intro x hx
    obtain ⟨hv,hB⟩ := Finset.mem_sigma.mp hx
    have pair := (Finset.mem_filter.mp hB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,add_pair hu (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm pair⟩
  have inj : Set.InjOn lift (↑X) := by
    rintro ⟨v,B⟩ hb ⟨w,C⟩ hc eq
    obtain ⟨hv,pB⟩ := Finset.mem_sigma.mp hb
    obtain ⟨hw,pC⟩ := Finset.mem_sigma.mp hc
    have pv := (Finset.mem_filter.mp pB).2
    have pw := (Finset.mem_filter.mp pC).2
    have never (z : α) (P : Finset (Finset α)) (h : Paired ((U.erase u).erase z) P) :
        ∀ Q ∈ P, u ∉ Q :=
      fun Q hQ huQ => Finset.notMem_erase u U
        (Finset.mem_of_mem_erase ((h.1 Q hQ).2 huQ))
    have mem : ({u,v}:Finset α) ∈ insert ({u,w}:Finset α) C := by
      change insert ({u,v}:Finset α) B = insert ({u,w}:Finset α) C at eq
      rw [← eq]
      exact Finset.mem_insert_self _ _
    have pair : ({u,v}:Finset α) = {u,w} := by
      rcases Finset.mem_insert.mp mem with h | h
      · exact h
      · exact (never w C pw _ h (Finset.mem_insert_self _ _)).elim
    have wv : v = w := by
      have h : v ∈ ({u,w}:Finset α) := pair ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simpa [Finset.ne_of_mem_erase hv] using h
    subst w
    have eq' := congrArg (fun B : Finset (Finset α) => B.erase ({u,v}:Finset α)) eq
    change (insert ({u,v}:Finset α) B).erase _ = (insert ({u,v}:Finset α) C).erase _ at eq'
    have nB : ({u,v}:Finset α) ∉ B := fun h => never v B pv _ h (Finset.mem_insert_self _ _)
    have nC : ({u,v}:Finset α) ∉ C := fun h => never v C pw _ h (Finset.mem_insert_self _ _)
    have same : B = C := by simpa [nB,nC] using eq'
    subst C
    rfl
  have cnt := Finset.card_le_card_of_injOn lift maps inj
  rwa [Finset.card_sigma] at cnt

theorem pairings_bound (t : ℕ) (U : Finset α) (size : U.card = 2*t) :
    Nat.doubleFactorial (2*t-1) ≤ (pairings U).card := by
  induction t generalizing U with
  | zero =>
    have h : U = ∅ := Finset.card_eq_zero.mp (by simpa using size)
    subst U
    simp [pairings_empty]
  | succ t ih =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have grow := pairings_growth U u hu
    have one (v : α) (hv : v ∈ U.erase u) :
        Nat.doubleFactorial (2*t-1) ≤ (pairings ((U.erase u).erase v)).card := by
      apply ih
      rw [Finset.card_erase_of_mem hv,Finset.card_erase_of_mem hu,size]
      omega
    have total := Finset.sum_le_sum (s := U.erase u) (fun v hv => one v hv)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hu,size] at total
    rw [show 2*(t+1)-1 = (2*t)+1 by omega,Nat.doubleFactorial_add_one]
    exact (show (2*t+1)*Nat.doubleFactorial (2*t-1) ≤
        (∑ v ∈ U.erase u, (pairings ((U.erase u).erase v)).card) by
          have eq : 2*(t+1)-1 = 2*t+1 := by omega
          rw [eq] at total
          exact total).trans grow

end SquareCount
