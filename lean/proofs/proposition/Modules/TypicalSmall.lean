import TypicalSquares

namespace CubeTypical

open CubePartitions SquareCount Set Finset Filter Topology
open scoped Classical BigOperators

def smallBad {d : ℕ} (δ : ℝ) (P : Parts d) : Prop :=
  δ*gkwN d ≤ |(gkwCount P 2:ℝ)-gkwAlpha*gkwN d| ∨ δ*gkwN d ≤ (gkwCount P 0:ℝ)

theorem alpha_bounds : 0 ≤ gkwAlpha ∧ gkwAlpha ≤ 1 := by
  obtain ⟨p0,p1,_⟩ := binary_parameter
  unfold gkwAlpha
  constructor <;> linarith

theorem small_bad_count (δ : ℝ) (δp : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      ({P ∈ gkwPartitions 2 d {0,1,2} Set.univ | smallBad δ P}.ncard:ℝ) ≤
        Real.exp (gkwN d*leading d-η*gkwN d) := by
  obtain ⟨C,hC,pure⟩ := pure_balanced_bound
  obtain ⟨C',hC',square⟩ := square_deviation_bound
  let H := C+C'
  let η := δ^2/8
  have ηp : 0 < η := by dsimp [η]; positivity
  have log_top : Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lead_top : Tendsto leading atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [tendsto_atTop.mp log_top (t+1-gkwGamma)] with d hd
    unfold leading
    linarith
  have lead_bound : ∀ᶠ d in atTop, δ ≤ leading d := tendsto_atTop.mp lead_top δ
  have w_tend : Tendsto (fun d => Real.exp (-(leading d)/4)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<1/4) lead_top))).congr' ?_
    exact Eventually.of_forall fun d => congrArg Real.exp (by dsimp; ring)
  have err_tend :
      Tendsto (fun d : ℕ => H*(d:ℝ)^(-(1/3:ℝ))+2*Real.exp (-(leading d)/4)) atTop (𝓝 0) := by
    have ht := ((rpow_zero (show (0:ℝ)<1/3 by norm_num)).const_mul H).add (w_tend.const_mul 2)
    simpa only [mul_zero,add_zero] using ht
  refine ⟨η,ηp,?_⟩
  filter_upwards [pure,square,lead_bound,err_tend.eventually_lt_const ηp,
    Filter.eventually_ge_atTop (1:ℕ)] with d pure sq hd err h1
  let n := gkwN d
  let ℓ := leading d
  let w := Real.exp (-ℓ/4)
  let a := Real.exp (n*ℓ+H*errScale d-δ^2*n/4)
  have hn : 0 < n := by unfold n gkwN; positivity
  have sc : 0 ≤ errScale d := mul_nonneg hn.le (by positivity)
  have ℓ0 : 0 ≤ ℓ := δp.le.trans hd
  have HC : C ≤ H := by dsimp [H]; linarith
  have HC' : C' ≤ H := by dsimp [H]; linarith
  have weighted (S : Set (Vertex d)) :
      ({P ∈ gkwPartitions 2 d {0,1,2} Set.univ | smallBad δ P ∧ singletons P = S}.ncard:ℝ) ≤
        a*w^S.ncard := by
    let F := {P ∈ gkwPartitions 2 d {0,1,2} Set.univ | smallBad δ P ∧ singletons P = S}
    by_cases emp : F.Nonempty
    · obtain ⟨P,hP⟩ := emp
      have pureP : nonsingletons P ∈ gkwPartitions 2 d {1,2} (Set.univ \ S) := by
        rw [← hP.2.2]
        exact nonsingletons_valid hP.1
      obtain ⟨b,bal⟩ := balanced_index pureP
      let m : ℝ := S.ncard
      have m0 : 0 ≤ m := by unfold m; positivity
      have link : (b:ℝ)+m/2 = n := by
        have card := total_of_balanced bal
        rw [Set.ncard_sdiff (Set.subset_univ S),all_ncard] at card
        have sub : S.ncard ≤ 2^d :=
          (Set.ncard_le_ncard (Set.subset_univ S)).trans_eq all_ncard
        have pow : 2^d = 2*2^(d-1) := by
          nth_rw 1 [show d = d-1+1 by omega]
          rw [pow_succ']
        rw [pow] at card
        have cast : ((2^d-S.ncard:ℕ):ℝ) = (2:ℝ)*b := by
          rw [← pow] at card
          exact_mod_cast card
        rw [Nat.cast_sub sub,pow,Nat.cast_mul] at cast
        push_cast at cast
        change _ + (S.ncard:ℝ)/2 = gkwN d
        unfold gkwN
        linarith only [cast]
      have weight_eq : a*w^S.ncard = Real.exp (n*ℓ+H*errScale d-δ^2*n/4-m*ℓ/4) := by
        dsimp [a,w,m]
        rw [← Real.exp_nat_mul,← Real.exp_add]
        congr 1
        ring
      rw [weight_eq]
      by_cases large : δ*n ≤ m
      · have sub : F ⊆ {P ∈ gkwPartitions 2 d {0,1,2} Set.univ | singletons P = S} :=
          fun P hp => ⟨hp.1,hp.2.2⟩
        have bd := (Set.ncard_le_ncard sub).trans (deletion_fiber (A := Set.univ) S)
        have R : (F.ncard:ℝ) ≤ ((gkwPartitions 2 d {1,2} (Set.univ \ S)).ncard:ℝ) := by
          exact_mod_cast bd
        refine R.trans ((pure _ b bal).trans (Real.exp_le_exp.mpr ?_))
        have loss : δ^2*n ≤ m*ℓ := by
          have h := (mul_le_mul_of_nonneg_right large δp.le).trans
            (mul_le_mul_of_nonneg_left hd m0)
          nlinarith only [h]
        have c := mul_le_mul_of_nonneg_right HC sc
        have link' := congrArg (fun x : ℝ => x*ℓ) link
        change (b:ℝ)*ℓ+C*errScale d ≤ _
        linarith only [loss,c,link']
      · have mlt : m < δ*n := lt_of_not_ge large
        have bN : n/2 ≤ (b:ℝ) := by
          linarith only [link,mlt,mul_le_mul_of_nonneg_right δ1 hn.le]
        let dev (Q : Parts d) := (δ/2)*n ≤ |(gkwCount Q 2:ℝ)-gkwAlpha*b|
        have transfer (Q : Parts d) (_ : Q ∈ gkwPartitions 2 d {0,1,2} Set.univ)
            (bad : smallBad δ Q) (hS : singletons Q = S) : dev (nonsingletons Q) := by
          have alpha := alpha_bounds
          have diff : |gkwAlpha*((b:ℝ)-n)| ≤ m/2 := by
            have e : (b:ℝ)-n = -(m/2) := by linarith only [link]
            rw [e,abs_mul,abs_of_nonneg alpha.1,abs_neg,abs_of_nonneg (by positivity : 0 ≤ m/2)]
            exact mul_le_of_le_one_left (by positivity) alpha.2
          have sqbad : δ*n ≤ |(gkwCount Q 2:ℝ)-gkwAlpha*n| := by
            rcases bad with bad | bad
            · exact bad
            · rw [singleton_card Q,hS] at bad
              exact (mlt.not_ge bad).elim
          have tri := abs_add_le ((gkwCount Q 2:ℝ)-gkwAlpha*b) (gkwAlpha*((b:ℝ)-n))
          have eq : (gkwCount Q 2:ℝ)-gkwAlpha*b+gkwAlpha*((b:ℝ)-n) =
              (gkwCount Q 2:ℝ)-gkwAlpha*n := by ring
          rw [eq] at tri
          dsimp [dev]
          rw [deletion_square Q]
          linarith only [diff,tri,sqbad,mlt]
        have count := deletion_event_fiber (smallBad δ) dev S transfer
        have cast : (F.ncard:ℝ) ≤
            ({P ∈ gkwPartitions 2 d {1,2} (Set.univ \ S) | dev P}.ncard:ℝ) := by
          exact_mod_cast count
        refine cast.trans ((sq _ b (δ/2) (by positivity) bal bN).trans (Real.exp_le_exp.mpr ?_))
        have c := mul_le_mul_of_nonneg_right HC' sc
        have link' := congrArg (fun x : ℝ => x*ℓ) link
        have nm := mul_nonneg m0 ℓ0
        change (b:ℝ)*ℓ+C'*errScale d-(δ/2)^2*n ≤ _
        linarith only [c,link',nm]
    · change (F.ncard:ℝ) ≤ _
      rw [Set.not_nonempty_iff_eq_empty.mp emp,Set.ncard_empty,Nat.cast_zero]
      positivity
  have sum := sum_deletion_fibers (smallBad (d := d) δ) a w weighted
  have pow : (2^d:ℕ) = 2*2^(d-1) := by
    nth_rw 1 [show d = d-1+1 by omega]
    rw [pow_succ']
  have wp : 0 < 1+w := by unfold w; positivity
  have log := Real.log_le_sub_one_of_pos wp
  have hl : Real.log (1+w) ≤ w := by linarith
  refine sum.trans ?_
  rw [← Real.exp_log (pow_pos wp (2^d:ℕ)),Real.log_pow,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have l := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (2^d:ℕ) by positivity)
  rw [pow,Nat.cast_mul] at l ⊢
  push_cast at l ⊢
  change H*(d:ℝ)^(-(1/3:ℝ))+2*w < η at err
  have e := mul_le_mul_of_nonneg_left err.le hn.le
  change _ ≤ n*ℓ-η*n
  have nn : (2:ℝ)^(d-1) = n := rfl
  rw [nn] at l ⊢
  dsimp [a,errScale]
  change n*ℓ+H*(n*(d:ℝ)^(-(1/3:ℝ)))-δ^2*n/4+2*n*Real.log (1+w) ≤ _
  unfold η at e ⊢
  linarith only [l,e]

end CubeTypical
