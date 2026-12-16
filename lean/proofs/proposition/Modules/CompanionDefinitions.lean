import Target

open scoped Classical

noncomputable def gkwC : ℝ := (1-gkwP) / gkwP^4
noncomputable def gkwRho (d : ℕ) : ℝ := (Real.log d / d)^(1/3:ℝ)

def gkwPack {d : ℕ} (U : Set (GKWPoint 2 d)) (B : Set (Set (GKWPoint 2 d))) :=
  B.Pairwise Disjoint ∧ ∀ F ∈ B, gkwCube F 2 ∧ Disjoint F U

noncomputable def gkwI {d : ℕ} (U : Set (GKWPoint 2 d)) (t : ℝ) :=
  ∑ B : Set (Set (GKWPoint 2 d)), if gkwPack U B then
    (t / Nat.choose d 2) ^ B.ncard else (0:ℝ)

noncomputable def gkwVac {d : ℕ} (t : ℝ) (U : Set (GKWPoint 2 d)) (v : GKWPoint 2 d) :=
  gkwI (insert v U) t / gkwI U t

noncomputable def gkwDeg {d : ℕ} (A : Set (GKWPoint 2 d)) (v : GKWPoint 2 d) :=
  {w ∈ A | {i | w i ≠ v i}.ncard = 1}.ncard

noncomputable def gkwFT (d T : ℕ) : ℝ :=
  {P ∈ gkwPartitions 2 d Set.univ Set.univ |
    gkwBalanced {v | ∃ B ∈ P, v ∈ B ∧ ∃ r ≥ 3, gkwCube B r} T}.ncard
