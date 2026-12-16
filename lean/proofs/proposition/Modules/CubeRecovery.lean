import CubeEncoding

namespace CubePartitions

open Set Finset
open scoped Classical

variable {d : ℕ} {A : Set (Vertex d)} {P : Set (Set (Vertex d))}

def evenVertices (A : Set (Vertex d)) : Set (Vertex d) := {x ∈ A | gkwSide x = 0}

noncomputable def activeEven (hp : P ∈ gkwPartitions 2 d {0,1,2} A) (x : evenVertices A) :
    Option (Fin d) :=
  if active : {(x : Vertex d)} ∉ P then some (direction hp x.2.1 x.2.2 active) else none

theorem activeEven_none_iff (hp : P ∈ gkwPartitions 2 d {0,1,2} A) (x : evenVertices A) :
    activeEven hp x = none ↔ {(x : Vertex d)} ∈ P := by
  unfold activeEven
  split <;> simp_all

noncomputable def incoming (f : evenVertices A → Option (Fin d)) (u : Vertex d) :
    Finset (Fin d) :=
  Finset.univ.filter (fun i =>
    ∃ x : evenVertices A, (x : Vertex d) = flip u i ∧ f x = some i)

theorem oddAnchor_congr {B C : Set (Vertex d)} (eq : B = C)
    {hb : ∃ u ∈ B, gkwSide u = 1} {hc : ∃ u ∈ C, gkwSide u = 1} :
    oddAnchor B hb = oddAnchor C hc := by subst C; rfl

theorem encoded_arrow (hp : P ∈ gkwPartitions 2 d {0,1,2} A)
    {x : evenVertices A} {i : Fin d} (h : activeEven hp x = some i) :
    ∃ active : {(x : Vertex d)} ∉ P, flip (x : Vertex d) i =
      oddAnchor (part hp x.2.1)
        (positive_odd (positive_shape hp (part_mem hp x.2.1) (mem_part hp x.2.1) active)) := by
  have active : {(x : Vertex d)} ∉ P := by
    intro singleton
    have e := (activeEven_none_iff hp x).mpr singleton
    rw [h] at e
    contradiction
  refine ⟨active,?_⟩
  rw [activeEven, dite_eq_left active, Option.some.injEq] at h
  rw [← h]
  exact direction_flip hp x.2.1 x.2.2 active

theorem arrows_recover_free
    (hp : P ∈ gkwPartitions 2 d {0,1,2} A) {B : Set (Vertex d)} (hB : B ∈ P)
    {S : Finset (Fin d)} {a : Vertex d}
    (shape : S.Nonempty ∧ S.card ≤ 2 ∧ B = cubeAt S a) :
    let u := oddAnchor B (positive_odd ⟨S, shape⟩)
    B = cubeAt (incoming (activeEven hp) u) u := by
  let u := oddAnchor B (positive_odd ⟨S, shape⟩)
  have uMem : u ∈ B := (anchor_spec _).1
  have uOdd : gkwSide u = 1 := (anchor_spec _).2
  have recentered : B = cubeAt S u := shape.2.2.trans (recenter (shape.2.2 ▸ uMem))
  change B = cubeAt (incoming (activeEven hp) u) u
  suffices free : S = incoming (activeEven hp) u by rw [← free, recentered]
  ext i
  simp only [incoming, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    have inB : flip u i ∈ B := recentered ▸ flip_mem_cube center_mem hi
    have ea := part_subset hp hB inB
    have ev := side_even_of_odd (i := i) uOdd
    have active : {flip u i} ∉ P := by
      intro singleton
      have forced := parts_unique hp hB singleton inB (Set.mem_singleton _)
      have eq : u = flip u i := by simpa [forced] using uMem
      exact side_flip u i (congrArg gkwSide eq.symm)
    refine ⟨⟨flip u i,ea,ev⟩,rfl,?_⟩
    rw [activeEven,dite_eq_left active]
    congr 1
    let j := direction hp ea ev active
    have bp := part_eq hp ea hB inB
    have arrow := direction_flip hp ea ev active
    have eqAnchor : oddAnchor (part hp ea)
        (positive_odd (positive_shape hp (part_mem hp ea) (mem_part hp ea) active)) = u :=
      oddAnchor_congr bp
    rw [eqAnchor] at arrow
    change j = i
    by_contra ne
    have vals := congrFun arrow j
    change (flip (flip u i) j) j = u j at vals
    rw [flip_eq, flip_ne _ ne] at vals
    exact rev_ne _ vals
  · rintro ⟨x,hx,encoded⟩
    obtain ⟨active,arrow⟩ := encoded_arrow hp encoded
    have fromAnchor : u ∈ part hp x.2.1 := by
      have e : flip (x : Vertex d) i = u :=
        (congrArg (fun v : Vertex d => flip v i) hx).trans (flip_involutive i u)
      rw [← e, arrow]
      exact (anchor_spec _).1
    have same := parts_unique hp (part_mem hp x.2.1) hB fromAnchor uMem
    have xIn : (x : Vertex d) ∈ B := same ▸ mem_part hp x.2.1
    rw [hx, recentered] at xIn
    exact (free_iff center_mem i).mp xIn

theorem recover_positive {Q : Set (Set (Vertex d))}
    (hp : P ∈ gkwPartitions 2 d {0,1,2} A) (hq : Q ∈ gkwPartitions 2 d {0,1,2} A)
    (same : activeEven hp = activeEven hq) {B : Set (Vertex d)} (hB : B ∈ P)
    {S : Finset (Fin d)} {a : Vertex d}
    (shape : S.Nonempty ∧ S.card ≤ 2 ∧ B = cubeAt S a) : B ∈ Q := by
  let u := oddAnchor B (positive_odd ⟨S,shape⟩)
  obtain ⟨i,hi⟩ := shape.1
  have uIn : u ∈ B := (anchor_spec _).1
  have fuIn : flip u i ∈ B := shape.2.2 ▸ flip_mem_cube (shape.2.2 ▸ uIn) hi
  have rP : B = cubeAt (incoming (activeEven hp) u) u := arrows_recover_free hp hB shape
  have iFits : i ∈ incoming (activeEven hp) u := (free_iff center_mem i).mp (rP ▸ fuIn)
  obtain ⟨y,hy,arrow⟩ := (Finset.mem_filter.mp iFits).2
  rw [same] at arrow
  obtain ⟨active,first⟩ := encoded_arrow hq arrow
  have arrowToU : flip (y : Vertex d) i = u :=
    (congrArg (fun v : Vertex d => flip v i) hy).trans (flip_involutive i u)
  have first := arrowToU.symm.trans first
  let C := part hq y.2.1
  have inQ : C ∈ Q := part_mem hq y.2.1
  obtain ⟨T,tNon,tSmall,tShape⟩ := positive_shape hq inQ (mem_part hq y.2.1) active
  have rQ : C = cubeAt (incoming (activeEven hq) u) u := by
    have recovered := arrows_recover_free hq inQ ⟨tNon,tSmall,tShape⟩
    let v := oddAnchor C (positive_odd ⟨T,tNon,tSmall,tShape⟩)
    have eqV : v = u := first.symm
    change C = cubeAt (incoming (activeEven hq) v) v at recovered
    exact recovered.trans (congrArg (fun z => cubeAt (incoming (activeEven hq) z) z) eqV)
  rw [rP,same,← rQ]
  exact inQ

theorem encoding_injective {Q : Set (Set (Vertex d))}
    (hp : P ∈ gkwPartitions 2 d {0,1,2} A) (hq : Q ∈ gkwPartitions 2 d {0,1,2} A)
    (same : activeEven hp = activeEven hq) : P = Q := by
  have recover_all {P Q : Set (Set (Vertex d))}
      (hp : P ∈ gkwPartitions 2 d {0,1,2} A) (hq : Q ∈ gkwPartitions 2 d {0,1,2} A)
      (same : activeEven hp = activeEven hq) : P ⊆ Q := by
    intro B hB
    obtain ⟨r,hr,cube⟩ := hp.1 B hB
    by_cases pos : 0 < r
    · obtain ⟨S,a,card,shape⟩ := cube
      have rLe : r ≤ 2 := by
        have h : r = 0 ∨ r = 1 ∨ r = 2 := by simpa using hr
        omega
      exact recover_positive hp hq same hB ⟨Finset.card_pos.mp (card ▸ pos),card ▸ rLe,shape⟩
    · have rz : r = 0 := by omega
      rw [rz] at cube
      obtain ⟨a,rfl⟩ := cube_dimension_zero.mp cube
      have aa := part_subset hp hB (Set.mem_singleton a)
      obtain ⟨C,inQ,aC⟩ := exists_part hq aa
      by_contra contra
      obtain ⟨S,nonempty,small,shape⟩ := positive_shape hq inQ aC contra
      have fromQ := recover_positive hq hp same.symm inQ ⟨nonempty,small,shape⟩
      have force := parts_unique hp hB fromQ (Set.mem_singleton a) aC
      exact contra (force ▸ inQ)
  exact (recover_all hp hq same).antisymm (recover_all hq hp same.symm)

end CubePartitions
