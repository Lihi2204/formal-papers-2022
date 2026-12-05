module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Felipe
   Hernández-Lorenzana, Rocío Sánchez-López, "Cycles of length 3 and 4 in edge-colored complete
   graphs with restrictions in the color transitions", arXiv:2207.01699,
   https://arxiv.org/abs/2207.01699. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01699.Defs
public import Papers.arxiv_2207_01699.TightnessExamples

import Mathlib.Tactic.Linarith

/-!
# Cycles of Length 3 in $H$-Colored Complete Graphs, Proper-Coloring Specialization, and Tightness

This module formalizes the existence theorem for $H$-cycles of length $3$ through every vertex of
an $H$-colored complete graph, its specialization to properly edge-colored complete graphs, and the
canonical summary theorems for the explicit $4$-vertex, $7$-vertex, and $5$-vertex tightness and
separation witnesses from Hortensia Galeana-Sánchez, Felipe Hernández-Lorenzana, and Rocío
Sánchez-López, *"Cycles of length 3 and 4 in edge-colored complete graphs with restrictions in the
color transitions"* (`arXiv:2207.01699`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.01699».not_obstruction_and_or_of_not_samePart`,
  `Papers.«arxiv-2207.01699».not_obstruction_and_or_of_diff_parts`: structural triangle-obstruction
  dichotomy at a vertex $v$ avoiding $H$-cycles of length $3$.
- `Papers.«arxiv-2207.01699».exists_isHCycle_length_three_of_completePartiteNumber`,
  `Papers.«arxiv-2207.01699».exists_isHCycle_length_three`,
  `Papers.«arxiv-2207.01699».exists_isHCycle_length_three_mem_support`: every vertex of an
  $H$-colored $K_n$ ($n \ge 3$) with $k_x \ge (n + 1) / 2$ and no $3$-obstructed $4$-cycle lies on
  an $H$-cycle of length $3$.
- `Papers.«arxiv-2207.01699».exists_isProperlyColoredCycle_length_three`,
  `Papers.«arxiv-2207.01699».exists_isProperlyColoredCycle_length_three_of_nat`,
  `Papers.«arxiv-2207.01699».exists_isProperlyColoredCycle_length_three_mem_support`: every vertex
  of an edge-colored $K_n$ ($n \ge 3$) with color degree $\delta^c(x) \ge (n + 1) / 2$ lies on a
  properly colored cycle of length $3$.
- `Papers.«arxiv-2207.01699».fourVertex_tightness_summary`,
  `Papers.«arxiv-2207.01699».sevenVertex_tightness_summary`,
  `Papers.«arxiv-2207.01699».fiveVertex_nonvacuity_and_proper_separation`: canonical statements of
  the hypothesis-tightness examples on $K_4$ and $K_7$ and the looped separation / joint
  intended-domain non-vacuity witness on $K_5$.

## Source correspondence

- `Cycles_of_length_3_and_4_in_edge-colored_complete_graphs.tex`
  (`arXiv:2207.01699`):
  - Theorem 1.2 (`\label{teo:3Hciclo}`, lines 127–134) and its proof in Section 4 (lines 240–310):
    `exists_isHCycle_length_three_of_completePartiteNumber`, `exists_isHCycle_length_three`,
    `exists_isHCycle_length_three_mem_support`.
  - Observation 4.1 (`\label{obs:obstciclo}`, lines 244–257):
    `not_obstruction_and_or_of_not_samePart`, `not_obstruction_and_or_of_diff_parts`.
  - Observation 4.2 (`\label{fig:ejemplo}`, lines 314–324):
    `fourVertex_kotzigGraph_isCompleteKPartite`,
    `fourVertex_no_four_cycle_three_cycleObstructionCount`,
    `fourVertex_three_triangles_cycleObstructionCount`,
    `fourVertex_not_exists_isHCycle_length_three_zero`, `fourVertex_tightness_summary`.
  - Observation 4.3 (`\label{fig:K7}`, lines 326–336): `sevenVertex_kotzigGraph_isCompleteKPartite`,
    `sevenVertex_exists_four_cycle_three_cycleObstructionCount`,
    `sevenVertex_not_exists_isHCycle_length_three_zero`, `sevenVertex_tightness_summary`.
  - Corollary 4.1 (`\label{cor:1}`, lines 675–677):
    `exists_isProperlyColoredCycle_length_three`,
    `exists_isProperlyColoredCycle_length_three_of_nat`,
    `exists_isProperlyColoredCycle_length_three_mem_support`.
  - Remark 4.1 (`\label{fig:contraejemplo}`, lines 683–693):
    `fiveVertex_kotzigGraph_isCompleteKPartite`, `fiveVertex_cycleObstructionCount_le_one`,
    `fiveVertex_exists_isHCycle_length_three_and_four`,
    `fiveVertex_nonvacuity_and_proper_separation`.
-/

@[expose] public section

namespace Papers.arxiv_2207_01699

open SimpleGraph Finset Function

/-! ### Triangle-Obstruction Dichotomy Outside Length-3 $H$-Cycles -/

section TriangleObstructionDichotomy

variable {V C : Type*}

/-- If `x` and `y` lie in different parts of `kotzigNeighborGraph H c v`, then `x ≠ y`. -/
theorem ne_of_not_samePart_kotzigNeighborGraph {H : Digraph C} (hH : H.IsSymmetric)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) {v x y : V} (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hdiff : ¬ SamePart (kotzigNeighborGraph H c v) ⟨x, hvx⟩ ⟨y, hvy⟩) : x ≠ y := by
  rw [samePart_iff, Classical.not_not, kotzigNeighborGraph_adj hH] at hdiff
  exact fun h ↦ hdiff.1 (Subtype.ext h)

/-- When a vertex `v` of `(⊤ : SimpleGraph V)` lies on no `H`-cycle of length `3`, any two
neighbors `x, y` of `v` in distinct parts of `kotzigNeighborGraph H c v` satisfy `x ≠ y`, `v` is
not an obstruction of the `3`-cycle `(v, x, y, v)`, and either `x` is an obstruction of `(v, x, y)`
or `y` is an obstruction of `(v, y, x)`. -/
theorem not_obstruction_and_or_of_not_samePart {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) {v : V}
    (hno3 : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 3)
    {x y : V} (hvx : v ≠ x) (hvy : v ≠ y)
    (hdiff : ¬ SamePart (kotzigNeighborGraph H c v) ⟨x, hvx⟩ ⟨y, hvy⟩) :
    let hxy : x ≠ y := ne_of_not_samePart_kotzigNeighborGraph hH c hvx hvy hdiff
    ¬ IsCycleObstructionAt H c (walk3 (G := ⊤) hvx hxy hvy.symm) (0 : Fin 3) ∧
      (IsTwoStepObstruction H c (G := ⊤) hvx hxy ∨
        IsTwoStepObstruction H c (G := ⊤) hvy hxy.symm) := by
  intro hxy
  have hadj_v : H.Adj (c.get v x hvx) (c.get v y hvy) := by
    rw [samePart_iff, Classical.not_not, kotzigNeighborGraph_adj hH] at hdiff; exact hdiff.2
  have hadj_yv_vx : H.Adj (c.get y v hvy.symm) (c.get v x hvx) := by
    rw [EdgeLabeling.get_comm v y hvy.symm]; exact hH hadj_v
  have hnot_v : ¬ IsCycleObstructionAt H c (walk3 (G := ⊤) hvx hxy hvy.symm) (0 : Fin 3) := by
    rw [isCycleObstructionAt_walk3_zero, isTwoStepObstruction_def, Classical.not_not]
    exact hadj_yv_vx
  refine ⟨hnot_v, ?_⟩
  by_contra hnor; push Not at hnor; rcases hnor with ⟨hnx, hny⟩
  rw [isTwoStepObstruction_def, Classical.not_not] at hnx hny
  have hadj_xy_yv : H.Adj (c.get x y hxy) (c.get y v hvy.symm) := by
    rw [EdgeLabeling.get_comm v y hvy.symm]; rw [EdgeLabeling.get_comm x y hxy.symm] at hny
    exact hH hny
  have hcyc : IsHCycle H c (walk3 (G := ⊤) hvx hxy hvy.symm) :=
    (isHCycle_walk3_iff H c hvx hxy hvy.symm).mpr ⟨hnx, hadj_xy_yv, hadj_yv_vx⟩
  exact hno3 ⟨walk3 (G := ⊤) hvx hxy hvy.symm, hcyc, walk3_length hvx hxy hvy.symm⟩

/-- Incidence-edge-partition presentation of the triangle-obstruction dichotomy at `v`: whenever
`kotzigGraph H c v` is complete multipartite, `v` lies on no `H`-cycle of length `3`, and `vx` and
`vy` belong to distinct parts of `completePartiteParts (kotzigGraph H c v)`, `v` is unobstructed on
`(v, x, y, v)` and either `x` obstructs `(v, x, y)` or `y` obstructs `(v, y, x)`. -/
theorem not_obstruction_and_or_of_diff_parts {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) {v : V}
    (hKv : (kotzigGraph H c v).IsCompleteMultipartite)
    (hno3 : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 3)
    {x y : V} (hvx : v ≠ x) (hvy : v ≠ y)
    (hparts : ∀ P ∈ completePartiteParts (kotzigGraph H c v),
      ¬ ((⟨s(v, x), (⊤ : SimpleGraph V).mk'_mem_incidenceSet_left_iff.mpr hvx⟩ :
            (⊤ : SimpleGraph V).incidenceSet v) ∈ P ∧
         (⟨s(v, y), (⊤ : SimpleGraph V).mk'_mem_incidenceSet_left_iff.mpr hvy⟩ :
            (⊤ : SimpleGraph V).incidenceSet v) ∈ P)) :
    ∃ hxy : x ≠ y,
      ¬ IsCycleObstructionAt H c (walk3 (G := ⊤) hvx hxy hvy.symm) (0 : Fin 3) ∧
        (IsTwoStepObstruction H c (G := ⊤) hvx hxy ∨
          IsTwoStepObstruction H c (G := ⊤) hvy hxy.symm) := by
  have hadj_inc := (adj_iff_forall_completePartiteParts_not_and hKv).mpr hparts
  rw [kotzigGraph_adj hH] at hadj_inc
  have hxy : x ≠ y := fun h ↦ by subst h; exact hadj_inc.1 rfl
  have hdiff : ¬ SamePart (kotzigNeighborGraph H c v) ⟨x, hvx⟩ ⟨y, hvy⟩ := by
    rw [samePart_iff, Classical.not_not, kotzigNeighborGraph_adj hH]
    exact ⟨fun h ↦ hxy (Subtype.ext_iff.mp h), hadj_inc.2⟩
  exact ⟨hxy, not_obstruction_and_or_of_not_samePart hH c hno3 hvx hvy hdiff⟩

end TriangleObstructionDichotomy

/-! ### Existence of $H$-Cycles of Length $3$ Through Every Vertex -/

section ThreeHCycleTheorem

private lemma partOf_eq_iff {α : Type*} {Γ : SimpleGraph α} (hΓ : Γ.IsCompleteMultipartite)
    (w₁ w₂ : α) :
    ({u : α | ¬ Γ.Adj w₁ u} : Set α) = {u : α | ¬ Γ.Adj w₂ u} ↔ SamePart Γ w₁ w₂ := by
  rw [samePart_iff]
  refine ⟨fun heq ↦ ?_, fun h₁₂ ↦ Set.ext fun u ↦ ?_⟩
  · have hw₂ : w₂ ∈ ({u : α | ¬ Γ.Adj w₂ u} : Set α) := Γ.loopless.irrefl w₂
    rwa [← heq] at hw₂
  · exact ⟨fun h₁u ↦ hΓ.trans w₂ w₁ u (fun h ↦ h₁₂ h.symm) h₁u,
      fun h₂u ↦ hΓ.trans w₁ w₂ u h₁₂ h₂u⟩

private lemma claim3_completePartiteNumber_le {V C ι : Type*} [Finite V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {v : V} (hno3 : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 3)
    {D : Set V} (hv_not_D : v ∉ D) {a a' : D}
    (hKa : (kotzigGraph H c a.1).IsCompleteMultipartite)
    (hva : v ≠ a.1) (haa' : a.1 ≠ a'.1)
    (hobs_aa' : IsTwoStepObstruction H c (G := ⊤) hva haa')
    (I₂ : Finset ι) (Npart : ι → Finset V)
    (hcover : ∀ w : V, w ≠ v → w ∈ D ∨ ∃ j ∈ I₂, w ∈ Npart j)
    (hsame_v : ∀ ⦃j : ι⦄, j ∈ I₂ → ∀ ⦃x y : V⦄, x ∈ Npart j → y ∈ Npart j →
      ∃ (hvx : v ≠ x) (hvy : v ≠ y),
        SamePart (kotzigNeighborGraph H c v) ⟨x, hvx⟩ ⟨y, hvy⟩)
    (hdiff_a : ∀ ⦃j : ι⦄, j ∈ I₂ → ∀ ⦃y : V⦄, y ∈ Npart j →
      ∃ hvy : v ≠ y, ¬ SamePart (kotzigNeighborGraph H c v) ⟨a.1, hva⟩ ⟨y, hvy⟩) :
    completePartiteNumber (kotzigGraph H c a.1) ≤ inducedPartiteNumber H c D a + #I₂ := by
  classical
  let Na := (⊤ : SimpleGraph V).neighborSet a.1; let Γa := kotzigNeighborGraph H c a.1
  have hΓa_mp : Γa.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c a.1).mp hKa
  let cD := EdgeLabeling.pullback c (Embedding.induce D).toHom
  let NDa := ((⊤ : SimpleGraph V).induce D).neighborSet a; let ΓDa := kotzigNeighborGraph H cD a
  let incl : NDa → Na := fun y ↦ ⟨y.1.1, y.2⟩; let partOf (w : Na) : Set Na := {u | ¬ Γa.Adj w u}
  let SD : Set (Set Na) :=
    (fun Q : completePartiteParts ΓDa ↦ partOf (incl Q.2.choose)) '' Set.univ
  have hSD_le : SD.ncard ≤ inducedPartiteNumber H c D a := by
    calc SD.ncard ≤ (Set.univ : Set (completePartiteParts ΓDa)).ncard :=
        Set.ncard_image_le (Set.toFinite _)
      _ = completePartiteNumber ΓDa := by
        rw [Set.ncard_univ, completePartiteNumber_def, Nat.card_coe_set_eq]
      _ = inducedPartiteNumber H c D a := by
        rw [inducedPartiteNumber_def, completePartiteNumber_kotzigGraph_eq_neighbor]
  have hpart_mem_SD_of_D : ∀ {y : V} (hyD : y ∈ D) (hay : a.1 ≠ y),
      partOf ⟨y, hay⟩ ∈ SD := fun {y} hyD hay ↦ by
    let yD : NDa := ⟨⟨y, hyD⟩, hay⟩
    let hQ : ({u : NDa | ¬ ΓDa.Adj yD u} : Set NDa) ∈ completePartiteParts ΓDa := ⟨yD, rfl⟩
    refine ⟨⟨{u : NDa | ¬ ΓDa.Adj yD u}, hQ⟩, Set.mem_univ _, ?_⟩
    have hyD_mem : yD ∈ ({u : NDa | ¬ ΓDa.Adj hQ.choose u} : Set NDa) :=
      hQ.choose_spec ▸ ΓDa.loopless.irrefl yD
    have hnot_Da : ¬ ΓDa.Adj hQ.choose yD := hyD_mem
    have hsame_a : SamePart Γa (incl hQ.choose) ⟨y, hay⟩ := by
      rw [samePart_iff, kotzigNeighborGraph_adj hH, not_and]; intro hne
      rw [kotzigNeighborGraph_adj hH, not_and] at hnot_Da
      exact hnot_Da (fun h ↦ hne (congrArg incl h))
    exact (partOf_eq_iff hΓa_mp (incl hQ.choose) ⟨y, hay⟩).mpr hsame_a
  have hv_ne_a' : v ≠ a'.1 := fun h ↦ hv_not_D (h ▸ a'.2)
  have hpart_v_mem_SD : partOf ⟨v, hva.symm⟩ ∈ SD := by
    have hsp_va' : SamePart Γa ⟨v, hva.symm⟩ ⟨a'.1, haa'⟩ :=
      (samePart_kotzigNeighborGraph_iff_obstruction hH c hva haa'.symm hv_ne_a').mpr hobs_aa'
    have heq : partOf ⟨v, hva.symm⟩ = partOf ⟨a'.1, haa'⟩ :=
      (partOf_eq_iff hΓa_mp ⟨v, hva.symm⟩ ⟨a'.1, haa'⟩).mpr hsp_va'
    exact heq.symm ▸ hpart_mem_SD_of_D a'.2 haa'
  have ha_ne_of_mem_I₂ : ∀ ⦃j : ι⦄, j ∈ I₂ → ∀ ⦃z : V⦄, z ∈ Npart j → a.1 ≠ z :=
    fun _ hj₂ _ hz ↦ let ⟨hvz, hd⟩ := hdiff_a hj₂ hz
      ne_of_not_samePart_kotzigNeighborGraph hH c hva hvz hd
  let Xj : ∀ j : ι, j ∈ I₂ → Set V := fun j hj₂ ↦
    {x : V | ∃ hx : x ∈ Npart j,
      ¬ IsTwoStepObstruction H c (G := ⊤) hva (ha_ne_of_mem_I₂ hj₂ hx)}
  let φ : ↑I₂ → Set Na := fun j ↦
    if hXj : (Xj j.1 j.2).Nonempty then
      partOf ⟨hXj.some, ha_ne_of_mem_I₂ j.2 hXj.some_mem.1⟩
    else partOf ⟨v, hva.symm⟩
  have hpart_of_mem_I₂ : ∀ (j : ↑I₂) {y : V} (hy : y ∈ Npart j.1) (hay : a.1 ≠ y),
      partOf ⟨y, hay⟩ ∈ SD ∨ partOf ⟨y, hay⟩ = φ j := fun j {y} hy hay ↦ by
    by_cases hobs_ay : IsTwoStepObstruction H c (G := ⊤) hva hay
    · obtain ⟨hvy, _⟩ := hdiff_a j.2 hy
      have hsp_vy : SamePart Γa ⟨v, hva.symm⟩ ⟨y, hay⟩ :=
        (samePart_kotzigNeighborGraph_iff_obstruction hH c hva hay.symm hvy).mpr hobs_ay
      have heq : partOf ⟨v, hva.symm⟩ = partOf ⟨y, hay⟩ :=
        (partOf_eq_iff hΓa_mp ⟨v, hva.symm⟩ ⟨y, hay⟩).mpr hsp_vy
      exact .inl (heq ▸ hpart_v_mem_SD)
    · right
      have hXj : (Xj j.1 j.2).Nonempty := ⟨y, hy, hobs_ay⟩
      rw [show φ j = partOf ⟨hXj.some, ha_ne_of_mem_I₂ j.2 hXj.some_mem.1⟩ from
        dite_eq_left_of_eq_true (eq_true hXj)]
      let x₀ := hXj.some
      have hx₀ : x₀ ∈ Npart j.1 := hXj.some_mem.1
      have haz₀ : a.1 ≠ x₀ := ha_ne_of_mem_I₂ j.2 hx₀
      have hnot_obs_ax₀ : ¬ IsTwoStepObstruction H c (G := ⊤) hva haz₀ := hXj.some_mem.2
      by_cases hyx₀ : x₀ = y
      · subst hyx₀; rfl
      · obtain ⟨hvx₀, hdiff_ax₀⟩ := hdiff_a j.2 hx₀
        obtain ⟨hvy, hdiff_ay⟩ := hdiff_a j.2 hy
        have hobs_x₀ : IsTwoStepObstruction H c (G := ⊤) hvx₀ haz₀.symm :=
          ((not_obstruction_and_or_of_not_samePart hH c hno3 hva hvx₀ hdiff_ax₀).2).resolve_left
            hnot_obs_ax₀
        have hobs_y : IsTwoStepObstruction H c (G := ⊤) hay hvy.symm :=
          (isTwoStepObstruction_symm_iff hH c hvy hay.symm).mpr
            (((not_obstruction_and_or_of_not_samePart hH c hno3 hva hvy hdiff_ay).2).resolve_left
              hobs_ay)
        obtain ⟨hvy', hvx₀', hsp_yx₀⟩ := hsame_v j.2 hy hx₀
        have hobs_v : IsTwoStepObstruction H c (G := ⊤) hvy'.symm hvx₀' :=
          (samePart_kotzigNeighborGraph_iff_obstruction hH c hvy'.symm hvx₀'.symm
            (Ne.symm hyx₀)).mp hsp_yx₀
        let C4 := walk4 (G := ⊤) hvx₀' haz₀.symm hay hvy'.symm
        have hC4_cyc : C4.IsCycle := walk4_isCycle hvx₀' haz₀.symm hay hvy'.symm hva hyx₀
        have hobs_a_x₀y : IsTwoStepObstruction H c (G := ⊤) haz₀.symm hay := by
          by_contra hnot_a
          have hcnt : cycleObstructionCount H c C4 = 3 := by
            rw [cycleObstructionCount_walk4]; simp [hobs_v, hobs_x₀, hnot_a, hobs_y]
          exact hno4 ⟨v, C4, hC4_cyc, walk4_length hvx₀' haz₀.symm hay hvy'.symm, hcnt⟩
        have hsp_x₀y : SamePart Γa ⟨x₀, haz₀⟩ ⟨y, hay⟩ :=
          (samePart_kotzigNeighborGraph_iff_obstruction hH c haz₀.symm hay.symm hyx₀).mpr
            hobs_a_x₀y
        exact (partOf_eq_iff hΓa_mp ⟨y, hay⟩ ⟨x₀, haz₀⟩).mpr hsp_x₀y.symm
  have hparts_sub : completePartiteParts Γa ⊆ SD ∪ φ '' Set.univ := by
    rintro Q ⟨w, rfl⟩
    by_cases hwv : w.1 = v
    · exact .inl ((Subtype.ext hwv : w = ⟨v, hva.symm⟩) ▸ hpart_v_mem_SD)
    · rcases hcover w.1 hwv with hwD | ⟨j, hj₂, hwj⟩
      · exact .inl (hpart_mem_SD_of_D hwD w.2)
      · exact (hpart_of_mem_I₂ ⟨j, hj₂⟩ hwj w.2).imp id fun hφ ↦ ⟨⟨j, hj₂⟩, Set.mem_univ _, hφ.symm⟩
  rw [completePartiteNumber_kotzigGraph_eq_neighbor]
  calc completePartiteNumber Γa = (completePartiteParts Γa).ncard := completePartiteNumber_def Γa
    _ ≤ (SD ∪ φ '' Set.univ).ncard := Set.ncard_le_ncard hparts_sub (Set.toFinite _)
    _ ≤ SD.ncard + (φ '' Set.univ).ncard := Set.ncard_union_le _ _
    _ ≤ inducedPartiteNumber H c D a + (Set.univ : Set ↑I₂).ncard :=
      Nat.add_le_add hSD_le (Set.ncard_image_le (Set.toFinite _))
    _ = inducedPartiteNumber H c D a + #I₂ := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Complete-partite-number and natural-number inequality form of the length-`3` `H`-cycle theorem:
if `H` is symmetric, `3 ≤ Fintype.card V`, every Kotzig auxiliary graph `kotzigGraph H c x` is
complete multipartite with `Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x)`,
and `(⊤ : SimpleGraph V)` contains no simple `4`-cycle with `3` obstructions, then every vertex
`v : V` starts and ends an `H`-cycle of length `3`. -/
theorem exists_isHCycle_length_three_of_completePartiteNumber {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn : 3 ≤ Fintype.card V)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 3 := by
  classical
  by_contra hno3
  let Nv := (⊤ : SimpleGraph V).neighborSet v
  let Γv : SimpleGraph Nv := kotzigNeighborGraph H c v
  have hΓv_mp : Γv.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c v).mp (hK v)
  let kv := completePartiteNumber Γv
  have hkv_ge : Fintype.card V + 1 ≤ 2 * kv := by
    simpa [kv, completePartiteNumber_kotzigGraph_eq_neighbor H c v] using hk_ge v
  obtain ⟨P, hP_ne, hP_disj, hP_univ, hP_adj⟩ :=
    (isCompleteKPartite_def Γv kv).mp (isCompleteKPartite_of_isCompleteMultipartite hΓv_mp)
  let Pf : Fin kv → Finset Nv := fun i ↦ (P i).toFinset
  let Npart : Fin kv → Finset V := fun i ↦ (Pf i).map ⟨Subtype.val, Subtype.val_injective⟩
  have hNpart_mem : ∀ (i : Fin kv) (x : V),
      x ∈ Npart i ↔ ∃ hx : v ≠ x, (⟨x, hx⟩ : Nv) ∈ P i := fun i x ↦ by
    simp only [Npart, Pf, Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨u.2, hu⟩, fun ⟨hx, hu⟩ ↦ ⟨⟨x, hx⟩, hu, rfl⟩⟩
  have hNpart_pos : ∀ i : Fin kv, 1 ≤ #(Npart i) := fun i ↦ by
    rw [Finset.card_map]; obtain ⟨u, hu⟩ := hP_ne i
    exact Finset.one_le_card.mpr ⟨u, Set.mem_toFinset.mpr hu⟩
  have hNpart_disj : Pairwise (fun i j ↦ Disjoint (Npart i) (Npart j)) := by
    intro i j hij; rw [Finset.disjoint_left]; intro x hxi hxj
    obtain ⟨_, h1⟩ := (hNpart_mem i x).mp hxi; obtain ⟨_, h2⟩ := (hNpart_mem j x).mp hxj
    exact Set.disjoint_left.mp (hP_disj hij) h1 h2
  have hNpart_biUnion : Finset.univ.biUnion Npart = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hNpart_mem, Finset.mem_erase,
      and_true]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx.symm, fun hxv ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP_univ.symm ▸ Set.mem_univ (⟨x, hxv.symm⟩ : Nv))
    exact ⟨i, hxv.symm, hi⟩
  let I₁ : Finset (Fin kv) := Finset.univ.filter fun i ↦ #(Npart i) = 1
  let I₂ : Finset (Fin kv) := Finset.univ.filter fun i ↦ 2 ≤ #(Npart i)
  have hI_disj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2; omega
  have hI_union : I₁ ∪ I₂ = Finset.univ := by
    ext i
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hpos := hNpart_pos i; omega
  let r := #I₁; let s := #I₂
  have hrs_eq : r + s = kv := by
    have hu := Finset.card_union_of_disjoint hI_disj
    rw [hI_union, Finset.card_univ, Fintype.card_fin] at hu; exact hu.symm
  let D_fin : Finset V := I₁.biUnion Npart; let D'_fin : Finset V := I₂.biUnion Npart
  let D : Set V := (D_fin : Set V)
  have hD_card : #D_fin = r := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hNpart_disj hij)]
    have hsum : ∑ i ∈ I₁, #(Npart i) = ∑ _ ∈ I₁, 1 :=
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  have hD_ncard : D.ncard = r := (Set.ncard_coe_finset D_fin).trans hD_card
  have hD'_ge : 2 * s ≤ #D'_fin := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hNpart_disj hij)]
    calc 2 * s = ∑ _ ∈ I₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I₂, #(Npart i) := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hDD'_disj : Disjoint D_fin D'_fin := by
    rw [Finset.disjoint_biUnion_left]; intro i hi₁; rw [Finset.disjoint_biUnion_right]; intro j hj₂
    exact hNpart_disj (fun heq ↦ Finset.disjoint_left.mp hI_disj hi₁ (heq ▸ hj₂))
  have hDD'_union : D_fin ∪ D'_fin = Finset.univ.erase v := by
    rw [← hNpart_biUnion, ← hI_union]; ext x; simp [D_fin, D'_fin, or_and_right, exists_or]
  have hDD'_sum : r + #D'_fin = Fintype.card V - 1 := by
    rw [← hD_card, ← Finset.card_union_of_disjoint hDD'_disj, hDD'_union,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hn1 : 1 ≤ Fintype.card V := Nat.one_le_of_lt hn
  have hr2 : 2 ≤ r := by omega
  have hnot_samePart_of_ne : ∀ {i j : Fin kv} (hij : i ≠ j) {x y : V}
      (hx : x ∈ Npart i) (hy : y ∈ Npart j),
      ∃ (hvx : v ≠ x) (hvy : v ≠ y), ¬ SamePart Γv ⟨x, hvx⟩ ⟨y, hvy⟩ := by
    intro i j hij x y hx hy
    obtain ⟨hvx, hxP⟩ := (hNpart_mem i x).mp hx; obtain ⟨hvy, hyP⟩ := (hNpart_mem j y).mp hy
    exact ⟨hvx, hvy, by rw [samePart_iff, Classical.not_not]; exact (hP_adj hxP hyP).mpr hij⟩
  have hv_not_D : v ∉ D := fun hvD ↦ by
    have hv_mem : v ∈ D_fin ∪ D'_fin := Finset.mem_union_left _ hvD
    rw [hDD'_union] at hv_mem; exact (Finset.mem_erase.mp hv_mem).1 rfl
  have hD_dep : HasHDependence H c D v := by
    refine hasHDependence_top_of_forall hv_not_D fun x hx y hy hxy ↦ ?_
    obtain ⟨i, hi₁, hxi⟩ := Finset.mem_biUnion.mp (show x ∈ D_fin from hx)
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp (show y ∈ D_fin from hy)
    have hij : i ≠ j := fun heq ↦ by
      subst heq; obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hi₁).2
      rw [hz] at hxi hyj
      exact hxy ((Finset.mem_singleton.mp hxi).trans (Finset.mem_singleton.mp hyj).symm)
    obtain ⟨hvx, hvy, hdiff⟩ := hnot_samePart_of_ne hij hxi hyj
    exact ((not_obstruction_and_or_of_not_samePart hH c hno3 hvx hvy hdiff).2).imp id
      (isTwoStepObstruction_symm_iff hH c hvy hxy.symm).mpr
  have hD_fin : D.Finite := D_fin.finite_toSet
  have hD_ne : D.Nonempty := (Set.ncard_pos hD_fin).mp (by omega)
  obtain ⟨a, ha_ind, ha_obs_ex⟩ :=
    exists_inducedPartiteNumber_le_of_hasHDependence hH hK hD_fin hD_ne hD_dep
  rw [hD_ncard] at ha_ind ha_obs_ex
  obtain ⟨a', hva, haa', hobs_aa'⟩ := ha_obs_ex hr2
  obtain ⟨i₀, hi₀_mem, ha_i₀⟩ := Finset.mem_biUnion.mp (show a.1 ∈ D_fin from a.2)
  have hka_le : completePartiteNumber (kotzigGraph H c a.1) ≤
      inducedPartiteNumber H c D a + s :=
    claim3_completePartiteNumber_le hH c hno4 hno3 hv_not_D (hK a.1) hva haa' hobs_aa' I₂ Npart
      (fun w hwv ↦ by
        have hw_er : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
        rw [← hDD'_union] at hw_er
        exact (Finset.mem_union.mp hw_er).imp id Finset.mem_biUnion.mp)
      (fun _ hj₂ _ _ hx hy ↦ by
        obtain ⟨hvx, hxP⟩ := (hNpart_mem _ _).mp hx
        obtain ⟨hvy, hyP⟩ := (hNpart_mem _ _).mp hy
        exact ⟨hvx, hvy, samePart_iff.mpr fun hadj ↦ (hP_adj hxP hyP).mp hadj rfl⟩)
      (fun j hj₂ _ hy ↦ by
        have hij₀ : i₀ ≠ j := fun heq ↦ Finset.disjoint_left.mp hI_disj hi₀_mem (heq ▸ hj₂)
        obtain ⟨_, hvy, hdiff⟩ := hnot_samePart_of_ne hij₀ ha_i₀ hy
        exact ⟨hvy, hdiff⟩)
  have hka_ge : Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c a.1) := hk_ge a.1
  omega

/-- Every vertex `v` of an `H`-colored complete graph `(⊤ : SimpleGraph V)` of order `n ≥ 3` under
a symmetric transition digraph `H` lies on an `H`-cycle of length `3` starting and ending at `v`,
provided each Kotzig auxiliary graph `kotzigGraph H c x` is complete `k x`-partite with
`(n + 1) / 2 ≤ k x` and `(⊤ : SimpleGraph V)` contains no simple `4`-cycle with `3` obstructions. -/
theorem exists_isHCycle_length_three {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn : 3 ≤ Fintype.card V)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 3 := by
  have hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite :=
    fun x ↦ (hk_part x).isCompleteMultipartite
  have hk_nat : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x) := by
    intro x
    have _ : Finite ((⊤ : SimpleGraph V).incidenceSet x) := Set.toFinite _
    have hk_eq : k x = completePartiteNumber (kotzigGraph H c x) :=
      (isCompleteKPartite_iff_eq_completePartiteNumber (hK x)).mp (hk_part x)
    have hreal : (Fintype.card V : ℝ) + 1 ≤ 2 * (k x : ℝ) := by
      have h := (div_le_iff₀ (two_pos : (0 : ℝ) < 2)).mp (hk_ge x)
      linarith
    rw [hk_eq] at hreal
    exact_mod_cast hreal
  exact exists_isHCycle_length_three_of_completePartiteNumber hH c hn hK hk_nat hno4 v

/-- Equivalent cycle-support presentation of `H`-cycle membership: `v` starts and ends an `H`-cycle
of length `l` if and only if `v` belongs to the support of some `H`-cycle of length `l`. -/
theorem exists_walk_self_isHCycle_iff_exists_mem_support {V C : Type*} {G : SimpleGraph V}
    (H : Digraph C) (c : G.EdgeLabeling C) (v : V) (l : ℕ) :
    (∃ p : G.Walk v v, IsHCycle H c p ∧ p.length = l) ↔
      ∃ (u : V) (p : G.Walk u u), IsHCycle H c p ∧ p.length = l ∧ v ∈ p.support := by
  classical
  refine ⟨fun ⟨p, hp, hlen⟩ ↦ ⟨v, p, hp, hlen, Walk.start_mem_support p⟩, ?_⟩
  rintro ⟨u, p, hp, hlen, hv⟩
  refine ⟨p.rotate v hv, hp.rotate hv, ?_⟩
  have hrot_len : (p.rotate v hv).length = p.length := by
    rw [Walk.rotate, Walk.length_append, add_comm, ← Walk.length_append, Walk.take_spec]
  exact hrot_len.trans hlen

/-- Support-membership formulation of `exists_isHCycle_length_three`: under the hypotheses of the
length-`3` `H`-cycle theorem, every vertex `v` belongs to the support of an `H`-cycle of length
`3`. -/
theorem exists_isHCycle_length_three_mem_support {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn : 3 ≤ Fintype.card V)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      IsHCycle H c p ∧ p.length = 3 ∧ v ∈ p.support :=
  (exists_walk_self_isHCycle_iff_exists_mem_support H c v 3).mp
    (exists_isHCycle_length_three hH c hn hk_part hk_ge hno4 v)

end ThreeHCycleTheorem

/-! ### Specialization to Properly Colored Cycles of Length $3$ -/

section ProperThreeCycleCorollary

/-- Every vertex `v` of an edge-colored complete graph `(⊤ : SimpleGraph V)` of order `n ≥ 3`
satisfying `(n + 1) / 2 ≤ c.colorDegree x` at every vertex `x` lies on a properly edge-colored
cycle of length `3`. -/
theorem exists_isProperlyColoredCycle_length_three {V C : Type*} [Fintype V]
    (c : TopEdgeLabeling V C) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (c.colorDegree x : ℝ)) (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, p.IsProperlyColoredCycle c ∧ p.length = 3 := by
  let H : Digraph C := (⊤ : SimpleGraph C).toDigraph
  have hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (c.colorDegree x) := by
    intro x
    have _ : Finite ((⊤ : SimpleGraph V).incidenceSet x) := Set.toFinite _
    exact (isCompleteKPartite_iff_eq_completePartiteNumber
      (kotzigGraph_toDigraph_top_isCompleteMultipartite c x)).mpr
        (completePartiteNumber_kotzigGraph_toDigraph_top c x).symm
  have hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3 := by
    rintro ⟨u, p, _, hlen, hcnt⟩
    exact cycleObstructionCount_toDigraph_top_ne_three_of_length_four c p hlen hcnt
  obtain ⟨p, hp, hlen⟩ :=
    exists_isHCycle_length_three isSymmetric_toDigraph_top c hn hk_part hdeg hno4 v
  exact ⟨p, (isHCycle_toDigraph_top_iff c p).mp hp, hlen⟩

/-- Natural-number color-degree inequality form of `exists_isProperlyColoredCycle_length_three`. -/
theorem exists_isProperlyColoredCycle_length_three_of_nat {V C : Type*} [Fintype V]
    (c : TopEdgeLabeling V C) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ x : V, Fintype.card V + 1 ≤ 2 * c.colorDegree x) (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, p.IsProperlyColoredCycle c ∧ p.length = 3 := by
  refine exists_isProperlyColoredCycle_length_three c hn (fun x ↦ ?_) v
  rw [div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
  have hcast : ((Fintype.card V + 1 : ℕ) : ℝ) ≤ ((2 * c.colorDegree x : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hdeg x)
  simpa [Nat.cast_mul, mul_comm] using hcast

/-- Support-membership formulation of `exists_isProperlyColoredCycle_length_three`. -/
theorem exists_isProperlyColoredCycle_length_three_mem_support {V C : Type*} [Fintype V]
    (c : TopEdgeLabeling V C) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (c.colorDegree x : ℝ)) (v : V) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsProperlyColoredCycle c ∧ p.length = 3 ∧ v ∈ p.support := by
  obtain ⟨p, hp, hlen⟩ := exists_isProperlyColoredCycle_length_three c hn hdeg v
  exact ⟨v, p, hp, hlen, Walk.start_mem_support p⟩

end ProperThreeCycleCorollary

/-! ### Hypothesis-Tightness and Proper-Coloring Separation Summaries -/

section TightnessBridges

open TightnessExamples

private lemma isCompleteKPartite_of_surjective_part {W : Type*} {Γ : SimpleGraph W} {k : ℕ}
    (ePart : W → Fin k) (hsurj : Surjective ePart)
    (hadj : ∀ a b : W, Γ.Adj a b ↔ ePart a ≠ ePart b) :
    IsCompleteKPartite Γ k := by
  rw [isCompleteKPartite_def]
  refine ⟨fun i ↦ {a : W | ePart a = i}, fun i ↦ let ⟨a, ha⟩ := hsurj i; ⟨a, ha⟩,
    fun i j hij ↦ Set.disjoint_left.mpr fun a hai haj ↦ hij (hai.symm.trans haj),
    Set.ext fun a ↦ by simp, fun i j x hx y hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hx hy; rw [hadj, hx, hy]

/-! #### Four-Vertex Tightness Witness (`Fin 4`) -/

/-- Every Kotzig auxiliary graph in the `4`-vertex tightness witness on `Fin 4` is complete
`2`-partite. -/
theorem fourVertex_kotzigGraph_isCompleteKPartite (x : Fin 4) :
    IsCompleteKPartite (kotzigGraph fourVertexDigraph fourVertexColoring x) 2 :=
  isCompleteKPartite_of_surjective_part (fourVertexEdgePart x)
    (fourVertexEdgePart_surjective x) (fourVertexKotzigGraph_adj_iff x)

/-- Every Kotzig auxiliary graph in the `4`-vertex tightness witness has `completePartiteNumber`
equal to `2`. -/
theorem fourVertex_completePartiteNumber (x : Fin 4) :
    completePartiteNumber (kotzigGraph fourVertexDigraph fourVertexColoring x) = 2 := by
  have hk := fourVertex_kotzigGraph_isCompleteKPartite x
  exact ((isCompleteKPartite_iff_eq_completePartiteNumber hk.isCompleteMultipartite).mp hk).symm

/-- No simple `4`-cycle in the `4`-vertex witness on `Fin 4` has `cycleObstructionCount = 3`. -/
theorem fourVertex_no_four_cycle_three_cycleObstructionCount :
    ¬ ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧
        cycleObstructionCount fourVertexDigraph fourVertexColoring p = 3 :=
  fun ⟨u, p, hp, hlen, hcnt⟩ ↦ fourVertex_no_four_cycle_three_obstructions u p hp hlen hcnt

/-- Exact `cycleObstructionCount` values on the three `4`-cycles `(0, 1, 2, 3, 0)` (`0`),
`(0, 1, 3, 2, 0)` (`2`), and `(0, 3, 1, 2, 0)` (`2`) in the `4`-vertex witness. -/
theorem fourVertex_four_cycles_cycleObstructionCount :
    cycleObstructionCount fourVertexDigraph fourVertexColoring
        (walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 2) (w := 3)
          (by decide) (by decide) (by decide) (by decide)) = 0 ∧
      cycleObstructionCount fourVertexDigraph fourVertexColoring
        (walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 3) (w := 2)
          (by decide) (by decide) (by decide) (by decide)) = 2 ∧
      cycleObstructionCount fourVertexDigraph fourVertexColoring
        (walk4 (G := ⊤) (x := (0 : Fin 4)) (y := 3) (z := 1) (w := 2)
          (by decide) (by decide) (by decide) (by decide)) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _
        (walk4_isCycle _ _ _ _ (by decide) (by decide)),
      fourVertex_obstructionSet_abcd, Set.ncard_empty]
  · rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _
        (walk4_isCycle _ _ _ _ (by decide) (by decide)),
      fourVertex_obstructionSet_abdc, Set.ncard_pair (by decide)]
  · rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _
        (walk4_isCycle _ _ _ _ (by decide) (by decide)),
      fourVertex_obstructionSet_adbc, Set.ncard_pair (by decide)]

/-- Each of the three triangles `(0, 1, 2, 0)`, `(0, 2, 3, 0)`, and `(0, 1, 3, 0)` through `0` in
the `4`-vertex witness has `cycleObstructionCount = 1`. -/
theorem fourVertex_three_triangles_cycleObstructionCount :
    cycleObstructionCount fourVertexDigraph fourVertexColoring
        (walk3 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 2)
          (by decide) (by decide) (by decide)) = 1 ∧
      cycleObstructionCount fourVertexDigraph fourVertexColoring
        (walk3 (G := ⊤) (x := (0 : Fin 4)) (y := 2) (z := 3)
          (by decide) (by decide) (by decide)) = 1 ∧
      cycleObstructionCount fourVertexDigraph fourVertexColoring
        (walk3 (G := ⊤) (x := (0 : Fin 4)) (y := 1) (z := 3)
          (by decide) (by decide) (by decide)) = 1 := by
  rcases fourVertex_three_triangles_obstructions with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _ (walk3_isCycle _ _ _),
      h1, Set.ncard_singleton]
  · rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _ (walk3_isCycle _ _ _),
      h2, Set.ncard_singleton]
  · rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _ (walk3_isCycle _ _ _),
      h3, Set.ncard_singleton]

/-- Vertex `0` in the `4`-vertex witness on `Fin 4` lies on no `H`-cycle of length `3`. -/
theorem fourVertex_not_exists_isHCycle_length_three_zero :
    (¬ ∃ p : (⊤ : SimpleGraph (Fin 4)).Walk 0 0,
        IsHCycle fourVertexDigraph fourVertexColoring p ∧ p.length = 3) ∧
      (¬ ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u),
        IsHCycle fourVertexDigraph fourVertexColoring p ∧ p.length = 3 ∧
          (0 : Fin 4) ∈ p.support) := by
  have hsupp : ¬ ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u),
      IsHCycle fourVertexDigraph fourVertexColoring p ∧ p.length = 3 ∧
        (0 : Fin 4) ∈ p.support :=
    fun ⟨u, p, hp, hlen, hmem⟩ ↦
      fourVertex_not_exists_three_isHCycle_zero ⟨u, p, hmem, hlen, hp⟩
  exact ⟨fun hex ↦ hsupp
    ((exists_walk_self_isHCycle_iff_exists_mem_support _ _ 0 3).mp hex), hsupp⟩

/-- Summary of the `4`-vertex tightness witness on `Fin 4`: every local Kotzig graph is complete
`2`-partite (`2 < (4 + 1) / 2`), no `4`-cycle has `3` obstructions, and vertex `0` lies on no
`H`-cycle of length `3`. -/
theorem fourVertex_tightness_summary :
    fourVertexDigraph.IsSymmetric ∧
      (∀ x : Fin 4, IsCompleteKPartite (kotzigGraph fourVertexDigraph fourVertexColoring x) 2) ∧
      (2 : ℝ) < ((Fintype.card (Fin 4) : ℝ) + 1) / 2 ∧
      (¬ ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u),
        p.IsCycle ∧ p.length = 4 ∧
          cycleObstructionCount fourVertexDigraph fourVertexColoring p = 3) ∧
      (¬ ∃ p : (⊤ : SimpleGraph (Fin 4)).Walk 0 0,
        IsHCycle fourVertexDigraph fourVertexColoring p ∧ p.length = 3) :=
  ⟨fourVertexDigraph_isSymmetric, fourVertex_kotzigGraph_isCompleteKPartite,
    (fourVertex_partCount_lt_threshold 0).2, fourVertex_no_four_cycle_three_cycleObstructionCount,
    fourVertex_not_exists_isHCycle_length_three_zero.1⟩

/-! #### Seven-Vertex Tightness Witness (`Fin 7`) -/

/-- Every Kotzig auxiliary graph in the `7`-vertex tightness witness on `Fin 7` is complete
`4`-partite. -/
theorem sevenVertex_kotzigGraph_isCompleteKPartite (a : Fin 7) :
    IsCompleteKPartite (kotzigGraph sevenVertexDigraph sevenVertexColoring a) 4 :=
  isCompleteKPartite_of_surjective_part (sevenVertexEdgePart a)
    (sevenVertexEdgePart_surjective a) (sevenVertexKotzigGraph_adj_iff a)

/-- Every Kotzig auxiliary graph in the `7`-vertex tightness witness has `completePartiteNumber`
equal to `4`. -/
theorem sevenVertex_completePartiteNumber (a : Fin 7) :
    completePartiteNumber (kotzigGraph sevenVertexDigraph sevenVertexColoring a) = 4 := by
  have hk := sevenVertex_kotzigGraph_isCompleteKPartite a
  exact ((isCompleteKPartite_iff_eq_completePartiteNumber hk.isCompleteMultipartite).mp hk).symm

/-- Every one of the `15` triangles `(0, a, b, 0)` (`0 < a < b`) through `0` in `Fin 7` has
`cycleObstructionCount = 1`. -/
theorem sevenVertex_fifteen_triangles_cycleObstructionCount (a b : Fin 7) (ha : 0 < a)
    (hab : a < b) :
    cycleObstructionCount sevenVertexDigraph sevenVertexColoring
      (walk3 (G := ⊤) (x := (0 : Fin 7)) (y := a) (z := b)
        (Ne.symm (Fin.ne_of_gt ha)) (Fin.ne_of_lt hab) (Fin.ne_of_gt (lt_trans ha hab))) = 1 := by
  rw [← ncard_obstructionSet_eq_cycleObstructionCount _ _ (walk3_isCycle _ _ _),
    sevenVertex_fifteen_triangles_obstructions a b ha hab, Set.ncard_singleton]

/-- The `7`-vertex witness on `Fin 7` contains a simple `4`-cycle `(0, 6, 1, 5, 0)` with
`cycleObstructionCount = 3`. -/
theorem sevenVertex_exists_four_cycle_three_cycleObstructionCount :
    ∃ (u : Fin 7) (p : (⊤ : SimpleGraph (Fin 7)).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧
        cycleObstructionCount sevenVertexDigraph sevenVertexColoring p = 3 :=
  ⟨0, walk4 (G := ⊤) (x := (0 : Fin 7)) (y := 6) (z := 1) (w := 5)
      (by decide) (by decide) (by decide) (by decide),
    sevenVertex_cycleObstructionCount_rsxt.1, rfl, sevenVertex_cycleObstructionCount_rsxt.2⟩

/-- Vertex `0` in the `7`-vertex witness on `Fin 7` lies on no `H`-cycle of length `3`. -/
theorem sevenVertex_not_exists_isHCycle_length_three_zero :
    (¬ ∃ p : (⊤ : SimpleGraph (Fin 7)).Walk 0 0,
        IsHCycle sevenVertexDigraph sevenVertexColoring p ∧ p.length = 3) ∧
      (¬ ∃ (u : Fin 7) (p : (⊤ : SimpleGraph (Fin 7)).Walk u u),
        IsHCycle sevenVertexDigraph sevenVertexColoring p ∧ p.length = 3 ∧
          (0 : Fin 7) ∈ p.support) := by
  have hsupp : ¬ ∃ (u : Fin 7) (p : (⊤ : SimpleGraph (Fin 7)).Walk u u),
      IsHCycle sevenVertexDigraph sevenVertexColoring p ∧ p.length = 3 ∧
        (0 : Fin 7) ∈ p.support :=
    fun ⟨u, p, hp, hlen, hmem⟩ ↦
      sevenVertex_not_exists_three_isHCycle_zero ⟨u, p, hmem, hlen, hp⟩
  exact ⟨fun hex ↦ hsupp
    ((exists_walk_self_isHCycle_iff_exists_mem_support _ _ 0 3).mp hex), hsupp⟩

/-- Summary of the `7`-vertex tightness witness on `Fin 7`: every local Kotzig graph is complete
`4`-partite (`(7 + 1) / 2 ≤ 4`), a simple `4`-cycle has `3` obstructions, and vertex `0` lies on no
`H`-cycle of length `3`. -/
theorem sevenVertex_tightness_summary :
    sevenVertexDigraph.IsSymmetric ∧
      (∀ a : Fin 7, IsCompleteKPartite (kotzigGraph sevenVertexDigraph sevenVertexColoring a) 4) ∧
      ((Fintype.card (Fin 7) : ℝ) + 1) / 2 ≤ (4 : ℝ) ∧
      (∃ (u : Fin 7) (p : (⊤ : SimpleGraph (Fin 7)).Walk u u),
        p.IsCycle ∧ p.length = 4 ∧
          cycleObstructionCount sevenVertexDigraph sevenVertexColoring p = 3) ∧
      (¬ ∃ p : (⊤ : SimpleGraph (Fin 7)).Walk 0 0,
        IsHCycle sevenVertexDigraph sevenVertexColoring p ∧ p.length = 3) :=
  ⟨sevenVertexDigraph_isSymmetric, sevenVertex_kotzigGraph_isCompleteKPartite,
    (sevenVertex_partCount_ge_threshold 0).2,
    sevenVertex_exists_four_cycle_three_cycleObstructionCount,
    sevenVertex_not_exists_isHCycle_length_three_zero.1⟩

/-! #### Five-Vertex Separation and Joint Non-Vacuity Witness (`Fin 5`) -/

/-- Every Kotzig auxiliary graph in the `5`-vertex looped witness on `Fin 5` is complete
`fiveVertexPartCount x`-partite. -/
theorem fiveVertex_kotzigGraph_isCompleteKPartite (x : Fin 5) :
    IsCompleteKPartite (kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x)
      (fiveVertexPartCount x) :=
  isCompleteKPartite_of_surjective_part (fiveVertexEdgePart x)
    (fiveVertexEdgePart_surjective x) (fiveVertexKotzigGraph_adj_iff x)

/-- Every Kotzig auxiliary graph in the `5`-vertex looped witness has `completePartiteNumber` equal
to `fiveVertexPartCount x`. -/
theorem fiveVertex_completePartiteNumber (x : Fin 5) :
    completePartiteNumber (kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x) =
      fiveVertexPartCount x := by
  have hk := fiveVertex_kotzigGraph_isCompleteKPartite x
  exact ((isCompleteKPartite_iff_eq_completePartiteNumber hk.isCompleteMultipartite).mp hk).symm

/-- No simple `3`-cycle in the `5`-vertex looped witness has `cycleObstructionCount = 2`. -/
theorem fiveVertex_no_three_cycle_two_cycleObstructionCount :
    ¬ ∃ (u : Fin 5) (p : (⊤ : SimpleGraph (Fin 5)).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧
        cycleObstructionCount fiveVertexLoopedDigraph fiveVertexLoopedColoring p = 2 := by
  rintro ⟨u, p, hp, _, hcnt⟩; have hle := fiveVertex_cycleObstructionCount_le_one hp; omega

/-- No simple `4`-cycle in the `5`-vertex looped witness has `cycleObstructionCount = 3`. -/
theorem fiveVertex_no_four_cycle_three_cycleObstructionCount :
    ¬ ∃ (u : Fin 5) (p : (⊤ : SimpleGraph (Fin 5)).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧
        cycleObstructionCount fiveVertexLoopedDigraph fiveVertexLoopedColoring p = 3 := by
  rintro ⟨u, p, hp, _, hcnt⟩; have hle := fiveVertex_cycleObstructionCount_le_one hp; omega

/-- Joint intended-domain non-vacuity and proper-coloring separation on `Fin 5`:
`(fiveVertexLoopedDigraph, fiveVertexLoopedColoring)` is a genuinely looped symmetric transition
coloring satisfying all hypotheses and conclusions for both length-`3` and length-`4` `H`-cycles,
whereas every vertex fails the proper-coloring threshold `(5 + 1) / 2 ≤ c.colorDegree x` and
`(⊤ : SimpleGraph (Fin 5))` contains zero properly colored cycles of any length. -/
theorem fiveVertex_nonvacuity_and_proper_separation :
    fiveVertexLoopedDigraph.IsSymmetric ∧
      ¬ fiveVertexLoopedDigraph.IsLoopless ∧
      4 ≤ Fintype.card (Fin 5) ∧
      Fintype.card (Fin 5) < 9 ∧
      (∀ x : Fin 5, IsCompleteKPartite
        (kotzigGraph fiveVertexLoopedDigraph fiveVertexLoopedColoring x)
        (fiveVertexPartCount x)) ∧
      (∀ x : Fin 5, ((Fintype.card (Fin 5) : ℝ) + 1) / 2 ≤ (fiveVertexPartCount x : ℝ)) ∧
      (¬ ∃ (u : Fin 5) (p : (⊤ : SimpleGraph (Fin 5)).Walk u u),
        p.IsCycle ∧ p.length = 3 ∧
          cycleObstructionCount fiveVertexLoopedDigraph fiveVertexLoopedColoring p = 2) ∧
      (¬ ∃ (u : Fin 5) (p : (⊤ : SimpleGraph (Fin 5)).Walk u u),
        p.IsCycle ∧ p.length = 4 ∧
          cycleObstructionCount fiveVertexLoopedDigraph fiveVertexLoopedColoring p = 3) ∧
      (∀ x : Fin 5,
        (∃ p : (⊤ : SimpleGraph (Fin 5)).Walk x x,
          IsHCycle fiveVertexLoopedDigraph fiveVertexLoopedColoring p ∧ p.length = 3) ∧
        (∃ q : (⊤ : SimpleGraph (Fin 5)).Walk x x,
          IsHCycle fiveVertexLoopedDigraph fiveVertexLoopedColoring q ∧ q.length = 4)) ∧
      (∀ x : Fin 5,
        (fiveVertexLoopedColoring.colorDegree x : ℝ) < ((Fintype.card (Fin 5) : ℝ) + 1) / 2) ∧
      (¬ ∃ (u : Fin 5) (p : (⊤ : SimpleGraph (Fin 5)).Walk u u),
        p.IsProperlyColoredCycle fiveVertexLoopedColoring) :=
  ⟨fiveVertexLoopedDigraph_isSymmetric, fiveVertexLoopedDigraph_not_isLoopless.1,
    by decide, by decide, fiveVertex_kotzigGraph_isCompleteKPartite,
    fun x ↦ (fiveVertex_partCount_ge_threshold x).2,
    fiveVertex_no_three_cycle_two_cycleObstructionCount,
    fiveVertex_no_four_cycle_three_cycleObstructionCount,
    fiveVertex_exists_isHCycle_length_three_and_four,
    fun x ↦ (fiveVertex_colorDegree_lt_three.2 x).2,
    fiveVertex_not_exists_isProperlyColoredCycle⟩

end TightnessBridges

end Papers.arxiv_2207_01699
