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

public import Papers.arxiv_2207_01699.ThreeCycles

import Mathlib.Tactic.Linarith

/-!
# Cycles of Length 4 in Large $H$-Colored Complete Graphs ($n \ge 9$) and `Fin 9` Separation

This module formalizes the existence theorem for $H$-cycles of length $4$ through every vertex of
an $H$-colored complete graph of order $n \ge 9$, together with an explicit $9$-vertex looped
transition coloring on `Fin 9` witnessing joint intended-domain hypothesis non-vacuity and strict
separation from properly edge-colored cycles, from Hortensia Galeana-Sánchez, Felipe
Hernández-Lorenzana, and Rocío Sánchez-López, *"Cycles of length 3 and 4 in edge-colored complete
graphs with restrictions in the color transitions"* (`arXiv:2207.01699`), in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_nine_le_completePartiteNumber`,
  `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_nine_le`,
  `Papers.«arxiv-2207.01699».exists_isHCycle_length_four_of_nine_le_mem_support`: every vertex of
  an $H$-colored $K_n$ ($n \ge 9$) under a symmetric transition digraph $H$ with complete
  $k_x$-partite Kotzig auxiliary graphs satisfying $k_x \ge (n + 1) / 2$, no $2$-obstructed
  $3$-cycle, and no $3$-obstructed $4$-cycle lies on an $H$-cycle of length $4$.
- `Papers.«arxiv-2207.01699».nineVertexLoopedColoring`,
  `Papers.«arxiv-2207.01699».nineVertexPartCount`,
  `Papers.«arxiv-2207.01699».nineVertex_kotzigGraph_isCompleteKPartite`,
  `Papers.«arxiv-2207.01699».nineVertex_cycleObstructionCount_le_one`,
  `Papers.«arxiv-2207.01699».nineVertex_exists_isHCycle_length_three_and_four`,
  `Papers.«arxiv-2207.01699».nineVertex_not_exists_isProperlyColoredCycle`,
  `Papers.«arxiv-2207.01699».nineVertex_nonvacuity_and_proper_separation`: explicit looped
  two-color witness on $K_9$ (`Fin 9`) satisfying every hypothesis of the $n \ge 9$ theorem while
  having $\delta^c(x) \le 2 < (9 + 1) / 2$ everywhere and zero properly colored cycles.

## Source correspondence

- `Cycles_of_length_3_and_4_in_edge-colored_complete_graphs.tex`
  (`arXiv:2207.01699`):
  - Theorem 1.4 (`\label{teo:4Hciclo-2}`, lines 145–153) and its proof in Section 4
    (lines 414–656; note minor inline prose slips in Claim 2 line 467 writing $uy_1 \in P_i^w$ for
    $wy_1 \in P_i^w$, Claim 4.2 line 506 writing "is an obstruction ... is not an obstruction" for
    the reverse, Case 5.4 line 590 writing "$v$ is not an obstruction" for "$x$ is an obstruction",
    and Cases 7.1–7.2 lines 616 & 633 writing $wy \in P_1^y$ for $vy \in P_1^y$, none of which
    affect the theorem statement):
    `exists_isHCycle_length_four_of_nine_le_completePartiteNumber`,
    `exists_isHCycle_length_four_of_nine_le`,
    `exists_isHCycle_length_four_of_nine_le_mem_support`.
  - Nine-vertex counterpart of Remark 4.1 (`\label{fig:contraejemplo}`, lines 683–693) in the
    $n \ge 9$ regime: `nineVertexLoopedColoring`, `nineVertexPartCount`,
    `nineVertex_nonvacuity_and_proper_separation`.
-/

@[expose] public section

namespace Papers.arxiv_2207_01699

open SimpleGraph Finset Function

/-! ### Private Helpers for Neighbor-Part Equivalence and Cycle Obstructions -/

section PrivateHelpers

variable {V C : Type*}

/-- File-local shorthand for `SamePart` in `kotzigNeighborGraph H c z` on `⊤ : SimpleGraph V`. -/
private def sp (H : Digraph C) (c : TopEdgeLabeling V C) (z x y : V) (hzx : z ≠ x) (hzy : z ≠ y) :
    Prop :=
  SamePart (kotzigNeighborGraph H c z) ⟨x, hzx⟩ ⟨y, hzy⟩

private lemma sp_refl (H : Digraph C) (c : TopEdgeLabeling V C) (z x : V) (hzx : z ≠ x) :
    sp H c z x x hzx hzx :=
  samePart_refl (kotzigNeighborGraph H c z) ⟨x, hzx⟩

private lemma sp_symm {H : Digraph C} {c : TopEdgeLabeling V C} {z x y : V} {hzx : z ≠ x}
    {hzy : z ≠ y} (h : sp H c z x y hzx hzy) : sp H c z y x hzy hzx :=
  SamePart.symm h

private lemma not_sp_symm {H : Digraph C} {c : TopEdgeLabeling V C} {z x y : V} {hzx : z ≠ x}
    {hzy : z ≠ y} (h : ¬ sp H c z x y hzx hzy) : ¬ sp H c z y x hzy hzx :=
  fun hyx ↦ h (sp_symm hyx)

private lemma sp_trans {H : Digraph C} {c : TopEdgeLabeling V C} {z x y w : V}
    (hKz : (kotzigGraph H c z).IsCompleteMultipartite) {hzx : z ≠ x} {hzy : z ≠ y} {hzw : z ≠ w}
    (hxy : sp H c z x y hzx hzy) (hyw : sp H c z y w hzy hzw) :
    sp H c z x w hzx hzw :=
  SamePart.trans ((kotzigGraph_isCompleteMultipartite_iff_neighbor H c z).mp hKz) hxy hyw

private lemma not_sp_of_sp_of_not_sp {H : Digraph C} {c : TopEdgeLabeling V C} {z x y w : V}
    (hKz : (kotzigGraph H c z).IsCompleteMultipartite) {hzx : z ≠ x} {hzy : z ≠ y} {hzw : z ≠ w}
    (hxy : sp H c z x y hzx hzy) (hnxw : ¬ sp H c z x w hzx hzw) :
    ¬ sp H c z y w hzy hzw :=
  fun hyw ↦ hnxw (sp_trans hKz hxy hyw)

private lemma sp_iff_obstruction {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    {z x y : V} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    sp H c z x y hzx hzy ↔ IsTwoStepObstruction H c (G := ⊤) hzx.symm hzy :=
  samePart_kotzigNeighborGraph_iff_obstruction hH c hzx.symm hzy.symm hxy

private lemma partOf_eq_iff {α : Type*} {Γ : SimpleGraph α} (hΓ : Γ.IsCompleteMultipartite)
    (w₁ w₂ : α) :
    ({u : α | ¬ Γ.Adj w₁ u} : Set α) = {u : α | ¬ Γ.Adj w₂ u} ↔ SamePart Γ w₁ w₂ := by
  rw [samePart_iff]
  refine ⟨fun heq ↦ ?_, fun h₁₂ ↦ Set.ext fun u ↦ ?_⟩
  · have hw₂ : w₂ ∈ ({u : α | ¬ Γ.Adj w₂ u} : Set α) := Γ.loopless.irrefl w₂
    rwa [← heq] at hw₂
  · exact ⟨fun h₁u ↦ hΓ.trans w₂ w₁ u (fun h ↦ h₁₂ h.symm) h₁u,
      fun h₂u ↦ hΓ.trans w₁ w₂ u h₁₂ h₂u⟩

/-- If `v` lies on no `H`-cycle of length `4`, then no `4`-cycle `(v, x₁, x₂, x₃, v)` can have
adjacent edges in distinct parts at all four vertices. -/
private lemma not_unobstructed_walk4 {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    {v x₁ x₂ x₃ : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (h₀₁ : v ≠ x₁) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₃₀ : x₃ ≠ v)
    (h₀₂ : v ≠ x₂) (h₁₃ : x₁ ≠ x₃)
    (h₀ : ¬ sp H c v x₃ x₁ h₃₀.symm h₀₁)
    (h₁ : ¬ sp H c x₁ v x₂ h₀₁.symm h₁₂)
    (h₂ : ¬ sp H c x₂ x₁ x₃ h₁₂.symm h₂₃)
    (h₃ : ¬ sp H c x₃ x₂ v h₂₃.symm h₃₀) : False := by
  rw [sp_iff_obstruction hH c h₃₀.symm h₀₁ h₁₃.symm, isTwoStepObstruction_def,
    Classical.not_not] at h₀
  rw [sp_iff_obstruction hH c h₀₁.symm h₁₂ h₀₂, isTwoStepObstruction_def,
    Classical.not_not] at h₁
  rw [sp_iff_obstruction hH c h₁₂.symm h₂₃ h₁₃, isTwoStepObstruction_def,
    Classical.not_not] at h₂
  rw [sp_iff_obstruction hH c h₂₃.symm h₃₀ h₀₂.symm, isTwoStepObstruction_def,
    Classical.not_not] at h₃
  exact hno4_v ⟨walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀,
    (isHCycle_walk4_iff H c h₀₁ h₁₂ h₂₃ h₃₀ h₀₂ h₁₃).mpr ⟨h₁, h₂, h₃, h₀⟩,
    walk4_length h₀₁ h₁₂ h₂₃ h₃₀⟩

/-- Under `hno3`, no triangle `(x₀, x₁, x₂, x₀)` can have same-part edges at `x₀` and `x₁` and
distinct-part edges at `x₂`. -/
private lemma not_two_obstructed_walk3 {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C)
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    {x₀ x₁ x₂ : V} (h₀₁ : x₀ ≠ x₁) (h₁₂ : x₁ ≠ x₂) (h₂₀ : x₂ ≠ x₀)
    (h₀ : sp H c x₀ x₂ x₁ h₂₀.symm h₀₁)
    (h₁ : sp H c x₁ x₀ x₂ h₀₁.symm h₁₂)
    (h₂ : ¬ sp H c x₂ x₁ x₀ h₁₂.symm h₂₀) : False := by
  classical
  have hobs₀ := (sp_iff_obstruction hH c h₂₀.symm h₀₁ h₁₂.symm).mp h₀
  have hobs₁ := (sp_iff_obstruction hH c h₀₁.symm h₁₂ h₂₀.symm).mp h₁
  have hobs₂ := (sp_iff_obstruction hH c h₁₂.symm h₂₀ h₀₁.symm).not.mp h₂
  have hcnt : cycleObstructionCount H c (walk3 (G := ⊤) h₀₁ h₁₂ h₂₀) = 2 := by
    rw [cycleObstructionCount_walk3]; simp [hobs₀, hobs₁, hobs₂]
  exact hno3 ⟨x₀, walk3 (G := ⊤) h₀₁ h₁₂ h₂₀, walk3_isCycle h₀₁ h₁₂ h₂₀,
    walk3_length h₀₁ h₁₂ h₂₀, hcnt⟩

/-- Under `hno4`, if `(x₀, x₁, x₂, x₃, x₀)` has `4` pairwise distinct vertices and is obstructed at
`x₀`, `x₁`, and `x₃`, then it must also be obstructed at `x₂`. -/
private lemma sp_of_three_obstructed_walk4 {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {x₀ x₁ x₂ x₃ : V} (h₀₁ : x₀ ≠ x₁) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₃₀ : x₃ ≠ x₀)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃)
    (h₀ : sp H c x₀ x₃ x₁ h₃₀.symm h₀₁)
    (h₁ : sp H c x₁ x₀ x₂ h₀₁.symm h₁₂)
    (h₃ : sp H c x₃ x₂ x₀ h₂₃.symm h₃₀) :
    sp H c x₂ x₁ x₃ h₁₂.symm h₂₃ := by
  classical
  by_contra h₂
  have hobs₀ := (sp_iff_obstruction hH c h₃₀.symm h₀₁ h₁₃.symm).mp h₀
  have hobs₁ := (sp_iff_obstruction hH c h₀₁.symm h₁₂ h₀₂).mp h₁
  have hobs₂ := (sp_iff_obstruction hH c h₁₂.symm h₂₃ h₁₃).not.mp h₂
  have hobs₃ := (sp_iff_obstruction hH c h₂₃.symm h₃₀ h₀₂.symm).mp h₃
  have hcnt : cycleObstructionCount H c (walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀) = 3 := by
    rw [cycleObstructionCount_walk4]; simp [hobs₀, hobs₁, hobs₂, hobs₃]
  exact hno4 ⟨x₀, walk4 (G := ⊤) h₀₁ h₁₂ h₂₃ h₃₀, walk4_isCycle h₀₁ h₁₂ h₂₃ h₃₀ h₀₂ h₁₃,
    walk4_length h₀₁ h₁₂ h₂₃ h₃₀, hcnt⟩

/-- Shared `HasHDependence` criterion: if `v, w ∉ A` (`v ≠ w`), every `a ∈ A` satisfies
`sp H c a v w`, `¬ sp H c v w a`, and `¬ sp H c w v a`, and `v` lies on no `H`-cycle of length `4`,
then `HasHDependence H c A v`. -/
private lemma hasHDependence_of_vw_props {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    {v w : V} (hvw : v ≠ w)
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    {A : Set V} (hvA : v ∉ A) (hwA : w ∉ A)
    (ha_vw : ∀ a ∈ A, ∀ (hav : a ≠ v) (haw : a ≠ w), sp H c a v w hav haw)
    (hv_wa : ∀ a ∈ A, ∀ hva : v ≠ a, ¬ sp H c v w a hvw hva)
    (hw_va : ∀ a ∈ A, ∀ hwa : w ≠ a, ¬ sp H c w v a hvw.symm hwa) :
    HasHDependence H c A v := by
  refine hasHDependence_top_of_forall hvA fun a ha a' ha' haa' ↦ ?_
  by_contra hnor; push Not at hnor; rcases hnor with ⟨hna, hna'⟩
  have hva : v ≠ a := fun h ↦ hvA (h ▸ ha)
  have hva' : v ≠ a' := fun h ↦ hvA (h ▸ ha')
  have hwa : w ≠ a := fun h ↦ hwA (h ▸ ha)
  have hwa' : w ≠ a' := fun h ↦ hwA (h ▸ ha')
  have hnot_sp_a : ¬ sp H c a v a' hva.symm haa' :=
    (sp_iff_obstruction hH c hva.symm haa' hva').not.mpr hna
  have hnot_sp_a' : ¬ sp H c a' a v haa'.symm hva'.symm :=
    (sp_iff_obstruction hH c haa'.symm hva'.symm hva.symm).not.mpr hna'
  have hnot_sp_awa' : ¬ sp H c a w a' hwa.symm haa' :=
    not_sp_of_sp_of_not_sp (hK a) (ha_vw a ha hva.symm hwa.symm) hnot_sp_a
  exact not_unobstructed_walk4 hH c hno4_v hvw hwa haa' hva'.symm hva hwa'
    (not_sp_symm (hv_wa a' ha' hva')) (hw_va a ha hwa) hnot_sp_awa' hnot_sp_a'

/-- Shared single-extra-part lemma: if `T` is a set of vertices distinct from `r` and `a` (`r ≠ a`),
all vertices of `T` lie in the same part at `r`, and every `z ∈ T` satisfies
`sp H c z r a ∨ sp H c a v z`, then the parts at `a` of all `y ∈ T` consist of at most
`partOf ⟨v, hav⟩` together with one additional part `φ`. -/
private lemma exists_one_part_cover_of_dichotomy {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {r a v : V} (hra : r ≠ a) (hav : a ≠ v) {T : Set V}
    (hTr : ∀ y ∈ T, r ≠ y) (hTa : ∀ y ∈ T, a ≠ y)
    (hT_same_r : ∀ y (hy : y ∈ T) y' (hy' : y' ∈ T), sp H c r y y' (hTr y hy) (hTr y' hy'))
    (hT_dichot : ∀ z (hz : z ∈ T),
      sp H c z r a (hTr z hz).symm (hTa z hz).symm ∨ sp H c a v z hav (hTa z hz)) :
    let Na := (⊤ : SimpleGraph V).neighborSet a
    let Γa := kotzigNeighborGraph H c a
    let partOf (u : Na) : Set Na := {w | ¬ Γa.Adj u w}
    ∃ φ : Set Na, ∀ y (hy : y ∈ T),
      partOf ⟨y, hTa y hy⟩ = partOf ⟨v, hav⟩ ∨ partOf ⟨y, hTa y hy⟩ = φ := by
  intro Na Γa partOf
  have hΓa_mp : Γa.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c a).mp (hK a)
  let T' : Set V := {y : V | ∃ hy : y ∈ T, ¬ sp H c a v y hav (hTa y hy)}
  by_cases hT' : T'.Nonempty
  · obtain ⟨y₀, hy₀T, hny₀⟩ := hT'
    refine ⟨partOf ⟨y₀, hTa y₀ hy₀T⟩, fun y hy ↦ ?_⟩
    by_cases hsp_vy : sp H c a v y hav (hTa y hy)
    · exact .inl ((partOf_eq_iff hΓa_mp ⟨y, hTa y hy⟩ ⟨v, hav⟩).mpr (sp_symm hsp_vy))
    · right
      by_cases hyy₀ : y₀ = y
      · subst hyy₀; rfl
      · have hsp_y₀ : sp H c y₀ r a (hTr y₀ hy₀T).symm (hTa y₀ hy₀T).symm :=
          (hT_dichot y₀ hy₀T).resolve_right hny₀
        have hsp_y : sp H c y r a (hTr y hy).symm (hTa y hy).symm :=
          (hT_dichot y hy).resolve_right hsp_vy
        have hsp_a : sp H c a y₀ y (hTa y₀ hy₀T) (hTa y hy) :=
          sp_of_three_obstructed_walk4 hH c hno4 (hTr y₀ hy₀T) (hTa y₀ hy₀T).symm
            (hTa y hy) (hTr y hy).symm hra hyy₀
            (hT_same_r y hy y₀ hy₀T) hsp_y₀ (sp_symm hsp_y)
        exact (partOf_eq_iff hΓa_mp ⟨y, hTa y hy⟩ ⟨y₀, hTa y₀ hy₀T⟩).mpr (sp_symm hsp_a)
  · refine ⟨partOf ⟨v, hav⟩, fun y hy ↦ .inl ?_⟩
    have hsp_vy : sp H c a v y hav (hTa y hy) := by
      by_contra hnot; exact hT' ⟨y, hy, hnot⟩
    exact (partOf_eq_iff hΓa_mp ⟨y, hTa y hy⟩ ⟨v, hav⟩).mpr (sp_symm hsp_vy)

/-- Shared part-counting contradiction: given `A` with `2 ≤ A.ncard` and `HasHDependence H c A v`,
a disjoint fixed set `F` of size `m + 1` containing `v` and `r` whose edges to `a ∈ A` share `va`'s
part at `a`, and a cover `(A ∪ F)ᶜ = ⋃ i : Fin m, Si i` satisfying the single-part dichotomy at `r`
for every `a ∈ A`, derives `k_a ≤ l_a^D + min |(A ∪ F)ᶜ| m` and reaches an arithmetic
contradiction. -/
private lemma contradiction_of_partition_cover [Fintype V] {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {v r : V} {A F : Set V} {m : ℕ} {Si : Fin m → Set V}
    (hrF : r ∈ F) (hAF_disj : Disjoint A F) (hF_card : F.ncard = m + 1)
    (hA2 : 2 ≤ A.ncard) (hA_dep : HasHDependence H c A v)
    (hF_same_a : ∀ a ∈ A, ∀ z ∈ F, ∀ (hav : a ≠ v) (haz : a ≠ z), sp H c a v z hav haz)
    (hSi_sub : ∀ i : Fin m, Si i ⊆ (A ∪ F)ᶜ)
    (hSi_cover : (A ∪ F)ᶜ ⊆ ⋃ i : Fin m, Si i)
    (hSi_same_r : ∀ (i : Fin m) (y : V), y ∈ Si i → ∀ (y' : V), y' ∈ Si i →
      ∀ (hry : r ≠ y) (hry' : r ≠ y'), sp H c r y y' hry hry')
    (hSi_dichot : ∀ a ∈ A, ∀ (i : Fin m) (z : V), z ∈ Si i →
      ∀ (hzr : z ≠ r) (hza : z ≠ a) (hav : a ≠ v),
        sp H c z r a hzr hza ∨ sp H c a v z hav hza.symm) : False := by
  classical
  have hA_fin : A.Finite := Set.toFinite A
  have hA_ne : A.Nonempty := (Set.ncard_pos hA_fin).mp (by omega)
  obtain ⟨a, ha_ind, ha_obs_ex⟩ :=
    exists_inducedPartiteNumber_le_of_hasHDependence hH hK hA_fin hA_ne hA_dep
  obtain ⟨a', hva, haa', hobs_aa'⟩ := ha_obs_ex hA2
  let Na := (⊤ : SimpleGraph V).neighborSet a.1
  let Γa := kotzigNeighborGraph H c a.1
  have hΓa_mp : Γa.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c a.1).mp (hK a.1)
  let cA := EdgeLabeling.pullback c (Embedding.induce A).toHom
  let NAa := ((⊤ : SimpleGraph V).induce A).neighborSet a
  let ΓAa := kotzigNeighborGraph H cA a
  let incl : NAa → Na := fun y ↦ ⟨y.1.1, y.2⟩
  let partOf (w : Na) : Set Na := {u | ¬ Γa.Adj w u}
  let SD : Set (Set Na) :=
    (fun Q : completePartiteParts ΓAa ↦ partOf (incl Q.2.choose)) '' Set.univ
  have hSD_le : SD.ncard ≤ inducedPartiteNumber H c A a := by
    calc SD.ncard ≤ (Set.univ : Set (completePartiteParts ΓAa)).ncard :=
        Set.ncard_image_le (Set.toFinite _)
      _ = completePartiteNumber ΓAa := by
        rw [Set.ncard_univ, completePartiteNumber_def, Nat.card_coe_set_eq]
      _ = inducedPartiteNumber H c A a := by
        rw [inducedPartiteNumber_def, completePartiteNumber_kotzigGraph_eq_neighbor]
  have hpart_mem_SD_of_A : ∀ {y : V} (hyA : y ∈ A) (hay : a.1 ≠ y), partOf ⟨y, hay⟩ ∈ SD := by
    intro y hyA hay
    let yA : NAa := ⟨⟨y, hyA⟩, hay⟩
    let hQ : ({u : NAa | ¬ ΓAa.Adj yA u} : Set NAa) ∈ completePartiteParts ΓAa := ⟨yA, rfl⟩
    refine ⟨⟨{u : NAa | ¬ ΓAa.Adj yA u}, hQ⟩, Set.mem_univ _, ?_⟩
    have hyA_mem : yA ∈ ({u : NAa | ¬ ΓAa.Adj yA u} : Set NAa) := ΓAa.loopless.irrefl yA
    rw [hQ.choose_spec] at hyA_mem
    have hnot_Aa : ¬ ΓAa.Adj hQ.choose yA := hyA_mem
    have hsame_a : SamePart Γa (incl hQ.choose) ⟨y, hay⟩ := by
      rw [samePart_iff, kotzigNeighborGraph_adj hH, not_and]; intro hne
      rw [kotzigNeighborGraph_adj hH, not_and] at hnot_Aa
      exact hnot_Aa (fun h ↦ hne (congrArg incl h))
    exact (partOf_eq_iff hΓa_mp (incl hQ.choose) ⟨y, hay⟩).mpr hsame_a
  have hv_ne_a' : v ≠ a'.1 := fun h ↦ hA_dep.1 (h ▸ a'.2)
  have hpart_v_mem_SD : partOf ⟨v, hva.symm⟩ ∈ SD := by
    have hsp_va' : SamePart Γa ⟨v, hva.symm⟩ ⟨a'.1, haa'⟩ :=
      (sp_iff_obstruction hH c hva.symm haa' hv_ne_a').mpr hobs_aa'
    have heq : partOf ⟨v, hva.symm⟩ = partOf ⟨a'.1, haa'⟩ :=
      (partOf_eq_iff hΓa_mp ⟨v, hva.symm⟩ ⟨a'.1, haa'⟩).mpr hsp_va'
    exact heq.symm ▸ hpart_mem_SD_of_A a'.2 haa'
  have hpart_mem_SD_of_F : ∀ {z : V} (hzF : z ∈ F) (haz : a.1 ≠ z), partOf ⟨z, haz⟩ ∈ SD := by
    intro z hzF haz
    have hsp := hF_same_a a.1 a.2 z hzF hva.symm haz
    have heq : partOf ⟨z, haz⟩ = partOf ⟨v, hva.symm⟩ :=
      (partOf_eq_iff hΓa_mp ⟨z, haz⟩ ⟨v, hva.symm⟩).mpr (sp_symm hsp)
    exact heq ▸ hpart_v_mem_SD
  let S : Set V := (A ∪ F)ᶜ
  have ha_ne_of_S : ∀ {y : V}, y ∈ S → a.1 ≠ y := fun hy h ↦ hy (.inl (h ▸ a.2))
  have hr_ne_of_S : ∀ {y : V}, y ∈ S → r ≠ y := fun hy h ↦ hy (.inr (h ▸ hrF))
  have hra : r ≠ a.1 := fun h ↦ Set.disjoint_left.mp hAF_disj a.2 (h ▸ hrF)
  -- Bound 1: `k_a ≤ l_a^D + S.ncard`
  let ψ : S → Set Na := fun y ↦ partOf ⟨y.1, ha_ne_of_S y.2⟩
  have hsub_S : completePartiteParts Γa ⊆ SD ∪ ψ '' Set.univ := by
    rintro Q ⟨w, rfl⟩
    by_cases hwAF : w.1 ∈ A ∪ F
    · rcases hwAF with hwA | hwF
      · exact .inl (hpart_mem_SD_of_A hwA w.2)
      · exact .inl (hpart_mem_SD_of_F hwF w.2)
    · exact .inr ⟨⟨w.1, hwAF⟩, Set.mem_univ _, rfl⟩
  have hka_le_S : completePartiteNumber (kotzigGraph H c a.1) ≤
      inducedPartiteNumber H c A a + S.ncard := by
    rw [completePartiteNumber_kotzigGraph_eq_neighbor]
    calc completePartiteNumber Γa = (completePartiteParts Γa).ncard := completePartiteNumber_def Γa
      _ ≤ (SD ∪ ψ '' Set.univ).ncard := Set.ncard_le_ncard hsub_S (Set.toFinite _)
      _ ≤ SD.ncard + (ψ '' Set.univ).ncard := Set.ncard_union_le _ _
      _ ≤ inducedPartiteNumber H c A a + (Set.univ : Set S).ncard :=
        Nat.add_le_add hSD_le (Set.ncard_image_le (Set.toFinite _))
      _ = inducedPartiteNumber H c A a + S.ncard := by
        rw [Set.ncard_univ, Nat.card_coe_set_eq]
  -- Bound 2: `k_a ≤ l_a^D + m`
  have hex_φ : ∀ i : Fin m, ∃ φ : Set Na, ∀ y (hy : y ∈ Si i),
      partOf ⟨y, ha_ne_of_S (hSi_sub i hy)⟩ = partOf ⟨v, hva.symm⟩ ∨
        partOf ⟨y, ha_ne_of_S (hSi_sub i hy)⟩ = φ := fun i ↦
    exists_one_part_cover_of_dichotomy hH c hK hno4 hra hva.symm
      (fun _ hy ↦ hr_ne_of_S (hSi_sub i hy)) (fun _ hy ↦ ha_ne_of_S (hSi_sub i hy))
      (fun y hy y' hy' ↦ hSi_same_r i y hy y' hy' _ _)
      (fun z hz ↦ hSi_dichot a.1 a.2 i z hz _ _ hva.symm)
  choose φ hφ using hex_φ
  have hsub_m : completePartiteParts Γa ⊆ SD ∪ φ '' Set.univ := by
    rintro Q ⟨w, rfl⟩
    by_cases hwAF : w.1 ∈ A ∪ F
    · rcases hwAF with hwA | hwF
      · exact .inl (hpart_mem_SD_of_A hwA w.2)
      · exact .inl (hpart_mem_SD_of_F hwF w.2)
    · obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp (hSi_cover hwAF)
      change partOf ⟨w.1, ha_ne_of_S (hSi_sub i hwi)⟩ ∈ SD ∪ φ '' Set.univ
      rcases hφ i w.1 hwi with h_eq_v | h_eq_φ
      · exact .inl (h_eq_v.symm ▸ hpart_v_mem_SD)
      · exact .inr ⟨i, Set.mem_univ _, h_eq_φ.symm⟩
  have hka_le_m : completePartiteNumber (kotzigGraph H c a.1) ≤
      inducedPartiteNumber H c A a + m := by
    rw [completePartiteNumber_kotzigGraph_eq_neighbor]
    calc completePartiteNumber Γa = (completePartiteParts Γa).ncard := completePartiteNumber_def Γa
      _ ≤ (SD ∪ φ '' Set.univ).ncard := Set.ncard_le_ncard hsub_m (Set.toFinite _)
      _ ≤ SD.ncard + (φ '' Set.univ).ncard := Set.ncard_union_le _ _
      _ ≤ inducedPartiteNumber H c A a + (Set.univ : Set (Fin m)).ncard :=
        Nat.add_le_add hSD_le (Set.ncard_image_le (Set.toFinite _))
      _ = inducedPartiteNumber H c A a + m := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hAF_ncard : (A ∪ F).ncard = A.ncard + (m + 1) := by
    rw [Set.ncard_union_eq hAF_disj (Set.toFinite A) (Set.toFinite F), hF_card]
  have hn_eq : S.ncard + (A.ncard + (m + 1)) = Fintype.card V := by
    rw [← hAF_ncard]
    have h := Set.ncard_union_eq (disjoint_compl_left (a := A ∪ F))
      (Set.toFinite _) (Set.toFinite _)
    rw [Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card] at h
    exact h.symm
  have hka_ge := hk_ge a.1
  omega

/-! ### Auxiliary Vertex-Configuration Contradictions ($n \ge 9$) -/

/-- Symmetric local-part propagation lemma (applied to `z = x` and `z = u`): if `z ∉ {v, w, y}`
satisfies `sp H c w u z`, `¬ sp H c v w z`, and `¬ sp H c z w v`, and `y` already satisfies
`¬ sp H c w u y`, `¬ sp H c w v y`, `sp H c y w v`, and `¬ sp H c v w y`, then `sp H c y w z` and
`¬ sp H c z w y`. -/
private lemma claim1_aux_vertex {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    (hno3 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    {u v w y z : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwu : w ≠ u) (hvy : v ≠ y) (hwy : w ≠ y)
    (hvz : v ≠ z) (hwz : w ≠ z) (hzy : z ≠ y)
    (htri_w : ¬ sp H c w u v hwu hvw.symm)
    (hyw1 : ¬ sp H c w u y hwu hwy) (hyw2 : ¬ sp H c w v y hvw.symm hwy)
    (hy_wv : sp H c y w v hwy.symm hvy.symm) (hvy_not2 : ¬ sp H c v w y hvw hvy)
    (hzw1 : sp H c w u z hwu hwz) (hvz_not2 : ¬ sp H c v w z hvw hvz)
    (hz_not_wv : ¬ sp H c z w v hwz.symm hvz.symm) :
    sp H c y w z hwy.symm hzy.symm ∧ ¬ sp H c z w y hwz.symm hzy := by
  have hwy_not_z : ¬ sp H c w z y hwz hwy := not_sp_of_sp_of_not_sp (hK w) hzw1 hyw1
  have hwv_not_z : ¬ sp H c w v z hvw.symm hwz :=
    fun hwvz ↦ htri_w (sp_trans (hK w) hzw1 (sp_symm hwvz))
  have hy_wz : sp H c y w z hwy.symm hzy.symm := by
    by_contra hny_wz
    by_cases hzv_y : sp H c z v y hvz.symm hzy
    · have hzw_not_y : ¬ sp H c z w y hwz.symm hzy :=
        fun hzwy ↦ hz_not_wv (sp_trans (hK z) hzwy (sp_symm hzv_y))
      have hyz_not_v : ¬ sp H c y z v hzy.symm hvy.symm :=
        fun hyzv ↦ hny_wz (sp_trans (hK y) hy_wv (sp_symm hyzv))
      exact not_unobstructed_walk4 hH c hno4_v hvw hwz hzy hvy.symm hvz hwy
        (not_sp_symm hvy_not2) hwv_not_z hzw_not_y hyz_not_v
    · exact not_unobstructed_walk4 hH c hno4_v hvz hzy hwy.symm hvw.symm hvy hwz.symm
        hvz_not2 hzv_y (not_sp_symm hny_wz) (not_sp_symm hyw2)
  refine ⟨hy_wz, fun hz_wy ↦ ?_⟩
  exact not_two_obstructed_walk3 hH c hno3 hzy hwy.symm hwz
    hz_wy (sp_symm hy_wz) (not_sp_symm hwy_not_z)

private lemma case1_claim1 {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    (hno3 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    {u v w x y : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwu : w ≠ u) (huv : u ≠ v)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (huy : u ≠ y) (hvy : v ≠ y) (hwy : w ≠ y) (hxy : x ≠ y)
    (htri_v : ¬ sp H c v u w huv.symm hvw)
    (htri_w : ¬ sp H c w u v hwu hvw.symm)
    (htri_u : ¬ sp H c u v w huv hwu.symm)
    (hx_w1 : sp H c w u x hwu hwx)
    (hx_uw : sp H c x u w hux.symm hwx.symm)
    (hx_not_wv : ¬ sp H c x w v hwx.symm hvx.symm)
    (hx_v_not1 : ¬ sp H c v u x huv.symm hvx)
    (hx_v_not2 : ¬ sp H c v w x hvw hvx)
    (hyw1 : ¬ sp H c w u y hwu hwy) (hyw2 : ¬ sp H c w v y hvw.symm hwy) :
    sp H c y w v hwy.symm hvy.symm ∧ sp H c y w x hwy.symm hxy.symm ∧
    sp H c y w u hwy.symm huy.symm ∧ ¬ sp H c v w y hvw hvy ∧
    ¬ sp H c x u y hux.symm hxy ∧ ¬ sp H c u w y hwu.symm huy := by
  have hwy_not_x : ¬ sp H c w y x hwy hwx :=
    fun hwyx ↦ hyw1 (sp_trans (hK w) hx_w1 (sp_symm hwyx))
  have hy_wv : sp H c y w v hwy.symm hvy.symm := by
    by_contra hny_wv
    by_cases hvy1 : sp H c v u y huv.symm hvy
    · have hv_not_xy : ¬ sp H c v x y hvx hvy :=
        fun hvxy ↦ hx_v_not1 (sp_trans (hK v) hvy1 (sp_symm hvxy))
      exact not_unobstructed_walk4 hH c hno4_v hvy hwy.symm hwx hvx.symm hvw hxy.symm
        hv_not_xy (not_sp_symm hny_wv) hwy_not_x hx_not_wv
    · exact not_unobstructed_walk4 hH c hno4_v hvy hwy.symm hwu huv hvw huy.symm
        hvy1 (not_sp_symm hny_wv) (not_sp_symm hyw1) (not_sp_symm htri_u)
  have hvy_not2 : ¬ sp H c v w y hvw hvy := fun hv_wy ↦
    not_two_obstructed_walk3 hH c hno3 hvy hwy.symm hvw.symm
      hv_wy (sp_symm hy_wv) (not_sp_symm hyw2)
  obtain ⟨hy_wx, hx_not_wy⟩ := claim1_aux_vertex hH c hK hno3 hno4_v hvw hwu hvy hwy hvx hwx hxy
    htri_w hyw1 hyw2 hy_wv hvy_not2 hx_w1 hx_v_not2 hx_not_wv
  have hx_not_uy : ¬ sp H c x u y hux.symm hxy :=
    fun hxuy ↦ hx_not_wy (sp_trans (hK x) (sp_symm hx_uw) hxuy)
  obtain ⟨hy_wu, hu_not_wy⟩ := claim1_aux_vertex hH c hK hno3 hno4_v hvw hwu hvy hwy
    huv.symm hwu huy htri_w hyw1 hyw2 hy_wv hvy_not2
    (sp_refl H c w u hwu) (not_sp_symm htri_v) (not_sp_symm htri_u)
  exact ⟨hy_wv, hy_wx, hy_wu, hvy_not2, hx_not_uy, hu_not_wy⟩

private lemma case1_claim2 [Finite V] {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    (hno4 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {u v w x : V} (hvw : v ≠ w) (hwu : w ≠ u) (huv : u ≠ v) {hwx : w ≠ x}
    (hx_w1 : sp H c w u x hwu hwx)
    (hkw5 : 5 ≤ completePartiteNumber (kotzigNeighborGraph H c w))
    (hClaim1_wu : ∀ {y : V} (huy : u ≠ y) (hwy : w ≠ y), v ≠ y → x ≠ y →
      ¬ sp H c w u y hwu hwy → ¬ sp H c w v y hvw.symm hwy →
      sp H c y w u hwy.symm huy.symm) :
    ∃ (q₃ : V) (hwq₃ : w ≠ q₃),
      ¬ sp H c w u q₃ hwu hwq₃ ∧ ¬ sp H c w v q₃ hvw.symm hwq₃ ∧
      ∀ y : V, ∀ (hwy : w ≠ y) (huy : u ≠ y),
        ¬ sp H c w u y hwu hwy → ¬ sp H c w v y hvw.symm hwy →
        sp H c u v y huv huy → sp H c w q₃ y hwq₃ hwy := by
  let Z : Set V := {y : V | ∃ (hwy : w ≠ y) (huy : u ≠ y),
    ¬ sp H c w u y hwu hwy ∧ ¬ sp H c w v y hvw.symm hwy ∧ sp H c u v y huv huy}
  have hZ_avoid : ∀ {y : V}, y ∈ Z → v ≠ y ∧ x ≠ y := by
    rintro y ⟨hwy, _, hyw1, hyw2, _⟩
    exact ⟨fun h ↦ hyw2 (by subst h; exact sp_refl H c w v hvw.symm),
      fun h ↦ hyw1 (by subst h; exact hx_w1)⟩
  let Nw := (⊤ : SimpleGraph V).neighborSet w
  let Γw := kotzigNeighborGraph H c w
  have hΓw_mp : Γw.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c w).mp (hK w)
  let partW (z : Nw) : Set Nw := {t | ¬ Γw.Adj z t}
  by_cases hZne : Z.Nonempty
  · obtain ⟨q₃, hwq₃, huq₃, hq₃w1, hq₃w2, hq₃u1⟩ := hZne
    obtain ⟨hvq₃, hxq₃⟩ := hZ_avoid ⟨hwq₃, huq₃, hq₃w1, hq₃w2, hq₃u1⟩
    have hq₃_wu := hClaim1_wu huq₃ hwq₃ hvq₃ hxq₃ hq₃w1 hq₃w2
    refine ⟨q₃, hwq₃, hq₃w1, hq₃w2, fun y hwy huy hyw1 hyw2 hyu1 ↦ ?_⟩
    by_cases hyq₃ : q₃ = y
    · subst hyq₃; exact sp_refl H c w q₃ hwq₃
    · obtain ⟨hvy, hxy⟩ := hZ_avoid ⟨hwy, huy, hyw1, hyw2, hyu1⟩
      have hy_wu := hClaim1_wu huy hwy hvy hxy hyw1 hyw2
      have hu_yq₃ : sp H c u y q₃ huy huq₃ := sp_trans (hK u) (sp_symm hyu1) hq₃u1
      exact sp_of_three_obstructed_walk4 hH c hno4 huq₃ hwq₃.symm hwy huy.symm hwu.symm hyq₃
        hu_yq₃ (sp_symm hq₃_wu) hy_wu
  · have hex_out : ∃ (q₃ : V) (hwq₃ : w ≠ q₃),
        ¬ sp H c w u q₃ hwu hwq₃ ∧ ¬ sp H c w v q₃ hvw.symm hwq₃ := by
      by_contra hno_out; push Not at hno_out
      have hsub : completePartiteParts Γw ⊆ {partW ⟨u, hwu⟩, partW ⟨v, hvw.symm⟩} := by
        rintro Q ⟨z, rfl⟩
        by_cases hzu : sp H c w u z.1 hwu z.2
        · exact .inl ((partOf_eq_iff hΓw_mp z ⟨u, hwu⟩).mpr (sp_symm hzu))
        · exact .inr ((partOf_eq_iff hΓw_mp z ⟨v, hvw.symm⟩).mpr (sp_symm (hno_out z.1 z.2 hzu)))
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hpair : ({partW ⟨u, hwu⟩, partW ⟨v, hvw.symm⟩} : Set (Set Nw)).ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
      rw [← completePartiteNumber_def] at hle; dsimp only [Γw] at hle; omega
    obtain ⟨q₃, hwq₃, h1, h2⟩ := hex_out
    exact ⟨q₃, hwq₃, h1, h2, fun y hwy huy hy1 hy2 hyu ↦ (hZne ⟨y, hwy, huy, hy1, hy2, hyu⟩).elim⟩

private lemma dichot_of_not_wv {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    {v w a z : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwa : w ≠ a) (hav : a ≠ v) (hvz : v ≠ z) (hzw : z ≠ w) (hza : z ≠ a)
    (hva_not2 : ¬ sp H c v w a hvw hav.symm)
    (hnwvz : ¬ sp H c w v z hvw.symm hzw.symm) :
    sp H c z w a hzw hza ∨ sp H c a v z hav hza.symm := by
  by_contra hnor; push Not at hnor; rcases hnor with ⟨hnz, hna⟩
  exact not_unobstructed_walk4 hH c hno4_v hav.symm hza.symm hzw hvw.symm hvz hwa.symm
    hva_not2 hna (not_sp_symm hnz) (not_sp_symm hnwvz)

private lemma case1_claim4_s2 {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    {u v w x a z : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwu : w ≠ u) (huv : u ≠ v) (hvx : v ≠ x) (hwx : w ≠ x)
    (hua : u ≠ a) (hva : v ≠ a) (hwa : w ≠ a)
    (huz : u ≠ z) (hvz : v ≠ z) (hzw : z ≠ w) (hxz : x ≠ z) (hza : z ≠ a)
    (htri_v : ¬ sp H c v u w huv.symm hvw)
    (htri_w : ¬ sp H c w u v hwu hvw.symm)
    (htri_u : ¬ sp H c u v w huv hwu.symm)
    (hx_not_wv : ¬ sp H c x w v hwx.symm hvx.symm)
    (hw_not_vx : ¬ sp H c w v x hvw.symm hwx)
    (hx_v_not1 : ¬ sp H c v u x huv.symm hvx)
    (ha_wv : sp H c a w v hwa.symm hva.symm)
    (ha_wu : sp H c a w u hwa.symm hua.symm)
    (ha_not_u1 : ¬ sp H c u v a huv hua)
    (hna_w2 : ¬ sp H c w v a hvw.symm hwa)
    (hzw2 : sp H c w v z hvw.symm hzw.symm) :
    sp H c z w a hzw hza ∨ sp H c a v z hva.symm hza.symm := by
  have hz_wv : sp H c z w v hzw hvz.symm := by
    by_contra hnz_wv
    by_cases hvxz : sp H c v x z hvx hvz
    · have hnvuz : ¬ sp H c v u z huv.symm hvz :=
        fun hvuz ↦ hx_v_not1 (sp_trans (hK v) hvuz (sp_symm hvxz))
      have hnwzu : ¬ sp H c w z u hzw.symm hwu :=
        fun hwzu ↦ htri_w (sp_symm (sp_trans (hK w) hzw2 hwzu))
      exact not_unobstructed_walk4 hH c hno4_v hvz hzw hwu huv hvw huz.symm
        hnvuz (not_sp_symm hnz_wv) hnwzu (not_sp_symm htri_u)
    · have hnwzx : ¬ sp H c w z x hzw.symm hwx :=
        fun hwzx ↦ hw_not_vx (sp_trans (hK w) hzw2 hwzx)
      exact not_unobstructed_walk4 hH c hno4_v hvz hzw hwx hvx.symm hvw hxz.symm
        hvxz (not_sp_symm hnz_wv) hnwzx hx_not_wv
  by_contra hnor; push Not at hnor; rcases hnor with ⟨hnz_wa, hna_vz⟩
  have hnz_va : ¬ sp H c z v a hvz.symm hza :=
    not_sp_of_sp_of_not_sp (hK z) hz_wv hnz_wa
  by_cases hvwz : sp H c v w z hvw hvz
  · have hnvzu : ¬ sp H c v z u hvz huv.symm :=
      fun hvzu ↦ htri_v (sp_trans (hK v) (sp_symm hvzu) (sp_symm hvwz))
    have ha_vu : sp H c a v u hva.symm hua.symm := sp_trans (hK a) (sp_symm ha_wv) ha_wu
    have hnauz : ¬ sp H c a u z hua.symm hza.symm :=
      not_sp_of_sp_of_not_sp (hK a) ha_vu hna_vz
    exact not_unobstructed_walk4 hH c hno4_v huv.symm hua hza.symm hvz.symm hva huz
      hnvzu ha_not_u1 hnauz (not_sp_symm hnz_va)
  · have hnawz : ¬ sp H c a z w hza.symm hwa.symm :=
      fun hazw ↦ hna_vz (sp_trans (hK a) (sp_symm ha_wv) (sp_symm hazw))
    exact not_unobstructed_walk4 hH c hno4_v hvz hza hwa.symm hvw.symm hva hzw
      hvwz hnz_va hnawz (not_sp_symm hna_w2)

/-- First branch contradiction ($n \ge 9$): when a vertex `x ∉ {u, v, w}` satisfies
`sp H c w u x`, `sp H c x u w`, `¬ sp H c x u v`, `¬ sp H c v u x`, and `¬ sp H c v w x`. -/
private lemma case1_contradiction [Fintype V] {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) (hn9 : 9 ≤ Fintype.card V)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    (hk_ge : ∀ q : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c q))
    (hno3 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {u v w x : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwu : w ≠ u) (huv : u ≠ v)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (htri_v : ¬ sp H c v u w huv.symm hvw)
    (htri_w : ¬ sp H c w u v hwu hvw.symm)
    (htri_u : ¬ sp H c u v w huv hwu.symm)
    (hx_w1 : sp H c w u x hwu hwx)
    (hx_uw : sp H c x u w hux.symm hwx.symm)
    (hx_not_uv : ¬ sp H c x u v hux.symm hvx.symm)
    (hx_v_not1 : ¬ sp H c v u x huv.symm hvx)
    (hx_v_not2 : ¬ sp H c v w x hvw hvx) : False := by
  classical
  have hx_not_wv : ¬ sp H c x w v hwx.symm hvx.symm :=
    not_sp_of_sp_of_not_sp (hK x) hx_uw hx_not_uv
  have hw_not_vx : ¬ sp H c w v x hvw.symm hwx :=
    fun hwvx ↦ htri_w (sp_trans (hK w) hx_w1 (sp_symm hwvx))
  let Nw := (⊤ : SimpleGraph V).neighborSet w
  let Γw := kotzigNeighborGraph H c w
  have hΓw_mp : Γw.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c w).mp (hK w)
  let partW (z : Nw) : Set Nw := {t | ¬ Γw.Adj z t}
  have hkw5 : 5 ≤ completePartiteNumber Γw := by
    have h := hk_ge w; rw [completePartiteNumber_kotzigGraph_eq_neighbor] at h
    dsimp only [Γw]; omega
  obtain ⟨q₃, hwq₃, hq₃w1, hq₃w2, hZ_in_q₃⟩ :=
    case1_claim2 hH c hK hno4 hvw hwu huv hx_w1 hkw5 fun huy hwy hvy hxy hy1 hy2 ↦
      (case1_claim1 hH c hK hno3 hno4_v hvw hwu huv hux hvx hwx huy hvy hwy hxy
        htri_v htri_w htri_u hx_w1 hx_uw hx_not_wv hx_v_not1 hx_v_not2 hy1 hy2).2.2.1
  let A : Set V := {y : V | ∃ hwy : w ≠ y,
    ¬ sp H c w u y hwu hwy ∧ ¬ sp H c w v y hvw.symm hwy ∧ ¬ sp H c w q₃ y hwq₃ hwy}
  let F : Set V := {u, v, w, x}
  have hAF_disj : Disjoint A F := Set.disjoint_right.mpr fun y hyF ⟨hwy, hy1, hy2, _⟩ ↦ by
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hyF
    rcases hyF with h | h | h | h
    · simp only [h] at hy1; exact hy1 (sp_refl H c w u hwu)
    · simp only [h] at hy2; exact hy2 (sp_refl H c w v hvw.symm)
    · exact hwy h.symm
    · simp only [h] at hy1; exact hy1 hx_w1
  have hA_C1 : ∀ {a : V} (ha : a ∈ A),
      ∃ (hua : u ≠ a) (hva : v ≠ a) (hwa : w ≠ a) (hxa : x ≠ a),
        sp H c a w v hwa.symm hva.symm ∧ sp H c a w x hwa.symm hxa.symm ∧
        sp H c a w u hwa.symm hua.symm ∧ ¬ sp H c v w a hvw hva ∧
        ¬ sp H c u v a huv hua := fun {a} ha ↦ by
    have haF : a ∉ F := Set.disjoint_left.mp hAF_disj ha
    have hua : u ≠ a := fun h ↦ haF (.inl h.symm)
    have hva : v ≠ a := fun h ↦ haF (.inr (.inl h.symm))
    have hwa : w ≠ a := fun h ↦ haF (.inr (.inr (.inl h.symm)))
    have hxa : x ≠ a := fun h ↦ haF (.inr (.inr (.inr h.symm)))
    rcases ha with ⟨_, ha1, ha2, hna3⟩
    have hC1 := case1_claim1 hH c hK hno3 hno4_v hvw hwu huv hux hvx hwx hua hva hwa hxa
      htri_v htri_w htri_u hx_w1 hx_uw hx_not_wv hx_v_not1 hx_v_not2 ha1 ha2
    exact ⟨hua, hva, hwa, hxa, hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2.1,
      fun huva ↦ hna3 (hZ_in_q₃ a hwa hua ha1 ha2 huva)⟩
  have hA2 : 2 ≤ A.ncard := by
    let ξ : A → Set Nw := fun y ↦ partW ⟨y.1, y.2.choose⟩
    have hsub : completePartiteParts Γw ⊆
        {partW ⟨u, hwu⟩, partW ⟨v, hvw.symm⟩, partW ⟨q₃, hwq₃⟩} ∪ ξ '' Set.univ := by
      rintro Q ⟨z, rfl⟩
      by_cases h1 : sp H c w u z.1 hwu z.2
      · exact .inl (.inl ((partOf_eq_iff hΓw_mp z ⟨u, hwu⟩).mpr (sp_symm h1)))
      · by_cases h2 : sp H c w v z.1 hvw.symm z.2
        · exact .inl (.inr (.inl ((partOf_eq_iff hΓw_mp z ⟨v, hvw.symm⟩).mpr (sp_symm h2))))
        · by_cases h3 : sp H c w q₃ z.1 hwq₃ z.2
          · exact .inl (.inr (.inr ((partOf_eq_iff hΓw_mp z ⟨q₃, hwq₃⟩).mpr (sp_symm h3))))
          · exact .inr ⟨⟨z.1, z.2, h1, h2, h3⟩, Set.mem_univ _, rfl⟩
    have h3 : ({partW ⟨u, hwu⟩, partW ⟨v, hvw.symm⟩, partW ⟨q₃, hwq₃⟩} : Set (Set Nw)).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans
        ((Nat.add_le_add_right (Set.ncard_insert_le _ _) 1).trans (by rw [Set.ncard_singleton]))
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have himg : (ξ '' Set.univ).ncard ≤ A.ncard :=
      (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    rw [← completePartiteNumber_def] at hle; omega
  have hvA : v ∉ A := fun hv ↦ Set.disjoint_left.mp hAF_disj hv (.inr (.inl rfl))
  have hwA : w ∉ A := fun hw ↦ Set.disjoint_left.mp hAF_disj hw (.inr (.inr (.inl rfl)))
  have hA_dep : HasHDependence H c A v :=
    hasHDependence_of_vw_props hH c hK hvw hno4_v hvA hwA
      (fun a ha _ _ ↦ let ⟨_, _, _, _, h1, _⟩ := hA_C1 ha; sp_symm h1)
      (fun a ha _ ↦ (hA_C1 ha).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1)
      (fun _ ⟨_, _, h2, _⟩ _ ↦ h2)
  let S : Set V := (A ∪ F)ᶜ
  have hw_ne_S : ∀ {y : V}, y ∈ S → w ≠ y := fun hy h ↦ hy (.inr (.inr (.inr (.inl h.symm))))
  let Si : Fin 3 → Set V := ![
    {y : V | ∃ hy : y ∈ S, sp H c w u y hwu (hw_ne_S hy)},
    {y : V | ∃ hy : y ∈ S, sp H c w v y hvw.symm (hw_ne_S hy)},
    {y : V | ∃ hy : y ∈ S, sp H c w q₃ y hwq₃ (hw_ne_S hy)}]
  have hSi_sub : ∀ i : Fin 3, Si i ⊆ S := fun i ↦ by fin_cases i <;> exact fun _ hy ↦ hy.1
  have hSi_cover : S ⊆ ⋃ i : Fin 3, Si i := fun y hy ↦ by
    have hwy := hw_ne_S hy
    by_cases h1 : sp H c w u y hwu hwy
    · exact Set.mem_iUnion.mpr ⟨0, hy, h1⟩
    · by_cases h2 : sp H c w v y hvw.symm hwy
      · exact Set.mem_iUnion.mpr ⟨1, hy, h2⟩
      · exact Set.mem_iUnion.mpr ⟨2, hy, by by_contra h3; exact hy (.inl ⟨hwy, h1, h2, h3⟩)⟩
  have hSi_same_w : ∀ (i : Fin 3) (y : V), y ∈ Si i → ∀ (y' : V), y' ∈ Si i →
      ∀ (hwy : w ≠ y) (hwy' : w ≠ y'), sp H c w y y' hwy hwy' := fun i y hy y' hy' _ _ ↦ by
    fin_cases i <;> exact sp_trans (hK w) (sp_symm hy.2) hy'.2
  have hSi_dichot : ∀ a ∈ A, ∀ (i : Fin 3) (z : V), z ∈ Si i →
      ∀ (hzw : z ≠ w) (hza : z ≠ a) (hav : a ≠ v),
        sp H c z w a hzw hza ∨ sp H c a v z hav hza.symm := fun a ha i z hz hzw hza hav ↦ by
    obtain ⟨hua, hva, hwa, _, ha_wv, _, ha_wu, hva_not2, ha_not_u1⟩ := hA_C1 ha
    fin_cases i
    · exact dichot_of_not_wv hH c hno4_v hvw hwa hav
        (fun h ↦ hz.1 (.inr (.inr (.inl h.symm)))) hzw hza hva_not2
        (fun hwvz ↦ htri_w (sp_trans (hK w) hz.2 (sp_symm hwvz)))
    · obtain ⟨hzS, hzw2⟩ := hz; obtain ⟨_, _, hna_w2, _⟩ := ha
      exact case1_claim4_s2 hH c hK hno4_v hvw hwu huv hvx hwx hua hva hwa
        (fun h ↦ hzS (.inr (.inl h.symm))) (fun h ↦ hzS (.inr (.inr (.inl h.symm))))
        hzw (fun h ↦ hzS (.inr (.inr (.inr (.inr h.symm))))) hza
        htri_v htri_w htri_u hx_not_wv hw_not_vx hx_v_not1 ha_wv ha_wu ha_not_u1 hna_w2 hzw2
    · exact dichot_of_not_wv hH c hno4_v hvw hwa hav
        (fun h ↦ hz.1 (.inr (.inr (.inl h.symm)))) hzw hza hva_not2
        (fun hwvz ↦ hq₃w2 (sp_trans (hK w) hwvz (sp_symm hz.2)))
  have hF_same_a : ∀ a ∈ A, ∀ z ∈ F, ∀ (hav : a ≠ v) (haz : a ≠ z), sp H c a v z hav haz :=
    fun a ha z hzF hav haz ↦ by
      obtain ⟨_, _, _, _, ha_wv, ha_wx, ha_wu, _, _⟩ := hA_C1 ha
      simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hzF
      rcases hzF with h | h | h | h
      · simp only [h]; exact sp_trans (hK a) (sp_symm ha_wv) ha_wu
      · simp only [h]; exact sp_refl H c a v hav
      · simp only [h]; exact sp_symm ha_wv
      · simp only [h]; exact sp_trans (hK a) (sp_symm ha_wv) ha_wx
  have hF_card : F.ncard = 4 := by
    dsimp [F]
    rw [Set.ncard_insert_of_notMem (by simp [huv, hwu.symm, hux]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hvw, hvx]) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp [hwx]) (Set.toFinite _), Set.ncard_singleton]
  exact contradiction_of_partition_cover hH c hK hk_ge hno4
    (by simp [F] : w ∈ F) hAF_disj hF_card hA2 hA_dep hF_same_a hSi_sub hSi_cover
    hSi_same_w hSi_dichot

private lemma case2_claim5 {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    (hno3 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    {u v w x : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwu : w ≠ u) (huv : u ≠ v)
    (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x)
    (htri_v : ¬ sp H c v u w huv.symm hvw)
    (htri_w : ¬ sp H c w u v hwu hvw.symm)
    (htri_u : ¬ sp H c u v w huv hwu.symm)
    (hno_case1 : ¬ ∃ (y : V) (huy : u ≠ y) (hvy : v ≠ y) (hwy : w ≠ y),
      sp H c u w y hwu.symm huy ∧ sp H c w u y hwu hwy ∧
      sp H c y u w huy.symm hwy.symm ∧ ¬ sp H c y u v huy.symm hvy.symm ∧
      ¬ sp H c v u y huv.symm hvy ∧ ¬ sp H c v w y hvw hvy)
    (hvx1 : ¬ sp H c v u x huv.symm hvx) (hvx2 : ¬ sp H c v w x hvw hvx) :
    sp H c x v u hvx.symm hux.symm ∧ sp H c x v w hvx.symm hwx.symm ∧
    ¬ sp H c w v x hvw.symm hwx ∧ ¬ sp H c u v x huv hux := by
  have h51_w : sp H c w u x hwu hwx ∨ sp H c x v w hvx.symm hwx.symm := by
    by_contra hnor; push Not at hnor; rcases hnor with ⟨hnw, hnx⟩
    exact not_unobstructed_walk4 hH c hno4_v hvx hwx.symm hwu huv hvw hux.symm
      hvx1 hnx (not_sp_symm hnw) (not_sp_symm htri_u)
  have h51_u : sp H c u w x hwu.symm hux ∨ sp H c x v u hvx.symm hux.symm := by
    by_contra hnor; push Not at hnor; rcases hnor with ⟨hnu, hnx⟩
    exact not_unobstructed_walk4 hH c hno4_v hvw hwu hux hvx.symm huv.symm hwx
      (not_sp_symm hvx2) (not_sp_symm htri_w) hnu (not_sp_symm hnx)
  have hnw2 : ¬ sp H c w v x hvw.symm hwx :=
    h51_w.elim (fun hwux hwvx ↦ htri_w (sp_trans (hK w) hwux (sp_symm hwvx)))
      fun hxvw hwvx ↦ not_two_obstructed_walk3 hH c hno3 hwx.symm hvw.symm hvx
        hxvw (sp_symm hwvx) hvx2
  have hnu1 : ¬ sp H c u v x huv hux :=
    h51_u.elim (fun huwx huvx ↦ htri_u (sp_trans (hK u) huvx (sp_symm huwx)))
      fun hxvu huvx ↦ not_two_obstructed_walk3 hH c hno3 hux.symm huv hvx
        hxvu (sp_symm huvx) hvx1
  have hx_uw : sp H c x u w hux.symm hwx.symm := by
    by_contra hnx_uw
    exact not_unobstructed_walk4 hH c hno4_v huv.symm hux hwx.symm hvw.symm hvx hwu.symm
      (not_sp_symm htri_v) hnu1 hnx_uw (not_sp_symm hnw2)
  have hx_vu : sp H c x v u hvx.symm hux.symm := by
    by_contra hnx_vu
    have hnx_vw : ¬ sp H c x v w hvx.symm hwx.symm :=
      fun hxvw ↦ hnx_vu (sp_trans (hK x) hxvw (sp_symm hx_uw))
    exact hno_case1 ⟨x, hux, hvx, hwx, h51_u.resolve_right hnx_vu, h51_w.resolve_right hnx_vw,
      hx_uw, not_sp_symm hnx_vu, hvx1, hvx2⟩
  exact ⟨hx_vu, sp_trans (hK x) hx_vu hx_uw, hnw2, hnu1⟩

/-- Second branch contradiction ($n \ge 9$): when no vertex `x ∉ {u, v, w}` satisfies the first
branch's local-part configuration. -/
private lemma case2_contradiction [Fintype V] {H : Digraph C} (hH : H.IsSymmetric)
    (c : TopEdgeLabeling V C) (hn9 : 9 ≤ Fintype.card V)
    (hK : ∀ q : V, (kotzigGraph H c q).IsCompleteMultipartite)
    (hk_ge : ∀ q : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c q))
    (hno3 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (q : V) (p : (⊤ : SimpleGraph V).Walk q q),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    {u v w : V}
    (hno4_v : ¬ ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4)
    (hvw : v ≠ w) (hwu : w ≠ u) (huv : u ≠ v)
    (htri_v : ¬ sp H c v u w huv.symm hvw)
    (htri_w : ¬ sp H c w u v hwu hvw.symm)
    (htri_u : ¬ sp H c u v w huv hwu.symm)
    (hno_case1 : ¬ ∃ (x : V) (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x),
      sp H c u w x hwu.symm hux ∧ sp H c w u x hwu hwx ∧
      sp H c x u w hux.symm hwx.symm ∧ ¬ sp H c x u v hux.symm hvx.symm ∧
      ¬ sp H c v u x huv.symm hvx ∧ ¬ sp H c v w x hvw hvx) : False := by
  classical
  let A : Set V := {y : V | ∃ hvy : v ≠ y,
    ¬ sp H c v u y huv.symm hvy ∧ ¬ sp H c v w y hvw hvy}
  let F : Set V := {u, v, w}
  have hAF_disj : Disjoint A F := by
    rw [Set.disjoint_right]
    rintro y hyF ⟨hvy, hy1, hy2⟩
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hyF
    rcases hyF with h | h | h
    · simp only [h] at hy1; exact hy1 (sp_refl H c v u huv.symm)
    · exact hvy h.symm
    · simp only [h] at hy2; exact hy2 (sp_refl H c v w hvw)
  have hA_C5 : ∀ {a : V} (ha : a ∈ A),
      ∃ (hua : u ≠ a) (hva : v ≠ a) (hwa : w ≠ a),
        sp H c a v u hva.symm hua.symm ∧ sp H c a v w hva.symm hwa.symm ∧
        ¬ sp H c w v a hvw.symm hwa ∧ ¬ sp H c u v a huv hua := by
    intro a ha
    have haF : a ∉ F := Set.disjoint_left.mp hAF_disj ha
    have hua : u ≠ a := fun h ↦ haF (.inl h.symm)
    have hva : v ≠ a := fun h ↦ haF (.inr (.inl h.symm))
    have hwa : w ≠ a := fun h ↦ haF (.inr (.inr h.symm))
    obtain ⟨_, ha1, ha2⟩ := ha
    exact ⟨hua, hva, hwa, case2_claim5 hH c hK hno3 hno4_v hvw hwu huv hua hva hwa
      htri_v htri_w htri_u hno_case1 ha1 ha2⟩
  let Nv := (⊤ : SimpleGraph V).neighborSet v
  let Γv := kotzigNeighborGraph H c v
  have hΓv_mp : Γv.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H c v).mp (hK v)
  let partV (z : Nv) : Set Nv := {t | ¬ Γv.Adj z t}
  have hkv5 : 5 ≤ completePartiteNumber Γv := by
    have h := hk_ge v; rw [completePartiteNumber_kotzigGraph_eq_neighbor] at h
    dsimp only [Γv]; omega
  have hA2 : 2 ≤ A.ncard := by
    let ξ : A → Set Nv := fun y ↦ partV ⟨y.1, y.2.choose⟩
    have hsub : completePartiteParts Γv ⊆
        {partV ⟨u, huv.symm⟩, partV ⟨w, hvw⟩} ∪ ξ '' Set.univ := by
      rintro Q ⟨z, rfl⟩
      by_cases h1 : sp H c v u z.1 huv.symm z.2
      · exact .inl (.inl ((partOf_eq_iff hΓv_mp z ⟨u, huv.symm⟩).mpr (sp_symm h1)))
      · by_cases h2 : sp H c v w z.1 hvw z.2
        · exact .inl (.inr ((partOf_eq_iff hΓv_mp z ⟨w, hvw⟩).mpr (sp_symm h2)))
        · exact .inr ⟨⟨z.1, z.2, h1, h2⟩, Set.mem_univ _, rfl⟩
    have h2 : ({partV ⟨u, huv.symm⟩, partV ⟨w, hvw⟩} : Set (Set Nv)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have himg : (ξ '' Set.univ).ncard ≤ A.ncard :=
      (Set.ncard_image_le (Set.toFinite _)).trans
        (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    rw [← completePartiteNumber_def] at hle; omega
  have hvA : v ∉ A := fun hv ↦ Set.disjoint_left.mp hAF_disj hv (.inr (.inl rfl))
  have hwA : w ∉ A := fun hw ↦ Set.disjoint_left.mp hAF_disj hw (.inr (.inr rfl))
  have hA_dep : HasHDependence H c A v :=
    hasHDependence_of_vw_props hH c hK hvw hno4_v hvA hwA
      (fun a ha _ _ ↦ (hA_C5 ha).choose_spec.choose_spec.choose_spec.2.1)
      (fun _ ⟨_, _, h2⟩ _ ↦ h2)
      (fun a ha _ ↦ (hA_C5 ha).choose_spec.choose_spec.choose_spec.2.2.1)
  let S : Set V := (A ∪ F)ᶜ
  have hv_ne_S : ∀ {y : V}, y ∈ S → v ≠ y := fun hy h ↦ hy (.inr (.inr (.inl h.symm)))
  let Si : Fin 2 → Set V := ![
    {y : V | ∃ hy : y ∈ S, sp H c v u y huv.symm (hv_ne_S hy)},
    {y : V | ∃ hy : y ∈ S, sp H c v w y hvw (hv_ne_S hy)}]
  have hSi_sub : ∀ i : Fin 2, Si i ⊆ S := by
    intro i; fin_cases i <;> exact fun _ hy ↦ hy.1
  have hSi_cover : S ⊆ ⋃ i : Fin 2, Si i := by
    intro y hy
    have hvy := hv_ne_S hy
    by_cases h1 : sp H c v u y huv.symm hvy
    · exact Set.mem_iUnion.mpr ⟨0, hy, h1⟩
    · have h2 : sp H c v w y hvw hvy := by
        by_contra h2; exact hy (.inl ⟨hvy, h1, h2⟩)
      exact Set.mem_iUnion.mpr ⟨1, hy, h2⟩
  have hSi_same_v : ∀ (i : Fin 2) (y : V), y ∈ Si i → ∀ (y' : V), y' ∈ Si i →
      ∀ (hvy : v ≠ y) (hvy' : v ≠ y'), sp H c v y y' hvy hvy' := by
    intro i y hy y' hy' hvy hvy'; fin_cases i <;> exact sp_trans (hK v) (sp_symm hy.2) hy'.2
  have hSi_dichot : ∀ a ∈ A, ∀ (i : Fin 2) (z : V), z ∈ Si i →
      ∀ (hzv : z ≠ v) (hza : z ≠ a) (hav : a ≠ v),
        sp H c z v a hzv hza ∨ sp H c a v z hav hza.symm := by
    intro a ha i z hz hzv hza hav
    obtain ⟨hua, _, hwa, ha_vu, ha_vw, hnw2, hnu1⟩ := hA_C5 ha
    by_contra hnor; push Not at hnor; rcases hnor with ⟨hnz, hna⟩
    fin_cases i
    · have hnvwz : ¬ sp H c v w z hvw hzv.symm :=
        fun hvwz ↦ htri_v (sp_trans (hK v) hz.2 (sp_symm hvwz))
      have hnazw : ¬ sp H c a z w hza.symm hwa.symm :=
        fun hazw ↦ hna (sp_trans (hK a) ha_vw (sp_symm hazw))
      have hzw : z ≠ w := fun h ↦ hz.1 (.inr (.inr (.inr h)))
      exact not_unobstructed_walk4 hH c hno4_v hzv.symm hza hwa.symm hvw.symm hav.symm hzw
        hnvwz hnz hnazw (not_sp_symm hnw2)
    · have hnvuz : ¬ sp H c v u z huv.symm hzv.symm :=
        fun hvuz ↦ htri_v (sp_trans (hK v) hvuz (sp_symm hz.2))
      have hnazu : ¬ sp H c a z u hza.symm hua.symm :=
        fun hazu ↦ hna (sp_trans (hK a) ha_vu (sp_symm hazu))
      have hzu : z ≠ u := fun h ↦ hz.1 (.inr (.inl h))
      exact not_unobstructed_walk4 hH c hno4_v hzv.symm hza hua.symm huv hav.symm hzu
        hnvuz hnz hnazu (not_sp_symm hnu1)
  have hF_same_a : ∀ a ∈ A, ∀ z ∈ F, ∀ (hav : a ≠ v) (haz : a ≠ z), sp H c a v z hav haz := by
    intro a ha z hzF hav haz
    obtain ⟨_, _, _, ha_vu, ha_vw, _, _⟩ := hA_C5 ha
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hzF
    rcases hzF with h | h | h
    · simp only [h]; exact ha_vu
    · simp only [h]; exact sp_refl H c a v hav
    · simp only [h]; exact ha_vw
  have hF_card : F.ncard = 3 := by
    have h1 : u ∉ ({v, w} : Set V) := by simp [huv, hwu.symm]
    have h2 : v ∉ ({w} : Set V) := by simp [hvw]
    dsimp [F]
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
      Set.ncard_insert_of_notMem h2 (Set.toFinite _), Set.ncard_singleton]
  exact contradiction_of_partition_cover hH c hK hk_ge hno4
    (by simp [F] : v ∈ F) hAF_disj hF_card hA2 hA_dep hF_same_a hSi_sub hSi_cover
    hSi_same_v hSi_dichot

end PrivateHelpers

/-! ### Main Existence Theorems for Length-$4$ $H$-Cycles ($n \ge 9$) -/

section FourHCycleLargeTheorems

/-- Complete-partite-number and natural-number inequality form of the length-`4` `H`-cycle theorem
for `9 ≤ Fintype.card V`: if `H` is symmetric, every Kotzig auxiliary graph `kotzigGraph H c x` is
complete multipartite with `Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x)`,
and `(⊤ : SimpleGraph V)` contains neither a simple `3`-cycle with `2` obstructions nor a simple
`4`-cycle with `3` obstructions, then every vertex `v : V` starts and ends an `H`-cycle of length
`4`. -/
theorem exists_isHCycle_length_four_of_nine_le_completePartiteNumber {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn9 : 9 ≤ Fintype.card V)
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    (hk_ge : ∀ x : V, Fintype.card V + 1 ≤ 2 * completePartiteNumber (kotzigGraph H c x))
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
  by_contra hno4_v
  obtain ⟨p₃, hp₃_cyc, hp₃_len⟩ :=
    exists_isHCycle_length_three_of_completePartiteNumber hH c (by omega) hK hk_ge hno4 v
  obtain ⟨w, u, hvw, hwu, huv, rfl⟩ := TightnessExamples.exists_eq_walk3 hp₃_len
  rw [isHCycle_walk3_iff] at hp₃_cyc
  rcases hp₃_cyc with ⟨hadj_w, hadj_u, hadj_v⟩
  have htri_w : ¬ sp H c w u v hwu hvw.symm := by
    rw [sp_iff_obstruction hH c hwu hvw.symm huv, isTwoStepObstruction_def, Classical.not_not,
      EdgeLabeling.get_comm (G := ⊤) w u hwu.symm, EdgeLabeling.get_comm (G := ⊤) v w hvw.symm]
    exact hH hadj_w
  have htri_u : ¬ sp H c u v w huv hwu.symm := by
    rw [sp_iff_obstruction hH c huv hwu.symm hvw, isTwoStepObstruction_def, Classical.not_not,
      EdgeLabeling.get_comm (G := ⊤) u v huv.symm, EdgeLabeling.get_comm (G := ⊤) w u hwu.symm]
    exact hH hadj_u
  have htri_v : ¬ sp H c v u w huv.symm hvw := by
    rw [sp_iff_obstruction hH c huv.symm hvw hwu.symm, isTwoStepObstruction_def, Classical.not_not]
    exact hadj_v
  by_cases hcase1 : ∃ (x : V) (hux : u ≠ x) (hvx : v ≠ x) (hwx : w ≠ x),
      sp H c u w x hwu.symm hux ∧ sp H c w u x hwu hwx ∧
      sp H c x u w hux.symm hwx.symm ∧ ¬ sp H c x u v hux.symm hvx.symm ∧
      ¬ sp H c v u x huv.symm hvx ∧ ¬ sp H c v w x hvw hvx
  · obtain ⟨x, hux, hvx, hwx, -, hx2, hx3, hx4, hx5, hx6⟩ := hcase1
    exact case1_contradiction hH c hn9 hK hk_ge hno3 hno4 hno4_v hvw hwu huv hux hvx hwx
      htri_v htri_w htri_u hx2 hx3 hx4 hx5 hx6
  · exact case2_contradiction hH c hn9 hK hk_ge hno3 hno4 hno4_v hvw hwu huv
      htri_v htri_w htri_u hcase1

/-- Every vertex `v` of an `H`-colored complete graph `(⊤ : SimpleGraph V)` of order `n ≥ 9` under
a symmetric transition digraph `H` lies on an `H`-cycle of length `4` starting and ending at `v`,
provided each Kotzig auxiliary graph `kotzigGraph H c x` is complete `k x`-partite with
`(n + 1) / 2 ≤ k x` and `(⊤ : SimpleGraph V)` contains neither a simple `3`-cycle with `2`
obstructions nor a simple `4`-cycle with `3` obstructions. -/
theorem exists_isHCycle_length_four_of_nine_le {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn9 : 9 ≤ Fintype.card V)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ p : (⊤ : SimpleGraph V).Walk v v, IsHCycle H c p ∧ p.length = 4 := by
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
  exact exists_isHCycle_length_four_of_nine_le_completePartiteNumber hH c hn9 hK hk_nat hno3 hno4 v

/-- Support-membership formulation of `exists_isHCycle_length_four_of_nine_le`: under the
hypotheses of the `n ≥ 9` length-`4` `H`-cycle theorem, every vertex `v` belongs to the support of
an `H`-cycle of length `4`. -/
theorem exists_isHCycle_length_four_of_nine_le_mem_support {V C : Type*} [Fintype V]
    {H : Digraph C} (hH : H.IsSymmetric) (c : TopEdgeLabeling V C)
    (hn9 : 9 ≤ Fintype.card V)
    {k : V → ℕ} (hk_part : ∀ x : V, IsCompleteKPartite (kotzigGraph H c x) (k x))
    (hk_ge : ∀ x : V, ((Fintype.card V : ℝ) + 1) / 2 ≤ (k x : ℝ))
    (hno3 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧ cycleObstructionCount H c p = 2)
    (hno4 : ¬ ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧ cycleObstructionCount H c p = 3)
    (v : V) :
    ∃ (u : V) (p : (⊤ : SimpleGraph V).Walk u u),
      IsHCycle H c p ∧ p.length = 4 ∧ v ∈ p.support :=
  (exists_walk_self_isHCycle_iff_exists_mem_support H c v 4).mp
    (exists_isHCycle_length_four_of_nine_le hH c hn9 hk_part hk_ge hno3 hno4 v)

end FourHCycleLargeTheorems

/-! ### Intended-Domain Non-Vacuity and Proper-Coloring Separation on `Fin 9` -/

section NineVertexSeparationWitness

open TightnessExamples

/-- Symmetric `2`-coloring kernel on `Fin 9` assigning unlooped color `1` to edges `{0, i}` with
`1 ≤ i.val ≤ 4` and looped color `0` to all other pairs. -/
def nineVertexColorAux (u v : Fin 9) : Fin 2 :=
  if (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4) then 1 else 0

/-- Definitional expansion of `nineVertexColorAux`. -/
lemma nineVertexColorAux_def (u v : Fin 9) :
    nineVertexColorAux u v =
      if (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4) then 1 else 0 := rfl

/-- Symmetry of `nineVertexColorAux`. -/
theorem nineVertexColorAux_comm (u v : Fin 9) :
    nineVertexColorAux u v = nineVertexColorAux v u := by
  dsimp only [nineVertexColorAux]; split_ifs with h₁ h₂ <;> tauto

private lemma nineVertexColorAux_eq_one_iff (u v : Fin 9) :
    nineVertexColorAux u v = 1 ↔
      (u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4) := by
  dsimp only [nineVertexColorAux]; split_ifs with h <;> simp [h]

/-- Two-color edge labeling of `⊤ : SimpleGraph (Fin 9)` assigning unlooped color `1` to the four
edges `s(0, 1)`, `s(0, 2)`, `s(0, 3)`, `s(0, 4)` and looped color `0` (in
`fiveVertexLoopedDigraph`) to all other `32` edges of `K_9`. -/
def nineVertexLoopedColoring : TopEdgeLabeling (Fin 9) (Fin 2) :=
  fun e ↦ Sym2.lift ⟨nineVertexColorAux, nineVertexColorAux_comm⟩ e.1

/-- Definitional expansion of `nineVertexLoopedColoring`. -/
lemma nineVertexLoopedColoring_def (e : (⊤ : SimpleGraph (Fin 9)).edgeSet) :
    nineVertexLoopedColoring e = Sym2.lift ⟨nineVertexColorAux, nineVertexColorAux_comm⟩ e.1 := rfl

/-- Evaluation of `nineVertexLoopedColoring.get` on adjacent vertices of `⊤ : SimpleGraph (Fin 9)`.
-/
@[simp, grind =]
theorem nineVertexLoopedColoring_get (u v : Fin 9) (h : (⊤ : SimpleGraph (Fin 9)).Adj u v) :
    nineVertexLoopedColoring.get u v h = nineVertexColorAux u v := rfl

/-- Number of complete-multipartite parts `k_x` of `kotzigGraph` at `x : Fin 9` under
`(fiveVertexLoopedDigraph, nineVertexLoopedColoring)`: `5` at `x = 0` and `8` at `x ≠ 0`. -/
def nineVertexPartCount (x : Fin 9) : ℕ :=
  if x = 0 then 5 else 8

/-- Definitional expansion of `nineVertexPartCount`. -/
lemma nineVertexPartCount_def (x : Fin 9) :
    nineVertexPartCount x = if x = 0 then 5 else 8 := rfl

@[simp, grind =]
theorem nineVertexPartCount_apply (x : Fin 9) :
    nineVertexPartCount x = if x = 0 then 5 else 8 := rfl

private def nineVertexNeighborPart (x : Fin 9) :
    (⊤ : SimpleGraph (Fin 9)).neighborSet x → Fin (nineVertexPartCount x) :=
  if hx : x = 0 then
    fun u ↦ Fin.cast (by simp [hx])
      (if h4 : u.1.val ≤ 4 then (0 : Fin 5)
        else ⟨u.1.val - 4, by have := u.1.isLt; omega⟩)
  else
    fun u ↦ Fin.cast (by simp [hx])
      ((if hlt : u.1.val < x.val then ⟨u.1.val, by have := x.isLt; omega⟩
        else ⟨u.1.val - 1, by
          have hu := u.1.isLt
          have hne : u.1.val ≠ x.val := fun he ↦ u.2 (Fin.ext he.symm)
          omega⟩) : Fin 8)

private lemma nineVertexNeighborPart_surjective (x : Fin 9) :
    Surjective (nineVertexNeighborPart x) := by
  intro i
  by_cases hx : x = 0
  · subst hx
    have hi_lt : i.val < 5 := by simpa [nineVertexPartCount] using i.isLt
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by decide⟩, ?_⟩
      ext; simp [nineVertexNeighborPart, hi0]
    · refine ⟨⟨⟨i.val + 4, by omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩, ?_⟩
      ext; simp only [nineVertexNeighborPart, ↓reduceDIte, Fin.val_cast]
      split_ifs with h4 <;> dsimp <;> omega
  · have hi_lt : i.val < 8 := by simpa [nineVertexPartCount, hx] using i.isLt
    by_cases hlt : i.val < x.val
    · let u : (⊤ : SimpleGraph (Fin 9)).neighborSet x :=
        ⟨⟨i.val, by have := x.isLt; omega⟩,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      refine ⟨u, ?_⟩
      ext; simp only [nineVertexNeighborPart, hx, ↓reduceDIte, Fin.val_cast]
      have hu : u.1.val < x.val := hlt
      simp [hu, u]
    · let u : (⊤ : SimpleGraph (Fin 9)).neighborSet x :=
        ⟨⟨i.val + 1, by omega⟩,
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      refine ⟨u, ?_⟩
      ext; simp only [nineVertexNeighborPart, hx, ↓reduceDIte, Fin.val_cast]
      have hu : ¬ u.1.val < x.val := by dsimp [u]; omega
      simp [hu, u]

private lemma nineVertexNeighborPart_adj (x : Fin 9)
    (u w : (⊤ : SimpleGraph (Fin 9)).neighborSet x) (huw : u ≠ w) :
    fiveVertexLoopedDigraph.Adj (nineVertexLoopedColoring.get x u.1 u.2)
      (nineVertexLoopedColoring.get x w.1 w.2) ↔
      nineVertexNeighborPart x u ≠ nineVertexNeighborPart x w := by
  have huw_val : u.1.val ≠ w.1.val := fun h ↦ huw (Subtype.ext (Fin.ext h))
  have hx_u : x.val ≠ u.1.val := fun h ↦ u.2 (Fin.ext h)
  have hx_w : x.val ≠ w.1.val := fun h ↦ w.2 (Fin.ext h)
  rw [fiveVertexLoopedDigraph_adj]
  change (nineVertexColorAux x u.1 = 0 ∨ nineVertexColorAux x w.1 = 0) ↔ _
  by_cases hx : x = 0
  · subst hx
    have hu_pos : 1 ≤ u.1.val := by omega
    have hw_pos : 1 ≤ w.1.val := by omega
    simp only [nineVertexColorAux, true_and, Fin.val_zero,
      show ¬ (1 ≤ 0) by decide, false_and]
    simp only [nineVertexNeighborPart, ↓reduceDIte, ne_eq, Fin.ext_iff, Fin.val_cast]
    by_cases hu4 : u.1.val ≤ 4 <;> by_cases hw4 : w.1.val ≤ 4 <;>
      simp [hu4, hw4] <;> omega
  · have hnot_both : ¬ (nineVertexColorAux x u.1 = 1 ∧ nineVertexColorAux x w.1 = 1) := by
      rintro ⟨h1, h2⟩
      rw [nineVertexColorAux_eq_one_iff] at h1 h2
      have hu0 : u.1 = 0 := by rcases h1 with ⟨rfl, _⟩ | ⟨h0, _⟩; exacts [(hx rfl).elim, h0]
      have hw0 : w.1 = 0 := by rcases h2 with ⟨rfl, _⟩ | ⟨h0, _⟩; exacts [(hx rfl).elim, h0]
      exact huw (Subtype.ext (hu0.trans hw0.symm))
    have hadj_true : nineVertexColorAux x u.1 = 0 ∨ nineVertexColorAux x w.1 = 0 := by
      have h1 := (nineVertexColorAux x u.1).isLt
      have h2 := (nineVertexColorAux x w.1).isLt
      by_contra hnor; push Not at hnor; apply hnot_both
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rw [iff_true_intro hadj_true, true_iff]
    simp only [nineVertexNeighborPart, hx, ↓reduceDIte, ne_eq, Fin.ext_iff, Fin.val_cast]
    by_cases h1 : u.1.val < x.val <;> by_cases h2 : w.1.val < x.val <;>
      simp [h1, h2] <;> omega

/-- Every Kotzig auxiliary graph in the `9`-vertex looped witness on `Fin 9` is complete
`nineVertexPartCount x`-partite. -/
theorem nineVertex_kotzigGraph_isCompleteKPartite (x : Fin 9) :
    IsCompleteKPartite (kotzigGraph fiveVertexLoopedDigraph nineVertexLoopedColoring x)
      (nineVertexPartCount x) := by
  rw [isCompleteKPartite_def]
  let eqv := (⊤ : SimpleGraph (Fin 9)).incidenceSetEquivNeighborSet x
  let ePart := fun e ↦ nineVertexNeighborPart x (eqv e)
  have hsurj : Surjective ePart := (nineVertexNeighborPart_surjective x).comp eqv.surjective
  have hadj := kotzigGraph_adj_iff_part_ne fiveVertexLoopedDigraph_isSymmetric
    (nineVertexNeighborPart x) (nineVertexNeighborPart_adj x)
  refine ⟨fun i ↦ {a | ePart a = i}, fun i ↦ let ⟨a, ha⟩ := hsurj i; ⟨a, ha⟩,
    fun i j hij ↦ Set.disjoint_left.mpr fun a hai haj ↦ hij (hai.symm.trans haj),
    Set.ext fun a ↦ ⟨fun _ ↦ Set.mem_univ a, fun _ ↦ Set.mem_iUnion.mpr ⟨ePart a, rfl⟩⟩,
    fun i j a ha b hb ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at ha hb; rw [hadj, ← ha, ← hb]

/-- Every Kotzig auxiliary graph in the `9`-vertex looped witness has `completePartiteNumber` equal
to `nineVertexPartCount x`. -/
theorem nineVertex_completePartiteNumber (x : Fin 9) :
    completePartiteNumber (kotzigGraph fiveVertexLoopedDigraph nineVertexLoopedColoring x) =
      nineVertexPartCount x := by
  have hk := nineVertex_kotzigGraph_isCompleteKPartite x
  exact ((isCompleteKPartite_iff_eq_completePartiteNumber hk.isCompleteMultipartite).mp hk).symm

/-- Every vertex `x : Fin 9` satisfies
`((Fintype.card (Fin 9) : ℝ) + 1) / 2 ≤ nineVertexPartCount x` (`5 ≤ 5` at `0`, `5 ≤ 8` at `x ≠ 0`).
-/
theorem nineVertex_partCount_ge_threshold (x : Fin 9) :
    ((Fintype.card (Fin 9) : ℝ) + 1) / 2 ≤ (nineVertexPartCount x : ℝ) := by
  by_cases hx : x = 0 <;> simp [nineVertexPartCount_apply, hx] <;> norm_num

private lemma injective_getVert_fin {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) : Injective (fun i : Fin p.length ↦ p.getVert i.val) :=
  fun i j hij ↦ Fin.ext <| hp.getVert_injOn'
    (by rw [Set.mem_ofPred_eq]; have := i.isLt; omega)
    (by rw [Set.mem_ofPred_eq]; have := j.isLt; omega) hij

private lemma nineVertex_getVert_mod_pred {u : Fin 9} (p : (⊤ : SimpleGraph (Fin 9)).Walk u u)
    (i : Fin p.length) :
    s(p.getVert ((i.val + p.length - 1) % p.length),
        p.getVert (((i.val + p.length - 1) % p.length) + 1)) =
      s(p.getVert ((i.val + p.length - 1) % p.length), p.getVert i.val) := by
  congr 1
  by_cases hi0 : i.val = 0
  · have hmod : (i.val + p.length - 1) % p.length = p.length - 1 := by
      rw [hi0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt i.pos zero_lt_one)]
    rw [hmod, show p.length - 1 + 1 = p.length by have := i.pos; omega,
      Walk.getVert_length, hi0, Walk.getVert_zero]
  · have hmod : (i.val + p.length - 1) % p.length = i.val - 1 := by
      rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i.val - 1 + 1 = i.val by omega]

/-- Every simple cycle of any length in `K_9` has `cycleObstructionCount ≤ 1` under
`(fiveVertexLoopedDigraph, nineVertexLoopedColoring)`, because any obstructed vertex on a simple
cycle must equal `0`. -/
theorem nineVertex_cycleObstructionCount_le_one {u : Fin 9}
    {p : (⊤ : SimpleGraph (Fin 9)).Walk u u} (hp : p.IsCycle) :
    cycleObstructionCount fiveVertexLoopedDigraph nineVertexLoopedColoring p ≤ 1 := by
  classical
  rw [cycleObstructionCount_def, Finset.card_le_one]
  suffices hzero : ∀ i : Fin p.length,
      IsCycleObstructionAt fiveVertexLoopedDigraph nineVertexLoopedColoring p i →
        p.getVert i.val = 0 by
    intro i hi j hj
    exact injective_getVert_fin hp
      ((hzero i (Finset.mem_filter.mp hi).2).trans (hzero j (Finset.mem_filter.mp hj).2).symm)
  intro i hobs
  rw [isCycleObstructionAt_def, fiveVertexLoopedDigraph_adj, not_or] at hobs
  rcases hobs with ⟨hc_in, hc_out⟩
  have h1 : p.edgeList[(i.val + p.length - 1) % p.length]'(by
      rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos) =
      ⟨s(p.getVert ((i.val + p.length - 1) % p.length),
        p.getVert (((i.val + p.length - 1) % p.length) + 1)),
        p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ :=
    Walk.edgeList_getElem p _
  have h2 : p.edgeList[i.val]'(by rw [Walk.length_edgeList]; exact i.isLt) =
      ⟨s(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩ :=
    Walk.edgeList_getElem p _
  rw [h1] at hc_in
  rw [h2] at hc_out
  have hin1 : nineVertexLoopedColoring
      ⟨s(p.getVert ((i.val + p.length - 1) % p.length),
        p.getVert (((i.val + p.length - 1) % p.length) + 1)),
        p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ = 1 := by omega
  have hout1 : nineVertexLoopedColoring
      ⟨s(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩ = 1 := by omega
  have hadj_in : (⊤ : SimpleGraph (Fin 9)).Adj
      (p.getVert ((i.val + p.length - 1) % p.length)) (p.getVert i.val) := by
    have hs := nineVertex_getVert_mod_pred p i
    have hne := p.adj_getVert_succ (Nat.mod_lt (i.val + p.length - 1) i.pos)
    intro heq; rw [heq, Sym2.eq_iff] at hs
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> exact hne (heq.trans h.symm)
  have hin_eq : (⟨s(p.getVert ((i.val + p.length - 1) % p.length),
      p.getVert (((i.val + p.length - 1) % p.length) + 1)),
      p.adj_getVert_succ (Nat.mod_lt _ i.pos)⟩ : (⊤ : SimpleGraph (Fin 9)).edgeSet) =
      ⟨s(p.getVert ((i.val + p.length - 1) % p.length), p.getVert i.val), hadj_in⟩ :=
    Subtype.ext (nineVertex_getVert_mod_pred p i)
  rw [hin_eq] at hin1
  change nineVertexColorAux _ _ = 1 at hin1 hout1
  rw [nineVertexColorAux_eq_one_iff] at hin1 hout1
  by_contra hv0
  let j_in : Fin p.length := ⟨(i.val + p.length - 1) % p.length, Nat.mod_lt _ i.pos⟩
  let j_out : Fin p.length := ⟨(i.val + 1) % p.length, Nat.mod_lt _ i.pos⟩
  have hp_zero : p.getVert j_in.val = 0 := by
    rcases hin1 with ⟨h0, _⟩ | ⟨h0, _⟩; exacts [h0, (hv0 h0).elim]
  have hn_zero : p.getVert (i.val + 1) = 0 := by
    rcases hout1 with ⟨h0, _⟩ | ⟨h0, _⟩; exacts [(hv0 h0).elim, h0]
  have hout_eq : p.getVert j_out.val = 0 := by
    dsimp [j_out]
    by_cases hlt : i.val + 1 < p.length
    · rwa [Nat.mod_eq_of_lt hlt]
    · have heq : i.val + 1 = p.length := by have := i.isLt; omega
      rw [heq] at hn_zero ⊢
      rwa [Nat.mod_self, Walk.getVert_zero, ← Walk.getVert_length p]
  have hval_eq : (i.val + p.length - 1) % p.length = (i.val + 1) % p.length :=
    congrArg Fin.val (injective_getVert_fin hp (hp_zero.trans hout_eq.symm))
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hlt := i.isLt
  by_cases hi0 : i.val = 0
  · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval_eq; omega
  · rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hval_eq
    by_cases hlast : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt hlast] at hval_eq; omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self] at hval_eq; omega

/-- No simple `3`-cycle in the `9`-vertex looped witness has `cycleObstructionCount = 2`. -/
theorem nineVertex_no_three_cycle_two_cycleObstructionCount :
    ¬ ∃ (u : Fin 9) (p : (⊤ : SimpleGraph (Fin 9)).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧
        cycleObstructionCount fiveVertexLoopedDigraph nineVertexLoopedColoring p = 2 := by
  rintro ⟨u, p, hp, _, hcnt⟩; have hle := nineVertex_cycleObstructionCount_le_one hp; omega

/-- No simple `4`-cycle in the `9`-vertex looped witness has `cycleObstructionCount = 3`. -/
theorem nineVertex_no_four_cycle_three_cycleObstructionCount :
    ¬ ∃ (u : Fin 9) (p : (⊤ : SimpleGraph (Fin 9)).Walk u u),
      p.IsCycle ∧ p.length = 4 ∧
        cycleObstructionCount fiveVertexLoopedDigraph nineVertexLoopedColoring p = 3 := by
  rintro ⟨u, p, hp, _, hcnt⟩; have hle := nineVertex_cycleObstructionCount_le_one hp; omega

/-- Every vertex `x : Fin 9` in the `9`-vertex looped witness lies on both an `H`-cycle of length
`3` and an `H`-cycle of length `4`, established directly via `exists_isHCycle_length_three` and
`exists_isHCycle_length_four_of_nine_le`. -/
theorem nineVertex_exists_isHCycle_length_three_and_four (x : Fin 9) :
    (∃ p : (⊤ : SimpleGraph (Fin 9)).Walk x x,
        IsHCycle fiveVertexLoopedDigraph nineVertexLoopedColoring p ∧ p.length = 3) ∧
      (∃ q : (⊤ : SimpleGraph (Fin 9)).Walk x x,
        IsHCycle fiveVertexLoopedDigraph nineVertexLoopedColoring q ∧ q.length = 4) :=
  ⟨exists_isHCycle_length_three fiveVertexLoopedDigraph_isSymmetric nineVertexLoopedColoring
      (by decide) nineVertex_kotzigGraph_isCompleteKPartite nineVertex_partCount_ge_threshold
      nineVertex_no_four_cycle_three_cycleObstructionCount x,
    exists_isHCycle_length_four_of_nine_le fiveVertexLoopedDigraph_isSymmetric
      nineVertexLoopedColoring (by decide) nineVertex_kotzigGraph_isCompleteKPartite
      nineVertex_partCount_ge_threshold nineVertex_no_three_cycle_two_cycleObstructionCount
      nineVertex_no_four_cycle_three_cycleObstructionCount x⟩

/-- Every vertex `x : Fin 9` has color degree at most `2 < (9 + 1) / 2 = 5` under
`nineVertexLoopedColoring`. -/
theorem nineVertex_colorDegree_lt_five (x : Fin 9) :
    nineVertexLoopedColoring.colorDegree x ≤ 2 ∧
      (nineVertexLoopedColoring.colorDegree x : ℝ) <
        ((Fintype.card (Fin 9) : ℝ) + 1) / 2 := by
  have hle : nineVertexLoopedColoring.colorDegree x ≤ 2 := by
    simpa using nineVertexLoopedColoring.colorDegree_le_card x
  refine ⟨hle, ?_⟩
  have hle' : (nineVertexLoopedColoring.colorDegree x : ℝ) ≤ 2 := by exact_mod_cast hle
  have hlt : (2 : ℝ) < ((Fintype.card (Fin 9) : ℝ) + 1) / 2 := by norm_num
  linarith

/-- No vertex in `⊤ : SimpleGraph (Fin 9)` lies on any properly edge-colored cycle of any length
under `nineVertexLoopedColoring`. -/
theorem nineVertex_not_exists_isProperlyColoredCycle :
    ¬ ∃ (u : Fin 9) (p : (⊤ : SimpleGraph (Fin 9)).Walk u u),
      p.IsProperlyColoredCycle nineVertexLoopedColoring := by
  rintro ⟨u, p, hp⟩
  have h3 : 3 ≤ p.length := hp.isCycle.three_le_length
  have heven : Even p.length := hp.even_length_fin_two
  have h4 : 4 ≤ p.length := by rcases heven with ⟨m, hm⟩; omega
  have hinj_nat : ∀ {a b : ℕ}, a < p.length → b < p.length →
      p.getVert a = p.getVert b → a = b := fun ha hb hab ↦
    hp.isCycle.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hab
  have h_end_zero : ∀ k (hk : k < p.length),
      nineVertexLoopedColoring.get (p.getVert k) (p.getVert (k + 1)) (p.adj_getVert_succ hk) = 1 →
        p.getVert k = 0 ∨ p.getVert ((k + 1) % p.length) = 0 := by
    intro k hk hc1
    change nineVertexColorAux _ _ = 1 at hc1
    rw [nineVertexColorAux_eq_one_iff] at hc1
    have hmod : p.getVert ((k + 1) % p.length) = p.getVert (k + 1) := by
      by_cases hlt : k + 1 < p.length
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show k + 1 = p.length by omega, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
    rw [hmod]
    rcases hc1 with ⟨h0, _⟩ | ⟨h0, _⟩; exacts [.inl h0, .inr h0]
  have hne01 := hp.adj_getVert_colors_ne ⟨0, by omega⟩
  have hne12 := hp.adj_getVert_colors_ne ⟨1, by omega⟩
  have hne23 := hp.adj_getVert_colors_ne ⟨2, by omega⟩
  simp only [Nat.mod_eq_of_lt (show 1 < p.length by omega),
    Nat.mod_eq_of_lt (show 2 < p.length by omega),
    Nat.mod_eq_of_lt (show 3 < p.length by omega)] at hne01 hne12 hne23
  let c₀ := nineVertexLoopedColoring.get (p.getVert 0) (p.getVert 1) (p.adj_getVert_succ (by omega))
  let c₁ := nineVertexLoopedColoring.get (p.getVert 1) (p.getVert 2) (p.adj_getVert_succ (by omega))
  let c₂ := nineVertexLoopedColoring.get (p.getVert 2) (p.getVert 3) (p.adj_getVert_succ (by omega))
  let c₃ := nineVertexLoopedColoring.get (p.getVert 3) (p.getVert 4) (p.adj_getVert_succ (by omega))
  by_cases hc₀ : c₀ = 1
  · have hc₂ : c₂ = 1 := by
      have := c₁.isLt; have := c₂.isLt; change c₀ ≠ c₁ at hne01; change c₁ ≠ c₂ at hne12
      rw [Fin.ext_iff] at *; omega
    have he0 := h_end_zero 0 (by omega) hc₀
    have he2 := h_end_zero 2 (by omega) hc₂
    simp only [Nat.mod_eq_of_lt (show 1 < p.length by omega),
      Nat.mod_eq_of_lt (show 3 < p.length by omega)] at he0 he2
    rcases he0 with h0 | h1 <;> rcases he2 with h2 | h3
    · have := hinj_nat (by omega) (by omega) (h0.trans h2.symm); omega
    · have := hinj_nat (by omega) (by omega) (h0.trans h3.symm); omega
    · have := hinj_nat (by omega) (by omega) (h1.trans h2.symm); omega
    · have := hinj_nat (by omega) (by omega) (h1.trans h3.symm); omega
  · have hc₁ : c₁ = 1 := by
      have := c₀.isLt; have := c₁.isLt; change c₀ ≠ c₁ at hne01; rw [Fin.ext_iff] at *; omega
    have hc₃ : c₃ = 1 := by
      have := c₂.isLt; have := c₃.isLt; change c₁ ≠ c₂ at hne12; change c₂ ≠ c₃ at hne23
      rw [Fin.ext_iff] at *; omega
    have he1 := h_end_zero 1 (by omega) hc₁
    have he3 := h_end_zero 3 (by omega) hc₃
    simp only [Nat.mod_eq_of_lt (show 2 < p.length by omega)] at he1
    have hm4_ne1 : 4 % p.length ≠ 1 := by
      by_cases hlt : 4 < p.length
      · rw [Nat.mod_eq_of_lt hlt]; decide
      · rw [show p.length = 4 by omega, Nat.mod_self]; decide
    have hm4_ne2 : 4 % p.length ≠ 2 := by
      by_cases hlt : 4 < p.length
      · rw [Nat.mod_eq_of_lt hlt]; decide
      · rw [show p.length = 4 by omega, Nat.mod_self]; decide
    rcases he1 with h1 | h2 <;> rcases he3 with h3 | h4m
    · have := hinj_nat (by omega) (by omega) (h1.trans h3.symm); omega
    · exact hm4_ne1 (hinj_nat (Nat.mod_lt _ (by omega)) (by omega) (h4m.trans h1.symm))
    · have := hinj_nat (by omega) (by omega) (h2.trans h3.symm); omega
    · exact hm4_ne2 (hinj_nat (Nat.mod_lt _ (by omega)) (by omega) (h4m.trans h2.symm))

/-- Joint intended-domain non-vacuity and proper-coloring separation on `Fin 9`:
`(fiveVertexLoopedDigraph, nineVertexLoopedColoring)` is a genuinely looped symmetric transition
coloring on `K_9` satisfying every hypothesis of `exists_isHCycle_length_four_of_nine_le` (and
`exists_isHCycle_length_three`), hence placing every vertex `x : Fin 9` on both an `H`-cycle of
length `3` and an `H`-cycle of length `4`, whereas every vertex fails the proper-coloring degree
threshold `(9 + 1) / 2 ≤ c.colorDegree x` and `(⊤ : SimpleGraph (Fin 9))` contains zero properly
colored cycles of any length. -/
theorem nineVertex_nonvacuity_and_proper_separation :
    fiveVertexLoopedDigraph.IsSymmetric ∧
      ¬ fiveVertexLoopedDigraph.IsLoopless ∧
      9 ≤ Fintype.card (Fin 9) ∧
      (∀ x : Fin 9, IsCompleteKPartite
        (kotzigGraph fiveVertexLoopedDigraph nineVertexLoopedColoring x)
        (nineVertexPartCount x)) ∧
      (∀ x : Fin 9, ((Fintype.card (Fin 9) : ℝ) + 1) / 2 ≤ (nineVertexPartCount x : ℝ)) ∧
      (¬ ∃ (u : Fin 9) (p : (⊤ : SimpleGraph (Fin 9)).Walk u u),
        p.IsCycle ∧ p.length = 3 ∧
          cycleObstructionCount fiveVertexLoopedDigraph nineVertexLoopedColoring p = 2) ∧
      (¬ ∃ (u : Fin 9) (p : (⊤ : SimpleGraph (Fin 9)).Walk u u),
        p.IsCycle ∧ p.length = 4 ∧
          cycleObstructionCount fiveVertexLoopedDigraph nineVertexLoopedColoring p = 3) ∧
      (∀ x : Fin 9,
        (∃ p : (⊤ : SimpleGraph (Fin 9)).Walk x x,
          IsHCycle fiveVertexLoopedDigraph nineVertexLoopedColoring p ∧ p.length = 3) ∧
        (∃ q : (⊤ : SimpleGraph (Fin 9)).Walk x x,
          IsHCycle fiveVertexLoopedDigraph nineVertexLoopedColoring q ∧ q.length = 4)) ∧
      (∀ x : Fin 9,
        (nineVertexLoopedColoring.colorDegree x : ℝ) < ((Fintype.card (Fin 9) : ℝ) + 1) / 2) ∧
      (¬ ∃ (u : Fin 9) (p : (⊤ : SimpleGraph (Fin 9)).Walk u u),
        p.IsProperlyColoredCycle nineVertexLoopedColoring) :=
  ⟨fiveVertexLoopedDigraph_isSymmetric, fiveVertexLoopedDigraph_not_isLoopless.1,
    by decide, nineVertex_kotzigGraph_isCompleteKPartite, nineVertex_partCount_ge_threshold,
    nineVertex_no_three_cycle_two_cycleObstructionCount,
    nineVertex_no_four_cycle_three_cycleObstructionCount,
    nineVertex_exists_isHCycle_length_three_and_four,
    fun x ↦ (nineVertex_colorDegree_lt_five x).2,
    nineVertex_not_exists_isProperlyColoredCycle⟩

end NineVertexSeparationWitness

end Papers.arxiv_2207_01699
