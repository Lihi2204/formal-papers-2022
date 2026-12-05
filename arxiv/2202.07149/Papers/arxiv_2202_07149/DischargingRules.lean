module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.FinalGarbageBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Section 7 Discharging Rules `(D1)`–`(D6)`, Conservation, and Core Vertex Charge Bounds

Formalizes the Section 7 discharging rules `(D1)`–`(D6)` of `arXiv:2202.07149` together with global
charge conservation, the Stage-1 low-vertex decomposition, unconditional nonnegativity of final
charges, and the `4 ≤ finalCharge G l v` lower bounds for helpful vertices, half-helpful vertices,
degree-`3` vertices, and non-`1`-flat / partner-assisted degree-`2` vertices outside `bfRFinal G l`:

1. **Needy recipient count and discharging stages `(D1)`–`(D6)`**:
   `needyRecCount`, `initialCharge`, `edgeDeltaStageOne`, `stageOneCharge`, `d5Give`,
   `stageFiveCharge`, `d6Give`, `finalCharge`, and their `*_def` unfolding lemmas.
2. **Global conservation, low-vertex Stage-1 identity, monotonicity, and nonnegativity**:
   `sum_edgeDeltaStageOne_eq_zero`, `sum_stageOneCharge_eq`, `sum_stageFiveCharge_eq`,
   `sum_finalCharge_eq`, `stageOneCharge_low_eq`,
   `finalCharge_eq_stageFiveCharge_of_not_halfHelpful_or_helpful`,
   `finalCharge_eq_stageFiveCharge_of_isHelpful`,
   `finalCharge_ge_stageOneCharge_of_not_helpful_not_halfHelpful`, and `finalCharge_nonneg`.
3. **Core `4 ≤ finalCharge G l v` bounds outside `bfRFinal G l`**:
   `four_le_finalCharge_of_isHelpful`,
   `seven_halves_le_stageFiveCharge_of_oneFlat_two_notMem_bfR`,
   `four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal`,
   `four_le_finalCharge_of_degree_two_not_oneFlat_notMem_bfRFinal`,
   `four_le_finalCharge_of_oneFlat_two_of_low_partner`, and
   `four_le_finalCharge_of_degree_three_notMem_bfRFinal`.

## Main declarations

- `Papers.arxiv_2202_07149.needyRecCount`, `initialCharge`, `edgeDeltaStageOne`,
  `stageOneCharge`, `d5Give`, `stageFiveCharge`, `d6Give`, `finalCharge`
- `Papers.arxiv_2202_07149.sum_edgeDeltaStageOne_eq_zero`, `sum_stageOneCharge_eq`,
  `sum_stageFiveCharge_eq`, `sum_finalCharge_eq`, `stageOneCharge_low_eq`, `finalCharge_nonneg`
- `Papers.arxiv_2202_07149.four_le_finalCharge_of_isHelpful`,
  `four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal`,
  `four_le_finalCharge_of_degree_three_notMem_bfRFinal`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 7, rules `(D1)`–`(D6)` (lines 1482–1491): `initialCharge`, `edgeDeltaStageOne`,
  `stageOneCharge`, `d5Give`, `stageFiveCharge`, `d6Give`, `finalCharge`.
- Section 7, lower-bound discharging analysis (lines 1505–1517): `sum_finalCharge_eq`,
  `finalCharge_nonneg`, `four_le_finalCharge_of_isHelpful`,
  `four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal`,
  `four_le_finalCharge_of_degree_three_notMem_bfRFinal`.

## Formalization Notes

In Case 2 of Section 7 (line 1511), the phrase "gives `v` charge `1/2` via (D4) or (D5)" refers to
rules `(D5)` or `(D6)` (donation of `1/2` from a helpful or non-helpful half-helpful low neighbor to
a `1`-flat `2`-vertex).
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Needy Recipient Count and Discharging Rules `(D1)`–`(D6)` -/

section DischargingDefinitions

variable {V : Type*}

/-- `needy(v)`: the number of needy edges in which `v` is the recipient. -/
noncomputable def needyRecCount [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℕ := by
  classical
  exact #((G.incEdges v).filter fun e ↦ IsNeedyWithRecipient G l e v)

/-- Definitional unfolding of `needyRecCount G l v`. -/
lemma needyRecCount_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    needyRecCount G l v = by
      classical
      exact #((G.incEdges v).filter fun e ↦ IsNeedyWithRecipient G l e v) := by
  rfl

/-- Initial charge assigned to each vertex `v`: `initialCharge G v = d_G(v)`. -/
def initialCharge [DecidableEq V] (G : UniformHypergraph 3 V) (v : V) : ℝ :=
  (G.degree v : ℝ)

/-- Definitional unfolding of `initialCharge G v`. -/
lemma initialCharge_def [DecidableEq V] (G : UniformHypergraph 3 V) (v : V) :
    initialCharge G v = (G.degree v : ℝ) := by
  rfl

/-- Per-edge charge transfer under rules `(D1)`–`(D4)`:
- `(D1)` An `(M, M, L)` edge removes `1` from each of its two `M`-vertices and gives `2` to its
  `L`-vertex.
- `(D2)` A needy `(M, L, L)` edge removes `1` from its `M`-vertex and gives `1` to its unique needy
  recipient.
- `(D3)` A rich `(M, L, L)` edge removes `1` from its `M`-vertex and gives `1` to its unique rich
  recipient.
- `(D4)` A reasonable `(M, L, L)` edge removes `1` from its `M`-vertex and gives `1 / 2` to each of
  its two `L`-vertices.
- All other edges (`(M, M, M)` and `(L, L, L)`) transfer `0`. -/
noncomputable def edgeDeltaStageOne [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V)
    (l : ℕ) (e : Finset V) (v : V) : ℝ := by
  classical
  exact
    if e ∈ G.edges ∧ #(e ∩ nonLowVertices G l) = 2 ∧ #(e ∩ lowVertices G l) = 1 then
      if v ∈ e ∩ nonLowVertices G l then -1
      else if v ∈ e ∩ lowVertices G l then 2
      else 0
    else if IsNeedyEdge G l e then
      if v ∈ e ∩ nonLowVertices G l then -1
      else if IsNeedyWithRecipient G l e v then 1
      else 0
    else if IsRichEdge G l e then
      if v ∈ e ∩ nonLowVertices G l then -1
      else if IsRichWithRecipient G l e v then 1
      else 0
    else if IsReasonableEdge G l e then
      if v ∈ e ∩ nonLowVertices G l then -1
      else if v ∈ e ∩ lowVertices G l then 1 / 2
      else 0
    else 0

/-- Definitional unfolding of `edgeDeltaStageOne G l e v`. -/
lemma edgeDeltaStageOne_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (v : V) :
    edgeDeltaStageOne G l e v = by
      classical
      exact
        if e ∈ G.edges ∧ #(e ∩ nonLowVertices G l) = 2 ∧ #(e ∩ lowVertices G l) = 1 then
          if v ∈ e ∩ nonLowVertices G l then -1
          else if v ∈ e ∩ lowVertices G l then 2
          else 0
        else if IsNeedyEdge G l e then
          if v ∈ e ∩ nonLowVertices G l then -1
          else if IsNeedyWithRecipient G l e v then 1
          else 0
        else if IsRichEdge G l e then
          if v ∈ e ∩ nonLowVertices G l then -1
          else if IsRichWithRecipient G l e v then 1
          else 0
        else if IsReasonableEdge G l e then
          if v ∈ e ∩ nonLowVertices G l then -1
          else if v ∈ e ∩ lowVertices G l then 1 / 2
          else 0
        else 0 := by
  rfl

/-- Charge of vertex `v` after applying Stage-1 rules `(D1)`–`(D4)`. -/
noncomputable def stageOneCharge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℝ :=
  initialCharge G v + ∑ e ∈ G.edges, edgeDeltaStageOne G l e v

/-- Definitional unfolding of `stageOneCharge G l v`. -/
lemma stageOneCharge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    stageOneCharge G l v = initialCharge G v + ∑ e ∈ G.edges, edgeDeltaStageOne G l e v := by
  rfl

/-- Rule `(D5)` directed donation along edge `e` from `u` to `t`: `1 / 2` when `e ∈ G.edges`,
`u, t ∈ e` with `u ≠ t`, `u` is helpful, and `t` is a `1`-flat `2`-vertex; `0` otherwise. -/
noncomputable def d5Give [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (u t : V) : ℝ := by
  classical
  exact
    if e ∈ G.edges ∧ u ∈ e ∧ t ∈ e ∧ u ≠ t ∧ IsHelpful G l u ∧ G.degree t = 2 ∧ IsKFlat G l 1 t
    then 1 / 2
    else 0

/-- Definitional unfolding of `d5Give G l e u t`. -/
lemma d5Give_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (u t : V) :
    d5Give G l e u t = by
      classical
      exact
        if e ∈ G.edges ∧ u ∈ e ∧ t ∈ e ∧ u ≠ t ∧ IsHelpful G l u ∧
            G.degree t = 2 ∧ IsKFlat G l 1 t
        then 1 / 2
        else 0 := by
  rfl

/-- Charge of vertex `v` after applying rules `(D1)`–`(D5)`. -/
noncomputable def stageFiveCharge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℝ :=
  stageOneCharge G l v + ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e w v - d5Give G l e v w)

/-- Definitional unfolding of `stageFiveCharge G l v`. -/
lemma stageFiveCharge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    stageFiveCharge G l v =
      stageOneCharge G l v + ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e w v - d5Give G l e v w) := by
  rfl

/-- Rule `(D6)` directed donation along edge `e` from `u` to `t`: `1 / 2` when `e ∈ G.edges`,
`u, t ∈ e` with `u ≠ t`, `u` is half-helpful and not helpful, and `t` is a `1`-flat `2`-vertex with
`stageFiveCharge G l t < 4`; `0` otherwise. -/
noncomputable def d6Give [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (u t : V) : ℝ := by
  classical
  exact
    if e ∈ G.edges ∧ u ∈ e ∧ t ∈ e ∧ u ≠ t ∧ ¬ IsHelpful G l u ∧ IsHalfHelpful G l u ∧
        G.degree t = 2 ∧ IsKFlat G l 1 t ∧ stageFiveCharge G l t < 4
    then 1 / 2
    else 0

/-- Definitional unfolding of `d6Give G l e u t`. -/
lemma d6Give_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (e : Finset V) (u t : V) :
    d6Give G l e u t = by
      classical
      exact
        if e ∈ G.edges ∧ u ∈ e ∧ t ∈ e ∧ u ≠ t ∧ ¬ IsHelpful G l u ∧ IsHalfHelpful G l u ∧
            G.degree t = 2 ∧ IsKFlat G l 1 t ∧ stageFiveCharge G l t < 4
        then 1 / 2
        else 0 := by
  rfl

/-- Final charge of vertex `v` after applying all discharging rules `(D1)`–`(D6)`. -/
noncomputable def finalCharge [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ)
    (v : V) : ℝ :=
  stageFiveCharge G l v + ∑ e ∈ G.edges, ∑ w ∈ univ, (d6Give G l e w v - d6Give G l e v w)

/-- Definitional unfolding of `finalCharge G l v`. -/
lemma finalCharge_def [Fintype V] [DecidableEq V] (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    finalCharge G l v =
      stageFiveCharge G l v +
        ∑ e ∈ G.edges, ∑ w ∈ univ, (d6Give G l e w v - d6Give G l e v w) := by
  rfl

end DischargingDefinitions

/-! ### 2. Conservation, Stage-1 Low-Vertex Decomposition, and Nonnegativity -/

section ConservationAndNonnegativity

variable {V : Type*}

private lemma ne_of_mem_low_mem_nonLow [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u h : V}
    (hu : u ∈ lowVertices G l) (hh : h ∈ nonLowVertices G l) : u ≠ h := fun hEq ↦
  disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hu (hEq ▸ hh)

private lemma card_inter_nonLow_add_low [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (e : Finset V) :
    #(e ∩ nonLowVertices G l) + #(e ∩ lowVertices G l) = #e := by
  have hd : Disjoint (e ∩ nonLowVertices G l) (e ∩ lowVertices G l) :=
    (disjoint_lowVertices_nonLowVertices G l).symm.inf_left' e |>.inf_right' e
  rw [← card_union_of_disjoint hd]
  congr 1
  ext x
  simp only [mem_union, mem_inter]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hxe ↦ ?_⟩
  have hx : x ∈ lowVertices G l ∪ nonLowVertices G l := by
    rw [lowVertices_union_nonLowVertices]; exact mem_univ x
  rcases mem_union.mp hx with hxL | hxM
  · exact Or.inr ⟨hxe, hxL⟩
  · exact Or.inl ⟨hxe, hxM⟩

private lemma mll_inter_eq [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V} {l : ℕ}
    {h u w : V} (hh : h ∈ nonLowVertices G l) (hu : u ∈ lowVertices G l)
    (hw : w ∈ lowVertices G l) :
    ({h, u, w} : Finset V) ∩ nonLowVertices G l = {h} ∧
      ({h, u, w} : Finset V) ∩ lowVertices G l = {u, w} := by
  have huh := ne_of_mem_low_mem_nonLow hu hh
  have hwh := ne_of_mem_low_mem_nonLow hw hh
  have hhNotL : h ∉ lowVertices G l :=
    disjoint_right.mp (disjoint_lowVertices_nonLowVertices G l) hh
  have huNotM : u ∉ nonLowVertices G l :=
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hu
  have hwNotM : w ∉ nonLowVertices G l :=
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hw
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hx, hxM⟩ ↦ ?_, ?_⟩
    · rcases hx with rfl | rfl | rfl
      · rfl
      · exact absurd hxM huNotM
      · exact absurd hxM hwNotM
    · rintro rfl; exact ⟨Or.inl rfl, hh⟩
  · ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hx, hxL⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact absurd hxL hhNotL
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hx with rfl | rfl
      · exact ⟨Or.inr (Or.inl rfl), hu⟩
      · exact ⟨Or.inr (Or.inr rfl), hw⟩

private lemma card_inter_nonLow_eq_one_of_isMLLEdge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} (hm : IsMLLEdge G l e) :
    #(e ∩ nonLowVertices G l) = 1 := by
  rcases isMLLEdge_iff.mp hm with ⟨_, h, hh, u, hu, w, hw, _, rfl⟩
  rw [(mll_inter_eq hh hu hw).1, card_singleton]

private lemma sum_ite_const (S : Finset (Finset V)) (P : Finset V → Prop)
    [DecidablePred P] (c : ℝ) :
    (∑ e ∈ S, if P e then c else 0) = (#(S.filter P) : ℝ) * c := by
  rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]

private lemma sum_univ_two_disjoint_sets [Fintype V] [DecidableEq V]
    (A B : Finset V) (hdisj : Disjoint A B) (a b : ℝ) :
    (∑ v : V, if v ∈ A then a else if v ∈ B then b else 0) = (#A : ℝ) * a + (#B : ℝ) * b := by
  have hpt : ∀ v : V, (if v ∈ A then a else if v ∈ B then b else 0) =
      (if v ∈ A then a else 0) + (if v ∈ B then b else 0) := fun v ↦ by
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := disjoint_left.mp hdisj hvA
      simp [hvA, hvB]
    · simp [hvA]
  have hsum_mem : ∀ (X : Finset V) (x : ℝ), (∑ v : V, if v ∈ X then x else 0) = (#X : ℝ) * x := by
    intro X x
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
    have hf : univ.filter (· ∈ X) = X := by ext v; simp
    rw [hf]
  simp_rw [hpt, sum_add_distrib, hsum_mem]

private lemma sum_transfer_eq_zero [Fintype V]
    (E : Finset (Finset V)) (f : Finset V → V → V → ℝ) :
    ∑ v : V, ∑ e ∈ E, ∑ w ∈ univ, (f e w v - f e v w) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun e _ ↦ ?_
  simp_rw [sum_sub_distrib]
  rw [sum_comm (f := fun v w ↦ f e w v), sub_self]

/-- Every hyperedge `e ∈ G.edges` has zero net vertex-charge transfer in Stage 1 (`(D1)`–`(D4)`). -/
theorem sum_edgeDeltaStageOne_eq_zero [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    ∀ e ∈ G.edges, ∑ v : V, edgeDeltaStageOne G l e v = 0 := by
  classical
  intro e he
  simp only [edgeDeltaStageOne_def]
  have hdisj_e : Disjoint (e ∩ nonLowVertices G l) (e ∩ lowVertices G l) :=
    (disjoint_lowVertices_nonLowVertices G l).symm.inf_left' e |>.inf_right' e
  split_ifs with hD1 hD2 hD3 hD4
  · rw [sum_univ_two_disjoint_sets _ _ hdisj_e, hD1.2.1, hD1.2.2]
    norm_num
  · rcases isNeedyEdge_iff.mp hD2 with ⟨r, hrw⟩
    have hrw' := hrw
    rcases isNeedyWithRecipient_iff.mp hrw with ⟨_, h, hh, u, hu, hrL, _, rfl, _, _⟩
    have huniq : ∀ v : V, IsNeedyWithRecipient G l {h, u, r} v ↔ v ∈ ({r} : Finset V) :=
      fun v ↦ ⟨fun hv ↦ mem_singleton.mpr (hv.unique hrw'),
        fun hv ↦ (mem_singleton.mp hv) ▸ hrw'⟩
    simp_rw [huniq]
    have hinter := (mll_inter_eq hh hu hrL).1
    have hdisj_hr : Disjoint ({h, u, r} ∩ nonLowVertices G l) ({r} : Finset V) := by
      rw [hinter, disjoint_singleton]
      exact (ne_of_mem_low_mem_nonLow hrL hh).symm
    rw [sum_univ_two_disjoint_sets _ _ hdisj_hr, hinter, card_singleton, card_singleton]
    norm_num
  · rcases isRichEdge_iff.mp hD3 with ⟨r, hrw⟩
    have hrw' := hrw
    rcases isRichWithRecipient_iff.mp hrw with ⟨_, _, _, h, hh, u, hu, hrL, _, rfl, _⟩
    have huniq : ∀ v : V, IsRichWithRecipient G l {h, u, r} v ↔ v ∈ ({r} : Finset V) :=
      fun v ↦ ⟨fun hv ↦ mem_singleton.mpr (hv.unique hrw'),
        fun hv ↦ (mem_singleton.mp hv) ▸ hrw'⟩
    simp_rw [huniq]
    have hinter := (mll_inter_eq hh hu hrL).1
    have hdisj_hr : Disjoint ({h, u, r} ∩ nonLowVertices G l) ({r} : Finset V) := by
      rw [hinter, disjoint_singleton]
      exact (ne_of_mem_low_mem_nonLow hrL hh).symm
    rw [sum_univ_two_disjoint_sets _ _ hdisj_hr, hinter, card_singleton, card_singleton]
    norm_num
  · rcases isMLLEdge_iff.mp (isReasonableEdge_iff.mp hD4).1 with ⟨_, h, hh, u, hu, w, hw, huw, rfl⟩
    rcases mll_inter_eq hh hu hw with ⟨hM, hL⟩
    rw [sum_univ_two_disjoint_sets _ _ hdisj_e, hM, hL, card_singleton, card_pair huw]
    norm_num
  · simp

/-- Total vertex charge after Stage 1 (`(D1)`–`(D4)`) equals `3 * #G.edges`. -/
theorem sum_stageOneCharge_eq [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    ∑ v : V, stageOneCharge G l v = 3 * (#G.edges : ℝ) := by
  simp_rw [stageOneCharge_def, initialCharge_def]
  rw [sum_add_distrib, sum_comm]
  have hz : ∑ e ∈ G.edges, ∑ v : V, edgeDeltaStageOne G l e v = 0 :=
    sum_eq_zero (sum_edgeDeltaStageOne_eq_zero G l)
  rw [hz, add_zero]
  exact_mod_cast G.sum_degree_eq_mul_card_edges

/-- Total vertex charge after Stage 5 (`(D1)`–`(D5)`) equals `3 * #G.edges`. -/
theorem sum_stageFiveCharge_eq [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    ∑ v : V, stageFiveCharge G l v = 3 * (#G.edges : ℝ) := by
  simp_rw [stageFiveCharge_def]
  rw [sum_add_distrib, sum_stageOneCharge_eq, sum_transfer_eq_zero, add_zero]

/-- Total final vertex charge after `(D1)`–`(D6)` equals `3 * #G.edges`. -/
theorem sum_finalCharge_eq [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    ∑ v : V, finalCharge G l v = 3 * (#G.edges : ℝ) := by
  simp_rw [finalCharge_def]
  rw [sum_add_distrib, sum_stageFiveCharge_eq, sum_transfer_eq_zero, add_zero]

private lemma edgeDeltaStageOne_eq_zero_of_notMem_incEdges [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} {v : V} (hnot : e ∉ G.incEdges v) :
    edgeDeltaStageOne G l e v = 0 := by
  classical
  rw [mem_incEdges_iff, not_and_or] at hnot
  rw [edgeDeltaStageOne_def]
  rcases hnot with hneG | hvne
  · have hnN : ¬ IsNeedyEdge G l e := fun hn ↦ hneG (isMLLEdge_iff.mp hn.isMLLEdge).1
    have hnR : ¬ IsRichEdge G l e := fun hr ↦ hneG (isMLLEdge_iff.mp hr.isMLLEdge).1
    have hnRe : ¬ IsReasonableEdge G l e :=
      fun hre ↦ hneG (isMLLEdge_iff.mp (isReasonableEdge_iff.mp hre).1).1
    simp only [hneG, false_and, hnN, hnR, hnRe, ↓reduceIte]
  · have hnM : v ∉ e ∩ nonLowVertices G l := fun hm ↦ hvne (mem_inter.mp hm).1
    have hnL : v ∉ e ∩ lowVertices G l := fun hm ↦ hvne (mem_inter.mp hm).1
    have hnNw : ¬ IsNeedyWithRecipient G l e v := fun hn ↦ by
      rcases isNeedyWithRecipient_iff.mp hn with ⟨_, h, _, u, _, _, _, rfl, _⟩
      exact hvne (by simp)
    have hnRw : ¬ IsRichWithRecipient G l e v := fun hr ↦ by
      rcases isRichWithRecipient_iff.mp hr with ⟨_, _, _, h, _, u, _, _, _, rfl, _⟩
      exact hvne (by simp)
    simp only [hnM, hnL, hnNw, hnRw, ↓reduceIte, ite_self]

private lemma sum_edges_edgeDeltaStageOne_eq_incEdges [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    ∑ e ∈ G.edges, edgeDeltaStageOne G l e v = ∑ e ∈ G.incEdges v, edgeDeltaStageOne G l e v := by
  symm
  refine sum_subset (fun e he ↦ (mem_incEdges_iff.mp he).1) fun e _ hnot ↦
    edgeDeltaStageOne_eq_zero_of_notMem_incEdges hnot

private lemma edgeDeltaStageOne_low_incEdge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {e : Finset V} {v : V}
    (hvL : v ∈ lowVertices G l) (he : e ∈ G.incEdges v) :
    by classical exact
      edgeDeltaStageOne G l e v =
        (if 2 ≤ #(e ∩ nonLowVertices G l) then (2 : ℝ) else 0) +
        (if IsNeedyWithRecipient G l e v then (1 : ℝ) else 0) +
        (if IsRichWithRecipient G l e v then (1 : ℝ) else 0) +
        (if IsReasonableEdge G l e then (1 / 2 : ℝ) else 0) := by
  classical
  rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
  have hvNotM : v ∉ e ∩ nonLowVertices G l := fun hm ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hvL (mem_inter.mp hm).2
  have hvMemL : v ∈ e ∩ lowVertices G l := mem_inter.mpr ⟨hve, hvL⟩
  have hL_pos : 1 ≤ #(e ∩ lowVertices G l) := card_pos.mpr ⟨v, hvMemL⟩
  have hsum3 : #(e ∩ nonLowVertices G l) + #(e ∩ lowVertices G l) = 3 := by
    rw [card_inter_nonLow_add_low, G.edge_card e heG]
  have hD1_iff : (e ∈ G.edges ∧ #(e ∩ nonLowVertices G l) = 2 ∧ #(e ∩ lowVertices G l) = 1) ↔
      2 ≤ #(e ∩ nonLowVertices G l) :=
    ⟨fun h ↦ by omega, fun h2 ↦ ⟨heG, by omega, by omega⟩⟩
  rw [edgeDeltaStageOne_def]
  by_cases h2 : 2 ≤ #(e ∩ nonLowVertices G l)
  · have hD1 := hD1_iff.mpr h2
    have hnMLL : ¬ IsMLLEdge G l e := fun hm ↦ by
      have hc1 := card_inter_nonLow_eq_one_of_isMLLEdge hm; omega
    have hnNw : ¬ IsNeedyWithRecipient G l e v :=
      fun hn ↦ hnMLL (IsNeedyEdge.isMLLEdge (isNeedyEdge_iff.mpr ⟨v, hn⟩))
    have hnRw : ¬ IsRichWithRecipient G l e v :=
      fun hr ↦ hnMLL (IsRichEdge.isMLLEdge (isRichEdge_iff.mpr ⟨v, hr⟩))
    have hnRe : ¬ IsReasonableEdge G l e := fun hre ↦ hnMLL (isReasonableEdge_iff.mp hre).1
    simp only [hD1, hvNotM, hvMemL, hnNw, hnRw, hnRe, and_self, le_refl, ↓reduceIte, add_zero]
  · have hnD1 : ¬ (e ∈ G.edges ∧ #(e ∩ nonLowVertices G l) = 2 ∧ #(e ∩ lowVertices G l) = 1) :=
      fun h ↦ h2 (hD1_iff.mp h)
    by_cases hN : IsNeedyEdge G l e
    · have hnRw : ¬ IsRichWithRecipient G l e v :=
        fun hr ↦ (isRichWithRecipient_iff.mp hr).2.1 hN
      have hnRe : ¬ IsReasonableEdge G l e :=
        fun hre ↦ (isReasonableEdge_iff.mp hre).2.1 hN
      simp only [hnD1, h2, hN, hvNotM, hnRw, hnRe, ↓reduceIte, zero_add, add_zero]
    · have hnNw : ¬ IsNeedyWithRecipient G l e v := fun hn ↦ hN (isNeedyEdge_iff.mpr ⟨v, hn⟩)
      by_cases hR : IsRichEdge G l e
      · have hnRe : ¬ IsReasonableEdge G l e :=
          fun hre ↦ (isReasonableEdge_iff.mp hre).2.2 hR
        simp only [hnD1, h2, hN, hR, hvNotM, hnNw, hnRe, ↓reduceIte, zero_add, add_zero]
      · have hnRw : ¬ IsRichWithRecipient G l e v := fun hr ↦ hR (isRichEdge_iff.mpr ⟨v, hr⟩)
        simp only [hnD1, h2, hN, hR, hvNotM, hvMemL, hnNw, hnRw, ↓reduceIte, zero_add]

/-- Exact Stage-1 charge formula for any low vertex `v ∈ lowVertices G l`:
`stageOneCharge G l v = d(v) + 2 * supp(v) + needy(v) + rich(v) + reas(v) / 2`. -/
theorem stageOneCharge_low_eq [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} (hvL : v ∈ lowVertices G l) :
    stageOneCharge G l v =
      (G.degree v : ℝ) + 2 * (suppCount G l v : ℝ) + (needyRecCount G l v : ℝ) +
        (richCount G l v : ℝ) + (reasCount G l v : ℝ) / 2 := by
  classical
  rw [stageOneCharge_def, initialCharge_def, sum_edges_edgeDeltaStageOne_eq_incEdges]
  have hcongr : ∑ e ∈ G.incEdges v, edgeDeltaStageOne G l e v =
      ∑ e ∈ G.incEdges v,
        ((if 2 ≤ #(e ∩ nonLowVertices G l) then (2 : ℝ) else 0) +
         (if IsNeedyWithRecipient G l e v then (1 : ℝ) else 0) +
         (if IsRichWithRecipient G l e v then (1 : ℝ) else 0) +
         (if IsReasonableEdge G l e then (1 / 2 : ℝ) else 0)) :=
    sum_congr rfl fun e he ↦ edgeDeltaStageOne_low_incEdge hvL he
  rw [hcongr]
  simp only [sum_add_distrib, sum_ite_const]
  rw [← suppCount_def, ← needyRecCount_def, ← richCount_def, ← reasCount_def]
  ring

private lemma d5Give_nonneg [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (e : Finset V) (u t : V) :
    0 ≤ d5Give G l e u t := by
  classical rw [d5Give_def]; split_ifs <;> norm_num

private lemma d6Give_nonneg [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (e : Finset V) (u t : V) :
    0 ≤ d6Give G l e u t := by
  classical rw [d6Give_def]; split_ifs <;> norm_num

/-- Any vertex `v` that is not a non-helpful half-helpful vertex donates `0` in `(D6)`, so
`stageFiveCharge G l v ≤ finalCharge G l v`. -/
theorem finalCharge_eq_stageFiveCharge_of_not_halfHelpful_or_helpful [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V}
    (h : ¬ (¬ IsHelpful G l v ∧ IsHalfHelpful G l v)) :
    stageFiveCharge G l v ≤ finalCharge G l v := by
  rw [finalCharge_def]
  have hnn : 0 ≤ ∑ e ∈ G.edges, ∑ w ∈ univ, (d6Give G l e w v - d6Give G l e v w) := by
    refine sum_nonneg fun e _ ↦ sum_nonneg fun w _ ↦ ?_
    have hzero : d6Give G l e v w = 0 := by
      classical
      rw [d6Give_def]
      split_ifs with hc
      · exact absurd ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩ h
      · rfl
    have hw := d6Give_nonneg G l e w v
    linarith
  linarith

/-- Any helpful vertex `v` neither donates nor receives in `(D6)`, so
`finalCharge G l v = stageFiveCharge G l v`. -/
theorem finalCharge_eq_stageFiveCharge_of_isHelpful [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} (hhelp : IsHelpful G l v) :
    finalCharge G l v = stageFiveCharge G l v := by
  rw [finalCharge_def]
  have hd3 : 3 ≤ G.degree v := (isHelpful_iff.mp hhelp).2.1
  have hz : ∑ e ∈ G.edges, ∑ w ∈ univ, (d6Give G l e w v - d6Give G l e v w) = 0 := by
    refine sum_eq_zero fun e _ ↦ sum_eq_zero fun w _ ↦ ?_
    have h1 : d6Give G l e w v = 0 := by
      classical
      rw [d6Give_def]; split_ifs with hc
      · have := hc.2.2.2.2.2.2.1; omega
      · rfl
    have h2 : d6Give G l e v w = 0 := by
      classical
      rw [d6Give_def]; split_ifs with hc
      · exact absurd hhelp hc.2.2.2.2.1
      · rfl
    rw [h1, h2, sub_self]
  rw [hz, add_zero]

/-- Any vertex `v` that is neither helpful nor half-helpful only receives nonnegative charge in both
`(D5)` and `(D6)`. -/
theorem finalCharge_ge_stageOneCharge_of_not_helpful_not_halfHelpful [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V}
    (hnotH : ¬ IsHelpful G l v) (hnotHH : ¬ IsHalfHelpful G l v) :
    stageOneCharge G l v ≤ stageFiveCharge G l v ∧
      stageFiveCharge G l v ≤ finalCharge G l v := by
  refine ⟨?_, finalCharge_eq_stageFiveCharge_of_not_halfHelpful_or_helpful fun h ↦ hnotHH h.2⟩
  rw [stageFiveCharge_def]
  have hnn : 0 ≤ ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e w v - d5Give G l e v w) := by
    refine sum_nonneg fun e _ ↦ sum_nonneg fun w _ ↦ ?_
    have hzero : d5Give G l e v w = 0 := by
      classical
      rw [d5Give_def]; split_ifs with hc
      · exact absurd hc.2.2.2.2.1 hnotH
      · rfl
    have hw := d5Give_nonneg G l e w v
    linarith
  linarith

/-- Unconditional nonnegativity of final vertex charges: for every `3`-uniform hypergraph `G`,
scale `l`, and vertex `v : V`, `0 ≤ finalCharge G l v`. -/
theorem finalCharge_nonneg [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) (v : V) :
    0 ≤ finalCharge G l v := by
  classical
  by_cases hvL : v ∈ lowVertices G l
  · have hs1 : (G.degree v : ℝ) ≤ stageOneCharge G l v := by
      rw [stageOneCharge_low_eq hvL]
      have h1 : (0 : ℝ) ≤ suppCount G l v := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ richCount G l v := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ reasCount G l v := Nat.cast_nonneg _
      linarith
    have hout_le : ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e v w + d6Give G l e v w) ≤
        (G.degree v : ℝ) := by
      have hsub_inc : ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e v w + d6Give G l e v w) =
          ∑ e ∈ G.incEdges v, ∑ w ∈ univ, (d5Give G l e v w + d6Give G l e v w) := by
        symm
        refine sum_subset (fun e he ↦ (mem_incEdges_iff.mp he).1) fun e _ hnot ↦ ?_
        refine sum_eq_zero fun w _ ↦ ?_
        rw [mem_incEdges_iff, not_and_or] at hnot
        have z5 : d5Give G l e v w = 0 := by
          rw [d5Give_def]; split_ifs with hc
          · exact False.elim (hnot.elim (fun h ↦ h hc.1) (fun h ↦ h hc.2.1))
          · rfl
        have z6 : d6Give G l e v w = 0 := by
          rw [d6Give_def]; split_ifs with hc
          · exact False.elim (hnot.elim (fun h ↦ h hc.1) (fun h ↦ h hc.2.1))
          · rfl
        rw [z5, z6, add_zero]
      rw [hsub_inc]
      calc ∑ e ∈ G.incEdges v, ∑ w ∈ univ, (d5Give G l e v w + d6Give G l e v w)
          ≤ ∑ _e ∈ G.incEdges v, (1 : ℝ) := by
            refine sum_le_sum fun e he ↦ ?_
            rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
            have herase : ∑ w ∈ univ, (d5Give G l e v w + d6Give G l e v w) =
                ∑ w ∈ e.erase v, (d5Give G l e v w + d6Give G l e v w) := by
              symm
              refine sum_subset (subset_univ _) fun w _ hnot ↦ ?_
              rw [mem_erase, not_and_or, Classical.not_not] at hnot
              have z5 : d5Give G l e v w = 0 := by
                rw [d5Give_def]; split_ifs with hc
                · exact False.elim (hnot.elim (fun h ↦ hc.2.2.2.1 h.symm) (fun h ↦ h hc.2.2.1))
                · rfl
              have z6 : d6Give G l e v w = 0 := by
                rw [d6Give_def]; split_ifs with hc
                · exact False.elim (hnot.elim (fun h ↦ hc.2.2.2.1 h.symm) (fun h ↦ h hc.2.2.1))
                · rfl
              rw [z5, z6, add_zero]
            rw [herase]
            have hle_half : ∀ w ∈ e.erase v, d5Give G l e v w + d6Give G l e v w ≤ 1 / 2 := by
              intro w _
              by_cases hH : IsHelpful G l v
              · have z6 : d6Give G l e v w = 0 := by
                  rw [d6Give_def]; split_ifs with hc
                  · exact absurd hH hc.2.2.2.2.1
                  · rfl
                have l5 : d5Give G l e v w ≤ 1 / 2 := by
                  rw [d5Give_def]; split_ifs <;> norm_num
                linarith
              · have z5 : d5Give G l e v w = 0 := by
                  rw [d5Give_def]; split_ifs with hc
                  · exact absurd hc.2.2.2.2.1 hH
                  · rfl
                have l6 : d6Give G l e v w ≤ 1 / 2 := by
                  rw [d6Give_def]; split_ifs <;> norm_num
                linarith
            have hc2 : #(e.erase v) = 2 := by
              rw [card_erase_of_mem hve, G.edge_card e heG]
            calc ∑ w ∈ e.erase v, (d5Give G l e v w + d6Give G l e v w)
                ≤ ∑ _w ∈ e.erase v, (1 / 2 : ℝ) := sum_le_sum hle_half
              _ = 1 := by rw [sum_const, hc2, nsmul_eq_mul]; norm_num
        _ = (G.degree v : ℝ) := by rw [sum_const, degree_def, nsmul_eq_mul, mul_one]
    have hin_nonneg : 0 ≤ ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e w v + d6Give G l e w v) :=
      sum_nonneg fun e _ ↦ sum_nonneg fun w _ ↦
        add_nonneg (d5Give_nonneg G l e w v) (d6Give_nonneg G l e w v)
    have hfin_eq : finalCharge G l v = stageOneCharge G l v +
        ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e w v + d6Give G l e w v) -
        ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e v w + d6Give G l e v w) := by
      rw [finalCharge_def, stageFiveCharge_def]
      simp_rw [sum_sub_distrib, sum_add_distrib]
      ring
    linarith
  · have hnotH : ¬ IsHelpful G l v := fun h ↦ hvL (isHelpful_iff.mp h).1
    have hnotHH : ¬ IsHalfHelpful G l v := fun h ↦ hvL (isHalfHelpful_iff.mp h).1
    rcases finalCharge_ge_stageOneCharge_of_not_helpful_not_halfHelpful hnotH hnotHH with
      ⟨hle15, hle56⟩
    have hs1 : 0 ≤ stageOneCharge G l v := by
      rw [stageOneCharge_def, initialCharge_def, sum_edges_edgeDeltaStageOne_eq_incEdges]
      have hge : -(G.degree v : ℝ) ≤ ∑ e ∈ G.incEdges v, edgeDeltaStageOne G l e v := by
        calc -(G.degree v : ℝ)
            = ∑ _e ∈ G.incEdges v, (-1 : ℝ) := by
                rw [sum_const, degree_def, nsmul_eq_mul]; ring
          _ ≤ ∑ e ∈ G.incEdges v, edgeDeltaStageOne G l e v := by
                refine sum_le_sum fun e _ ↦ ?_
                rw [edgeDeltaStageOne_def]
                split_ifs <;> norm_num
      linarith
    linarith

end ConservationAndNonnegativity

/-! ### 3. Final-Charge Lower Bounds (`≥ 4`) Outside `bfRFinal G l` -/

section FinalChargeBounds

variable {V : Type*}

private lemma triple_132 [DecidableEq V] (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by
  ext x; simp; tauto

private lemma edge_132 [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : ({a, c, b} : Finset V) ∈ G.edges :=
  triple_132 a b c ▸ he

private lemma edge_eq_of_mem_three [DecidableEq V] {G : UniformHypergraph 3 V} {e : Finset V}
    {a b c : V} (he : e ∈ G.edges) (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : e = {a, b, c} := by
  rcases exists_third_of_mem_edges he ha hb hab with ⟨w, _, _, rfl⟩
  rw [show c = w by simpa [hac.symm, hbc.symm] using hc]

private lemma ne_of_triple_edge [DecidableEq V] {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hc := G.edge_card _ he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [insert_idem] at hc; have h1 := card_insert_le a {c}; simp at h1; omega
  · subst h; rw [triple_132, insert_idem] at hc; have h1 := card_insert_le a {b}
    simp at h1; omega
  · subst h; rw [show ({a, b, b} : Finset V) = {b, a} by ext x; simp; tauto] at hc
    have h1 := card_le_two (a := b) (b := a); omega

private lemma bfR8'_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR8' G l ⊆ bfRFinal G l :=
  (bfR8'_subset_bfR9' G l).trans <| (bfR9'_subset_bfR G l).trans (bfR_subset_bfRFinal G l)

private lemma bfR7_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR7 G l ⊆ bfRFinal G l :=
  (bfR7_subset_bfR7' G l).trans <| (bfR7'_subset_bfR8' G l).trans (bfR8'_subset_bfRFinal G l)

private lemma bfR6'_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR6' G l ⊆ bfRFinal G l :=
  (bfR6'_subset_bfR7 G l).trans (bfR7_subset_bfRFinal G l)

private lemma bfR5'_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR5' G l ⊆ bfRFinal G l :=
  (bfR5'_subset_bfR6 G l).trans <| (bfR6_subset_bfR6' G l).trans (bfR6'_subset_bfRFinal G l)

private lemma bfR3_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR3 G l ⊆ bfRFinal G l :=
  (bfR3_subset_bfR3' G l).trans <| (bfR3'_subset_bfR4' G l).trans <|
    (bfR4'_subset_bfR5' G l).trans (bfR5'_subset_bfRFinal G l)

private lemma bfR2'_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : bfR2' G l ⊆ bfRFinal G l :=
  (bfR2'_subset_bfR3 G l).trans (bfR3_subset_bfRFinal G l)

private lemma garbageR1_subset_bfRFinal [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) {l : ℕ} (hl : 9 ≤ l) : garbageR1 G l ⊆ bfRFinal G l :=
  (garbageR1_subset_bfR1 G l).trans <| (bfR1_subset_bfR1' G hl).trans <|
    (bfR1'_subset_bfR2' G l).trans (bfR2'_subset_bfRFinal G l)

private lemma eq_of_two_deg_two_in_incEdge [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hvL : v ∈ lowVertices G l) (hvR8 : v ∉ bfR8' G l)
    {e : Finset V} (he : e ∈ G.incEdges v) {t₁ t₂ : V}
    (ht₁ : t₁ ∈ e) (ht₂ : t₂ ∈ e) (hv₁ : v ≠ t₁) (hv₂ : v ≠ t₂)
    (hd₁ : G.degree t₁ = 2) (hd₂ : G.degree t₂ = 2) : t₁ = t₂ := by
  by_contra hne
  rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
  have heEq : e = {t₁, t₂, v} :=
    edge_eq_of_mem_three heG ht₁ ht₂ hve hne hv₁.symm hv₂.symm
  have hsub := subset_bfR8'_of_low_two_two_edge hsat hl hn hne hv₁.symm hv₂.symm
    (heEq ▸ heG) hd₁ hd₂ hvL
  exact hvR8 (hsub (by simp))

private lemma sum_outflow_le_half_filter [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {v : V} {give : Finset V → V → ℝ}
    {R : Finset V → Prop} [DecidablePred R]
    (hnonneg : ∀ e t, 0 ≤ give e t)
    (hle_half : ∀ e t, give e t ≤ 1 / 2)
    (hout_edge : ∀ e ∉ G.incEdges v, ∀ t : V, give e t = 0)
    (huniq : ∀ e ∈ G.incEdges v, ∀ t₁ t₂ : V, 0 < give e t₁ → 0 < give e t₂ → t₁ = t₂)
    (himp : ∀ e ∈ G.incEdges v, (∃ t : V, 0 < give e t) → R e) :
    ∑ e ∈ G.edges, ∑ t ∈ univ, give e t ≤ (#((G.incEdges v).filter R) : ℝ) / 2 := by
  have hinc : ∑ e ∈ G.edges, ∑ t ∈ univ, give e t = ∑ e ∈ G.incEdges v, ∑ t ∈ univ, give e t := by
    symm
    exact sum_subset (fun e he ↦ (mem_incEdges_iff.mp he).1) fun e _ hnot ↦
      sum_eq_zero fun t _ ↦ hout_edge e hnot t
  rw [hinc]
  have hle_ite : ∀ e ∈ G.incEdges v, ∑ t ∈ univ, give e t ≤ if R e then (1 / 2 : ℝ) else 0 := by
    intro e he
    by_cases hex : ∃ t : V, 0 < give e t
    · have hRe : R e := himp e he hex
      rcases hex with ⟨t₀, ht₀⟩
      have hsingle : ∑ t ∈ univ, give e t = give e t₀ := by
        refine sum_eq_single t₀ (fun t _ hne ↦ ?_) (fun h ↦ absurd (mem_univ t₀) h)
        by_contra hnz
        have hpos : 0 < give e t := lt_of_le_of_ne (hnonneg e t) (Ne.symm hnz)
        exact hne (huniq e he t t₀ hpos ht₀)
      rw [hsingle]
      simp only [hRe, ↓reduceIte]
      exact hle_half e t₀
    · push Not at hex
      have hz : ∑ t ∈ univ, give e t = 0 :=
        sum_eq_zero fun t _ ↦ le_antisymm (hex t) (hnonneg e t)
      rw [hz]; split_ifs <;> norm_num
  calc ∑ e ∈ G.incEdges v, ∑ t ∈ univ, give e t
      ≤ ∑ e ∈ G.incEdges v, if R e then (1 / 2 : ℝ) else 0 := sum_le_sum hle_ite
    _ = (#((G.incEdges v).filter R) : ℝ) / 2 := by rw [sum_ite_const]; ring

/-- Every helpful low vertex `v ∉ bfR8' G l` retains at least `4` units of charge after Stage 5 and
after Stage 6. -/
theorem four_le_finalCharge_of_isHelpful [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hvL : v ∈ lowVertices G l) (hvR8 : v ∉ bfR8' G l) (hhelp : IsHelpful G l v) :
    4 ≤ stageFiveCharge G l v ∧ 4 ≤ finalCharge G l v := by
  classical
  have hout : ∑ e ∈ G.edges, ∑ t ∈ univ, d5Give G l e v t ≤ (oneFlatTwoCount G l v : ℝ) / 2 := by
    rw [oneFlatTwoCount_def]
    refine sum_outflow_le_half_filter (fun e t ↦ d5Give_nonneg G l e v t)
      (fun e t ↦ by rw [d5Give_def]; split_ifs <;> norm_num)
      (fun e hnot t ↦ by
        rw [mem_incEdges_iff, not_and_or] at hnot
        rw [d5Give_def]; split_ifs with hc
        · exact False.elim (hnot.elim (fun h ↦ h hc.1) (fun h ↦ h hc.2.1))
        · rfl)
      (fun e he t₁ t₂ h₁ h₂ ↦ ?_) (fun e _ ⟨t, ht⟩ ↦ ?_)
    · rw [d5Give_def] at h₁ h₂
      split_ifs at h₁ with hc₁; swap; · linarith
      split_ifs at h₂ with hc₂; swap; · linarith
      exact eq_of_two_deg_two_in_incEdge hsat hl hn hvL hvR8 he hc₁.2.2.1 hc₂.2.2.1
        hc₁.2.2.2.1 hc₂.2.2.2.1 hc₁.2.2.2.2.2.1 hc₂.2.2.2.2.2.1
    · rw [d5Give_def] at ht
      split_ifs at ht with hc; swap; · linarith
      exact ⟨t, hc.2.2.1, hc.2.2.2.1.symm, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  have hin : 0 ≤ ∑ e ∈ G.edges, ∑ w ∈ univ, d5Give G l e w v :=
    sum_nonneg fun e _ ↦ sum_nonneg fun w _ ↦ d5Give_nonneg G l e w v
  have hs5_eq : stageFiveCharge G l v = stageOneCharge G l v +
      ∑ e ∈ G.edges, ∑ w ∈ univ, d5Give G l e w v -
      ∑ e ∈ G.edges, ∑ w ∈ univ, d5Give G l e v w := by
    rw [stageFiveCharge_def]; simp_rw [sum_sub_distrib]; ring
  have hs1 := stageOneCharge_low_eq hvL
  have hneedy_nn : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
  have hhelp_ineq := (isHelpful_iff.mp hhelp).2.2
  have h4_s5 : 4 ≤ stageFiveCharge G l v := by linarith
  exact ⟨h4_s5, by linarith [finalCharge_eq_stageFiveCharge_of_isHelpful hhelp]⟩

/-- Every `1`-flat `2`-vertex `t ∉ bfR G l` lies in a unique `(M, L, L)` edge `{h, z, t}` where
`h ∈ nonLowVertices G l`, `z ∈ lowVertices G l` is helpful, `{h, z, t}` is needy with recipient `t`,
every other incident edge of `t` is contained in `lowVertices G l`, and `t` has Stage-5 charge at
least `7 / 2` (plus an extra `1 / 2` from any helpful low neighbor on its low edge). -/
theorem seven_halves_le_stageFiveCharge_of_oneFlat_two_notMem_bfR [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {t : V}
    (hdt : G.degree t = 2) (hft : IsKFlat G l 1 t) (htR : t ∉ bfR G l) :
    ∃ h ∈ nonLowVertices G l, ∃ z ∈ lowVertices G l,
      z ≠ t ∧ ({h, z, t} : Finset V) ∈ G.edges ∧
      IsNeedyWithRecipient G l {h, z, t} t ∧ IsHelpful G l z ∧
      (∀ e ∈ G.incEdges t, e ≠ {h, z, t} → e ⊆ lowVertices G l) ∧
      7 / 2 ≤ stageFiveCharge G l t ∧
      (∀ e ∈ G.edges, e ⊆ lowVertices G l → t ∈ e →
        (∃ w ∈ e, w ≠ t ∧ IsHelpful G l w) → 4 ≤ stageFiveCharge G l t) := by
  classical
  have htL : t ∈ lowVertices G l := (isKFlat_iff.mp hft).1
  rcases hft.exists_unique_nonLow_of_one with
    ⟨h, hhM, _, _, _, _, e_m, he_m_inc, z, hzL, rfl, hother_low⟩
  have he_htz : ({h, t, z} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he_m_inc).1
  have hzt : z ≠ t := (ne_of_triple_edge he_htz).2.2.symm
  have he_hzt : ({h, z, t} : Finset V) ∈ G.edges := edge_132 he_htz
  have hz_props : IsHelpful G l z ∧ ¬ IsNeedyVertex G l z := by
    by_cases hdz8 : 8 ≤ G.degree z
    · refine ⟨degree_ge_eight_isHelpful hzL hdz8, fun hnz ↦ ?_⟩
      rcases (isNeedyVertex_iff.mp hnz).2 with hd2 | ⟨hd3, _⟩ <;> omega
    · have hzR10 : z ∉ bfR10 G l :=
        notMem_of_adj_notMem_expandGarbage htL (bfR_def G l ▸ htR) (by omega)
          (mem_openNhbd_singleton_iff.mpr ⟨hzt, {h, t, z}, he_htz, by simp, by simp⟩)
      have hzR9' : z ∉ bfR9' G l := fun hm ↦ hzR10 (bfR9'_subset_bfR10 G l hm)
      have hzR4' : z ∉ bfR4' G l := fun hm ↦
        hzR9' <| bfR8'_subset_bfR9' G l <| bfR7'_subset_bfR8' G l <|
          bfR6'_subset_bfR7' G l <| bfR5'_subset_bfR6' G l <| bfR4'_subset_bfR5' G l hm
      have hcod3 : 3 ≤ G.codegree {h, z} :=
        codegree_ge_three_of_ml2_oneFlat_of_notMem_bfR4' hsat hhM hzL hzt he_hzt hdt hft hzR4'
      refine ⟨isHelpful_of_isRichPair hsat hl hn hzR9' (isRichPair_iff.mpr ⟨hhM, hzL, hcod3⟩),
        fun hn' ↦ ?_⟩
      rcases (isNeedyVertex_iff.mp hn').2 with hd2 | ⟨_, hfz1⟩
      · have := codegree_pair_le_degree_right G h z; omega
      · have hle : G.codegree {h, z} ≤ mWeight G l z := by
          rw [mWeight_eq_sum_codegree]
          exact single_le_sum (f := fun m ↦ G.codegree {m, z}) (fun _ _ ↦ Nat.zero_le _) hhM
        have hmw := (isKFlat_iff.mp hfz1).2; omega
  have hneedy_e : IsNeedyWithRecipient G l {h, z, t} t :=
    isNeedyWithRecipient_iff.mpr
      ⟨he_hzt, h, hhM, z, hzL, htL, hzt, rfl, isNeedyVertex_iff.mpr ⟨htL, Or.inl hdt⟩, hz_props.2⟩
  have hneedy_ge1 : 1 ≤ needyRecCount G l t := by
    rw [needyRecCount_def]
    exact card_pos.mpr ⟨{h, z, t}, mem_filter.mpr
      ⟨mem_incEdges_iff.mpr ⟨he_hzt, by simp⟩, hneedy_e⟩⟩
  have hs1_ge3 : 3 ≤ stageOneCharge G l t := by
    rw [stageOneCharge_low_eq htL, hdt]
    have h1 : (0 : ℝ) ≤ suppCount G l t := Nat.cast_nonneg _
    have h2 : (1 : ℝ) ≤ needyRecCount G l t := by exact_mod_cast hneedy_ge1
    have h3 : (0 : ℝ) ≤ richCount G l t := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ reasCount G l t := Nat.cast_nonneg _
    norm_num; linarith
  have hnotH_t : ¬ IsHelpful G l t := fun hh ↦ by have := (isHelpful_iff.mp hh).2.1; omega
  have hout0 : ∀ g w, d5Give G l g t w = 0 := fun g w ↦ by
    rw [d5Give_def]; split_ifs with hc
    · exact absurd hc.2.2.2.2.1 hnotH_t
    · rfl
  have hs5_eq : stageFiveCharge G l t =
      stageOneCharge G l t + ∑ g ∈ G.edges, ∑ w ∈ univ, d5Give G l g w t := by
    rw [stageFiveCharge_def]; simp_rw [hout0, sub_zero]
  have hd5_z : d5Give G l {h, z, t} z t = 1 / 2 := by
    rw [d5Give_def]; split_ifs with hc
    · rfl
    · exfalso; exact hc ⟨he_hzt, by simp, by simp, hzt, hz_props.1, hdt, hft⟩
  have hm_ge : (1 / 2 : ℝ) ≤ ∑ w ∈ univ, d5Give G l {h, z, t} w t := by
    rw [← hd5_z]; exact single_le_sum (fun w _ ↦ d5Give_nonneg G l {h, z, t} w t) (mem_univ z)
  have h72 : 7 / 2 ≤ stageFiveCharge G l t := by
    have hsum_ge : (1 / 2 : ℝ) ≤ ∑ g ∈ G.edges, ∑ w ∈ univ, d5Give G l g w t :=
      hm_ge.trans (single_le_sum
        (fun g _ ↦ sum_nonneg fun w _ ↦ d5Give_nonneg G l g w t) he_hzt)
    linarith
  refine ⟨h, hhM, z, hzL, hzt, he_hzt, hneedy_e, hz_props.1,
    fun e he hne ↦ hother_low e he (triple_132 h t z ▸ hne), h72, ?_⟩
  intro e heG he_sub hte ⟨w, hwe, hwt, hw_help⟩
  have he_ne : ({h, z, t} : Finset V) ≠ e := fun hEq ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) (he_sub (hEq ▸ by simp)) hhM
  have hd5_w : d5Give G l e w t = 1 / 2 := by
    rw [d5Give_def]; split_ifs with hc
    · rfl
    · exfalso; exact hc ⟨heG, hwe, hte, hwt, hw_help, hdt, hft⟩
  have he_ge : (1 / 2 : ℝ) ≤ ∑ u ∈ univ, d5Give G l e u t := by
    rw [← hd5_w]; exact single_le_sum (fun u _ ↦ d5Give_nonneg G l e u t) (mem_univ w)
  have hsum_ge1 : (1 : ℝ) ≤ ∑ g ∈ G.edges, ∑ u ∈ univ, d5Give G l g u t := by
    have hadd := add_le_sum (f := fun g ↦ ∑ u ∈ univ, d5Give G l g u t)
      (fun g _ ↦ sum_nonneg fun u _ ↦ d5Give_nonneg G l g u t) he_hzt heG he_ne
    linarith
  linarith

/-- Every half-helpful, non-helpful low vertex `v ∉ bfRFinal G l` retains at least `4` units of
charge after `(D1)`–`(D6)`. -/
theorem four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hvL : v ∈ lowVertices G l) (hvR : v ∉ bfRFinal G l)
    (hnotH : ¬ IsHelpful G l v) (hhalf : IsHalfHelpful G l v) :
    4 ≤ finalCharge G l v := by
  classical
  have hvR8 : v ∉ bfR8' G l := fun hm ↦ hvR (bfR8'_subset_bfRFinal G l hm)
  have hs1_le_s5 : stageOneCharge G l v ≤ stageFiveCharge G l v := by
    rw [stageFiveCharge_def]
    have hnn : 0 ≤ ∑ e ∈ G.edges, ∑ w ∈ univ, (d5Give G l e w v - d5Give G l e v w) := by
      refine sum_nonneg fun e _ ↦ sum_nonneg fun w _ ↦ ?_
      have hz : d5Give G l e v w = 0 := by
        rw [d5Give_def]; split_ifs with hc
        · exact absurd hc.2.2.2.2.1 hnotH
        · rfl
      have hw := d5Give_nonneg G l e w v
      linarith
    linarith
  have hout : ∑ e ∈ G.edges, ∑ t ∈ univ, d6Give G l e v t ≤ (donorCount G l v : ℝ) / 2 := by
    rw [donorCount_def]
    refine sum_outflow_le_half_filter (fun e t ↦ d6Give_nonneg G l e v t)
      (fun e t ↦ by rw [d6Give_def]; split_ifs <;> norm_num)
      (fun e hnot t ↦ by
        rw [mem_incEdges_iff, not_and_or] at hnot
        rw [d6Give_def]; split_ifs with hc
        · exact False.elim (hnot.elim (fun h ↦ h hc.1) (fun h ↦ h hc.2.1))
        · rfl)
      (fun e he t₁ t₂ h₁ h₂ ↦ ?_) (fun e he ⟨t, ht⟩ ↦ ?_)
    · rw [d6Give_def] at h₁ h₂
      split_ifs at h₁ with hc₁; swap; · linarith
      split_ifs at h₂ with hc₂; swap; · linarith
      exact eq_of_two_deg_two_in_incEdge hsat hl hn hvL hvR8 he hc₁.2.2.1 hc₂.2.2.1
        hc₁.2.2.2.1 hc₂.2.2.2.1 hc₁.2.2.2.2.2.2.1 hc₂.2.2.2.2.2.2.1
    · rw [d6Give_def] at ht
      split_ifs at ht with hc; swap; · linarith
      rcases hc with ⟨heG, hve, hte, hvt, _, _, hdt, hft, ht5_lt⟩
      rcases exists_third_of_mem_edges heG hve hte hvt with ⟨w, hwv, hwt, rfl⟩
      refine ⟨t, by simp, w, by simp, hvt.symm, hwv, hwt.symm, hdt, hft, ?_⟩
      by_cases hwM : w ∈ nonLowVertices G l
      · exact Or.inl hwM
      · have hwL : w ∈ lowVertices G l := by
          have hu : w ∈ lowVertices G l ∪ nonLowVertices G l := by
            rw [lowVertices_union_nonLowVertices]; exact mem_univ w
          exact (mem_union.mp hu).resolve_right hwM
        refine Or.inr ⟨hwL, fun hw_help ↦ ?_⟩
        have htR : t ∉ bfR G l :=
          notMem_of_adj_notMem_expandGarbage hvL (bfRFinal_def G l ▸ hvR) (by omega)
            (mem_openNhbd_singleton_iff.mpr ⟨hvt.symm, {v, t, w}, heG, by simp, by simp⟩)
        rcases seven_halves_le_stageFiveCharge_of_oneFlat_two_notMem_bfR hsat hl hn hdt hft htR with
          ⟨_, _, _, _, _, _, _, _, _, _, hlow_add⟩
        have he_sub : ({v, t, w} : Finset V) ⊆ lowVertices G l := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [hvL, (isKFlat_iff.mp hft).1, hwL]
        have h4 := hlow_add {v, t, w} heG he_sub (by simp) ⟨w, by simp, hwt, hw_help⟩
        linarith
  have hin : 0 ≤ ∑ e ∈ G.edges, ∑ w ∈ univ, d6Give G l e w v :=
    sum_nonneg fun e _ ↦ sum_nonneg fun w _ ↦ d6Give_nonneg G l e w v
  have hfin_eq : finalCharge G l v = stageFiveCharge G l v +
      ∑ e ∈ G.edges, ∑ w ∈ univ, d6Give G l e w v -
      ∑ e ∈ G.edges, ∑ w ∈ univ, d6Give G l e v w := by
    rw [finalCharge_def]; simp_rw [sum_sub_distrib]; ring
  have hs1 := stageOneCharge_low_eq hvL
  have hneedy_nn : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
  have hhalf_ineq := (isHalfHelpful_iff.mp hhalf).2.2
  linarith

private lemma exists_nonLow_neighbor_of_notMem_garbageR1 [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V)
    {v : V} (hvL : v ∈ lowVertices G l) (hdv8 : G.degree v ≤ 8) (hvR1 : v ∉ garbageR1 G l) :
    1 ≤ mWeight G l v := by
  have hHM : highVertices G l ⊆ nonLowVertices G l :=
    highVertices_subset_nonLowVertices G (by omega) hn
  have hHubSubH : hubSet G l ⊆ highVertices G l := by
    classical
    rw [hubSet_def]; split_ifs with h
    · exact (isGoodHubSet_iff.mp (Classical.choose_spec h)).2.2.1
    · exact empty_subset _
  have hvNotH : v ∉ highVertices G l := fun hvH ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices G l) hvL (hHM hvH)
  have hex : ∃ h ∈ highVertices G l, h ∈ openNhbd G {v} := by
    by_cases hvS : v ∈ singleHighComplement G l
    · have hvN : v ∈ openNhbd G (hubSet G l) := by
        by_contra hnot; exact hvR1 (mem_garbageR1_iff.mpr ⟨hdv8, hvS, hnot⟩)
      rcases mem_openNhbd_iff.mp hvN with ⟨hvNotHub, e, he, hve, h, hh⟩
      rcases mem_inter.mp hh with ⟨hhe, hhHub⟩
      exact ⟨h, hHubSubH hhHub, mem_openNhbd_singleton_iff.mpr
        ⟨fun hEq ↦ hvNotHub (hEq ▸ hhHub), e, he, hhe, hve⟩⟩
    · rw [mem_singleHighComplement_iff, not_and_or] at hvS
      rcases hvS with hc | hgt
      · exact absurd hvNotH hc
      · rcases card_pos.mp (by omega : 0 < #(openNhbd G {v} ∩ highVertices G l)) with ⟨h, hh⟩
        exact ⟨h, (mem_inter.mp hh).2, (mem_inter.mp hh).1⟩
  rcases hex with ⟨h, hhH, hhN⟩
  rcases mem_openNhbd_singleton_iff.mp hhN with ⟨_, e, heG, hhe, hve⟩
  rw [mWeight_def]
  have h1 : 1 ≤ #(e ∩ nonLowVertices G l) :=
    card_pos.mpr ⟨h, mem_inter.mpr ⟨hhe, hHM hhH⟩⟩
  exact h1.trans (single_le_sum (f := fun g ↦ #(g ∩ nonLowVertices G l))
    (fun _ _ ↦ Nat.zero_le _) (mem_incEdges_iff.mpr ⟨heG, hve⟩))

private lemma unpack_mll_of_inter_card_one [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} {e : Finset V}
    (hvL : v ∈ lowVertices G l) (he : e ∈ G.incEdges v)
    (hc1 : #(e ∩ nonLowVertices G l) = 1) :
    ∃ h ∈ nonLowVertices G l, ∃ w ∈ lowVertices G l, w ≠ v ∧ e = {h, w, v} := by
  rcases mem_incEdges_iff.mp he with ⟨heG, hve⟩
  rcases card_eq_one.mp hc1 with ⟨h, heh⟩
  have hhe : h ∈ e := (mem_inter.mp (heh ▸ mem_singleton_self h)).1
  have hhM : h ∈ nonLowVertices G l := (mem_inter.mp (heh ▸ mem_singleton_self h)).2
  have hhv : h ≠ v := (ne_of_mem_low_mem_nonLow hvL hhM).symm
  rcases exists_third_of_mem_edges heG hhe hve hhv with ⟨w, hwh, hwv, heEq⟩
  have hwL : w ∈ lowVertices G l := by
    by_contra hwNotL
    have hwM : w ∈ nonLowVertices G l := by
      rw [nonLowVertices_def, mem_sdiff]; exact ⟨mem_univ w, hwNotL⟩
    have hm : w ∈ e ∩ nonLowVertices G l := mem_inter.mpr ⟨heEq ▸ by simp, hwM⟩
    rw [heh, mem_singleton] at hm
    exact hwh hm
  exact ⟨h, hhM, w, hwL, hwv, (triple_132 h v w).symm ▸ heEq⟩

/-- Every degree-`2` vertex `v ∈ lowVertices G l \ bfRFinal G l` that is not `1`-flat has
`4 ≤ finalCharge G l v`. -/
theorem four_le_finalCharge_of_degree_two_not_oneFlat_notMem_bfRFinal [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hvL : v ∈ lowVertices G l) (hvR : v ∉ bfRFinal G l)
    (hd2 : G.degree v = 2) (hnf1 : ¬ IsKFlat G l 1 v) :
    4 ≤ finalCharge G l v := by
  classical
  have hnotH : ¬ IsHelpful G l v := fun h ↦ by have := (isHelpful_iff.mp h).2.1; omega
  have hnotHH : ¬ IsHalfHelpful G l v := fun h ↦ by have := (isHalfHelpful_iff.mp h).2.1; omega
  rcases finalCharge_ge_stageOneCharge_of_not_helpful_not_halfHelpful hnotH hnotHH with
    ⟨hle15, hle56⟩
  suffices hs1 : 4 ≤ stageOneCharge G l v by linarith
  rw [stageOneCharge_low_eq hvL, hd2]
  have hr_nn : (0 : ℝ) ≤ richCount G l v := Nat.cast_nonneg _
  have hre_nn : (0 : ℝ) ≤ reasCount G l v := Nat.cast_nonneg _
  by_cases hsupp : IsSupported G l v
  · have hsc : (1 : ℝ) ≤ suppCount G l v := by
      exact_mod_cast (isSupported_iff_one_le_suppCount hvL).mp hsupp
    have hn_nn : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
    norm_num; linarith
  · have huns : IsUnsupported G l v := isUnsupported_iff.mpr ⟨hvL, hsupp⟩
    have hmw_ge1 : 1 ≤ mWeight G l v := exists_nonLow_neighbor_of_notMem_garbageR1 hl hn hvL
      (by omega) (fun hm ↦ hvR (garbageR1_subset_bfRFinal G hl hm))
    have hmw_le2 : mWeight G l v ≤ 2 := huns.mWeight_le_degree.trans hd2.le
    have hmw_ne1 : mWeight G l v ≠ 1 := fun h1 ↦ hnf1 (isKFlat_iff.mpr ⟨hvL, h1⟩)
    have hmw_eq2 : mWeight G l v = 2 := by omega
    have hall1 : ∀ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 1 := by
      intro e he
      by_contra hne1
      have hle1 := huns.card_inter_nonLowVertices_le_one (mem_incEdges_iff.mp he).1
        (mem_incEdges_iff.mp he).2
      have h0 : #(e ∩ nonLowVertices G l) = 0 := by omega
      have hsum_le : mWeight G l v ≤ 1 := by
        rw [mWeight_def, ← sum_erase_add _ _ he, h0, add_zero]
        calc ∑ g ∈ (G.incEdges v).erase e, #(g ∩ nonLowVertices G l)
            ≤ ∑ _g ∈ (G.incEdges v).erase e, 1 := sum_le_sum fun g hg ↦
                huns.card_inter_nonLowVertices_le_one
                  (mem_incEdges_iff.mp (mem_erase.mp hg).2).1
                  (mem_incEdges_iff.mp (mem_erase.mp hg).2).2
          _ = #((G.incEdges v).erase e) := by rw [sum_const, smul_eq_mul, mul_one]
          _ = 1 := by rw [card_erase_of_mem he, ← degree_def, hd2]
      omega
    have hsub_needy : G.incEdges v ⊆
        (G.incEdges v).filter (fun e ↦ IsNeedyWithRecipient G l e v) := by
      intro e he
      refine mem_filter.mpr ⟨he, ?_⟩
      rcases unpack_mll_of_inter_card_one hvL he (hall1 e he) with ⟨h, hhM, w, hwL, hwv, rfl⟩
      have heG : ({h, w, v} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he).1
      have hnw : ¬ IsNeedyVertex G l w := by
        intro hnw'
        rcases (isNeedyVertex_iff.mp hnw').2 with hdw2 | ⟨hdw3, _⟩
        · exact hvR (bfR5'_subset_bfRFinal G l
            (mem_bfR5'_of_h22_or_h23 hsat hl hhM hwv heG (Or.inl ⟨hdw2, hd2⟩)).2)
        · exact hvR (bfR5'_subset_bfRFinal G l
            (mem_bfR5'_of_h22_or_h23 hsat hl hhM hwv heG (Or.inr (Or.inl ⟨hdw3, hd2⟩))).2)
      exact isNeedyWithRecipient_iff.mpr
        ⟨heG, h, hhM, w, hwL, hvL, hwv, rfl, isNeedyVertex_iff.mpr ⟨hvL, Or.inl hd2⟩, hnw⟩
    have hn2 : 2 ≤ needyRecCount G l v := by
      rw [needyRecCount_def]
      have hle := card_le_card hsub_needy
      rwa [← degree_def, hd2] at hle
    have hsc_nn : (0 : ℝ) ≤ suppCount G l v := Nat.cast_nonneg _
    have hn2R : (2 : ℝ) ≤ needyRecCount G l v := by exact_mod_cast hn2
    norm_num; linarith

/-- Every `1`-flat `2`-vertex `v ∉ bfR G l` whose low incident edge contains a helpful or
half-helpful neighbor `u ≠ v` ends up with `4 ≤ finalCharge G l v`. -/
theorem four_le_finalCharge_of_oneFlat_two_of_low_partner [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hd2 : G.degree v = 2) (hf1 : IsKFlat G l 1 v) (hvR : v ∉ bfR G l)
    {e : Finset V} (heG : e ∈ G.edges) (he_sub : e ⊆ lowVertices G l) (hve : v ∈ e)
    {u : V} (hue : u ∈ e) (huv : u ≠ v) (hu_hh : IsHelpful G l u ∨ IsHalfHelpful G l u) :
    4 ≤ finalCharge G l v := by
  classical
  have hnotHH_v : ¬ (¬ IsHelpful G l v ∧ IsHalfHelpful G l v) := fun ⟨_, hh⟩ ↦ by
    have := (isHalfHelpful_iff.mp hh).2.1; omega
  have hle56 := finalCharge_eq_stageFiveCharge_of_not_halfHelpful_or_helpful hnotHH_v
  rcases seven_halves_le_stageFiveCharge_of_oneFlat_two_notMem_bfR hsat hl hn hd2 hf1 hvR with
    ⟨_, _, _, _, _, _, _, _, _, h72, hlow_add⟩
  by_cases huH : IsHelpful G l u
  · have h4 := hlow_add e heG he_sub hve ⟨u, hue, huv, huH⟩
    linarith
  · have huHH : IsHalfHelpful G l u := hu_hh.resolve_left huH
    by_cases hs5 : 4 ≤ stageFiveCharge G l v
    · linarith
    · push Not at hs5
      have hd6_u : d6Give G l e u v = 1 / 2 := by
        rw [d6Give_def]; split_ifs with hc
        · rfl
        · exfalso; exact hc ⟨heG, hue, hve, huv, huH, huHH, hd2, hf1, hs5⟩
      have hout0 : ∀ g w, d6Give G l g v w = 0 := fun g w ↦ by
        rw [d6Give_def]; split_ifs with hc
        · exact absurd ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩ hnotHH_v
        · rfl
      have hfin_eq : finalCharge G l v =
          stageFiveCharge G l v + ∑ g ∈ G.edges, ∑ w ∈ univ, d6Give G l g w v := by
        rw [finalCharge_def]; simp_rw [hout0, sub_zero]
      have he_ge : (1 / 2 : ℝ) ≤ ∑ w ∈ univ, d6Give G l e w v := by
        rw [← hd6_u]; exact single_le_sum (fun w _ ↦ d6Give_nonneg G l e w v) (mem_univ u)
      have hsum_ge : (1 / 2 : ℝ) ≤ ∑ g ∈ G.edges, ∑ w ∈ univ, d6Give G l g w v :=
        he_ge.trans (single_le_sum
          (fun g _ ↦ sum_nonneg fun w _ ↦ d6Give_nonneg G l g w v) heG)
      linarith

private lemma rich_or_reas_of_mll_deg_three [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {h w v : V}
    (hhM : h ∈ nonLowVertices G l) (hwL : w ∈ lowVertices G l) (hvL : v ∈ lowVertices G l)
    (hwv : w ≠ v) (he : ({h, w, v} : Finset V) ∈ G.edges)
    (hd3 : G.degree v = 3) (huns : IsUnsupported G l v) (hvR9 : v ∉ bfR9' G l)
    (hnotH : ¬ IsHelpful G l v) (hnf1 : ¬ IsKFlat G l 1 v) (hnw : ¬ IsNeedyVertex G l w) :
    IsReasonableEdge G l {h, w, v} ∨ IsRichWithRecipient G l {h, w, v} v := by
  have hnv : ¬ IsNeedyVertex G l v := fun hnv' ↦ by
    rcases (isNeedyVertex_iff.mp hnv').2 with hd2 | ⟨_, hf1⟩
    · omega
    · exact hnf1 hf1
  have hmll : IsMLLEdge G l {h, w, v} := isMLLEdge_iff.mpr ⟨he, h, hhM, w, hwL, v, hvL, hwv, rfl⟩
  have hnn : ¬ IsNeedyEdge G l {h, w, v} := by
    intro hneedy
    rcases isNeedyEdge_iff.mp hneedy with ⟨r, hrw⟩
    rcases isNeedyWithRecipient_iff.mp hrw with ⟨_, h0, hh0, a, haL, hrL, _, heEq, hnr, _⟩
    have hm0 : h ∈ ({h0, a, r} : Finset V) := heEq ▸ by simp
    have hh_eq : h = h0 := by
      simp only [mem_insert, mem_singleton] at hm0
      rcases hm0 with rfl | rfl | rfl
      · rfl
      · exact absurd rfl (ne_of_mem_low_mem_nonLow haL hhM).symm
      · exact absurd rfl (ne_of_mem_low_mem_nonLow hrL hhM).symm
    subst hh_eq
    have hr_in : r ∈ ({h, w, v} : Finset V) := heEq.symm ▸ by simp
    have hrh := ne_of_mem_low_mem_nonLow hrL hhM
    rcases (by simpa [hrh] using hr_in : r = w ∨ r = v) with rfl | rfl
    · exact hnw hnr
    · exact hnv hnr
  have hnrich_hv : ¬ IsRichPair G l h v := fun hr ↦
    hnotH (isHelpful_of_isRichPair hsat hl hn hvR9 hr)
  rcases (isMLLEdge_tripartition hmll).1 with hneedy | hrichE | hreas
  · exact absurd hneedy hnn
  · right
    rcases isRichEdge_iff.mp hrichE with ⟨r, hrw⟩
    have hrw' := hrw
    rcases isRichWithRecipient_iff.mp hrw with
      ⟨_, _, _, h0, hh0, a, haL, hrL, har, heEq, _, _, _, hdonor⟩
    have hm0 : h ∈ ({h0, a, r} : Finset V) := heEq ▸ by simp
    have hh_eq : h = h0 := by
      simp only [mem_insert, mem_singleton] at hm0
      rcases hm0 with rfl | rfl | rfl
      · rfl
      · exact absurd rfl (ne_of_mem_low_mem_nonLow haL hhM).symm
      · exact absurd rfl (ne_of_mem_low_mem_nonLow hrL hhM).symm
    subst hh_eq
    have hr_in : r ∈ ({h, w, v} : Finset V) := heEq.symm ▸ by simp
    have hrh := ne_of_mem_low_mem_nonLow hrL hhM
    rcases (by simpa [hrh] using hr_in : r = w ∨ r = v) with rfl | rfl
    · have ha_in : a ∈ ({h, r, v} : Finset V) := heEq.symm ▸ by simp
      have hah := ne_of_mem_low_mem_nonLow haL hhM
      rcases (by simpa [hah] using ha_in : a = r ∨ a = v) with rfl | rfl
      · exact absurd rfl har
      · rcases hdonor with hrp | ⟨_, hsupp⟩ | hge8
        · exact absurd hrp hnrich_hv
        · exact absurd hsupp (isUnsupported_iff.mp huns).2
        · omega
    · exact hrw'
  · exact Or.inl hreas

private lemma two_le_two_rich_add_reas_of_pair [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {v : V} {e₁ e₂ : Finset V}
    (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ G.incEdges v) (he₂ : e₂ ∈ G.incEdges v)
    (h₁ : IsReasonableEdge G l e₁ ∨ IsRichWithRecipient G l e₁ v)
    (h₂ : IsReasonableEdge G l e₂ ∨ IsRichWithRecipient G l e₂ v) :
    2 ≤ 2 * richCount G l v + reasCount G l v := by
  classical
  rcases h₁ with hr₁ | hrc₁ <;> rcases h₂ with hr₂ | hrc₂
  · have : 2 ≤ reasCount G l v := by
      rw [reasCount_def]
      exact one_lt_card.mpr ⟨e₁, mem_filter.mpr ⟨he₁, hr₁⟩, e₂, mem_filter.mpr ⟨he₂, hr₂⟩, hne⟩
    omega
  · have hrc : 1 ≤ richCount G l v := by
      rw [richCount_def]; exact card_pos.mpr ⟨e₂, mem_filter.mpr ⟨he₂, hrc₂⟩⟩
    omega
  · have hrc : 1 ≤ richCount G l v := by
      rw [richCount_def]; exact card_pos.mpr ⟨e₁, mem_filter.mpr ⟨he₁, hrc₁⟩⟩
    omega
  · have hrc : 2 ≤ richCount G l v := by
      rw [richCount_def]
      exact one_lt_card.mpr ⟨e₁, mem_filter.mpr ⟨he₁, hrc₁⟩, e₂, mem_filter.mpr ⟨he₂, hrc₂⟩, hne⟩
    omega

/-- Every degree-`3` vertex `v ∈ lowVertices G l \ bfRFinal G l` ends up with
`4 ≤ finalCharge G l v`. -/
theorem four_le_finalCharge_of_degree_three_notMem_bfRFinal [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} (hsat : G.IsSaturated (looseCycle 3 3))
    (hl : 9 ≤ l) (hn : l ^ 3 ≤ Fintype.card V) {v : V}
    (hvL : v ∈ lowVertices G l) (hvR : v ∉ bfRFinal G l) (hd3 : G.degree v = 3) :
    4 ≤ finalCharge G l v := by
  classical
  by_cases hhelp : IsHelpful G l v
  · exact (four_le_finalCharge_of_isHelpful hsat hl hn hvL
      (fun hm ↦ hvR (bfR8'_subset_bfRFinal G l hm)) hhelp).2
  by_cases hhalf : IsHalfHelpful G l v
  · exact four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal hsat hl hn hvL hvR hhelp hhalf
  rcases finalCharge_ge_stageOneCharge_of_not_helpful_not_halfHelpful hhelp hhalf with
    ⟨hle15, hle56⟩
  suffices hs1 : 4 ≤ stageOneCharge G l v by linarith
  rw [stageOneCharge_low_eq hvL, hd3]
  by_cases hsupp : IsSupported G l v
  · have hsc : (1 : ℝ) ≤ suppCount G l v := by
      exact_mod_cast (isSupported_iff_one_le_suppCount hvL).mp hsupp
    have hn_nn : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
    have hr_nn : (0 : ℝ) ≤ richCount G l v := Nat.cast_nonneg _
    have hre_nn : (0 : ℝ) ≤ reasCount G l v := Nat.cast_nonneg _
    norm_num; linarith
  · have huns : IsUnsupported G l v := isUnsupported_iff.mpr ⟨hvL, hsupp⟩
    have hvR9 : v ∉ bfR9' G l := fun hm ↦
      hvR ((bfR9'_subset_bfR G l).trans (bfR_subset_bfRFinal G l) hm)
    have hmw_ge1 : 1 ≤ mWeight G l v := exists_nonLow_neighbor_of_notMem_garbageR1 hl hn hvL
      (by omega) (fun hm ↦ hvR (garbageR1_subset_bfRFinal G hl hm))
    have hmw_le3 : mWeight G l v ≤ 3 := huns.mWeight_le_degree.trans hd3.le
    rcases (by omega : mWeight G l v = 1 ∨ mWeight G l v = 2 ∨ mWeight G l v = 3) with
      hmw1 | hmw2 | hmw3
    · -- `1`-flat `3`-vertex: receives `+1` via `(D2)` on its unique `(M, L, L)` edge
      have hf1 : IsKFlat G l 1 v := isKFlat_iff.mpr ⟨hvL, hmw1⟩
      rcases hf1.exists_unique_nonLow_of_one with ⟨h, hhM, _, _, _, _, e, he_inc, w, hwL, rfl, _⟩
      have heG : ({h, v, w} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he_inc).1
      have hvw : v ≠ w := (ne_of_triple_edge heG).2.2
      have hnw : ¬ IsNeedyVertex G l w := by
        intro hnw'
        rcases (isNeedyVertex_iff.mp hnw').2 with hdw2 | ⟨_, hfw1⟩
        · exact hvR (bfR5'_subset_bfRFinal G l
            (mem_bfR5'_of_h22_or_h23 hsat hl hhM hvw heG (Or.inr (Or.inl ⟨hd3, hdw2⟩))).1)
        · rcases hfw1.exists_unique_nonLow_of_one with ⟨h', _, _, huniq, hcod1, _⟩
          have hhw : h ≠ w := (ne_of_mem_low_mem_nonLow hwL hhM).symm
          have hh_eq : h = h' := huniq h hhM
            (mem_openNhbd_singleton_iff.mpr ⟨hhw, {h, v, w}, heG, by simp, by simp⟩)
          subst hh_eq
          have hvR2' : v ∉ bfR2' G l := fun hm ↦ hvR (bfR2'_subset_bfRFinal G l hm)
          exact hvR (bfR3_subset_bfRFinal G l (garbageR3_subset_bfR3 G l
            (mem_garbageR3_iff.mpr ⟨by omega, hvR2', hf1, h, hhM, w, hwL, hvw, heG, hcod1⟩)))
      have hneedy_e : IsNeedyWithRecipient G l {h, v, w} v := isNeedyWithRecipient_iff.mpr
        ⟨heG, h, hhM, w, hwL, hvL, hvw.symm, triple_132 h v w,
          isNeedyVertex_iff.mpr ⟨hvL, Or.inr ⟨hd3, hf1⟩⟩, hnw⟩
      have hn1 : (1 : ℝ) ≤ needyRecCount G l v := by
        exact_mod_cast (by
          rw [needyRecCount_def]
          exact card_pos.mpr ⟨{h, v, w}, mem_filter.mpr ⟨he_inc, hneedy_e⟩⟩ :
            1 ≤ needyRecCount G l v)
      have hsc_nn : (0 : ℝ) ≤ suppCount G l v := Nat.cast_nonneg _
      have hr_nn : (0 : ℝ) ≤ richCount G l v := Nat.cast_nonneg _
      have hre_nn : (0 : ℝ) ≤ reasCount G l v := Nat.cast_nonneg _
      norm_num; linarith
    · -- `2`-flat `3`-vertex: two `(M, L, L)` edges each give `≥ 1 / 2` via `(D3)` or `(D4)`
      have hf2 : IsKFlat G l 2 v := isKFlat_iff.mpr ⟨hvL, hmw2⟩
      have hnf1 : ¬ IsKFlat G l 1 v := fun h1 ↦ by have := (isKFlat_iff.mp h1).2; omega
      let F := (G.incEdges v).filter fun e ↦ #(e ∩ nonLowVertices G l) = 1
      have hF2 : 2 ≤ #F := by
        have hsum_eq : ∑ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = #F := by
          rw [card_filter]
          refine sum_congr rfl fun e he ↦ ?_
          have hle1 := huns.card_inter_nonLowVertices_le_one
            (mem_incEdges_iff.mp he).1 (mem_incEdges_iff.mp he).2
          split_ifs <;> omega
        rw [← mWeight_def, hmw2] at hsum_eq; omega
      rcases one_lt_card.mp (by omega : 1 < #F) with ⟨e₁, he₁F, e₂, he₂F, hne12⟩
      rcases mem_filter.mp he₁F with ⟨he₁_inc, hc₁⟩
      rcases mem_filter.mp he₂F with ⟨he₂_inc, hc₂⟩
      have hor_of_F : ∀ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 1 →
          IsReasonableEdge G l e ∨ IsRichWithRecipient G l e v := by
        intro e he hc
        rcases unpack_mll_of_inter_card_one hvL he hc with ⟨h, hhM, w, hwL, hwv, rfl⟩
        have heG : ({h, w, v} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he).1
        have hnw : ¬ IsNeedyVertex G l w := by
          intro hnw'
          rcases (isNeedyVertex_iff.mp hnw').2 with hdw2 | ⟨hdw3, hfw1⟩
          · exact hvR (bfR5'_subset_bfRFinal G l
              (mem_bfR5'_of_h22_or_h23 hsat hl hhM hwv heG (Or.inr (Or.inr ⟨hdw2, hd3⟩))).2)
          · have hvR5' : v ∉ bfR5' G l := fun hm ↦ hvR (bfR5'_subset_bfRFinal G l hm)
            exact hvR (bfR6'_subset_bfRFinal G l (bfR6_subset_bfR6' G l
              (garbageR6_subset_bfR6 G l (mem_garbageR6_iff.mpr
                ⟨hvL, hvR5', hd3, hf2, h, hhM, w, hwv.symm, triple_132 h w v ▸ heG, hdw3,
                  hfw1⟩))))
        exact rich_or_reas_of_mll_deg_three hsat hl hn hhM hwL hvL hwv heG hd3 huns hvR9 hhelp
          hnf1 hnw
      have hrr2 := two_le_two_rich_add_reas_of_pair hne12 he₁_inc he₂_inc
        (hor_of_F e₁ he₁_inc hc₁) (hor_of_F e₂ he₂_inc hc₂)
      have hrrR : (2 : ℝ) ≤ 2 * (richCount G l v : ℝ) + (reasCount G l v : ℝ) := by
        exact_mod_cast hrr2
      have hsc_nn : (0 : ℝ) ≤ suppCount G l v := Nat.cast_nonneg _
      have hn_nn : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
      norm_num; linarith
    · -- `3`-flat `3`-vertex: all `3` incident edges are `(M, L, L)`, at most `1` is needy (`R₇`)
      have hf3 : IsKFlat G l 3 v := isKFlat_iff.mpr ⟨hvL, hmw3⟩
      have hnf1 : ¬ IsKFlat G l 1 v := fun h1 ↦ by have := (isKFlat_iff.mp h1).2; omega
      have hall1 : ∀ e ∈ G.incEdges v, #(e ∩ nonLowVertices G l) = 1 := by
        intro e he
        by_contra hne1
        have hle1 := huns.card_inter_nonLowVertices_le_one
          (mem_incEdges_iff.mp he).1 (mem_incEdges_iff.mp he).2
        have h0 : #(e ∩ nonLowVertices G l) = 0 := by omega
        have hsum_le : mWeight G l v ≤ 2 := by
          rw [mWeight_def, ← sum_erase_add _ _ he, h0, add_zero]
          calc ∑ g ∈ (G.incEdges v).erase e, #(g ∩ nonLowVertices G l)
              ≤ ∑ _g ∈ (G.incEdges v).erase e, 1 := sum_le_sum fun g hg ↦
                  huns.card_inter_nonLowVertices_le_one
                    (mem_incEdges_iff.mp (mem_erase.mp hg).2).1
                    (mem_incEdges_iff.mp (mem_erase.mp hg).2).2
            _ = #((G.incEdges v).erase e) := by rw [sum_const, smul_eq_mul, mul_one]
            _ = 2 := by rw [card_erase_of_mem he, ← degree_def, hd3]
        omega
      let Bad := (G.incEdges v).filter fun e ↦
        ¬ (IsReasonableEdge G l e ∨ IsRichWithRecipient G l e v)
      have hBad_le1 : #Bad ≤ 1 := by
        refine card_le_one.mpr fun e₁ he₁B e₂ he₂B ↦ ?_
        by_contra hne12
        rcases mem_filter.mp he₁B with ⟨he₁_inc, hnot₁⟩
        rcases mem_filter.mp he₂B with ⟨he₂_inc, hnot₂⟩
        rcases unpack_mll_of_inter_card_one hvL he₁_inc (hall1 e₁ he₁_inc) with
          ⟨h₁, hh₁M, w₁, hw₁L, hw₁v, rfl⟩
        rcases unpack_mll_of_inter_card_one hvL he₂_inc (hall1 e₂ he₂_inc) with
          ⟨h₂, hh₂M, w₂, hw₂L, hw₂v, rfl⟩
        have he₁G : ({h₁, w₁, v} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he₁_inc).1
        have he₂G : ({h₂, w₂, v} : Finset V) ∈ G.edges := (mem_incEdges_iff.mp he₂_inc).1
        have hnw₁ : IsNeedyVertex G l w₁ := by
          by_contra hnnw₁
          exact hnot₁ (rich_or_reas_of_mll_deg_three hsat hl hn hh₁M hw₁L hvL hw₁v he₁G hd3
            huns hvR9 hhelp hnf1 hnnw₁)
        have hnw₂ : IsNeedyVertex G l w₂ := by
          by_contra hnnw₂
          exact hnot₂ (rich_or_reas_of_mll_deg_three hsat hl hn hh₂M hw₂L hvL hw₂v he₂G hd3
            huns hvR9 hhelp hnf1 hnnw₂)
        have hw₁_31 : G.degree w₁ = 3 ∧ IsKFlat G l 1 w₁ := by
          rcases (isNeedyVertex_iff.mp hnw₁).2 with hd2 | h31
          · exact absurd (bfR5'_subset_bfRFinal G l
              (mem_bfR5'_of_h22_or_h23 hsat hl hh₁M hw₁v he₁G (Or.inr (Or.inr ⟨hd2, hd3⟩))).2) hvR
          · exact h31
        have hw₂_31 : G.degree w₂ = 3 ∧ IsKFlat G l 1 w₂ := by
          rcases (isNeedyVertex_iff.mp hnw₂).2 with hd2 | h31
          · exact absurd (bfR5'_subset_bfRFinal G l
              (mem_bfR5'_of_h22_or_h23 hsat hl hh₂M hw₂v he₂G (Or.inr (Or.inr ⟨hd2, hd3⟩))).2) hvR
          · exact h31
        by_cases hw12 : w₁ = w₂
        · subst hw12
          have hc1 : 1 ≤ #(({h₁, w₁, v} : Finset V) ∩ nonLowVertices G l) :=
            card_pos.mpr ⟨h₁, mem_inter.mpr ⟨by simp, hh₁M⟩⟩
          have hc2 : 1 ≤ #(({h₂, w₁, v} : Finset V) ∩ nonLowVertices G l) :=
            card_pos.mpr ⟨h₂, mem_inter.mpr ⟨by simp, hh₂M⟩⟩
          have h2le : 2 ≤ mWeight G l w₁ := by
            rw [mWeight_def]
            exact (Nat.add_le_add hc1 hc2).trans
              (add_le_sum (f := fun g ↦ #(g ∩ nonLowVertices G l))
                (fun _ _ ↦ Nat.zero_le _)
                (mem_incEdges_iff.mpr ⟨he₁G, by simp⟩)
                (mem_incEdges_iff.mpr ⟨he₂G, by simp⟩) hne12)
          have hmw_w1 := (isKFlat_iff.mp hw₁_31.2).2
          omega
        · have hvR6' : v ∉ bfR6' G l := fun hm ↦ hvR (bfR6'_subset_bfRFinal G l hm)
          have hadj₁ : w₁ ∈ openNhbd G {v} :=
            mem_openNhbd_singleton_iff.mpr ⟨hw₁v, {h₁, w₁, v}, he₁G, by simp, by simp⟩
          have hadj₂ : w₂ ∈ openNhbd G {v} :=
            mem_openNhbd_singleton_iff.mpr ⟨hw₂v, {h₂, w₂, v}, he₂G, by simp, by simp⟩
          exact hvR (bfR7_subset_bfRFinal G l (garbageR7_subset_bfR7 G l
            (mem_garbageR7_iff.mpr ⟨hvL, hvR6', hd3, hf3, huns, w₁, hadj₁, w₂, hadj₂, hw12,
              hw₁_31.1, hw₁_31.2, hw₂_31.1, hw₂_31.2⟩)))
      let Good := (G.incEdges v).filter fun e ↦
        IsReasonableEdge G l e ∨ IsRichWithRecipient G l e v
      have hGood_ge2 : 2 ≤ #Good := by
        have hpart : #Good + #Bad = #(G.incEdges v) := by
          dsimp only [Good, Bad]
          rw [card_filter, card_filter, ← sum_add_distrib, card_eq_sum_ones]
          refine sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> omega
        rw [← degree_def, hd3] at hpart
        omega
      rcases one_lt_card.mp (by omega : 1 < #Good) with ⟨f₁, hf₁, f₂, hf₂, hf12⟩
      rcases mem_filter.mp hf₁ with ⟨hf₁_inc, hor₁⟩
      rcases mem_filter.mp hf₂ with ⟨hf₂_inc, hor₂⟩
      have hrr2 := two_le_two_rich_add_reas_of_pair hf12 hf₁_inc hf₂_inc hor₁ hor₂
      have hrrR : (2 : ℝ) ≤ 2 * (richCount G l v : ℝ) + (reasCount G l v : ℝ) := by
        exact_mod_cast hrr2
      have hsc_nn : (0 : ℝ) ≤ suppCount G l v := Nat.cast_nonneg _
      have hn_nn : (0 : ℝ) ≤ needyRecCount G l v := Nat.cast_nonneg _
      norm_num; linarith

end FinalChargeBounds

end Papers.arxiv_2202_07149
