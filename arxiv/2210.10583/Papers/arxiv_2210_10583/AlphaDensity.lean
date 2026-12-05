module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10583.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `α`-Density Reduction, Non-Nestedness, and Boolean-Formula Hierarchy (`arXiv:2210.10583`)

This module formalizes Section 5 (*Finding subgraphs with high `α`-density*) and the motivating
examples of Section 1 of Kumpulainen and Tatti, *Dense subgraphs induced by edge labels*
(`arXiv:2210.10583`).

## Main results

* `EdgeLabeledGraph.exists_tau_isOptimalLD_of_isOptimalLDAlpha`: unconditional first half of
  Theorem 6 (`thr:alphamax`, `main.tex:583`) — there exists `τ` such that every `LD-α` maximizer
  at `τ` solves `LD`.
* `alphamax_part2_counterexample`: concrete `5`-vertex, `2`-label conjunctive graph showing that
  without feasibility of the empty subgraph (`∃ B, E(B) = ∅`), the second half of Theorem 6
  (`thr:alphamax`) fails for every `τ : ℝ`.
* `EdgeLabeledGraph.exists_tau_alphamax`: sharp repaired Theorem 6 (`thr:alphamax`) under
  `∃ B₀, G.inducedEdges f B₀ = ∅`, together with unconditional corollaries
  `exists_tau_alphamax_or` and `exists_tau_alphamax_and_of_not_forall_mem`.
* `alphaDensity_not_nested_or`, `alphaDensity_not_nested_and`: concrete non-nestedness witnesses
  for `LD-α` under `indOr` (Figure 2 right, `fig:counter`) and `indAnd`.
* `EdgeLabeledGraph.booleanFormula_alphaDensity_nested`: Proposition 1 (`main.tex:783`) — optimal
  `α`-dense subgraphs induced by Boolean formulas (`Cslib.Logic.PL.Proposition`) are nested
  (`H_α ⊆ H_β` for all `α > β`).
* `fig1_left_optimal_conjunctive`, `fig1_right_optimal_disjunctive`: concrete intended-domain
  non-vacuity verification of Figure 1 (`fig:example`, densities `8/5` and `7/5`).
-/

public section

namespace Papers.arxiv_2210_10583

section TheoremAlphaMax

variable {V L : Type*} [DecidableEq V]

/-- Helper: given a finite label universe `L`, if `σ = optDensity > 0`, there exists `τ ∈ [0, σ)`
strictly above every strictly suboptimal subgraph density. -/
private lemma exists_gap_tau (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet] [Fintype L]
    (f : InducingFn L) (hpos : 0 < G.optDensity f) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ < G.optDensity f ∧
      ∀ B : Finset L, τ ≤ G.inducedDensity f B → G.IsOptimalLD f B := by
  let sub : Finset (Finset L) :=
    (Finset.univ : Finset (Finset L)).filter (fun B ↦ G.inducedDensity f B < G.optDensity f)
  by_cases hsub : sub.Nonempty
  · obtain ⟨B₁, hB₁_mem, hB₁_max⟩ := Finset.exists_max_image sub (G.inducedDensity f) hsub
    have hB₁_lt : G.inducedDensity f B₁ < G.optDensity f :=
      (Finset.mem_filter.mp hB₁_mem).2
    refine ⟨(G.inducedDensity f B₁ + G.optDensity f) / 2, ?_, ?_, ?_⟩
    · have h0 : 0 ≤ G.inducedDensity f B₁ := edgeDensity_nonneg _
      linarith
    · linarith
    · intro B hB
      rw [G.isOptimalLD_iff_eq_optDensity]
      by_contra hne
      have hlt : G.inducedDensity f B < G.optDensity f :=
        lt_of_le_of_ne (G.inducedDensity_le_optDensity f B) hne
      have hmem : B ∈ sub := Finset.mem_filter.mpr ⟨Finset.mem_univ B, hlt⟩
      have hle : G.inducedDensity f B ≤ G.inducedDensity f B₁ := hB₁_max B hmem
      linarith
  · refine ⟨G.optDensity f / 2, by linarith, by linarith, ?_⟩
    intro B _
    rw [G.isOptimalLD_iff_eq_optDensity]
    by_contra hne
    have hlt : G.inducedDensity f B < G.optDensity f :=
      lt_of_le_of_ne (G.inducedDensity_le_optDensity f B) hne
    exact hsub ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, hlt⟩⟩

/-- **Theorem 6 (`thr:alphamax`, Part 1, `main.tex:583`)**, unconditional:
there exists `τ : ℝ` such that every solution `H_τ` to `LD-α` at `τ` also solves `LD`. -/
theorem EdgeLabeledGraph.exists_tau_isOptimalLD_of_isOptimalLDAlpha
    (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet] [Finite L] (f : InducingFn L) :
    ∃ τ : ℝ, ∀ B : Finset L, G.IsOptimalLDAlpha f τ B → G.IsOptimalLD f B := by
  have instFL : Fintype L := Fintype.ofFinite L
  have hopt_nonneg : 0 ≤ G.optDensity f :=
    le_trans (edgeDensity_nonneg _) (G.inducedDensity_le_optDensity f ∅)
  rcases eq_or_lt_of_le hopt_nonneg with hzero | hpos
  · refine ⟨0, fun B _ ↦ ?_⟩
    rw [G.isOptimalLD_iff_eq_optDensity]
    exact le_antisymm (G.inducedDensity_le_optDensity f B)
      (hzero ▸ edgeDensity_nonneg _)
  · obtain ⟨τ, hτ0, hτlt, hgap⟩ := exists_gap_tau G f hpos
    refine ⟨τ, fun B hB ↦ ?_⟩
    obtain ⟨Bstar, hBstar⟩ := G.exists_isOptimalLD f
    have hBstar_eq : G.inducedDensity f Bstar = G.optDensity f :=
      (G.isOptimalLD_iff_eq_optDensity f Bstar).mp hBstar
    have hBstar_ne : (G.inducedEdges f Bstar).Nonempty :=
      edgeDensity_pos_iff.mp (show 0 < G.inducedDensity f Bstar by linarith)
    have hBstar_alpha : 0 < G.inducedAlphaDensity f Bstar τ := by
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
      rw [edgeAlphaDensity_eq_card_mul_sub hBstar_ne]
      have hv : (0 : ℝ) < ((incidentVertices (G.inducedEdges f Bstar)).card : ℝ) :=
        Nat.cast_pos.mpr (card_incidentVertices_pos hBstar_ne)
      change 0 < _ * (G.inducedDensity f Bstar - τ)
      rw [hBstar_eq]
      exact mul_pos hv (sub_pos.mpr hτlt)
    have hB_alpha : 0 < G.inducedAlphaDensity f B τ :=
      lt_of_lt_of_le hBstar_alpha (hB Bstar)
    have hB_ne : (G.inducedEdges f B).Nonempty := by
      by_contra hemp
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity] at hB_alpha
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, edgeAlphaDensity_empty] at hB_alpha
      exact lt_irrefl 0 hB_alpha
    have hB_gt : τ < G.inducedDensity f B := by
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity] at hB_alpha
      rw [edgeAlphaDensity_eq_card_mul_sub hB_ne] at hB_alpha
      have hv : (0 : ℝ) < ((incidentVertices (G.inducedEdges f B)).card : ℝ) :=
        Nat.cast_pos.mpr (card_incidentVertices_pos hB_ne)
      have hsub_pos : 0 < G.inducedDensity f B - τ := (mul_pos_iff_of_pos_left hv).mp hB_alpha
      linarith
    exact hgap B (le_of_lt hB_gt)

/-- **Theorem 6 (`thr:alphamax`, `main.tex:583`)**, sharp repaired form:
when the empty subgraph is inducible (`∃ B₀, G.inducedEdges f B₀ = ∅`), there exists `τ : ℝ`
such that every `LD-α` maximizer at `τ` solves `LD`, and for every `α > τ`, every `LD-α`
maximizer at `α` either solves `LD` or induces the empty subgraph. -/
theorem EdgeLabeledGraph.exists_tau_alphamax
    (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet] [Finite L] (f : InducingFn L)
    (hempty : ∃ B₀ : Finset L, G.inducedEdges f B₀ = ∅) :
    ∃ τ : ℝ,
      (∀ B : Finset L, G.IsOptimalLDAlpha f τ B → G.IsOptimalLD f B) ∧
      (∀ α : ℝ, τ < α → ∀ B : Finset L, G.IsOptimalLDAlpha f α B →
        G.IsOptimalLD f B ∨ G.inducedEdges f B = ∅) := by
  have instFL : Fintype L := Fintype.ofFinite L
  have hopt_nonneg : 0 ≤ G.optDensity f :=
    le_trans (edgeDensity_nonneg _) (G.inducedDensity_le_optDensity f ∅)
  rcases eq_or_lt_of_le hopt_nonneg with hzero | hpos
  · refine ⟨0, ?_, ?_⟩
    · intro B _
      rw [G.isOptimalLD_iff_eq_optDensity]
      exact le_antisymm (G.inducedDensity_le_optDensity f B) (hzero ▸ edgeDensity_nonneg _)
    · intro α _ B _
      left
      rw [G.isOptimalLD_iff_eq_optDensity]
      exact le_antisymm (G.inducedDensity_le_optDensity f B) (hzero ▸ edgeDensity_nonneg _)
  · obtain ⟨τ, hτ0, hτlt, hgap⟩ := exists_gap_tau G f hpos
    obtain ⟨B₀, hB₀⟩ := hempty
    refine ⟨τ, ?_, ?_⟩
    · intro B hB
      obtain ⟨Bstar, hBstar⟩ := G.exists_isOptimalLD f
      have hBstar_eq : G.inducedDensity f Bstar = G.optDensity f :=
        (G.isOptimalLD_iff_eq_optDensity f Bstar).mp hBstar
      have hBstar_ne : (G.inducedEdges f Bstar).Nonempty :=
        edgeDensity_pos_iff.mp (show 0 < G.inducedDensity f Bstar by linarith)
      have hBstar_alpha : 0 < G.inducedAlphaDensity f Bstar τ := by
        simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
        rw [edgeAlphaDensity_eq_card_mul_sub hBstar_ne]
        have hv : (0 : ℝ) < ((incidentVertices (G.inducedEdges f Bstar)).card : ℝ) :=
          Nat.cast_pos.mpr (card_incidentVertices_pos hBstar_ne)
        change 0 < _ * (G.inducedDensity f Bstar - τ)
        rw [hBstar_eq]
        exact mul_pos hv (sub_pos.mpr hτlt)
      have hB_alpha : 0 < G.inducedAlphaDensity f B τ := lt_of_lt_of_le hBstar_alpha (hB Bstar)
      have hB_ne : (G.inducedEdges f B).Nonempty := by
        by_contra hemp
        simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity] at hB_alpha
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, edgeAlphaDensity_empty] at hB_alpha
        exact lt_irrefl 0 hB_alpha
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity] at hB_alpha
      rw [edgeAlphaDensity_eq_card_mul_sub hB_ne] at hB_alpha
      have hv : (0 : ℝ) < ((incidentVertices (G.inducedEdges f B)).card : ℝ) :=
        Nat.cast_pos.mpr (card_incidentVertices_pos hB_ne)
      have hsub_pos : 0 < G.inducedDensity f B - τ := (mul_pos_iff_of_pos_left hv).mp hB_alpha
      exact hgap B (by linarith)
    · intro α hα B hB
      by_cases hemp : G.inducedEdges f B = ∅
      · exact Or.inr hemp
      · left
        have hB_ne : (G.inducedEdges f B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hB_nonneg : 0 ≤ G.inducedAlphaDensity f B α := by
          have h0 : G.inducedAlphaDensity f B₀ α = 0 := by
            simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity]
            rw [hB₀, edgeAlphaDensity_empty]
          exact h0 ▸ hB B₀
        simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity] at hB_nonneg
        rw [edgeAlphaDensity_eq_card_mul_sub hB_ne] at hB_nonneg
        have hv : (0 : ℝ) < ((incidentVertices (G.inducedEdges f B)).card : ℝ) :=
          Nat.cast_pos.mpr (card_incidentVertices_pos hB_ne)
        have hsub_nonneg : 0 ≤ G.inducedDensity f B - α :=
          (mul_nonneg_iff_of_pos_left hv).mp hB_nonneg
        exact hgap B (by linarith)

/-- Unconditional specialization of Theorem 6 (`thr:alphamax`) to `indOr` (since `B₀ = ∅`
always induces the empty subgraph). -/
theorem EdgeLabeledGraph.exists_tau_alphamax_or
    (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet] [Finite L] [DecidableEq L] :
    ∃ τ : ℝ,
      (∀ B : Finset L, G.IsOptimalLDAlpha indOr τ B → G.IsOptimalLD indOr B) ∧
      (∀ α : ℝ, τ < α → ∀ B : Finset L, G.IsOptimalLDAlpha indOr α B →
        G.IsOptimalLD indOr B ∨ G.inducedEdges indOr B = ∅) :=
  G.exists_tau_alphamax indOr ⟨∅, G.inducedEdges_indOr_empty⟩

/-- Specialization of Theorem 6 (`thr:alphamax`) to `indAnd` when no edge carries every label
in `L` (so `B₀ = Finset.univ` induces the empty subgraph). -/
theorem EdgeLabeledGraph.exists_tau_alphamax_and_of_not_forall_mem
    (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet] [Finite L] [DecidableEq L]
    (hno : ∀ e ∈ G.graph.edgeFinset, ∃ ℓ : L, ℓ ∉ G.lab e) :
    ∃ τ : ℝ,
      (∀ B : Finset L, G.IsOptimalLDAlpha indAnd τ B → G.IsOptimalLD indAnd B) ∧
      (∀ α : ℝ, τ < α → ∀ B : Finset L, G.IsOptimalLDAlpha indAnd α B →
        G.IsOptimalLD indAnd B ∨ G.inducedEdges indAnd B = ∅) := by
  have instFL : Fintype L := Fintype.ofFinite L
  refine G.exists_tau_alphamax indAnd ⟨Finset.univ, ?_⟩
  ext e
  simp only [EdgeLabeledGraph.mem_inducedEdges, indAnd_eq_true_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro he hsub
  obtain ⟨ℓ, hℓ⟩ := hno e he
  exact hℓ (hsub (Finset.mem_univ ℓ))

/-- Concrete `5`-vertex, `2`-label conjunctive graph where edge `{0, 1}` carries both labels
`{0, 1}` and triangle `{2, 3, 4}` carries label `{0}` (so no label subset induces the empty
subgraph). -/
private def counterAlphaMaxGraph : EdgeLabeledGraph (Fin 5) (Fin 2) where
  graph := SimpleGraph.fromEdgeSet
    ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} : Set (Sym2 (Fin 5)))
  lab e := if e = s((0 : Fin 5), 1) then {0, 1} else {0}

private lemma counterAlphaMax_edgeFinset :
    let _ : DecidableRel counterAlphaMaxGraph.graph.Adj := by
      unfold counterAlphaMaxGraph
      infer_instance
    counterAlphaMaxGraph.graph.edgeFinset =
      ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) := by
  decide

private lemma counterAlphaMax_all_sub (B : Finset (Fin 2)) :
    B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 1} := by
  revert B
  decide

/-- **Counterexample to the unguarded second half of Theorem 6 (`thr:alphamax`, `main.tex:583`)**:
on a `5`-vertex, `4`-edge, `2`-label graph where every edge has a nonempty label set under
`indAnd`, no `τ : ℝ` satisfies the second clause of Theorem 6: for every `τ`, taking
`α = max τ 1 + 1 > τ` yields an `LD-α`-optimal label set `{1}` whose induced subgraph is a
single edge (density `1/2`, neither empty nor `LD`-optimal since `∅` has density `4/5`). -/
theorem alphamax_part2_counterexample :
    ∃ (G : EdgeLabeledGraph (Fin 5) (Fin 2)) (_ : Fintype G.graph.edgeSet),
      (∀ e ∈ G.graph.edgeFinset, (G.lab e).Nonempty) ∧
      ∀ τ : ℝ, ∃ α : ℝ, τ < α ∧ ∃ B : Finset (Fin 2),
        G.IsOptimalLDAlpha indAnd α B ∧ ¬ G.IsOptimalLD indAnd B ∧ G.inducedEdges indAnd B ≠ ∅ := by
  let instDec : DecidableRel counterAlphaMaxGraph.graph.Adj := by
    unfold counterAlphaMaxGraph
    infer_instance
  refine ⟨counterAlphaMaxGraph, inferInstance, ?_, ?_⟩
  · intro e he
    rw [counterAlphaMax_edgeFinset] at he
    revert e he
    decide
  · intro τ
    let α : ℝ := max τ 1 + 1
    have hτα : τ < α := by
      dsimp [α]
      linarith [le_max_left τ 1]
    have h1α : 1 < α := by
      dsimp [α]
      linarith [le_max_right τ 1]
    refine ⟨α, hτα, {1}, ?_, ?_, ?_⟩
    · have hE0 : counterAlphaMaxGraph.inducedEdges indAnd ∅ =
          ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) := by
        rw [EdgeLabeledGraph.inducedEdges_indAnd_empty, counterAlphaMax_edgeFinset]
      have hE_zero : counterAlphaMaxGraph.inducedEdges indAnd {0} =
          ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) := by
        decide
      have hE_one : counterAlphaMaxGraph.inducedEdges indAnd {1} =
          ({s((0 : Fin 5), 1)} : Finset (Sym2 (Fin 5))) := by
        decide
      have hE_both : counterAlphaMaxGraph.inducedEdges indAnd {0, 1} =
          ({s((0 : Fin 5), 1)} : Finset (Sym2 (Fin 5))) := by
        decide
      have hc4 : (({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} :
          Finset (Sym2 (Fin 5))).card : ℝ) = 4 := by norm_cast
      have hv5 : ((incidentVertices ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} :
          Finset (Sym2 (Fin 5)))).card : ℝ) = 5 := by norm_cast
      have hc1 : (({s((0 : Fin 5), 1)} : Finset (Sym2 (Fin 5))).card : ℝ) = 1 := by norm_cast
      have hv2 : ((incidentVertices ({s((0 : Fin 5), 1)} :
          Finset (Sym2 (Fin 5)))).card : ℝ) = 2 := by norm_cast
      intro B
      simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub]
      rcases counterAlphaMax_all_sub B with rfl | rfl | rfl | rfl
      · rw [hE0, hE_one, hc4, hv5, hc1, hv2]; linarith
      · rw [hE_zero, hE_one, hc4, hv5, hc1, hv2]; linarith
      · exact le_rfl
      · rw [hE_both, hE_one]
    · intro hopt
      have hle := hopt ∅
      have hE0 : counterAlphaMaxGraph.inducedEdges indAnd ∅ =
          ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) := by
        rw [EdgeLabeledGraph.inducedEdges_indAnd_empty, counterAlphaMax_edgeFinset]
      have hE_one : counterAlphaMaxGraph.inducedEdges indAnd {1} =
          ({s((0 : Fin 5), 1)} : Finset (Sym2 (Fin 5))) := by
        decide
      simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div] at hle
      rw [hE0, hE_one] at hle
      have hc4 : (({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} :
          Finset (Sym2 (Fin 5))).card : ℝ) = 4 := by norm_cast
      have hv5 : ((incidentVertices ({s((0 : Fin 5), 1), s(2, 3), s(3, 4), s(4, 2)} :
          Finset (Sym2 (Fin 5)))).card : ℝ) = 5 := by norm_cast
      have hc1 : (({s((0 : Fin 5), 1)} : Finset (Sym2 (Fin 5))).card : ℝ) = 1 := by norm_cast
      have hv2 : ((incidentVertices ({s((0 : Fin 5), 1)} :
          Finset (Sym2 (Fin 5)))).card : ℝ) = 2 := by norm_cast
      rw [hc4, hv5, hc1, hv2] at hle
      linarith
    · decide

end TheoremAlphaMax

section BooleanFormulaNested

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- **Proposition 1 (`main.tex:783`)**:
if `B_α` optimizes `g(G(·); α)` and `B_β` optimizes `g(G(·); β)` over all Boolean formulas
(`Cslib.Logic.PL.Proposition L`), and `β < α`, then `G(B_α) ⊆ G(B_β)` (both edge-set and
vertex-set inclusion). -/
theorem EdgeLabeledGraph.booleanFormula_alphaDensity_nested
    (G : EdgeLabeledGraph V L) [Fintype G.graph.edgeSet]
    {α β : ℝ} (hβα : β < α)
    {Bα Bβ : Cslib.Logic.PL.Proposition L}
    (hoptα : G.IsOptimalBoolAlpha α Bα)
    (hoptβ : G.IsOptimalBoolAlpha β Bβ) :
    G.boolInducedEdges Bα ⊆ G.boolInducedEdges Bβ ∧
      G.boolInducedVertices Bα ⊆ G.boolInducedVertices Bβ := by
  suffices hedge : G.boolInducedEdges Bα ⊆ G.boolInducedEdges Bβ from
    ⟨hedge, incidentVertices_mono hedge⟩
  by_contra hnsub
  let Eα := G.boolInducedEdges Bα
  let Eβ := G.boolInducedEdges Bβ
  let EX := G.boolInducedEdges (.or Bα Bβ)
  let EY := G.boolInducedEdges (.and Bα Bβ)
  have hEX : EX = Eα ∪ Eβ := G.boolInducedEdges_or Bα Bβ
  have hEY : EY = Eα ∩ Eβ := G.boolInducedEdges_and Bα Bβ
  have hEβ_ssub : Eβ ⊂ EX := by
    rw [hEX]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
    intro heq
    apply hnsub
    intro e he
    change e ∈ Eβ
    rw [heq]
    exact Finset.mem_union_left Eβ he
  have hcardE_lt : Eβ.card < EX.card := Finset.card_lt_card hEβ_ssub
  have hcardE_mod : EX.card + EY.card = Eα.card + Eβ.card := by
    rw [hEX, hEY]
    exact Finset.card_union_add_card_inter Eα Eβ
  have hVβ_sub : incidentVertices Eβ ⊆ incidentVertices EX :=
    incidentVertices_mono hEβ_ssub.subset
  have hcardV_le : (incidentVertices Eβ).card ≤ (incidentVertices EX).card :=
    Finset.card_le_card hVβ_sub
  have hcardV_submod :
      (incidentVertices EX).card + (incidentVertices EY).card ≤
        (incidentVertices Eα).card + (incidentVertices Eβ).card := by
    rw [hEX, hEY]
    exact card_incidentVertices_union_add_inter_le Eα Eβ
  have hgβ : G.boolAlphaDensity (.or Bα Bβ) β ≤ G.boolAlphaDensity Bβ β := hoptβ (.or Bα Bβ)
  have hgα : G.boolAlphaDensity (.and Bα Bβ) α ≤ G.boolAlphaDensity Bα α := hoptα (.and Bα Bβ)
  have hgβ' : (EX.card : ℝ) - β * (incidentVertices EX).card ≤
      (Eβ.card : ℝ) - β * (incidentVertices Eβ).card := hgβ
  have hgα' : (EY.card : ℝ) - α * (incidentVertices EY).card ≤
      (Eα.card : ℝ) - α * (incidentVertices Eα).card := hgα
  have hE_lt_real : (Eβ.card : ℝ) < (EX.card : ℝ) := Nat.cast_lt.mpr hcardE_lt
  have hE_mod_real : (EX.card : ℝ) + (EY.card : ℝ) = (Eα.card : ℝ) + (Eβ.card : ℝ) := by
    exact_mod_cast hcardE_mod
  have hV_le_real : ((incidentVertices Eβ).card : ℝ) ≤ ((incidentVertices EX).card : ℝ) :=
    Nat.cast_le.mpr hcardV_le
  have hV_submod_real :
      ((incidentVertices EX).card : ℝ) + ((incidentVertices EY).card : ℝ) ≤
        ((incidentVertices Eα).card : ℝ) + ((incidentVertices Eβ).card : ℝ) := by
    exact_mod_cast hcardV_submod
  by_cases hβ0 : β ≤ 0
  · have hmul : β * ((incidentVertices EX).card : ℝ) ≤ β * ((incidentVertices Eβ).card : ℝ) :=
      mul_le_mul_of_nonpos_left hV_le_real hβ0
    linarith
  · push Not at hβ0
    have hα0 : 0 < α := lt_trans hβ0 hβα
    rcases eq_or_lt_of_le hV_le_real with hVeq | hVlt
    · rw [hVeq] at hgβ'
      linarith
    · have h1 : 0 < (α - β) *
          (((incidentVertices EX).card : ℝ) - ((incidentVertices Eβ).card : ℝ)) :=
        mul_pos (sub_pos.mpr hβα) (sub_pos.mpr hVlt)
      have h2 : α * (((incidentVertices EX).card : ℝ) - ((incidentVertices Eβ).card : ℝ)) ≤
          α * (((incidentVertices Eα).card : ℝ) - ((incidentVertices EY).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hα0)
        linarith
      linarith

end BooleanFormulaNested

section NonNestednessAndExamples

/-- Figure 2 (right, `fig:counter`, `main.tex:721-776`): `K_6` on `{0..5}` with labels `{0, 1}`,
edge `{0, 6}` with label `{0}`, and triangle `{3, 7, 8}` with label `{1}`. -/
private def fig2RightGraph : EdgeLabeledGraph (Fin 9) (Fin 2) where
  graph :=
    { Adj u v := u ≠ v ∧
        ((u.val < 6 ∧ v.val < 6) ∨
         (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) ∨
         ((u = 3 ∨ u = 7 ∨ u = 8) ∧ (v = 3 ∨ v = 7 ∨ v = 8)))
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hne, h1 | h2 | h3 | h4⟩
        · exact ⟨hne.symm, Or.inl ⟨h1.2, h1.1⟩⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h2.2, h2.1⟩))⟩
        · exact ⟨hne.symm, Or.inr (Or.inl ⟨h3.2, h3.1⟩)⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr ⟨h4.2, h4.1⟩))⟩⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  lab e :=
    if e = s((0 : Fin 9), 6) then {0}
    else if e = s(3, 7) ∨ e = s(7, 8) ∨ e = s(8, 3) then {1}
    else {0, 1}

/-- **Figure 2 right (`fig:counter`, `main.tex:775-776`)**:
optimal `α`-dense disjunctive (`indOr`) subgraphs are not nested: at `α = 9/4 > 7/4 = β`,
`{0}` uniquely solves `LD-α` at `9/4`, `{1}` uniquely solves `LD-α` at `7/4`, and
`E({0}) ⊈ E({1})`. -/
theorem alphaDensity_not_nested_or :
    ∃ (G : EdgeLabeledGraph (Fin 9) (Fin 2)) (_ : Fintype G.graph.edgeSet)
      (Bα Bβ : Finset (Fin 2)),
      (7 / 4 : ℝ) < (9 / 4 : ℝ) ∧
      G.IsOptimalLDAlpha indOr (9 / 4) Bα ∧
      G.IsOptimalLDAlpha indOr (7 / 4) Bβ ∧
      ¬ (G.inducedEdges indOr Bα ⊆ G.inducedEdges indOr Bβ) := by
  let instDec : DecidableRel fig2RightGraph.graph.Adj := by
    unfold fig2RightGraph
    infer_instance
  refine ⟨fig2RightGraph, inferInstance, {0}, {1}, by norm_num, ?_, ?_, ?_⟩
  · have hc0 : (fig2RightGraph.inducedEdges indOr ∅).card = 0 := by decide
    have hv0 : (incidentVertices (fig2RightGraph.inducedEdges indOr ∅)).card = 0 := by decide
    have hc1 : (fig2RightGraph.inducedEdges indOr {0}).card = 16 := by decide
    have hv1 : (incidentVertices (fig2RightGraph.inducedEdges indOr {0})).card = 7 := by decide
    have hc2 : (fig2RightGraph.inducedEdges indOr {1}).card = 18 := by decide
    have hv2 : (incidentVertices (fig2RightGraph.inducedEdges indOr {1})).card = 8 := by decide
    have hc12 : (fig2RightGraph.inducedEdges indOr {0, 1}).card = 19 := by decide
    have hv12 : (incidentVertices (fig2RightGraph.inducedEdges indOr {0, 1})).card = 9 := by decide
    intro B
    simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub]
    rcases counterAlphaMax_all_sub B with rfl | rfl | rfl | rfl
    · rw [hc0, hv0, hc1, hv1]; norm_num
    · exact le_rfl
    · rw [hc2, hv2, hc1, hv1]; norm_num
    · rw [hc12, hv12, hc1, hv1]; norm_num
  · have hc0 : (fig2RightGraph.inducedEdges indOr ∅).card = 0 := by decide
    have hv0 : (incidentVertices (fig2RightGraph.inducedEdges indOr ∅)).card = 0 := by decide
    have hc1 : (fig2RightGraph.inducedEdges indOr {0}).card = 16 := by decide
    have hv1 : (incidentVertices (fig2RightGraph.inducedEdges indOr {0})).card = 7 := by decide
    have hc2 : (fig2RightGraph.inducedEdges indOr {1}).card = 18 := by decide
    have hv2 : (incidentVertices (fig2RightGraph.inducedEdges indOr {1})).card = 8 := by decide
    have hc12 : (fig2RightGraph.inducedEdges indOr {0, 1}).card = 19 := by decide
    have hv12 : (incidentVertices (fig2RightGraph.inducedEdges indOr {0, 1})).card = 9 := by decide
    intro B
    simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub]
    rcases counterAlphaMax_all_sub B with rfl | rfl | rfl | rfl
    · rw [hc0, hv0, hc2, hv2]; norm_num
    · rw [hc1, hv1, hc2, hv2]; norm_num
    · exact le_rfl
    · rw [hc12, hv12, hc2, hv2]; norm_num
  · decide

/-- Concrete `17`-vertex, `2`-label conjunctive non-nestedness graph:
`K_4` on `{0..3}` with label `{0}` (`4` vertices, `6` edges), a `5`-vertex `7`-edge graph on
`{4..8}` with label `{1}`, and `4` disjoint unlabeled edges `{9,10}, {11,12}, {13,14}, {15,16}`. -/
private def nonNestedAndGraph : EdgeLabeledGraph (Fin 17) (Fin 2) where
  graph :=
    { Adj u v := u ≠ v ∧
        ((u.val < 4 ∧ v.val < 4) ∨
         (4 ≤ u.val ∧ u.val < 9 ∧ 4 ≤ v.val ∧ v.val < 9 ∧
           ¬ ((u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
              (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨
              (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6))) ∨
         (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 9) ∨
         (u = 11 ∧ v = 12) ∨ (u = 12 ∧ v = 11) ∨
         (u = 13 ∧ v = 14) ∨ (u = 14 ∧ v = 13) ∨
         (u = 15 ∧ v = 16) ∨ (u = 16 ∧ v = 15))
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hne, h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10⟩
        · exact ⟨hne.symm, Or.inl ⟨h1.2, h1.1⟩⟩
        · refine ⟨hne.symm, Or.inr (Or.inl ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, ?_⟩)⟩
          tauto
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.2, h3.1⟩)))⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.2, h5.1⟩)))))⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.2, h6.1⟩))))⟩
        · exact ⟨hne.symm,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7.2, h7.1⟩)))))))⟩
        · exact ⟨hne.symm,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8.2, h8.1⟩))))))⟩
        · exact ⟨hne.symm,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨h9.2, h9.1⟩))))))))⟩
        · exact ⟨hne.symm,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨h10.2, h10.1⟩))))))))⟩⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  lab e :=
    if ∀ v ∈ e, v.val < 4 then {0}
    else if ∀ v ∈ e, 4 ≤ v.val ∧ v.val < 9 then {1}
    else ∅

/-- **Non-nestedness for conjunctive `LD-α`** (corresponding to Figure 2 left, `fig:counter`):
even when `B = ∅` is permitted, optimal `α`-dense conjunctive (`indAnd`) subgraphs are not
nested: at `α = 5/4 > 7/8 = β`, `{0}` uniquely solves `LD-α` at `5/4`, `{1}` uniquely solves
`LD-α` at `7/8`, and `E({0}) ⊈ E({1})`. -/
theorem alphaDensity_not_nested_and :
    ∃ (G : EdgeLabeledGraph (Fin 17) (Fin 2)) (_ : Fintype G.graph.edgeSet)
      (Bα Bβ : Finset (Fin 2)),
      (7 / 8 : ℝ) < (5 / 4 : ℝ) ∧
      G.IsOptimalLDAlpha indAnd (5 / 4) Bα ∧
      G.IsOptimalLDAlpha indAnd (7 / 8) Bβ ∧
      ¬ (G.inducedEdges indAnd Bα ⊆ G.inducedEdges indAnd Bβ) := by
  let instDec : DecidableRel nonNestedAndGraph.graph.Adj := by
    unfold nonNestedAndGraph
    infer_instance
  refine ⟨nonNestedAndGraph, inferInstance, {0}, {1}, by norm_num, ?_, ?_, ?_⟩
  · have hc0 : (nonNestedAndGraph.inducedEdges indAnd ∅).card = 17 := by decide
    have hv0 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd ∅)).card = 17 := by
      decide
    have hc1 : (nonNestedAndGraph.inducedEdges indAnd {0}).card = 6 := by decide
    have hv1 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd {0})).card = 4 := by decide
    have hc2 : (nonNestedAndGraph.inducedEdges indAnd {1}).card = 7 := by decide
    have hv2 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd {1})).card = 5 := by decide
    have hc12 : (nonNestedAndGraph.inducedEdges indAnd {0, 1}).card = 0 := by decide
    have hv12 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd {0, 1})).card = 0 := by
      decide
    intro B
    simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub]
    rcases counterAlphaMax_all_sub B with rfl | rfl | rfl | rfl
    · rw [hc0, hv0, hc1, hv1]; norm_num
    · exact le_rfl
    · rw [hc2, hv2, hc1, hv1]; norm_num
    · rw [hc12, hv12, hc1, hv1]; norm_num
  · have hc0 : (nonNestedAndGraph.inducedEdges indAnd ∅).card = 17 := by decide
    have hv0 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd ∅)).card = 17 := by
      decide
    have hc1 : (nonNestedAndGraph.inducedEdges indAnd {0}).card = 6 := by decide
    have hv1 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd {0})).card = 4 := by decide
    have hc2 : (nonNestedAndGraph.inducedEdges indAnd {1}).card = 7 := by decide
    have hv2 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd {1})).card = 5 := by decide
    have hc12 : (nonNestedAndGraph.inducedEdges indAnd {0, 1}).card = 0 := by decide
    have hv12 : (incidentVertices (nonNestedAndGraph.inducedEdges indAnd {0, 1})).card = 0 := by
      decide
    intro B
    simp only [EdgeLabeledGraph.inducedAlphaDensity_eq_edgeAlphaDensity, edgeAlphaDensity_eq_sub]
    rcases counterAlphaMax_all_sub B with rfl | rfl | rfl | rfl
    · rw [hc0, hv0, hc2, hv2]; norm_num
    · rw [hc1, hv1, hc2, hv2]; norm_num
    · exact le_rfl
    · rw [hc12, hv12, hc2, hv2]; norm_num
  · decide

/-- Figure 1 (left, `fig:example`, `main.tex:143-193`): a `5`-vertex, `8`-edge core labeled
`{0, 1}` (density `8/5 = 1.6`), plus edge `{0, 5}` labeled `{0}` and triangle `{2, 6, 7}`
labeled `{1}`. -/
private def fig1LeftGraph : EdgeLabeledGraph (Fin 8) (Fin 2) where
  graph :=
    { Adj u v := u ≠ v ∧
        ((u.val < 4 ∧ v.val < 4) ∨
         (u = 4 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 4) ∨
         (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨
         ((u = 2 ∨ u = 6 ∨ u = 7) ∧ (v = 2 ∨ v = 6 ∨ v = 7)))
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hne, h1 | h2 | h3 | h4 | h5 | h6⟩
        · exact ⟨hne.symm, Or.inl ⟨h1.2, h1.1⟩⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h2.2, h2.1⟩))⟩
        · exact ⟨hne.symm, Or.inr (Or.inl ⟨h3.2, h3.1⟩)⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))))⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.2, h5.1⟩)))⟩
        · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h6.2, h6.1⟩))))⟩⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  lab e :=
    if e = s((0 : Fin 8), 5) then {0}
    else if e = s(2, 6) ∨ e = s(6, 7) ∨ e = s(7, 2) then {1}
    else {0, 1}

/-- Concrete intended-domain non-vacuity witness matching Figure 1 (left, `fig:example`):
`{0, 1}` solves `LDand` with density `8 / 5 = 1.6`, strictly exceeding `{0}` (`9/6`), `{1}`
(`11/7`), and `∅` (`12/8`). -/
theorem fig1_left_optimal_conjunctive :
    ∃ (G : EdgeLabeledGraph (Fin 8) (Fin 2)) (_ : Fintype G.graph.edgeSet),
      G.IsOptimalLD indAnd {0, 1} ∧ G.inducedDensity indAnd {0, 1} = 8 / 5 := by
  let instDec : DecidableRel fig1LeftGraph.graph.Adj := by
    unfold fig1LeftGraph
    infer_instance
  have hc0 : (fig1LeftGraph.inducedEdges indAnd ∅).card = 12 := by decide
  have hv0 : (incidentVertices (fig1LeftGraph.inducedEdges indAnd ∅)).card = 8 := by decide
  have hc1 : (fig1LeftGraph.inducedEdges indAnd {0}).card = 9 := by decide
  have hv1 : (incidentVertices (fig1LeftGraph.inducedEdges indAnd {0})).card = 6 := by decide
  have hc2 : (fig1LeftGraph.inducedEdges indAnd {1}).card = 11 := by decide
  have hv2 : (incidentVertices (fig1LeftGraph.inducedEdges indAnd {1})).card = 7 := by decide
  have hc12 : (fig1LeftGraph.inducedEdges indAnd {0, 1}).card = 8 := by decide
  have hv12 : (incidentVertices (fig1LeftGraph.inducedEdges indAnd {0, 1})).card = 5 := by decide
  refine ⟨fig1LeftGraph, inferInstance, ?_, ?_⟩
  · intro B
    simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div]
    rcases counterAlphaMax_all_sub B with rfl | rfl | rfl | rfl
    · rw [hc0, hv0, hc12, hv12]; norm_num
    · rw [hc1, hv1, hc12, hv12]; norm_num
    · rw [hc2, hv2, hc12, hv12]; norm_num
    · exact le_rfl
  · simp only [EdgeLabeledGraph.inducedDensity_eq_edgeDensity, edgeDensity_eq_div]
    rw [hc12, hv12]
    norm_num

end NonNestednessAndExamples

end Papers.arxiv_2210_10583
