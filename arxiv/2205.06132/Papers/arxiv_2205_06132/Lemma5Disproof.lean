module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06132.PaperGadgets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Public Disproofs of Lemma 5 (`lem:generality`) under Variable Prices

This module provides two unconditional, axiom-free counterexamples refuting Lemma 5
(`lem:generality`, `main.tex:888-891`) of Batziou, Bichler, and Fichtl, *Assignment Markets with
Budget Constraints* (`arXiv:2205.06132`), when evaluated under variable assignment-market prices
(Definition 1):

1. `disproof_generality_edgeGadget`: on Table 1's standalone edge gadget `G'_e` (for any `m = |E|`),
   the solid assignment `μ₁` (`β ↦ η`, `γ ↦ α^{u'}`, `δ ↦ α^u`) achieves maximum social welfare
   `6m² + 27` and is core-stable at variable prices `p = (6, 8, 7)`, yet fails core-stability
   at budget-equal prices `p = (9, 9, 7)` because `(β, α^{u'})` is a blocking pair.
2. `disproof_generality_K4`: on the full Section 5.2 reduced market for the cubic graph `K_4`
   (`|V| = 4`, `|E| = 6`, independence number `α(K_4) = 1`), every fixed-budget stable assignment
   has social welfare at most `1611`, whereas a variable-price core outcome attains social welfare
   `1614 > 1611`. Consequently, no welfare-maximizing core outcome on `K_4` is fixed-budget stable.

The sharp repair of Lemma 5 (the Rigid-Budget Equivalence Lemma) is proved in `RigidBudget.lean`
and establishes Theorem 3 (`thm:mbsbm-compl`) unconditionally in `Complexity.lean`.

## Main definitions

* `Papers.arxiv_2205_06132.k4Graph`: the cubic complete graph `K_4` on `Fin 4`.

## Main results

* `Papers.arxiv_2205_06132.disproof_generality_edgeGadget`: counterexample to Lemma 5 on the
  edge gadget `G'_e` (`main.tex:832-846, 888-891`).
* `Papers.arxiv_2205_06132.disproof_generality_K4`: counterexample to Lemma 5 on the full
  reduced market for `K_4` (`main.tex:888-891, 1569-1632`).
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

private theorem sum_vertexBuyer' (f : VertexBuyer → ℤ) :
    ∑ x : VertexBuyer, f x = f .eps + f .zeta + f .theta := by
  change Finset.sum ({VertexBuyer.eps, .zeta, .theta} : Finset VertexBuyer) f = _
  simp [add_assoc]

private theorem sum_edgeBuyer' (f : EdgeBuyer → ℤ) :
    ∑ x : EdgeBuyer, f x = f .beta + f .gamma + f .delta := by
  change Finset.sum ({EdgeBuyer.beta, .gamma, .delta} : Finset EdgeBuyer) f = _
  simp [add_assoc]

/-- **Disproof of Lemma 5 on Table 1's edge gadget (`lem:generality`, `main.tex:888-891`)**:
for every `m = |E|`, the solid assignment `μ₁` (`β ↦ η, γ ↦ α^{u'}, δ ↦ α^u`) of
`paperEdgeGadgetMarket m` achieves maximum social welfare `6m² + 27` and is core-stable at
variable prices `pVar = (6, 8, 7)`, yet fails core-stability when buyers pay their budgets
`pBud = (9, 9, 7)`, because `(β, α^{u'})` is a blocking pair. -/
theorem disproof_generality_edgeGadget (m : ℕ) :
    let M := paperEdgeGadgetMarket m
    let μ₁ : EdgeBuyer → Option EdgeSeller := fun
      | .beta => some .eta
      | .gamma => some .alphaV
      | .delta => some .alphaU
    let pVar : Option EdgeSeller → ℝ := fun
      | none => 0
      | some .alphaU => 6
      | some .eta => 8
      | some .alphaV => 7
    let pBud : Option EdgeSeller → ℝ := fun
      | none => 0
      | some .alphaU => 9
      | some .eta => 9
      | some .alphaV => 7
    M.IsCoreOutcome μ₁ pVar ∧
    M.socialWelfare μ₁ = 6 * (m : ℤ) ^ 2 + 27 ∧
    M.IsBlockingPair μ₁ pBud .beta (some .alphaV) ∧
    ¬ M.IsCoreOutcome μ₁ pBud := by
  intro M μ₁ pVar pBud
  have hCoreVar : M.IsCoreOutcome μ₁ pVar := by
    refine ⟨⟨?_, ⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro b₁ b₂ s h1 h2
      have h12 : μ₁ b₁ = μ₁ b₂ := h1.trans h2.symm
      cases b₁ <;> cases b₂ <;> simp [μ₁] at h12 ⊢
    · intro s; cases s <;> norm_num [M, paperEdgeGadgetMarket_reserve, pVar]
    · intro b; cases b <;> norm_num [M, paperEdgeGadgetMarket_budget, μ₁, pVar]
    · intro s hunm
      cases s
      · exact False.elim (hunm .delta rfl)
      · exact False.elim (hunm .beta rfl)
      · exact False.elim (hunm .gamma rfl)
    · intro b j ⟨hutil, hlt⟩
      have haff : pVar (μ₁ b) ≤ M.budget b := by
        cases b <;> norm_num [M, paperEdgeGadgetMarket_budget, μ₁, pVar]
      rw [M.utility_lt_utility_iff_of_le haff (le_of_lt hlt)] at hutil
      cases b <;> rcases j with _ | s
      · simp [M, paperEdgeGadgetMarket_val, paperEdgeGadgetVal_beta, μ₁, pVar] at hutil; nlinarith
      · cases s <;> simp [M, paperEdgeGadgetMarket_val, paperEdgeGadgetMarket_budget,
          paperEdgeGadgetVal_beta, μ₁, pVar] at hutil hlt <;> nlinarith
      · simp [M, paperEdgeGadgetMarket_val, paperEdgeGadgetVal_gamma, μ₁, pVar] at hutil; nlinarith
      · cases s <;> simp [M, paperEdgeGadgetMarket_val, paperEdgeGadgetMarket_budget,
          paperEdgeGadgetVal_gamma, μ₁, pVar] at hutil hlt <;> nlinarith
      · simp [M, paperEdgeGadgetMarket_val, paperEdgeGadgetVal_delta, μ₁, pVar] at hutil; nlinarith
      · cases s <;> simp [M, paperEdgeGadgetMarket_val, paperEdgeGadgetMarket_budget,
          paperEdgeGadgetVal_delta, μ₁, pVar] at hutil hlt <;> nlinarith
  have hW : M.socialWelfare μ₁ = 6 * (m : ℤ) ^ 2 + 27 := by
    rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve, sum_edgeBuyer', sum_edgeBuyer']
    simp only [M, paperEdgeGadgetMarket_val, paperEdgeGadgetMarket_reserve,
      paperEdgeGadgetVal_beta, paperEdgeGadgetVal_gamma, paperEdgeGadgetVal_delta, μ₁,
      AssignmentMarket.itemVal_some, AssignmentMarket.itemReserve_some]
    push_cast; ring
  have hBlk : M.IsBlockingPair μ₁ pBud .beta (some .alphaV) := by
    refine ⟨?_, by norm_num [M, paperEdgeGadgetMarket_budget, pBud]⟩
    rw [M.utility_lt_utility_iff_of_le (by norm_num [M, paperEdgeGadgetMarket_budget, μ₁, pBud])
      (by norm_num [M, paperEdgeGadgetMarket_budget, pBud])]
    simp only [M, paperEdgeGadgetMarket_val, paperEdgeGadgetVal_beta, μ₁, pBud,
      AssignmentMarket.itemVal_some]
    push_cast; linarith
  exact ⟨hCoreVar, hW, hBlk, fun hc => hc.no_blocking .beta (some .alphaV) hBlk⟩

/-- The complete graph `K_4` on `Fin 4`, a cubic graph with `|V| = 4`, `|E| = 6`, and
independence number `α(K_4) = 1`. -/
abbrev k4Graph : SimpleGraph (Fin 4) := ⊤

theorem k4Graph_isRegularOfDegree_three : k4Graph.IsRegularOfDegree 3 := by
  intro v
  rw [SimpleGraph.degree]
  have h : k4Graph.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem k4Graph_card_edgeSet : Fintype.card k4Graph.edgeSet = 6 := by
  have h := card_edgeSet_of_regular k4Graph k4Graph_isRegularOfDegree_three
  simp only [Fintype.card_fin] at h
  omega

/-- **Disproof of Lemma 5 on the full Section 5.2 reduced market for `K_4` (`lem:generality`,
`main.tex:888-891`)**: on the cubic graph `K_4` (`α(K_4) = 1`),
1. every fixed-budget stable assignment of `paperReducedMarket K_4` has social welfare at most
   `1611`;
2. there exists a variable-price core outcome `(μ*, p*)` of `paperReducedMarket K_4` achieving
   social welfare `1614 > 1611` (all 4 vertex gadgets in solid matching at `p = (2, 8, 3)` and all
   6 edge gadgets in dashed matching at `p = (7, 9, 9)`);
3. consequently, no welfare-maximizing core outcome of `paperReducedMarket K_4` is fixed-budget
   stable, so restricting prices to buyers' budgets fails to reach any welfare-maximizing core
   outcome on `K_4`. -/
theorem disproof_generality_K4 :
    let M := paperReducedMarket k4Graph
    (∀ μ, M.IsFixedBudgetStable μ → M.socialWelfare μ ≤ 1611) ∧
    (∃ μ p, M.IsCoreOutcome μ p ∧ M.socialWelfare μ = 1614) ∧
    (∀ μ p, M.IsWelfareMaxCoreOutcome μ p → ¬ M.IsFixedBudgetStable μ) := by
  classical
  intro M
  have hcardE : Fintype.card k4Graph.edgeSet = 6 := k4Graph_card_edgeSet
  have hcardV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hFB_le : ∀ μ, M.IsFixedBudgetStable μ → M.socialWelfare μ ≤ 1611 := by
    intro μ hst
    by_contra hgt
    push Not at hgt
    have hge : (Fintype.card (Fin 4) : ℤ) * (3 * (Fintype.card (Fin 4) : ℤ) + 26) + (2 : ℕ) +
        (Fintype.card k4Graph.edgeSet : ℤ) *
          (6 * (Fintype.card k4Graph.edgeSet : ℤ) ^ 2 + 27) ≤ M.socialWelfare μ := by
      rw [hcardV, hcardE]
      omega
    obtain ⟨I, hIndep, hcard2⟩ :=
      (paperFixedBudget_reduction_iff k4Graph k4Graph_isRegularOfDegree_three 2).mpr ⟨μ, hst, hge⟩
    have hsub : I.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      exact hIndep ha hb hne hne
    omega
  let μ₀ : PaperBuyer k4Graph → Option (PaperSeller k4Graph) := fun b =>
    match b with
    | .inl (u, .eps) => some (.inl (u, .xi))
    | .inl (u, .zeta) => some (.inl (u, .kappa))
    | .inl (u, .theta) => some (.inl (u, .lam))
    | .inr (e, .beta) => some (.inr (e, .alphaV))
    | .inr (e, .gamma) => some (.inr (e, .alphaU))
    | .inr (e, .delta) => some (.inr (e, .eta))
  let p₀ : Option (PaperSeller k4Graph) → ℝ := fun s =>
    match s with
    | none => 0
    | some (.inl (_, .kappa)) => 2
    | some (.inl (_, .lam)) => 8
    | some (.inl (_, .xi)) => 3
    | some (.inr (_, .alphaU)) => 7
    | some (.inr (_, .eta)) => 9
    | some (.inr (_, .alphaV)) => 9
  have hAssign₀ : AssignmentMarket.IsAssignment μ₀ := by
    intro b₁ b₂ s h1 h2
    have h12 : μ₀ b₁ = μ₀ b₂ := h1.trans h2.symm
    rcases b₁ with ⟨u₁, vb₁⟩ | ⟨e₁, eb₁⟩ <;> rcases b₂ with ⟨u₂, vb₂⟩ | ⟨e₂, eb₂⟩
    · cases vb₁ <;> cases vb₂ <;> dsimp only [μ₀] at h12 <;> cases h12 <;> rfl
    · cases vb₁ <;> cases eb₂ <;> cases h12
    · cases eb₁ <;> cases vb₂ <;> cases h12
    · cases eb₁ <;> cases eb₂ <;> dsimp only [μ₀] at h12 <;> cases h12 <;> rfl
  have hCore₀ : M.IsCoreOutcome μ₀ p₀ := by
    refine ⟨⟨hAssign₀, ⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro s
      rcases s with ⟨u, vs⟩ | ⟨e, es⟩
      · rw [paperReducedMarket_reserve_inl]; cases vs <;> norm_num [p₀]
      · rw [paperReducedMarket_reserve_inr]; cases es <;> norm_num [p₀]
    · intro b
      rcases b with ⟨u, vb⟩ | ⟨e, eb⟩
      · rw [paperReducedMarket_budget_inl]; cases vb <;> norm_num [μ₀, p₀]
      · rw [paperReducedMarket_budget_inr]; cases eb <;> norm_num [μ₀, p₀]
    · intro s hunm
      rcases s with ⟨u, vs⟩ | ⟨e, es⟩
      · cases vs
        · exact False.elim (hunm (.inl (u, .zeta)) rfl)
        · exact False.elim (hunm (.inl (u, .theta)) rfl)
        · exact False.elim (hunm (.inl (u, .eps)) rfl)
      · cases es
        · exact False.elim (hunm (.inr (e, .gamma)) rfl)
        · exact False.elim (hunm (.inr (e, .delta)) rfl)
        · exact False.elim (hunm (.inr (e, .beta)) rfl)
    · intro b j ⟨hutil, hlt⟩
      have haff : p₀ (μ₀ b) ≤ M.budget b := by
        rcases b with ⟨u, vb⟩ | ⟨e, eb⟩
        · rw [paperReducedMarket_budget_inl]; cases vb <;> norm_num [μ₀, p₀]
        · rw [paperReducedMarket_budget_inr]; cases eb <;> norm_num [μ₀, p₀]
      rw [M.utility_lt_utility_iff_of_le haff (le_of_lt hlt)] at hutil
      -- Compute the exact assigned utility `val b (μ₀ b) - p₀ (μ₀ b)`.
      have hdiag : (M.itemVal b (μ₀ b) : ℝ) - p₀ (μ₀ b) =
          match b with
          | .inl (_, .eps) => 14
          | .inl (_, .zeta) => 11
          | .inl (_, .theta) => 11
          | .inr (_, .beta) => 74
          | .inr (_, .gamma) => 77
          | .inr (_, .delta) => 81 := by
        rcases b with ⟨u, vb⟩ | ⟨e, eb⟩
        · have hd := paperReducedMarket_val_diag k4Graph u ⟨s(0, 1), by decide⟩
          rw [hcardV] at hd
          cases vb
          · simp only [μ₀, p₀, AssignmentMarket.itemVal_some, M, hd.1]; norm_num
          · simp only [μ₀, p₀, AssignmentMarket.itemVal_some, M, hd.2.1]; norm_num
          · simp only [μ₀, p₀, AssignmentMarket.itemVal_some, M, hd.2.2.1]; norm_num
        · have hd := paperReducedMarket_val_diag k4Graph 0 e
          rw [hcardE] at hd
          cases eb
          · simp only [μ₀, p₀, AssignmentMarket.itemVal_some, M, hd.2.2.2.1]; norm_num
          · simp only [μ₀, p₀, AssignmentMarket.itemVal_some, M, hd.2.2.2.2.1]; norm_num
          · simp only [μ₀, p₀, AssignmentMarket.itemVal_some, M, hd.2.2.2.2.2]; norm_num
      rw [hdiag] at hutil
      cases j with
      | none =>
        simp only [AssignmentMarket.itemVal_none, Nat.cast_zero, p₀, sub_self] at hutil
        rcases b with ⟨u, vb⟩ | ⟨e, eb⟩
        · cases vb <;> norm_num at hutil
        · cases eb <;> norm_num at hutil
      | some s =>
        have hle := paperReducedMarket_val_le k4Graph b s
        rw [hcardV, hcardE] at hle
        simp only [AssignmentMarket.itemVal_some] at hutil
        rcases b with ⟨u, vb⟩ | ⟨e, eb⟩ <;> rcases s with ⟨u', vs⟩ | ⟨e', es⟩
        · rw [paperReducedMarket_budget_inl] at hlt
          cases vb <;> cases vs <;> dsimp only [p₀] at hutil hlt <;> dsimp only at hle <;>
            (have hleR : (M.val _ _ : ℝ) ≤ _ := Nat.cast_le.mpr hle;
              push_cast at hleR hlt; linarith)
        · rw [paperReducedMarket_budget_inl] at hlt
          cases vb <;> cases es <;> dsimp only [p₀] at hutil hlt <;> dsimp only at hle <;>
            (have hleR : (M.val _ _ : ℝ) ≤ _ := Nat.cast_le.mpr hle;
              push_cast at hleR hlt; linarith)
        · rw [paperReducedMarket_budget_inr] at hlt
          cases eb <;> cases vs <;> dsimp only [p₀] at hutil hlt <;> dsimp only at hle <;>
            (have hleR : (M.val _ _ : ℝ) ≤ _ := Nat.cast_le.mpr hle;
              push_cast at hleR hlt; linarith)
        · rw [paperReducedMarket_budget_inr] at hlt
          cases eb <;> cases es <;>
            dsimp only [p₀] at hutil hlt <;>
            simp only [paperEdgeGadgetVal_beta, paperEdgeGadgetVal_gamma,
              paperEdgeGadgetVal_delta] at hle <;>
            (have hleR : (M.val _ _ : ℝ) ≤ _ := Nat.cast_le.mpr hle;
              push_cast at hleR hlt; linarith)
  have hW₀ : M.socialWelfare μ₀ = 1614 := by
    rw [AssignmentMarket.socialWelfare_eq_sum_val_sub_sum_reserve, ← Finset.sum_sub_distrib]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hV : ∑ u : Fin 4, ∑ vb : VertexBuyer,
        ((M.itemVal (.inl (u, vb)) (μ₀ (.inl (u, vb))) : ℤ) -
          (M.itemReserve (μ₀ (.inl (u, vb))) : ℤ)) = 156 := by
      have hpt : ∀ u : Fin 4, ∑ vb : VertexBuyer,
          ((M.itemVal (.inl (u, vb)) (μ₀ (.inl (u, vb))) : ℤ) -
            (M.itemReserve (μ₀ (.inl (u, vb))) : ℤ)) = 39 := by
        intro u
        rw [sum_vertexBuyer']
        have hd := paperReducedMarket_val_diag k4Graph u ⟨s(0, 1), by decide⟩
        rw [hcardV] at hd
        simp only [μ₀, AssignmentMarket.itemVal_some, AssignmentMarket.itemReserve_some, M,
          hd.1, hd.2.1, hd.2.2.1, paperReducedMarket_reserve_inl]
        norm_num
      simp_rw [hpt]
      simp [hcardV]
    have hE : ∑ e : k4Graph.edgeSet, ∑ eb : EdgeBuyer,
        ((M.itemVal (.inr (e, eb)) (μ₀ (.inr (e, eb))) : ℤ) -
          (M.itemReserve (μ₀ (.inr (e, eb))) : ℤ)) = 1458 := by
      have hpt : ∀ e : k4Graph.edgeSet, ∑ eb : EdgeBuyer,
          ((M.itemVal (.inr (e, eb)) (μ₀ (.inr (e, eb))) : ℤ) -
            (M.itemReserve (μ₀ (.inr (e, eb))) : ℤ)) = 243 := by
        intro e
        rw [sum_edgeBuyer']
        have hd := paperReducedMarket_val_diag k4Graph 0 e
        rw [hcardE] at hd
        simp only [μ₀, AssignmentMarket.itemVal_some, AssignmentMarket.itemReserve_some, M,
          hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, paperReducedMarket_reserve_inr]
        norm_num
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, hcardE]
      norm_num
    rw [hV, hE]
    norm_num
  refine ⟨hFB_le, ⟨μ₀, p₀, hCore₀, hW₀⟩, fun μ p hwmax hfb => ?_⟩
  have h1 := hwmax.2 μ₀ p₀ hCore₀
  have h2 := hFB_le μ hfb
  omega

end Papers.arxiv_2205_06132
