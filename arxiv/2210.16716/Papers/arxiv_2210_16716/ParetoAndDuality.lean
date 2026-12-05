module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.DualAnalysis
public import Papers.arxiv_2210_16716.DualSubspace
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.PrimalSolution
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices

import Mathlib.Topology.Instances.Matrix

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716 (v1), https://arxiv.org/abs/2210.16716. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Edge Attainment, Direct `(P1)` Reconstruction, Remark 1, and Pareto Boundary

Formalizes compactness and Weierstrass attainment along the three Pareto tradeoff edges, direct
`p1Feasible` / `p1OptVal` attainment and Proposition 2 reconstruction, constructive Remark 1
full-rank optimality and uniqueness, and direct `p1OptVal` Pareto boundary sufficiency for
Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit Optimization for Multi-functional MIMO Systems
Integrating Sensing, Communication, and Powering"* (`arXiv:2210.16716v1`):

1. **Section III-B Tradeoff Edge Compactness & Weierstrass Attainment**:
   - `isCompact_crSchurFeasible`, `exists_isMaxOn_crSchurFeasible`, and
     `exists_isMaxOn_crEdgeFeasible`: compactness of the C-R Schur-complement SDP feasible set and
     Weierstrass attainment of `crSchurOptVal` and `crEdgeOptVal`.
   - `isCompact_reEdgeFeasible` and `exists_isMaxOn_reEdgeFeasible`: compactness of the R-E
     tradeoff edge feasible set and Weierstrass attainment of `reEdgeOptVal`.
   - `isCompact_ceSchurFeasible`, `exists_isMaxOn_ceSchurFeasible`, and
     `exists_isMaxOn_ceEdgeFeasible`: compactness of the C-E Schur-complement SDP feasible set and
     Weierstrass attainment of `ceSchurOptVal` and `ceEdgeOptVal`.

2. **Direct `p1Feasible` / `p1OptVal` Attainment, Proposition 2, and Remark 1
   (`\eqref{P1_opt}`)**:
   - `exists_isMaxOn_p1Feasible`: Weierstrass primal attainment directly on `p1Feasible` for
     `p1OptVal`.
   - `prop2_optimal_p1Feasible_iff_nullspaceCompletionFeasible` and
     `exists_prop2_optimal_p1Feasible_of_slater`: Proposition 2 block-subspace characterization and
     Slater existence directly on `p1Feasible` and `p1OptVal`.
   - `dualOptCovZeroExt_optimal_of_posDef` and `dualOptCovZeroExt_p1Feasible_optimal_of_posDef`:
     Remark 1 constructive feasibility, global optimality, and uniqueness of `dualOptCovZeroExt`
     when `D* ≻ 0`.

3. **Direct `p1OptVal` Pareto Boundary Characterization (`ISACSWIPT.tex`, line 183)**:
   - `isParetoOptimal_p1OptVal_of_p1_dual_pos` and `isParetoOptimal_p1OptVal_of_active_unique`:
     Pareto optimality of `(Γ_S, p1OptVal ... Γ_EH Γ_S, Γ_EH)` on `creRegion` via positive dual
     multipliers or active-constraint uniqueness.

## Main declarations

- `Papers.arxiv_2210_16716.isCompact_crSchurFeasible`,
  `Papers.arxiv_2210_16716.exists_isMaxOn_crSchurFeasible`,
  `Papers.arxiv_2210_16716.exists_isMaxOn_crEdgeFeasible`,
  `Papers.arxiv_2210_16716.isCompact_reEdgeFeasible`,
  `Papers.arxiv_2210_16716.exists_isMaxOn_reEdgeFeasible`,
  `Papers.arxiv_2210_16716.isCompact_ceSchurFeasible`,
  `Papers.arxiv_2210_16716.exists_isMaxOn_ceSchurFeasible`,
  `Papers.arxiv_2210_16716.exists_isMaxOn_ceEdgeFeasible`.
- `Papers.arxiv_2210_16716.exists_isMaxOn_p1Feasible`,
  `Papers.arxiv_2210_16716.prop2_optimal_p1Feasible_iff_nullspaceCompletionFeasible`,
  `Papers.arxiv_2210_16716.exists_prop2_optimal_p1Feasible_of_slater`,
  `Papers.arxiv_2210_16716.dualOptCovZeroExt_optimal_of_posDef`,
  `Papers.arxiv_2210_16716.dualOptCovZeroExt_p1Feasible_optimal_of_posDef`.
- `Papers.arxiv_2210_16716.isParetoOptimal_p1OptVal_of_p1_dual_pos`,
  `Papers.arxiv_2210_16716.isParetoOptimal_p1OptVal_of_active_unique`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Sections III-B–C
and IV-C):
- Section III-B (Tradeoff edges): `isCompact_crSchurFeasible`, `exists_isMaxOn_crSchurFeasible`,
  `exists_isMaxOn_crEdgeFeasible`, `isCompact_reEdgeFeasible`, `exists_isMaxOn_reEdgeFeasible`,
  `isCompact_ceSchurFeasible`, `exists_isMaxOn_ceSchurFeasible`, `exists_isMaxOn_ceEdgeFeasible`.
- Section III-C (Line 183 Pareto boundary surface): `isParetoOptimal_p1OptVal_of_p1_dual_pos`,
  `isParetoOptimal_p1OptVal_of_active_unique`.
- Section IV-C (`\label{prop2}`, `\eqref{P1_opt}`): `exists_isMaxOn_p1Feasible`,
  `prop2_optimal_p1Feasible_iff_nullspaceCompletionFeasible`,
  `exists_prop2_optimal_p1Feasible_of_slater`, `dualOptCovZeroExt_optimal_of_posDef`,
  `dualOptCovZeroExt_p1Feasible_optimal_of_posDef`.

## Formalization Notes

None in these results (positive target illumination `0 < Re tr(A^H A S)` is explicitly required on
`crEdgeFeasible`, `ceEdgeFeasible`, and `p1Feasible` to guard against `0 / 0 = 0` division
totalization in `crb`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

private lemma sSup_image_eq_of_isMaxOn' {α : Type*} {f : α → ℝ} {s : Set α} {x₀ : α}
    (hx₀ : x₀ ∈ s) (hmax : IsMaxOn f s x₀) : sSup (f '' s) = f x₀ := by
  refine le_antisymm ?_ (le_csSup ⟨f x₀, ?_⟩ ⟨x₀, hx₀, rfl⟩)
  · refine csSup_le ⟨f x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax hx
  · rintro _ ⟨x, hx, rfl⟩
    exact hmax hx

private lemma continuous_harvestedEnergy' {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ) :
    Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦ harvestedEnergy H_EH S := by
  have heq : (fun S : Matrix (Fin M) (Fin M) ℂ ↦ harvestedEnergy H_EH S) =
      fun S ↦ (H_EH * S * H_EHᴴ).trace.re := by
    ext S
    exact harvestedEnergy_def H_EH S
  rw [heq]
  fun_prop

/-! ### Section III-B: Tradeoff Edge Compactness and Weierstrass Attainment -/

section TradeoffEdgeAttainment

/-- Compactness of the Schur-reformulated C-E tradeoff edge feasible set `ceSchurFeasible`. -/
theorem isCompact_ceSchurFeasible {M : ℕ} (NS : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) :
    IsCompact (ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) := by
  have heq : ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap =
      p1SchurFeasible NS (0 : Matrix (Fin 0) (Fin M) ℂ) theta alpha L sigmaSSq P 0 crbCap := by
    ext S
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, harvestedEnergy_nonneg _ h1, h2, h3⟩,
      fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  exact isCompact_p1SchurFeasible NS _ theta alpha L sigmaSSq P 0 crbCap

/-- Compactness of the Schur-reformulated C-R tradeoff edge feasible set `crSchurFeasible`. -/
theorem isCompact_crSchurFeasible {M : ℕ} (NS : ℕ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ) :
    IsCompact (crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) :=
  isCompact_ceSchurFeasible NS theta alpha L sigmaSSq P crbCap

/-- Weierstrass attainment along the Schur-reformulated C-R tradeoff edge: when `0 < σ_ID²` and
`crSchurFeasible` is nonempty, there exists `S_opt ∈ crSchurFeasible` maximizing `achievableRate`
and attaining `crSchurOptVal`. -/
theorem exists_isMaxOn_crSchurFeasible {NID M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    {sigmaSSq sigmaIDSq : ℝ} (hsigmaID : 0 < sigmaIDSq) (P crbCap : ℝ)
    (hne : (crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap).Nonempty) :
    ∃ S_opt ∈ crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) S_opt ∧
      crSchurOptVal NS H_ID theta alpha L sigmaSSq sigmaIDSq P crbCap =
        achievableRate H_ID sigmaIDSq S_opt := by
  have hcomp := isCompact_crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap
  have hcont : ContinuousOn (achievableRate H_ID sigmaIDSq)
      (crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) :=
    (continuousOn_achievableRate_posSemidef H_ID hsigmaID).mono fun S hS ↦ hS.1
  obtain ⟨S_opt, hS_opt, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨S_opt, hS_opt, hmax, sSup_image_eq_of_isMaxOn' hS_opt hmax⟩

/-- Weierstrass attainment along the C-R tradeoff edge `crEdgeFeasible` under positive target
illumination. -/
theorem exists_isMaxOn_crEdgeFeasible {NID M L : ℕ} (NS : ℕ) (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq sigmaIDSq P crbCap : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hcrbCap : 0 < crbCap)
    (hill_all : ∀ S ∈ crSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    (hne : (crEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap).Nonempty) :
    ∃ S_opt ∈ crEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (crEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) S_opt ∧
      crEdgeOptVal NS H_ID theta alpha L sigmaSSq sigmaIDSq P crbCap =
        achievableRate H_ID sigmaIDSq S_opt := by
  rw [crEdgeFeasible_eq_crSchurFeasible_of_forall_illumination hNS hL hcos halpha
    hsigmaS hcrbCap hill_all] at hne ⊢
  rw [crEdgeOptVal_eq_crSchurOptVal_of_forall_illumination NS hNS hL H_ID hcos halpha
    hsigmaS hcrbCap hill_all]
  exact exists_isMaxOn_crSchurFeasible NS H_ID theta alpha L hsigmaID P crbCap hne

/-- Compactness of the R-E tradeoff edge feasible set `reEdgeFeasible`. -/
theorem isCompact_reEdgeFeasible {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (P energyFloor : ℝ) :
    IsCompact (reEdgeFeasible H_EH P energyFloor) := by
  have hcont_tr : Continuous fun S : Matrix (Fin M) (Fin M) ℂ ↦ (S.trace).re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  have hset : reEdgeFeasible H_EH P energyFloor =
      {S | S.PosSemidef} ∩
        ({S | energyFloor ≤ harvestedEnergy H_EH S} ∩ {S | (S.trace).re ≤ P}) := by
    ext S
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hclosed : IsClosed (reEdgeFeasible H_EH P energyFloor) := by
    rw [hset]
    exact isClosed_setOfPred_posSemidef.inter
      ((isClosed_le continuous_const (continuous_harvestedEnergy' H_EH)).inter
        (isClosed_le hcont_tr continuous_const))
  exact (isCompact_posSemidef_trace_le M P).of_isClosed_subset hclosed
    fun S ⟨hS, _, htr⟩ ↦ ⟨hS, htr⟩

/-- Weierstrass attainment along the R-E tradeoff edge: when `0 < σ_ID²` and `reEdgeFeasible` is
nonempty, there exists `S_opt ∈ reEdgeFeasible` maximizing `achievableRate` and attaining
`reEdgeOptVal`. -/
theorem exists_isMaxOn_reEdgeFeasible {NID NEH M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {sigmaIDSq : ℝ} (hsigmaID : 0 < sigmaIDSq) (P energyFloor : ℝ)
    (hne : (reEdgeFeasible H_EH P energyFloor).Nonempty) :
    ∃ S_opt ∈ reEdgeFeasible H_EH P energyFloor,
      IsMaxOn (achievableRate H_ID sigmaIDSq) (reEdgeFeasible H_EH P energyFloor) S_opt ∧
      reEdgeOptVal H_ID H_EH sigmaIDSq P energyFloor = achievableRate H_ID sigmaIDSq S_opt := by
  have hcomp := isCompact_reEdgeFeasible H_EH P energyFloor
  have hcont : ContinuousOn (achievableRate H_ID sigmaIDSq) (reEdgeFeasible H_EH P energyFloor) :=
    (continuousOn_achievableRate_posSemidef H_ID hsigmaID).mono fun S hS ↦ hS.1
  obtain ⟨S_opt, hS_opt, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨S_opt, hS_opt, hmax, sSup_image_eq_of_isMaxOn' hS_opt hmax⟩

/-- Weierstrass attainment along the Schur-reformulated C-E tradeoff edge: when `ceSchurFeasible`
is nonempty, there exists `S_opt ∈ ceSchurFeasible` maximizing `harvestedEnergy` and attaining
`ceSchurOptVal`. -/
theorem exists_isMaxOn_ceSchurFeasible {NEH M : ℕ} (NS : ℕ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq P crbCap : ℝ)
    (hne : (ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap).Nonempty) :
    ∃ S_opt ∈ ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      IsMaxOn (harvestedEnergy H_EH)
        (ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) S_opt ∧
      ceSchurOptVal NS H_EH theta alpha L sigmaSSq P crbCap = harvestedEnergy H_EH S_opt := by
  have hcomp := isCompact_ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap
  obtain ⟨S_opt, hS_opt, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_harvestedEnergy' H_EH).continuousOn
  exact ⟨S_opt, hS_opt, hmax, sSup_image_eq_of_isMaxOn' hS_opt hmax⟩

/-- Weierstrass attainment along the C-E tradeoff edge `ceEdgeFeasible` under positive target
illumination. -/
theorem exists_isMaxOn_ceEdgeFeasible {NEH M L : ℕ} (NS : ℕ) (hNS : 1 < NS) (hL : 0 < L)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) {theta : ℝ} (hcos : Real.cos theta ≠ 0)
    {alpha : ℂ} (halpha : alpha ≠ 0) {sigmaSSq P crbCap : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hcrbCap : 0 < crbCap)
    (hill_all : ∀ S ∈ ceSchurFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    (hne : (ceEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap).Nonempty) :
    ∃ S_opt ∈ ceEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap,
      IsMaxOn (harvestedEnergy H_EH)
        (ceEdgeFeasible NS (M := M) theta alpha L sigmaSSq P crbCap) S_opt ∧
      ceEdgeOptVal NS H_EH theta alpha L sigmaSSq P crbCap = harvestedEnergy H_EH S_opt := by
  rw [ceEdgeFeasible_eq_ceSchurFeasible_of_forall_illumination hNS hL hcos halpha
    hsigmaS hcrbCap hill_all] at hne ⊢
  rw [ceEdgeOptVal_eq_ceSchurOptVal_of_forall_illumination NS hNS hL H_EH hcos halpha
    hsigmaS hcrbCap hill_all]
  exact exists_isMaxOn_ceSchurFeasible NS H_EH theta alpha L sigmaSSq P crbCap hne

end TradeoffEdgeAttainment

/-! ### Direct `(P1)` Attainment, Proposition 2, and Remark 1 -/

section DirectP1AndRemark1

/-- Weierstrass primal attainment directly on `p1Feasible` under positive target illumination. -/
theorem exists_isMaxOn_p1Feasible {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    (hne : (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS).Nonempty) :
    ∃ S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt ∧
      p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
        achievableRate H_ID sigmaIDSq S_opt := by
  rw [p1Feasible_eq_p1SchurFeasible_of_forall_illumination NS hNS hL H_EH hcos halpha
    hsigmaS hGammaS hill_all] at hne ⊢
  rw [p1OptVal_eq_p1SchurOptVal_of_forall_illumination NS hNS hL H_ID H_EH hcos halpha
    hsigmaS hGammaS hill_all]
  exact exists_isMaxOn_p1SchurFeasible NS H_ID H_EH theta alpha L hsigmaID P GammaEH GammaS hne

/-- Proposition 2 (`\label{prop2}`, `\eqref{P1_opt}`) block-subspace characterization of all
primal-optimal solutions directly on `p1Feasible` and `p1OptVal` under positive target
illumination. -/
theorem prop2_optimal_p1Feasible_iff_nullspaceCompletionFeasible {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
    (hgap : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star =
      p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS) :
    let hDh := isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian
    (∀ {S_opt : Matrix (Fin M) (Fin M) ℂ},
      S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS →
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt →
      (compositeQNonnull hDh)ᴴ * S_opt * compositeQNonnull hDh =
        dualSubspaceOptCov H_ID sigmaIDSq hDh ∧
      ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh,
        (compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          hDh ∧
      S_opt = reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh)
        ((compositeQNonnull hDh)ᴴ * S_opt * compositeQNull hDh)
        ((compositeQNull hDh)ᴴ * S_opt * compositeQNull hDh)) ∧
    (∀ {S10_opt : Matrix (Fin (compositeRank hDh)) (Fin (compositeNullity hDh)) ℂ}
      {S00_opt : Matrix (Fin (compositeNullity hDh)) (Fin (compositeNullity hDh)) ℂ},
      (S10_opt, S00_opt) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          hDh →
      reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt ∈
        p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
        (reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt)) := by
  have hfeas_eq := p1Feasible_eq_p1SchurFeasible_of_forall_illumination NS hNS hL H_EH hcos halpha
    hsigmaS hGammaS hill_all
  have hval_eq := p1OptVal_eq_p1SchurOptVal_of_forall_illumination NS hNS hL H_ID H_EH hcos halpha
    (sigmaIDSq := sigmaIDSq) hsigmaS hGammaS hill_all
  rw [hval_eq] at hgap
  simpa only [hfeas_eq] using
    prop2_optimal_iff_nullspaceCompletionFeasible NS H_ID H_EH theta alpha L hsigmaID hd hgap

/-- Existence of a Proposition 2 block-reconstructed primal-optimal solution on `p1Feasible`
attaining `p1OptVal` under Slater's condition and positive target illumination. -/
theorem exists_prop2_optimal_p1Feasible_of_slater {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    (hslater : ∃ S₀, IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀) :
    ∃ (lam_star nu_star : ℝ) (Z_star : Matrix (Fin 2) (Fin 2) ℂ)
      (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
      (S10_opt : Matrix
        (Fin (compositeRank
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian)))
        (Fin (compositeNullity
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian))) ℂ)
      (S00_opt : Matrix
        (Fin (compositeNullity
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian)))
        (Fin (compositeNullity
          (isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian))) ℂ),
      let hDh :=
        isHermitian_compositeMatrix NS H_EH theta lam_star nu_star hd.2.2.1.isHermitian
      let S_opt :=
        reconstructBlockCov hDh (dualSubspaceOptCov H_ID sigmaIDSq hDh) S10_opt S00_opt
      (S10_opt, S00_opt) ∈
        nullspaceCompletionFeasible NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
          GammaEH GammaS hDh ∧
      S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt ∧
      p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
        achievableRate H_ID sigmaIDSq S_opt := by
  have hfeas_eq := p1Feasible_eq_p1SchurFeasible_of_forall_illumination NS hNS hL H_EH hcos halpha
    hsigmaS hGammaS hill_all
  have hval_eq := p1OptVal_eq_p1SchurOptVal_of_forall_illumination NS hNS hL H_ID H_EH hcos halpha
    (sigmaIDSq := sigmaIDSq) hsigmaS hGammaS hill_all
  simpa only [hfeas_eq, hval_eq] using
    exists_prop2_optimal_of_slater NS H_ID H_EH theta alpha L hsigmaID hslater

/-- Remark 1 constructive theorem on `p1SchurFeasible`: when `D* ≻ 0` at a
zero-gap dual point under Slater's condition, `dualOptCovZeroExt H_ID sigmaIDSq hDh` is Schur
feasible, globally optimal, attains `p1SchurOptVal`, and is the unique global maximizer. -/
theorem dualOptCovZeroExt_optimal_of_posDef {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaID : 0 < sigmaIDSq)
    (hslater : ∃ S₀, IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀)
    {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
    (hgap : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star =
      p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS)
    (hD_pd : (compositeMatrix NS H_EH theta lam_star nu_star Z_star).PosDef) :
    let hDh := hD_pd.isHermitian
    dualOptCovZeroExt H_ID sigmaIDSq hDh ∈
      p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
    IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
      (dualOptCovZeroExt H_ID sigmaIDSq hDh) ∧
    p1SchurOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      achievableRate H_ID sigmaIDSq (dualOptCovZeroExt H_ID sigmaIDSq hDh) ∧
    ∀ S' ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S' →
      S' = dualOptCovZeroExt H_ID sigmaIDSq hDh := by
  intro hDh
  obtain ⟨S₀, hS₀_pd, hE₀, htr₀, hLMI₀⟩ := hslater
  have hS₀_feas : S₀ ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    ⟨hS₀_pd.posSemidef, hE₀.le, hLMI₀.posSemidef, htr₀.le⟩
  obtain ⟨S_opt, hS_opt, hmax, hopt_val⟩ :=
    exists_isMaxOn_p1SchurFeasible NS H_ID H_EH theta alpha L hsigmaID P GammaEH GammaS
      ⟨S₀, hS₀_feas⟩
  have huniq_opt : S_opt = dualOptCovZeroExt H_ID sigmaIDSq hDh :=
    unique_optimal_eq_dualOptCovZeroExt_of_posDef NS H_ID H_EH theta alpha L hsigmaID hd hgap
      hD_pd hS_opt hmax
  refine ⟨huniq_opt ▸ hS_opt, huniq_opt ▸ hmax, huniq_opt ▸ hopt_val, ?_⟩
  intro S' hS' hmax'
  exact unique_optimal_eq_dualOptCovZeroExt_of_posDef NS H_ID H_EH theta alpha L hsigmaID hd hgap
    hD_pd hS' hmax'

/-- Remark 1 constructive theorem directly on `p1Feasible` and `p1OptVal` under
positive target illumination. -/
theorem dualOptCovZeroExt_p1Feasible_optimal_of_posDef {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    (hill_all : ∀ S ∈ p1SchurFeasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re)
    (hslater : ∃ S₀, IsP1SlaterPoint NS H_EH theta alpha L sigmaSSq P GammaEH GammaS S₀)
    {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : (lam_star, nu_star, Z_star) ∈ p1DualDomain NS H_ID H_EH theta)
    (hgap : p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      lam_star nu_star Z_star =
      p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS)
    (hD_pd : (compositeMatrix NS H_EH theta lam_star nu_star Z_star).PosDef) :
    let hDh := hD_pd.isHermitian
    dualOptCovZeroExt H_ID sigmaIDSq hDh ∈
      p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS ∧
    IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
      (dualOptCovZeroExt H_ID sigmaIDSq hDh) ∧
    p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      achievableRate H_ID sigmaIDSq (dualOptCovZeroExt H_ID sigmaIDSq hDh) ∧
    ∀ S' ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      IsMaxOn (achievableRate H_ID sigmaIDSq)
        (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S' →
      S' = dualOptCovZeroExt H_ID sigmaIDSq hDh := by
  have hfeas_eq := p1Feasible_eq_p1SchurFeasible_of_forall_illumination NS hNS hL H_EH hcos halpha
    hsigmaS hGammaS hill_all
  have hval_eq := p1OptVal_eq_p1SchurOptVal_of_forall_illumination NS hNS hL H_ID H_EH hcos halpha
    (sigmaIDSq := sigmaIDSq) hsigmaS hGammaS hill_all
  rw [hval_eq] at hgap
  simpa only [hfeas_eq, hval_eq] using
    dualOptCovZeroExt_optimal_of_posDef NS H_ID H_EH theta alpha L hsigmaID hslater hd hgap hD_pd

end DirectP1AndRemark1

/-! ### Direct `p1OptVal` Pareto Boundary Characterization -/

section ParetoBoundaryCharacterization

/-- Direct `p1OptVal` Pareto boundary sufficiency (`ISACSWIPT.tex`, line 183): under the hypotheses
of `isParetoOptimal_of_p1_dual_pos`, the optimal-value triple
`(Γ_S, p1OptVal ... Γ_EH Γ_S, Γ_EH)` is Pareto-optimal in `creRegion`. -/
theorem isParetoOptimal_p1OptVal_of_p1_dual_pos {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ} (hsigmaS : 0 < sigmaSSq) (hGammaS : 0 < GammaS)
    {S_opt : Matrix (Fin M) (Fin M) ℂ}
    (hS_opt : S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    {lam_star nu_star : ℝ} {Z_star : Matrix (Fin 2) (Fin 2) ℂ}
    (hlam : 0 < lam_star) (hnu : 0 ≤ nu_star) (hZ : Z_star.PosSemidef)
    (hZ00 : 0 < (Z_star 0 0).re)
    (hbdd : BddAbove ((fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam_star nu_star Z_star) '' {S | S.PosSemidef}))
    (heq : achievableRate H_ID sigmaIDSq S_opt =
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
        lam_star nu_star Z_star) :
    IsParetoOptimal (creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P)
      (GammaS, p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS,
        GammaEH) := by
  have hmax : IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt := by
    intro S hS
    change achievableRate H_ID sigmaIDSq S ≤ achievableRate H_ID sigmaIDSq S_opt
    exact (weak_duality_p1 NS hNS hL H_ID H_EH hcos halpha hsigmaS hGammaS hS
      hlam.le hnu hZ hbdd).trans_eq heq.symm
  have hopt_val : p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS =
      achievableRate H_ID sigmaIDSq S_opt :=
    (p1_optimal_achieves_boundary NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS hS_opt hmax).1
  rw [hopt_val]
  exact isParetoOptimal_of_p1_dual_pos NS hNS hL H_ID H_EH hcos halpha hsigmaS hGammaS
    hS_opt hlam hnu hZ hZ00 hbdd heq

/-- Direct `p1OptVal` Pareto boundary sufficiency under active-constraint uniqueness: if `S_opt`
maximizes `achievableRate` on `p1Feasible` with active CRB and energy constraints and every
rate-attaining feasible covariance has active CRB and energy constraints, then
`(Γ_S, p1OptVal ... Γ_EH Γ_S, Γ_EH)` is Pareto-optimal in `creRegion`. -/
theorem isParetoOptimal_p1OptVal_of_active_unique {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ)
    {S_opt : Matrix (Fin M) (Fin M) ℂ}
    (hS_opt : S_opt ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    (hmax : IsMaxOn (achievableRate H_ID sigmaIDSq)
      (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS) S_opt)
    (hcrb_act : crb NS M theta alpha L sigmaSSq S_opt = GammaS)
    (hE_act : harvestedEnergy H_EH S_opt = GammaEH)
    (huniq : ∀ S' ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS,
      achievableRate H_ID sigmaIDSq S' = achievableRate H_ID sigmaIDSq S_opt →
      crb NS M theta alpha L sigmaSSq S' = GammaS ∧
        harvestedEnergy H_EH S' = GammaEH) :
    IsParetoOptimal (creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P)
      (GammaS, p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS,
        GammaEH) := by
  obtain ⟨hopt_val, _, hbd⟩ :=
    p1_optimal_achieves_boundary NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS hS_opt hmax
  have hmem : (GammaS, achievableRate H_ID sigmaIDSq S_opt, GammaEH) ∈
      creRegion NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P :=
    ⟨S_opt, hS_opt.1, hS_opt.2.2.2.2, hS_opt.2.2.1, hcrb_act.le, le_rfl, hE_act.symm.le⟩
  rw [hopt_val, isParetoOptimal_iff]
  refine ⟨hmem, ?_⟩
  rintro ⟨c', r', e'⟩ hpt' hc' hr' he'
  have hr_le : r' ≤ achievableRate H_ID sigmaIDSq S_opt := hbd (c', r', e') hpt' hc' he'
  have hr_eq : r' = achievableRate H_ID sigmaIDSq S_opt := le_antisymm hr_le hr'
  rw [mem_creRegion_iff] at hpt'
  obtain ⟨S', hS'_psd, htr', hill', hcrb', hrS', heS'⟩ := hpt'
  have hS'_feas : S' ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS :=
    ⟨hS'_psd, he'.trans heS', hill', hcrb'.trans hc', htr'⟩
  have hrate_eq : achievableRate H_ID sigmaIDSq S' = achievableRate H_ID sigmaIDSq S_opt :=
    le_antisymm (hmax hS'_feas) (hr_eq ▸ hrS')
  obtain ⟨hcrb_eq, hE_eq⟩ := huniq S' hS'_feas hrate_eq
  exact ⟨le_antisymm hc' (hcrb_eq ▸ hcrb'), hr_eq, le_antisymm (heS'.trans_eq hE_eq) he'⟩

end ParetoBoundaryCharacterization

end Papers.arxiv_2210_16716
