/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01633.Preliminaries
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Stochastic Weak Convexity, Gaussian-Smoothed Oracles, and Composite Moreau Bridges

Stochastic weak-convexity assumptions (`IsStochasticWeaklyConvex`), $L^1$ and $L^2$ Lipschitz
bounds for `Optimization.expectedObjective`, Gaussian smoothing oracle properties, Rademacher
second-moment separation counterexample (Erratum #2, using
`TauCeti.Probability.rademacherMeasure`), and composite Moreau-envelope smoothness bridges for
Spyridon Pougkakiotis and Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient
Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633`).

## Main declarations

* **Stochastic weak convexity & Gaussian smoothing oracle properties**:
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.of_map_eq`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.of_identDistrib`,
  `Papers.«arxiv-2205.01633».lipschitzWith_expectedObj_of_integrable`,
  `Papers.«arxiv-2205.01633».rmsLipModulus`,
  `Papers.«arxiv-2205.01633».lipschitzWith_expectedObj_of_sq_le`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.lipschitzWith_rmsLipModulus`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.isWeaklyConvex_gaussianSmoothedFun`,
  `IsStochasticWeaklyConvex.exists_le_and_lipschitzWith_gaussianSmoothedFun`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.abs_gaussianSmoothedFun_expectedObj_sub_le`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.contDiff_gaussianSmoothedFun_expectedObj`,
  `IsStochasticWeaklyConvex.lipschitzWith_grad_gaussianSmoothed_expectedObj`,
  `IsStochasticWeaklyConvex.grad_gaussianSmoothed_expectedObj_eq_onePoint`,
  `IsStochasticWeaklyConvex.grad_gaussianSmoothed_expectedObj_eq_bivariate`,
  `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex.integral_norm_onePointEst_sq_le`,
  `Papers.«arxiv-2205.01633».exists_nontrivial_isStochasticWeaklyConvex`,
  `Papers.«arxiv-2205.01633».exists_nontrivial_not_isStochasticWeaklyConvex`.
* **Composite proximal point & Moreau envelope bridges**:
  `Papers.«arxiv-2205.01633».existsUnique_mem_moreauYosidaResolvent_compositeObj_of_mul_lt_one`,
  `Papers.«arxiv-2205.01633».moreauEnvelope_compositeObj_eq_of_mul_lt_one`,
  `Papers.«arxiv-2205.01633».contDiff_moreauEnvelope_compositeObj_of_mul_lt_one`,
  `Papers.«arxiv-2205.01633».gradient_moreauEnvelope_compositeObj_of_mul_lt_one`,
  `Papers.«arxiv-2205.01633».contDiff_and_gradient_moreauEnvelope_compositeObj_of_mem_Ioo`.
* **Source erratum #2 counterexample**:
  `Papers.«arxiv-2205.01633».exists_rademacher_erratum_onePointEst_sq_gt` (using
  `TauCeti.Probability.rademacherMeasure`).

## Source correspondence

Anchored to `arXiv:2205.01633`:
* `\label{Assumption: F assumptions}` (lines 153–161) & Remark 1 (lines 162–164):
  `IsStochasticWeaklyConvex`, `IsStochasticWeaklyConvex.of_map_eq`,
  `IsStochasticWeaklyConvex.of_identDistrib`, `lipschitzWith_expectedObj_of_integrable`,
  `rmsLipModulus`, `lipschitzWith_expectedObj_of_sq_le`,
  `IsStochasticWeaklyConvex.lipschitzWith_rmsLipModulus`.
* `\label{lemma:Gaussian smoothing properties}` (lines 166–191, including
  `\label{eqn: approximation error of surrogate}`,
  `\label{eqn: gradient of the surrogate of expectation}`, and
  `\label{eqn: bound on the expected gradient}`):
  `IsStochasticWeaklyConvex.isWeaklyConvex_gaussianSmoothedFun`,
  `IsStochasticWeaklyConvex.exists_le_and_lipschitzWith_gaussianSmoothedFun`,
  `IsStochasticWeaklyConvex.abs_gaussianSmoothedFun_expectedObj_sub_le`,
  `IsStochasticWeaklyConvex.contDiff_gaussianSmoothedFun_expectedObj`,
  `IsStochasticWeaklyConvex.lipschitzWith_grad_gaussianSmoothed_expectedObj`,
  `IsStochasticWeaklyConvex.grad_gaussianSmoothed_expectedObj_eq_onePoint`,
  `IsStochasticWeaklyConvex.grad_gaussianSmoothed_expectedObj_eq_bivariate`,
  `IsStochasticWeaklyConvex.integral_norm_onePointEst_sq_le`.
* Subsection 2.3 (Proximal point and Moreau envelope, lines 192–199):
  `existsUnique_mem_moreauYosidaResolvent_compositeObj_of_mul_lt_one`,
  `moreauEnvelope_compositeObj_eq_of_mul_lt_one`,
  `contDiff_moreauEnvelope_compositeObj_of_mul_lt_one`,
  `gradient_moreauEnvelope_compositeObj_of_mul_lt_one`,
  `contDiff_and_gradient_moreauEnvelope_compositeObj_of_mem_Ioo`.

## Formalization notes

* **Pathwise vs. expectation Lipschitz hypothesis in `\label{eqn: bound on the expected gradient}`
  of `\label{lemma:Gaussian smoothing properties}` (lines 163, 177, 187)**:
  Remark 1 introduces $L_{f,0} > 0$ merely as a Lipschitz constant of
  $f(x) = \mathbb{E}[F(x,\xi)]$, whereas line 187 bounds
  $\mathbb{E}_\xi[|F(x + \mu U, \xi) - F(x, \xi)|^2 \mid U] \le L_{f,0}^2 \mu^2 \|U\|_2^2$, which
  requires $\mathbb{E}_\xi[C(\xi)^2] \le L_{f,0}^2$ rather than mere $L_{f,0}$-Lipschitzness of
  $f$. This discrepancy is certified in `exists_rademacher_erratum_onePointEst_sq_gt`, and the
  sharp repaired bound under $\int C(\xi)^2 \, dP \le L_{f,0}^2$ is proved in
  `IsStochasticWeaklyConvex.integral_norm_onePointEst_sq_le`.
-/

@[expose] public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric NonsmoothOptimization
  ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 3. Stochastic Weak Convexity, Lipschitz Expectation Bounds, and Gaussian Smoothing -/

section StochasticWeakConvexityDefs

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Stochastic weak-convexity and pathwise Lipschitz regularity of a random integrand
`F : E → Ξ → ℝ` driven by `ξ : Ω → Ξ` under `P` with weak-convexity modulus `ρ` and measurable
`L^2(P.map ξ)` Lipschitz modulus `C : Ξ → ℝ`:
1. `Function.uncurry F` is jointly measurable and `ξ` is `P`-a.e. measurable;
2. `ω ↦ F x (ξ ω)` belongs to `L^2(P)` for every `x : E`;
3. `0 ≤ ρ` and `Optimization.expectedObjective P F ξ` is `ρ`-weakly convex;
4. `C` belongs to `L^2(P.map ξ)` and `|F x₁ z - F x₂ z| ≤ C z * ‖x₁ - x₂‖` for `(P.map ξ)`-a.e.
   `z : Ξ` and all `x₁, x₂ : E`. -/
def IsStochasticWeaklyConvex
    (P : Measure Ω) (F : E → Ξ → ℝ) (ξ : Ω → Ξ) (ρ : ℝ) (C : Ξ → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧
    AEMeasurable ξ P ∧
    (∀ x : E, MemLp (fun ω ↦ F x (ξ ω)) 2 P) ∧
    0 ≤ ρ ∧
    IsWeaklyConvex ρ (Optimization.expectedObjective P F ξ) ∧
    MemLp C 2 (P.map ξ) ∧
    (∀ᵐ z ∂P.map ξ, ∀ x₁ x₂ : E, |F x₁ z - F x₂ z| ≤ C z * ‖x₁ - x₂‖)

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex`. -/
theorem isStochasticWeaklyConvex_def
    (P : Measure Ω) (F : E → Ξ → ℝ) (ξ : Ω → Ξ) (ρ : ℝ) (C : Ξ → ℝ) :
    IsStochasticWeaklyConvex P F ξ ρ C =
      (Measurable (Function.uncurry F) ∧
        AEMeasurable ξ P ∧
        (∀ x : E, MemLp (fun ω ↦ F x (ξ ω)) 2 P) ∧
        0 ≤ ρ ∧
        IsWeaklyConvex ρ (Optimization.expectedObjective P F ξ) ∧
        MemLp C 2 (P.map ξ) ∧
        (∀ᵐ z ∂P.map ξ, ∀ x₁ x₂ : E, |F x₁ z - F x₂ z| ≤ C z * ‖x₁ - x₂‖)) := rfl

/-- Logical equivalence unfolding `Papers.«arxiv-2205.01633».IsStochasticWeaklyConvex`. -/
@[simp, grind =]
theorem isStochasticWeaklyConvex_iff
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ} :
    IsStochasticWeaklyConvex P F ξ ρ C ↔
      Measurable (Function.uncurry F) ∧
        AEMeasurable ξ P ∧
        (∀ x : E, MemLp (fun ω ↦ F x (ξ ω)) 2 P) ∧
        0 ≤ ρ ∧
        IsWeaklyConvex ρ (Optimization.expectedObjective P F ξ) ∧
        MemLp C 2 (P.map ξ) ∧
        (∀ᵐ z ∂P.map ξ, ∀ x₁ x₂ : E, |F x₁ z - F x₂ z| ≤ C z * ‖x₁ - x₂‖) := Iff.rfl

/-- Joint measurability of `Function.uncurry F` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.measurable_uncurry {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    Measurable (Function.uncurry F) := h.1

/-- Slice measurability of `z ↦ F x z` for every `x : E` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.measurable_eval {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) (x : E) : Measurable (F x) :=
  h.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- `P`-a.e. measurability of `ξ` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.aemeasurable_xi {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) : AEMeasurable ξ P := h.2.1

/-- `L^2(P)` membership of `ω ↦ F x (ξ ω)` for every `x : E` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.memLp_eval {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ}
    {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) (x : E) :
    MemLp (fun ω ↦ F x (ξ ω)) 2 P := h.2.2.1 x

/-- Integrability of `ω ↦ F x (ξ ω)` on any finite measure space `P` under
`IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.integrable_eval {P : Measure Ω} [IsFiniteMeasure P]
    {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) (x : E) : Integrable (fun ω ↦ F x (ξ ω)) P :=
  (h.memLp_eval x).integrable one_le_two

/-- Nonnegativity `0 ≤ ρ` of the weak-convexity modulus under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.rho_nonneg {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ}
    {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) : 0 ≤ ρ := h.2.2.2.1

/-- `ρ`-weak convexity of `Optimization.expectedObjective P F ξ` under
`IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.isWeaklyConvex_expectedObj {P : Measure Ω} {F : E → Ξ → ℝ}
    {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    IsWeaklyConvex ρ (Optimization.expectedObjective P F ξ) := h.2.2.2.2.1

/-- `L^2(P.map ξ)` membership of `C` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.memLp_lipModulus_map {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) : MemLp C 2 (P.map ξ) :=
  h.2.2.2.2.2.1

/-- `L^2(P)` membership of `ω ↦ C (ξ ω)` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.memLp_lipModulus_comp {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    MemLp (fun ω ↦ C (ξ ω)) 2 P :=
  (memLp_map_measure_iff h.memLp_lipModulus_map.aestronglyMeasurable h.aemeasurable_xi).1
    h.memLp_lipModulus_map

/-- Integrability of `ω ↦ C (ξ ω) ^ 2` under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.integrable_lipModulus_sq {P : Measure Ω} {F : E → Ξ → ℝ}
    {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    Integrable (fun ω ↦ C (ξ ω) ^ 2) P :=
  h.memLp_lipModulus_comp.integrable_sq

/-- Pushforward-a.e. pathwise Lipschitz bound under `IsStochasticWeaklyConvex`. -/
theorem IsStochasticWeaklyConvex.ae_lipschitz_map {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    ∀ᵐ z ∂P.map ξ, ∀ x₁ x₂ : E, |F x₁ z - F x₂ z| ≤ C z * ‖x₁ - x₂‖ := h.2.2.2.2.2.2

/-- Sample-space `P`-a.e. pathwise Lipschitz bound pulled back from `P.map ξ`. -/
theorem IsStochasticWeaklyConvex.ae_lipschitz_comp {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ} (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    ∀ᵐ ω ∂P, ∀ x₁ x₂ : E, |F x₁ (ξ ω) - F x₂ (ξ ω)| ≤ C (ξ ω) * ‖x₁ - x₂‖ :=
  ae_of_ae_map h.aemeasurable_xi h.ae_lipschitz_map

/-- **Law-invariance transfer of `IsStochasticWeaklyConvex`**: if `ξ'` under `P'` has the same
pushforward law as `ξ` under `P`, then `Optimization.expectedObjective`, `IsStochasticWeaklyConvex`,
and the second moment `∫ ω, C (ξ ω) ^ 2` all coincide. -/
theorem IsStochasticWeaklyConvex.of_map_eq {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ξ' : Ω' → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hξ' : AEMeasurable ξ' P') (hmap : P'.map ξ' = P.map ξ) :
    Optimization.expectedObjective P' F ξ' = Optimization.expectedObjective P F ξ ∧
      IsStochasticWeaklyConvex P' F ξ' ρ C ∧
      ∫ ω, C (ξ' ω) ^ 2 ∂P' = ∫ ω, C (ξ ω) ^ 2 ∂P := by
  have hexp : Optimization.expectedObjective P' F ξ' = Optimization.expectedObjective P F ξ :=
    expectedObjective_congr_map h.measurable_eval h.aemeasurable_xi hξ' hmap
  have hmem_eval : ∀ x : E, MemLp (fun ω ↦ F x (ξ' ω)) 2 P' := fun x ↦ by
    have hmap_x : MemLp (F x) 2 (P.map ξ) :=
      (memLp_map_measure_iff (h.measurable_eval x).aestronglyMeasurable h.aemeasurable_xi).2
        (h.memLp_eval x)
    rw [← hmap] at hmap_x
    exact (memLp_map_measure_iff (h.measurable_eval x).aestronglyMeasurable hξ').1 hmap_x
  have hswc' : IsStochasticWeaklyConvex P' F ξ' ρ C :=
    ⟨h.measurable_uncurry, hξ', hmem_eval, h.rho_nonneg,
      hexp ▸ h.isWeaklyConvex_expectedObj, hmap ▸ h.memLp_lipModulus_map,
      hmap ▸ h.ae_lipschitz_map⟩
  have hsq : ∫ ω, C (ξ' ω) ^ 2 ∂P' = ∫ ω, C (ξ ω) ^ 2 ∂P := by
    have hasm : AEStronglyMeasurable (fun z : Ξ ↦ C z ^ 2) (P.map ξ) :=
      h.memLp_lipModulus_map.integrable_sq.aestronglyMeasurable
    calc ∫ ω, C (ξ' ω) ^ 2 ∂P'
        = ∫ z, C z ^ 2 ∂P'.map ξ' := (integral_map hξ' (hmap ▸ hasm)).symm
      _ = ∫ z, C z ^ 2 ∂P.map ξ := by rw [hmap]
      _ = ∫ ω, C (ξ ω) ^ 2 ∂P := integral_map h.aemeasurable_xi hasm
  exact ⟨hexp, hswc', hsq⟩

/-- **Identical-distribution transfer of `IsStochasticWeaklyConvex`** via `IdentDistrib`. -/
theorem IsStochasticWeaklyConvex.of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ξ' : Ω' → Ξ}
    {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) (hid : IdentDistrib ξ' ξ P' P) :
    Optimization.expectedObjective P' F ξ' = Optimization.expectedObjective P F ξ ∧
      IsStochasticWeaklyConvex P' F ξ' ρ C ∧
      ∫ ω, C (ξ' ω) ^ 2 ∂P' = ∫ ω, C (ξ ω) ^ 2 ∂P :=
  h.of_map_eq hid.aemeasurable_fst hid.map_eq

end StochasticWeakConvexityDefs

/-! #### `L^1` and `L^2` Lipschitz Continuity of `Optimization.expectedObjective` -/

section ExpectedObjLipschitz

/-- **Weaker `L^1` Lipschitz bound on `Optimization.expectedObjective`**: if `ω ↦ F x (ξ ω)` is
`P`-integrable for every `x : E`, `ω ↦ |C (ξ ω)|` is `P`-integrable, and
`|F x₁ (ξ ω) - F x₂ (ξ ω)| ≤ |C (ξ ω)| * ‖x₁ - x₂‖` holds `P`-almost everywhere, then
`Optimization.expectedObjective P F ξ` is globally Lipschitz with constant `∫ ω, |C (ξ ω)| ∂P`. -/
theorem lipschitzWith_expectedObj_of_integrable {E Ω Ξ : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {C : Ξ → ℝ}
    (hint : ∀ x : E, Integrable (fun ω ↦ F x (ξ ω)) P)
    (hC : Integrable (fun ω ↦ |C (ξ ω)|) P)
    (hlip : ∀ᵐ ω ∂P, ∀ x₁ x₂ : E, |F x₁ (ξ ω) - F x₂ (ξ ω)| ≤ |C (ξ ω)| * ‖x₁ - x₂‖) :
    LipschitzWith ⟨∫ ω, |C (ξ ω)| ∂P, integral_nonneg fun _ ↦ abs_nonneg _⟩
      (Optimization.expectedObjective P F ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Optimization.expectedObjective_apply,
    Optimization.expectedObjective_apply, ← integral_sub (hint x₁) (hint x₂), ← Real.norm_eq_abs]
  calc ‖∫ ω, (F x₁ (ξ ω) - F x₂ (ξ ω)) ∂P‖
      ≤ ∫ ω, ‖F x₁ (ξ ω) - F x₂ (ξ ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |C (ξ ω)| * ‖x₁ - x₂‖ ∂P := by
        refine integral_mono_ae ((hint x₁).sub (hint x₂)).norm (hC.mul_const _) ?_
        filter_upwards [hlip] with ω hω
        rw [Real.norm_eq_abs]
        exact hω x₁ x₂
    _ = (∫ ω, |C (ξ ω)| ∂P) * ‖x₁ - x₂‖ := integral_mul_const _ _

/-- Root-mean-square pathwise Lipschitz modulus `√(∫ ω, C (ξ ω) ^ 2 ∂P)` packaged in `ℝ≥0`. -/
def rmsLipModulus {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : Ω → Ξ) (C : Ξ → ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (∫ ω, C (ξ ω) ^ 2 ∂P), Real.sqrt_nonneg _⟩

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».rmsLipModulus`. -/
theorem rmsLipModulus_def {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : Ω → Ξ) (C : Ξ → ℝ) :
    rmsLipModulus P ξ C = ⟨Real.sqrt (∫ ω, C (ξ ω) ^ 2 ∂P), Real.sqrt_nonneg _⟩ := rfl

/-- Real coercion formula for `Papers.«arxiv-2205.01633».rmsLipModulus`. -/
@[simp, grind =]
theorem coe_rmsLipModulus {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : Ω → Ξ) (C : Ξ → ℝ) :
    (rmsLipModulus P ξ C : ℝ) = Real.sqrt (∫ ω, C (ξ ω) ^ 2 ∂P) := rfl

/-- Squared coercion identity `(rmsLipModulus P ξ C : ℝ) ^ 2 = ∫ ω, C (ξ ω) ^ 2 ∂P`. -/
theorem sq_coe_rmsLipModulus {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : Ω → Ξ) (C : Ξ → ℝ) :
    (rmsLipModulus P ξ C : ℝ) ^ 2 = ∫ ω, C (ξ ω) ^ 2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **`L^2` Lipschitz bound on `Optimization.expectedObjective`**: on a probability space `P`,
under `IsStochasticWeaklyConvex P F ξ ρ C`, any `L : ℝ≥0` satisfying
`∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2` is a global Lipschitz constant of
`Optimization.expectedObjective P F ξ`. -/
theorem lipschitzWith_expectedObj_of_sq_le {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {L : ℝ≥0}
    (hL : ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) :
    LipschitzWith L (Optimization.expectedObjective P F ξ) := by
  have hC_abs_lp : MemLp (fun ω ↦ |C (ξ ω)|) 2 P := h.memLp_lipModulus_comp.abs
  have hC_abs_int : Integrable (fun ω ↦ |C (ξ ω)|) P := hC_abs_lp.integrable one_le_two
  have hlip_abs : ∀ᵐ ω ∂P, ∀ x₁ x₂ : E, |F x₁ (ξ ω) - F x₂ (ξ ω)| ≤ |C (ξ ω)| * ‖x₁ - x₂‖ := by
    filter_upwards [h.ae_lipschitz_comp] with ω hω x₁ x₂
    exact (hω x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hlip_l1 := lipschitzWith_expectedObj_of_integrable h.integrable_eval hC_abs_int hlip_abs
  refine hlip_l1.weaken (NNReal.coe_le_coe.1 ?_)
  change ∫ ω, |C (ξ ω)| ∂P ≤ (L : ℝ)
  have hvar : 0 ≤ variance (fun ω ↦ |C (ξ ω)|) P := variance_nonneg _ _
  rw [variance_eq_sub hC_abs_lp] at hvar
  have hsq_le : (∫ ω, |C (ξ ω)| ∂P) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have hsub : 0 ≤ (∫ ω, C (ξ ω) ^ 2 ∂P) - (∫ ω, |C (ξ ω)| ∂P) ^ 2 := by
      simpa only [Pi.pow_apply, sq_abs] using hvar
    linarith
  exact (abs_le_of_sq_le_sq' hsq_le L.coe_nonneg).2

/-- On a probability space `P`, `IsStochasticWeaklyConvex P F ξ ρ C` implies that
`Optimization.expectedObjective P F ξ` is globally Lipschitz with constant
`rmsLipModulus P ξ C`. -/
theorem IsStochasticWeaklyConvex.lipschitzWith_rmsLipModulus {E Ω Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) :
    LipschitzWith (rmsLipModulus P ξ C) (Optimization.expectedObjective P F ξ) :=
  lipschitzWith_expectedObj_of_sq_le h (sq_coe_rmsLipModulus P ξ C).symm.le

end ExpectedObjLipschitz

/-! #### Properties of the Gaussian-Smoothed Expected Objective -/

section GaussianSmoothingOracle

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Under `IsStochasticWeaklyConvex P F ξ ρ C` and
`LipschitzWith L (Optimization.expectedObjective P F ξ)`, the Gaussian-smoothed objective
`gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)` is `ρ`-weakly convex. -/
theorem IsStochasticWeaklyConvex.isWeaklyConvex_gaussianSmoothedFun
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {L : ℝ≥0}
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ)) (μ : ℝ) :
    IsWeaklyConvex ρ
      (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) :=
  h.isWeaklyConvex_expectedObj.gaussianSmoothedFun hf_lip μ

/-- Under `LipschitzWith L (Optimization.expectedObjective P F ξ)`, there exists `L_μ ≤ L` such that
`gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)` is `L_μ`-Lipschitz (and in particular
`L`-Lipschitz). -/
theorem IsStochasticWeaklyConvex.exists_le_and_lipschitzWith_gaussianSmoothedFun
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {L : ℝ≥0}
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ)) (μ : ℝ) :
    IsWeaklyConvex ρ
        (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) ∧
      LipschitzWith L
        (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) ∧
      ∃ L_μ : ℝ≥0, L_μ ≤ L ∧
        LipschitzWith L_μ
          (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) :=
  ⟨h.isWeaklyConvex_gaussianSmoothedFun hf_lip μ, lipschitzWith_gaussianSmoothedFun hf_lip μ,
    L, le_rfl, lipschitzWith_gaussianSmoothedFun hf_lip μ⟩

/-- Uniform approximation error of the Gaussian-smoothed expected objective for `0 ≤ μ`:
`|gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ) x -
  Optimization.expectedObjective P F ξ x| ≤ μ * L * √(finrank ℝ E)`. -/
theorem IsStochasticWeaklyConvex.abs_gaussianSmoothedFun_expectedObj_sub_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {L : ℝ≥0}
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ)) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    0 ≤ ρ ∧
      |NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ) x -
          Optimization.expectedObjective P F ξ x| ≤
        μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) :=
  ⟨h.rho_nonneg, abs_gaussianSmoothedFun_sub_le_of_nonneg hf_lip hμ x⟩

/-- Continuous differentiability (`C^1`) of
`gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)` for `0 < μ`. -/
theorem IsStochasticWeaklyConvex.contDiff_gaussianSmoothedFun_expectedObj
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1
      (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) :=
  contDiff_gaussianSmoothedFun h.lipschitzWith_rmsLipModulus hμ

/-- `(L / μ)`-Lipschitz continuity of
`∇ (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ))` for `0 < μ` and any Lipschitz
modulus `L` of `Optimization.expectedObjective P F ξ`. -/
theorem IsStochasticWeaklyConvex.lipschitzWith_grad_gaussianSmoothed_expectedObj
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {L : ℝ≥0}
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ)) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ ρ ∧
      LipschitzWith (L / ⟨μ, hμ.le⟩)
        (∇ (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ))) :=
  ⟨h.rho_nonneg, lipschitzWith_gradient_gaussianSmoothedFun hf_lip hμ⟩

/-- Centered one-point Gaussian expectation representation of
`∇ (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) x` for `0 < μ`. -/
theorem IsStochasticWeaklyConvex.grad_gaussianSmoothed_expectedObj_eq_onePoint
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) x =
      ∫ u : E, gaussianOnePointEst (Optimization.expectedObjective P F ξ) μ x u ∂stdGaussian E :=
  gradient_gaussianSmoothedFun h.lipschitzWith_rmsLipModulus hμ x

/-- Joint `(U, ξ)` unbiasedness of the stochastic zeroth-order one-point gradient estimator for
`0 < μ` when `U` has law `stdGaussian E` under `P` and `IndepFun U ξ P`. -/
theorem IsStochasticWeaklyConvex.grad_gaussianSmoothed_expectedObj_eq_bivariate
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    {U : Ω → E} (hU : HasLaw U (stdGaussian E) P) (hindep : IndepFun U ξ P)
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (NonsmoothOptimization.gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) x =
      ∫ ω, μ⁻¹ • (F (x + μ • U ω) (ξ ω) - F x (ξ ω)) • U ω ∂P := by
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 : (P.map U) Set.univ = 1 := by rw [hU.map_eq]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable hU.aemeasurable MeasurableSet.univ, preimage_univ] at h1
  exact (integral_bivariate_onePointEst_eq_gradient_gaussianSmoothedFun
    h.measurable_uncurry hU h.aemeasurable_xi hindep h.integrable_eval
    h.memLp_lipModulus_comp h.ae_lipschitz_comp hμ x).symm

/-- **Second-moment bound on the stochastic one-point zeroth-order gradient estimator**: under
`IsStochasticWeaklyConvex P F ξ ρ C`, `∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2`, `0 < μ`,
`HasLaw U (stdGaussian E) P`, and `IndepFun U ξ P`,
`∫ ω, ‖μ⁻¹ • (F (x + μ • U ω) (ξ ω) - F x (ξ ω)) • U ω‖ ^ 2 ∂P ≤ (d ^ 2 + 2 * d) * L ^ 2`. -/
theorem IsStochasticWeaklyConvex.integral_norm_onePointEst_sq_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {L : ℝ≥0}
    (hC_sq : ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    {U : Ω → E} (hU : HasLaw U (stdGaussian E) P) (hindep : IndepFun U ξ P)
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∫ ω, ‖μ⁻¹ • (F (x + μ • U ω) (ξ ω) - F x (ξ ω)) • U ω‖ ^ 2 ∂P ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 :=
  integral_norm_bivariate_onePointEst_sq_le h.measurable_uncurry hU h.aemeasurable_xi hindep
    h.memLp_lipModulus_comp hC_sq h.ae_lipschitz_comp hμ x

end GaussianSmoothingOracle

/-! #### Rademacher Oracle Separation and Nonconvexity Examples -/

section Erratum2AndWitnesses

private lemma integral_coord_zero_sq_stdGaussian (n : ℕ) [NeZero n] :
    ∫ u : EuclideanSpace ℝ (Fin n), (u 0) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) e₀
  have hℓ : MemLp ℓ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine (memLp_two_iff_integrable_sq ℓ.continuous.aestronglyMeasurable).2 ?_
    refine ((integrable_pow_norm_stdGaussian (E := EuclideanSpace ℝ (Fin n)) 2).const_mul
      (‖ℓ‖ ^ 2)).mono' (ℓ.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs (ℓ u),
      ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (ℓ.le_opNorm u) 2
  have hv := variance_dual_stdGaussian ℓ
  rw [variance_eq_sub hℓ, integral_strongDual_stdGaussian, zero_pow two_ne_zero, sub_zero,
    LinearIsometryEquiv.norm_map] at hv
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hℓ_apply : ∀ u : EuclideanSpace ℝ (Fin n), ℓ u = u 0 := fun u ↦ by
    change ⟪e₀, u⟫ = u 0
    rw [PiLp.inner_apply]
    simp [e₀]
  simpa only [Pi.pow_apply, hℓ_apply, he₀_norm, one_pow] using hv

/-- **Rademacher zero-mean linear oracle separation**: for every `n ≥ 1` (`[NeZero n]`) and every
`μ > 0`, on the product probability space
`P = (stdGaussian (EuclideanSpace ℝ (Fin n))).prod TauCeti.Probability.rademacherMeasure` with
`U = Prod.fst`, `ξ = Prod.snd`, `F x z = z * x 0`, `C z = 1`, and `L = (n + 1 : ℝ≥0)⁻¹`:
1. `IsStochasticWeaklyConvex P F ξ 0 C` holds with `∀ z : ℝ, 0 < C z`,
   `Optimization.expectedObjective P F ξ = 0`, `0 < (L : ℝ)`, and
   `LipschitzWith L (Optimization.expectedObjective P F ξ)`;
2. `HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P`, `IndepFun U ξ P`, and
   `P.map ξ = TauCeti.Probability.rademacherMeasure`;
3. Yet `((finrank ℝ E) ^ 2 + 2 * (finrank ℝ E)) * L ^ 2 < ∫ ω, ‖μ⁻¹ • (F (0 + μ • U ω) (ξ ω) -
   F 0 (ξ ω)) • U ω‖ ^ 2 ∂P`, showing that the second moment of the stochastic one-point estimator
   cannot be controlled solely by a Lipschitz constant of `Optimization.expectedObjective P F ξ`. -/
theorem exists_rademacher_erratum_onePointEst_sq_gt (n : ℕ) [NeZero n] {μ : ℝ} (hμ : 0 < μ) :
    let E := EuclideanSpace ℝ (Fin n)
    let P : Measure (E × ℝ) := (stdGaussian E).prod TauCeti.Probability.rademacherMeasure
    let U : E × ℝ → E := Prod.fst
    let ξ : E × ℝ → ℝ := Prod.snd
    let F : E → ℝ → ℝ := fun x z ↦ z * x 0
    let C : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
    IsProbabilityMeasure P ∧
      HasLaw U (stdGaussian E) P ∧
      IndepFun U ξ P ∧
      P.map ξ = TauCeti.Probability.rademacherMeasure ∧
      IsStochasticWeaklyConvex P F ξ 0 C ∧
      (∀ z : ℝ, 0 < C z) ∧
      Optimization.expectedObjective P F ξ = 0 ∧
      0 < (L : ℝ) ∧
      LipschitzWith L (Optimization.expectedObjective P F ξ) ∧
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 <
        ∫ ω, ‖μ⁻¹ • (F (0 + μ • U ω) (ξ ω) - F 0 (ξ ω)) • U ω‖ ^ 2 ∂P := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin n)
  set P : Measure (E × ℝ) := (stdGaussian E).prod TauCeti.Probability.rademacherMeasure
  set U : E × ℝ → E := Prod.fst
  set ξ : E × ℝ → ℝ := Prod.snd
  set F : E → ℝ → ℝ := fun x z ↦ z * x 0
  set C : ℝ → ℝ := fun _ ↦ 1
  set L : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hprob : IsProbabilityMeasure P := inferInstance
  have hU_law : HasLaw U (stdGaussian E) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, U, Measure.map_fst_prod]⟩
  have hindep : IndepFun U ξ P := indepFun_prod measurable_id measurable_id
  have hmap_xi : P.map ξ = TauCeti.Probability.rademacherMeasure := by
    simp [P, ξ, Measure.map_snd_prod]
  have hF_meas : Measurable (Function.uncurry F) :=
    (continuous_snd.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp
      continuous_fst)).measurable
  have hae_rad : ∀ᵐ z ∂TauCeti.Probability.rademacherMeasure, z = 1 ∨ z = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hae_xi : ∀ᵐ ω ∂P, ξ ω = 1 ∨ ξ ω = -1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hmap_xi ▸ hae_rad)
  have hF_lp : ∀ x : E, MemLp (fun ω ↦ F x (ξ ω)) 2 P := fun x ↦ by
    refine MemLp.of_bound
      (hF_meas.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable |x 0| ?_
    filter_upwards [hae_xi] with ω hω
    rcases hω with h1 | h1 <;> simp [F, h1]
  have hexp_zero : Optimization.expectedObjective P F ξ = 0 := by
    ext x
    rw [expectedObjective_eq_integral_map measurable_snd.aemeasurable x
      (measurable_id.mul_const (x 0)), hmap_xi, TauCeti.Probability.integral_rademacherMeasure]
    simp only [F, Pi.zero_apply, smul_eq_mul]
    ring
  have hswc : IsStochasticWeaklyConvex P F ξ 0 C := by
    refine ⟨hF_meas, measurable_snd.aemeasurable, hF_lp, le_rfl, ?_, memLp_const 1, ?_⟩
    · rw [hexp_zero]
      simpa [isWeaklyConvex_iff] using
        convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set E))
    · rw [hmap_xi]
      filter_upwards [hae_rad] with z hz x₁ x₂
      have habs_z : |z| = 1 := by rcases hz with rfl | rfl <;> simp
      calc |F x₁ z - F x₂ z|
          = |z| * |(x₁ - x₂) 0| := by
            dsimp only [F]
            rw [← mul_sub, abs_mul, PiLp.sub_apply]
        _ ≤ 1 * ‖x₁ - x₂‖ := by
            rw [habs_z, one_mul, one_mul, ← Real.norm_eq_abs]
            exact PiLp.norm_apply_le (x₁ - x₂) 0
  have hL_pos : 0 < (L : ℝ) := by
    simp only [L, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    positivity
  have hL_lip : LipschitzWith L (Optimization.expectedObjective P F ξ) := by
    rw [hexp_zero]
    exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [Pi.zero_apply, dist_self]; positivity
  have h_est_ae : ∀ᵐ ω ∂P,
      ‖μ⁻¹ • (F (0 + μ • U ω) (ξ ω) - F 0 (ξ ω)) • U ω‖ ^ 2 = (ω.1 0) ^ 2 * ‖ω.1‖ ^ 2 := by
    filter_upwards [hae_xi] with ω hω
    have hsq_z : (ξ ω) ^ 2 = 1 := by rcases hω with h1 | h1 <;> simp [h1]
    simp only [F, U, zero_add, PiLp.zero_apply, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hμ, abs_mul, mul_pow, inv_pow, sq_abs]
    rw [hsq_z, PiLp.smul_apply, smul_eq_mul]
    field_simp [hμ.ne']
  have hu0_sq : ∀ u : E, (u 0) ^ 2 ≤ ‖u‖ ^ 2 := fun u ↦ by
    have h := PiLp.norm_apply_le u 0
    rw [Real.norm_eq_abs] at h
    exact (sq_abs (u 0)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hu_int : Integrable (fun u : E ↦ (u 0) ^ 2 * ‖u‖ ^ 2) (stdGaussian E) := by
    refine (integrable_pow_norm_stdGaussian (E := E) 4).mono'
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).pow 2).mul
        (continuous_norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (u 0) ^ 2 * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hu0_sq u) (sq_nonneg _)
      _ = ‖u‖ ^ 4 := by ring
  have hint_prod :
      ∫ ω, (ω.1 0) ^ 2 * ‖ω.1‖ ^ 2 ∂P = ∫ u : E, (u 0) ^ 2 * ‖u‖ ^ 2 ∂stdGaussian E := by
    change ∫ ω, (fun u : E ↦ (u 0) ^ 2 * ‖u‖ ^ 2) (U ω) ∂P = _
    have hasm : AEStronglyMeasurable (fun u : E ↦ (u 0) ^ 2 * ‖u‖ ^ 2) (P.map U) :=
      hU_law.map_eq ▸ hu_int.aestronglyMeasurable
    exact (integral_map hU_law.aemeasurable hasm).symm.trans (by rw [hU_law.map_eq])
  have hge_one : 1 ≤ ∫ u : E, (u 0) ^ 2 * ‖u‖ ^ 2 ∂stdGaussian E := by
    have hu0_int : Integrable (fun u : E ↦ 2 * (u 0) ^ 2) (stdGaussian E) := by
      refine ((integrable_pow_norm_stdGaussian (E := E) 2).const_mul 2).mono'
        (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).pow
          2)).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [hu0_sq u]
    have hpt : ∀ u : E, 2 * (u 0) ^ 2 - 1 ≤ (u 0) ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
      have h4 : (u 0) ^ 4 ≤ (u 0) ^ 2 * ‖u‖ ^ 2 := by
        calc (u 0) ^ 4 = (u 0) ^ 2 * (u 0) ^ 2 := by ring
          _ ≤ (u 0) ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left (hu0_sq u) (sq_nonneg _)
      nlinarith [sq_nonneg ((u 0) ^ 2 - 1)]
    have hmono := integral_mono (hu0_int.sub (integrable_const 1)) hu_int hpt
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub hu0_int (integrable_const 1), integral_const_mul,
      integral_coord_zero_sq_stdGaussian n, integral_const, probReal_univ, smul_eq_mul, mul_one,
      mul_one] at hmono
    linarith
  have hstrict :
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 < 1 := by
    rw [finrank_euclideanSpace_fin]
    simp only [L, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, inv_pow]
    rw [mul_inv_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hprob, hU_law, hindep, hmap_xi, hswc, fun _ ↦ zero_lt_one, hexp_zero, hL_pos, hL_lip, ?_⟩
  rw [integral_congr_ae h_est_ae, hint_prod]
  exact hstrict.trans_le hge_one

/-- On any nontrivial Borel real inner product space `E`, there exists a probability space and a
random integrand satisfying `IsStochasticWeaklyConvex` with modulus `1` whose expected objective is
not convex on `E`. -/
theorem exists_nontrivial_isStochasticWeaklyConvex (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    ∃ (P : Measure ℝ) (F : E → ℝ → ℝ) (ξ : ℝ → ℝ) (C : ℝ → ℝ),
      IsProbabilityMeasure P ∧
        IsStochasticWeaklyConvex P F ξ 1 C ∧
        ¬ ConvexOn ℝ Set.univ (Optimization.expectedObjective P F ξ) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let F : E → ℝ → ℝ := fun x z ↦ z * ‖x‖ - (1 / 2) * min 1 (‖x‖ ^ 2)
  let ξ : ℝ → ℝ := id
  let C : ℝ → ℝ := fun _ ↦ 2
  have hprob : IsProbabilityMeasure P := inferInstance
  have hae_rad : ∀ᵐ z ∂TauCeti.Probability.rademacherMeasure, z = 1 ∨ z = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Continuous.measurable ?_
    exact (continuous_snd.mul continuous_fst.norm).sub
      (continuous_const.mul (continuous_const.min (continuous_fst.norm.pow 2)))
  have hexp :
      Optimization.expectedObjective P F ξ = fun x : E ↦ -(1 / 2) * min 1 (‖x‖ ^ 2) := by
    ext x
    have hint1 : Integrable (fun z : ℝ ↦ z * ‖x‖) P :=
      TauCeti.Probability.integrable_rademacherMeasure _
    rw [Optimization.expectedObjective_apply, show (fun ω : ℝ ↦ F x (ξ ω)) =
        fun z : ℝ ↦ z * ‖x‖ - (1 / 2) * min 1 (‖x‖ ^ 2) from rfl,
      integral_sub hint1 (integrable_const _), TauCeti.Probability.integral_rademacherMeasure,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp only [smul_eq_mul]
    ring
  have hwc : IsWeaklyConvex 1 (Optimization.expectedObjective P F ξ) := by
    rw [hexp, isWeaklyConvex_iff]
    have heq : (fun x : E ↦ -(1 / 2) * min 1 (‖x‖ ^ 2) + (1 / 2) * ‖x‖ ^ 2) =
        fun x : E ↦ max ((1 / 2) * ‖x‖ ^ 2 - 1 / 2) 0 := by
      ext x
      rcases le_total 1 (‖x‖ ^ 2) with hle | hle
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hle, max_eq_right (by linarith)]; ring
    rw [heq]
    have hnorm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
      have h0 : IsWeaklyConvex 2 (fun _ : E ↦ (0 : ℝ)) :=
        (convexOn_const (0 : ℝ) convex_univ).isWeaklyConvexOn (by norm_num)
      simpa [isWeaklyConvex_iff] using h0
    convert ((hnorm_sq.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add_const (-1 / 2)).sup
        (convexOn_const 0 convex_univ) using 1
    ext x
    simp only [Pi.sup_apply, Pi.add_apply, smul_eq_mul]
    ring_nf
  have hnot_cvx : ¬ ConvexOn ℝ Set.univ (Optimization.expectedObjective P F ξ) := by
    rw [hexp]
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    set e : E := ‖u‖⁻¹ • u
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hu_pos).le, inv_mul_cancel₀ hu_pos.ne']
    intro hcvx
    have hc := hcvx.2 (mem_univ e) (mem_univ (-e)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_neg, ← sub_eq_add_neg, sub_self, norm_zero, norm_neg, he_norm,
      smul_eq_mul] at hc
    norm_num at hc
  have hF_lp : ∀ x : E, MemLp (fun ω ↦ F x (ξ ω)) 2 P := fun x ↦ by
    refine MemLp.of_bound
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (‖x‖ + 1) ?_
    filter_upwards [hae_rad] with z hz
    have hz1 : |z * ‖x‖| = ‖x‖ := by rcases hz with rfl | rfl <;> simp
    have hmin_bd : |(1 / 2 : ℝ) * min 1 (‖x‖ ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (le_min zero_le_one (sq_nonneg _)))]
      linarith [min_le_left (1 : ℝ) (‖x‖ ^ 2)]
    rw [Real.norm_eq_abs]
    calc |F x z| ≤ |z * ‖x‖| + |(1 / 2 : ℝ) * min 1 (‖x‖ ^ 2)| := abs_sub _ _
      _ ≤ ‖x‖ + 1 := by linarith
  have hlip_min : ∀ x₁ x₂ : E,
      |(1 / 2 : ℝ) * min 1 (‖x₁‖ ^ 2) - (1 / 2 : ℝ) * min 1 (‖x₂‖ ^ 2)| ≤ ‖x₁ - x₂‖ := by
    intro x₁ x₂
    wlog hle : ‖x₂‖ ≤ ‖x₁‖ generalizing x₁ x₂
    · rw [abs_sub_comm, norm_sub_rev]
      exact this x₂ x₁ (le_of_not_ge hle)
    have hsq_le : ‖x₂‖ ^ 2 ≤ ‖x₁‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmin_le : min 1 (‖x₂‖ ^ 2) ≤ min 1 (‖x₁‖ ^ 2) := min_le_min_left 1 hsq_le
    rw [← mul_sub, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hmin_le))]
    have hdiff_norm : ‖x₁‖ - ‖x₂‖ ≤ ‖x₁ - x₂‖ :=
      (le_abs_self _).trans (abs_norm_sub_norm_le x₁ x₂)
    by_cases hx₂ : 1 ≤ ‖x₂‖
    · have hx₂_sq : 1 ≤ ‖x₂‖ ^ 2 := by nlinarith
      rw [min_eq_left (hx₂_sq.trans hsq_le), min_eq_left hx₂_sq]
      simp
    · push Not at hx₂
      by_cases hx₁ : 1 ≤ ‖x₁‖
      · have hx₁_sq : 1 ≤ ‖x₁‖ ^ 2 := by nlinarith
        rw [min_eq_left hx₁_sq, min_eq_right (by nlinarith [norm_nonneg x₂] : ‖x₂‖ ^ 2 ≤ 1)]
        have h1 : 1 - ‖x₂‖ ^ 2 = (1 + ‖x₂‖) * (1 - ‖x₂‖) := by ring
        have h2 : 1 - ‖x₂‖ ≤ ‖x₁‖ - ‖x₂‖ := by linarith
        have h3 : (1 + ‖x₂‖) * (1 - ‖x₂‖) ≤ 2 * (‖x₁‖ - ‖x₂‖) :=
          calc (1 + ‖x₂‖) * (1 - ‖x₂‖)
              ≤ 2 * (1 - ‖x₂‖) := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg x₂])
                (by linarith)
            _ ≤ 2 * (‖x₁‖ - ‖x₂‖) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        linarith
      · push Not at hx₁
        rw [min_eq_right (by nlinarith [norm_nonneg x₁] : ‖x₁‖ ^ 2 ≤ 1),
          min_eq_right (by nlinarith [norm_nonneg x₂] : ‖x₂‖ ^ 2 ≤ 1)]
        have h1 : ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 = (‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖) := by ring
        have h2 : (‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖) ≤ 2 * (‖x₁‖ - ‖x₂‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hle)
        linarith
  refine ⟨P, F, ξ, C, hprob, ⟨hF_meas, measurable_id.aemeasurable, hF_lp, zero_le_one, hwc,
    memLp_const 2, ?_⟩, hnot_cvx⟩
  rw [Measure.map_id]
  filter_upwards [hae_rad] with z hz x₁ x₂
  have hz_abs : |z| = 1 := by rcases hz with rfl | rfl <;> simp
  calc |F x₁ z - F x₂ z|
      = |(z * ‖x₁‖ - z * ‖x₂‖) -
          ((1 / 2 : ℝ) * min 1 (‖x₁‖ ^ 2) - (1 / 2 : ℝ) * min 1 (‖x₂‖ ^ 2))| := by
        dsimp only [F]; ring_nf
    _ ≤ |z * ‖x₁‖ - z * ‖x₂‖| +
          |(1 / 2 : ℝ) * min 1 (‖x₁‖ ^ 2) - (1 / 2 : ℝ) * min 1 (‖x₂‖ ^ 2)| := abs_sub _ _
    _ ≤ ‖x₁ - x₂‖ + ‖x₁ - x₂‖ := by
        refine add_le_add ?_ (hlip_min x₁ x₂)
        rw [← mul_sub, abs_mul, hz_abs, one_mul]
        exact abs_norm_sub_norm_le x₁ x₂
    _ = C z * ‖x₁ - x₂‖ := by dsimp only [C]; ring

/-- On any nontrivial Borel real inner product space `E`, the deterministic Lipschitz integrand
`F(x, z) = -‖x‖` fails `IsStochasticWeaklyConvex` for every modulus `ρ : ℝ` and `C : ℝ → ℝ`. -/
theorem exists_nontrivial_not_isStochasticWeaklyConvex (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    ∃ (P : Measure ℝ) (F : E → ℝ → ℝ) (ξ : ℝ → ℝ),
      IsProbabilityMeasure P ∧
        Measurable (Function.uncurry F) ∧
        ∀ (ρ : ℝ) (C : ℝ → ℝ), ¬ IsStochasticWeaklyConvex P F ξ ρ C := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let F : E → ℝ → ℝ := fun x _ ↦ -‖x‖
  let ξ : ℝ → ℝ := id
  refine ⟨P, F, ξ, inferInstance, continuous_fst.norm.neg.measurable, fun ρ C h ↦ ?_⟩
  have hexp : Optimization.expectedObjective P F ξ = fun x : E ↦ -‖x‖ := by
    ext x
    simp [Optimization.expectedObjective_apply, F]
  have hwc := h.isWeaklyConvex_expectedObj
  rw [hexp] at hwc
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let t : ℝ := 1 / ((|ρ| + 1) * ‖u‖)
  have ht_pos : 0 < t := by positivity
  have hc := (isWeaklyConvex_iff_secant.1 hwc) (t • u) (-(t • u)) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (t • u) + (1 / 2 : ℝ) • (-(t • u)) = 0 by rw [smul_neg, add_neg_cancel],
    show t • u - -(t • u) = (2 * t) • u by module, norm_zero, norm_neg, norm_smul, norm_smul,
    Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t)] at hc
  have hle : ρ / 2 * (t * ‖u‖) ≤ 1 / 2 := by
    rw [show t * ‖u‖ = 1 / (|ρ| + 1) by dsimp [t]; field_simp]
    have h1 : |ρ| / (|ρ| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [abs_nonneg ρ])
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (by positivity : 0 ≤ (|ρ| + 1)⁻¹)
    linarith [show ρ / 2 * (1 / (|ρ| + 1)) = (ρ * (|ρ| + 1)⁻¹) / 2 by ring,
      show |ρ| / (|ρ| + 1) / 2 = (|ρ| * (|ρ| + 1)⁻¹) / 2 by ring]
  nlinarith [mul_pos ht_pos hu_pos]

end Erratum2AndWitnesses

/-! ### 4. Proximal Point and Moreau Envelope Bridges -/

section ProximalAndMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unique proximal attainment for `compositeObj f r` when `0 < γ` and `(γ : ℝ) * ρ < 1`. -/
theorem existsUnique_mem_moreauYosidaResolvent_compositeObj_of_mul_lt_one
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (u : E) :
    ∃! x : E, x ∈ TauCeti.moreauYosidaResolvent (compositeObj f r) γ u :=
  existsUnique_mem_moreauYosidaResolvent_compositeObj hf hcont.lowerSemicontinuous hr hγ
    (by linarith) u

/-- Moreau envelope attainment formula for `compositeObj f r` at
`proximalMap (compositeObj f r) γ u` when `0 < γ` and `(γ : ℝ) * ρ < 1`. -/
theorem moreauEnvelope_compositeObj_eq_of_mul_lt_one
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (u : E) :
    TauCeti.moreauEnvelope (compositeObj f r) γ u =
      f (TauCeti.proximalMap (compositeObj f r) γ u) +
        (r (TauCeti.proximalMap (compositeObj f r) γ u)).toReal +
        (2 * (γ : ℝ))⁻¹ * ‖TauCeti.proximalMap (compositeObj f r) γ u - u‖ ^ 2 := by
  rw [moreauEnvelope_compositeObj_eq_add_div hf hcont.lowerSemicontinuous hr hγ (by linarith) u,
    norm_sub_rev, div_eq_inv_mul]

/-- Continuous differentiability (`C^1`) of the composite Moreau envelope
`TauCeti.moreauEnvelope (compositeObj f r) γ` when `0 < γ` and `(γ : ℝ) * ρ < 1`. -/
theorem contDiff_moreauEnvelope_compositeObj_of_mul_lt_one
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope (compositeObj f r) γ) := by
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by linarith
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_moreauEnvelope_compositeObj hf hcont.lowerSemicontinuous hr hγ hργ, ?_⟩
  rw [← toDual_comp_gradient]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp
    (lipschitzWith_gradient_moreauEnvelope_compositeObj hf hcont.lowerSemicontinuous hr hγ
      hργ).continuous

/-- Gradient formula `∇ (moreauEnvelope (compositeObj f r) γ) u =
(γ : ℝ)⁻¹ • (u - proximalMap (compositeObj f r) γ u)` when `0 < γ` and `(γ : ℝ) * ρ < 1`. -/
theorem gradient_moreauEnvelope_compositeObj_of_mul_lt_one
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (u : E) :
    ∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) u =
      (γ : ℝ)⁻¹ • (u - TauCeti.proximalMap (compositeObj f r) γ u) :=
  gradient_moreauEnvelope_compositeObj hf hcont.lowerSemicontinuous hr hγ (by linarith) u

/-- Interval specialization `(γ : ℝ) ∈ Set.Ioo 0 ρ⁻¹` (`0 < ρ`): the composite Moreau envelope is
continuously differentiable with gradient `γ⁻¹ • (u - proximalMap (compositeObj f r) γ u)`. -/
theorem contDiff_and_gradient_moreauEnvelope_compositeObj_of_mem_Ioo
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hρ : 0 < ρ) (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hr : IsClosedConvexProper r)
    (hγ_mem : (γ : ℝ) ∈ Set.Ioo 0 ρ⁻¹) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope (compositeObj f r) γ) ∧
      ∀ u : E, ∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) u =
        (γ : ℝ)⁻¹ • (u - TauCeti.proximalMap (compositeObj f r) γ u) := by
  have hγ : 0 < γ := NNReal.coe_pos.1 hγ_mem.1
  have hγρ : (γ : ℝ) * ρ < 1 := by
    have hmul := mul_lt_mul_of_pos_right hγ_mem.2 hρ
    rwa [inv_mul_cancel₀ hρ.ne'] at hmul
  exact ⟨contDiff_moreauEnvelope_compositeObj_of_mul_lt_one hf hcont hr hγ hγρ,
    gradient_moreauEnvelope_compositeObj_of_mul_lt_one hf hcont hr hγ hγρ⟩

end ProximalAndMoreau

end Papers.arxiv_2205_01633
