module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2201_05250.SufficientConditionsRefinements
public import Papers.arxiv_2201_05250.OptimalityRegularity

import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Enhanced Proximal Composite Algorithm: Subproblem Optimality and Outer Convergence

This module formalizes the Enhanced Proximal Composite Algorithm (EPCA) subproblems, Step 4 and
Step 5 residual validity, and outer-loop subsequential convergence from Section 4 of Johannes O.
Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`, lines
674–754; bounded-sublevel backtracking and finite inner-loop termination continue in
`Papers.arxiv_2201_05250.ProximalAlgorithmTermination`):

1. **EPCA primitives and Step 2 subproblem solvability & optimality**: linearized inner mapping
   `epcaLinearizedMap`, strongly convex Step 2 objective `epcaSubproblemObj`, existence and
   uniqueness of the Step 2 minimizer, linearized descent bound, and first-order multiplier
   optimality condition.
2. **Step 4 and Step 5 residual validity**: `IsEpcaStep4Output`, `epcaStep5PrimalRes`,
   `epcaStep5DualRes`, `IsEpcaOuterOutput`, exact zero-inclusion in Step 4, residual inclusion in
   Step 5, and `δν`-approximate generalized-equation membership in `approxSolSet`.
3. **Subsequential convergence of outer EPCA iterates**: primal feasibility, objective `liminf`
   inequality, and limit multiplier stationarity along any convergent subsequence (non-degenerate
   intended-domain instantiation and finite inner-loop termination continue in
   `Papers.arxiv_2201_05250.ProximalAlgorithmTermination`).

## Main declarations

- `Papers.arxiv_2201_05250.epcaLinearizedMap`,
  `Papers.arxiv_2201_05250.epcaSubproblemObj`,
  `Papers.arxiv_2201_05250.existsUnique_epcaSubproblemObj_isMinOn`,
  `Papers.arxiv_2201_05250.epcaSubproblemObj_le_of_isMinOn`,
  `Papers.arxiv_2201_05250.exists_subdiff_and_normalCone_of_isMinOn_epcaSubproblemObj`.
- `Papers.arxiv_2201_05250.IsEpcaStep4Output`,
  `Papers.arxiv_2201_05250.epcaStep5PrimalRes`,
  `Papers.arxiv_2201_05250.epcaStep5DualRes`,
  `Papers.arxiv_2201_05250.IsEpcaOuterOutput`,
  `Papers.arxiv_2201_05250.IsEpcaOuterOutput.mem_approxSolSet`.
- `Papers.arxiv_2201_05250.epca_cluster_point_compositeOptMap_and_le_liminf`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 4 (`\eqref{eqn:proxalgderiv1}`, Steps 1–5, lines 684–725, 749–754):
  `adjoint_fderiv_apply_eq_sum_gradient`, `epcaLinearizedMap`, `epcaSubproblemObj`,
  `existsUnique_epcaSubproblemObj_isMinOn`, `epcaSubproblemObj_le_of_isMinOn`,
  `exists_subdiff_and_normalCone_of_isMinOn_epcaSubproblemObj`, `IsEpcaStep4Output`,
  `epcaStep5PrimalRes`, `epcaStep5DualRes`, `IsEpcaOuterOutput`, `exists_isEpcaStep4Output_of_eq`,
  `IsEpcaStep4Output.zero_mem_compositeOptMap`, `step5_residuals_mem_compositeOptMap`,
  `IsEpcaOuterOutput.fst_mem`, `IsEpcaOuterOutput.mem_approxSolSet`.
- Section 4 (, lines 732–739):
  `epca_cluster_point_compositeOptMap_and_le_liminf`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### EPCA Primitives, Step 2 Solvability, and Subproblem Optimality -/

section SubproblemAndValidity

variable {n m : ℕ}

private lemma contDiff_iff_forall_coord_ofLp {k : WithTop ℕ∞}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    ContDiff ℝ k Fν ↔ ∀ i : Fin m, ContDiff ℝ k (fun x ↦ (Fν x).ofLp i) := by
  refine ⟨fun hF i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF, fun hi ↦ ?_⟩
  have hsum : Fν = fun x ↦ ∑ i : Fin m, (Fν x).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext x j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact ContDiff.sum fun i _ ↦ (hi i).smul contDiff_const

private lemma inGamma0_coe_of_convexOn {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : InGamma0 (fun z ↦ (g z : EReal)) := by
  simpa using inGamma0_coe_add_charIndicator hg.locallyLipschitz.continuous hg
    (mem_univ (0 : EuclideanSpace ℝ (Fin d))) isClosed_univ convex_univ

private lemma nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : IsLocallyLipschitzAt g x) :
    (innerLimitingSubdiff (fun y ↦ (g y : EReal)) x).Nonempty := by
  have hne := hg.nonempty_clarkeGradSubdiff
  rwa [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hg, convexHull_nonempty_iff] at hne

/-- Jacobian adjoint representation on `EuclideanSpace`: for differentiable `Fν` at `xBar`,
`(fderiv ℝ Fν xBar)† y` equals the weighted coordinate-gradient sum
`∑ i, y_i • gradient (fun x ↦ (Fν x).ofLp i) xBar`. -/
theorem adjoint_fderiv_apply_eq_sum_gradient
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ Fν xBar)
    (y : EuclideanSpace ℝ (Fin m)) :
    ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) y =
      ∑ i : Fin m, y.ofLp i • gradient (fun x ↦ (Fν x).ofLp i) xBar := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : HasFDerivAt (fun x ↦ (Fν x).ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Fν xBar)) xBar :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp xBar hF.hasFDerivAt
  have hgrad : HasGradientAt (fun x ↦ (Fν x).ofLp i)
      (gradient (fun x ↦ (Fν x).ofLp i) xBar) xBar :=
    hcoord.differentiableAt.hasGradientAt
  have hf_eq : ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Fν xBar)) v =
      ⟪gradient (fun x ↦ (Fν x).ofLp i) xBar, v⟫_ℝ := by
    rw [← (hasGradientAt_iff_hasFDerivAt.1 hgrad).unique hcoord]; rfl
  change (fderiv ℝ Fν xBar v).ofLp i * y.ofLp i = _
  rw [real_inner_smul_left]
  have hproj : (fderiv ℝ Fν xBar v).ofLp i =
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Fν xBar)) v := rfl
  rw [hproj, hf_eq, mul_comm]

/-- First-order linearized inner mapping `Fν xBar + fderiv ℝ Fν xBar (x - xBar)` around `xBar`. -/
def epcaLinearizedMap (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Fν xBar + fderiv ℝ Fν xBar (x - xBar)

/-- Definitional unfolding of `epcaLinearizedMap`. -/
theorem epcaLinearizedMap_def (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar x : EuclideanSpace ℝ (Fin n)) :
    epcaLinearizedMap Fν xBar x = Fν xBar + fderiv ℝ Fν xBar (x - xBar) := rfl

@[simp] theorem epcaLinearizedMap_self (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    epcaLinearizedMap Fν xBar xBar = Fν xBar := by
  simp [epcaLinearizedMap]

/-- Composing a convex outer function `hν` with the affine model `epcaLinearizedMap Fν xBar`
preserves convexity on `Set.univ`. -/
theorem convexOn_comp_epcaLinearizedMap {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    (hhν : ConvexOn ℝ Set.univ hν) (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun x ↦ hν (epcaLinearizedMap Fν xBar x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : epcaLinearizedMap Fν xBar (a • x + b • y) =
      a • epcaLinearizedMap Fν xBar x + b • epcaLinearizedMap Fν xBar y := by
    simp only [epcaLinearizedMap]
    have hsub : a • x + b • y - xBar = a • (x - xBar) + b • (y - xBar) := by
      calc a • x + b • y - xBar = a • x + b • y - (a + b) • xBar := by rw [hab, one_smul]
        _ = a • (x - xBar) + b • (y - xBar) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul]
    calc Fν xBar + (a • fderiv ℝ Fν xBar (x - xBar) + b • fderiv ℝ Fν xBar (y - xBar))
        = (a + b) • Fν xBar + (a • fderiv ℝ Fν xBar (x - xBar) +
            b • fderiv ℝ Fν xBar (y - xBar)) := by rw [hab, one_smul]
      _ = a • (Fν xBar + fderiv ℝ Fν xBar (x - xBar)) +
            b • (Fν xBar + fderiv ℝ Fν xBar (y - xBar)) := by
          rw [add_smul, smul_add, smul_add]; abel
  dsimp only
  rw [haff]
  exact hhν.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Proximal linearized subproblem objective
`hν (epcaLinearizedMap Fν xBar x) + (1 / (2 * lam)) * ‖x - xBar‖ ^ 2`. -/
def epcaSubproblemObj (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hν (epcaLinearizedMap Fν xBar x) + (1 / (2 * lam)) * ‖x - xBar‖ ^ 2

/-- Definitional unfolding of `epcaSubproblemObj`. -/
theorem epcaSubproblemObj_def (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    epcaSubproblemObj hν Fν xBar lam x =
      hν (epcaLinearizedMap Fν xBar x) + (1 / (2 * lam)) * ‖x - xBar‖ ^ 2 := rfl

@[simp] theorem epcaSubproblemObj_self (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    epcaSubproblemObj hν Fν xBar lam xBar = hν (Fν xBar) := by
  simp [epcaSubproblemObj]

/-- Existence and uniqueness of the proximal linearized subproblem minimizer on a nonempty closed
convex constraint set `Xν` for `0 < lam`. -/
theorem existsUnique_epcaSubproblemObj_isMinOn {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ Xν ∧ IsMinOn (epcaSubproblemObj hν Fν xBar lam) Xν xStar := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ hν (epcaLinearizedMap Fν xBar x)
  have hg_conv : ConvexOn ℝ Set.univ g := convexOn_comp_epcaLinearizedMap hhν_conv Fν xBar
  have hg_g0 : InGamma0 (fun x ↦ (g x : EReal)) := inGamma0_coe_of_convexOn hg_conv
  obtain ⟨ξ, hξ⟩ := nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg_conv.locallyLipschitz xBar)
  have hξ_lb : ∀ x, g xBar - ‖ξ‖ * ‖x - xBar‖ ≤ g x := fun x ↦ by
    have hsub := ((mem_innerLimitingSubdiff_iff_of_inGamma0 hg_g0).1 hξ).2 x
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    have hcs : -‖ξ‖ * ‖x - xBar‖ ≤ ⟪ξ, x - xBar⟫_ℝ := by
      have h1 := abs_real_inner_le_norm ξ (x - xBar)
      linarith [(abs_le.1 h1).1]
    linarith
  obtain ⟨x₀, hx₀⟩ := hXν_ne
  let φ := epcaSubproblemObj hν Fν xBar lam
  have hφ_cont : Continuous φ :=
    (hg_conv.locallyLipschitz.continuous).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  let R : ℝ := max ‖x₀ - xBar‖ (max 1 (2 * lam * (‖ξ‖ + |φ x₀ - g xBar| + 1)))
  let K : Set (EuclideanSpace ℝ (Fin n)) := Xν ∩ Metric.closedBall xBar R
  have hx₀K : x₀ ∈ K := ⟨hx₀, Metric.mem_closedBall.2 (by
    rw [dist_eq_norm]; exact le_max_left ‖x₀ - xBar‖ _)⟩
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall xBar R).of_isClosed_subset (hXν_cl.inter Metric.isClosed_closedBall)
      inter_subset_right
  obtain ⟨xStar, ⟨hxStar_X, _⟩, hminK⟩ := hK_cpt.exists_isMinOn ⟨x₀, hx₀K⟩ hφ_cont.continuousOn
  have hminX : IsMinOn φ Xν xStar := fun x hxX ↦ by
    by_cases hxB : x ∈ Metric.closedBall xBar R
    · exact hminK ⟨hxX, hxB⟩
    · have hgt : R < ‖x - xBar‖ := not_le.1 fun hle ↦
        hxB (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
      have ht1 : 1 ≤ ‖x - xBar‖ :=
        ((le_max_left (1 : ℝ) _).trans (le_max_right ‖x₀ - xBar‖ _)).trans hgt.le
      have ht2 : 2 * lam * (‖ξ‖ + |φ x₀ - g xBar| + 1) < ‖x - xBar‖ :=
        (((le_max_right (1 : ℝ) _).trans (le_max_right ‖x₀ - xBar‖ _)).trans_lt hgt)
      have hdiv : ‖ξ‖ + |φ x₀ - g xBar| + 1 < ‖x - xBar‖ / (2 * lam) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hquad : φ x₀ < φ x := by
        have hlb := hξ_lb x
        have h1 : φ x₀ - g xBar ≤ |φ x₀ - g xBar| := le_abs_self _
        have h2 : |φ x₀ - g xBar| + 1 < ‖x - xBar‖ * (‖x - xBar‖ / (2 * lam) - ‖ξ‖) := by
          nlinarith [abs_nonneg (φ x₀ - g xBar)]
        have h3 : ‖x - xBar‖ * (‖x - xBar‖ / (2 * lam) - ‖ξ‖) =
            (1 / (2 * lam)) * ‖x - xBar‖ ^ 2 - ‖ξ‖ * ‖x - xBar‖ := by ring
        change φ x₀ < g x + (1 / (2 * lam)) * ‖x - xBar‖ ^ 2
        linarith
      exact (hminK hx₀K).trans hquad.le
  refine ⟨xStar, ⟨hxStar_X, hminX⟩, fun x' ⟨hx'_X, hmin'⟩ ↦ ?_⟩
  by_contra hne
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x' + (1 / 2 : ℝ) • xStar
  have hmid_X : mid ∈ Xν := hXν_conv hx'_X hxStar_X (by norm_num) (by norm_num) (by norm_num)
  have hg_mid : g mid ≤ (1 / 2 : ℝ) * g x' + (1 / 2 : ℝ) * g xStar := by
    simpa [mid, smul_eq_mul] using
      hg_conv.2 (mem_univ x') (mem_univ xStar) (by norm_num) (by norm_num) (by norm_num)
  have hnorm_mid : ‖mid - xBar‖ ^ 2 = (1 / 2 : ℝ) * ‖x' - xBar‖ ^ 2 +
      (1 / 2 : ℝ) * ‖xStar - xBar‖ ^ 2 - (1 / 4 : ℝ) * ‖x' - xStar‖ ^ 2 := by
    let u := x' - xBar
    let v := xStar - xBar
    have hmid_sub : mid - xBar = (1 / 2 : ℝ) • (u + v) := by
      dsimp [mid, u, v]; ext i; simp; ring
    have hdiff_uv : u - v = x' - xStar := by dsimp [u, v]; abel
    have hpar := parallelogram_law_with_norm ℝ u v
    rw [hmid_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      ← hdiff_uv]
    nlinarith [hpar]
  have hpos_diff : 0 < (1 / (2 * lam)) * ((1 / 4 : ℝ) * ‖x' - xStar‖ ^ 2) := by
    have hnx : 0 < ‖x' - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  have hφ_mid : φ mid < (1 / 2 : ℝ) * φ x' + (1 / 2 : ℝ) * φ xStar := by
    dsimp [φ, epcaSubproblemObj]
    rw [hnorm_mid]
    have hc : 0 < 1 / (2 * lam) := by positivity
    nlinarith
  have hle1 : φ xStar ≤ φ mid := hminX hmid_X
  have hle2 : φ x' ≤ φ xStar := hmin' hxStar_X
  linarith

/-- Descent comparison at the base point: when `xBar ∈ Xν`, any minimizer `xStar` of
`epcaSubproblemObj hν Fν xBar lam` on `Xν` satisfies
`hν (epcaLinearizedMap Fν xBar xStar) + (1 / (2 * lam)) * ‖xStar - xBar‖ ^ 2 ≤ hν (Fν xBar)`. -/
theorem epcaSubproblemObj_le_of_isMinOn {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar xStar : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hxBar : xBar ∈ Xν) (hmin : IsMinOn (epcaSubproblemObj hν Fν xBar lam) Xν xStar) :
    hν (epcaLinearizedMap Fν xBar xStar) + (1 / (2 * lam)) * ‖xStar - xBar‖ ^ 2 ≤
      hν (Fν xBar) := by
  simpa [epcaSubproblemObj] using hmin hxBar

/-- First-order multiplier optimality condition for the proximal linearized subproblem: at any
minimizer `xStar ∈ Xν` of `epcaSubproblemObj hν Fν xBar lam` on nonempty closed convex `Xν`, there
exists `y ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) (epcaLinearizedMap Fν xBar xStar)` such
that `-(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) y) - (1 / lam) • (xStar - xBar)` belongs to
`innerLimitingNormalCone Xν xStar` (and `convexNormalCone Xν xStar`). -/
theorem exists_subdiff_and_normalCone_of_isMinOn_epcaSubproblemObj
    {Xν : Set (EuclideanSpace ℝ (Fin n))} {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ Xν)
    (hmin : IsMinOn (epcaSubproblemObj hν Fν xBar lam) Xν xStar) :
    ∃ y ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) (epcaLinearizedMap Fν xBar xStar),
      -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) y) -
          (1 / lam) • (xStar - xBar) ∈ innerLimitingNormalCone Xν xStar ∧
        -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) y) -
          (1 / lam) • (xStar - xBar) ∈ convexNormalCone Xν xStar := by
  let L := fderiv ℝ Fν xBar
  let projHead : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin m ↦ EuclideanSpace.proj (Fin.castSucc i))
  let hTildeReal : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun w ↦ hν (projHead w) + w.ofLp (Fin.last m)
  let hTilde : EuclideanSpace ℝ (Fin (m + 1)) → EReal := fun w ↦ (hTildeReal w : EReal)
  let FTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1)) := fun x ↦
    WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ (epcaLinearizedMap Fν xBar x).ofLp i)
      ((1 / (2 * lam)) * ‖x - xBar‖ ^ 2))
  have hhTilde_conv : ConvexOn ℝ Set.univ hTildeReal :=
    (hhν_conv.comp_linearMap projHead.toLinearMap).add
      ((EuclideanSpace.proj (Fin.last m)).toLinearMap.convexOn convex_univ)
  have hhTilde_g0 : InGamma0 hTilde := inGamma0_coe_of_convexOn hhTilde_conv
  have hFTilde_coord_c1 : ∀ k : Fin (m + 1), ContDiff ℝ 1 (fun x ↦ (FTilde x).ofLp k) := by
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · have hfn : (fun x ↦ (FTilde x).ofLp (Fin.last m)) =
          fun x ↦ (1 / (2 * lam)) * ‖x - xBar‖ ^ 2 := by
        ext x; simp [FTilde]
      rw [hfn]
      exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    · have hfn : (fun x ↦ (FTilde x).ofLp (Fin.castSucc i)) =
          fun x ↦ (Fν xBar).ofLp i + ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) (x - xBar) := by
        ext x; simp [FTilde, epcaLinearizedMap, L]
      rw [hfn]
      exact contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) i).comp L).contDiff.comp
        (contDiff_id.sub contDiff_const))
  have hFTilde_c1 : ContDiff ℝ 1 FTilde := contDiff_iff_forall_coord_ofLp.2 hFTilde_coord_c1
  have hpTilde : IsCompositeProblem Xν hTilde FTilde :=
    ⟨hXν_ne, hXν_cl, hhTilde_g0, hFTilde_c1.locallyLipschitz⟩
  have hqual : IsCompositeQualifiedAt Xν hTilde FTilde xStar :=
    isCompositeQualifiedAt_of_forall_ne_top (fun _ ↦ EReal.coe_ne_top _) xStar
  have hproj_FTilde : ∀ x, projHead (FTilde x) = epcaLinearizedMap Fν xBar x := fun x ↦ by
    ext i; simp [projHead, FTilde]
  have hobj_eq : ∀ x ∈ Xν, compositeObj Xν hTilde FTilde x =
      (epcaSubproblemObj hν Fν xBar lam x : EReal) := fun x hx ↦ by
    rw [compositeObj_of_mem hx]
    dsimp only [hTilde, hTildeReal]
    rw [hproj_FTilde]
    simp [FTilde, epcaSubproblemObj]
  have hdom : compositeObj Xν hTilde FTilde xStar < ⊤ := by
    rw [hobj_eq xStar hxStar]; exact EReal.coe_lt_top _
  have hloc_min : IsLocalMin (compositeObj Xν hTilde FTilde) xStar :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Xν
      · rw [hobj_eq xStar hxStar, hobj_eq x hx, EReal.coe_le_coe_iff]
        exact hmin hx
      · rw [compositeObj_of_notMem_of_ne_bot hx (EReal.coe_ne_bot _)]
        exact le_top
  obtain ⟨yTilde, zTilde, hmem0⟩ :=
    exists_zero_mem_compositeOptMap_of_isLocalMin hpTilde hqual hdom hloc_min
  obtain ⟨rfl, hyTilde, a, b, ha, hb, hsum0⟩ := zero_mem_compositeOptMap_iff.1 hmem0
  have hyTilde_ineq := ((mem_innerLimitingSubdiff_iff_of_inGamma0 hhTilde_g0).1 hyTilde).2
  let y : EuclideanSpace ℝ (Fin m) := projHead yTilde
  have hy_last : yTilde.ofLp (Fin.last m) = 1 := by
    have htest : ∀ t : ℝ, yTilde.ofLp (Fin.last m) * t ≤ t := fun t ↦ by
      let w : EuclideanSpace ℝ (Fin (m + 1)) :=
        FTilde xStar + t • EuclideanSpace.single (Fin.last m) 1
      have hw_proj : projHead w = projHead (FTilde xStar) := by
        ext i; simp [projHead, w]
      have hw_last : w.ofLp (Fin.last m) = (FTilde xStar).ofLp (Fin.last m) + t := by
        simp [w]
      have hin := hyTilde_ineq w
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hin
      dsimp [hTildeReal] at hin
      rw [hw_proj, hw_last, show w - FTilde xStar = t • EuclideanSpace.single (Fin.last m) 1
        from add_sub_cancel_left _ _, inner_smul_right] at hin
      have he : ⟪yTilde, EuclideanSpace.single (Fin.last m) (1 : ℝ)⟫_ℝ =
          yTilde.ofLp (Fin.last m) := by simp [PiLp.inner_apply]
      rw [he] at hin; linarith
    linarith [htest 1, htest (-1)]
  have hy_mem : y ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal))
      (epcaLinearizedMap Fν xBar xStar) := by
    rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_coe_of_convexOn hhν_conv)]
    refine ⟨EReal.coe_ne_top _, fun z' ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    let w : EuclideanSpace ℝ (Fin (m + 1)) :=
      WithLp.toLp 2 (Fin.snoc (fun i ↦ z'.ofLp i) ((FTilde xStar).ofLp (Fin.last m)))
    have hw_proj : projHead w = z' := by ext i; simp [projHead, w]
    have hw_last : w.ofLp (Fin.last m) = (FTilde xStar).ofLp (Fin.last m) := by simp [w]
    have hin := hyTilde_ineq w
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hin
    dsimp [hTildeReal] at hin
    rw [hproj_FTilde, hw_proj, hw_last] at hin
    have hinner_eq : ⟪yTilde, w - FTilde xStar⟫_ℝ =
        ⟪y, z' - epcaLinearizedMap Fν xBar xStar⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
      rw [PiLp.sub_apply, hw_last, sub_self, inner_zero_right, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, FTilde, y, projHead]
    linarith
  have ha_eq : ∀ k, a k = gradient (fun x ↦ (FTilde x).ofLp k) xStar := fun k ↦ by
    have hk := ha k
    rwa [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
      (hFTilde_coord_c1 k).contDiffAt, convexHull_singleton, mem_singleton_iff] at hk
  have ha_head : ∀ i : Fin m, a (Fin.castSucc i) =
      ContinuousLinearMap.adjoint L (EuclideanSpace.single i 1) := fun i ↦ by
    rw [ha_eq]
    let g_i := ContinuousLinearMap.adjoint L (EuclideanSpace.single i (1 : ℝ))
    have hhas : HasGradientAt (fun x ↦ (FTilde x).ofLp (Fin.castSucc i)) g_i xStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfn : (fun x ↦ (FTilde x).ofLp (Fin.castSucc i)) =
          fun x ↦ (Fν xBar).ofLp i + ⟪g_i, x - xBar⟫_ℝ := by
        ext x; simp only [FTilde, Fin.snoc_castSucc, epcaLinearizedMap, PiLp.add_apply, g_i]
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [PiLp.inner_apply, L]
      rw [hfn]
      have hd : HasFDerivAt (fun x ↦ (Fν xBar).ofLp i + ⟪g_i, x - xBar⟫_ℝ)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g_i) xStar := by
        simpa using ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g_i).hasFDerivAt.comp
          xStar ((hasFDerivAt_id xStar).sub_const xBar)).const_add ((Fν xBar).ofLp i)
      exact hd
    exact hhas.gradient
  have ha_last : a (Fin.last m) = (1 / lam) • (xStar - xBar) := by
    rw [ha_eq]
    have hfn : (fun x ↦ (FTilde x).ofLp (Fin.last m)) =
        fun x ↦ (1 / (2 * lam)) * ‖x - xBar‖ ^ 2 := by ext x; simp [FTilde]
    rw [hfn]
    have hhas : HasGradientAt (fun x ↦ (1 / (2 * lam)) * ‖x - xBar‖ ^ 2)
        ((1 / lam) • (xStar - xBar)) xStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsq := ((hasStrictFDerivAt_norm_sq (xStar - xBar)).hasFDerivAt.comp xStar
        ((hasFDerivAt_id xStar).sub_const xBar)).const_mul (1 / (2 * lam))
      refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [one_div, mul_inv_rev, map_sub, ContinuousLinearMap.comp_id, smul_apply, sub_apply,
        coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, map_smul,
        InnerProductSpace.toDual_apply_apply]
      ring
    exact hhas.gradient
  have hsum_head : ∑ i : Fin m, yTilde.ofLp (Fin.castSucc i) • a (Fin.castSucc i) =
      ContinuousLinearMap.adjoint L y := by
    have hy_basis : ∑ i : Fin m, y.ofLp i • (EuclideanSpace.single i (1 : ℝ)) = y := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ i : Fin m, yTilde.ofLp (Fin.castSucc i) • a (Fin.castSucc i)
        = ∑ i : Fin m, y.ofLp i • ContinuousLinearMap.adjoint L (EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ha_head i]; rfl
      _ = ContinuousLinearMap.adjoint L
            (∑ i : Fin m, y.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
      _ = ContinuousLinearMap.adjoint L y := by rw [hy_basis]
  rw [Fin.sum_univ_castSucc, hsum_head, hy_last, one_smul, ha_last] at hsum0
  have hb_eq : b = -(ContinuousLinearMap.adjoint L y) - (1 / lam) • (xStar - xBar) := by
    calc b = (ContinuousLinearMap.adjoint L y + (1 / lam) • (xStar - xBar) + b) -
          ContinuousLinearMap.adjoint L y - (1 / lam) • (xStar - xBar) := by abel
      _ = -(ContinuousLinearMap.adjoint L y) - (1 / lam) • (xStar - xBar) := by
          rw [hsum0]; abel
  rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed hXν_cl, hb_eq] at hb
  refine ⟨y, hy_mem, hb, ?_⟩
  rwa [← innerLimitingNormalCone_eq_convexNormalCone hXν_cl hXν_conv xStar]

/-! ### Step 4 and Step 5 Residual Primitives and Approximate Solution Validity -/

/-- Exact stationarity output condition produced when EPCA terminates in Step 4:
`xν ∈ Xν`, `zν = Fν xν`, `yν ∈ ∂hν(zν)`, and `-(fderiv ℝ Fν xν)† yν ∈ N_{Xν}(xν)`. -/
def IsEpcaStep4Output (Xν : Set (EuclideanSpace ℝ (Fin n)))
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  p.1 ∈ Xν ∧ p.2.2 = Fν p.1 ∧
    p.2.1 ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) p.2.2 ∧
    -(ContinuousLinearMap.adjoint (fderiv ℝ Fν p.1) p.2.1) ∈ innerLimitingNormalCone Xν p.1

/-- Definitional unfolding of `IsEpcaStep4Output`. -/
theorem isEpcaStep4Output_def (Xν : Set (EuclideanSpace ℝ (Fin n)))
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsEpcaStep4Output Xν hν Fν p =
      (p.1 ∈ Xν ∧ p.2.2 = Fν p.1 ∧
        p.2.1 ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) p.2.2 ∧
        -(ContinuousLinearMap.adjoint (fderiv ℝ Fν p.1) p.2.1) ∈
          innerLimitingNormalCone Xν p.1) := rfl

/-- Primal linearization residual `ū^{k+1} = Fν xNext - epcaLinearizedMap Fν xBar xNext` in
Step 5 of EPCA. -/
def epcaStep5PrimalRes (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Fν xNext - epcaLinearizedMap Fν xBar xNext

/-- Definitional unfolding of `epcaStep5PrimalRes`. -/
theorem epcaStep5PrimalRes_def (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar xNext : EuclideanSpace ℝ (Fin n)) :
    epcaStep5PrimalRes Fν xBar xNext = Fν xNext - epcaLinearizedMap Fν xBar xNext := rfl

/-- Dual stationarity residual
`w̄^{k+1} = (fderiv ℝ Fν xNext - fderiv ℝ Fν xBar)† yNext - (1 / lam) • (xNext - xBar)` in
Step 5 of EPCA. -/
def epcaStep5DualRes (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar xNext : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.adjoint (fderiv ℝ Fν xNext - fderiv ℝ Fν xBar) yNext -
    (1 / lam) • (xNext - xBar)

/-- Definitional unfolding of `epcaStep5DualRes`. -/
theorem epcaStep5DualRes_def (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xBar xNext : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    epcaStep5DualRes Fν xBar xNext yNext lam =
      ContinuousLinearMap.adjoint (fderiv ℝ Fν xNext - fderiv ℝ Fν xBar) yNext -
        (1 / lam) • (xNext - xBar) := rfl

/-- Outer-loop output predicate `IsEpcaOuterOutput Xν hν Fν δν (xν, yν, zν)`: the triple is
produced either by Step 4 (exact fixed point `xStar = xBar`) or by Step 5 with primal-dual
residuals bounded by `δν` in maximum norm. -/
def IsEpcaOuterOutput (Xν : Set (EuclideanSpace ℝ (Fin n)))
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δν : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  IsEpcaStep4Output Xν hν Fν p ∨
    ∃ (xBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
      xBar ∈ Xν ∧ 0 < lam ∧ p.1 ∈ Xν ∧
      p.2.2 = epcaLinearizedMap Fν xBar p.1 ∧
      p.2.1 ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) p.2.2 ∧
      -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) p.2.1) -
          (1 / lam) • (p.1 - xBar) ∈ innerLimitingNormalCone Xν p.1 ∧
      max ‖Fν p.1 - p.2.2‖
        ‖ContinuousLinearMap.adjoint (fderiv ℝ Fν p.1 - fderiv ℝ Fν xBar) p.2.1 -
          (1 / lam) • (p.1 - xBar)‖ ≤ δν

/-- Definitional unfolding of `IsEpcaOuterOutput`. -/
theorem isEpcaOuterOutput_def (Xν : Set (EuclideanSpace ℝ (Fin n)))
    (hν : EuclideanSpace ℝ (Fin m) → ℝ)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δν : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsEpcaOuterOutput Xν hν Fν δν p =
      (IsEpcaStep4Output Xν hν Fν p ∨
        ∃ (xBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
          xBar ∈ Xν ∧ 0 < lam ∧ p.1 ∈ Xν ∧
          p.2.2 = epcaLinearizedMap Fν xBar p.1 ∧
          p.2.1 ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) p.2.2 ∧
          -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) p.2.1) -
              (1 / lam) • (p.1 - xBar) ∈ innerLimitingNormalCone Xν p.1 ∧
          max ‖Fν p.1 - p.2.2‖
            ‖ContinuousLinearMap.adjoint (fderiv ℝ Fν p.1 - fderiv ℝ Fν xBar) p.2.1 -
              (1 / lam) • (p.1 - xBar)‖ ≤ δν) := rfl

/-- When the Step 2 minimizer fixes `xBar` (`xStar = xBar`), there exists a multiplier `yν`
satisfying `IsEpcaStep4Output Xν hν Fν (xStar, yν, Fν xStar)`. -/
theorem exists_isEpcaStep4Output_of_eq {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    (hXν_ne : Xν.Nonempty) (hXν_cl : IsClosed Xν) (hXν_conv : Convex ℝ Xν)
    (hhν_conv : ConvexOn ℝ Set.univ hν)
    (Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {xBar xStar : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hxStar : xStar ∈ Xν) (hmin : IsMinOn (epcaSubproblemObj hν Fν xBar lam) Xν xStar)
    (heq : xStar = xBar) :
    ∃ yν : EuclideanSpace ℝ (Fin m), IsEpcaStep4Output Xν hν Fν (xStar, yν, Fν xStar) := by
  subst heq
  obtain ⟨yν, hy_sub, hy_cone, _⟩ :=
    exists_subdiff_and_normalCone_of_isMinOn_epcaSubproblemObj hXν_ne hXν_cl hXν_conv hhν_conv
      Fν xStar lam hxStar hmin
  rw [epcaLinearizedMap_self] at hy_sub
  rw [sub_self, smul_zero, sub_zero] at hy_cone
  exact ⟨yν, hxStar, rfl, hy_sub, hy_cone⟩

/-- In Step 4, `(0, 0, 0) ∈ compositeOptMap Xν (fun z ↦ (hν z : EReal)) Fν (xν, yν, zν)`. -/
theorem IsEpcaStep4Output.zero_mem_compositeOptMap {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xν : EuclideanSpace ℝ (Fin n)} {yν zν : EuclideanSpace ℝ (Fin m)}
    (hXν_cl : IsClosed Xν) (hf_c1 : ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ (Fν x).ofLp i))
    (h4 : IsEpcaStep4Output Xν hν Fν (xν, yν, zν)) :
    (0, 0, 0) ∈ compositeOptMap Xν (fun z ↦ (hν z : EReal)) Fν (xν, yν, zν) := by
  obtain ⟨hxν, hzν, hyν, hcone⟩ := h4
  have hF_c1 : ContDiff ℝ 1 Fν := contDiff_iff_forall_coord_ofLp.2 hf_c1
  have hadj := adjoint_fderiv_apply_eq_sum_gradient (hF_c1.differentiable one_ne_zero xν) yν
  refine (zero_mem_compositeOptMap_iff (X := Xν) (h := fun z ↦ (hν z : EReal)) (F := Fν)).2
    ⟨hzν, hyν, fun i ↦ gradient (fun x ↦ (Fν x).ofLp i) xν,
      -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xν) yν), fun i ↦ ?_, ?_, ?_⟩
  · rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt (hf_c1 i).contDiffAt,
      convexHull_singleton]
    rfl
  · rwa [innerLimitingSubdiff_charIndicator_eq_of_isClosed hXν_cl]
  · rw [← hadj, add_neg_cancel]

/-- In Step 5, `(ū^{k+1}, 0, w̄^{k+1}) ∈ compositeOptMap Xν (fun z ↦ (hν z : EReal)) Fν
(xNext, yNext, zNext)` where `zNext = epcaLinearizedMap Fν xBar xNext`. -/
theorem step5_residuals_mem_compositeOptMap {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xBar xNext : EuclideanSpace ℝ (Fin n)} {yNext zNext : EuclideanSpace ℝ (Fin m)} {lam : ℝ}
    (hXν_cl : IsClosed Xν) (hf_c1 : ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ (Fν x).ofLp i))
    (hz : zNext = epcaLinearizedMap Fν xBar xNext)
    (hy : yNext ∈ innerLimitingSubdiff (fun z ↦ (hν z : EReal)) zNext)
    (hcone : -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) yNext) -
      (1 / lam) • (xNext - xBar) ∈ innerLimitingNormalCone Xν xNext) :
    (epcaStep5PrimalRes Fν xBar xNext, 0, epcaStep5DualRes Fν xBar xNext yNext lam) ∈
      compositeOptMap Xν (fun z ↦ (hν z : EReal)) Fν (xNext, yNext, zNext) := by
  have hF_c1 : ContDiff ℝ 1 Fν := contDiff_iff_forall_coord_ofLp.2 hf_c1
  have hadj := adjoint_fderiv_apply_eq_sum_gradient (hF_c1.differentiable one_ne_zero xNext) yNext
  refine mem_compositeOptMap_iff.2 ⟨by simp [epcaStep5PrimalRes, hz], by simpa using hy,
    fun i ↦ gradient (fun x ↦ (Fν x).ofLp i) xNext,
    -(ContinuousLinearMap.adjoint (fderiv ℝ Fν xBar) yNext) - (1 / lam) • (xNext - xBar),
    fun i ↦ ?_, ?_, ?_⟩
  · rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt (hf_c1 i).contDiffAt,
      convexHull_singleton]
    rfl
  · rwa [innerLimitingSubdiff_charIndicator_eq_of_isClosed hXν_cl]
  · dsimp only [epcaStep5DualRes]
    rw [← hadj, map_sub, sub_apply]
    abel

/-- Every outer EPCA output `(xν, yν, zν)` has primal component `xν ∈ Xν`. -/
theorem IsEpcaOuterOutput.fst_mem {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {δν : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hout : IsEpcaOuterOutput Xν hν Fν δν p) : p.1 ∈ Xν := by
  rcases hout with h4 | ⟨_, _, _, _, hx, _, _, _, _⟩
  · exact h4.1
  · exact hx

/-- Every outer EPCA output `(xν, yν, zν)` belongs to
`approxSolSet (compositeOptMap Xν (fun z ↦ (hν z : EReal)) Fν) δν` for `0 ≤ δν`. -/
theorem IsEpcaOuterOutput.mem_approxSolSet {Xν : Set (EuclideanSpace ℝ (Fin n))}
    {hν : EuclideanSpace ℝ (Fin m) → ℝ}
    {Fν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {δν : ℝ}
    {xν : EuclideanSpace ℝ (Fin n)} {yν zν : EuclideanSpace ℝ (Fin m)}
    (hXν_cl : IsClosed Xν) (hf_c1 : ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ (Fν x).ofLp i))
    (hδν : 0 ≤ δν) (hout : IsEpcaOuterOutput Xν hν Fν δν (xν, yν, zν)) :
    (xν, yν, zν) ∈ approxSolSet (compositeOptMap Xν (fun z ↦ (hν z : EReal)) Fν) δν := by
  rw [mem_approxSolSet_iff_norm]
  rcases hout with h4 | ⟨xBar, lam, _, _, _, hz, hy, hcone, hres⟩
  · refine ⟨(0, 0, 0), h4.zero_mem_compositeOptMap hXν_cl hf_c1, ?_⟩
    simpa using hδν
  · refine ⟨(epcaStep5PrimalRes Fν xBar xν, 0, epcaStep5DualRes Fν xBar xν yν lam),
      step5_residuals_mem_compositeOptMap hXν_cl hf_c1 hz hy hcone, ?_⟩
    rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      epcaStep5PrimalRes_def, epcaStep5DualRes_def, ← hz]
    exact hres

/-! ### Subsequential Convergence of Outer EPCA Iterates -/

/-- Subsequential convergence of outer EPCA iterates: under Painlevé–Kuratowski convergence of
nonempty closed convex constraint sets `XSeq ν` to `X`, real-valued convex outer approximations
`hSeqReal ν` epi-converging to `h`, `C²` coordinate approximations `FSeq ν` satisfying
`IsCoordSubdiffStable` toward `F`, and positive tolerances `δSeq ν → 0`, every cluster point
`(xHat, yHat, zHat)` along `StrictMono φ` of outer EPCA outputs `(xSeq ν, ySeq ν, zSeq ν)` satisfies
`xHat ∈ X`, `h (F xHat) ≤ liminf (hSeqReal (φ j) (FSeq (φ j) (xSeq (φ j))))`, and
`0 ∈ compositeOptMap X h F (xHat, yHat, zHat)`. -/
theorem epca_cluster_point_compositeOptMap_and_le_liminf
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {hSeqReal : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {δSeq : ℕ → ℝ} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {φ : ℕ → ℕ} {xHat : EuclideanSpace ℝ (Fin n)} {yHat zHat : EuclideanSpace ℝ (Fin m)}
    (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq : ∀ ν, (XSeq ν).Nonempty ∧ IsClosed (XSeq ν) ∧ Convex ℝ (XSeq ν))
    (hp : IsCompositeProblem X h F) (hX_conv : Convex ℝ X)
    (hhSeq_conv : ∀ ν, ConvexOn ℝ Set.univ (hSeqReal ν))
    (hh : TauCeti.TendstoGamma (fun ν z ↦ (hSeqReal ν z : EReal)) h)
    (hfSeq_c2 : ∀ ν (i : Fin m), ContDiff ℝ 2 (fun x ↦ (FSeq ν x).ofLp i))
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν x ↦ (FSeq ν x).ofLp i) (fun x ↦ (F x).ofLp i))
    (hδ_pos : ∀ ν, 0 < δSeq ν) (hδ_lim : Tendsto δSeq atTop (𝓝 0))
    (hepca : ∀ ν, IsEpcaOuterOutput (XSeq ν) (hSeqReal ν) (FSeq ν) (δSeq ν)
      (xSeq ν, ySeq ν, zSeq ν))
    (hφ : StrictMono φ)
    (hlim : Tendsto (fun j ↦ (xSeq (φ j), ySeq (φ j), zSeq (φ j))) atTop
      (𝓝 (xHat, yHat, zHat))) :
    xHat ∈ X ∧
      h (F xHat) ≤ liminf
        (fun j ↦ (hSeqReal (φ j) (FSeq (φ j) (xSeq (φ j))) : EReal)) atTop ∧
      0 ∈ compositeOptMap X h F (xHat, yHat, zHat) := by
  let hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal := fun ν z ↦ (hSeqReal ν z : EReal)
  have hfSeq_c1 : ∀ ν (i : Fin m), ContDiff ℝ 1 (fun x ↦ (FSeq ν x).ofLp i) :=
    fun ν i ↦ (hfSeq_c2 ν i).of_le (by decide)
  have hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν) := fun ν ↦
    ⟨(hXSeq ν).1, (hXSeq ν).2.1, inGamma0_coe_of_convexOn (hhSeq_conv ν),
      (contDiff_iff_forall_coord_ofLp.2 (hfSeq_c1 ν)).locallyLipschitz⟩
  have hx_mem : ∀ ν, xSeq ν ∈ XSeq ν := fun ν ↦ (hepca ν).fst_mem
  have hx_lim : Tendsto (fun j ↦ xSeq (φ j)) atTop (𝓝 xHat) :=
    (continuous_fst.tendsto (xHat, yHat, zHat)).comp hlim
  have hxHat : xHat ∈ X :=
    (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1 hX).1 xHat φ
      (fun j ↦ xSeq (φ j)) hφ hx_lim (fun j ↦ hx_mem (φ j))
  have hliminf := compositeObj_le_liminf (fun j ↦ hpSeq (φ j)) (hh.comp hφ.tendsto_atTop)
    (hX.comp hφ) (fun i ↦ (hF i).comp hX (fun ν ↦ (hpSeq ν).nonempty)
      (fun ν y ↦ (hpSeq ν).isLocallyLipschitzAt_coord i y) hφ) hx_lim
  rw [compositeObj_of_mem hxHat] at hliminf
  have hobj_sub : (fun j ↦ compositeObj (XSeq (φ j)) (hSeq (φ j)) (FSeq (φ j)) (xSeq (φ j))) =
      fun j ↦ (hSeqReal (φ j) (FSeq (φ j) (xSeq (φ j))) : EReal) :=
    funext fun j ↦ compositeObj_of_mem (hx_mem (φ j))
  rw [hobj_sub] at hliminf
  have hsol : ∀ j, (xSeq (φ j), ySeq (φ j), zSeq (φ j)) ∈
      approxSolSet (compositeOptMap (XSeq (φ j)) (hSeq (φ j)) (FSeq (φ j))) (δSeq (φ j)) :=
    fun j ↦ (hepca (φ j)).mem_approxSolSet (hXSeq (φ j)).2.1 (hfSeq_c1 (φ j))
      (hδ_pos (φ j)).le
  have hsup : (xHat, yHat, zHat) ∈ TopologicalSpace.seqSetLimsup
      (fun ν ↦ approxSolSet (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν)) (δSeq ν)) :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
      ⟨φ, fun j ↦ (xSeq (φ j), ySeq (φ j), zSeq (φ j)), hφ, hlim, hsol⟩
  have h0 : 0 ∈ compositeOptMap X h F (xHat, yHat, zHat) :=
    (seqSetLimsup_sublevel_and_approxSolSet_subset_of_convex hpSeq hp hh hX
      (fun ν ↦ (hXSeq ν).2.2) hX_conv hF 0 hδ_lim).2 hsup
  exact ⟨hxHat, hliminf, h0⟩

end SubproblemAndValidity

end Papers.arxiv_2201_05250
