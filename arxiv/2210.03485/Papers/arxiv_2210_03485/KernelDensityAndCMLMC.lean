module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_03485.MultilevelEstimators
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Gaussian KDE Smoothing, Fourth-Derivative Stencil, and CMLMC Descent (`arXiv:2210.03485`)

Formalization of Sections 4.3 and 4.4
(`sections/mlmc_for_param_expec.tex`, lines 91–182) and the
cumulative MLMC hierarchy cost from Section 5
(`sections/numerical_results.tex`, line 151) of Sundar Ganesh and
Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk using the multi-level
Monte Carlo method* (`arXiv:2210.03485`, *J. Comput. Phys.* 495, 112523, 2023), proved under
standard Lean axioms: Scott's bandwidth and 1D/2D/4D Gaussian KDE smoothing via `TauCeti.Real.erfc`,
5-point central fourth-derivative stencil and grid norm, Algorithm 2 iteration and adaptive MSE
tolerances, cumulative MLMC hierarchy cost, and a multilevel + Gaussian KDE witness.

## Main declarations

* `scottBandwidth`, `scottBandwidth_pos`, `gaussianKernel`, `gaussianKernel_eq_exp`,
  `integral_gaussianKernel_eq_one`, `integral_mul_gaussianKernel_eq_mean`,
  `integral_max_sub_mul_gaussianKernel_eq`, `kdeExpectationPsi`,
  `kdeExpectationPsi_eq_2d_integral`, `kdeExpectationPsi_eq_closed_form`, `kdeExpectationPsiDiff`,
  `kdeExpectationPsiDiff_eq_4d_integral`, `kdeExpectationPsiDiff_eq_sub`.
* `centralDiffFourthDeriv`, `centralDiffFourthDeriv_quartic`, `gridMaxFourthDeriv`,
  `gridMaxFourthDeriv_nonneg`, `abs_apply_equidistantNode_le_gridMaxFourthDeriv`,
  `gridMaxFourthDeriv_sq_le_linfSqIcc`, `midHierarchyLevelCeil`, `midHierarchyLevelFloor`,
  `midHierarchyLevelCeil_eq_floor_iff`.
* `cmlmcGradEstimate`, `cmlmcGradStep`, `cmlmcResidual`, `IsCmlmcGradientToleranceMet`,
  `IsCmlmcSquaredToleranceMet`, `isCmlmcGradientToleranceMet_of_squared`,
  `isCmlmcGradientToleranceMet_of_sum_le`, `cmlmcGradEstimate_theta_zero`, `mlmcHierarchyCost`,
  `cumulativeMlmcCost`, `cumulativeMlmcCost_nonneg`, `cumulativeMlmcCost_mono`,
  `mlmcSensitivity_kde_witness`.

## Source correspondence

* `sections/mlmc_for_param_expec.tex` (lines 98–132,
  `\label{eq:kde_def}`, `\label{eq:true_bias}`, `\label{eq:kde_bivariate}`, Eq. `(32)`):
  `scottBandwidth`, `gaussianKernel`, `integral_gaussianKernel_eq_one`,
  `integral_mul_gaussianKernel_eq_mean`, `integral_max_sub_mul_gaussianKernel_eq`,
  `kdeExpectationPsi`, `kdeExpectationPsi_eq_2d_integral`, `kdeExpectationPsi_eq_closed_form`,
  `kdeExpectationPsiDiff`, `kdeExpectationPsiDiff_eq_4d_integral`, `kdeExpectationPsiDiff_eq_sub`,
  `centralDiffFourthDeriv`, `centralDiffFourthDeriv_quartic`, `gridMaxFourthDeriv`,
  `midHierarchyLevelCeil`, `midHierarchyLevelFloor`, `midHierarchyLevelCeil_eq_floor_iff`.
* `sections/mlmc_for_param_expec.tex` (lines 165–181,
  `\label{alg:opti_cmlmc}`): `cmlmcGradEstimate`, `cmlmcGradStep`, `cmlmcResidual`,
  `IsCmlmcGradientToleranceMet`, `IsCmlmcSquaredToleranceMet`,
  `isCmlmcGradientToleranceMet_of_sum_le`, `cmlmcGradEstimate_theta_zero`.
* `sections/numerical_results.tex` (line 151):
  `mlmcHierarchyCost`, `cumulativeMlmcCost`, `cumulativeMlmcCost_nonneg`,
  `cumulativeMlmcCost_mono`.

## Formalization notes

1. In `sections/mlmc_for_param_expec.tex` (lines 110–115), the
   fourth-derivative KDE estimator selects $\lceil L/2 \rceil$ in $\Upsilon_{\lceil L/2 \rceil, k}$
   while Eq. `(32)` writes $\Upsilon^{(4)}_{\lfloor L/2 \rfloor, k}$; both are formalized
   (`midHierarchyLevelCeil`, `midHierarchyLevelFloor`) and proved equal iff `Even L`
   (`midHierarchyLevelCeil_eq_floor_iff`).
2. In `sections/mlmc_for_param_expec.tex` (line 171), Algorithm 2
   uses linear factor $\eta$ in the adaptive MSE bound whereas Algorithm 1 and Eq. `(12)` in
   `convergence_analysis.tex` use $\eta^2$; both predicates (`IsCmlmcGradientToleranceMet`,
   `IsCmlmcSquaredToleranceMet`) are formalized and linked for $0 \le \eta \le 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory Set TauCeti.Real Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### 1. Gaussian KDE Smoothing, Scott's Bandwidth, and Closed-Form Evaluation -/

section GaussianKDE

/-- Scott's one-dimensional bandwidth rule `σHat * (N : ℝ) ^ (-(1 / 5 : ℝ))` for `N` samples with
empirical standard deviation scale `σHat`. -/
def scottBandwidth (N : ℕ) (σHat : ℝ) : ℝ := σHat * (N : ℝ) ^ (-(1 / 5 : ℝ))
lemma scottBandwidth_def (N : ℕ) :
    scottBandwidth N = fun σHat ↦ σHat * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rfl
@[simp, grind =] lemma scottBandwidth_apply (N : ℕ) (σHat : ℝ) :
    scottBandwidth N σHat = σHat * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rfl

/-- Strict positivity of `scottBandwidth N σHat` whenever `0 < N` and `0 < σHat`. -/
theorem scottBandwidth_pos {N : ℕ} (hN : 0 < N) {σHat : ℝ} (hσ : 0 < σHat) :
    0 < scottBandwidth N σHat := by
  rw [scottBandwidth_apply]; exact mul_pos hσ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

/-- One-dimensional Gaussian KDE smoothing kernel with bandwidth `δ` and center `μ`:
`gaussianPDFReal μ ⟨δ ^ 2, sq_nonneg δ⟩ x`. -/
def gaussianKernel (δ μ x : ℝ) : ℝ := gaussianPDFReal μ ⟨δ ^ 2, sq_nonneg δ⟩ x
lemma gaussianKernel_def (δ μ : ℝ) :
    gaussianKernel δ μ = fun x ↦ gaussianPDFReal μ ⟨δ ^ 2, sq_nonneg δ⟩ x := by rfl
@[simp, grind =] lemma gaussianKernel_apply (δ μ x : ℝ) :
    gaussianKernel δ μ x = gaussianPDFReal μ ⟨δ ^ 2, sq_nonneg δ⟩ x := by rfl

private lemma var_ne_zero_of_pos {δ : ℝ} (hδ : 0 < δ) :
    (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) ≠ 0 := fun h ↦ by
  have hv : δ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith

/-- Explicit Gaussian density formula `(√(2 * π) * δ)⁻¹ * exp (-(x - μ) ^ 2 / (2 * δ ^ 2))` for
`gaussianKernel δ μ x` when `0 < δ`. -/
theorem gaussianKernel_eq_exp {δ : ℝ} (hδ : 0 < δ) (μ x : ℝ) :
    gaussianKernel δ μ x = (√(2 * π) * δ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * δ ^ 2)) := by
  let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hv : (v : ℝ) = δ ^ 2 := rfl
  rw [gaussianKernel_apply]
  change gaussianPDFReal μ v x = _
  rw [gaussianPDFReal_def]
  dsimp only
  rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]

/-- Nonnegativity of `gaussianKernel δ μ x`. -/
theorem gaussianKernel_nonneg (δ μ x : ℝ) : 0 ≤ gaussianKernel δ μ x := by
  rw [gaussianKernel_apply]; exact gaussianPDFReal_nonneg μ ⟨δ ^ 2, sq_nonneg δ⟩ x

/-- Lebesgue integrability of `x ↦ gaussianKernel δ μ x`. -/
theorem integrable_gaussianKernel (δ μ : ℝ) : Integrable (gaussianKernel δ μ) := by
  rw [gaussianKernel_def]; exact integrable_gaussianPDFReal μ ⟨δ ^ 2, sq_nonneg δ⟩

/-- Unit total mass `∫ x, gaussianKernel δ μ x = 1` whenever `0 < δ`. -/
theorem integral_gaussianKernel_eq_one {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) :
    ∫ x, gaussianKernel δ μ x = 1 := by
  simp_rw [gaussianKernel_apply]; exact integral_gaussianPDFReal_eq_one μ (var_ne_zero_of_pos hδ)

/-- Lebesgue integrability of `x ↦ x * gaussianKernel δ μ x` when `0 < δ`. -/
theorem integrable_mul_gaussianKernel {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) :
    Integrable (fun x ↦ x * gaussianKernel δ μ x) := by
  let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hid : Integrable id (gaussianReal μ v) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero μ (var_ne_zero_of_pos hδ),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hid
  refine hid.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [id_eq]; rw [toReal_gaussianPDF, smul_eq_mul, mul_comm, ← gaussianKernel_apply]

/-- First moment identity `∫ x, x * gaussianKernel δ μ x = μ` whenever `0 < δ`. -/
theorem integral_mul_gaussianKernel_eq_mean {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) :
    ∫ x, x * gaussianKernel δ μ x = μ := by
  let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hmean : ∫ x, x ∂(gaussianReal μ v) = μ := integral_id_gaussianReal
  rw [integral_gaussianReal_eq_integral_smul (var_ne_zero_of_pos hδ)] at hmean
  simpa only [v, gaussianKernel_apply, smul_eq_mul, mul_comm] using hmean

/-- Lebesgue integrability of `q ↦ max (q - θ) 0 * gaussianKernel δ μ q` when `0 < δ`. -/
theorem integrable_max_sub_mul_gaussianKernel {δ : ℝ} (hδ : 0 < δ) (μ θ : ℝ) :
    Integrable (fun q ↦ max (q - θ) 0 * gaussianKernel δ μ q) := by
  have h1 : Integrable (fun q ↦ |q| * gaussianKernel δ μ q) := by
    simpa only [abs_mul, abs_of_nonneg (gaussianKernel_nonneg δ μ _)] using
      (integrable_mul_gaussianKernel hδ μ).abs
  have hdom : Integrable (fun q ↦ (|q| + |θ|) * gaussianKernel δ μ q) :=
    (h1.add ((integrable_gaussianKernel δ μ).const_mul |θ|)).congr
      (ae_of_all _ fun q ↦ (add_mul |q| |θ| (gaussianKernel δ μ q)).symm)
  have hm2 : Measurable (gaussianKernel δ μ) := by
    rw [gaussianKernel_def]; exact measurable_gaussianPDFReal μ ⟨δ ^ 2, sq_nonneg δ⟩
  refine hdom.mono' ((((continuous_id.sub continuous_const).max
    continuous_const).measurable.mul hm2).aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (gaussianKernel_nonneg δ μ q))]
  exact mul_le_mul_of_nonneg_right (max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity))
    (gaussianKernel_nonneg δ μ q)

private lemma hasDerivAt_gaussian_excess_antideriv {δ : ℝ} (hδ : 0 < δ) (μ θ q : ℝ) :
    HasDerivAt
      (fun x ↦ -(δ / √(2 * π)) * Real.exp (-(x - μ) ^ 2 / (2 * δ ^ 2)) -
        ((μ - θ) / 2) * erfc ((x - μ) / (√2 * δ)))
      ((q - θ) * gaussianKernel δ μ q) q := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hπ0 : √π ≠ 0 := by positivity
  have h20 : (√2 : ℝ) ≠ 0 := by positivity
  have hexp_arg : HasDerivAt (fun x ↦ -(x - μ) ^ 2 / (2 * δ ^ 2)) (-(q - μ) / δ ^ 2) q := by
    refine ((((hasDerivAt_id q).sub_const μ).pow 2).neg.div_const (2 * δ ^ 2)).congr_deriv ?_
    simp only [id_eq]; field_simp; ring
  have hd1 := hexp_arg.exp.const_mul (-(δ / √(2 * π)))
  have herfc_arg : HasDerivAt (fun x ↦ (x - μ) / (√2 * δ)) ((√2 * δ)⁻¹) q := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id q).sub_const μ).div_const (√2 * δ)
  have hd2 := ((hasDerivAt_erfc ((q - μ) / (√2 * δ))).comp q herfc_arg).const_mul ((μ - θ) / 2)
  refine (hd1.sub hd2).congr_deriv ?_
  rw [gaussianKernel_eq_exp hδ μ q, Real.sqrt_mul (by positivity) π]
  have hexp_eq : -((q - μ) / (√2 * δ)) ^ 2 = -(q - μ) ^ 2 / (2 * δ ^ 2) := by
    field_simp; rw [Real.sq_sqrt (by positivity)]
  rw [hexp_eq]; field_simp; ring

private lemma tendsto_gaussian_excess_antideriv_atTop {δ : ℝ} (hδ : 0 < δ) (μ θ : ℝ) :
    Tendsto
      (fun x ↦ -(δ / √(2 * π)) * Real.exp (-(x - μ) ^ 2 / (2 * δ ^ 2)) -
        ((μ - θ) / 2) * erfc ((x - μ) / (√2 * δ)))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun x ↦ (x - μ) / (√2 * δ)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const (by positivity)
  have hexp0 : Tendsto (fun x ↦ Real.exp (-(x - μ) ^ 2 / (2 * δ ^ 2))) atTop (𝓝 0) := by
    have h_eq : ∀ x, -(x - μ) ^ 2 / (2 * δ ^ 2) = -(((x - μ) / (√2 * δ)) ^ 2) := fun x ↦ by
      have hδ0 : δ ≠ 0 := hδ.ne'; have h20 : (√2 : ℝ) ≠ 0 := by positivity
      field_simp; rw [Real.sq_sqrt (by positivity)]
    simp_rw [h_eq]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin))
  simpa using (hexp0.const_mul (-(δ / √(2 * π)))).sub
    ((tendsto_erfc_atTop.comp hlin).const_mul ((μ - θ) / 2))

/-- Closed-form one-dimensional Gaussian excess-loss integral in terms of `TauCeti.Real.erfc` when
`0 < δ`: `∫ q, max (q - θ) 0 * gaussianKernel δ μ q =
(δ / √(2 * π)) * exp (-(θ - μ) ^ 2 / (2 * δ ^ 2)) + ((μ - θ) / 2) * erfc ((θ - μ) / (√2 * δ))`. -/
theorem integral_max_sub_mul_gaussianKernel_eq {δ : ℝ} (hδ : 0 < δ) (μ θ : ℝ) :
    ∫ q, max (q - θ) 0 * gaussianKernel δ μ q =
      (δ / √(2 * π)) * Real.exp (-(θ - μ) ^ 2 / (2 * δ ^ 2)) +
        ((μ - θ) / 2) * erfc ((θ - μ) / (√2 * δ)) := by
  have hsplit : (fun q ↦ max (q - θ) 0 * gaussianKernel δ μ q) =
      Set.indicator (Set.Ioi θ) (fun q ↦ (q - θ) * gaussianKernel δ μ q) := by
    ext q; by_cases hq : θ < q
    · simp [Set.mem_Ioi.mpr hq, max_eq_left (sub_pos.mpr hq).le]
    · push Not at hq; simp [Set.mem_Ioi, not_lt.mpr hq, max_eq_right (sub_nonpos.mpr hq)]
  rw [hsplit, integral_indicator measurableSet_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x ↦ -(δ / √(2 * π)) * Real.exp (-(x - μ) ^ 2 / (2 * δ ^ 2)) -
      ((μ - θ) / 2) * erfc ((x - μ) / (√2 * δ)))
    (g' := fun q ↦ (q - θ) * gaussianKernel δ μ q) (a := θ) (l := 0)
    (fun q _ ↦ hasDerivAt_gaussian_excess_antideriv hδ μ θ q)
    (fun q hq ↦ mul_nonneg (sub_pos.mpr hq).le (gaussianKernel_nonneg δ μ q))
    (tendsto_gaussian_excess_antideriv_atTop hδ μ θ)]
  ring

/-- Two-dimensional Gaussian KDE smoothed sensitivity expectation `𝔼^{kde}_{l,k}[ψ(θ, ·, ·)]`
marginalizing the sensitivity coordinate `qz` explicitly. -/
def kdeExpectationPsi (τ θ δq : ℝ) (N : ℕ) (qSamp qzSamp : Fin N → ℝ) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N,
    qzSamp i * ∫ q, (max (q - θ) 0 / (1 - τ)) * gaussianKernel δq (qSamp i) q
lemma kdeExpectationPsi_def (τ θ δq : ℝ) (N : ℕ) :
    kdeExpectationPsi τ θ δq N = fun qSamp qzSamp ↦ -(N : ℝ)⁻¹ * ∑ i : Fin N,
      qzSamp i * ∫ q, (max (q - θ) 0 / (1 - τ)) * gaussianKernel δq (qSamp i) q := by rfl
@[simp, grind =] lemma kdeExpectationPsi_apply (τ θ δq : ℝ) (N : ℕ) (qSamp qzSamp : Fin N → ℝ) :
    kdeExpectationPsi τ θ δq N qSamp qzSamp = -(N : ℝ)⁻¹ * ∑ i : Fin N,
      qzSamp i * ∫ q, (max (q - θ) 0 / (1 - τ)) * gaussianKernel δq (qSamp i) q := by rfl

private lemma integral_2d_cvarPsiKernel_gaussian {δqz : ℝ} (hδqz : 0 < δqz)
    (τ θ δq μq μqz : ℝ) :
    (∫ p : ℝ × ℝ, cvarPsiKernel τ θ p.1 p.2 *
        (gaussianKernel δq μq p.1 * gaussianKernel δqz μqz p.2) ∂(volume.prod volume)) =
      -(μqz * ∫ q, (max (q - θ) 0 / (1 - τ)) * gaussianKernel δq μq q) := by
  let fq : ℝ → ℝ := fun q ↦ (max (q - θ) 0 / (1 - τ)) * gaussianKernel δq μq q
  let fqz : ℝ → ℝ := fun qz ↦ qz * gaussianKernel δqz μqz qz
  have hcongr : (fun p : ℝ × ℝ ↦ cvarPsiKernel τ θ p.1 p.2 *
      (gaussianKernel δq μq p.1 * gaussianKernel δqz μqz p.2)) = fun p ↦ -(fq p.1 * fqz p.2) := by
    ext p; dsimp only [fq, fqz]; rw [cvarPsiKernel_apply, div_eq_mul_inv]; ring
  rw [hcongr, integral_neg, integral_prod_mul fq fqz]
  dsimp only [fqz, fq]; rw [integral_mul_gaussianKernel_eq_mean hδqz μqz, mul_comm]

/-- Two-dimensional product-Gaussian Fubini identity: on `volume.prod volume`, the sample average of
2D product-Gaussian integrals of `cvarPsiKernel τ θ` equals `kdeExpectationPsi` whenever
`0 < δqz`. -/
theorem kdeExpectationPsi_eq_2d_integral {δqz : ℝ} (hδqz : 0 < δqz) (τ θ δq : ℝ)
    (N : ℕ) (qSamp qzSamp : Fin N → ℝ) :
    sampleAverage N (fun i ↦ ∫ p : ℝ × ℝ, cvarPsiKernel τ θ p.1 p.2 *
      (gaussianKernel δq (qSamp i) p.1 * gaussianKernel δqz (qzSamp i) p.2)
      ∂(volume.prod volume)) = kdeExpectationPsi τ θ δq N qSamp qzSamp := by
  simp only [sampleAverage_apply, kdeExpectationPsi_apply,
    integral_2d_cvarPsiKernel_gaussian hδqz, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- Closed-form evaluation of `kdeExpectationPsi` via `TauCeti.Real.erfc` when `0 < δq`. -/
theorem kdeExpectationPsi_eq_closed_form {δq : ℝ} (hδq : 0 < δq) (τ θ : ℝ)
    (N : ℕ) (qSamp qzSamp : Fin N → ℝ) :
    kdeExpectationPsi τ θ δq N qSamp qzSamp =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, qzSamp i * ((1 - τ)⁻¹ *
        ((δq / √(2 * π)) * Real.exp (-(θ - qSamp i) ^ 2 / (2 * δq ^ 2)) +
          ((qSamp i - θ) / 2) * erfc ((θ - qSamp i) / (√2 * δq)))) := by
  rw [kdeExpectationPsi_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun q ↦ (max (q - θ) 0 / (1 - τ)) * gaussianKernel δq (qSamp i) q) =
      fun q ↦ (1 - τ)⁻¹ * (max (q - θ) 0 * gaussianKernel δq (qSamp i) q) by
    ext q; rw [div_eq_mul_inv]; ring,
    integral_const_mul, integral_max_sub_mul_gaussianKernel_eq hδq (qSamp i) θ]

/-- Four-dimensional Gaussian KDE smoothed level-difference expectation
`𝔼^{kde}_{l,l-1,k}[ψ(θ, Q_l, Q_{z^k,l}) - ψ(θ, Q_{l-1}, Q_{z^k,l-1})]`. -/
def kdeExpectationPsiDiff (τ θ δqf δqc : ℝ) (N : ℕ)
    (qfSamp qzfSamp qcSamp qzcSamp : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    (qzcSamp i * (∫ qc, (max (qc - θ) 0 / (1 - τ)) * gaussianKernel δqc (qcSamp i) qc) -
      qzfSamp i * ∫ qf, (max (qf - θ) 0 / (1 - τ)) * gaussianKernel δqf (qfSamp i) qf)
lemma kdeExpectationPsiDiff_def (τ θ δqf δqc : ℝ) (N : ℕ) :
    kdeExpectationPsiDiff τ θ δqf δqc N = fun qfSamp qzfSamp qcSamp qzcSamp ↦ (N : ℝ)⁻¹ *
      ∑ i : Fin N,
        (qzcSamp i * (∫ qc, (max (qc - θ) 0 / (1 - τ)) * gaussianKernel δqc (qcSamp i) qc) -
          qzfSamp i * ∫ qf, (max (qf - θ) 0 / (1 - τ)) * gaussianKernel δqf (qfSamp i) qf) := by
  rfl
@[simp, grind =] lemma kdeExpectationPsiDiff_apply (τ θ δqf δqc : ℝ) (N : ℕ)
    (qfSamp qzfSamp qcSamp qzcSamp : Fin N → ℝ) :
    kdeExpectationPsiDiff τ θ δqf δqc N qfSamp qzfSamp qcSamp qzcSamp = (N : ℝ)⁻¹ *
      ∑ i : Fin N,
        (qzcSamp i * (∫ qc, (max (qc - θ) 0 / (1 - τ)) * gaussianKernel δqc (qcSamp i) qc) -
          qzfSamp i * ∫ qf, (max (qf - θ) 0 / (1 - τ)) * gaussianKernel δqf (qfSamp i) qf) := by
  rfl

private lemma integrable_2d_gaussian_prod (δq δqz μq μqz : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianKernel δq μq p.1 * gaussianKernel δqz μqz p.2)
      (volume.prod volume) :=
  (integrable_gaussianKernel δq μq).mul_prod (integrable_gaussianKernel δqz μqz)

private lemma integral_2d_gaussian_prod_eq_one {δq δqz : ℝ} (hδq : 0 < δq) (hδqz : 0 < δqz)
    (μq μqz : ℝ) :
    (∫ p : ℝ × ℝ, gaussianKernel δq μq p.1 * gaussianKernel δqz μqz p.2 ∂(volume.prod volume)) =
      1 := by
  rw [integral_prod_mul (gaussianKernel δq μq) (gaussianKernel δqz μqz),
    integral_gaussianKernel_eq_one hδq μq, integral_gaussianKernel_eq_one hδqz μqz, mul_one]

private lemma integrable_2d_cvarPsiKernel_gaussian {δq δqz : ℝ} (hδq : 0 < δq) (hδqz : 0 < δqz)
    (τ θ μq μqz : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ cvarPsiKernel τ θ p.1 p.2 *
      (gaussianKernel δq μq p.1 * gaussianKernel δqz μqz p.2)) (volume.prod volume) := by
  refine ((((integrable_max_sub_mul_gaussianKernel hδq μq θ).const_mul (1 - τ)⁻¹).mul_prod
    (integrable_mul_gaussianKernel hδqz μqz)).neg).congr (ae_of_all _ fun p ↦ ?_)
  simp only [Pi.neg_apply, cvarPsiKernel_apply]; ring

/-- Four-dimensional product-Gaussian Fubini identity: on `(volume.prod volume).prod (volume.prod
volume)`, the sample average of 4D product-Gaussian integrals of coupled fine-minus-coarse
`cvarPsiKernel` evaluations equals `kdeExpectationPsiDiff` whenever all four bandwidths are
strictly positive. -/
theorem kdeExpectationPsiDiff_eq_4d_integral {δqf δqzf δqc δqzc : ℝ}
    (hδqf : 0 < δqf) (hδqzf : 0 < δqzf) (hδqc : 0 < δqc) (hδqzc : 0 < δqzc) (τ θ : ℝ)
    (N : ℕ) (qfSamp qzfSamp qcSamp qzcSamp : Fin N → ℝ) :
    sampleAverage N (fun i ↦ ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
      (cvarPsiKernel τ θ w.1.1 w.1.2 - cvarPsiKernel τ θ w.2.1 w.2.2) *
        ((gaussianKernel δqf (qfSamp i) w.1.1 * gaussianKernel δqzf (qzfSamp i) w.1.2) *
          (gaussianKernel δqc (qcSamp i) w.2.1 * gaussianKernel δqzc (qzcSamp i) w.2.2))
      ∂((volume.prod volume).prod (volume.prod volume))) =
      kdeExpectationPsiDiff τ θ δqf δqc N qfSamp qzfSamp qcSamp qzcSamp := by
  rw [sampleAverage_apply, kdeExpectationPsiDiff_apply]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  let kf : ℝ × ℝ → ℝ := fun p ↦
    gaussianKernel δqf (qfSamp i) p.1 * gaussianKernel δqzf (qzfSamp i) p.2
  let kc : ℝ × ℝ → ℝ := fun p ↦
    gaussianKernel δqc (qcSamp i) p.1 * gaussianKernel δqzc (qzcSamp i) p.2
  let ψf : ℝ × ℝ → ℝ := fun p ↦ cvarPsiKernel τ θ p.1 p.2 * kf p
  let ψc : ℝ × ℝ → ℝ := fun p ↦ cvarPsiKernel τ θ p.1 p.2 * kc p
  have hsplit : (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (cvarPsiKernel τ θ w.1.1 w.1.2 - cvarPsiKernel τ θ w.2.1 w.2.2) * (kf w.1 * kc w.2)) =
      fun w ↦ ψf w.1 * kc w.2 - kf w.1 * ψc w.2 := by ext w; dsimp only [ψf, ψc, kf, kc]; ring
  have hint_f : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ ψf w.1 * kc w.2)
      ((volume.prod volume).prod (volume.prod volume)) :=
    (integrable_2d_cvarPsiKernel_gaussian hδqf hδqzf τ θ (qfSamp i) (qzfSamp i)).mul_prod
      (integrable_2d_gaussian_prod δqc δqzc (qcSamp i) (qzcSamp i))
  have hint_c : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ kf w.1 * ψc w.2)
      ((volume.prod volume).prod (volume.prod volume)) :=
    (integrable_2d_gaussian_prod δqf δqzf (qfSamp i) (qzfSamp i)).mul_prod
      (integrable_2d_cvarPsiKernel_gaussian hδqc hδqzc τ θ (qcSamp i) (qzcSamp i))
  rw [hsplit, integral_sub (f := fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ ψf w.1 * kc w.2)
      (g := fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ kf w.1 * ψc w.2) hint_f hint_c,
    integral_prod_mul ψf kc, integral_prod_mul kf ψc,
    integral_2d_gaussian_prod_eq_one hδqc hδqzc (qcSamp i) (qzcSamp i),
    integral_2d_gaussian_prod_eq_one hδqf hδqzf (qfSamp i) (qzfSamp i),
    integral_2d_cvarPsiKernel_gaussian hδqzf τ θ δqf (qfSamp i) (qzfSamp i),
    integral_2d_cvarPsiKernel_gaussian hδqzc τ θ δqc (qcSamp i) (qzcSamp i)]
  ring

/-- Algebraic consistency: `kdeExpectationPsiDiff` equals the difference of fine and coarse
`kdeExpectationPsi` evaluations. -/
theorem kdeExpectationPsiDiff_eq_sub (τ θ δqf δqc : ℝ) (N : ℕ)
    (qfSamp qzfSamp qcSamp qzcSamp : Fin N → ℝ) :
    kdeExpectationPsiDiff τ θ δqf δqc N qfSamp qzfSamp qcSamp qzcSamp =
      kdeExpectationPsi τ θ δqf N qfSamp qzfSamp -
        kdeExpectationPsi τ θ δqc N qcSamp qzcSamp := by
  rw [kdeExpectationPsiDiff_apply, kdeExpectationPsi_apply, kdeExpectationPsi_apply,
    Finset.sum_sub_distrib]; ring

end GaussianKDE

/-! ### 2. Fourth-Derivative 5-Point Central Finite Difference and Grid Norm -/

section FourthDerivativeEstimation

/-- Second-order 5-point central finite-difference approximation to `Υ⁽⁴⁾(θ)` with step `h`. -/
def centralDiffFourthDeriv (h : ℝ) (Υ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (Υ (θ - 2 * h) - 4 * Υ (θ - h) + 6 * Υ θ - 4 * Υ (θ + h) + Υ (θ + 2 * h)) / h ^ 4
lemma centralDiffFourthDeriv_def (h : ℝ) : centralDiffFourthDeriv h = fun Υ θ ↦
    (Υ (θ - 2 * h) - 4 * Υ (θ - h) + 6 * Υ θ - 4 * Υ (θ + h) + Υ (θ + 2 * h)) / h ^ 4 := by rfl
@[simp, grind =] lemma centralDiffFourthDeriv_apply (h : ℝ) (Υ : ℝ → ℝ) (θ : ℝ) :
    centralDiffFourthDeriv h Υ θ =
      (Υ (θ - 2 * h) - 4 * Υ (θ - h) + 6 * Υ θ - 4 * Υ (θ + h) + Υ (θ + 2 * h)) / h ^ 4 := by rfl

/-- Exactness of `centralDiffFourthDeriv` on quartic polynomials for every nonzero step `h ≠ 0`. -/
theorem centralDiffFourthDeriv_quartic {h : ℝ} (hh : h ≠ 0) (c₀ c₁ c₂ c₃ c₄ θ : ℝ) :
    centralDiffFourthDeriv h
        (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) θ = 24 * c₄ := by
  rw [centralDiffFourthDeriv_apply]
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  field_simp [hh4]; ring

/-- Uniform grid maximum `max_{i : Fin (n' + 2)} |Υ4 (equidistantNode a b n' i)|` on `[a, b]`. -/
def gridMaxFourthDeriv (a b : ℝ) (n' : ℕ) (Υ4 : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n' + 2) ↦ |Υ4 (equidistantNode a b n' i)|)
lemma gridMaxFourthDeriv_def (a b : ℝ) (n' : ℕ) : gridMaxFourthDeriv a b n' = fun Υ4 ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (n' + 2) ↦ |Υ4 (equidistantNode a b n' i)|) := by rfl
@[simp, grind =] lemma gridMaxFourthDeriv_apply (a b : ℝ) (n' : ℕ) (Υ4 : ℝ → ℝ) :
    gridMaxFourthDeriv a b n' Υ4 = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (n' + 2) ↦ |Υ4 (equidistantNode a b n' i)|) := by rfl

/-- Nonnegativity of `gridMaxFourthDeriv a b n' Υ4`. -/
theorem gridMaxFourthDeriv_nonneg (a b : ℝ) (n' : ℕ) (Υ4 : ℝ → ℝ) :
    0 ≤ gridMaxFourthDeriv a b n' Υ4 := by
  rw [gridMaxFourthDeriv_apply]
  exact (abs_nonneg (Υ4 (equidistantNode a b n' 0))).trans
    (Finset.le_sup' (fun i : Fin (n' + 2) ↦ |Υ4 (equidistantNode a b n' i)|) (Finset.mem_univ 0))

/-- Every nodal magnitude `|Υ4 (equidistantNode a b n' i)|` is bounded by `gridMaxFourthDeriv`. -/
theorem abs_apply_equidistantNode_le_gridMaxFourthDeriv (a b : ℝ) (n' : ℕ) (Υ4 : ℝ → ℝ)
    (i : Fin (n' + 2)) : |Υ4 (equidistantNode a b n' i)| ≤ gridMaxFourthDeriv a b n' Υ4 := by
  rw [gridMaxFourthDeriv_apply]
  exact Finset.le_sup' (fun j : Fin (n' + 2) ↦ |Υ4 (equidistantNode a b n' j)|)
    (Finset.mem_univ i)

/-- Squared discrete grid maximum is bounded above by `linfSqIcc a b Υ4` when `a ≤ b` and `Υ4` is
continuous on `Set.Icc a b`. -/
theorem gridMaxFourthDeriv_sq_le_linfSqIcc {a b : ℝ} (hab : a ≤ b) (n' : ℕ) {Υ4 : ℝ → ℝ}
    (hcont : ContinuousOn Υ4 (Set.Icc a b)) :
    (gridMaxFourthDeriv a b n' Υ4) ^ 2 ≤ linfSqIcc a b Υ4 := by
  have hb := (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  have hle : gridMaxFourthDeriv a b n' Υ4 ≤ sSup ((fun θ ↦ |Υ4 θ|) '' Set.Icc a b) := by
    rw [gridMaxFourthDeriv_apply]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      le_csSup hb ⟨equidistantNode a b n' i, equidistantNode_mem_Icc hab n' i, rfl⟩
  rw [linfSqIcc_apply]; exact pow_le_pow_left₀ (gridMaxFourthDeriv_nonneg a b n' Υ4) hle 2

/-- Upper mid-hierarchy level index `⌈L / 2⌉ = (L + 1) / 2` for an `L`-level MLMC hierarchy. -/
def midHierarchyLevelCeil (L : ℕ) : ℕ := (L + 1) / 2
lemma midHierarchyLevelCeil_def : midHierarchyLevelCeil = fun L ↦ (L + 1) / 2 := by rfl
@[simp, grind =] lemma midHierarchyLevelCeil_apply (L : ℕ) :
    midHierarchyLevelCeil L = (L + 1) / 2 := by rfl

/-- Lower mid-hierarchy level index `⌊L / 2⌋ = L / 2` for an `L`-level MLMC hierarchy. -/
def midHierarchyLevelFloor (L : ℕ) : ℕ := L / 2
lemma midHierarchyLevelFloor_def : midHierarchyLevelFloor = fun L ↦ L / 2 := by rfl
@[simp, grind =] lemma midHierarchyLevelFloor_apply (L : ℕ) :
    midHierarchyLevelFloor L = L / 2 := by rfl

/-- The ceiling and floor mid-hierarchy level indices coincide if and only if `Even L`. -/
theorem midHierarchyLevelCeil_eq_floor_iff (L : ℕ) :
    midHierarchyLevelCeil L = midHierarchyLevelFloor L ↔ Even L := by
  rw [midHierarchyLevelCeil_apply, midHierarchyLevelFloor_apply, Nat.even_iff]; omega

end FourthDerivativeEstimation

/-! ### 3. CMLMC Gradient-Descent Iteration and Cumulative MLMC Cost -/

section CMLMCAlgorithmAndCost

variable {d : ℕ}

/-- Joint gradient estimate `(Φ̂_L'(θ; z), Ψ̂_L'(θ; z) + 2 κ (z - zRef))` in `WithLp 2`. -/
def cmlmcGradEstimate (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d)) (PhiHat' : ℝ → ℝ)
    (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) (θ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (PhiHat' θ, PsiHat' θ + (2 * κ) • (z - zRef))
lemma cmlmcGradEstimate_def (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PhiHat' : ℝ → ℝ) (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) :
    cmlmcGradEstimate κ zRef PhiHat' PsiHat' =
      fun θ z ↦ WithLp.toLp 2 (PhiHat' θ, PsiHat' θ + (2 * κ) • (z - zRef)) := by rfl
@[simp, grind =] lemma cmlmcGradEstimate_apply (κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PhiHat' : ℝ → ℝ) (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cmlmcGradEstimate κ zRef PhiHat' PsiHat' θ z =
      WithLp.toLp 2 (PhiHat' θ, PsiHat' θ + (2 * κ) • (z - zRef)) := by rfl

/-- Design gradient-descent step `z_{j+1} = z_j - α • (Ψ̂_L'(θ_j; z_j) + 2 κ (z_j - zRef))`. -/
def cmlmcGradStep (α κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) (θj : ℝ) (zj : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := zj - α • (PsiHat' θj + (2 * κ) • (zj - zRef))
lemma cmlmcGradStep_def (α κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) :
    cmlmcGradStep α κ zRef PsiHat' =
      fun θj zj ↦ zj - α • (PsiHat' θj + (2 * κ) • (zj - zRef)) := by rfl
@[simp, grind =] lemma cmlmcGradStep_apply (α κ : ℝ) (zRef : EuclideanSpace ℝ (Fin d))
    (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) (θj : ℝ) (zj : EuclideanSpace ℝ (Fin d)) :
    cmlmcGradStep α κ zRef PsiHat' θj zj =
      zj - α • (PsiHat' θj + (2 * κ) • (zj - zRef)) := by rfl

/-- Relative squared-norm stopping residual `‖gj‖ ^ 2 / ‖g0‖ ^ 2`. -/
def cmlmcResidual (gj g0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : ℝ := ‖gj‖ ^ 2 / ‖g0‖ ^ 2
lemma cmlmcResidual_def : cmlmcResidual (d := d) = fun gj g0 ↦ ‖gj‖ ^ 2 / ‖g0‖ ^ 2 := by rfl
@[simp, grind =] lemma cmlmcResidual_apply (gj g0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    cmlmcResidual gj g0 = ‖gj‖ ^ 2 / ‖g0‖ ^ 2 := by rfl

/-- Adaptive CMLMC gradient MSE accuracy condition with linear tolerance factor `η`. -/
def IsCmlmcGradientToleranceMet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b η κ : ℝ)
    (z zRef : EuclideanSpace ℝ (Fin d)) (PhiHat' : Ω → ℝ → ℝ) (Phi' : ℝ → ℝ)
    (PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (Psi' : ℝ → EuclideanSpace ℝ (Fin d))
    (prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : Prop :=
  gradEstimateMSE P a b PhiHat' Phi' (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
    (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤ η * ‖prevGrad‖ ^ 2
lemma isCmlmcGradientToleranceMet_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b η κ : ℝ) (z zRef : EuclideanSpace ℝ (Fin d)) (PhiHat' : Ω → ℝ → ℝ) (Phi' : ℝ → ℝ)
    (PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (Psi' : ℝ → EuclideanSpace ℝ (Fin d))
    (prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsCmlmcGradientToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad =
      (gradEstimateMSE P a b PhiHat' Phi' (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
        (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤ η * ‖prevGrad‖ ^ 2) := by rfl
@[simp, grind =] lemma isCmlmcGradientToleranceMet_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b η κ : ℝ} {z zRef : EuclideanSpace ℝ (Fin d)}
    {PhiHat' : Ω → ℝ → ℝ} {Phi' : ℝ → ℝ} {PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    {Psi' : ℝ → EuclideanSpace ℝ (Fin d)} {prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    IsCmlmcGradientToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad ↔
      gradEstimateMSE P a b PhiHat' Phi' (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
        (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤ η * ‖prevGrad‖ ^ 2 := by rfl

/-- Adaptive CMLMC gradient MSE accuracy condition with squared tolerance factor `η ^ 2`. -/
def IsCmlmcSquaredToleranceMet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b η κ : ℝ)
    (z zRef : EuclideanSpace ℝ (Fin d)) (PhiHat' : Ω → ℝ → ℝ) (Phi' : ℝ → ℝ)
    (PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (Psi' : ℝ → EuclideanSpace ℝ (Fin d))
    (prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : Prop :=
  gradEstimateMSE P a b PhiHat' Phi' (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
    (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤ η ^ 2 * ‖prevGrad‖ ^ 2
lemma isCmlmcSquaredToleranceMet_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b η κ : ℝ) (z zRef : EuclideanSpace ℝ (Fin d)) (PhiHat' : Ω → ℝ → ℝ) (Phi' : ℝ → ℝ)
    (PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (Psi' : ℝ → EuclideanSpace ℝ (Fin d))
    (prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    IsCmlmcSquaredToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad =
      (gradEstimateMSE P a b PhiHat' Phi' (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
        (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤ η ^ 2 * ‖prevGrad‖ ^ 2) := by rfl
@[simp, grind =] lemma isCmlmcSquaredToleranceMet_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b η κ : ℝ} {z zRef : EuclideanSpace ℝ (Fin d)}
    {PhiHat' : Ω → ℝ → ℝ} {Phi' : ℝ → ℝ} {PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    {Psi' : ℝ → EuclideanSpace ℝ (Fin d)} {prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    IsCmlmcSquaredToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad ↔
      gradEstimateMSE P a b PhiHat' Phi' (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
        (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤ η ^ 2 * ‖prevGrad‖ ^ 2 := by rfl

/-- When `0 ≤ η` and `η ≤ 1`, `IsCmlmcSquaredToleranceMet` implies
`IsCmlmcGradientToleranceMet`. -/
theorem isCmlmcGradientToleranceMet_of_squared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b η κ : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) {z zRef : EuclideanSpace ℝ (Fin d)}
    {PhiHat' : Ω → ℝ → ℝ} {Phi' : ℝ → ℝ} {PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    {Psi' : ℝ → EuclideanSpace ℝ (Fin d)} {prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hsq : IsCmlmcSquaredToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad) :
    IsCmlmcGradientToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad := by
  rw [isCmlmcSquaredToleranceMet_iff] at hsq; rw [isCmlmcGradientToleranceMet_iff]
  exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith : η ^ 2 ≤ η) (sq_nonneg ‖prevGrad‖))

/-- Sufficient calibration criterion for `IsCmlmcGradientToleranceMet` via
`prop_gradient_error_bound`. -/
theorem isCmlmcGradientToleranceMet_of_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b η κ : ℝ} {z zRef : EuclideanSpace ℝ (Fin d)} {PhiHat' : Ω → ℝ → ℝ} {Phi' : ℝ → ℝ}
    {PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)} {Psi' : ℝ → EuclideanSpace ℝ (Fin d)}
    {prevGrad : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (hsum : mseLinfOn P a b PhiHat' Phi' +
        ∑ k : Fin d, mseLinfOn P a b (fun ω θ ↦ PsiHat' ω θ k) (fun θ ↦ Psi' θ k) ≤
      η * ‖prevGrad‖ ^ 2) :
    IsCmlmcGradientToleranceMet P a b η κ z zRef PhiHat' Phi' PsiHat' Psi' prevGrad := by
  rw [isCmlmcGradientToleranceMet_iff, prop_gradient_error_bound]; exact hsum

/-- Interior threshold optimality: if `θj ∈ Set.Ioo θMin θMax` minimizes `mlmcSplinePhi` on
`Set.Icc θMin θMax` (`θMin < θMax`), then `mlmcSplinePhiDeriv ... θj = 0` and `cmlmcGradEstimate`
has squared Euclidean norm `‖PsiHat' θj + (2 * κ) • (zj - zRef)‖ ^ 2`. -/
theorem cmlmcGradEstimate_theta_zero {θMin θMax : ℝ} (hθ : θMin < θMax) (n : ℕ)
    (τ κ : ℝ) (zRef zj : EuclideanSpace ℝ (Fin d)) (N : ℕ → ℕ) (L : ℕ)
    (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ)
    (PsiHat' : ℝ → EuclideanSpace ℝ (Fin d)) {θj : ℝ} (hθj_int : θj ∈ Set.Ioo θMin θMax)
    (hmin : IsMinOn (mlmcSplinePhi θMin θMax n τ N L Q0 Qf Qc) (Set.Icc θMin θMax) θj) :
    mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc θj = 0 ∧
      cmlmcGradEstimate κ zRef (mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc) PsiHat' θj zj =
        WithLp.toLp 2 (0, PsiHat' θj + (2 * κ) • (zj - zRef)) ∧
      ‖cmlmcGradEstimate κ zRef (mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc) PsiHat'
          θj zj‖ ^ 2 = ‖PsiHat' θj + (2 * κ) • (zj - zRef)‖ ^ 2 := by
  have hzero : mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc θj = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hθj_int.1 hθj_int.2)).hasDerivAt_eq_zero
      (hasDerivAt_mlmcSplinePhi hθ n τ N L Q0 Qf Qc θj)
  have hest : cmlmcGradEstimate κ zRef (mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc)
      PsiHat' θj zj = WithLp.toLp 2 (0, PsiHat' θj + (2 * κ) • (zj - zRef)) := by
    rw [cmlmcGradEstimate_apply, hzero]
  refine ⟨hzero, hest, ?_⟩
  rw [hest, WithLp.prod_norm_sq_eq_of_L2]; simp

/-- Single-iteration MLMC computational cost across level `0` and coupled levels `1, …, L`. -/
def mlmcHierarchyCost (L : ℕ) (N : ℕ → ℕ) (costQ : ℕ → ℝ) : ℝ :=
  (N 0 : ℝ) * costQ 0 + ∑ l ∈ Finset.Icc 1 L, (N l : ℝ) * (costQ l + costQ (l - 1))
lemma mlmcHierarchyCost_def (L : ℕ) : mlmcHierarchyCost L = fun N costQ ↦
    (N 0 : ℝ) * costQ 0 + ∑ l ∈ Finset.Icc 1 L, (N l : ℝ) * (costQ l + costQ (l - 1)) := by rfl
@[simp, grind =] lemma mlmcHierarchyCost_apply (L : ℕ) (N : ℕ → ℕ) (costQ : ℕ → ℝ) :
    mlmcHierarchyCost L N costQ =
      (N 0 : ℝ) * costQ 0 + ∑ l ∈ Finset.Icc 1 L, (N l : ℝ) * (costQ l + costQ (l - 1)) := by rfl

/-- Nonnegativity of `mlmcHierarchyCost L N costQ` when `0 ≤ costQ l` for all `l ≤ L`. -/
theorem mlmcHierarchyCost_nonneg {L : ℕ} (N : ℕ → ℕ) {costQ : ℕ → ℝ}
    (hcost : ∀ l ≤ L, 0 ≤ costQ l) : 0 ≤ mlmcHierarchyCost L N costQ := by
  rw [mlmcHierarchyCost_apply]
  refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcost 0 (Nat.zero_le L)))
    (Finset.sum_nonneg fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hcost l hl.2) (hcost (l - 1) (by omega)))

/-- Cumulative MLMC computational cost across optimization iterations `0, …, j`. -/
def cumulativeMlmcCost (j L : ℕ) (N : ℕ → ℕ → ℕ) (costQ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), mlmcHierarchyCost L (N i) costQ
lemma cumulativeMlmcCost_def (j L : ℕ) : cumulativeMlmcCost j L = fun N costQ ↦
    ∑ i ∈ Finset.range (j + 1), mlmcHierarchyCost L (N i) costQ := by rfl
@[simp, grind =] lemma cumulativeMlmcCost_apply (j L : ℕ) (N : ℕ → ℕ → ℕ) (costQ : ℕ → ℝ) :
    cumulativeMlmcCost j L N costQ =
      ∑ i ∈ Finset.range (j + 1), mlmcHierarchyCost L (N i) costQ := by rfl

/-- Nonnegativity of `cumulativeMlmcCost j L N costQ` when `0 ≤ costQ l` for all `l ≤ L`. -/
theorem cumulativeMlmcCost_nonneg (j : ℕ) {L : ℕ} (N : ℕ → ℕ → ℕ) {costQ : ℕ → ℝ}
    (hcost : ∀ l ≤ L, 0 ≤ costQ l) : 0 ≤ cumulativeMlmcCost j L N costQ := by
  rw [cumulativeMlmcCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ mlmcHierarchyCost_nonneg (N i) hcost

/-- Monotonicity of `cumulativeMlmcCost` in `j` when `0 ≤ costQ l` for all `l ≤ L`. -/
theorem cumulativeMlmcCost_mono {j₁ j₂ L : ℕ} (hj : j₁ ≤ j₂) (N : ℕ → ℕ → ℕ) {costQ : ℕ → ℝ}
    (hcost : ∀ l ≤ L, 0 ≤ costQ l) :
    cumulativeMlmcCost j₁ L N costQ ≤ cumulativeMlmcCost j₂ L N costQ := by
  rw [cumulativeMlmcCost_apply, cumulativeMlmcCost_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
    fun i _ _ ↦ mlmcHierarchyCost_nonneg (N i) hcost

end CMLMCAlgorithmAndCost

/-! ### 4. Non-Degenerate Multilevel & Gaussian KDE Witness -/

section Witness

open scoped ContDiff in
/-- Non-degenerate 2-level (`L = 1`), 3-node (`n = 1` on `[0, 2]`), 2-design-variable (`d = 2`)
witness on `P = volume.restrict (Set.Icc (0 : ℝ) 1)` verifying closed-form 2D Gaussian KDE
sensitivity, telescoping expectation (`-6`), global `ContDiff ℝ 2` spline regularity, Bochner
expectation commutation (`2`), Gaussian excess-loss integral (`1 / √(2 * π)`), nonzero MSE
satisfaction of `IsCmlmcGradientToleranceMet`, and cumulative MLMC cost (`20`). -/
theorem mlmcSensitivity_kde_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let N : ℕ → ℕ := fun l ↦ if l = 0 then 4 else 2
    let Q0 : Fin (N 0) → ℝ → ℝ := fun _ t ↦ 2 + t
    let Qz0 : Fin (N 0) → ℝ → ℝ := fun _ _ ↦ 1
    let Qf : (l : Fin 1) → Fin (N (l.1 + 1)) → ℝ → ℝ := fun _ _ t ↦ 2 + 2 * t
    let Qzf : (l : Fin 1) → Fin (N (l.1 + 1)) → ℝ → ℝ := fun _ _ _ ↦ 1
    let Qc : (l : Fin 1) → Fin (N (l.1 + 1)) → ℝ → ℝ := fun _ _ t ↦ 2 + t
    let Qzc : (l : Fin 1) → Fin (N (l.1 + 1)) → ℝ → ℝ := fun _ _ _ ↦ 1
    kdeExpectationPsi (1 / 2) 0 1 2 ![0, 0] ![1, 3] = -(4 / √(2 * π)) ∧
      (∫ t, mlmcPointwisePsi (1 / 2) 0 N 1 (fun i ↦ Q0 i t) (fun i ↦ Qz0 i t)
        (fun l i ↦ Qf l i t) (fun l i ↦ Qzf l i t)
        (fun l i ↦ Qc l i t) (fun l i ↦ Qzc l i t) ∂P) = -6 ∧
      (∀ t : ℝ, ContDiff ℝ 2 (mlmcSplinePsi 0 2 1 (1 / 2) N 1 (fun i ↦ Q0 i t) (fun i ↦ Qz0 i t)
        (fun l i ↦ Qf l i t) (fun l i ↦ Qzf l i t)
        (fun l i ↦ Qc l i t) (fun l i ↦ Qzc l i t))) ∧
      (∫ t, mlmcSplinePsiDeriv 0 2 1 (1 / 2) N 1 (fun i ↦ Q0 i t) (fun i ↦ Qz0 i t)
        (fun l i ↦ Qf l i t) (fun l i ↦ Qzf l i t)
        (fun l i ↦ Qc l i t) (fun l i ↦ Qzc l i t) 1 ∂P) = 2 ∧
      (∫ q, max (q - 0) 0 * gaussianKernel 1 0 q) = 1 / √(2 * π) ∧
      IsCmlmcGradientToleranceMet P 0 2 (1 / 2) 1 (WithLp.toLp 2 ![1, 2]) 0
        (fun _ θ ↦ θ + 1 / 4) (fun θ ↦ θ)
        (fun _ θ ↦ WithLp.toLp 2 ![2 * θ + 1 / 4, -θ + 1 / 4])
        (fun θ ↦ WithLp.toLp 2 ![2 * θ, -θ]) (WithLp.toLp 2 (1, 0)) ∧
      cumulativeMlmcCost 1 1 (fun _ ↦ N) (fun l ↦ (l : ℝ) + 1) = 20 := by
  intro P N Q0 Qz0 Qf Qzf Qc Qzc
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hN : ∀ l ≤ 1, 0 < N l := fun l hl ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl <;> decide
  have hint_id : ∫ t, t ∂P = 1 / 2 := by
    rw [show P = volume.restrict (Set.Ioc (0 : ℝ) 1) from
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  have hid_int : Integrable (fun t : ℝ ↦ t) P :=
    MemLp.integrable (q := 1) le_rfl (MemLp.of_bound aestronglyMeasurable_id 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2))
  have hlin_ae : ∀ c θ : ℝ, 0 ≤ c → θ ≤ 2 →
      (fun t ↦ cvarPsiKernel (1 / 2) θ (2 + c * t) 1) =ᵐ[P]
        fun t ↦ (-2 * (2 - θ)) + (-2 * c) * t := fun c θ hc hθ2 ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hnn : 0 ≤ 2 + c * t - θ := by linarith [mul_nonneg hc ht.1]
    simp only [cvarPsiKernel_apply, mul_one, max_eq_left hnn]; ring
  have hlin_int : ∀ c θ : ℝ, 0 ≤ c → θ ≤ 2 →
      Integrable (fun t : ℝ ↦ cvarPsiKernel (1 / 2) θ (2 + c * t) 1) P := fun c θ hc hθ2 ↦
    ((integrable_const (-2 * (2 - θ))).add (hid_int.const_mul (-2 * c))).congr
      (hlin_ae c θ hc hθ2).symm
  have hlin_eval : ∀ c θ : ℝ, 0 ≤ c → θ ≤ 2 →
      ∫ t, cvarPsiKernel (1 / 2) θ (2 + c * t) 1 ∂P = -(4 + c) + 2 * θ := fun c θ hc hθ2 ↦ by
    rw [integral_congr_ae (hlin_ae c θ hc hθ2),
      integral_add (f := fun _ ↦ -2 * (2 - θ)) (g := fun t ↦ (-2 * c) * t)
        (integrable_const _) (hid_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hint_id]; ring
  have hnode_le : ∀ r : Fin 3, equidistantNode 0 2 1 r ≤ 2 := fun r ↦
    (equidistantNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 2) 1 r).2
  let PsiLv : ℕ → ℝ → ℝ := fun l θ ↦ if l = 0 then -5 + 2 * θ else -6 + 2 * θ
  have hPsi0_int : ∀ θ : ℝ, θ ≤ 2 → ∀ i : Fin (N 0),
      Integrable (fun t ↦ cvarPsiKernel (1 / 2) θ (Q0 i t) (Qz0 i t)) P := fun θ hθ _ ↦ by
    simpa only [one_mul] using hlin_int 1 θ zero_le_one hθ
  have hPsif_int : ∀ θ : ℝ, θ ≤ 2 → ∀ (l : Fin 1) (i : Fin (N (l.1 + 1))),
      Integrable (fun t ↦ cvarPsiKernel (1 / 2) θ (Qf l i t) (Qzf l i t)) P :=
    fun θ hθ _ _ ↦ hlin_int 2 θ (by positivity) hθ
  have hPsic_int : ∀ θ : ℝ, θ ≤ 2 → ∀ (l : Fin 1) (i : Fin (N (l.1 + 1))),
      Integrable (fun t ↦ cvarPsiKernel (1 / 2) θ (Qc l i t) (Qzc l i t)) P := fun θ hθ _ _ ↦ by
    simpa only [one_mul] using hlin_int 1 θ zero_le_one hθ
  have hE0 : ∀ θ : ℝ, θ ≤ 2 → ∀ i : Fin (N 0),
      ∫ t, cvarPsiKernel (1 / 2) θ (Q0 i t) (Qz0 i t) ∂P = PsiLv 0 θ := fun θ hθ _ ↦ by
    have h1 := hlin_eval 1 θ zero_le_one hθ; simp only [one_mul] at h1
    dsimp only [Q0, Qz0, PsiLv]; rw [h1]; norm_num
  have hEf : ∀ θ : ℝ, θ ≤ 2 → ∀ (l : Fin 1) (i : Fin (N (l.1 + 1))),
      ∫ t, cvarPsiKernel (1 / 2) θ (Qf l i t) (Qzf l i t) ∂P = PsiLv (l.1 + 1) θ :=
    fun θ hθ l _ ↦ by
      fin_cases l; dsimp only [Qf, Qzf, PsiLv]; rw [hlin_eval 2 θ (by positivity) hθ]; norm_num
  have hEc : ∀ θ : ℝ, θ ≤ 2 → ∀ (l : Fin 1) (i : Fin (N (l.1 + 1))),
      ∫ t, cvarPsiKernel (1 / 2) θ (Qc l i t) (Qzc l i t) ∂P = PsiLv l.1 θ := fun θ hθ l _ ↦ by
    fin_cases l; have h1 := hlin_eval 1 θ zero_le_one hθ; simp only [one_mul] at h1
    dsimp only [Qc, Qzc, PsiLv]; rw [h1]; norm_num
  have hmlmc : ∫ t, mlmcPointwisePsi (1 / 2) 0 N 1 (fun i ↦ Q0 i t) (fun i ↦ Qz0 i t)
      (fun l i ↦ Qf l i t) (fun l i ↦ Qzf l i t)
      (fun l i ↦ Qc l i t) (fun l i ↦ Qzc l i t) ∂P = -6 := by
    simp_rw [mlmcPointwisePsi_apply]
    rw [show (-6 : ℝ) = PsiLv 1 0 by dsimp [PsiLv]; norm_num]
    exact integral_mlmcPointwiseEstimator_eq hN (hPsi0_int 0 (by norm_num))
      (hPsif_int 0 (by norm_num)) (hPsic_int 0 (by norm_num))
      (fun l ↦ PsiLv l 0) (hE0 0 (by norm_num)) (hEf 0 (by norm_num)) (hEc 0 (by norm_num))
  have hspline_deriv : ∫ t, mlmcSplinePsiDeriv 0 2 1 (1 / 2) N 1 (fun i ↦ Q0 i t)
      (fun i ↦ Qz0 i t) (fun l i ↦ Qf l i t) (fun l i ↦ Qzf l i t)
      (fun l i ↦ Qc l i t) (fun l i ↦ Qzc l i t) 1 ∂P = 2 := by
    rw [integral_mlmcSplinePsiDeriv_eq 0 2 1 (1 / 2) hN
      (fun r ↦ hPsi0_int (equidistantNode 0 2 1 r) (hnode_le r))
      (fun r ↦ hPsif_int (equidistantNode 0 2 1 r) (hnode_le r))
      (fun r ↦ hPsic_int (equidistantNode 0 2 1 r) (hnode_le r)) PsiLv
      (fun r ↦ hE0 (equidistantNode 0 2 1 r) (hnode_le r))
      (fun r ↦ hEf (equidistantNode 0 2 1 r) (hnode_le r))
      (fun r ↦ hEc (equidistantNode 0 2 1 r) (hnode_le r))]
    simpa [PsiLv] using naturalCubicSplineDeriv_affine (by norm_num : (0 : ℝ) < 2) 1 (-6) 2 1
  have hgauss : ∫ q, max (q - 0) 0 * gaussianKernel 1 0 q = 1 / √(2 * π) := by
    rw [integral_max_sub_mul_gaussianKernel_eq zero_lt_one 0 0]; simp
  have hkde : kdeExpectationPsi (1 / 2) 0 1 2 ![0, 0] ![1, 3] = -(4 / √(2 * π)) := by
    rw [kdeExpectationPsi_eq_closed_form zero_lt_one, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one, zero_mul,
      add_zero]
    ring
  have hconst_mse : ∀ f : ℝ → ℝ, mseLinfOn P 0 2 (fun _ θ ↦ f θ + 1 / 4) f = 1 / 16 := fun f ↦ by
    rw [mseLinfOn_apply, show (fun _ : ℝ ↦ linfSqIcc 0 2 (fun θ ↦ (f θ + 1 / 4) - f θ)) =
        fun _ ↦ (1 / 16 : ℝ) from funext fun _ ↦ by
      rw [show (fun θ : ℝ ↦ (f θ + 1 / 4) - f θ) = fun _ ↦ (1 / 4 : ℝ) by ext θ; ring,
        linfSqIcc_const (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      integral_const, probReal_univ, one_smul]
  have htol : IsCmlmcGradientToleranceMet P 0 2 (1 / 2) 1 (WithLp.toLp 2 ![1, 2]) 0
      (fun _ θ ↦ θ + 1 / 4) (fun θ ↦ θ)
      (fun _ θ ↦ WithLp.toLp 2 ![2 * θ + 1 / 4, -θ + 1 / 4])
      (fun θ ↦ WithLp.toLp 2 ![2 * θ, -θ]) (WithLp.toLp 2 (1, 0)) := by
    refine isCmlmcGradientToleranceMet_of_sum_le ?_
    rw [hconst_mse (fun θ ↦ θ), Fin.sum_univ_two]
    dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hconst_mse (fun θ ↦ 2 * θ), hconst_mse (fun θ ↦ -θ), WithLp.prod_norm_sq_eq_of_L2]
    simp; norm_num
  have hcost : cumulativeMlmcCost 1 1 (fun _ ↦ N) (fun l ↦ (l : ℝ) + 1) = 20 := by
    rw [cumulativeMlmcCost_apply, Finset.sum_range_succ, Finset.sum_range_one,
      mlmcHierarchyCost_apply, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp [N]; norm_num
  exact ⟨hkde, hmlmc, fun _ ↦ contDiff_mlmcSplinePsi (by norm_num) 1 (1 / 2) N 1 _ _ _ _ _ _,
    hspline_deriv, hgauss, htol, hcost⟩

end Witness

end Papers.arxiv_2210_03485
