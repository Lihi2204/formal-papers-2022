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

public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline.BochnerBounds
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Papers.arxiv_2210_03485.ProblemFormulation

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Multilevel Monte Carlo Sensitivity Estimators and Gradient MSE (`arXiv:2210.03485`)

Formalization of Sections 4.1, 4.2, and Eq. `(40)` of Section 4.4
(`sections/mlmc_for_param_expec.tex`, lines 1–90 and 146–152) of
Sundar Ganesh and Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk using
the multi-level Monte Carlo method* (`arXiv:2210.03485`, *J. Comput. Phys.* 495, 112523, 2023),
proved under standard Lean axioms: pointwise MLMC estimators and canonical bridges (`sampleAverage`,
`mlmcPointwiseEstimator`, `mlmcPointwisePhi`, `mlmcPointwisePsi`), natural cubic spline MLMC
estimators with `ContDiff ℝ 2` regularity and Bochner expectation commutation (`mlmcSplinePhi`,
`mlmcSplinePhiDeriv`, `mlmcSplinePsi`, `mlmcSplinePsiDeriv`), and Proposition 4.1 plus three-way
statistical, bias, and interpolation MSE bounds (`linfSqIcc`, `mseLinfOn`, `gradEstimateMSE`,
`prop_gradient_error_bound`, `mse_three_way_split_le`, `gradEstimateMSE_three_way_split_le`).

## Main declarations

* `sampleAverage`, `sampleAverage_eq_finiteMean`, `sampleAverage_eq_mcSampleMean`,
  `mlmcPointwiseEstimator`, `mlmcPointwiseEstimator_eq_mlmcSplitEstimator`, `mlmcPointwisePhi`,
  `mlmcPointwisePsi`, `mlmcSplinePhi`, `mlmcSplinePhiDeriv`, `mlmcSplinePsi`, `mlmcSplinePsiDeriv`.
* `contDiff_mlmcSplinePhi`, `contDiff_mlmcSplinePsi`, `hasDerivAt_mlmcSplinePhi`,
  `hasDerivAt_mlmcSplinePsi`, `integral_mlmcPointwiseEstimator_eq`,
  `integral_mlmcSplinePhiDeriv_eq`, `integral_mlmcSplinePsiDeriv_eq`.
* `linfSqIcc`, `mseLinfOn`, `gradEstimateMSE`, `prop_gradient_error_bound`,
  `linfSqIcc_add_three_le`, `mse_three_way_split_le`, `gradEstimateMSE_three_way_split_le`,
  `mlmcEstimators_mse_witness`.

## Source correspondence

`sections/mlmc_for_param_expec.tex` (lines 1–90 and 146–152):
* `\label{eq:mlmc_est_1}`, `\label{eq:mlmc_est_2}` (Section 4.1, Eqs. `(19)`–`(21)`):
  `sampleAverage`, `sampleAverage_eq_finiteMean`, `sampleAverage_eq_mcSampleMean`,
  `mlmcPointwiseEstimator`, `mlmcPointwiseEstimator_eq_mlmcSplitEstimator`, `mlmcPointwisePhi`,
  `mlmcPointwisePsi`, `mlmcSplinePhi`, `mlmcSplinePhiDeriv`, `mlmcSplinePsi`, `mlmcSplinePsiDeriv`,
  `contDiff_mlmcSplinePhi`, `contDiff_mlmcSplinePsi`, `hasDerivAt_mlmcSplinePhi`,
  `hasDerivAt_mlmcSplinePsi`, `integral_mlmcPointwiseEstimator_eq`,
  `integral_mlmcSplinePhiDeriv_eq`, `integral_mlmcSplinePsiDeriv_eq`.
* `\label{eq:grad_error_def}`, `\label{prop:gradient_error_bound}`, `\label{eq:mse_psi_thm}`,
  `\label{eq:grad_error_bound}` (Section 4.2, Eqs. `(22)`–`(25)`): `linfSqIcc`, `mseLinfOn`,
  `gradEstimateMSE`, `prop_gradient_error_bound`.
* `\label{eq:err_three_split}`, `\label{eq:err_est_all_par_exp}` (Sections 4.3 & 4.4,
  Eqs. `(26)` & `(40)`): `linfSqIcc_add_three_le`, `mse_three_way_split_le`,
  `gradEstimateMSE_three_way_split_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Pointwise MLMC Estimators and Canonical-Carrier Bridges -/

section PointwiseEstimators

/-- Finite-sample arithmetic mean `(N : ℝ)⁻¹ * ∑ i : Fin N, X i` of `N` real observations. -/
def sampleAverage (N : ℕ) (X : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, X i
lemma sampleAverage_def (N : ℕ) : sampleAverage N = fun X ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, X i := by rfl
@[simp, grind =] lemma sampleAverage_apply (N : ℕ) (X : Fin N → ℝ) :
    sampleAverage N X = (N : ℝ)⁻¹ * ∑ i : Fin N, X i := by rfl

/-- Exact bridge between `sampleAverage` and `TauCeti.finiteMean` on `Fin N`. -/
theorem sampleAverage_eq_finiteMean (N : ℕ) (X : Fin N → ℝ) :
    sampleAverage N X = TauCeti.finiteMean ℝ X := by
  rw [sampleAverage_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]

/-- Exact bridge between `sampleAverage` on `Fin N` and `ProbabilityTheory.mcSampleMean`. -/
theorem sampleAverage_eq_mcSampleMean (N : ℕ) (samples : ℕ → ℝ) :
    sampleAverage N (fun i ↦ samples i.1) = ProbabilityTheory.mcSampleMean N samples := by
  rw [sampleAverage_eq_finiteMean, ProbabilityTheory.mcSampleMean_eq_finiteMean]

/-- Linearity of `sampleAverage` under pointwise addition. -/
theorem sampleAverage_add (N : ℕ) (X Y : Fin N → ℝ) :
    sampleAverage N (fun i ↦ X i + Y i) = sampleAverage N X + sampleAverage N Y := by
  simp only [sampleAverage_apply, Finset.sum_add_distrib, mul_add]

/-- Linearity of `sampleAverage` under pointwise subtraction. -/
theorem sampleAverage_sub (N : ℕ) (X Y : Fin N → ℝ) :
    sampleAverage N (fun i ↦ X i - Y i) = sampleAverage N X - sampleAverage N Y := by
  simp only [sampleAverage_apply, Finset.sum_sub_distrib, mul_sub]

/-- Sample average of a constant sequence equals that constant when `0 < N`. -/
theorem sampleAverage_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    sampleAverage N (fun _ ↦ c) = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [sampleAverage_apply, hN0]

/-- Multilevel Monte Carlo telescoping estimator across coarse level `0` and `L` coupled refinement
levels `1, …, L`: `N₀⁻¹ ∑ i, Y₀ i + ∑ l : Fin L, N_{l+1}⁻¹ ∑ i, (Yf l i - Yc l i)`. -/
def mlmcPointwiseEstimator (N : ℕ → ℕ) (L : ℕ) (Y0 : Fin (N 0) → ℝ)
    (Yf Yc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) : ℝ :=
  sampleAverage (N 0) Y0 + ∑ l : Fin L, sampleAverage (N (l.1 + 1)) (fun i ↦ Yf l i - Yc l i)
lemma mlmcPointwiseEstimator_def (N : ℕ → ℕ) (L : ℕ) : mlmcPointwiseEstimator N L = fun Y0 Yf Yc ↦
    sampleAverage (N 0) Y0 +
      ∑ l : Fin L, sampleAverage (N (l.1 + 1)) (fun i ↦ Yf l i - Yc l i) := by rfl
@[simp, grind =] lemma mlmcPointwiseEstimator_apply (N : ℕ → ℕ) (L : ℕ) (Y0 : Fin (N 0) → ℝ)
    (Yf Yc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) : mlmcPointwiseEstimator N L Y0 Yf Yc =
      sampleAverage (N 0) Y0 +
        ∑ l : Fin L, sampleAverage (N (l.1 + 1)) (fun i ↦ Yf l i - Yc l i) := by rfl

/-- Exact bridge between `mlmcPointwiseEstimator` with `Fin`-indexed level arrays and
`ProbabilityTheory.mlmcSplitEstimator (L + 1) N qHat`. -/
theorem mlmcPointwiseEstimator_eq_mlmcSplitEstimator (N : ℕ → ℕ) (L : ℕ) (qHat : ℕ → ℕ → ℝ) :
    mlmcPointwiseEstimator N L (fun i ↦ qHat 0 i.1)
        (fun l i ↦ qHat (l.1 + 1) i.1) (fun l i ↦ qHat l.1 i.1) =
      ProbabilityTheory.mlmcSplitEstimator (L + 1) N qHat := by
  rw [mlmcPointwiseEstimator_apply, ProbabilityTheory.mlmcSplitEstimator_apply,
    sampleAverage_eq_mcSampleMean]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      sampleAverage (N (k + 1)) (fun i ↦ qHat (k + 1) i.1 - qHat k i.1)) L,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : 1 + k = k + 1 := Nat.add_comm 1 k
  have hk0 : 1 + k - 1 = k := by omega
  rw [hk0, hk1, sampleAverage_apply,
    Fin.sum_univ_eq_sum_range (fun n ↦ qHat (k + 1) n - qHat k n)]

/-- Pointwise MLMC estimator for the scalar Rockafellar–Uryasev parametric expectation `Φ(θ; z)`
evaluated at threshold `θ` via `cvarPhiKernel τ θ`. -/
def mlmcPointwisePhi (τ θ : ℝ) (N : ℕ → ℕ) (L : ℕ) (Q0 : Fin (N 0) → ℝ)
    (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) : ℝ :=
  mlmcPointwiseEstimator N L (fun i ↦ cvarPhiKernel τ θ (Q0 i))
    (fun l i ↦ cvarPhiKernel τ θ (Qf l i)) (fun l i ↦ cvarPhiKernel τ θ (Qc l i))
lemma mlmcPointwisePhi_def (τ θ : ℝ) (N : ℕ → ℕ) (L : ℕ) : mlmcPointwisePhi τ θ N L =
    fun Q0 Qf Qc ↦ mlmcPointwiseEstimator N L (fun i ↦ cvarPhiKernel τ θ (Q0 i))
      (fun l i ↦ cvarPhiKernel τ θ (Qf l i)) (fun l i ↦ cvarPhiKernel τ θ (Qc l i)) := by rfl
@[simp, grind =] lemma mlmcPointwisePhi_apply (τ θ : ℝ) (N : ℕ → ℕ) (L : ℕ) (Q0 : Fin (N 0) → ℝ)
    (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) : mlmcPointwisePhi τ θ N L Q0 Qf Qc =
      mlmcPointwiseEstimator N L (fun i ↦ cvarPhiKernel τ θ (Q0 i))
        (fun l i ↦ cvarPhiKernel τ θ (Qf l i)) (fun l i ↦ cvarPhiKernel τ θ (Qc l i)) := by rfl

/-- Pointwise MLMC estimator for a coordinate component `Ψ_k(θ; z)` of the parametric sensitivity
expectation evaluated at threshold `θ` via `cvarPsiKernel τ θ`. -/
def mlmcPointwisePsi (τ θ : ℝ) (N : ℕ → ℕ) (L : ℕ) (Q0 Qz0 : Fin (N 0) → ℝ)
    (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) : ℝ :=
  mlmcPointwiseEstimator N L (fun i ↦ cvarPsiKernel τ θ (Q0 i) (Qz0 i))
    (fun l i ↦ cvarPsiKernel τ θ (Qf l i) (Qzf l i))
    (fun l i ↦ cvarPsiKernel τ θ (Qc l i) (Qzc l i))
lemma mlmcPointwisePsi_def (τ θ : ℝ) (N : ℕ → ℕ) (L : ℕ) : mlmcPointwisePsi τ θ N L =
    fun Q0 Qz0 Qf Qzf Qc Qzc ↦ mlmcPointwiseEstimator N L
      (fun i ↦ cvarPsiKernel τ θ (Q0 i) (Qz0 i)) (fun l i ↦ cvarPsiKernel τ θ (Qf l i) (Qzf l i))
      (fun l i ↦ cvarPsiKernel τ θ (Qc l i) (Qzc l i)) := by rfl
@[simp, grind =] lemma mlmcPointwisePsi_apply (τ θ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 Qz0 : Fin (N 0) → ℝ) (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    mlmcPointwisePsi τ θ N L Q0 Qz0 Qf Qzf Qc Qzc =
      mlmcPointwiseEstimator N L (fun i ↦ cvarPsiKernel τ θ (Q0 i) (Qz0 i))
        (fun l i ↦ cvarPsiKernel τ θ (Qf l i) (Qzf l i))
        (fun l i ↦ cvarPsiKernel τ θ (Qc l i) (Qzc l i)) := by rfl

end PointwiseEstimators

/-! ### 2. Spline-Interpolated MLMC Estimators, $C^2$ Regularity, and Bochner Commutation -/

section SplineEstimators

/-- Uniform natural cubic spline MLMC estimator `Φ̂_L(·; z)` interpolating `mlmcPointwisePhi` at the
`n + 2` equidistant nodes `equidistantNode θMin θMax n r` of `[θMin, θMax]`. -/
def mlmcSplinePhi (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) : ℝ :=
  naturalCubicSpline θMin θMax n
    (fun r ↦ mlmcPointwisePhi τ (equidistantNode θMin θMax n r) N L Q0 Qf Qc) θ
lemma mlmcSplinePhi_def (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    mlmcSplinePhi θMin θMax n τ N L Q0 Qf Qc = naturalCubicSpline θMin θMax n
      (fun r ↦ mlmcPointwisePhi τ (equidistantNode θMin θMax n r) N L Q0 Qf Qc) := by rfl
@[simp, grind =] lemma mlmcSplinePhi_apply (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) :
    mlmcSplinePhi θMin θMax n τ N L Q0 Qf Qc θ = naturalCubicSpline θMin θMax n
      (fun r ↦ mlmcPointwisePhi τ (equidistantNode θMin θMax n r) N L Q0 Qf Qc) θ := by rfl

/-- First `θ`-derivative `Φ̂_L'(·; z)` of the spline-interpolated MLMC estimator `mlmcSplinePhi`. -/
def mlmcSplinePhiDeriv (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) : ℝ :=
  naturalCubicSplineDeriv θMin θMax n
    (fun r ↦ mlmcPointwisePhi τ (equidistantNode θMin θMax n r) N L Q0 Qf Qc) θ
lemma mlmcSplinePhiDeriv_def (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc = naturalCubicSplineDeriv θMin θMax n
      (fun r ↦ mlmcPointwisePhi τ (equidistantNode θMin θMax n r) N L Q0 Qf Qc) := by rfl
@[simp, grind =] lemma mlmcSplinePhiDeriv_apply (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ)
    (L : ℕ) (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) :
    mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc θ = naturalCubicSplineDeriv θMin θMax n
      (fun r ↦ mlmcPointwisePhi τ (equidistantNode θMin θMax n r) N L Q0 Qf Qc) θ := by rfl

/-- Uniform natural cubic spline MLMC estimator `Ψ̂_{L,k}(·; z)` interpolating `mlmcPointwisePsi` at
the `n + 2` equidistant nodes of `[θMin, θMax]`. -/
def mlmcSplinePsi (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ) (Q0 Qz0 : Fin (N 0) → ℝ)
    (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) : ℝ :=
  naturalCubicSpline θMin θMax n
    (fun r ↦ mlmcPointwisePsi τ (equidistantNode θMin θMax n r) N L Q0 Qz0 Qf Qzf Qc Qzc) θ
lemma mlmcSplinePsi_def (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 Qz0 : Fin (N 0) → ℝ) (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    mlmcSplinePsi θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc = naturalCubicSpline θMin θMax n
      (fun r ↦ mlmcPointwisePsi τ (equidistantNode θMin θMax n r) N L Q0 Qz0 Qf Qzf Qc Qzc) := by
  rfl
@[simp, grind =] lemma mlmcSplinePsi_apply (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 Qz0 : Fin (N 0) → ℝ) (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) :
    mlmcSplinePsi θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc θ = naturalCubicSpline θMin θMax n
      (fun r ↦ mlmcPointwisePsi τ (equidistantNode θMin θMax n r) N L Q0 Qz0 Qf Qzf Qc Qzc) θ := by
  rfl

/-- First `θ`-derivative `Ψ̂_{L,k}'(·; z)` of `mlmcSplinePsi`. -/
def mlmcSplinePsiDeriv (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 Qz0 : Fin (N 0) → ℝ) (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) : ℝ :=
  naturalCubicSplineDeriv θMin θMax n
    (fun r ↦ mlmcPointwisePsi τ (equidistantNode θMin θMax n r) N L Q0 Qz0 Qf Qzf Qc Qzc) θ
lemma mlmcSplinePsiDeriv_def (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ) (L : ℕ)
    (Q0 Qz0 : Fin (N 0) → ℝ) (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    mlmcSplinePsiDeriv θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc = naturalCubicSplineDeriv θMin θMax n
      (fun r ↦ mlmcPointwisePsi τ (equidistantNode θMin θMax n r) N L Q0 Qz0 Qf Qzf Qc Qzc) := by
  rfl
@[simp, grind =] lemma mlmcSplinePsiDeriv_apply (θMin θMax : ℝ) (n : ℕ) (τ : ℝ) (N : ℕ → ℕ)
    (L : ℕ) (Q0 Qz0 : Fin (N 0) → ℝ) (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ)
    (θ : ℝ) : mlmcSplinePsiDeriv θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc θ =
      naturalCubicSplineDeriv θMin θMax n
        (fun r ↦ mlmcPointwisePsi τ (equidistantNode θMin θMax n r) N L Q0 Qz0 Qf Qzf Qc Qzc)
        θ := by rfl

open scoped ContDiff in
/-- Global $C^2(\mathbb{R})$ regularity of `mlmcSplinePhi` when `θMin < θMax`. -/
theorem contDiff_mlmcSplinePhi {θMin θMax : ℝ} (hθ : θMin < θMax) (n : ℕ) (τ : ℝ)
    (N : ℕ → ℕ) (L : ℕ) (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    ContDiff ℝ 2 (mlmcSplinePhi θMin θMax n τ N L Q0 Qf Qc) := by
  rw [mlmcSplinePhi_def]; exact contDiff_naturalCubicSpline hθ n _

open scoped ContDiff in
/-- Global $C^2(\mathbb{R})$ regularity of `mlmcSplinePsi` when `θMin < θMax`. -/
theorem contDiff_mlmcSplinePsi {θMin θMax : ℝ} (hθ : θMin < θMax) (n : ℕ) (τ : ℝ)
    (N : ℕ → ℕ) (L : ℕ) (Q0 Qz0 : Fin (N 0) → ℝ)
    (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) :
    ContDiff ℝ 2 (mlmcSplinePsi θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc) := by
  rw [mlmcSplinePsi_def]; exact contDiff_naturalCubicSpline hθ n _

/-- Exact `θ`-derivative of `mlmcSplinePhi` equals `mlmcSplinePhiDeriv` everywhere on `ℝ` when
`θMin < θMax`. -/
theorem hasDerivAt_mlmcSplinePhi {θMin θMax : ℝ} (hθ : θMin < θMax) (n : ℕ) (τ : ℝ)
    (N : ℕ → ℕ) (L : ℕ) (Q0 : Fin (N 0) → ℝ) (Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ)
    (θ : ℝ) :
    HasDerivAt (mlmcSplinePhi θMin θMax n τ N L Q0 Qf Qc)
      (mlmcSplinePhiDeriv θMin θMax n τ N L Q0 Qf Qc θ) θ := by
  rw [mlmcSplinePhi_def, mlmcSplinePhiDeriv_apply]; exact hasDerivAt_naturalCubicSpline hθ n _ θ

/-- Exact `θ`-derivative of `mlmcSplinePsi` equals `mlmcSplinePsiDeriv` everywhere on `ℝ` when
`θMin < θMax`. -/
theorem hasDerivAt_mlmcSplinePsi {θMin θMax : ℝ} (hθ : θMin < θMax) (n : ℕ) (τ : ℝ)
    (N : ℕ → ℕ) (L : ℕ) (Q0 Qz0 : Fin (N 0) → ℝ)
    (Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → ℝ) (θ : ℝ) :
    HasDerivAt (mlmcSplinePsi θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc)
      (mlmcSplinePsiDeriv θMin θMax n τ N L Q0 Qz0 Qf Qzf Qc Qzc θ) θ := by
  rw [mlmcSplinePsi_def, mlmcSplinePsiDeriv_apply]; exact hasDerivAt_naturalCubicSpline hθ n _ θ

section Expectations

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_sampleAverage {P : Measure Ω} {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX : ∀ i, Integrable (X i) P) :
    Integrable (fun ω ↦ sampleAverage N (fun i ↦ X i ω)) P := by
  simp_rw [sampleAverage_apply]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hX i).const_mul _

private lemma integral_sampleAverage_eq {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {X : Fin N → Ω → ℝ} (hX : ∀ i, Integrable (X i) P) {μ : ℝ} (hEX : ∀ i, ∫ ω, X i ω ∂P = μ) :
    ∫ ω, sampleAverage N (fun i ↦ X i ω) ∂P = μ := by
  simp_rw [sampleAverage_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hX i]
  have hsum : ∑ i : Fin N, ∫ ω, X i ω ∂P = (N : ℝ) * μ := by simp [hEX]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Bochner integrability of `mlmcPointwiseEstimator` from samplewise `P`-integrability. -/
theorem integrable_mlmcPointwiseEstimator {P : Measure Ω} {N : ℕ → ℕ} {L : ℕ}
    {Y0 : Fin (N 0) → Ω → ℝ} {Yf Yc : (l : Fin L) → Fin (N (l.1 + 1)) → Ω → ℝ}
    (hY0 : ∀ i, Integrable (Y0 i) P) (hYf : ∀ l i, Integrable (Yf l i) P)
    (hYc : ∀ l i, Integrable (Yc l i) P) :
    Integrable (fun ω ↦ mlmcPointwiseEstimator N L (fun i ↦ Y0 i ω) (fun l i ↦ Yf l i ω)
      (fun l i ↦ Yc l i ω)) P := by
  simp_rw [mlmcPointwiseEstimator_apply]
  exact (integrable_sampleAverage hY0).add (integrable_finsetSum Finset.univ fun l _ ↦
    integrable_sampleAverage fun i ↦ (hYf l i).sub (hYc l i))

/-- Unbiased telescoping expectation of `mlmcPointwiseEstimator`: if `0 < N l` for all `l ≤ L`, all
levelwise samples are `P`-integrable, and `Y0`, `Yf l`, `Yc l` have expectations `E 0`,
`E (l.1 + 1)`, and `E l.1`, then `∫ ω, mlmcPointwiseEstimator ... ω ∂P = E L`. -/
theorem integral_mlmcPointwiseEstimator_eq {P : Measure Ω} {N : ℕ → ℕ} {L : ℕ}
    (hN : ∀ l ≤ L, 0 < N l) {Y0 : Fin (N 0) → Ω → ℝ}
    {Yf Yc : (l : Fin L) → Fin (N (l.1 + 1)) → Ω → ℝ}
    (hY0 : ∀ i, Integrable (Y0 i) P) (hYf : ∀ l i, Integrable (Yf l i) P)
    (hYc : ∀ l i, Integrable (Yc l i) P) (E : ℕ → ℝ)
    (hEY0 : ∀ i, ∫ ω, Y0 i ω ∂P = E 0) (hEYf : ∀ l i, ∫ ω, Yf l i ω ∂P = E (l.1 + 1))
    (hEYc : ∀ l i, ∫ ω, Yc l i ω ∂P = E l.1) :
    ∫ ω, mlmcPointwiseEstimator N L (fun i ↦ Y0 i ω) (fun l i ↦ Yf l i ω)
        (fun l i ↦ Yc l i ω) ∂P = E L := by
  simp_rw [mlmcPointwiseEstimator_apply]
  have hIdiff : ∀ l : Fin L,
      Integrable (fun ω ↦ sampleAverage (N (l.1 + 1)) (fun i ↦ Yf l i ω - Yc l i ω)) P :=
    fun l ↦ integrable_sampleAverage fun i ↦ (hYf l i).sub (hYc l i)
  rw [integral_add (integrable_sampleAverage hY0) (integrable_finsetSum Finset.univ fun l _ ↦
      hIdiff l), integral_finsetSum Finset.univ fun l _ ↦ hIdiff l,
    integral_sampleAverage_eq (hN 0 (Nat.zero_le L)) hY0 hEY0]
  have hl : ∀ l : Fin L,
      ∫ ω, sampleAverage (N (l.1 + 1)) (fun i ↦ Yf l i ω - Yc l i ω) ∂P = E (l.1 + 1) - E l.1 :=
    fun l ↦ integral_sampleAverage_eq (hN (l.1 + 1) (Nat.succ_le_of_lt l.isLt))
      (fun i ↦ (hYf l i).sub (hYc l i)) fun i ↦ by
        change ∫ ω, (Yf l i ω - Yc l i ω) ∂P = E (l.1 + 1) - E l.1
        rw [integral_sub (hYf l i) (hYc l i), hEYf l i, hEYc l i]
  rw [Finset.sum_congr rfl fun l _ ↦ hl l,
    Fin.sum_univ_eq_sum_range (fun k ↦ E (k + 1) - E k) L, Finset.sum_range_sub E L]
  ring

private lemma integral_splineDeriv_mlmcNodes_eq {P : Measure Ω} (θMin θMax : ℝ) (n : ℕ)
    {N : ℕ → ℕ} {L : ℕ} (hN : ∀ l ≤ L, 0 < N l) {Y0 : Fin (n + 2) → Fin (N 0) → Ω → ℝ}
    {Yf Yc : Fin (n + 2) → (l : Fin L) → Fin (N (l.1 + 1)) → Ω → ℝ}
    (hY0 : ∀ r i, Integrable (Y0 r i) P) (hYf : ∀ r l i, Integrable (Yf r l i) P)
    (hYc : ∀ r l i, Integrable (Yc r l i) P) (LevelMean : ℕ → Fin (n + 2) → ℝ)
    (hE0 : ∀ r i, ∫ ω, Y0 r i ω ∂P = LevelMean 0 r)
    (hEf : ∀ r l i, ∫ ω, Yf r l i ω ∂P = LevelMean (l.1 + 1) r)
    (hEc : ∀ r l i, ∫ ω, Yc r l i ω ∂P = LevelMean l.1 r) (θ : ℝ) :
    ∫ ω, naturalCubicSplineDeriv θMin θMax n
        (fun r ↦ mlmcPointwiseEstimator N L (fun i ↦ Y0 r i ω) (fun l i ↦ Yf r l i ω)
          (fun l i ↦ Yc r l i ω)) θ ∂P =
      naturalCubicSplineDeriv θMin θMax n (LevelMean L) θ := by
  have hint : ∀ r : Fin (n + 2), Integrable
      (fun ω ↦ mlmcPointwiseEstimator N L (fun i ↦ Y0 r i ω) (fun l i ↦ Yf r l i ω)
        (fun l i ↦ Yc r l i ω)) P :=
    fun r ↦ integrable_mlmcPointwiseEstimator (hY0 r) (hYf r) (hYc r)
  rw [naturalCubicSplineDeriv_integral_comm θMin θMax n hint θ]
  have hnodes : (fun r ↦ ∫ ω, mlmcPointwiseEstimator N L (fun i ↦ Y0 r i ω)
      (fun l i ↦ Yf r l i ω) (fun l i ↦ Yc r l i ω) ∂P) = LevelMean L :=
    funext fun r ↦ integral_mlmcPointwiseEstimator_eq hN (hY0 r) (hYf r) (hYc r)
      (fun l ↦ LevelMean l r) (hE0 r) (hEf r) (hEc r)
  rw [hnodes]

/-- Bochner expectation commutation for `mlmcSplinePhiDeriv`: if `0 < N l` for all `l ≤ L` and all
nodal `cvarPhiKernel` evaluations are `P`-integrable with levelwise expectations `PhiLevel l`, then
`∫ ω, mlmcSplinePhiDeriv ... θ ∂P` equals `naturalCubicSplineDeriv` applied to the fine-level nodal
expectations `r ↦ PhiLevel L (equidistantNode θMin θMax n r)`. -/
theorem integral_mlmcSplinePhiDeriv_eq {P : Measure Ω} (θMin θMax : ℝ) (n : ℕ) (τ : ℝ)
    {N : ℕ → ℕ} {L : ℕ} (hN : ∀ l ≤ L, 0 < N l) {Q0 : Fin (N 0) → Ω → ℝ}
    {Qf Qc : (l : Fin L) → Fin (N (l.1 + 1)) → Ω → ℝ}
    (hPhi0 : ∀ r : Fin (n + 2), ∀ i,
      Integrable (fun ω ↦ cvarPhiKernel τ (equidistantNode θMin θMax n r) (Q0 i ω)) P)
    (hPhif : ∀ r : Fin (n + 2), ∀ l i,
      Integrable (fun ω ↦ cvarPhiKernel τ (equidistantNode θMin θMax n r) (Qf l i ω)) P)
    (hPhic : ∀ r : Fin (n + 2), ∀ l i,
      Integrable (fun ω ↦ cvarPhiKernel τ (equidistantNode θMin θMax n r) (Qc l i ω)) P)
    (PhiLevel : ℕ → ℝ → ℝ)
    (hE0 : ∀ r : Fin (n + 2), ∀ i,
      ∫ ω, cvarPhiKernel τ (equidistantNode θMin θMax n r) (Q0 i ω) ∂P =
        PhiLevel 0 (equidistantNode θMin θMax n r))
    (hEf : ∀ r : Fin (n + 2), ∀ l i,
      ∫ ω, cvarPhiKernel τ (equidistantNode θMin θMax n r) (Qf l i ω) ∂P =
        PhiLevel (l.1 + 1) (equidistantNode θMin θMax n r))
    (hEc : ∀ r : Fin (n + 2), ∀ l i,
      ∫ ω, cvarPhiKernel τ (equidistantNode θMin θMax n r) (Qc l i ω) ∂P =
        PhiLevel l.1 (equidistantNode θMin θMax n r)) (θ : ℝ) :
    ∫ ω, mlmcSplinePhiDeriv θMin θMax n τ N L (fun i ↦ Q0 i ω)
        (fun l i ↦ Qf l i ω) (fun l i ↦ Qc l i ω) θ ∂P =
      naturalCubicSplineDeriv θMin θMax n
        (fun r ↦ PhiLevel L (equidistantNode θMin θMax n r)) θ := by
  simp_rw [mlmcSplinePhiDeriv_apply, mlmcPointwisePhi_apply]
  exact integral_splineDeriv_mlmcNodes_eq θMin θMax n hN hPhi0 hPhif hPhic
    (fun l r ↦ PhiLevel l (equidistantNode θMin θMax n r)) hE0 hEf hEc θ

/-- Bochner expectation commutation for `mlmcSplinePsiDeriv`: if `0 < N l` for all `l ≤ L` and all
nodal `cvarPsiKernel` evaluations are `P`-integrable with levelwise expectations `PsiLevel l`, then
`∫ ω, mlmcSplinePsiDeriv ... θ ∂P` equals `naturalCubicSplineDeriv` applied to the fine-level nodal
expectations `r ↦ PsiLevel L (equidistantNode θMin θMax n r)`. -/
theorem integral_mlmcSplinePsiDeriv_eq {P : Measure Ω} (θMin θMax : ℝ) (n : ℕ) (τ : ℝ)
    {N : ℕ → ℕ} {L : ℕ} (hN : ∀ l ≤ L, 0 < N l) {Q0 Qz0 : Fin (N 0) → Ω → ℝ}
    {Qf Qzf Qc Qzc : (l : Fin L) → Fin (N (l.1 + 1)) → Ω → ℝ}
    (hPsi0 : ∀ r : Fin (n + 2), ∀ i,
      Integrable (fun ω ↦ cvarPsiKernel τ (equidistantNode θMin θMax n r) (Q0 i ω) (Qz0 i ω)) P)
    (hPsif : ∀ r : Fin (n + 2), ∀ l i,
      Integrable (fun ω ↦ cvarPsiKernel τ (equidistantNode θMin θMax n r) (Qf l i ω) (Qzf l i ω))
        P)
    (hPsic : ∀ r : Fin (n + 2), ∀ l i,
      Integrable (fun ω ↦ cvarPsiKernel τ (equidistantNode θMin θMax n r) (Qc l i ω) (Qzc l i ω))
        P)
    (PsiLevel : ℕ → ℝ → ℝ)
    (hE0 : ∀ r : Fin (n + 2), ∀ i,
      ∫ ω, cvarPsiKernel τ (equidistantNode θMin θMax n r) (Q0 i ω) (Qz0 i ω) ∂P =
        PsiLevel 0 (equidistantNode θMin θMax n r))
    (hEf : ∀ r : Fin (n + 2), ∀ l i,
      ∫ ω, cvarPsiKernel τ (equidistantNode θMin θMax n r) (Qf l i ω) (Qzf l i ω) ∂P =
        PsiLevel (l.1 + 1) (equidistantNode θMin θMax n r))
    (hEc : ∀ r : Fin (n + 2), ∀ l i,
      ∫ ω, cvarPsiKernel τ (equidistantNode θMin θMax n r) (Qc l i ω) (Qzc l i ω) ∂P =
        PsiLevel l.1 (equidistantNode θMin θMax n r)) (θ : ℝ) :
    ∫ ω, mlmcSplinePsiDeriv θMin θMax n τ N L (fun i ↦ Q0 i ω) (fun i ↦ Qz0 i ω)
        (fun l i ↦ Qf l i ω) (fun l i ↦ Qzf l i ω) (fun l i ↦ Qc l i ω)
        (fun l i ↦ Qzc l i ω) θ ∂P =
      naturalCubicSplineDeriv θMin θMax n
        (fun r ↦ PsiLevel L (equidistantNode θMin θMax n r)) θ := by
  simp_rw [mlmcSplinePsiDeriv_apply, mlmcPointwisePsi_apply]
  exact integral_splineDeriv_mlmcNodes_eq θMin θMax n hN hPsi0 hPsif hPsic
    (fun l r ↦ PsiLevel l (equidistantNode θMin θMax n r)) hE0 hEf hEc θ

end Expectations

end SplineEstimators

/-! ### 3. Gradient MSE Decomposition and Three-Way Error Split -/

section GradientMSE

/-- Squared uniform norm `(sSup ((fun θ ↦ |f θ|) '' Set.Icc a b)) ^ 2` of `f` on `Set.Icc a b`. -/
def linfSqIcc (a b : ℝ) (f : ℝ → ℝ) : ℝ := (sSup ((fun θ ↦ |f θ|) '' Set.Icc a b)) ^ 2

lemma linfSqIcc_def (a b : ℝ) :
    linfSqIcc a b = fun f ↦ (sSup ((fun θ ↦ |f θ|) '' Set.Icc a b)) ^ 2 := by rfl

@[simp, grind =] lemma linfSqIcc_apply (a b : ℝ) (f : ℝ → ℝ) :
    linfSqIcc a b f = (sSup ((fun θ ↦ |f θ|) '' Set.Icc a b)) ^ 2 := by rfl

/-- Nonnegativity of `linfSqIcc a b f`. -/
theorem linfSqIcc_nonneg (a b : ℝ) (f : ℝ → ℝ) : 0 ≤ linfSqIcc a b f := by
  rw [linfSqIcc_apply]; exact sq_nonneg _

/-- Squared uniform norm of a constant function on `Set.Icc a b` equals `c ^ 2` when `a ≤ b`. -/
theorem linfSqIcc_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    linfSqIcc a b (fun _ ↦ c) = c ^ 2 := by
  rw [linfSqIcc_apply, (Set.nonempty_Icc.mpr hab).image_const |c|, csSup_singleton, sq_abs]

/-- Squared uniform norm of the zero function on `Set.Icc a b` vanishes whenever `a ≤ b`. -/
theorem linfSqIcc_zero {a b : ℝ} (hab : a ≤ b) : linfSqIcc a b (fun _ ↦ 0) = 0 := by
  simpa using linfSqIcc_const hab 0

/-- Mean squared uniform error `∫ ω, linfSqIcc a b (fun θ ↦ est ω θ - trueFn θ) ∂P` of a random
function estimator `est` against `trueFn` on `Set.Icc a b`. -/
def mseLinfOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ)
    (est : Ω → ℝ → ℝ) (trueFn : ℝ → ℝ) : ℝ :=
  ∫ ω, linfSqIcc a b (fun θ ↦ est ω θ - trueFn θ) ∂P

lemma mseLinfOn_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ) :
    mseLinfOn P a b = fun est trueFn ↦
      ∫ ω, linfSqIcc a b (fun θ ↦ est ω θ - trueFn θ) ∂P := by rfl

@[simp, grind =] lemma mseLinfOn_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ)
    (est : Ω → ℝ → ℝ) (trueFn : ℝ → ℝ) :
    mseLinfOn P a b est trueFn = ∫ ω, linfSqIcc a b (fun θ ↦ est ω θ - trueFn θ) ∂P := by rfl

/-- Joint gradient mean squared uniform error on `Set.Icc a b`, summing the threshold partial
derivative error `mseLinfOn P a b JHatTheta JTheta` and all `d` design-coordinate errors
`mseLinfOn P a b (fun ω θ ↦ JHatZ ω θ k) (fun θ ↦ JZ θ k)`. -/
def gradEstimateMSE {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (a b : ℝ)
    (JHatTheta : Ω → ℝ → ℝ) (JTheta : ℝ → ℝ)
    (JHatZ : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (JZ : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  mseLinfOn P a b JHatTheta JTheta +
    ∑ k : Fin d, mseLinfOn P a b (fun ω θ ↦ JHatZ ω θ k) (fun θ ↦ JZ θ k)

lemma gradEstimateMSE_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (a b : ℝ) :
    gradEstimateMSE (d := d) P a b = fun JHatTheta JTheta JHatZ JZ ↦
      mseLinfOn P a b JHatTheta JTheta +
        ∑ k : Fin d, mseLinfOn P a b (fun ω θ ↦ JHatZ ω θ k) (fun θ ↦ JZ θ k) := by rfl

@[simp, grind =] lemma gradEstimateMSE_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (a b : ℝ) (JHatTheta : Ω → ℝ → ℝ) (JTheta : ℝ → ℝ)
    (JHatZ : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (JZ : ℝ → EuclideanSpace ℝ (Fin d)) :
    gradEstimateMSE P a b JHatTheta JTheta JHatZ JZ =
      mseLinfOn P a b JHatTheta JTheta +
        ∑ k : Fin d, mseLinfOn P a b (fun ω θ ↦ JHatZ ω θ k) (fun θ ↦ JZ θ k) := by rfl

/-- Exact decomposition of the joint gradient mean squared uniform error into the sum of
parametric-expectation derivative MSEs: adding `(2 * κ) • (z - zRef)` to both `PsiHat' ω θ` and
`Psi' θ` cancels identically in every coordinate. -/
theorem prop_gradient_error_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (a b κ : ℝ) (z zRef : EuclideanSpace ℝ (Fin d)) (PhiHat' : Ω → ℝ → ℝ) (Phi' : ℝ → ℝ)
    (PsiHat' : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (Psi' : ℝ → EuclideanSpace ℝ (Fin d)) :
    gradEstimateMSE P a b PhiHat' Phi'
        (fun ω θ ↦ PsiHat' ω θ + (2 * κ) • (z - zRef))
        (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) =
      mseLinfOn P a b PhiHat' Phi' +
        ∑ k : Fin d, mseLinfOn P a b (fun ω θ ↦ PsiHat' ω θ k) (fun θ ↦ Psi' θ k) := by
  simp only [gradEstimateMSE_apply, mseLinfOn_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, add_sub_add_right_eq_sub]

private lemma sSup_abs_le_sum_three {a b : ℝ} (hab : a < b) (f₁ f₂ f₃ : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b))
    (hf₃ : ContinuousOn f₃ (Set.Icc a b)) :
    sSup ((fun θ ↦ |f₁ θ + f₂ θ + f₃ θ|) '' Set.Icc a b) ≤
      sSup ((fun θ ↦ |f₁ θ|) '' Set.Icc a b) + sSup ((fun θ ↦ |f₂ θ|) '' Set.Icc a b) +
        sSup ((fun θ ↦ |f₃ θ|) '' Set.Icc a b) := by
  have hne : ((fun θ ↦ |f₁ θ + f₂ θ + f₃ θ|) '' Set.Icc a b).Nonempty :=
    ⟨|f₁ a + f₂ a + f₃ a|, a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hb₁ := (isCompact_Icc.image_of_continuousOn hf₁.abs).bddAbove
  have hb₂ := (isCompact_Icc.image_of_continuousOn hf₂.abs).bddAbove
  have hb₃ := (isCompact_Icc.image_of_continuousOn hf₃.abs).bddAbove
  refine csSup_le hne fun _ ⟨θ, hθ, hz⟩ ↦ hz ▸ ?_
  have htri := (abs_add_le (f₁ θ + f₂ θ) (f₃ θ)).trans (add_le_add_left (abs_add_le _ _) _)
  linarith [le_csSup hb₁ ⟨θ, hθ, rfl⟩, le_csSup hb₂ ⟨θ, hθ, rfl⟩, le_csSup hb₃ ⟨θ, hθ, rfl⟩]

private lemma three_sq_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  linarith [show 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 by positivity]

/-- Pointwise three-way squared uniform-norm inequality on `Set.Icc a b` for continuous summands
`f₁`, `f₂`, `f₃` when `a < b`. -/
theorem linfSqIcc_add_three_le {a b : ℝ} (hab : a < b) (f₁ f₂ f₃ : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b))
    (hf₃ : ContinuousOn f₃ (Set.Icc a b)) :
    linfSqIcc a b (fun θ ↦ f₁ θ + f₂ θ + f₃ θ) ≤
      3 * (linfSqIcc a b f₁ + linfSqIcc a b f₂ + linfSqIcc a b f₃) := by
  simp only [linfSqIcc_apply]
  have hnn : 0 ≤ sSup ((fun θ ↦ |f₁ θ + f₂ θ + f₃ θ|) '' Set.Icc a b) :=
    Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ abs_nonneg _
  exact (pow_le_pow_left₀ hnn (sSup_abs_le_sum_three hab f₁ f₂ f₃ hf₁ hf₂ hf₃) 2).trans
    (three_sq_le _ _ _)

private lemma continuous_linfSqIcc_splineDeriv_sub {a b : ℝ} (hab : a < b) (n : ℕ)
    {trueFn : ℝ → ℝ} (hTrueCont : ContinuousOn trueFn (Set.Icc a b)) :
    Continuous (fun y : Fin (n + 2) → ℝ ↦
      linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n y θ - trueFn θ)) := by
  let gTrue : C(Set.Icc a b, ℝ) :=
    ⟨fun t ↦ trueFn t.1, continuousOn_iff_continuous_domRestrict.mp hTrueCont⟩
  suffices h_eq : (fun y : Fin (n + 2) → ℝ ↦
        linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n y θ - trueFn θ)) =
      fun y ↦ ‖naturalCubicSplineDerivCLM a b n hab y - gTrue‖ ^ 2 by
    rw [h_eq]
    exact (continuous_norm.comp
      ((naturalCubicSplineDerivCLM a b n hab).continuous.sub continuous_const)).pow 2
  ext y; rw [linfSqIcc_apply]; congr 1
  have hne : ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ - trueFn θ|) '' Set.Icc a b).Nonempty :=
    ⟨|naturalCubicSplineDeriv a b n y a - trueFn a|, a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hnn : 0 ≤ sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n y θ - trueFn θ|) '' Set.Icc a b) :=
    Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ abs_nonneg _
  have hc := (continuous_naturalCubicSplineDeriv hab n y).continuousOn.sub hTrueCont
  have heval : ∀ θ (hθ : θ ∈ Set.Icc a b),
      ‖(naturalCubicSplineDerivCLM a b n hab y - gTrue) ⟨θ, hθ⟩‖ =
        |naturalCubicSplineDeriv a b n y θ - trueFn θ| := fun θ hθ ↦ by
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, naturalCubicSplineDerivCLM_apply]; rfl
  refine le_antisymm (csSup_le hne fun _ ⟨θ, hθ, hz⟩ ↦ hz ▸ ?_)
    ((ContinuousMap.norm_le _ hnn).mpr fun ⟨θ, hθ⟩ ↦ ?_)
  · dsimp only; rw [← heval θ hθ]
    exact ContinuousMap.norm_coe_le_norm (naturalCubicSplineDerivCLM a b n hab y - gTrue) ⟨θ, hθ⟩
  · rw [heval θ hθ]
    exact le_csSup (isCompact_Icc.image_of_continuousOn hc.abs).bddAbove ⟨θ, hθ, rfl⟩

private lemma mseLinfOn_spline_split_le_of_bound {a b : ℝ} (hab : a < b) (n : ℕ) {C : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hC_bound : ∀ Y : Ω → Fin (n + 2) → ℝ, (∀ r, MemLp (fun ω ↦ Y ω r) 2 P) →
      ∫ ω, (sSup ((fun θ ↦ |naturalCubicSplineDeriv a b n (Y ω) θ|) '' Set.Icc a b)) ^ 2 ∂P ≤
        C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (Y ω r) ^ 2 ∂P)
    (estNodes : Ω → Fin (n + 2) → ℝ) (E_L E : Fin (n + 2) → ℝ) (trueFn : ℝ → ℝ)
    (hMemLp : ∀ r, MemLp (fun ω ↦ estNodes ω r - E_L r) 2 P)
    (hTrueCont : ContinuousOn trueFn (Set.Icc a b)) :
    mseLinfOn P a b (fun ω ↦ naturalCubicSplineDeriv a b n (estNodes ω)) trueFn ≤
      3 * (C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (estNodes ω r - E_L r) ^ 2 ∂P +
        linfSqIcc a b (fun θ ↦
          naturalCubicSplineDeriv a b n E_L θ - naturalCubicSplineDeriv a b n E θ) +
        linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n E θ - trueFn θ)) := by
  let fStat : Ω → ℝ → ℝ :=
    fun ω θ ↦ naturalCubicSplineDeriv a b n (fun r ↦ estNodes ω r - E_L r) θ
  let fBias : ℝ → ℝ := fun θ ↦
    naturalCubicSplineDeriv a b n E_L θ - naturalCubicSplineDeriv a b n E θ
  let fInterp : ℝ → ℝ := fun θ ↦ naturalCubicSplineDeriv a b n E θ - trueFn θ
  have hfStat_eq : ∀ ω θ, naturalCubicSplineDeriv a b n (estNodes ω) θ - trueFn θ =
      fStat ω θ + fBias θ + fInterp θ := fun ω θ ↦ by
    have hlin : fStat ω θ =
        naturalCubicSplineDeriv a b n (estNodes ω) θ - naturalCubicSplineDeriv a b n E_L θ := by
      change naturalCubicSplineDeriv a b n (estNodes ω - E_L) θ = _; rw [map_sub, Pi.sub_apply]
    rw [hlin]; dsimp only [fBias, fInterp]; ring
  have hpoint : ∀ ω,
      linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n (estNodes ω) θ - trueFn θ) ≤
        3 * (linfSqIcc a b (fStat ω) + linfSqIcc a b fBias + linfSqIcc a b fInterp) := fun ω ↦ by
    rw [funext (hfStat_eq ω)]
    exact linfSqIcc_add_three_le hab (fStat ω) fBias fInterp
      (continuous_naturalCubicSplineDeriv hab n _).continuousOn
      ((continuous_naturalCubicSplineDeriv hab n E_L).sub
        (continuous_naturalCubicSplineDeriv hab n E)).continuousOn
      ((continuous_naturalCubicSplineDeriv hab n E).continuousOn.sub hTrueCont)
  have hStat_int : Integrable (fun ω ↦ linfSqIcc a b (fStat ω)) P := by
    simpa only [linfSqIcc_apply, fStat] using
      integrable_sup_naturalCubicSplineDeriv_sq hab n hMemLp
  have h_rhs_int : Integrable
      (fun ω ↦ 3 * (linfSqIcc a b (fStat ω) + linfSqIcc a b fBias + linfSqIcc a b fInterp)) P :=
    ((hStat_int.add (integrable_const _)).add (integrable_const _)).const_mul 3
  have hEst_meas : AEStronglyMeasurable estNodes P := by
    refine (MemLp.of_eval (p := 2) fun r ↦ ?_).aestronglyMeasurable
    exact ((hMemLp r).add (memLp_const (E_L r))).ae_eq
      (ae_of_all P fun ω ↦ sub_add_cancel (estNodes ω r) (E_L r))
  have h_lhs_int : Integrable (fun ω ↦
      linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n (estNodes ω) θ - trueFn θ)) P :=
    h_rhs_int.mono' ((continuous_linfSqIcc_splineDeriv_sub hab n
      hTrueCont).comp_aestronglyMeasurable hEst_meas)
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (linfSqIcc_nonneg _ _ _)]; exact hpoint ω)
  have hStat_le : ∫ ω, linfSqIcc a b (fStat ω) ∂P ≤
      C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (estNodes ω r - E_L r) ^ 2 ∂P :=
    hC_bound (fun ω r ↦ estNodes ω r - E_L r) hMemLp
  rw [mseLinfOn_apply]
  calc ∫ ω, linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n (estNodes ω) θ - trueFn θ) ∂P
      ≤ ∫ ω, 3 * (linfSqIcc a b (fStat ω) + linfSqIcc a b fBias + linfSqIcc a b fInterp) ∂P :=
        integral_mono h_lhs_int h_rhs_int hpoint
    _ = 3 * (∫ ω, linfSqIcc a b (fStat ω) ∂P + linfSqIcc a b fBias + linfSqIcc a b fInterp) := by
        rw [integral_const_mul,
          integral_add (f := fun ω ↦ linfSqIcc a b (fStat ω) + linfSqIcc a b fBias)
            (g := fun _ ↦ linfSqIcc a b fInterp) (hStat_int.add (integrable_const _))
            (integrable_const _),
          integral_add (f := fun ω ↦ linfSqIcc a b (fStat ω))
            (g := fun _ ↦ linfSqIcc a b fBias) hStat_int (integrable_const _),
          integral_const, integral_const, probReal_univ, one_smul, one_smul]
    _ ≤ 3 * (C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (estNodes ω r - E_L r) ^ 2 ∂P +
          linfSqIcc a b fBias + linfSqIcc a b fInterp) := by gcongr

/-- Three-way mean squared uniform error bound for a spline-interpolated derivative estimator on
`Set.Icc a b` (`a < b`): on any probability space `(Ω, P)`, when nodal sampling fluctuations lie
in `L²(P)` and `trueFn` is continuous on `Set.Icc a b`, `mseLinfOn` is bounded by three times the
sum of the statistical nodal variance, level-truncation bias, and spline-interpolation errors. -/
theorem mse_three_way_split_le {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (estNodes : Ω → Fin (n + 2) → ℝ) (E_L E : Fin (n + 2) → ℝ) (trueFn : ℝ → ℝ),
      (∀ r, MemLp (fun ω ↦ estNodes ω r - E_L r) 2 P) → ContinuousOn trueFn (Set.Icc a b) →
      mseLinfOn P a b (fun ω ↦ naturalCubicSplineDeriv a b n (estNodes ω)) trueFn ≤
        3 * (C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (estNodes ω r - E_L r) ^ 2 ∂P +
          linfSqIcc a b (fun θ ↦
            naturalCubicSplineDeriv a b n E_L θ - naturalCubicSplineDeriv a b n E θ) +
          linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n E θ - trueFn θ)) := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ := integral_sup_naturalCubicSplineDeriv_sq_le hab n
  exact ⟨C, hC_nonneg, fun P _ estNodes E_L E trueFn hMemLp hTrueCont ↦
    mseLinfOn_spline_split_le_of_bound hab n P (hC_bound P) estNodes E_L E trueFn
      hMemLp hTrueCont⟩

/-- Combined joint-gradient three-way MSE bound on `Set.Icc a b` (`a < b`) across `Φ̂_L'` and all
`d` sensitivity coordinate estimators `Ψ̂_{L,k}'`, bounding `gradEstimateMSE` by three times the
total squared interpolation, bias, and statistical nodal errors. -/
theorem gradEstimateMSE_three_way_split_le {a b : ℝ} (hab : a < b) (n d : ℕ) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (κ : ℝ) (z zRef : EuclideanSpace ℝ (Fin d))
      (phiNodes : Ω → Fin (n + 2) → ℝ) (Phi_L Phi_true : Fin (n + 2) → ℝ) (Phi' : ℝ → ℝ)
      (psiNodes : Fin d → Ω → Fin (n + 2) → ℝ)
      (Psi_L Psi_true : Fin d → Fin (n + 2) → ℝ) (Psi' : ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ r, MemLp (fun ω ↦ phiNodes ω r - Phi_L r) 2 P) →
      (∀ k r, MemLp (fun ω ↦ psiNodes k ω r - Psi_L k r) 2 P) →
      ContinuousOn Phi' (Set.Icc a b) → (∀ k, ContinuousOn (fun θ ↦ Psi' θ k) (Set.Icc a b)) →
      gradEstimateMSE P a b (fun ω ↦ naturalCubicSplineDeriv a b n (phiNodes ω)) Phi'
        (fun ω θ ↦ WithLp.toLp 2 (fun k ↦ naturalCubicSplineDeriv a b n (psiNodes k ω) θ) +
          (2 * κ) • (z - zRef)) (fun θ ↦ Psi' θ + (2 * κ) • (z - zRef)) ≤
        3 * ((linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n Phi_true θ - Phi' θ) +
            ∑ k : Fin d, linfSqIcc a b
              (fun θ ↦ naturalCubicSplineDeriv a b n (Psi_true k) θ - Psi' θ k)) +
          (linfSqIcc a b (fun θ ↦
              naturalCubicSplineDeriv a b n Phi_L θ - naturalCubicSplineDeriv a b n Phi_true θ) +
            ∑ k : Fin d, linfSqIcc a b (fun θ ↦
              naturalCubicSplineDeriv a b n (Psi_L k) θ -
                naturalCubicSplineDeriv a b n (Psi_true k) θ)) +
          (C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (phiNodes ω r - Phi_L r) ^ 2 ∂P +
            ∑ k : Fin d, C ^ 2 * ∑ r : Fin (n + 2),
              ∫ ω, (psiNodes k ω r - Psi_L k r) ^ 2 ∂P)) := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ := integral_sup_naturalCubicSplineDeriv_sq_le hab n
  refine ⟨C, hC_nonneg, fun P _ κ z zRef phiNodes Phi_L Phi_true Phi' psiNodes Psi_L Psi_true Psi'
      hPhiMem hPsiMem hPhiCont hPsiCont ↦ ?_⟩
  rw [prop_gradient_error_bound]
  have hPhi := mseLinfOn_spline_split_le_of_bound hab n P (hC_bound P) phiNodes Phi_L Phi_true Phi'
    hPhiMem hPhiCont
  have hPsi : ∀ k : Fin d,
      mseLinfOn P a b (fun ω θ ↦
          (WithLp.toLp 2 (fun k' ↦ naturalCubicSplineDeriv a b n (psiNodes k' ω) θ) :
            EuclideanSpace ℝ (Fin d)) k) (fun θ ↦ Psi' θ k) ≤
      3 * (C ^ 2 * ∑ r : Fin (n + 2), ∫ ω, (psiNodes k ω r - Psi_L k r) ^ 2 ∂P +
        linfSqIcc a b (fun θ ↦
          naturalCubicSplineDeriv a b n (Psi_L k) θ -
            naturalCubicSplineDeriv a b n (Psi_true k) θ) +
        linfSqIcc a b (fun θ ↦ naturalCubicSplineDeriv a b n (Psi_true k) θ - Psi' θ k)) := by
    intro k
    simpa only [WithLp.ofLp_toLp] using mseLinfOn_spline_split_le_of_bound hab n P
      (hC_bound P) (psiNodes k) (Psi_L k) (Psi_true k) (fun θ ↦ Psi' θ k) (hPsiMem k) (hPsiCont k)
  have hPsi_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hPsi k
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hPsi_sum ⊢
  linarith

end GradientMSE

/-! ### 4. Non-Degenerate Multilevel Estimator and Gradient MSE Witness -/

section Witness

/-- Non-degenerate 2-level (`L = 1`), 2-design-coordinate (`d = 2`) witness on
`P = volume.restrict (Set.Icc (0 : ℝ) 1)` verifying the canonical split-estimator bridge (`3 / 2`)
and nonzero joint gradient MSE (`3 / 16`) with exact penalty cancellation. -/
theorem mlmcEstimators_mse_witness :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let N : ℕ → ℕ := fun l ↦ if l = 0 then 2 else 1
    let qHat : ℕ → ℕ → ℝ := fun l n ↦ (l : ℝ) + (n : ℝ)
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    mlmcPointwiseEstimator N 1 (fun i ↦ qHat 0 i.1)
        (fun l i ↦ qHat (l.1 + 1) i.1) (fun l i ↦ qHat l.1 i.1) = 3 / 2 ∧
      gradEstimateMSE P 0 2 (fun _ θ ↦ θ + 1 / 4) (fun θ ↦ θ)
        (fun _ θ ↦ WithLp.toLp 2 ![2 * θ + 1 / 4, -θ + 1 / 4] + (2 * (1 : ℝ)) • (z - 0))
        (fun θ ↦ WithLp.toLp 2 ![2 * θ, -θ] + (2 * (1 : ℝ)) • (z - 0)) = 3 / 16 := by
  intro P N qHat z
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hsplit : mlmcPointwiseEstimator N 1 (fun i ↦ qHat 0 i.1)
      (fun l i ↦ qHat (l.1 + 1) i.1) (fun l i ↦ qHat l.1 i.1) = 3 / 2 := by
    rw [mlmcPointwiseEstimator_eq_mlmcSplitEstimator, ProbabilityTheory.mlmcSplitEstimator_apply,
      ProbabilityTheory.mcSampleMean_apply, show Finset.Ico 1 2 = {1} by decide,
      show Finset.range (N 0) = {0, 1} by decide, Finset.sum_singleton,
      show Finset.range (N 1) = {0} by decide]
    simp [N, qHat]; norm_num
  have hconst_mse : ∀ f : ℝ → ℝ, mseLinfOn P 0 2 (fun _ θ ↦ f θ + 1 / 4) f = 1 / 16 := fun f ↦ by
    rw [mseLinfOn_apply, show (fun _ : ℝ ↦ linfSqIcc 0 2 (fun θ ↦ (f θ + 1 / 4) - f θ)) =
        fun _ ↦ (1 / 16 : ℝ) from funext fun _ ↦ by
      rw [show (fun θ : ℝ ↦ (f θ + 1 / 4) - f θ) = fun _ ↦ (1 / 4 : ℝ) by ext θ; ring,
        linfSqIcc_const (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      integral_const, probReal_univ, one_smul]
  refine ⟨hsplit, ?_⟩
  rw [prop_gradient_error_bound, hconst_mse (fun θ ↦ θ), Fin.sum_univ_two]
  dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hconst_mse (fun θ ↦ 2 * θ), hconst_mse (fun θ ↦ -θ)]; norm_num

end Witness

end Papers.arxiv_2210_03485
