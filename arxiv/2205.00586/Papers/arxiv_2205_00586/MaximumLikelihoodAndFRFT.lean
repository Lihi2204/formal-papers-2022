module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v1), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Fourier.ZMod
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import PaperLib.NumericalAnalysis.Quadrature.TaylorMidpoint

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Maximum Likelihood Estimation and Fractional Fourier Transform Density Approximation

Formalization under standard Lean axioms of the log-return identities, general parametric maximum
likelihood optimality conditions, Newton--Raphson iteration, and Fractional Fourier Transform
(FRFT) quadrature density approximation from Section 3 and Section 4 of A. H. Nzokem and
V. T. Montshiwa, *Fitting Generalized Tempered Stable distribution: Fractional Fourier Transform
(FRFT) Approach* (`arXiv:2205.00586v1`). Specialization to the 7-parameter Generalized Tempered
Stable (GTS) family, $C^2$ parameter regularity, and density positivity is in
`Papers.«arxiv-2205.00586».GtsMaximumLikelihood`.

## Main declarations

- **Log-returns**: `logReturn`, `logReturn_def`, `logReturn_const_mul`, `logReturn_pos_iff`,
  `logReturn_nonneg_iff`, `sum_logReturn_eq_log_div`, `price_eq_initial_mul_exp_sum_logReturn`,
  `price_castSucc_eq_initial_mul_exp_sum_logReturn`.
- **Likelihood, log-likelihood, score vector, and Hessian matrix**: `likelihood`,
  `likelihood_def`, `logLikelihood`, `logLikelihood_def`, `exp_logLikelihood`,
  `log_likelihood_eq_logLikelihood`, `likelihood_le_iff_logLikelihood_le`,
  `likelihood_lt_iff_logLikelihood_lt`, `partialParam`, `partialParam_def`, `scoreVec`,
  `scoreVec_def`, `hessianMat`, `hessianMat_def`, `partialParam_logLikelihood_eq_scoreVec`,
  `hasFDerivAt_logLikelihood`, `partialParam_score_eq_hessianMat`, `isSymm_hessianMat`.
- **Second-order optimality conditions and Newton--Raphson iteration**:
  `scoreVec_eq_zero_of_isLocalMax`, `hessianMat_quadForm_nonpos_of_isLocalMax`,
  `second_order_necessary_of_isLocalMax`, `newtonRaphsonStep`, `newtonRaphsonStep_def`,
  `newtonRaphsonSeq`, `newtonRaphsonSeq_zero`, `newtonRaphsonSeq_succ`,
  `newtonRaphsonStep_eq_self_iff`.
- **Gaussian location benchmark**: `gaussianLocationDensity`, `gaussianLocationDensity_def`,
  `gaussianLocationDensity_pos`, `newtonRaphsonStep_gaussianLocationDensity`,
  `newtonRaphsonSeq_gaussianLocationDensity`, `scoreVec_gaussianLocationDensity_sampleMean`,
  `hessianMat_gaussianLocationDensity_neg_def`,
  `isMaxOn_logLikelihood_gaussianLocationDensity`.
- **Discrete Fractional Fourier Transform (DFRFT), Bluestein chirp-$z$ factorization, and
  quadrature convergence**: `dfrft`, `dfrft_def`, `bluesteinChirp`, `bluesteinChirp_def`,
  `dfrft_add`, `dfrft_smul`, `dfrft_zero_param`, `dfrft_zero_index`, `star_dfrft`,
  `dfrft_one_div_eq_dft`, `dfrft_succ_one_div_eq_dft`, `dfrft_eq_bluestein`, `frftGridPoint`,
  `frftGridPoint_def`, `frftDensityGrid`, `frftDensityGrid_def`,
  `frftDensityGrid_eq_compositeMidpointSum`, `tendsto_frftDensityGrid_of_tendsto_gridPoint`,
  `exists_gridIndex_tendsto`, `tendsto_truncatedCharFunIntegral_atTop`,
  `exists_frftDensityGrid_tendsto_charFunDensity`.

## Source correspondence

- Section 3.1, Eq. (3.1) (`\label{eq:l31}`): `logReturn`, `sum_logReturn_eq_log_div`,
  `price_eq_initial_mul_exp_sum_logReturn`, `price_castSucc_eq_initial_mul_exp_sum_logReturn`,
  `logReturn_const_mul`, `logReturn_pos_iff`, `logReturn_nonneg_iff`.
- Section 3.2, Eq. (3.2) (`\label{eq:l32}`): `likelihood`, `logLikelihood`, `exp_logLikelihood`,
  `log_likelihood_eq_logLikelihood`, `likelihood_le_iff_logLikelihood_le`,
  `likelihood_lt_iff_logLikelihood_lt`.
- Section 3.2, Eq. (3.3)--Eq. (3.4) (`\label{eq:l35}`, `\label{eq:l36}`): `partialParam`,
  `scoreVec`, `hessianMat`, `partialParam_logLikelihood_eq_scoreVec`,
  `hasFDerivAt_logLikelihood`, `partialParam_score_eq_hessianMat`, `isSymm_hessianMat`.
- Section 3.2, Eq. (3.5) (`\label{eq:l38}`): `scoreVec_eq_zero_of_isLocalMax`,
  `hessianMat_quadForm_nonpos_of_isLocalMax`, `second_order_necessary_of_isLocalMax`.
- Section 3.2, Eq. (3.6) (`\label{eq:l39}`): `newtonRaphsonStep`, `newtonRaphsonSeq`,
  `newtonRaphsonStep_eq_self_iff`, and exact one-step convergence on `gaussianLocationDensity`.
- Section 3.2 (FRFT / Bluestein chirp-$z$ / quadrature density approximation): `dfrft`,
  `bluesteinChirp`, `dfrft_one_div_eq_dft`, `dfrft_eq_bluestein`, `frftGridPoint`,
  `frftDensityGrid`, `frftDensityGrid_eq_compositeMidpointSum`,
  `tendsto_frftDensityGrid_of_tendsto_gridPoint`, `tendsto_truncatedCharFunIntegral_atTop`, and
  `exists_frftDensityGrid_tendsto_charFunDensity`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set PaperLib

namespace Papers.arxiv_2205_00586

/-! ### Section 3.1: Log-Returns -/

/-- Daily logarithmic return $y_j = \log(S_{j+1} / S_j)$ for a price series
$S : \mathrm{Fin}(m + 1) \to \mathbb{R}$. -/
def logReturn {m : ℕ} (S : Fin (m + 1) → ℝ) (j : Fin m) : ℝ :=
  Real.log (S j.succ / S j.castSucc)

theorem logReturn_def {m : ℕ} (S : Fin (m + 1) → ℝ) (j : Fin m) :
    logReturn S j = Real.log (S j.succ / S j.castSucc) := rfl

/-- Scale invariance of logarithmic returns under positive rescaling of the price series. -/
theorem logReturn_const_mul {m : ℕ} {c : ℝ} (hc : 0 < c) (S : Fin (m + 1) → ℝ) :
    logReturn (fun i ↦ c * S i) = logReturn S := by
  ext j
  simp only [logReturn_def, mul_div_mul_left _ _ hc.ne']

/-- Positivity characterization of a logarithmic return for positive consecutive prices. -/
theorem logReturn_pos_iff {m : ℕ} {S : Fin (m + 1) → ℝ} {j : Fin m}
    (h₀ : 0 < S j.castSucc) (h₁ : 0 < S j.succ) :
    0 < logReturn S j ↔ S j.castSucc < S j.succ := by
  rw [logReturn_def, Real.log_pos_iff (div_pos h₁ h₀).le, one_lt_div h₀]

/-- Nonnegativity characterization of a logarithmic return for positive consecutive prices. -/
theorem logReturn_nonneg_iff {m : ℕ} {S : Fin (m + 1) → ℝ} {j : Fin m}
    (h₀ : 0 < S j.castSucc) (h₁ : 0 < S j.succ) :
    0 ≤ logReturn S j ↔ S j.castSucc ≤ S j.succ := by
  rw [logReturn_def, Real.log_nonneg_iff (div_pos h₁ h₀), one_le_div h₀]

/-- Telescoping sum of logarithmic returns over a positive price trajectory. -/
theorem sum_logReturn_eq_log_div {m : ℕ} {S : Fin (m + 1) → ℝ} (hS : ∀ i, 0 < S i) :
    ∑ j : Fin m, logReturn S j = Real.log (S (Fin.last m) / S 0) := by
  induction m with
  | zero =>
    simp [div_self (hS 0).ne']
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin m, logReturn S j.castSucc = logReturn (fun i ↦ S i.castSucc) j := by
      intro j
      simp only [logReturn_def, Fin.succ_castSucc]
    simp_rw [hcast]
    rw [ih (fun i ↦ hS i.castSucc), logReturn_def]
    simp only [Fin.castSucc_zero]
    have hpos₁ : 0 < S (Fin.last m).castSucc / S 0 := div_pos (hS _) (hS 0)
    have hpos₂ : 0 < S (Fin.last m).succ / S (Fin.last m).castSucc := div_pos (hS _) (hS _)
    rw [← Real.log_mul hpos₁.ne' hpos₂.ne', mul_comm (S (Fin.last m).castSucc / S 0),
      div_mul_div_cancel₀ (hS _).ne']
    rfl

/-- Exact recovery of any price $S_i$ from the initial price $S_0$ and the prefix sum of
logarithmic returns. -/
theorem price_eq_initial_mul_exp_sum_logReturn {m : ℕ} {S : Fin (m + 1) → ℝ}
    (hS : ∀ i, 0 < S i) (i : Fin (m + 1)) :
    S i = S 0 * Real.exp
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.castSucc < i), logReturn S j) := by
  let S' : Fin (i.val + 1) → ℝ := fun r ↦ S ⟨r.val, by omega⟩
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.castSucc < i), logReturn S j) =
      ∑ r : Fin i.val, logReturn S' r := by
    refine (Finset.sum_bij (fun (r : Fin i.val) _ ↦ (⟨r.val, by omega⟩ : Fin m))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ?_)
      (fun r _ ↦ ?_)).symm
    · have hjlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · simp only [logReturn_def, S', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  rw [hsum, sum_logReturn_eq_log_div (fun r ↦ hS _)]
  have h0 : (⟨↑(0 : Fin (i.val + 1)), by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
  have hlast : (⟨↑(Fin.last i.val), by omega⟩ : Fin (m + 1)) = i := Fin.ext (Fin.val_last i.val)
  rw [h0, hlast, Real.exp_log (div_pos (hS i) (hS 0)), mul_div_cancel₀ _ (hS 0).ne']

/-- Specialization of `price_eq_initial_mul_exp_sum_logReturn` to embedded indices `k.castSucc`. -/
theorem price_castSucc_eq_initial_mul_exp_sum_logReturn {m : ℕ} {S : Fin (m + 1) → ℝ}
    (hS : ∀ i, 0 < S i) (k : Fin m) :
    S k.castSucc = S 0 * Real.exp
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.castSucc < k.castSucc), logReturn S j) :=
  price_eq_initial_mul_exp_sum_logReturn hS k.castSucc

/-! ### Section 3.2: Likelihood, Log-Likelihood, Score Vector, and Hessian Matrix -/

/-- Sample likelihood function $L(x, V) = \prod_{i=1}^m f(x_i, V)$. -/
def likelihood {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) : ℝ :=
  ∏ i : Fin m, f (x i) V

theorem likelihood_def {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    likelihood f x V = ∏ i : Fin m, f (x i) V := rfl

/-- Sample log-likelihood function $l(x, V) = \sum_{i=1}^m \log f(x_i, V)$. -/
def logLikelihood {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) : ℝ :=
  ∑ i : Fin m, Real.log (f (x i) V)

theorem logLikelihood_def {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    logLikelihood f x V = ∑ i : Fin m, Real.log (f (x i) V) := rfl

/-- Exponential of the log-likelihood recovers the likelihood at strictly positive densities. -/
theorem exp_logLikelihood {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ} {V : Fin p → ℝ}
    (hf : ∀ i, 0 < f (x i) V) :
    Real.exp (logLikelihood f x V) = likelihood f x V := by
  rw [logLikelihood_def, likelihood_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hf i)

/-- Logarithm of the likelihood equals the log-likelihood at strictly positive densities. -/
theorem log_likelihood_eq_logLikelihood {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V : Fin p → ℝ} (hf : ∀ i, 0 < f (x i) V) :
    Real.log (likelihood f x V) = logLikelihood f x V := by
  rw [← exp_logLikelihood hf, Real.log_exp]

/-- Monotonicity equivalence between likelihood and log-likelihood on positive densities. -/
theorem likelihood_le_iff_logLikelihood_le {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V₁ V₂ : Fin p → ℝ} (hf₁ : ∀ i, 0 < f (x i) V₁) (hf₂ : ∀ i, 0 < f (x i) V₂) :
    likelihood f x V₁ ≤ likelihood f x V₂ ↔ logLikelihood f x V₁ ≤ logLikelihood f x V₂ := by
  rw [← exp_logLikelihood hf₁, ← exp_logLikelihood hf₂, Real.exp_le_exp]

/-- Strict monotonicity equivalence between likelihood and log-likelihood on positive densities. -/
theorem likelihood_lt_iff_logLikelihood_lt {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V₁ V₂ : Fin p → ℝ} (hf₁ : ∀ i, 0 < f (x i) V₁) (hf₂ : ∀ i, 0 < f (x i) V₂) :
    likelihood f x V₁ < likelihood f x V₂ ↔ logLikelihood f x V₁ < logLikelihood f x V₂ := by
  rw [← exp_logLikelihood hf₁, ← exp_logLikelihood hf₂, Real.exp_lt_exp]

/-- Coordinatewise partial derivative $\frac{\partial g}{\partial V_j}(V)$ on $\mathbb{R}^p$. -/
def partialParam {p : ℕ} (g : (Fin p → ℝ) → ℝ) (V : Fin p → ℝ) (j : Fin p) : ℝ :=
  deriv (fun t : ℝ ↦ g (Function.update V j t)) (V j)

theorem partialParam_def {p : ℕ} (g : (Fin p → ℝ) → ℝ) (V : Fin p → ℝ) (j : Fin p) :
    partialParam g V j = deriv (fun t : ℝ ↦ g (Function.update V j t)) (V j) := rfl

/-- Score vector
$I'(x, V) = \left(\sum_{i=1}^m \frac{\partial_{V_j} f(x_i, V)}{f(x_i, V)}\right)_j$. -/
def scoreVec {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    Fin p → ℝ :=
  fun j ↦ ∑ i : Fin m, partialParam (f (x i)) V j / f (x i) V

theorem scoreVec_def {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    scoreVec f x V = fun j ↦ ∑ i : Fin m, partialParam (f (x i)) V j / f (x i) V := rfl

/-- Log-likelihood Hessian matrix
$I''(x, V)_{k, j} = \sum_{i=1}^m \left(\frac{\partial_{V_k}\partial_{V_j} f(x_i, V)}{f(x_i, V)} -
\frac{\partial_{V_k} f(x_i, V)}{f(x_i, V)} \frac{\partial_{V_j} f(x_i, V)}{f(x_i, V)}\right)$. -/
def hessianMat {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun k j ↦ ∑ i : Fin m,
    (partialParam (fun W ↦ partialParam (f (x i)) W j) V k / f (x i) V -
      (partialParam (f (x i)) V k / f (x i) V) * (partialParam (f (x i)) V j / f (x i) V))

theorem hessianMat_def {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    hessianMat f x V = fun k j ↦ ∑ i : Fin m,
      (partialParam (fun W ↦ partialParam (f (x i)) W j) V k / f (x i) V -
        (partialParam (f (x i)) V k / f (x i) V) *
          (partialParam (f (x i)) V j / f (x i) V)) := rfl

private lemma update_eq_add_sub_smul_single {p : ℕ} (V : Fin p → ℝ) (j : Fin p) (t : ℝ) :
    Function.update V j t = V + (t - V j) • Pi.single j 1 := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma hasDerivAt_update {p : ℕ} (V : Fin p → ℝ) (j : Fin p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update V j s) (Pi.single j (1 : ℝ)) t := by
  have h : (fun s : ℝ ↦ Function.update V j s) = fun s : ℝ ↦ V + (s - V j) • Pi.single j 1 :=
    funext (update_eq_add_sub_smul_single V j)
  rw [h]
  simpa using ((hasDerivAt_id' t).sub_const (V j)).smul_const (Pi.single j (1 : ℝ)) |>.const_add V

private lemma hasDerivAt_comp_update {p : ℕ} {g : (Fin p → ℝ) → ℝ} {g' : (Fin p → ℝ) →L[ℝ] ℝ}
    {V : Fin p → ℝ} (hg : HasFDerivAt g g' V) (j : Fin p) :
    HasDerivAt (fun t : ℝ ↦ g (Function.update V j t)) (g' (Pi.single j 1)) (V j) := by
  have hg' : HasFDerivAt g g' (Function.update V j (V j)) := by
    simpa [Function.update_eq_self] using hg
  exact hg'.comp_hasDerivAt (V j) (hasDerivAt_update V j (V j))

private lemma partialParam_eq_fderiv_single {p : ℕ} {g : (Fin p → ℝ) → ℝ} {V : Fin p → ℝ}
    (hg : DifferentiableAt ℝ g V) (j : Fin p) :
    partialParam g V j = fderiv ℝ g V (Pi.single j 1) :=
  (hasDerivAt_comp_update hg.hasFDerivAt j).deriv

private lemma pi_eq_sum_single {p : ℕ} (U : Fin p → ℝ) :
    U = ∑ j : Fin p, U j • Pi.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma differentiableAt_partialParam {p : ℕ} {g : (Fin p → ℝ) → ℝ} {V : Fin p → ℝ}
    (hg : ContDiffAt ℝ 2 g V) (j : Fin p) :
    DifferentiableAt ℝ (fun W ↦ partialParam g W j) V := by
  have hev : ∀ᶠ W in 𝓝 V, partialParam g W j = fderiv ℝ g W (Pi.single j 1) := by
    filter_upwards [hg.eventually (by simp)] with W hW
    exact partialParam_eq_fderiv_single (hW.differentiableAt two_ne_zero) j
  let L : ((Fin p → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hdiff : DifferentiableAt ℝ (fun W ↦ L (fderiv ℝ g W)) V :=
    L.differentiableAt.comp V ((hg.fderiv_right le_rfl).differentiableAt one_ne_zero)
  exact hdiff.congr_of_eventuallyEq hev

private lemma partialParam_second_eq_fderiv {p : ℕ} {g : (Fin p → ℝ) → ℝ} {V : Fin p → ℝ}
    (hg : ContDiffAt ℝ 2 g V) (k j : Fin p) :
    partialParam (fun W ↦ partialParam g W j) V k =
      fderiv ℝ (fderiv ℝ g) V (Pi.single k 1) (Pi.single j 1) := by
  have hev : (fun W ↦ partialParam g W j) =ᶠ[𝓝 V] (fun W ↦ fderiv ℝ g W (Pi.single j 1)) := by
    filter_upwards [hg.eventually (by simp)] with W hW
    exact partialParam_eq_fderiv_single (hW.differentiableAt two_ne_zero) j
  let L : ((Fin p → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hfd : HasFDerivAt (fun W ↦ L (fderiv ℝ g W))
      (L.comp (fderiv ℝ (fderiv ℝ g) V)) V :=
    L.hasFDerivAt.comp V ((hg.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  rw [partialParam_eq_fderiv_single (differentiableAt_partialParam hg j) k, hev.fderiv_eq]
  change (fderiv ℝ (fun W ↦ L (fderiv ℝ g W)) V) (Pi.single k 1) = _
  rw [hfd.fderiv]
  rfl

private lemma partialParam_comm {p : ℕ} {g : (Fin p → ℝ) → ℝ} {V : Fin p → ℝ}
    (hg : ContDiffAt ℝ 2 g V) (k j : Fin p) :
    partialParam (fun W ↦ partialParam g W j) V k =
      partialParam (fun W ↦ partialParam g W k) V j := by
  rw [partialParam_second_eq_fderiv hg k j, partialParam_second_eq_fderiv hg j k]
  exact (hg.isSymmSndFDerivAt (by simp)).eq (Pi.single k 1) (Pi.single j 1)

private lemma contDiffAt_logLikelihood {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V : Fin p → ℝ} (hf : ∀ i, ContDiffAt ℝ 2 (f (x i)) V) (hne : ∀ i, f (x i) V ≠ 0) :
    ContDiffAt ℝ 2 (logLikelihood f x) V := by
  have hlog : logLikelihood f x = fun W ↦ ∑ i ∈ Finset.univ, Real.log (f (x i) W) := rfl
  rw [hlog]
  exact ContDiffAt.sum fun i _ ↦ (Real.contDiffAt_log.mpr (hne i)).comp V (hf i)

/-- First partial derivative of the log-likelihood equals the score vector component. -/
theorem partialParam_logLikelihood_eq_scoreVec {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : Fin m → ℝ} {V : Fin p → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f (x i)) V) (hne : ∀ i, f (x i) V ≠ 0) (j : Fin p) :
    partialParam (logLikelihood f x) V j = scoreVec f x V j := by
  rw [partialParam_def, scoreVec_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ ↦ Real.log (f (x i) (Function.update V j t)))
        (partialParam (f (x i)) V j / f (x i) V) (V j) := by
    intro i _
    have hd : HasDerivAt (fun t : ℝ ↦ f (x i) (Function.update V j t))
        (partialParam (f (x i)) V j) (V j) := by
      have hd0 := hasDerivAt_comp_update (hf i).hasFDerivAt j
      rwa [← partialParam_eq_fderiv_single (hf i) j] at hd0
    have hne_upd : f (x i) (Function.update V j (V j)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact hne i
    have hlog := hd.log hne_upd
    rwa [Function.update_eq_self] at hlog
  have hfun : (fun t : ℝ ↦ ∑ i : Fin m, Real.log (f (x i) (Function.update V j t))) =
      ∑ i : Fin m, fun t : ℝ ↦ Real.log (f (x i) (Function.update V j t)) :=
    funext fun t ↦
      (Finset.sum_apply t Finset.univ (fun i s ↦ Real.log (f (x i) (Function.update V j s)))).symm
  simp_rw [logLikelihood_def]
  rw [hfun]
  exact (HasDerivAt.sum hterm).deriv

/-- Fréchet differentiability of the log-likelihood at `V` with explicit gradient linear form. -/
theorem hasFDerivAt_logLikelihood {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V : Fin p → ℝ} (hf : ∀ i, DifferentiableAt ℝ (f (x i)) V) (hne : ∀ i, f (x i) V ≠ 0) :
    HasFDerivAt (logLikelihood f x)
      (∑ i : Fin m, (f (x i) V)⁻¹ • fderiv ℝ (f (x i)) V) V := by
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
    (hf i).hasFDerivAt.log (hne i)
  have hfun : (∑ i ∈ (Finset.univ : Finset (Fin m)), fun W ↦ Real.log (f (x i) W)) =
      logLikelihood f x := by
    ext W
    simp [logLikelihood_def]
  rwa [hfun] at hsum

/-- Second partial derivative of the log-likelihood equals the `(k, j)` entry of `hessianMat`. -/
theorem partialParam_score_eq_hessianMat {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : Fin m → ℝ} {V : Fin p → ℝ}
    (hf : ∀ i, ContDiffAt ℝ 2 (f (x i)) V) (hne : ∀ i, f (x i) V ≠ 0) (k j : Fin p) :
    partialParam (fun W ↦ partialParam (logLikelihood f x) W j) V k = hessianMat f x V k j := by
  have hev_nhds : ∀ᶠ W in 𝓝 V, ∀ i, DifferentiableAt ℝ (f (x i)) W ∧ f (x i) W ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (((hf i).eventually (by simp)).mono fun _ hW ↦ hW.differentiableAt two_ne_zero).and
      ((hf i).continuousAt.eventually_ne (hne i))
  have hcont_upd : Continuous (fun t : ℝ ↦ Function.update V k t) := by
    have h : (fun t : ℝ ↦ Function.update V k t) = fun t : ℝ ↦ V + (t - V k) • Pi.single k 1 :=
      funext (update_eq_add_sub_smul_single V k)
    rw [h]
    fun_prop
  have htend_upd : Tendsto (fun t : ℝ ↦ Function.update V k t) (𝓝 (V k)) (𝓝 V) := by
    have hc := hcont_upd.continuousAt (x := V k)
    rwa [ContinuousAt, Function.update_eq_self] at hc
  have hev_line :
      (fun t : ℝ ↦ partialParam (logLikelihood f x) (Function.update V k t) j) =ᶠ[𝓝 (V k)]
      (fun t : ℝ ↦ ∑ i : Fin m,
        partialParam (f (x i)) (Function.update V k t) j / f (x i) (Function.update V k t)) := by
    filter_upwards [htend_upd.eventually hev_nhds] with t ht
    exact partialParam_logLikelihood_eq_scoreVec (fun i ↦ (ht i).1) (fun i ↦ (ht i).2) j
  rw [partialParam_def, hev_line.deriv_eq, hessianMat_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt
        (fun t : ℝ ↦
          partialParam (f (x i)) (Function.update V k t) j / f (x i) (Function.update V k t))
        (partialParam (fun W ↦ partialParam (f (x i)) W j) V k / f (x i) V -
          (partialParam (f (x i)) V k / f (x i) V) * (partialParam (f (x i)) V j / f (x i) V))
        (V k) := by
    intro i _
    have hnum_at : DifferentiableAt ℝ (fun W ↦ partialParam (f (x i)) W j) V :=
      differentiableAt_partialParam (hf i) j
    have hnum : HasDerivAt (fun t : ℝ ↦ partialParam (f (x i)) (Function.update V k t) j)
        (partialParam (fun W ↦ partialParam (f (x i)) W j) V k) (V k) := by
      have hd := hasDerivAt_comp_update hnum_at.hasFDerivAt k
      rwa [← partialParam_eq_fderiv_single hnum_at k] at hd
    have hden_at : DifferentiableAt ℝ (f (x i)) V := (hf i).differentiableAt two_ne_zero
    have hden : HasDerivAt (fun t : ℝ ↦ f (x i) (Function.update V k t))
        (partialParam (f (x i)) V k) (V k) := by
      have hd := hasDerivAt_comp_update hden_at.hasFDerivAt k
      rwa [← partialParam_eq_fderiv_single hden_at k] at hd
    have hne_upd : f (x i) (Function.update V k (V k)) ≠ 0 := by
      rw [Function.update_eq_self]
      exact hne i
    have hdiv := hnum.div hden hne_upd
    simp only [Function.update_eq_self] at hdiv
    convert hdiv using 1
    have hne_i : f (x i) V ≠ 0 := hne i
    field_simp [hne_i]
  have hfun :
      (fun t : ℝ ↦ ∑ i : Fin m,
        partialParam (f (x i)) (Function.update V k t) j / f (x i) (Function.update V k t)) =
      ∑ i : Fin m, fun t : ℝ ↦
        partialParam (f (x i)) (Function.update V k t) j / f (x i) (Function.update V k t) :=
    funext fun t ↦ (Finset.sum_apply t Finset.univ
      (fun i s ↦
        partialParam (f (x i)) (Function.update V k s) j / f (x i) (Function.update V k s))).symm
  rw [hfun]
  exact (HasDerivAt.sum hterm).deriv

/-- Symmetry of the log-likelihood Hessian matrix via Schwarz's theorem. -/
theorem isSymm_hessianMat {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ} {V : Fin p → ℝ}
    (hf : ∀ i, ContDiffAt ℝ 2 (f (x i)) V) (hne : ∀ i, f (x i) V ≠ 0) :
    (hessianMat f x V).IsSymm := by
  ext k j
  simp only [Matrix.transpose_apply]
  rw [← partialParam_score_eq_hessianMat hf hne j k, ← partialParam_score_eq_hessianMat hf hne k j]
  exact partialParam_comm (contDiffAt_logLikelihood hf hne) j k

/-! ### Section 3.2: Second-Order Necessary Optimality Conditions & Newton--Raphson -/

private lemma second_deriv_nonpos_of_isLocalMax {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    (hmax : IsLocalMax φ 0)
    (hφ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' φ'' 0) : φ'' ≤ 0 := by
  by_contra! hpos
  have hφ0 : φ' 0 = 0 := hmax.hasDerivAt_eq_zero hφ.self_of_nhds
  have hsl0 : Tendsto (slope φ' 0) (𝓝[≠] 0) (𝓝 φ'') :=
    hasDerivAt_iff_tendsto_slope.mp hφ'
  have hsl : Tendsto (fun t : ℝ ↦ (φ' t - φ' 0) / (t - 0)) (𝓝[≠] 0) (𝓝 φ'') :=
    hsl0.congr fun t ↦ slope_def_field φ' 0 t
  have hsl_gt : Tendsto (fun t : ℝ ↦ (φ' t - φ' 0) / (t - 0)) (𝓝[>] 0) (𝓝 φ'') :=
    hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < φ' t := by
    filter_upwards [hsl_gt.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht ht0
    have ht_pos : 0 < t := ht0
    rw [hφ0, sub_zero, sub_zero, div_pos_iff_of_pos_right ht_pos] at ht
    exact ht
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.mem_nhds_iff.mp (hmax.and hφ)
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := by positivity
  have hsub_ball : Icc 0 t ⊆ Metric.ball 0 δ₂ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    have : δ / 2 < δ := by linarith
    exact hs.2.trans_lt (this.trans_le (min_le_right δ₁ δ₂))
  have hcont : ContinuousOn φ (Icc 0 t) := fun s hs ↦
    (hδ₂_spec (hsub_ball hs)).2.continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦
    (hδ₂_spec (hsub_ball (Ioo_subset_Icc_self hs))).2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos hcont hderiv
  have hc_ball : c ∈ Metric.ball 0 δ₁ ∩ Ioi 0 := by
    refine ⟨?_, hc.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    have : δ / 2 < δ := by linarith
    exact hc.2.trans (this.trans_le (min_le_left δ₁ δ₂))
  have hc_pos : 0 < φ' c := hδ₁_spec hc_ball
  rw [hslope, sub_zero, div_pos_iff_of_pos_right ht_pos] at hc_pos
  have ht_le : φ t ≤ φ 0 := (hδ₂_spec (hsub_ball (right_mem_Icc.mpr ht_pos.le))).1
  linarith

private lemma sndFDeriv_apply_eq_quadForm {p : ℕ} {g : (Fin p → ℝ) → ℝ} {V : Fin p → ℝ}
    (hg : ContDiffAt ℝ 2 g V) (U : Fin p → ℝ) :
    fderiv ℝ (fderiv ℝ g) V U U =
      dotProduct U
        ((Matrix.of fun k j ↦ partialParam (fun W ↦ partialParam g W j) V k).mulVec U) := by
  have h1 : fderiv ℝ (fderiv ℝ g) V U =
      ∑ k : Fin p, U k • fderiv ℝ (fderiv ℝ g) V (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_single U]
    simp only [map_sum, map_smul]
  have h2 : fderiv ℝ (fderiv ℝ g) V U U =
      ∑ k : Fin p, U k *
        (∑ j : Fin p, U j * fderiv ℝ (fderiv ℝ g) V (Pi.single k 1) (Pi.single j 1)) := by
    rw [h1]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    conv_lhs => rw [pi_eq_sum_single U]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h2]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, partialParam_second_eq_fderiv hg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- First-order necessary condition at a local maximizer of the log-likelihood: the score vector
vanishes. -/
theorem scoreVec_eq_zero_of_isLocalMax {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V : Fin p → ℝ} (hmax : IsLocalMax (logLikelihood f x) V)
    (hf : ∀ i, DifferentiableAt ℝ (f (x i)) V) (hpos : ∀ i, 0 < f (x i) V) :
    scoreVec f x V = 0 := by
  ext j
  rw [← partialParam_logLikelihood_eq_scoreVec hf (fun i ↦ (hpos i).ne') j]
  have hline_max : IsLocalMax (fun t : ℝ ↦ logLikelihood f x (Function.update V j t)) (V j) := by
    have hcont : Continuous (fun t : ℝ ↦ Function.update V j t) := by
      have h : (fun t : ℝ ↦ Function.update V j t) = fun t : ℝ ↦ V + (t - V j) • Pi.single j 1 :=
        funext (update_eq_add_sub_smul_single V j)
      rw [h]
      fun_prop
    have htend : Tendsto (fun t : ℝ ↦ Function.update V j t) (𝓝 (V j)) (𝓝 V) := by
      have hc := hcont.continuousAt (x := V j)
      rwa [ContinuousAt, Function.update_eq_self] at hc
    have hev := htend.eventually hmax
    simpa only [IsLocalMax, IsMaxFilter, Function.update_eq_self] using hev
  exact hline_max.deriv_eq_zero

/-- Second-order necessary condition at a local maximizer of the log-likelihood: the Hessian
matrix is negative semi-definite. -/
theorem hessianMat_quadForm_nonpos_of_isLocalMax {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : Fin m → ℝ} {V : Fin p → ℝ} (hmax : IsLocalMax (logLikelihood f x) V)
    (hf : ∀ i, ContDiffAt ℝ 2 (f (x i)) V) (hpos : ∀ i, 0 < f (x i) V) (U : Fin p → ℝ) :
    dotProduct U ((hessianMat f x V).mulVec U) ≤ 0 := by
  have hne : ∀ i, f (x i) V ≠ 0 := fun i ↦ (hpos i).ne'
  have hℓ : ContDiffAt ℝ 2 (logLikelihood f x) V := contDiffAt_logLikelihood hf hne
  let γ : ℝ → (Fin p → ℝ) := fun t ↦ V + t • U
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = V := by simp [γ]
  have htend0 : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 V) := by
    have hc := hγ_cont.continuousAt (x := (0 : ℝ))
    rwa [ContinuousAt, hγ0] at hc
  have hmax_slice : IsLocalMax (fun t : ℝ ↦ logLikelihood f x (γ t)) 0 := by
    have hev := htend0.eventually hmax
    simpa only [IsLocalMax, IsMaxFilter, hγ0] using hev
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ U t := fun t ↦ by
    convert ((hasDerivAt_id' t).smul_const U).const_add V using 1
    simp
  have hφ : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ logLikelihood f x (γ s))
        (fderiv ℝ (logLikelihood f x) (γ t) U) t := by
    filter_upwards [htend0.eventually (hℓ.eventually (by simp))] with t ht
    exact (ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hφ' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (logLikelihood f x) (γ t) U)
      (fderiv ℝ (fderiv ℝ (logLikelihood f x)) V U U) 0 := by
    let L : ((Fin p → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ U
    have hd_fderiv : HasFDerivAt (fun W ↦ L (fderiv ℝ (logLikelihood f x) W))
        (L.comp (fderiv ℝ (fderiv ℝ (logLikelihood f x)) V)) V :=
      L.hasFDerivAt.comp V ((hℓ.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have hd_fderiv0 : HasFDerivAt (fun W ↦ L (fderiv ℝ (logLikelihood f x) W))
        (L.comp (fderiv ℝ (fderiv ℝ (logLikelihood f x)) V)) (γ 0) := by
      rwa [hγ0]
    exact hd_fderiv0.comp_hasDerivAt 0 (hγ_deriv 0)
  have hle := second_deriv_nonpos_of_isLocalMax hmax_slice hφ hφ'
  rw [sndFDeriv_apply_eq_quadForm hℓ U] at hle
  have hmat :
      (Matrix.of fun k j ↦ partialParam (fun W ↦ partialParam (logLikelihood f x) W j) V k) =
      hessianMat f x V := by
    ext k j
    exact partialParam_score_eq_hessianMat hf hne k j
  rwa [hmat] at hle

/-- Combined first- and second-order necessary optimality conditions at a local maximizer of
the log-likelihood. -/
theorem second_order_necessary_of_isLocalMax {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ}
    {x : Fin m → ℝ} {V : Fin p → ℝ} (hmax : IsLocalMax (logLikelihood f x) V)
    (hf : ∀ i, ContDiffAt ℝ 2 (f (x i)) V) (hpos : ∀ i, 0 < f (x i) V) :
    scoreVec f x V = 0 ∧ ∀ U : Fin p → ℝ, dotProduct U ((hessianMat f x V).mulVec U) ≤ 0 :=
  ⟨scoreVec_eq_zero_of_isLocalMax hmax (fun i ↦ (hf i).differentiableAt two_ne_zero) hpos,
    hessianMat_quadForm_nonpos_of_isLocalMax hmax hf hpos⟩

/-- Single Newton--Raphson update $V - I''(x, V)^{-1} I'(x, V)$ for maximizing the
log-likelihood. -/
def newtonRaphsonStep {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    Fin p → ℝ :=
  V - (hessianMat f x V)⁻¹.mulVec (scoreVec f x V)

theorem newtonRaphsonStep_def {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V : Fin p → ℝ) :
    newtonRaphsonStep f x V = V - (hessianMat f x V)⁻¹.mulVec (scoreVec f x V) := rfl

/-- Iterated Newton--Raphson sequence $V^{(n+1)} = V^{(n)} - I''(x, V^{(n)})^{-1} I'(x, V^{(n)})$
starting from $V_0$. -/
def newtonRaphsonSeq {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ) (V₀ : Fin p → ℝ) :
    ℕ → (Fin p → ℝ)
  | 0 => V₀
  | n + 1 => newtonRaphsonStep f x (newtonRaphsonSeq f x V₀ n)

@[simp] theorem newtonRaphsonSeq_zero {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ)
    (V₀ : Fin p → ℝ) : newtonRaphsonSeq f x V₀ 0 = V₀ := rfl

@[simp] theorem newtonRaphsonSeq_succ {m p : ℕ} (f : ℝ → (Fin p → ℝ) → ℝ) (x : Fin m → ℝ)
    (V₀ : Fin p → ℝ) (n : ℕ) :
    newtonRaphsonSeq f x V₀ (n + 1) = newtonRaphsonStep f x (newtonRaphsonSeq f x V₀ n) := rfl

/-- Fixed-point characterization of the Newton--Raphson step at nonsingular Hessian matrices. -/
theorem newtonRaphsonStep_eq_self_iff {m p : ℕ} {f : ℝ → (Fin p → ℝ) → ℝ} {x : Fin m → ℝ}
    {V : Fin p → ℝ} (hdet : (hessianMat f x V).det ≠ 0) :
    newtonRaphsonStep f x V = V ↔ scoreVec f x V = 0 := by
  rw [newtonRaphsonStep_def, sub_eq_self]
  constructor
  · intro h
    have hunit : IsUnit (hessianMat f x V).det := isUnit_iff_ne_zero.mpr hdet
    have hmul : (hessianMat f x V * (hessianMat f x V)⁻¹).mulVec (scoreVec f x V) = 0 := by
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    rwa [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at hmul
  · intro h
    rw [h, Matrix.mulVec_zero]

/-! ### Non-Vacuity Witness: Gaussian Location Model -/

/-- Unit-variance Gaussian location density
$f(y, \theta) = (2\pi)^{-1/2} \exp(-(y - \theta_0)^2/2)$. -/
def gaussianLocationDensity (y : ℝ) (θ : Fin 1 → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y - θ 0) ^ 2 / 2)

theorem gaussianLocationDensity_def (y : ℝ) (θ : Fin 1 → ℝ) :
    gaussianLocationDensity y θ =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y - θ 0) ^ 2 / 2) := rfl

/-- Strict positivity of the Gaussian location density for all observations and parameters. -/
theorem gaussianLocationDensity_pos (y : ℝ) (θ : Fin 1 → ℝ) :
    0 < gaussianLocationDensity y θ :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private lemma hasDerivAt_gaussianLocationDensity_update (y : ℝ) (θ : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianLocationDensity y (Function.update θ 0 s))
      (gaussianLocationDensity y (Function.update θ 0 t) * (y - t)) t := by
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ -(y - s) ^ 2 / 2) (y - t) t := by
    convert (((hasDerivAt_id' t).const_sub y).pow 2).neg.div_const 2 using 1
    ring
  have hfun : (fun s : ℝ ↦ gaussianLocationDensity y (Function.update θ 0 s)) =
      fun s : ℝ ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y - s) ^ 2 / 2) := by
    ext s
    simp [gaussianLocationDensity_def]
  rw [hfun]
  convert (hexp_arg.exp).const_mul ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) using 1
  simp only [gaussianLocationDensity_def, Function.update_self]
  ring

private lemma partialParam_gaussianLocationDensity (y : ℝ) (θ : Fin 1 → ℝ) :
    partialParam (gaussianLocationDensity y) θ 0 = gaussianLocationDensity y θ * (y - θ 0) := by
  rw [partialParam_def]
  simpa [Function.update_eq_self] using (hasDerivAt_gaussianLocationDensity_update y θ (θ 0)).deriv

private lemma partialParam_second_gaussianLocationDensity (y : ℝ) (θ : Fin 1 → ℝ) :
    partialParam (fun W ↦ partialParam (gaussianLocationDensity y) W 0) θ 0 =
      gaussianLocationDensity y θ * ((y - θ 0) ^ 2 - 1) := by
  rw [partialParam_def]
  have hfun : (fun s : ℝ ↦ partialParam (gaussianLocationDensity y) (Function.update θ 0 s) 0) =
      fun s : ℝ ↦ gaussianLocationDensity y (Function.update θ 0 s) * (y - s) := by
    ext s
    rw [partialParam_gaussianLocationDensity]
    simp
  rw [hfun]
  have hd1 := hasDerivAt_gaussianLocationDensity_update y θ (θ 0)
  have hd2 : HasDerivAt (fun s : ℝ ↦ y - s) (-1) (θ 0) := (hasDerivAt_id' (θ 0)).const_sub y
  have hprod := hd1.mul hd2
  simp only [Function.update_eq_self] at hprod
  convert hprod.deriv using 1
  ring

private lemma scoreVec_gaussianLocationDensity {m : ℕ} (x : Fin m → ℝ) (θ : Fin 1 → ℝ) :
    scoreVec gaussianLocationDensity x θ = fun _ ↦ (∑ i : Fin m, x i) - (m : ℝ) * θ 0 := by
  ext j
  rw [Fin.eq_zero j, scoreVec_def]
  simp only [partialParam_gaussianLocationDensity,
    mul_div_cancel_left₀ _ (gaussianLocationDensity_pos _ _).ne',
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma hessianMat_gaussianLocationDensity {m : ℕ} (x : Fin m → ℝ) (θ : Fin 1 → ℝ) :
    hessianMat gaussianLocationDensity x θ = Matrix.of fun _ _ ↦ -(m : ℝ) := by
  ext k j
  rw [Fin.eq_zero k, Fin.eq_zero j, hessianMat_def]
  have hterm : ∀ i : Fin m,
      (partialParam (fun W ↦ partialParam (gaussianLocationDensity (x i)) W 0) θ 0 /
          gaussianLocationDensity (x i) θ -
        (partialParam (gaussianLocationDensity (x i)) θ 0 / gaussianLocationDensity (x i) θ) *
          (partialParam (gaussianLocationDensity (x i)) θ 0 / gaussianLocationDensity (x i) θ)) =
      -1 := by
    intro i
    rw [partialParam_second_gaussianLocationDensity, partialParam_gaussianLocationDensity,
      mul_div_cancel_left₀ _ (gaussianLocationDensity_pos _ _).ne',
      mul_div_cancel_left₀ _ (gaussianLocationDensity_pos _ _).ne']
    ring
  simp [hterm]

/-- Exact one-step convergence of Newton--Raphson on the Gaussian location model to the sample
mean for any positive sample size $m \ge 1$ and arbitrary initial parameter $\theta_0$. -/
theorem newtonRaphsonStep_gaussianLocationDensity {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (θ₀ : Fin 1 → ℝ) :
    newtonRaphsonStep gaussianLocationDensity x θ₀ = fun _ ↦ (∑ i : Fin m, x i) / m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hhess : hessianMat gaussianLocationDensity x θ₀ = Matrix.of fun _ _ ↦ -(m : ℝ) :=
    hessianMat_gaussianLocationDensity x θ₀
  have hdet : (hessianMat gaussianLocationDensity x θ₀).det ≠ 0 := by
    rw [hhess, Matrix.det_fin_one]
    exact neg_ne_zero.mpr hm0
  have hinv : (hessianMat gaussianLocationDensity x θ₀)⁻¹ 0 0 = (-(m : ℝ))⁻¹ := by
    have hmul := Matrix.nonsing_inv_mul (hessianMat gaussianLocationDensity x θ₀)
      (isUnit_iff_ne_zero.mpr hdet)
    have h00 := congrFun (congrFun hmul 0) 0
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] at h00
    have h00_val : hessianMat gaussianLocationDensity x θ₀ 0 0 = -(m : ℝ) := by
      rw [hhess]
      rfl
    rw [h00_val] at h00
    exact eq_inv_of_mul_eq_one_left h00
  ext j
  rw [Fin.eq_zero j, newtonRaphsonStep_def, Pi.sub_apply, Matrix.mulVec, dotProduct,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hinv,
    scoreVec_gaussianLocationDensity]
  change θ₀ 0 - (-(m : ℝ))⁻¹ * ((∑ i : Fin m, x i) - (m : ℝ) * θ₀ 0) = (∑ i : Fin m, x i) / m
  field_simp [hm0]
  ring

/-- Stationarity of the Newton--Raphson sequence from step $n = 1$ onward on the Gaussian
location model. -/
theorem newtonRaphsonSeq_gaussianLocationDensity {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (θ₀ : Fin 1 → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    newtonRaphsonSeq gaussianLocationDensity x θ₀ n = fun _ ↦ (∑ i : Fin m, x i) / m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    exact newtonRaphsonStep_gaussianLocationDensity hm x θ₀
  | succ k ih =>
    rw [newtonRaphsonSeq_succ, ih (Nat.le_add_left 1 k),
      newtonRaphsonStep_gaussianLocationDensity hm x _]

/-- Vanishing of the Gaussian location score vector at the sample mean. -/
theorem scoreVec_gaussianLocationDensity_sampleMean {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    scoreVec gaussianLocationDensity x (fun _ ↦ (∑ i : Fin m, x i) / m) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [scoreVec_gaussianLocationDensity]
  ext j
  simp [mul_div_cancel₀ _ hm0]

/-- Strict negative-definiteness of the Gaussian location Hessian matrix for any $m \ge 1$. -/
theorem hessianMat_gaussianLocationDensity_neg_def {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (θ U : Fin 1 → ℝ) (hU : U ≠ 0) :
    dotProduct U ((hessianMat gaussianLocationDensity x θ).mulVec U) < 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hU0 : U 0 ≠ 0 := fun h0 ↦ hU (funext fun j ↦ by rw [Fin.eq_zero j, h0]; rfl)
  rw [hessianMat_gaussianLocationDensity]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero]
  have hsq : 0 < U 0 * U 0 := mul_self_pos.mpr hU0
  nlinarith

/-- Global optimality of the sample mean for the Gaussian location log-likelihood. -/
theorem isMaxOn_logLikelihood_gaussianLocationDensity {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    IsMaxOn (logLikelihood gaussianLocationDensity x) Set.univ
      (fun _ ↦ (∑ i : Fin m, x i) / m) := by
  intro θ _
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set xbar : ℝ := (∑ i : Fin m, x i) / m
  change logLikelihood gaussianLocationDensity x θ ≤
    logLikelihood gaussianLocationDensity x (fun _ ↦ xbar)
  have hlog : ∀ φ : Fin 1 → ℝ,
      logLikelihood gaussianLocationDensity x φ =
        (m : ℝ) * Real.log ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) -
          (∑ i : Fin m, (x i - φ 0) ^ 2) / 2 := by
    intro φ
    rw [logLikelihood_def]
    have hterm : ∀ i : Fin m,
        Real.log (gaussianLocationDensity (x i) φ) =
          Real.log ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) - (x i - φ 0) ^ 2 / 2 := by
      intro i
      rw [gaussianLocationDensity_def,
        Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_div]
  rw [hlog θ, hlog (fun _ ↦ xbar)]
  have hsum_id : ∑ i : Fin m, (x i - θ 0) ^ 2 =
      (∑ i : Fin m, (x i - xbar) ^ 2) + (m : ℝ) * (xbar - θ 0) ^ 2 := by
    have hsplit : ∀ i : Fin m,
        (x i - θ 0) ^ 2 =
          (x i - xbar) ^ 2 + 2 * (xbar - θ 0) * (x i - xbar) + (xbar - θ 0) ^ 2 := by
      intro i; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean : (∑ i : Fin m, x i) - (m : ℝ) * xbar = 0 := by
      simp only [xbar, mul_div_cancel₀ _ hm0, sub_self]
    rw [hmean]
    ring
  rw [hsum_id]
  have hsq : 0 ≤ (m : ℝ) * (xbar - θ 0) ^ 2 := by positivity
  linarith

/-! ### Section 3.2: Discrete Fractional Fourier Transform & Quadrature Approximation -/

/-- Discrete Fractional Fourier Transform (DFRFT) of length $N$ with fractional step $\delta$:
$\mathrm{DFRFT}_N(g, \delta)(k) = \sum_{j=0}^{N-1} g_j \exp(-2\pi \mathrm{i} \delta j k)$. -/
def dfrft (N : ℕ) (δ : ℝ) (g : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ j : Fin N, g j * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑δ * (j : ℂ) * (k : ℂ))

theorem dfrft_def (N : ℕ) (δ : ℝ) (g : Fin N → ℂ) (k : Fin N) :
    dfrft N δ g k =
      ∑ j : Fin N, g j * Complex.exp (-2 * ↑Real.pi * Complex.I * ↑δ * (j : ℂ) * (k : ℂ)) := rfl

/-- Additivity of the discrete fractional Fourier transform in the input signal. -/
theorem dfrft_add (N : ℕ) (δ : ℝ) (g₁ g₂ : Fin N → ℂ) (k : Fin N) :
    dfrft N δ (fun j ↦ g₁ j + g₂ j) k = dfrft N δ g₁ k + dfrft N δ g₂ k := by
  simp only [dfrft_def, add_mul, Finset.sum_add_distrib]

/-- Complex scalar homogeneity of the discrete fractional Fourier transform. -/
theorem dfrft_smul (N : ℕ) (δ : ℝ) (c : ℂ) (g : Fin N → ℂ) (k : Fin N) :
    dfrft N δ (fun j ↦ c * g j) k = c * dfrft N δ g k := by
  simp only [dfrft_def, Finset.mul_sum, mul_assoc]

/-- Evaluation of the discrete fractional Fourier transform at $\delta = 0$. -/
theorem dfrft_zero_param (N : ℕ) (g : Fin N → ℂ) (k : Fin N) :
    dfrft N 0 g k = ∑ j : Fin N, g j := by
  simp [dfrft_def]

/-- Evaluation of the discrete fractional Fourier transform at frequency index $k = 0$. -/
theorem dfrft_zero_index (N : ℕ) [NeZero N] (δ : ℝ) (g : Fin N → ℂ) :
    dfrft N δ g 0 = ∑ j : Fin N, g j := by
  simp [dfrft_def]

/-- Complex conjugation identity for the discrete fractional Fourier transform. -/
theorem star_dfrft (N : ℕ) (δ : ℝ) (g : Fin N → ℂ) (k : Fin N) :
    star (dfrft N δ g k) = dfrft N (-δ) (fun j ↦ star (g j)) k := by
  simp only [dfrft_def, map_sum, map_mul, Complex.star_def, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  simp only [map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast,
    Complex.ofReal_neg]
  ring

/-- Exact reduction of `dfrft` at $\delta = 1 / N$ to Mathlib's discrete Fourier transform
`ZMod.dft`. -/
theorem dfrft_one_div_eq_dft (N : ℕ) [NeZero N] (g : Fin N → ℂ) (k : Fin N) :
    dfrft N (1 / (N : ℝ)) g k =
      ZMod.dft (fun z : ZMod N ↦ g ⟨z.val, ZMod.val_lt z⟩) (k.val : ZMod N) := by
  rw [dfrft_def, ZMod.dft_apply]
  refine Finset.sum_bij (fun (j : Fin N) _ ↦ (j.val : ZMod N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hv))
    (fun z _ ↦ ⟨⟨z.val, ZMod.val_lt z⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
    (fun j _ ↦ ?_)
  have hval : (⟨(j.val : ZMod N).val, ZMod.val_lt (j.val : ZMod N)⟩ : Fin N) = j :=
    Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  rw [hval, smul_eq_mul, mul_comm]
  congr 1
  have hchar : -((j.val : ZMod N) * (k.val : ZMod N)) =
      (((-((j.val * k.val : ℕ) : ℤ)) : ℤ) : ZMod N) := by
    push_cast
    ring
  rw [hchar, ZMod.stdAddChar_coe]
  congr 1
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  push_cast
  field_simp [hN0]

/-- Direct specialization of `dfrft_one_div_eq_dft` on `Fin (m + 1)` via `ZMod.finEquiv`. -/
theorem dfrft_succ_one_div_eq_dft (m : ℕ) (g : Fin (m + 1) → ℂ) (k : Fin (m + 1)) :
    dfrft (m + 1) (1 / ((m + 1 : ℕ) : ℝ)) g k =
      ZMod.dft (g ∘ (ZMod.finEquiv (m + 1)).symm) (ZMod.finEquiv (m + 1) k) := by
  rw [dfrft_one_div_eq_dft]
  have hg : (fun z : ZMod (m + 1) ↦ g ⟨z.val, ZMod.val_lt z⟩) =
      g ∘ (ZMod.finEquiv (m + 1)).symm := by
    ext z
    simp [ZMod.finEquiv]
    rfl
  have hk : (k.val : ZMod (m + 1)) = ZMod.finEquiv (m + 1) k := by
    simp only [ZMod.finEquiv]
    exact ZMod.natCast_zmod_val (n := m + 1) k
  rw [hg, hk]

/-- Bluestein quadratic chirp factor $w_\delta(m) = \exp(-\pi \mathrm{i} \delta m^2)$ for
$m \in \mathbb{Z}$. -/
def bluesteinChirp (δ : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (-↑Real.pi * Complex.I * ↑δ * (m : ℂ) ^ 2)

theorem bluesteinChirp_def (δ : ℝ) (m : ℤ) :
    bluesteinChirp δ m = Complex.exp (-↑Real.pi * Complex.I * ↑δ * (m : ℂ) ^ 2) := rfl

private lemma star_bluesteinChirp (δ : ℝ) (m : ℤ) :
    star (bluesteinChirp δ m) = Complex.exp (↑Real.pi * Complex.I * ↑δ * (m : ℂ) ^ 2) := by
  rw [bluesteinChirp_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

/-- Bluestein's chirp-$z$ convolution factorization of the discrete fractional Fourier transform,
using the algebraic identity $2jk = j^2 + k^2 - (k - j)^2$. -/
theorem dfrft_eq_bluestein (N : ℕ) (δ : ℝ) (g : Fin N → ℂ) (k : Fin N) :
    dfrft N δ g k =
      bluesteinChirp δ (k : ℤ) *
        ∑ j : Fin N, (g j * bluesteinChirp δ (j : ℤ)) *
          star (bluesteinChirp δ ((k : ℤ) - (j : ℤ))) := by
  rw [dfrft_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bluesteinChirp_def, bluesteinChirp_def, star_bluesteinChirp]
  have hexp :
      Complex.exp (-↑Real.pi * Complex.I * ↑δ * ((k : ℤ) : ℂ) ^ 2) *
        (Complex.exp (-↑Real.pi * Complex.I * ↑δ * ((j : ℤ) : ℂ) ^ 2) *
          Complex.exp (↑Real.pi * Complex.I * ↑δ * (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) ^ 2)) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑δ * (j : ℂ) * (k : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp]
  ring

/-- Spatial grid node $x_k = -B + k \frac{2B}{N}$ for the symmetric FRFT inversion grid on
$[-B, B]$. -/
def frftGridPoint (B : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  -B + (k : ℝ) * (2 * B / N)

theorem frftGridPoint_def (B : ℝ) (N : ℕ) (k : Fin N) :
    frftGridPoint B N k = -B + (k : ℝ) * (2 * B / N) := rfl

/-- Symmetric $N$-panel midpoint FRFT quadrature approximation to the Fourier inversion density
$(2\pi)^{-1} \mathrm{Re} \int_{-A}^A e^{-\mathrm{i}\xi x_k} \varphi(\xi)\,d\xi$ at
$x_k = -B + k \frac{2B}{N}$, expressed directly via `dfrft` with step
$\delta = \frac{(2A/N)(2B/N)}{2\pi}$. -/
def frftDensityGrid (φ : ℝ → ℂ) (A B : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  let Δξ : ℝ := 2 * A / N
  let Δx : ℝ := 2 * B / N
  let ξ₀ : ℝ := -A + Δξ / 2
  let xk : ℝ := frftGridPoint B N k
  (2 * Real.pi)⁻¹ * Δξ *
    (Complex.exp (-(↑ξ₀ * ↑xk * Complex.I)) *
      dfrft N (Δξ * Δx / (2 * Real.pi))
        (fun j : Fin N ↦ φ (-A + ((j : ℝ) + 1 / 2) * Δξ) *
          Complex.exp (↑B * (j : ℂ) * ↑Δξ * Complex.I)) k).re

theorem frftDensityGrid_def (φ : ℝ → ℂ) (A B : ℝ) (N : ℕ) (k : Fin N) :
    frftDensityGrid φ A B N k =
      let Δξ : ℝ := 2 * A / N
      let Δx : ℝ := 2 * B / N
      let ξ₀ : ℝ := -A + Δξ / 2
      let xk : ℝ := frftGridPoint B N k
      (2 * Real.pi)⁻¹ * Δξ *
        (Complex.exp (-(↑ξ₀ * ↑xk * Complex.I)) *
          dfrft N (Δξ * Δx / (2 * Real.pi))
            (fun j : Fin N ↦ φ (-A + ((j : ℝ) + 1 / 2) * Δξ) *
              Complex.exp (↑B * (j : ℂ) * ↑Δξ * Complex.I)) k).re := rfl

/-- Exact algebraic equivalence between `frftDensityGrid` and the $N$-panel composite midpoint
quadrature rule on $[-A, A]$. -/
theorem frftDensityGrid_eq_compositeMidpointSum (φ : ℝ → ℂ) (A B : ℝ) (N : ℕ) (k : Fin N) :
    frftDensityGrid φ A B N k =
      (2 * Real.pi)⁻¹ *
        Quadrature.compositeMidpointSum
          (fun ξ ↦ (Complex.exp (-(↑ξ * ↑(frftGridPoint B N k) * Complex.I)) * φ ξ).re)
          (-A) A N := by
  simp only [frftDensityGrid_def, dfrft_def, Quadrature.compositeMidpointSum_def]
  have hpi : (2 : ℂ) * ↑Real.pi ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsum :
      (Complex.exp (-(↑(-A + 2 * A / N / 2) * ↑(frftGridPoint B N k) * Complex.I)) *
        ∑ j : Fin N,
          (φ (-A + ((j : ℝ) + 1 / 2) * (2 * A / N)) *
            Complex.exp (↑B * (j : ℂ) * ↑(2 * A / N) * Complex.I)) *
          Complex.exp
            (-2 * ↑Real.pi * Complex.I * ↑(2 * A / N * (2 * B / N) / (2 * Real.pi)) *
              (j : ℂ) * (k : ℂ))).re =
      ∑ j ∈ Finset.range N,
        (Complex.exp (-(↑(-A + ((j : ℝ) + 1 / 2) * ((A - -A) / N)) *
          ↑(frftGridPoint B N k) * Complex.I)) *
          φ (-A + ((j : ℝ) + 1 / 2) * ((A - -A) / N))).re := by
    rw [Finset.mul_sum, Complex.re_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hmul :
        Complex.exp (-(↑(-A + 2 * A / N / 2) * ↑(frftGridPoint B N k) * Complex.I)) *
          ((φ (-A + ((j : ℝ) + 1 / 2) * (2 * A / N)) *
            Complex.exp (↑B * (j : ℂ) * ↑(2 * A / N) * Complex.I)) *
          Complex.exp
            (-2 * ↑Real.pi * Complex.I * ↑(2 * A / N * (2 * B / N) / (2 * Real.pi)) *
              (j : ℂ) * (k : ℂ))) =
        (Complex.exp (-(↑(-A + 2 * A / N / 2) * ↑(frftGridPoint B N k) * Complex.I)) *
          Complex.exp (↑B * (j : ℂ) * ↑(2 * A / N) * Complex.I) *
          Complex.exp
            (-2 * ↑Real.pi * Complex.I * ↑(2 * A / N * (2 * B / N) / (2 * Real.pi)) *
              (j : ℂ) * (k : ℂ))) *
          φ (-A + ((j : ℝ) + 1 / 2) * (2 * A / N)) := by
      ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add, show A - -A = 2 * A by ring]
    congr 2
    rw [frftGridPoint_def]
    push_cast
    field_simp [hpi]
    ring
  rw [hsum, show A - -A = 2 * A by ring, mul_assoc]

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (↑s * Complex.I))
      (Complex.exp (↑t * Complex.I) * Complex.I) t := fun t ↦ by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hb : ∀ t ∈ (Set.univ : Set ℝ), ‖Complex.exp (↑t * Complex.I) * Complex.I‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ ↦ (hd t).hasDerivWithinAt) hb
      convex_univ (Set.mem_univ b) (Set.mem_univ a)

private lemma tendsto_one_div_nat_succ :
    Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

private lemma tendsto_frftDensityGrid_seq {φ : ℝ → ℂ} (hφ : Continuous φ)
    {A : ℝ} (hA : 0 ≤ A) (B x : ℝ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {k : ℕ → ℕ} (hk : ∀ n, k n < N n)
    (hx : Tendsto (fun n ↦ frftGridPoint B (N n) ⟨k n, hk n⟩) atTop (nhds x)) :
    Tendsto (fun n ↦ frftDensityGrid φ A B (N n) ⟨k n, hk n⟩) atTop
      (nhds ((2 * Real.pi)⁻¹ *
        ∫ ξ in (-A)..A, (Complex.exp (-(↑ξ * ↑x * Complex.I)) * φ ξ).re)) := by
  have hAA : -A ≤ A := by linarith
  let F : ℝ → ℝ → ℝ := fun y ξ ↦ (Complex.exp (-(↑ξ * ↑y * Complex.I)) * φ ξ).re
  have hcont_F : Continuous (F x) := by
    unfold F
    fun_prop
  have hmid_tendsto :
      Tendsto (fun n ↦ Quadrature.compositeMidpointSum (F x) (-A) A (N n)) atTop
        (nhds (∫ ξ in (-A)..A, F x ξ)) :=
    (Quadrature.compositeMidpointSum_tendsto_integral hAA hcont_F.continuousOn).comp hN
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    hφ.norm.continuousOn
  have hM_nonneg : 0 ≤ M := (norm_nonneg (φ 0)).trans (by simpa using hM 0 ⟨by linarith, hA⟩)
  have hpert :
      Tendsto (fun n ↦
        Quadrature.compositeMidpointSum (F (frftGridPoint B (N n) ⟨k n, hk n⟩)) (-A) A (N n) -
          Quadrature.compositeMidpointSum (F x) (-A) A (N n)) atTop (nhds 0) := by
    have hlim :
        Tendsto (fun n ↦
          (A * M * |frftGridPoint B (N n) ⟨k n, hk n⟩ - x|) * (A - -A)) atTop (nhds 0) := by
      have habs : Tendsto (fun n ↦ |frftGridPoint B (N n) ⟨k n, hk n⟩ - x|) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hx)
      simpa using (habs.const_mul (A * M)).mul_const (A - -A)
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    refine Quadrature.abs_compositeMidpointSum_sub_le hAA fun ξ hξ ↦ ?_
    have hξ_abs : |ξ| ≤ A := abs_le.mpr hξ
    have hφ_le : ‖φ ξ‖ ≤ M := by simpa using hM ξ hξ
    have hre_le :
        |F (frftGridPoint B (N n) ⟨k n, hk n⟩) ξ - F x ξ| ≤
          ‖(Complex.exp (-(↑ξ * ↑(frftGridPoint B (N n) ⟨k n, hk n⟩) * Complex.I)) -
            Complex.exp (-(↑ξ * ↑x * Complex.I))) * φ ξ‖ := by
      simpa [F, sub_mul] using
        Complex.abs_re_le_norm
          ((Complex.exp (-(↑ξ * ↑(frftGridPoint B (N n) ⟨k n, hk n⟩) * Complex.I)) -
            Complex.exp (-(↑ξ * ↑x * Complex.I))) * φ ξ)
    refine hre_le.trans ?_
    rw [norm_mul]
    have hexp_le :
        ‖Complex.exp (-(↑ξ * ↑(frftGridPoint B (N n) ⟨k n, hk n⟩) * Complex.I)) -
          Complex.exp (-(↑ξ * ↑x * Complex.I))‖ ≤
        A * |frftGridPoint B (N n) ⟨k n, hk n⟩ - x| := by
      have hcast :
          ‖Complex.exp (-(↑ξ * ↑(frftGridPoint B (N n) ⟨k n, hk n⟩) * Complex.I)) -
            Complex.exp (-(↑ξ * ↑x * Complex.I))‖ =
          ‖Complex.exp (↑(-(ξ * frftGridPoint B (N n) ⟨k n, hk n⟩)) * Complex.I) -
            Complex.exp (↑(-(ξ * x)) * Complex.I)‖ := by
        congr 1
        refine congrArg₂ (· - ·) (congrArg Complex.exp ?_) (congrArg Complex.exp ?_) <;>
          (push_cast; ring)
      rw [hcast]
      refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
      rw [show -(ξ * frftGridPoint B (N n) ⟨k n, hk n⟩) - -(ξ * x) =
        -(ξ * (frftGridPoint B (N n) ⟨k n, hk n⟩ - x)) by ring, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right hξ_abs (abs_nonneg _)
    calc
      ‖Complex.exp (-(↑ξ * ↑(frftGridPoint B (N n) ⟨k n, hk n⟩) * Complex.I)) -
          Complex.exp (-(↑ξ * ↑x * Complex.I))‖ * ‖φ ξ‖
        ≤ (A * |frftGridPoint B (N n) ⟨k n, hk n⟩ - x|) * M :=
          mul_le_mul hexp_le hφ_le (norm_nonneg _) (mul_nonneg hA (abs_nonneg _))
      _ = A * M * |frftGridPoint B (N n) ⟨k n, hk n⟩ - x| := by ring
  have hsum_tendsto :
      Tendsto
        (fun n ↦
          Quadrature.compositeMidpointSum (F (frftGridPoint B (N n) ⟨k n, hk n⟩)) (-A) A (N n))
        atTop (nhds (∫ ξ in (-A)..A, F x ξ)) := by
    simpa using hpert.add hmid_tendsto
  have hgrid :
      (fun n ↦ frftDensityGrid φ A B (N n) ⟨k n, hk n⟩) =
        fun n ↦ (2 * Real.pi)⁻¹ *
          Quadrature.compositeMidpointSum (F (frftGridPoint B (N n) ⟨k n, hk n⟩)) (-A) A (N n) :=
    funext fun n ↦ frftDensityGrid_eq_compositeMidpointSum φ A B (N n) ⟨k n, hk n⟩
  rw [hgrid]
  exact hsum_tendsto.const_mul (2 * Real.pi)⁻¹

/-- Convergence of the FRFT quadrature density approximation as $N \to \infty$ along any
sequence of grid indices converging to $x \in \mathbb{R}$, for any continuous function $\varphi$
and $A \ge 0$. -/
theorem tendsto_frftDensityGrid_of_tendsto_gridPoint {φ : ℝ → ℂ} (hφ : Continuous φ)
    {A : ℝ} (hA : 0 ≤ A) (B x : ℝ) {k : ℕ → ℕ} (hk : ∀ N, k N < N)
    (hx : Tendsto (fun N ↦ frftGridPoint B N ⟨k N, hk N⟩) atTop (nhds x)) :
    Tendsto (fun N ↦ frftDensityGrid φ A B N ⟨k N, hk N⟩) atTop
      (nhds ((2 * Real.pi)⁻¹ *
        ∫ ξ in (-A)..A, (Complex.exp (-(↑ξ * ↑x * Complex.I)) * φ ξ).re)) :=
  tendsto_frftDensityGrid_seq hφ hA B x tendsto_id hk hx

/-- Existence of a sequence of spatial grid indices converging to any target point $x \in [-B, B]$
for $B > 0$. -/
theorem exists_gridIndex_tendsto {B x : ℝ} (hB : 0 < B) (hx : x ∈ Icc (-B) B) :
    ∃ k : ℕ → ℕ, ∃ hk : ∀ N, k N < N + 1,
      Tendsto (fun N ↦ frftGridPoint B (N + 1) ⟨k N, hk N⟩) atTop (nhds x) := by
  let u : ℝ := (x + B) / (2 * B)
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hx.1]) (by positivity)
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hx.2])
  let k : ℕ → ℕ := fun N ↦ min N ⌊u * ((N + 1 : ℕ) : ℝ)⌋₊
  have hk : ∀ N, k N < N + 1 := fun N ↦ Nat.lt_succ_of_le (min_le_left N _)
  refine ⟨k, hk, ?_⟩
  have hratio : Tendsto (fun N : ℕ ↦ (k N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds u) := by
    have hlow : ∀ N : ℕ, u - 1 / ((N + 1 : ℕ) : ℝ) ≤ (k N : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      intro N
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_pos]
      rcases le_total N ⌊u * ((N + 1 : ℕ) : ℝ)⌋₊ with hle | hge
      · have hkN : k N = N := min_eq_left hle
        rw [hkN]
        have huN : u * ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
          mul_le_of_le_one_left hN_pos.le hu1
        push_cast at huN ⊢
        linarith
      · have hkN : k N = ⌊u * ((N + 1 : ℕ) : ℝ)⌋₊ := min_eq_right hge
        rw [hkN]
        have hlt := Nat.lt_floor_add_one (u * ((N + 1 : ℕ) : ℝ))
        linarith
    have hhigh : ∀ N : ℕ, (k N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ u := by
      intro N
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      rw [div_le_iff₀ hN_pos]
      have hk_le : (k N : ℝ) ≤ (⌊u * ((N + 1 : ℕ) : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast min_le_right N _
      exact hk_le.trans (Nat.floor_le (mul_nonneg hu0 hN_pos.le))
    have ht_low : Tendsto (fun N : ℕ ↦ u - 1 / ((N + 1 : ℕ) : ℝ)) atTop (nhds u) := by
      simpa using tendsto_const_nhds.sub tendsto_one_div_nat_succ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds hlow hhigh
  have hpoint :
      (fun N ↦ frftGridPoint B (N + 1) ⟨k N, hk N⟩) =
        fun N : ℕ ↦ -B + ((k N : ℝ) / ((N + 1 : ℕ) : ℝ)) * (2 * B) := by
    ext N
    rw [frftGridPoint_def]
    dsimp only
    ring
  rw [hpoint]
  have hx_eq : -B + u * (2 * B) = x := by
    simp only [u]
    field_simp [(by positivity : 2 * B ≠ 0)]
    ring
  rw [← hx_eq]
  exact tendsto_const_nhds.add (hratio.mul_const (2 * B))

/-- Stage 2 convergence of the truncated Fourier inversion integral on $[-A, A]$ to
`MeasureTheory.Measure.charFunDensity` as $A \to \infty$ when `Integrable (charFun μ)`. -/
theorem tendsto_truncatedCharFunIntegral_atTop {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : Integrable (charFun μ)) (x : ℝ) :
    Tendsto
      (fun A : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ ξ in (-A)..A, (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re)
      atTop (nhds (μ.charFunDensity x)) := by
  have hint : Integrable (fun ξ : ℝ ↦ Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ) :=
    (Measure.integrable_cexp_mul_charFun_iff x).mpr hφ
  have hint_re : Integrable (fun ξ : ℝ ↦ (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re) :=
    Complex.reCLM.integrable_comp hint
  have hlim :
      Tendsto
        (fun A : ℝ ↦
          ∫ ξ in (-A)..A, (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re)
        atTop
        (nhds (∫ ξ : ℝ, (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re)) :=
    intervalIntegral_tendsto_integral hint_re tendsto_neg_atTop_atBot tendsto_id
  have hre : (∫ ξ : ℝ, Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re =
      ∫ ξ : ℝ, (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hint).symm
  rw [Measure.charFunDensity_def, hre]
  exact hlim.const_mul (2 * Real.pi)⁻¹

/-- Full two-stage convergence of the FRFT quadrature density approximation to
`MeasureTheory.Measure.charFunDensity μ x` for any finite measure $\mu$ with integrable
characteristic function, truncation schedule $A_M \to \infty$ ($A_M \ge 0$), spatial half-width
$B > 0$, and target point $x \in [-B, B]$. -/
theorem exists_frftDensityGrid_tendsto_charFunDensity {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hφ : Integrable (charFun μ)) {A : ℕ → ℝ} (hA_nonneg : ∀ M, 0 ≤ A M)
    (hA_lim : Tendsto A atTop atTop) {B x : ℝ} (hB : 0 < B) (hx : x ∈ Icc (-B) B) :
    ∃ N : ℕ → ℕ, ∃ k : ℕ → ℕ, ∃ hk : ∀ M, k M < N M,
      Tendsto (fun M ↦ frftGridPoint B (N M) ⟨k M, hk M⟩) atTop (nhds x) ∧
      Tendsto (fun M ↦ frftDensityGrid (charFun μ) (A M) B (N M) ⟨k M, hk M⟩) atTop
        (nhds (μ.charFunDensity x)) := by
  obtain ⟨k₀, hk₀, hgrid⟩ := exists_gridIndex_tendsto hB hx
  have hstage1 : ∀ M : ℕ,
      ∃ n : ℕ,
        |frftGridPoint B (n + 1) ⟨k₀ n, hk₀ n⟩ - x| < 1 / ((M + 1 : ℕ) : ℝ) ∧
        |frftDensityGrid (charFun μ) (A M) B (n + 1) ⟨k₀ n, hk₀ n⟩ -
          (2 * Real.pi)⁻¹ *
            ∫ ξ in (-(A M))..(A M), (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re| <
          1 / ((M + 1 : ℕ) : ℝ) := by
    intro M
    have hε : (0 : ℝ) < 1 / ((M + 1 : ℕ) : ℝ) := by positivity
    have ht1 : Tendsto (fun n ↦ frftGridPoint B (n + 1) ⟨k₀ n, hk₀ n⟩) atTop (nhds x) :=
      hgrid
    have ht2 :
        Tendsto (fun n ↦ frftDensityGrid (charFun μ) (A M) B (n + 1) ⟨k₀ n, hk₀ n⟩) atTop
          (nhds ((2 * Real.pi)⁻¹ *
            ∫ ξ in (-(A M))..(A M), (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re)) :=
      tendsto_frftDensityGrid_seq continuous_charFun (hA_nonneg M) B x
        (tendsto_add_atTop_nat 1) hk₀ ht1
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp ht1 (1 / ((M + 1 : ℕ) : ℝ)) hε
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp ht2 (1 / ((M + 1 : ℕ) : ℝ)) hε
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · simpa [Real.dist_eq] using hn₁ (max n₁ n₂) (le_max_left n₁ n₂)
    · simpa [Real.dist_eq] using hn₂ (max n₁ n₂) (le_max_right n₁ n₂)
  choose n_seq hn_grid hn_dens using hstage1
  refine ⟨fun M ↦ n_seq M + 1, fun M ↦ k₀ (n_seq M), fun M ↦ hk₀ (n_seq M), ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun M ↦ norm_nonneg _) (fun M ↦ ?_) tendsto_one_div_nat_succ
    simpa [Real.norm_eq_abs] using (hn_grid M).le
  · have hstage2 :
        Tendsto
          (fun M ↦ (2 * Real.pi)⁻¹ *
            ∫ ξ in (-(A M))..(A M), (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re)
          atTop (nhds (μ.charFunDensity x)) :=
      (tendsto_truncatedCharFunIntegral_atTop hφ x).comp hA_lim
    have hdiff :
        Tendsto
          (fun M ↦
            frftDensityGrid (charFun μ) (A M) B (n_seq M + 1) ⟨k₀ (n_seq M), hk₀ (n_seq M)⟩ -
              (2 * Real.pi)⁻¹ *
                ∫ ξ in (-(A M))..(A M), (Complex.exp (-(↑ξ * ↑x * Complex.I)) * charFun μ ξ).re)
          atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun M ↦ norm_nonneg _) (fun M ↦ ?_) tendsto_one_div_nat_succ
      simpa [Real.norm_eq_abs] using (hn_dens M).le
    simpa using hdiff.add hstage2

end Papers.arxiv_2205_00586
