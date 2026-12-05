module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2206_02908.PolyCTForward

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Statistical Data Fidelity, Kullback–Leibler Integrand, and Non-Convexity

This module formalizes in Lean with standard axioms the Poisson-Gaussian statistical derivation,
extended-real Kullback–Leibler divergence integrand, non-convexity Hessian analysis, and continuum
data-fidelity functional in Sections 2.2 and 2.3 of Georgios Papanikos and Benedikt Wirth, *"A
non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
material decomposition"* (`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.detectorGaussianDensity`,
  `Papers.arxiv_2206_02908.poissonCountPMF`,
  `Papers.arxiv_2206_02908.gibbsPriorDensity`,
  `Papers.arxiv_2206_02908.discreteMAPObjective`,
  `Papers.arxiv_2206_02908.neg_log_joint_likelihood_eq_discreteMAPObjective`,
  `Papers.arxiv_2206_02908.neg_log_posterior_eq_discreteMAPObjective`: discrete
  Poisson-Gaussian Bayesian MAP negative log-likelihood and log-posterior identities.
* `Papers.arxiv_2206_02908.klDivReal`, `Papers.arxiv_2206_02908.klDivReal_eq_zero_iff`,
  `Papers.arxiv_2206_02908.nonneg_and_le_exp_two_mul_add_toReal_klDivReal`,
  `Papers.arxiv_2206_02908.lowerSemicontinuous_klDivReal`: extended-real Kullback–Leibler
  integrand, positivity and definiteness, coercive $L^1$ bound, and joint lower semicontinuity.
* `Papers.arxiv_2206_02908.klAttenuationReal`,
  `Papers.arxiv_2206_02908.hessianMatrix_klAttenuationReal`,
  `Papers.arxiv_2206_02908.det_hessianMatrix_klAttenuationReal`,
  `Papers.arxiv_2206_02908.not_convexOn_klAttenuationReal`: $2 \times 2$ Hessian matrix,
  indefinite determinant, and non-convexity of $(y, s) \mapsto d_{\mathrm{KL}}(y, I_0(E) e^{-s})$.
* `Papers.arxiv_2206_02908.energyIntegralLp`, `Papers.arxiv_2206_02908.dataFidelity`:
  energy-integrated sinogram photon count and continuum Poisson-Gaussian data-fidelity functional.

## Source correspondence

* Section 2.2 ("Statistical modeling of the CT reconstruction problem"):
  * Discrete Bayesian MAP negative log-posterior (`detectorGaussianDensity`, `poissonCountPMF`,
    `gibbsPriorDensity`, `discreteMAPObjective`,
    `neg_log_joint_likelihood_eq_discreteMAPObjective`,
    `neg_log_posterior_eq_discreteMAPObjective`).
  * Kullback–Leibler integrand (`klDivReal`, `klDivReal_eq_zero_iff`,
    `nonneg_and_le_exp_two_mul_add_toReal_klDivReal`, `lowerSemicontinuous_klDivReal`) and
    continuum data fidelity (`energyIntegralLp`, `dataFidelity`).
* Section 2.3 ("Well-posedness analysis"):
  * Non-convexity Hessian witness (`klAttenuationReal`, `hessianMatrix_klAttenuationReal`,
    `det_hessianMatrix_klAttenuationReal`, `not_convexOn_klAttenuationReal`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2206_02908

/-! ### 1. Discrete Poisson-Gaussian Bayesian MAP Objective and KL Integrand -/

/-- Conditional Gaussian probability density
$\prod_j \frac{1}{\sqrt{2\pi A_j}\,\sigma} \exp(-\frac{(f_j - \sum_i y_{ij})^2}{2 A_j \sigma^2})$
of detector readouts $f_j$ given discrete photon counts $y_{ij}$ on detectors of area $A_j$. -/
def detectorGaussianDensity {I J : Type*} [Fintype I] [Fintype J]
    (A : J → ℝ) (σ : ℝ) (f : J → ℝ) (y : I → J → ℕ) : ℝ :=
  ∏ j : J, (1 / (Real.sqrt (2 * Real.pi * A j) * σ)) *
    Real.exp (-(f j - ∑ i : I, (y i j : ℝ)) ^ 2 / (2 * A j * σ ^ 2))

/-- Definitional unfolding of `detectorGaussianDensity`. -/
theorem detectorGaussianDensity_def {I J : Type*} [Fintype I] [Fintype J]
    (A : J → ℝ) (σ : ℝ) (f : J → ℝ) (y : I → J → ℕ) :
    detectorGaussianDensity A σ f y =
      ∏ j : J, (1 / (Real.sqrt (2 * Real.pi * A j) * σ)) *
        Real.exp (-(f j - ∑ i : I, (y i j : ℝ)) ^ 2 / (2 * A j * σ ^ 2)) := by
  rfl

/-- Joint Poisson probability mass function
$\prod_{i, j} \bar{y}_{ij}^{y_{ij}} e^{-\bar{y}_{ij}} / (y_{ij}!)$ of discrete photon counts
$y_{ij}$ given expected photon counts $\bar{y}_{ij}$. -/
def poissonCountPMF {I J : Type*} [Fintype I] [Fintype J]
    (y : I → J → ℕ) (yBar : I → J → ℝ) : ℝ :=
  ∏ i : I, ∏ j : J, (yBar i j ^ y i j * Real.exp (-yBar i j)) / (Nat.factorial (y i j) : ℝ)

/-- Definitional unfolding of `poissonCountPMF`. -/
theorem poissonCountPMF_def {I J : Type*} [Fintype I] [Fintype J]
    (y : I → J → ℕ) (yBar : I → J → ℝ) :
    poissonCountPMF y yBar =
      ∏ i : I, ∏ j : J, (yBar i j ^ y i j * Real.exp (-yBar i j)) /
        (Nat.factorial (y i j) : ℝ) := by
  rfl

/-- Gibbs prior density $Z^{-1} \exp(-R)$ with partition constant $Z$ and regularizer value $R$. -/
def gibbsPriorDensity (Z R : ℝ) : ℝ :=
  (1 / Z) * Real.exp (-R)

/-- Definitional unfolding of `gibbsPriorDensity`. -/
theorem gibbsPriorDensity_def (Z R : ℝ) :
    gibbsPriorDensity Z R = (1 / Z) * Real.exp (-R) := by
  rfl

/-- Discrete Bayesian MAP objective
$\sum_j \frac{(f_j - \sum_i y_{ij})^2}{2 A_j \sigma^2} +
\sum_{i, j} (\ln(y_{ij}!) + \bar{y}_{ij} - y_{ij} \ln \bar{y}_{ij}) + R$. -/
def discreteMAPObjective {I J : Type*} [Fintype I] [Fintype J]
    (A : J → ℝ) (σ : ℝ) (f : J → ℝ) (y : I → J → ℕ) (yBar : I → J → ℝ) (R : ℝ) : ℝ :=
  (∑ j : J, (f j - ∑ i : I, (y i j : ℝ)) ^ 2 / (2 * A j * σ ^ 2)) +
    (∑ i : I, ∑ j : J,
      (Real.log (Nat.factorial (y i j) : ℝ) + yBar i j - (y i j : ℝ) * Real.log (yBar i j))) +
    R

/-- Definitional unfolding of `discreteMAPObjective`. -/
theorem discreteMAPObjective_def {I J : Type*} [Fintype I] [Fintype J]
    (A : J → ℝ) (σ : ℝ) (f : J → ℝ) (y : I → J → ℕ) (yBar : I → J → ℝ) (R : ℝ) :
    discreteMAPObjective A σ f y yBar R =
      (∑ j : J, (f j - ∑ i : I, (y i j : ℝ)) ^ 2 / (2 * A j * σ ^ 2)) +
        (∑ i : I, ∑ j : J,
          (Real.log (Nat.factorial (y i j) : ℝ) + yBar i j -
            (y i j : ℝ) * Real.log (yBar i j))) + R := by
  rfl

/-- Exact discrete Poisson-Gaussian negative log-likelihood identity: for positive detector areas
$A_j > 0$, noise standard deviation $\sigma > 0$, expected photon counts $\bar{y}_{ij} > 0$, and
prior normalization $Z > 0$, $-\ln(\pi_{\mathrm{Gauss}} \cdot \pi_{\mathrm{Pois}} \cdot
\pi_{\mathrm{prior}})$ equals `discreteMAPObjective` plus the $(y, \bar{y}, R)$-independent
additive constant $\sum_j \ln(\sqrt{2\pi A_j}\,\sigma) + \ln Z$. -/
theorem neg_log_joint_likelihood_eq_discreteMAPObjective {I J : Type*} [Fintype I] [Fintype J]
    {A : J → ℝ} (hA : ∀ j, 0 < A j) {σ : ℝ} (hσ : 0 < σ)
    (f : J → ℝ) (y : I → J → ℕ) {yBar : I → J → ℝ} (hyBar : ∀ i j, 0 < yBar i j)
    {Z : ℝ} (hZ : 0 < Z) (R : ℝ) :
    -Real.log (detectorGaussianDensity A σ f y * poissonCountPMF y yBar *
        gibbsPriorDensity Z R) =
      discreteMAPObjective A σ f y yBar R +
        ((∑ j : J, Real.log (Real.sqrt (2 * Real.pi * A j) * σ)) + Real.log Z) := by
  have hg_fac_pos : ∀ j : J, 0 < (1 / (Real.sqrt (2 * Real.pi * A j) * σ)) *
      Real.exp (-(f j - ∑ i : I, (y i j : ℝ)) ^ 2 / (2 * A j * σ ^ 2)) := fun j ↦ by
    have hsqrt : 0 < Real.sqrt (2 * Real.pi * A j) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) (hA j))
    exact mul_pos (one_div_pos.mpr (mul_pos hsqrt hσ)) (Real.exp_pos _)
  have hg_pos : 0 < detectorGaussianDensity A σ f y :=
    Finset.prod_pos fun j _ ↦ hg_fac_pos j
  have hp_fac_pos : ∀ i : I, ∀ j : J,
      0 < (yBar i j ^ y i j * Real.exp (-yBar i j)) / (Nat.factorial (y i j) : ℝ) :=
    fun i j ↦ div_pos (mul_pos (pow_pos (hyBar i j) _) (Real.exp_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hp_pos : 0 < poissonCountPMF y yBar :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ hp_fac_pos i j
  have hpr_pos : 0 < gibbsPriorDensity Z R :=
    mul_pos (one_div_pos.mpr hZ) (Real.exp_pos _)
  rw [Real.log_mul (mul_pos hg_pos hp_pos).ne' hpr_pos.ne',
    Real.log_mul hg_pos.ne' hp_pos.ne']
  have hlog_g : Real.log (detectorGaussianDensity A σ f y) =
      ∑ j : J, (-Real.log (Real.sqrt (2 * Real.pi * A j) * σ) -
        (f j - ∑ i : I, (y i j : ℝ)) ^ 2 / (2 * A j * σ ^ 2)) := by
    rw [detectorGaussianDensity_def, Real.log_prod fun j _ ↦ (hg_fac_pos j).ne']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsqrt : 0 < Real.sqrt (2 * Real.pi * A j) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) (hA j))
    rw [Real.log_mul (one_div_pos.mpr (mul_pos hsqrt hσ)).ne' (Real.exp_ne_zero _),
      one_div, Real.log_inv, Real.log_exp, neg_div]
    ring
  have hlog_p : Real.log (poissonCountPMF y yBar) =
      ∑ i : I, ∑ j : J, ((y i j : ℝ) * Real.log (yBar i j) - yBar i j -
        Real.log (Nat.factorial (y i j) : ℝ)) := by
    rw [poissonCountPMF_def,
      Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦ hp_fac_pos i j).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_prod fun j _ ↦ (hp_fac_pos i j).ne']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnum : (yBar i j ^ y i j * Real.exp (-yBar i j)) ≠ 0 :=
      (mul_pos (pow_pos (hyBar i j) _) (Real.exp_pos _)).ne'
    have hden : (Nat.factorial (y i j) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    rw [Real.log_div hnum hden,
      Real.log_mul (pow_pos (hyBar i j) _).ne' (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp]
    ring
  have hlog_pr : Real.log (gibbsPriorDensity Z R) = -Real.log Z - R := by
    rw [gibbsPriorDensity_def, Real.log_mul (one_div_pos.mpr hZ).ne' (Real.exp_ne_zero _),
      one_div, Real.log_inv, Real.log_exp]
    ring
  rw [hlog_g, hlog_p, hlog_pr, discreteMAPObjective_def]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- Bayes posterior negative log-density identity including the marginal measurement density
$\pi_f > 0$: $-\ln((\pi_{\mathrm{Gauss}} \cdot \pi_{\mathrm{Pois}} \cdot \pi_{\mathrm{prior}}) /
\pi_f)$ equals `discreteMAPObjective` plus the $(y, \bar{y}, R)$-independent constant
$\sum_j \ln(\sqrt{2\pi A_j}\,\sigma) + \ln Z + \ln \pi_f$. -/
theorem neg_log_posterior_eq_discreteMAPObjective {I J : Type*} [Fintype I] [Fintype J]
    {A : J → ℝ} (hA : ∀ j, 0 < A j) {σ : ℝ} (hσ : 0 < σ)
    (f : J → ℝ) (y : I → J → ℕ) {yBar : I → J → ℝ} (hyBar : ∀ i j, 0 < yBar i j)
    {Z : ℝ} (hZ : 0 < Z) (R : ℝ) {piF : ℝ} (hpiF : 0 < piF) :
    -Real.log ((detectorGaussianDensity A σ f y * poissonCountPMF y yBar *
        gibbsPriorDensity Z R) / piF) =
      discreteMAPObjective A σ f y yBar R +
        ((∑ j : J, Real.log (Real.sqrt (2 * Real.pi * A j) * σ)) +
          Real.log Z + Real.log piF) := by
  have hg_pos : 0 < detectorGaussianDensity A σ f y := Finset.prod_pos fun j _ ↦
    mul_pos (one_div_pos.mpr (mul_pos
      (Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two Real.pi_pos) (hA j))) hσ)) (Real.exp_pos _)
  have hp_pos : 0 < poissonCountPMF y yBar := Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j _ ↦ div_pos (mul_pos (pow_pos (hyBar i j) _) (Real.exp_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hpr_pos : 0 < gibbsPriorDensity Z R := mul_pos (one_div_pos.mpr hZ) (Real.exp_pos _)
  rw [Real.log_div (mul_pos (mul_pos hg_pos hp_pos) hpr_pos).ne' hpiF.ne', neg_sub,
    sub_eq_neg_add, neg_log_joint_likelihood_eq_discreteMAPObjective hA hσ f y hyBar hZ R]
  ring

/-- Extended-real Kullback–Leibler divergence integrand
$d_{\mathrm{KL}}(z, \bar{z}) \in [0, \infty]$ with the conventions $0 \ln 0 = 0$, $0 / 0 = 1$,
and $1 / 0 = \infty$. -/
def klDivReal (z zBar : ℝ) : ℝ≥0∞ :=
  if z < 0 ∨ zBar < 0 then ⊤
  else if z = 0 then ENNReal.ofReal zBar
  else if zBar = 0 then ⊤
  else ENNReal.ofReal (z * Real.log (z / zBar) - z + zBar)

/-- Definitional unfolding of `klDivReal`. -/
theorem klDivReal_def (z zBar : ℝ) :
    klDivReal z zBar =
      if z < 0 ∨ zBar < 0 then ⊤
      else if z = 0 then ENNReal.ofReal zBar
      else if zBar = 0 then ⊤
      else ENNReal.ofReal (z * Real.log (z / zBar) - z + zBar) := by
  rfl

@[simp]
theorem klDivReal_zero_zero : klDivReal 0 0 = 0 := by
  simp [klDivReal]

theorem klDivReal_of_neg_left {z : ℝ} (hz : z < 0) (zBar : ℝ) : klDivReal z zBar = ⊤ := by
  simp [klDivReal, hz]

theorem klDivReal_of_neg_right (z : ℝ) {zBar : ℝ} (hzBar : zBar < 0) :
    klDivReal z zBar = ⊤ := by
  simp [klDivReal, hzBar]

theorem klDivReal_zero_left {zBar : ℝ} (hzBar : 0 ≤ zBar) :
    klDivReal 0 zBar = ENNReal.ofReal zBar := by
  rw [klDivReal_def, ite_eq_right (by push Not; exact ⟨le_rfl, hzBar⟩), ite_eq_left rfl]

theorem klDivReal_zero_right_of_pos {z : ℝ} (hz : 0 < z) : klDivReal z 0 = ⊤ := by
  rw [klDivReal_def, ite_eq_right (by push Not; exact ⟨hz.le, le_rfl⟩), ite_eq_right hz.ne',
    ite_eq_left rfl]

theorem klDivReal_of_pos {z zBar : ℝ} (hz : 0 < z) (hzBar : 0 < zBar) :
    klDivReal z zBar = ENNReal.ofReal (z * Real.log (z / zBar) - z + zBar) := by
  rw [klDivReal_def, ite_eq_right (by push Not; exact ⟨hz.le, hzBar.le⟩), ite_eq_right hz.ne',
    ite_eq_right hzBar.ne']

private lemma klExpr_eq_mul_klFun {z zBar : ℝ} (hzBar : zBar ≠ 0) :
    z * Real.log (z / zBar) - z + zBar = zBar * InformationTheory.klFun (z / zBar) := by
  rw [InformationTheory.klFun_apply]
  field_simp [hzBar]
  ring

/-- For $z \ge 0$ and $\bar{z} > 0$, `klDivReal z zBar` equals
`ENNReal.ofReal (z * Real.log (z / zBar) - z + zBar)` (including at $z = 0$). -/
theorem klDivReal_of_nonneg_of_pos {z zBar : ℝ} (hz : 0 ≤ z) (hzBar : 0 < zBar) :
    klDivReal z zBar = ENNReal.ofReal (z * Real.log (z / zBar) - z + zBar) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp [klDivReal_zero_left hzBar.le]
  · exact klDivReal_of_pos hz_pos hzBar

/-- Nonnegativity of the real Kullback–Leibler expression $z \ln(z / \bar{z}) - z + \bar{z}$ for
$z \ge 0$ and $\bar{z} > 0$. -/
theorem klDivReal_real_nonneg {z zBar : ℝ} (hz : 0 ≤ z) (hzBar : 0 < zBar) :
    0 ≤ z * Real.log (z / zBar) - z + zBar := by
  rw [klExpr_eq_mul_klFun hzBar.ne']
  exact mul_nonneg hzBar.le (InformationTheory.klFun_nonneg (div_nonneg hz hzBar.le))

/-- Characterization of finiteness for `klDivReal`: `klDivReal z zBar ≠ ⊤` if and only if
$z \ge 0$, $\bar{z} \ge 0$, and $\bar{z} = 0 \implies z = 0$. -/
theorem klDivReal_ne_top_iff {z zBar : ℝ} :
    klDivReal z zBar ≠ ⊤ ↔ 0 ≤ z ∧ 0 ≤ zBar ∧ (zBar = 0 → z = 0) := by
  rw [klDivReal_def]
  split_ifs with hneg hz0 hzb0
  · simp only [ne_eq, not_true_eq_false, false_iff]
    rcases hneg with h1 | h2 <;> intro h <;> linarith [h.1, h.2.1]
  · push Not at hneg
    simp [hz0, hneg.2]
  · push Not at hneg
    simp [hz0, hzb0]
  · push Not at hneg
    simp [hneg.1, hneg.2, hzb0]

/-- Definiteness of `klDivReal`: $d_{\mathrm{KL}}(z, \bar{z}) = 0$ if and only if $z \ge 0$ and
$z = \bar{z}$. -/
theorem klDivReal_eq_zero_iff {z zBar : ℝ} :
    klDivReal z zBar = 0 ↔ 0 ≤ z ∧ z = zBar := by
  constructor
  · intro h0
    have hfin : klDivReal z zBar ≠ ⊤ := by rw [h0]; exact ENNReal.zero_ne_top
    obtain ⟨hz, hzb, himp⟩ := klDivReal_ne_top_iff.mp hfin
    refine ⟨hz, ?_⟩
    rcases eq_or_lt_of_le hzb with rfl | hzb_pos
    · exact himp rfl
    · rw [klDivReal_of_nonneg_of_pos hz hzb_pos, ENNReal.ofReal_eq_zero] at h0
      have hle0 : zBar * InformationTheory.klFun (z / zBar) ≤ 0 := by
        rwa [← klExpr_eq_mul_klFun hzb_pos.ne']
      have hge0 : 0 ≤ zBar * InformationTheory.klFun (z / zBar) :=
        mul_nonneg hzb_pos.le (InformationTheory.klFun_nonneg (div_nonneg hz hzb_pos.le))
      have hmul0 : zBar * InformationTheory.klFun (z / zBar) = 0 := le_antisymm hle0 hge0
      have hkl0 : InformationTheory.klFun (z / zBar) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hzb_pos.ne'
      have hdiv1 : z / zBar = 1 :=
        (InformationTheory.klFun_eq_zero_iff (div_nonneg hz hzb_pos.le)).mp hkl0
      exact (div_eq_one_iff_eq hzb_pos.ne').mp hdiv1
  · rintro ⟨hz, rfl⟩
    rcases eq_or_lt_of_le hz with rfl | hz_pos
    · exact klDivReal_zero_zero
    · rw [klDivReal_of_pos hz_pos hz_pos, div_self hz_pos.ne', Real.log_one, mul_zero,
        zero_sub, neg_add_cancel, ENNReal.ofReal_zero]

/-- Coercive $L^1$ bound for `klDivReal`: whenever `klDivReal z zBar ≠ ⊤`, both arguments are
nonnegative and $z \le e^2 \bar{z} + (d_{\mathrm{KL}}(z, \bar{z})).\mathrm{toReal}$. -/
theorem nonneg_and_le_exp_two_mul_add_toReal_klDivReal {z zBar : ℝ}
    (hfin : klDivReal z zBar ≠ ⊤) :
    0 ≤ z ∧ 0 ≤ zBar ∧ z ≤ Real.exp 2 * zBar + (klDivReal z zBar).toReal := by
  obtain ⟨hz, hzb, himp⟩ := klDivReal_ne_top_iff.mp hfin
  refine ⟨hz, hzb, ?_⟩
  by_cases hle : z ≤ Real.exp 2 * zBar
  · exact hle.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  · push Not at hle
    have hz_pos : 0 < z := (mul_nonneg (Real.exp_pos 2).le hzb).trans_lt hle
    have hzb_pos : 0 < zBar :=
      lt_of_le_of_ne hzb (fun h0 ↦ hz_pos.ne' (himp h0.symm))
    have hdiv_gt : Real.exp 2 < z / zBar := (lt_div_iff₀ hzb_pos).mpr hle
    have hlog_ge : 2 ≤ Real.log (z / zBar) := by
      have h := Real.log_le_log (Real.exp_pos 2) hdiv_gt.le
      rwa [Real.log_exp] at h
    rw [klDivReal_of_pos hz_pos hzb_pos,
      ENNReal.toReal_ofReal (klDivReal_real_nonneg hz hzb_pos)]
    have hexp_nn : 0 ≤ Real.exp 2 * zBar := mul_nonneg (Real.exp_pos 2).le hzb
    nlinarith

/-- Joint lower semicontinuity of $(z, \bar{z}) \mapsto d_{\mathrm{KL}}(z, \bar{z})$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem lowerSemicontinuous_klDivReal :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ klDivReal p.1 p.2) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [Metric.isOpen_iff]
  rintro ⟨z, zBar⟩ hy
  change y < klDivReal z zBar at hy
  by_cases hneg : z < 0 ∨ zBar < 0
  · rcases hneg with hz | hzb
    · refine ⟨-z, neg_pos.mpr hz, fun q hq ↦ ?_⟩
      have hq1 : q.1 < 0 := by
        have hd : |q.1 - z| < -z := ( norm_fst_le (q - (z, zBar)) ).trans_lt hq
        linarith [(abs_lt.mp hd).2]
      change y < klDivReal q.1 q.2
      rw [klDivReal_of_neg_left hq1]
      exact hy.trans_le le_top
    · refine ⟨-zBar, neg_pos.mpr hzb, fun q hq ↦ ?_⟩
      have hq2 : q.2 < 0 := by
        have hd : |q.2 - zBar| < -zBar := (norm_snd_le (q - (z, zBar))).trans_lt hq
        linarith [(abs_lt.mp hd).2]
      change y < klDivReal q.1 q.2
      rw [klDivReal_of_neg_right _ hq2]
      exact hy.trans_le le_top
  · push Not at hneg
    rcases hneg with ⟨hz, hzb⟩
    rcases eq_or_lt_of_le hzb with rfl | hzb_pos
    · rcases eq_or_lt_of_le hz with rfl | hz_pos
      · rw [klDivReal_zero_zero] at hy
        exact False.elim (not_lt_zero hy)
      · have hy_top : y ≠ ⊤ := hy.ne_top
        let M : ℝ := y.toReal + 1
        have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
        let K : ℝ := Real.exp (1 + 2 * M / z)
        have hK_pos : 0 < K := Real.exp_pos _
        let δ : ℝ := min (z / 2) ((z / 2) / K)
        have hδ_pos : 0 < δ := lt_min (half_pos hz_pos) (div_pos (half_pos hz_pos) hK_pos)
        refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
        have hq1_dist : |q.1 - z| < z / 2 :=
          (norm_fst_le (q - (z, 0))).trans_lt (hq.trans_le (min_le_left _ _))
        have hq2_dist : |q.2 - 0| < (z / 2) / K :=
          (norm_snd_le (q - (z, 0))).trans_lt (hq.trans_le (min_le_right _ _))
        have hq1_gt : z / 2 < q.1 := by linarith [(abs_lt.mp hq1_dist).1]
        have hq1_pos : 0 < q.1 := (half_pos hz_pos).trans hq1_gt
        change y < klDivReal q.1 q.2
        rcases lt_trichotomy q.2 0 with hq2_neg | hq2_zero | hq2_pos
        · rw [klDivReal_of_neg_right _ hq2_neg]
          exact hy.trans_le le_top
        · rw [hq2_zero, klDivReal_zero_right_of_pos hq1_pos]
          exact hy.trans_le le_top
        · rw [klDivReal_of_pos hq1_pos hq2_pos]
          have hq2_lt : q.2 < (z / 2) / K := by
            simpa [sub_zero, abs_of_pos hq2_pos] using hq2_dist
          have hK_lt : K < q.1 / q.2 := by
            have h1 : K * q.2 < z / 2 := by
              have hmul := mul_lt_mul_of_pos_left hq2_lt hK_pos
              rwa [mul_div_cancel₀ _ hK_pos.ne'] at hmul
            exact (lt_div_iff₀ hq2_pos).mpr (h1.trans hq1_gt)
          have hlog_gt : 1 + 2 * M / z < Real.log (q.1 / q.2) := by
            have h := Real.log_lt_log hK_pos hK_lt
            rwa [Real.log_exp] at h
          have hval_gt : M < q.1 * Real.log (q.1 / q.2) - q.1 + q.2 := by
            have hsub_gt : 2 * M / z < Real.log (q.1 / q.2) - 1 := by linarith
            have hprod_gt : (z / 2) * (2 * M / z) < q.1 * (Real.log (q.1 / q.2) - 1) :=
              mul_lt_mul'' hq1_gt hsub_gt (half_pos hz_pos).le (by positivity)
            have hsimp : (z / 2) * (2 * M / z) = M := by field_simp [hz_pos.ne']
            linarith
          calc
            y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy_top).symm
            _ < ENNReal.ofReal M :=
                (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by dsimp [M]; linarith)
            _ ≤ ENNReal.ofReal (q.1 * Real.log (q.1 / q.2) - q.1 + q.2) :=
                ENNReal.ofReal_le_ofReal hval_gt.le
    · let g : ℝ × ℝ → ℝ≥0∞ := fun q ↦
        ENNReal.ofReal (q.2 * InformationTheory.klFun (q.1 / q.2))
      have hg_cont : ContinuousAt g (z, zBar) := by
        have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 / q.2) (z, zBar) :=
          continuousAt_fst.div continuousAt_snd hzb_pos.ne'
        have hkl : ContinuousAt (fun q : ℝ × ℝ ↦ InformationTheory.klFun (q.1 / q.2)) (z, zBar) :=
          InformationTheory.continuous_klFun.continuousAt.comp hdiv
        exact ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_snd.mul hkl)
      have hgz : g (z, zBar) = klDivReal z zBar := by
        rw [klDivReal_of_nonneg_of_pos hz hzb_pos, klExpr_eq_mul_klFun hzb_pos.ne']
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (z, zBar), y < g q :=
        hg_cont.eventually (isOpen_Ioi.mem_nhds (by rw [hgz]; exact hy))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
      refine ⟨min δ₁ (zBar / 2), lt_min hδ₁_pos (half_pos hzb_pos), fun q hq ↦ ?_⟩
      have hq_g : y < g q := hδ₁ (hq.trans_le (min_le_left _ _))
      have hq2_dist : |q.2 - zBar| < zBar / 2 :=
        (norm_snd_le (q - (z, zBar))).trans_lt (hq.trans_le (min_le_right _ _))
      have hq2_pos : 0 < q.2 := by linarith [(abs_lt.mp hq2_dist).1]
      change y < klDivReal q.1 q.2
      by_cases hq1 : q.1 < 0
      · rw [klDivReal_of_neg_left hq1]
        exact hq_g.trans_le le_top
      · push Not at hq1
        rw [klDivReal_of_nonneg_of_pos hq1 hq2_pos, klExpr_eq_mul_klFun hq2_pos.ne']
        exact hq_g

/-- Joint measurability of `klDivReal` on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_klDivReal : Measurable (fun p : ℝ × ℝ ↦ klDivReal p.1 p.2) :=
  lowerSemicontinuous_klDivReal.measurable

/-- Smooth composition $(y, s) \mapsto d_{\mathrm{KL}}(y, I_0(E) \exp(-s)) =
y \ln(y / (I_0(E) \exp(-s))) - y + I_0(E) \exp(-s)$ on $(0, \infty) \times \mathbb{R}$. -/
def klAttenuationReal (I₀E : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * Real.log (p.1 / (I₀E * Real.exp (-p.2))) - p.1 + I₀E * Real.exp (-p.2)

/-- Definitional unfolding of `klAttenuationReal`. -/
theorem klAttenuationReal_def (I₀E : ℝ) (p : ℝ × ℝ) :
    klAttenuationReal I₀E p =
      p.1 * Real.log (p.1 / (I₀E * Real.exp (-p.2))) - p.1 + I₀E * Real.exp (-p.2) := by
  rfl

private lemma hasFDerivAt_log_fst {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.1) (p.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have hd_fst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  exact (Real.hasDerivAt_log hp.ne').comp_hasFDerivAt p hd_fst

private lemma hasFDerivAt_exp_neg_snd (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp (-q.2))
      (Real.exp (-p.2) • (-ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hd_snd : HasFDerivAt (fun q : ℝ × ℝ ↦ -q.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fun_neg
  have hexp : HasDerivAt Real.exp (Real.exp ((fun q : ℝ × ℝ ↦ -q.2) p))
      ((fun q : ℝ × ℝ ↦ -q.2) p) :=
    Real.hasDerivAt_exp _
  exact hexp.comp_hasFDerivAt p hd_snd

private lemma hasFDerivAt_klAttenuationReal {I₀E : ℝ} (hI₀ : 0 < I₀E)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt (klAttenuationReal I₀E)
      ((Real.log p.1 - Real.log I₀E + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 - I₀E * Real.exp (-p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let φ : ℝ × ℝ → ℝ := fun q ↦
    q.1 * (Real.log q.1 - Real.log I₀E + q.2) - q.1 + I₀E * Real.exp (-q.2)
  have heq : klAttenuationReal I₀E =ᶠ[𝓝 p] φ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    have hq_pos : 0 < q.1 := hq
    rw [klAttenuationReal_def, Real.log_div hq_pos.ne' (mul_pos hI₀ (Real.exp_pos _)).ne',
      Real.log_mul hI₀.ne' (Real.exp_ne_zero _), Real.log_exp]
    dsimp only [φ]
    ring
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_fst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hd_snd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hd_inner : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log q.1 - Real.log I₀E + q.2)
      (p.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hasFDerivAt_log_fst hp).sub_const (Real.log I₀E)).fun_add hd_snd
  have hd_prod : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (Real.log q.1 - Real.log I₀E + q.2))
      (p.1 • (p.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (Real.log p.1 - Real.log I₀E + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hd_fst.fun_mul hd_inner
  have hd_exp : HasFDerivAt (fun q : ℝ × ℝ ↦ I₀E * Real.exp (-q.2))
      ((-I₀E * Real.exp (-p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (hasFDerivAt_exp_neg_snd p).const_mul I₀E using 1
    exact ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp; ring
  convert (hd_prod.fun_sub hd_fst).fun_add hd_exp using 1
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [add_apply, _root_.sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hp.ne']
  ring

/-- The $2 \times 2$ Hessian matrix of $(y, s) \mapsto d_{\mathrm{KL}}(y, I_0(E) \exp(-s))$ at
$(y, s) \in (0, \infty) \times \mathbb{R}$ in the standard basis of $\mathbb{R}^2$ is
$\begin{pmatrix} 1/y & 1 \\ 1 & I_0(E) \exp(-s) \end{pmatrix}$. -/
theorem hessianMatrix_klAttenuationReal {I₀E y : ℝ} (hI₀ : 0 < I₀E) (hy : 0 < y) (s : ℝ) :
    Matrix.of (fun i j : Fin 2 ↦
      fderiv ℝ (fderiv ℝ (klAttenuationReal I₀E)) (y, s)
        (![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] i)
        (![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] j)) =
      Matrix.of ![![1 / y, 1], ![1, I₀E * Real.exp (-s)]] := by
  let L₁ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    (Real.log p.1 - Real.log I₀E + p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (p.1 - I₀E * Real.exp (-p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfderiv_eq : fderiv ℝ (klAttenuationReal I₀E) =ᶠ[𝓝 (y, s)] L₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hy] with p hp
    exact (hasFDerivAt_klAttenuationReal hI₀ hp).fderiv
  have hd_fst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (y, s) :=
    hasFDerivAt_fst
  have hd_snd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (y, s) :=
    hasFDerivAt_snd
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.log p.1 - Real.log I₀E + p.2)
      (y⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (y, s) :=
    ((hasFDerivAt_log_fst (p := (y, s)) hy).sub_const (Real.log I₀E)).fun_add hd_snd
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 - I₀E * Real.exp (-p.2))
      (ContinuousLinearMap.fst ℝ ℝ ℝ +
        (I₀E * Real.exp (-s)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, s) := by
    have hexp : HasFDerivAt (fun p : ℝ × ℝ ↦ I₀E * Real.exp (-p.2))
        ((-I₀E * Real.exp (-s)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (y, s) := by
      convert (hasFDerivAt_exp_neg_snd (y, s)).const_mul I₀E using 1
      exact ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp; ring
    convert hd_fst.fun_sub hexp using 1
    exact ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp
  have hdL₁ : HasFDerivAt L₁
      ((y⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ +
          (I₀E * Real.exp (-s)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (y, s) :=
    (hd1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
      (hd2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hfderiv2 : fderiv ℝ (fderiv ℝ (klAttenuationReal I₀E)) (y, s) =
      (y⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ +
          (I₀E * Real.exp (-s)) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [hfderiv_eq.fderiv_eq]
    exact hdL₁.fderiv
  ext i j
  rw [hfderiv2]
  fin_cases i <;> fin_cases j <;> simp [one_div]

/-- The determinant of the $2 \times 2$ Hessian of `klAttenuationReal` equals
$(I_0(E) \exp(-s)) / y - 1$, which is strictly negative whenever $y > I_0(E) \exp(-s)$ (for
instance for large $y$ or large $s$). -/
theorem det_hessianMatrix_klAttenuationReal (I₀E y s : ℝ) :
    (Matrix.of ![![1 / y, 1], ![1, I₀E * Real.exp (-s)]]).det =
      (I₀E * Real.exp (-s)) / y - 1 ∧
      (0 < y → ((Matrix.of ![![1 / y, 1], ![1, I₀E * Real.exp (-s)]]).det < 0 ↔
        I₀E * Real.exp (-s) < y)) := by
  have hdet : (Matrix.of ![![1 / y, 1], ![1, I₀E * Real.exp (-s)]]).det =
      (I₀E * Real.exp (-s)) / y - 1 := by
    rw [Matrix.det_fin_two_of]
    ring
  refine ⟨hdet, fun hy ↦ ?_⟩
  rw [hdet, sub_lt_zero, div_lt_one hy]

/-- Non-convexity of the composed Kullback–Leibler attenuation map
$(y, s) \mapsto d_{\mathrm{KL}}(y, I_0(E) \exp(-s))$ on $(0, \infty) \times \mathbb{R}$ for every
$I_0(E) > 0$. -/
theorem not_convexOn_klAttenuationReal {I₀E : ℝ} (hI₀ : 0 < I₀E) :
    ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (klAttenuationReal I₀E) := by
  intro hconv
  let p₁ : ℝ × ℝ := (22 * I₀E, -1)
  let p₂ : ℝ × ℝ := (18 * I₀E, 1)
  have hp₁ : p₁ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
    ⟨Set.mem_Ioi.mpr (by dsimp [p₁]; positivity), trivial⟩
  have hp₂ : p₂ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
    ⟨Set.mem_Ioi.mpr (by dsimp [p₂]; positivity), trivial⟩
  have hmid := hconv.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (20 * I₀E, (0 : ℝ)) := by
    ext <;> dsimp [p₁, p₂] <;> ring
  rw [hpt] at hmid
  have hval (c s : ℝ) (hc : 0 < c) :
      klAttenuationReal I₀E (c * I₀E, s) = I₀E * (c * Real.log c + c * s - c + Real.exp (-s)) := by
    rw [klAttenuationReal_def]
    have hdiv : c * I₀E / (I₀E * Real.exp (-s)) = c * Real.exp s := by
      rw [Real.exp_neg]
      field_simp [hI₀.ne', Real.exp_ne_zero]
    rw [hdiv, Real.log_mul hc.ne' (Real.exp_ne_zero s), Real.log_exp]
    ring
  rw [hval 20 0 (by norm_num), hval 22 (-1) (by norm_num), hval 18 1 (by norm_num)] at hmid
  simp only [smul_eq_mul, mul_zero, add_zero, neg_zero, Real.exp_zero, neg_neg] at hmid
  have hdiff_ge : 0 ≤ (22 * Real.log (22 / 20) + 18 * Real.log (18 / 20)) - 6 +
      Real.exp 1 + Real.exp (-1) := by
    have hlog22 : Real.log (22 / 20) = Real.log 22 - Real.log 20 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog18 : Real.log (18 / 20) = Real.log 18 - Real.log 20 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [hlog22, hlog18]
    have hmul : 0 ≤ I₀E * ((22 * (Real.log 22 - Real.log 20) +
        18 * (Real.log 18 - Real.log 20)) - 6 + Real.exp 1 + Real.exp (-1)) := by linarith
    exact nonneg_of_mul_nonneg_right hmul hI₀
  have hl1 : Real.log (22 / 20 : ℝ) ≤ 22 / 20 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hl2 : Real.log (18 / 20 : ℝ) ≤ 18 / 20 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2)
    linarith
  have hexp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
      mul_le_mul hexp_half hexp_half (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hsq
    norm_num at hsq
    exact hsq
  have hexp1_le : Real.exp 1 ≤ 4 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hexp_neg_one
    rw [Real.exp_neg, inv_inv] at h
    norm_num at h
    exact h
  have hexp_m1_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-! ### 2. Continuum Data-Fidelity Functional -/

/-- Pointwise energy integral $\int_{E_{\min}}^{E_{\max}} y(E, r)\,\mathrm{d}E$ of an
energy-resolved photon count field $y \in L^1([E_{\min}, E_{\max}] \times \Sigma)$. -/
def energyIntegralLp {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))}
    (Emin Emax : ℝ) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) (r : RaySpace n) : ℝ :=
  ∫ E, y (E, r) ∂energyMeasure Emin Emax

/-- Definitional unfolding of `energyIntegralLp`. -/
theorem energyIntegralLp_def {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))}
    (Emin Emax : ℝ) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) (r : RaySpace n) :
    energyIntegralLp Emin Emax y r = ∫ E, y (E, r) ∂energyMeasure Emin Emax := by
  rfl

/-- Almost-everywhere strong measurability of `energyIntegralLp Emin Emax y` on $\Sigma$. -/
theorem aestronglyMeasurable_energyIntegralLp {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (Emin Emax : ℝ) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) :
    AEStronglyMeasurable (energyIntegralLp Emin Emax y) (rayMeasure Ω ξ) := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hswap : AEStronglyMeasurable
      (fun rE : RaySpace n × ℝ ↦ y (rE.2, rE.1))
      ((rayMeasure Ω ξ).prod (energyMeasure Emin Emax)) :=
    (Lp.aestronglyMeasurable y).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving
  exact hswap.integral_prod_right'

/-- Integrability of `energyIntegralLp Emin Emax y` on $\Sigma$ and Fubini identity with the
product integral over $[E_{\min}, E_{\max}] \times \Sigma$. -/
theorem integrable_and_integral_energyIntegralLp {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (Emin Emax : ℝ) (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) :
    Integrable (energyIntegralLp Emin Emax y) (rayMeasure Ω ξ) ∧
      ∫ r, energyIntegralLp Emin Emax y r ∂rayMeasure Ω ξ =
        ∫ Er, y Er ∂energyRayMeasure Ω ξ Emin Emax := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hy_int : Integrable y (energyRayMeasure Ω ξ Emin Emax) :=
    memLp_one_iff_integrable.mp (Lp.memLp y)
  exact ⟨hy_int.integral_prod_right, (integral_prod_symm _ hy_int).symm⟩

/-- Almost-everywhere linearity of `energyIntegralLp` under subtraction in $L^1$. -/
theorem energyIntegralLp_sub_ae {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (Emin Emax : ℝ) (y₁ y₂ : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax)) :
    energyIntegralLp Emin Emax (y₁ - y₂) =ᵐ[rayMeasure Ω ξ]
      fun r ↦ energyIntegralLp Emin Emax y₁ r - energyIntegralLp Emin Emax y₂ r := by
  have := isFiniteMeasure_rayMeasure Ω ξ
  have hy₁_int : Integrable y₁ (energyRayMeasure Ω ξ Emin Emax) :=
    memLp_one_iff_integrable.mp (Lp.memLp y₁)
  have hy₂_int : Integrable y₂ (energyRayMeasure Ω ξ Emin Emax) :=
    memLp_one_iff_integrable.mp (Lp.memLp y₂)
  have hsub_ae : ∀ᵐ r ∂rayMeasure Ω ξ, ∀ᵐ E ∂energyMeasure Emin Emax,
      (y₁ - y₂) (E, r) = y₁ (E, r) - y₂ (E, r) := by
    have hswap : ∀ᵐ rE ∂(rayMeasure Ω ξ).prod (energyMeasure Emin Emax),
        (y₁ - y₂) (rE.2, rE.1) = y₁ (rE.2, rE.1) - y₂ (rE.2, rE.1) :=
      MeasureTheory.QuasiMeasurePreserving.ae
        Measure.measurePreserving_swap.quasiMeasurePreserving (Lp.coeFn_sub y₁ y₂)
    exact Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hsub_ae, hy₁_int.prod_left_ae, hy₂_int.prod_left_ae] with r hr hi₁ hi₂
  rw [energyIntegralLp_def, integral_congr_ae hr, integral_sub hi₁ hi₂]
  rfl

/-- Continuum Poisson-Gaussian data-fidelity functional
$\frac{1}{2\sigma^2} \int_\Sigma (f - \int_{E_{\min}}^{E_{\max}} y\,\mathrm{d}E)^2\,
\mathrm{d}\mathcal{H}^n + \int_{[E_{\min}, E_{\max}] \times \Sigma}
d_{\mathrm{KL}}(y, \mathscr{I}(\boldsymbol{w}))\,\mathrm{d}\mathcal{L}^1\,\mathrm{d}\mathcal{H}^n$
valued in $[0, \infty]$. -/
def dataFidelity {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * σ ^ 2)) *
      (∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax y r) ^ 2) ∂rayMeasure Ω ξ) +
    ∫⁻ Er, klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w Er)
      ∂energyRayMeasure Ω ξ Emin Emax

/-- Definitional unfolding of `dataFidelity`. -/
theorem dataFidelity_def {n Nmat : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (Emin Emax : ℝ) (I₀ : ℝ → ℝ) (g : Fin Nmat → ℝ → ℝ)
    (σ : ℝ) (f : Lp ℝ 2 (rayMeasure Ω ξ))
    (y : Lp ℝ 1 (energyRayMeasure Ω ξ Emin Emax))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : MaterialDistributionLp Ω q Nmat) :
    dataFidelity hΩb hdisj Emin Emax I₀ g σ f y w =
      ENNReal.ofReal (1 / (2 * σ ^ 2)) *
          (∫⁻ r, ENNReal.ofReal ((f r - energyIntegralLp Emin Emax y r) ^ 2) ∂rayMeasure Ω ξ) +
        ∫⁻ Er, klDivReal (y Er) (expectedIntensityRaw hΩb hdisj I₀ g w Er)
          ∂energyRayMeasure Ω ξ Emin Emax := by
  rfl

end Papers.arxiv_2206_02908
