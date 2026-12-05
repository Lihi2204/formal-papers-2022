module

/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_06694.Population
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Closed-Form Population Local R-Hat Examples

This module formalizes the explicit population $R(x)$ and $R_\infty$ examples and supporting
lemmas from Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard, *"On the use of a local
$\hat{R}$ to improve MCMC convergence diagnostic"* (`arXiv:2205.06694`), covering centered uniform
chains, heavy-tailed shifted Pareto chains, the uniform--Laplace pair (including sharp repairs
for the intermediate rescaling and denominator discrepancies in the supplementary lemma), and the
stationary Gaussian AR(1) chains together with the shared-median identity $R(x_0) = 1$.

## Main declarations (in `Papers.arxiv_2205_06694`)

* Centered uniform chains: `uniformChainCdf` ($m - 1$ copies of $\mathcal{U}(-\sigma, \sigma)$ and
  one $\mathcal{U}(-\sigma_m, \sigma_m)$), piecewise formulas
  `localR_uniformChainCdf_sq_of_abs_le`, `localR_uniformChainCdf_sq_of_pos_abs_le`,
  `localR_uniformChainCdf_sq_of_abs_between`, `localR_uniformChainCdf_sq_of_abs_ge`, boundary
  values `localR_uniformChainCdf_at_sigma`, `localR_uniformChainCdf_at_neg_sigma`, supremum
  `localRInf_uniformChainCdf`, and monotonicity/limit lemmas `integral_id_uniformMeasure_symm`,
  `strictMonoOn_uniformRInfLimit`, `uniformRInfFormula_lt_limit`,
  `tendsto_uniformRInfFormula_atTop`.
* Shifted Pareto chains: `paretoChainCdf` ($m - 1$ copies of $\mathrm{Pareto}(\alpha, \eta)$ and
  one $\mathrm{Pareto}(\alpha, \eta_m)$), piecewise formulas `localR_paretoChainCdf_sq_of_le`,
  `localR_paretoChainCdf_sq_of_between`, `localR_paretoChainCdf_sq_of_ge`,
  `localR_paretoChainCdf_at_etam`, supremum `localRInf_paretoChainCdf`, infinite-mean witness
  `not_integrable_id_paretoChain`, `strictMonoOn_paretoRInfFormula`, and
  `tendsto_paretoRInfFormula_atTop`.
* Uniform--Laplace pairs: `unifLaplaceChainCdf`, `unifLaplaceA1ChainCdf`, `unifLaplaceProfileSq`,
  `unifLaplaceProfile`, `paperUnifLaplaceR1Sq`, continuity `continuous_unifLaplaceProfileSq`,
  exact scaling (`localR_unifLaplaceChainCdf`, `localR_unifLaplaceA1ChainCdf`), suprema
  (`localRInf_unifLaplaceChainCdf`, `localRInf_unifLaplaceA1ChainCdf`), and counterexamples
  (`counterexample_lem_laplace_uniform_at_sigma`,
  `counterexample_lem_laplace_uniform_a1_interior`).
* Stationary Gaussian AR(1) chains: `ar1StationaryVar`, `ar1StationaryLaw`, `ar1ChainCdf`,
  invariance `ar1_stationary_law_invariant`, shared-median identities
  `localR_eq_one_of_shared_median`, `localR_ar1ChainCdf_zero`, and strict detection
  `one_lt_localRInf_ar1ChainCdf`.

## Source correspondence

Anchored to `arXiv:2205.06694` (all identifiers in `Papers.arxiv_2205_06694`):

* Example 1 (`content/local_rhat.tex`, lines 262--277) and Lemma `lem-unif`
  (`content/appendix.tex`, lines 721--764): `uniformChainCdf`, `localR_uniformChainCdf_sq_*`,
  `localRInf_uniformChainCdf`, `integral_id_uniformMeasure_symm`,
  `strictMonoOn_uniformRInfLimit`, `uniformRInfFormula_lt_limit`,
  `tendsto_uniformRInfFormula_atTop`.
* Example 2 (`content/local_rhat.tex`, lines 278--296) and Lemma `lem-pareto`
  (`content/appendix.tex`, lines 765--802): `paretoChainCdf`, `localR_paretoChainCdf_sq_*`,
  `localRInf_paretoChainCdf`, `not_integrable_id_paretoChain`, `strictMonoOn_paretoRInfFormula`,
  `tendsto_paretoRInfFormula_atTop`.
* Appendix A.1 (`content/appendix.tex`, lines 12--26) and Lemma `lem:laplace_uniform_proof`
  (`content/appendix.tex`, lines 804--825): `unifLaplaceChainCdf`, `unifLaplaceA1ChainCdf`,
  `unifLaplaceProfileSq`, `unifLaplaceProfile`, `localR_unifLaplaceChainCdf`,
  `localR_unifLaplaceA1ChainCdf`, `localRInf_unifLaplaceChainCdf`,
  `localRInf_unifLaplaceA1ChainCdf`, `counterexample_lem_laplace_uniform_at_sigma`,
  `counterexample_lem_laplace_uniform_a1_interior`.
* Example 6 (`content/experiment.tex`, lines 15--48): `ar1StationaryLaw`,
  `ar1_stationary_law_invariant`, `localR_eq_one_of_shared_median`, `localR_ar1ChainCdf_zero`,
  `one_lt_localRInf_ar1ChainCdf`.

## Formalization Notes

* In Lemma `lem:laplace_uniform_proof` (`content/appendix.tex`, lines 804--825 of
  `arXiv:2205.06694`), the headline supremum
  $R_\infty = R(\pm \sigma) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ is true for the pair
  $\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{L}(0, \sigma / 2)$ (and for Appendix A.1's pair
  $\mathcal{U}(-2\sigma, 2\sigma)$ vs. $\mathcal{L}(0, \sigma)$), but the intermediate formula
  for $R_1$ contains three discrepancies:
  1. For $\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{L}(0, \sigma / 2)$, the true scaling
     relation to the cutoff-$2$ standardized profile is $R(x) = R_{\mathrm{prof}}(2x / \sigma)$,
     not $R_1(x / \sigma)$ (the relation $R(x) = R_{\mathrm{prof}}(x / \sigma)$ holds for
     Appendix A.1's parametrization $\mathcal{U}(-2\sigma, 2\sigma)$ vs. $\mathcal{L}(0, \sigma)$).
  2. In the $|x| \le 2$ branch (line 813), the denominator contains an extraneous factor of $2$
     multiplying $e^{-|x|}(2 - e^{-|x|})$: the true denominator is
     $1 - x^2 / 4 + e^{-|x|}(2 - e^{-|x|})$, which agrees continuously with the $|x| \ge 2$
     branch at $|x| = 2$.
  3. Line 818 writes $R(\pm \sigma) = R_1(\pm 1)$ instead of $R_{\mathrm{prof}}(\pm 2)$ (line 824
     in the proof uses $R_1(-2)$).
  Counterexamples to the printed intermediate formula are formalized in
  `Papers.arxiv_2205_06694.counterexample_lem_laplace_uniform_at_sigma` and
  `Papers.arxiv_2205_06694.counterexample_lem_laplace_uniform_a1_interior`, and the exact
  repaired statement is proved in `Papers.arxiv_2205_06694.localR_unifLaplaceChainCdf`,
  `Papers.arxiv_2205_06694.localR_unifLaplaceA1ChainCdf`,
  `Papers.arxiv_2205_06694.localRInf_unifLaplaceChainCdf`, and
  `Papers.arxiv_2205_06694.localRInf_unifLaplaceA1ChainCdf`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

private lemma localR_nonneg {m : ℕ} {α : Type*} (F : Fin m → α → ℝ) (x : α) :
    0 ≤ localR F x := by
  rw [localR_def, localRVal_def]
  exact Real.sqrt_nonneg _

/-! ### 1. Example 1 & Lemma D.2: Centered Uniform Chains -/

section UniformExample

/-- Tuple of $m$ chain cumulative distribution functions consisting of $m - 1$ centered uniform
distributions $\mathcal{U}(-\sigma, \sigma)$ and one $\mathcal{U}(-\sigma_m, \sigma_m)$. -/
def uniformChainCdf (m : ℕ) (σ σm : ℝ) : Fin m → ℝ → ℝ :=
  singleDeviant m (cdf (TauCeti.Probability.uniformMeasure (-σ) σ))
    (cdf (TauCeti.Probability.uniformMeasure (-σm) σm))

/-- Explicit formula for `uniformChainCdf`. -/
theorem uniformChainCdf_def (m : ℕ) (σ σm : ℝ) :
    uniformChainCdf m σ σm =
      singleDeviant m (cdf (TauCeti.Probability.uniformMeasure (-σ) σ))
        (cdf (TauCeti.Probability.uniformMeasure (-σm) σm)) :=
  (rfl)

@[simp, grind =]
theorem uniformChainCdf_apply (m : ℕ) (σ σm : ℝ) (j : Fin m) (x : ℝ) :
    uniformChainCdf m σ σm j x =
      if j.val + 1 = m then cdf (TauCeti.Probability.uniformMeasure (-σm) σm) x
      else cdf (TauCeti.Probability.uniformMeasure (-σ) σ) x := by
  simp [uniformChainCdf_def]

private lemma cdf_uniformMeasure_symm_of_abs_le {s x : ℝ} (hs : 0 < s) (hx : |x| ≤ s) :
    cdf (TauCeti.Probability.uniformMeasure (-s) s) x = (1 + x / s) / 2 := by
  rw [TauCeti.Probability.cdf_uniformMeasure (by linarith)]
  have hx' := abs_le.mp hx
  split_ifs with h1 h2
  · have hxe : x = -s := le_antisymm h1 hx'.1
    subst hxe; field_simp [hs.ne']; ring
  · have hxe : x = s := le_antisymm hx'.2 h2
    subst hxe; field_simp [hs.ne']; ring
  · field_simp [hs.ne']; ring

private lemma cdf_uniformMeasure_symm_of_ge {s x : ℝ} (hs : 0 < s) (hx : s ≤ x) :
    cdf (TauCeti.Probability.uniformMeasure (-s) s) x = 1 := by
  rw [TauCeti.Probability.cdf_uniformMeasure (by linarith),
    ite_eq_right (by linarith), ite_eq_left hx]

private lemma cdf_uniformMeasure_symm_of_le_neg {s x : ℝ} (hs : 0 < s) (hx : x ≤ -s) :
    cdf (TauCeti.Probability.uniformMeasure (-s) s) x = 0 := by
  rw [TauCeti.Probability.cdf_uniformMeasure (by linarith)]
  simp [hx]

private lemma cdf_uniformMeasure_symm_neg {s : ℝ} (hs : 0 < s) (x : ℝ) :
    cdf (TauCeti.Probability.uniformMeasure (-s) s) (-x) =
      1 - cdf (TauCeti.Probability.uniformMeasure (-s) s) x := by
  rcases le_or_gt x (-s) with hx1 | hx1
  · rw [cdf_uniformMeasure_symm_of_le_neg hs hx1,
      cdf_uniformMeasure_symm_of_ge hs (by linarith)]; ring
  · rcases le_or_gt s x with hx2 | hx2
    · rw [cdf_uniformMeasure_symm_of_ge hs hx2,
        cdf_uniformMeasure_symm_of_le_neg hs (by linarith)]; ring
    · have habs : |x| ≤ s := abs_le.mpr ⟨hx1.le, hx2.le⟩
      rw [cdf_uniformMeasure_symm_of_abs_le hs habs,
        cdf_uniformMeasure_symm_of_abs_le hs (by simpa using habs)]; ring

private lemma localR_uniformChainCdf_neg {m : ℕ} {σ σm : ℝ} (hσ : 0 < σ) (hσm : 0 < σm) (x : ℝ) :
    localR (uniformChainCdf m σ σm) (-x) = localR (uniformChainCdf m σ σm) x := by
  rw [uniformChainCdf_def]
  exact localR_singleDeviant_neg m (cdf_uniformMeasure_symm_neg hσ)
    (cdf_uniformMeasure_symm_neg hσm) x

private lemma localR_uniformChainCdf_abs {m : ℕ} {σ σm : ℝ} (hσ : 0 < σ) (hσm : 0 < σm) (x : ℝ) :
    localR (uniformChainCdf m σ σm) |x| = localR (uniformChainCdf m σ σm) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, localR_uniformChainCdf_neg hσ hσm]

/-- Singularity-free closed form of $R^2(x)$ for centered uniform chains on $|x| \le \sigma$,
valid at $x = 0$ as well as on $0 < |x| \le \sigma$. -/
theorem localR_uniformChainCdf_sq_of_abs_le {m : ℕ} (hm : 2 ≤ m) {σ σm x : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) (hx : |x| ≤ σ) :
    localR (uniformChainCdf m σ σm) x ^ 2 =
      1 + x ^ 2 * (1 / σ - 1 / σm) ^ 2 /
        ((m : ℝ) ^ 2 / (m - 1 : ℝ) -
          (m : ℝ) * x ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2))) := by
  have hσm_pos : 0 < σm := hσ.trans_le hσm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  have hF1 : cdf (TauCeti.Probability.uniformMeasure (-σ) σ) x = (1 + x / σ) / 2 :=
    cdf_uniformMeasure_symm_of_abs_le hσ hx
  have hF2 : cdf (TauCeti.Probability.uniformMeasure (-σm) σm) x = (1 + x / σm) / 2 :=
    cdf_uniformMeasure_symm_of_abs_le hσm_pos (hx.trans hσm)
  have h1_nonneg : 0 ≤ 1 - x ^ 2 / σ ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hσ)]; nlinarith [abs_le.mp hx]
  have h2_nonneg : 0 ≤ 1 - x ^ 2 / σm ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hσm_pos)]; nlinarith [abs_le.mp (hx.trans hσm)]
  have hrewrite :
      (m - 1 : ℝ) * ((1 + x / σ) / 2) * (1 - (1 + x / σ) / 2) +
        ((1 + x / σm) / 2) * (1 - (1 + x / σm) / 2) =
      ((m - 1 : ℝ) * (1 - x ^ 2 / σ ^ 2) + (1 - x ^ 2 / σm ^ 2)) / 4 := by ring
  have hrad_nonneg :
      0 ≤ 1 + ((m - 1 : ℝ) * ((1 + x / σ) / 2 - (1 + x / σm) / 2) ^ 2) /
        ((m : ℝ) * ((m - 1 : ℝ) * ((1 + x / σ) / 2) * (1 - (1 + x / σ) / 2) +
          ((1 + x / σm) / 2) * (1 - (1 + x / σm) / 2))) := by
    rw [hrewrite]; positivity
  rw [uniformChainCdf_def, localR_singleDeviant hm, hF1, hF2, Real.sq_sqrt hrad_nonneg]
  congr 1
  rcases eq_or_lt_of_le hσm with rfl | hσ_lt
  · simp
  · have h2_pos : 0 < 1 - x ^ 2 / σm ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hσm_pos)]
      nlinarith [abs_lt.mp (hx.trans_lt hσ_lt)]
    have hd_pos :
        0 < (m : ℝ) * ((m - 1 : ℝ) * ((1 + x / σ) / 2) * (1 - (1 + x / σ) / 2) +
          ((1 + x / σm) / 2) * (1 - (1 + x / σm) / 2)) := by
      rw [hrewrite]
      exact mul_pos hm_pos (by linarith [mul_nonneg hm1_pos.le h1_nonneg])
    have hd2_pos :
        0 < (m : ℝ) ^ 2 / (m - 1 : ℝ) -
          (m : ℝ) * x ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2)) := by
      have hid :
          (m : ℝ) ^ 2 / (m - 1 : ℝ) -
            (m : ℝ) * x ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2)) =
          (m : ℝ) * ((m - 1 : ℝ) * (1 - x ^ 2 / σ ^ 2) + (1 - x ^ 2 / σm ^ 2)) / (m - 1 : ℝ) := by
        field_simp [hm1_pos.ne', hσ.ne', hσm_pos.ne']; ring
      rw [hid]
      exact div_pos (mul_pos hm_pos (by linarith [mul_nonneg hm1_pos.le h1_nonneg])) hm1_pos
    field_simp [hd_pos.ne', hd2_pos.ne', hm1_pos.ne', hσ.ne', hσm_pos.ne']
    ring

/-- At the shared center $x = 0$, $R^2(0) = 1$ for centered uniform chains. -/
theorem localR_uniformChainCdf_sq_zero {m : ℕ} (hm : 2 ≤ m) {σ σm : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) :
    localR (uniformChainCdf m σ σm) 0 ^ 2 = 1 := by
  rw [localR_uniformChainCdf_sq_of_abs_le hm hσ hσm (by simp [hσ.le])]
  simp

/-- Inverse-square closed form of $R^2(x)$ for centered uniform chains on $0 < |x| \le \sigma$. -/
theorem localR_uniformChainCdf_sq_of_pos_abs_le {m : ℕ} (hm : 2 ≤ m) {σ σm x : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) (hx0 : 0 < |x|) (hx : |x| ≤ σ) :
    localR (uniformChainCdf m σ σm) x ^ 2 =
      1 + (1 / σ - 1 / σm) ^ 2 /
        ((m : ℝ) ^ 2 / ((m - 1 : ℝ) * x ^ 2) -
          (m : ℝ) * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2))) := by
  rw [localR_uniformChainCdf_sq_of_abs_le hm hσ hσm hx]
  have hxne : x ≠ 0 := abs_pos.mp hx0
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ne : (m - 1 : ℝ) ≠ 0 := by linarith
  have hσm_pos : 0 < σm := hσ.trans_le hσm
  congr 1
  rcases eq_or_lt_of_le hσm with rfl | hσ_lt
  · simp
  · have hden_eq :
        (m : ℝ) ^ 2 / ((m - 1 : ℝ) * x ^ 2) -
          (m : ℝ) * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2)) =
        ((m : ℝ) ^ 2 / (m - 1 : ℝ) -
          (m : ℝ) * x ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2))) / x ^ 2 := by
      field_simp [hxne, hm1_ne, hσ.ne', hσm_pos.ne']
    rw [hden_eq, div_div_eq_mul_div, mul_comm]

/-- Closed form of $R^2(x)$ for centered uniform chains on $\sigma \le |x| \le \sigma_m$. -/
theorem localR_uniformChainCdf_sq_of_abs_between {m : ℕ} (hm : 2 ≤ m) {σ σm x : ℝ}
    (hσ : 0 < σ) (hσx : σ ≤ |x|) (hxσm : |x| ≤ σm) :
    localR (uniformChainCdf m σ σm) x ^ 2 =
      1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / |x|)) := by
  have hσm_pos : 0 < σm := (hσ.trans_le hσx).trans_le hxσm
  have habs_pos : 0 < |x| := hσ.trans_le hσx
  rw [← localR_uniformChainCdf_abs hσ hσm_pos x]
  have hF1 : cdf (TauCeti.Probability.uniformMeasure (-σ) σ) |x| = 1 :=
    cdf_uniformMeasure_symm_of_ge hσ hσx
  have hF2 : cdf (TauCeti.Probability.uniformMeasure (-σm) σm) |x| = (1 + |x| / σm) / 2 :=
    cdf_uniformMeasure_symm_of_abs_le hσm_pos (by simpa using hxσm)
  have hF2_pos : 0 < cdf (TauCeti.Probability.uniformMeasure (-σm) σm) |x| := by
    rw [hF2]; positivity
  rw [uniformChainCdf_def, localR_singleDeviant_eq_at_end hm hF1 hF2_pos (cdf_le_one _ _), hF2]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_nonneg : (0 : ℝ) ≤ (m - 1 : ℝ) := by linarith
  have hrad_nonneg :
      0 ≤ 1 + ((m - 1 : ℝ) * (1 - (1 + |x| / σm) / 2)) / ((m : ℝ) * ((1 + |x| / σm) / 2)) := by
    have h1sub : 0 ≤ 1 - (1 + |x| / σm) / 2 := by
      have : |x| / σm ≤ 1 := (div_le_one hσm_pos).mpr hxσm
      linarith
    exact add_nonneg zero_le_one
      (div_nonneg (mul_nonneg hm1_nonneg h1sub) (mul_pos hm_pos (by positivity)).le)
  rw [Real.sq_sqrt hrad_nonneg]
  congr 1
  have h1 : 1 + |x| / σm ≠ 0 := by positivity
  have h2 : 1 + σm / |x| ≠ 0 := by positivity
  field_simp [hm_pos.ne', hσm_pos.ne', habs_pos.ne', h1, h2]
  ring

/-- Outside $[-\sigma_m, \sigma_m]$, $R(x) = 1$ for centered uniform chains. -/
theorem localR_uniformChainCdf_of_abs_ge {m : ℕ} {σ σm x : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) (hx : σm ≤ |x|) :
    localR (uniformChainCdf m σ σm) x = 1 := by
  have hσm_pos : 0 < σm := hσ.trans_le hσm
  rw [← localR_uniformChainCdf_abs hσ hσm_pos x]
  have hF1 : cdf (TauCeti.Probability.uniformMeasure (-σ) σ) |x| = 1 :=
    cdf_uniformMeasure_symm_of_ge hσ (hσm.trans hx)
  have hF2 : cdf (TauCeti.Probability.uniformMeasure (-σm) σm) |x| = 1 :=
    cdf_uniformMeasure_symm_of_ge hσm_pos hx
  rw [localR_def]
  refine localRVal_eq_one_of_const fun j k ↦ ?_
  by_cases hj : j.val + 1 = m <;> by_cases hk : k.val + 1 = m <;>
    simp [uniformChainCdf_apply, hj, hk, hF1, hF2]

/-- Outside $[-\sigma_m, \sigma_m]$, $R^2(x) = 1$ for centered uniform chains. -/
theorem localR_uniformChainCdf_sq_of_abs_ge {m : ℕ} {σ σm x : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) (hx : σm ≤ |x|) :
    localR (uniformChainCdf m σ σm) x ^ 2 = 1 := by
  rw [localR_uniformChainCdf_of_abs_ge hσ hσm hx, one_pow]

/-- Exact value of $R(\sigma)$ for centered uniform chains. -/
theorem localR_uniformChainCdf_at_sigma {m : ℕ} (hm : 2 ≤ m) {σ σm : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) :
    localR (uniformChainCdf m σ σm) σ =
      √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ))) := by
  have hsq := localR_uniformChainCdf_sq_of_abs_between (σm := σm) hm hσ
    (by rw [abs_of_pos hσ]) (by rw [abs_of_pos hσ]; exact hσm)
  rw [abs_of_pos hσ] at hsq
  rw [← Real.sqrt_sq (localR_nonneg _ _), hsq]

/-- Exact value of $R(-\sigma)$ for centered uniform chains. -/
theorem localR_uniformChainCdf_at_neg_sigma {m : ℕ} (hm : 2 ≤ m) {σ σm : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) :
    localR (uniformChainCdf m σ σm) (-σ) =
      √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ))) := by
  rw [localR_uniformChainCdf_neg hσ (hσ.trans_le hσm) σ,
    localR_uniformChainCdf_at_sigma hm hσ hσm]

private lemma localR_uniformChainCdf_le_at_sigma {m : ℕ} (hm : 2 ≤ m) {σ σm : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) (x : ℝ) :
    localR (uniformChainCdf m σ σm) x ≤
      √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ))) := by
  have hσm_pos : 0 < σm := hσ.trans_le hσm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  rw [← Real.sqrt_sq (localR_nonneg _ _)]
  refine Real.sqrt_le_sqrt ?_
  have hratio_ge1 : 1 ≤ σm / σ := (one_le_div hσ).mpr hσm
  have hval_ge1 : 1 ≤ 1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ)) := by
    have h2le : 2 / (1 + σm / σ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [div_nonneg hm1_pos.le hm_pos.le]
  rcases le_or_gt |x| σ with hx1 | hx1
  · rw [localR_uniformChainCdf_sq_of_abs_le hm hσ hσm hx1]
    rcases eq_or_lt_of_le hσm with rfl | hσ_lt
    · rw [div_self hσ.ne']; norm_num
    · have hRHS :
          1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ)) =
            1 + σ ^ 2 * (1 / σ - 1 / σm) ^ 2 /
              ((m : ℝ) ^ 2 / (m - 1 : ℝ) -
                (m : ℝ) * σ ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2))) := by
        rw [← localR_uniformChainCdf_sq_of_abs_le hm hσ hσm (by rw [abs_of_pos hσ]),
          localR_uniformChainCdf_at_sigma hm hσ hσm, Real.sq_sqrt (by linarith)]
      rw [hRHS]
      refine add_le_add_right ?_ 1
      set A := (m : ℝ) ^ 2 / (m - 1 : ℝ)
      set B := (m : ℝ) * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2))
      have hA_pos : 0 < A := div_pos (sq_pos_of_pos hm_pos) hm1_pos
      have hx2_le : x ^ 2 ≤ σ ^ 2 := by nlinarith [abs_le.mp hx1]
      have hD_sigma : 0 < A - σ ^ 2 * B := by
        have hid : A - σ ^ 2 * B = (m : ℝ) * (1 - σ ^ 2 / σm ^ 2) / (m - 1 : ℝ) := by
          dsimp [A, B]; field_simp [hm1_pos.ne', hσ.ne', hσm_pos.ne']; ring
        rw [hid]
        have hlt : σ ^ 2 / σm ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hσm_pos)).mpr (by nlinarith)
        exact div_pos (mul_pos hm_pos (sub_pos.mpr hlt)) hm1_pos
      have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
      have hD_x : 0 < A - x ^ 2 * B := by nlinarith
      have hden_x :
          (m : ℝ) ^ 2 / (m - 1 : ℝ) -
            (m : ℝ) * x ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2)) = A - x ^ 2 * B := by
        dsimp [A, B]; ring
      have hden_s :
          (m : ℝ) ^ 2 / (m - 1 : ℝ) -
            (m : ℝ) * σ ^ 2 * (1 / σ ^ 2 + 1 / ((m - 1 : ℝ) * σm ^ 2)) = A - σ ^ 2 * B := by
        dsimp [A, B]; ring
      rw [hden_x, hden_s, div_le_div_iff₀ hD_x hD_sigma]
      have hdiff : 0 ≤ (σ ^ 2 - x ^ 2) * A * (1 / σ - 1 / σm) ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hx2_le) hA_pos.le) (sq_nonneg _)
      nlinarith
  · rcases le_or_gt |x| σm with hx2 | hx2
    · rw [localR_uniformChainCdf_sq_of_abs_between hm hσ hx1.le hx2]
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (div_nonneg hm1_pos.le hm_pos.le)) 1
      refine sub_le_sub_left ?_ 1
      have hdiv_le : σm / |x| ≤ σm / σ := div_le_div_of_nonneg_left hσm_pos.le hσ hx1.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · rw [localR_uniformChainCdf_sq_of_abs_ge hσ hσm hx2.le]
      exact hval_ge1

/-- Closed form of $R_\infty$ for centered uniform chains:
$R_\infty = \sqrt{1 + \frac{m - 1}{m}\left(1 - \frac{2}{1 + \sigma_m / \sigma}\right)}$. -/
theorem localRInf_uniformChainCdf {m : ℕ} (hm : 2 ≤ m) {σ σm : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) :
    localRInf (uniformChainCdf m σ σm) =
      √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ))) := by
  rw [localRInf_def]
  have hle : ∀ y ∈ Set.range (localR (uniformChainCdf m σ σm)),
      y ≤ √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + σm / σ))) := by
    rintro _ ⟨x, rfl⟩
    exact localR_uniformChainCdf_le_at_sigma hm hσ hσm x
  refine le_antisymm (csSup_le (Set.range_nonempty _) hle) ?_
  rw [← localR_uniformChainCdf_at_sigma hm hσ hσm]
  exact le_csSup ⟨_, hle⟩ ⟨σ, rfl⟩

/-- Centered uniform laws $\mathcal{U}(-\sigma, \sigma)$ have zero mean (so the between-chain
variance of $\theta$ itself vanishes across centered uniform chains of different scales). -/
theorem integral_id_uniformMeasure_symm {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂TauCeti.Probability.uniformMeasure (-σ) σ = 0 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
  ring

/-- When $\sigma_m = \sigma$, $R_\infty = 1$ for centered uniform chains. -/
theorem localRInf_uniformChainCdf_self {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    localRInf (uniformChainCdf m σ σ) = 1 := by
  rw [localRInf_uniformChainCdf hm hσ le_rfl, div_self hσ.ne']
  norm_num

/-- Strict monotonicity of $r \mapsto \sqrt{1 + \frac{m - 1}{m}\left(1 - \frac{2}{1 + r}\right)}$
in the scale ratio $r = \sigma_m / \sigma$ on $[1, \infty)$. -/
theorem strictMonoOn_uniformRInfLimit {m : ℕ} (hm : 2 ≤ m) :
    StrictMonoOn (fun r : ℝ ↦ √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + r))))
      (Set.Ici 1) := by
  intro r₁ hr₁ r₂ _ hlt
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  have hr1_ge : 1 ≤ r₁ := Set.mem_Ici.mp hr₁
  have hpos1 : 0 < 1 + r₁ := by linarith
  have hdiv_lt : 2 / (1 + r₂) < 2 / (1 + r₁) :=
    div_lt_div_of_pos_left (by norm_num) hpos1 (by linarith)
  have hcoeff : 0 < (m - 1 : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
  have h2le : 2 / (1 + r₁) ≤ 1 := (div_le_one hpos1).mpr (by linarith)
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-- Strict upper bound $R_\infty < \sqrt{2 - 1 / m}$ for centered uniform chains at every
$0 < \sigma \le \sigma_m$. -/
theorem uniformRInfFormula_lt_limit {m : ℕ} (hm : 2 ≤ m) {σ σm : ℝ}
    (hσ : 0 < σ) (hσm : σ ≤ σm) :
    localRInf (uniformChainCdf m σ σm) < √(2 - 1 / (m : ℝ)) := by
  rw [localRInf_uniformChainCdf hm hσ hσm]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  have hσm_pos : 0 < σm := hσ.trans_le hσm
  have hr_pos : 0 < 1 + σm / σ := by positivity
  have hratio : 1 ≤ σm / σ := (one_le_div hσ).mpr hσm
  have h2le : 2 / (1 + σm / σ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hcoeff : 0 < (m - 1 : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
  refine Real.sqrt_lt_sqrt (by nlinarith) ?_
  have hlim : 2 - 1 / (m : ℝ) = 1 + (m - 1 : ℝ) / (m : ℝ) := by
    field_simp [hm_pos.ne']; ring
  rw [hlim]
  have h2pos : 0 < 2 / (1 + σm / σ) := div_pos (by norm_num) hr_pos
  nlinarith

/-- As the scale ratio $r = \sigma_m / \sigma \to \infty$, the uniform $R_\infty$ formula
converges to $\sqrt{2 - 1 / m}$. -/
theorem tendsto_uniformRInfFormula_atTop {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun r : ℝ ↦ √(1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 2 / (1 + r))))
      atTop (𝓝 (√(2 - 1 / (m : ℝ)))) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hlim : 2 - 1 / (m : ℝ) = 1 + ((m - 1 : ℝ) / (m : ℝ)) * (1 - 0) := by
    field_simp [hm_ne]; ring
  rw [hlim]
  refine (Real.continuous_sqrt.tendsto _).comp ?_
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_))
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)

end UniformExample

/-! ### 2. Example 2 & Lemma D.3: Heavy-Tailed Shifted Pareto Chains -/

section ParetoExample

/-- Tuple of $m$ chain cumulative distribution functions consisting of $m - 1$ shifted Pareto
distributions $\mathrm{Pareto}(\alpha, \eta)$ and one $\mathrm{Pareto}(\alpha, \eta_m)$. -/
def paretoChainCdf (m : ℕ) (α η ηm : ℝ) : Fin m → ℝ → ℝ :=
  singleDeviant m (cdf (paretoMeasure η α)) (cdf (paretoMeasure ηm α))

/-- Explicit formula for `paretoChainCdf`. -/
theorem paretoChainCdf_def (m : ℕ) (α η ηm : ℝ) :
    paretoChainCdf m α η ηm =
      singleDeviant m (cdf (paretoMeasure η α)) (cdf (paretoMeasure ηm α)) :=
  (rfl)

@[simp, grind =]
theorem paretoChainCdf_apply (m : ℕ) (α η ηm : ℝ) (j : Fin m) (x : ℝ) :
    paretoChainCdf m α η ηm j x =
      if j.val + 1 = m then cdf (paretoMeasure ηm α) x else cdf (paretoMeasure η α) x := by
  simp [paretoChainCdf_def]

private lemma cdf_pareto_of_le {α t x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : x ≤ t) :
    cdf (paretoMeasure t α) x = 0 := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hα]
  split_ifs with h
  · rfl
  · have hxe : x = t := le_antisymm hx (not_lt.mp h)
    subst hxe
    rw [div_self ht.ne', Real.one_rpow, sub_self]

private lemma cdf_pareto_of_ge {α t x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : t ≤ x) :
    cdf (paretoMeasure t α) x = 1 - (t / x) ^ α := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hα, ite_eq_right (not_lt.mpr hx)]

/-- Below the shared threshold $x \le \eta$, $R(x) = 1$ for shifted Pareto chains. -/
theorem localR_paretoChainCdf_of_le {m : ℕ} {α η ηm x : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηm : η ≤ ηm) (hx : x ≤ η) :
    localR (paretoChainCdf m α η ηm) x = 1 := by
  have hF1 : cdf (paretoMeasure η α) x = 0 := cdf_pareto_of_le hη hα hx
  have hF2 : cdf (paretoMeasure ηm α) x = 0 :=
    cdf_pareto_of_le (hη.trans_le hηm) hα (hx.trans hηm)
  rw [localR_def]
  refine localRVal_eq_one_of_const fun j k ↦ ?_
  by_cases hj : j.val + 1 = m <;> by_cases hk : k.val + 1 = m <;>
    simp [paretoChainCdf_apply, hj, hk, hF1, hF2]

/-- Below the shared threshold $x \le \eta$, $R^2(x) = 1$ for shifted Pareto chains. -/
theorem localR_paretoChainCdf_sq_of_le {m : ℕ} {α η ηm x : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηm : η ≤ ηm) (hx : x ≤ η) :
    localR (paretoChainCdf m α η ηm) x ^ 2 = 1 := by
  rw [localR_paretoChainCdf_of_le hα hη hηm hx, one_pow]

/-- Closed form of $R^2(x)$ for shifted Pareto chains on $\eta \le x \le \eta_m$. -/
theorem localR_paretoChainCdf_sq_of_between {m : ℕ} (hm : 2 ≤ m) {α η ηm x : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηx : η ≤ x) (hxηm : x ≤ ηm) :
    localR (paretoChainCdf m α η ηm) x ^ 2 =
      1 + (1 / (m : ℝ)) * ((x / η) ^ α - 1) := by
  have hx_pos : 0 < x := hη.trans_le hηx
  have hηm_pos : 0 < ηm := hx_pos.trans_le hxηm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hF1 : cdf (paretoMeasure η α) x = 1 - (η / x) ^ α := cdf_pareto_of_ge hη hα hηx
  have hF2 : cdf (paretoMeasure ηm α) x = 0 := cdf_pareto_of_le hηm_pos hα hxηm
  have hpow_pos : 0 < (η / x) ^ α := Real.rpow_pos_of_pos (div_pos hη hx_pos) α
  have hF1_lt1 : cdf (paretoMeasure η α) x < 1 := by rw [hF1]; linarith
  rw [paretoChainCdf_def, localR_singleDeviant_eq_at_start hm (cdf_nonneg _ _) hF1_lt1 hF2]
  have hrad_nonneg :
      0 ≤ 1 + cdf (paretoMeasure η α) x / ((m : ℝ) * (1 - cdf (paretoMeasure η α) x)) :=
    add_nonneg zero_le_one
      (div_nonneg (cdf_nonneg _ _) (mul_nonneg hm_pos.le (sub_nonneg.mpr hF1_lt1.le)))
  rw [Real.sq_sqrt hrad_nonneg, hF1]
  have hinv : ((η / x) ^ α)⁻¹ = (x / η) ^ α := by
    rw [← Real.inv_rpow (div_pos hη hx_pos).le, inv_div]
  congr 1
  have h1sub : 1 - (1 - (η / x) ^ α) = (η / x) ^ α := by ring
  rw [h1sub, ← hinv]
  field_simp [hm_pos.ne', hpow_pos.ne']

/-- Closed form of $R^2(x)$ for shifted Pareto chains on $\eta_m \le x$. -/
theorem localR_paretoChainCdf_sq_of_ge {m : ℕ} (hm : 2 ≤ m) {α η ηm x : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηm : η ≤ ηm) (hx : ηm ≤ x) :
    localR (paretoChainCdf m α η ηm) x ^ 2 =
      1 + (1 / (m : ℝ)) * (η ^ α - ηm ^ α) ^ 2 /
        ((η ^ α + ηm ^ α / (m - 1 : ℝ)) * x ^ α -
          (η ^ (2 * α) + ηm ^ (2 * α) / (m - 1 : ℝ))) := by
  have hηm_pos : 0 < ηm := hη.trans_le hηm
  have hx_pos : 0 < x := hηm_pos.trans_le hx
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  rcases eq_or_lt_of_le hηm with rfl | hη_lt
  · have hconst : localR (paretoChainCdf m α η η) x = 1 := by
      rw [paretoChainCdf_def, localR_def]
      refine localRVal_eq_one_of_const fun j k ↦ ?_
      by_cases hj : j.val + 1 = m <;> by_cases hk : k.val + 1 = m <;> simp [hj, hk]
    rw [hconst, one_pow]; simp
  · have hF1 : cdf (paretoMeasure η α) x = 1 - (η / x) ^ α :=
      cdf_pareto_of_ge hη hα (hηm.trans hx)
    have hF2 : cdf (paretoMeasure ηm α) x = 1 - (ηm / x) ^ α :=
      cdf_pareto_of_ge hηm_pos hα hx
    have hηp : 0 < η ^ α := Real.rpow_pos_of_pos hη α
    have hηmp : 0 < ηm ^ α := Real.rpow_pos_of_pos hηm_pos α
    have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
    have hη_lt_x : η ^ α < x ^ α := Real.rpow_lt_rpow hη.le (hη_lt.trans_le hx) hα
    have hηm_le_x : ηm ^ α ≤ x ^ α := Real.rpow_le_rpow hηm_pos.le hx hα.le
    have hF1_pos : 0 < 1 - (η / x) ^ α := by
      rw [Real.div_rpow hη.le hx_pos.le, sub_pos, div_lt_one hxp]; exact hη_lt_x
    have hF2_nonneg : 0 ≤ 1 - (ηm / x) ^ α := by
      rw [Real.div_rpow hηm_pos.le hx_pos.le, sub_nonneg, div_le_one hxp]; exact hηm_le_x
    have hsum_pos :
        0 < (m - 1 : ℝ) * (1 - (η / x) ^ α) * (1 - (1 - (η / x) ^ α)) +
          (1 - (ηm / x) ^ α) * (1 - (1 - (ηm / x) ^ α)) := by
      have ht1 : 0 < (m - 1 : ℝ) * (1 - (η / x) ^ α) * (η / x) ^ α :=
        mul_pos (mul_pos hm1_pos hF1_pos) (Real.rpow_pos_of_pos (div_pos hη hx_pos) α)
      have ht2 : 0 ≤ (1 - (ηm / x) ^ α) * (ηm / x) ^ α :=
        mul_nonneg hF2_nonneg (Real.rpow_pos_of_pos (div_pos hηm_pos hx_pos) α).le
      linarith
    have hrad_nonneg :
        0 ≤ 1 + ((m - 1 : ℝ) * ((1 - (η / x) ^ α) - (1 - (ηm / x) ^ α)) ^ 2) /
          ((m : ℝ) * ((m - 1 : ℝ) * (1 - (η / x) ^ α) * (1 - (1 - (η / x) ^ α)) +
            (1 - (ηm / x) ^ α) * (1 - (1 - (ηm / x) ^ α)))) :=
      add_nonneg zero_le_one
        (div_nonneg (mul_nonneg hm1_pos.le (sq_nonneg _)) (mul_pos hm_pos hsum_pos).le)
    rw [paretoChainCdf_def, localR_singleDeviant hm, hF1, hF2, Real.sq_sqrt hrad_nonneg]
    congr 1
    have h2η : η ^ (2 * α) = (η ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hη.le, Real.rpow_two]
    have h2ηm : ηm ^ (2 * α) = (ηm ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul hηm_pos.le, Real.rpow_two]
    rw [Real.div_rpow hη.le hx_pos.le, Real.div_rpow hηm_pos.le hx_pos.le, h2η, h2ηm]
    have hd_pos :
        0 < (η ^ α + ηm ^ α / (m - 1 : ℝ)) * x ^ α -
          ((η ^ α) ^ 2 + (ηm ^ α) ^ 2 / (m - 1 : ℝ)) := by
      have hid :
          (η ^ α + ηm ^ α / (m - 1 : ℝ)) * x ^ α -
            ((η ^ α) ^ 2 + (ηm ^ α) ^ 2 / (m - 1 : ℝ)) =
          η ^ α * (x ^ α - η ^ α) + ηm ^ α * (x ^ α - ηm ^ α) / (m - 1 : ℝ) := by
        field_simp [hm1_pos.ne']; ring
      rw [hid]
      have ht1 : 0 < η ^ α * (x ^ α - η ^ α) := mul_pos hηp (sub_pos.mpr hη_lt_x)
      have ht2 : 0 ≤ ηm ^ α * (x ^ α - ηm ^ α) / (m - 1 : ℝ) :=
        div_nonneg (mul_nonneg hηmp.le (sub_nonneg.mpr hηm_le_x)) hm1_pos.le
      linarith
    have hd_left_ne :
        (m : ℝ) * ((m - 1 : ℝ) * (1 - η ^ α / x ^ α) * (1 - (1 - η ^ α / x ^ α)) +
          (1 - ηm ^ α / x ^ α) * (1 - (1 - ηm ^ α / x ^ α))) ≠ 0 := by
      rw [← Real.div_rpow hη.le hx_pos.le, ← Real.div_rpow hηm_pos.le hx_pos.le]
      exact (mul_pos hm_pos hsum_pos).ne'
    field_simp [hd_pos.ne', hd_left_ne, hm_pos.ne', hm1_pos.ne', hxp.ne']
    ring

/-- Exact value of $R(\eta_m)$ for shifted Pareto chains. -/
theorem localR_paretoChainCdf_at_etam {m : ℕ} (hm : 2 ≤ m) {α η ηm : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηm : η ≤ ηm) :
    localR (paretoChainCdf m α η ηm) ηm = √(1 + (1 / (m : ℝ)) * ((ηm / η) ^ α - 1)) := by
  rw [← Real.sqrt_sq (localR_nonneg _ _), localR_paretoChainCdf_sq_of_between hm hα hη hηm le_rfl]

private lemma localR_paretoChainCdf_le_at_etam {m : ℕ} (hm : 2 ≤ m) {α η ηm : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηm : η ≤ ηm) (x : ℝ) :
    localR (paretoChainCdf m α η ηm) x ≤ √(1 + (1 / (m : ℝ)) * ((ηm / η) ^ α - 1)) := by
  have hηm_pos : 0 < ηm := hη.trans_le hηm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  rw [← Real.sqrt_sq (localR_nonneg _ _)]
  refine Real.sqrt_le_sqrt ?_
  have hratio_ge1 : 1 ≤ (ηm / η) ^ α :=
    Real.one_le_rpow ((one_le_div hη).mpr hηm) hα.le
  rcases le_or_gt x η with hx1 | hx1
  · rw [localR_paretoChainCdf_sq_of_le hα hη hηm hx1]
    have : 0 ≤ (1 / (m : ℝ)) * ((ηm / η) ^ α - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hratio_ge1)
    linarith
  · rcases le_or_gt x ηm with hx2 | hx2
    · rw [localR_paretoChainCdf_sq_of_between hm hα hη hx1.le hx2]
      refine add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) (by positivity)) 1
      exact Real.rpow_le_rpow (div_nonneg (hη.le.trans hx1.le) hη.le)
        (div_le_div_of_nonneg_right hx2 hη.le) hα.le
    · rw [localR_paretoChainCdf_sq_of_ge hm hα hη hηm hx2.le]
      rw [← localR_paretoChainCdf_sq_of_between hm hα hη hηm le_rfl,
        localR_paretoChainCdf_sq_of_ge hm hα hη hηm le_rfl]
      rcases eq_or_lt_of_le hηm with rfl | hη_lt
      · simp
      · refine add_le_add_right ?_ 1
        have hηp : 0 < η ^ α := Real.rpow_pos_of_pos hη α
        have hηmp : 0 < ηm ^ α := Real.rpow_pos_of_pos hηm_pos α
        have hη_lt_ηm : η ^ α < ηm ^ α := Real.rpow_lt_rpow hη.le hη_lt hα
        have hηm_lt_x : ηm ^ α < x ^ α := Real.rpow_lt_rpow hηm_pos.le hx2 hα
        have h2η : η ^ (2 * α) = (η ^ α) ^ 2 := by
          rw [mul_comm, Real.rpow_mul hη.le, Real.rpow_two]
        have h2ηm : ηm ^ (2 * α) = (ηm ^ α) ^ 2 := by
          rw [mul_comm, Real.rpow_mul hηm_pos.le, Real.rpow_two]
        have hden_ηm_pos :
            0 < (η ^ α + ηm ^ α / (m - 1 : ℝ)) * ηm ^ α -
              (η ^ (2 * α) + ηm ^ (2 * α) / (m - 1 : ℝ)) := by
          rw [h2η, h2ηm]
          have hid :
              (η ^ α + ηm ^ α / (m - 1 : ℝ)) * ηm ^ α -
                ((η ^ α) ^ 2 + (ηm ^ α) ^ 2 / (m - 1 : ℝ)) =
              η ^ α * (ηm ^ α - η ^ α) := by field_simp [hm1_pos.ne']; ring
          rw [hid]
          exact mul_pos hηp (sub_pos.mpr hη_lt_ηm)
        have hden_le :
            (η ^ α + ηm ^ α / (m - 1 : ℝ)) * ηm ^ α -
              (η ^ (2 * α) + ηm ^ (2 * α) / (m - 1 : ℝ)) ≤
            (η ^ α + ηm ^ α / (m - 1 : ℝ)) * x ^ α -
              (η ^ (2 * α) + ηm ^ (2 * α) / (m - 1 : ℝ)) := by
          have hc : 0 < η ^ α + ηm ^ α / (m - 1 : ℝ) := by positivity
          nlinarith
        exact div_le_div_of_nonneg_left (by positivity) hden_ηm_pos hden_le

/-- Closed form of $R_\infty$ for shifted Pareto chains:
$R_\infty = \sqrt{1 + \frac{1}{m}\left((\eta_m / \eta)^\alpha - 1\right)}$. -/
theorem localRInf_paretoChainCdf {m : ℕ} (hm : 2 ≤ m) {α η ηm : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hηm : η ≤ ηm) :
    localRInf (paretoChainCdf m α η ηm) = √(1 + (1 / (m : ℝ)) * ((ηm / η) ^ α - 1)) := by
  rw [localRInf_def]
  have hle : ∀ y ∈ Set.range (localR (paretoChainCdf m α η ηm)),
      y ≤ √(1 + (1 / (m : ℝ)) * ((ηm / η) ^ α - 1)) := by
    rintro _ ⟨x, rfl⟩
    exact localR_paretoChainCdf_le_at_etam hm hα hη hηm x
  refine le_antisymm (csSup_le (Set.range_nonempty _) hle) ?_
  rw [← localR_paretoChainCdf_at_etam hm hα hη hηm]
  exact le_csSup ⟨_, hle⟩ ⟨ηm, rfl⟩

/-- Heavy-tail non-existence of the first moment for $\mathrm{Pareto}(\alpha, \eta)$ when
$0 < \alpha \le 1$. -/
theorem not_integrable_id_paretoChain {α η : ℝ} (hη : 0 < η) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ Integrable id (paretoMeasure η α) :=
  TauCeti.Probability.not_integrable_id_paretoMeasure hη hα0 hα1

/-- When $\eta_m = \eta$, $R_\infty = 1$ for shifted Pareto chains. -/
theorem localRInf_paretoChainCdf_self {m : ℕ} (hm : 2 ≤ m) {α η : ℝ}
    (hα : 0 < α) (hη : 0 < η) :
    localRInf (paretoChainCdf m α η η) = 1 := by
  rw [localRInf_paretoChainCdf hm hα hη le_rfl, div_self hη.ne', Real.one_rpow]
  norm_num

/-- Strict monotonicity of $r \mapsto \sqrt{1 + \frac{1}{m}(r^\alpha - 1)}$ in the threshold
ratio $r = \eta_m / \eta$ on $[1, \infty)$. -/
theorem strictMonoOn_paretoRInfFormula {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun r : ℝ ↦ √(1 + (1 / (m : ℝ)) * (r ^ α - 1))) (Set.Ici 1) := by
  intro r₁ hr₁ _ _ hlt
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hr1 : 1 ≤ r₁ := Set.mem_Ici.mp hr₁
  have hrpow_lt : r₁ ^ α < _ ^ α := Real.rpow_lt_rpow (by linarith) hlt hα
  have hrpow_ge1 : 1 ≤ r₁ ^ α := Real.one_le_rpow hr1 hα.le
  have hcoeff : 0 < 1 / (m : ℝ) := by positivity
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)

/-- Divergence of the Pareto $R_\infty$ formula to $+\infty$ as $\eta_m / \eta \to \infty$. -/
theorem tendsto_paretoRInfFormula_atTop {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ √(1 + (1 / (m : ℝ)) * (r ^ α - 1))) atTop atTop := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1 : Tendsto (fun r : ℝ ↦ r ^ α - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_rpow_atTop hα)
  have h2 : Tendsto (fun r : ℝ ↦ 1 + (1 / (m : ℝ)) * (r ^ α - 1)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) (Tendsto.const_mul_atTop (by positivity) h1)
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun _ hx ↦
      (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩
  exact hsqrt.comp h2

end ParetoExample

/-! ### 3. Appendix A.1 & Lemma D.4: Uniform vs. Laplace Chains and Sharp Repair -/

section UniformLaplaceExample

/-- Two-chain family with $F_1 = \mathcal{U}(-\sigma, \sigma)$ and
$F_2 = \mathcal{L}(0, \sigma / 2)$, sharing mean $0$ and excess mean over the median
$\sigma / 2$. -/
def unifLaplaceChainCdf (σ : ℝ) : Fin 2 → ℝ → ℝ :=
  ![(cdf (TauCeti.Probability.uniformMeasure (-σ) σ) : ℝ → ℝ),
    (cdf (TauCeti.Probability.laplaceMeasure 0 (σ / 2)) : ℝ → ℝ)]

/-- Two-chain family with $F_1 = \mathcal{U}(-2\sigma, 2\sigma)$ and $F_2 = \mathcal{L}(0, \sigma)$,
sharing mean $0$ and excess mean over the median $\sigma$. -/
def unifLaplaceA1ChainCdf (σ : ℝ) : Fin 2 → ℝ → ℝ :=
  ![(cdf (TauCeti.Probability.uniformMeasure (-2 * σ) (2 * σ)) : ℝ → ℝ),
    (cdf (TauCeti.Probability.laplaceMeasure 0 σ) : ℝ → ℝ)]

/-- Explicit formula for `unifLaplaceChainCdf`. -/
theorem unifLaplaceChainCdf_def (σ : ℝ) :
    unifLaplaceChainCdf σ =
      ![(cdf (TauCeti.Probability.uniformMeasure (-σ) σ) : ℝ → ℝ),
        (cdf (TauCeti.Probability.laplaceMeasure 0 (σ / 2)) : ℝ → ℝ)] :=
  (rfl)

/-- Explicit formula for `unifLaplaceA1ChainCdf`. -/
theorem unifLaplaceA1ChainCdf_def (σ : ℝ) :
    unifLaplaceA1ChainCdf σ =
      ![(cdf (TauCeti.Probability.uniformMeasure (-2 * σ) (2 * σ)) : ℝ → ℝ),
        (cdf (TauCeti.Probability.laplaceMeasure 0 σ) : ℝ → ℝ)] :=
  (rfl)

@[simp, grind =]
theorem unifLaplaceChainCdf_zero (σ : ℝ) :
    unifLaplaceChainCdf σ 0 = (cdf (TauCeti.Probability.uniformMeasure (-σ) σ) : ℝ → ℝ) :=
  (rfl)

@[simp, grind =]
theorem unifLaplaceChainCdf_one (σ : ℝ) :
    unifLaplaceChainCdf σ 1 = (cdf (TauCeti.Probability.laplaceMeasure 0 (σ / 2)) : ℝ → ℝ) :=
  (rfl)

@[simp, grind =]
theorem unifLaplaceA1ChainCdf_eq (σ : ℝ) :
    unifLaplaceA1ChainCdf σ = unifLaplaceChainCdf (2 * σ) := by
  have h1 : -2 * σ = -(2 * σ) := by ring
  have h2 : 2 * σ / 2 = σ := by ring
  ext j x
  fin_cases j
  · simp [unifLaplaceA1ChainCdf_def, h1]
  · simp [unifLaplaceA1ChainCdf_def, h2]

/-- Exact standardized squared profile $R_{\mathrm{prof}}^2(u)$ for the uniform--Laplace pair
$\mathcal{U}(-2, 2)$ vs. $\mathcal{L}(0, 1)$. -/
def unifLaplaceProfileSq (u : ℝ) : ℝ :=
  if 2 ≤ |u| then
    1 + Real.exp (-|u|) / (2 * (2 - Real.exp (-|u|)))
  else
    1 + (1 / 2) * (|u| / 2 - 1 + Real.exp (-|u|)) ^ 2 /
      (1 - u ^ 2 / 4 + Real.exp (-|u|) * (2 - Real.exp (-|u|)))

/-- Exact standardized profile $R_{\mathrm{prof}}(u) = \sqrt{R_{\mathrm{prof}}^2(u)}$. -/
def unifLaplaceProfile (u : ℝ) : ℝ :=
  √(unifLaplaceProfileSq u)

/-- Unrepaired intermediate squared profile $R_1^2(x)$ carrying an extra factor of $2$ before
$\exp(-|x|)(2 - \exp(-|x|))$ in the interior denominator for $|x| < 2$. -/
def paperUnifLaplaceR1Sq (x : ℝ) : ℝ :=
  if 2 ≤ |x| then
    1 + Real.exp (-|x|) / (2 * (2 - Real.exp (-|x|)))
  else
    1 + (1 / 2) * (|x| / 2 - 1 + Real.exp (-|x|)) ^ 2 /
      (1 - x ^ 2 / 4 + 2 * Real.exp (-|x|) * (2 - Real.exp (-|x|)))

/-- Explicit formula for `unifLaplaceProfileSq`. -/
theorem unifLaplaceProfileSq_def (u : ℝ) :
    unifLaplaceProfileSq u =
      if 2 ≤ |u| then
        1 + Real.exp (-|u|) / (2 * (2 - Real.exp (-|u|)))
      else
        1 + (1 / 2) * (|u| / 2 - 1 + Real.exp (-|u|)) ^ 2 /
          (1 - u ^ 2 / 4 + Real.exp (-|u|) * (2 - Real.exp (-|u|))) :=
  (rfl)

/-- Explicit formula for `unifLaplaceProfile`. -/
theorem unifLaplaceProfile_def (u : ℝ) :
    unifLaplaceProfile u = √(unifLaplaceProfileSq u) :=
  (rfl)

/-- Explicit formula for `paperUnifLaplaceR1Sq`. -/
theorem paperUnifLaplaceR1Sq_def (x : ℝ) :
    paperUnifLaplaceR1Sq x =
      if 2 ≤ |x| then
        1 + Real.exp (-|x|) / (2 * (2 - Real.exp (-|x|)))
      else
        1 + (1 / 2) * (|x| / 2 - 1 + Real.exp (-|x|)) ^ 2 /
          (1 - x ^ 2 / 4 + 2 * Real.exp (-|x|) * (2 - Real.exp (-|x|))) :=
  (rfl)

private lemma unifLaplaceChainCdf_eq_singleDeviant (σ : ℝ) :
    unifLaplaceChainCdf σ =
      singleDeviant 2 (cdf (TauCeti.Probability.uniformMeasure (-σ) σ))
        (cdf (TauCeti.Probability.laplaceMeasure 0 (σ / 2))) := by
  ext j x
  fin_cases j <;> simp [singleDeviant_apply]

private lemma cdf_laplaceMeasure_zero_neg {b : ℝ} (hb : 0 < b) (x : ℝ) :
    cdf (TauCeti.Probability.laplaceMeasure 0 b) (-x) =
      1 - cdf (TauCeti.Probability.laplaceMeasure 0 b) x := by
  rw [TauCeti.Probability.cdf_laplaceMeasure_eq hb, TauCeti.Probability.cdf_laplaceMeasure_eq hb]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ¬ (-x < 0) := by linarith
    simp [hx, h1]
  · simp; ring
  · have h1 : -x < 0 := by linarith
    have h2 : ¬ (x < 0) := by linarith
    simp [h1, h2]

private lemma cdf_laplaceMeasure_zero_of_nonneg {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    cdf (TauCeti.Probability.laplaceMeasure 0 b) x = 1 - Real.exp (-x / b) / 2 := by
  rw [TauCeti.Probability.cdf_laplaceMeasure_eq hb, ite_eq_right (not_lt.mpr hx)]
  simp

private lemma localR_unifLaplaceChainCdf_neg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    localR (unifLaplaceChainCdf σ) (-x) = localR (unifLaplaceChainCdf σ) x := by
  rw [unifLaplaceChainCdf_eq_singleDeviant]
  exact localR_singleDeviant_neg 2 (cdf_uniformMeasure_symm_neg hσ)
    (cdf_laplaceMeasure_zero_neg (by linarith)) x

private lemma localR_unifLaplaceChainCdf_abs {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    localR (unifLaplaceChainCdf σ) |x| = localR (unifLaplaceChainCdf σ) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, localR_unifLaplaceChainCdf_neg hσ]

private lemma exp_neg_abs_le_one (u : ℝ) : Real.exp (-|u|) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [abs_nonneg u]

/-- Exact evaluation of $R^2(x)$ for the uniform--Laplace pair
$\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{L}(0, \sigma / 2)$:
$R^2(x) = R_{\mathrm{prof}}^2(2x / \sigma)$. -/
theorem localR_unifLaplaceChainCdf_sq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    localR (unifLaplaceChainCdf σ) x ^ 2 = unifLaplaceProfileSq (2 * x / σ) := by
  rw [← localR_unifLaplaceChainCdf_abs hσ x]
  set u : ℝ := 2 * |x| / σ
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_abs : |2 * x / σ| = u := by
    dsimp [u]
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hσ]
  have hu_sq : (2 * x / σ) ^ 2 = u ^ 2 := by rw [← sq_abs (2 * x / σ), hu_abs]
  have hF2 : cdf (TauCeti.Probability.laplaceMeasure 0 (σ / 2)) |x| =
      1 - Real.exp (-u) / 2 := by
    rw [cdf_laplaceMeasure_zero_of_nonneg (by linarith) (abs_nonneg x)]
    have hexp : -|x| / (σ / 2) = -u := by dsimp [u]; field_simp [hσ.ne']
    rw [hexp]
  have he_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have he_le1 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  rw [unifLaplaceProfileSq_def, hu_abs, hu_sq]
  split_ifs with h2
  · have hσx : σ ≤ |x| := by
      dsimp [u] at h2
      have := (le_div_iff₀ hσ).mp h2
      linarith
    have hF1 : cdf (TauCeti.Probability.uniformMeasure (-σ) σ) |x| = 1 :=
      cdf_uniformMeasure_symm_of_ge hσ hσx
    have hF2_pos : 0 < cdf (TauCeti.Probability.laplaceMeasure 0 (σ / 2)) |x| := by
      rw [hF2]; linarith
    rw [unifLaplaceChainCdf_eq_singleDeviant,
      localR_singleDeviant_eq_at_end le_rfl hF1 hF2_pos (cdf_le_one _ _), hF2]
    norm_num only [Nat.cast_ofNat]
    rw [Real.sq_sqrt (add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith)))]
    congr 1
    have hden1 : (2 : ℝ) - Real.exp (-u) ≠ 0 := by linarith
    have hden2 : 1 - Real.exp (-u) / 2 ≠ 0 := by linarith
    field_simp [hden1, hden2]; ring
  · push Not at h2
    have hxσ : |x| ≤ σ := by
      dsimp [u] at h2
      have := (div_lt_iff₀ hσ).mp h2
      linarith
    have hF1 : cdf (TauCeti.Probability.uniformMeasure (-σ) σ) |x| = (1 + u / 2) / 2 := by
      rw [cdf_uniformMeasure_symm_of_abs_le hσ (by simpa using hxσ)]
      have : |x| / σ = u / 2 := by dsimp [u]; field_simp [hσ.ne']
      rw [this]
    have hden_pos : 0 < 1 - u ^ 2 / 4 + Real.exp (-u) * (2 - Real.exp (-u)) := by
      have h1u : 0 ≤ 1 - u ^ 2 / 4 := by nlinarith
      nlinarith
    have hden_left_pos :
        0 < (2 : ℝ) * (1 * ((1 + u / 2) / 2) * (1 - (1 + u / 2) / 2) +
          (1 - Real.exp (-u) / 2) * (1 - (1 - Real.exp (-u) / 2))) := by
      have hid :
          (2 : ℝ) * (1 * ((1 + u / 2) / 2) * (1 - (1 + u / 2) / 2) +
            (1 - Real.exp (-u) / 2) * (1 - (1 - Real.exp (-u) / 2))) =
          (1 - u ^ 2 / 4 + Real.exp (-u) * (2 - Real.exp (-u))) / 2 := by ring
      rw [hid]; linarith
    rw [unifLaplaceChainCdf_eq_singleDeviant, localR_singleDeviant le_rfl, hF1, hF2]
    norm_num only [Nat.cast_ofNat]
    rw [Real.sq_sqrt (add_nonneg zero_le_one (div_nonneg (by positivity) hden_left_pos.le))]
    congr 1
    field_simp [hden_pos.ne', hden_left_pos.ne']
    ring

/-- Repaired scaling identity for $\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{L}(0, \sigma / 2)$:
$R(x) = R_{\mathrm{prof}}(2x / \sigma)$ for all $\sigma > 0$ and $x \in \mathbb{R}$. -/
theorem localR_unifLaplaceChainCdf {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    localR (unifLaplaceChainCdf σ) x = unifLaplaceProfile (2 * x / σ) := by
  rw [unifLaplaceProfile_def, ← Real.sqrt_sq (localR_nonneg _ _),
    localR_unifLaplaceChainCdf_sq hσ x]

/-- Exact scaling identity for the parametrization $\mathcal{U}(-2\sigma, 2\sigma)$ vs.
$\mathcal{L}(0, \sigma)$: $R(x) = R_{\mathrm{prof}}(x / \sigma)$ for all $\sigma > 0$ and
$x \in \mathbb{R}$. -/
theorem localR_unifLaplaceA1ChainCdf {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    localR (unifLaplaceA1ChainCdf σ) x = unifLaplaceProfile (x / σ) := by
  rw [unifLaplaceA1ChainCdf_eq, localR_unifLaplaceChainCdf (by linarith)]
  have hdiv : 2 * x / (2 * σ) = x / σ := by field_simp [hσ.ne']
  rw [hdiv]

/-- Continuity of the repaired standardized profile $R_{\mathrm{prof}}^2(u)$ across $|u| = 2$
(and everywhere on $\mathbb{R}$). -/
theorem continuous_unifLaplaceProfileSq : Continuous unifLaplaceProfileSq := by
  have heq : unifLaplaceProfileSq = fun u ↦ localR (unifLaplaceChainCdf 2) u ^ 2 := by
    ext u
    rw [localR_unifLaplaceChainCdf_sq (by norm_num)]
    have h1 : (2 : ℝ) * u / 2 = u := by ring
    rw [h1]
  rw [heq]
  have hcont_unif : Continuous (cdf (TauCeti.Probability.uniformMeasure (-2 : ℝ) 2)) := by
    have hfun : (cdf (TauCeti.Probability.uniformMeasure (-2 : ℝ) 2) : ℝ → ℝ) =
        fun x ↦ max 0 (min 1 ((x + 2) / 4)) := by
      ext x
      rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
      split_ifs with h1 h2
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [hfun]; fun_prop
  have hcont_lap : Continuous (cdf (TauCeti.Probability.laplaceMeasure 0 (2 / 2 : ℝ))) := by
    have hfun : (cdf (TauCeti.Probability.laplaceMeasure 0 (2 / 2 : ℝ)) : ℝ → ℝ) =
        fun x ↦ if x ≤ 0 then Real.exp x / 2 else 1 - Real.exp (-x) / 2 := by
      ext x
      rw [TauCeti.Probability.cdf_laplaceMeasure_eq (by norm_num)]
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [hx, hx.le]
      · simp; ring
      · simp [not_lt.mpr hx.le, not_le.mpr hx]
    rw [hfun]
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ by
      rw [hx]; norm_num
  let μ : Fin 2 → Measure ℝ :=
    ![TauCeti.Probability.uniformMeasure (-2) 2, TauCeti.Probability.laplaceMeasure 0 (2 / 2)]
  have hcdf : unifLaplaceChainCdf 2 = fun j ↦ (cdf (μ j) : ℝ → ℝ) := by
    ext j x; fin_cases j <;> simp [μ]
  have hcont : ∀ j : Fin 2, Continuous (cdf (μ j)) := fun j ↦ by
    fin_cases j
    · exact hcont_unif
    · exact hcont_lap
  have hoverlap : ∃ x₀ : ℝ, ∀ j : Fin 2, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1 := by
    refine ⟨0, fun j ↦ ?_⟩
    fin_cases j
    · dsimp [μ]
      rw [cdf_uniformMeasure_symm_of_abs_le (by norm_num) (by norm_num)]
      norm_num
    · dsimp [μ]
      rw [cdf_laplaceMeasure_zero_of_nonneg (by norm_num) le_rfl]
      norm_num
  rw [hcdf]
  exact (continuous_localR_of_overlapping hcont hoverlap).pow 2

/-- Value of `unifLaplaceProfileSq` at $u = \pm 2$:
$R_{\mathrm{prof}}^2(2) = 1 + \frac{1}{2(2e^2 - 1)}$. -/
theorem unifLaplaceProfileSq_two :
    unifLaplaceProfileSq 2 = 1 + 1 / (2 * (2 * Real.exp 2 - 1)) := by
  rw [unifLaplaceProfileSq_def, ite_eq_left (by norm_num)]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [Real.exp_neg]
  have he : 0 < Real.exp 2 := Real.exp_pos 2
  have he1 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h1 : 2 - (Real.exp 2)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ he1]
  have h2 : 2 * Real.exp 2 - 1 ≠ 0 := by linarith
  field_simp [he.ne', h1, h2]

private lemma exp_two_lt_bound : Real.exp 2 < 7.4 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]; nlinarith

private lemma exp_neg_two_gt : (1 / 7.4 : ℝ) < Real.exp (-2) := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos 2) exp_two_lt_bound

private lemma exp_three_halves_gt_four : (4 : ℝ) < Real.exp (3 / 2) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma unifLaplaceProfileSq_le_two (u : ℝ) :
    unifLaplaceProfileSq u ≤ 1 + 1 / (2 * (2 * Real.exp 2 - 1)) := by
  rw [← unifLaplaceProfileSq_two]
  have he2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have he2_le1 : Real.exp (-2) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  have htwo_eq :
      unifLaplaceProfileSq 2 = 1 + Real.exp (-2) / (2 * (2 - Real.exp (-2))) := by
    rw [unifLaplaceProfileSq_def, ite_eq_left (by norm_num)]; norm_num
  set t := |u|
  have ht_nonneg : 0 ≤ t := abs_nonneg u
  rw [unifLaplaceProfileSq_def, ← sq_abs u]
  change (if 2 ≤ t then 1 + Real.exp (-t) / (2 * (2 - Real.exp (-t)))
      else 1 + (1 / 2) * (t / 2 - 1 + Real.exp (-t)) ^ 2 /
        (1 - t ^ 2 / 4 + Real.exp (-t) * (2 - Real.exp (-t)))) ≤
    unifLaplaceProfileSq 2
  split_ifs with h2
  · rw [htwo_eq]
    refine add_le_add_right ?_ 1
    have het_le : Real.exp (-t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have het_pos : 0 < Real.exp (-t) := Real.exp_pos _
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · push Not at h2
    have het_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have het_le1 : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have het_ge : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hD_ge_D2 :
        Real.exp (-2) * (2 - Real.exp (-2)) ≤
          1 - t ^ 2 / 4 + Real.exp (-t) * (2 - Real.exp (-t)) := by nlinarith
    have hD2_pos : 0 < Real.exp (-2) * (2 - Real.exp (-2)) := by nlinarith
    have hD_pos : 0 < 1 - t ^ 2 / 4 + Real.exp (-t) * (2 - Real.exp (-t)) :=
      hD2_pos.trans_le hD_ge_D2
    rcases le_or_gt (3 / 2 : ℝ) t with h32 | h32
    · rw [htwo_eq]
      refine add_le_add_right ?_ 1
      have hupper : t / 2 - 1 + Real.exp (-t) ≤ Real.exp (-2) := by
        have h1 : 1 - (2 - t) ≤ Real.exp (-(2 - t)) := by
          linarith [Real.add_one_le_exp (-(2 - t))]
        have hmul2 : Real.exp (2 - t) * Real.exp (-(2 - t)) = 1 := by
          rw [← Real.exp_add]; simp
        have hexp2 : Real.exp (2 - t) - 1 ≤ 2 * (2 - t) := by nlinarith
        have he2_lt : 2 * Real.exp (-2) < 1 / 2 := by
          have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have h4 : (4 : ℝ) < Real.exp 2 := by
            have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [this]; nlinarith
          rw [Real.exp_neg]
          have : (Real.exp 2)⁻¹ < 1 / 4 := by
            rw [one_div]; exact inv_strictAnti₀ (by norm_num) h4
          linarith
        have hdiv_ge : (2 : ℝ) ≤ 1 / (2 * Real.exp (-2)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hbound : Real.exp (2 - t) - 1 ≤ (2 - t) / (2 * Real.exp (-2)) := by
          have : 2 * (2 - t) ≤ (1 / (2 * Real.exp (-2))) * (2 - t) :=
            mul_le_mul_of_nonneg_right hdiv_ge (by linarith)
          linarith [show (1 / (2 * Real.exp (-2))) * (2 - t) = (2 - t) / (2 * Real.exp (-2)) by
            ring]
        have hmul3 : Real.exp (-t) = Real.exp (-2) * Real.exp (2 - t) := by
          rw [← Real.exp_add]; ring_nf
        have h4 := mul_le_mul_of_nonneg_left hbound he2_pos.le
        have hcancel : Real.exp (-2) * ((2 - t) / (2 * Real.exp (-2))) = (2 - t) / 2 := by
          field_simp [he2_pos.ne']
        rw [hmul3]; linarith
      have hlower : -Real.exp (-2) ≤ t / 2 - 1 + Real.exp (-t) := by
        linarith [lt_trans (by norm_num : (1 / 8 : ℝ) < 1 / 7.4) exp_neg_two_gt]
      have hsq_le : (t / 2 - 1 + Real.exp (-t)) ^ 2 ≤ Real.exp (-2) ^ 2 := by nlinarith
      have hstep1 :
          (1 / 2) * (t / 2 - 1 + Real.exp (-t)) ^ 2 /
            (1 - t ^ 2 / 4 + Real.exp (-t) * (2 - Real.exp (-t))) ≤
          (1 / 2) * Real.exp (-2) ^ 2 / (Real.exp (-2) * (2 - Real.exp (-2))) :=
        (div_le_div_of_nonneg_right (by linarith) hD_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hD2_pos hD_ge_D2)
      have hsimp :
          (1 / 2) * Real.exp (-2) ^ 2 / (Real.exp (-2) * (2 - Real.exp (-2))) =
            Real.exp (-2) / (2 * (2 - Real.exp (-2))) := by
        field_simp [he2_pos.ne', (show 2 - Real.exp (-2) ≠ 0 by linarith)]
      linarith
    · rw [unifLaplaceProfileSq_two]
      refine add_le_add_right ?_ 1
      have hlower_h : (Real.log 2 - 1) / 2 ≤ t / 2 - 1 + Real.exp (-t) := by
        have hexp_ge := Real.add_one_le_exp (Real.log 2 - t)
        have hmul : Real.exp (-t) = (1 / 2 : ℝ) * Real.exp (Real.log 2 - t) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg]; ring
        rw [hmul]; linarith
      have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hupper_h : t / 2 - 1 + Real.exp (-t) ≤ 0 := by
        have he32_lt : Real.exp (-(3 / 2 : ℝ)) < 1 / 4 := by
          rw [Real.exp_neg, one_div]
          exact inv_strictAnti₀ (by norm_num) exp_three_halves_gt_four
        have hexp_conv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(3 / 2 : ℝ)))
          (by linarith : (0 : ℝ) ≤ 1 - 2 * t / 3) (by linarith : (0 : ℝ) ≤ 2 * t / 3) (by ring)
        have hpt : (1 - 2 * t / 3) • (0 : ℝ) + (2 * t / 3) • (-(3 / 2 : ℝ)) = -t := by
          simp only [smul_eq_mul]; ring
        rw [hpt, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hexp_conv
        nlinarith
      have hsq_le : (t / 2 - 1 + Real.exp (-t)) ^ 2 ≤ (0.155 : ℝ) ^ 2 := by nlinarith
      have hD_ge : (7 / 16 : ℝ) ≤ 1 - t ^ 2 / 4 + Real.exp (-t) * (2 - Real.exp (-t)) := by
        nlinarith
      have hLHS_le :
          (1 / 2) * (t / 2 - 1 + Real.exp (-t)) ^ 2 /
            (1 - t ^ 2 / 4 + Real.exp (-t) * (2 - Real.exp (-t))) ≤
          (1 / 2) * (0.155 : ℝ) ^ 2 / (7 / 16) :=
        (div_le_div_of_nonneg_right (by linarith) hD_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD_ge)
      have hRHS_ge : (1 / (2 * (2 * 7.4 - 1)) : ℝ) ≤ 1 / (2 * (2 * Real.exp 2 - 1)) := by
        have hden_pos : 0 < 2 * (2 * Real.exp 2 - 1) := by
          linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith [exp_two_lt_bound])
      have hnum_cmp : (1 / 2) * (0.155 : ℝ) ^ 2 / (7 / 16) ≤ 1 / (2 * (2 * 7.4 - 1)) := by
        norm_num
      linarith

/-- Exact value $R(\sigma) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ for
$\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{L}(0, \sigma / 2)$. -/
theorem localR_unifLaplaceChainCdf_at_sigma {σ : ℝ} (hσ : 0 < σ) :
    localR (unifLaplaceChainCdf σ) σ = √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
  rw [localR_unifLaplaceChainCdf hσ σ, unifLaplaceProfile_def]
  have h2 : 2 * σ / σ = 2 := by field_simp [hσ.ne']
  rw [h2, unifLaplaceProfileSq_two]

/-- Exact value $R(-\sigma) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ for
$\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{L}(0, \sigma / 2)$. -/
theorem localR_unifLaplaceChainCdf_at_neg_sigma {σ : ℝ} (hσ : 0 < σ) :
    localR (unifLaplaceChainCdf σ) (-σ) = √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
  rw [localR_unifLaplaceChainCdf_neg hσ σ, localR_unifLaplaceChainCdf_at_sigma hσ]

/-- Exact scale-invariant supremum
$R_\infty = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ for $\mathcal{U}(-\sigma, \sigma)$ vs.
$\mathcal{L}(0, \sigma / 2)$. -/
theorem localRInf_unifLaplaceChainCdf {σ : ℝ} (hσ : 0 < σ) :
    localRInf (unifLaplaceChainCdf σ) = √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
  rw [localRInf_def]
  have hle : ∀ y ∈ Set.range (localR (unifLaplaceChainCdf σ)),
      y ≤ √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
    rintro _ ⟨x, rfl⟩
    rw [localR_unifLaplaceChainCdf hσ x, unifLaplaceProfile_def]
    exact Real.sqrt_le_sqrt (unifLaplaceProfileSq_le_two (2 * x / σ))
  refine le_antisymm (csSup_le (Set.range_nonempty _) hle) ?_
  rw [← localR_unifLaplaceChainCdf_at_sigma hσ]
  exact le_csSup ⟨_, hle⟩ ⟨σ, rfl⟩

/-- Exact scale-invariant supremum
$R_\infty = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ for the pair
$\mathcal{U}(-2\sigma, 2\sigma)$ vs. $\mathcal{L}(0, \sigma)$. -/
theorem localRInf_unifLaplaceA1ChainCdf {σ : ℝ} (hσ : 0 < σ) :
    localRInf (unifLaplaceA1ChainCdf σ) = √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
  rw [unifLaplaceA1ChainCdf_eq]
  exact localRInf_unifLaplaceChainCdf (by linarith)

/-- Counterexample showing that for $\mathcal{U}(-1, 1)$ vs. $\mathcal{L}(0, 1/2)$ ($\sigma = 1$)
at $x = 1$, $R(1)^2 = 1 + \frac{1}{2(2e^2 - 1)}$, whereas `paperUnifLaplaceR1Sq (1 / 1)` differs
from $R(1)^2$ and its square root differs from $\sqrt{1 + \frac{1}{2(2e^2 - 1)}}$. -/
theorem counterexample_lem_laplace_uniform_at_sigma :
    localR (unifLaplaceChainCdf 1) 1 ^ 2 = 1 + 1 / (2 * (2 * Real.exp 2 - 1)) ∧
      paperUnifLaplaceR1Sq (1 / 1) ≠ localR (unifLaplaceChainCdf 1) 1 ^ 2 ∧
      √(paperUnifLaplaceR1Sq 1) ≠ √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
  have hR1 : localR (unifLaplaceChainCdf 1) 1 ^ 2 = 1 + 1 / (2 * (2 * Real.exp 2 - 1)) := by
    rw [localR_unifLaplaceChainCdf_sq zero_lt_one]
    norm_num [unifLaplaceProfileSq_two]
  have hlt : paperUnifLaplaceR1Sq 1 < 1 + 1 / (2 * (2 * Real.exp 2 - 1)) := by
    rw [paperUnifLaplaceR1Sq_def, ite_eq_right (by norm_num)]
    norm_num only [abs_one, one_pow]
    have he1_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hem1_gt : (1 / 2.72 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he1_lt
    have hem1_lt : Real.exp (-1) < 1 / 2.71 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he1_gt
    have hnum_lt : (1 / 2 - 1 + Real.exp (-1)) ^ 2 < (0.14 : ℝ) ^ 2 := by nlinarith
    have hden_ge : (1 : ℝ) < 1 - 1 / 4 + 2 * Real.exp (-1) * (2 - Real.exp (-1)) := by nlinarith
    have hfrac_lt :
        (1 / 2) * (1 / 2 - 1 + Real.exp (-1)) ^ 2 /
          (1 - 1 / 4 + 2 * Real.exp (-1) * (2 - Real.exp (-1))) <
        (1 / 2) * (0.14 : ℝ) ^ 2 / 1 :=
      (div_lt_div_of_pos_right (by linarith) (by linarith)).trans_le
        (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hden_ge.le)
    have hRHS_ge : (1 / (2 * (2 * 7.4 - 1)) : ℝ) < 1 / (2 * (2 * Real.exp 2 - 1)) := by
      have hden_pos : 0 < 2 * (2 * Real.exp 2 - 1) := by
        linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
      exact div_lt_div_of_pos_left (by norm_num) hden_pos (by linarith [exp_two_lt_bound])
    have hcmp : (1 / 2) * (0.14 : ℝ) ^ 2 / 1 < 1 / (2 * (2 * 7.4 - 1)) := by norm_num
    linarith
  have hsqrt_ne : √(paperUnifLaplaceR1Sq 1) ≠ √(1 + 1 / (2 * (2 * Real.exp 2 - 1))) := by
    have hnonneg : 0 ≤ paperUnifLaplaceR1Sq 1 := by
      rw [paperUnifLaplaceR1Sq_def, ite_eq_right (by norm_num)]
      norm_num only [abs_one, one_pow]
      have he_pos : 0 < Real.exp (-1) := Real.exp_pos _
      have he_le1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      have hden : 0 < (3 / 4 : ℝ) + 2 * Real.exp (-1) * (2 - Real.exp (-1)) := by nlinarith
      exact add_nonneg zero_le_one (div_nonneg (by positivity) hden.le)
    exact (Real.sqrt_lt_sqrt hnonneg hlt).ne
  refine ⟨hR1, ?_, hsqrt_ne⟩
  rw [div_one, hR1]
  exact hlt.ne

/-- Counterexample isolating the extraneous factor of $2$ in the interior denominator of
`paperUnifLaplaceR1Sq`: even for the scale $\mathcal{U}(-2, 2)$ vs. $\mathcal{L}(0, 1)$, at $x = 1$
one has $R(1)^2 \ne \mathrm{paperUnifLaplaceR1Sq}(1)$. -/
theorem counterexample_lem_laplace_uniform_a1_interior :
    localR (unifLaplaceChainCdf 2) 1 ^ 2 ≠ paperUnifLaplaceR1Sq 1 := by
  rw [localR_unifLaplaceChainCdf_sq (by norm_num)]
  have harg : (2 : ℝ) * 1 / 2 = 1 := by norm_num
  rw [harg, unifLaplaceProfileSq_def, paperUnifLaplaceR1Sq_def, ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  norm_num only [abs_one, one_pow]
  have he1_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hem1_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hem1_lt : Real.exp (-1) < 1 / 2.71 := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he1_gt
  have hnum_pos : 0 < (1 / 2) * (1 / 2 - 1 + Real.exp (-1)) ^ 2 := by
    have hne : 1 / 2 - 1 + Real.exp (-1) ≠ 0 := by linarith
    positivity
  have hd1_pos : 0 < 1 - 1 / 4 + Real.exp (-1) * (2 - Real.exp (-1)) := by nlinarith
  have hd_lt :
      1 - 1 / 4 + Real.exp (-1) * (2 - Real.exp (-1)) <
        1 - 1 / 4 + 2 * Real.exp (-1) * (2 - Real.exp (-1)) := by nlinarith
  have hgt :
      (1 / 2) * (1 / 2 - 1 + Real.exp (-1)) ^ 2 /
          (1 - 1 / 4 + 2 * Real.exp (-1) * (2 - Real.exp (-1))) <
        (1 / 2) * (1 / 2 - 1 + Real.exp (-1)) ^ 2 /
          (1 - 1 / 4 + Real.exp (-1) * (2 - Real.exp (-1))) :=
    div_lt_div_of_pos_left hnum_pos hd1_pos hd_lt
  linarith

end UniformLaplaceExample

/-! ### 4. Section 4 Example 6: Stationary AR(1) Gaussian Chains and Shared Medians -/

section AR1GaussianExample

/-- Stationary variance $\sigma^2 / (1 - \rho^2) \in \mathbb{R}_{\ge 0}$ of the Gaussian AR(1)
process $\theta_{i+1} = \rho \theta_i + \varepsilon_i$ with
$\varepsilon_i \sim \mathcal{N}(0, \sigma^2)$. -/
def ar1StationaryVar (ρ σ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ ^ 2 / (1 - ρ ^ 2))

/-- Stationary Gaussian distribution $\mathcal{N}(0, \sigma^2 / (1 - \rho^2))$ of the AR(1)
process. -/
def ar1StationaryLaw (ρ σ : ℝ) : Measure ℝ :=
  gaussianReal 0 (ar1StationaryVar ρ σ)

/-- Tuple of $m$ stationary AR(1) Gaussian cumulative distribution functions in which $m - 1$
chains have innovation scale $\sigma$ and the $m$-th chain has innovation scale $\sigma_m$. -/
def ar1ChainCdf (m : ℕ) (ρ σ σm : ℝ) : Fin m → ℝ → ℝ :=
  singleDeviant m (cdf (ar1StationaryLaw ρ σ)) (cdf (ar1StationaryLaw ρ σm))

/-- Explicit formula for `ar1StationaryVar`. -/
theorem ar1StationaryVar_def (ρ σ : ℝ) :
    ar1StationaryVar ρ σ = Real.toNNReal (σ ^ 2 / (1 - ρ ^ 2)) :=
  (rfl)

/-- Explicit formula for `ar1StationaryLaw`. -/
theorem ar1StationaryLaw_def (ρ σ : ℝ) :
    ar1StationaryLaw ρ σ = gaussianReal 0 (ar1StationaryVar ρ σ) :=
  (rfl)

/-- Explicit formula for `ar1ChainCdf`. -/
theorem ar1ChainCdf_def (m : ℕ) (ρ σ σm : ℝ) :
    ar1ChainCdf m ρ σ σm =
      singleDeviant m (cdf (ar1StationaryLaw ρ σ)) (cdf (ar1StationaryLaw ρ σm)) :=
  (rfl)

@[simp, grind =]
theorem ar1ChainCdf_apply (m : ℕ) (ρ σ σm : ℝ) (j : Fin m) (x : ℝ) :
    ar1ChainCdf m ρ σ σm j x =
      if j.val + 1 = m then cdf (ar1StationaryLaw ρ σm) x else cdf (ar1StationaryLaw ρ σ) x := by
  simp [ar1ChainCdf_def]

@[simp, grind =]
theorem ar1StationaryVar_coe {ρ σ : ℝ} (hρ : |ρ| < 1) :
    (ar1StationaryVar ρ σ : ℝ) = σ ^ 2 / (1 - ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  rw [ar1StationaryVar_def, Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) h1.le)]

/-- The stationary AR(1) variance $\sigma^2 / (1 - \rho^2)$ is strictly positive whenever
$|\rho| < 1$ and $\sigma > 0$. -/
theorem ar1StationaryVar_ne_zero {ρ σ : ℝ} (hρ : |ρ| < 1) (hσ : 0 < σ) :
    ar1StationaryVar ρ σ ≠ 0 := by
  intro h0
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hpos : 0 < (ar1StationaryVar ρ σ : ℝ) := by
    rw [ar1StationaryVar_coe hρ]
    exact div_pos (sq_pos_of_pos hσ) h1
  rw [h0, NNReal.coe_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Stationarity of $\mathcal{N}(0, \sigma^2 / (1 - \rho^2))$ under the AR(1) transition
$\theta' = \rho \theta + \varepsilon$: if $\theta \sim \mathcal{N}(0, \sigma^2 / (1 - \rho^2))$
and $\varepsilon \sim \mathcal{N}(0, \sigma^2)$ are independent with $|\rho| < 1$,
then $\rho \theta + \varepsilon \sim \mathcal{N}(0, \sigma^2 / (1 - \rho^2))$. -/
theorem ar1_stationary_law_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ σ : ℝ} (hρ : |ρ| < 1) {θ ε : Ω → ℝ}
    (hind : IndepFun θ ε P)
    (hθ : HasLaw θ (ar1StationaryLaw ρ σ) P)
    (hε : HasLaw ε (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ ρ * θ ω + ε ω) (ar1StationaryLaw ρ σ) P := by
  have hρθ :
      HasLaw (fun ω ↦ ρ * θ ω)
        (gaussianReal (ρ * 0) (⟨ρ ^ 2, sq_nonneg ρ⟩ * ar1StationaryVar ρ σ)) P :=
    gaussianReal_const_mul hθ ρ
  have hind' : IndepFun (fun ω ↦ ρ * θ ω) ε P :=
    hind.comp (measurable_const_mul ρ) measurable_id
  have hmap :
      P.map (fun ω ↦ ρ * θ ω + ε ω) =
        gaussianReal (ρ * 0 + 0)
          (⟨ρ ^ 2, sq_nonneg ρ⟩ * ar1StationaryVar ρ σ + ⟨σ ^ 2, sq_nonneg σ⟩) :=
    gaussianReal_add_gaussianReal_of_indepFun hind' hρθ hε
  have hvar :
      ⟨ρ ^ 2, sq_nonneg ρ⟩ * ar1StationaryVar ρ σ + ⟨σ ^ 2, sq_nonneg σ⟩ =
        ar1StationaryVar ρ σ := by
    apply Subtype.ext
    change ρ ^ 2 * (ar1StationaryVar ρ σ : ℝ) + σ ^ 2 = (ar1StationaryVar ρ σ : ℝ)
    rw [ar1StationaryVar_coe hρ]
    have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hρ]
    field_simp [h1]
    ring
  refine ⟨hρθ.aemeasurable.add hε.aemeasurable, ?_⟩
  rw [hmap, hvar, mul_zero, add_zero, ar1StationaryLaw_def]

/-- Shared-median identity: if all $m$ chains share the same median $x_0$ (meaning
$F_j(x_0) = 1 / 2$ for every $j$), then $R(x_0) = 1$. -/
theorem localR_eq_one_of_shared_median {m : ℕ} {F : Fin m → ℝ → ℝ} {x₀ : ℝ}
    (hmed : ∀ j : Fin m, F j x₀ = 1 / 2) :
    localR F x₀ = 1 := by
  rw [localR_def]
  exact localRVal_eq_one_of_const fun j k ↦ (hmed j).trans (hmed k).symm

/-- For stationary Gaussian AR(1) chains with any positive noise scales $\sigma, \sigma_m$ and
$|\rho| < 1$, all chains share median $0$, hence $R(0) = 1$. -/
theorem localR_ar1ChainCdf_zero {m : ℕ} {ρ σ σm : ℝ}
    (hρ : |ρ| < 1) (hσ : 0 < σ) (hσm : 0 < σm) :
    localR (ar1ChainCdf m ρ σ σm) 0 = 1 := by
  refine localR_eq_one_of_shared_median fun j ↦ ?_
  rw [ar1ChainCdf_def, singleDeviant_apply, ar1StationaryLaw_def, ar1StationaryLaw_def]
  split_ifs
  · exact TauCeti.Probability.cdf_gaussianReal_self 0 (ar1StationaryVar_ne_zero hρ hσm)
  · exact TauCeti.Probability.cdf_gaussianReal_self 0 (ar1StationaryVar_ne_zero hρ hσ)

/-- Although $R(0) = 1$ due to the shared median at $0$, whenever $m \ge 2$, $|\rho| < 1$, and
$\sigma \ne \sigma_m$ ($\sigma, \sigma_m > 0$), the supremum diagnostic strictly detects
non-convergence: $1 < R_\infty$. -/
theorem one_lt_localRInf_ar1ChainCdf {m : ℕ} (hm : 2 ≤ m) {ρ σ σm : ℝ}
    (hρ : |ρ| < 1) (hσ : 0 < σ) (hσm : 0 < σm) (hne : σ ≠ σm) :
    1 < localRInf (ar1ChainCdf m ρ σ σm) := by
  have : NeZero m := ⟨by omega⟩
  have hv1 : ar1StationaryVar ρ σ ≠ 0 := ar1StationaryVar_ne_zero hρ hσ
  have hv2 : ar1StationaryVar ρ σm ≠ 0 := ar1StationaryVar_ne_zero hρ hσm
  let μ : Fin m → Measure ℝ :=
    fun j ↦ if j.val + 1 = m then ar1StationaryLaw ρ σm else ar1StationaryLaw ρ σ
  have hcdf_eq : ar1ChainCdf m ρ σ σm = fun j ↦ (cdf (μ j) : ℝ → ℝ) := by
    ext j x
    by_cases hj : j.val + 1 = m <;> simp [μ, hj]
  have hcont : ∀ j : Fin m, Continuous (cdf (μ j)) := fun j ↦ by
    dsimp [μ]
    split_ifs
    · rw [ar1StationaryLaw_def]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv2 x).continuousAt
    · rw [ar1StationaryLaw_def]
      exact continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv1 x).continuousAt
  have hoverlap : ∃ x₀ : ℝ, ∀ j : Fin m, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1 := by
    refine ⟨0, fun j ↦ ?_⟩
    dsimp [μ]
    split_ifs
    · rw [ar1StationaryLaw_def, TauCeti.Probability.cdf_gaussianReal_self 0 hv2]; norm_num
    · rw [ar1StationaryLaw_def, TauCeti.Probability.cdf_gaussianReal_self 0 hv1]; norm_num
  have hbdd : BddAbove (Set.range (localR (ar1ChainCdf m ρ σ σm))) := by
    rw [hcdf_eq]
    exact bddAbove_range_localR_of_overlapping hcont hoverlap
  have hv_ne : (ar1StationaryVar ρ σ : ℝ) ≠ (ar1StationaryVar ρ σm : ℝ) := by
    rw [ar1StationaryVar_coe hρ, ar1StationaryVar_coe hρ]
    intro heq
    have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hρ]
    have hsq : σ ^ 2 = σm ^ 2 := by
      have hmul := congrArg (· * (1 - ρ ^ 2)) heq
      rwa [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h1] at hmul
    exact hne (by nlinarith)
  have hcdf_ne_one : cdf (ar1StationaryLaw ρ σ) 1 ≠ cdf (ar1StationaryLaw ρ σm) 1 := by
    rw [ar1StationaryLaw_def, ar1StationaryLaw_def,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv1,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv2]
    intro heq
    have harg := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective heq
    simp only [sub_zero, one_div] at harg
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) (inv_injective harg)
    rw [Real.sq_sqrt (NNReal.coe_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg _)] at hsq
    exact hv_ne hsq
  have hgt_at_one : 1 < localR (ar1ChainCdf m ρ σ σm) 1 := by
    rw [ar1ChainCdf_def, localR_singleDeviant hm]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
    have h1_pos : 0 < cdf (ar1StationaryLaw ρ σ) 1 :=
      ar1StationaryLaw_def ρ σ ▸ TauCeti.Probability.cdf_gaussianReal_pos 0 hv1 1
    have h1_lt1 : cdf (ar1StationaryLaw ρ σ) 1 < 1 :=
      ar1StationaryLaw_def ρ σ ▸ TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv1 1
    have h2_pos : 0 < cdf (ar1StationaryLaw ρ σm) 1 :=
      ar1StationaryLaw_def ρ σm ▸ TauCeti.Probability.cdf_gaussianReal_pos 0 hv2 1
    have h2_lt1 : cdf (ar1StationaryLaw ρ σm) 1 < 1 :=
      ar1StationaryLaw_def ρ σm ▸ TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv2 1
    have hnum_pos :
        0 < (m - 1 : ℝ) * (cdf (ar1StationaryLaw ρ σ) 1 - cdf (ar1StationaryLaw ρ σm) 1) ^ 2 :=
      mul_pos hm1_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hcdf_ne_one))
    have hden_pos :
        0 < (m : ℝ) * ((m - 1 : ℝ) * cdf (ar1StationaryLaw ρ σ) 1 *
            (1 - cdf (ar1StationaryLaw ρ σ) 1) +
            cdf (ar1StationaryLaw ρ σm) 1 * (1 - cdf (ar1StationaryLaw ρ σm) 1)) :=
      mul_pos hm_pos (add_pos (mul_pos (mul_pos hm1_pos h1_pos) (sub_pos.mpr h1_lt1))
        (mul_pos h2_pos (sub_pos.mpr h2_lt1)))
    have hfrac_pos := div_pos hnum_pos hden_pos
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  rw [localRInf_def]
  exact hgt_at_one.trans_le (le_csSup hbdd ⟨1, rfl⟩)

end AR1GaussianExample

end Papers.arxiv_2205_06694

end
