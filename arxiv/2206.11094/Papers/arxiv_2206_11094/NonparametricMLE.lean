module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2206_11094.GeometricChiSquared
public import Papers.arxiv_2206_11094.OddChiSqMixture
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.StrongLaw

/-!
# Nonparametric Maximum Likelihood Estimation and the EM Algorithm

Formalization of the nonparametric maximum likelihood estimator (NPMLE), the EM algorithm, the
support truncation bound, the normal-location squared deconvolution representation, and strong
consistency of the NPMLE for odd-degree central chi-squared mixtures from Subsection 5.5
(`\label{subsec:NPMLE}`, lines 1199–1304) of Ludwig Baringhaus and Rudolf Grübel, *Discrete
mixture representations of parametric distribution families: geometry and statistics*
(`arXiv:2206.11094v1`).

## Main declarations

- **Simplex and log-likelihoods**: `IsProbSimplex`, `isProbSimplex_def`, `isProbSimplex_iff`,
  `isProbSimplex_single`, `oddChiSqMixtureHull_eq_discreteMixtureHull`,
  `oddChiSqMixturePDFReal_pos_of_isProbSimplex`, `oddChiSqLogLikelihood`,
  `oddChiSqLogLikelihood_def`, `oddChiSqCompleteLogLikelihood`,
  `oddChiSqCompleteLogLikelihood_def`, `oddChiSqCompleteLogLikelihood_eq_add`.
- **Two-stage joint law, EM algorithm, and Gibbs maximization**: `oddChiSqJointMeasure`,
  `oddChiSqJointMeasure_def`, `oddChiSqJointMeasure_eq_withDensity`,
  `oddChiSqJointMeasure_fst`, `oddChiSqResponsibility`, `oddChiSqResponsibility_def`,
  `oddChiSqMixturePDFReal_mul_responsibility`,
  `oddChiSqResponsibility_eq_pow_div_doubleFactorial`, `hasSum_oddChiSqResponsibility`,
  `isProbSimplex_oddChiSqResponsibility`, `oddChiSqEMStep`, `oddChiSqEMStep_def`,
  `isProbSimplex_oddChiSqEMStep`, `sum_tsum_oddChiSqResponsibility_mul_eq`,
  `gibbs_tsum_mul_log_le`, `gibbs_tsum_mul_log_eq_iff`, `oddChiSqLogLikelihood_le_emStep`,
  `not_isProbSimplex_emStep_printed_lower_index_one`.
- **Truncation and NPMLE existence**: `chiSquaredPDFReal_odd_pred_div`,
  `chiSquaredPDFReal_odd_pred_div_eq_gamma`, `npmleCutoff`, `npmleCutoff_def`,
  `chiSquaredPDFReal_odd_le_of_npmleCutoff_le`, `truncateSimplex`, `truncateSimplex_def`,
  `isProbSimplex_truncateSimplex`, `oddChiSqLogLikelihood_le_truncateSimplex`, `IsNPMLE`,
  `isNPMLE_def`, `isNPMLE_iff`, `exists_isNPMLE_oddChiSq`.
- **Deconvolution and Geometric mixture**: `hasLaw_add_sq_oddChiSqMixtureMeasure`,
  `mixedPoisson_sqrt_two_mul_expMeasure_eq_geometric`, `hasLaw_add_sqrt_two_mul_expMeasure_sq`,
  `mixedPoisson_two_mul_sqrt_expMeasure_ne_geometric`.
- **Strong consistency**: `tendsto_npmle_oddChiSq_ae`, `tendsto_npmle_oddChiSq_ae_of_iid`.

## Source correspondence

Source: `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
- Subsection 5.5 (`\label{subsec:NPMLE}`, lines 1201–1228), Eqs. `(27)`–`(28)` (`\label{eq:llX}`,
  `\label{eq:llXY}`): `IsProbSimplex`, `oddChiSqMixtureHull_eq_discreteMixtureHull`,
  `oddChiSqLogLikelihood`, `oddChiSqCompleteLogLikelihood`,
  `oddChiSqCompleteLogLikelihood_eq_add`.
- Subsection 5.5 (`lines 1229–1252`), Eq. `(29)` (`\label{eq:EMstep}`): `oddChiSqJointMeasure`,
  `oddChiSqJointMeasure_eq_withDensity`, `oddChiSqJointMeasure_fst`, `oddChiSqResponsibility`,
  `oddChiSqMixturePDFReal_mul_responsibility`,
  `oddChiSqResponsibility_eq_pow_div_doubleFactorial`, `hasSum_oddChiSqResponsibility`,
  `oddChiSqEMStep`, `isProbSimplex_oddChiSqEMStep`, `sum_tsum_oddChiSqResponsibility_mul_eq`,
  `gibbs_tsum_mul_log_le`, `gibbs_tsum_mul_log_eq_iff`, `oddChiSqLogLikelihood_le_emStep`,
  `not_isProbSimplex_emStep_printed_lower_index_one`.
- Subsection 5.5 (`lines 1252–1264, 1299–1300`): `chiSquaredPDFReal_odd_pred_div`,
  `chiSquaredPDFReal_odd_pred_div_eq_gamma`, `npmleCutoff`,
  `chiSquaredPDFReal_odd_le_of_npmleCutoff_le`, `truncateSimplex`,
  `isProbSimplex_truncateSimplex`, `oddChiSqLogLikelihood_le_truncateSimplex`, `IsNPMLE`,
  `exists_isNPMLE_oddChiSq`.
- Subsection 5.5 (`lines 1280–1294`): `hasLaw_add_sq_oddChiSqMixtureMeasure`,
  `mixedPoisson_sqrt_two_mul_expMeasure_eq_geometric`, `hasLaw_add_sqrt_two_mul_expMeasure_sq`,
  `mixedPoisson_two_mul_sqrt_expMeasure_ne_geometric`.
- Subsection 5.5 (`lines 1296–1303`, Pfanzagl 1988, Theorem 5.3): `tendsto_npmle_oddChiSq_ae`,
  `tendsto_npmle_oddChiSq_ae_of_iid`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology Nat ProbabilityTheory

/-! ### 1. Probability simplex and log-likelihood functions -/

section SimplexAndLikelihood

/-- Probability mass functions on `ℕ`: nonnegative sequences summing to `1`. -/
def IsProbSimplex (p : ℕ → ℝ) : Prop := (∀ k, 0 ≤ p k) ∧ HasSum p 1

/-- Definitional equality for `IsProbSimplex`. -/
lemma isProbSimplex_def (p : ℕ → ℝ) : IsProbSimplex p = ((∀ k, 0 ≤ p k) ∧ HasSum p 1) := by rfl

/-- Characterization of membership in `IsProbSimplex`. -/
@[simp, grind =]
theorem isProbSimplex_iff {p : ℕ → ℝ} : IsProbSimplex p ↔ (∀ k, 0 ≤ p k) ∧ HasSum p 1 := by
  exact Iff.rfl

private lemma IsProbSimplex.nonneg {p : ℕ → ℝ} (hp : IsProbSimplex p) (k : ℕ) : 0 ≤ p k := hp.1 k
private lemma IsProbSimplex.hasSum {p : ℕ → ℝ} (hp : IsProbSimplex p) : HasSum p 1 := hp.2
private lemma IsProbSimplex.summable {p : ℕ → ℝ} (hp : IsProbSimplex p) : Summable p :=
  hp.2.summable
private lemma IsProbSimplex.tsum_eq_one {p : ℕ → ℝ} (hp : IsProbSimplex p) : ∑' k : ℕ, p k = 1 :=
  hp.2.tsum_eq
private lemma IsProbSimplex.le_one {p : ℕ → ℝ} (hp : IsProbSimplex p) (k : ℕ) : p k ≤ 1 :=
  (hp.summable.le_tsum k fun j _ ↦ hp.nonneg j).trans_eq hp.tsum_eq_one

/-- Every Dirac coordinate weight `Pi.single r 1` belongs to `IsProbSimplex`. -/
theorem isProbSimplex_single (r : ℕ) : IsProbSimplex (Pi.single r 1) :=
  ⟨(isFiniteSupportMixWeights_single r).nonneg, (isFiniteSupportMixWeights_single r).hasSum⟩

/-- Odd chi-squared mixtures over `IsProbSimplex` coincide with the discrete mixture hull of
`k ↦ chiSquaredMeasure (2 * k + 1)`. -/
theorem oddChiSqMixtureHull_eq_discreteMixtureHull :
    {P : Measure ℝ | ∃ p, IsProbSimplex p ∧ P = oddChiSqMixtureMeasure p} =
      discreteMixtureHull (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) := by
  ext P; constructor
  · rintro ⟨p, ⟨hp0, hp1⟩, hP⟩; exact ⟨p, hp0, hp1, oddChiSqMixtureMeasure_def p ▸ hP⟩
  · rintro ⟨p, hp0, hp1, hP⟩; exact ⟨p, ⟨hp0, hp1⟩, (oddChiSqMixtureMeasure_def p).symm ▸ hP⟩

/-- Strict positivity of `oddChiSqMixturePDFReal p x` on `(0, ∞)` for `IsProbSimplex p`. -/
theorem oddChiSqMixturePDFReal_pos_of_isProbSimplex {p : ℕ → ℝ} (hp : IsProbSimplex p)
    {x : ℝ} (hx : 0 < x) : 0 < oddChiSqMixturePDFReal p x := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 0 < p k₀ := by
    by_contra! hall
    exact one_ne_zero (hp.tsum_eq_one.symm.trans
      (by simp [fun k ↦ le_antisymm (hall k) (hp.nonneg k)]))
  exact (summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum)
    x).tsum_pos (fun k ↦ mul_nonneg (hp.nonneg k) (chiSquaredPDFReal_nonneg (by positivity) x))
    k₀ (mul_pos hk₀ (chiSquaredPDFReal_odd_pos k₀ hx))

/-- Observed-data log-likelihood `L_X(p) = ∑ i, log (∑' k, p_k g_k(x_i))` for sample `x`. -/
def oddChiSqLogLikelihood {n : ℕ} (x : Fin n → ℝ) (p : ℕ → ℝ) : ℝ :=
  ∑ i, Real.log (oddChiSqMixturePDFReal p (x i))

/-- Definitional equality for `oddChiSqLogLikelihood`. -/
lemma oddChiSqLogLikelihood_def {n : ℕ} (x : Fin n → ℝ) (p : ℕ → ℝ) :
    oddChiSqLogLikelihood x p = ∑ i, Real.log (oddChiSqMixturePDFReal p (x i)) := by rfl

/-- Complete-data log-likelihood `L_{X,Y}(p) = ∑ i, log (p_{y_i} g_{y_i}(x_i))`. -/
def oddChiSqCompleteLogLikelihood {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ i, Real.log (p (y i) * chiSquaredPDFReal (2 * (y i : ℝ) + 1) (x i))

/-- Definitional equality for `oddChiSqCompleteLogLikelihood`. -/
lemma oddChiSqCompleteLogLikelihood_def {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℕ) (p : ℕ → ℝ) :
    oddChiSqCompleteLogLikelihood x y p =
      ∑ i, Real.log (p (y i) * chiSquaredPDFReal (2 * (y i : ℝ) + 1) (x i)) := by rfl

/-- Decomposition of `oddChiSqCompleteLogLikelihood` into `∑ i, log (p (y i))` plus the
parameter-free term `∑ i, log (g_{y_i}(x_i))` when `p (y i) > 0` and `x i > 0`. -/
theorem oddChiSqCompleteLogLikelihood_eq_add {n : ℕ} {x : Fin n → ℝ} {y : Fin n → ℕ}
    {p : ℕ → ℝ} (hx : ∀ i, 0 < x i) (hp : ∀ i, 0 < p (y i)) :
    oddChiSqCompleteLogLikelihood x y p = (∑ i, Real.log (p (y i))) +
      ∑ i, Real.log (chiSquaredPDFReal (2 * (y i : ℝ) + 1) (x i)) := by
  rw [oddChiSqCompleteLogLikelihood_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    Real.log_mul (hp i).ne' (chiSquaredPDFReal_odd_pos (y i) (hx i)).ne'

end SimplexAndLikelihood

/-! ### 2. Two-stage joint law, E-step responsibilities, Gibbs M-step, and EM monotonicity -/

section EMAlgorithm

/-- Joint distribution of `(X, Y)` on `ℝ × ℕ` in the two-stage odd chi-squared mixture model:
`Y` has mass function `p` on `ℕ` and `(X | Y = k) ~ chiSquaredMeasure (2k + 1)`. -/
def oddChiSqJointMeasure (p : ℕ → ℝ) : Measure (ℝ × ℕ) :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p k) •
    (chiSquaredMeasure (2 * (k : ℝ) + 1)).prod (Measure.dirac k)

/-- Definitional equality for `oddChiSqJointMeasure`. -/
lemma oddChiSqJointMeasure_def (p : ℕ → ℝ) : oddChiSqJointMeasure p =
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p k) •
      (chiSquaredMeasure (2 * (k : ℝ) + 1)).prod (Measure.dirac k) := by rfl

/-- The joint distribution `oddChiSqJointMeasure p` has density `(x, k) ↦ p_k g_k(x)` with
respect to `(volume.restrict (Ioi 0)).prod Measure.count`. -/
theorem oddChiSqJointMeasure_eq_withDensity {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) :
    oddChiSqJointMeasure p = ((volume.restrict (Set.Ioi (0 : ℝ))).prod Measure.count).withDensity
      fun xk : ℝ × ℕ ↦ ENNReal.ofReal (p xk.2 * chiSquaredPDFReal (2 * (xk.2 : ℝ) + 1) xk.1) := by
  have hd_meas : Measurable fun xk : ℝ × ℕ ↦
      ENNReal.ofReal (p xk.2 * chiSquaredPDFReal (2 * (xk.2 : ℝ) + 1) xk.1) := by
    have hsm := stronglyMeasurable_uncurry_of_countable
      (u := fun (k : ℕ) (x : ℝ) ↦ ENNReal.ofReal (p k * chiSquaredPDFReal (2 * (k : ℝ) + 1) x))
      fun k ↦ (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_chiSquaredPDFReal _))).stronglyMeasurable
    exact hsm.measurable.comp measurable_swap
  ext s hs; rw [oddChiSqJointMeasure_def, Measure.sum_apply _ hs, withDensity_apply _ hs,
    ← lintegral_indicator hs,
    MeasureTheory.lintegral_prod_symm _ (hd_meas.indicator hs).aemeasurable, lintegral_count]
  refine tsum_congr fun k ↦ ?_
  let sk : Set ℝ := (fun x : ℝ ↦ (x, k)) ⁻¹' s
  have hs_k : MeasurableSet sk := (measurable_id.prodMk measurable_const) hs
  have hprod : ((chiSquaredMeasure (2 * (k : ℝ) + 1)).prod (Measure.dirac k)) s =
      chiSquaredMeasure (2 * (k : ℝ) + 1) sk := by
    rw [Measure.prod_apply hs]
    have hind : (fun x : ℝ ↦ Measure.dirac k (Prod.mk x ⁻¹' s)) = sk.indicator 1 := by
      ext x; by_cases hxs : (x, k) ∈ s <;> simp [sk, hxs]
    rw [hind, lintegral_indicator_one hs_k]
  rw [_root_.smul_apply, smul_eq_mul, hprod, chiSquaredMeasure_eq_withDensity (by positivity),
    withDensity_apply _ hs_k, ← lintegral_indicator hs_k,
    ← lintegral_const_mul _ ((measurable_chiSquaredPDF _).indicator hs_k),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hne0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have hnot : ¬ (0 : ℝ) < x := not_lt.mpr hx.le
    simp [hnot, chiSquaredPDF_of_neg hx]
  · by_cases hxs : (x, k) ∈ s <;>
      simp [sk, hx, hxs, chiSquaredPDF_eq_ofReal, ENNReal.ofReal_mul (hp k)]

/-- The `ℝ`-marginal of `oddChiSqJointMeasure p` is `oddChiSqMixtureMeasure p`. -/
theorem oddChiSqJointMeasure_fst (p : ℕ → ℝ) :
    (oddChiSqJointMeasure p).map Prod.fst = oddChiSqMixtureMeasure p := by
  ext s hs; rw [Measure.map_apply measurable_fst hs, oddChiSqJointMeasure_def,
    Measure.sum_apply _ (measurable_fst hs), oddChiSqMixtureMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun k ↦ ?_
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℕ) := by ext ⟨x, j⟩; simp
  simp [hpre, Measure.prod_prod]

/-- Posterior responsibility `h_x(k) = p_k g_k(x) / ∑' j, p_j g_j(x)` of component `k`. -/
def oddChiSqResponsibility (p : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  p k * chiSquaredPDFReal (2 * (k : ℝ) + 1) x / oddChiSqMixturePDFReal p x

/-- Definitional equality for `oddChiSqResponsibility`. -/
lemma oddChiSqResponsibility_def (p : ℕ → ℝ) (x : ℝ) (k : ℕ) : oddChiSqResponsibility p x k =
    p k * chiSquaredPDFReal (2 * (k : ℝ) + 1) x / oddChiSqMixturePDFReal p x := by rfl

private lemma oddChiSqResponsibility_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (x : ℝ) (k : ℕ) :
    0 ≤ oddChiSqResponsibility p x k :=
  div_nonneg (mul_nonneg (hp k) (chiSquaredPDFReal_nonneg (by positivity) x))
    (oddChiSqMixturePDFReal_nonneg hp x)

/-- Bayes disintegration identity: marginal mixture density times `oddChiSqResponsibility`
recovers the joint density `p_k g_k(x)` for `x > 0` and `IsProbSimplex p`. -/
theorem oddChiSqMixturePDFReal_mul_responsibility {p : ℕ → ℝ} (hp : IsProbSimplex p)
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    oddChiSqMixturePDFReal p x * oddChiSqResponsibility p x k =
      p k * chiSquaredPDFReal (2 * (k : ℝ) + 1) x :=
  mul_div_cancel₀ _ (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp hx).ne'

/-- Cancellation of `chiSquaredPDFReal 1 x = (2πx)^{-1/2} e^{-x/2}` in `oddChiSqResponsibility`
for `x > 0`. -/
theorem oddChiSqResponsibility_eq_pow_div_doubleFactorial (p : ℕ → ℝ) {x : ℝ} (hx : 0 < x)
    (k : ℕ) : oddChiSqResponsibility p x k =
      (p k * (x ^ k / (if k = 0 then (1 : ℝ) else ((2 * k - 1)‼ : ℝ)))) /
        ∑' j : ℕ, p j * (x ^ j / (if j = 0 then (1 : ℝ) else ((2 * j - 1)‼ : ℝ))) := by
  have hg1 : chiSquaredPDFReal 1 x ≠ 0 := by simpa using (chiSquaredPDFReal_odd_pos 0 hx).ne'
  have hterm : ∀ j : ℕ, p j * chiSquaredPDFReal (2 * (j : ℝ) + 1) x =
      (p j * (x ^ j / (if j = 0 then (1 : ℝ) else ((2 * j - 1)‼ : ℝ)))) *
        chiSquaredPDFReal 1 x := fun j ↦ by
    rw [chiSquaredPDFReal_odd_eq_doubleFactorial hx j]; ring
  rw [oddChiSqResponsibility_def, oddChiSqMixturePDFReal_def, hterm k]
  simp_rw [hterm]; rw [tsum_mul_right]; exact mul_div_mul_right _ _ hg1

/-- For `p` in `IsProbSimplex` and `x > 0`, `oddChiSqResponsibility p x` sums to `1`. -/
theorem hasSum_oddChiSqResponsibility {p : ℕ → ℝ} (hp : IsProbSimplex p) {x : ℝ} (hx : 0 < x) :
    HasSum (oddChiSqResponsibility p x) 1 := by
  have hpos := oddChiSqMixturePDFReal_pos_of_isProbSimplex hp hx
  have hsum := (summable_mul_chiSquaredPDFReal
    (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum) x).hasSum
  rw [← oddChiSqMixturePDFReal_def] at hsum
  have hdiv := hsum.div_const (oddChiSqMixturePDFReal p x); rw [div_self hpos.ne'] at hdiv
  exact hdiv.congr_fun fun k ↦ (oddChiSqResponsibility_def p x k).symm

/-- For `p` in `IsProbSimplex` and `x > 0`, `oddChiSqResponsibility p x` is in `IsProbSimplex`. -/
theorem isProbSimplex_oddChiSqResponsibility {p : ℕ → ℝ} (hp : IsProbSimplex p)
    {x : ℝ} (hx : 0 < x) : IsProbSimplex (oddChiSqResponsibility p x) :=
  ⟨oddChiSqResponsibility_nonneg hp.nonneg x, hasSum_oddChiSqResponsibility hp hx⟩

/-- One EM iteration `p^{(l+1)}_k = n⁻¹ ∑_{i=1}^n h_{x_i}(k)` for odd chi-squared mixtures. -/
def oddChiSqEMStep {n : ℕ} (x : Fin n → ℝ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, oddChiSqResponsibility p (x i) k

/-- Definitional equality for `oddChiSqEMStep`. -/
lemma oddChiSqEMStep_def {n : ℕ} (x : Fin n → ℝ) (p : ℕ → ℝ) (k : ℕ) :
    oddChiSqEMStep x p k = (n : ℝ)⁻¹ * ∑ i, oddChiSqResponsibility p (x i) k := by rfl

/-- For `n > 0`, `x i > 0`, and `IsProbSimplex p`, `oddChiSqEMStep x p` is in `IsProbSimplex`. -/
theorem isProbSimplex_oddChiSqEMStep {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {p : ℕ → ℝ} (hp : IsProbSimplex p) : IsProbSimplex (oddChiSqEMStep x p) := by
  refine ⟨fun k ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ oddChiSqResponsibility_nonneg hp.nonneg (x i) k), ?_⟩
  have hsum := hasSum_sum (s := Finset.univ) fun i : Fin n ↦
    fun _ ↦ hasSum_oddChiSqResponsibility hp (hx i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hmul := hsum.mul_left (n : ℝ)⁻¹
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')] at hmul
  exact hmul.congr_fun fun k ↦ (oddChiSqEMStep_def x p k).symm

/-- E-step aggregation identity relating sample sums of conditional expectations to
`oddChiSqEMStep`. -/
theorem sum_tsum_oddChiSqResponsibility_mul_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {p f : ℕ → ℝ}
    (hsum : ∀ i, Summable (fun k : ℕ ↦ oddChiSqResponsibility p (x i) k * f k)) :
    (∑ i : Fin n, ∑' k : ℕ, oddChiSqResponsibility p (x i) k * f k) =
      (n : ℝ) * ∑' k : ℕ, oddChiSqEMStep x p k * f k := by
  rw [← Summable.tsum_finsetSum (fun i _ ↦ hsum i), ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [← Finset.sum_mul, oddChiSqEMStep_def]; field_simp [Nat.cast_ne_zero.mpr hn.ne']

private lemma pos_mul_log_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (b / a) ≤ b - a := by
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  linarith [show a * (b / a - 1) = b - a by field_simp [ha.ne']]

private lemma mul_log_sub_le {q p : ℕ → ℝ} (hq : IsProbSimplex q) (hp : IsProbSimplex p)
    (hsupp : ∀ k, q k ≠ 0 → 0 < p k) (k : ℕ) :
    q k * Real.log (p k) - q k * Real.log (q k) ≤ p k - q k := by
  by_cases hqk : q k = 0
  · simp [hqk, hp.nonneg k]
  · have hqk_pos : 0 < q k := lt_of_le_of_ne (hq.nonneg k) (Ne.symm hqk)
    simpa only [Real.log_div (hsupp k hqk).ne' hqk_pos.ne', mul_sub] using
      pos_mul_log_div_le hqk_pos (hsupp k hqk)

/-- Gibbs' inequality on `IsProbSimplex` (with `hsupp` guarding against `Real.log 0 = 0`):
`∑' k, q k * log (p k) ≤ ∑' k, q k * log (q k)`. -/
theorem gibbs_tsum_mul_log_le {q p : ℕ → ℝ} (hq : IsProbSimplex q) (hp : IsProbSimplex p)
    (hsupp : ∀ k, q k ≠ 0 → 0 < p k) (hsum_q : Summable (fun k ↦ q k * Real.log (q k)))
    (hsum_p : Summable (fun k ↦ q k * Real.log (p k))) :
    ∑' k : ℕ, q k * Real.log (p k) ≤ ∑' k : ℕ, q k * Real.log (q k) := by
  have hle := Summable.tsum_le_tsum (mul_log_sub_le hq hp hsupp)
    (hsum_p.sub hsum_q) (hp.summable.sub hq.summable)
  rw [Summable.tsum_sub hsum_p hsum_q, Summable.tsum_sub hp.summable hq.summable,
    hp.tsum_eq_one, hq.tsum_eq_one, sub_self] at hle; linarith

/-- Strict equality case of Gibbs' inequality on `IsProbSimplex` (with `hsupp` guarding against
`Real.log 0 = 0`): `∑' k, q k * log (p k) = ∑' k, q k * log (q k)` iff `p = q`. -/
theorem gibbs_tsum_mul_log_eq_iff {q p : ℕ → ℝ} (hq : IsProbSimplex q) (hp : IsProbSimplex p)
    (hsupp : ∀ k, q k ≠ 0 → 0 < p k) (hsum_q : Summable (fun k ↦ q k * Real.log (q k)))
    (hsum_p : Summable (fun k ↦ q k * Real.log (p k))) :
    ∑' k : ℕ, q k * Real.log (p k) = ∑' k : ℕ, q k * Real.log (q k) ↔ p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  let d : ℕ → ℝ := fun k ↦ (p k - q k) - (q k * Real.log (p k) - q k * Real.log (q k))
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ sub_nonneg.mpr (mul_log_sub_le hq hp hsupp k)
  have hd_sum : Summable d := (hp.summable.sub hq.summable).sub (hsum_p.sub hsum_q)
  have hd_tsum : ∑' k, d k = 0 := by
    dsimp only [d]; rw [Summable.tsum_sub (hp.summable.sub hq.summable) (hsum_p.sub hsum_q),
      Summable.tsum_sub hp.summable hq.summable, Summable.tsum_sub hsum_p hsum_q,
      hp.tsum_eq_one, hq.tsum_eq_one, heq]; norm_num
  ext k; have hdk : d k = 0 := le_antisymm
    ((hd_sum.le_tsum k fun j _ ↦ hd_nn j).trans_eq hd_tsum) (hd_nn k)
  dsimp only [d] at hdk; by_cases hqk : q k = 0
  · simp [hqk] at hdk; linarith
  · have hqk_pos : 0 < q k := lt_of_le_of_ne (hq.nonneg k) (Ne.symm hqk)
    have hpk_pos : 0 < p k := hsupp k hqk
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hpk_pos hqk_pos)
      fun hr ↦ hne ((div_eq_one_iff_eq hqk).mp hr)) hqk_pos
    rw [Real.log_div hpk_pos.ne' hqk_pos.ne'] at hlt
    linarith [show q k * (p k / q k - 1) = p k - q k by field_simp [hqk_pos.ne']]

/-- Monotonicity of the observed log-likelihood along one EM step: for every `p` in
`IsProbSimplex` and positive sample `x`, `L_X(p) ≤ L_X(oddChiSqEMStep x p)`. -/
theorem oddChiSqLogLikelihood_le_emStep {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {p : ℕ → ℝ} (hp : IsProbSimplex p) :
    oddChiSqLogLikelihood x p ≤ oddChiSqLogLikelihood x (oddChiSqEMStep x p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [oddChiSqLogLikelihood_def]
  let p' : ℕ → ℝ := oddChiSqEMStep x p
  have hp' : IsProbSimplex p' := isProbSimplex_oddChiSqEMStep hn hx hp
  let δ : Fin n → ℝ := fun i ↦
    Real.log (oddChiSqMixturePDFReal p (x i)) - Real.log (oddChiSqMixturePDFReal p' (x i))
  have hterm : ∀ k : ℕ, (∑ i : Fin n, oddChiSqResponsibility p (x i) k * δ i) ≤
      (∑ i : Fin n, (oddChiSqResponsibility p' (x i) k - oddChiSqResponsibility p (x i) k)) +
        (n : ℝ) * (p k - p' k) := fun k ↦ by
    by_cases hpk0 : p k = 0
    · have hh0 : ∀ i, oddChiSqResponsibility p (x i) k = 0 := fun i ↦ by
        simp [oddChiSqResponsibility_def, hpk0]
      have hp'0 : p' k = 0 := by simp [p', oddChiSqEMStep_def, hh0]
      simp [hpk0, hh0, hp'0, oddChiSqResponsibility_def]
    · have hpk_pos : 0 < p k := lt_of_le_of_ne (hp.nonneg k) (Ne.symm hpk0)
      have hh_pos : ∀ i, 0 < oddChiSqResponsibility p (x i) k := fun i ↦
        div_pos (mul_pos hpk_pos (chiSquaredPDFReal_odd_pos k (hx i)))
          (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp (hx i))
      have hsum_h : ∑ i : Fin n, oddChiSqResponsibility p (x i) k = (n : ℝ) * p' k := by
        dsimp only [p', oddChiSqEMStep]
        rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
      have hp'_pos : 0 < p' k := pos_of_mul_pos_right ((hh_pos ⟨0, hn⟩).trans_le
        ((Finset.single_le_sum (fun i _ ↦ (hh_pos i).le) (Finset.mem_univ _)).trans_eq hsum_h))
        (Nat.cast_nonneg n)
      have hh'_pos : ∀ i, 0 < oddChiSqResponsibility p' (x i) k := fun i ↦
        div_pos (mul_pos hp'_pos (chiSquaredPDFReal_odd_pos k (hx i)))
          (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp' (hx i))
      have hdecomp : ∀ i : Fin n, δ i =
          Real.log (oddChiSqResponsibility p' (x i) k / oddChiSqResponsibility p (x i) k) +
            Real.log (p k / p' k) := fun i ↦ by
        have hg_ne := (chiSquaredPDFReal_odd_pos k (hx i)).ne'
        have hf_ne := (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp (hx i)).ne'
        have hf'_ne := (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp' (hx i)).ne'
        rw [← Real.log_mul (div_pos (hh'_pos i) (hh_pos i)).ne' (div_pos hpk_pos hp'_pos).ne']
        have hrat : oddChiSqResponsibility p' (x i) k / oddChiSqResponsibility p (x i) k *
            (p k / p' k) = oddChiSqMixturePDFReal p (x i) / oddChiSqMixturePDFReal p' (x i) := by
          dsimp only [oddChiSqResponsibility]; field_simp [hpk_pos.ne', hp'_pos.ne', hg_ne, hf_ne]
        rw [hrat, Real.log_div hf_ne hf'_ne]
      simp_rw [hdecomp, mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_h]
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        pos_mul_log_div_le (hh_pos i) (hh'_pos i),
        mul_le_mul_of_nonneg_left (pos_mul_log_div_le hp'_pos hpk_pos) (Nat.cast_nonneg n)]
  have hlhs : HasSum (fun k : ℕ ↦ ∑ i : Fin n, oddChiSqResponsibility p (x i) k * δ i)
      (∑ i : Fin n, δ i) := by
    simpa only [one_mul] using hasSum_sum fun i _ ↦
      (hasSum_oddChiSqResponsibility hp (hx i)).mul_right (δ i)
  have hrhs : HasSum (fun k : ℕ ↦
      (∑ i : Fin n, (oddChiSqResponsibility p' (x i) k - oddChiSqResponsibility p (x i) k)) +
        (n : ℝ) * (p k - p' k)) 0 := by
    simpa only [sub_self, Finset.sum_const_zero, mul_zero, add_zero] using
      (hasSum_sum fun i _ ↦ (hasSum_oddChiSqResponsibility hp' (hx i)).sub
        (hasSum_oddChiSqResponsibility hp (hx i))).add
        ((hp.hasSum.sub hp'.hasSum).mul_left (n : ℝ))
  have hineq := Summable.tsum_le_tsum hterm hlhs.summable hrhs.summable
  rw [hlhs.tsum_eq, hrhs.tsum_eq] at hineq; dsimp only [δ] at hineq
  rw [Finset.sum_sub_distrib, ← oddChiSqLogLikelihood_def, ← oddChiSqLogLikelihood_def] at hineq
  linarith

/-- Erratum witness for the printed `j = 1` lower summation index in Eq. (29): at `n = 1`,
`x_1 = 1`, and `p = (1/2, 1/2, 0, ...)`, `p` lies in `IsProbSimplex` and the `j ≥ 1` denominator
is strictly positive, yet the printed update sums to `2 ≠ 1`. -/
theorem not_isProbSimplex_emStep_printed_lower_index_one :
    let p : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 2 else 0
    let denom : ℝ := ∑' j : ℕ, p (j + 1) * chiSquaredPDFReal (2 * ((j + 1 : ℕ) : ℝ) + 1) 1
    let p_printed : ℕ → ℝ := fun k ↦ p k * chiSquaredPDFReal (2 * (k : ℝ) + 1) 1 / denom
    IsProbSimplex p ∧ 0 < denom ∧ HasSum p_printed 2 ∧ ¬ IsProbSimplex p_printed := by
  intro p denom p_printed
  have hp_sum : HasSum p 1 := by
    have h01 := (hasSum_ite_eq 0 (1 / 2 : ℝ)).add (hasSum_ite_eq 1 (1 / 2 : ℝ)); norm_num at h01
    exact h01.congr_fun fun k ↦ by dsimp only [p]; split_ifs <;> first | omega | norm_num
  have hg3_pos : 0 < chiSquaredPDFReal 3 1 := by
    have h := chiSquaredPDFReal_odd_pos 1 zero_lt_one
    rwa [show (2 : ℝ) * (1 : ℕ) + 1 = 3 by norm_num] at h
  have hg1_eq_g3 : chiSquaredPDFReal 1 1 = chiSquaredPDFReal 3 1 := by
    have hrec := chiSquaredPDFReal_odd_recurrence 0 1; simp only [Nat.cast_zero, zero_add] at hrec
    rw [show (2 : ℝ) * 0 + 1 = 1 by norm_num, show (2 : ℝ) * 1 + 1 = 3 by norm_num,
      one_mul, one_mul] at hrec; exact hrec.symm
  have hdenom : denom = (1 / 2 : ℝ) * chiSquaredPDFReal 3 1 := by
    dsimp only [denom]; rw [tsum_eq_single 0]
    · rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, show (2 : ℝ) * 1 + 1 = 3 by norm_num]; simp [p]
    · intro j hj
      have hj0 : j + 1 ≠ 0 := by omega
      have hj1 : j + 1 ≠ 1 := by omega
      have hpj : p (j + 1) = 0 := by dsimp only [p]; simp only [hj0, hj1, ↓reduceIte]
      rw [hpj, zero_mul]
  have hpr_sum : HasSum p_printed 2 := by
    have h01 := (hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_ite_eq 1 (1 : ℝ)); norm_num at h01
    refine h01.congr_fun fun k ↦ ?_; dsimp only [p_printed, p]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, zero_ne_one, add_zero, Nat.cast_zero, mul_zero, zero_add]
      rw [hg1_eq_g3, hdenom]; field_simp [hg3_pos.ne']
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [one_ne_zero, ↓reduceIte, zero_add, Nat.cast_one]
        rw [show (2 : ℝ) * 1 + 1 = 3 by norm_num, hdenom]; field_simp [hg3_pos.ne']
      · simp [hk0, hk1]
  exact ⟨⟨fun k ↦ by dsimp only [p]; split_ifs <;> positivity, hp_sum⟩,
    by rw [hdenom]; positivity, hpr_sum, fun hpr ↦ by linarith [hpr.hasSum.unique hpr_sum]⟩

end EMAlgorithm

/-! ### 3. Finite support truncation and existence of the NPMLE -/

section TruncationAndExistence

/-- Consecutive odd chi-squared density ratio `g_{k-1}(x) / g_k(x) = (2k - 1) / x` for `x > 0`
and `k ≥ 1`. -/
theorem chiSquaredPDFReal_odd_pred_div {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    chiSquaredPDFReal (2 * ((k - 1 : ℕ) : ℝ) + 1) x / chiSquaredPDFReal (2 * (k : ℝ) + 1) x =
      (2 * (k : ℝ) - 1) / x := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hrec := chiSquaredPDFReal_odd_recurrence m x; simp only [Nat.add_sub_cancel]
  rw [div_eq_div_iff (chiSquaredPDFReal_odd_pos (m + 1) hx).ne' hx.ne']
  push_cast at hrec ⊢; linarith

/-- Gamma-function form `g_{k-1}(x) / g_k(x) = 2 Γ(k + 1/2) / (x Γ(k - 1/2))` of the consecutive
odd chi-squared density ratio for `x > 0` and `k ≥ 1`. -/
theorem chiSquaredPDFReal_odd_pred_div_eq_gamma {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    chiSquaredPDFReal (2 * ((k - 1 : ℕ) : ℝ) + 1) x / chiSquaredPDFReal (2 * (k : ℝ) + 1) x =
      2 * Real.Gamma ((k : ℝ) + 1 / 2) / (x * Real.Gamma ((k : ℝ) - 1 / 2)) := by
  set s : ℝ := (k : ℝ) - 1 / 2
  have hs_pos : 0 < s := by
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; dsimp only [s]; linarith
  have hΓ_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  have hs1 : (k : ℝ) + 1 / 2 = s + 1 := by dsimp only [s]; ring
  have h2s : 2 * (k : ℝ) - 1 = 2 * s := by dsimp only [s]; ring
  rw [chiSquaredPDFReal_odd_pred_div hx hk, hs1, Real.Gamma_add_one hs_pos.ne', h2s]
  field_simp [hx.ne', hΓ_ne]

/-- Support truncation bound `K(x_1, ..., x_n) = ⌈(1 + max_i x_i) / 2⌉₊`. -/
def npmleCutoff {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℕ :=
  ⌈(1 + Finset.univ.sup' Finset.univ_nonempty x) / 2⌉₊

/-- Definitional equality for `npmleCutoff`. -/
lemma npmleCutoff_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    npmleCutoff x = ⌈(1 + Finset.univ.sup' Finset.univ_nonempty x) / 2⌉₊ := by rfl

/-- Above `npmleCutoff x`, `g_k(x_i) ≤ g_{npmleCutoff x}(x_i)` for every `i : Fin n`. -/
theorem chiSquaredPDFReal_odd_le_of_npmleCutoff_le {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (i : Fin n) {k : ℕ} (hk : npmleCutoff x ≤ k) :
    chiSquaredPDFReal (2 * (k : ℝ) + 1) (x i) ≤
      chiSquaredPDFReal (2 * (npmleCutoff x : ℝ) + 1) (x i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => simp
  | succ d ih =>
      set m : ℕ := npmleCutoff x + d
      have hceil : (1 + Finset.univ.sup' Finset.univ_nonempty x) / 2 ≤ (npmleCutoff x : ℝ) :=
        Nat.le_ceil _
      have hxi_le : x i ≤ Finset.univ.sup' Finset.univ_nonempty x :=
        Finset.le_sup' x (Finset.mem_univ i)
      have hm_ge : (npmleCutoff x : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_add_right _ d
      have hrec : (2 * (m : ℝ) + 1) * chiSquaredPDFReal (2 * ((m + 1 : ℕ) : ℝ) + 1) (x i) =
          x i * chiSquaredPDFReal (2 * (m : ℝ) + 1) (x i) := by
        simpa only [Nat.cast_add, Nat.cast_one] using chiSquaredPDFReal_odd_recurrence m (x i)
      have hstep : chiSquaredPDFReal (2 * ((m + 1 : ℕ) : ℝ) + 1) (x i) ≤
          chiSquaredPDFReal (2 * (m : ℝ) + 1) (x i) :=
        le_of_mul_le_mul_left (hrec ▸ mul_le_mul_of_nonneg_right (by linarith)
          (chiSquaredPDFReal_odd_pos m (hx i)).le) (by positivity : 0 < 2 * (m : ℝ) + 1)
      simpa only [m, Nat.add_assoc] using hstep.trans ih

/-- Truncates `p` to `{0, ..., K}` by sweeping all tail mass `∑' j, p (K + j)` onto `K`. -/
def truncateSimplex (K : ℕ) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < K then p k else if k = K then ∑' j : ℕ, p (K + j) else 0

/-- Definitional equality for `truncateSimplex`. -/
lemma truncateSimplex_def (K : ℕ) (p : ℕ → ℝ) (k : ℕ) :
    truncateSimplex K p k =
      if k < K then p k else if k = K then ∑' j : ℕ, p (K + j) else 0 := by rfl

private lemma truncateSimplex_of_gt {K : ℕ} (p : ℕ → ℝ) {k : ℕ} (hk : K < k) :
    truncateSimplex K p k = 0 := by
  simp only [truncateSimplex_def, show ¬ k < K by omega, show k ≠ K by omega, ↓reduceIte]

/-- If `p` belongs to `IsProbSimplex`, then `truncateSimplex K p` belongs to `IsProbSimplex`. -/
theorem isProbSimplex_truncateSimplex (K : ℕ) {p : ℕ → ℝ} (hp : IsProbSimplex p) :
    IsProbSimplex (truncateSimplex K p) := by
  refine ⟨fun k ↦ by
    rw [truncateSimplex_def]; split_ifs
    exacts [hp.nonneg k, tsum_nonneg fun j ↦ hp.nonneg (K + j), le_rfl], ?_⟩
  have hout : ∀ k ∉ Finset.range (K + 1), truncateSimplex K p k = 0 := fun k hk ↦
    truncateSimplex_of_gt p (by rw [Finset.mem_range] at hk; omega)
  have hinit : ∑ k ∈ Finset.range K, truncateSimplex K p k = ∑ k ∈ Finset.range K, p k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [truncateSimplex_def, hk, ↓reduceIte]
  have hlast : truncateSimplex K p K = ∑' j : ℕ, p (j + K) := by
    simp only [truncateSimplex_def, lt_irrefl, ↓reduceIte]
    exact tsum_congr fun j ↦ by rw [Nat.add_comm]
  have hts : ∑' k, truncateSimplex K p k = 1 := by
    rw [tsum_eq_sum hout, Finset.sum_range_succ, hinit, hlast,
      hp.summable.sum_add_tsum_nat_add K, hp.tsum_eq_one]
  exact hts ▸ (summable_of_ne_finset_zero hout).hasSum

/-- Sweeping all mixing mass above `npmleCutoff x` onto `npmleCutoff x` does not decrease
`oddChiSqLogLikelihood x`. -/
theorem oddChiSqLogLikelihood_le_truncateSimplex {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {p : ℕ → ℝ} (hp : IsProbSimplex p) :
    oddChiSqLogLikelihood x p ≤ oddChiSqLogLikelihood x (truncateSimplex (npmleCutoff x) p) := by
  set K : ℕ := npmleCutoff x
  rw [oddChiSqLogLikelihood_def, oddChiSqLogLikelihood_def]
  refine Finset.sum_le_sum fun i _ ↦
    Real.log_le_log (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp (hx i)) ?_
  have hsum_p := summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum)
    (x i)
  have hp_shift : Summable (fun j : ℕ ↦ p (K + j)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff K).mpr hp.summable
  have htail_le : ∑' j : ℕ, p (j + K) * chiSquaredPDFReal (2 * ((j + K : ℕ) : ℝ) + 1) (x i) ≤
      (∑' j : ℕ, p (K + j)) * chiSquaredPDFReal (2 * (K : ℝ) + 1) (x i) := by
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff K).mpr hsum_p)
      (hp_shift.mul_right _)
    rw [Nat.add_comm j K]; exact mul_le_mul_of_nonneg_left
      (chiSquaredPDFReal_odd_le_of_npmleCutoff_le hx i (Nat.le_add_right K j)) (hp.nonneg (K + j))
  have htrunc_pdf : oddChiSqMixturePDFReal (truncateSimplex K p) (x i) =
      (∑ k ∈ Finset.range K, p k * chiSquaredPDFReal (2 * (k : ℝ) + 1) (x i)) +
        (∑' j : ℕ, p (K + j)) * chiSquaredPDFReal (2 * (K : ℝ) + 1) (x i) := by
    rw [oddChiSqMixturePDFReal_def, tsum_eq_sum (s := Finset.range (K + 1)) fun k hk ↦ by
      rw [truncateSimplex_of_gt p (by rw [Finset.mem_range] at hk; omega), zero_mul]]
    rw [Finset.sum_range_succ]; congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp only [truncateSimplex_def, hk, ↓reduceIte]
    · simp only [truncateSimplex_def, lt_irrefl, ↓reduceIte]
  rw [oddChiSqMixturePDFReal_def, ← hsum_p.sum_add_tsum_nat_add K, htrunc_pdf]; linarith

/-- `p_hat` is a nonparametric maximum likelihood estimator (NPMLE) for sample `x` if `p_hat`
belongs to `IsProbSimplex` and maximizes `oddChiSqLogLikelihood x` over `IsProbSimplex`. -/
def IsNPMLE {n : ℕ} (x : Fin n → ℝ) (p_hat : ℕ → ℝ) : Prop :=
  IsProbSimplex p_hat ∧
    ∀ p : ℕ → ℝ, IsProbSimplex p → oddChiSqLogLikelihood x p ≤ oddChiSqLogLikelihood x p_hat

/-- Definitional equality for `IsNPMLE`. -/
lemma isNPMLE_def {n : ℕ} (x : Fin n → ℝ) (p_hat : ℕ → ℝ) :
    IsNPMLE x p_hat = (IsProbSimplex p_hat ∧
      ∀ p : ℕ → ℝ, IsProbSimplex p →
        oddChiSqLogLikelihood x p ≤ oddChiSqLogLikelihood x p_hat) := by rfl

/-- Characterization of `IsNPMLE`. -/
@[simp, grind =]
theorem isNPMLE_iff {n : ℕ} {x : Fin n → ℝ} {p_hat : ℕ → ℝ} :
    IsNPMLE x p_hat ↔ IsProbSimplex p_hat ∧
      ∀ p : ℕ → ℝ, IsProbSimplex p →
        oddChiSqLogLikelihood x p ≤ oddChiSqLogLikelihood x p_hat := by exact Iff.rfl

/-- Existence of a finitely supported NPMLE on `{0, ..., npmleCutoff x}` for a positive sample. -/
theorem exists_isNPMLE_oddChiSq {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ∃ p_hat : ℕ → ℝ, IsNPMLE x p_hat ∧ ∀ k > npmleCutoff x, p_hat k = 0 := by
  set K : ℕ := npmleCutoff x
  let S_fin : Set (Fin (K + 1) → ℝ) :=
    Set.Icc 0 1 ∩ {q : Fin (K + 1) → ℝ | ∑ m : Fin (K + 1), q m = 1}
  have hS_compact : IsCompact S_fin :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  let emb : (Fin (K + 1) → ℝ) → (ℕ → ℝ) := fun q k ↦ if hk : k < K + 1 then q ⟨k, hk⟩ else 0
  have hemb_simplex : ∀ q ∈ S_fin, IsProbSimplex (emb q) := by
    rintro q ⟨hq_icc, hq_sum⟩
    refine ⟨fun k ↦ by dsimp only [emb]; split_ifs with hk; exacts [hq_icc.1 ⟨k, hk⟩, le_rfl], ?_⟩
    have hout : ∀ k ∉ Finset.range (K + 1), emb q k = 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [emb, hk, ↓reduceDIte]
    have hts : ∑' k, emb q k = 1 := by
      rw [tsum_eq_sum hout, ← Fin.sum_univ_eq_sum_range (emb q) (K + 1)]
      exact (Finset.sum_congr rfl fun m _ ↦ by simp only [emb, m.isLt, ↓reduceDIte]).trans hq_sum
    exact hts ▸ (summable_of_ne_finset_zero hout).hasSum
  have hemb_pdf : ∀ (q : Fin (K + 1) → ℝ) (i : Fin n), oddChiSqMixturePDFReal (emb q) (x i) =
      ∑ m : Fin (K + 1), q m * chiSquaredPDFReal (2 * (m : ℝ) + 1) (x i) := fun q i ↦ by
    rw [oddChiSqMixturePDFReal_def, tsum_eq_sum (s := Finset.range (K + 1)) fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp only [emb, hk, ↓reduceDIte, zero_mul],
      ← Fin.sum_univ_eq_sum_range
        (fun k ↦ emb q k * chiSquaredPDFReal (2 * (k : ℝ) + 1) (x i)) (K + 1)]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [emb, m.isLt, ↓reduceDIte]
  let L_fin : (Fin (K + 1) → ℝ) → ℝ := fun q ↦
    ∑ i : Fin n, Real.log (∑ m : Fin (K + 1), q m * chiSquaredPDFReal (2 * (m : ℝ) + 1) (x i))
  have hterm_cont : ∀ i : Fin n, ContinuousOn (fun q : Fin (K + 1) → ℝ ↦
      Real.log (∑ m : Fin (K + 1), q m * chiSquaredPDFReal (2 * (m : ℝ) + 1) (x i))) S_fin :=
    fun i ↦ ContinuousOn.log (by fun_prop) fun q hq ↦
      hemb_pdf q i ▸ (oddChiSqMixturePDFReal_pos_of_isProbSimplex (hemb_simplex q hq) (hx i)).ne'
  have hL_cont : ContinuousOn L_fin S_fin := by dsimp only [L_fin]; fun_prop
  have hne : S_fin.Nonempty := ⟨Pi.single 0 1, ⟨⟨fun m ↦ by by_cases hm : m = 0 <;> simp [hm],
    fun m ↦ by by_cases hm : m = 0 <;> simp [hm]⟩, by simp⟩⟩
  obtain ⟨q_hat, hq_hat_mem, hq_hat_max⟩ := hS_compact.exists_isMaxOn hne hL_cont
  refine ⟨emb q_hat, ⟨hemb_simplex q_hat hq_hat_mem, fun p hp ↦ ?_⟩,
    fun k hk ↦ by simp only [emb, show ¬ k < K + 1 by omega, ↓reduceDIte]⟩
  let pt : ℕ → ℝ := truncateSimplex K p
  have hpt : IsProbSimplex pt := isProbSimplex_truncateSimplex K hp
  let qp : Fin (K + 1) → ℝ := fun m ↦ pt m
  have hemb_qp : emb qp = pt := by
    ext k; dsimp only [emb, qp]; split_ifs with hk
    exacts [rfl, (truncateSimplex_of_gt p (by omega)).symm]
  have hqp_mem : qp ∈ S_fin := by
    refine ⟨⟨fun m ↦ hpt.nonneg m, fun m ↦ hpt.le_one m⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, qp, Fin.sum_univ_eq_sum_range pt (K + 1)]
    have hts := hpt.tsum_eq_one
    rwa [tsum_eq_sum (s := Finset.range (K + 1)) fun k hk ↦
      truncateSimplex_of_gt p (by rw [Finset.mem_range] at hk; omega)] at hts
  have hL_eq : ∀ q : Fin (K + 1) → ℝ, oddChiSqLogLikelihood x (emb q) = L_fin q := fun q ↦ by
    rw [oddChiSqLogLikelihood_def]; simp_rw [hemb_pdf]; rfl
  have hpt_eq : oddChiSqLogLikelihood x pt = L_fin qp := hemb_qp ▸ hL_eq qp
  exact (oddChiSqLogLikelihood_le_truncateSimplex hx hp).trans
    (by rw [hpt_eq, hL_eq q_hat]; exact hq_hat_max hqp_mem)

end TruncationAndExistence

/-! ### 4. Deconvolution and the Exponential-Poisson / Geometric mixture -/

section DeconvolutionAndGeometric

private lemma gaussianReal_map_add_sq (z : ℝ) :
    (gaussianReal 0 1).map (fun y : ℝ ↦ (y + z) ^ 2) =
      noncentralChiSquaredMeasure 1 (Real.toNNReal (z ^ 2)) := by
  rw [show (fun y : ℝ ↦ (y + z) ^ 2) = (fun u : ℝ ↦ u ^ 2) ∘ (· + z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const z, zero_add,
    gaussianReal_map_sq_noncentral z]
  congr 1; ext; simp [Real.coe_toNNReal (z ^ 2) (sq_nonneg z)]

/-- Deconvolution mixture representation: if `Y ~ N(0, 1)` and `Z ~ μ` are independent on a
probability space, then `(Y + Z)^2` has the odd chi-squared mixture law whose mixing weights are
the mixed Poisson masses associated with `Z^2 / 2`. -/
theorem hasLaw_add_sq_oddChiSqMixtureMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ} {μ : Measure ℝ}
    (hindep : IndepFun Y Z P) (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z μ P) :
    let p_mix : ℕ → ℝ := fun k ↦
      (mixedPoissonMeasure (μ.map fun z : ℝ ↦ Real.toNNReal (z ^ 2 / 2))).real {k}
    IsProbSimplex p_mix ∧
      HasLaw (fun ω ↦ (Y ω + Z ω) ^ 2) (oddChiSqMixtureMeasure p_mix) P := by
  intro p_mix
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let rateMap : ℝ → ℝ≥0 := fun z ↦ Real.toNNReal (z ^ 2 / 2)
  have hrate_meas : Measurable rateMap := by fun_prop
  let ρ : Measure ℝ≥0 := μ.map rateMap
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hrate_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hp_simplex : IsProbSimplex p_mix := by
    refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    have htsum_enn : ∑' k : ℕ, mixedPoissonMeasure ρ {k} = 1 := by
      have huniv : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by ext; simp
      rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun k ↦ measurableSet_singleton k), huniv, measure_univ]
    have hsumm : Summable p_mix := by
      dsimp only [p_mix]; simp_rw [measureReal_def]
      exact ENNReal.summable_toReal (htsum_enn ▸ ENNReal.one_ne_top)
    have hts : ∑' k : ℕ, p_mix k = 1 := by
      dsimp only [p_mix]; simp_rw [measureReal_def]
      rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _, htsum_enn, ENNReal.toReal_one]
    exact hts ▸ hsumm.hasSum
  refine ⟨hp_simplex, ⟨(hY.aemeasurable.add hZ.aemeasurable).pow_const 2, ?_⟩⟩
  have hprod_map : P.map (fun ω ↦ (Y ω, Z ω)) = (gaussianReal 0 1).prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hindep,
      hY.map_eq, hZ.map_eq]
  have hg_meas : Measurable (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ 2) := by fun_prop
  rw [show P.map (fun ω ↦ (Y ω + Z ω) ^ 2) =
      ((gaussianReal 0 1).prod μ).map (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ 2) by
    rw [← hprod_map, AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
      (hY.aemeasurable.prodMk hZ.aemeasurable)]; rfl]
  ext s hs; rw [Measure.map_apply hg_meas hs, Measure.prod_apply_symm (hg_meas hs),
    oddChiSqMixtureMeasure_def, Measure.sum_apply _ hs]
  have hslice : ∀ z : ℝ, gaussianReal 0 1 ((fun y : ℝ ↦ (y, z)) ⁻¹'
      ((fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ 2) ⁻¹' s)) =
      ∑' k : ℕ, poissonMeasure (rateMap z) {k} * chiSquaredMeasure (2 * (k : ℝ) + 1) s :=
    fun z ↦ by
      change gaussianReal 0 1 ((fun y : ℝ ↦ (y + z) ^ 2) ⁻¹' s) = _
      rw [← Measure.map_apply (by fun_prop) hs, gaussianReal_map_add_sq z,
        noncentralChiSquaredMeasure_apply zero_le_one _ s]
      refine tsum_congr fun k ↦ ?_
      have hhalf : Real.toNNReal (z ^ 2) / 2 = rateMap z := by
        ext; simp [rateMap, Real.coe_toNNReal (z ^ 2) (sq_nonneg z),
          Real.coe_toNNReal (z ^ 2 / 2) (div_nonneg (sq_nonneg z) zero_le_two)]
      rw [hhalf, show (1 : ℝ) + 2 * (k : ℝ) = 2 * (k : ℝ) + 1 by ring]
  have hpm_meas : ∀ k : ℕ, Measurable (fun r : ℝ≥0 ↦ poissonMeasure r {k}) := fun k ↦ by
    simp_rw [poissonMeasure_singleton]; fun_prop
  rw [lintegral_congr hslice, lintegral_tsum (f := fun k a ↦
      poissonMeasure (rateMap a) {k} * chiSquaredMeasure (2 * (k : ℝ) + 1) s)
      fun k ↦ (((hpm_meas k).comp hrate_meas).mul_const _).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_mul_const (f := fun a ↦ poissonMeasure (rateMap a) {k}) _
    ((hpm_meas k).comp hrate_meas)]
  simp only [_root_.smul_apply, smul_eq_mul]; congr 1
  have hmp : mixedPoissonMeasure ρ {k} = ∫⁻ z, poissonMeasure (rateMap z) {k} ∂μ := by
    rw [mixedPoissonMeasure_singleton, lintegral_map (by fun_prop) hrate_meas]
    exact lintegral_congr fun z ↦ by rw [poissonMeasure_singleton]
  dsimp only [p_mix]; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ← hmp]

private lemma expMeasure_eq_gammaMeasure_one (r : ℝ) : expMeasure r = gammaMeasure 1 r := by
  rw [expMeasure_eq_withDensity_restrict_Ioi r, gammaMeasure_eq_withDensity_restrict_Ioi 1 r]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; rw [Set.mem_Ioi] at hx
  rw [exponentialPDF_of_nonneg hx.le, gammaPDF_of_nonneg hx.le, Real.Gamma_one, Real.rpow_one,
    sub_self, Real.rpow_zero, div_one, mul_one]

private lemma mixedPoisson_gammaMeasure_one_eq_geometric (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    mixedPoissonMeasure ((gammaMeasure 1 ((p : ℝ) / (1 - (p : ℝ)))).map Real.toNNReal) =
      geometricMeasure p := by
  have hp_ne : p ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
  rw [mixedPoissonMeasure_map_toNNReal_gammaMeasure (r := 1) (p := (p : ℝ)) zero_lt_one hp0 hp1,
    ← geometricMeasure_eq_negativeBinomialMeasure_one p hp_ne]

/-- Repaired Exponential-Poisson / Geometric(`1/2`) identity: when `W ~ expMeasure 1` and
`Z = √(2 * W)`, `Z^2 / 2` yields `geometricMeasure (1/2)` with masses `(1 / 2) ^ (k + 1)`. -/
theorem mixedPoisson_sqrt_two_mul_expMeasure_eq_geometric :
    let μ : Measure ℝ := (expMeasure 1).map (fun w : ℝ ↦ √(2 * w))
    let ρ : Measure ℝ≥0 := μ.map (fun z : ℝ ↦ Real.toNNReal (z ^ 2 / 2))
    mixedPoissonMeasure ρ = geometricMeasure ⟨1 / 2, by norm_num⟩ ∧
      ∀ k : ℕ, (mixedPoissonMeasure ρ).real {k} = (1 / 2 : ℝ) ^ (k + 1) := by
  intro μ ρ
  have hρ_eq : ρ = (gammaMeasure 1 1).map Real.toNNReal := by
    dsimp only [ρ, μ]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcongr : ((fun z : ℝ ↦ Real.toNNReal (z ^ 2 / 2)) ∘ fun w : ℝ ↦ √(2 * w))
        =ᵐ[expMeasure 1] Real.toNNReal := by
      filter_upwards [ae_pos_expMeasure 1] with w hw; dsimp only [Function.comp_apply]
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * w), mul_div_cancel_left₀ w two_ne_zero]
    rw [Measure.map_congr hcongr, expMeasure_eq_gammaMeasure_one 1]
  have hp_ne : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 :=
    fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)
  have hmp : mixedPoissonMeasure ρ = geometricMeasure ⟨1 / 2, by norm_num⟩ := by
    have hg1 : gammaMeasure 1 1 = gammaMeasure 1 ((1 / 2 : ℝ) / (1 - 1 / 2)) := by norm_num
    rw [hρ_eq, hg1]
    exact mixedPoisson_gammaMeasure_one_eq_geometric ⟨1 / 2, by norm_num⟩
      (by norm_num) (by norm_num)
  exact ⟨hmp, fun k ↦ by rw [hmp, geometricMeasure_real_singleton hp_ne k]; ring⟩

/-- Deconvolution corollary for independent `W ~ expMeasure 1` and `Y ~ N(0, 1)`:
`X = (Y + √(2 * W))^2` has law `oddChiSqMixtureMeasure (fun k ↦ (1 / 2) ^ (k + 1))`. -/
theorem hasLaw_add_sqrt_two_mul_expMeasure_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y W : Ω → ℝ}
    (hindep : IndepFun Y W P) (hY : HasLaw Y (gaussianReal 0 1) P)
    (hW : HasLaw W (expMeasure 1) P) :
    HasLaw (fun ω ↦ (Y ω + √(2 * W ω)) ^ 2)
      (oddChiSqMixtureMeasure (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))) P := by
  have hm : Measurable (fun w : ℝ ↦ √(2 * w)) := by fun_prop
  have hmain := (hasLaw_add_sq_oddChiSqMixtureMeasure (hindep.comp measurable_id hm) hY
    ((hasLaw_map hm.aemeasurable).comp hW)).2
  rwa [funext mixedPoisson_sqrt_two_mul_expMeasure_eq_geometric.2] at hmain

/-- Erratum witness for the printed transformation `Z = 2 * √W` with `W ~ expMeasure 1`: the
mixed Poisson distribution is `geometricMeasure (1/3)` (`p_0 = 1/3 ≠ 1/2`), and the induced odd
chi-squared mixture is distinct from the `Geometric(1/2)` mixture. -/
theorem mixedPoisson_two_mul_sqrt_expMeasure_ne_geometric :
    let μ_printed : Measure ℝ := (expMeasure 1).map (fun w : ℝ ↦ 2 * √w)
    let ρ_printed : Measure ℝ≥0 := μ_printed.map (fun z : ℝ ↦ Real.toNNReal (z ^ 2 / 2))
    mixedPoissonMeasure ρ_printed = geometricMeasure ⟨1 / 3, by norm_num⟩ ∧
      (∀ k : ℕ, (mixedPoissonMeasure ρ_printed).real {k} = (2 / 3 : ℝ) ^ k * (1 / 3)) ∧
      (mixedPoissonMeasure ρ_printed).real {0} ≠
        (geometricMeasure ⟨1 / 2, by norm_num⟩).real {0} ∧
      oddChiSqMixtureMeasure (fun k ↦ (mixedPoissonMeasure ρ_printed).real {k}) ≠
        oddChiSqMixtureMeasure (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  intro μ_printed ρ_printed
  have hρ_eq : ρ_printed = (gammaMeasure 1 (1 / 2)).map Real.toNNReal := by
    dsimp only [ρ_printed, μ_printed]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcongr : ((fun z : ℝ ↦ Real.toNNReal (z ^ 2 / 2)) ∘ fun w : ℝ ↦ 2 * √w) =ᵐ[expMeasure 1]
        (Real.toNNReal ∘ (2 * ·)) := by
      filter_upwards [ae_pos_expMeasure 1] with w hw; dsimp only [Function.comp_apply]
      rw [show (2 * √w) ^ 2 / 2 = 2 * w by rw [mul_pow, Real.sq_sqrt hw.le]; ring]
    rw [Measure.map_congr hcongr,
      ← Measure.map_map (g := Real.toNNReal) (f := (2 * ·)) (by fun_prop) (by fun_prop),
      expMeasure_eq_gammaMeasure_one 1, gammaMeasure_map_const_mul two_pos]
  have hp3_ne : (⟨1 / 3, by norm_num⟩ : unitInterval) ≠ 0 :=
    fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)
  have hp2_ne : (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 :=
    fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)
  have hmp : mixedPoissonMeasure ρ_printed = geometricMeasure ⟨1 / 3, by norm_num⟩ := by
    have hg1 : gammaMeasure 1 (1 / 2) = gammaMeasure 1 ((1 / 3 : ℝ) / (1 - 1 / 3)) := by norm_num
    rw [hρ_eq, hg1]
    exact mixedPoisson_gammaMeasure_one_eq_geometric ⟨1 / 3, by norm_num⟩
      (by norm_num) (by norm_num)
  have hmasses : ∀ k : ℕ, (mixedPoissonMeasure ρ_printed).real {k} =
      (2 / 3 : ℝ) ^ k * (1 / 3) := fun k ↦ by
    rw [hmp, geometricMeasure_real_singleton hp3_ne k]; ring
  refine ⟨hmp, hmasses, by rw [hmasses 0, geometricMeasure_real_singleton hp2_ne 0]; norm_num,
    fun hmeas_eq ↦ ?_⟩
  have hsum3 : HasSum (fun k : ℕ ↦ (mixedPoissonMeasure ρ_printed).real {k}) 1 := by
    simpa only [hmasses] using
      (hasSum_one_geometricMeasure (p := ⟨1 / 3, by norm_num⟩) hp3_ne).congr_fun fun k ↦ by ring
  have hsum2 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 :=
    (hasSum_one_geometricMeasure (p := ⟨1 / 2, by norm_num⟩) hp2_ne).congr_fun fun k ↦ by ring
  rw [oddChiSqMixtureMeasure_def, oddChiSqMixtureMeasure_def] at hmeas_eq
  have heq_fn := chiSquared_odd_mixture_injective
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ by positivity) hsum3 hsum2
    (by simpa only [add_comm (1 : ℝ)] using hmeas_eq)
  have h0 := congrFun heq_fn 0; rw [hmasses 0] at h0; norm_num at h0

end DeconvolutionAndGeometric

/-! ### 5. Strong consistency of the NPMLE -/

section StrongConsistency

private def subProbSimplex : Set (ℕ → Set.Icc (0 : ℝ) 1) :=
  {q : ℕ → Set.Icc (0 : ℝ) 1 | ∀ N : ℕ, ∑ k ∈ Finset.range N, (q k : ℝ) ≤ 1}

private lemma isClosed_subProbSimplex : IsClosed subProbSimplex := by
  rw [show subProbSimplex = ⋂ N : ℕ,
      {q : ℕ → Set.Icc (0 : ℝ) 1 | ∑ k ∈ Finset.range N, (q k : ℝ) ≤ 1} by
    ext q; simp [subProbSimplex]]
  exact isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const

private instance instCompactSpaceSubProbSimplex : CompactSpace subProbSimplex :=
  isCompact_iff_compactSpace.mp isClosed_subProbSimplex.isCompact

private lemma subProbSimplex_summable (q : subProbSimplex) : Summable (fun k : ℕ ↦ (q.1 k : ℝ)) :=
  summable_of_sum_range_le (fun k ↦ (q.1 k).2.1) q.2

private lemma summable_chiSquaredPDFReal_odd (x : ℝ) :
    Summable (fun k : ℕ ↦ chiSquaredPDFReal (2 * (k : ℝ) + 1) x) := by
  simpa only [one_mul] using
    summable_mul_chiSquaredPDFReal (p := fun _ ↦ (1 : ℝ)) ⟨1, fun _ ↦ by norm_num⟩ x

private def npmlePhi (p₀ q : ℕ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (oddChiSqMixturePDFReal q x - oddChiSqMixturePDFReal p₀ x) /
    (oddChiSqMixturePDFReal q x + oddChiSqMixturePDFReal p₀ x) else 0

private lemma abs_sub_div_add_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |(a - b) / (a + b)| ≤ 1 := by
  have hab : 0 < a + b := by linarith
  rw [abs_div, abs_of_pos hab, div_le_one hab, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma npmlePhi_abs_le_one {p₀ q : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    (hq : ∀ k, 0 ≤ q k) (x : ℝ) : |npmlePhi p₀ q x| ≤ 1 := by
  dsimp only [npmlePhi]; split_ifs with hx
  · exact abs_sub_div_add_le_one (oddChiSqMixturePDFReal_nonneg hq x)
      (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ hx)
  · norm_num

private lemma measurable_npmlePhi {p₀ q : ℕ → ℝ} (hp₀ : ∃ C, ∀ k, |p₀ k| ≤ C)
    (hq : ∃ C, ∀ k, |q k| ≤ C) : Measurable (npmlePhi p₀ q) :=
  Measurable.ite measurableSet_Ioi
    (((measurable_oddChiSqMixturePDFReal hq).sub (measurable_oddChiSqMixturePDFReal hp₀)).div
      ((measurable_oddChiSqMixturePDFReal hq).add (measurable_oddChiSqMixturePDFReal hp₀)))
    measurable_const

private lemma integrable_and_integral_oddChiSqMixturePDFReal_of_summable {q : ℕ → ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq_sum : Summable q) :
    Integrable (oddChiSqMixturePDFReal q) ∧ ∫ x, oddChiSqMixturePDFReal q x = ∑' k, q k := by
  set s : ℝ := ∑' k, q k
  rcases (tsum_nonneg hq0 : 0 ≤ s).eq_or_lt with hs0 | hs_pos
  · have hq_zero : ∀ k, q k = 0 := fun k ↦
      le_antisymm ((hq_sum.le_tsum k fun j _ ↦ hq0 j).trans_eq hs0.symm) (hq0 k)
    have hpdf0 : oddChiSqMixturePDFReal q = 0 := by
      ext x; simp [oddChiSqMixturePDFReal_def, hq_zero]
    change 0 = s at hs0; rw [hpdf0, ← hs0]; exact ⟨integrable_zero _ _ _, integral_zero ℝ ℝ⟩
  · let q' : ℕ → ℝ := fun k ↦ q k / s
    have hq'_nn : ∀ k, 0 ≤ q' k := fun k ↦ div_nonneg (hq0 k) hs_pos.le
    have hq'_sum : HasSum q' 1 := by
      simpa [s, div_self hs_pos.ne'] using hq_sum.hasSum.div_const s
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hpdf_eq : oddChiSqMixturePDFReal q = fun x ↦ s * oddChiSqMixturePDFReal q' x := by
      ext x; rw [oddChiSqMixturePDFReal_def, oddChiSqMixturePDFReal_def, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by dsimp only [q']; field_simp [hs_ne]
    rw [hpdf_eq]; refine ⟨(integrable_oddChiSqMixturePDFReal hq'_nn hq'_sum).const_mul s, ?_⟩
    rw [integral_const_mul, integral_oddChiSqMixturePDFReal hq'_nn hq'_sum, mul_one]

private lemma integral_npmlePhi_neg {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀) (q : subProbSimplex)
    (hne : (fun k : ℕ ↦ (q.1 k : ℝ)) ≠ p₀) :
    ∫ x, npmlePhi p₀ (fun k ↦ (q.1 k : ℝ)) x ∂oddChiSqMixtureMeasure p₀ < 0 := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp₀.nonneg hp₀.hasSum
  let qf : ℕ → ℝ := fun k ↦ (q.1 k : ℝ)
  have hqf_nn : ∀ k, 0 ≤ qf k := fun k ↦ (q.1 k).2.1
  have hqf_sum : Summable qf := subProbSimplex_summable q
  have hqf_le1 : ∑' k, qf k ≤ 1 := hqf_sum.tsum_le_of_sum_range_le q.2
  have hqf_bdd : ∃ C, ∀ k, |qf k| ≤ C :=
    ⟨1, fun k ↦ by rw [abs_of_nonneg (hqf_nn k)]; exact (q.1 k).2.2⟩
  have hp₀_bdd := abs_bound_of_nonneg_hasSum hp₀.nonneg hp₀.hasSum
  have hphi_int_P : Integrable (npmlePhi p₀ qf) (oddChiSqMixtureMeasure p₀) :=
    Integrable.of_bound (measurable_npmlePhi hp₀_bdd hqf_bdd).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact npmlePhi_abs_le_one hp₀ hqf_nn x)
  have hf₀_meas := measurable_oddChiSqMixturePDFReal hp₀_bdd
  have hf₀_nn := oddChiSqMixturePDFReal_nonneg hp₀.nonneg
  have hint_wd := integral_withDensity_ofReal (μ := (volume : Measure ℝ))
    hf₀_meas.aemeasurable (ae_of_all _ hf₀_nn) (npmlePhi p₀ qf)
  rw [← oddChiSqMixtureMeasure_eq_withDensity hp₀.nonneg hp₀.summable] at hint_wd
  simp only [smul_eq_mul] at hint_wd
  have hg_int : Integrable (fun x ↦ oddChiSqMixturePDFReal p₀ x * npmlePhi p₀ qf x) := by
    have hiff := integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure ℝ))
      (f := fun x ↦ ENNReal.ofReal (oddChiSqMixturePDFReal p₀ x))
      (ENNReal.measurable_ofReal.comp hf₀_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      (g := npmlePhi p₀ qf)
    rw [← oddChiSqMixtureMeasure_eq_withDensity hp₀.nonneg hp₀.summable] at hiff
    simpa only [ENNReal.toReal_ofReal (hf₀_nn _), smul_eq_mul] using hiff.mp hphi_int_P
  obtain ⟨hfq_int, hfq_val⟩ :=
    integrable_and_integral_oddChiSqMixturePDFReal_of_summable hqf_nn hqf_sum
  have hf₀_int := integrable_oddChiSqMixturePDFReal hp₀.nonneg hp₀.hasSum
  let D : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) *
    ((oddChiSqMixturePDFReal qf x - oddChiSqMixturePDFReal p₀ x) ^ 2 /
      (oddChiSqMixturePDFReal qf x + oddChiSqMixturePDFReal p₀ x))
  have halg : ∀ x : ℝ, oddChiSqMixturePDFReal p₀ x * npmlePhi p₀ qf x =
      (1 / 2 : ℝ) * (oddChiSqMixturePDFReal qf x - oddChiSqMixturePDFReal p₀ x) - D x :=
    fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · simp [D, npmlePhi, not_lt.mpr hx, oddChiSqMixturePDFReal_of_nonpos qf hx,
          oddChiSqMixturePDFReal_of_nonpos p₀ hx]
      · have hab : oddChiSqMixturePDFReal qf x + oddChiSqMixturePDFReal p₀ x ≠ 0 := by
          linarith [oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ hx,
            oddChiSqMixturePDFReal_nonneg hqf_nn x]
        dsimp only [npmlePhi, D]; simp only [hx, ↓reduceIte]; field_simp [hab]; ring
  have hlin_int : Integrable (fun x ↦
      (1 / 2 : ℝ) * (oddChiSqMixturePDFReal qf x - oddChiSqMixturePDFReal p₀ x)) :=
    (hfq_int.sub hf₀_int).const_mul (1 / 2)
  have hD_int : Integrable D := (hlin_int.sub hg_int).congr
    (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; linarith [halg x])
  have hD_nn : ∀ x, 0 ≤ D x := fun x ↦ mul_nonneg (by positivity) (div_nonneg (sq_nonneg _)
    (add_nonneg (oddChiSqMixturePDFReal_nonneg hqf_nn x) (hf₀_nn x)))
  have hint_D_nn : 0 ≤ ∫ x, D x := integral_nonneg hD_nn
  have hint_eq : ∫ x, npmlePhi p₀ qf x ∂oddChiSqMixtureMeasure p₀ =
      (1 / 2 : ℝ) * ((∑' k, qf k) - 1) - ∫ x, D x := by
    rw [hint_wd, funext halg, integral_sub hlin_int hD_int, integral_const_mul,
      integral_sub hfq_int hf₀_int, hfq_val,
      integral_oddChiSqMixturePDFReal hp₀.nonneg hp₀.hasSum]
  refine lt_of_le_of_ne (by linarith) fun hz ↦ hne ?_
  have hz' : ∫ x, npmlePhi p₀ qf x ∂oddChiSqMixtureMeasure p₀ = 0 := hz
  have hqf_hasSum : HasSum qf 1 := by
    simpa only [show ∑' k, qf k = 1 by linarith] using hqf_sum.hasSum
  have hD_ae0 : D =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hD_nn hD_int).mp (by linarith)
  have hpdf_ae : oddChiSqMixturePDFReal qf =ᵐ[volume] oddChiSqMixturePDFReal p₀ := by
    filter_upwards [hD_ae0] with x hx0
    rcases le_or_gt x 0 with hx | hx
    · rw [oddChiSqMixturePDFReal_of_nonpos qf hx, oddChiSqMixturePDFReal_of_nonpos p₀ hx]
    · have hb := oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ hx
      have ha := oddChiSqMixturePDFReal_nonneg hqf_nn x
      change (1 / 2 : ℝ) * ((oddChiSqMixturePDFReal qf x - oddChiSqMixturePDFReal p₀ x) ^ 2 /
        (oddChiSqMixturePDFReal qf x + oddChiSqMixturePDFReal p₀ x)) = 0 at hx0
      linarith [sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith :
        (oddChiSqMixturePDFReal qf x - oddChiSqMixturePDFReal p₀ x) ^ 2 /
          (oddChiSqMixturePDFReal qf x + oddChiSqMixturePDFReal p₀ x) = 0)).resolve_right
            (by linarith))]
  have hmeas_eq : oddChiSqMixtureMeasure qf = oddChiSqMixtureMeasure p₀ := by
    rw [oddChiSqMixtureMeasure_eq_withDensity hqf_nn hqf_sum,
      oddChiSqMixtureMeasure_eq_withDensity hp₀.nonneg hp₀.summable]
    exact withDensity_congr_ae (hpdf_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [oddChiSqMixtureMeasure_def, oddChiSqMixtureMeasure_def] at hmeas_eq
  exact chiSquared_odd_mixture_injective hqf_nn hp₀.nonneg hqf_hasSum hp₀.hasSum
    (by simpa only [add_comm (1 : ℝ)] using hmeas_eq)

private lemma npmle_empirical_npmlePhi_nonneg {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {p₀ p_hat : ℕ → ℝ} (hp₀ : IsProbSimplex p₀) (h_hat : IsNPMLE x p_hat) :
    0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, npmlePhi p₀ p_hat (x i) := by
  let m : ℕ → ℝ := fun k ↦ (p_hat k + p₀ k) / 2
  have hm_simplex : IsProbSimplex m := ⟨fun k ↦ by
      dsimp only [m]; linarith [h_hat.1.nonneg k, hp₀.nonneg k],
    by simpa using (h_hat.1.hasSum.add hp₀.hasSum).div_const 2⟩
  have hm_pdf : ∀ y : ℝ, oddChiSqMixturePDFReal m y =
      (oddChiSqMixturePDFReal p_hat y + oddChiSqMixturePDFReal p₀ y) / 2 := fun y ↦ by
    have hs1 := summable_mul_chiSquaredPDFReal
      (abs_bound_of_nonneg_hasSum h_hat.1.nonneg h_hat.1.hasSum) y
    have hs2 := summable_mul_chiSquaredPDFReal
      (abs_bound_of_nonneg_hasSum hp₀.nonneg hp₀.hasSum) y
    rw [oddChiSqMixturePDFReal_def, oddChiSqMixturePDFReal_def, oddChiSqMixturePDFReal_def,
      ← Summable.tsum_add hs1 hs2, ← tsum_div_const]
    exact tsum_congr fun k ↦ by dsimp only [m]; ring
  have hll := h_hat.2 m hm_simplex
  rw [oddChiSqLogLikelihood_def, oddChiSqLogLikelihood_def] at hll
  have hsum_nn : 0 ≤ ∑ i : Fin n, (Real.log (oddChiSqMixturePDFReal p_hat (x i)) -
      Real.log (oddChiSqMixturePDFReal m (x i))) := by rw [Finset.sum_sub_distrib]; linarith
  refine mul_nonneg (by positivity) (hsum_nn.trans (Finset.sum_le_sum fun i _ ↦ ?_))
  have ha := oddChiSqMixturePDFReal_pos_of_isProbSimplex h_hat.1 (hx i)
  have hb := oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ (hx i)
  have hab : 0 < oddChiSqMixturePDFReal p_hat (x i) + oddChiSqMixturePDFReal p₀ (x i) := by
    linarith
  rw [hm_pdf (x i), ← Real.log_div ha.ne' (by positivity),
    show oddChiSqMixturePDFReal p_hat (x i) /
        ((oddChiSqMixturePDFReal p_hat (x i) + oddChiSqMixturePDFReal p₀ (x i)) / 2) =
      2 * oddChiSqMixturePDFReal p_hat (x i) /
        (oddChiSqMixturePDFReal p_hat (x i) + oddChiSqMixturePDFReal p₀ (x i)) by
      field_simp [hab.ne']]
  linarith [Real.log_le_sub_one_of_pos (div_pos (mul_pos two_pos ha) hab),
    show 2 * oddChiSqMixturePDFReal p_hat (x i) /
        (oddChiSqMixturePDFReal p_hat (x i) + oddChiSqMixturePDFReal p₀ (x i)) - 1 =
      npmlePhi p₀ p_hat (x i) by
    dsimp only [npmlePhi]; simp only [hx i, ↓reduceIte]; field_simp [hab.ne']; ring]

private def npmleCyl (q : subProbSimplex) (N : ℕ) : Set subProbSimplex :=
  {r : subProbSimplex | ∀ k < N, |(r.1 k : ℝ) - (q.1 k : ℝ)| < 1 / ((N : ℝ) + 1)}

private lemma isOpen_npmleCyl (q : subProbSimplex) (N : ℕ) : IsOpen (npmleCyl q N) := by
  rw [show npmleCyl q N = ⋂ k ∈ Finset.range N,
      {r : subProbSimplex | |(r.1 k : ℝ) - (q.1 k : ℝ)| < 1 / ((N : ℝ) + 1)} by
    ext r; simp [npmleCyl]]
  exact isOpen_biInter_finset fun k _ ↦ isOpen_lt
    (continuous_abs.comp ((continuous_subtype_val.comp
      ((continuous_apply k).comp continuous_subtype_val)).sub continuous_const)) continuous_const

private def npmleEnvPDF (q : subProbSimplex) (N : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range N,
      ((q.1 k : ℝ) + 1 / ((N : ℝ) + 1)) * chiSquaredPDFReal (2 * (k : ℝ) + 1) x) +
    ∑' k : ℕ, chiSquaredPDFReal (2 * ((k + N : ℕ) : ℝ) + 1) x

private def npmlePsi (p₀ : ℕ → ℝ) (q : subProbSimplex) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then (npmleEnvPDF q N x - oddChiSqMixturePDFReal p₀ x) /
    (npmleEnvPDF q N x + oddChiSqMixturePDFReal p₀ x) else 0

private lemma measurable_npmlePsi {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    (q : subProbSimplex) (N : ℕ) : Measurable (npmlePsi p₀ q N) := by
  have h1 : Measurable (fun x : ℝ ↦ ∑' k : ℕ, chiSquaredPDFReal (2 * ((k + N : ℕ) : ℝ) + 1) x) :=
    measurable_of_tendsto_metrizable
      (f := fun M x ↦ ∑ k ∈ Finset.range M, chiSquaredPDFReal (2 * ((k + N : ℕ) : ℝ) + 1) x)
      (fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_chiSquaredPDFReal _)
      (tendsto_pi_nhds.mpr fun x ↦
        ((summable_nat_add_iff N).mpr (summable_chiSquaredPDFReal_odd x)).hasSum.tendsto_sum_nat)
  have henv : Measurable (npmleEnvPDF q N) :=
    (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (measurable_chiSquaredPDFReal _)).add h1
  have hf₀ := measurable_oddChiSqMixturePDFReal (abs_bound_of_nonneg_hasSum hp₀.nonneg hp₀.hasSum)
  exact Measurable.ite measurableSet_Ioi ((henv.sub hf₀).div (henv.add hf₀)) measurable_const

private lemma npmlePsi_abs_le_one {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    (q : subProbSimplex) (N : ℕ) (x : ℝ) : |npmlePsi p₀ q N x| ≤ 1 := by
  dsimp only [npmlePsi]; split_ifs with hx
  · exact abs_sub_div_add_le_one (add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (by have := (q.1 k).2.1; positivity) (chiSquaredPDFReal_nonneg (by positivity) x))
      (tsum_nonneg fun _ ↦ chiSquaredPDFReal_nonneg (by positivity) x))
      (oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ hx)
  · norm_num

private lemma npmlePhi_le_npmlePsi {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    {q r : subProbSimplex} {N : ℕ} (hr : r ∈ npmleCyl q N) (x : ℝ) :
    npmlePhi p₀ (fun k ↦ (r.1 k : ℝ)) x ≤ npmlePsi p₀ q N x := by
  dsimp only [npmlePhi, npmlePsi]; split_ifs with hx
  · have hb := oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ hx
    have hfr_nn := oddChiSqMixturePDFReal_nonneg (fun k ↦ (r.1 k).2.1) x
    have hs_r := summable_mul_chiSquaredPDFReal (p := fun k ↦ (r.1 k : ℝ))
      ⟨1, fun k ↦ by rw [abs_of_nonneg (r.1 k).2.1]; exact (r.1 k).2.2⟩ x
    have hs_1 := summable_chiSquaredPDFReal_odd x
    have hfr_le : oddChiSqMixturePDFReal (fun k ↦ (r.1 k : ℝ)) x ≤ npmleEnvPDF q N x := by
      rw [oddChiSqMixturePDFReal_def, ← hs_r.sum_add_tsum_nat_add N, npmleEnvPDF]
      exact add_le_add (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (by linarith [(abs_lt.mp (hr k (Finset.mem_range.mp hk))).2])
          (chiSquaredPDFReal_nonneg (by positivity) x))
        (Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_left
            (chiSquaredPDFReal_nonneg (by positivity) x) (r.1 (k + N)).2.2)
          ((summable_nat_add_iff N).mpr hs_r) ((summable_nat_add_iff N).mpr hs_1))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact le_rfl

private lemma exists_npmlePsi_integral_neg {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    (q : subProbSimplex) (hne : (fun k : ℕ ↦ (q.1 k : ℝ)) ≠ p₀) :
    ∃ N : ℕ, ∫ x, npmlePsi p₀ q N x ∂oddChiSqMixtureMeasure p₀ < 0 := by
  let P₀ := oddChiSqMixtureMeasure p₀
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp₀.nonneg hp₀.hasSum
  have hpt : ∀ x : ℝ, Tendsto (fun N : ℕ ↦ npmlePsi p₀ q N x) atTop
      (𝓝 (npmlePhi p₀ (fun k ↦ (q.1 k : ℝ)) x)) := fun x ↦ by
    by_cases hx : 0 < x
    · dsimp only [npmlePsi, npmlePhi]; simp only [hx, ↓reduceIte]
      have hs_q := summable_mul_chiSquaredPDFReal (p := fun k ↦ (q.1 k : ℝ))
        ⟨1, fun k ↦ by rw [abs_of_nonneg (q.1 k).2.1]; exact (q.1 k).2.2⟩ x
      have hs_1 := summable_chiSquaredPDFReal_odd x
      have henv_eq : ∀ N : ℕ, npmleEnvPDF q N x =
          (∑ k ∈ Finset.range N, (q.1 k : ℝ) * chiSquaredPDFReal (2 * (k : ℝ) + 1) x) +
            (1 / ((N : ℝ) + 1)) * (∑ k ∈ Finset.range N, chiSquaredPDFReal (2 * (k : ℝ) + 1) x) +
            ((∑' k : ℕ, chiSquaredPDFReal (2 * (k : ℝ) + 1) x) -
              ∑ k ∈ Finset.range N, chiSquaredPDFReal (2 * (k : ℝ) + 1) x) := fun N ↦ by
        rw [npmleEnvPDF, show ∑' k : ℕ, chiSquaredPDFReal (2 * ((k + N : ℕ) : ℝ) + 1) x =
            (∑' k : ℕ, chiSquaredPDFReal (2 * (k : ℝ) + 1) x) -
              ∑ k ∈ Finset.range N, chiSquaredPDFReal (2 * (k : ℝ) + 1) x by
          linarith [hs_1.sum_add_tsum_nat_add N], Finset.mul_sum, show ∑ k ∈ Finset.range N,
              ((q.1 k : ℝ) + 1 / ((N : ℝ) + 1)) * chiSquaredPDFReal (2 * (k : ℝ) + 1) x =
            (∑ k ∈ Finset.range N, (q.1 k : ℝ) * chiSquaredPDFReal (2 * (k : ℝ) + 1) x) +
              ∑ k ∈ Finset.range N, 1 / ((N : ℝ) + 1) * chiSquaredPDFReal (2 * (k : ℝ) + 1) x by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, add_assoc]
      have ht1 : Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.range N, (q.1 k : ℝ) * chiSquaredPDFReal (2 * (k : ℝ) + 1) x) atTop
          (𝓝 (oddChiSqMixturePDFReal (fun k ↦ (q.1 k : ℝ)) x)) :=
        oddChiSqMixturePDFReal_def _ x ▸ hs_q.hasSum.tendsto_sum_nat
      have ht2 : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) + 1)) *
          (∑ k ∈ Finset.range N, chiSquaredPDFReal (2 * (k : ℝ) + 1) x)) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul hs_1.hasSum.tendsto_sum_nat
      have ht3 : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, chiSquaredPDFReal (2 * (k : ℝ) + 1) x) -
          ∑ k ∈ Finset.range N, chiSquaredPDFReal (2 * (k : ℝ) + 1) x) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds
          (x := ∑' k : ℕ, chiSquaredPDFReal (2 * (k : ℝ) + 1) x)).sub hs_1.hasSum.tendsto_sum_nat
      have henv_lim : Tendsto (fun N : ℕ ↦ npmleEnvPDF q N x) atTop
          (𝓝 (oddChiSqMixturePDFReal (fun k ↦ (q.1 k : ℝ)) x)) := by
        simp_rw [henv_eq]; simpa only [add_zero] using (ht1.add ht2).add ht3
      exact (henv_lim.sub tendsto_const_nhds).div (henv_lim.add tendsto_const_nhds) (by
        linarith [oddChiSqMixturePDFReal_nonneg (fun k ↦ (q.1 k).2.1) x,
          oddChiSqMixturePDFReal_pos_of_isProbSimplex hp₀ hx])
    · simp [npmlePsi, npmlePhi, hx]
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ x, npmlePsi p₀ q N x ∂P₀) atTop
      (𝓝 (∫ x, npmlePhi p₀ (fun k ↦ (q.1 k : ℝ)) x ∂P₀)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (measurable_npmlePsi hp₀ q N).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun N ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact npmlePsi_abs_le_one hp₀ q N x) (ae_of_all _ hpt)
  exact ((tendsto_order.mp hint_lim).2 0 (integral_npmlePhi_neg hp₀ q hne)).exists

private lemma tendsto_tsum_abs_sub_of_isProbSimplex {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    {p_hat : ℕ → ℕ → ℝ} (h_simplex : ∀ n ≥ 1, IsProbSimplex (p_hat n))
    (h_coord : ∀ k : ℕ, Tendsto (fun n ↦ p_hat n k) atTop (𝓝 (p₀ k))) :
    Tendsto (fun n ↦ ∑' k : ℕ, |p_hat n k - p₀ k|) atTop (𝓝 0) := by
  have htann : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, max (0 : ℝ) (p₀ k - p_hat n k)) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hp₀.summable
      (f := fun n k ↦ max (0 : ℝ) (p₀ k - p_hat n k)) (g := fun _ ↦ (0 : ℝ))
      (fun k ↦ by
        simpa only [sub_self, max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max
          ((tendsto_const_nhds (x := p₀ k)).sub (h_coord k)))
      (by
        filter_upwards [eventually_ge_atTop 1] with n hn k
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
        exact max_le (hp₀.nonneg k) (sub_le_self _ ((h_simplex n hn).nonneg k)))
  refine (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul htann :
      Tendsto (fun n : ℕ ↦ 2 * ∑' k : ℕ, max (0 : ℝ) (p₀ k - p_hat n k)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpn := h_simplex n hn
  have hmax_sum : Summable (fun k : ℕ ↦ max (0 : ℝ) (p₀ k - p_hat n k)) :=
    hp₀.summable.of_nonneg_of_le (fun _ ↦ le_max_left 0 _) fun k ↦
      max_le (hp₀.nonneg k) (sub_le_self _ (hpn.nonneg k))
  have halg : (fun k : ℕ ↦ |p_hat n k - p₀ k|) =
      fun k : ℕ ↦ 2 * max (0 : ℝ) (p₀ k - p_hat n k) + (p_hat n k - p₀ k) := by
    ext k; rcases le_or_gt (p₀ k) (p_hat n k) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    · rw [abs_of_neg (sub_neg.mpr hgt), max_eq_right (sub_pos.mpr hgt).le]; ring
  rw [halg, Summable.tsum_add (hmax_sum.mul_left 2) (hpn.summable.sub hp₀.summable),
    tsum_mul_left, Summable.tsum_sub hpn.summable hp₀.summable, hpn.tsum_eq_one,
    hp₀.tsum_eq_one, sub_self, add_zero]

/-- Strong consistency of the NPMLE on the canonical product probability space: for any `p₀` in
`IsProbSimplex`, almost every infinite sample path `ω` under
`Measure.infinitePi (fun _ : ℕ ↦ oddChiSqMixtureMeasure p₀)` has the property that every sequence
`p_hat` of NPMLEs converges to `p₀` both coordinatewise and in `ℓ¹`. -/
theorem tendsto_npmle_oddChiSq_ae {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oddChiSqMixtureMeasure p₀),
      ∀ p_hat : ℕ → ℕ → ℝ,
        (∀ n ≥ 1, IsNPMLE (fun i : Fin n ↦ ω i) (p_hat n)) →
          (∀ k : ℕ, Tendsto (fun n ↦ p_hat n k) atTop (𝓝 (p₀ k))) ∧
            Tendsto (fun n ↦ ∑' k : ℕ, |p_hat n k - p₀ k|) atTop (𝓝 0) := by
  let Q : Measure ℝ := oddChiSqMixtureMeasure p₀
  let _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_oddChiSqMixtureMeasure hp₀.nonneg hp₀.hasSum
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  have hae_pos : ∀ᵐ ω ∂P_inf, ∀ i : ℕ, 0 < ω i := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ Q) i).quasiMeasurePreserving.ae
      (ae_pos_oddChiSqMixtureMeasure p₀)
  have hae_pair : ∀ (k₀ m : ℕ), ∀ᵐ ω ∂P_inf, ∀ p_hat : ℕ → ℕ → ℝ,
      (∀ n ≥ 1, IsNPMLE (fun i : Fin n ↦ ω i) (p_hat n)) →
        ∀ᶠ n in atTop, |p_hat n k₀ - p₀ k₀| < 1 / ((m : ℝ) + 1) := fun k₀ m ↦ by
    let K_set : Set subProbSimplex :=
      {r : subProbSimplex | 1 / ((m : ℝ) + 1) ≤ |(r.1 k₀ : ℝ) - p₀ k₀|}
    have hK_closed : IsClosed K_set := isClosed_le continuous_const
      (continuous_abs.comp ((continuous_subtype_val.comp
        ((continuous_apply k₀).comp continuous_subtype_val)).sub continuous_const))
    choose N_fn hN_neg using fun q : K_set ↦ exists_npmlePsi_integral_neg hp₀ q.1 fun heq ↦ by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hle : 1 / ((m : ℝ) + 1) ≤ |(q.1.1 k₀ : ℝ) - p₀ k₀| := q.2
      rw [congrFun heq k₀, sub_self, abs_zero] at hle; linarith
    obtain ⟨F, hF_cover⟩ := hK_closed.isCompact.elim_finite_subcover
      (fun q : K_set ↦ npmleCyl q.1 (N_fn q)) (fun q ↦ isOpen_npmleCyl q.1 (N_fn q))
      (fun r hr ↦ Set.mem_iUnion.mpr ⟨⟨r, hr⟩,
        fun _ _ ↦ by simp only [sub_self, abs_zero]; positivity⟩)
    have hae_slln : ∀ᵐ ω ∂P_inf, ∀ q ∈ F,
        Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, npmlePsi p₀ q.1 (N_fn q) (ω i))
          atTop (𝓝 (∫ x, npmlePsi p₀ q.1 (N_fn q) x ∂Q)) := by
      rw [eventually_all_finset]; intro q _
      exact strong_law_ae_infinitePi Q (Integrable.of_bound
        (measurable_npmlePsi hp₀ q.1 (N_fn q)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact npmlePsi_abs_le_one hp₀ q.1 (N_fn q) x))
    filter_upwards [hae_pos, hae_slln] with ω hω_pos hω_slln p_hat hp_hat
    have hev_neg : ∀ᶠ (n : ℕ) in atTop, ∀ q ∈ F,
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, npmlePsi p₀ q.1 (N_fn q) (ω i) < 0 := by
      rw [eventually_all_finset]; intro q hqF
      simpa only [smul_eq_mul] using (tendsto_order.mp (hω_slln q hqF)).2 0 (hN_neg q)
    filter_upwards [eventually_ge_atTop 1, hev_neg] with n hn hneg_all
    by_contra hnot_lt
    have hpn_s := (hp_hat n hn).1
    let r_hat : subProbSimplex := ⟨fun k ↦ ⟨p_hat n k, hpn_s.nonneg k, hpn_s.le_one k⟩, fun N ↦
      (hpn_s.summable.sum_le_tsum (Finset.range N) fun k _ ↦ hpn_s.nonneg k).trans_eq
        hpn_s.tsum_eq_one⟩
    have hr_K : r_hat ∈ K_set := le_of_not_gt hnot_lt
    have hr_cov := hF_cover hr_K
    simp only [Set.mem_iUnion, exists_prop] at hr_cov; obtain ⟨q, hqF, hr_cyl⟩ := hr_cov
    have hemp_nn := npmle_empirical_npmlePhi_nonneg hn (fun i ↦ hω_pos i) hp₀ (hp_hat n hn)
    have hemp_le : (n : ℝ)⁻¹ * ∑ i : Fin n, npmlePhi p₀ (p_hat n) (ω i) ≤
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, npmlePsi p₀ q.1 (N_fn q) (ω i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ npmlePsi p₀ q.1 (N_fn q) (ω i)) n]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ npmlePhi_le_npmlePsi hp₀ hr_cyl (ω i)) (by positivity)
    linarith [hneg_all q hqF]
  filter_upwards [ae_all_iff.mpr fun k₀ ↦ ae_all_iff.mpr fun m ↦ hae_pair k₀ m]
    with ω hω p_hat hp_hat
  have h_coord : ∀ k : ℕ, Tendsto (fun n ↦ p_hat n k) atTop (𝓝 (p₀ k)) := fun k ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hinv_lt : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; linarith [(div_lt_iff₀ hε).mp hm]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω k m p_hat hp_hat)
    exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq]; exact (hN₀ n hn).trans hinv_lt⟩
  exact ⟨h_coord, tendsto_tsum_abs_sub_of_isProbSimplex hp₀ (fun n hn ↦ (hp_hat n hn).1) h_coord⟩

/-- Strong consistency of the NPMLE for any sequence `X : ℕ → Ω → ℝ` of i.i.d. observations with
law `oddChiSqMixtureMeasure p₀` on an arbitrary measurable space `(Ω, P)`. -/
theorem tendsto_npmle_oddChiSq_ae_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p₀ : ℕ → ℝ} (hp₀ : IsProbSimplex p₀)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (oddChiSqMixtureMeasure p₀) P) :
    ∀ᵐ ω ∂P, ∀ p_hat : ℕ → ℕ → ℝ,
      (∀ n ≥ 1, IsNPMLE (fun i : Fin n ↦ X i ω) (p_hat n)) →
        (∀ k : ℕ, Tendsto (fun n ↦ p_hat n k) atTop (𝓝 (p₀ k))) ∧
          Tendsto (fun n ↦ ∑' k : ℕ, |p_hat n k - p₀ k|) atTop (𝓝 0) := by
  let X' : ℕ → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (X i)
  have hae_eq : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hf_meas : Measurable (fun ω i ↦ X' i ω) :=
    Measurable.of_eval fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hlaw_pi : HasLaw (fun ω i ↦ X' i ω)
      (Measure.infinitePi fun _ : ℕ ↦ oddChiSqMixtureMeasure p₀) P :=
    (hindep.congr hae_eq).hasLaw_infinitePi (fun i ↦ (hlaw i).congr (hae_eq i).symm)
      hf_meas.aemeasurable
  have hqmp : QuasiMeasurePreserving (fun ω i ↦ X' i ω) P
      (Measure.infinitePi fun _ : ℕ ↦ oddChiSqMixtureMeasure p₀) :=
    ⟨hf_meas.aemeasurable, by rw [hlaw_pi.map_eq]⟩
  filter_upwards [ae_all_iff.mpr hae_eq, hqmp.ae (tendsto_npmle_oddChiSq_ae hp₀)]
    with ω hω_eq hω_cons p_hat hp_hat
  exact hω_cons p_hat fun n hn ↦ by
    simpa only [show (fun i : Fin n ↦ X' i ω) = fun i : Fin n ↦ X i ω from
      funext fun i ↦ (hω_eq i).symm] using hp_hat n hn

end StrongConsistency

end Papers.arxiv_2206_11094
