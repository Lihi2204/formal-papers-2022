module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Moments and Linear Expansion for `arXiv:2207.00926v1`

This module formalizes rejection probabilities, first and second moments, bivariate Gaussian density
covariance formulas, and the exact linear expansion terms $m(\bar{V}, \bar{R})$ and
$r(\bar{V}, \bar{R})$ for `arXiv:2207.00926v1`.

## Main declarations

- `Papers.arxiv_2207_00926.xiFun`, `xiBar`, `expVBar`, `expSBar`, `expRBar`, `mTerm`, `rTerm`,
  `covTest`, `V1`, `V1Exact`, `V2`.
- `Papers.arxiv_2207_00926.covTest_eq_integral`,
  `Papers.arxiv_2207_00926.cov_testInd_eq_integral`.
- `Papers.arxiv_2207_00926.variance_mTerm_eq_V1Exact_add_V2`,
  `Papers.arxiv_2207_00926.variance_mTerm_eq_V1_add_V2_sub`,
  `Papers.arxiv_2207_00926.variance_mTerm_eq_V1_add_V2`,
  `Papers.arxiv_2207_00926.not_variance_mTerm_eq_V1_add_V2`.

## Source correspondence

- `FDP-JASA.tex` Sections 2 and 3.1: `xiFun`, `xiBar`, `mTerm`, `rTerm`, `V1`, `V2`, and the
  bivariate Gaussian density integral for `covTest`.
- `Supp.tex` Section 3 (decomposition of $m(\bar{V}, \bar{R})$).

## Formalization Notes

- As noted in `variance_mTerm_eq_V1Exact_add_V2` and `not_variance_mTerm_eq_V1_add_V2`, the exact
  variance of $m(\bar{V}, \bar{R})$ uses `V1Exact` (with $\sum_{j \in \mathcal{H}_1} \xi_j (1 -
  \xi_j)$) rather than `V1` (with $p_1 \bar{\xi}(1 - \bar{\xi})$), which differs strictly whenever
  $p_0 > 0$ and the $\xi_j$ for $j \in \mathcal{H}_1$ are not all equal.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal MatrixOrder Finset RealInnerProductSpace

namespace Papers.arxiv_2207_00926

/-! ### Signal rejection probabilities, moments, and linear expansion -/

section MomentsAndExpansion

/-- The alternative rejection probability $\xi(\mu_j) = \Phi(z_{t/2} + \mu_j) +
\Phi(z_{t/2} - \mu_j)$. -/
def xiFun (t μj : ℝ) : ℝ :=
  phiCdf (zQuantile t + μj) + phiCdf (zQuantile t - μj)

/-- Definitional equality for `xiFun`. -/
theorem xiFun_def (t μj : ℝ) :
    xiFun t μj = phiCdf (zQuantile t + μj) + phiCdf (zQuantile t - μj) :=
  rfl

/-- Average signal rejection probability $\bar{\xi} = p_1^{-1} \sum_{j \in \mathcal{H}_1} \xi_j$.
-/
def xiBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ j ∈ H1 μ, xiFun t (μ j)) / p1 μ

/-- Definitional equality for `xiBar`. -/
theorem xiBar_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    xiBar t μ = (∑ j ∈ H1 μ, xiFun t (μ j)) / p1 μ :=
  rfl

/-- At $\mu_j = 0$, the rejection probability equals `t` for `t ∈ (0, 1)`. -/
@[simp]
theorem xiFun_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : xiFun t 0 = t := by
  rw [xiFun_def, add_zero, sub_zero, phiCdf_zQuantile ht]
  ring

/-- `xiFun t` is an even function of the signal $\mu_j$. -/
theorem xiFun_neg (t μj : ℝ) : xiFun t (-μj) = xiFun t μj := by
  rw [xiFun_def, xiFun_def, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- `xiFun t μj` is strictly positive for all `t` and `μj`. -/
theorem xiFun_pos (t μj : ℝ) : 0 < xiFun t μj :=
  add_pos (phiCdf_pos _) (phiCdf_pos _)

/-- `xiFun t μj` has derivative `phiPdf (zQuantile t + μj) - phiPdf (zQuantile t - μj)` in
`μj`. -/
private theorem hasDerivAt_xiFun (t μj : ℝ) :
    HasDerivAt (fun m => xiFun t m)
      (phiPdf (zQuantile t + μj) - phiPdf (zQuantile t - μj)) μj := by
  have h1 : HasDerivAt (fun m : ℝ => phiCdf (zQuantile t + m))
      (phiPdf (zQuantile t + μj) * 1) μj :=
    (hasDerivAt_phiCdf _).comp μj ((hasDerivAt_id' μj).const_add (zQuantile t))
  have h2 : HasDerivAt (fun m : ℝ => phiCdf (zQuantile t - m))
      (phiPdf (zQuantile t - μj) * (-1)) μj :=
    (hasDerivAt_phiCdf _).comp μj ((hasDerivAt_id' μj).const_sub (zQuantile t))
  refine (h1.add h2).congr_deriv ?_
  ring

/-- For `t ∈ (0, 1)`, `m ↦ xiFun t m` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_xiFun_Ici {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    StrictMonoOn (xiFun t) (Set.Ici 0) := by
  have hz : zQuantile t < 0 := zQuantile_lt_zero ht
  have hcont : Continuous (xiFun t) :=
    continuous_iff_continuousAt.mpr fun m => (hasDerivAt_xiFun t m).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun m hm => ?_
  rw [interior_Ici, Set.mem_Ioi] at hm
  rw [(hasDerivAt_xiFun t m).deriv, sub_pos]
  have hle : |zQuantile t + m| < |zQuantile t - m| := by
    rw [abs_of_neg (by linarith : zQuantile t - m < 0)]
    rcases le_or_gt (zQuantile t + m) 0 with h | h
    · rw [abs_of_nonpos h]
      linarith
    · rw [abs_of_pos h]
      linarith
  have hlt := strictAntiOn_phiPdf_Ici (abs_nonneg (zQuantile t + m))
    (abs_nonneg (zQuantile t - m)) hle
  have hev : ∀ u : ℝ, phiPdf |u| = phiPdf u := fun u => by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, phiPdf_neg]
  simpa only [hev] using hlt

/-- For `t ∈ (0, 1)`, `t ≤ xiFun t μj` for every `μj`. -/
theorem xiFun_ge_t {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (μj : ℝ) : t ≤ xiFun t μj := by
  have h0 : xiFun t 0 = t := xiFun_zero ht
  have hm : ∀ m : ℝ, 0 ≤ m → t ≤ xiFun t m := fun m hm => by
    have hle := (strictMonoOn_xiFun_Ici ht).monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm) hm
    rwa [h0] at hle
  rcases le_total 0 μj with h | h
  · exact hm μj h
  · rw [← xiFun_neg t μj]
    exact hm (-μj) (neg_nonneg.mpr h)

/-- For `t ∈ (0, 1)`, `t < xiFun t μj` whenever `μj ≠ 0`. -/
theorem xiFun_gt_t {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {μj : ℝ} (hμ : μj ≠ 0) :
    t < xiFun t μj := by
  have h0 : xiFun t 0 = t := xiFun_zero ht
  have hm : ∀ m : ℝ, 0 < m → t < xiFun t m := fun m hm => by
    have hlt := strictMonoOn_xiFun_Ici ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm.le) hm
    rwa [h0] at hlt
  rcases lt_or_gt_of_ne hμ with h | h
  · rw [← xiFun_neg t μj]
    exact hm (-μj) (neg_pos.mpr h)
  · exact hm μj h

/-- For `t ∈ (0, 1)`, `xiFun t μj < 1` for every `μj`. -/
theorem xiFun_lt_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (μj : ℝ) : xiFun t μj < 1 := by
  have hz : zQuantile t < 0 := zQuantile_lt_zero ht
  have hlt : zQuantile t + μj < -zQuantile t + μj := by linarith
  have h1 : phiCdf (zQuantile t + μj) < phiCdf (-zQuantile t + μj) := strictMono_phiCdf hlt
  have h2 : phiCdf (-zQuantile t + μj) = 1 - phiCdf (zQuantile t - μj) := by
    rw [← phiCdf_neg (zQuantile t - μj)]
    congr 1
    ring
  rw [xiFun_def]
  linarith

/-- For `t ∈ (0, 1)` and `0 < p1 μ`, `t ≤ xiBar t μ` (in fact `t < xiBar t μ`). -/
theorem xiBar_ge_t {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {μ : EuclideanSpace ℝ (Fin p)}
    (hp1 : 0 < p1 μ) : t ≤ xiBar t μ := by
  have hp1_pos : (0 : ℝ) < p1 μ := Nat.cast_pos.mpr hp1
  rw [xiBar_def, le_div_iff₀ hp1_pos, p1_def,
    show t * (#(H1 μ) : ℝ) = ∑ _j ∈ H1 μ, t by simp [mul_comm]]
  exact Finset.sum_le_sum fun j _ => xiFun_ge_t ht (μ j)

/-- For `t ∈ (0, 1)` and `0 < p1 μ`, `t < xiBar t μ`. -/
theorem xiBar_gt_t {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {μ : EuclideanSpace ℝ (Fin p)}
    (hp1 : 0 < p1 μ) : t < xiBar t μ := by
  have hp1_pos : (0 : ℝ) < p1 μ := Nat.cast_pos.mpr hp1
  rw [xiBar_def, lt_div_iff₀ hp1_pos, p1_def,
    show t * (#(H1 μ) : ℝ) = ∑ _j ∈ H1 μ, t by simp [mul_comm]]
  have hne : (H1 μ).Nonempty := Finset.card_pos.mp (p1_def μ ▸ hp1)
  exact Finset.sum_lt_sum (fun j _ => xiFun_ge_t ht (μ j))
    (let ⟨j, hj⟩ := hne; ⟨j, hj, xiFun_gt_t ht ((mem_H1_iff μ j).mp hj)⟩)

/-- For `t ∈ (0, 1)` and `0 < p1 μ`, `xiBar t μ < 1`. -/
theorem xiBar_lt_one {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {μ : EuclideanSpace ℝ (Fin p)}
    (hp1 : 0 < p1 μ) : xiBar t μ < 1 := by
  have hp1_pos : (0 : ℝ) < p1 μ := Nat.cast_pos.mpr hp1
  rw [xiBar_def, div_lt_one hp1_pos, p1_def,
    show (#(H1 μ) : ℝ) = ∑ _j ∈ H1 μ, (1 : ℝ) by simp]
  have hne : (H1 μ).Nonempty := Finset.card_pos.mp (p1_def μ ▸ hp1)
  exact Finset.sum_lt_sum (fun j _ => (xiFun_lt_one ht (μ j)).le)
    (let ⟨j, hj⟩ := hne; ⟨j, hj, xiFun_lt_one ht (μ j)⟩)

/-- For `t ∈ (0, 1)` and `0 < p1 μ`, `0 < xiBar t μ`. -/
theorem xiBar_pos {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {μ : EuclideanSpace ℝ (Fin p)}
    (hp1 : 0 < p1 μ) : 0 < xiBar t μ :=
  lt_of_lt_of_le ht.1 (xiBar_ge_t ht hp1)

/-- One-dimensional expectation of `|x| > |zQuantile t|` under `gaussianReal m 1`. -/
private theorem integral_ind_abs_gt_gaussianReal {t m : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ x : ℝ, (if |zQuantile t| < |x| then (1 : ℝ) else 0) ∂gaussianReal m 1 = xiFun t m := by
  have hz : zQuantile t < 0 := zQuantile_lt_zero ht
  have habs : |zQuantile t| = -zQuantile t := abs_of_neg hz
  set c : ℝ := -zQuantile t
  have hc : 0 < c := neg_pos.mpr hz
  have hset : {x : ℝ | |zQuantile t| < |x|} = Set.Iio (-c) ∪ Set.Ioi c := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, habs, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hmeas_set : MeasurableSet {x : ℝ | |zQuantile t| < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hfun : (fun x : ℝ => if |zQuantile t| < |x| then (1 : ℝ) else 0) =
      {x : ℝ | |zQuantile t| < |x|}.indicator (fun _ => (1 : ℝ)) := by
    ext x
    simp [Set.indicator_apply]
  rw [hfun, show {x : ℝ | |zQuantile t| < |x|}.indicator (fun _ => (1 : ℝ)) =
      {x : ℝ | |zQuantile t| < |x|}.indicator 1 from rfl,
    integral_indicator_one hmeas_set, hset]
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
  rw [measureReal_union hdisj measurableSet_Ioi]
  have _hnull := nullSingletonClass_gaussianReal (μ := m) one_ne_zero
  have hIio : (gaussianReal m 1).real (Set.Iio (-c)) = phiCdf (zQuantile t - m) := by
    rw [measureReal_congr (Iio_ae_eq_Iic (a := -c)), ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero (-c)]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, c, neg_neg, phiCdf_def]
  have hIoi : (gaussianReal m 1).real (Set.Ioi c) = phiCdf (zQuantile t + m) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero c, phiCdf_def]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one, c]
    congr 2
    ring
  rw [hIio, hIoi, xiFun_def, add_comm]

/-- Expectation of `testInd t (Z ·) j` under `HasLaw Z (multivariateGaussian μ Sigma) P`. -/
theorem integral_testInd_eq_xiFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (j : Fin p) :
    ∫ ω, testInd t (Z ω) j ∂P = xiFun t (μ j) := by
  have hcoord : HasLaw (fun ω => Z ω j) (gaussianReal (μ j) 1) P := by
    have heval : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin p) => x j)
        (multivariateGaussian μ Sigma) (gaussianReal (μ j) 1) := by
      simpa [hdiag j] using measurePreserving_eval_multivariateGaussian (μ := μ) hSigma (i := j)
    exact heval.fun_comp_hasLaw hZ
  have hmeas : AEStronglyMeasurable (fun x : ℝ => if |zQuantile t| < |x| then (1 : ℝ) else 0)
      (gaussianReal (μ j) 1) :=
    (Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_const measurable_const).aestronglyMeasurable
  have hcomp : (fun ω => testInd t (Z ω) j) =
      (fun x : ℝ => if |zQuantile t| < |x| then (1 : ℝ) else 0) ∘ (fun ω => Z ω j) := by
    ext ω
    rfl
  rw [hcomp, hcoord.integral_comp hmeas]
  exact integral_ind_abs_gt_gaussianReal ht

/-- Under a true null `j ∈ H0 μ`, the expected rejection indicator equals `t`. -/
theorem integral_testInd_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {j : Fin p} (hj : j ∈ H0 μ) :
    ∫ ω, testInd t (Z ω) j ∂P = t := by
  rw [integral_testInd_eq_xiFun hZ hSigma hdiag ht j, (mem_H0_iff μ j).mp hj, xiFun_zero ht]

/-- Expectation of `VCount t μ (Z ·)` equals `p0 μ * t`. -/
theorem integral_VCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ ω, VCount t μ (Z ω) ∂P = (p0 μ : ℝ) * t := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  simp_rw [VCount_def]
  rw [integral_finsetSum (H0 μ) fun j _ =>
    (memLp_testInd hZ.aemeasurable t j 1).integrable le_rfl]
  calc ∑ j ∈ H0 μ, ∫ ω, testInd t (Z ω) j ∂P
      = ∑ _j ∈ H0 μ, t := Finset.sum_congr rfl fun j hj =>
        integral_testInd_null hZ hSigma hdiag ht hj
    _ = (p0 μ : ℝ) * t := by simp [p0_def]

/-- Expectation of `SCount t μ (Z ·)` equals `p1 μ * xiBar t μ`. -/
theorem integral_SCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ ω, SCount t μ (Z ω) ∂P = (p1 μ : ℝ) * xiBar t μ := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  simp_rw [SCount_def]
  rw [integral_finsetSum (H1 μ) fun j _ =>
    (memLp_testInd hZ.aemeasurable t j 1).integrable le_rfl]
  have hsum : ∑ j ∈ H1 μ, ∫ ω, testInd t (Z ω) j ∂P = ∑ j ∈ H1 μ, xiFun t (μ j) :=
    Finset.sum_congr rfl fun j _ => integral_testInd_eq_xiFun hZ hSigma hdiag ht j
  rw [hsum, xiBar_def, p1_def]
  by_cases hp1 : #(H1 μ) = 0
  · have hH1 : H1 μ = ∅ := Finset.card_eq_zero.mp hp1
    simp [hH1]
  · have hne : (#(H1 μ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1
    rw [mul_div_cancel₀ _ hne]

/-- Expectation of `RCount t (Z ·)` equals `p0 μ * t + p1 μ * xiBar t μ`. -/
theorem integral_RCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ ω, RCount t (Z ω) ∂P = (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hV : Integrable (fun ω => VCount t μ (Z ω)) P :=
    integrable_finsetSum (H0 μ) fun j _ => (memLp_testInd hZ.aemeasurable t j 1).integrable le_rfl
  have hS : Integrable (fun ω => SCount t μ (Z ω)) P :=
    integrable_finsetSum (H1 μ) fun j _ => (memLp_testInd hZ.aemeasurable t j 1).integrable le_rfl
  simp_rw [RCount_eq_VCount_add_SCount t μ]
  rw [integral_add hV hS, integral_VCount_eq hZ hSigma hdiag ht,
    integral_SCount_eq hZ hSigma hdiag ht]

/-- Variance of a single test indicator `testInd t (Z ·) j` equals
`xiFun t (μ j) * (1 - xiFun t (μ j))`. -/
theorem variance_testInd_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (j : Fin p) :
    Var[fun ω => testInd t (Z ω) j; P] = xiFun t (μ j) * (1 - xiFun t (μ j)) := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem := memLp_testInd hZ.aemeasurable t j 2
  rw [variance_eq_sub hmem]
  have hsq : (fun ω => testInd t (Z ω) j) ^ 2 = fun ω => testInd t (Z ω) j := by
    ext ω
    simp
  rw [hsq, integral_testInd_eq_xiFun hZ hSigma hdiag ht j]
  ring

/-- Covariance of two test indicators under `HasLaw Z (multivariateGaussian μ Sigma) P` equals
their covariance directly under `multivariateGaussian μ Sigma`. -/
theorem cov_testInd_eq_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (t : ℝ) (i j : Fin p) :
    cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] =
      cov[fun z => testInd t z i, fun z => testInd t z j; multivariateGaussian μ Sigma] :=
  hZ.covariance_fun_comp (measurable_testInd t i).aemeasurable (measurable_testInd t j).aemeasurable

/-- Explicit closed form of `multivariateGaussianPDFReal` for `corr2x2 ρ` with `|ρ| < 1`. -/
theorem multivariateGaussianPDFReal_corr2x2_eq (μ₁ μ₂ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (z₁ z₂ : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 ![μ₁, μ₂]) (corr2x2 ρ)
        (WithLp.toLp 2 ![z₁, z₂]) =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(((z₁ - μ₁) ^ 2 - 2 * ρ * (z₁ - μ₁) * (z₂ - μ₂) + (z₂ - μ₂) ^ 2) /
          (2 * (1 - ρ ^ 2)))) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hdet : (corr2x2 ρ).det = 1 - ρ ^ 2 := corr2x2_det ρ
  have hinv : (corr2x2 ρ)⁻¹ = (1 - ρ ^ 2)⁻¹ • !![1, -ρ; -ρ, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext a b
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [corr2x2_apply] <;> field_simp [h1ρ.ne'] <;> ring
  have hquad : inner ℝ (WithLp.toLp 2 ![z₁, z₂] - WithLp.toLp 2 ![μ₁, μ₂])
      ((corr2x2 ρ)⁻¹.toEuclideanLin (WithLp.toLp 2 ![z₁, z₂] - WithLp.toLp 2 ![μ₁, μ₂])) =
      ((z₁ - μ₁) ^ 2 - 2 * ρ * (z₁ - μ₁) * (z₂ - μ₂) + (z₂ - μ₂) ^ 2) / (1 - ρ ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hinv, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    field_simp [h1ρ.ne']
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hdet]
  dsimp only
  rw [hquad]
  have h2π : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hsq_det : (1 - ρ ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1ρ.le]
    congr 1
    ring
  rw [h2π, hsq_det, ← mul_inv]
  congr 2
  field_simp [h1ρ.ne']

/-- Covariance of two test indicators under `multivariateGaussian μ Sigma`, expressed directly as
the bivariate Gaussian density integral of `FDP-JASA.tex:236-238` when `|Sigma i j| < 1`. -/
theorem covTest_eq_integral {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) {i j : Fin p} (hij : |Sigma i j| < 1) :
    cov[fun z => testInd t z i, fun z => testInd t z j; multivariateGaussian μ Sigma] =
      (∫ z₁ in {x : ℝ | |zQuantile t| < |x|},
        ∫ z₂ in {x : ℝ | |zQuantile t| < |x|},
          TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 ![μ i, μ j]) (corr2x2 (Sigma i j)) (WithLp.toLp 2 ![z₁, z₂])) -
        xiFun t (μ i) * xiFun t (μ j) := by
  have hi : MemLp (fun z => testInd t z i) 2 (multivariateGaussian μ Sigma) :=
    memLp_testInd aemeasurable_id t i 2
  have hj : MemLp (fun z => testInd t z j) 2 (multivariateGaussian μ Sigma) :=
    memLp_testInd aemeasurable_id t j 2
  rw [covariance_eq_sub hi hj]
  have hmean_i : (multivariateGaussian μ Sigma)[fun z => testInd t z i] = xiFun t (μ i) :=
    integral_testInd_eq_xiFun HasLaw.id hSigma hdiag ht i
  have hmean_j : (multivariateGaussian μ Sigma)[fun z => testInd t z j] = xiFun t (μ j) :=
    integral_testInd_eq_xiFun HasLaw.id hSigma hdiag ht j
  rw [hmean_i, hmean_j]
  congr 1
  let proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 2) :=
    fun z => WithLp.toLp 2 (fun k => z (![i, j] k))
  let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ i, μ j]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := corr2x2 (Sigma i j)
  have hm₂ : WithLp.toLp 2 (fun k => μ (![i, j] k)) = m₂ := by
    ext k
    fin_cases k <;> rfl
  have hS₂_eq : Sigma.submatrix ![i, j] ![i, j] = S₂ := by
    have hsymm : Sigma j i = Sigma i j := by simpa using hSigma.isHermitian.apply i j
    ext a b
    fin_cases a <;> fin_cases b <;> simp [S₂, corr2x2_apply, hdiag, hsymm]
  have hmap : (multivariateGaussian μ Sigma).map proj = multivariateGaussian m₂ S₂ := by
    simpa [proj, hm₂, hS₂_eq] using
      TauCeti.Probability.map_comp_multivariateGaussian μ hSigma ![i, j]
  have hS₂ : S₂.PosDef := corr2x2_posDef hij
  let R : Set ℝ := {x : ℝ | |zQuantile t| < |x|}
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w => (if |zQuantile t| < |w 0| then (1 : ℝ) else 0) *
      (if |zQuantile t| < |w 1| then 1 else 0)
  have hg_meas : Measurable g := by
    refine Measurable.mul ?_ ?_ <;>
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const
  have hg_comp : (fun z => testInd t z i * testInd t z j) = g ∘ proj := by
    ext z
    simp [g, proj, testInd_def]
    rfl
  have hdens := TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ m₂
  have hdens_ofReal : multivariateGaussian m₂ S₂ =
      volume.withDensity
        (fun w => ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ w)) := by
    simpa [TauCeti.Probability.multivariateGaussianPDF_def] using hdens
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e
      (volume : Measure (ℝ × ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have he_apply (q : ℝ × ℝ) : e q = WithLp.toLp 2 ![q.1, q.2] := by
    ext k
    fin_cases k <;> rfl
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    TauCeti.Probability.integrable_of_eq_withDensity hdens_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m₂ S₂).aemeasurable
      (ae_of_all _ fun w => TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₂ S₂ w)
  have hprod_int : Integrable
      (fun q : ℝ × ℝ => TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂
        (WithLp.toLp 2 ![q.1, q.2]))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_int := (he_mp.integrable_comp hpdf_int.aestronglyMeasurable).mpr hpdf_int
    refine hcomp_int.congr (ae_of_all _ fun q => ?_)
    change TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ (e q) = _
    rw [he_apply q]
  calc (multivariateGaussian μ Sigma)[fun z => testInd t z i * testInd t z j]
      = ∫ w, g w ∂((multivariateGaussian μ Sigma).map proj) := by
          rw [hg_comp]
          exact (integral_map (by fun_prop) hg_meas.aestronglyMeasurable).symm
    _ = ∫ w, g w ∂(volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m₂ S₂)) := by
          rw [hmap, hdens]
    _ = ∫ w, TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ w * g w ∂volume := by
          simp only [TauCeti.Probability.multivariateGaussianPDF_def]
          rw [TauCeti.Probability.integral_withDensity_ofReal
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal m₂ S₂).aemeasurable
            (ae_of_all _ fun w =>
              TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₂ S₂ w) g]
          simp [smul_eq_mul]
    _ = ∫ q : ℝ × ℝ, TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂
          (WithLp.toLp 2 ![q.1, q.2]) * g (WithLp.toLp 2 ![q.1, q.2]) ∂volume := by
          rw [← he_mp.integral_comp' (g := fun w =>
            TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ w * g w)]
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          change TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂ (e q) * g (e q) = _
          rw [he_apply q]
    _ = ∫ q in R ×ˢ R, TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂
          (WithLp.toLp 2 ![q.1, q.2]) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
          rw [Measure.volume_eq_prod]
          have h1 : ∫ q : ℝ × ℝ, TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂
              (WithLp.toLp 2 ![q.1, q.2]) * g (WithLp.toLp 2 ![q.1, q.2])
              ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
              ∫ q in R ×ˢ R, TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂
                (WithLp.toLp 2 ![q.1, q.2]) * g (WithLp.toLp 2 ![q.1, q.2])
                ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
            have hq' : ¬ (q.1 ∈ R ∧ q.2 ∈ R) := by simpa [Set.mem_prod] using hq
            have hgz : g (WithLp.toLp 2 ![q.1, q.2]) = 0 := by
              simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
              by_cases h1 : |zQuantile t| < |q.1|
              · have h2 : ¬ |zQuantile t| < |q.2| := fun h2 => hq' ⟨h1, h2⟩
                simp [h2]
              · simp [h1]
            simp [hgz]
          rw [h1]
          refine setIntegral_congr_fun
            ((measurableSet_lt measurable_const continuous_abs.measurable).prod
              (measurableSet_lt measurable_const continuous_abs.measurable)) fun q hq => ?_
          have hq1 : |zQuantile t| < |q.1| := (Set.mem_prod.mp hq).1
          have hq2 : |zQuantile t| < |q.2| := (Set.mem_prod.mp hq).2
          have hg1 : g (WithLp.toLp 2 ![q.1, q.2]) = 1 := by
            simp [g, hq1, hq2]
          rw [hg1, mul_one]
    _ = ∫ z₁ in R, ∫ z₂ in R, TauCeti.Probability.multivariateGaussianPDFReal m₂ S₂
          (WithLp.toLp 2 ![z₁, z₂]) :=
          setIntegral_prod _ hprod_int.integrableOn

/-- Density-integral formula for `cov[testInd t (Z ·) i, testInd t (Z ·) j; P]` under
`HasLaw Z (multivariateGaussian μ Sigma) P`. -/
theorem cov_testInd_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {i j : Fin p} (hij : |Sigma i j| < 1) :
    cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] =
      (∫ z₁ in {x : ℝ | |zQuantile t| < |x|},
        ∫ z₂ in {x : ℝ | |zQuantile t| < |x|},
          TauCeti.Probability.multivariateGaussianPDFReal
            (WithLp.toLp 2 ![μ i, μ j]) (corr2x2 (Sigma i j)) (WithLp.toLp 2 ![z₁, z₂])) -
        xiFun t (μ i) * xiFun t (μ j) := by
  rw [cov_testInd_eq_hasLaw Sigma hZ t i j]
  exact covTest_eq_integral ht μ hSigma hdiag hij

/-- Expected scaled false discovery count $\mathbb{E}[\bar{V}] = p_0 t / p$. -/
def expVBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (p0 μ : ℝ) * t / p

/-- Definitional equality for `expVBar`. -/
theorem expVBar_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    expVBar t μ = (p0 μ : ℝ) * t / p :=
  rfl

/-- Expected scaled true discovery count $\mathbb{E}[\bar{S}] = p_1 \bar{\xi} / p$. -/
def expSBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (p1 μ : ℝ) * xiBar t μ / p

/-- Definitional equality for `expSBar`. -/
theorem expSBar_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    expSBar t μ = (p1 μ : ℝ) * xiBar t μ / p :=
  rfl

/-- Expected scaled total rejection count $\mathbb{E}[\bar{R}] = (p_0 t + p_1 \bar{\xi}) / p$. -/
def expRBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) / p

/-- Definitional equality for `expRBar`. -/
theorem expRBar_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    expRBar t μ = ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) / p :=
  rfl

/-- `expRBar` equals `expVBar + expSBar`. -/
theorem expRBar_eq_expVBar_add_expSBar {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    expRBar t μ = expVBar t μ + expSBar t μ := by
  rw [expRBar_def, expVBar_def, expSBar_def, add_div]

/-- The linear term $m(\bar{V}, \bar{R}) = \bar{V} / \mathbb{E}[\bar{R}] -
(\mathbb{E}[\bar{V}] / \mathbb{E}[\bar{R}]^2) \bar{R}$. -/
def mTerm {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  VBar t μ z / expRBar t μ - (expVBar t μ / expRBar t μ ^ 2) * RBar t z

/-- Definitional equality for `mTerm`. -/
theorem mTerm_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    mTerm t μ z = VBar t μ z / expRBar t μ - (expVBar t μ / expRBar t μ ^ 2) * RBar t z :=
  rfl

/-- The remainder term $r(\bar{V}, \bar{R}) = \mathrm{FDP}(t) - \mathbb{E}[\bar{V}] /
\mathbb{E}[\bar{R}] - m(\bar{V}, \bar{R})$. -/
def rTerm {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  fdpVal t μ z - expVBar t μ / expRBar t μ - mTerm t μ z

/-- Definitional equality for `rTerm`. -/
theorem rTerm_def {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    rTerm t μ z = fdpVal t μ z - expVBar t μ / expRBar t μ - mTerm t μ z :=
  rfl

/-- `expVBar` equals the expectation of `VBar t μ (Z ·)`. -/
theorem expVBar_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    expVBar t μ = ∫ ω, VBar t μ (Z ω) ∂P := by
  simp_rw [VBar_def, integral_div]
  rw [integral_VCount_eq hZ hSigma hdiag ht, expVBar_def]

/-- `expSBar` equals the expectation of `SBar t μ (Z ·)`. -/
theorem expSBar_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    expSBar t μ = ∫ ω, SBar t μ (Z ω) ∂P := by
  simp_rw [SBar_def, integral_div]
  rw [integral_SCount_eq hZ hSigma hdiag ht, expSBar_def]

/-- `expRBar` equals the expectation of `RBar t (Z ·)`. -/
theorem expRBar_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    expRBar t μ = ∫ ω, RBar t (Z ω) ∂P := by
  simp_rw [RBar_def, integral_div]
  rw [integral_RCount_eq hZ hSigma hdiag ht, expRBar_def]

/-- For `0 < p` and `t ∈ (0, 1)`, `t ≤ expRBar t μ`. -/
theorem expRBar_ge_t {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) :
    t ≤ expRBar t μ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [expRBar_def, le_div_iff₀ hp_pos]
  have hsum : (p0 μ : ℝ) + (p1 μ : ℝ) = (p : ℝ) := by exact_mod_cast p0_add_p1 μ
  by_cases hp1 : p1 μ = 0
  · have hp0 : (p0 μ : ℝ) = (p : ℝ) := by
      have hp1r : (p1 μ : ℝ) = 0 := by exact_mod_cast hp1
      linarith
    rw [hp1, Nat.cast_zero, zero_mul, add_zero, hp0, mul_comm]
  · have hxi : t ≤ xiBar t μ := xiBar_ge_t ht (Nat.pos_of_ne_zero hp1)
    calc t * (p : ℝ) = (p0 μ : ℝ) * t + (p1 μ : ℝ) * t := by rw [← hsum]; ring
      _ ≤ (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := by gcongr

/-- For `0 < p` and `t ∈ (0, 1)`, `0 < expRBar t μ`. -/
theorem expRBar_pos {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) :
    0 < expRBar t μ :=
  lt_of_lt_of_le ht.1 (expRBar_ge_t hp ht μ)

/-- Algebraic rewrite of `mTerm` in terms of `VBar` and `SBar`:
`mTerm t μ z = (expSBar t μ * VBar t μ z - expVBar t μ * SBar t μ z) / expRBar t μ ^ 2`. -/
theorem mTerm_eq_SBar_VBar {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    mTerm t μ z = (expSBar t μ * VBar t μ z - expVBar t μ * SBar t μ z) / expRBar t μ ^ 2 := by
  by_cases hR : expRBar t μ = 0
  · simp [mTerm_def, hR]
  · rw [mTerm_def, RBar_eq_VBar_add_SBar t μ z, expRBar_eq_expVBar_add_expSBar t μ]
    have hsum : expVBar t μ + expSBar t μ ≠ 0 := by
      rwa [← expRBar_eq_expVBar_add_expSBar t μ]
    field_simp [hsum]
    ring

/-- The linear term `mTerm` has mean zero. -/
theorem integral_mTerm_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∫ ω, mTerm t μ (Z ω) ∂P = 0 := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hV : Integrable (fun ω => VBar t μ (Z ω) / expRBar t μ) P :=
    ((memLp_VBar hZ.aemeasurable t μ 1).integrable le_rfl).div_const _
  have hR : Integrable (fun ω => (expVBar t μ / expRBar t μ ^ 2) * RBar t (Z ω)) P :=
    ((memLp_RBar hZ.aemeasurable t 1).integrable le_rfl).const_mul _
  simp_rw [mTerm_def]
  rw [integral_sub hV hR, integral_div, integral_const_mul,
    ← expVBar_eq_integral hZ hSigma hdiag ht, ← expRBar_eq_integral hZ hSigma hdiag ht]
  by_cases h0 : expRBar t μ = 0
  · simp [h0]
  · field_simp [h0]
    ring

/-- The asymptotic expansion identity $\mathrm{FDP}(t) = \mathbb{E}[\bar{V}] / \mathbb{E}[\bar{R}]
+ m(\bar{V}, \bar{R}) + r(\bar{V}, \bar{R})$. -/
theorem mTerm_add_rTerm {p : ℕ} (t : ℝ) (μ z : EuclideanSpace ℝ (Fin p)) :
    fdpVal t μ z = expVBar t μ / expRBar t μ + mTerm t μ z + rTerm t μ z := by
  rw [rTerm_def]
  ring

/-- The covariance $\Cov(t_i, t_j)$ of two rejection indicators under
`multivariateGaussian μ Sigma`. -/
def covTest {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) : ℝ :=
  cov[fun z => testInd t z i, fun z => testInd t z j; multivariateGaussian μ Sigma]

/-- Definitional equality for `covTest`. -/
theorem covTest_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    covTest t μ Sigma i j =
      cov[fun z => testInd t z i, fun z => testInd t z j; multivariateGaussian μ Sigma] :=
  rfl

/-- Symmetry of `covTest` in its index arguments. -/
theorem covTest_comm {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    covTest t μ Sigma i j = covTest t μ Sigma j i :=
  covariance_comm _ _

/-- The paper's $V_1(t)$ formula from `FDP-JASA.tex:229`, using $p_1 \bar{\xi}(1 - \bar{\xi})$
for the second term. -/
def V1 {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ((p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      ((p0 μ : ℝ) * t * (1 - t)) +
    ((p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      ((p1 μ : ℝ) * xiBar t μ * (1 - xiBar t μ))

/-- Definitional equality for `V1`. -/
theorem V1_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    V1 t μ =
      ((p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          ((p0 μ : ℝ) * t * (1 - t)) +
        ((p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          ((p1 μ : ℝ) * xiBar t μ * (1 - xiBar t μ)) :=
  rfl

/-- The exact diagonal variance contribution `V1Exact t μ`, using
$\sum_{j \in \mathcal{H}_1} \xi_j (1 - \xi_j)$ for the alternative-block variance. -/
def V1Exact {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ((p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      ((p0 μ : ℝ) * t * (1 - t)) +
    ((p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      ∑ j ∈ H1 μ, xiFun t (μ j) * (1 - xiFun t (μ j))

/-- Definitional equality for `V1Exact`. -/
theorem V1Exact_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) :
    V1Exact t μ =
      ((p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          ((p0 μ : ℝ) * t * (1 - t)) +
        ((p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          ∑ j ∈ H1 μ, xiFun t (μ j) * (1 - xiFun t (μ j)) :=
  rfl

/-- The off-diagonal covariance contribution $V_2(t)$ from `FDP-JASA.tex:230-231`. -/
def V2 {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (2 * (p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i < j then covTest t μ Sigma i j else 0) -
    (2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ /
        ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j) +
    (2 * (p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
      (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i < j then covTest t μ Sigma i j else 0)

/-- Definitional equality for `V2`. -/
theorem V2_def {p : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    V2 t μ Sigma =
      (2 * (p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i < j then covTest t μ Sigma i j else 0) -
        (2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ /
            ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j) +
        (2 * (p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
          (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i < j then covTest t μ Sigma i j else 0) :=
  rfl

private theorem sum_sum_cov_split {p : ℕ} (S : Finset (Fin p)) (c : Fin p → Fin p → ℝ)
    (hc : ∀ i j, c i j = c j i) :
    ∑ i ∈ S, ∑ j ∈ S, c i j =
      (∑ i ∈ S, c i i) + 2 * ∑ i ∈ S, ∑ j ∈ S, (if i < j then c i j else 0) := by
  have hpart : ∀ i ∈ S, ∑ j ∈ S, c i j =
      c i i + (∑ j ∈ S, if i < j then c i j else 0) +
        (∑ j ∈ S, if j < i then c i j else 0) := by
    intro i hi
    have hpt : ∀ j ∈ S, c i j = (if j = i then c i i else 0) +
        (if i < j then c i j else 0) + (if j < i then c i j else 0) := by
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [hij.ne', hij, not_lt_of_gt hij]
      · simp
      · simp [hij.ne, hij, not_lt_of_gt hij]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [hi]
  rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : ∑ i ∈ S, ∑ j ∈ S, (if j < i then c i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, (if i < j then c i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [hc]
  rw [hswap]
  ring

/-- Exact finite-sample formula for $\mathrm{Var}(m(\bar{V}, \bar{R}))$: it equals
`V1Exact t μ + V2 t μ Sigma`. -/
theorem variance_mTerm_eq_V1Exact_add_V2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hZ : HasLaw Z (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    Var[fun ω => mTerm t μ (Z ω); P] = V1Exact t μ + V2 t μ Sigma := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hR_pos : 0 < expRBar t μ := expRBar_pos hp ht μ
  set D : ℝ := (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ
  have hD_pos : 0 < D := by
    have : expRBar t μ = D / p := expRBar_def t μ
    rw [this, div_pos_iff] at hR_pos
    rcases hR_pos with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  have hm_eq : (fun ω => mTerm t μ (Z ω)) =
      fun ω => ((p1 μ : ℝ) * xiBar t μ / D ^ 2) * VCount t μ (Z ω) -
        ((p0 μ : ℝ) * t / D ^ 2) * SCount t μ (Z ω) := by
    ext ω
    rw [mTerm_eq_SBar_VBar, expSBar_def, expVBar_def, expRBar_def, VBar_def, SBar_def]
    change (((p1 μ : ℝ) * xiBar t μ / p) * (VCount t μ (Z ω) / p) -
        ((p0 μ : ℝ) * t / p) * (SCount t μ (Z ω) / p)) / (D / p) ^ 2 =
      ((p1 μ : ℝ) * xiBar t μ / D ^ 2) * VCount t μ (Z ω) -
        ((p0 μ : ℝ) * t / D ^ 2) * SCount t μ (Z ω)
    field_simp [hp_pos.ne', hD_pos.ne']
  rw [hm_eq]
  have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
    fun j => memLp_testInd hZ.aemeasurable t j 2
  have hmem_V : MemLp (fun ω => VCount t μ (Z ω)) 2 P := by
    have hV_sum : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [VCount_def]
    rw [hV_sum]
    exact memLp_finsetSum' (H0 μ) fun j _ => hmem_ind j
  have hmem_S : MemLp (fun ω => SCount t μ (Z ω)) 2 P := by
    have hS_sum : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [SCount_def]
    rw [hS_sum]
    exact memLp_finsetSum' (H1 μ) fun j _ => hmem_ind j
  set α : ℝ := (p1 μ : ℝ) * xiBar t μ / D ^ 2
  set β : ℝ := (p0 μ : ℝ) * t / D ^ 2
  rw [variance_fun_sub (hmem_V.const_mul α) (hmem_S.const_mul β),
    variance_const_mul α, variance_const_mul β,
    covariance_const_mul_left α, covariance_const_mul_right β]
  have hvarV : Var[fun ω => VCount t μ (Z ω); P] =
      (p0 μ : ℝ) * t * (1 - t) +
        2 * ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, (if i < j then covTest t μ Sigma i j else 0) := by
    have hVfun : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω
      simp [VCount_def]
    rw [hVfun, variance_sum' (fun j _ => hmem_ind j)]
    have hcov_eq : ∀ i j : Fin p,
        cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] =
          covTest t μ Sigma i j :=
      fun i j => cov_testInd_eq_hasLaw Sigma hZ t i j
    simp_rw [hcov_eq]
    rw [sum_sum_cov_split (H0 μ) (covTest t μ Sigma) (covTest_comm t μ Sigma)]
    have hdiag0 : ∑ i ∈ H0 μ, covTest t μ Sigma i i = (p0 μ : ℝ) * t * (1 - t) := by
      have hterm : ∀ i ∈ H0 μ, covTest t μ Sigma i i = t * (1 - t) := by
        intro i hi
        rw [covTest_def, ← cov_testInd_eq_hasLaw Sigma hZ t i i,
          covariance_self (hmem_ind i).aemeasurable,
          variance_testInd_eq hZ hSigma hdiag ht i, (mem_H0_iff μ i).mp hi, xiFun_zero ht]
      rw [Finset.sum_congr rfl hterm]
      simp [p0_def, mul_assoc]
    rw [hdiag0]
  have hvarS : Var[fun ω => SCount t μ (Z ω); P] =
      (∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))) +
        2 * ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, (if i < j then covTest t μ Sigma i j else 0) := by
    have hSfun : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
      ext ω
      simp [SCount_def]
    rw [hSfun, variance_sum' (fun j _ => hmem_ind j)]
    have hcov_eq : ∀ i j : Fin p,
        cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] =
          covTest t μ Sigma i j :=
      fun i j => cov_testInd_eq_hasLaw Sigma hZ t i j
    simp_rw [hcov_eq]
    rw [sum_sum_cov_split (H1 μ) (covTest t μ Sigma) (covTest_comm t μ Sigma)]
    have hdiag1 : ∑ i ∈ H1 μ, covTest t μ Sigma i i =
        ∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covTest_def, ← cov_testInd_eq_hasLaw Sigma hZ t i i,
        covariance_self (hmem_ind i).aemeasurable, variance_testInd_eq hZ hSigma hdiag ht i]
    rw [hdiag1]
  have hcovVS : cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] =
      ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j := by
    have hVfun : (fun ω => VCount t μ (Z ω)) = ∑ i ∈ H0 μ, fun ω => testInd t (Z ω) i := by
      ext ω
      simp [VCount_def]
    have hSfun : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
      ext ω
      simp [SCount_def]
    rw [hVfun, hSfun, covariance_sum_sum' (fun i _ => hmem_ind i) (fun j _ => hmem_ind j)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact cov_testInd_eq_hasLaw Sigma hZ t i j
  rw [hvarV, hvarS, hcovVS, V1Exact_def, V2_def]
  dsimp only [α, β]
  change ((p1 μ : ℝ) * xiBar t μ / D ^ 2) ^ 2 * ((p0 μ : ℝ) * t * (1 - t) +
      2 * ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i < j then covTest t μ Sigma i j else 0) -
    2 * (((p1 μ : ℝ) * xiBar t μ / D ^ 2) * (((p0 μ : ℝ) * t / D ^ 2) *
      ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j)) +
    ((p0 μ : ℝ) * t / D ^ 2) ^ 2 * ((∑ i ∈ H1 μ, xiFun t (μ i) * (1 - xiFun t (μ i))) +
      2 * ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i < j then covTest t μ Sigma i j else 0) =
    ((p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / D ^ 4) * ((p0 μ : ℝ) * t * (1 - t)) +
      ((p0 μ : ℝ) ^ 2 * t ^ 2 / D ^ 4) * ∑ j ∈ H1 μ, xiFun t (μ j) * (1 - xiFun t (μ j)) +
      ((2 * (p1 μ : ℝ) ^ 2 * xiBar t μ ^ 2 / D ^ 4) *
          (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i < j then covTest t μ Sigma i j else 0) -
        (2 * (p0 μ : ℝ) * (p1 μ : ℝ) * t * xiBar t μ / D ^ 4) *
          (∑ i ∈ H0 μ, ∑ j ∈ H1 μ, covTest t μ Sigma i j) +
        (2 * (p0 μ : ℝ) ^ 2 * t ^ 2 / D ^ 4) *
          (∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i < j then covTest t μ Sigma i j else 0))
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hD_pos.ne'
  field_simp [hD4]
  ring

/-- Exact relation between `Var[mTerm]` and `V1 + V2`:
`Var[mTerm t μ (Z ·); P] = V1 t μ + V2 t μ Sigma - ((p0 μ * t) ^ 2 /
(p0 μ * t + p1 μ * xiBar t μ) ^ 4) * ∑ j ∈ H1 μ, (xiFun t (μ j) - xiBar t μ) ^ 2`. -/
theorem variance_mTerm_eq_V1_add_V2_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hZ : HasLaw Z (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    Var[fun ω => mTerm t μ (Z ω); P] = V1 t μ + V2 t μ Sigma -
      ((p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4) *
        ∑ j ∈ H1 μ, (xiFun t (μ j) - xiBar t μ) ^ 2 := by
  rw [variance_mTerm_eq_V1Exact_add_V2 hp ht hZ hSigma hdiag, V1Exact_def, V1_def]
  have hsum_sq : ∑ j ∈ H1 μ, (xiFun t (μ j) - xiBar t μ) ^ 2 =
      (p1 μ : ℝ) * xiBar t μ * (1 - xiBar t μ) -
        ∑ j ∈ H1 μ, xiFun t (μ j) * (1 - xiFun t (μ j)) := by
    by_cases hp1 : p1 μ = 0
    · have hH1 : H1 μ = ∅ := Finset.card_eq_zero.mp (p1_def μ ▸ hp1)
      simp [hp1, hH1]
    · have hne : (p1 μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1
      have hsum_xi : ∑ j ∈ H1 μ, xiFun t (μ j) = (p1 μ : ℝ) * xiBar t μ := by
        rw [xiBar_def, mul_div_cancel₀ _ hne]
      calc ∑ j ∈ H1 μ, (xiFun t (μ j) - xiBar t μ) ^ 2
          = ∑ j ∈ H1 μ, (xiFun t (μ j) ^ 2 - 2 * xiBar t μ * xiFun t (μ j) +
              xiBar t μ ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = (∑ j ∈ H1 μ, xiFun t (μ j) ^ 2) - 2 * xiBar t μ * (∑ j ∈ H1 μ, xiFun t (μ j)) +
              (p1 μ : ℝ) * xiBar t μ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, nsmul_eq_mul, ← p1_def]
        _ = (∑ j ∈ H1 μ, xiFun t (μ j) ^ 2) - (p1 μ : ℝ) * xiBar t μ ^ 2 := by
              rw [hsum_xi]; ring
        _ = (p1 μ : ℝ) * xiBar t μ * (1 - xiBar t μ) -
              ∑ j ∈ H1 μ, xiFun t (μ j) * (1 - xiFun t (μ j)) := by
              have hsplit : ∑ j ∈ H1 μ, xiFun t (μ j) * (1 - xiFun t (μ j)) =
                  (∑ j ∈ H1 μ, xiFun t (μ j)) - ∑ j ∈ H1 μ, xiFun t (μ j) ^ 2 := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hsplit, hsum_xi]
              ring
  rw [hsum_sq]
  ring

/-- When all false-null signals have equal rejection probability `xiFun t (μ j) = xiBar t μ`
(in particular when all `|μ j|` for `j ∈ H1 μ` are equal), `Var[mTerm]` equals
`V1 t μ + V2 t μ Sigma`. -/
theorem variance_mTerm_eq_V1_add_V2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 0 < p) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hZ : HasLaw Z (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) (hxi : ∀ j ∈ H1 μ, xiFun t (μ j) = xiBar t μ) :
    Var[fun ω => mTerm t μ (Z ω); P] = V1 t μ + V2 t μ Sigma := by
  rw [variance_mTerm_eq_V1_add_V2_sub hp ht hZ hSigma hdiag]
  have hz : ∑ j ∈ H1 μ, (xiFun t (μ j) - xiBar t μ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [hxi j hj]
  rw [hz, mul_zero, sub_zero]

/-- Counterexample showing that `Var[mTerm t μ (Z ·); P] = V1 t μ + V2 t μ Sigma` fails in
general without equal-magnitude signals in `H1 μ`, even under independence (`Sigma = 1`): take
`p = 3`, `μ = ![0, 1, 5]`, `Sigma = 1`, `t = 1 / 2`. -/
theorem not_variance_mTerm_eq_V1_add_V2 :
    let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 5]
    let Sigma : Matrix (Fin 3) (Fin 3) ℝ := 1
    let t : ℝ := 1 / 2
    t ∈ Set.Ioo 0 1 ∧ Sigma.PosSemidef ∧ (∀ k, Sigma k k = 1) ∧
      Var[fun z => mTerm t μ z; multivariateGaussian μ Sigma] ≠ V1 t μ + V2 t μ Sigma := by
  intro μ Sigma t
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hSigma : Sigma.PosSemidef := Matrix.PosSemidef.one
  have hdiag : ∀ k, Sigma k k = 1 := fun k => by simp [Sigma]
  refine ⟨ht, hSigma, hdiag, ?_⟩
  change Var[fun z => mTerm t μ (id z); multivariateGaussian μ Sigma] ≠ V1 t μ + V2 t μ Sigma
  rw [variance_mTerm_eq_V1_add_V2_sub (by norm_num : 0 < 3) ht HasLaw.id hSigma hdiag]
  have hμ0 : μ 0 = 0 := rfl
  have hμ1 : μ 1 = 1 := rfl
  have hμ2 : μ 2 = 5 := rfl
  have h1_mem : (1 : Fin 3) ∈ H1 μ := (mem_H1_iff μ 1).mpr (by rw [hμ1]; norm_num)
  have h2_mem : (2 : Fin 3) ∈ H1 μ := (mem_H1_iff μ 2).mpr (by rw [hμ2]; norm_num)
  have h0_mem : (0 : Fin 3) ∈ H0 μ := (mem_H0_iff μ 0).mpr hμ0
  have hp0_pos : (0 : ℝ) < p0 μ := by
    rw [p0_def]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0_mem⟩)
  have hxi_ne : xiFun t (μ 1) ≠ xiFun t (μ 2) := by
    rw [hμ1, hμ2]
    exact (strictMonoOn_xiFun_Ici ht (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr (by norm_num)) (by norm_num : (1 : ℝ) < 5)).ne
  have hsum_pos : 0 < ∑ j ∈ H1 μ, (xiFun t (μ j) - xiBar t μ) ^ 2 := by
    have hnot : ¬ (xiFun t (μ 1) = xiBar t μ ∧ xiFun t (μ 2) = xiBar t μ) := fun ⟨h1, h2⟩ =>
      hxi_ne (h1.trans h2.symm)
    have hnn : ∀ j ∈ H1 μ, 0 ≤ (xiFun t (μ j) - xiBar t μ) ^ 2 := fun j _ => sq_nonneg _
    rw [Finset.sum_pos_iff_of_nonneg hnn]
    by_cases h1 : xiFun t (μ 1) = xiBar t μ
    · refine ⟨2, h2_mem, sq_pos_of_ne_zero ?_⟩
      intro h2
      exact hnot ⟨h1, sub_eq_zero.mp h2⟩
    · refine ⟨1, h1_mem, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)⟩
  have hden_pos : 0 < (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := by
    have hp1_pos : 0 < p1 μ := Finset.card_pos.mpr ⟨1, h1_mem⟩
    have hxi_pos : 0 < xiBar t μ := xiBar_pos ht hp1_pos
    positivity
  have hcoef_pos :
      0 < (p0 μ : ℝ) ^ 2 * t ^ 2 / ((p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ) ^ 4 := by
    have ht_pos : 0 < t := ht.1
    positivity
  linarith [mul_pos hcoef_pos hsum_pos]

end MomentsAndExpansion

end Papers.arxiv_2207_00926

end
