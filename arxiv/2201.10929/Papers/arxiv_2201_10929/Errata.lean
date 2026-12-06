module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangfang Liu, Wanjie Tong, Yang Yang,
   Zhengfen Sun, Caili Guo, "Task-Oriented Image Semantic Communication Based on Rate-Distortion
   Theory", arXiv:2201.10929 (v1), https://arxiv.org/abs/2201.10929. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10929.VariationalLoss

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Statistics.Bayesian.NormalInverseGamma
import Papers.arxiv_2201_10929.SelfConsistent

/-!
# Source Discrepancy Counterexamples and Sharp Repaired Statements (`arXiv:2201.10929v1`)

Machine-checked counterexamples on genuine, non-degenerate intended-domain carriers and the
corresponding sharp repaired theorems for the four compiled mathematical discrepancies in
`main.tex` (`arXiv:2201.10929v1`).

## Main declarations

- **Blahut–Arimoto downstream conditional update** (Eq. (23), `main.tex:410`):
  `paperRawDownstreamUpdate`, `paperStaleDenomDownstreamUpdate`,
  `exists_blahutArimoto_downstreamUpdate_erratum_counterexample`,
  `repaired_blahutArimoto_downstreamUpdate`.
- **Gaussian mixture entropy model density** (Section IV-A, Eq. (25), `main.tex:450`):
  `paperRawGmmDensity`, `paperSquaredGmmDensity`,
  `paperRawGmmDensity_not_integrable`, `integral_paperSquaredGmmDensity_eq`,
  `integral_paperSquaredGmmDensity_ne_one`, `repaired_gaussianMixturePDFReal_properties`.
- **Isotropic Gaussian decoder likelihood and MSE scaling** (Section IV-B2, Eqs. (40)–(41),
  `main.tex:557, 568`):
  `paperRawGaussianDecoderDensity`, `paperRawGaussianNegLogLik`,
  `integral_paperRawGaussianDecoderDensity_eq`, `integral_paperRawGaussianDecoderDensity_ne_one`,
  `paperRawGaussianNegLogLik_ne_true`, `repaired_multivariateGaussianPDFReal_decoder`.
- **Contrastive Log-Ratio Upper Bound `I_CLUB`** (Section IV-B2, Eq. (44), `main.tex:605`):
  `paperRawClubProduct`, `paperRawClubProduct_pos_at_uniform_indep`,
  `exists_paperRawClubProduct_lt_mutualInfoSum`, `repaired_clubUpperBound_holds`.

## Source correspondence

In `main.tex` (`arXiv:2201.10929v1`):
- Section III-B (Eq. (23), `main.tex:410`): literal summation over `y` instead
  of `x` and stale denominator `p_k(\hat{x})` instead of `p_{k+1}(\hat{x})`.
- Section IV-A (Eq. (25), `main.tex:450`): missing square in the Gaussian exponent and `2π` in
  place of `√(2π)`.
- Section IV-B2 (Eqs. (40)–(41), `main.tex:557, 568`): division by `σ^2` inside
  the squared Euclidean norm yields `σ^4` variance scaling instead of `σ^2`.
- Section IV-B2 (Eq. (44), `main.tex:605`): omitted subtraction sign between the joint and product
  expectations in `I_CLUB` (cf. Algorithm 4 line 10 at `main.tex:695`).

## Formalization notes

All four items are documented with full prose explanations in `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Convexity MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2201_10929

section BlahutArimotoUpdateErratum

/-- Literal summation-index form of the Blahut–Arimoto downstream conditional update (Eq. (23),
`main.tex:410`) with summation taken over the output label `y'` and previous marginal `rPrev xHat`
in the denominator. -/
def paperRawDownstreamUpdate {ιX ιXHat ιY : Type*} [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) (rPrev : ιXHat → ℝ)
    (x : ιX) (xHat : ιXHat) (_y : ιY) : ℝ :=
  ∑ y' : ιY, pYGivenX x y' * ((q x xHat * pX x) / rPrev xHat)

/-- Definitional unfolding of `paperRawDownstreamUpdate`. -/
lemma paperRawDownstreamUpdate_def {ιX ιXHat ιY : Type*} [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) (rPrev : ιXHat → ℝ)
    (x : ιX) (xHat : ιXHat) (y : ιY) :
    paperRawDownstreamUpdate pX pYGivenX q rPrev x xHat y =
      ∑ y' : ιY, pYGivenX x y' * ((q x xHat * pX x) / rPrev xHat) := by
  unfold paperRawDownstreamUpdate; rfl

/-- Partially corrected Blahut–Arimoto downstream update summing over `x` while dividing by the
previous marginal `rPrev xHat` rather than the updated marginal `channelMarginal pX q xHat`. -/
def paperStaleDenomDownstreamUpdate {ιX ιXHat ιY : Type*} [Fintype ιX]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) (rPrev : ιXHat → ℝ)
    (xHat : ιXHat) (y : ιY) : ℝ :=
  ∑ x : ιX, pYGivenX x y * ((q x xHat * pX x) / rPrev xHat)

/-- Definitional unfolding of `paperStaleDenomDownstreamUpdate`. -/
lemma paperStaleDenomDownstreamUpdate_def {ιX ιXHat ιY : Type*} [Fintype ιX]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) (rPrev : ιXHat → ℝ)
    (xHat : ιXHat) (y : ιY) :
    paperStaleDenomDownstreamUpdate pX pYGivenX q rPrev xHat y =
      ∑ x : ιX, pYGivenX x y * ((q x xHat * pX x) / rPrev xHat) := by
  unfold paperStaleDenomDownstreamUpdate; rfl

/-- Counterexample on strictly positive `Bool × Bool` distributions refuting the literal Eq. (23)
Blahut–Arimoto downstream conditional update and also showing that dividing by the previous
marginal `rPrev` fails probability normalization whenever `rPrev ≠ channelMarginal pX q`. -/
theorem exists_blahutArimoto_downstreamUpdate_erratum_counterexample :
    ∃ (pX : Bool → ℝ) (pYGivenX : Bool → Bool → ℝ) (q : Bool → Bool → ℝ) (rPrev : Bool → ℝ),
      (∀ x, 0 < pX x) ∧ (∑ x, pX x = 1) ∧
      (∀ x y, 0 < pYGivenX x y) ∧ (∀ x, ∑ y, pYGivenX x y = 1) ∧
      (∀ x xHat, 0 < q x xHat) ∧ (∀ x, ∑ xHat, q x xHat = 1) ∧
      (∀ xHat, 0 < rPrev xHat) ∧ (∑ xHat, rPrev xHat = 1) ∧
      (∑ y : Bool, paperRawDownstreamUpdate pX pYGivenX q rPrev false false y) ≠ 1 ∧
      paperRawDownstreamUpdate pX pYGivenX q rPrev false false false ≠
        downstreamCondLaw pX pYGivenX q false false ∧
      (∑ y : Bool, paperStaleDenomDownstreamUpdate pX pYGivenX q rPrev false y) ≠ 1 := by
  let pX : Bool → ℝ := fun _ ↦ 1 / 2
  let pYGivenX : Bool → Bool → ℝ := fun x y ↦ if x = y then 3 / 4 else 1 / 4
  let q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let rPrev : Bool → ℝ := fun xHat ↦ if xHat then 3 / 4 else 1 / 4
  refine ⟨pX, pYGivenX, q, rPrev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; norm_num [pX]
  · simp [pX]
  · intro x y; cases x <;> cases y <;> norm_num [pYGivenX]
  · intro x; rw [Fintype.sum_bool]; cases x <;> norm_num [pYGivenX]
  · intro _ _; norm_num [q]
  · intro _; simp [q]
  · intro xHat; cases xHat <;> norm_num [rPrev]
  · rw [Fintype.sum_bool]; norm_num [rPrev]
  · simp [paperRawDownstreamUpdate_def, pX, pYGivenX, q, rPrev]
    norm_num
  · rw [paperRawDownstreamUpdate_def, downstreamCondLaw_def, downstreamJointLaw_def,
      channelMarginal_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [pX, pYGivenX, q, rPrev]
    norm_num
  · simp [paperStaleDenomDownstreamUpdate_def, pX, pYGivenX, q, rPrev]
    norm_num

/-- Repaired Blahut–Arimoto downstream conditional update `downstreamCondLaw pX pYGivenX q`:
summing over `x` and normalizing by the updated marginal `channelMarginal pX q xHat` yields a
strictly positive conditional probability distribution satisfying Bayes' rule and monotone
descent of `extendedRateDistortionLagrangian`. -/
theorem repaired_blahutArimoto_downstreamUpdate {ιX ιXHat ιY : Type*}
    [Fintype ιX] [Nonempty ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) (hpX_sum : ∑ x, pX x = 1)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_pos : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    (∀ xHat y, 0 < downstreamCondLaw pX pYGivenX q xHat y) ∧
    (∀ xHat, ∑ y, downstreamCondLaw pX pYGivenX q xHat y = 1) ∧
    (∀ xHat y, downstreamCondLaw pX pYGivenX q xHat y =
      (∑ x, pYGivenX x y * (q x xHat * pX x)) / channelMarginal pX q xHat) ∧
    extendedRateDistortionLagrangian pX dR pYGivenX pY lam β
      (gibbsChannel (channelMarginal pX q) lam⁻¹
        (fun x xHat ↦ dR x xHat +
          β * discreteKLDiv (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat))) ≤
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q := by
  have hmarg_pos : ∀ xHat, 0 < channelMarginal pX q xHat := fun xHat ↦ by
    rw [channelMarginal_def]
    exact Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hq_pos x xHat)) Finset.univ_nonempty
  refine ⟨fun xHat y ↦ ?_, fun xHat ↦ ?_, fun xHat y ↦ ?_, ?_⟩
  · rw [downstreamCondLaw_def, downstreamJointLaw_def]
    exact div_pos
      (Finset.sum_pos (fun x _ ↦ mul_pos (mul_pos (hpX x) (hq_pos x xHat)) (hpYGivenX_pos x y))
        Finset.univ_nonempty)
      (hmarg_pos xHat)
  · simp_rw [downstreamCondLaw_def, downstreamJointLaw_def, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hnum : (∑ x, ∑ y, pX x * q x xHat * pYGivenX x y) = channelMarginal pX q xHat := by
      rw [channelMarginal_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, hpYGivenX_sum x, mul_one]
    rw [hnum, div_self (hmarg_pos xHat).ne']
  · rw [downstreamCondLaw_def, downstreamJointLaw_def]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · exact blahutArimoto_step_monotone_descent hpX hpX_sum dR hpYGivenX_pos hpYGivenX_sum hpY
      hlam hβ hq_pos hq_sum

end BlahutArimotoUpdateErratum

section GaussianMixtureErratum

/-- Literal continuous mixture formula from Section IV-A Eq. (25) (`main.tex:450`), with `2π` in
the denominator and linear, unsquared normalized residual in the exponent. -/
def paperRawGmmDensity {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m σ : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i : ι, (p.weights i : ℝ) * (1 / (σ i * (2 * Real.pi))) *
    Real.exp (- (1 / 2 : ℝ) * ((z - m i) / σ i))

/-- Definitional unfolding of `paperRawGmmDensity`. -/
lemma paperRawGmmDensity_def {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m σ : ι → ℝ)
    (z : ℝ) :
    paperRawGmmDensity p m σ z =
      ∑ i : ι, (p.weights i : ℝ) * (1 / (σ i * (2 * Real.pi))) *
        Real.exp (- (1 / 2 : ℝ) * ((z - m i) / σ i)) := by
  unfold paperRawGmmDensity; rfl

/-- Partially repaired Gaussian mixture formula restoring the square in the exponent while keeping
the `2π` normalization factor in place of `√(2π)` on `StdSimplex ℝ≥0 ι`. -/
def paperSquaredGmmDensity {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m σ : ι → ℝ)
    (z : ℝ) : ℝ :=
  ∑ i : ι, (p.weights i : ℝ) * (1 / (σ i * (2 * Real.pi))) *
    Real.exp (- (1 / 2 : ℝ) * ((z - m i) / σ i) ^ 2)

/-- Definitional unfolding of `paperSquaredGmmDensity`. -/
lemma paperSquaredGmmDensity_def {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) (m σ : ι → ℝ)
    (z : ℝ) :
    paperSquaredGmmDensity p m σ z =
      ∑ i : ι, (p.weights i : ℝ) * (1 / (σ i * (2 * Real.pi))) *
        Real.exp (- (1 / 2 : ℝ) * ((z - m i) / σ i) ^ 2) := by
  unfold paperSquaredGmmDensity; rfl

/-- Standard single-component simplex `StdSimplex ℝ≥0 (Fin 1)` with weight `1`. -/
def singleGmmSimplex : StdSimplex ℝ≥0 (Fin 1) where
  weights := Finsupp.equivFunOnFinite.symm ![1]
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
    simp

/-- Definitional unfolding of `singleGmmSimplex` weights. -/
lemma singleGmmSimplex_def :
    singleGmmSimplex.weights = Finsupp.equivFunOnFinite.symm ![1] := by
  unfold singleGmmSimplex; rfl

/-- On a single standard component (`ι = Fin 1, α₀ = 1, μ₀ = 0, σ₀ = 1`), the literal unsquared
formula `paperRawGmmDensity` fails to be Lebesgue integrable on `ℝ` (bounded below by `(2π)⁻¹` on
`(-∞, 0]`). -/
theorem paperRawGmmDensity_not_integrable :
    ¬ Integrable (paperRawGmmDensity singleGmmSimplex ![0] ![1]) volume := by
  intro hint
  have hge := hint.measure_norm_ge_lt_top (inv_pos.mpr (mul_pos two_pos Real.pi_pos))
  have hsub : Set.Iic (0 : ℝ) ⊆
      {z : ℝ | (2 * Real.pi)⁻¹ ≤ ‖paperRawGmmDensity singleGmmSimplex ![0] ![1] z‖} := by
    intro z hz
    have hz_le : z ≤ 0 := hz
    have hz_nonneg : 0 ≤ - (1 / 2 : ℝ) * z := by linarith
    have hval : paperRawGmmDensity singleGmmSimplex ![0] ![1] z =
        (2 * Real.pi)⁻¹ * Real.exp (- (1 / 2 : ℝ) * z) := by
      simp [paperRawGmmDensity_def]
    have hle : (2 * Real.pi)⁻¹ ≤ paperRawGmmDensity singleGmmSimplex ![0] ![1] z := by
      rw [hval]
      calc (2 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (2 * Real.pi)⁻¹ * Real.exp (- (1 / 2 : ℝ) * z) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp hz_nonneg) (by positivity)
    have hnn : 0 ≤ paperRawGmmDensity singleGmmSimplex ![0] ![1] z :=
      le_trans (by positivity) hle
    rw [Set.mem_ofPred_eq, Real.norm_of_nonneg hnn]
    exact hle
  have htop : (volume : Measure ℝ)
      {z : ℝ | (2 * Real.pi)⁻¹ ≤ ‖paperRawGmmDensity singleGmmSimplex ![0] ![1] z‖} = ⊤ :=
    top_unique ((Real.volume_Iic (a := (0 : ℝ))).symm.trans_le (measure_mono hsub))
  exact hge.ne htop

/-- Exact integral of `paperSquaredGmmDensity p m σ` for any `p : StdSimplex ℝ≥0 ι` and positive
scales `0 < σ i`: because `2π` replaces `√(2π)`, `paperSquaredGmmDensity p m σ` equals
`(1 / √(2π)) * gaussianMixturePDFReal p m (fun i ↦ NNReal.mk (σ i ^ 2) (sq_nonneg (σ i)))` and
integrates to `1 / √(2π)`. -/
theorem integral_paperSquaredGmmDensity_eq {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    ∫ z : ℝ, paperSquaredGmmDensity p m σ z = 1 / Real.sqrt (2 * Real.pi) := by
  let v : ι → ℝ≥0 := fun i ↦ NNReal.mk (σ i ^ 2) (sq_nonneg (σ i))
  have hv : ∀ i : ι, 0 < p.weights i → v i ≠ 0 := fun i _ h0 ↦
    (sq_pos_of_pos (hσ i)).ne' (congrArg NNReal.toReal h0)
  have hrel : ∀ z : ℝ, paperSquaredGmmDensity p m σ z =
      (1 / Real.sqrt (2 * Real.pi)) * gaussianMixturePDFReal p m v z := fun z ↦ by
    rw [paperSquaredGmmDensity_def, gaussianMixturePDFReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hσi := hσ i
    rw [gaussianPDFReal.eq_1]
    have hv_coe : (v i : ℝ) = σ i ^ 2 := rfl
    rw [hv_coe]
    have hsqrt_prod : Real.sqrt (2 * Real.pi * σ i ^ 2) = Real.sqrt (2 * Real.pi) * σ i := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσi.le]
    have hsqrt_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hexp_arg : - (1 / 2 : ℝ) * ((z - m i) / σ i) ^ 2 =
        - (z - m i) ^ 2 / (2 * σ i ^ 2) := by
      field_simp [hσi.ne']
    rw [hsqrt_prod, hexp_arg]
    calc (p.weights i : ℝ) * (1 / (σ i * (2 * Real.pi))) *
          Real.exp (-(z - m i) ^ 2 / (2 * σ i ^ 2))
        = (p.weights i : ℝ) *
            (1 / (σ i * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)))) *
          Real.exp (-(z - m i) ^ 2 / (2 * σ i ^ 2)) := by rw [hsqrt_sq]
      _ = 1 / Real.sqrt (2 * Real.pi) *
          ((p.weights i : ℝ) * ((Real.sqrt (2 * Real.pi) * σ i)⁻¹ *
            Real.exp (-(z - m i) ^ 2 / (2 * σ i ^ 2)))) := by ring
  have hfun_sq : paperSquaredGmmDensity p m σ =
      fun z ↦ (1 / Real.sqrt (2 * Real.pi)) * gaussianMixturePDFReal p m v z := funext hrel
  rw [hfun_sq, integral_const_mul, integral_gaussianMixturePDFReal_eq_one p m hv, mul_one]

/-- `paperSquaredGmmDensity p m σ` fails to integrate to `1` for every `p : StdSimplex ℝ≥0 ι`
and positive scale family `0 < σ i`. -/
theorem integral_paperSquaredGmmDensity_ne_one {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    ∫ z : ℝ, paperSquaredGmmDensity p m σ z ≠ 1 := by
  rw [integral_paperSquaredGmmDensity_eq p m hσ]
  have hgt : 1 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  exact ne_of_lt ((div_lt_one (zero_lt_one.trans hgt)).2 hgt)

/-- Sharp repaired Section IV-A Gaussian mixture model theorem on canonical
`TauCeti.Probability.gaussianMixturePDFReal`: for `p : StdSimplex ℝ≥0 ι`, means `m`, and positive
scales `0 < σ i` with variance `v i = ⟨σ i ^ 2, sq_nonneg (σ i)⟩`, `gaussianMixturePDFReal p m v`
is Lebesgue integrable, integrates to `1`, yields unit-bin probabilities `gmmBinProb p m v z ∈
(0, 1]`, and produces nonnegative base-2 rate loss `0 ≤ gmmRateLossBase2 p m v zVec`. -/
theorem repaired_gaussianMixturePDFReal_properties {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : StdSimplex ℝ≥0 ι) (m : ι → ℝ) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    (z : ℝ) (zVec : κ → ℝ) :
    let v : ι → ℝ≥0 := fun i ↦ ⟨σ i ^ 2, sq_nonneg (σ i)⟩
    Integrable (gaussianMixturePDFReal p m v) volume ∧
      (∫ x : ℝ, gaussianMixturePDFReal p m v x = 1) ∧
      0 < gmmBinProb p m v z ∧ gmmBinProb p m v z ≤ 1 ∧
      0 ≤ gmmRateLossBase2 p m v zVec := by
  intro v
  have hv : ∀ i : ι, 0 < p.weights i → v i ≠ 0 := fun i _ h0 ↦
    (sq_pos_of_pos (hσ i)).ne' (congrArg NNReal.toReal h0)
  obtain ⟨hpos, hle⟩ := gmmBinProb_pos_and_le_one p m hv z
  exact ⟨integrable_gaussianMixturePDFReal p m v,
    integral_gaussianMixturePDFReal_eq_one p m hv,
    hpos, hle, gmmRateLossBase2_nonneg p m hv zVec⟩

end GaussianMixtureErratum

section GaussianDecoderErratum

/-- Literal isotropic Gaussian decoder density formula from Section IV-B2 Eq. (40) (`main.tex:557`)
on `EuclideanSpace ℝ (Fin D)`, dividing `x - μ` by `σ^2` inside the squared Euclidean norm rather
than `σ` (yielding `σ^4` effective coordinate variance in the exponent). -/
def paperRawGaussianDecoderDensity {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (1 / ∏ _i : Fin D, Real.sqrt (2 * Real.pi * σ ^ 2)) *
    Real.exp (- (1 / 2 : ℝ) * ‖(σ ^ 2)⁻¹ • (x - μ)‖ ^ 2)

/-- Definitional unfolding of `paperRawGaussianDecoderDensity`. -/
lemma paperRawGaussianDecoderDensity_def {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    paperRawGaussianDecoderDensity μ σ x =
      (1 / ∏ _i : Fin D, Real.sqrt (2 * Real.pi * σ ^ 2)) *
        Real.exp (- (1 / 2 : ℝ) * ‖(σ ^ 2)⁻¹ • (x - μ)‖ ^ 2) := by
  unfold paperRawGaussianDecoderDensity; rfl

/-- Literal isotropic negative log-likelihood formula from Section IV-B2 Eq. (41)
(`main.tex:568`) on `EuclideanSpace ℝ (Fin D)`, dividing `x - μ` by `σ^2` inside the
squared Euclidean norm. -/
def paperRawGaussianNegLogLik {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (1 / 2 : ℝ) * ‖(σ ^ 2)⁻¹ • (x - μ)‖ ^ 2 +
    (D : ℝ) / 2 * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * ∑ _i : Fin D, Real.log (σ ^ 2)

/-- Definitional unfolding of `paperRawGaussianNegLogLik`. -/
lemma paperRawGaussianNegLogLik_def {D : ℕ} (μ : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    paperRawGaussianNegLogLik μ σ x =
      (1 / 2 : ℝ) * ‖(σ ^ 2)⁻¹ • (x - μ)‖ ^ 2 +
        (D : ℝ) / 2 * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * ∑ _i : Fin D, Real.log (σ ^ 2) := by
  unfold paperRawGaussianNegLogLik; rfl

/-- Exact integral of `paperRawGaussianDecoderDensity` over `EuclideanSpace ℝ (Fin D)`: for any
`σ > 0`, `paperRawGaussianDecoderDensity μ σ` equals `σ^D` times the canonical isotropic Gaussian
density `multivariateGaussianPDFReal μ ((σ ^ 4) • 1)` of variance `σ^4`, and hence integrates to
`σ^D`. -/
theorem integral_paperRawGaussianDecoderDensity_eq {D : ℕ}
    (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin D), paperRawGaussianDecoderDensity μ σ x = σ ^ D := by
  have hσ4 : 0 < σ ^ 4 := pow_pos hσ 4
  have hS : ((σ ^ 4) • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := Matrix.PosDef.one.smul hσ4
  have hrel : ∀ x : EuclideanSpace ℝ (Fin D),
      paperRawGaussianDecoderDensity μ σ x =
        σ ^ D * multivariateGaussianPDFReal μ ((σ ^ 4) • (1 : Matrix (Fin D) (Fin D) ℝ)) x :=
    fun x ↦ by
      rw [paperRawGaussianDecoderDensity_def,
        ProbabilityTheory.multivariateGaussianPDFReal_smul_one μ hσ4 x, Fintype.card_fin]
      have hnorm : ‖(σ ^ 2)⁻¹ • (x - μ)‖ ^ 2 = ‖x - μ‖ ^ 2 / σ ^ 4 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), mul_pow, inv_pow,
          ← pow_mul, div_eq_inv_mul]
      have hexp : - (1 / 2 : ℝ) * ‖(σ ^ 2)⁻¹ • (x - μ)‖ ^ 2 = -‖x - μ‖ ^ 2 / (2 * σ ^ 4) := by
        rw [hnorm]; ring
      have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
      have hbase4 : 0 < 2 * Real.pi * σ ^ 4 := by positivity
      have hprod : (1 / ∏ _i : Fin D, Real.sqrt (2 * Real.pi * σ ^ 2)) =
          (2 * Real.pi * σ ^ 2) ^ (-(D : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast _ D, ← Real.rpow_mul hbase.le,
          ← Real.rpow_neg hbase.le]
        congr 1; ring
      have hpref : σ ^ D * (2 * Real.pi * σ ^ 4) ^ (-(D : ℝ) / 2) =
          (2 * Real.pi * σ ^ 2) ^ (-(D : ℝ) / 2) := by
        have hsplit : (2 * Real.pi * σ ^ 4) ^ (-(D : ℝ) / 2) =
            (2 * Real.pi * σ ^ 2) ^ (-(D : ℝ) / 2) * (σ ^ 2) ^ (-(D : ℝ) / 2) := by
          rw [show 2 * Real.pi * σ ^ 4 = (2 * Real.pi * σ ^ 2) * σ ^ 2 by ring,
            Real.mul_rpow hbase.le (sq_nonneg σ)]
        have hpow_σ : (σ ^ 2) ^ (-(D : ℝ) / 2) = (σ ^ D)⁻¹ := by
          rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
            show ((2 : ℕ) : ℝ) * (-(D : ℝ) / 2) = -(D : ℝ) by push_cast; ring,
            Real.rpow_neg hσ.le, Real.rpow_natCast]
        rw [hsplit, hpow_σ]
        field_simp [(pow_pos hσ D).ne']
      rw [hprod, hexp, ← mul_assoc, hpref]
  simp_rw [hrel]
  rw [integral_const_mul,
    PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_eq_one μ hS, mul_one]

/-- For every dimension `D ≥ 1` and scale `σ > 0` with `σ ≠ 1` (for example `σ = 2`),
`paperRawGaussianDecoderDensity` fails to integrate to `1` on `EuclideanSpace ℝ (Fin D)`. -/
theorem integral_paperRawGaussianDecoderDensity_ne_one {D : ℕ} (hD : 0 < D)
    (μ : EuclideanSpace ℝ (Fin D)) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    ∫ x : EuclideanSpace ℝ (Fin D), paperRawGaussianDecoderDensity μ σ x ≠ 1 := by
  rw [integral_paperRawGaussianDecoderDensity_eq μ hσ]
  intro hpow
  rcases lt_trichotomy σ 1 with hlt | rfl | hgt
  · exact (pow_lt_one₀ hσ.le hlt hD.ne').ne hpow
  · exact hσ1 rfl
  · exact (one_lt_pow₀ hgt hD.ne').ne' hpow

/-- On any positive dimension `D ≥ 1` with isotropic scale `σ = 2`, `paperRawGaussianNegLogLik`
disagrees with the true negative log-likelihood
`- Real.log (multivariateGaussianPDFReal μ ((2 ^ 2) • 1) x)` at `x = μ + EuclideanSpace.single 0 1`.
-/
theorem paperRawGaussianNegLogLik_ne_true {D : ℕ} (hD : 0 < D)
    (μ : EuclideanSpace ℝ (Fin D)) :
    let x : EuclideanSpace ℝ (Fin D) := μ + EuclideanSpace.single ⟨0, hD⟩ 1
    paperRawGaussianNegLogLik μ 2 x ≠
      - Real.log
          (multivariateGaussianPDFReal μ ((2 ^ 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) x) := by
  intro x
  rw [paperRawGaussianNegLogLik_def,
    gaussianDecoder_negLogLik_eq_pixelDistortion μ x (by norm_num : (0 : ℝ) < 2)]
  have hsub : x - μ = EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) := add_sub_cancel_left _ _
  have hnorm_one : ‖x - μ‖ = 1 := by
    rw [hsub, PiLp.norm_single, norm_one]
  have hraw_norm : ‖((2 : ℝ) ^ 2)⁻¹ • (x - μ)‖ ^ 2 = (1 / 16 : ℝ) := by
    rw [norm_smul, hnorm_one, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have htrue_dist : pixelDistortion D x μ = 1 := by
    rw [pixelDistortion_def, hnorm_one, one_pow]
  have hlog_rhs : Real.log (2 * Real.pi * 2 ^ 2) = Real.log (2 * Real.pi) + Real.log (2 ^ 2) :=
    Real.log_mul (by positivity) (by positivity)
  rw [hraw_norm, htrue_dist, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hlog_rhs]
  intro heq
  linarith

/-- Sharp repaired Section IV-B2 isotropic Gaussian semantic decoder theorem on canonical
`TauCeti.Probability.multivariateGaussianPDFReal`: for `0 < σ`, `multivariateGaussianPDFReal μ
((σ ^ 2) • 1)` integrates to `1` over `EuclideanSpace ℝ (Fin D)` and has pointwise negative
log-likelihood `(D / 2) * ln(2π σ^2) + pixelDistortion D x μ / (2 σ^2)`. -/
theorem repaired_multivariateGaussianPDFReal_decoder {D : ℕ}
    (μ x : EuclideanSpace ℝ (Fin D)) {σ : ℝ} (hσ : 0 < σ) :
    (∫ y : EuclideanSpace ℝ (Fin D),
        multivariateGaussianPDFReal μ ((σ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) y = 1) ∧
      - Real.log (multivariateGaussianPDFReal μ ((σ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) x) =
        (D : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) + pixelDistortion D x μ / (2 * σ ^ 2) :=
  ⟨PaperLib.ProbabilityTheory.integral_multivariateGaussianPDFReal_eq_one μ
      (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)),
    gaussianDecoder_negLogLik_eq_pixelDistortion μ x hσ⟩

end GaussianDecoderErratum

section ClubDefinitionErratum

/-- Literal `I_CLUB` formula from Section IV-B2 Eq. (44) (`main.tex:605`) multiplying the joint and
product expectations instead of subtracting them. -/
def paperRawClubProduct {ιX ιY : Type*} [Fintype ιX] [Fintype ιY]
    (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) : ℝ :=
  (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (q x y)) *
    (∑ x : ιX, ∑ y : ιY, (∑ y', p (x, y')) * (∑ x', p (x', y)) * Real.log (q x y))

/-- Definitional unfolding of `paperRawClubProduct`. -/
lemma paperRawClubProduct_def {ιX ιY : Type*} [Fintype ιX] [Fintype ιY]
    (p : ιX × ιY → ℝ) (q : ιX → ιY → ℝ) :
    paperRawClubProduct p q =
      (∑ x : ιX, ∑ y : ιY, p (x, y) * Real.log (q x y)) *
        (∑ x : ιX, ∑ y : ιY, (∑ y', p (x, y')) * (∑ x', p (x', y)) * Real.log (q x y)) := by
  unfold paperRawClubProduct; rfl

/-- At the uniform independent binary distribution on `Bool × Bool`, `mutualInfoSum p = 0`, whereas
`paperRawClubProduct` equals `(Real.log 2) ^ 2 > 0`. -/
theorem paperRawClubProduct_pos_at_uniform_indep :
    let p : Bool × Bool → ℝ := fun _ ↦ 1 / 4
    let q : Bool → Bool → ℝ := fun x y ↦ p (x, y) / ∑ y', p (x, y')
    mutualInfoSum p = 0 ∧
      paperRawClubProduct p q = (Real.log 2) ^ 2 ∧
      0 < paperRawClubProduct p q := by
  intro p q
  have hmi : mutualInfoSum p = 0 := by
    rw [mutualInfoSum_def]
    simp_rw [Fintype.sum_bool]
    simp [p]
    norm_num
  have hprod : paperRawClubProduct p q = (Real.log 2) ^ 2 := by
    rw [paperRawClubProduct_def]
    simp_rw [Fintype.sum_bool]
    simp only [p, q]
    norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  refine ⟨hmi, hprod, ?_⟩
  rw [hprod]
  exact sq_pos_of_pos (Real.log_pos one_lt_two)

/-- On a strictly positive correlated `Bool × Bool` joint distribution (`19/40` on the diagonal,
`1/40` off-diagonal) with exact conditional `q x y = p (x, y) / ∑ y', p (x, y')`, the literal
multiplicative `paperRawClubProduct` is strictly smaller than `mutualInfoSum p`, refuting the
upper-bound claim `I(X; Y) ≤ I_CLUB` at `main.tex:609`. -/
theorem exists_paperRawClubProduct_lt_mutualInfoSum :
    ∃ (p : Bool × Bool → ℝ) (q : Bool → Bool → ℝ),
      (∀ z, 0 < p z) ∧ (∑ z, p z = 1) ∧
      (∀ x y, q x y = p (x, y) / ∑ y', p (x, y')) ∧
      paperRawClubProduct p q < mutualInfoSum p := by
  let p : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 19 / 40 else 1 / 40
  let q : Bool → Bool → ℝ := fun x y ↦ p (x, y) / ∑ y', p (x, y')
  have hp_pos : ∀ z, 0 < p z := fun z ↦ by
    dsimp [p]; split_ifs <;> norm_num
  have hp_sum : ∑ z, p z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp [p]; norm_num
  let a : ℝ := Real.log (20 / 19)
  let b : ℝ := Real.log 20
  have ha_pos : 0 < a := Real.log_pos (by norm_num)
  have ha_le : a ≤ 1 / 19 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 19)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hb_gt : 4 * Real.log 2 < b := by
    rw [show 4 * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hb_lt : b < 5 * Real.log 2 := by
    rw [show 5 * Real.log 2 = Real.log (2 ^ 5) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hq_diag : (19 / 20 : ℝ) = (20 / 19 : ℝ)⁻¹ := by norm_num
  have hq_off : (1 / 20 : ℝ) = (20 : ℝ)⁻¹ := by norm_num
  have hmi_eq : mutualInfoSum p = Real.log 2 - ((19 / 20 : ℝ) * a + (1 / 20 : ℝ) * b) := by
    rw [mutualInfoSum_def]
    simp_rw [Fintype.sum_bool]
    dsimp only [p]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    norm_num
    rw [show (19 / 10 : ℝ) = 2 * (20 / 19 : ℝ)⁻¹ by norm_num,
      show (1 / 10 : ℝ) = 2 * (20 : ℝ)⁻¹ by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_inv, Real.log_inv]
    dsimp only [a, b]
    ring
  have hprod_eq : paperRawClubProduct p q =
      ((19 / 20 : ℝ) * a + (1 / 20 : ℝ) * b) * ((1 / 2 : ℝ) * (a + b)) := by
    rw [paperRawClubProduct_def]
    simp_rw [Fintype.sum_bool]
    dsimp only [p, q]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    norm_num
    rw [hq_diag, hq_off, Real.log_inv, Real.log_inv]
    dsimp only [a, b]
    ring
  have hs1_nonneg : 0 ≤ (19 / 20 : ℝ) * a + (1 / 20 : ℝ) * b := by
    have hb_pos : 0 < b := by linarith
    positivity
  have hs2_nonneg : 0 ≤ (1 / 2 : ℝ) * (a + b) := by
    have hb_pos : 0 < b := by linarith
    positivity
  have hs1_le : (19 / 20 : ℝ) * a + (1 / 20 : ℝ) * b ≤ (225 / 1000 : ℝ) := by
    linarith
  have hs2_le : (1 / 2 : ℝ) * (a + b) ≤ (178 / 100 : ℝ) := by
    linarith
  have hprod_lt : paperRawClubProduct p q < (41 / 100 : ℝ) := by
    rw [hprod_eq]
    have hmul : ((19 / 20 : ℝ) * a + (1 / 20 : ℝ) * b) * ((1 / 2 : ℝ) * (a + b)) ≤
        (225 / 1000 : ℝ) * (178 / 100 : ℝ) :=
      mul_le_mul hs1_le hs2_le hs2_nonneg (by norm_num)
    linarith
  have hmi_gt : (46 / 100 : ℝ) < mutualInfoSum p := by
    rw [hmi_eq]
    linarith
  exact ⟨p, q, hp_pos, hp_sum, fun _ _ ↦ rfl, by linarith⟩

/-- Repaired CLUB upper bound: with the contrastive subtraction restored (`clubUpperBound p q`,
as in Algorithm 4 line 10 at `main.tex:695`), `mutualInfoSum p ≤ clubUpperBound p q` holds
unconditionally for any positive distribution and exact conditional, and equals `0` at
independence. -/
theorem repaired_clubUpperBound_holds :
    (let p : Bool × Bool → ℝ := fun _ ↦ 1 / 4
     let q : Bool → Bool → ℝ := fun x y ↦ p (x, y) / ∑ y', p (x, y')
     mutualInfoSum p = 0 ∧ clubUpperBound p q = 0) ∧
    (let p : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 19 / 40 else 1 / 40
     let q : Bool → Bool → ℝ := fun x y ↦ p (x, y) / ∑ y', p (x, y')
     mutualInfoSum p ≤ clubUpperBound p q) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_⟩
    · rw [mutualInfoSum_def]; simp_rw [Fintype.sum_bool]; norm_num
    · rw [clubUpperBound_def]; simp_rw [Fintype.sum_bool]; norm_num
  · dsimp only
    let p : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 19 / 40 else 1 / 40
    let q : Bool → Bool → ℝ := fun x y ↦ p (x, y) / ∑ y', p (x, y')
    exact mutualInfoSum_le_clubUpperBound_exact p q
      (fun z ↦ by dsimp [p]; split_ifs <;> norm_num)
      (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; simp [p]; norm_num)
      (fun x y hxy ↦ by dsimp [p] at hxy; split_ifs at hxy <;> norm_num at hxy)
      (fun _ _ ↦ rfl)

end ClubDefinitionErratum

end Papers.arxiv_2201_10929

end
