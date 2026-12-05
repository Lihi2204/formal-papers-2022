module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.KnownFlipUpper

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Known-Flip Mean Estimation Upper Bounds (Lemma 9 and Theorem 1)

Upper bounds for estimating the unknown mean `θ ∈ EuclideanSpace ℝ (Fin d)` when the Markov flip
probability `δ` is known, following *Mean Estimation in High-Dimensional Binary Markov Gaussian
Mixture Models* (`arXiv:2206.02455`):

1. **Lemma 9** (`\ref{lem:scale estimation}`): scale bounds for `pcaEstimator` in the low-SNR
   regime `‖θ‖ ≤ betaRate (k * ℓ) d δ` with `8 * δ * k = 1`, both in expectation
   (`lem9_pcaEstimator_expectation_le`, exact constant `11`) and on the high-probability events
   `empiricalGoodEvent` and `paperGoodEvent` (`lem9_pcaEstimator_empiricalGoodEvent_le` and
   `lem9_pcaEstimator_paperGoodEvent_le`, exact constant `77 * log n`).
2. **General-`k` and mismatched-`δ` PCA error bounds**: deterministic and expectation `signLoss`
   bounds for `pcaEstimator k ℓ δ` and `pcaEstimator k ℓ δhat` (`1 ≤ k`, `8 * δ * k ≤ 1`),
   including the squared-norm error bound (`abs_norm_pcaEstimator_sq_sub_le`), second-moment
   mismatch control (`abs_gainSecondMoment_sub_le`), and exact `k = 1` single-sample PCA bound
   (`integral_signLoss_pcaEstimator_one_le`).
3. **Theorem 1** (`\ref{thm: mean estimation known delta upper bound}`):
   - Sharp expectation and high-probability bounds for `pcaEstimator` with `8 * δ * k = 1`
     (`thm1_pcaEstimator_expectation_general_le`, `thm1_pcaEstimator_expectation_le`,
     `thm1_pcaEstimator_highProb_le`).
   - Compiling counterexample (`not_thm1_pcaEstimator_unbounded_norm`) establishing that the
     unbounded-`‖θ‖` form of Eq. (52) in Appendix A fails for `pcaEstimator` with `k ≥ 2` and
     `0 < δ < 1 / 2` as `‖θ‖ → ∞`, because `‖pcaEstimator‖` suffers variance `Θ(‖θ‖^2 / (δ * n))`
     from random block sign gains.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section 2, Theorem `\ref{thm: mean estimation known delta upper bound}`:
    `thm1Rate`, `thm1_pcaEstimator_expectation_general_le`, `thm1_pcaEstimator_expectation_le`,
    `thm1_pcaEstimator_highProb_le`, `not_thm1_pcaEstimator_unbounded_norm`.
  - Appendix A, Lemma `\ref{lem:scale estimation}`:
    `lem9_pcaEstimator_expectation_le`, `lem9_pcaEstimator_empiricalGoodEvent_le`,
    `lem9_pcaEstimator_paperGoodEvent_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_02455

/-! ### 1. Elementary Algebraic Identities for `pcaEstimator` and `betaRate` -/

section PcaAlgebra

/-- Norm of `pcaEstimator k ℓ δ X` equals `√(max (λ_max(Σ̂) - k⁻¹) 0 / ξ_k)` for `1 ≤ d`. -/
lemma norm_pcaEstimator_eq {d k ℓ : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    ‖pcaEstimator k ℓ δ X‖ =
      Real.sqrt (max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 / gainSecondMoment k δ) := by
  rw [pcaEstimator_def, norm_smul, norm_maxEigenvec hd (isHermitian_empBlockCov k ℓ X), mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Squared norm of `pcaEstimator k ℓ δ X` when `0 < gainSecondMoment k δ` and `1 ≤ d`. -/
lemma norm_pcaEstimator_sq_eq {d k ℓ : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hξ : 0 < gainSecondMoment k δ) (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    ‖pcaEstimator k ℓ δ X‖ ^ 2 =
      max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 / gainSecondMoment k δ := by
  rw [norm_pcaEstimator_eq hd δ X, Real.sq_sqrt (div_nonneg (le_max_right _ _) hξ.le)]

/-- Pointwise bound on `‖pcaEstimator‖^2` in terms of the eigenvalue perturbation (Eq. (42)). -/
lemma norm_pcaEstimator_sq_le {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    ‖pcaEstimator k ℓ δ X‖ ^ 2 ≤
      2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
        2 * ‖θ‖ ^ 2 := by
  have hξ_half : 1 / 2 ≤ gainSecondMoment k δ := half_le_gainSecondMoment hk hδ0 hδ1 hkδ
  have hξ_pos : 0 < gainSecondMoment k δ := by linarith
  have hξ_le1 : gainSecondMoment k δ ≤ 1 := gainSecondMoment_le_one k δ
  rw [norm_pcaEstimator_sq_eq hd hξ_pos X]
  have hstep1 : max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 / gainSecondMoment k δ ≤
      2 * max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 := by
    have hdiv := div_le_div_of_nonneg_left
      (le_max_right (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0)
      (by norm_num : (0 : ℝ) < 1 / 2) hξ_half
    exact hdiv.trans_eq (by ring)
  have hmax_le : max (maxEigenval (empBlockCov k ℓ X) - (k : ℝ)⁻¹) 0 ≤
      |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
        gainSecondMoment k δ * ‖θ‖ ^ 2 := by
    refine max_le ?_ (by positivity)
    have h1 := le_abs_self
      (maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹))
    linarith
  have hξ_θ : gainSecondMoment k δ * ‖θ‖ ^ 2 ≤ ‖θ‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hξ_le1
  linarith

/-- Pointwise bound on `|‖pcaEstimator k ℓ δ X‖^2 - ‖θ‖^2|` (used in Theorem 1 and Step A/B). -/
lemma abs_norm_pcaEstimator_sq_sub_le {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    |‖pcaEstimator k ℓ δ X‖ ^ 2 - ‖θ‖ ^ 2| ≤
      2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| := by
  have hξ_half : 1 / 2 ≤ gainSecondMoment k δ := half_le_gainSecondMoment hk hδ0 hδ1 hkδ
  have hξ_pos : 0 < gainSecondMoment k δ := by linarith
  rw [norm_pcaEstimator_sq_eq hd hξ_pos X]
  set evm : ℝ := maxEigenval (empBlockCov k ℓ X)
  set ξ : ℝ := gainSecondMoment k δ
  have heq : max (evm - (k : ℝ)⁻¹) 0 / ξ - ‖θ‖ ^ 2 =
      (max (evm - (k : ℝ)⁻¹) 0 - ξ * ‖θ‖ ^ 2) / ξ := by
    field_simp [hξ_pos.ne']
  rw [heq, abs_div, abs_of_pos hξ_pos]
  have hnum : |max (evm - (k : ℝ)⁻¹) 0 - ξ * ‖θ‖ ^ 2| ≤ |evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| := by
    have hnonneg : 0 ≤ ξ * ‖θ‖ ^ 2 := by positivity
    rw [abs_le]
    rcases le_total (evm - (k : ℝ)⁻¹) 0 with hle | hge
    · rw [max_eq_right hle]
      have h1 : -(evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)) ≤ |evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| :=
        neg_le_abs _
      constructor <;> linarith [abs_nonneg (evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹))]
    · rw [max_eq_left hge]
      have hsame : evm - (k : ℝ)⁻¹ - ξ * ‖θ‖ ^ 2 = evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹) := by ring
      rw [hsame]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  calc |max (evm - (k : ℝ)⁻¹) 0 - ξ * ‖θ‖ ^ 2| / ξ
      ≤ |evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| / ξ := div_le_div_of_nonneg_right hnum hξ_pos.le
    _ ≤ |evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hξ_half
    _ = 2 * |evm - (ξ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| := by ring

/-- Pointwise bound on `|‖pcaEstimator k ℓ δ X‖ - ‖θ‖|` for `θ ≠ 0` (Eq. (48)). -/
lemma abs_norm_pcaEstimator_sub_le {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    |‖pcaEstimator k ℓ δ X‖ - ‖θ‖| ≤
      2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| /
        ‖θ‖ := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hsum_pos : 0 < ‖pcaEstimator k ℓ δ X‖ + ‖θ‖ := by
    linarith [norm_nonneg (pcaEstimator k ℓ δ X)]
  have hdiff : |‖pcaEstimator k ℓ δ X‖ - ‖θ‖| =
      |‖pcaEstimator k ℓ δ X‖ ^ 2 - ‖θ‖ ^ 2| / (‖pcaEstimator k ℓ δ X‖ + ‖θ‖) := by
    have hsq : ‖pcaEstimator k ℓ δ X‖ ^ 2 - ‖θ‖ ^ 2 =
        (‖pcaEstimator k ℓ δ X‖ - ‖θ‖) * (‖pcaEstimator k ℓ δ X‖ + ‖θ‖) := by ring
    rw [hsq, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
  rw [hdiff]
  calc |‖pcaEstimator k ℓ δ X‖ ^ 2 - ‖θ‖ ^ 2| / (‖pcaEstimator k ℓ δ X‖ + ‖θ‖)
      ≤ |‖pcaEstimator k ℓ δ X‖ ^ 2 - ‖θ‖ ^ 2| / ‖θ‖ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hθ_pos
          (by linarith [norm_nonneg (pcaEstimator k ℓ δ X)])
    _ ≤ 2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| /
          ‖θ‖ :=
        div_le_div_of_nonneg_right (abs_norm_pcaEstimator_sq_sub_le hk hd hδ0 hδ1 hkδ θ X)
          hθ_pos.le

/-- Pointwise mismatched-`δ` bound on `|‖pcaEstimator k ℓ δhat X‖ - ‖θ‖|` when `8 * δ * k ≤ 1`
and `8 * δhat * k ≤ 1`: adds the exact second-moment mismatch term
`2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖` (used in Step C of Algorithm 1). -/
lemma abs_norm_pcaEstimator_mismatched_sub_le {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d)
    {δ δhat : ℝ} (hδhat0 : 0 ≤ δhat) (hδhat1 : δhat ≤ 1)
    (hkδhat : 8 * δhat * (k : ℝ) ≤ 1) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    |‖pcaEstimator k ℓ δhat X‖ - ‖θ‖| ≤
      2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| /
          ‖θ‖ +
        2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ := by
  have hξh_half : 1 / 2 ≤ gainSecondMoment k δhat :=
    half_le_gainSecondMoment hk hδhat0 hδhat1 hkδhat
  have hξh_pos : 0 < gainSecondMoment k δhat := by linarith
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hsum_pos : 0 < ‖pcaEstimator k ℓ δhat X‖ + ‖θ‖ := by
    linarith [norm_nonneg (pcaEstimator k ℓ δhat X)]
  have hsq_bound : |‖pcaEstimator k ℓ δhat X‖ ^ 2 - ‖θ‖ ^ 2| ≤
      2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
        2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ ^ 2 := by
    have h1 := abs_norm_pcaEstimator_sq_sub_le hk hd hδhat0 hδhat1 hkδhat θ X
    have htri : |maxEigenval (empBlockCov k ℓ X) -
          (gainSecondMoment k δhat * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ≤
        |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
          |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ ^ 2 := by
      have hid : maxEigenval (empBlockCov k ℓ X) -
            (gainSecondMoment k δhat * ‖θ‖ ^ 2 + (k : ℝ)⁻¹) =
          (maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)) +
            (gainSecondMoment k δ - gainSecondMoment k δhat) * ‖θ‖ ^ 2 := by ring
      rw [hid]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖θ‖)]
    linarith
  have hdiff : |‖pcaEstimator k ℓ δhat X‖ - ‖θ‖| =
      |‖pcaEstimator k ℓ δhat X‖ ^ 2 - ‖θ‖ ^ 2| / (‖pcaEstimator k ℓ δhat X‖ + ‖θ‖) := by
    have hsq : ‖pcaEstimator k ℓ δhat X‖ ^ 2 - ‖θ‖ ^ 2 =
        (‖pcaEstimator k ℓ δhat X‖ - ‖θ‖) * (‖pcaEstimator k ℓ δhat X‖ + ‖θ‖) := by ring
    rw [hsq, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
  rw [hdiff]
  calc |‖pcaEstimator k ℓ δhat X‖ ^ 2 - ‖θ‖ ^ 2| / (‖pcaEstimator k ℓ δhat X‖ + ‖θ‖)
      ≤ |‖pcaEstimator k ℓ δhat X‖ ^ 2 - ‖θ‖ ^ 2| / ‖θ‖ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hθ_pos
          (by linarith [norm_nonneg (pcaEstimator k ℓ δhat X)])
    _ ≤ (2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
          2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ ^ 2) / ‖θ‖ :=
        div_le_div_of_nonneg_right hsq_bound hθ_pos.le
    _ = 2 * |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| /
          ‖θ‖ + 2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ := by
        field_simp [hθ_pos.ne']

/-- Pointwise bound on `|gainSecondMoment k δ - gainSecondMoment k δhat| ≤ 4 * max δ δhat * k`
from Lemma 6. -/
lemma abs_gainSecondMoment_sub_le {k : ℕ} (hk : 0 < k) {δ δhat : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδhat0 : 0 ≤ δhat) (hδhat1 : δhat ≤ 1) :
    |gainSecondMoment k δ - gainSecondMoment k δhat| ≤ 4 * max δ δhat * (k : ℝ) := by
  have h1 : 1 - gainSecondMoment k δ ≤ 4 * δ * (k : ℝ) := by
    have h := integral_one_sub_blockSignGain_sq_le hk (ℓ := 1) hδ0 hδ1 zero_lt_one ⟨0, zero_lt_one⟩
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, ← gainSecondMoment_eq_blockSignGain hδ0 hδ1 zero_lt_one ⟨0, zero_lt_one⟩] at h
    exact h
  have h2 : 1 - gainSecondMoment k δhat ≤ 4 * δhat * (k : ℝ) := by
    have h := integral_one_sub_blockSignGain_sq_le hk (ℓ := 1) hδhat0 hδhat1 zero_lt_one
      ⟨0, zero_lt_one⟩
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, ← gainSecondMoment_eq_blockSignGain hδhat0 hδhat1 zero_lt_one ⟨0, zero_lt_one⟩] at h
    exact h
  have hle1 := gainSecondMoment_le_one k δ
  have hle2 := gainSecondMoment_le_one k δhat
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_le]
  constructor
  · have : 4 * δ * (k : ℝ) ≤ 4 * max δ δhat * (k : ℝ) := by
      gcongr; exact le_max_left _ _
    linarith
  · have : 4 * δhat * (k : ℝ) ≤ 4 * max δ δhat * (k : ℝ) := by
      gcongr; exact le_max_right _ _
    linarith

/-- Pointwise `signLoss` decomposition for `pcaEstimator k ℓ δhat` (Eq. (46)). -/
lemma signLoss_pcaEstimator_le {d k ℓ : ℕ} (hd : 1 ≤ d) (δhat : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    signLoss (pcaEstimator k ℓ δhat X) θ ≤
      |‖pcaEstimator k ℓ δhat X‖ - ‖θ‖| +
        ‖θ‖ * signLoss (maxEigenvec (empBlockCov k ℓ X)) (‖θ‖⁻¹ • θ) := by
  have hnorm_v : ‖maxEigenvec (empBlockCov k ℓ X)‖ = 1 :=
    norm_maxEigenvec hd (isHermitian_empBlockCov k ℓ X)
  have h := signLoss_smul_le_norm_sub_add (r := ‖pcaEstimator k ℓ δhat X‖) hnorm_v θ
  have heq : ‖pcaEstimator k ℓ δhat X‖ • maxEigenvec (empBlockCov k ℓ X) =
      pcaEstimator k ℓ δhat X := by
    rw [norm_pcaEstimator_eq hd δhat X, ← pcaEstimator_def]
  rwa [heq] at h

/-- `betaRate` square identity: `((δ * d / n)^(1/4))^2 = √(δ * d / n)` for nonnegative base. -/
lemma rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hx]
  norm_num

/-- `betaRate (k * ℓ) d δ ≤ √(d / n) + (δ * d / n)^(1/4)` when `0 ≤ δ`. -/
lemma betaRate_le_add {n d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) :
    betaRate n d δ ≤ Real.sqrt ((d : ℝ) / n) + ((δ * d) / n) ^ ((1 : ℝ) / 4) := by
  rw [betaRate_def]
  exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))

/-- `betaRate n d δ ^ 2 = max (d / n) √(δ * d / n)` for `0 ≤ δ`. -/
lemma betaRate_sq_eq {n d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) :
    betaRate n d δ ^ 2 = max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) := by
  rw [betaRate_def]
  have ha : 0 ≤ Real.sqrt ((d : ℝ) / n) := Real.sqrt_nonneg _
  have hb : 0 ≤ ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  rcases le_total (Real.sqrt ((d : ℝ) / n)) (((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)) with h | h
  · rw [max_eq_right h, rpow_quarter_sq (by positivity), max_eq_right]
    have hsq := pow_le_pow_left₀ ha h 2
    rwa [Real.sq_sqrt (by positivity), rpow_quarter_sq (by positivity)] at hsq
  · rw [max_eq_left h, Real.sq_sqrt (by positivity), max_eq_left]
    have hsq := pow_le_pow_left₀ hb h 2
    rwa [Real.sq_sqrt (by positivity), rpow_quarter_sq (by positivity)] at hsq

/-- Integrability of `‖pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)‖ ^ 2` under
`gaussianMarkovJointMeasure (k * ℓ) d δ`. -/
lemma integrable_norm_pcaEstimator_sq {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖pcaEstimator k ℓ δ x‖ ^ 2) (gaussianMarkovMeasure (k * ℓ) d δ θ) := by
  have hm : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      ‖pcaEstimator k ℓ δ x‖ ^ 2) :=
    (measurable_norm.comp (measurable_pcaEstimator δ)).pow_const 2
  rw [gaussianMarkovMeasure_def,
    integrable_map_measure hm.aestronglyMeasurable (measurable_gaussianMarkovSample θ).aemeasurable]
  have hint_err := integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := ℓ) hk δ θ
  refine Integrable.mono' ((hint_err.const_mul 2).add (integrable_const (2 * ‖θ‖ ^ 2)))
    (hm.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable (ae_of_all _ fun sz ↦ ?_)
  dsimp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_pcaEstimator_sq_le hk hd hδ0 hδ1 hkδ θ (gaussianMarkovSample θ sz)
  have h2 : |maxEigenval (empBlockCov k ℓ (gaussianMarkovSample θ sz)) -
      (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ≤
      ‖empBlockCov k ℓ (gaussianMarkovSample θ sz) - popBlockCov k δ θ‖ := by
    rw [← maxEigenval_popBlockCov hd k δ θ]
    exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
      (isHermitian_popBlockCov k δ θ)
  linarith

/-- Integrability of `‖pcaEstimator k ℓ δ x‖` under `gaussianMarkovMeasure (k * ℓ) d δ θ`. -/
lemma integrable_norm_pcaEstimator {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖pcaEstimator k ℓ δ x‖) (gaussianMarkovMeasure (k * ℓ) d δ θ) := by
  have hm : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      ‖pcaEstimator k ℓ δ x‖) := measurable_norm.comp (measurable_pcaEstimator δ)
  refine Integrable.mono'
    ((integrable_norm_pcaEstimator_sq hk hd hδ0 hδ1 hkδ θ).add (integrable_const (1 : ℝ)))
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖pcaEstimator k ℓ δ x‖ - 1)]

/-- Integrability of `signLoss (pcaEstimator k ℓ δ x) θ` under `gaussianMarkovMeasure`. -/
lemma integrable_signLoss_pcaEstimator {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ signLoss (pcaEstimator k ℓ δ x) θ)
      (gaussianMarkovMeasure (k * ℓ) d δ θ) := by
  have hm : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      signLoss (pcaEstimator k ℓ δ x) θ) := by
    simp only [signLoss_def]
    exact (measurable_norm.comp ((measurable_pcaEstimator δ).sub measurable_const)).min
      (measurable_norm.comp ((measurable_pcaEstimator δ).add measurable_const))
  refine Integrable.mono'
    ((integrable_norm_pcaEstimator hk hd hδ0 hδ1 hkδ θ).add (integrable_const ‖θ‖))
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (signLoss_nonneg _ _)]
  exact signLoss_le_add_norm _ _

end PcaAlgebra

/-! ### 2. Lemma 9: Scale Estimation Bound in the Low-SNR Regime -/

section Lemma9

/-- Pure real-arithmetic core of Lemma 9 (`\ref{lem:scale estimation}`):
for `‖θ‖ ≤ β(n, d, δ)`, `1 / n ≤ δ`, and `8 * δ * k = 1` (with `n = k * ℓ`),
`2 * psiRate d k ℓ δ ‖θ‖ + 2 * ‖θ‖^2 ≤ 112 * β(n, d, δ)^2`. -/
private lemma two_mul_psiRate_add_two_sq_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {δ t : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hkδ_eq : 8 * δ * (k : ℝ) = 1)
    (ht0 : 0 ≤ t) (ht : t ≤ betaRate (k * ℓ) d δ) :
    2 * psiRate d k ℓ δ t + 2 * t ^ 2 ≤ 116 * betaRate (k * ℓ) d δ ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : (0 : ℝ) < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
  set n : ℝ := (k : ℝ) * ℓ
  set a : ℝ := Real.sqrt ((d : ℝ) / n)
  set b : ℝ := ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have ha_sq : a ^ 2 = (d : ℝ) / n := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = Real.sqrt (δ * (d : ℝ) / n) := rpow_quarter_sq (by positivity)
  have hβ_eq : betaRate (k * ℓ) d δ = max a b := by
    rw [betaRate_def]; push_cast; rfl
  have hβ_sq : betaRate (k * ℓ) d δ ^ 2 = max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) := by
    simpa [n] using betaRate_sq_eq (n := k * ℓ) (d := d) hδ_pos.le
  have ht_add : t ≤ a + b := ht.trans (by rw [hβ_eq]; exact max_le (by linarith) (by linarith))
  have ht_sq : t ^ 2 ≤ 2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n) := by
    have h1 : t ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ ht0 ht_add 2
    have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rw [ha_sq, hb_sq] at h2
    exact h1.trans h2
  have hk_val : (k : ℝ) = 1 / (8 * δ) := by
    have h8δ : 8 * δ ≠ 0 := by positivity
    field_simp [h8δ]; linarith
  have hterm1_coeff : Real.sqrt (δ * (k : ℝ) ^ 2 / n) = 1 / (8 * Real.sqrt (δ * n)) := by
    rw [hk_val]
    have hinner : δ * (1 / (8 * δ)) ^ 2 / n = 1 / (64 * (δ * n)) := by
      field_simp [hδ_pos.ne', hn_pos.ne']; ring
    rw [hinner, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
      show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hterm1 : 4 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * t ^ 2 ≤ 2 * ((d : ℝ) / n) := by
    rw [hterm1_coeff]
    have hmul : 4 * (1 / (8 * Real.sqrt (δ * n))) * t ^ 2 ≤
        (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n)) := by
      have hc : 4 * (1 / (8 * Real.sqrt (δ * n))) = 1 / (2 * Real.sqrt (δ * n)) := by ring
      rw [hc]
      exact mul_le_mul_of_nonneg_left ht_sq (by positivity)
    have hδn1 : 1 ≤ Real.sqrt (δ * n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by
        have h := mul_le_mul_of_nonneg_right hδ_low hn_pos.le
        rwa [one_div_mul_cancel hn_pos.ne'] at h)
    have hp1 : (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n)) ≤ (d : ℝ) / n := by
      have heq : (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n)) =
          ((d : ℝ) / n) / Real.sqrt (δ * n) := by ring
      rw [heq]
      exact div_le_self (by positivity) hδn1
    have hp2 : (1 / (2 * Real.sqrt (δ * n))) * (2 * Real.sqrt (δ * (d : ℝ) / n)) ≤ (d : ℝ) / n := by
      have hsq_eq : Real.sqrt (δ * (d : ℝ) / n) = Real.sqrt (δ * n) * (Real.sqrt (d : ℝ) / n) := by
        have hpos_n : 0 < n := hn_pos
        rw [show δ * (d : ℝ) / n = (δ * n) * ((d : ℝ) / n ^ 2) by
            field_simp [hpos_n.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_sq hpos_n.le]
      rw [hsq_eq]
      have hcancel : (1 / (2 * Real.sqrt (δ * n))) * (2 * (Real.sqrt (δ * n) *
          (Real.sqrt (d : ℝ) / n))) = Real.sqrt (d : ℝ) / n := by
        have hs : Real.sqrt (δ * n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hs]
      rw [hcancel]
      have hsd : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      exact div_le_div_of_nonneg_right hsd hn_pos.le
    have hdist : (1 / (2 * Real.sqrt (δ * n))) *
        (2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n)) =
        (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n)) +
          (1 / (2 * Real.sqrt (δ * n))) * (2 * Real.sqrt (δ * (d : ℝ) / n)) := by ring
    linarith
  have hterm2 : 4 * Real.sqrt ((d : ℝ) / n) * t ≤
      6 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n) := by
    have hmul : 4 * a * t ≤ 4 * a * (a + b) := mul_le_mul_of_nonneg_left ht_add (by positivity)
    have ham : 4 * a * b ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    change 4 * a * t ≤ _
    have hsum : 4 * a * (a + b) ≤ 6 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n) := by
      have hexp : 4 * a * (a + b) = 4 * a ^ 2 + 4 * a * b := by ring
      rw [hexp]
      linarith [ha_sq, hb_sq]
    exact hmul.trans hsum
  have hterm3 : 26 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) ≤ 78 * Real.sqrt (δ * (d : ℝ) / n) := by
    have hinner : (d : ℝ) / (n * (k : ℝ)) = 8 * (δ * (d : ℝ) / n) := by
      rw [hk_val]; field_simp [hδ_pos.ne', hn_pos.ne']
    rw [hinner, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hs8 : Real.sqrt 8 ≤ 3 := by
      rw [Real.sqrt_le_iff]; norm_num
    nlinarith [Real.sqrt_nonneg (δ * (d : ℝ) / n)]
  have hpsi : 2 * psiRate d k ℓ δ t + 2 * t ^ 2 ≤
      32 * ((d : ℝ) / n) + 84 * Real.sqrt (δ * (d : ℝ) / n) := by
    rw [psiRate_def]
    change 2 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * t ^ 2 + 2 * Real.sqrt ((d : ℝ) / n) * t +
      13 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) + 10 * (d : ℝ) / n) + 2 * t ^ 2 ≤ _
    have h10 : 10 * (d : ℝ) / n = 10 * ((d : ℝ) / n) := mul_div_assoc _ _ _
    rw [h10]
    calc 2 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * t ^ 2 + 2 * Real.sqrt ((d : ℝ) / n) * t +
            13 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) + 10 * ((d : ℝ) / n)) + 2 * t ^ 2
        = (4 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * t ^ 2) +
            (4 * Real.sqrt ((d : ℝ) / n) * t) +
            (26 * Real.sqrt ((d : ℝ) / (n * (k : ℝ)))) +
            20 * ((d : ℝ) / n) + 2 * t ^ 2 := by ring
      _ ≤ (2 * ((d : ℝ) / n)) +
            (6 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n)) +
            (78 * Real.sqrt (δ * (d : ℝ) / n)) +
            20 * ((d : ℝ) / n) +
            2 * (2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n)) := by
          gcongr
      _ = 32 * ((d : ℝ) / n) + 84 * Real.sqrt (δ * (d : ℝ) / n) := by ring
  rw [hβ_sq]
  have hm1 : (d : ℝ) / n ≤ max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) := le_max_left _ _
  have hm2 : Real.sqrt (δ * (d : ℝ) / n) ≤ max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) :=
    le_max_right _ _
  linarith

/-- Lemma 9 (`\ref{lem:scale estimation}`), expectation bound:
if `‖θ‖ ≤ β(n, d, δ)`, `1 / n ≤ δ ≤ 1`, and `8 * δ * k = 1` (with `n = k * ℓ`), then
`E[‖pcaEstimator k ℓ δ X‖] ≤ 11 * β(n, d, δ)`. -/
theorem lem9_pcaEstimator_expectation_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1) (hkδ_eq : 8 * δ * (k : ℝ) = 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ betaRate (k * ℓ) d δ) :
    ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      11 * betaRate (k * ℓ) d δ := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hkδ : 8 * δ * (k : ℝ) ≤ 1 := hkδ_eq.le
  let μ := gaussianMarkovMeasure (k * ℓ) d δ θ
  have hsq_int : ∫ x, ‖pcaEstimator k ℓ δ x‖ ^ 2 ∂μ ≤ 116 * betaRate (k * ℓ) d δ ^ 2 := by
    have hint_ev : Integrable (fun x ↦
        |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) μ := by
      have hm : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
          |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) :=
        continuous_abs.measurable.comp
          ((measurable_maxEigenval.comp measurable_empBlockCov).sub measurable_const)
      change Integrable _ (gaussianMarkovMeasure (k * ℓ) d δ θ)
      rw [gaussianMarkovMeasure_def,
        integrable_map_measure hm.aestronglyMeasurable
          (measurable_gaussianMarkovSample θ).aemeasurable]
      refine Integrable.mono' (integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := ℓ) hk δ θ)
        (hm.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
        (ae_of_all _ fun sz ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (abs_nonneg _), ← maxEigenval_popBlockCov hd k δ θ]
      exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
        (isHermitian_popBlockCov k δ θ)
    have hmono : ∫ x, ‖pcaEstimator k ℓ δ x‖ ^ 2 ∂μ ≤
        ∫ x, (2 * |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
          2 * ‖θ‖ ^ 2) ∂μ :=
      integral_mono (integrable_norm_pcaEstimator_sq hk hd hδ0 hδ1 hkδ θ)
        ((hint_ev.const_mul 2).add (integrable_const (2 * ‖θ‖ ^ 2)))
        (fun x ↦ norm_pcaEstimator_sq_le hk hd hδ0 hδ1 hkδ θ x)
    rw [integral_add (hint_ev.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hev := integral_abs_maxEigenval_empBlockCov_sub_le hk hℓ hd hδ0 hδ1 θ
    exact hmono.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hev zero_le_two) _).trans
      (two_mul_psiRate_add_two_sq_le hk hℓ hd hδ_low hkδ_eq (norm_nonneg θ) hθ))
  have hcs : (∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ) ^ 2 ≤ ∫ x, ‖pcaEstimator k ℓ δ x‖ ^ 2 ∂μ := by
    have hf_int : Integrable (fun x ↦ ‖pcaEstimator k ℓ δ x‖) μ :=
      integrable_norm_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ θ
    have hf2_int : Integrable (fun x ↦ ‖pcaEstimator k ℓ δ x‖ ^ 2) μ :=
      integrable_norm_pcaEstimator_sq (ℓ := ℓ) hk hd hδ0 hδ1 hkδ θ
    set m : ℝ := ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ
    have hnonneg : 0 ≤ ∫ x, (‖pcaEstimator k ℓ δ x‖ - m) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∀ x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d),
        (‖pcaEstimator k ℓ δ x‖ - m) ^ 2 =
          (‖pcaEstimator k ℓ δ x‖ ^ 2 - (2 * m) * ‖pcaEstimator k ℓ δ x‖) + m ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexpand] at hnonneg
    have hsub_int : Integrable (fun x ↦ ‖pcaEstimator k ℓ δ x‖ ^ 2 -
        (2 * m) * ‖pcaEstimator k ℓ δ x‖) μ := hf2_int.sub (hf_int.const_mul (2 * m))
    rw [integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnonneg
    linarith
  have hβ0 : 0 ≤ betaRate (k * ℓ) d δ := betaRate_nonneg _ _ _
  have h11 : 116 * betaRate (k * ℓ) d δ ^ 2 ≤ (11 * betaRate (k * ℓ) d δ) ^ 2 := by
    nlinarith [sq_nonneg (betaRate (k * ℓ) d δ)]
  have hint0 : 0 ≤ ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  exact (sq_le_sq₀ hint0 (by positivity)).mp (hcs.trans (hsq_int.trans h11))

/-- Deterministic core of Lemma 9's high-probability bound: whenever the top-eigenvalue error is
at most `7 * log n * psiRate`, `‖pcaEstimator‖ ≤ 77 * log n * β(n, d, δ)`. -/
private lemma norm_pcaEstimator_le_of_abs_eigenval_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ_eq : 8 * δ * (k : ℝ) = 1) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ‖θ‖ ≤ betaRate (k * ℓ) d δ) {X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)}
    (hev : |maxEigenval (empBlockCov k ℓ X) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ≤
      7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) :
    ‖pcaEstimator k ℓ δ X‖ ≤ 77 * Real.log ((k : ℝ) * ℓ) * betaRate (k * ℓ) d δ := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  set L : ℝ := Real.log ((k : ℝ) * ℓ)
  have hsq1 := norm_pcaEstimator_sq_le hk hd hδ0 hδ1 hkδ_eq.le θ X
  have hpsi := two_mul_psiRate_add_two_sq_le hk hℓ hd hδ_low hkδ_eq (norm_nonneg θ) hθ
  have hsq2 : ‖pcaEstimator k ℓ δ X‖ ^ 2 ≤ (77 * L * betaRate (k * ℓ) d δ) ^ 2 := by
    have h7L : 1 ≤ 7 * L := by linarith
    have h1 : 2 * (7 * L * psiRate d k ℓ δ ‖θ‖) + 2 * ‖θ‖ ^ 2 ≤
        7 * L * (2 * psiRate d k ℓ δ ‖θ‖ + 2 * ‖θ‖ ^ 2) := by
      nlinarith [sq_nonneg ‖θ‖]
    have h2 : 7 * L * (116 * betaRate (k * ℓ) d δ ^ 2) ≤ (77 * L * betaRate (k * ℓ) d δ) ^ 2 := by
      have hLsq : L ≤ L ^ 2 := by nlinarith
      have h812 : 812 * L ≤ 5929 * L ^ 2 := by nlinarith
      nlinarith [sq_nonneg (betaRate (k * ℓ) d δ)]
    nlinarith [hsq1, hev, hpsi]
  have hβ0 : 0 ≤ betaRate (k * ℓ) d δ := betaRate_nonneg _ _ _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2

/-- Lemma 9 (`\ref{lem:scale estimation}`), deterministic bound on `empiricalGoodEvent`:
`‖pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)‖ ≤ 77 * log n * β(n, d, δ)`. -/
theorem lem9_pcaEstimator_empiricalGoodEvent_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ_eq : 8 * δ * (k : ℝ) = 1) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ‖θ‖ ≤ betaRate (k * ℓ) d δ)
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d k ℓ δ) :
    ‖pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)‖ ≤
      77 * Real.log ((k : ℝ) * ℓ) * betaRate (k * ℓ) d δ :=
  norm_pcaEstimator_le_of_abs_eigenval_le hk hℓ hd hn hδ_low hδ1 hkδ_eq hθ
    (abs_maxEigenval_empBlockCov_sub_le_of_empiricalGoodEvent hd hn θ hsz)

/-- Lemma 9 (`\ref{lem:scale estimation}`), deterministic bound on `paperGoodEvent`:
`‖pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)‖ ≤ 77 * log n * β(n, d, δ)`. -/
theorem lem9_pcaEstimator_paperGoodEvent_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ_eq : 8 * δ * (k : ℝ) = 1) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ‖θ‖ ≤ betaRate (k * ℓ) d δ)
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ paperGoodEvent d k ℓ δ) :
    ‖pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)‖ ≤
      77 * Real.log ((k : ℝ) * ℓ) * betaRate (k * ℓ) d δ :=
  norm_pcaEstimator_le_of_abs_eigenval_le hk hℓ hd hn hδ_low hδ1 hkδ_eq hθ
    (abs_maxEigenval_empBlockCov_sub_le_of_paperGoodEvent hd hn θ hsz)

end Lemma9

/-! ### 3. General-`k`, Mismatched-`δ`, and Theorem 1 Upper Bounds -/

section Theorem1

/-- Exact Theorem 1 target rate for known flip probability `δ` and signal norm `t`
(Eq. `\eqref{eqn:cov-estimator-rate}`): `β(n, d, δ)` when `t ≤ β(n, d, δ)`, and
`√(d / n) + (1 / t) √(δ * d / n) + (1 / t) * (d / n)` otherwise. -/
noncomputable def thm1Rate (n d : ℕ) (δ t : ℝ) : ℝ :=
  if t ≤ betaRate n d δ then betaRate n d δ
  else Real.sqrt ((d : ℝ) / n) + (1 / t) * Real.sqrt (δ * (d : ℝ) / n) + (1 / t) * ((d : ℝ) / n)

lemma thm1Rate_def (n d : ℕ) (δ t : ℝ) :
    thm1Rate n d δ t =
      if t ≤ betaRate n d δ then betaRate n d δ
      else Real.sqrt ((d : ℝ) / n) + (1 / t) * Real.sqrt (δ * (d : ℝ) / n) +
        (1 / t) * ((d : ℝ) / n) := rfl

lemma thm1Rate_nonneg {n d : ℕ} {δ t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ thm1Rate n d δ t := by
  rw [thm1Rate_def]
  split_ifs
  · exact betaRate_nonneg _ _ _
  · positivity

/-- Deterministic `10 * (7 * log n) * psiRate / ‖θ‖` `signLoss` bound for `pcaEstimator k ℓ δ`
on `empiricalGoodEvent` for any `k` satisfying `8 * δ * k ≤ 1` and any `θ ≠ 0`. -/
theorem signLoss_pcaEstimator_le_of_empiricalGoodEvent {d k ℓ : ℕ} (hk : 0 < k) (hd : 1 ≤ d)
    (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d k ℓ δ) :
    signLoss (pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)) θ ≤
      70 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have h1 := signLoss_pcaEstimator_le hd δ θ (gaussianMarkovSample θ sz)
  have h2 := abs_norm_pcaEstimator_sub_le hk hd hδ0 hδ1 hkδ hθ (gaussianMarkovSample θ sz)
  have hev := abs_maxEigenval_empBlockCov_sub_le_of_empiricalGoodEvent hd hn θ hsz
  have hvec := signLoss_maxEigenvec_empBlockCov_le_of_empiricalGoodEvent hk hd hn hδ0 hδ1 hkδ hθ hsz
  have hnorm_b : |‖pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)‖ - ‖θ‖| ≤
      2 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ :=
    h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hev zero_le_two) hθ_pos.le)
  have hdir_b : ‖θ‖ * signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz)))
        (‖θ‖⁻¹ • θ) ≤
      8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ := by
    refine (mul_le_mul_of_nonneg_left hvec hθ_pos.le).trans_eq ?_
    field_simp [hθ_pos.ne']
  calc signLoss (pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)) θ
      ≤ 2 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ +
          8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ :=
        h1.trans (add_le_add hnorm_b hdir_b)
    _ = 70 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ := by ring

/-- Deterministic `signLoss` bound for mismatched-`δ` `pcaEstimator k ℓ δhat` on
`empiricalGoodEvent`, used in Step C of Algorithm 1 when `δhat` is estimated from Step B. -/
theorem signLoss_pcaEstimator_mismatched_le_of_empiricalGoodEvent {d k ℓ : ℕ} (hk : 0 < k)
    (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ δhat : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδhat0 : 0 ≤ δhat) (hδhat1 : δhat ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    (hkδhat : 8 * δhat * (k : ℝ) ≤ 1) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d k ℓ δ) :
    signLoss (pcaEstimator k ℓ δhat (gaussianMarkovSample θ sz)) θ ≤
      70 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ +
        2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have h1 := signLoss_pcaEstimator_le hd δhat θ (gaussianMarkovSample θ sz)
  have h2 := abs_norm_pcaEstimator_mismatched_sub_le (δ := δ) hk hd hδhat0 hδhat1 hkδhat hθ
    (gaussianMarkovSample θ sz)
  have hev := abs_maxEigenval_empBlockCov_sub_le_of_empiricalGoodEvent hd hn θ hsz
  have hvec := signLoss_maxEigenvec_empBlockCov_le_of_empiricalGoodEvent hk hd hn hδ0 hδ1 hkδ hθ hsz
  have hnorm_b : |‖pcaEstimator k ℓ δhat (gaussianMarkovSample θ sz)‖ - ‖θ‖| ≤
      2 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ +
        2 * |gainSecondMoment k δ - gainSecondMoment k δhat| * ‖θ‖ :=
    h2.trans (add_le_add_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hev zero_le_two) hθ_pos.le) _)
  have hdir_b : ‖θ‖ * signLoss (maxEigenvec (empBlockCov k ℓ (gaussianMarkovSample θ sz)))
        (‖θ‖⁻¹ • θ) ≤
      8 * (7 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖) / ‖θ‖ := by
    refine (mul_le_mul_of_nonneg_left hvec hθ_pos.le).trans_eq ?_
    field_simp [hθ_pos.ne']
  exact (h1.trans (add_le_add hnorm_b hdir_b)).trans_eq (by ring)

/-- General-`k` expectation `signLoss` bound for `pcaEstimator k ℓ δ` when `8 * δ * k ≤ 1` and
`θ ≠ 0`: `E[signLoss (pcaEstimator k ℓ δ X) θ] ≤ 10 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖` (Eq. (49)). -/
theorem integral_signLoss_pcaEstimator_le_ten_psiRate {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hkδ : 8 * δ * (k : ℝ) ≤ 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) :
    ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      10 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  let μ := gaussianMarkovMeasure (k * ℓ) d δ θ
  have hm_ev : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) :=
    continuous_abs.measurable.comp
      ((measurable_maxEigenval.comp measurable_empBlockCov).sub measurable_const)
  have hint_ev : Integrable (fun x ↦
      |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) μ := by
    change Integrable _ (gaussianMarkovMeasure (k * ℓ) d δ θ)
    rw [gaussianMarkovMeasure_def,
      integrable_map_measure hm_ev.aestronglyMeasurable
        (measurable_gaussianMarkovSample θ).aemeasurable]
    refine Integrable.mono' (integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := ℓ) hk δ θ)
      (hm_ev.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
      (ae_of_all _ fun sz ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (abs_nonneg _), ← maxEigenval_popBlockCov hd k δ θ]
    exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
      (isHermitian_popBlockCov k δ θ)
  have hm_vec : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
      signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ)) := by
    simp only [signLoss_def]
    have h1 : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
        maxEigenvec (empBlockCov k ℓ x)) :=
      measurable_maxEigenvec.comp measurable_empBlockCov
    exact (measurable_norm.comp (h1.sub measurable_const)).min
      (measurable_norm.comp (h1.add measurable_const))
  have hint_vec : Integrable (fun x ↦
      signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ)) μ := by
    refine Integrable.mono' (integrable_const (2 : ℝ)) hm_vec.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (signLoss_nonneg _ _)]
    have hv1 : ‖maxEigenvec (empBlockCov k ℓ x)‖ = 1 :=
      norm_maxEigenvec hd (isHermitian_empBlockCov k ℓ x)
    have hθu : ‖‖θ‖⁻¹ • θ‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hθ_pos.le, inv_mul_cancel₀ hθ_pos.ne']
    exact (signLoss_le_add_norm _ _).trans (by rw [hv1, hθu]; norm_num)
  have hpt : ∀ x, signLoss (pcaEstimator k ℓ δ x) θ ≤
      (2 / ‖θ‖) * |maxEigenval (empBlockCov k ℓ x) -
          (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
        ‖θ‖ * signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ) := fun x ↦ by
    have h1 := signLoss_pcaEstimator_le hd δ θ x
    have h2 := abs_norm_pcaEstimator_sub_le hk hd hδ0 hδ1 hkδ hθ x
    have hring : 2 * |maxEigenval (empBlockCov k ℓ x) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| / ‖θ‖ =
        (2 / ‖θ‖) * |maxEigenval (empBlockCov k ℓ x) -
          (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| := by ring
    linarith
  have hmono : ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂μ ≤
      ∫ x, ((2 / ‖θ‖) * |maxEigenval (empBlockCov k ℓ x) -
          (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
        ‖θ‖ * signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ)) ∂μ :=
    integral_mono (integrable_signLoss_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ θ)
      ((hint_ev.const_mul (2 / ‖θ‖)).add (hint_vec.const_mul ‖θ‖)) hpt
  have hadd_eq : ∫ x, ((2 / ‖θ‖) * |maxEigenval (empBlockCov k ℓ x) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| +
      ‖θ‖ * signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ)) ∂μ =
      (2 / ‖θ‖) * ∫ x, |maxEigenval (empBlockCov k ℓ x) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ∂μ +
      ‖θ‖ * ∫ x, signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ) ∂μ := by
    rw [integral_add (hint_ev.const_mul _) (hint_vec.const_mul _),
      integral_const_mul, integral_const_mul]
  have hmono' : ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂μ ≤
      (2 / ‖θ‖) * ∫ x, |maxEigenval (empBlockCov k ℓ x) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| ∂μ +
      ‖θ‖ * ∫ x, signLoss (maxEigenvec (empBlockCov k ℓ x)) (‖θ‖⁻¹ • θ) ∂μ :=
    hmono.trans_eq hadd_eq
  have h1 := mul_le_mul_of_nonneg_left
    (integral_abs_maxEigenval_empBlockCov_sub_le hk hℓ hd hδ0 hδ1 θ)
    (by positivity : 0 ≤ 2 / ‖θ‖)
  have h2 := mul_le_mul_of_nonneg_left
    (integral_signLoss_maxEigenvec_empBlockCov_le hk hℓ hd hδ0 hδ1 hkδ hθ) hθ_pos.le
  have hcomb : (2 / ‖θ‖) * psiRate d k ℓ δ ‖θ‖ +
      ‖θ‖ * (8 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ ^ 2) = 10 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ := by
    field_simp [hθ_pos.ne']; ring
  exact hmono'.trans ((add_le_add h1 h2).trans_eq hcomb)

/-- Algebraic expansion of `10 * psiRate d k ℓ δ t / t` when `8 * δ * k = 1`:
`10 * psiRate / t ≤ (5 / 2) * √(1 / (δ * n)) * t + 390 * (...)`. -/
private lemma ten_psiRate_div_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {δ t : ℝ}
    (hδ_pos : 0 < δ) (hkδ_eq : 8 * δ * (k : ℝ) = 1) (ht : 0 < t) :
    10 * psiRate d k ℓ δ t / t ≤
      (5 / 2) * Real.sqrt (1 / (δ * ((k : ℝ) * ℓ))) * t +
        390 * (Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) +
          (1 / t) * Real.sqrt (δ * (d : ℝ) / ((k : ℝ) * ℓ)) +
          (1 / t) * ((d : ℝ) / ((k : ℝ) * ℓ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : (0 : ℝ) < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  set n : ℝ := (k : ℝ) * ℓ
  have hk_val : (k : ℝ) = 1 / (8 * δ) := by
    have h8δ : 8 * δ ≠ 0 := by positivity
    field_simp [h8δ]; linarith
  have h1 : Real.sqrt (δ * (k : ℝ) ^ 2 / n) = (1 / 8) * Real.sqrt (1 / (δ * n)) := by
    rw [hk_val]
    have hinner : δ * (1 / (8 * δ)) ^ 2 / n = (1 / 64) * (1 / (δ * n)) := by
      field_simp [hδ_pos.ne', hn_pos.ne']; ring
    rw [hinner, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 64),
      show Real.sqrt (1 / 64 : ℝ) = 1 / 8 by
        rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h3 : Real.sqrt ((d : ℝ) / (n * (k : ℝ))) ≤ 3 * Real.sqrt (δ * (d : ℝ) / n) := by
    have hinner : (d : ℝ) / (n * (k : ℝ)) = 8 * (δ * (d : ℝ) / n) := by
      rw [hk_val]; field_simp [hδ_pos.ne', hn_pos.ne']
    rw [hinner, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hs8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right hs8 (Real.sqrt_nonneg _)
  rw [psiRate_def]
  change 10 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * t ^ 2 +
      2 * Real.sqrt ((d : ℝ) / n) * t +
      13 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) + 10 * (d : ℝ) / n) / t ≤ _
  rw [h1]
  have hexp : 10 * (2 * ((1 / 8) * Real.sqrt (1 / (δ * n))) * t ^ 2 +
      2 * Real.sqrt ((d : ℝ) / n) * t +
      13 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) + 10 * (d : ℝ) / n) / t =
      (5 / 2) * Real.sqrt (1 / (δ * n)) * t + 20 * Real.sqrt ((d : ℝ) / n) +
        130 * (1 / t) * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) +
        100 * (1 / t) * ((d : ℝ) / n) := by
    field_simp [ht.ne', hn_pos.ne']; ring
  rw [hexp]
  have hterm3 : 130 * (1 / t) * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) ≤
      390 * ((1 / t) * Real.sqrt (δ * (d : ℝ) / n)) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 130 * (1 / t))
    linarith
  have hnon1 : 0 ≤ Real.sqrt ((d : ℝ) / n) := Real.sqrt_nonneg _
  have hnon3 : 0 ≤ (1 / t) * ((d : ℝ) / n) := by positivity
  linarith

/-- Theorem 1 (`\ref{thm: mean estimation known delta upper bound}`), exact unconditional
expectation bound for `pcaEstimator` with `8 * δ * k = 1` across **all** `θ ∈ ℝ^d`:
includes the exact `(5 / 2) * √(1 / (δ * n)) * ‖θ‖` random-gain fluctuation term when
`‖θ‖ > β(n, d, δ)` (which is absorbed into `√(d / n)` whenever `‖θ‖ ≤ √(δ * d)`). -/
theorem thm1_pcaEstimator_expectation_general_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ_eq : 8 * δ * (k : ℝ) = 1) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      390 * thm1Rate (k * ℓ) d δ ‖θ‖ +
        if ‖θ‖ ≤ betaRate (k * ℓ) d δ then 0
        else (5 / 2) * Real.sqrt (1 / (δ * ((k : ℝ) * ℓ))) * ‖θ‖ := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
  by_cases hlow : ‖θ‖ ≤ betaRate (k * ℓ) d δ
  · rw [thm1Rate_def, ite_eq_left hlow, ite_eq_left hlow, add_zero]
    have hn_int := integrable_norm_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ_eq.le θ
    have htri : ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
        ∫ x, (‖pcaEstimator k ℓ δ x‖ + ‖θ‖) ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) :=
      integral_mono (integrable_signLoss_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ_eq.le θ)
        (hn_int.add (integrable_const ‖θ‖))
        (fun x ↦ signLoss_le_add_norm (pcaEstimator k ℓ δ x) θ)
    have hadd : ∫ x, (‖pcaEstimator k ℓ δ x‖ + ‖θ‖) ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) =
        (∫ x, ‖pcaEstimator k ℓ δ x‖ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ)) + ‖θ‖ := by
      rw [integral_add hn_int (integrable_const ‖θ‖), integral_const, probReal_univ, one_smul]
    have htri' : ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
        (∫ x, ‖pcaEstimator k ℓ δ x‖ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ)) + ‖θ‖ :=
      htri.trans_eq hadd
    have hlem9 := lem9_pcaEstimator_expectation_le hk hℓ hd hδ_low hδ1 hkδ_eq hlow
    have hβ0 : 0 ≤ betaRate (k * ℓ) d δ := betaRate_nonneg _ _ _
    linarith
  · rw [thm1Rate_def, ite_eq_right hlow, ite_eq_right hlow]
    have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (betaRate_nonneg _ _ _) (not_le.mp hlow)
    have hθ_ne : θ ≠ 0 := norm_pos_iff.mp hθ_pos
    have h1 := integral_signLoss_pcaEstimator_le_ten_psiRate hk hℓ hd hδ0 hδ1 hkδ_eq.le hθ_ne
    have h2 := ten_psiRate_div_le (d := d) hk hℓ hδ_pos hkδ_eq hθ_pos
    push_cast
    linarith

/-- Theorem 1 (`\ref{thm: mean estimation known delta upper bound}`), sharp expectation bound for
`pcaEstimator` in the bounded-signal regime `‖θ‖ ≤ √(δ * d)` (which covers the full low-separation
regime `‖θ‖ ≤ √δ` whenever `1 ≤ d`): `E[signLoss (pcaEstimator k ℓ δ X) θ] ≤ 393 * thm1Rate`. -/
theorem thm1_pcaEstimator_expectation_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1) (hkδ_eq : 8 * δ * (k : ℝ) = 1)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ_le : ‖θ‖ ≤ Real.sqrt (δ * (d : ℝ))) :
    ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      393 * thm1Rate (k * ℓ) d δ ‖θ‖ := by
  have hgen := thm1_pcaEstimator_expectation_general_le hk hℓ hd hδ_low hδ1 hkδ_eq θ
  by_cases hlow : ‖θ‖ ≤ betaRate (k * ℓ) d δ
  · rw [ite_eq_left hlow, add_zero] at hgen
    have hr0 : 0 ≤ thm1Rate (k * ℓ) d δ ‖θ‖ := thm1Rate_nonneg (norm_nonneg θ)
    linarith
  · rw [ite_eq_right hlow] at hgen
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hn_pos : (0 : ℝ) < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
    have habsorb : Real.sqrt (1 / (δ * ((k : ℝ) * ℓ))) * ‖θ‖ ≤
        Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) := by
      refine (mul_le_mul_of_nonneg_left hθ_le (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hδ_pos.ne', hn_pos.ne']
    have hr_ge : Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) ≤ thm1Rate (k * ℓ) d δ ‖θ‖ := by
      rw [thm1Rate_def, ite_eq_right hlow]
      have h1 : 0 ≤ (1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / ((k : ℝ) * ℓ)) := by positivity
      have h2 : 0 ≤ (1 / ‖θ‖) * ((d : ℝ) / ((k : ℝ) * ℓ)) := by positivity
      push_cast; linarith
    have hr0 : 0 ≤ thm1Rate (k * ℓ) d δ ‖θ‖ := thm1Rate_nonneg (norm_nonneg θ)
    linarith

/-- Theorem 1 (`\ref{thm: mean estimation known delta upper bound}`), high-probability bound for
`pcaEstimator` (`1 - 5 / n`) in the regime `‖θ‖ ≤ √(δ * d)`:
`signLoss (pcaEstimator k ℓ δ X) θ ≤ 2751 * log n * thm1Rate n d δ ‖θ‖`. -/
theorem thm1_pcaEstimator_highProb_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hn : 3 ≤ k * ℓ) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1)
    (hkδ_eq : 8 * δ * (k : ℝ) = 1) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ_le : ‖θ‖ ≤ Real.sqrt (δ * (d : ℝ))) :
    1 - 5 / ((k : ℝ) * ℓ) ≤
      (gaussianMarkovMeasure (k * ℓ) d δ θ).real
        {X | signLoss (pcaEstimator k ℓ δ X) θ ≤
          2751 * Real.log ((k : ℝ) * ℓ) * thm1Rate (k * ℓ) d δ ‖θ‖} := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
  have hL1 : 1 ≤ Real.log ((k : ℝ) * ℓ) := by exact_mod_cast one_le_log_of_three_le hn
  have hmeas_set : MeasurableSet {X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) |
      signLoss (pcaEstimator k ℓ δ X) θ ≤
        2751 * Real.log ((k : ℝ) * ℓ) * thm1Rate (k * ℓ) d δ ‖θ‖} := by
    have hm : Measurable (fun X : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
        signLoss (pcaEstimator k ℓ δ X) θ) := by
      simp only [signLoss_def]
      exact (measurable_norm.comp ((measurable_pcaEstimator δ).sub measurable_const)).min
        (measurable_norm.comp ((measurable_pcaEstimator δ).add measurable_const))
    exact measurableSet_le hm measurable_const
  rw [gaussianMarkovMeasure_def,
    map_measureReal_apply (measurable_gaussianMarkovSample θ) hmeas_set]
  refine (one_sub_div_le_measureReal_empiricalGoodEvent hk hℓ hd hn hδ_low hδ1).trans
    (measureReal_mono fun sz hsz ↦ ?_)
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  by_cases hlow : ‖θ‖ ≤ betaRate (k * ℓ) d δ
  · rw [thm1Rate_def, ite_eq_left hlow]
    have hlem9 := lem9_pcaEstimator_empiricalGoodEvent_le hk hℓ hd hn hδ_low hδ1 hkδ_eq hlow hsz
    have htri := signLoss_le_add_norm (pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)) θ
    have hβ0 : 0 ≤ betaRate (k * ℓ) d δ := betaRate_nonneg _ _ _
    nlinarith
  · have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (betaRate_nonneg _ _ _) (not_le.mp hlow)
    have hθ_ne : θ ≠ 0 := norm_pos_iff.mp hθ_pos
    have hdet := signLoss_pcaEstimator_le_of_empiricalGoodEvent hk hd hn hδ0 hδ1 hkδ_eq.le hθ_ne hsz
    have hten := ten_psiRate_div_le (d := d) hk hℓ hδ_pos hkδ_eq hθ_pos
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have hn_pos : (0 : ℝ) < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
    have habsorb : Real.sqrt (1 / (δ * ((k : ℝ) * ℓ))) * ‖θ‖ ≤
        Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) := by
      refine (mul_le_mul_of_nonneg_left hθ_le (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hδ_pos.ne', hn_pos.ne']
    have hstep : 10 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ ≤ 393 * thm1Rate (k * ℓ) d δ ‖θ‖ := by
      rw [thm1Rate_def, ite_eq_right hlow]
      have h1 : 0 ≤ (1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / ((k : ℝ) * ℓ)) := by positivity
      have h2 : 0 ≤ (1 / ‖θ‖) * ((d : ℝ) / ((k : ℝ) * ℓ)) := by positivity
      have h3 : 0 ≤ Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) := Real.sqrt_nonneg _
      push_cast; linarith
    have heq : 70 * Real.log ((k : ℝ) * ℓ) * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ =
        7 * Real.log ((k : ℝ) * ℓ) * (10 * psiRate d k ℓ δ ‖θ‖ / ‖θ‖) := by ring
    rw [heq] at hdet
    exact hdet.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))

/-- **ERRATA Item 3 counterexample**: for `pcaEstimator` with block length `k = 2` and flip
probability `δ = 1 / 16` (satisfying `k = 1 / (8 * δ)` and `1 / n ≤ δ`), the unbounded-`‖θ‖`
bound of Theorem 1 fails for every universal constant `C > 0`: at `d = 1`, `ℓ = 16`, `k = 2`
(`n = 32`), the all-flips sign pattern occurs with positive probability `(1 / 16) ^ 32`, on which
every block gain `blockSignGain 2 16 s i` vanishes identically, so `‖pcaEstimator‖ = O(1)` while
`‖θ‖` can be chosen arbitrarily large. Hence `E[signLoss (pcaEstimator 2 16 (1/16) X) θ]` grows
linearly in `‖θ‖` whereas `thm1Rate 32 1 (1/16) ‖θ‖` remains bounded by `2`. -/
theorem not_thm1_pcaEstimator_unbounded_norm :
    ∀ C : ℝ, ∃ (d k ℓ : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      0 < k ∧ 0 < ℓ ∧ 1 ≤ d ∧ d ≤ k * ℓ ∧
      1 / ((k : ℝ) * ℓ) ≤ δ ∧ δ ≤ 1 / 2 ∧ 8 * δ * (k : ℝ) = 1 ∧
      C * thm1Rate (k * ℓ) d δ ‖θ‖ <
        ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) := by
  intro C
  let k : ℕ := 2
  let ℓ : ℕ := 16
  let d : ℕ := 1
  let δ : ℝ := 1 / 16
  have hk : 0 < k := by decide
  have hℓ : 0 < ℓ := by decide
  have hd : 1 ≤ d := by decide
  have hδ0 : 0 ≤ δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  have hkδ : 8 * δ * (k : ℝ) = 1 := by norm_num [δ, k]
  let sAlt : Fin (k * ℓ + 1) → Bool := fun j ↦ decide (j.val % 2 = 0)
  have hgain_zero : ∀ i : Fin ℓ, blockSignGain k ℓ sAlt i = 0 := by
    intro i
    rw [blockSignGain_def]
    have hsum : ∑ j : Fin 2, signVal (sAlt (blockIndex (k := 2) (ℓ := 16) i j).succ) = 0 := by
      rw [Fin.sum_univ_two]
      have h0 : sAlt (blockIndex (k := 2) (ℓ := 16) i 0).succ = false := by
        simp only [sAlt, blockIndex_def, Fin.val_succ, Fin.val_zero, add_zero,
          decide_eq_false_iff_not]
        omega
      have h1 : sAlt (blockIndex (k := 2) (ℓ := 16) i 1).succ = true := by
        simp only [sAlt, blockIndex_def, Fin.val_succ, Fin.val_one, decide_eq_true_eq]
        omega
      rw [h0, h1, signVal_false, signVal_true]; ring
    change ((2 : ℝ)⁻¹) * ∑ j : Fin 2, signVal (sAlt (blockIndex (k := 2) (ℓ := 16) i j).succ) = 0
    rw [hsum, mul_zero]
  have hsAlt_prob : (0 : ℝ) < (markovSignMeasure (k * ℓ) δ).real {sAlt} := by
    rw [markovSignMeasure_real_singleton hδ0 hδ1 sAlt]
    have hprod_pos : 0 < ∏ j : Fin (k * ℓ),
        if sAlt j.succ = sAlt j.castSucc then 1 - δ else δ := by
      refine Finset.prod_pos fun j _ ↦ ?_
      split_ifs <;> norm_num [δ]
    positivity
  set p : ℝ := (markovSignMeasure (k * ℓ) δ).real {sAlt}
  have hp_pos : 0 < p := hsAlt_prob
  have hM_int : Integrable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1) ↦
      ‖pcaEstimator k ℓ δ z‖) (stdGaussianNoiseMeasure (k * ℓ) 1) := by
    have h0 := integrable_norm_pcaEstimator (d := 1) (k := k) (ℓ := ℓ) hk hd hδ0 hδ1 hkδ.le 0
    have hm_n : Measurable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1) ↦
        ‖pcaEstimator k ℓ δ z‖) := measurable_norm.comp (measurable_pcaEstimator δ)
    rw [gaussianMarkovMeasure_def] at h0
    have h0' := (integrable_map_measure hm_n.aestronglyMeasurable
      (measurable_gaussianMarkovSample 0).aemeasurable).mp h0
    rw [gaussianMarkovJointMeasure_def] at h0'
    have heq : (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1) ↦ ‖pcaEstimator k ℓ δ x‖) ∘
        gaussianMarkovSample 0 = fun sz ↦ ‖pcaEstimator k ℓ δ sz.2‖ := by
      ext ⟨s, z⟩; dsimp only [Function.comp_apply]
      congr 2; ext j; simp [gaussianMarkovSample_apply]
    rw [heq] at h0'
    have hae := ((integrable_prod_iff
      (hm_n.comp measurable_snd).aestronglyMeasurable).mp h0').1
    by_contra hnot
    have hsub : Set.univ ⊆ {s : Fin (k * ℓ + 1) → Bool |
        ¬Integrable (fun z ↦ ‖pcaEstimator k ℓ δ z‖) (stdGaussianNoiseMeasure (k * ℓ) 1)} :=
      fun _ _ ↦ hnot
    have hm1 : (markovSignMeasure (k * ℓ) δ) Set.univ = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    simp at hm1
  set M : ℝ := ∫ z, ‖pcaEstimator k ℓ δ z‖ ∂(stdGaussianNoiseMeasure (k * ℓ) 1)
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  set R : ℝ := max 2 (M + (2 * max C 0 + 1) / p + 1)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  let θ : EuclideanSpace ℝ (Fin 1) := R • EuclideanSpace.single 0 1
  have hθ_norm : ‖θ‖ = R := by
    rw [norm_smul, show ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp,
      mul_one, Real.norm_of_nonneg hR_pos.le]
  have hβ_le1 : betaRate (k * ℓ) d δ ≤ 1 := by
    rw [betaRate_def]
    refine max_le (Real.sqrt_le_one.mpr (by norm_num [k, ℓ, d])) ?_
    exact Real.rpow_le_one (by norm_num [k, ℓ, d, δ]) (by norm_num [k, ℓ, d, δ]) (by norm_num)
  have hrate_le2 : thm1Rate (k * ℓ) d δ ‖θ‖ ≤ 2 := by
    rw [thm1Rate_def, ite_eq_right (by linarith)]
    have h1 : Real.sqrt ((d : ℝ) / ((k * ℓ : ℕ) : ℝ)) ≤ 1 :=
      Real.sqrt_le_one.mpr (by norm_num [k, ℓ, d])
    have h2 : Real.sqrt (δ * (d : ℝ) / ((k * ℓ : ℕ) : ℝ)) ≤ 1 :=
      Real.sqrt_le_one.mpr (by norm_num [k, ℓ, d, δ])
    have h3 : (d : ℝ) / ((k * ℓ : ℕ) : ℝ) ≤ 1 := by norm_num [k, ℓ, d]
    have hinv : 1 / ‖θ‖ ≤ 1 / 2 := by
      rw [hθ_norm]; exact one_div_le_one_div_of_le (by norm_num) hR_ge2
    have h2' : (1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / ((k * ℓ : ℕ) : ℝ)) ≤ 1 / 2 := by
      nlinarith [Real.sqrt_nonneg (δ * (d : ℝ) / ((k * ℓ : ℕ) : ℝ))]
    have h3' : (1 / ‖θ‖) * ((d : ℝ) / ((k * ℓ : ℕ) : ℝ)) ≤ 1 / 2 := by nlinarith
    linarith
  have hC_bound : C * thm1Rate (k * ℓ) d δ ‖θ‖ ≤ 2 * max C 0 := by
    have h0 : 0 ≤ thm1Rate (k * ℓ) d δ ‖θ‖ := thm1Rate_nonneg (norm_nonneg θ)
    nlinarith [le_max_left C 0, le_max_right C 0]
  have hE_lower : p * (R - M) ≤
      ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) := by
    have hm_loss : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1) ↦
        signLoss (pcaEstimator k ℓ δ x) θ) := by
      simp only [signLoss_def]
      exact (measurable_norm.comp ((measurable_pcaEstimator δ).sub measurable_const)).min
        (measurable_norm.comp ((measurable_pcaEstimator δ).add measurable_const))
    have hint_loss := integrable_signLoss_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ.le θ
    rw [gaussianMarkovMeasure_def] at hint_loss ⊢
    rw [integral_map (measurable_gaussianMarkovSample θ).aemeasurable hm_loss.aestronglyMeasurable]
    have hint_loss' := (integrable_map_measure hm_loss.aestronglyMeasurable
      (measurable_gaussianMarkovSample θ).aemeasurable).mp hint_loss
    have hset_le : ∫ sz in ({sAlt} : Set (Fin (k * ℓ + 1) → Bool)) ×ˢ Set.univ,
          signLoss (pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)) θ
          ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) ≤
        ∫ sz, signLoss (pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)) θ
          ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) :=
      setIntegral_le_integral hint_loss' (ae_of_all _ fun _ ↦ signLoss_nonneg _ _)
    have hblock_eq : ∀ z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1),
        empBlockCov k ℓ (gaussianMarkovSample θ (sAlt, z)) = empBlockCov k ℓ z := fun z ↦ by
      rw [empBlockCov_def, empBlockCov_def]
      refine congrArg ((ℓ : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have havg : blockSampleAvg k ℓ (gaussianMarkovSample θ (sAlt, z)) i =
          blockSampleAvg k ℓ z i := by
        rw [blockSampleAvg_gaussianMarkovSample, hgain_zero i, zero_smul, zero_add]
        rfl
      rw [havg]
    have hpca_eq : ∀ z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1),
        pcaEstimator k ℓ δ (gaussianMarkovSample θ (sAlt, z)) = pcaEstimator k ℓ δ z := fun z ↦ by
      rw [pcaEstimator_def, pcaEstimator_def, hblock_eq z]
    have hfiber_lb : p * (R - M) ≤
        ∫ sz in ({sAlt} : Set (Fin (k * ℓ + 1) → Bool)) ×ˢ Set.univ,
          signLoss (pcaEstimator k ℓ δ (gaussianMarkovSample θ sz)) θ
          ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) := by
      have hdom : Integrable (fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin 1) ↦
          R - ‖pcaEstimator k ℓ δ z‖) (stdGaussianNoiseMeasure (k * ℓ) 1) :=
        (integrable_const R).sub hM_int
      have hind_eq : ∫ sz in ({sAlt} : Set (Fin (k * ℓ + 1) → Bool)) ×ˢ Set.univ,
            (R - ‖pcaEstimator k ℓ δ sz.2‖) ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) =
          p * (R - M) := by
        have hmul_prod := (setIntegral_prod_mul (μ := markovSignMeasure (k * ℓ) δ)
          (ν := stdGaussianNoiseMeasure (k * ℓ) 1)
          (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ R - ‖pcaEstimator k ℓ δ z‖)
          ({sAlt} : Set (Fin (k * ℓ + 1) → Bool)) Set.univ).symm
        simp only [one_mul] at hmul_prod
        rw [gaussianMarkovJointMeasure_def]
        dsimp only [d]
        rw [← hmul_prod, setIntegral_const, smul_eq_mul, mul_one, setIntegral_univ,
          integral_sub (integrable_const R) hM_int, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
      rw [← hind_eq]
      refine setIntegral_mono_on (hdom.comp_snd (markovSignMeasure (k * ℓ) δ)).integrableOn
        hint_loss'.integrableOn (.prod .of_discrete MeasurableSet.univ) ?_
      rintro ⟨s, z⟩ ⟨hs, _⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [hpca_eq z]
      have habs := abs_norm_sub_le_signLoss (pcaEstimator k ℓ δ z) θ
      have hle : ‖θ‖ - ‖pcaEstimator k ℓ δ z‖ ≤ |‖pcaEstimator k ℓ δ z‖ - ‖θ‖| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith [hθ_norm]
    exact hfiber_lb.trans hset_le
  have hgt : 2 * max C 0 < p * (R - M) := by
    have hR_big : M + (2 * max C 0 + 1) / p + 1 ≤ R := le_max_right _ _
    have hdiff : (2 * max C 0 + 1) / p < R - M := by linarith
    have hmul := mul_lt_mul_of_pos_left hdiff hp_pos
    rw [mul_div_cancel₀ _ hp_pos.ne'] at hmul
    linarith
  exact ⟨d, k, ℓ, δ, θ, hk, hℓ, hd, by decide, by norm_num [k, ℓ, δ], by norm_num [δ], hkδ,
    hC_bound.trans_lt (hgt.trans_le hE_lower)⟩

/-- Exact `k = 1` second moment `gainSecondMoment 1 δ = 1` for every `δ ∈ [0, 1]`. -/
lemma gainSecondMoment_one (δ : ℝ) : gainSecondMoment 1 δ = 1 := by
  rw [gainSecondMoment_def]
  have h1 : ∀ s : Fin 2 → Bool,
      (((1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 1, signVal (s j.succ)) ^ 2 = 1 := fun _ ↦ by simp
  simp_rw [h1]
  simp

/-- Deterministic `k = 1` operator-norm bound on `empiricalGoodEvent`: because
`blockSignGain 1 n s i ^ 2 = 1` identically and `gainSecondMoment 1 δ = 1`, the random-gain
deviation vanishes identically and
`‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖` has **no** `‖θ‖^2` term
(used in Step A of Algorithm 1). -/
theorem opNorm_empBlockCov_one_sub_le_of_empiricalGoodEvent {d n : ℕ} (hn : 3 ≤ 1 * n)
    (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    {sz : (Fin (1 * n + 1) → Bool) × (Fin (1 * n) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d 1 n δ) :
    ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ ≤
      14 * Real.log (n : ℝ) * Real.sqrt ((d : ℝ) / n) * ‖θ‖ +
        8 * Real.log (n : ℝ) * Real.sqrt ((d : ℝ) / n) +
        13 * Real.log (n : ℝ) * (d : ℝ) / n := by
  have hn_pos : 0 < n := by omega
  obtain ⟨⟨_, hc⟩, hnoise⟩ := hsz
  rw [empiricalCrossEvent_def, Set.mem_ofPred_eq] at hc
  rw [empiricalNoiseEvent_def, Set.mem_ofPred_eq] at hnoise
  simp only [Nat.cast_one, one_mul] at hc hnoise
  have h0 := l2_opNorm_empBlockCov_sub_popBlockCov_le 1 n δ θ sz
  have hgain1 : ((n : ℝ)⁻¹) * ∑ i : Fin n, (blockSignGain 1 n sz.1 i) ^ 2 = 1 := by
    have hsq1 : ∀ i : Fin n, (blockSignGain 1 n sz.1 i) ^ 2 = 1 := fun i ↦ by
      rw [blockSignGain_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, signVal_sq]
    simp_rw [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')
  rw [hgain1, gainSecondMoment_one δ, sub_self, abs_zero, zero_mul, zero_add] at h0
  simp only [Nat.cast_one] at h0
  have hc2 : 2 * ‖((n : ℝ)⁻¹) • ∑ i : Fin n, blockSignGain 1 n sz.1 i • blockNoiseAvg 1 n sz.2 i‖ *
      ‖θ‖ ≤ 14 * Real.log (n : ℝ) * Real.sqrt ((d : ℝ) / n) * ‖θ‖ := by
    have hL0 : 0 ≤ Real.log (n : ℝ) * Real.sqrt ((d : ℝ) / n) :=
      mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg θ]
  linarith [h0, hc2, hnoise]

end Theorem1

end Papers.arxiv_2206_02455
