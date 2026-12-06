module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashuai Cao, Tiejun Lv, Wei Ni,
   "Two-Timescale Optimization for Intelligent Reflecting Surface-Assisted MIMO Transmission in
   Fast-Changing Channels", arXiv:2206.07276 (v1), https://arxiv.org/abs/2206.07276. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
public import Papers.arxiv_2206_07276.ChannelModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Complex Wishart Analysis and Inverse First-Moment Approximation for IRS-MIMO

Gaussian column distribution of the effective and equivalent IRS-assisted MIMO channels,
equivalent channel mean and noise covariance matrices, LoS Gram expansion, first-moment matching
between non-central and central complex Wishart laws, and the analytical inverse first-moment
expectation `𝔼[Φ⁻¹]` used in the Lower-Bound-Oriented PSO (LBO-PSO) objective.

## Main declarations

- `equivalentMeanMatrix`: deterministic LoS mean matrix
  `S_{H̲} = √(κ² L_bu) Vᴴ H̄_d + √(κ² L_ur) Vᴴ G Θ H̄_r` of the equivalent channel
  (`TWC_final.tex` Section III-C).
- `effectiveChannel_rician_eq`, `equivalentChannel_rician_eq`: expansion of `Ȟ` and `H̲` into
  deterministic LoS mean and zero-mean NLoS Gaussian components (`TWC_final.tex` Eq. 25).
- `equivalentNoiseCovariance`, `equivalentNoiseCovariance_posSemidef`,
  `equivalentNoiseCovariance_posDef`: column noise covariance
  `M_Φ = κ_⊥² L_bu I_M + κ_⊥² L_ur Vᴴ G Gᴴ V` (`TWC_final.tex` Eq. 28) and its positive
  semidefiniteness and positive definiteness.
- `losGramDD`, `losGramDR`, `losGramRR`, `equivalentMeanGram_eq`,
  `equivalentMeanGram_posSemidef`, `losGramDR_kappa_perp_counterexample`: LoS correlation blocks,
  expansion of `S_{H̲} S_{H̲}ᴴ` (`TWC_final.tex` Eq. 29), and counterexample for the
  `κ κ_⊥` cross-term factor.
- `hasLaw_equivalentChannelCol`: proper complex Gaussian law of each column of `H̲` under
  independent standard proper complex Gaussian NLoS channels and unitary IRS reflection
  (`TWC_final.tex` Eq. 26).
- `hasLaw_equivalentCovMatrix_complexNoncentralWishart`,
  `inverseWishart_expectation_and_strict_bound`, `inverseWishart_eq_degrees_counterexample`,
  `momentMatchedCovMatrix`, `momentMatchedCovMatrix_posDef`, `noncentralWishart_momentMatch`,
  `integral_inv_momentMatchedWishart`, `trace_mul_integral_inv_momentMatchedWishart`:
  non-central complex Wishart law of `Φ = H̲ H̲ᴴ`, Definition 2 (`def:wish`) sharp central-Wishart
  expectation and boundary counterexample at `N_A = M_A`, central Wishart first-moment matching,
  inverse Wishart expectation `𝔼[Φ⁻¹] = (M_Φ + (1 / N_r) S_{H̲} S_{H̲}ᴴ)⁻¹ / (N_r - M)`, and
  trace identity for `Λ⁻¹ 𝔼[Φ⁻¹]` (`TWC_final.tex` Definitions 1–2, Eqs. 27, 30–33).

## Source correspondence

Anchored to `TWC_final.tex` (`arXiv:2206.07276v1`, Section III-C):
- Eqs. (25)–(26): `equivalentMeanMatrix`, `effectiveChannel_rician_eq`,
  `equivalentChannel_rician_eq`, `hasLaw_equivalentChannelCol`.
- Definition 1 (`TWC_final.tex:580-585`) and Eqs. (27)–(29):
  `hasLaw_equivalentCovMatrix_complexNoncentralWishart`, `equivalentNoiseCovariance`,
  `equivalentNoiseCovariance_posSemidef`, `equivalentNoiseCovariance_posDef`, `losGramDD`,
  `losGramDR`, `losGramRR`, `equivalentMeanGram_eq`, `equivalentMeanGram_posSemidef`,
  `losGramDR_kappa_perp_counterexample`.
- Definition 2 (`TWC_final.tex:605-612`) and Eqs. (30)–(33):
  `inverseWishart_expectation_and_strict_bound`, `inverseWishart_eq_degrees_counterexample`,
  `momentMatchedCovMatrix`, `momentMatchedCovMatrix_posDef`, `noncentralWishart_momentMatch`,
  `integral_inv_momentMatchedWishart`, `trace_mul_integral_inv_momentMatchedWishart`.

## Formalization Notes

- In `TWC_final.tex` Section III-C (`TWC_final.tex:601`, Eq. 29), the cross-correlation block
  `\bar{\mathbf{R}}_{\mathrm{dr}}` is written with scalar factor
  `\kappa \kappa_{\perp} \sqrt{L_{\mathrm{bu}} L_{\mathrm{ur}}}`. Expanding
  `\mathbf{S}_{\underline{\mathbf{H}}} \mathbf{S}_{\underline{\mathbf{H}}}^{\mathsf{H}}` from
  `\mathbf{S}_{\underline{\mathbf{H}}} = \sqrt{\kappa^2 L_{\mathrm{bu}}} \mathbf{V}^{\mathsf{H}}
  \bar{\mathbf{H}}_{\mathrm{d}} + \sqrt{\kappa^2 L_{\mathrm{ur}}} \mathbf{V}^{\mathsf{H}}
  \mathbf{G} \mathbf{\Theta} \bar{\mathbf{H}}_{\mathrm{r}}` yields the cross-coefficient
  `\kappa^2 \sqrt{L_{\mathrm{bu}} L_{\mathrm{ur}}}` for `\kappa \ge 0` (independent of
  `\kappa_{\perp}`). `losGramDR` and `equivalentMeanGram_eq` use the exact algebraic coefficient
  `\kappa^2 \sqrt{L_{\mathrm{bu}} L_{\mathrm{ur}}}` (`losGramDR_kappa_perp_counterexample` witnesses
  the discrepancy).
- In `TWC_final.tex` Definition 2 (`TWC_final.tex:605-612`, Eq. 30), the inverse-Wishart
  expectation is stated under `N_A ≥ M_A` and written with non-central Wishart notation alongside
  `𝔼(A) = N_A Σ_A`. For `N_A = M_A` (`inverseWishart_eq_degrees_counterexample`), `W⁻¹` is not
  integrable and the denominator `N_A - M_A` vanishes;
  `inverseWishart_expectation_and_strict_bound`, `integral_inv_momentMatchedWishart`, and
  `trace_mul_integral_inv_momentMatchedWishart` formalize the sharp central complex Wishart result
  under `M_A < N_A` (resp. `M < N_r`).
-/

public section

noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_07276

/-! ### Section 1: Equivalent Channel Decomposition and Mean Matrix -/

section MeanAndDecomposition

/-- Deterministic LoS mean matrix
`S_{H̲} = √(κ² L_bu) · Vᴴ H̄_d + √(κ² L_ur) · Vᴴ G Θ H̄_r ∈ ℂ^{M × N_r}`
of the equivalent end-to-end channel `H̲ = Vᴴ (H_d + G Θ H_r)` (`TWC_final.tex` Section III-C). -/
@[nolint defsWithUnderscore]
def equivalentMeanMatrix {N_t N M N_r : Type*} [Fintype N_t] [Fintype N]
    (kappa L_bu L_ur : ℝ) (V : Matrix N_t M ℂ) (H_d_los : Matrix N_t N_r ℂ)
    (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ) (H_r_los : Matrix N N_r ℂ) :
    Matrix M N_r ℂ :=
  (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) • (Vᴴ * H_d_los) +
    (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) • (Vᴴ * (G * Theta * H_r_los))

lemma equivalentMeanMatrix_def {N_t N M N_r : Type*} [Fintype N_t] [Fintype N]
    (kappa L_bu L_ur : ℝ) (V : Matrix N_t M ℂ) (H_d_los : Matrix N_t N_r ℂ)
    (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ) (H_r_los : Matrix N N_r ℂ) :
    equivalentMeanMatrix kappa L_bu L_ur V H_d_los G Theta H_r_los =
      (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) • (Vᴴ * H_d_los) +
        (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) • (Vᴴ * (G * Theta * H_r_los)) := by
  rfl

private lemma sqrt_mul_eq_sqrt_sq_mul {L kappa : ℝ} (_hL : 0 ≤ L) (hk : 0 ≤ kappa) :
    Real.sqrt L * kappa = Real.sqrt (kappa ^ 2 * L) := by
  rw [mul_comm, Real.sqrt_mul (sq_nonneg kappa), Real.sqrt_sq hk]

private lemma sqrt_mul_sqrt_eq_sqrt_mul_comm {L kp : ℝ} (_hL : 0 ≤ L) (hkp : 0 ≤ kp) :
    Real.sqrt L * Real.sqrt kp = Real.sqrt (kp * L) := by
  rw [mul_comm, ← Real.sqrt_mul hkp]

/-- Expansion of the effective channel `Ȟ = H_d + G Θ H_r` under Rician fading into LoS and NLoS
components (`TWC_final.tex` Eq. 25). -/
theorem effectiveChannel_rician_eq {N_t N N_r : Type*} [Fintype N]
    {L_bu L_ur kappa kappa_perp_sq : ℝ} (hbu : 0 ≤ L_bu) (hur : 0 ≤ L_ur)
    (hk : 0 ≤ kappa) (hkp : kappa_perp_sq = 1 - kappa ^ 2) (hkp_nn : 0 ≤ kappa_perp_sq)
    (H_d_los H_d_nlos : Matrix N_t N_r ℂ) (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ)
    (H_r_los H_r_nlos : Matrix N N_r ℂ) :
    effectiveChannel (ricianChannel L_bu kappa H_d_los H_d_nlos) G Theta
        (ricianChannel L_ur kappa H_r_los H_r_nlos) =
      (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) • H_d_los +
        (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) • (G * Theta * H_r_los) +
        (Real.sqrt (kappa_perp_sq * L_bu) : ℂ) • H_d_nlos +
        (Real.sqrt (kappa_perp_sq * L_ur) : ℂ) • (G * Theta * H_r_nlos) := by
  have h1 : (Real.sqrt L_bu : ℂ) * (kappa : ℂ) = (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) := by
    exact_mod_cast sqrt_mul_eq_sqrt_sq_mul hbu hk
  have h2 : (Real.sqrt L_ur : ℂ) * (kappa : ℂ) = (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) := by
    exact_mod_cast sqrt_mul_eq_sqrt_sq_mul hur hk
  have h3 : (Real.sqrt L_bu : ℂ) * (Real.sqrt (1 - kappa ^ 2) : ℂ) =
      (Real.sqrt (kappa_perp_sq * L_bu) : ℂ) := by
    rw [← hkp]
    exact_mod_cast sqrt_mul_sqrt_eq_sqrt_mul_comm hbu hkp_nn
  have h4 : (Real.sqrt L_ur : ℂ) * (Real.sqrt (1 - kappa ^ 2) : ℂ) =
      (Real.sqrt (kappa_perp_sq * L_ur) : ℂ) := by
    rw [← hkp]
    exact_mod_cast sqrt_mul_sqrt_eq_sqrt_mul_comm hur hkp_nn
  simp only [effectiveChannel_def, ricianChannel_def, smul_add, smul_smul, h1, h2, h3, h4,
    Matrix.mul_add, Matrix.mul_smul]
  abel

/-- Decomposition of the equivalent end-to-end channel `H̲ = Vᴴ Ȟ` into its deterministic LoS
mean `S_{H̲}` and zero-mean NLoS perturbation (`TWC_final.tex` Eq. 25, Section III-C). -/
theorem equivalentChannel_rician_eq {N_t N M N_r : Type*} [Fintype N_t] [Fintype N]
    {L_bu L_ur kappa kappa_perp_sq : ℝ} (hbu : 0 ≤ L_bu) (hur : 0 ≤ L_ur)
    (hk : 0 ≤ kappa) (hkp : kappa_perp_sq = 1 - kappa ^ 2) (hkp_nn : 0 ≤ kappa_perp_sq)
    (V : Matrix N_t M ℂ) (H_d_los H_d_nlos : Matrix N_t N_r ℂ)
    (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ) (H_r_los H_r_nlos : Matrix N N_r ℂ) :
    equivalentChannel V
        (effectiveChannel (ricianChannel L_bu kappa H_d_los H_d_nlos) G Theta
          (ricianChannel L_ur kappa H_r_los H_r_nlos)) =
      equivalentMeanMatrix kappa L_bu L_ur V H_d_los G Theta H_r_los +
        Vᴴ * ((Real.sqrt (kappa_perp_sq * L_bu) : ℂ) • H_d_nlos +
          (Real.sqrt (kappa_perp_sq * L_ur) : ℂ) • (G * Theta * H_r_nlos)) := by
  rw [equivalentChannel_def,
    effectiveChannel_rician_eq hbu hur hk hkp hkp_nn H_d_los H_d_nlos G Theta H_r_los H_r_nlos,
    equivalentMeanMatrix_def]
  simp only [Matrix.mul_add, Matrix.mul_smul]
  abel

end MeanAndDecomposition

/-! ### Section 2: Equivalent Noise Covariance and LoS Gram Expansion -/

section CovarianceAndGram

/-- Column noise covariance matrix
`M_Φ = κ_⊥² L_bu I_M + κ_⊥² L_ur Vᴴ G Gᴴ V ∈ ℂ^{M × M}` of the equivalent channel
(`TWC_final.tex` Eq. 28). -/
@[nolint defsWithUnderscore]
def equivalentNoiseCovariance {N_t N : ℕ} (M : ℕ) (kappa_perp_sq L_bu L_ur : ℝ)
    (V : Matrix (Fin N_t) (Fin M) ℂ) (G : Matrix (Fin N_t) (Fin N) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ((kappa_perp_sq * L_bu : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
    ((kappa_perp_sq * L_ur : ℝ) : ℂ) • (Vᴴ * (G * Gᴴ) * V)

lemma equivalentNoiseCovariance_def {N_t N : ℕ} (M : ℕ) (kappa_perp_sq L_bu L_ur : ℝ)
    (V : Matrix (Fin N_t) (Fin M) ℂ) (G : Matrix (Fin N_t) (Fin N) ℂ) :
    equivalentNoiseCovariance M kappa_perp_sq L_bu L_ur V G =
      ((kappa_perp_sq * L_bu : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) +
        ((kappa_perp_sq * L_ur : ℝ) : ℂ) • (Vᴴ * (G * Gᴴ) * V) := by
  rfl

private lemma real_smul_posSemidef {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  have h : (c : ℂ) • A = c • A := by
    ext i j
    simp [Complex.real_smul]
  rw [h]
  exact hA.smul hc

/-- `equivalentNoiseCovariance` is Hermitian positive semidefinite whenever
`0 ≤ κ_⊥² L_bu` and `0 ≤ κ_⊥² L_ur`. -/
theorem equivalentNoiseCovariance_posSemidef {N_t N : ℕ} (M : ℕ) {kappa_perp_sq L_bu L_ur : ℝ}
    (hbu : 0 ≤ kappa_perp_sq * L_bu) (hur : 0 ≤ kappa_perp_sq * L_ur)
    (V : Matrix (Fin N_t) (Fin M) ℂ) (G : Matrix (Fin N_t) (Fin N) ℂ) :
    (equivalentNoiseCovariance M kappa_perp_sq L_bu L_ur V G).PosSemidef := by
  rw [equivalentNoiseCovariance_def]
  have h1 : (((kappa_perp_sq * L_bu : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    real_smul_posSemidef hbu Matrix.PosDef.one.posSemidef
  have h2 : (((kappa_perp_sq * L_ur : ℝ) : ℂ) • (Vᴴ * (G * Gᴴ) * V)).PosSemidef :=
    real_smul_posSemidef hur
      ((Matrix.posSemidef_self_mul_conjTranspose G).conjTranspose_mul_mul_same V)
  exact h1.add h2

/-- `equivalentNoiseCovariance` is Hermitian positive definite whenever
`0 < κ_⊥² L_bu` and `0 ≤ κ_⊥² L_ur`. -/
theorem equivalentNoiseCovariance_posDef {N_t N : ℕ} (M : ℕ) {kappa_perp_sq L_bu L_ur : ℝ}
    (hbu : 0 < kappa_perp_sq * L_bu) (hur : 0 ≤ kappa_perp_sq * L_ur)
    (V : Matrix (Fin N_t) (Fin M) ℂ) (G : Matrix (Fin N_t) (Fin N) ℂ) :
    (equivalentNoiseCovariance M kappa_perp_sq L_bu L_ur V G).PosDef := by
  rw [equivalentNoiseCovariance_def]
  have h1 : (((kappa_perp_sq * L_bu : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
    have h : ((kappa_perp_sq * L_bu : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (kappa_perp_sq * L_bu) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      ext i j
      simp [Complex.real_smul]
    rw [h]
    exact Matrix.PosDef.one.smul hbu
  have h2 : (((kappa_perp_sq * L_ur : ℝ) : ℂ) • (Vᴴ * (G * Gᴴ) * V)).PosSemidef :=
    real_smul_posSemidef hur
      ((Matrix.posSemidef_self_mul_conjTranspose G).conjTranspose_mul_mul_same V)
  exact h1.add_posSemidef h2

/-- Direct-link LoS Gram matrix `R̄_dd = L_bu κ² H̄_d H̄_dᴴ ∈ ℂ^{N_t × N_t}`
(`TWC_final.tex` Eq. 29). -/
@[nolint defsWithUnderscore]
def losGramDD {N_t N_r : Type*} [Fintype N_r]
    (L_bu kappa : ℝ) (H_d_los : Matrix N_t N_r ℂ) : Matrix N_t N_t ℂ :=
  ((L_bu * kappa ^ 2 : ℝ) : ℂ) • (H_d_los * H_d_losᴴ)

lemma losGramDD_def {N_t N_r : Type*} [Fintype N_r]
    (L_bu kappa : ℝ) (H_d_los : Matrix N_t N_r ℂ) :
    losGramDD L_bu kappa H_d_los = ((L_bu * kappa ^ 2 : ℝ) : ℂ) • (H_d_los * H_d_losᴴ) := by
  rfl

/-- Direct-reflected LoS cross-Gram matrix
`R̄_dr = κ² √(L_bu L_ur) H̄_d H̄_rᴴ ∈ ℂ^{N_t × N}` (`TWC_final.tex` Eq. 29, with corrected
coefficient `κ² √(L_bu L_ur)`). -/
@[nolint defsWithUnderscore]
def losGramDR {N_t N N_r : Type*} [Fintype N_r]
    (L_bu L_ur kappa : ℝ) (H_d_los : Matrix N_t N_r ℂ) (H_r_los : Matrix N N_r ℂ) :
    Matrix N_t N ℂ :=
  ((kappa ^ 2 * Real.sqrt (L_bu * L_ur) : ℝ) : ℂ) • (H_d_los * H_r_losᴴ)

lemma losGramDR_def {N_t N N_r : Type*} [Fintype N_r]
    (L_bu L_ur kappa : ℝ) (H_d_los : Matrix N_t N_r ℂ) (H_r_los : Matrix N N_r ℂ) :
    losGramDR L_bu L_ur kappa H_d_los H_r_los =
      ((kappa ^ 2 * Real.sqrt (L_bu * L_ur) : ℝ) : ℂ) • (H_d_los * H_r_losᴴ) := by
  rfl

/-- Reflected-link LoS Gram matrix `R̄_rr = L_ur κ² H̄_r H̄_rᴴ ∈ ℂ^{N × N}`
(`TWC_final.tex` Eq. 29). -/
@[nolint defsWithUnderscore]
def losGramRR {N N_r : Type*} [Fintype N_r]
    (L_ur kappa : ℝ) (H_r_los : Matrix N N_r ℂ) : Matrix N N ℂ :=
  ((L_ur * kappa ^ 2 : ℝ) : ℂ) • (H_r_los * H_r_losᴴ)

lemma losGramRR_def {N N_r : Type*} [Fintype N_r]
    (L_ur kappa : ℝ) (H_r_los : Matrix N N_r ℂ) :
    losGramRR L_ur kappa H_r_los = ((L_ur * kappa ^ 2 : ℝ) : ℂ) • (H_r_los * H_r_losᴴ) := by
  rfl

/-- Expansion of the equivalent mean Gram matrix `S_{H̲} S_{H̲}ᴴ` into the four LoS correlation
blocks (`TWC_final.tex` Eq. 29). -/
theorem equivalentMeanGram_eq {N_t N M N_r : Type*} [Fintype N_t] [Fintype N] [Fintype N_r]
    {kappa L_bu L_ur : ℝ} (_hk : 0 ≤ kappa) (hbu : 0 ≤ L_bu) (hur : 0 ≤ L_ur)
    (V : Matrix N_t M ℂ) (H_d_los : Matrix N_t N_r ℂ)
    (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ) (H_r_los : Matrix N N_r ℂ) :
    equivalentMeanMatrix kappa L_bu L_ur V H_d_los G Theta H_r_los *
        (equivalentMeanMatrix kappa L_bu L_ur V H_d_los G Theta H_r_los)ᴴ =
      Vᴴ * (losGramDD L_bu kappa H_d_los +
        losGramDR L_bu L_ur kappa H_d_los H_r_los * Thetaᴴ * Gᴴ +
        G * Theta * (losGramDR L_bu L_ur kappa H_d_los H_r_los)ᴴ +
        G * Theta * losGramRR L_ur kappa H_r_los * Thetaᴴ * Gᴴ) * V := by
  have haa : (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) * (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) =
      ((L_bu * kappa ^ 2 : ℝ) : ℂ) := by
    have hr : Real.sqrt (kappa ^ 2 * L_bu) * Real.sqrt (kappa ^ 2 * L_bu) = L_bu * kappa ^ 2 := by
      rw [Real.mul_self_sqrt (by positivity), mul_comm]
    exact_mod_cast hr
  have hbb : (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) * (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) =
      ((L_ur * kappa ^ 2 : ℝ) : ℂ) := by
    have hr : Real.sqrt (kappa ^ 2 * L_ur) * Real.sqrt (kappa ^ 2 * L_ur) = L_ur * kappa ^ 2 := by
      rw [Real.mul_self_sqrt (by positivity), mul_comm]
    exact_mod_cast hr
  have hab : (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) * (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) =
      ((kappa ^ 2 * Real.sqrt (L_bu * L_ur) : ℝ) : ℂ) := by
    have hr : Real.sqrt (kappa ^ 2 * L_bu) * Real.sqrt (kappa ^ 2 * L_ur) =
        kappa ^ 2 * Real.sqrt (L_bu * L_ur) := by
      rw [← Real.sqrt_mul (by positivity),
        show (kappa ^ 2 * L_bu) * (kappa ^ 2 * L_ur) = (kappa ^ 2) ^ 2 * (L_bu * L_ur) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg kappa)]
    exact_mod_cast hr
  have hba : (Real.sqrt (kappa ^ 2 * L_ur) : ℂ) * (Real.sqrt (kappa ^ 2 * L_bu) : ℂ) =
      ((kappa ^ 2 * Real.sqrt (L_bu * L_ur) : ℝ) : ℂ) := by
    rw [mul_comm, hab]
  simp only [equivalentMeanMatrix_def, losGramDD_def, losGramDR_def, losGramRR_def,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, haa, hbb, hab, hba, Matrix.mul_assoc]
  abel

/-- The equivalent mean Gram matrix `S_{H̲} S_{H̲}ᴴ` is positive semidefinite. -/
theorem equivalentMeanGram_posSemidef {N_t N M N_r : Type*} [Fintype N_t] [Fintype N]
    [Fintype N_r]
    (kappa L_bu L_ur : ℝ) (V : Matrix N_t M ℂ) (H_d_los : Matrix N_t N_r ℂ)
    (G : Matrix N_t N ℂ) (Theta : Matrix N N ℂ) (H_r_los : Matrix N N_r ℂ) :
    (equivalentMeanMatrix kappa L_bu L_ur V H_d_los G Theta H_r_los *
      (equivalentMeanMatrix kappa L_bu L_ur V H_d_los G Theta H_r_los)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Counterexample showing why `losGramDR` uses `κ² √(L_bu L_ur)` rather than the
`κ κ_⊥ √(L_bu L_ur)` factor printed in `TWC_final.tex` Eq. (29) (`TWC_final.tex:601`):
for `κ = 1 / 2`, `κ_⊥ = √(1 - κ²)`, `L_bu = L_ur = 1`, and identity channel matrices on `Fin 1`,
the `κ κ_⊥` cross-Gram block disagrees with `S_{H̲} S_{H̲}ᴴ`. -/
theorem losGramDR_kappa_perp_counterexample :
    let kappa : ℝ := 1 / 2
    let kappa_perp : ℝ := Real.sqrt (1 - kappa ^ 2)
    let H_d_los : Matrix (Fin 1) (Fin 1) ℂ := 1
    let H_r_los : Matrix (Fin 1) (Fin 1) ℂ := 1
    let V : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Theta : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R_dr_paper : Matrix (Fin 1) (Fin 1) ℂ :=
      ((kappa * kappa_perp * Real.sqrt (1 * 1) : ℝ) : ℂ) • (H_d_los * H_r_losᴴ)
    equivalentMeanMatrix kappa 1 1 V H_d_los G Theta H_r_los *
        (equivalentMeanMatrix kappa 1 1 V H_d_los G Theta H_r_los)ᴴ ≠
      Vᴴ * (losGramDD 1 kappa H_d_los + R_dr_paper * Thetaᴴ * Gᴴ +
        G * Theta * R_dr_paperᴴ +
        G * Theta * losGramRR 1 kappa H_r_los * Thetaᴴ * Gᴴ) * V := by
  intro kappa kappa_perp H_d_los H_r_los V G Theta R_dr_paper h
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re) h
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hL : ((equivalentMeanMatrix kappa 1 1 V H_d_los G Theta H_r_los *
      (equivalentMeanMatrix kappa 1 1 V H_d_los G Theta H_r_los)ᴴ) 0 0).re = 1 := by
    simp [equivalentMeanMatrix_def, H_d_los, H_r_los, V, G, Theta, kappa]
    simp [Matrix.mul_apply]
    norm_num
  have hR : ((Vᴴ * (losGramDD 1 kappa H_d_los + R_dr_paper * Thetaᴴ * Gᴴ +
      G * Theta * R_dr_paperᴴ +
      G * Theta * losGramRR 1 kappa H_r_los * Thetaᴴ * Gᴴ) * V) 0 0).re =
      1 / 2 + Real.sqrt 3 / 2 := by
    have hsqrt34 : Real.sqrt (1 - (2 ^ 2 : ℝ)⁻¹) = Real.sqrt 3 / 2 := by
      rw [show (1 - (2 ^ 2 : ℝ)⁻¹ : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num), hsqrt4]
    have hR1 : ((Vᴴ * (losGramDD 1 kappa H_d_los + R_dr_paper * Thetaᴴ * Gᴴ +
        G * Theta * R_dr_paperᴴ +
        G * Theta * losGramRR 1 kappa H_r_los * Thetaᴴ * Gᴴ) * V) 0 0).re =
        (2 ^ 2 : ℂ).re / (2 * 2) ^ 2 + 2⁻¹ * Real.sqrt (1 - (2 ^ 2 : ℝ)⁻¹) +
          2⁻¹ * Real.sqrt (1 - (2 ^ 2 : ℝ)⁻¹) + (2 ^ 2 : ℂ).re / (2 * 2) ^ 2 := by
      simp [losGramDD_def, losGramRR_def, R_dr_paper, H_d_los, H_r_los, V, G, Theta,
        kappa_perp, kappa]
    rw [hR1, hsqrt34]
    norm_num
    ring
  rw [hL, hR] at h00
  have hsqrt : Real.sqrt 3 = 1 := by linarith
  have hsq : (Real.sqrt 3) ^ 2 = (1 : ℝ) ^ 2 := by rw [hsqrt]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end CovarianceAndGram

/-! ### Section 3: Gaussian Law of Equivalent Channel Columns -/

section ColumnDistribution

private lemma hasLaw_add_properComplexGaussianMeasure {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ι → ℂ} {m₁ m₂ : ι → ℂ} {C₁ C₂ : Matrix ι ι ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure m₁ C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure m₂ C₂) P)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) (hind : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let e := complexToRealEuclidean ι
  have hXe := hX.complexToRealEuclidean_properComplexGaussianMeasure
  have hYe := hY.complexToRealEuclidean_properComplexGaussianMeasure
  have hinde : IndepFun (fun ω ↦ e (X ω)) (fun ω ↦ e (Y ω)) P :=
    hind.comp e.continuous.measurable e.continuous.measurable
  have hsum := hinde.hasLaw_add hXe hYe
  rw [multivariateGaussian_conv_multivariateGaussian _ _
    ((posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁)
    ((posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂)] at hsum
  have hcov : complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ =
      complexGaussianRealCovariance (C₁ + C₂) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [add_div]; ring
  have hm : e m₁ + e m₂ = e (m₁ + m₂) := (map_add e m₁ m₂).symm
  rw [hm, hcov] at hsum
  have hback := (hasLaw_map e.symm.continuous.measurable.aemeasurable).comp hsum
  have hfun : (e.symm ∘ ((fun ω ↦ e (X ω)) + fun ω ↦ e (Y ω))) = fun ω ↦ X ω + Y ω := by
    funext ω
    change e.symm (e (X ω) + e (Y ω)) = X ω + Y ω
    rw [← map_add e, ContinuousLinearEquiv.symm_apply_apply]
  rwa [hfun, ← properComplexGaussianMeasure_def] at hback

/-- Proper complex Gaussian law `CN(s_j, M_Φ)` of the `j`-th column of the equivalent channel
`H̲ = Vᴴ (H_d + G Θ H_r)` under independent standard proper complex Gaussian NLoS components
`d ~ CN(0, I_{N_t})` and `r ~ CN(0, I_N)`, unitary IRS reflection `Θ = diag(exp(j θ))`, and
semi-unitary precoder `Vᴴ V = I_M` (`TWC_final.tex` Eq. 26). -/
theorem hasLaw_equivalentChannelCol {N_t N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : Ω → Fin N_t → ℂ} {r : Ω → Fin N → ℂ}
    (hd : HasLaw d (properComplexGaussianMeasure 0 1) P)
    (hr : HasLaw r (properComplexGaussianMeasure 0 1) P)
    (hind : IndepFun d r P)
    {kappa_perp_sq L_bu L_ur : ℝ} (hkp : 0 ≤ kappa_perp_sq) (hbu : 0 ≤ L_bu) (hur : 0 ≤ L_ur)
    {V : Matrix (Fin N_t) (Fin M) ℂ} (hV : Vᴴ * V = 1)
    (G : Matrix (Fin N_t) (Fin N) ℂ) {Theta : Matrix (Fin N) (Fin N) ℂ}
    {theta : Fin N → ℝ} (hTheta : Theta = irsReflectionMatrix theta)
    (s_j : Fin M → ℂ) :
    HasLaw (fun ω ↦ s_j + Vᴴ *ᵥ
        ((Real.sqrt (kappa_perp_sq * L_bu) : ℂ) • d ω +
          (Real.sqrt (kappa_perp_sq * L_ur) : ℂ) • ((G * Theta) *ᵥ r ω)))
      (properComplexGaussianMeasure s_j
        (equivalentNoiseCovariance M kappa_perp_sq L_bu L_ur V G)) P := by
  let c₁ : ℂ := (Real.sqrt (kappa_perp_sq * L_bu) : ℂ)
  let c₂ : ℂ := (Real.sqrt (kappa_perp_sq * L_ur) : ℂ)
  let L₁ : Matrix (Fin N_t) (Fin N_t) ℂ := c₁ • 1
  let L₂ : Matrix (Fin N_t) (Fin N) ℂ := c₂ • (G * Theta)
  let C₁ : Matrix (Fin N_t) (Fin N_t) ℂ := ((kappa_perp_sq * L_bu : ℝ) : ℂ) • 1
  let C₂ : Matrix (Fin N_t) (Fin N_t) ℂ := ((kappa_perp_sq * L_ur : ℝ) : ℂ) • (G * Gᴴ)
  have hc₁_sq : c₁ * star c₁ = ((kappa_perp_sq * L_bu : ℝ) : ℂ) := by
    have hr_sq : Real.sqrt (kappa_perp_sq * L_bu) * Real.sqrt (kappa_perp_sq * L_bu) =
        kappa_perp_sq * L_bu := Real.mul_self_sqrt (mul_nonneg hkp hbu)
    change (Real.sqrt (kappa_perp_sq * L_bu) : ℂ) *
      starRingEnd ℂ (Real.sqrt (kappa_perp_sq * L_bu) : ℂ) = _
    rw [Complex.conj_ofReal]
    exact_mod_cast hr_sq
  have hc₂_sq : c₂ * star c₂ = ((kappa_perp_sq * L_ur : ℝ) : ℂ) := by
    have hr_sq : Real.sqrt (kappa_perp_sq * L_ur) * Real.sqrt (kappa_perp_sq * L_ur) =
        kappa_perp_sq * L_ur := Real.mul_self_sqrt (mul_nonneg hkp hur)
    change (Real.sqrt (kappa_perp_sq * L_ur) : ℂ) *
      starRingEnd ℂ (Real.sqrt (kappa_perp_sq * L_ur) : ℂ) = _
    rw [Complex.conj_ofReal]
    exact_mod_cast hr_sq
  have hL₁_cov : L₁ * 1 * L₁ᴴ = C₁ := by
    dsimp [L₁, C₁]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, hc₁_sq]
    ext i j
    simp [Complex.real_smul]
  have hL₂_cov : L₂ * (1 : Matrix (Fin N) (Fin N) ℂ) * L₂ᴴ = C₂ := by
    have hTT : Theta * Thetaᴴ = 1 := by
      rw [hTheta]
      exact irsReflectionMatrix_mul_conjTranspose_self theta
    dsimp [L₂, C₂]
    rw [Matrix.conjTranspose_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc₂_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Theta, hTT,
      Matrix.one_mul]
    ext i j
    simp [Complex.real_smul]
  have hXd : HasLaw (fun ω ↦ c₁ • d ω) (properComplexGaussianMeasure 0 C₁) P := by
    have h := hd.affine_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef L₁ 0
    have hfun : (fun ω ↦ L₁ *ᵥ d ω + 0) = fun ω ↦ c₁ • d ω := by
      funext ω
      simp [L₁, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hm : L₁ *ᵥ (0 : Fin N_t → ℂ) + 0 = 0 := by simp
    rwa [hfun, hm, hL₁_cov] at h
  have hXr : HasLaw (fun ω ↦ c₂ • ((G * Theta) *ᵥ r ω))
      (properComplexGaussianMeasure 0 C₂) P := by
    have h := hr.affine_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef L₂ 0
    have hfun : (fun ω ↦ L₂ *ᵥ r ω + 0) = fun ω ↦ c₂ • ((G * Theta) *ᵥ r ω) := by
      funext ω
      simp [L₂, Matrix.smul_mulVec]
    have hm : L₂ *ᵥ (0 : Fin N → ℂ) + 0 = 0 := by simp
    rwa [hfun, hm, hL₂_cov] at h
  have hC₁ : C₁.PosSemidef :=
    real_smul_posSemidef (mul_nonneg hkp hbu) Matrix.PosDef.one.posSemidef
  have hC₂ : C₂.PosSemidef :=
    real_smul_posSemidef (mul_nonneg hkp hur) (Matrix.posSemidef_self_mul_conjTranspose G)
  have hind' : IndepFun (fun ω ↦ c₁ • d ω) (fun ω ↦ c₂ • ((G * Theta) *ᵥ r ω)) P :=
    hind.comp (measurable_const_smul c₁)
      ((measurable_const_smul c₂).comp (Continuous.measurable (by fun_prop)))
  have hsum := hasLaw_add_properComplexGaussianMeasure hXd hXr hC₁ hC₂ hind'
  rw [zero_add] at hsum
  have hfinal := hsum.affine_properComplexGaussianMeasure (hC₁.add hC₂) Vᴴ s_j
  have hfun_final : (fun ω ↦ Vᴴ *ᵥ (c₁ • d ω + c₂ • ((G * Theta) *ᵥ r ω)) + s_j) =
      fun ω ↦ s_j + Vᴴ *ᵥ (c₁ • d ω + c₂ • ((G * Theta) *ᵥ r ω)) := by
    funext ω
    exact add_comm _ _
  have hm_final : Vᴴ *ᵥ (0 : Fin N_t → ℂ) + s_j = s_j := by simp
  have hcov_final : Vᴴ * (C₁ + C₂) * (Vᴴ)ᴴ =
      equivalentNoiseCovariance M kappa_perp_sq L_bu L_ur V G := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
      equivalentNoiseCovariance_def]
    congr 1
    · dsimp [C₁]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
    · dsimp [C₂]
      rw [Matrix.mul_smul, Matrix.smul_mul]
  rwa [hfun_final, hm_final, hcov_final] at hfinal

end ColumnDistribution

/-! ### Section 4: Non-Central Wishart Moment Matching and Inverse First Moment -/

section WishartMomentMatch

/-- Non-central complex Wishart law `Φ = H̲ H̲ᴴ ~ W_M(N_r, M_Φ, Σ_Φ)` when `H̲ᴴ` has complex
matrix-normal law `CN(S_{H̲}ᴴ, I_{N_r} ⊗ M_Φ)` (`TWC_final.tex` Definition 1, Eq. 27). -/
theorem hasLaw_equivalentCovMatrix_complexNoncentralWishart (M N_r : ℕ)
    (S_H : Matrix (Fin M) (Fin N_r) ℂ) (M_Phi : Matrix (Fin M) (Fin M) ℂ) :
    HasLaw (fun H_eq : Matrix (Fin M) (Fin N_r) ℂ ↦ equivalentCovMatrix H_eq)
      (complexNoncentralWishartMeasure S_Hᴴ M_Phi)
      ((complexGaussianMatrix N_r M S_Hᴴ M_Phi).map Matrix.conjTranspose) := by
  have hbase := hasLaw_conjTranspose_mul_complexGaussianMatrix N_r M S_Hᴴ M_Phi
  have hmeas_ct : Measurable (Matrix.conjTranspose :
      Matrix (Fin N_r) (Fin M) ℂ → Matrix (Fin M) (Fin N_r) ℂ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hmeas_cov : Measurable (fun H_eq : Matrix (Fin M) (Fin N_r) ℂ ↦
      equivalentCovMatrix H_eq) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [equivalentCovMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        Matrix.measurable_apply.mul (continuous_star.measurable.comp Matrix.measurable_apply)
  refine ⟨hmeas_cov.aemeasurable, ?_⟩
  rw [Measure.map_map hmeas_cov hmeas_ct]
  have hcomp : ((fun H_eq : Matrix (Fin M) (Fin N_r) ℂ ↦ equivalentCovMatrix H_eq) ∘
      Matrix.conjTranspose) = fun Q : Matrix (Fin N_r) (Fin M) ℂ ↦ Qᴴ * Q := by
    funext Q
    simp [equivalentCovMatrix_def]
  rw [hcomp]
  exact hbase.map_eq

/-- Sharp formalization of Definition 2 (`TWC_final.tex:605-612`, Eq. 30) for the central complex
Wishart distribution `CW_{M_A}(N_A, Σ_A)` under the strict degrees-of-freedom condition `M_A < N_A`
and `Σ_A.PosDef`: `𝔼[A] = N_A • Σ_A`, `𝔼[A⁻¹] = (N_A - M_A)⁻¹ • Σ_A⁻¹`, and
`(𝔼[A]⁻¹)_{m,m} < (𝔼[A⁻¹])_{m,m}` whenever `0 < M_A`. -/
theorem inverseWishart_expectation_and_strict_bound {M_A N_A : ℕ}
    (hM_pos : 0 < M_A) (hMN : M_A < N_A)
    {Sigma : Matrix (Fin M_A) (Fin M_A) ℂ} (hSigma : Sigma.PosDef) :
    (∫ W : Matrix (Fin M_A) (Fin M_A) ℂ, W
        ∂complexCentralWishartMeasure (Fin N_A) Sigma = (N_A : ℂ) • Sigma) ∧
    (∫ W : Matrix (Fin M_A) (Fin M_A) ℂ, W⁻¹
        ∂complexCentralWishartMeasure (Fin N_A) Sigma =
      ((N_A : ℂ) - (M_A : ℂ))⁻¹ • Sigma⁻¹) ∧
    (∀ m : Fin M_A,
      ((N_A : ℝ)⁻¹ * (Sigma⁻¹ m m).re) <
        ((∫ W : Matrix (Fin M_A) (Fin M_A) ℂ, W⁻¹
          ∂complexCentralWishartMeasure (Fin N_A) Sigma) m m).re) := by
  have hmean : ∫ W : Matrix (Fin M_A) (Fin M_A) ℂ, W
      ∂complexCentralWishartMeasure (Fin N_A) Sigma = (N_A : ℂ) • Sigma := by
    simpa [Fintype.card_fin] using
      integral_id_complexCentralWishartMeasure (Fin N_A) hSigma.posSemidef
  have hinv : ∫ W : Matrix (Fin M_A) (Fin M_A) ℂ, W⁻¹
      ∂complexCentralWishartMeasure (Fin N_A) Sigma =
      ((N_A : ℂ) - (M_A : ℂ))⁻¹ • Sigma⁻¹ :=
    integral_inv_complexCentralWishartMeasure hMN hSigma
  refine ⟨hmean, hinv, fun m ↦ ?_⟩
  rw [hinv]
  have hdiag_pos : 0 < (Sigma⁻¹ m m).re := by
    have hdiag := hSigma.inv.diag_pos (i := m)
    rw [Complex.pos_iff] at hdiag
    exact hdiag.1
  have hNA_pos : (0 : ℝ) < (N_A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (N_A : ℝ) - (M_A : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hMN)
  have hMA_pos : (0 : ℝ) < (M_A : ℝ) := Nat.cast_pos.mpr hM_pos
  have hinv_lt : (N_A : ℝ)⁻¹ < ((N_A : ℝ) - (M_A : ℝ))⁻¹ :=
    inv_strictAnti₀ hsub_pos (by linarith)
  have hre : ((((N_A : ℂ) - (M_A : ℂ))⁻¹ • Sigma⁻¹) m m).re =
      ((N_A : ℝ) - (M_A : ℝ))⁻¹ * (Sigma⁻¹ m m).re := by
    have hcast : ((N_A : ℂ) - (M_A : ℂ))⁻¹ = ((((N_A : ℝ) - (M_A : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp
    rw [Matrix.smul_apply, hcast, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hre]
  exact mul_lt_mul_of_pos_right hinv_lt hdiag_pos

/-- Counterexample at the boundary `N_A = M_A` permitted by `TWC_final.tex` Definition 2
(`TWC_final.tex:606`): for `M_A = N_A = 1` and `Σ_A = 1`, `W ↦ W⁻¹` is not integrable under
`complexCentralWishartMeasure (Fin 1) 1`, and the formal denominator `N_A - M_A` vanishes so
`1⁻¹ < (1 - 1)⁻¹` fails. -/
theorem inverseWishart_eq_degrees_counterexample :
    ¬ Integrable (fun W : Matrix (Fin 1) (Fin 1) ℂ ↦ W⁻¹)
        (complexCentralWishartMeasure (Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      ¬ (((1 : ℝ)⁻¹) < ((1 : ℝ) - (1 : ℝ))⁻¹) := by
  refine ⟨fun hInt ↦ ?_, by norm_num⟩
  let eval00Re : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp
      (LinearMap.toContinuousLinearMap
        { toFun := fun W : Matrix (Fin 1) (Fin 1) ℂ ↦ W 0 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
  have hInt00 : Integrable (fun W : Matrix (Fin 1) (Fin 1) ℂ ↦ (W⁻¹ 0 0).re)
      (complexCentralWishartMeasure (Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    eval00Re.integrable_comp hInt
  have hLaw := hasLaw_conjTranspose_mul_complexGaussianMatrix 1 1
    (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hW_eq : complexCentralWishartMeasure (Fin 1) (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (stdComplexGaussianMatrix 1 1).map (fun Q : Matrix (Fin 1) (Fin 1) ℂ ↦ Qᴴ * Q) := by
    change complexNoncentralWishartMeasure (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 = _
    rw [stdComplexGaussianMatrix_def, ← hLaw.map_eq]
  have hinv_fin_one : ∀ W : Matrix (Fin 1) (Fin 1) ℂ, (W⁻¹ 0 0).re = ((W 0 0)⁻¹).re := by
    intro W
    have hadj : W.adjugate 0 0 = 1 := by
      simp [Matrix.adjugate_apply]
    have hdet : W.det = W 0 0 := by simp [Matrix.det_unique]
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hadj, hdet, mul_one,
      Ring.inverse_eq_inv']
  have hmeas_re : Measurable (fun W : Matrix (Fin 1) (Fin 1) ℂ ↦ (W⁻¹ 0 0).re) := by
    have hfun : (fun W : Matrix (Fin 1) (Fin 1) ℂ ↦ (W⁻¹ 0 0).re) =
        fun W ↦ ((W 0 0)⁻¹).re := funext hinv_fin_one
    rw [hfun]
    exact Complex.continuous_re.measurable.comp (measurable_inv.comp Matrix.measurable_apply)
  rw [hW_eq] at hInt00
  have hIntQ : Integrable (fun Q : Matrix (Fin 1) (Fin 1) ℂ ↦ ((Qᴴ * Q)⁻¹ 0 0).re)
      (stdComplexGaussianMatrix 1 1) :=
    (integrable_map_measure hmeas_re.aestronglyMeasurable hLaw.aemeasurable).mp hInt00
  have hcomp_eq : (fun Q : Matrix (Fin 1) (Fin 1) ℂ ↦ ((Qᴴ * Q)⁻¹ 0 0).re) =
      (fun z : Fin 1 → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹) ∘ (fun Q : Matrix (Fin 1) (Fin 1) ℂ ↦ Q 0) := by
    funext Q
    rw [Function.comp_apply, hinv_fin_one]
    have hq : (Qᴴ * Q) 0 0 = (((star (Q 0) ⬝ᵥ Q 0).re : ℝ) : ℂ) := by
      have him : (star (Q 0) ⬝ᵥ Q 0).im = 0 := by
        simp [dotProduct, mul_comm]
      have hmul : (Qᴴ * Q) 0 0 = star (Q 0) ⬝ᵥ Q 0 := by
        simp [Matrix.mul_apply, dotProduct]
      rw [hmul]
      exact Complex.ext rfl (by simpa using him)
    rw [hq, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hcomp_eq] at hIntQ
  have hmeas_inv_dot : Measurable (fun z : Fin 1 → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹) := by
    fun_prop
  have hmeas_row : Measurable (fun Q : Matrix (Fin 1) (Fin 1) ℂ ↦ Q 0) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  have hIntZ : Integrable (fun z : Fin 1 → ℂ ↦ ((star z ⬝ᵥ z).re)⁻¹)
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1) := by
    rw [← map_row_stdComplexGaussianMatrix 1 1 0]
    exact (integrable_map_measure hmeas_inv_dot.aestronglyMeasurable
      hmeas_row.aemeasurable).mpr hIntQ
  have hIntIG' : Integrable (id : ℝ → ℝ) (inverseGammaMeasure (Fintype.card (Fin 1)) 1) := by
    rw [← map_inv_re_dotProduct_self_properComplexGaussianMeasure_one (ι := Fin 1) (by simp)]
    exact (integrable_map_measure aestronglyMeasurable_id hmeas_inv_dot.aemeasurable).mpr hIntZ
  have hIntIG : Integrable (id : ℝ → ℝ) (inverseGammaMeasure 1 1) := by
    rw [Fintype.card_fin, Nat.cast_one] at hIntIG'
    exact hIntIG'
  have hlt := (TauCeti.Probability.integrable_id_inverseGammaMeasure_iff
    zero_lt_one zero_lt_one).mp hIntIG
  norm_num at hlt

/-- First-moment-matched central complex Wishart scale matrix
`Σ_match = M_Φ + (1 / N_r) S_{H̲} S_{H̲}ᴴ ∈ ℂ^{M × M}` (`TWC_final.tex` Eq. 31). -/
@[nolint defsWithUnderscore]
def momentMatchedCovMatrix {M : Type*} (N_r : ℕ)
    (M_Phi : Matrix M M ℂ) (S_H : Matrix M (Fin N_r) ℂ) : Matrix M M ℂ :=
  M_Phi + ((N_r : ℂ)⁻¹) • (S_H * S_Hᴴ)

lemma momentMatchedCovMatrix_def {M : Type*} (N_r : ℕ)
    (M_Phi : Matrix M M ℂ) (S_H : Matrix M (Fin N_r) ℂ) :
    momentMatchedCovMatrix N_r M_Phi S_H = M_Phi + ((N_r : ℂ)⁻¹) • (S_H * S_Hᴴ) := by
  rfl

/-- `momentMatchedCovMatrix` is positive definite whenever `1 ≤ N_r` and `M_Phi` is positive
definite. -/
theorem momentMatchedCovMatrix_posDef {M : Type*} {N_r : ℕ} (_hNr : 1 ≤ N_r)
    {M_Phi : Matrix M M ℂ} (hM : M_Phi.PosDef) (S_H : Matrix M (Fin N_r) ℂ) :
    (momentMatchedCovMatrix N_r M_Phi S_H).PosDef := by
  rw [momentMatchedCovMatrix_def]
  have hS : (((N_r : ℂ)⁻¹) • (S_H * S_Hᴴ)).PosSemidef := by
    have hreal : ((N_r : ℂ)⁻¹) • (S_H * S_Hᴴ) = ((N_r : ℝ)⁻¹) • (S_H * S_Hᴴ) := by
      ext i j
      simp [Complex.real_smul]
    rw [hreal]
    exact (Matrix.posSemidef_self_mul_conjTranspose S_H).smul (by positivity)
  exact hM.add_posSemidef hS

/-- First-moment matching between the non-central complex Wishart law of `Φ = H̲ H̲ᴴ` and the
central complex Wishart law `CW_M(N_r, M_Φ + (1 / N_r) S_{H̲} S_{H̲}ᴴ)` (`TWC_final.tex` Eq. 31). -/
theorem noncentralWishart_momentMatch {M N_r : ℕ} (hNr : 1 ≤ N_r)
    {M_Phi : Matrix (Fin M) (Fin M) ℂ} (hM : M_Phi.PosSemidef)
    (S_H : Matrix (Fin M) (Fin N_r) ℂ) :
    ∫ W : Matrix (Fin M) (Fin M) ℂ, W
        ∂complexNoncentralWishartMeasure S_Hᴴ M_Phi =
      ∫ W : Matrix (Fin M) (Fin M) ℂ, W
        ∂complexCentralWishartMeasure (Fin N_r) (momentMatchedCovMatrix N_r M_Phi S_H) := by
  have hcard : 0 < Fintype.card (Fin N_r) := by
    simp only [Fintype.card_fin]
    omega
  have hmatch := integral_id_complexCentralWishartMeasure_momentMatch hcard S_Hᴴ hM
  have hsigma : M_Phi + ((Fintype.card (Fin N_r) : ℂ)⁻¹) • ((S_Hᴴ)ᴴ * S_Hᴴ) =
      momentMatchedCovMatrix N_r M_Phi S_H := by
    simp [momentMatchedCovMatrix_def]
  rw [hsigma] at hmatch
  exact hmatch

/-- Analytical expectation of the inverse equivalent channel Gram matrix `𝔼[Φ⁻¹]` under the
moment-matched central complex Wishart approximation `CW_M(N_r, M_Φ + (1 / N_r) S_{H̲} S_{H̲}ᴴ)`
for `M < N_r` and `M_Phi.PosDef` (`TWC_final.tex` Definition 2, Eqs. 31–32). -/
theorem integral_inv_momentMatchedWishart {M N_r : ℕ} (hMN : M < N_r)
    {M_Phi : Matrix (Fin M) (Fin M) ℂ} (hM : M_Phi.PosDef)
    (S_H : Matrix (Fin M) (Fin N_r) ℂ) :
    ∫ W : Matrix (Fin M) (Fin M) ℂ, W⁻¹
        ∂complexCentralWishartMeasure (Fin N_r) (momentMatchedCovMatrix N_r M_Phi S_H) =
      ((N_r : ℂ) - (M : ℂ))⁻¹ • (momentMatchedCovMatrix N_r M_Phi S_H)⁻¹ :=
  integral_inv_complexCentralWishartMeasure hMN
    (momentMatchedCovMatrix_posDef (by omega) hM S_H)

/-- Trace consequence
`trace(Λ⁻¹ 𝔼[Φ⁻¹]) = trace(Λ⁻¹ (M_Φ + (1 / N_r) S_{H̲} S_{H̲}ᴴ)⁻¹) / (N_r - M)`
for the LBO-PSO objective (`TWC_final.tex` Eq. 33). -/
theorem trace_mul_integral_inv_momentMatchedWishart {M N_r : ℕ} (hMN : M < N_r)
    (LambdaInv : Matrix (Fin M) (Fin M) ℂ) {M_Phi : Matrix (Fin M) (Fin M) ℂ}
    (hM : M_Phi.PosDef) (S_H : Matrix (Fin M) (Fin N_r) ℂ) :
    Matrix.trace (LambdaInv *
        ∫ W : Matrix (Fin M) (Fin M) ℂ, W⁻¹
          ∂complexCentralWishartMeasure (Fin N_r) (momentMatchedCovMatrix N_r M_Phi S_H)) =
      Matrix.trace (LambdaInv * (momentMatchedCovMatrix N_r M_Phi S_H)⁻¹) /
        ((N_r : ℂ) - (M : ℂ)) := by
  rw [integral_inv_momentMatchedWishart hMN hM S_H, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- Non-vacuity witness (`N_t = 2, N = 2, N_r = 2, M = 1`) showing that semi-unitarity `Vᴴ V = I_M`,
positive definiteness of `M_Φ` and `Σ_match`, and the inverse Wishart trace formula are jointly
inhabited on genuine non-degenerate system parameters. -/
theorem exists_wishartAnalysis_witness :
    ∃ (V : Matrix (Fin 2) (Fin 1) ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ)
      (S_H : Matrix (Fin 1) (Fin 2) ℂ) (LambdaInv : Matrix (Fin 1) (Fin 1) ℂ),
      Vᴴ * V = 1 ∧
      (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G).PosDef ∧
      Matrix.trace (LambdaInv *
          ∫ W : Matrix (Fin 1) (Fin 1) ℂ, W⁻¹
            ∂complexCentralWishartMeasure (Fin 2)
              (momentMatchedCovMatrix 2
                (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G) S_H)) =
        Matrix.trace (LambdaInv *
          (momentMatchedCovMatrix 2
            (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G) S_H)⁻¹) := by
  let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let G : Matrix (Fin 2) (Fin 2) ℂ := 1
  let S_H : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let LambdaInv : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, Matrix.mul_apply]
  have hM : (equivalentNoiseCovariance 1 (3 / 4) 1 1 V G).PosDef :=
    equivalentNoiseCovariance_posDef 1 (by norm_num) (by norm_num) V G
  refine ⟨V, G, S_H, LambdaInv, hV, hM, ?_⟩
  rw [trace_mul_integral_inv_momentMatchedWishart (M := 1) (N_r := 2) (by decide) LambdaInv hM S_H]
  norm_num

end WishartMomentMatch

end Papers.arxiv_2206_07276
