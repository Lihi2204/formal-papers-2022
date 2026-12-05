module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09398.DeterministicRecovery
public import Papers.arxiv_2202_09398.ExpectedConvergence
public import Papers.arxiv_2202_09398.GaussianLeakage
public import Papers.arxiv_2202_09398.GeneralizedLeaf

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Closed-Form Gaussian Privacy, Graph-Privacy Equivalence, and PPAC Synthesis

This module synthesizes the privacy and convergence guarantees of the Provably Private Averaging
Consensus (PPAC) protocol under standard Lean axioms:

1. **Closed-form Gaussian privacy leakage under rank preservation**: positive definiteness of the
   informative complement covariance
   $\Sigma = \mathfrak{R}_{i,-j}^r \mathcal{S}_{-j} (\mathfrak{R}_{i,-j}^r)^\top$, finite- and
   infinite-horizon closed-form formulas
   $\pi_i^{(j)}(t) = \frac{1}{2}\log(1 + \sigma_j^2 \mathbf{a}^\top \Sigma^{-1} \mathbf{a})$,
   finiteness ($\ne \top$), real-valued `.toReal` companions, and Loewner-order monotonicity with
   respect to the pure-noise and non-$j$ source variances.
2. **Graph-theoretic rank preservation and sharp deterministic-privacy equivalence**: absence of
   generalized leaves implies $\mathrm{rank}(\mathfrak{R}_{i,-j}^r) =
   \mathrm{rank}(\mathfrak{R}_i^r)$ for all $i \ne j$ and all $r$, unconditional Gaussian privacy
   formulas and strict positivity on connected generalized-leaf-free graphs, and the exact
   equivalence between `¬ HasGeneralizedLeaf G` and impossibility of deterministic recovery across
   all distinct node pairs and horizons.
3. **Unified synthesis theorem**: combined statement of information-flow stabilization and
   two-sided last informative time bounds, generalized-leaf deterministic recovery failure, the
   sharp deterministic-privacy equivalence and Gaussian closed-form leakage, and exact consensus
   convergence, deflated spectral-radius rate `(W - Matrix.completeConsensus V).realSpectralRadius`,
   and logarithmic expected convergence time.

## Main declarations

* `IsPPACGaussian.hasPPACFiniteSecondMoments`, `posDef_ppacInformativeCov`,
  `ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakage_ne_top_of_case1_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_ne_top_of_case1_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakage_le_of_ppacSourceVar_ge`,
  `ppacPrivacyLeakageInf_le_of_ppacSourceVar_ge`.
* `rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf`,
  `posDef_ppacInformativeCov_of_not_hasGeneralizedLeaf`,
  `ppacPrivacyLeakage_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `ppacPrivacyLeakage_ne_top_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakage_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_ne_top_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakageInf_pos_of_not_hasGeneralizedLeaf`,
  `canDeterministicallyRecover_of_isGeneralizedLeaf`,
  `not_hasGeneralizedLeaf_iff_forall_not_canDeterministicallyRecover`.
* `ppac_main_theorem`.

## Source correspondence

* , `\eqref{ad}` in `arxiv.tex` (lines 325, 431–439)
  and `appendix.tex` (lines 366–391):
  `posDef_ppacInformativeCov`,
  `ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakage_ne_top_of_case1_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_ne_top_of_case1_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian`,
  `ppacPrivacyLeakage_le_of_ppacSourceVar_ge`,
  `ppacPrivacyLeakageInf_le_of_ppacSourceVar_ge`.
*  in `arxiv.tex` (lines 323–325, 445–448) and
  `appendix.tex` (lines 397–545):
  `rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf`,
  `posDef_ppacInformativeCov_of_not_hasGeneralizedLeaf`,
  `ppacPrivacyLeakage_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian`,
  `toReal_ppacPrivacyLeakageInf_pos_of_not_hasGeneralizedLeaf`,
  `canDeterministicallyRecover_of_isGeneralizedLeaf`,
  `not_hasGeneralizedLeaf_iff_forall_not_canDeterministicallyRecover`.
*  in `arxiv.tex` (lines 318–330):
  `ppac_main_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open Filter MeasureTheory ProbabilityTheory InformationTheory Asymptotics
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Operator

/-! ### 1. Closed-Form Gaussian Privacy Leakage and Noise-Variance Monotonicity -/

section GaussianMomentsBridge

/-- Every Gaussian PPAC randomness model automatically has finite second moments ($L^2(P)$) on all
private values and pure-noise fragments. -/
theorem IsPPACGaussian.hasPPACFiniteSecondMoments {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {m : V → V} {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hGauss : IsPPACGaussian G m u η P) :
    HasPPACFiniteSecondMoments G m u η P :=
  (hasPPACFiniteSecondMoments_iff G m u η P).mpr fun s ↦ (hGauss.hasGaussianLaw s).memLp_two

end GaussianMomentsBridge

section Case1GaussianLeakage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma ppacInformativeSubmatrix_eq_of (m : V → V) (W : Matrix V V ℝ) (i j : V) (r : ℕ) :
    ppacInformativeSubmatrix G m W i j r =
      Matrix.of fun row (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦
        ppacInformativeMatrix G m W i r row s.1 := by
  ext row s
  simp only [ppacInformativeSubmatrix_apply, Matrix.of_apply]

private lemma ppacInformativeObsRV_eq_mulVec {m : V → V} (hm : IsNeighborChoice G m)
    (W : Matrix V V ℝ) {Ω : Type*} (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ)
    (i : V) (r : ℕ) :
    ppacInformativeObsRV G m W u η i r =
      fun ω ↦ ppacInformativeMatrix G m W i r *ᵥ ppacSourceRV G m u η ω :=
  funext fun ω ↦ by
    rw [ppacInformativeObsRV_def, ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm,
      ppacSourceRV_def]

private lemma rank_of_ppacInformativeMatrix_eq {m : V → V} {W : Matrix V V ℝ} {i j : V} {r : ℕ}
    (hCase1 : (ppacInformativeSubmatrix G m W i j r).rank =
      (ppacInformativeMatrix G m W i r).rank) :
    (Matrix.of fun row (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦
        ppacInformativeMatrix G m W i r row s.1).rank =
      (ppacInformativeMatrix G m W i r).rank :=
  (ppacInformativeSubmatrix_eq_of (G := G) m W i j r) ▸ hCase1

section SingleSpace
variable {m : V → V} {W : Matrix V V ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}

/-- Under `IsPPACRandomness`, `IsPPACGaussian`, and the rank-preservation condition
`(ppacInformativeSubmatrix G m W i j r).rank = (ppacInformativeMatrix G m W i r).rank`, the
informative complement covariance matrix
$\Sigma = \mathfrak{R}_{i,-j}^r \mathcal{S}_{-j} (\mathfrak{R}_{i,-j}^r)^\top$ is positive
definite (and in particular nonsingular). -/
theorem posDef_ppacInformativeCov (hRand : IsPPACRandomness G m u η P)
    (hGauss : IsPPACGaussian G m u η P) {i j : V} {r : ℕ}
    (hCase1 : (ppacInformativeSubmatrix G m W i j r).rank =
      (ppacInformativeMatrix G m W i r).rank) :
    (ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ).PosDef := by
  simpa only [← ppacInformativeSubmatrix_eq_of (G := G) m W i j r] using
    posDef_mul_ppacSourceComplCov_mul_transpose hRand hGauss
      (linearIndependent_ppacInformativeMatrix_rows G m W i r)
      (rank_of_ppacInformativeMatrix_eq hCase1)

/-- Closed-form finite-horizon Gaussian privacy leakage under rank preservation: under a neighbor
choice $m$, `IsPPACRandomness`, `IsPPACGaussian`, and
`(ppacInformativeSubmatrix G m W i j r).rank = (ppacInformativeMatrix G m W i r).rank` at
`r = ppacInformativeCount G m W i t`, the privacy leakage $\pi_i^{(j)}(t)$ equals
`ENNReal.ofReal ((1 / 2) * log (1 + σ_j^2 * (a ⬝ᵥ (C⁻¹ *ᵥ a))))` where `a` is column `Sum.inl j`
of `ppacInformativeMatrix G m W i r` and `C` is the positive-definite informative complement
covariance. Omitting `j ≠ i` and `2 ≤ Fintype.card V` strictly generalizes the restricted
statement because rank preservation already fails when `j = i` and `hm` forces
`2 ≤ Fintype.card V` on any nonempty vertex type. -/
theorem ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) {i j : V} {t : ℕ}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank)
    (hGauss : IsPPACGaussian G m u η P) :
    let r := ppacInformativeCount G m W i t
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    ppacPrivacyLeakage G m W u η P i j t =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) := by
  dsimp only
  let r := ppacInformativeCount G m W i t
  simpa only [← ppacInformativeSubmatrix_eq_of (G := G) m W i j r] using
    ppacPrivacyLeakage_eq_of_span_eq_of_isPPACGaussian hm hRand hGauss
      (linearIndependent_ppacInformativeMatrix_rows G m W i r)
      (span_range_ppacObsMatrix_eq G m W i t) (rank_of_ppacInformativeMatrix_eq hCase1)

/-- Under a neighbor choice $m$, `IsPPACRandomness`, `IsPPACGaussian`, and rank preservation at
`r = ppacInformativeCount G m W i t`, the privacy leakage $\pi_i^{(j)}(t)$ is strictly finite
(`≠ ⊤`). -/
theorem ppacPrivacyLeakage_ne_top_of_case1_of_isPPACGaussian (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) {i j : V} {t : ℕ}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank)
    (hGauss : IsPPACGaussian G m u η P) :
    ppacPrivacyLeakage G m W u η P i j t ≠ ⊤ := by
  rw [ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian hm hRand hCase1 hGauss]
  exact ENNReal.ofReal_ne_top

/-- Real-valued `.toReal` closed form for the finite-horizon Gaussian privacy leakage under rank
preservation at `r = ppacInformativeCount G m W i t`. -/
theorem toReal_ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) {i j : V} {t : ℕ}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank)
    (hGauss : IsPPACGaussian G m u η P) :
    let r := ppacInformativeCount G m W i t
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    (ppacPrivacyLeakage G m W u η P i j t).toReal =
      (1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a))) := by
  dsimp only
  let r := ppacInformativeCount G m W i t
  let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
  let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
    (ppacInformativeSubmatrix G m W i j r)ᵀ
  have hC_pd : C.PosDef := posDef_ppacInformativeCov hRand hGauss hCase1
  have hv_nn := (ppacPrivateVar_pos_of_isPPACGaussian hRand hGauss j).le
  have hquad_nn : 0 ≤ a ⬝ᵥ (C⁻¹ *ᵥ a) := hC_pd.inv.posSemidef.dotProduct_mulVec_nonneg a
  rw [ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian hm hRand hCase1 hGauss,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hv_nn hquad_nn))))]

/-- Closed-form infinite-horizon Gaussian privacy leakage under rank preservation: under a
neighbor choice $m$, `IsPPACRandomness`, `IsPPACGaussian`, and rank preservation at
`r = (ppacInformativeSeq G m W i).length`, the asymptotic privacy leakage $\pi_i^{(j)}(\infty)$
equals `ENNReal.ofReal ((1 / 2) * log (1 + σ_j^2 * (a ⬝ᵥ (C⁻¹ *ᵥ a))))`. Omitting `j ≠ i` and
`2 ≤ Fintype.card V` strictly generalizes the restricted statement. -/
theorem ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) {i j : V}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeSeq G m W i).length).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length).rank)
    (hGauss : IsPPACGaussian G m u η P) :
    let r := (ppacInformativeSeq G m W i).length
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    ppacPrivacyLeakageInf G m W u η P i j =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) := by
  dsimp only
  let r := (ppacInformativeSeq G m W i).length
  simpa only [← ppacInformativeSubmatrix_eq_of (G := G) m W i j r] using
    ppacPrivacyLeakageInf_eq_of_span_eq_of_isPPACGaussian hm hRand hGauss
      (linearIndependent_ppacInformativeMatrix_rows G m W i r)
      (span_range_ppacObsInfRow_eq G m W i) (rank_of_ppacInformativeMatrix_eq hCase1)

/-- Under a neighbor choice $m$, `IsPPACRandomness`, `IsPPACGaussian`, and rank preservation at
`r = (ppacInformativeSeq G m W i).length`, $\pi_i^{(j)}(\infty)$ is strictly finite (`≠ ⊤`). -/
theorem ppacPrivacyLeakageInf_ne_top_of_case1_of_isPPACGaussian (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) {i j : V}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeSeq G m W i).length).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length).rank)
    (hGauss : IsPPACGaussian G m u η P) :
    ppacPrivacyLeakageInf G m W u η P i j ≠ ⊤ := by
  rw [ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian hm hRand hCase1 hGauss]
  exact ENNReal.ofReal_ne_top

/-- Real-valued `.toReal` closed form for the infinite-horizon Gaussian privacy leakage under rank
preservation at `r = (ppacInformativeSeq G m W i).length`. -/
theorem toReal_ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) {i j : V}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeSeq G m W i).length).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length).rank)
    (hGauss : IsPPACGaussian G m u η P) :
    let r := (ppacInformativeSeq G m W i).length
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    (ppacPrivacyLeakageInf G m W u η P i j).toReal =
      (1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a))) := by
  dsimp only
  let r := (ppacInformativeSeq G m W i).length
  let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
  let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
    (ppacInformativeSubmatrix G m W i j r)ᵀ
  have hC_pd : C.PosDef := posDef_ppacInformativeCov hRand hGauss hCase1
  have hv_nn := (ppacPrivateVar_pos_of_isPPACGaussian hRand hGauss j).le
  have hquad_nn : 0 ≤ a ⬝ᵥ (C⁻¹ *ᵥ a) := hC_pd.inv.posSemidef.dotProduct_mulVec_nonneg a
  rw [ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian hm hRand hCase1 hGauss,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity)
      (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hv_nn hquad_nn))))]

end SingleSpace

/-- Noise-variance monotonicity of finite-horizon privacy leakage: under rank preservation and
Gaussian PPAC randomness, increasing the variances of the pure-noise fragments and other users'
private values (`s ≠ Sum.inl j`) while keeping `ppacPrivateVar u P j` nonincreasing monotonically
decreases `ppacPrivacyLeakage G m W u η P i j t`. -/
theorem ppacPrivacyLeakage_le_of_ppacSourceVar_ge {m : V → V} (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ : Ω₁ → V → ℝ} {η₁ : Ω₁ → PPACNoiseIdx G m → ℝ} {P₁ : Measure Ω₁}
    {u₂ : Ω₂ → V → ℝ} {η₂ : Ω₂ → PPACNoiseIdx G m → ℝ} {P₂ : Measure Ω₂}
    (hRand₁ : IsPPACRandomness G m u₁ η₁ P₁) (hGauss₁ : IsPPACGaussian G m u₁ η₁ P₁)
    (hRand₂ : IsPPACRandomness G m u₂ η₂ P₂) (hGauss₂ : IsPPACGaussian G m u₂ η₂ P₂)
    {i j : V} {t : ℕ}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank)
    (huj : ppacPrivateVar u₂ P₂ j ≤ ppacPrivateVar u₁ P₁ j)
    (hle : ∀ s : { s : PPACSourceIdx G m // s ≠ Sum.inl j },
      ppacSourceVar G m u₁ η₁ P₁ s.1 ≤ ppacSourceVar G m u₂ η₂ P₂ s.1) :
    ppacPrivacyLeakage G m W u₂ η₂ P₂ i j t ≤ ppacPrivacyLeakage G m W u₁ η₁ P₁ i j t := by
  let r := ppacInformativeCount G m W i t
  rw [ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs G hm hRand₂ W i j t,
    ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs G hm hRand₁ W i j t,
    ppacInformativeObsRV_eq_mulVec hm W u₂ η₂ i r,
    ppacInformativeObsRV_eq_mulVec hm W u₁ η₁ i r]
  exact mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge hRand₁ hGauss₁ hRand₂ hGauss₂
    (linearIndependent_ppacInformativeMatrix_rows G m W i r)
    (rank_of_ppacInformativeMatrix_eq hCase1) huj hle

/-- Noise-variance monotonicity of infinite-horizon privacy leakage: under rank preservation at
`r = (ppacInformativeSeq G m W i).length` and Gaussian PPAC randomness, increasing the variances of
all non-`j` randomness sources while keeping `ppacPrivateVar u P j` nonincreasing monotonically
decreases `ppacPrivacyLeakageInf G m W u η P i j`. -/
theorem ppacPrivacyLeakageInf_le_of_ppacSourceVar_ge {m : V → V} (hm : IsNeighborChoice G m)
    {W : Matrix V V ℝ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ : Ω₁ → V → ℝ} {η₁ : Ω₁ → PPACNoiseIdx G m → ℝ} {P₁ : Measure Ω₁}
    {u₂ : Ω₂ → V → ℝ} {η₂ : Ω₂ → PPACNoiseIdx G m → ℝ} {P₂ : Measure Ω₂}
    (hRand₁ : IsPPACRandomness G m u₁ η₁ P₁) (hGauss₁ : IsPPACGaussian G m u₁ η₁ P₁)
    (hRand₂ : IsPPACRandomness G m u₂ η₂ P₂) (hGauss₂ : IsPPACGaussian G m u₂ η₂ P₂)
    {i j : V}
    (hCase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeSeq G m W i).length).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length).rank)
    (huj : ppacPrivateVar u₂ P₂ j ≤ ppacPrivateVar u₁ P₁ j)
    (hle : ∀ s : { s : PPACSourceIdx G m // s ≠ Sum.inl j },
      ppacSourceVar G m u₁ η₁ P₁ s.1 ≤ ppacSourceVar G m u₂ η₂ P₂ s.1) :
    ppacPrivacyLeakageInf G m W u₂ η₂ P₂ i j ≤ ppacPrivacyLeakageInf G m W u₁ η₁ P₁ i j := by
  let r := (ppacInformativeSeq G m W i).length
  rw [ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs G hm hRand₂ W i j,
    ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs G hm hRand₁ W i j,
    ppacInformativeObsRV_eq_mulVec hm W u₂ η₂ i r,
    ppacInformativeObsRV_eq_mulVec hm W u₁ η₁ i r]
  exact mutualInfoRV_mulVec_ppacSourceRV_le_of_ppacSourceVar_ge hRand₁ hGauss₁ hRand₂ hGauss₂
    (linearIndependent_ppacInformativeMatrix_rows G m W i r)
    (rank_of_ppacInformativeMatrix_eq hCase1) huj hle

end Case1GaussianLeakage

/-! ### 2. Generalized-Leaf-Free Rank Preservation and Sharp Graph-Privacy Equivalence -/

section GraphPrivacyEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Informative matrix rank preservation without generalized leaves: if `G` contains no
generalized leaf (`¬ HasGeneralizedLeaf G`), then for every pair of distinct vertices `i ≠ j`,
every map `m : V → V`, every consensus matrix `W : Matrix V V ℝ`, and every `r : ℕ`, removing
column `Sum.inl j` from `ppacInformativeMatrix G m W i r` preserves its rank:
`(ppacInformativeSubmatrix G m W i j r).rank = (ppacInformativeMatrix G m W i r).rank`. Omitting
graph connectivity strictly generalizes the connected statement because `¬ HasGeneralizedLeaf G`
already rules out isolated vertices whenever `i ≠ j`. -/
theorem rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf (hno : ¬ HasGeneralizedLeaf G)
    {i j : V} (hij : i ≠ j) (m : V → V) (W : Matrix V V ℝ) (r : ℕ) :
    (ppacInformativeSubmatrix G m W i j r).rank = (ppacInformativeMatrix G m W i r).rank := by
  have hr := rank_submatrix_compl_eq_of_not_hasGeneralizedLeaf hno hij m W
    (fun idx : { idx : Fin (ppacInformativeSeq G m W i).length // idx.1 < r } ↦
      (ppacInformativeSeq G m W i)[idx.1])
  dsimp only at hr
  have hM := ppacInformativeMatrix_def G m W i r
  have hsub : ppacInformativeSubmatrix G m W i j r =
      Matrix.of fun row (c : { c : PPACSourceIdx G m // c ≠ Sum.inl j }) ↦
        (Matrix.of (Sum.elim (ppacPrepMatrix G m i) fun idx :
            { idx : Fin (ppacInformativeSeq G m W i).length // idx.1 < r } ↦
          ppacCoeffVec G m W (ppacInformativeSeq G m W i)[idx.1].1.1
            (ppacInformativeSeq G m W i)[idx.1].2)) row c.1 := by
    rw [← hM]
    exact ppacInformativeSubmatrix_eq_of (G := G) m W i j r
  exact (congrArg Matrix.rank hsub).trans (hr.trans (congrArg Matrix.rank hM.symm))

section NoGeneralizedLeafGaussian
variable {m : V → V} {W : Matrix V V ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}

/-- On a graph without generalized leaves, for any distinct vertices `i ≠ j` and any `r : ℕ`, the
informative complement covariance matrix is positive definite under Gaussian PPAC randomness. -/
theorem posDef_ppacInformativeCov_of_not_hasGeneralizedLeaf (hno : ¬ HasGeneralizedLeaf G)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) (r : ℕ) :
    (ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ).PosDef :=
  posDef_ppacInformativeCov hRand hGauss
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W r)

/-- Unconditional finite-horizon Gaussian privacy formula without generalized leaves: when
`¬ HasGeneralizedLeaf G`, `hm : IsNeighborChoice G m`, `IsPPACRandomness`, `IsPPACGaussian`, and
`i ≠ j`, `ppacPrivacyLeakage G m W u η P i j t` is given directly by the closed-form logarithmic
expression at `r = ppacInformativeCount G m W i t`. -/
theorem ppacPrivacyLeakage_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) (t : ℕ) :
    let r := ppacInformativeCount G m W i t
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    ppacPrivacyLeakage G m W u η P i j t =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) :=
  ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian hm hRand
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) hGauss

/-- Finiteness (`≠ ⊤`) of `ppacPrivacyLeakage G m W u η P i j t` for all `i ≠ j` and `t : ℕ` on a
graph without generalized leaves under Gaussian PPAC randomness. -/
theorem ppacPrivacyLeakage_ne_top_of_not_hasGeneralizedLeaf_of_isPPACGaussian
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) (t : ℕ) :
    ppacPrivacyLeakage G m W u η P i j t ≠ ⊤ :=
  ppacPrivacyLeakage_ne_top_of_case1_of_isPPACGaussian hm hRand
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) hGauss

/-- Real-valued `.toReal` formula for `ppacPrivacyLeakage G m W u η P i j t` on a graph without
generalized leaves under Gaussian PPAC randomness. -/
theorem toReal_ppacPrivacyLeakage_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) (t : ℕ) :
    let r := ppacInformativeCount G m W i t
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    (ppacPrivacyLeakage G m W u η P i j t).toReal =
      (1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a))) :=
  toReal_ppacPrivacyLeakage_eq_of_case1_of_isPPACGaussian hm hRand
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) hGauss

/-- Unconditional infinite-horizon Gaussian privacy formula without generalized leaves: when
`¬ HasGeneralizedLeaf G`, `hm : IsNeighborChoice G m`, `IsPPACRandomness`, `IsPPACGaussian`, and
`i ≠ j`, `ppacPrivacyLeakageInf G m W u η P i j` equals the closed-form logarithmic expression at
`r = (ppacInformativeSeq G m W i).length`. -/
theorem ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) :
    let r := (ppacInformativeSeq G m W i).length
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    ppacPrivacyLeakageInf G m W u η P i j =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) :=
  ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian hm hRand
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) hGauss

/-- Finiteness (`≠ ⊤`) of `ppacPrivacyLeakageInf G m W u η P i j` for all `i ≠ j` on a graph
without generalized leaves under Gaussian PPAC randomness. -/
theorem ppacPrivacyLeakageInf_ne_top_of_not_hasGeneralizedLeaf_of_isPPACGaussian
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) :
    ppacPrivacyLeakageInf G m W u η P i j ≠ ⊤ :=
  ppacPrivacyLeakageInf_ne_top_of_case1_of_isPPACGaussian hm hRand
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) hGauss

/-- Real-valued `.toReal` formula for `ppacPrivacyLeakageInf G m W u η P i j` on a graph without
generalized leaves under Gaussian PPAC randomness. -/
theorem toReal_ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) :
    let r := (ppacInformativeSeq G m W i).length
    let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
    let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
      (ppacInformativeSubmatrix G m W i j r)ᵀ
    (ppacPrivacyLeakageInf G m W u η P i j).toReal =
      (1 / 2 : ℝ) * Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a))) :=
  toReal_ppacPrivacyLeakageInf_eq_of_case1_of_isPPACGaussian hm hRand
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _) hGauss

/-- Strict positivity of asymptotic Gaussian privacy leakage on connected graphs: on a connected
graph without generalized leaves, with `hm : IsNeighborChoice G m`, entrywise nonnegative `W`
sharing off-diagonal support with `G.adjMatrix ℝ`, and Gaussian PPAC randomness, the real-valued
asymptotic leakage `(ppacPrivacyLeakageInf G m W u η P i j).toReal` is strictly positive for every
pair `i ≠ j` (showing that the logarithm argument strictly exceeds `1`). -/
theorem toReal_ppacPrivacyLeakageInf_pos_of_not_hasGeneralizedLeaf (hconn : G.Connected)
    (hno : ¬ HasGeneralizedLeaf G) (hm : IsNeighborChoice G m)
    (hW_nonneg : ∀ a b, 0 ≤ W a b) (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ))
    (hRand : IsPPACRandomness G m u η P) (hGauss : IsPPACGaussian G m u η P)
    {i j : V} (hij : i ≠ j) :
    0 < (ppacPrivacyLeakageInf G m W u η P i j).toReal := by
  let r := (ppacInformativeSeq G m W i).length
  let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
  have hC_pd := posDef_ppacInformativeCov_of_not_hasGeneralizedLeaf (W := W) hno hRand hGauss
    hij r
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    let proj_j : (PPACSourceIdx G m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inl j)
    have hker_inf : Submodule.span ℝ (Set.range (ppacInformativeMatrix G m W i r)) ≤
        LinearMap.ker proj_j := Submodule.span_le.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ congrFun ha0 s
    rw [← span_range_ppacObsInfRow_eq G m W i] at hker_inf
    let row₀ : PPACObsInfRowIdx G m i := Sum.inr (⟨m i, hm.adj i⟩, G.dist (m i) (m j))
    have hzero : ppacObsInfRow G m W i row₀ (Sum.inl j) = 0 :=
      hker_inf (Submodule.subset_span ⟨row₀, rfl⟩)
    rw [ppacObsInfRow_inr, ppacCoeffVec_inl] at hzero
    exact (ppacAlpha_dist_pos hconn hW_nonneg hW_supp (m i) j).ne' hzero
  have hquad_pos : 0 < a ⬝ᵥ ((ppacInformativeSubmatrix G m W i j r *
      ppacSourceComplCov G m u η P j * (ppacInformativeSubmatrix G m W i j r)ᵀ)⁻¹ *ᵥ a) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hC_pd.inv).2 ha_ne
  have hv_pos := ppacPrivateVar_pos_of_isPPACGaussian hRand hGauss j
  rw [toReal_ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian hno hm hRand
    hGauss hij]
  exact mul_pos (by positivity) (Real.log_pos (lt_add_of_pos_right 1 (mul_pos hv_pos hquad_pos)))

end NoGeneralizedLeafGaussian

/-- On a generalized leaf with head `j` and tail `i` under a neighbor choice `m`, node `i` can
deterministically recover `u_j` from `ppacObsRV G m W u η i t` at every horizon `t : ℕ` (already
using only the `t = 0` components). -/
theorem canDeterministicallyRecover_of_isGeneralizedLeaf {m : V → V} (hm : IsNeighborChoice G m)
    {j i : V} (hleaf : IsGeneralizedLeaf G j i) (W : Matrix V V ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ)
    (P : Measure Ω) (t : ℕ) :
    CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P := by
  obtain ⟨w, hw⟩ := exists_linear_recovery_obsZero_of_isGeneralizedLeaf hm hleaf
  let proj0 : PPACObsRowIdx G m i 0 → PPACObsRowIdx G m i t :=
    Sum.map id (Prod.map id fun _ ↦ (0 : Fin (t + 1)))
  have hf_meas : Measurable (fun d : PPACObsRowIdx G m i t → ℝ ↦ w ⬝ᵥ (d ∘ proj0)) :=
    Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (measurable_pi_apply (proj0 r))
  refine canDeterministicallyRecover_iff.mpr
    ⟨fun d ↦ w ⬝ᵥ (d ∘ proj0), hf_meas, Filter.Eventually.of_forall fun ω ↦ ?_⟩
  have hd : (ppacObsRV G m W u η i t ω) ∘ proj0 = ppacObsVec G m W (u ω) (η ω) i 0 :=
    funext fun
      | Sum.inl r => by simp [proj0]
      | Sum.inr ⟨ℓ, k⟩ => by fin_cases k; simp [proj0]
  dsimp only
  rw [hd]
  exact hw W (u ω) (η ω)

/-- Sharp graph-theoretic equivalence for deterministic privacy: under a neighbor choice `m` and
the continuous PPAC randomness model `IsPPACRandomness`, `G` contains no generalized leaf if and
only if for every distinct pair of vertices `i ≠ j` and every iteration `t : ℕ`, node `i` cannot
deterministically recover `u_j` from `ppacObsRV G m W u η i t`. -/
theorem not_hasGeneralizedLeaf_iff_forall_not_canDeterministicallyRecover {m : V → V}
    (hm : IsNeighborChoice G m) {Ω : Type*} [MeasurableSpace Ω] {u : Ω → V → ℝ}
    {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω} (hRand : IsPPACRandomness G m u η P)
    (W : Matrix V V ℝ) :
    ¬ HasGeneralizedLeaf G ↔
      ∀ i j : V, i ≠ j → ∀ t : ℕ,
        ¬ CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P := by
  refine ⟨fun hno i j hij t ↦ not_canDeterministicallyRecover_of_case1 G hm hRand W i j t
    (rank_ppacInformativeSubmatrix_eq_of_not_hasGeneralizedLeaf hno hij m W _),
    fun hall hhas ↦ ?_⟩
  obtain ⟨j, i, hleaf⟩ := (hasGeneralizedLeaf_iff G).mp hhas
  exact hall i j ((isGeneralizedLeaf_iff G j i).mp hleaf).1 0
    (canDeterministicallyRecover_of_isGeneralizedLeaf hm hleaf W u η P 0)

end GraphPrivacyEquivalence

/-! ### 3. Unified Synthesis of Privacy and Convergence Guarantees -/

section MainSynthesis

/-- Unified PPAC privacy-and-convergence synthesis: on a connected finite graph `G` equipped with
a neighbor choice `m`, an entrywise nonnegative consensus matrix `W` sharing off-diagonal support
with `G.adjMatrix ℝ`, and independent continuous $L^2(P)$ randomness sources `(u, η)`, all four
main conclusions hold simultaneously:
1. Finite-horizon information stabilization and two-sided time bounds: for each node `i`,
   $\pi_i^{(j)}(t)$ and $\pi_i^{(j)}(\infty)$ reduce to the finite informative sequence, stabilize
   for all `t ≥ ppacLastInformativeTime G m W i`, and $t_k$ satisfies
   `r(G) - 2 ≤ ecc_G(i) - 2 ≤ t_k ≤ deg(μ_W) - 1 ≤ |V| - 1`.
2. Generalized-leaf failure: if `IsGeneralizedLeaf G j i`, node `i` linearly recovers $u_j$
   already at `t = 0` and $\pi_i^{(j)}(t) = \pi_i^{(j)}(\infty) = \top$ for all `t`.
3. Sharp deterministic-privacy equivalence and Gaussian closed-form leakage:
   `¬ HasGeneralizedLeaf G` holds if and only if no node `i` deterministically recovers any $u_j$
   (`i ≠ j`) at any time `t`; when the sources are Gaussian and `¬ HasGeneralizedLeaf G`, both
   $\pi_i^{(j)}(t)$ and $\pi_i^{(j)}(\infty)$ equal their closed-form logarithmic formulas with
   positive definite complement covariance, and $(\pi_i^{(j)}(\infty)).\mathrm{toReal} > 0$.
4. Exact consensus limit, deflated spectral-radius rate, and logarithmic expected convergence
   time: `ppacState G m W u₀ η₀ t → Matrix.consensusVec u₀` for all `(u₀, η₀)`, the supremum
   asymptotic rate equals `(W - Matrix.completeConsensus V).realSpectralRadius`, and the
   convergence time is `P`-integrable for all `ε > 0` with
   $\mathbb{E}[t_\varepsilon] =
   \mathcal{O}(\log((1 + \mu_{\max}^2 + \sigma_{\max}^2) / \varepsilon))$ as
   $\varepsilon \to 0^+$. -/
theorem ppac_main_theorem {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {m : V → V}
    (hm : IsNeighborChoice G m) {W : Matrix V V ℝ} (hW : W.IsConsensusMatrix)
    (hW_nonneg : ∀ a b, 0 ≤ W a b) (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ))
    {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}
    (hRand : IsPPACRandomness G m u η P) (hL2 : HasPPACFiniteSecondMoments G m u η P) :
    (∀ i : V,
      (∀ j : V, ∀ t : ℕ, ppacPrivacyLeakage G m W u η P i j t =
        mutualInfoRV (ppacInformativeObsRV G m W u η i (ppacInformativeCount G m W i t))
          (fun ω ↦ u ω j) P) ∧
      (∀ j : V, ppacPrivacyLeakageInf G m W u η P i j =
        mutualInfoRV (ppacInformativeObsRV G m W u η i (ppacInformativeSeq G m W i).length)
          (fun ω ↦ u ω j) P) ∧
      (∀ j : V, ∀ t : ℕ, ppacLastInformativeTime G m W i ≤ t →
        ppacPrivacyLeakageInf G m W u η P i j = ppacPrivacyLeakage G m W u η P i j t) ∧
      (((G.radius.toNat : ℤ) - 2) ≤ ((G.eccent i).toNat : ℤ) - 2 ∧
        ((G.eccent i).toNat : ℤ) - 2 ≤ (ppacLastInformativeTime G m W i : ℤ)) ∧
      (1 ≤ (minpoly ℝ W).natDegree ∧
        ppacLastInformativeTime G m W i ≤ (minpoly ℝ W).natDegree - 1 ∧
        (minpoly ℝ W).natDegree - 1 ≤ Fintype.card V - 1)) ∧
    (∀ j i : V, IsGeneralizedLeaf G j i →
      (∃ w : PPACObsRowIdx G m i 0 → ℝ, ∀ (u₀ : V → ℝ) (η₀ : PPACNoiseIdx G m → ℝ),
        w ⬝ᵥ ppacObsVec G m W u₀ η₀ i 0 = u₀ j) ∧
      CanDeterministicallyRecover (ppacObsRV G m W u η i 0) (fun ω ↦ u ω j) P ∧
      (∀ t : ℕ, ppacPrivacyLeakage G m W u η P i j t = ⊤) ∧
      ppacPrivacyLeakageInf G m W u η P i j = ⊤) ∧
    ((¬ HasGeneralizedLeaf G ↔ ∀ i j : V, i ≠ j → ∀ t : ℕ,
        ¬ CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P) ∧
      (IsPPACGaussian G m u η P → ¬ HasGeneralizedLeaf G → ∀ i j : V, i ≠ j →
        (∀ t : ℕ,
          let r := ppacInformativeCount G m W i t
          let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
          let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
            (ppacInformativeSubmatrix G m W i j r)ᵀ
          C.PosDef ∧ ppacPrivacyLeakage G m W u η P i j t =
            ENNReal.ofReal ((1 / 2 : ℝ) *
              Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a))))) ∧
        (let r := (ppacInformativeSeq G m W i).length
         let a := fun s ↦ ppacInformativeMatrix G m W i r s (Sum.inl j)
         let C := ppacInformativeSubmatrix G m W i j r * ppacSourceComplCov G m u η P j *
           (ppacInformativeSubmatrix G m W i j r)ᵀ
         C.PosDef ∧ ppacPrivacyLeakageInf G m W u η P i j =
           ENNReal.ofReal ((1 / 2 : ℝ) *
             Real.log (1 + ppacPrivateVar u P j * (a ⬝ᵥ (C⁻¹ *ᵥ a)))) ∧
         0 < (ppacPrivacyLeakageInf G m W u η P i j).toReal))) ∧
    ((∀ (u₀ : V → ℝ) (η₀ : PPACNoiseIdx G m → ℝ),
        Tendsto (fun t : ℕ ↦ ppacState G m W u₀ η₀ t) atTop (nhds (Matrix.consensusVec u₀))) ∧
      sSup ((fun p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) ↦
          Matrix.consensusAsymptoticRate W (ppacInit G m p.1 p.2)) ''
        { p : (V → ℝ) × (PPACNoiseIdx G m → ℝ) |
          ppacInit G m p.1 p.2 ≠ Matrix.consensusVec p.1 }) =
        (W - Matrix.completeConsensus V).realSpectralRadius ∧
      (∀ {ε : ℝ}, 0 < ε → Integrable (fun ω ↦ (ppacConvTimeRV G m W u η ε ω : ℝ)) P) ∧
      ((fun ε : ℝ ↦ ∫ ω, (ppacConvTimeRV G m W u η ε ω : ℝ) ∂P) =O[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ Real.log ((1 + ppacMeanMax G m u η P ^ 2 + ppacVarMax G m u η P) / ε))) := by
  have hneV : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hneV
  have hntV : Nontrivial V := ⟨⟨m v₀, v₀, hm.ne v₀⟩⟩
  refine ⟨fun i ↦ ⟨fun j t ↦ ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs G hm hRand W i j t,
      fun j ↦ ppacPrivacyLeakageInf_eq_mutualInfoRV_informativeObs G hm hRand W i j,
      fun j t ht ↦ ppacPrivacyLeakageInf_eq_ppacPrivacyLeakage_of_ge G hm hRand W i j ht,
      eccent_sub_two_le_ppacLastInformativeTime hconn hm hW_nonneg hW_supp i,
      ppacLastInformativeTime_le_natDegree_minpoly_sub_one G m W i⟩,
    fun j i hleaf ↦ ⟨let ⟨w, hw⟩ := exists_linear_recovery_obsZero_of_isGeneralizedLeaf hm hleaf
        ⟨w, fun u₀ η₀ ↦ hw W u₀ η₀⟩,
      canDeterministicallyRecover_of_isGeneralizedLeaf hm hleaf W u η P 0,
      ppacPrivacyLeakage_eq_top_of_isGeneralizedLeaf hm hleaf hRand W,
      ppacPrivacyLeakageInf_eq_top_of_isGeneralizedLeaf hm hleaf hRand W⟩,
    ⟨not_hasGeneralizedLeaf_iff_forall_not_canDeterministicallyRecover hm hRand W,
      fun hGauss hno i j hij ↦ ⟨fun t ↦
          ⟨posDef_ppacInformativeCov_of_not_hasGeneralizedLeaf hno hRand hGauss hij _,
            ppacPrivacyLeakage_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian hno hm hRand
              hGauss hij t⟩,
        posDef_ppacInformativeCov_of_not_hasGeneralizedLeaf hno hRand hGauss hij _,
        ppacPrivacyLeakageInf_eq_of_not_hasGeneralizedLeaf_of_isPPACGaussian hno hm hRand
          hGauss hij,
        toReal_ppacPrivacyLeakageInf_pos_of_not_hasGeneralizedLeaf hconn hno hm hW_nonneg
          hW_supp hRand hGauss hij⟩⟩,
    tendsto_ppacState_consensusVec G hm hW,
    sSup_ppac_consensusAsymptoticRate_eq_realSpectralRadius G hm Fintype.one_lt_card hW.mulVec_one
      hW.transpose_mulVec_one,
    fun {ε} hε ↦ integrable_ppacConvTimeRV G hm hW hRand hL2 hε,
    integral_ppacConvTimeRV_isBigO G hm hW hRand hL2⟩

end MainSynthesis

end Papers.arxiv_2202_09398
