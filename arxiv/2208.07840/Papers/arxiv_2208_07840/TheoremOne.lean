module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_07840.ErgodicRateAnalysis
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Theorem 1, Remark 1, and Ideal-Hardware Specialization

This module formalizes Section III, Theorem 1 (`\label{thm_appro}`, Eq. (12)) and Remark 1
(`\label{remark1}`, Eqs. (13)–(14)) together with the UPA spatial-correlation specialization, the
combined Lemma 1 + Theorem 1 power-balance specialization, and the ideal-hardware specialization
($\bm{\Phi} = \mathbf{I}_N$, $\kappa = 1$) for `arXiv:2208.07840v1`. All results use only standard
Lean axioms.

The printed index-discrepancy counterexamples for `WCL.tex:166` and the explicit canonical product
probability space witness simultaneously satisfying all hypotheses of Lemma 1 and Theorem 1 reside
in `Papers.arxiv_2208_07840.TheoremOneWitness`.

## Source correspondence

* Section III, Theorem 1, Eq. (12):
  `thm_approxErgodicRate_eq`, `thm_approxErgodicRate_spatialCorrelation_eq`,
  `thm_approxErgodicRate_of_powerBalance_eq`, `thm_approxErgodicSumRate_eq`.
* Section III, Remark 1, Eqs. (13)–(14): `approxErgodicRate_passive_specialization`,
  `approxErgodicRatePassive_noRis_specialization`, `approxErgodicRate_noRis_specialization`.
* Section III, line 184 (ideal hardware $\bm{\Phi} = \mathbf{I}_N$, $\kappa = 1$):
  `phaseNoiseMatrix_zero`, `integral_norm_sq_compositeChannel_ideal_eq`,
  `thm_approxErgodicRate_idealHardware_eq`.

## Formalization notes

In `WCL.tex:166` (Theorem 1), the printed formula for $\Omega_{i,j}$ writes
$+\gamma_{B,j} L_{\zeta_i^a, \zeta_i^e}$ with subscript $i$ instead of $j$, whereas
Appendix A Eqs. (24) and (28) (`WCL.tex:319, 337`) derive
$+\gamma_{B,j} L_{\zeta_j^a, \zeta_j^e}$. This module establishes the Appendix A formula
in `thm_approxErgodicRate_eq`, while the explicit counterexamples to the printed formula reside in
`Papers.arxiv_2208_07840.TheoremOneWitness`.
-/

public section

namespace Papers.arxiv_2208_07840

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Theorem 1: Closed-Form Approximate Ergodic Rate and Sum Rate -/

/-- Section III, Theorem 1, Eq. (12):
substituting the genuine Bochner second-moment evaluations $\mathbb{E}[|g_{i,j}|^2]$ and
$\mathbb{E}[\|\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\|^2]$ into `analyticalRateApprox`
yields the closed-form approximate ergodic rate $\tilde{R}_j$. -/
theorem thm_approxErgodicRate_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P α β γ_A γ_B : Fin K → ℝ)
    (γ_dir σ_dir : Fin K → Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hγA : ∀ i, 0 ≤ γ_A i) (hγB : ∀ j, 0 ≤ γ_B j)
    (hγ_dir : ∀ i j, 0 ≤ γ_dir i j)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Fin K → Ω → Fin N → ℂ}
    {θ_tilde : Ω → Fin N → ℝ}
    {h_dir : Fin K → Fin K → Ω → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : ∀ j,
      HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_dir : ∀ i j,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : ∀ i j,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_B : ∀ i j, IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_θ : ∀ i j, IndepFun θ_tilde (h_dir i j) μ)
    (j : Fin K) :
    analyticalRateApprox P
      (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
        (reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
        (reflectingChannelVec (α i) (γ_A i)
          (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
        (h_dir i j' ω)‖ ^ 2 ∂μ)
      (fun j' ↦ ∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
      σ_F σ_static j =
    approxErgodicRate N P η
      (fun i j' ↦ omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
        (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ
          (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (φ_a i) (φ_e i))
        (lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ))
      (fun i j' ↦ crossCoeff (vonMisesKappa κ_theta) (σ_dir i j')
        (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
      (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      σ_dir β σ_F σ_static j := by
  have hg_eq : ∀ i j' : Fin K,
      (∫ ω, ‖compositeChannel η θ (θ_tilde ω)
          (reflectingChannelVec (β j') (γ_B j')
            (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
          (reflectingChannelVec (α i) (γ_A i)
            (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
          (h_dir i j' ω)‖ ^ 2 ∂μ) =
        η ^ 2 * omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
            (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ
              (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
            (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
              (ζ_a j') (ζ_e j'))
            (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
              (φ_a i) (φ_e i))
            (lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ) +
          2 * η * crossCoeff (vonMisesKappa κ_theta) (σ_dir i j')
            (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j') *
            upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j') +
          (σ_dir i j') ^ 2 :=
    fun i j' ↦ integral_norm_sq_compositeChannel_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e i j'
      (hα i) (hβ j') (hγA i) (hγB j') (hγ_dir i j') hR_psd hR_symm hR_diag hκ
      (hg_tilde_A i) (hg_tilde_B j') hθ_indep hθ_law (hh_dir i j')
      (h_ind_A i j') (h_ind_B i j') (h_ind_θ i j')
  have hnoise_eq : ∀ j' : Fin K,
      (∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ) =
        η ^ 2 * (N : ℝ) * β j' :=
    fun j' ↦ integral_dynamicNoiseChannelNormSq_eq N_H d_H d_V lam ζ_a ζ_e j' η θ θ_tilde
      (hβ j') (hγB j') hR_psd hR_diag (hg_tilde_B j')
  rw [analyticalRateApprox_def, approxErgodicRate_def]
  simp_rw [hg_eq, hnoise_eq]

/-- Section III, Theorem 1, Eq. (12) specialized directly to the isotropic-scattering UPA spatial
correlation matrix $\mathbf{R}$ (`spatialCorrelationMatrix N N_H d_H d_V lam`) for any wavelength
$\lambda > 0$, discharging the positive-semidefiniteness, symmetry, and unit-diagonal conditions
via `posSemidef_spatialCorrelationMatrix_complex`, `spatialCorrelationEntry_comm`, and
`spatialCorrelationMatrix_diag`. -/
theorem thm_approxErgodicRate_spatialCorrelation_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V : ℝ) {lam : ℝ} (hlam : 0 < lam) (η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P α β γ_A γ_B : Fin K → ℝ)
    (γ_dir σ_dir : Fin K → Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hγA : ∀ i, 0 ≤ γ_A i) (hγB : ∀ j, 0 ≤ γ_B j)
    (hγ_dir : ∀ i j, 0 ≤ γ_dir i j)
    {g_tilde_A g_tilde_B : Fin K → Ω → Fin N → ℂ}
    {θ_tilde : Ω → Fin N → ℝ}
    {h_dir : Fin K → Fin K → Ω → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i)
        (properComplexGaussianMeasure 0
          ((spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal)) μ)
    (hg_tilde_B : ∀ j,
      HasLaw (g_tilde_B j)
        (properComplexGaussianMeasure 0
          ((spatialCorrelationMatrix N N_H d_H d_V lam).map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_dir : ∀ i j,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : ∀ i j,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_B : ∀ i j, IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_θ : ∀ i j, IndepFun θ_tilde (h_dir i j) μ)
    (j : Fin K) :
    analyticalRateApprox P
      (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
        (reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
        (reflectingChannelVec (α i) (γ_A i)
          (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
        (h_dir i j' ω)‖ ^ 2 ∂μ)
      (fun j' ↦ ∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
      σ_F σ_static j =
    approxErgodicRate N P η
      (fun i j' ↦ omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
        (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ
          (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
          (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q) θ
          (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta)
          (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q) θ
          (φ_a i) (φ_e i))
        (lZeroTerm (vonMisesKappa κ_theta)
          (fun p q ↦ spatialCorrelationMatrix N N_H d_H d_V lam p q) θ))
      (fun i j' ↦ crossCoeff (vonMisesKappa κ_theta) (σ_dir i j')
        (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
      (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      σ_dir β σ_F σ_static j :=
  thm_approxErgodicRate_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e P α β γ_A γ_B
    γ_dir σ_dir σ_F σ_static hα hβ hγA hγB hγ_dir
    (posSemidef_spatialCorrelationMatrix_complex N N_H d_H d_V hlam)
    (fun p q ↦ by
      rw [spatialCorrelationMatrix_apply, spatialCorrelationMatrix_apply]
      exact spatialCorrelationEntry_comm N_H d_H d_V lam p.val q.val)
    (spatialCorrelationMatrix_diag N N_H d_H d_V lam)
    hκ hg_tilde_A hg_tilde_B hθ_indep hθ_law hh_dir h_ind_A h_ind_B h_ind_θ j

/-- Combined Lemma 1 and Theorem 1 (Eqs. (11)–(12)): under the active-RIS amplification power
balance constraint `activeRisPowerBalance ... = P_R`, the analytical ergodic rate approximation
equals `approxErgodicRate` evaluated at the uniform amplification factor
$\eta = \sqrt{P_R} / \sqrt{N(\sum_{i=1}^K P_i \alpha_i + \sigma_F^2)}$. -/
theorem thm_approxErgodicRate_of_powerBalance_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam P_R η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P α β γ_A γ_B : Fin K → ℝ)
    (γ_dir σ_dir : Fin K → Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ)
    (hη : 0 ≤ η) (hPR : 0 ≤ P_R) (hN : 0 < N)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hγA : ∀ i, 0 ≤ γ_A i) (hγB : ∀ j, 0 ≤ γ_B j)
    (hγ_dir : ∀ i j, 0 ≤ γ_dir i j)
    (hden : 0 < (∑ i : Fin K, P i * α i) + σ_F ^ 2)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Fin K → Ω → Fin N → ℂ}
    {θ_tilde : Ω → Fin N → ℝ}
    {h_dir : Fin K → Fin K → Ω → ℂ}
    {n_F : Ω → Fin N → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : ∀ j,
      HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_dir : ∀ i j,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (hn_F : HasLaw n_F
      (properComplexGaussianMeasure 0 (((σ_F ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) μ)
    (h_ind_A : ∀ i j,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_B : ∀ i j, IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_θ : ∀ i j, IndepFun θ_tilde (h_dir i j) μ)
    (hbal : activeRisPowerBalance μ P η θ θ_tilde
      (fun i ω ↦ reflectingChannelVec (α i) (γ_A i)
        (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω)) n_F = P_R)
    (j : Fin K) :
    analyticalRateApprox P
      (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
        (reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
        (reflectingChannelVec (α i) (γ_A i)
          (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
        (h_dir i j' ω)‖ ^ 2 ∂μ)
      (fun j' ↦ ∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
      σ_F σ_static j =
    approxErgodicRate N P (uniformAmpFactor P_R N P α σ_F)
      (fun i j' ↦ omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
        (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ
          (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (φ_a i) (φ_e i))
        (lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ))
      (fun i j' ↦ crossCoeff (vonMisesKappa κ_theta) (σ_dir i j')
        (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
      (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      σ_dir β σ_F σ_static j := by
  have hη_eq : η = uniformAmpFactor P_R N P α σ_F :=
    lemma_uniformAmpFactor_of_powerBalance θ θ_tilde hη hPR hN hα hγA hden
      hR_psd hR_diag (fun i ↦ norm_losVecA_apply N N_H d_H d_V lam φ_a φ_e i)
      hg_tilde_A hn_F hbal
  rw [thm_approxErgodicRate_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e P α β γ_A γ_B
      γ_dir σ_dir σ_F σ_static hα hβ hγA hγB hγ_dir hR_psd hR_symm hR_diag hκ
      hg_tilde_A hg_tilde_B hθ_indep hθ_law hh_dir h_ind_A h_ind_B h_ind_θ j,
    hη_eq]

/-- Sum-rate form of Theorem 1: summing the analytical ergodic rate approximation over all
$j \in \mathrm{Fin}\,K$ yields `approxErgodicSumRate`. -/
theorem thm_approxErgodicSumRate_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P α β γ_A γ_B : Fin K → ℝ)
    (γ_dir σ_dir : Fin K → Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hγA : ∀ i, 0 ≤ γ_A i) (hγB : ∀ j, 0 ≤ γ_B j)
    (hγ_dir : ∀ i j, 0 ≤ γ_dir i j)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Fin K → Ω → Fin N → ℂ}
    {θ_tilde : Ω → Fin N → ℝ}
    {h_dir : Fin K → Fin K → Ω → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : ∀ j,
      HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_dir : ∀ i j,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : ∀ i j,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_B : ∀ i j, IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ)
    (h_ind_θ : ∀ i j, IndepFun θ_tilde (h_dir i j) μ) :
    (∑ j : Fin K, analyticalRateApprox P
      (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
        (reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
        (reflectingChannelVec (α i) (γ_A i)
          (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
        (h_dir i j' ω)‖ ^ 2 ∂μ)
      (fun j' ↦ ∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
      σ_F σ_static j) =
    approxErgodicSumRate N P η
      (fun i j' ↦ omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
        (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ
          (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (φ_a i) (φ_e i))
        (lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ))
      (fun i j' ↦ crossCoeff (vonMisesKappa κ_theta) (σ_dir i j')
        (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
      (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      σ_dir β σ_F σ_static := by
  rw [approxErgodicSumRate_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact thm_approxErgodicRate_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e P α β γ_A γ_B
    γ_dir σ_dir σ_F σ_static hα hβ hγA hγB hγ_dir hR_psd hR_symm hR_diag hκ
    hg_tilde_A hg_tilde_B hθ_indep hθ_law hh_dir h_ind_A h_ind_B h_ind_θ j

/-! ### 2. Remark 1 Specializations and Ideal-Hardware Identity ($\bm{\Phi} = \mathbf{I}_N$) -/

/-- Section III, Remark 1(1), Eq. (13):
setting $\eta = 1$ and $\sigma_F = 0$ in `approxErgodicRate` yields the passive RIS rate
`approxErgodicRatePassive`. -/
lemma approxErgodicRate_passive_specialization {K : ℕ} (N : ℕ) (P : Fin K → ℝ)
    (Ω c Υ σ_dir : Fin K → Fin K → ℝ) (β σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRate N P 1 Ω c Υ σ_dir β 0 σ_static j =
      approxErgodicRatePassive P Ω c Υ σ_dir σ_static j := by
  rw [approxErgodicRate_def, approxErgodicRatePassive_def]; simp

/-- Section III, Remark 1(2), Eq. (14):
setting $\Omega = 0$ and $\Upsilon = 0$ in `approxErgodicRatePassive` yields the no-RIS rate
`approxErgodicRateNoRis`. -/
lemma approxErgodicRatePassive_noRis_specialization {K : ℕ} (P_noRis : Fin K → ℝ)
    (c σ_dir : Fin K → Fin K → ℝ) (σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRatePassive P_noRis (fun _ _ ↦ 0) c (fun _ _ ↦ 0) σ_dir σ_static j =
      approxErgodicRateNoRis P_noRis σ_dir σ_static j := by
  rw [approxErgodicRatePassive_def, approxErgodicRateNoRis_def]; simp

/-- Section III, Remark 1(2), Eq. (14):
setting $\Omega = 0$, $\Upsilon = 0$, and $\sigma_F = 0$ in `approxErgodicRate` yields the no-RIS
rate `approxErgodicRateNoRis`. -/
lemma approxErgodicRate_noRis_specialization {K : ℕ} (N : ℕ) (P_noRis : Fin K → ℝ) (η : ℝ)
    (c σ_dir : Fin K → Fin K → ℝ) (β σ_static : Fin K → ℝ) (j : Fin K) :
    approxErgodicRate N P_noRis η (fun _ _ ↦ 0) c (fun _ _ ↦ 0) σ_dir β 0 σ_static j =
      approxErgodicRateNoRis P_noRis σ_dir σ_static j := by
  rw [approxErgodicRate_def, approxErgodicRateNoRis_def]; simp

/-- Under ideal RIS hardware ($\tilde{\bm{\theta}} = \mathbf{0}$), the diagonal phase-noise
matrix reduces to the identity matrix $\bm{\Phi} = \mathbf{I}_N$. -/
@[simp]
lemma phaseNoiseMatrix_zero {N : ℕ} :
    phaseNoiseMatrix (fun _ : Fin N ↦ (0 : ℝ)) = 1 := by
  rw [phaseNoiseMatrix_def]
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

private lemma integrable_eval_pcg_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {m : Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ} {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) μ) (n : Fin N) :
    Integrable (fun ω ↦ Z ω n) μ :=
  hZ.integrable_fun_comp
    (memLp_one_iff_integrable.mp (memLp_apply_properComplexGaussianMeasure m C n 1 (by simp)))

private lemma integral_eval_pcg_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {m : Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ} {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) μ) (n : Fin N) :
    ∫ ω, Z ω n ∂μ = m n := by
  have hmem_id : Integrable (id : (Fin N → ℂ) → Fin N → ℂ) (properComplexGaussianMeasure m C) := by
    rw [integrable_pi_iff]
    intro i
    exact memLp_one_iff_integrable.mp (memLp_apply_properComplexGaussianMeasure m C i 1 (by simp))
  have h1 : ∫ ω, Z ω n ∂μ = ∫ z, z n ∂properComplexGaussianMeasure m C :=
    hZ.integral_comp (continuous_apply n).aestronglyMeasurable
  rw [h1]
  have heval := (ContinuousLinearMap.proj (R := ℂ) n).integral_comp_comm hmem_id
  change ∫ z, (ContinuousLinearMap.proj (R := ℂ) n) (id z) ∂properComplexGaussianMeasure m C = _
  rw [heval]
  change (∫ z, z ∂properComplexGaussianMeasure m C) n = m n
  rw [integral_id_properComplexGaussianMeasure]

private lemma star_ofReal_local (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma integrable_reflectingChannelVec_mul_conj_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (α γ : ℝ)
    {C : Matrix (Fin N) (Fin N) ℂ} (g_bar : Fin N → ℂ) {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 C) μ) (p q : Fin N) :
    Integrable (fun ω ↦
      reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q)) μ := by
  set c₁ : ℂ := ((Real.sqrt (α * γ / (1 + γ)) : ℝ) : ℂ)
  set c₂ : ℂ := ((Real.sqrt (α / (1 + γ)) : ℝ) : ℂ)
  have hexp :
      (fun ω ↦ reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q)) =
      fun ω ↦ ((c₁ * g_bar p * (c₁ * star (g_bar q))) +
        (c₁ * g_bar p * c₂) * star (g_tilde ω q)) +
        ((c₂ * c₁ * star (g_bar q)) * g_tilde ω p +
          (c₂ * c₂) * (g_tilde ω p * star (g_tilde ω q))) := by
    funext ω
    simp only [reflectingChannelVec_apply, star_add, star_mul, star_ofReal_local]
    simp only [c₁, c₂]; ring
  rw [hexp]
  have h1 : Integrable (fun ω ↦ g_tilde ω p) μ := integrable_eval_pcg_local hg_tilde p
  have h2 : Integrable (fun ω ↦ star (g_tilde ω q)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_eval_pcg_local hg_tilde q)
  have h3 : Integrable (fun ω ↦ g_tilde ω p * star (g_tilde ω q)) μ :=
    hg_tilde.integrable_mul_conj_properComplexGaussianMeasure p q
  exact ((integrable_const _).add (h2.const_mul _)).add ((h1.const_mul _).add (h3.const_mul _))

private lemma integral_reflectingChannelVec_mul_conj_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (g_bar : Fin N → ℂ) {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (p q : Fin N) :
    ∫ ω, reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q) ∂μ =
      ((α / (1 + γ) : ℝ) : ℂ) * ((γ : ℂ) * (g_bar p * star (g_bar q)) + (R p q : ℂ)) := by
  set c₁ : ℝ := Real.sqrt (α * γ / (1 + γ))
  set c₂ : ℝ := Real.sqrt (α / (1 + γ))
  have h1γ : 0 < 1 + γ := by linarith
  have hc1_sq : c₁ ^ 2 = α * γ / (1 + γ) := Real.sq_sqrt (div_nonneg (mul_nonneg hα hγ) h1γ.le)
  have hc2_sq : c₂ ^ 2 = α / (1 + γ) := Real.sq_sqrt (div_nonneg hα h1γ.le)
  have hexp :
      (fun ω ↦ reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q)) =
      fun ω ↦ ((((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q))) +
        (((c₁ * c₂ : ℝ) : ℂ) * g_bar p) * star (g_tilde ω q)) +
        ((((c₁ * c₂ : ℝ) : ℂ) * star (g_bar q)) * g_tilde ω p +
          ((c₂ ^ 2 : ℝ) : ℂ) * (g_tilde ω p * star (g_tilde ω q))) := by
    funext ω
    simp only [reflectingChannelVec_apply, star_add, star_mul, star_ofReal_local,
      Complex.ofReal_pow, Complex.ofReal_mul]
    simp only [c₁, c₂]; ring
  rw [hexp]
  have h1 : Integrable (fun ω ↦ g_tilde ω p) μ := integrable_eval_pcg_local hg_tilde p
  have h2 : Integrable (fun ω ↦ star (g_tilde ω q)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_eval_pcg_local hg_tilde q)
  have h3 : Integrable (fun ω ↦ g_tilde ω p * star (g_tilde ω q)) μ :=
    hg_tilde.integrable_mul_conj_properComplexGaussianMeasure p q
  have hstar_zero : ∫ ω, star (g_tilde ω q) ∂μ = 0 := by
    change ∫ ω, Complex.conjCLE.toContinuousLinearMap (g_tilde ω q) ∂μ = 0
    rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (integrable_eval_pcg_local hg_tilde q),
      hg_tilde.integral_single_properComplexGaussianMeasure_zero q, map_zero]
  have h12 : Integrable (fun ω ↦ (((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q))) +
      (((c₁ * c₂ : ℝ) : ℂ) * g_bar p) * star (g_tilde ω q)) μ :=
    (integrable_const _).add (h2.const_mul _)
  have h34 : Integrable (fun ω ↦ (((c₁ * c₂ : ℝ) : ℂ) * star (g_bar q)) * g_tilde ω p +
      ((c₂ ^ 2 : ℝ) : ℂ) * (g_tilde ω p * star (g_tilde ω q))) μ :=
    (h1.const_mul _).add (h3.const_mul _)
  rw [integral_add (f := fun ω ↦ (((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q))) +
      (((c₁ * c₂ : ℝ) : ℂ) * g_bar p) * star (g_tilde ω q)) h12 h34,
    integral_add (f := fun _ : Ω ↦ ((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q)))
      (integrable_const _) (h2.const_mul _),
    integral_add (f := fun ω ↦ (((c₁ * c₂ : ℝ) : ℂ) * star (g_bar q)) * g_tilde ω p)
      (h1.const_mul _) (h3.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hstar_zero, hg_tilde.integral_single_properComplexGaussianMeasure_zero p,
    hg_tilde.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
    mul_zero, mul_zero, add_zero, zero_add, hc1_sq, hc2_sq]
  simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.map_apply]
  have h1γ_ne : (1 + γ : ℝ) ≠ 0 := h1γ.ne'
  have h1γ_neC : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ_ne
  push_cast
  field_simp [h1γ_neC]

private lemma posSemidef_direct_cov_local (σ_ij : ℝ) {γ_ij : ℝ} (hγ : 0 ≤ γ_ij) :
    ((((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b; simp [Matrix.conjTranspose_apply]
  · intro x
    have hnn : 0 ≤ σ_ij ^ 2 / (1 + γ_ij) := div_nonneg (sq_nonneg σ_ij) (by linarith)
    have hcalc :
        star x ⬝ᵥ ((((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ x) =
          (((σ_ij ^ 2 / (1 + γ_ij)) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.ofReal_mul]
      rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
      push_cast; rfl
    rw [hcalc]
    exact Complex.zero_le_real.mpr (mul_nonneg hnn (sq_nonneg _))

/-- Under ideal RIS hardware ($\tilde{\bm{\theta}} = \mathbf{0}$, so $\bm{\Phi} = \mathbf{I}_N$),
the genuine Bochner integral $\mathbb{E}[|g_{i,j}|^2]$ equals the $\kappa = 1$ specialization of
$\eta^2 \Omega_{i,j} + 2 \eta c_{i,j} \Upsilon_{i,j} + \sigma_{i,j}^2$. -/
theorem integral_norm_sq_compositeChannel_ideal_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {α_i β_j γ_Ai γ_Bj σ_ij γ_ij : ℝ}
    (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj) (hγ : 0 ≤ γ_ij)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {h_ij : Ω → ℂ}
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hh_ij : HasLaw (fun ω (_ : Fin 1) ↦ h_ij ω)
      (properComplexGaussianMeasure (fun _ ↦ (directLos σ_ij γ_ij : ℂ))
        (((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, h_ij ω)) μ)
    (h_ind_B : IndepFun g_tilde_B h_ij μ) :
    ∫ ω, ‖compositeChannel η θ (fun _ ↦ 0)
        (reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω))
        (reflectingChannelVec α_i γ_Ai (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A ω))
        (h_ij ω)‖ ^ 2 ∂μ =
      η ^ 2 * omegaTerm N α_i β_j γ_Ai γ_Bj
          (gammaTerm N_H d_H d_V lam 1 θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
          (lZeroTerm 1 (fun p q ↦ R p q) θ) +
        2 * η * crossCoeff 1 σ_ij α_i β_j γ_Ai γ_Bj γ_ij *
          upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) +
        σ_ij ^ 2 := by
  set g_bar_A := losVecA N N_H d_H d_V lam φ_a φ_e i
  set g_bar_B := losVecB N N_H d_H d_V lam ζ_a ζ_e j
  set g_A := fun ω ↦ reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω)
  set g_B := fun ω ↦ reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω)
  set d0 : Fin N → ℂ := fun n ↦ (η : ℂ) * Complex.exp (Complex.I * (θ n : ℂ))
  have hm_A : Measurable (fun z : Fin N → ℂ ↦ reflectingChannelVec α_i γ_Ai g_bar_A z) :=
    (continuous_pi fun n ↦ by
      have hf : (fun z : Fin N → ℂ ↦ reflectingChannelVec α_i γ_Ai g_bar_A z n) =
          fun z ↦ ((Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) : ℝ) : ℂ) * g_bar_A n +
            ((Real.sqrt (α_i / (1 + γ_Ai)) : ℝ) : ℂ) * z n :=
        funext fun z ↦ reflectingChannelVec_apply ..
      rw [hf]; fun_prop).measurable
  have hm_B : Measurable (fun z : Fin N → ℂ ↦ reflectingChannelVec β_j γ_Bj g_bar_B z) :=
    (continuous_pi fun n ↦ by
      have hf : (fun z : Fin N → ℂ ↦ reflectingChannelVec β_j γ_Bj g_bar_B z n) =
          fun z ↦ ((Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) : ℝ) : ℂ) * g_bar_B n +
            ((Real.sqrt (β_j / (1 + γ_Bj)) : ℝ) : ℂ) * z n :=
        funext fun z ↦ reflectingChannelVec_apply ..
      rw [hf]; fun_prop).measurable
  have h_ind_AB : IndepFun g_tilde_A g_tilde_B μ := h_ind_A.comp measurable_id measurable_fst
  have hind_AB : IndepFun g_A g_B μ := h_ind_AB.comp hm_A hm_B
  have hlink_sq : ∀ ω,
      ‖g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)‖ ^ 2 =
        (∑ p : Fin N, ∑ q : Fin N,
          (d0 p * star (d0 q)) *
            ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q)))).re := by
    intro ω
    set z : ℂ := g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)
    have hz : ‖z‖ ^ 2 = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hz]
    congr 1
    have hris : risOperator η θ (fun _ ↦ 0) = Matrix.diagonal d0 := by
      rw [risOperator_eq_diagonal]
      congr 1; ext n; simp [d0]
    simp only [z, hris, dotProduct, Matrix.mulVec_diagonal, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [star_mul]
    ring
  have hterm_refl : ∀ p q : Fin N,
      Integrable (fun ω ↦
        (d0 p * star (d0 q)) * ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q)))) μ ∧
      ∫ ω, (d0 p * star (d0 q)) *
          ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q))) ∂μ =
        (d0 p * star (d0 q)) *
          ((∫ ω, g_A ω p * star (g_A ω q) ∂μ) * (∫ ω, g_B ω p * star (g_B ω q) ∂μ)) := by
    intro p q
    have hm_pair : Measurable (fun x : Fin N → ℂ ↦ x p * star (x q)) :=
      (by fun_prop : Continuous (fun x : Fin N → ℂ ↦ x p * star (x q))).measurable
    have hind_pq : IndepFun (fun ω ↦ g_A ω p * star (g_A ω q))
        (fun ω ↦ g_B ω p * star (g_B ω q)) μ :=
      hind_AB.comp hm_pair hm_pair
    have hint_Apq := integrable_reflectingChannelVec_mul_conj_local α_i γ_Ai g_bar_A hg_tilde_A p q
    have hint_Bpq := integrable_reflectingChannelVec_mul_conj_local β_j γ_Bj g_bar_B hg_tilde_B p q
    have hint_prod : Integrable (fun ω ↦
        (g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q))) μ :=
      hind_pq.integrable_mul hint_Apq hint_Bpq
    refine ⟨hint_prod.const_mul _, ?_⟩
    rw [integral_const_mul, hind_pq.integral_fun_mul_eq_mul_integral
      hint_Apq.aestronglyMeasurable hint_Bpq.aestronglyMeasurable]
  have hint_refl_sum : Integrable (fun ω ↦ ∑ p : Fin N, ∑ q : Fin N,
      (d0 p * star (d0 q)) * ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q)))) μ :=
    integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ (hterm_refl p q).1
  have hint_refl : Integrable (fun ω ↦
      ‖g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)‖ ^ 2) μ := by
    simp_rw [hlink_sq]
    exact Complex.reCLM.integrable_comp hint_refl_sum
  have hint_h : Integrable (fun ω ↦ ‖h_ij ω‖ ^ 2) μ :=
    hh_ij.integrable_norm_sq_eval_properComplexGaussianMeasure 0
  have hint_h_star : Integrable (fun ω ↦ star (h_ij ω)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_eval_pcg_local hh_ij 0)
  have hmean_h_star : ∫ ω, star (h_ij ω) ∂μ = (directLos σ_ij γ_ij : ℂ) := by
    change ∫ ω, Complex.conjCLE.toContinuousLinearMap ((fun ω (_ : Fin 1) ↦ h_ij ω) ω 0) ∂μ = _
    rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (integrable_eval_pcg_local hh_ij 0),
      integral_eval_pcg_local hh_ij 0]
    simp
  have hint_gA : ∀ n, Integrable (fun ω ↦ g_A ω n) μ := by
    intro n; simp only [g_A, reflectingChannelVec_apply]
    exact (integrable_const _).add ((integrable_eval_pcg_local hg_tilde_A n).const_mul _)
  have hmean_gA : ∀ n, ∫ ω, g_A ω n ∂μ =
      ((Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) : ℝ) : ℂ) * g_bar_A n := by
    intro n; simp only [g_A, reflectingChannelVec_apply]
    rw [integral_add (integrable_const _) ((integrable_eval_pcg_local hg_tilde_A n).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      hg_tilde_A.integral_single_properComplexGaussianMeasure_zero n, mul_zero, add_zero]
  have hint_gB : ∀ n, Integrable (fun ω ↦ g_B ω n) μ := by
    intro n; simp only [g_B, reflectingChannelVec_apply]
    exact (integrable_const _).add ((integrable_eval_pcg_local hg_tilde_B n).const_mul _)
  have hmean_gB : ∀ n, ∫ ω, g_B ω n ∂μ =
      ((Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) : ℝ) : ℂ) * g_bar_B n := by
    intro n; simp only [g_B, reflectingChannelVec_apply]
    rw [integral_add (integrable_const _) ((integrable_eval_pcg_local hg_tilde_B n).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      hg_tilde_B.integral_single_properComplexGaussianMeasure_zero n, mul_zero, add_zero]
  have hcross_term : ∀ n : Fin N,
      Integrable (fun ω ↦ d0 n * (g_A ω n * (g_B ω n * star (h_ij ω)))) μ ∧
      ∫ ω, d0 n * (g_A ω n * (g_B ω n * star (h_ij ω))) ∂μ =
        ((η * crossCoeff 1 σ_ij α_i β_j γ_Ai γ_Bj γ_ij : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((θ n + 2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val /
              lam : ℝ) : ℂ)) := by
    intro n
    have hind_Bh : IndepFun (fun ω ↦ g_B ω n) (fun ω ↦ star (h_ij ω)) μ :=
      h_ind_B.comp ((continuous_apply n).measurable.comp hm_B) Complex.conjCLE.continuous.measurable
    have hint_Bh : Integrable (fun ω ↦ g_B ω n * star (h_ij ω)) μ :=
      hind_Bh.integrable_mul (hint_gB n) hint_h_star
    have heq_Bh : ∫ ω, g_B ω n * star (h_ij ω) ∂μ =
        (∫ ω, g_B ω n ∂μ) * (∫ ω, star (h_ij ω) ∂μ) :=
      hind_Bh.integral_fun_mul_eq_mul_integral
        (hint_gB n).aestronglyMeasurable hint_h_star.aestronglyMeasurable
    have hm_Bh : Measurable (fun p : (Fin N → ℂ) × ℂ ↦
        reflectingChannelVec β_j γ_Bj g_bar_B p.1 n * star p.2) :=
      (((continuous_apply n).measurable.comp hm_B).comp measurable_fst).mul
        (Complex.conjCLE.continuous.measurable.comp measurable_snd)
    have hind_ABh : IndepFun (fun ω ↦ g_A ω n) (fun ω ↦ g_B ω n * star (h_ij ω)) μ :=
      h_ind_A.comp ((continuous_apply n).measurable.comp hm_A) hm_Bh
    have hint_ABh : Integrable (fun ω ↦ g_A ω n * (g_B ω n * star (h_ij ω))) μ :=
      hind_ABh.integrable_mul (hint_gA n) hint_Bh
    refine ⟨hint_ABh.const_mul _, ?_⟩
    rw [integral_const_mul,
      hind_ABh.integral_fun_mul_eq_mul_integral
        (hint_gA n).aestronglyMeasurable hint_Bh.aestronglyMeasurable,
      heq_Bh, hmean_gA n, hmean_gB n, hmean_h_star]
    have h1A : 0 < 1 + γ_Ai := by linarith
    have h1B : 0 < 1 + γ_Bj := by linarith
    have hA_nn : 0 ≤ α_i * γ_Ai / (1 + γ_Ai) := div_nonneg (mul_nonneg hα hγA) h1A.le
    have hAB_nn : 0 ≤ tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj := by
      rw [tauCoeff_def]
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα hβ) (mul_nonneg h1A.le h1B.le)) hγA)
        hγB
    have hAB_eq :
        (α_i * γ_Ai / (1 + γ_Ai)) * (β_j * γ_Bj / (1 + γ_Bj)) =
          tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj := by
      rw [tauCoeff_def]
      have h1A_ne : 1 + γ_Ai ≠ 0 := h1A.ne'
      have h1B_ne : 1 + γ_Bj ≠ 0 := h1B.ne'
      field_simp
    have hcoeff :
        1 * Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
          directLos σ_ij γ_ij =
        crossCoeff 1 σ_ij α_i β_j γ_Ai γ_Bj γ_ij := by
      rw [directLos_def, crossCoeff_def, Real.sqrt_div hγ]
      have hsqrt :
          Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
            Real.sqrt γ_ij =
          Real.sqrt (tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj * γ_ij) := by
        rw [← Real.sqrt_mul hA_nn, hAB_eq, ← Real.sqrt_mul hAB_nn]
      calc 1 * Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
            (σ_ij * (Real.sqrt γ_ij / Real.sqrt (1 + γ_ij)))
          = 1 * σ_ij *
              (Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
                Real.sqrt γ_ij) / Real.sqrt (1 + γ_ij) := by ring
        _ = _ := by rw [hsqrt]
    have hexp :
        Complex.exp (Complex.I * (θ n : ℂ)) * g_bar_B n * g_bar_A n =
          Complex.exp (Complex.I *
            ((θ n + 2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val /
              lam : ℝ) : ℂ)) := by
      simp only [g_bar_B, g_bar_A, losVecB_def, losVecA_def, upaSteeringVec_apply,
        ← Complex.exp_add]
      congr 1
      have hph := upaSteeringPhase_add_eq_pathDelay N_H d_H d_V lam
        (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val
      have hreal :
          θ n + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) n.val +
            upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) n.val =
          θ n + 2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val /
            lam := by
        linarith [show (2 * Real.pi / lam) *
            pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val =
          2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val /
            lam by ring]
      rw [← hreal]; push_cast; ring
    rw [← hcoeff, ← hexp]
    simp only [d0]
    push_cast; ring
  have hcross_rewrite :
      (fun ω ↦ (g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)) * star (h_ij ω)) =
      fun ω ↦ ∑ n : Fin N, d0 n * (g_A ω n * (g_B ω n * star (h_ij ω))) := by
    funext ω
    have hris : risOperator η θ (fun _ ↦ 0) = Matrix.diagonal d0 := by
      rw [risOperator_eq_diagonal]
      congr 1; ext n; simp [d0]
    rw [hris]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hint_cross_sum : Integrable (fun ω ↦
      (g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)) * star (h_ij ω)) μ := by
    rw [hcross_rewrite]
    exact integrable_finsetSum Finset.univ fun n _ ↦ (hcross_term n).1
  have hint_cross : Integrable (fun ω ↦
      ((g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)) * star (h_ij ω)).re) μ :=
    Complex.reCLM.integrable_comp hint_cross_sum
  have hcross_val :
      ∫ ω, ((g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)) * star (h_ij ω)).re ∂μ =
        η * crossCoeff 1 σ_ij α_i β_j γ_Ai γ_Bj γ_ij *
          upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) := by
    change ∫ ω, Complex.reCLM
        ((g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)) * star (h_ij ω)) ∂μ = _
    rw [Complex.reCLM.integral_comp_comm hint_cross_sum, hcross_rewrite,
      integral_finsetSum Finset.univ fun n _ ↦ (hcross_term n).1]
    simp_rw [(hcross_term _).2]
    rw [← Finset.mul_sum, upsilonTerm_def]
    change (((η * crossCoeff 1 σ_ij α_i β_j γ_Ai γ_Bj γ_ij : ℝ) : ℂ) * _).re = _
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hrefl_val :
      ∫ ω, ‖g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)‖ ^ 2 ∂μ =
        η ^ 2 * omegaTerm N α_i β_j γ_Ai γ_Bj
          (gammaTerm N_H d_H d_V lam 1 θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
          (lZeroTerm 1 (fun p q ↦ R p q) θ) := by
    simp_rw [hlink_sq]
    change ∫ ω, Complex.reCLM (∑ p : Fin N, ∑ q : Fin N,
        (d0 p * star (d0 q)) * ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q)))) ∂μ = _
    rw [Complex.reCLM.integral_comp_comm hint_refl_sum]
    change (∫ ω, ∑ p : Fin N, ∑ q : Fin N,
        (d0 p * star (d0 q)) * ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q))) ∂μ).re =
      _
    rw [integral_finsetSum Finset.univ (fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ (hterm_refl p q).1)]
    have hsum_pq :
        (∑ p : Fin N, ∫ ω, ∑ q : Fin N,
          (d0 p * star (d0 q)) * ((g_A ω p * star (g_A ω q)) * (g_B ω p * star (g_B ω q))) ∂μ) =
        ∑ p : Fin N, ∑ q : Fin N,
          (d0 p * star (d0 q)) *
            ((∫ ω, g_A ω p * star (g_A ω q) ∂μ) * (∫ ω, g_B ω p * star (g_B ω q) ∂μ)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum Finset.univ (fun q _ ↦ (hterm_refl p q).1)]
      exact Finset.sum_congr rfl fun q _ ↦ (hterm_refl p q).2
    rw [hsum_pq]
    have hd_prod : ∀ p q : Fin N,
        d0 p * star (d0 q) =
          ((η ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) := by
      intro p q
      simp only [d0, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I]
      have hsub :
          Complex.exp (Complex.I * (θ p : ℂ)) * Complex.exp (-Complex.I * (θ q : ℂ)) =
            Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((η : ℂ) * Complex.exp (Complex.I * (θ p : ℂ))) *
            (Complex.exp (-Complex.I * (θ q : ℂ)) * (η : ℂ))
          = (η : ℂ) ^ 2 *
              (Complex.exp (Complex.I * (θ p : ℂ)) * Complex.exp (-Complex.I * (θ q : ℂ))) := by
            ring
        _ = ((η ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) := by
            rw [hsub, Complex.ofReal_pow]
    set ψ₁₂ : Fin N → ℝ := fun n ↦
      θ n + (2 * Real.pi / lam) * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val
    set ψ_B : Fin N → ℝ := fun n ↦ θ n + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) n.val
    set ψ_A : Fin N → ℝ := fun n ↦ θ n + upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) n.val
    have hterm_expand : ∀ p q : Fin N,
        (d0 p * star (d0 q)) *
          ((∫ ω, g_A ω p * star (g_A ω q) ∂μ) * (∫ ω, g_B ω p * star (g_B ω q) ∂μ)) =
        ((η ^ 2 * tauCoeff α_i β_j γ_Ai γ_Bj : ℝ) : ℂ) *
          (((γ_Ai * γ_Bj : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((ψ₁₂ p - ψ₁₂ q : ℝ) : ℂ)) +
            (γ_Bj : ℂ) *
              ((R p q : ℂ) * Complex.exp (Complex.I * ((ψ_B p - ψ_B q : ℝ) : ℂ))) +
            (γ_Ai : ℂ) *
              ((R p q : ℂ) * Complex.exp (Complex.I * ((ψ_A p - ψ_A q : ℝ) : ℂ))) +
            ((R p q ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) := by
      intro p q
      rw [hd_prod p q,
        integral_reflectingChannelVec_mul_conj_local hα hγA hR_psd g_bar_A hg_tilde_A p q,
        integral_reflectingChannelVec_mul_conj_local hβ hγB hR_psd g_bar_B hg_tilde_B p q]
      have hcoeff :
          ((α_i / (1 + γ_Ai) : ℝ) : ℂ) * ((β_j / (1 + γ_Bj) : ℝ) : ℂ) =
            (tauCoeff α_i β_j γ_Ai γ_Bj : ℂ) := by
        have h1 : 1 + γ_Ai ≠ 0 := by linarith
        have h2 : 1 + γ_Bj ≠ 0 := by linarith
        rw [← Complex.ofReal_mul, tauCoeff_def]
        congr 1; field_simp
      have hA_exp :
          g_bar_A p * star (g_bar_A q) =
            Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
              upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val : ℝ) : ℂ)) := by
        simp only [g_bar_A, losVecA_def, upaSteeringVec_apply, Complex.star_def, ← Complex.exp_conj,
          map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hB_exp :
          g_bar_B p * star (g_bar_B q) =
            Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
              upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val : ℝ) : ℂ)) := by
        simp only [g_bar_B, losVecB_def, upaSteeringVec_apply, Complex.star_def, ← Complex.exp_conj,
          map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        congr 1; push_cast; ring
      have h12_exp :
          Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) *
            ((g_bar_A p * star (g_bar_A q)) * (g_bar_B p * star (g_bar_B q))) =
          Complex.exp (Complex.I * ((ψ₁₂ p - ψ₁₂ q : ℝ) : ℂ)) := by
        rw [hA_exp, hB_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hp := upaSteeringPhase_add_eq_pathDelay N_H d_H d_V lam
          (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) p.val
        have hq := upaSteeringPhase_add_eq_pathDelay N_H d_H d_V lam
          (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) q.val
        have hph :
            (θ p - θ q) +
              ((upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
                upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val) +
              (upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
                upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val)) =
            ψ₁₂ p - ψ₁₂ q := by
          simp only [ψ₁₂]; linarith
        rw [← hph]; push_cast; ring
      have hB_theta :
          Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) * (g_bar_B p * star (g_bar_B q)) =
            Complex.exp (Complex.I * ((ψ_B p - ψ_B q : ℝ) : ℂ)) := by
        rw [hB_exp, ← Complex.exp_add]; congr 1; simp only [ψ_B]; push_cast; ring
      have hA_theta :
          Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) * (g_bar_A p * star (g_bar_A q)) =
            Complex.exp (Complex.I * ((ψ_A p - ψ_A q : ℝ) : ℂ)) := by
        rw [hA_exp, ← Complex.exp_add]; congr 1; simp only [ψ_A]; push_cast; ring
      calc (((η ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) *
            ((((α_i / (1 + γ_Ai) : ℝ) : ℂ) *
                ((γ_Ai : ℂ) * (g_bar_A p * star (g_bar_A q)) + (R p q : ℂ))) *
              (((β_j / (1 + γ_Bj) : ℝ) : ℂ) *
                ((γ_Bj : ℂ) * (g_bar_B p * star (g_bar_B q)) + (R p q : ℂ))))
          = ((η ^ 2 : ℝ) : ℂ) *
              (((α_i / (1 + γ_Ai) : ℝ) : ℂ) * ((β_j / (1 + γ_Bj) : ℝ) : ℂ)) *
              (((γ_Ai * γ_Bj : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) *
                    ((g_bar_A p * star (g_bar_A q)) * (g_bar_B p * star (g_bar_B q)))) +
                (γ_Bj : ℂ) *
                  ((R p q : ℂ) *
                    (Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) *
                      (g_bar_B p * star (g_bar_B q)))) +
                (γ_Ai : ℂ) *
                  ((R p q : ℂ) *
                    (Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) *
                      (g_bar_A p * star (g_bar_A q)))) +
                ((R p q ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) := by
            push_cast; ring
        _ = _ := by rw [hcoeff, h12_exp, hB_theta, hA_theta]; push_cast; ring
    simp_rw [hterm_expand, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul]
    have h1 := re_sum_hermitian_masked_phase_eq (w := fun _ _ ↦ (1 : ℝ))
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) ψ₁₂ 1
    have h2 := re_sum_hermitian_masked_phase_eq (w := fun p q ↦ R p q) hR_symm hR_diag ψ_B 1
    have h3 := re_sum_hermitian_masked_phase_eq (w := fun p q ↦ R p q) hR_symm hR_diag ψ_A 1
    have h4 := re_sum_hermitian_masked_phase_eq (w := fun p q ↦ (R p q) ^ 2)
      (fun p q ↦ by rw [hR_symm p q]) (fun p ↦ by simp [hR_diag p]) θ 1
    simp only [Complex.ofReal_one, one_pow, one_mul] at h1 h2 h3 h4
    have h1' :
        (∑ p : Fin N, ∑ q : Fin N,
          Complex.exp (Complex.I * ((ψ₁₂ p - ψ₁₂ q : ℝ) : ℂ))).re =
        (N : ℝ) + gammaTerm N_H d_H d_V lam 1 θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) := by
      have hs :
          (∑ p : Fin N, ∑ q : Fin N, Complex.exp (Complex.I * ((ψ₁₂ p - ψ₁₂ q : ℝ) : ℂ))) =
          ∑ p : Fin N, ∑ q : Fin N,
            (if p = q then (1 : ℂ) else 1) *
              Complex.exp (Complex.I * ((ψ₁₂ p - ψ₁₂ q : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      rw [hs, h1, gammaTerm_def]
      congr 1; simp only [one_pow, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1; simp only [ψ₁₂]; rw [← pathDelay_sub_pathDelay]; ring
    have h2' :
        (∑ p : Fin N, ∑ q : Fin N,
          (R p q : ℂ) * Complex.exp (Complex.I * ((ψ_B p - ψ_B q : ℝ) : ℂ))).re =
        (N : ℝ) + lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (ζ_a j) (ζ_e j) := by
      have hs :
          (∑ p : Fin N, ∑ q : Fin N,
            (R p q : ℂ) * Complex.exp (Complex.I * ((ψ_B p - ψ_B q : ℝ) : ℂ))) =
          ∑ p : Fin N, ∑ q : Fin N,
            (R p q : ℂ) * (if p = q then (1 : ℂ) else 1) *
              Complex.exp (Complex.I * ((ψ_B p - ψ_B q : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      rw [hs, h2, lAngleTerm_def]
      congr 1; simp only [one_pow, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      congr 2; simp only [ψ_B]
      have hd :
          θ p + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
            (θ q + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val) =
          θ p - θ q +
            (upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
              upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val) := by ring
      rw [hd, upaSteeringPhase_def, upaSteeringPhase_def, singleHorizDiff_def, singleVertDiff_def]
      ring
    have h3' :
        (∑ p : Fin N, ∑ q : Fin N,
          (R p q : ℂ) * Complex.exp (Complex.I * ((ψ_A p - ψ_A q : ℝ) : ℂ))).re =
        (N : ℝ) + lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (φ_a i) (φ_e i) := by
      have hs :
          (∑ p : Fin N, ∑ q : Fin N,
            (R p q : ℂ) * Complex.exp (Complex.I * ((ψ_A p - ψ_A q : ℝ) : ℂ))) =
          ∑ p : Fin N, ∑ q : Fin N,
            (R p q : ℂ) * (if p = q then (1 : ℂ) else 1) *
              Complex.exp (Complex.I * ((ψ_A p - ψ_A q : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      rw [hs, h3, lAngleTerm_def]
      congr 1; simp only [one_pow, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      congr 2; simp only [ψ_A]
      have hd :
          θ p + upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
            (θ q + upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val) =
          θ p - θ q +
            (upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
              upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val) := by ring
      rw [hd, upaSteeringPhase_def, upaSteeringPhase_def, singleHorizDiff_def, singleVertDiff_def]
      ring
    have h4' :
        (∑ p : Fin N, ∑ q : Fin N,
          ((R p q ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))).re =
        (N : ℝ) + lZeroTerm 1 (fun p q ↦ R p q) θ := by
      have hs :
          (∑ p : Fin N, ∑ q : Fin N,
            ((R p q ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) =
          ∑ p : Fin N, ∑ q : Fin N,
            ((R p q ^ 2 : ℝ) : ℂ) * (if p = q then (1 : ℂ) else 1) *
              Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      rw [hs, h4, lZeroTerm_def]; ring
    rw [h1', h2', h3', h4', omegaTerm_eq_omegaTermExpanded N α_i β_j (by linarith) (by linarith),
      omegaTermExpanded_def]
    ring
  have hpoint :
      (fun ω ↦ ‖compositeChannel η θ (fun _ ↦ 0) (g_B ω) (g_A ω) (h_ij ω)‖ ^ 2) =
      fun ω ↦ (‖g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)‖ ^ 2 + ‖h_ij ω‖ ^ 2) +
        2 * ((g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)) * star (h_ij ω)).re := by
    funext ω
    rw [compositeChannel_eq_dotProduct_mulVec, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.star_def]
  rw [hpoint,
    integral_add (f := fun ω ↦ ‖g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)‖ ^ 2 +
        ‖h_ij ω‖ ^ 2)
      (hint_refl.add hint_h) (hint_cross.const_mul 2),
    integral_add (f := fun ω ↦ ‖g_B ω ⬝ᵥ (risOperator η θ (fun _ ↦ 0) *ᵥ g_A ω)‖ ^ 2)
      hint_refl hint_h,
    integral_const_mul, hrefl_val, hcross_val]
  have hh_sq : ∫ ω, ‖h_ij ω‖ ^ 2 ∂μ = σ_ij ^ 2 := by
    have hval := hh_ij.integral_norm_sq_eval_properComplexGaussianMeasure
      (posSemidef_direct_cov_local σ_ij hγ) 0
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at hval
    rw [hval, directLos_sq_add_nlos_var σ_ij hγ]
  rw [hh_sq]
  ring

/-- Section III, line 184 (ideal RIS hardware, $\bm{\Phi} = \mathbf{I}_N$, $\kappa = 1$):
substituting the ideal-hardware Bochner second-moment evaluations $\mathbb{E}[|g_{i,j}|^2]$ and
$\mathbb{E}[\|\mathbf{g}_{B,j}^T \bm{\Lambda\Theta}\|^2]$ into `analyticalRateApprox` yields
`approxErgodicRate` evaluated at $\kappa = 1$. -/
theorem thm_approxErgodicRate_idealHardware_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ)
    (P α β γ_A γ_B : Fin K → ℝ)
    (γ_dir σ_dir : Fin K → Fin K → ℝ)
    (σ_F : ℝ) (σ_static : Fin K → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hγA : ∀ i, 0 ≤ γ_A i) (hγB : ∀ j, 0 ≤ γ_B j)
    (hγ_dir : ∀ i j, 0 ≤ γ_dir i j)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Fin K → Ω → Fin N → ℂ}
    {h_dir : Fin K → Fin K → Ω → ℂ}
    (hg_tilde_A : ∀ i,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : ∀ j,
      HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hh_dir : ∀ i j,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : ∀ i j,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, h_dir i j ω)) μ)
    (h_ind_B : ∀ i j, IndepFun (g_tilde_B j) (h_dir i j) μ)
    (j : Fin K) :
    analyticalRateApprox P
      (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (fun _ ↦ 0)
        (reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
        (reflectingChannelVec (α i) (γ_A i)
          (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
        (h_dir i j' ω)‖ ^ 2 ∂μ)
      (fun j' ↦ ∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + (0 : ℝ) : ℝ) : ℂ)))‖ ^ 2 ∂μ)
      σ_F σ_static j =
    approxErgodicRate N P η
      (fun i j' ↦ omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
        (gammaTerm N_H d_H d_V lam 1 θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (ζ_a j') (ζ_e j'))
        (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
        (lZeroTerm 1 (fun p q ↦ R p q) θ))
      (fun i j' ↦ crossCoeff 1 (σ_dir i j') (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
      (fun i j' ↦ upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      σ_dir β σ_F σ_static j := by
  have hg_eq : ∀ i j' : Fin K,
      (∫ ω, ‖compositeChannel η θ (fun _ ↦ 0)
          (reflectingChannelVec (β j') (γ_B j')
            (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω))
          (reflectingChannelVec (α i) (γ_A i)
            (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A i ω))
          (h_dir i j' ω)‖ ^ 2 ∂μ) =
        η ^ 2 * omegaTerm N (α i) (β j') (γ_A i) (γ_B j')
            (gammaTerm N_H d_H d_V lam 1 θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
            (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (ζ_a j') (ζ_e j'))
            (lAngleTerm N_H d_H d_V lam 1 (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
            (lZeroTerm 1 (fun p q ↦ R p q) θ) +
          2 * η * crossCoeff 1 (σ_dir i j') (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j') *
            upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j') +
          (σ_dir i j') ^ 2 :=
    fun i j' ↦ integral_norm_sq_compositeChannel_ideal_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e
      i j' (hα i) (hβ j') (hγA i) (hγB j') (hγ_dir i j') hR_psd hR_symm hR_diag
      (hg_tilde_A i) (hg_tilde_B j') (hh_dir i j') (h_ind_A i j') (h_ind_B i j')
  have hnoise_eq : ∀ j' : Fin K,
      (∫ ω, ∑ n : Fin N,
        ‖reflectingChannelVec (β j') (γ_B j')
          (losVecB N N_H d_H d_V lam ζ_a ζ_e j') (g_tilde_B j' ω) n *
          ((η : ℂ) * Complex.exp (Complex.I * ((θ n + (0 : ℝ) : ℝ) : ℂ)))‖ ^ 2 ∂μ) =
        η ^ 2 * (N : ℝ) * β j' :=
    fun j' ↦ integral_dynamicNoiseChannelNormSq_eq N_H d_H d_V lam ζ_a ζ_e j' η θ (fun _ _ ↦ 0)
      (hβ j') (hγB j') hR_psd hR_diag (hg_tilde_B j')
  rw [analyticalRateApprox_def, approxErgodicRate_def]
  simp_rw [hg_eq, hnoise_eq]

end Papers.arxiv_2208_07840

end



