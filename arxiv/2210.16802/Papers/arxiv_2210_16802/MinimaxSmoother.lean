module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2210_16802.EfficientAlgo
public import Papers.arxiv_2210_16802.GaussianTilting
public import Papers.arxiv_2210_16802.LeastFavorable
public import Papers.arxiv_2210_16802.Model
public import Papers.arxiv_2210_16802.RiskSensitivity
public import Papers.arxiv_2210_16802.Variational
public import Papers.arxiv_2210_16802.VariationalBridge

import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Theorem 2, Corollary 1, Algorithm 1, and Repaired Deterministic-Input Recursion

This module assembles the headline robust fixed-lag smoothing results of Section 3 of Shenglun
Yi and Mattia Zorzi, *Robust fixed-lag smoothing under model
perturbations* (`arXiv:2210.16802v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.theorem2_marginal_saddle`: marginal saddle-point optimality and
  uniqueness of `(g_t^0, N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0))` for `c_t > 0`.
* `Papers.arxiv_2210_16802.theorem2_teo_Gauss`: full Theorem 2 solving
  the minimax problem over `(admissibleEstimators, jointAmbiguitySet)`,
  together with the unique Lagrange multiplier `λ_t > r(H̃ P̃_{t+1} H̃ᵀ)`, Riccati gain form,
  perturbed covariance `Ṽ_{t+1}`, non-degenerate Gaussian marginal `f̃_t^0(z_t | Y_{t-1})`, and
  non-degenerate Gaussian conditional posterior `f̃_{t+1}(ξ_{t+1} | Y_t)`.
* `Papers.arxiv_2210_16802.theorem2_minimax_ennreal`: exact `ℝ≥0∞`-valued minimax value
  equality over `(admissibleEstimators, jointAmbiguitySet)` without `ℝ`-`ciSup` junk values.
* `Papers.arxiv_2210_16802.theorem2_zero_tolerance`: the `c_t = 0` boundary case recovering the
  standard fixed-lag smoother (`Final-FI-D-21-01970.tex:590`).
* `Papers.arxiv_2210_16802.rflsStep`, `Papers.arxiv_2210_16802.rflsRun`,
  `rflsEstimate` (on `RflsState` from `Defs.lean`): Algorithm 1 together with its equivalence to
  `fullRflsMean`, `fullRflsCov`,
  `rflsCovSeq`, Algorithm 2 (`efficientRflsEstimate`), and tolerance-driven Eq. (`\ref{set_init}`)
  initialization invariance (`rflsThetaSeq_eq_of_init_eq`, `rflsCovSeq_eq_of_init_eq`,
  `rflsEstimate_eq_of_init_eq`, `efficientRflsEstimate_eq_of_init_eq`,
  `rflsEstimate_eq_efficientRflsEstimate_initBlockDiagCov`).
* `Papers.arxiv_2210_16802.corollary1_nondegenerate`: Corollary 1
  (`Final-FI-D-21-01970.tex:560-565`), establishing by induction that `f̃_t^0(z_t | Y_{t-1})` and
  the posterior `f̃_{t+1}(ξ_{t+1} | Y_t)` are non-degenerate Gaussians for every `t ≥ 0`.
* `Papers.arxiv_2210_16802.problem1_rflsRun_solution`: horizon-level (`t = 0, …, N`) inductive
  Problem 1 minimax saddle point, `ℝ≥0∞` minimax value, and Gaussian posterior propagation along
  `rflsRun`.
* `Papers.arxiv_2210_16802.efficientRflsStepWithTol`,
  `Papers.arxiv_2210_16802.efficientRflsRunWithTol`,
  `Papers.arxiv_2210_16802.efficientRflsEstimateWithTol`,
  `Papers.arxiv_2210_16802.rflsEstimate_eq_efficientRflsEstimateWithTol`,
  `Papers.arxiv_2210_16802.efficientRflsEstimateWithTol_eq_of_init_eq`: self-contained
  closed-loop Algorithm 2 runner solving Step 20 purely from `Ppred (Fin.last L) (Fin.last L)` via
  `reducedRiskSensitivityTheta`, together with exact equivalence to Algorithm 1 and Eq.
  (`\ref{set_init}`) initialization invariance.
* `Papers.arxiv_2210_16802.augInput`, `Papers.arxiv_2210_16802.optimalEstimatorWithInput`,
  `Papers.arxiv_2210_16802.augState_with_input_step`,
  `Papers.arxiv_2210_16802.optimalEstimatorWithInput_error_eq`,
  `Papers.arxiv_2210_16802.literalRemark1Input`: repaired deterministic-input update for
  Remark 1 (`Final-FI-D-21-01970.tex:592-593`) and the literal stacked-input vector for
  counterexample verification.

## Source correspondence

* Theorem 2 (`\label{teo_Gauss}`,
  `Final-FI-D-21-01970.tex:409-558`): `theorem2_marginal_saddle`, `theorem2_teo_Gauss`,
  `theorem2_minimax_ennreal`.
* Problem 1 (`Final-FI-D-21-01970.tex:247-268`) and Corollary 1 (`Final-FI-D-21-01970.tex:560-565`):
  `corollary1_nondegenerate`, `problem1_rflsRun_solution`.
* Algorithm 1 (`\label{code:recentEnd}`, `Final-FI-D-21-01970.tex:572-589`) and Eq.
  (`\ref{set_init}`): `RflsState` (`Defs.lean`), `rflsStep`, `rflsRun`, `rflsEstimate`,
  `rflsEstimate_eq_efficientRflsEstimate`, `rflsThetaSeq_eq_of_init_eq`, `rflsCovSeq_eq_of_init_eq`,
  `rflsEstimate_eq_of_init_eq`, `efficientRflsEstimate_eq_of_init_eq`,
  `rflsEstimate_eq_efficientRflsEstimate_initBlockDiagCov`.
* Closed-loop Algorithm 2 (`\label{efficent}`, Step 20 `\label{sstep_21}`,
  `Final-FI-D-21-01970.tex:671-714`): `efficientRflsStepWithTol`, `efficientRflsRunWithTol`,
  `efficientRflsEstimateWithTol`, `rflsEstimate_eq_efficientRflsEstimateWithTol`,
  `efficientRflsEstimateWithTol_eq_of_init_eq`.
* Zero-tolerance case (`Final-FI-D-21-01970.tex:590`): `theorem2_zero_tolerance`,
  `rflsStep_zero_tolerance`.
* Remark 1 (`Final-FI-D-21-01970.tex:592-593`, repaired): `augInput`, `augInputVec`,
  `augState_with_input_step`, `optimalEstimatorWithInput`, `optimalEstimatorWithInput_error_eq`,
  `literalRemark1Input`.

## Formalization notes

* Remark 1 (`Final-FI-D-21-01970.tex:592-593`): the paper writes the augmented deterministic
  input as `w_t = [u_tᵀ, u_{t-1}ᵀ, …, u_{t-L+1}ᵀ]ᵀ`, which both omits a block (`L` blocks instead
  of `L + 1`) and double-counts past inputs already absorbed in the shifted blocks
  `x_t, …, x_{t-L+1}`. The exact augmented input is `augInput u_t = [u_tᵀ, 0, …, 0]ᵀ`; see
  `Papers/arxiv_2210_16802/Examples.lean` for a counterexample to the literal formula and
  `Papers/arxiv_2210_16802/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped MatrixOrder ENNReal RealInnerProductSpace

namespace Papers.arxiv_2210_16802

/-! ### 1. Theorem 2: Minimax Saddle Point and Zero-Tolerance Case -/

/-- Marginal saddle-point theorem underlying Theorem 2 (`\label{teo_Gauss}`, Eq. `\label{Jt}`):
for `V > 0` and `c > 0`, the affine estimator `g_t^0` and the non-degenerate least-favorable
Gaussian `ν₀ = N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0)` at `λ_t = riskSensitivityLambda P̃ c`
form a saddle point on `(marginalAdmissibleEstimators, marginalAmbiguitySet)`, and `ν₀` is the
unique maximizer of `marginalObjective · g_t^0` on `marginalAmbiguitySet`. -/
theorem theorem2_marginal_saddle {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {c : ℝ} (hc : 0 < c) :
    let P := nominalRiccatiCov M L V
    let θ := riskSensitivityTheta P c
    let g₀ := optimalEstimator M L ξHat V
    let μPrior := multivariateGaussian ξHat V
    let ν₀ := multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ)
    (leastFavorableJointCov M L V θ).PosDef ∧
      g₀ ∈ marginalAdmissibleEstimators M L μPrior c ∧
      ν₀ ∈ marginalAmbiguitySet M L μPrior c ∧
      klDiv ν₀ (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) =
        ENNReal.ofReal c ∧
      (∀ ν ∈ marginalAmbiguitySet M L μPrior c,
        marginalObjective ν g₀ ≤ marginalObjective ν₀ g₀) ∧
      (∀ ν ∈ marginalAmbiguitySet M L μPrior c,
        marginalObjective ν g₀ = marginalObjective ν₀ g₀ ↔ ν = ν₀) ∧
      (∀ g ∈ marginalAdmissibleEstimators M L μPrior c,
        marginalObjective ν₀ g₀ ≤ marginalObjective ν₀ g) := by
  intro P θ g₀ μPrior ν₀
  let lam := riskSensitivityLambda P c
  have hP : P.PosDef := posDef_nominalRiccatiCov M L hV
  have hθ_lt : θ * maxEigBlock P hP < 1 := riskSensitivityTheta_mul_maxEig_lt_one hP hc.le
  have hlam_gt : maxEigBlock P hP < lam := riskSensitivityLambda_gt_maxEig hP hc
  have hlam_pos : 0 < lam := riskSensitivityLambda_pos hP hc
  have hθ_eq : lam⁻¹ = θ := by
    dsimp only [lam, θ]
    rw [riskSensitivityLambda_def, inv_inv]
  have hK0 : (leastFavorableJointCov M L V θ).PosDef :=
    posDef_leastFavorableJointCov M L hV hθ_lt
  have hg₀_adm : g₀ ∈ marginalAdmissibleEstimators M L μPrior c :=
    optimalEstimator_mem_marginalAdmissibleEstimators M L ξHat hV c
  have hbar : (μPrior ⊗ₘ nominalTransitionKernel M L).snd =
      multivariateGaussian (jointMean M L ξHat) (jointCov M L V) :=
    snd_compProd_nominalTransitionKernel M L ξHat hV.posSemidef
  have htilt : (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)).tilted
      (fun z ↦ smoothingLoss g₀ z / lam) = ν₀ := by
    have h := tilted_multivariateGaussian_eq_leastFavorable M L ξHat hV hlam_gt
    simpa only [hθ_eq] using h
  have hkl : klDiv ν₀ (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) =
      ENNReal.ofReal c := by
    rw [klDiv_leastFavorable_eq_gammaDiv M L ξHat hV hθ_lt,
      gammaDiv_riskSensitivityTheta hP hc.le]
  have hkl_toReal : (klDiv ν₀ (multivariateGaussian (jointMean M L ξHat) (jointCov M L V))).toReal =
      c := by
    rw [hkl, ENNReal.toReal_ofReal hc.le]
  have hν₀_mem : ν₀ ∈ marginalAmbiguitySet M L μPrior c := by
    rw [mem_marginalAmbiguitySet_iff, hbar, hkl]
    exact ⟨inferInstance, le_rfl⟩
  have h_exp : Integrable (fun z ↦ Real.exp (smoothingLoss g₀ z / lam))
      (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) :=
    integrable_exp_smoothingLoss_optimalEstimator M L ξHat hV hlam_gt
  have hloss_int_ν₀ : Integrable (smoothingLoss g₀) ν₀ :=
    (mem_marginalAdmissibleEstimators_iff.mp hg₀_adm).2 ν₀ hν₀_mem
  have h_max_raw := tilted_maximizes_of_klDiv_eq
    (μ₀ := multivariateGaussian (jointMean M L ξHat) (jointCov M L V))
    (f := smoothingLoss g₀) (lam := lam) (c := c) hlam_pos h_exp
    (by rwa [htilt]) (by rwa [htilt])
  refine ⟨hK0, hg₀_adm, hν₀_mem, hkl, ?_, ?_, ?_⟩
  · intro ν hν
    have hν_ball : ν ∈ klBall (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) c := by
      rw [mem_klBall_iff]
      rwa [mem_marginalAmbiguitySet_iff, hbar] at hν
    have hν_int : Integrable (smoothingLoss g₀) ν :=
      (mem_marginalAdmissibleEstimators_iff.mp hg₀_adm).2 ν hν
    rw [marginalObjective_def, marginalObjective_def, ← htilt]
    exact h_max_raw.2 ν hν_ball hν_int
  · intro ν hν
    have hν_ball : ν ∈ klBall (multivariateGaussian (jointMean M L ξHat) (jointCov M L V)) c := by
      rw [mem_klBall_iff]
      rwa [mem_marginalAmbiguitySet_iff, hbar] at hν
    have hν_int : Integrable (smoothingLoss g₀) ν :=
      (mem_marginalAdmissibleEstimators_iff.mp hg₀_adm).2 ν hν
    rw [marginalObjective_def, marginalObjective_def, ← htilt]
    exact eq_tilted_of_maximizes h_exp (by rwa [htilt]) (by rwa [htilt]) hν_ball hν_int
  · intro g hg
    rcases mem_marginalAdmissibleEstimators_iff.mp hg with ⟨hg_meas, hg_int⟩
    exact marginalObjective_optimalEstimator_le M L ξHat hV θ hg_meas (hg_int ν₀ hν₀_mem)

/-- **Theorem 2 (`\label{teo_Gauss}`, `Final-FI-D-21-01970.tex:409-427`)**:
under the nominal state-space model `M` with `rank B = n`, `rank D = m`, `B Dᵀ = 0`, Gaussian
prior `μPrior = N(ξ̂_t, Ṽ_t)` with `Ṽ_t > 0`, and mismodeling tolerance `c > 0`:
1. The nominal Riccati covariance `P̃_{t+1}` is positive definite and equals the gain-form
   expression `Ã Ṽ_t Ãᵀ - G̃_t (C̃ Ṽ_t C̃ᵀ + D̃ D̃ᵀ) G̃_tᵀ + B̃ B̃ᵀ`.
2. There is a unique Lagrange multiplier `λ_t > r(H̃ P̃_{t+1} H̃ᵀ)` satisfying
   `γ(P̃_{t+1}, λ_t⁻¹) = c`, namely `λ_t = riskSensitivityLambda P̃_{t+1} c`.
3. The perturbed error covariance `Ṽ_{t+1} = (P̃_{t+1}⁻¹ - λ_t⁻¹ H̃ᵀ H̃)⁻¹` is positive definite
   and dominates `P̃_{t+1}` (`P̃_{t+1} ≤ Ṽ_{t+1}`).
4. The least-favorable joint distribution
   `μ_star = (μPrior ⊗ₘ nominalTransitionKernel M L).tilted (fun p ↦ smoothingLoss g_t^0 p.2 / λ_t)`
   lies on the boundary of `jointAmbiguitySet M L μPrior c` with KL divergence `c`, and its
   `z_t`-marginal `μ_star.snd` is the non-degenerate Gaussian
   `N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0)`.
5. The conditional posterior of `ξ_{t+1}` given `y_t` under `μ_star.snd` is the non-degenerate
   Gaussian `N(g_t^0(y_t), Ṽ_{t+1})`.
6. `(g_t^0, μ_star)` is a minimax saddle point for Problem over
   `(admissibleEstimators M L μPrior c, jointAmbiguitySet M L μPrior c)`. -/
theorem theorem2_teo_Gauss {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {c : ℝ} (hc : 0 < c) :
    let P := nominalRiccatiCov M L V
    let G := nominalGain M L V
    let lam := riskSensitivityLambda P c
    let θ := lam⁻¹
    let Vnext := perturbedCov P θ
    let g₀ := optimalEstimator M L ξHat V
    let μPrior := multivariateGaussian ξHat V
    let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
    let ν₀ := multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V θ)
    let μ_star := μ₀.tilted (fun p ↦ smoothingLoss g₀ p.2 / lam)
    P.PosDef ∧
      P = augA L M.A * V * (augA L M.A)ᵀ -
        G * (augC L M.C * V * (augC L M.C)ᵀ + augD M.D * (augD M.D)ᵀ) * Gᵀ +
        augB L M.B * (augB L M.B)ᵀ ∧
      (∃! l : ℝ, maxEigBlock P (posDef_nominalRiccatiCov M L hV) < l ∧ gammaDiv P l⁻¹ = c) ∧
      maxEigBlock P (posDef_nominalRiccatiCov M L hV) < lam ∧
      gammaDiv P lam⁻¹ = c ∧
      Vnext.PosDef ∧
      P ≤ Vnext ∧
      (leastFavorableJointCov M L V θ).PosDef ∧
      condDistrib (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) ν₀ =ᵐ[ν₀.map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
        (fun y ↦ multivariateGaussian (g₀ y) Vnext) ∧
      g₀ ∈ admissibleEstimators M L μPrior c ∧
      μ_star ∈ jointAmbiguitySet M L μPrior c ∧
      μ_star.snd = ν₀ ∧
      klDiv μ_star μ₀ = ENNReal.ofReal c ∧
      (∀ μ ∈ jointAmbiguitySet M L μPrior c, jointObjective μ g₀ ≤ jointObjective μ_star g₀) ∧
      (∀ g ∈ admissibleEstimators M L μPrior c,
        jointObjective μ_star g₀ ≤ jointObjective μ_star g) := by
  intro P G lam θ Vnext g₀ μPrior μ₀ ν₀ μ_star
  have hP : P.PosDef := posDef_nominalRiccatiCov M L hV
  have hθ_eq : θ = riskSensitivityTheta P c := by
    dsimp only [θ, lam]
    rw [riskSensitivityLambda_def, inv_inv]
  have hθ_lt : θ * maxEigBlock P hP < 1 := by
    rw [hθ_eq]
    exact riskSensitivityTheta_mul_maxEig_lt_one hP hc.le
  have hθ_nn : 0 ≤ θ := by
    rw [hθ_eq]
    exact riskSensitivityTheta_nonneg hP hc.le
  have hlam_gt : maxEigBlock P hP < lam := riskSensitivityLambda_gt_maxEig hP hc
  have hbar : μ₀.snd = multivariateGaussian (jointMean M L ξHat) (jointCov M L V) :=
    snd_compProd_nominalTransitionKernel M L ξHat hV.posSemidef
  have htilt : μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam) = ν₀ := by
    rw [hbar]
    exact tilted_multivariateGaussian_eq_leastFavorable M L ξHat hV hlam_gt
  obtain ⟨hK0, hg₀_marg, _, hkl_marg, hmax_marg, _, hmin_marg⟩ :=
    theorem2_marginal_saddle M L ξHat hV hc
  rw [← hθ_eq] at hK0 hkl_marg hmax_marg hmin_marg
  have h_exp : Integrable (fun z ↦ Real.exp (smoothingLoss g₀ z / lam)) μ₀.snd := by
    rw [hbar]
    exact integrable_exp_smoothingLoss_optimalEstimator M L ξHat hV hlam_gt
  have h_kl_tilt : klDiv (μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam)) μ₀.snd =
      ENNReal.ofReal c := by
    rw [htilt, hbar, hkl_marg]
  have hmax_tilt : ∀ ν ∈ marginalAmbiguitySet M L μPrior c,
      marginalObjective ν g₀ ≤
        marginalObjective (μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam)) g₀ := by
    intro ν hν
    rw [htilt]
    exact hmax_marg ν hν
  have hmin_tilt : ∀ g ∈ marginalAdmissibleEstimators M L μPrior c,
      marginalObjective (μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam)) g₀ ≤
        marginalObjective (μ₀.snd.tilted (fun z ↦ smoothingLoss g₀ z / lam)) g := by
    intro g hg
    rw [htilt]
    exact hmin_marg g hg
  obtain ⟨hg₀_adm, hμ_mem, hμ_snd, hμ_kl, hμ_max, hμ_min⟩ :=
    marginalAmbiguitySet_lift_saddle M L μPrior hg₀_marg h_exp h_kl_tilt hmax_tilt hmin_tilt
  rw [htilt] at hμ_snd
  have hgain : P = augA L M.A * V * (augA L M.A)ᵀ -
      G * (augC L M.C * V * (augC L M.C)ᵀ + augD M.D * (augD M.D)ᵀ) * Gᵀ +
      augB L M.B * (augB L M.B)ᵀ := by
    rw [← innovCov_def]
    exact nominalRiccatiCov_eq_gain_form M L hV.posSemidef
  have hcond := condDistrib_leastFavorableJoint M L ξHat hV hθ_lt (Z := id)
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id ν₀ ν₀)
  refine ⟨hP, hgain, existsUnique_lambda_gammaDiv_eq hP hc, hlam_gt,
    gammaDiv_inv_riskSensitivityLambda hP hc,
    posDef_perturbedCov hP hθ_lt, le_perturbedCov hP hθ_nn hθ_lt, hK0, hcond,
    hg₀_adm, hμ_mem, hμ_snd, hμ_kl, hμ_max, hμ_min⟩

private lemma minimax_ennreal_of_saddle {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (μPrior : Measure (EuclideanSpace ℝ (AugIdx L n))) (c : ℝ)
    {g₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n)}
    {μ_star : Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m))}
    (hg₀ : g₀ ∈ admissibleEstimators M L μPrior c)
    (hμ_star : μ_star ∈ jointAmbiguitySet M L μPrior c)
    (hmax : ∀ μ ∈ jointAmbiguitySet M L μPrior c, jointObjective μ g₀ ≤ jointObjective μ_star g₀)
    (hmin : ∀ g ∈ admissibleEstimators M L μPrior c,
      jointObjective μ_star g₀ ≤ jointObjective μ_star g) :
    ⨅ g : admissibleEstimators M L μPrior c,
      ⨆ μ : jointAmbiguitySet M L μPrior c,
        ∫⁻ p, ENNReal.ofReal (smoothingLoss g.1 p.2) ∂μ.1 =
      ENNReal.ofReal (jointObjective μ_star g₀) := by
  have heq : ∀ (g : admissibleEstimators M L μPrior c) (μ : jointAmbiguitySet M L μPrior c),
      ∫⁻ p, ENNReal.ofReal (smoothingLoss g.1 p.2) ∂μ.1 =
        ENNReal.ofReal (jointObjective μ.1 g.1) := by
    intro g μ
    have hint : Integrable (fun p ↦ smoothingLoss g.1 p.2) μ.1 :=
      (mem_admissibleEstimators_iff.mp g.2).2 μ.1 μ.2
    have hnn : 0 ≤ᵐ[μ.1] fun p ↦ smoothingLoss g.1 p.2 :=
      ae_of_all _ fun p ↦ smoothingLoss_nonneg g.1 p.2
    rw [jointObjective_def, ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le ⟨g₀, hg₀⟩ (iSup_le fun μ ↦ ?_)
    rw [heq ⟨g₀, hg₀⟩ μ]
    exact ENNReal.ofReal_le_ofReal (hmax μ.1 μ.2)
  · refine le_iInf fun g ↦ le_iSup_of_le ⟨μ_star, hμ_star⟩ ?_
    rw [heq g ⟨μ_star, hμ_star⟩]
    exact ENNReal.ofReal_le_ofReal (hmin g.1 g.2)

/-- **Exact `ℝ≥0∞`-valued minimax value equality for Theorem 2**:
because `ℝ≥0∞` forms a complete lattice and `smoothingLoss` is everywhere nonnegative, the
unbounded Lebesgue-integral minimax value over `(admissibleEstimators, jointAmbiguitySet)` equals
`ENNReal.ofReal (jointObjective μ_star g₀)` without `ℝ`-`ciSup` junk values. -/
theorem theorem2_minimax_ennreal {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef)
    {c : ℝ} (hc : 0 < c) :
    let P := nominalRiccatiCov M L V
    let lam := riskSensitivityLambda P c
    let g₀ := optimalEstimator M L ξHat V
    let μPrior := multivariateGaussian ξHat V
    let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
    let μ_star := μ₀.tilted (fun p ↦ smoothingLoss g₀ p.2 / lam)
    ⨅ g : admissibleEstimators M L μPrior c,
      ⨆ μ : jointAmbiguitySet M L μPrior c,
        ∫⁻ p, ENNReal.ofReal (smoothingLoss g.1 p.2) ∂μ.1 =
      ENNReal.ofReal (jointObjective μ_star g₀) := by
  intro P lam g₀ μPrior μ₀ μ_star
  obtain ⟨_, _, _, _, _, _, _, _, _, hg₀_adm, hμ_mem, _, _, hμ_max, hμ_min⟩ :=
    theorem2_teo_Gauss M L ξHat hV hc
  exact minimax_ennreal_of_saddle M L μPrior c hg₀_adm hμ_mem hμ_max hμ_min

/-- **Zero-tolerance (`c_t = 0`) boundary case (`Final-FI-D-21-01970.tex:590`)**:
when `c = 0`, `θ_t = 0`, the perturbed covariance equals the nominal Riccati covariance
`P̃_{t+1}`, the ambiguity set collapses to the singleton nominal joint measure
`μ₀ = μPrior ⊗ₘ nominalTransitionKernel M L`, and `g_t^0` solves the minimax problem (recovering
the standard fixed-lag smoother). -/
theorem theorem2_zero_tolerance {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n))
    {V : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV : V.PosDef) :
    let P := nominalRiccatiCov M L V
    let g₀ := optimalEstimator M L ξHat V
    let μPrior := multivariateGaussian ξHat V
    let μ₀ := μPrior ⊗ₘ nominalTransitionKernel M L
    riskSensitivityTheta P 0 = 0 ∧
      perturbedCov P 0 = P ∧
      leastFavorableJointCov M L V 0 = jointCov M L V ∧
      (∀ μ ∈ jointAmbiguitySet M L μPrior 0, μ = μ₀) ∧
      g₀ ∈ admissibleEstimators M L μPrior 0 ∧
      μ₀ ∈ jointAmbiguitySet M L μPrior 0 ∧
      (∀ μ ∈ jointAmbiguitySet M L μPrior 0, jointObjective μ g₀ ≤ jointObjective μ₀ g₀) ∧
      (∀ g ∈ admissibleEstimators M L μPrior 0, jointObjective μ₀ g₀ ≤ jointObjective μ₀ g) := by
  intro P g₀ μPrior μ₀
  have hsing : ∀ μ ∈ jointAmbiguitySet M L μPrior 0, μ = μ₀ := by
    intro μ hμ
    rcases mem_jointAmbiguitySet_iff.mp hμ with ⟨hμ_prob, hμ_le⟩
    have hkl0 : klDiv μ μ₀ = 0 := le_antisymm (by simpa using hμ_le) bot_le
    exact klDiv_eq_zero_iff.mp hkl0
  have hg₀_marg : g₀ ∈ marginalAdmissibleEstimators M L μPrior 0 :=
    optimalEstimator_mem_marginalAdmissibleEstimators M L ξHat hV 0
  have hg₀_adm : g₀ ∈ admissibleEstimators M L μPrior 0 := by
    rwa [admissibleEstimators_eq_marginalAdmissibleEstimators]
  have hμ₀_mem : μ₀ ∈ jointAmbiguitySet M L μPrior 0 := by
    rw [mem_jointAmbiguitySet_iff]
    refine ⟨inferInstance, ?_⟩
    dsimp only [μ₀]
    rw [klDiv_self]
    simp
  have hbar : μ₀.snd = multivariateGaussian (jointMean M L ξHat) (jointCov M L V) :=
    snd_compProd_nominalTransitionKernel M L ξHat hV.posSemidef
  refine ⟨riskSensitivityTheta_zero_right P, perturbedCov_zero (posDef_nominalRiccatiCov M L hV),
    leastFavorableJointCov_zero M L hV, hsing, hg₀_adm, hμ₀_mem, ?_, ?_⟩
  · intro μ hμ
    rw [hsing μ hμ]
  · intro g hg
    have hg_marg : g ∈ marginalAdmissibleEstimators M L μPrior 0 := by
      rwa [← admissibleEstimators_eq_marginalAdmissibleEstimators]
    rcases mem_marginalAdmissibleEstimators_iff.mp hg_marg with ⟨hg_meas, hg_int⟩
    have hμ₀_snd_mem : μ₀.snd ∈ marginalAmbiguitySet M L μPrior 0 :=
      snd_mem_marginalAmbiguitySet M L hμ₀_mem
    have hg_int_snd : Integrable (smoothingLoss g)
        (multivariateGaussian (jointMean M L ξHat) (leastFavorableJointCov M L V 0)) := by
      rw [leastFavorableJointCov_zero M L hV, ← hbar]
      exact hg_int μ₀.snd hμ₀_snd_mem
    rw [jointObjective_eq_marginalObjective_snd μ₀ (measurable_optimalEstimator M L ξHat V),
      jointObjective_eq_marginalObjective_snd μ₀ hg_meas, hbar,
      ← leastFavorableJointCov_zero M L hV]
    exact marginalObjective_optimalEstimator_le M L ξHat hV 0 hg_meas hg_int_snd

/-! ### 2. Algorithm 1 and Corollary 1 -/

/-- Single iteration of Algorithm 1 (`\label{code:recentEnd}`, `Final-FI-D-21-01970.tex:581-586`):
updates `(ξ̂_t, Ṽ_t)` to `(ξ̂_{t+1}, Ṽ_{t+1})` given observation `y_t` and tolerance `c_t`. -/
noncomputable def rflsStep {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (s : RflsState L n) (y : EuclideanSpace ℝ (Fin m)) (c : ℝ) : RflsState L n :=
  let P := nominalRiccatiCov M L s.cov
  let θ := riskSensitivityTheta P c
  { mean := optimalEstimator M L s.mean s.cov y
    cov := perturbedCov P θ }

/-- Defining equation for `rflsStep`. -/
theorem rflsStep_def {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (s : RflsState L n) (y : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    rflsStep M L s y c =
      { mean := optimalEstimator M L s.mean s.cov y
        cov := perturbedCov (nominalRiccatiCov M L s.cov)
          (riskSensitivityTheta (nominalRiccatiCov M L s.cov) c) } := by rfl

/-- At zero tolerance `c = 0`, `rflsStep` reduces to the standard fixed-lag Kalman smoother step
(`Final-FI-D-21-01970.tex:590`). -/
theorem rflsStep_zero_tolerance {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {s : RflsState L n} (hV : s.cov.PosDef) (y : EuclideanSpace ℝ (Fin m)) :
    rflsStep M L s y 0 =
      { mean := optimalEstimator M L s.mean s.cov y
        cov := nominalRiccatiCov M L s.cov } := by
  rw [rflsStep_def, riskSensitivityTheta_zero_right,
    perturbedCov_zero (posDef_nominalRiccatiCov M L hV)]

/-- Multi-step execution of Algorithm 1 from initial Gaussian prior
`(ξ̂_0, Ṽ_0)` driven by observations `y_t` and tolerances `c_t`. -/
noncomputable def rflsRun {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) : ℕ → RflsState L n
  | 0 => { mean := ξHat₀, cov := V₀ }
  | t + 1 => rflsStep M L (rflsRun M L ξHat₀ V₀ y c t) (y t) (c t)

/-- Base step of `rflsRun`. -/
@[simp]
theorem rflsRun_zero {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) :
    rflsRun M L ξHat₀ V₀ y c 0 = { mean := ξHat₀, cov := V₀ } := by rfl

/-- Recursive step of `rflsRun`. -/
theorem rflsRun_succ {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) (t : ℕ) :
    rflsRun M L ξHat₀ V₀ y c (t + 1) =
      rflsStep M L (rflsRun M L ξHat₀ V₀ y c t) (y t) (c t) := by rfl

/-- Algorithm 1 Step 3 smoothed state estimate `x̂_{t-L+1 | t} = H̃ ξ̂_{t+1}`. -/
noncomputable def rflsEstimate {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (augH L n).toEuclideanLin (rflsRun M L ξHat₀ V₀ y c (t + 1)).mean

/-- Defining equation for `rflsEstimate`. -/
theorem rflsEstimate_def {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) (t : ℕ) :
    rflsEstimate M L ξHat₀ V₀ y c t =
      (augH L n).toEuclideanLin (rflsRun M L ξHat₀ V₀ y c (t + 1)).mean := by rfl

/-- Algorithm 1's covariance sequence agrees with `rflsCovSeq` from `LeastFavorable.lean`. -/
theorem rflsRun_cov_eq_rflsCovSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) (t : ℕ) :
    (rflsRun M L ξHat₀ V₀ y c t).cov = rflsCovSeq M L V₀ c t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rflsRun_succ, rflsStep_def, rflsCovSeq_succ, ih]

/-- Algorithm 1's covariance sequence agrees with `fullRflsCov` from `EfficientAlgo.lean` driven by
`rflsThetaSeq`. -/
theorem rflsRun_cov_eq_fullRflsCov {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) (t : ℕ) :
    (rflsRun M L ξHat₀ V₀ y c t).cov = fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rflsRun_succ, rflsStep_def, fullRflsCov_succ, ← ih, perturbedCov_def]
    rw [rflsThetaSeq_def, rflsRiccatiSeq_def, ← rflsRun_cov_eq_rflsCovSeq M L ξHat₀ V₀ y c t]

/-- Algorithm 1's mean sequence agrees coordinatewise with `fullRflsMean` from
`EfficientAlgo.lean`. -/
theorem rflsRun_mean_eq_fullRflsMean {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n)) (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (c : ℕ → ℝ) (t : ℕ) :
    (rflsRun M L ξHat₀ V₀ y c t).mean.ofLp =
      fullRflsMean M L (rflsCovSeq M L V₀ c) (fun k ↦ (y k).ofLp) ξHat₀.ofLp t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rflsRun_succ, rflsStep_def, fullRflsMean_succ]
    change (optimalEstimator M L (rflsRun M L ξHat₀ V₀ y c t).mean
        (rflsRun M L ξHat₀ V₀ y c t).cov (y t)).ofLp = _
    rw [optimalEstimator_def, rflsRun_cov_eq_rflsCovSeq M L ξHat₀ V₀ y c t]
    funext p
    change (augA L M.A *ᵥ (rflsRun M L ξHat₀ V₀ y c t).mean.ofLp) p +
        (nominalGain M L (rflsCovSeq M L V₀ c t) *ᵥ
          ((y t).ofLp - augC L M.C *ᵥ (rflsRun M L ξHat₀ V₀ y c t).mean.ofLp)) p = _
    rw [ih]
    rfl

/-- End-to-end equivalence between Algorithm 1 (`rflsEstimate`) and Algorithm 2
(`efficientRflsEstimate` from `EfficientAlgo.lean`) driven by the risk-sensitivity parameters
`θ_t = rflsThetaSeq M L V₀ c t` for every smoothing time `t` with `L ≤ t + 1`. -/
theorem rflsEstimate_eq_efficientRflsEstimate {n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (L : ℕ) (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {t : ℕ} (ht : L ≤ t + 1) :
    (rflsEstimate M L ξHat₀ V₀ y c t).ofLp =
      efficientRflsEstimate (L := L) M (rflsThetaSeq M L V₀ c) (fun k ↦ (y k).ofLp)
        { xHat := blockVec ξHat₀.ofLp 0, V := blockOf V₀ } t := by
  have hStep : ∀ k < t, ((nominalRiccatiCov M L
      (fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ k))⁻¹ -
      rflsThetaSeq M L V₀ c k • ((augH L n)ᵀ * augH L n)).PosDef := by
    intro k _
    have hcov : fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ k = rflsCovSeq M L V₀ c k := by
      rw [← rflsRun_cov_eq_fullRflsCov M L ξHat₀ V₀ y c k,
        rflsRun_cov_eq_rflsCovSeq M L ξHat₀ V₀ y c k]
    rw [hcov, rflsThetaSeq_def, rflsRiccatiSeq_def]
    have hP : (nominalRiccatiCov M L (rflsCovSeq M L V₀ c k)).PosDef :=
      posDef_nominalRiccatiCov M L (posDef_rflsCovSeq M L hV₀ hc k)
    exact (posDef_inv_sub_smul_augH_iff hP _).mpr
      (riskSensitivityTheta_mul_maxEig_lt_one hP (hc k))
  have hcov_eq : rflsCovSeq M L V₀ c = fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ := by
    funext k
    rw [← rflsRun_cov_eq_rflsCovSeq M L ξHat₀ V₀ y c k,
      rflsRun_cov_eq_fullRflsCov M L ξHat₀ V₀ y c k]
  have heff := efficientRflsEstimate_eq_augH_fullRflsMean (L := L) M (rflsThetaSeq M L V₀ c)
    (fun k ↦ (y k).ofLp) ξHat₀.ofLp { xHat := blockVec ξHat₀.ofLp 0, V := blockOf V₀ }
    hV₀ rfl (ofBlocks_blockOf V₀) ht hStep
  rw [rflsEstimate_def]
  change augH L n *ᵥ (rflsRun M L ξHat₀ V₀ y c (t + 1)).mean.ofLp = _
  rw [rflsRun_mean_eq_fullRflsMean M L ξHat₀ V₀ y c (t + 1), hcov_eq, ← heff]

private lemma rflsCovSeq_eq_fullRflsCov {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (k : ℕ) :
    rflsCovSeq M L V₀ c k = fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ k := by
  have h0 : EuclideanSpace ℝ (AugIdx L n) := 0
  have hy : ℕ → EuclideanSpace ℝ (Fin m) := fun _ ↦ 0
  rw [← rflsRun_cov_eq_rflsCovSeq M L h0 V₀ hy c k,
    rflsRun_cov_eq_fullRflsCov M L h0 V₀ hy c k]

private lemma rfls_step_posDef_of_nonneg {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (k : ℕ) :
    ((nominalRiccatiCov M L (fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ k))⁻¹ -
      rflsThetaSeq M L V₀ c k • ((augH L n)ᵀ * augH L n)).PosDef := by
  rw [← rflsCovSeq_eq_fullRflsCov M L V₀ c k, rflsThetaSeq_def, rflsRiccatiSeq_def]
  have hP : (nominalRiccatiCov M L (rflsCovSeq M L V₀ c k)).PosDef :=
    posDef_nominalRiccatiCov M L (posDef_rflsCovSeq M L hV₀ hc k)
  exact (posDef_inv_sub_smul_augH_iff hP _).mpr
    (riskSensitivityTheta_mul_maxEig_lt_one hP (hc k))

private lemma rflsRiccatiSeq_and_theta_eq_of_init_eq {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0) :
    ∀ k, L - 1 ≤ k →
      nominalRiccatiCov M L (rflsCovSeq M L V₀ c k) =
        nominalRiccatiCov M L (rflsCovSeq M L V₀' c k) ∧
      rflsThetaSeq M L V₀ c k = rflsThetaSeq M L V₀' c k := by
  let θ := rflsThetaSeq M L V₀ c
  let θ' := rflsThetaSeq M L V₀' c
  have hStep : ∀ j < L, ((nominalRiccatiCov M L (fullRflsCov M L θ V₀ j))⁻¹ -
      θ j • ((augH L n)ᵀ * augH L n)).PosDef :=
    fun j _ ↦ rfls_step_posDef_of_nonneg M L hV₀ hc j
  have hStep' : ∀ j < L, ((nominalRiccatiCov M L (fullRflsCov M L θ' V₀' j))⁻¹ -
      θ' j • ((augH L n)ᵀ * augH L n)).PosDef :=
    fun j _ ↦ rfls_step_posDef_of_nonneg M L hV₀' hc j
  have hP0 : nominalRiccatiCov M L (rflsCovSeq M L V₀ c (L - 1)) =
      nominalRiccatiCov M L (rflsCovSeq M L V₀' c (L - 1)) := by
    rw [rflsCovSeq_eq_fullRflsCov M L V₀ c (L - 1),
      rflsCovSeq_eq_fullRflsCov M L V₀' c (L - 1)]
    cases L with
    | zero =>
      simp only [Nat.zero_sub, fullRflsCov_zero]
      congr 1
      rw [← ofBlocks_blockOf V₀, ← ofBlocks_blockOf V₀']
      congr 1
      funext j k
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      subst hj; subst hk
      exact h00
    | succ L' =>
      exact nominalRiccatiCov_lag_eq_of_init_eq M (Nat.succ_le_succ (Nat.zero_le L'))
        θ θ' hV₀ hV₀' h00 h0k h0k' hStep hStep'
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero =>
    rw [add_zero]
    refine ⟨hP0, ?_⟩
    rw [rflsThetaSeq_def, rflsThetaSeq_def, rflsRiccatiSeq_def, rflsRiccatiSeq_def, hP0]
  | succ r ih =>
    obtain ⟨ihP, _⟩ := ih
    have hVsucc : rflsCovSeq M L V₀ c (L - 1 + r + 1) =
        rflsCovSeq M L V₀' c (L - 1 + r + 1) := by
      rw [rflsCovSeq_succ, rflsCovSeq_succ, ihP]
    have hPsucc : nominalRiccatiCov M L (rflsCovSeq M L V₀ c (L - 1 + (r + 1))) =
        nominalRiccatiCov M L (rflsCovSeq M L V₀' c (L - 1 + (r + 1))) := by
      rw [← add_assoc, hVsucc]
    refine ⟨hPsucc, ?_⟩
    rw [rflsThetaSeq_def, rflsThetaSeq_def, rflsRiccatiSeq_def, rflsRiccatiSeq_def, hPsucc]

/-- Tolerance-driven Eq. (`\ref{set_init}`) risk-sensitivity invariance: if `V₀, V₀'` share the
`(0, 0)` block with zero `(0, k)` off-diagonal blocks and `c t ≥ 0`, then `rflsThetaSeq` agrees
for all `k ≥ L - 1`. -/
theorem rflsThetaSeq_eq_of_init_eq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0) :
    ∀ k, L - 1 ≤ k → rflsThetaSeq M L V₀ c k = rflsThetaSeq M L V₀' c k :=
  fun k hk ↦ (rflsRiccatiSeq_and_theta_eq_of_init_eq M L hc hV₀ hV₀' h00 h0k h0k' k hk).2

/-- Tolerance-driven Eq. (`\ref{set_init}`) post-lag covariance invariance: if `V₀, V₀'` share the
`(0, 0)` block with zero `(0, k)` off-diagonal blocks and `c t ≥ 0`, then `rflsCovSeq` agrees
identically for all `t ≥ L`. -/
theorem rflsCovSeq_eq_of_init_eq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0) :
    ∀ t, L ≤ t → rflsCovSeq M L V₀ c t = rflsCovSeq M L V₀' c t := by
  intro t ht
  rw [rflsCovSeq_eq_fullRflsCov M L V₀ c t, rflsCovSeq_eq_fullRflsCov M L V₀' c t]
  exact fullRflsCov_eq_of_init_eq M L (rflsThetaSeq M L V₀ c) (rflsThetaSeq M L V₀' c)
    hV₀ hV₀' h00 h0k h0k' (rflsThetaSeq_eq_of_init_eq M L hc hV₀ hV₀' h00 h0k h0k')
    (fun k _ ↦ rfls_step_posDef_of_nonneg M L hV₀ hc k)
    (fun k _ ↦ rfls_step_posDef_of_nonneg M L hV₀' hc k) t ht

/-- **Eq. (`\ref{set_init}`) end-to-end tolerance-driven initialization invariance**: for every
smoothing time `t` with `L ≤ t + 1` and nonnegative tolerance sequence `c`, Algorithm 1's output
`rflsEstimate M L ξHat₀ V₀ y c t` is completely independent of the arbitrary lower blocks of
both `ξHat₀` and `V₀`. -/
theorem rflsEstimate_eq_of_init_eq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {ξHat₀ ξHat₀' : EuclideanSpace ℝ (AugIdx L n)}
    {V₀ V₀' : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef) (hV₀' : V₀'.PosDef)
    (hξ : blockVec ξHat₀.ofLp 0 = blockVec ξHat₀'.ofLp 0)
    (h00 : blockOf V₀ 0 0 = blockOf V₀' 0 0)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    (h0k' : ∀ k : Fin L, blockOf V₀' 0 k.succ = 0)
    {t : ℕ} (ht : L ≤ t + 1) :
    rflsEstimate M L ξHat₀ V₀ y c t = rflsEstimate M L ξHat₀' V₀' y c t := by
  have hcov : rflsCovSeq M L V₀ c = fullRflsCov M L (rflsThetaSeq M L V₀ c) V₀ :=
    funext (rflsCovSeq_eq_fullRflsCov M L V₀ c)
  have hcov' : rflsCovSeq M L V₀' c = fullRflsCov M L (rflsThetaSeq M L V₀' c) V₀' :=
    funext (rflsCovSeq_eq_fullRflsCov M L V₀' c)
  have hmean := augH_fullRflsMean_eq_of_init_eq M L
    (rflsThetaSeq M L V₀ c) (rflsThetaSeq M L V₀' c) (fun k ↦ (y k).ofLp) hV₀ hV₀'
    hξ h00 h0k h0k' (rflsThetaSeq_eq_of_init_eq M L hc hV₀ hV₀' h00 h0k h0k')
    (fun k _ ↦ rfls_step_posDef_of_nonneg M L hV₀ hc k)
    (fun k _ ↦ rfls_step_posDef_of_nonneg M L hV₀' hc k) ht
  ext a
  have ha := congrFun hmean a
  rw [rflsEstimate_def, rflsEstimate_def]
  change (augH L n *ᵥ (rflsRun M L ξHat₀ V₀ y c (t + 1)).mean.ofLp) a =
    (augH L n *ᵥ (rflsRun M L ξHat₀' V₀' y c (t + 1)).mean.ofLp) a
  rw [rflsRun_mean_eq_fullRflsMean M L ξHat₀ V₀ y c (t + 1),
    rflsRun_mean_eq_fullRflsMean M L ξHat₀' V₀' y c (t + 1), hcov, hcov']
  exact ha

/-- **Eq. (`\ref{set_init}`) Algorithm 2 initialization invariance**: for any two block-diagonal
initializations `st₀, st₀' : EfficientRflsState L n` with positive definite full covariances
sharing `xHat` and the `(0, 0)` covariance block `V 0 0` (and zero `(0, k + 1)` off-diagonal
blocks), Algorithm 2 produces identical lag-`L` estimates for every `t` with `L ≤ t + 1`. -/
theorem efficientRflsEstimate_eq_of_init_eq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (L : ℕ) (y : ℕ → Fin m → ℝ) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {st₀ st₀' : EfficientRflsState L n}
    (hV₀ : (ofBlocks st₀.V).PosDef) (hV₀' : (ofBlocks st₀'.V).PosDef)
    (hx : st₀.xHat = st₀'.xHat) (h00 : st₀.V 0 0 = st₀'.V 0 0)
    (h0k : ∀ k : Fin L, st₀.V 0 k.succ = 0) (h0k' : ∀ k : Fin L, st₀'.V 0 k.succ = 0)
    {t : ℕ} (ht : L ≤ t + 1) :
    efficientRflsEstimate (L := L) M (rflsThetaSeq M L (ofBlocks st₀.V) c) y st₀ t =
      efficientRflsEstimate (L := L) M (rflsThetaSeq M L (ofBlocks st₀'.V) c) y st₀' t := by
  let ξ₀ : EuclideanSpace ℝ (AugIdx L n) := WithLp.toLp 2 (fun p : AugIdx L n ↦ st₀.xHat p.2)
  let ξ₀' : EuclideanSpace ℝ (AugIdx L n) := WithLp.toLp 2 (fun p : AugIdx L n ↦ st₀'.xHat p.2)
  let yVec : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (y k)
  have h1 := rflsEstimate_eq_efficientRflsEstimate M L ξ₀ hV₀ yVec hc ht
  have h2 := rflsEstimate_eq_efficientRflsEstimate M L ξ₀' hV₀' yVec hc ht
  have hx₀ : blockVec ξ₀.ofLp 0 = st₀.xHat := by
    ext a
    rw [blockVec_apply]
  have hx₀' : blockVec ξ₀'.ofLp 0 = st₀'.xHat := by
    ext a
    rw [blockVec_apply]
  have hVblk₀ : blockOf (ofBlocks st₀.V) = st₀.V := by
    funext j k
    exact blockOf_ofBlocks st₀.V j k
  have hVblk₀' : blockOf (ofBlocks st₀'.V) = st₀'.V := by
    funext j k
    exact blockOf_ofBlocks st₀'.V j k
  have hξ : blockVec ξ₀.ofLp 0 = blockVec ξ₀'.ofLp 0 := by
    rw [hx₀, hx₀', hx]
  have hinv := rflsEstimate_eq_of_init_eq M L yVec hc hV₀ hV₀' hξ
    (by simpa only [blockOf_ofBlocks] using h00)
    (fun k ↦ by simpa only [blockOf_ofBlocks] using h0k k)
    (fun k ↦ by simpa only [blockOf_ofBlocks] using h0k' k) ht
  have hst : ({ xHat := blockVec ξ₀.ofLp 0, V := blockOf (ofBlocks st₀.V) } :
      EfficientRflsState L n) = st₀ := by
    rw [hx₀, hVblk₀]
  have hst' : ({ xHat := blockVec ξ₀'.ofLp 0, V := blockOf (ofBlocks st₀'.V) } :
      EfficientRflsState L n) = st₀' := by
    rw [hx₀', hVblk₀']
  rw [hst] at h1
  rw [hst'] at h2
  rw [← h1, ← h2, hinv]

/-- **Eq. (`\ref{set_init}`) Algorithm 1–2 bridge**: for any block-diagonal initial covariance `V₀`
(`blockOf V₀ 0 (k + 1) = 0`) and any positive definite diagonal block family `Vblocks` matching
`Vblocks 0 = blockOf V₀ 0 0` (such as Algorithm 2 Step 1), Algorithm 1 (`rflsEstimate`) equals
Algorithm 2 (`efficientRflsEstimate`) initialized at `initBlockDiagCov Vblocks`. -/
theorem rflsEstimate_eq_efficientRflsEstimate_initBlockDiagCov {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    (h0k : ∀ k : Fin L, blockOf V₀ 0 k.succ = 0)
    {Vblocks : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ} (hVb : ∀ j, (Vblocks j).PosDef)
    (h00 : blockOf V₀ 0 0 = Vblocks 0)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {t : ℕ} (ht : L ≤ t + 1) :
    (rflsEstimate M L ξHat₀ V₀ y c t).ofLp =
      efficientRflsEstimate (L := L) M (rflsThetaSeq M L (initBlockDiagCov Vblocks) c)
        (fun k ↦ (y k).ofLp)
        { xHat := blockVec ξHat₀.ofLp 0
          V := fun j k ↦ if j = k then Vblocks j else 0 } t := by
  have hVinit : (initBlockDiagCov Vblocks).PosDef := posDef_initBlockDiagCov hVb
  have hinv := rflsEstimate_eq_of_init_eq M L y hc (ξHat₀ := ξHat₀) (ξHat₀' := ξHat₀)
    hV₀ hVinit rfl (by simpa only [blockOf_initBlockDiagCov, ↓reduceIte] using h00) h0k
    (fun k ↦ by simp [Fin.succ_ne_zero k |>.symm]) ht
  rw [hinv]
  have hbridge := rflsEstimate_eq_efficientRflsEstimate M L ξHat₀ hVinit y hc ht
  have hVeq : blockOf (initBlockDiagCov Vblocks) = fun j k ↦ if j = k then Vblocks j else 0 := by
    funext j k
    exact blockOf_initBlockDiagCov Vblocks j k
  rw [hVeq] at hbridge
  exact hbridge

/-- **Corollary 1 (`Final-FI-D-21-01970.tex:560-565`)**:
for any `StateSpaceModel M` (`rank B = n`, `rank D = m`, `B Dᵀ = 0`), positive definite initial
covariance `V₀ > 0`, and nonnegative tolerance sequence `c_t ≥ 0`, at every time step `t ≥ 0`:
1. The prior covariance `Ṽ_t` is positive definite.
2. The nominal Riccati covariance `P̃_{t+1}` is positive definite.
3. The least-favorable joint distribution `ν_t^0 = N(m_{z_t | Y_{t-1}}, K̃_{z_t | Y_{t-1}}^0)` is
   a non-degenerate Gaussian (`(leastFavorableJointCov ...).PosDef`).
4. The conditional posterior of `ξ_{t+1}` given `y_t` under `ν_t^0` is the non-degenerate Gaussian
   `N(g_t^0(y_t), Ṽ_{t+1})`, which at the realized observation `y t` equals
   `N((rflsRun ... (t + 1)).mean, (rflsRun ... (t + 1)).cov)` with
   `(rflsRun ... (t + 1)).cov > 0`. -/
theorem corollary1_nondegenerate {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    let s := rflsRun M L ξHat₀ V₀ y c t
    let sNext := rflsRun M L ξHat₀ V₀ y c (t + 1)
    let P := nominalRiccatiCov M L s.cov
    let θ := riskSensitivityTheta P (c t)
    let ν₀ := multivariateGaussian (jointMean M L s.mean) (leastFavorableJointCov M L s.cov θ)
    s.cov.PosDef ∧
      P.PosDef ∧
      (leastFavorableJointCov M L s.cov θ).PosDef ∧
      sNext.cov.PosDef ∧
      condDistrib (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) ν₀ =ᵐ[ν₀.map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
        (fun y' ↦ multivariateGaussian (optimalEstimator M L s.mean s.cov y') sNext.cov) ∧
      optimalEstimator M L s.mean s.cov (y t) = sNext.mean := by
  intro s sNext P θ ν₀
  have hVt : s.cov.PosDef := by
    dsimp only [s]
    rw [rflsRun_cov_eq_rflsCovSeq]
    exact posDef_rflsCovSeq M L hV₀ hc t
  have hPt : P.PosDef := posDef_nominalRiccatiCov M L hVt
  have hθ_lt : θ * maxEigBlock P hPt < 1 := riskSensitivityTheta_mul_maxEig_lt_one hPt (hc t)
  have hK0 : (leastFavorableJointCov M L s.cov θ).PosDef :=
    posDef_leastFavorableJointCov M L hVt hθ_lt
  have hVnext : sNext.cov.PosDef := by
    dsimp only [sNext]
    rw [rflsRun_succ, rflsStep_def]
    exact posDef_perturbedCov hPt hθ_lt
  have hcond := condDistrib_leastFavorableJoint M L s.mean hVt hθ_lt (Z := id)
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id ν₀ ν₀)
  have hsNext_cov : sNext.cov = perturbedCov P θ := by
    dsimp only [sNext, P, θ]
    rw [rflsRun_succ, rflsStep_def]
  have hsNext_mean : optimalEstimator M L s.mean s.cov (y t) = sNext.mean := by
    dsimp only [sNext]
    rw [rflsRun_succ, rflsStep_def]
  refine ⟨hVt, hPt, hK0, hVnext, ?_, hsNext_mean⟩
  rw [hsNext_cov]
  exact hcond

/-- **Horizon-level Problem 1 solution along Algorithm 1 (`rflsRun`)**:
for any nominal `StateSpaceModel M`, lag `L`, initial Gaussian prior `N(ξHat₀, V₀)` with
`V₀ > 0`, observations `y`, nonnegative tolerances `c_t ≥ 0`, and horizon `N`, at every step
`t ∈ Finset.range (N + 1)` (i.e. `t = 0, …, N`):
1. The prior, Riccati, least-favorable joint, and posterior covariances are all positive definite.
2. `(g₀ t, μ_star t)` solves the step-`t` minimax problem (`\label{minimax}`, Theorem 2) over
   `(admissibleEstimators, jointAmbiguitySet)` around `prior t = N((s t).mean, (s t).cov)` and
   achieves the exact `ℝ≥0∞` minimax value equality
   `⨅ g, ⨆ μ, ∫⁻ loss = ENNReal.ofReal (J(μ_star, g₀))` with KL divergence
   `klDiv (μ_star t) (μ₀ t) = ENNReal.ofReal (c t)`.
3. The conditional posterior of `ξ_{t+1}` given `y_t` under `ν₀ t = (μ_star t).snd` is
   `N(g₀ t y_t, (s (t + 1)).cov)`, which at the realized observation `y t` equals the next-step
   prior `prior (t + 1) = N((s (t + 1)).mean, (s (t + 1)).cov)`.
4. `rflsEstimate M L ξHat₀ V₀ y c t = H̃ (g₀ t (y t))`, and the step-wise KL divergences sum to
   `∑ t ∈ range (N + 1), ENNReal.ofReal (c t)` across the horizon `[0, N]`. -/
theorem problem1_rflsRun_solution {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (N : ℕ) :
    let s := rflsRun M L ξHat₀ V₀ y c
    let prior : ℕ → Measure (EuclideanSpace ℝ (AugIdx L n)) :=
      fun t ↦ multivariateGaussian (s t).mean (s t).cov
    let P : ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ :=
      fun t ↦ nominalRiccatiCov M L (s t).cov
    let θ : ℕ → ℝ := fun t ↦ riskSensitivityTheta (P t) (c t)
    let g₀ : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (AugIdx L n) :=
      fun t ↦ optimalEstimator M L (s t).mean (s t).cov
    let μ₀ : ℕ → Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m)) :=
      fun t ↦ prior t ⊗ₘ nominalTransitionKernel M L
    let ν₀ : ℕ → Measure (EuclideanSpace ℝ (JointIdx L n m)) :=
      fun t ↦ multivariateGaussian (jointMean M L (s t).mean)
        (leastFavorableJointCov M L (s t).cov (θ t))
    let μ_star : ℕ → Measure (EuclideanSpace ℝ (AugIdx L n) × EuclideanSpace ℝ (JointIdx L n m)) :=
      fun t ↦ (μ₀ t).tilted (fun p ↦ θ t * smoothingLoss (g₀ t) p.2)
    (s 0).mean = ξHat₀ ∧
      (s 0).cov = V₀ ∧
      (s 0).cov.PosDef ∧
      (∀ t ∈ Finset.range (N + 1),
        (s t).cov.PosDef ∧
        (P t).PosDef ∧
        (leastFavorableJointCov M L (s t).cov (θ t)).PosDef ∧
        (s (t + 1)).cov.PosDef ∧
        (s (t + 1)).mean = g₀ t (y t) ∧
        (s (t + 1)).cov = perturbedCov (P t) (θ t) ∧
        rflsEstimate M L ξHat₀ V₀ y c t = (augH L n).toEuclideanLin (g₀ t (y t)) ∧
        g₀ t ∈ admissibleEstimators M L (prior t) (c t) ∧
        μ_star t ∈ jointAmbiguitySet M L (prior t) (c t) ∧
        (μ_star t).snd = ν₀ t ∧
        klDiv (μ_star t) (μ₀ t) = ENNReal.ofReal (c t) ∧
        condDistrib (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
          (fun z ↦ (EuclideanSpace.sumEquivProd z).2) (ν₀ t) =ᵐ[(ν₀ t).map
          (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
          (fun y' ↦ multivariateGaussian (g₀ t y') (s (t + 1)).cov) ∧
        multivariateGaussian (g₀ t (y t)) (s (t + 1)).cov = prior (t + 1) ∧
        (∀ μ ∈ jointAmbiguitySet M L (prior t) (c t),
          jointObjective μ (g₀ t) ≤ jointObjective (μ_star t) (g₀ t)) ∧
        (∀ g ∈ admissibleEstimators M L (prior t) (c t),
          jointObjective (μ_star t) (g₀ t) ≤ jointObjective (μ_star t) g) ∧
        ⨅ g : admissibleEstimators M L (prior t) (c t),
          ⨆ μ : jointAmbiguitySet M L (prior t) (c t),
            ∫⁻ p, ENNReal.ofReal (smoothingLoss g.1 p.2) ∂μ.1 =
          ENNReal.ofReal (jointObjective (μ_star t) (g₀ t))) ∧
      ∑ t ∈ Finset.range (N + 1), klDiv (μ_star t) (μ₀ t) =
        ∑ t ∈ Finset.range (N + 1), ENNReal.ofReal (c t) := by
  intro s prior P θ g₀ μ₀ ν₀ μ_star
  have hstep : ∀ t : ℕ,
      (s t).cov.PosDef ∧
      (P t).PosDef ∧
      (leastFavorableJointCov M L (s t).cov (θ t)).PosDef ∧
      (s (t + 1)).cov.PosDef ∧
      (s (t + 1)).mean = g₀ t (y t) ∧
      (s (t + 1)).cov = perturbedCov (P t) (θ t) ∧
      rflsEstimate M L ξHat₀ V₀ y c t = (augH L n).toEuclideanLin (g₀ t (y t)) ∧
      g₀ t ∈ admissibleEstimators M L (prior t) (c t) ∧
      μ_star t ∈ jointAmbiguitySet M L (prior t) (c t) ∧
      (μ_star t).snd = ν₀ t ∧
      klDiv (μ_star t) (μ₀ t) = ENNReal.ofReal (c t) ∧
      condDistrib (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) (ν₀ t) =ᵐ[(ν₀ t).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2)]
        (fun y' ↦ multivariateGaussian (g₀ t y') (s (t + 1)).cov) ∧
      multivariateGaussian (g₀ t (y t)) (s (t + 1)).cov = prior (t + 1) ∧
      (∀ μ ∈ jointAmbiguitySet M L (prior t) (c t),
        jointObjective μ (g₀ t) ≤ jointObjective (μ_star t) (g₀ t)) ∧
      (∀ g ∈ admissibleEstimators M L (prior t) (c t),
        jointObjective (μ_star t) (g₀ t) ≤ jointObjective (μ_star t) g) ∧
      ⨅ g : admissibleEstimators M L (prior t) (c t),
        ⨆ μ : jointAmbiguitySet M L (prior t) (c t),
          ∫⁻ p, ENNReal.ofReal (smoothingLoss g.1 p.2) ∂μ.1 =
        ENNReal.ofReal (jointObjective (μ_star t) (g₀ t)) := by
    intro t
    obtain ⟨hVt, hPt, hK0, hVnext, hcond, hsNext_mean⟩ :=
      corollary1_nondegenerate M L ξHat₀ hV₀ y hc t
    have hsNext_cov : (s (t + 1)).cov = perturbedCov (P t) (θ t) := by
      dsimp only [s, P, θ]
      rw [rflsRun_succ, rflsStep_def]
    have hest : rflsEstimate M L ξHat₀ V₀ y c t = (augH L n).toEuclideanLin (g₀ t (y t)) := by
      dsimp only [g₀, s]
      rw [rflsEstimate_def, hsNext_mean]
    have hpost_eq : multivariateGaussian (g₀ t (y t)) (s (t + 1)).cov = prior (t + 1) := by
      dsimp only [prior, g₀, s]
      rw [hsNext_mean]
    have h_saddle :
        g₀ t ∈ admissibleEstimators M L (prior t) (c t) ∧
        μ_star t ∈ jointAmbiguitySet M L (prior t) (c t) ∧
        (μ_star t).snd = ν₀ t ∧
        klDiv (μ_star t) (μ₀ t) = ENNReal.ofReal (c t) ∧
        (∀ μ ∈ jointAmbiguitySet M L (prior t) (c t),
          jointObjective μ (g₀ t) ≤ jointObjective (μ_star t) (g₀ t)) ∧
        (∀ g ∈ admissibleEstimators M L (prior t) (c t),
          jointObjective (μ_star t) (g₀ t) ≤ jointObjective (μ_star t) g) := by
      rcases eq_or_lt_of_le (hc t) with hc0 | hc_pos
      · have hθ0 : θ t = 0 := by
          dsimp only [θ]
          rw [← hc0, riskSensitivityTheta_zero_right]
        have hμ_eq : μ_star t = μ₀ t := by
          dsimp only [μ_star]
          simp_rw [hθ0, zero_mul]
          exact tilted_const (μ₀ t) 0
        have hν_eq : ν₀ t =
          multivariateGaussian (jointMean M L (s t).mean) (jointCov M L (s t).cov) := by
          dsimp only [ν₀]
          rw [hθ0, leastFavorableJointCov_zero M L hVt]
        obtain ⟨_, _, _, _, hg₀_adm, hμ₀_mem, hmax, hmin⟩ :=
          theorem2_zero_tolerance M L (s t).mean hVt
        have hkl0 : klDiv (μ₀ t) (μ₀ t) = ENNReal.ofReal 0 := by
          rw [klDiv_self, ENNReal.ofReal_zero]
        have hsnd0 : (μ₀ t).snd = ν₀ t := by
          rw [hν_eq]
          exact snd_compProd_nominalTransitionKernel M L (s t).mean hVt.posSemidef
        rw [← hc0, hμ_eq]
        exact ⟨hg₀_adm, hμ₀_mem, hsnd0, hkl0, hmax, hmin⟩
      · have hθ_eq : θ t = (riskSensitivityLambda (P t) (c t))⁻¹ := by
          dsimp only [θ, P]
          rw [riskSensitivityLambda_def, inv_inv]
        have hμ_eq : μ_star t = (μ₀ t).tilted
            (fun p ↦ smoothingLoss (g₀ t) p.2 / riskSensitivityLambda (P t) (c t)) := by
          dsimp only [μ_star]
          congr 1
          funext p
          rw [hθ_eq, div_eq_mul_inv, mul_comm]
        have hν_eq : ν₀ t = multivariateGaussian (jointMean M L (s t).mean)
            (leastFavorableJointCov M L (s t).cov (riskSensitivityLambda (P t) (c t))⁻¹) := by
          dsimp only [ν₀]
          rw [hθ_eq]
        obtain ⟨_, _, _, _, _, _, _, _, _, hg₀_adm, hμ_mem, hμ_snd, hμ_kl, hμ_max, hμ_min⟩ :=
          theorem2_teo_Gauss M L (s t).mean hVt hc_pos
        rw [hμ_eq, hν_eq]
        exact ⟨hg₀_adm, hμ_mem, hμ_snd, hμ_kl, hμ_max, hμ_min⟩
    obtain ⟨hg₀_adm, hμ_mem, hμ_snd, hμ_kl, hμ_max, hμ_min⟩ := h_saddle
    have hminimax := minimax_ennreal_of_saddle M L (prior t) (c t) hg₀_adm hμ_mem hμ_max hμ_min
    exact ⟨hVt, hPt, hK0, hVnext, hsNext_mean.symm, hsNext_cov, hest, hg₀_adm, hμ_mem, hμ_snd,
      hμ_kl, hcond, hpost_eq, hμ_max, hμ_min, hminimax⟩
  refine ⟨rfl, rfl, hV₀, fun t _ ↦ hstep t, ?_⟩
  exact Finset.sum_congr rfl fun t _ ↦ (hstep t).2.2.2.2.2.2.2.2.2.2.1

/-! ### 3. Closed-Loop Algorithm 2 Runner (`*WithTol`) -/

/-- Closed-loop single step of Algorithm 2 (`\label{efficent}`, Steps 3–27): computes the predicted
block covariance `Ppred = efficientPredictedBlocks M (efficientFilteredBlocks M st.V)` purely in
`n × n` block form, solves Step 20 for `θ` solely from the `n × n` block
`Ppred (Fin.last L) (Fin.last L)` via `reducedRiskSensitivityTheta`, and advances `st` via
`efficientRflsStep`. -/
noncomputable def efficientRflsStepWithTol {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℝ) (y : Fin m → ℝ) (st : EfficientRflsState L n) : EfficientRflsState L n :=
  let Ppred := efficientPredictedBlocks M (efficientFilteredBlocks M st.V)
  let θ := reducedRiskSensitivityTheta (Ppred (Fin.last L) (Fin.last L)) c
  efficientRflsStep M θ y st

/-- Defining equation for `efficientRflsStepWithTol`. -/
theorem efficientRflsStepWithTol_def {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℝ) (y : Fin m → ℝ) (st : EfficientRflsState L n) :
    efficientRflsStepWithTol M c y st =
      efficientRflsStep M
        (reducedRiskSensitivityTheta
          ((efficientPredictedBlocks M (efficientFilteredBlocks M st.V))
            (Fin.last L) (Fin.last L)) c)
        y st := by rfl

/-- Self-contained multi-step closed-loop execution of Algorithm 2 driven
directly by observations `y` and tolerances `c`, without any dependency on `rflsThetaSeq` or the
full `(L + 1)n` solver. -/
noncomputable def efficientRflsRunWithTol {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) : ℕ → EfficientRflsState L n
  | 0 => st₀
  | t + 1 => efficientRflsStepWithTol M (c t) (y t) (efficientRflsRunWithTol M c y st₀ t)

/-- Base step of `efficientRflsRunWithTol`. -/
@[simp]
theorem efficientRflsRunWithTol_zero {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) :
    efficientRflsRunWithTol M c y st₀ 0 = st₀ := by rfl

/-- Recursive step of `efficientRflsRunWithTol`. -/
theorem efficientRflsRunWithTol_succ {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) (t : ℕ) :
    efficientRflsRunWithTol M c y st₀ (t + 1) =
      efficientRflsStepWithTol M (c t) (y t) (efficientRflsRunWithTol M c y st₀ t) := by rfl

/-- Self-contained closed-loop Algorithm 2 Step 31 smoothed estimate
`x̂_{t-L+1 | t}` computed solely from `efficientRflsRunWithTol`. -/
noncomputable def efficientRflsEstimateWithTol {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) (t : ℕ) : Fin n → ℝ :=
  (efficientRflsRunWithTol M c y st₀ (t + 1 - L)).xHat +
    ∑ j ∈ Finset.Icc (t + 1 - L) t,
      if hj : j + L - (t + 1) < L + 1 then
        ((efficientRflsRunWithTol M c y st₀ j).V ⟨j + L - (t + 1), hj⟩ 0 *
          ((efficientRflsRunWithTol M c y st₀ j).V 0 0)⁻¹ *
            efficientGainZero M (efficientRflsRunWithTol M c y st₀ j).V) *ᵥ
          (y j - M.C *ᵥ (efficientRflsRunWithTol M c y st₀ j).xHat)
      else 0

/-- Defining equation for `efficientRflsEstimateWithTol`. -/
theorem efficientRflsEstimateWithTol_def {L n m : ℕ} [NeZero n] (M : StateSpaceModel n m)
    (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ) (st₀ : EfficientRflsState L n) (t : ℕ) :
    efficientRflsEstimateWithTol M c y st₀ t =
      (efficientRflsRunWithTol M c y st₀ (t + 1 - L)).xHat +
        ∑ j ∈ Finset.Icc (t + 1 - L) t,
          if hj : j + L - (t + 1) < L + 1 then
            ((efficientRflsRunWithTol M c y st₀ j).V ⟨j + L - (t + 1), hj⟩ 0 *
              ((efficientRflsRunWithTol M c y st₀ j).V 0 0)⁻¹ *
                efficientGainZero M (efficientRflsRunWithTol M c y st₀ j).V) *ᵥ
              (y j - M.C *ᵥ (efficientRflsRunWithTol M c y st₀ j).xHat)
          else 0 := by rfl

/-- Trajectory equivalence between the self-contained closed-loop Algorithm 2 runner
`efficientRflsRunWithTol` and `efficientRflsRun` driven by `rflsThetaSeq`, proved via
`reducedRiskSensitivityTheta_blockOf_eq`. -/
theorem efficientRflsRunWithTol_eq_efficientRflsRun {L n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ)
    {st₀ : EfficientRflsState L n} (hV₀ : (ofBlocks st₀.V).PosDef)
    (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    efficientRflsRunWithTol M c y st₀ t =
      efficientRflsRun M (rflsThetaSeq M L (ofBlocks st₀.V) c) y st₀ t := by
  induction t with
  | zero => rw [efficientRflsRunWithTol_zero, efficientRflsRun_zero]
  | succ t ih =>
    rw [efficientRflsRunWithTol_succ, efficientRflsRun_succ, ih, efficientRflsStepWithTol_def]
    set θSeq := rflsThetaSeq M L (ofBlocks st₀.V) c
    set st_t := efficientRflsRun M θSeq y st₀ t
    have hVrun : ofBlocks st_t.V = fullRflsCov M L θSeq (ofBlocks st₀.V) t :=
      ofBlocks_efficientRflsRun_V M θSeq y st₀ hV₀ rfl
        (fun k _ ↦ rfls_step_posDef_of_nonneg M L hV₀ hc k) t le_rfl
    have hVcov : ofBlocks st_t.V = rflsCovSeq M L (ofBlocks st₀.V) c t := by
      rw [hVrun, rflsCovSeq_eq_fullRflsCov]
    have hVt_pd : (ofBlocks st_t.V).PosDef := by
      rw [hVcov]
      exact posDef_rflsCovSeq M L hV₀ hc t
    have hPpred :
        ofBlocks (efficientPredictedBlocks M (efficientFilteredBlocks M st_t.V)) =
          rflsRiccatiSeq M L (ofBlocks st₀.V) c t := by
      rw [ofBlocks_efficientPredictedBlocks M hVt_pd.posSemidef, hVcov, rflsRiccatiSeq_def]
    have hPll :
        efficientPredictedBlocks M (efficientFilteredBlocks M st_t.V)
            (Fin.last L) (Fin.last L) =
          blockOf (rflsRiccatiSeq M L (ofBlocks st₀.V) c t) (Fin.last L) (Fin.last L) := by
      rw [← blockOf_ofBlocks
        (efficientPredictedBlocks M (efficientFilteredBlocks M st_t.V)), hPpred]
    have hPt_pd : (rflsRiccatiSeq M L (ofBlocks st₀.V) c t).PosDef :=
      posDef_rflsRiccatiSeq M L hV₀ hc t
    have hθ_eq :
        reducedRiskSensitivityTheta
            (efficientPredictedBlocks M (efficientFilteredBlocks M st_t.V)
              (Fin.last L) (Fin.last L)) (c t) =
          θSeq t := by
      rw [hPll, reducedRiskSensitivityTheta_blockOf_eq hPt_pd (c t), ← rflsThetaSeq_def]
    rw [hθ_eq]

/-- Pointwise equivalence of smoothed outputs between the closed-loop Algorithm 2 runner
`efficientRflsEstimateWithTol` and `efficientRflsEstimate` driven by `rflsThetaSeq`. -/
theorem efficientRflsEstimateWithTol_eq_efficientRflsEstimate {L n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (c : ℕ → ℝ) (y : ℕ → Fin m → ℝ)
    {st₀ : EfficientRflsState L n} (hV₀ : (ofBlocks st₀.V).PosDef)
    (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    efficientRflsEstimateWithTol M c y st₀ t =
      efficientRflsEstimate M (rflsThetaSeq M L (ofBlocks st₀.V) c) y st₀ t := by
  rw [efficientRflsEstimateWithTol_def, efficientRflsEstimate_def,
    efficientRflsRunWithTol_eq_efficientRflsRun M c y hV₀ hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [efficientRflsRunWithTol_eq_efficientRflsRun M c y hV₀ hc j]

/-- **End-to-end equivalence between Algorithm 1 (`rflsEstimate`) and closed-loop Algorithm 2
(`efficientRflsEstimateWithTol`)**: for every positive definite initial covariance `V₀`, nonnegative
tolerance sequence `c`, and smoothing time `t` with `L ≤ t + 1`, Algorithm 1 equals the
self-contained `n × n` block-based Algorithm 2 runner solving Step 20 solely via
`reducedRiskSensitivityTheta`. -/
theorem rflsEstimate_eq_efficientRflsEstimateWithTol {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (ξHat₀ : EuclideanSpace ℝ (AugIdx L n))
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin m)) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {t : ℕ} (ht : L ≤ t + 1) :
    (rflsEstimate M L ξHat₀ V₀ y c t).ofLp =
      efficientRflsEstimateWithTol (L := L) M c (fun k ↦ (y k).ofLp)
        { xHat := blockVec ξHat₀.ofLp 0, V := blockOf V₀ } t := by
  have hstV : (ofBlocks (blockOf V₀)).PosDef := by
    rw [ofBlocks_blockOf]
    exact hV₀
  rw [rflsEstimate_eq_efficientRflsEstimate M L ξHat₀ hV₀ y hc ht,
    efficientRflsEstimateWithTol_eq_efficientRflsEstimate M c (fun k ↦ (y k).ofLp) hstV hc t,
    ofBlocks_blockOf]

/-- **Eq. (`\ref{set_init}`) closed-loop Algorithm 2 initialization invariance**: for any two
initializations `st₀, st₀' : EfficientRflsState L n` with positive definite full covariances sharing
`xHat` and the `(0, 0)` covariance block `V 0 0` (and zero `(0, k + 1)` off-diagonal blocks),
`efficientRflsEstimateWithTol` produces identical lag-`L` smoothed estimates for all `t` with
`L ≤ t + 1`. -/
theorem efficientRflsEstimateWithTol_eq_of_init_eq {n m : ℕ} [NeZero n]
    (M : StateSpaceModel n m) (L : ℕ) (y : ℕ → Fin m → ℝ) {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t)
    {st₀ st₀' : EfficientRflsState L n}
    (hV₀ : (ofBlocks st₀.V).PosDef) (hV₀' : (ofBlocks st₀'.V).PosDef)
    (hx : st₀.xHat = st₀'.xHat) (h00 : st₀.V 0 0 = st₀'.V 0 0)
    (h0k : ∀ k : Fin L, st₀.V 0 k.succ = 0) (h0k' : ∀ k : Fin L, st₀'.V 0 k.succ = 0)
    {t : ℕ} (ht : L ≤ t + 1) :
    efficientRflsEstimateWithTol (L := L) M c y st₀ t =
      efficientRflsEstimateWithTol (L := L) M c y st₀' t := by
  rw [efficientRflsEstimateWithTol_eq_efficientRflsEstimate M c y hV₀ hc t,
    efficientRflsEstimateWithTol_eq_efficientRflsEstimate M c y hV₀' hc t]
  exact efficientRflsEstimate_eq_of_init_eq M L y hc hV₀ hV₀' hx h00 h0k h0k' ht

/-! ### 4. Remark 1 (`Final-FI-D-21-01970.tex:592-593`): Deterministic Input (Repaired & Literal) -/

/-- Repaired augmented deterministic input vector `[u_tᵀ, 0, …, 0]ᵀ ∈ ℝ^{(L+1)n}` for a system
`x_{t+1} = A x_t + B v_t + u_t`: only block `0` receives the new input `u_t`, while blocks
`1, …, L` shift existing states `x_t, …, x_{t-L+1}` verbatim. -/
def augInput {L n : ℕ} (u : Fin n → ℝ) : AugIdx L n → ℝ :=
  fun p ↦ if p.1 = 0 then u p.2 else 0

/-- Block `0` of `augInput u` equals `u`. -/
@[simp]
theorem blockVec_augInput_zero {L n : ℕ} (u : Fin n → ℝ) :
    blockVec (augInput (L := L) u) 0 = u := by
  funext i
  rw [blockVec_apply]
  simp [augInput]

/-- Every shifted block `j.succ` of `augInput u` is `0`. -/
@[simp]
theorem blockVec_augInput_succ {L n : ℕ} (u : Fin n → ℝ) (j : Fin L) :
    blockVec (augInput (L := L) u) j.succ = 0 := by
  funext i
  rw [blockVec_apply]
  simp [augInput]

/-- `EuclideanSpace` version of the repaired augmented deterministic input `[u_tᵀ, 0, …, 0]ᵀ`. -/
def augInputVec {L n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (AugIdx L n) :=
  WithLp.toLp 2 (augInput u.ofLp)

/-- Underlying coordinate function of `augInputVec u`. -/
@[simp]
theorem augInputVec_ofLp {L n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (augInputVec (L := L) u).ofLp = augInput u.ofLp := by rfl

/-- Exact augmented state-space transition with deterministic input `x_{t+1} = A x_t + B v_t + u_t`:
if `ξ_t` stacks `(x_t, x_{t-1}, …, x_{t-L})` and `ξ_{t+1}` stacks `(x_{t+1}, x_t, …, x_{t-L+1})`,
then `ξ_{t+1} = Ã ξ_t + B̃ v_t + [u_tᵀ, 0, …, 0]ᵀ` (`augInput u_t`), NOT `Ã ξ_t + B̃ v_t + w_t`
with past inputs in blocks `1, …, L`. -/
theorem augState_with_input_step {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξ ξNext : AugIdx L n → ℝ) (v : Fin (m + n) → ℝ) (u : Fin n → ℝ)
    (h0 : blockVec ξNext 0 = M.A *ᵥ blockVec ξ 0 + M.B *ᵥ v + u)
    (hshift : ∀ j : Fin L, blockVec ξNext j.succ = blockVec ξ j.castSucc) :
    ξNext = augA L M.A *ᵥ ξ + augB L M.B *ᵥ v + augInput u := by
  funext ⟨k, i⟩
  refine Fin.cases ?_ ?_ k
  · have h0i := congr_fun h0 i
    have hA0 := congr_fun (blockVec_augA_mulVec_zero L M.A ξ) i
    have hB0 : (augB L M.B *ᵥ v) (0, i) = (M.B *ᵥ v) i := by
      simp [Matrix.mulVec, dotProduct, augB_apply]
    have hu0 : augInput (L := L) u (0, i) = u i := by simp [augInput]
    rw [blockVec_apply] at h0i hA0
    simp only [Pi.add_apply] at h0i ⊢
    rw [h0i, ← hA0, hB0, hu0]
  · intro j
    have hji := congr_fun (hshift j) i
    have hAj := congr_fun (blockVec_augA_mulVec_succ L M.A ξ j) i
    have hBj : (augB L M.B *ᵥ v) (j.succ, i) = 0 := by
      simp [Matrix.mulVec, dotProduct, augB_apply]
    have huj : augInput (L := L) u (j.succ, i) = 0 := by simp [augInput]
    rw [blockVec_apply] at hji hAj
    simp only [Pi.add_apply]
    rw [hji, ← hAj, hBj, huj, add_zero, add_zero]

/-- Repaired optimal affine smoother with deterministic state input `u_t`:
`g_t^{0,u}(y_t) = Ã ξ̂_t + G̃_t (y_t - C̃ ξ̂_t) + [u_tᵀ, 0, …, 0]ᵀ`. -/
noncomputable def optimalEstimatorWithInput {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (AugIdx L n) :=
  optimalEstimator M L ξHat V y + augInputVec u

/-- Defining equation for `optimalEstimatorWithInput`. -/
theorem optimalEstimatorWithInput_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    optimalEstimatorWithInput M L ξHat V u y =
      optimalEstimator M L ξHat V y + augInputVec u := by rfl

/-- Exact error invariance under the repaired deterministic-input update: when the state evolves as
`ξ_{t+1}^u = ξ_{t+1} + [u_tᵀ, 0, …, 0]ᵀ`, the estimation error `ξ_{t+1}^u - g_t^{0,u}(y_t)` equals
the zero-input error `ξ_{t+1} - g_t^0(y_t)`, so the quadratic loss, KL divergence, Riccati
recursion, and risk-sensitivity parameter `θ_t` are completely unchanged. -/
theorem optimalEstimatorWithInput_error_eq {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (ξHat : EuclideanSpace ℝ (AugIdx L n)) (V : Matrix (AugIdx L n) (AugIdx L n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (ξNext : EuclideanSpace ℝ (AugIdx L n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (ξNext + augInputVec u) - optimalEstimatorWithInput M L ξHat V u y =
      ξNext - optimalEstimator M L ξHat V y := by
  rw [optimalEstimatorWithInput_def]
  abel

/-- Literal Remark 1 input vector from `Final-FI-D-21-01970.tex:593`: stacks `u_t, u_{t-1}, …,
u_{t-L+1}` into blocks `0, …, L - 1` (with `0` in block `L`, since the paper's displayed
`w_t = [u_tᵀ, u_{t-1}ᵀ, …, u_{t-L+1}ᵀ]ᵀ` has only `L` blocks rather than `L + 1`). Used in
`Examples.lean` to certify the double-counting counterexample. -/
def literalRemark1Input {L n : ℕ} (uHist : Fin L → Fin n → ℝ) : AugIdx L n → ℝ :=
  fun p ↦ if h : p.1.val < L then uHist ⟨p.1.val, h⟩ p.2 else 0

/-- Block evaluation of `literalRemark1Input` on blocks `j < L`. -/
theorem blockVec_literalRemark1Input_castSucc {L n : ℕ} (uHist : Fin L → Fin n → ℝ)
    (j : Fin L) :
    blockVec (literalRemark1Input uHist) j.castSucc = uHist j := by
  funext i
  rw [blockVec_apply]
  simp [literalRemark1Input, j.isLt]

/-- Block evaluation of `literalRemark1Input` on the last block `L`. -/
@[simp]
theorem blockVec_literalRemark1Input_last {L n : ℕ} (uHist : Fin L → Fin n → ℝ) :
    blockVec (literalRemark1Input uHist) (Fin.last L) = 0 := by
  funext i
  rw [blockVec_apply]
  simp [literalRemark1Input]

end Papers.arxiv_2210_16802
