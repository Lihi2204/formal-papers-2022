module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Quantum
   Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars",
   arXiv:2211.02228 (v2), https://arxiv.org/abs/2211.02228. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02228.KrausEquivalence
public import Papers.arxiv_2211_02228.OptimalStrategies

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Fundamental Limits of Genuine Detection Rate and Quantum Radar Spoofing

This module establishes the fundamental upper and lower bounds on the passive quantum detector's
genuine detection rate under optimal relative-entropy-regularized man-in-the-middle attacks,
together with the perturbation-regime specification, non-commuting witnesses, exponential sharpness,
end-to-end Kraus Stackelberg equilibrium synthesis, and the three-mode photonic quantum radar
spoofing case study from Yinan Hu and Quanyan Zhu, *Quantum Man-in-the-middle Attacks: a
Game-theoretic Approach with Applications to Radars* (`arXiv:2211.02228v2`), proved unconditionally
under standard Lean axioms:

1. **Unconditional fundamental bounds on genuine detection rate**:
   - Strict positivity and unit upper bound `optimalPartitionFunction_mem_Ioc` (`0 < Z₁ ≤ 1`) via
     Loewner monotonicity of `Tr ∘ exp`.
   - Exact matrix-exponential differential inequality `re_trace_mul_exp_sub_smul_ge`
     (`Re Tr(P exp A) e^{-β} ≤ Re Tr(P exp(A - β • P))` for Hermitian `A`, POVM effect `P`, and
     `β ≥ 0`) via the second Fréchet derivative of `Tr ∘ exp` and convex divided-difference bounds.
   - Combined two-sided sandwich `fundamental_limit_detection_rate_of_isEffect`,
     `fundamental_limit_detection_rate`,
     `QuantumMITMStackelbergGame.fundamental_limit_detection_rate`, and the full Kraus Stackelberg
     equilibrium theorem `QuantumMITMStackelbergGame.exists_kraus_stackelberg_equilibrium`, holding
     for all `lam > 0` without any perturbative smallness or spectral-gap assumptions.
2. **Perturbation regime, non-commuting witness, and exponential sharpness**:
   - The spectral-gap perturbation condition `IsPerturbationRegime`, corollary
     `fundamental_limit_detection_rate_of_isPerturbationRegime`, concrete rational non-commuting
     witness `exists_noncommuting_isPerturbationRegime`, and tightness witness
     `exists_genuineDetectionRate_lt_mul_exp_add` showing the attenuation factor `e^{-1/lam}`
     cannot be improved.
3. **Quantum radar target-detection case study**:
   - Fock-mode mixed states `radarDensityH0` and `radarDensityH1`, density-matrix validity,
     commutativity `commute_radarDensityH1_radarDensityH0`, explicit diagonal representation and
     strict positivity on `Fin 3`, exact Helstrom projection `Matrix.single 2 2 1` when
     `1 - x ≤ τ`, closed-form counterfactual and genuine detection rates, strict monotonicity
     `genuineDetectionRate_radar_strictMono_lam` in `lam`, noise-coincident degradation when
     `eₗ = eₖ` (`detectorBayesRisk_radar_coincident_gt`), and the benchmark game
     `quantumRadarBenchmarkGame` at `N_B = 2 / 5`, `x = 9 / 10`, `c₀ = c₁ = 1 / 2`.

## Main declarations

- `Papers.arxiv_2211_02228.optimalPartitionFunction_mem_Ioc`,
  `Papers.arxiv_2211_02228.re_trace_mul_exp_sub_smul_ge`,
  `Papers.arxiv_2211_02228.detectionRate_mul_exp_le_genuineDetectionRate_of_isEffect`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_le_detectionRate_of_isEffect`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_mem_Icc`,
  `Papers.arxiv_2211_02228.fundamental_limit_detection_rate_of_isEffect`,
  `Papers.arxiv_2211_02228.fundamental_limit_detection_rate`,
  `Papers.arxiv_2211_02228.QuantumMITMStackelbergGame.fundamental_limit_detection_rate`,
  `Papers.arxiv_2211_02228.QuantumMITMStackelbergGame.exists_kraus_stackelberg_equilibrium`
- `Papers.arxiv_2211_02228.cfc_spectralDensity`,
  `Papers.arxiv_2211_02228.posDef_spectralDensity`,
  `Papers.arxiv_2211_02228.IsPerturbationRegime`,
  `Papers.arxiv_2211_02228.strictAnti_pos_suffix_impossible`,
  `Papers.arxiv_2211_02228.fundamental_limit_detection_rate_of_isPerturbationRegime`,
  `Papers.arxiv_2211_02228.exists_noncommuting_isPerturbationRegime`,
  `Papers.arxiv_2211_02228.exists_genuineDetectionRate_lt_mul_exp_add`
- `Papers.arxiv_2211_02228.radarDensityH0`, `Papers.arxiv_2211_02228.radarDensityH1`,
  `Papers.arxiv_2211_02228.isDensityMatrix_radarDensityH0`,
  `Papers.arxiv_2211_02228.isDensityMatrix_radarDensityH1`,
  `Papers.arxiv_2211_02228.commute_radarDensityH1_radarDensityH0`,
  `Papers.arxiv_2211_02228.radarDensityH0_eq_diagonal`,
  `Papers.arxiv_2211_02228.radarDensityH1_eq_diagonal`,
  `Papers.arxiv_2211_02228.posDef_radarDensityH1_fin3`,
  `Papers.arxiv_2211_02228.helstromProjection_radar_fin3`,
  `Papers.arxiv_2211_02228.detectionRate_radar_fin3`,
  `Papers.arxiv_2211_02228.falseAlarmRate_radar_fin3`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_radar_fin3`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_radar_strictMono_lam`,
  `Papers.arxiv_2211_02228.quantumRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.optimalMeasurement_quantumRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.detectionRate_quantumRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.falseAlarmRate_quantumRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_quantumRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_bounds_quantumRadarBenchmarkGame`

## Source correspondence

- `MAIN_ICASSP_PAPER.tex`, Section 2 and Appendix 5.3:
  - Eq. (11) and Proposition 2 (lines 337–350):
    `optimalPartitionFunction_mem_Ioc`, `re_trace_mul_exp_sub_smul_ge`,
    `genuineDetectionRate_le_detectionRate`, `genuineDetectionRate_mem_Icc`,
    `fundamental_limit_detection_rate_of_isEffect`, `fundamental_limit_detection_rate`,
    `QuantumMITMStackelbergGame.fundamental_limit_detection_rate`.
  - Appendix 5.3 Assumption 1 and Eqs. (30)–(31) (lines 539–636): `IsPerturbationRegime`,
    `strictAnti_pos_suffix_impossible`,
    `fundamental_limit_detection_rate_of_isPerturbationRegime`,
    `exists_noncommuting_isPerturbationRegime`, `exists_genuineDetectionRate_lt_mul_exp_add`.
- `MAIN_ICASSP_PAPER.tex`, Section 3:
  - Eq. (13) (lines 360–368): `radarDensityH0`,
    `radarDensityH1`, `isDensityMatrix_radarDensityH0`, `isDensityMatrix_radarDensityH1`,
    `commute_radarDensityH1_radarDensityH0`.
  - Benchmark analysis and Figures 2–3 (lines 377–390): `radarDensityH0_eq_diagonal`,
    `radarDensityH1_eq_diagonal`, `posDef_radarDensityH1_fin3`, `helstromProjection_radar_fin3`,
    `detectionRate_radar_fin3`, `falseAlarmRate_radar_fin3`, `genuineDetectionRate_radar_fin3`,
    `genuineDetectionRate_radar_strictMono_lam`, `quantumRadarBenchmarkGame`.
-/

public section

noncomputable section

open scoped ComplexOrder ContDiff InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2211_02228

/-! ### Section 1: Fundamental Upper and Lower Bounds on Genuine Detection Rate -/

section FundamentalLimits

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- For any positive-definite density matrix `ρ₁`, positive semidefinite operator `P`, and
`lam > 0`, the attacker's normalization partition function `optimalPartitionFunction ρ₁ P lam`
lies in `(0, 1]`. -/
theorem optimalPartitionFunction_mem_Ioc [DecidableEq n] {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hP : P.PosSemidef) (hlam : 0 < lam) :
    optimalPartitionFunction ρ₁ P lam ∈ Set.Ioc (0 : ℝ) 1 := by
  have : Nonempty n := hρ₁.nonempty
  have hlog : (cfc Real.log ρ₁).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log ρ₁)
  have hsmul : (lam⁻¹ • P).PosSemidef := hP.smul (inv_nonneg.mpr hlam.le)
  have hA : (cfc Real.log ρ₁ - lam⁻¹ • P).IsHermitian := hlog.sub hsmul.isHermitian
  rw [optimalPartitionFunction_def]
  refine ⟨hA.re_trace_exp_pos, ?_⟩
  have hdiff : (cfc Real.log ρ₁ - (cfc Real.log ρ₁ - lam⁻¹ • P)).PosSemidef := by
    simpa only [sub_sub_cancel] using hsmul
  have hmono := hA.re_trace_exp_mono hdiff
  rwa [hρ₁_pos.exp_cfc_log, hρ₁.re_trace] at hmono

private lemma posSemidef_sub_sq_of_isEffect [DecidableEq n] {P : Matrix n n 𝕜}
    (hP : P.IsEffect) : (P - P ^ 2).PosSemidef := by
  let Q : Matrix n n 𝕜 := 1 - P
  have hQ : Q.PosSemidef := hP.one_sub.posSemidef
  have hsum : (Q * P * Qᴴ + P * Q * Pᴴ).PosSemidef :=
    (hP.posSemidef.mul_mul_conjTranspose_same Q).add (hQ.mul_mul_conjTranspose_same P)
  have hid : Q * P * Qᴴ + P * Q * Pᴴ = P - P ^ 2 := by
    rw [hQ.isHermitian.eq, hP.isHermitian.eq]
    simp only [Q, sq, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
    abel
  rwa [hid] at hsum

private lemma re_traceSpectralHessian_exp_le [DecidableEq n]
    (X : selfAdjoint (Matrix n n 𝕜)) {P : Matrix n n 𝕜} (hP : P.IsEffect) :
    let Ps : selfAdjoint (Matrix n n 𝕜) :=
      ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩
    RCLike.re (Matrix.traceSpectralHessianCLM Real.exp X Ps Ps) ≤
      RCLike.re (P * NormedSpace.exp (X : Matrix n n 𝕜)).trace := by
  intro Ps
  have hX : (X : Matrix n n 𝕜).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2
  have hconv : ConvexOn ℝ Set.univ (deriv Real.exp) := by
    simpa only [Real.deriv_exp] using convexOn_exp
  have hhess : RCLike.re (Matrix.traceSpectralHessianCLM Real.exp X Ps Ps) ≤
      RCLike.re (cfc Real.exp (X : Matrix n n 𝕜) * P ^ 2).trace := by
    refine Matrix.re_traceSpectralHessianCLM_self_le_trace_cfc_mul_sq
      (f := Real.exp) (g := Real.exp) (fun i j ↦ ?_) Ps
    have hd := Matrix.dividedDiffMatrix_le_half_add_of_convexOn isOpen_univ convex_univ
      Real.contDiff_exp.contDiffOn hconv (X : Matrix n n 𝕜) hX (Set.subset_univ _) i j
    simpa only [Matrix.dividedDiffMatrix_apply, Real.deriv_exp] using hd
  rw [hX.cfc_exp] at hhess
  have hsub_nn : 0 ≤ RCLike.re (NormedSpace.exp (X : Matrix n n 𝕜) * (P - P ^ 2)).trace :=
    re_trace_mul_nonneg_of_posSemidef hX.posDef_exp.posSemidef (posSemidef_sub_sq_of_isEffect hP)
  rw [mul_sub, Matrix.trace_sub, map_sub, sub_nonneg,
    Matrix.trace_mul_comm (NormedSpace.exp (X : Matrix n n 𝕜)) P] at hsub_nn
  exact hhess.trans hsub_nn

/-- **Exact exponential attenuation lower bound for `Tr(P exp(A - β • P))`**: for every Hermitian
matrix `A`, POVM effect `P`, and `β ≥ 0`,
`Re Tr(P exp A) * exp (-β) ≤ Re Tr(P exp(A - β • P))`. -/
theorem re_trace_mul_exp_sub_smul_ge [DecidableEq n] {A P : Matrix n n 𝕜} {β : ℝ}
    (hA : A.IsHermitian) (hP : P.IsEffect) (hβ : 0 ≤ β) :
    RCLike.re (P * NormedSpace.exp A).trace * Real.exp (-β) ≤
      RCLike.re (P * NormedSpace.exp (A - β • P)).trace := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let As : selfAdjoint (Matrix n n 𝕜) := ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA⟩
  let Ps : selfAdjoint (Matrix n n 𝕜) :=
    ⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩
  let ψ : ℝ → ℝ := fun t ↦ RCLike.re (Matrix.traceSpectralGradCLM Real.exp (As - t • Ps) Ps)
  have hψ_eq : ∀ t : ℝ, ψ t = RCLike.re (P * NormedSpace.exp (A - t • P)).trace := fun t ↦ by
    have hAt : (A - t • P).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (As - t • Ps).2
    dsimp only [ψ]
    rw [Matrix.traceSpectralGradCLM_apply]
    have hcoe : ((As - t • Ps : selfAdjoint (Matrix n n 𝕜)) : Matrix n n 𝕜) = A - t • P := rfl
    have hPs : (Ps : Matrix n n 𝕜) = P := rfl
    rw [hcoe, hPs, Real.deriv_exp, hAt.cfc_exp, Matrix.trace_mul_comm]
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (-RCLike.re (Matrix.traceSpectralHessianCLM Real.exp (As - t • Ps) Ps Ps)) t := fun t ↦ by
    let evalPs : (selfAdjoint (Matrix n n 𝕜) →L[ℝ] 𝕜) →L[ℝ] ℝ :=
      (RCLike.reCLM (K := 𝕜)).comp (ContinuousLinearMap.apply ℝ 𝕜 Ps)
    let L : ℝ →L[ℝ] selfAdjoint (Matrix n n 𝕜) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (-Ps)
    have hline : HasFDerivAt (fun s : ℝ ↦ As + L s) L t := L.hasFDerivAt.const_add As
    have hgrad := evalPs.hasFDerivAt.comp (As + L t)
      (Matrix.hasFDerivAt_traceSpectralGradCLM Real.contDiff_exp (As + L t))
    have hcomp := (hgrad.comp t hline).hasDerivAt
    have hfun : (evalPs ∘ Matrix.traceSpectralGradCLM Real.exp) ∘ (fun s : ℝ ↦ As + L s) = ψ := by
      ext s
      simp [Function.comp_apply, evalPs, L, ψ, smul_neg, sub_eq_add_neg]
    rw [hfun] at hcomp
    simpa only [evalPs, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, one_smul, smul_neg, ← sub_eq_add_neg, map_neg,
      neg_apply, ContinuousLinearMap.apply_apply, RCLike.reCLM_apply] using
      hcomp
  let ϕ : ℝ → ℝ := fun t ↦ Real.exp t * ψ t
  have hϕ_deriv : ∀ t : ℝ, HasDerivAt ϕ
      (Real.exp t * ψ t +
        Real.exp t * (-RCLike.re (Matrix.traceSpectralHessianCLM Real.exp (As - t • Ps) Ps Ps)))
      t := fun t ↦ (Real.hasDerivAt_exp t).mul (hψ_deriv t)
  have hϕ_diff : Differentiable ℝ ϕ := fun t ↦ (hϕ_deriv t).differentiableAt
  have hϕ_mono : Monotone ϕ := monotone_of_deriv_nonneg hϕ_diff fun t ↦ by
    rw [(hϕ_deriv t).deriv]
    have hle : RCLike.re (Matrix.traceSpectralHessianCLM Real.exp (As - t • Ps) Ps Ps) ≤ ψ t := by
      rw [hψ_eq t]
      exact re_traceSpectralHessian_exp_le (As - t • Ps) hP
    have hdiff_nn :
        0 ≤ ψ t - RCLike.re (Matrix.traceSpectralHessianCLM Real.exp (As - t • Ps) Ps Ps) :=
      sub_nonneg.mpr hle
    have hexp_nn : 0 ≤ Real.exp t := (Real.exp_pos t).le
    nlinarith
  have h0β : ϕ 0 ≤ ϕ β := hϕ_mono hβ
  have hmul := mul_le_mul_of_nonneg_right h0β (Real.exp_pos (-β)).le
  have h0 : ϕ 0 = RCLike.re (P * NormedSpace.exp A).trace := by
    simp [ϕ, hψ_eq 0]
  have hβ_simp : ϕ β * Real.exp (-β) = RCLike.re (P * NormedSpace.exp (A - β • P)).trace := by
    calc
      Real.exp β * ψ β * Real.exp (-β) = ψ β * (Real.exp β * Real.exp (-β)) := by ring
      _ = ψ β := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = RCLike.re (P * NormedSpace.exp (A - β • P)).trace := hψ_eq β
  rwa [h0, hβ_simp] at hmul

/-- Exponential lower bound on the genuine detection rate: for every positive-definite density
matrix `ρ₁`, POVM effect `P`, and `lam > 0`,
`detectionRate ρ₁ P * exp (-lam⁻¹) ≤ genuineDetectionRate ρ₁ P lam`. -/
theorem detectionRate_mul_exp_le_genuineDetectionRate_of_isEffect [DecidableEq n]
    {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hP : P.IsEffect) (hlam : 0 < lam) :
    detectionRate ρ₁ P * Real.exp (-lam⁻¹) ≤ genuineDetectionRate ρ₁ P lam := by
  have hZ := optimalPartitionFunction_mem_Ioc hρ₁ hρ₁_pos hP.posSemidef hlam
  have hlog : (cfc Real.log ρ₁).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log ρ₁)
  have hnum := re_trace_mul_exp_sub_smul_ge hlog hP (inv_nonneg.mpr hlam.le)
  rw [hρ₁_pos.exp_cfc_log, ← detectionRate_def] at hnum
  have hZ_inv : 1 ≤ (optimalPartitionFunction ρ₁ P lam)⁻¹ := one_le_inv₀ hZ.1 |>.mpr hZ.2
  have hlhs_nn : 0 ≤ detectionRate ρ₁ P * Real.exp (-lam⁻¹) :=
    mul_nonneg (detectionRate_mem_Icc hρ₁ hP).1 (Real.exp_pos _).le
  rw [genuineDetectionRate_def, optimalAttackerDensity1_def,
    detectionRate_def (_ • _) P, mul_smul_comm, Matrix.trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  calc
    detectionRate ρ₁ P * Real.exp (-lam⁻¹) =
        1 * (detectionRate ρ₁ P * Real.exp (-lam⁻¹)) := (one_mul _).symm
    _ ≤ (optimalPartitionFunction ρ₁ P lam)⁻¹ *
          RCLike.re (P * NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P)).trace :=
        mul_le_mul hZ_inv hnum hlhs_nn (inv_nonneg.mpr hZ.1.le)

/-- Variational upper bound on the genuine detection rate for any POVM effect `P`:
`genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P`. -/
theorem genuineDetectionRate_le_detectionRate_of_isEffect [DecidableEq n]
    {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hP : P.IsEffect) (hlam : 0 < lam) :
    genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P :=
  genuineDetectionRate_le_detectionRate hρ₁ hρ₁_pos hP.isHermitian hlam

/-- For any density matrix `ρ₁`, POVM effect `P`, and `lam > 0`, the genuine detection rate
`genuineDetectionRate ρ₁ P lam` lies in `[0, 1]`. -/
theorem genuineDetectionRate_mem_Icc [DecidableEq n] {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hP : P.IsEffect) (hlam : 0 < lam) :
    genuineDetectionRate ρ₁ P lam ∈ Set.Icc (0 : ℝ) 1 := by
  have : Nonempty n := hρ₁.nonempty
  rw [genuineDetectionRate_def]
  exact detectionRate_mem_Icc (isDensityMatrix_optimalAttackerDensity1 ρ₁ hP.isHermitian hlam.ne')
    hP

/-- **Fundamental upper and lower bounds on genuine detection rate for POVM effects**: for every
positive-definite density matrix `ρ₁`, POVM effect `P`, and `lam > 0`,
`detectionRate ρ₁ P * exp (-lam⁻¹) ≤ genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P`. -/
theorem fundamental_limit_detection_rate_of_isEffect [DecidableEq n]
    {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hP : P.IsEffect) (hlam : 0 < lam) :
    detectionRate ρ₁ P * Real.exp (-lam⁻¹) ≤ genuineDetectionRate ρ₁ P lam ∧
      genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P :=
  ⟨detectionRate_mul_exp_le_genuineDetectionRate_of_isEffect hρ₁ hρ₁_pos hP hlam,
    genuineDetectionRate_le_detectionRate_of_isEffect hρ₁ hρ₁_pos hP hlam⟩

/-- **Fundamental upper and lower bounds on genuine detection rate for orthogonal projections**:
for every positive-definite density matrix `ρ₁`, star-projection `P`, and `lam > 0`,
`detectionRate ρ₁ P * exp (-lam⁻¹) ≤ genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P`. -/
theorem fundamental_limit_detection_rate [DecidableEq n]
    {ρ₁ P : Matrix n n 𝕜} {lam : ℝ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₁_pos : ρ₁.PosDef) (hP : IsStarProjection P) (hlam : 0 < lam) :
    detectionRate ρ₁ P * Real.exp (-lam⁻¹) ≤ genuineDetectionRate ρ₁ P lam ∧
      genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P :=
  fundamental_limit_detection_rate_of_isEffect hρ₁ hρ₁_pos (isEffect_of_isStarProjection hP) hlam

/-- **Stackelberg equilibrium detection-rate sandwich**: in any `QuantumMITMStackelbergGame` whose
target density `G.ρ₁` is positive definite, the follower's Helstrom optimal measurement
`G.optimalMeasurement` satisfies
`P_D(Π₁*) * exp (-lam⁻¹) ≤ P̄_D(Π₁*) ≤ P_D(Π₁*)`. -/
theorem QuantumMITMStackelbergGame.fundamental_limit_detection_rate [DecidableEq n]
    (G : QuantumMITMStackelbergGame 𝕜 n) (hρ₁_pos : G.ρ₁.PosDef) :
    detectionRate G.ρ₁ G.optimalMeasurement * Real.exp (-G.lam⁻¹) ≤
        genuineDetectionRate G.ρ₁ G.optimalMeasurement G.lam ∧
      genuineDetectionRate G.ρ₁ G.optimalMeasurement G.lam ≤
        detectionRate G.ρ₁ G.optimalMeasurement := by
  rw [G.optimalMeasurement_def]
  exact Papers.arxiv_2211_02228.fundamental_limit_detection_rate G.hρ₁ hρ₁_pos
    (isStarProjection_helstromProjection G.ρ₁ G.ρ₀ G.priorOdds) G.hlam

/-- **End-to-end Kraus Stackelberg equilibrium theorem**: in any `QuantumMITMStackelbergGame` with
positive-definite `G.ρ₁`, there exists a trace-preserving attacker Kraus pair `(E₀, E₁)` indexed by
`n × n` generating `(G.optimalLeaderDensity0, G.optimalLeaderDensity1)` from `(G.ρ₀, G.ρ₁)` such
that `G.optimalMeasurement` minimizes the follower's Bayesian risk over all POVM effects, `(E₀, E₁)`
minimizes the leader's relative-entropy-regularized cost over all attacker Kraus pairs, and
the resulting genuine detection rate satisfies the exponential sandwich bounds. -/
theorem QuantumMITMStackelbergGame.exists_kraus_stackelberg_equilibrium [DecidableEq n]
    (G : QuantumMITMStackelbergGame 𝕜 n) (hρ₁_pos : G.ρ₁.PosDef) :
    ∃ E₀ E₁ : (n × n) → Matrix n n 𝕜,
      IsAttackerKrausPair E₀ E₁ ∧
      Matrix.krausChannel E₀ G.ρ₀ = G.optimalLeaderDensity0 ∧
      Matrix.krausChannel E₁ G.ρ₁ = G.optimalLeaderDensity1 ∧
      (∀ P : Matrix n n 𝕜, P.IsEffect →
        G.detectorObjective G.optimalMeasurement ≤ G.detectorObjective P) ∧
      (∀ F₀ F₁ : (n × n) → Matrix n n 𝕜, IsAttackerKrausPair F₀ F₁ →
        G.attackerObjectiveEReal (Matrix.krausChannel E₁ G.ρ₁) (Matrix.krausChannel E₀ G.ρ₀)
            G.optimalMeasurement ≤
          G.attackerObjectiveEReal (Matrix.krausChannel F₁ G.ρ₁) (Matrix.krausChannel F₀ G.ρ₀)
            G.optimalMeasurement) ∧
      detectionRate G.ρ₁ G.optimalMeasurement * Real.exp (-G.lam⁻¹) ≤
        genuineDetectionRate G.ρ₁ G.optimalMeasurement G.lam ∧
      genuineDetectionRate G.ρ₁ G.optimalMeasurement G.lam ≤
        detectionRate G.ρ₁ G.optimalMeasurement := by
  rcases exists_isAttackerKrausPair_eq G.hρ₁ G.hρ₀
      G.isDensityMatrix_optimalLeaderDensity1 G.isDensityMatrix_optimalLeaderDensity0 with
    ⟨E₀, E₁, hpair, hE₁, hE₀⟩
  refine ⟨E₀, E₁, hpair, hE₀, hE₁, fun _ hP ↦ G.detectorObjective_optimalMeasurement_le hP,
    fun F₀ F₁ hF ↦ ?_, G.fundamental_limit_detection_rate hρ₁_pos⟩
  rw [hE₁, hE₀]
  exact G.attackerObjectiveEReal_optimal_le hρ₁_pos
    (isDensityMatrix_krausChannel_of_isKrausFamily G.hρ₁ (isAttackerKrausPair_iff.mp hF).2)
    (isDensityMatrix_krausChannel_of_isKrausFamily G.hρ₀ (isAttackerKrausPair_iff.mp hF).1)

end FundamentalLimits

/-! ### Section 2: Perturbation Regime, Non-Commuting Witness, and Exponential Sharpness -/

section PerturbationAndSharpness

section SpectralCFC

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

private lemma isHermitian_spectralDensity (r : n → ℝ)
    (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    (spectralDensity r ψ).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, spectralDensity_apply, RCLike.real_smul_eq_coe_mul, mul_comm]

private lemma toEuclideanLin_ketBra_apply [DecidableEq n] (v w : EuclideanSpace 𝕜 n) :
    Matrix.toEuclideanLin (Matrix.ketBra v) w = ⟪v, w⟫_𝕜 • v := by
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.ketBra_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma toEuclideanLin_spectralDensity_apply [DecidableEq n] (r : n → ℝ)
    (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    Matrix.toEuclideanLin (spectralDensity r ψ) (ψ j) = (r j : 𝕜) • ψ j := by
  have hsmul : spectralDensity r ψ = ∑ i, (r i : 𝕜) • Matrix.ketBra (ψ i) := by
    ext a b
    simp [spectralDensity_apply, Matrix.sum_apply, RCLike.real_smul_eq_coe_mul]
  rw [hsmul, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra_apply,
      orthonormal_iff_ite.mp ψ.orthonormal j j]
    simp
  · intro i _ hij
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_ketBra_apply,
      orthonormal_iff_ite.mp ψ.orthonormal i j]
    simp [hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma eq_of_toEuclideanLin_eq [DecidableEq n] {A B : Matrix n n 𝕜}
    (h : Matrix.toEuclideanLin A = Matrix.toEuclideanLin B) : A = B := by
  ext i j
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_single] using
    congrArg (fun L ↦ (L (PiLp.single 2 j (1 : 𝕜))).ofLp i) h

/-- Continuous functional calculus of a spectral ensemble `spectralDensity r ψ`: applying `cfc f`
maps each spectral weight `r i` to `f (r i)`. -/
theorem cfc_spectralDensity [DecidableEq n] (f : ℝ → ℝ) (r : n → ℝ)
    (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    cfc f (spectralDensity r ψ) = spectralDensity (f ∘ r) ψ := by
  have hA : (spectralDensity r ψ).IsHermitian := isHermitian_spectralDensity r ψ
  refine eq_of_toEuclideanLin_eq (ψ.toBasis.ext fun j ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis,
    hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (toEuclideanLin_spectralDensity_apply r ψ j),
    toEuclideanLin_spectralDensity_apply (f ∘ r) ψ j, Function.comp_apply]

/-- A spectral ensemble `spectralDensity r ψ` with strictly positive weights `∀ i, 0 < r i` is
positive definite. -/
theorem posDef_spectralDensity {r : n → ℝ}
    (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (hr : ∀ i, 0 < r i) :
    (spectralDensity r ψ).PosDef := by
  classical
  have hr_eq : r = Real.exp ∘ (Real.log ∘ r) := funext fun i ↦ (Real.exp_log (hr i)).symm
  have hB : (spectralDensity (Real.log ∘ r) ψ).IsHermitian :=
    isHermitian_spectralDensity (Real.log ∘ r) ψ
  rw [hr_eq, ← cfc_spectralDensity Real.exp (Real.log ∘ r) ψ, hB.cfc_exp]
  exact hB.posDef_exp

private lemma spectralDensity_basisFun [DecidableEq n] (d : n → ℝ) :
    spectralDensity d (EuclideanSpace.basisFun n 𝕜) =
      Matrix.diagonal (fun i ↦ (d i : 𝕜)) := by
  ext a b
  rw [spectralDensity_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a]
    · simp [EuclideanSpace.basisFun_apply, RCLike.real_smul_eq_coe_mul]
    · intro i _ hia
      simp [EuclideanSpace.basisFun_apply, hia.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · rw [Matrix.diagonal_apply_ne _ hab]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hai : a = i
    · subst hai
      have hba : b ≠ a := Ne.symm hab
      simp [EuclideanSpace.basisFun_apply, hba]
    · simp [EuclideanSpace.basisFun_apply, hai]

private lemma cfc_diagonal_ofReal [DecidableEq n] (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (Matrix.diagonal fun i : n ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i : n ↦ (f (d i) : 𝕜) := by
  rw [← spectralDensity_basisFun, cfc_spectralDensity, spectralDensity_basisFun]
  rfl

end SpectralCFC

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Spectral-gap perturbation regime on `Fin d`:
1. `ρ₁ = spectralDensity r₁ φ` with strictly positive, strictly descending eigenvalues `r₁` in an
   orthonormal basis `φ`;
2. `ρ₁ - τ • ρ₀ = spectralDensity η ψ_η` with strictly descending eigenvalues `η` in an
   orthonormal basis `ψ_η` whose positive eigenvalues are indexed by `j.val < k₀`;
3. For every `i`, the off-diagonal projection-to-gap sum
   `∑_{j ≠ i} ‖⟪φ i, Π₁*(τ) (φ j)⟫‖ / |r₁ i - r₁ j|` is strictly less than `1`. -/
def IsPerturbationRegime {d : ℕ} (ρ₁ ρ₀ : Matrix (Fin d) (Fin d) 𝕜) (τ : ℝ)
    (r₁ η : Fin d → ℝ) (φ ψ_η : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (k₀ : ℕ) : Prop :=
  (∀ i, 0 < r₁ i) ∧ StrictAnti r₁ ∧ ρ₁ = spectralDensity r₁ φ ∧
    StrictAnti η ∧ ρ₁ - τ • ρ₀ = spectralDensity η ψ_η ∧
    (∀ j : Fin d, 0 < η j ↔ j.val < k₀) ∧
    ∀ i : Fin d,
      ∑ j with j ≠ i,
        ‖⟪φ i, Matrix.toEuclideanLin (helstromProjection ρ₁ ρ₀ τ) (φ j)⟫_𝕜‖ /
          |r₁ i - r₁ j| < 1

theorem isPerturbationRegime_def {d : ℕ} (ρ₁ ρ₀ : Matrix (Fin d) (Fin d) 𝕜) (τ : ℝ)
    (r₁ η : Fin d → ℝ) (φ ψ_η : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)))
    (k₀ : ℕ) :
    IsPerturbationRegime ρ₁ ρ₀ τ r₁ η φ ψ_η k₀ =
      ((∀ i, 0 < r₁ i) ∧ StrictAnti r₁ ∧ ρ₁ = spectralDensity r₁ φ ∧
        StrictAnti η ∧ ρ₁ - τ • ρ₀ = spectralDensity η ψ_η ∧
        (∀ j : Fin d, 0 < η j ↔ j.val < k₀) ∧
        ∀ i : Fin d,
          ∑ j with j ≠ i,
            ‖⟪φ i, Matrix.toEuclideanLin (helstromProjection ρ₁ ρ₀ τ) (φ j)⟫_𝕜‖ /
              |r₁ i - r₁ j| < 1) := by rfl

theorem isPerturbationRegime_iff {d : ℕ} {ρ₁ ρ₀ : Matrix (Fin d) (Fin d) 𝕜} {τ : ℝ}
    {r₁ η : Fin d → ℝ} {φ ψ_η : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))}
    {k₀ : ℕ} :
    IsPerturbationRegime ρ₁ ρ₀ τ r₁ η φ ψ_η k₀ ↔
      (∀ i, 0 < r₁ i) ∧ StrictAnti r₁ ∧ ρ₁ = spectralDensity r₁ φ ∧
        StrictAnti η ∧ ρ₁ - τ • ρ₀ = spectralDensity η ψ_η ∧
        (∀ j : Fin d, 0 < η j ↔ j.val < k₀) ∧
        ∀ i : Fin d,
          ∑ j with j ≠ i,
            ‖⟪φ i, Matrix.toEuclideanLin (helstromProjection ρ₁ ρ₀ τ) (φ j)⟫_𝕜‖ /
              |r₁ i - r₁ j| < 1 := by rfl

/-- Refutation of the literal suffix-positivity clause in Appendix 5.3 Assumption 1(3)
(`MAIN_ICASSP_PAPER.tex:546`): for any strictly descending eigenvalue family `η : Fin d → ℝ`
and index threshold `0 < k₀ < d`, `η` cannot have `0 < η j ↔ k₀ ≤ j.val`. -/
theorem strictAnti_pos_suffix_impossible {d k₀ : ℕ} (hk₀_pos : 0 < k₀) (hk₀_lt : k₀ < d)
    {η : Fin d → ℝ} (hanti : StrictAnti η) :
    ¬ ∀ j : Fin d, 0 < η j ↔ k₀ ≤ j.val := by
  intro hsuff
  let j₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le hk₀_pos hk₀_lt.le⟩
  let jk : Fin d := ⟨k₀, hk₀_lt⟩
  have hlt : j₀ < jk := hk₀_pos
  have hη_jk : 0 < η jk := (hsuff jk).mpr (le_refl k₀)
  have hη_j₀ : ¬ 0 < η j₀ := mt (hsuff j₀).mp (Nat.not_le_of_lt hk₀_pos)
  linarith [hanti hlt]

/-- Under `IsPerturbationRegime`, the Helstrom projection expands as the sum of
`Matrix.ketBra (ψ_η j)` over indices `j.val < k₀`. -/
theorem helstromProjection_eq_of_isPerturbationRegime {d : ℕ}
    {ρ₁ ρ₀ : Matrix (Fin d) (Fin d) 𝕜} {τ : ℝ} {r₁ η : Fin d → ℝ}
    {φ ψ_η : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))} {k₀ : ℕ}
    (hreg : IsPerturbationRegime ρ₁ ρ₀ τ r₁ η φ ψ_η k₀) :
    helstromProjection ρ₁ ρ₀ τ = ∑ j : Fin d with j.val < k₀, Matrix.ketBra (ψ_η j) := by
  rcases hreg with ⟨-, -, -, -, hΔ_eq, hη_pos, -⟩
  rw [helstromProjection_def, hΔ_eq, cfc_spectralDensity, spectralDensity_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < k₀
  · have hpos : 0 < η j := (hη_pos j).mpr hj
    simp [hj, hpos]
  · have hnot : ¬0 < η j := mt (hη_pos j).mp hj
    simp [hj, hnot]

/-- Corollary of `fundamental_limit_detection_rate` in `IsPerturbationRegime`: for every density
matrix `ρ₁` satisfying `IsPerturbationRegime` and every `lam > 0`, the Helstrom projection
`helstromProjection ρ₁ ρ₀ τ` obeys the two-sided detection-rate bounds. -/
theorem fundamental_limit_detection_rate_of_isPerturbationRegime {d : ℕ}
    {ρ₁ ρ₀ : Matrix (Fin d) (Fin d) 𝕜} {τ lam : ℝ} {r₁ η : Fin d → ℝ}
    {φ ψ_η : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))} {k₀ : ℕ}
    (hρ₁ : ρ₁.IsDensityMatrix) (hreg : IsPerturbationRegime ρ₁ ρ₀ τ r₁ η φ ψ_η k₀)
    (hlam : 0 < lam) :
    detectionRate ρ₁ (helstromProjection ρ₁ ρ₀ τ) * Real.exp (-lam⁻¹) ≤
        genuineDetectionRate ρ₁ (helstromProjection ρ₁ ρ₀ τ) lam ∧
      genuineDetectionRate ρ₁ (helstromProjection ρ₁ ρ₀ τ) lam ≤
        detectionRate ρ₁ (helstromProjection ρ₁ ρ₀ τ) := by
  have hρ₁_pos : ρ₁.PosDef := by
    rw [hreg.2.2.1]
    exact posDef_spectralDensity φ hreg.1
  exact fundamental_limit_detection_rate hρ₁ hρ₁_pos
    (isStarProjection_helstromProjection ρ₁ ρ₀ τ) hlam

/-- Non-vacuity of `IsPerturbationRegime` in the genuinely quantum (non-commuting) regime: there
exist strictly positive `2 × 2` real density matrices `ρ₁, ρ₀` such that `ρ₁` and
`helstromProjection ρ₁ ρ₀ 1` do not commute and `IsPerturbationRegime` holds with `k₀ = 1`. -/
theorem exists_noncommuting_isPerturbationRegime :
    ∃ (ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) ℝ) (r₁ η : Fin 2 → ℝ)
      (φ ψ_η : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      ρ₁.IsDensityMatrix ∧ ρ₁.PosDef ∧ ρ₀.IsDensityMatrix ∧ ρ₀.PosDef ∧
      ρ₁ * helstromProjection ρ₁ ρ₀ 1 ≠ helstromProjection ρ₁ ρ₀ 1 * ρ₁ ∧
      IsPerturbationRegime ρ₁ ρ₀ 1 r₁ η φ ψ_η 1 := by
  let r₁ : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  let η : Fin 2 → ℝ := ![1 / 5, -1 / 5]
  let φ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![4 / 5, 3 / 5], WithLp.toLp 2 ![-3 / 5, 4 / 5]]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp [v, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    have hx_eq : x =
        ((4 / 5) * x.ofLp 0 + (3 / 5) * x.ofLp 1) • v 0 +
          ((-3 / 5) * x.ofLp 0 + (4 / 5) * x.ofLp 1) • v 1 := by
      ext k
      fin_cases k <;> simp [v] <;> ring
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let ψ_η : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mk hv_orth hv_span
  have hψ_coe : ∀ j : Fin 2, ψ_η j = v j := fun j ↦ by
    simp [ψ_η]
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := spectralDensity r₁ φ
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := ρ₁ - spectralDensity η ψ_η
  have hr₁_pos : ∀ i : Fin 2, 0 < r₁ i := fun i ↦ by fin_cases i <;> norm_num [r₁]
  have hρ₁_dens : ρ₁.IsDensityMatrix :=
    isDensityMatrix_spectralDensity φ (fun i ↦ (hr₁_pos i).le)
      (by simp [r₁, Fin.sum_univ_two]; norm_num)
  have hρ₁_pos : ρ₁.PosDef := posDef_spectralDensity φ hr₁_pos
  have hρ₀_decomp : ρ₀ = (8 / 125 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((61 / 125 : ℝ) • Matrix.ketBra (WithLp.toLp 2 ![1, 0]) +
        (24 / 125 : ℝ) • Matrix.ketBra (WithLp.toLp 2 ![1, -1])) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ₀, ρ₁, φ, r₁, η, spectralDensity_apply, hψ_coe, v, Fin.sum_univ_two,
        EuclideanSpace.basisFun_apply] <;>
      norm_num
  have hρ₀_pos : ρ₀.PosDef := by
    rw [hρ₀_decomp]
    exact (Matrix.PosDef.one.smul (by norm_num)).add_posSemidef
      (((Matrix.posSemidef_ketBra _).smul (by norm_num)).add
        ((Matrix.posSemidef_ketBra _).smul (by norm_num)))
  have hρ₀_dens : ρ₀.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hρ₀_pos.posSemidef, ?_⟩
    rw [hρ₀_decomp]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hΔ : ρ₁ - (1 : ℝ) • ρ₀ = spectralDensity η ψ_η := by
    simp [ρ₀]
  have hproj : helstromProjection ρ₁ ρ₀ 1 = Matrix.ketBra (v 0) := by
    rw [helstromProjection_def, hΔ, cfc_spectralDensity, spectralDensity_def, Fin.sum_univ_two]
    have h0 : 0 < η 0 := by norm_num [η]
    have h1 : ¬0 < η 1 := by norm_num [η]
    simp [h0, h1, hψ_coe]
  have hnoncomm : ρ₁ * helstromProjection ρ₁ ρ₀ 1 ≠ helstromProjection ρ₁ ρ₀ 1 * ρ₁ := by
    rw [hproj]
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [ρ₁, φ, spectralDensity_basisFun, r₁, v, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hr₁_anti : StrictAnti r₁ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r₁]; norm_num
  have hη_anti : StrictAnti η := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [η]; norm_num
  have hη_pos : ∀ j : Fin 2, 0 < η j ↔ j.val < 1 := fun j ↦ by
    fin_cases j <;> simp [η]
  have hgap : ∀ i : Fin 2,
      ∑ j with j ≠ i,
        ‖⟪φ i, Matrix.toEuclideanLin (helstromProjection ρ₁ ρ₀ 1) (φ j)⟫_ℝ‖ /
          |r₁ i - r₁ j| < 1 := by
    intro i
    rw [hproj]
    fin_cases i
    · have hfilt : ({j : Fin 2 | j ≠ 0} : Finset (Fin 2)) = {1} := by decide
      change (∑ j ∈ ({j : Fin 2 | j ≠ 0} : Finset (Fin 2)), _) < 1
      rw [hfilt, Finset.sum_singleton, toEuclideanLin_ketBra_apply]
      simp [φ, r₁, v, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      norm_num
    · have hfilt : ({j : Fin 2 | j ≠ 1} : Finset (Fin 2)) = {0} := by decide
      change (∑ j ∈ ({j : Fin 2 | j ≠ 1} : Finset (Fin 2)), _) < 1
      rw [hfilt, Finset.sum_singleton, toEuclideanLin_ketBra_apply]
      simp [φ, r₁, v, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      norm_num
  exact ⟨ρ₁, ρ₀, r₁, η, φ, ψ_η, hρ₁_dens, hρ₁_pos, hρ₀_dens, hρ₀_pos, hnoncomm,
    hr₁_pos, hr₁_anti, rfl, hη_anti, hΔ, hη_pos, hgap⟩

/-- **Sharpness of the exponential attenuation factor `exp (-lam⁻¹)`**: for every `lam : ℝ` and
`ε > 0`, there exist a positive-definite `2 × 2` real density matrix `ρ₁` and a star-projection `P`
with `0 < detectionRate ρ₁ P` such that
`genuineDetectionRate ρ₁ P lam < (exp (-lam⁻¹) + ε) * detectionRate ρ₁ P`. -/
theorem exists_genuineDetectionRate_lt_mul_exp_add (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ₁ P : Matrix (Fin 2) (Fin 2) ℝ),
      ρ₁.IsDensityMatrix ∧ ρ₁.PosDef ∧ IsStarProjection P ∧
      0 < detectionRate ρ₁ P ∧
      genuineDetectionRate ρ₁ P lam < (Real.exp (-lam⁻¹) + ε) * detectionRate ρ₁ P := by
  set a : ℝ := Real.exp (-lam⁻¹)
  have ha_pos : 0 < a := Real.exp_pos _
  set p : ℝ := min (1 / 2) (ε / (2 * (a + ε)))
  have hp_pos : 0 < p := lt_min (by norm_num) (div_pos hε (by linarith))
  have hp_le_half : p ≤ 1 / 2 := min_le_left _ _
  have hp_le_eps : p ≤ ε / (2 * (a + ε)) := min_le_right _ _
  have hp_lt_one : p < 1 := by linarith
  let d : Fin 2 → ℝ := ![p, 1 - p]
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> dsimp [d] <;> linarith
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have hρ₁_pos : ρ₁.PosDef := Matrix.PosDef.diagonal hd_pos
  have hρ₁_dens : ρ₁.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨hρ₁_pos.posSemidef, ?_⟩
    simp [ρ₁, d, Matrix.trace, Fin.sum_univ_two]
  have hP_proj : IsStarProjection P := by
    refine ⟨?_, ?_⟩
    · change P * P = P
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · change Pᴴ = P
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hPD : detectionRate ρ₁ P = p := by
    simp [detectionRate_def, ρ₁, d, P, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  have hlog_sub : cfc Real.log ρ₁ - lam⁻¹ • P =
      Matrix.diagonal ![Real.log p - lam⁻¹, Real.log (1 - p)] := by
    have hcfc := cfc_diagonal_ofReal (𝕜 := ℝ) Real.log d
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hcfc
    rw [show ρ₁ = Matrix.diagonal d from rfl, hcfc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, P]
  have hexp_sub : ∀ u v : ℝ, Real.exp (u - v) = Real.exp u * Real.exp (-v) := fun u v ↦ by
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_mat : NormedSpace.exp (cfc Real.log ρ₁ - lam⁻¹ • P) =
      Matrix.diagonal ![p * a, 1 - p] := by
    let e : Fin 2 → ℝ := ![Real.log p - lam⁻¹, Real.log (1 - p)]
    have he_herm : (Matrix.diagonal e).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e]
    have hcfc_e := cfc_diagonal_ofReal (𝕜 := ℝ) Real.exp e
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hcfc_e
    rw [hlog_sub, ← he_herm.cfc_exp, hcfc_e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, a, hexp_sub, Real.exp_log hp_pos, Real.exp_log (sub_pos.mpr hp_lt_one)]
  have hZ_eq : optimalPartitionFunction ρ₁ P lam = p * a + (1 - p) := by
    rw [optimalPartitionFunction_def, hexp_mat]
    simp [Matrix.trace, Fin.sum_univ_two]
  have hZ_pos : 0 < p * a + (1 - p) := by nlinarith
  have htr_num : RCLike.re (P * Matrix.diagonal ![p * a, 1 - p]).trace = p * a := by
    simp [P, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  have hgPD : genuineDetectionRate ρ₁ P lam = p * a / (p * a + (1 - p)) := by
    rw [genuineDetectionRate_def, optimalAttackerDensity1_def, detectionRate_def (_ • _) P,
      mul_smul_comm, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      hZ_eq, hexp_mat, htr_num, div_eq_inv_mul, mul_comm]
  refine ⟨ρ₁, P, hρ₁_dens, hρ₁_pos, hP_proj, by linarith, ?_⟩
  rw [hgPD, hPD, div_lt_iff₀ hZ_pos]
  have hpa_bound : p * (a + ε) ≤ ε / 2 := by
    have hden_pos : 0 < 2 * (a + ε) := by linarith
    have := (le_div_iff₀ hden_pos).mp hp_le_eps
    linarith
  have hquad : 0 ≤ (a + ε) * (p * a) := mul_nonneg (by linarith) (by positivity)
  have hcore : a < (a + ε) * (p * a + (1 - p)) := by linarith
  have hmul := mul_lt_mul_of_pos_left hcore hp_pos
  linarith

end PerturbationAndSharpness

/-! ### Section 3: Case Study — Target Detection Using Quantum Radars -/

section QuantumRadar

section GeneralModes

variable {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]

/-- Null-hypothesis photonic mixed state `ρ₀ = (1 - N_B) |e₀⟩⟨e₀| + N_B |eₖ⟩⟨eₖ|` mixing the
vacuum state `e₀` and environmental noise photon state `eₖ` with noise parameter `N_B`. -/
def radarDensityH0 (N_B : ℝ) (e₀ eₖ : n) : Matrix n n 𝕜 :=
  (1 - N_B) • Matrix.single e₀ e₀ 1 + N_B • Matrix.single eₖ eₖ 1

theorem radarDensityH0_def (N_B : ℝ) (e₀ eₖ : n) :
    radarDensityH0 (𝕜 := 𝕜) N_B e₀ eₖ =
      (1 - N_B) • Matrix.single e₀ e₀ 1 + N_B • Matrix.single eₖ eₖ 1 := by rfl

/-- Alternative-hypothesis photonic mixed state
`ρ₁ = (1 - x) ρ₀ + x |eₗ⟩⟨eₗ|` mixing environmental background `radarDensityH0 N_B e₀ eₖ` with
the reflective target photon state `eₗ` at reflectivity `x`. -/
def radarDensityH1 (x N_B : ℝ) (e₀ eₖ eₗ : n) : Matrix n n 𝕜 :=
  (1 - x) • radarDensityH0 N_B e₀ eₖ + x • Matrix.single eₗ eₗ 1

theorem radarDensityH1_def (x N_B : ℝ) (e₀ eₖ eₗ : n) :
    radarDensityH1 (𝕜 := 𝕜) x N_B e₀ eₖ eₗ =
      (1 - x) • radarDensityH0 N_B e₀ eₖ + x • Matrix.single eₗ eₗ 1 := by rfl

section FintypeModes

variable [Fintype n]

private lemma single_eq_ketBra_basisFun (i : n) :
    Matrix.single i i (1 : 𝕜) = Matrix.ketBra (EuclideanSpace.basisFun n 𝕜 i) := by
  ext a b
  simp only [Matrix.single_apply, Matrix.ketBra_apply, EuclideanSpace.basisFun_apply]
  rcases eq_or_ne a i with rfl | hai
  · rcases eq_or_ne b a with rfl | hba
    · simp
    · have hab : a ≠ b := hba.symm
      simp [hba, hab]
  · have hia : i ≠ a := hai.symm
    simp [hai, hia]

private lemma isDensityMatrix_single_one (i : n) :
    (Matrix.single i i (1 : 𝕜)).IsDensityMatrix := by
  rw [single_eq_ketBra_basisFun]
  exact Matrix.isDensityMatrix_ketBra ((EuclideanSpace.basisFun n 𝕜).orthonormal.1 i)

private lemma commute_single_diag (i j : n) :
    Commute (Matrix.single i i (1 : 𝕜)) (Matrix.single j j (1 : 𝕜)) := by
  rw [commute_iff_eq]
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    · rcases eq_or_ne i k with rfl | hik
      · have hji : j ≠ i := hij.symm
        simp [hji]
      · simp [hik]
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hij]
      · simp [hjk]

/-- For `N_B ∈ [0, 1]`, `radarDensityH0 N_B e₀ eₖ` is a valid density matrix. -/
theorem isDensityMatrix_radarDensityH0 {N_B : ℝ} (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) (e₀ eₖ : n) :
    (radarDensityH0 (𝕜 := 𝕜) N_B e₀ eₖ).IsDensityMatrix :=
  Matrix.convex_setOf_isDensityMatrix (isDensityMatrix_single_one e₀)
    (isDensityMatrix_single_one eₖ) (sub_nonneg.mpr hNB.2) hNB.1 (sub_add_cancel 1 N_B)

/-- For `x ∈ [0, 1]` and `N_B ∈ [0, 1]`, `radarDensityH1 x N_B e₀ eₖ eₗ` is a valid density
matrix. -/
theorem isDensityMatrix_radarDensityH1 {x N_B : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) (e₀ eₖ eₗ : n) :
    (radarDensityH1 (𝕜 := 𝕜) x N_B e₀ eₖ eₗ).IsDensityMatrix :=
  Matrix.convex_setOf_isDensityMatrix (isDensityMatrix_radarDensityH0 hNB e₀ eₖ)
    (isDensityMatrix_single_one eₗ) (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)

/-- The radar density matrices `radarDensityH1` and `radarDensityH0` commute for all real
parameters `x, N_B` and basis modes `e₀, eₖ, eₗ`. -/
theorem commute_radarDensityH1_radarDensityH0 (x N_B : ℝ) (e₀ eₖ eₗ : n) :
    Commute (radarDensityH1 (𝕜 := 𝕜) x N_B e₀ eₖ eₗ) (radarDensityH0 N_B e₀ eₖ) := by
  rw [radarDensityH1_def]
  refine Commute.add_left (Commute.smul_left (Commute.refl _) (1 - x)) ?_
  rw [radarDensityH0_def]
  exact Commute.smul_left
    (Commute.add_right (Commute.smul_right (commute_single_diag eₗ e₀) (1 - N_B))
      (Commute.smul_right (commute_single_diag eₗ eₖ) N_B)) x

end FintypeModes

end GeneralModes

section ThreeModeRadar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Diagonal matrix representation of `radarDensityH0 N_B 0 1` on the three-mode Fock subspace
`Fin 3`. -/
theorem radarDensityH0_eq_diagonal (N_B : ℝ) :
    radarDensityH0 (𝕜 := 𝕜) N_B (0 : Fin 3) 1 =
      Matrix.diagonal fun i : Fin 3 ↦ ((![1 - N_B, N_B, 0] i : ℝ) : 𝕜) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radarDensityH0_def, RCLike.real_smul_eq_coe_mul]

/-- Diagonal matrix representation of `radarDensityH1 x N_B 0 1 2` on the three-mode Fock subspace
`Fin 3`. -/
theorem radarDensityH1_eq_diagonal (x N_B : ℝ) :
    radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2 =
      Matrix.diagonal fun i : Fin 3 ↦
        ((![(1 - x) * (1 - N_B), (1 - x) * N_B, x] i : ℝ) : 𝕜) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [radarDensityH1_def, radarDensityH0_def, RCLike.real_smul_eq_coe_mul]

/-- For `x ∈ (0, 1)` and `N_B ∈ (0, 1)`, the three-mode target density
`radarDensityH1 x N_B 0 1 2` is strictly positive definite. -/
theorem posDef_radarDensityH1_fin3 {x N_B : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) :
    (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2).PosDef := by
  rw [radarDensityH1_eq_diagonal]
  refine Matrix.PosDef.diagonal fun i ↦ RCLike.ofReal_pos.mpr ?_
  fin_cases i
  · exact mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hNB.2)
  · exact mul_pos (sub_pos.mpr hx.2) hNB.1
  · exact hx.1

/-- On the three-mode Fock subspace `Fin 3`, whenever `N_B ∈ [0, 1]`, `0 < x`, and `1 - x ≤ τ`,
the Helstrom projection `helstromProjection` projects onto the target mode `Matrix.single 2 2 1`. -/
theorem helstromProjection_radar_fin3 {x N_B τ : ℝ} (hNB : N_B ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 < x) (hτ : 1 - x ≤ τ) :
    helstromProjection (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2)
      (radarDensityH0 N_B 0 1) τ = Matrix.single 2 2 1 := by
  let d : Fin 3 → ℝ := ![(1 - x - τ) * (1 - N_B), (1 - x - τ) * N_B, x]
  have hsub : radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2 - τ • radarDensityH0 N_B 0 1 =
      Matrix.diagonal fun i : Fin 3 ↦ (d i : 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [radarDensityH1_eq_diagonal, radarDensityH0_eq_diagonal, d,
        RCLike.real_smul_eq_coe_mul] <;> ring
  rw [helstromProjection_def, hsub, cfc_diagonal_ofReal]
  have hd0 : ¬0 < d 0 := not_lt.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ) (sub_nonneg.mpr hNB.2))
  have hd1 : ¬0 < d 1 := not_lt.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hτ) hNB.1)
  have hd2 : 0 < d 2 := hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd0, hd1, hd2]

/-- Counterfactual radar detection rate `P_D = x` on `Fin 3` at the target-mode projection
`Matrix.single 2 2 1`. -/
theorem detectionRate_radar_fin3 (x N_B : ℝ) :
    detectionRate (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2) (Matrix.single 2 2 1) = x := by
  rw [detectionRate_def, radarDensityH1_eq_diagonal]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]

/-- Counterfactual radar false-alarm rate `P_F = 0` on `Fin 3` at the target-mode projection
`Matrix.single 2 2 1`. -/
theorem falseAlarmRate_radar_fin3 (N_B : ℝ) :
    falseAlarmRate (radarDensityH0 (𝕜 := 𝕜) N_B (0 : Fin 3) 1) (Matrix.single 2 2 1) = 0 := by
  rw [falseAlarmRate_def, radarDensityH0_eq_diagonal]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]

/-- Closed-form genuine detection rate
`P̄_D = x * exp (-lam⁻¹) / ((1 - x) + x * exp (-lam⁻¹))` of the three-mode quantum radar under
optimal man-in-the-middle distortion for `x ∈ (0, 1)` and `N_B ∈ (0, 1)`. -/
theorem genuineDetectionRate_radar_fin3 {x N_B : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (lam : ℝ) :
    genuineDetectionRate (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2)
      (Matrix.single 2 2 1) lam =
      x * Real.exp (-lam⁻¹) / ((1 - x) + x * Real.exp (-lam⁻¹)) := by
  let e : Fin 3 → ℝ :=
    ![Real.log ((1 - x) * (1 - N_B)), Real.log ((1 - x) * N_B), Real.log x - lam⁻¹]
  have hd0 : 0 < (1 - x) * (1 - N_B) := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hNB.2)
  have hd1 : 0 < (1 - x) * N_B := mul_pos (sub_pos.mpr hx.2) hNB.1
  have hlog_sub :
      cfc Real.log (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2) -
          lam⁻¹ • (Matrix.single 2 2 1 : Matrix (Fin 3) (Fin 3) 𝕜) =
        Matrix.diagonal fun i : Fin 3 ↦ (e i : 𝕜) := by
    rw [radarDensityH1_eq_diagonal, cfc_diagonal_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, RCLike.real_smul_eq_coe_mul]
  have he_herm : (Matrix.diagonal fun i : Fin 3 ↦ (e i : 𝕜)).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  have hexp_sub : ∀ u v : ℝ, Real.exp (u - v) = Real.exp u * Real.exp (-v) := fun u v ↦ by
    rw [sub_eq_add_neg, Real.exp_add]
  have hexp_mat :
      NormedSpace.exp (cfc Real.log (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2) -
          lam⁻¹ • (Matrix.single 2 2 1 : Matrix (Fin 3) (Fin 3) 𝕜)) =
        Matrix.diagonal fun i : Fin 3 ↦
          ((![(1 - x) * (1 - N_B), (1 - x) * N_B, x * Real.exp (-lam⁻¹)] i : ℝ) : 𝕜) := by
    rw [hlog_sub, ← he_herm.cfc_exp, cfc_diagonal_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, hexp_sub, Real.exp_log hd0, Real.exp_log hd1, Real.exp_log hx.1]
  have hZ : optimalPartitionFunction (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2)
      (Matrix.single 2 2 1) lam = (1 - x) + x * Real.exp (-lam⁻¹) := by
    rw [optimalPartitionFunction_def, hexp_mat]
    simp [Matrix.trace, Fin.sum_univ_three]
    ring
  rw [genuineDetectionRate_def, optimalAttackerDensity1_def, detectionRate_def (_ • _) _,
    mul_smul_comm, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    hZ, hexp_mat]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, div_eq_inv_mul]

/-- Stronger attacker distortion (smaller `lam > 0`) strictly degrades the three-mode quantum
radar's genuine detection rate for every `x ∈ (0, 1)` and `N_B ∈ (0, 1)`. -/
theorem genuineDetectionRate_radar_strictMono_lam {x N_B lam₁ lam₂ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) :
    genuineDetectionRate (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2)
        (Matrix.single 2 2 1) lam₁ <
      genuineDetectionRate (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2)
        (Matrix.single 2 2 1) lam₂ := by
  rw [genuineDetectionRate_radar_fin3 hx hNB lam₁, genuineDetectionRate_radar_fin3 hx hNB lam₂]
  set e₁ : ℝ := Real.exp (-lam₁⁻¹)
  set e₂ : ℝ := Real.exp (-lam₂⁻¹)
  have he₁_pos : 0 < e₁ := Real.exp_pos _
  have he₂_pos : 0 < e₂ := Real.exp_pos _
  have he_lt : e₁ < e₂ :=
    Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ hlam₁ hlam))
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hd₁ : 0 < (1 - x) + x * e₁ := add_pos hx1 (mul_pos hx.1 he₁_pos)
  have hd₂ : 0 < (1 - x) + x * e₂ := add_pos hx1 (mul_pos hx.1 he₂_pos)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hprod : 0 < x * (1 - x) * (e₂ - e₁) :=
    mul_pos (mul_pos hx.1 hx1) (sub_pos.mpr he_lt)
  nlinarith

/-- When the reflective target photon mode coincides with the environmental noise mode (`eₗ = 1` on
`Fin 3`), the Helstrom Bayesian risk under equal priors `c₀ = c₁ = 1 / 2` (`τ = 1`) strictly
exceeds the separated-mode risk `(1 - x) / 2` for all `x ∈ (0, 1)` and `N_B ∈ (0, 1)`. -/
theorem detectorBayesRisk_radar_coincident_gt {x N_B : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) :
    detectorBayesRisk (1 / 2) (1 / 2)
        (helstromProjection (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 2)
          (radarDensityH0 N_B 0 1) 1)
        (radarDensityH1 x N_B 0 1 2) (radarDensityH0 N_B 0 1) <
      detectorBayesRisk (1 / 2) (1 / 2)
        (helstromProjection (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 1)
          (radarDensityH0 N_B 0 1) 1)
        (radarDensityH1 x N_B 0 1 1) (radarDensityH0 N_B 0 1) := by
  have hNB_icc : N_B ∈ Set.Icc (0 : ℝ) 1 := ⟨hNB.1.le, hNB.2.le⟩
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hproj_sep :=
    helstromProjection_radar_fin3 (𝕜 := 𝕜) (τ := 1) hNB_icc hx.1 (by linarith [hx.1])
  rw [hproj_sep]
  have hρ₁_sep := isDensityMatrix_radarDensityH1 (𝕜 := 𝕜) hx_icc hNB_icc (0 : Fin 3) 1 2
  have hρ₁_coin := isDensityMatrix_radarDensityH1 (𝕜 := 𝕜) hx_icc hNB_icc (0 : Fin 3) 1 1
  rw [detectorBayesRisk_eq_rates _ _ hρ₁_sep, detectionRate_radar_fin3, falseAlarmRate_radar_fin3]
  let d_coin : Fin 3 → ℝ := ![-x * (1 - N_B), x * (1 - N_B), 0]
  have hsub_coin :
      radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 1 - (1 : ℝ) • radarDensityH0 N_B 0 1 =
        Matrix.diagonal fun i : Fin 3 ↦ (d_coin i : 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [radarDensityH1_def, radarDensityH0_def, d_coin, RCLike.real_smul_eq_coe_mul] <;> ring
  have hΔ_coin :
      (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 1 -
        (1 : ℝ) • radarDensityH0 N_B 0 1).IsHermitian :=
    hρ₁_coin.isHermitian.sub
      ((isDensityMatrix_radarDensityH0 (𝕜 := 𝕜) hNB_icc 0 1).isHermitian.smul
        (IsSelfAdjoint.all 1))
  have hscale_coin :
      (1 / 2 : ℝ) • radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 1 -
          (1 / 2 : ℝ) • radarDensityH0 N_B 0 1 =
        (1 / 2 : ℝ) •
          (radarDensityH1 (𝕜 := 𝕜) x N_B (0 : Fin 3) 1 1 - (1 : ℝ) • radarDensityH0 N_B 0 1) := by
    rw [smul_sub, one_smul]
  rw [detectorBayesRisk_eq_sub_re_trace _ _ hρ₁_coin, hscale_coin, mul_smul_comm,
    Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    re_trace_helstromProjection_mul_sub hΔ_coin, hsub_coin, Matrix.posPartTrace_diagonal]
  have hd0 : d_coin 0 = -x * (1 - N_B) := rfl
  have hd1 : d_coin 1 = x * (1 - N_B) := rfl
  have hd2 : d_coin 2 = 0 := rfl
  have hneg : max (-x * (1 - N_B)) 0 = 0 :=
    max_eq_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1.le) (sub_nonneg.mpr hNB.2.le))
  have hpos : max (x * (1 - N_B)) 0 = x * (1 - N_B) :=
    max_eq_left (mul_nonneg hx.1.le (sub_nonneg.mpr hNB.2.le))
  rw [Fin.sum_univ_three, hd0, hd1, hd2, hneg, hpos, max_self]
  have hprod : 0 < x * N_B := mul_pos hx.1 hNB.1
  nlinarith

end ThreeModeRadar

section BenchmarkGame

/-- Benchmark three-mode quantum radar Stackelberg game on `Fin 3` with environmental noise
`N_B = 2 / 5`, target reflectivity `x = 9 / 10`, equal priors `c₀ = c₁ = 1 / 2` (`τ = 1`), and
distortion regularization parameter `lam > 0`. -/
def quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) :
    QuantumMITMStackelbergGame 𝕜 (Fin 3) where
  ρ₀ := radarDensityH0 (2 / 5) 0 1
  ρ₁ := radarDensityH1 (9 / 10) (2 / 5) 0 1 2
  c₀ := 1 / 2
  c₁ := 1 / 2
  lam := lam
  hρ₀ := isDensityMatrix_radarDensityH0 (by norm_num) 0 1
  hρ₁ := isDensityMatrix_radarDensityH1 (by norm_num) (by norm_num) 0 1 2
  hc₀ := by norm_num
  hc₁ := by norm_num
  hc_sum := by norm_num
  hlam := hlam

theorem quantumRadarBenchmarkGame_def (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) :
    quantumRadarBenchmarkGame 𝕜 hlam =
      { ρ₀ := radarDensityH0 (2 / 5) 0 1
        ρ₁ := radarDensityH1 (9 / 10) (2 / 5) 0 1 2
        c₀ := 1 / 2
        c₁ := 1 / 2
        lam := lam
        hρ₀ := isDensityMatrix_radarDensityH0 (by norm_num) 0 1
        hρ₁ := isDensityMatrix_radarDensityH1 (by norm_num) (by norm_num) 0 1 2
        hc₀ := by norm_num
        hc₁ := by norm_num
        hc_sum := by norm_num
        hlam := hlam } := by rfl

/-- The Helstrom optimal measurement of `quantumRadarBenchmarkGame` is the target-photon projection
`Matrix.single 2 2 1`. -/
theorem optimalMeasurement_quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement = Matrix.single 2 2 1 := by
  rw [QuantumMITMStackelbergGame.optimalMeasurement_def,
    QuantumMITMStackelbergGame.priorOdds_def, quantumRadarBenchmarkGame_def]
  simpa using helstromProjection_radar_fin3 (𝕜 := 𝕜) (N_B := 2 / 5) (x := 9 / 10)
    (τ := (1 / 2 : ℝ) / (1 / 2)) (by norm_num) (by norm_num) (by norm_num)

/-- The counterfactual detection rate of `quantumRadarBenchmarkGame` equals `9 / 10`. -/
theorem detectionRate_quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    detectionRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁
      (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement = 9 / 10 := by
  rw [optimalMeasurement_quantumRadarBenchmarkGame, quantumRadarBenchmarkGame_def]
  exact detectionRate_radar_fin3 (9 / 10) (2 / 5)

/-- The counterfactual false-alarm rate of `quantumRadarBenchmarkGame` equals `0`. -/
theorem falseAlarmRate_quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    falseAlarmRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₀
      (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement = 0 := by
  rw [optimalMeasurement_quantumRadarBenchmarkGame, quantumRadarBenchmarkGame_def]
  exact falseAlarmRate_radar_fin3 (2 / 5)

/-- Exact closed-form genuine detection rate of `quantumRadarBenchmarkGame`. -/
theorem genuineDetectionRate_quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    genuineDetectionRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁
      (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam =
      (9 / 10) * Real.exp (-lam⁻¹) / (1 / 10 + (9 / 10) * Real.exp (-lam⁻¹)) := by
  rw [optimalMeasurement_quantumRadarBenchmarkGame, quantumRadarBenchmarkGame_def,
    genuineDetectionRate_radar_fin3 (by norm_num) (by norm_num) lam]
  norm_num

/-- Two-sided fundamental bounds `(9 / 10) * exp (-lam⁻¹) ≤ P̄_D ≤ 9 / 10` for
`quantumRadarBenchmarkGame`. -/
theorem genuineDetectionRate_bounds_quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    (9 / 10) * Real.exp (-lam⁻¹) ≤
        genuineDetectionRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁
          (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam ∧
      genuineDetectionRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁
          (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam ≤ 9 / 10 := by
  have hpos : (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁.PosDef := by
    rw [quantumRadarBenchmarkGame_def]
    exact posDef_radarDensityH1_fin3 (by norm_num) (by norm_num)
  have hbounds := (quantumRadarBenchmarkGame 𝕜 hlam).fundamental_limit_detection_rate hpos
  have hlam_eq : (quantumRadarBenchmarkGame 𝕜 hlam).lam = lam := rfl
  rwa [detectionRate_quantumRadarBenchmarkGame, hlam_eq] at hbounds

/-- Full Kraus-realized Stackelberg equilibrium on the concrete `Fin 3` benchmark quantum radar
game (`N_B = 2 / 5`, `x = 9 / 10`, `c₀ = c₁ = 1 / 2`, `lam > 0`), instantiating
`QuantumMITMStackelbergGame.exists_kraus_stackelberg_equilibrium` on a non-degenerate domain
object. -/
theorem exists_kraus_equilibrium_quantumRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ E₀ E₁ : (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) 𝕜,
      IsAttackerKrausPair E₀ E₁ ∧
      Matrix.krausChannel E₀ (quantumRadarBenchmarkGame 𝕜 hlam).ρ₀ =
        (quantumRadarBenchmarkGame 𝕜 hlam).optimalLeaderDensity0 ∧
      Matrix.krausChannel E₁ (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁ =
        (quantumRadarBenchmarkGame 𝕜 hlam).optimalLeaderDensity1 ∧
      (∀ P : Matrix (Fin 3) (Fin 3) 𝕜, P.IsEffect →
        (quantumRadarBenchmarkGame 𝕜 hlam).detectorObjective
            (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement ≤
          (quantumRadarBenchmarkGame 𝕜 hlam).detectorObjective P) ∧
      (∀ F₀ F₁ : (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) 𝕜, IsAttackerKrausPair F₀ F₁ →
        (quantumRadarBenchmarkGame 𝕜 hlam).attackerObjectiveEReal
            (Matrix.krausChannel E₁ (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁)
            (Matrix.krausChannel E₀ (quantumRadarBenchmarkGame 𝕜 hlam).ρ₀)
            (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement ≤
          (quantumRadarBenchmarkGame 𝕜 hlam).attackerObjectiveEReal
            (Matrix.krausChannel F₁ (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁)
            (Matrix.krausChannel F₀ (quantumRadarBenchmarkGame 𝕜 hlam).ρ₀)
            (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement) ∧
      (9 / 10) * Real.exp (-lam⁻¹) ≤
        genuineDetectionRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁
          (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam ∧
      genuineDetectionRate (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁
        (quantumRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam ≤ 9 / 10 := by
  have hpos : (quantumRadarBenchmarkGame 𝕜 hlam).ρ₁.PosDef := by
    rw [quantumRadarBenchmarkGame_def]
    exact posDef_radarDensityH1_fin3 (by norm_num) (by norm_num)
  rcases (quantumRadarBenchmarkGame 𝕜 hlam).exists_kraus_stackelberg_equilibrium hpos with
    ⟨E₀, E₁, hpair, hE₀, hE₁, hdet, hatt, _⟩
  exact ⟨E₀, E₁, hpair, hE₀, hE₁, hdet, hatt,
    genuineDetectionRate_bounds_quantumRadarBenchmarkGame 𝕜 hlam⟩

end BenchmarkGame

end QuantumRadar

end Papers.arxiv_2211_02228
