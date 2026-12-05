module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10453.FixedTimeStability
public import Papers.arxiv_2204_10453.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Exponential Adaptation, Regression Schemes, and Fixed-Time Adaptation Helpers

This module formalizes under standard Lean axioms the regression schemes and bi-power fixed-time
adaptation law definitions and continuity properties from Section 3 of Black, Arabi, and Panagou,
*Fixed-Time Parameter Adaptation for Safe Control Synthesis* (`arXiv:2204.10453v2`), together with
the exponentially stabilizing adaptation laws (`v1` Theorem 2, absent from `v2`) and the full
state-predictor derivation (condensed in `v2` Section 3, with the predictor equations used in
Section 5.2.1). The settling-time main theorems (`Theorem 2`), counterexamples, supremum-norm
envelope (`Corollary 1`), and tightened admissible parameter set (`Remark 4`) continue in
`Papers.arxiv_2204_10453.AdaptationBounds`. See `Papers/arxiv_2204_10453/README.md` for detailed
formalization notes.

## Main declarations

- **Exponentially stabilizing adaptation (`v1` Theorem 2, absent from `v2`)**:
  `IsFullRankRegression`, `es_adaptation_negative_matrix_counterexample`,
  `es_adaptation_vanishing_matrix_counterexample`, `es_adaptation_of_uniform_coercive`,
  `es_adaptation_transpose_of_minSingularValue`.
- **Rank-relaxed regression, rate measurements, and state predictor**:
  `IsRankRelaxedRegression`, `rateMeasurementVec`,
  `rateMeasurementVec_eq_toEuclideanLin_paramError`, `isBounded_rateMeasurementVec`,
  `isRankRelaxedRegression_rateMeasurements`, `predictorObsError`, `predictorAuxError`,
  `hasDerivWithinAt_predictorObsError`, `hasDerivWithinAt_predictorAuxError`,
  `predictorAuxError_eq_exp_smul`, `predictor_exact_regression`, `predictorFilter_eq_integral`,
  `isBounded_predictorFilter`, `nullSpace_le_predictorFilter`, `minNonzeroSingularValue_smul`,
  `predictorFilter_eq_smul_of_const`, `nullSpace_predictorFilter_eq_of_const`,
  `minNonzeroSingularValue_predictorFilter_ge_of_const`.
- **Fixed-time adaptation coefficients and continuity**: `fxtKV`, `fxtC1`, `fxtC2`, `fxtTimeBound`,
  `parsegovTimeBound_fxtC1_fxtC2`, `fxtUpdateLaw`, `tendsto_fxtUpdateLaw_zero`,
  `continuous_fxtUpdateLaw`.

## Source correspondence

- Source file: `root_colorless.tex` (`arXiv:2204.10453v2`), Section 3 (*Parameter Adaptation*):
  - Assumption 1 (Eq. (9)): `IsFullRankRegression`. The exponentially stabilizing adaptation
    theorems (`es_adaptation_of_uniform_coercive`, `es_adaptation_transpose_of_minSingularValue`)
    and counterexamples (`es_adaptation_negative_matrix_counterexample`,
    `es_adaptation_vanishing_matrix_counterexample`) correspond to `v1` Theorem 2, which is absent
    from `v2`.
  - Assumption 2, Remarks 1–2 (Eq. (11)), and Section 5.2.1 state predictor (developed in detail in
    `v1` Section 3): `IsRankRelaxedRegression`, `rateMeasurementVec`,
    `isRankRelaxedRegression_rateMeasurements`, `predictorObsError`, `predictorAuxError`,
    `hasDerivWithinAt_predictorAuxError`, `predictorAuxError_eq_exp_smul`,
    `predictor_exact_regression`, `predictorFilter_eq_integral`, `isBounded_predictorFilter`,
    `nullSpace_le_predictorFilter`, `minNonzeroSingularValue_predictorFilter_ge_of_const`.
  - Theorem 2, Eqs. (12)–(14): `fxtKV`, `fxtC1`, `fxtC2`, `fxtTimeBound`,
    `parsegovTimeBound_fxtC1_fxtC2`, `fxtUpdateLaw`, `tendsto_fxtUpdateLaw_zero`,
    `continuous_fxtUpdateLaw`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2204_10453

/-! ## 1. Exponentially Stabilizing Adaptation and Counterexamples -/

section ExponentialAdaptation

/-- Full-column-rank regression assumption on $(M, v)$: for all $t \ge 0$, $M(t)$ has trivial
nullspace ($\mathrm{ker}\, M(t) = \{0\}$) and $M(t)\tilde{\theta}(t) = v(t)$. -/
def IsFullRankRegression {q p : ℕ} (M : ℝ → Matrix (Fin q) (Fin p) ℝ) (v : ℝ → Euc q)
    (θStar : Euc p) (θHat : ℝ → Euc p) : Prop :=
  (∀ t ≥ 0, nullSpace (M t) = ⊥) ∧
    ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t

/-- Definitional equality for `IsFullRankRegression`. -/
theorem isFullRankRegression_def {q p : ℕ} (M : ℝ → Matrix (Fin q) (Fin p) ℝ)
    (v : ℝ → Euc q) (θStar : Euc p) (θHat : ℝ → Euc p) :
    IsFullRankRegression M v θStar θHat =
      ((∀ t ≥ 0, nullSpace (M t) = ⊥) ∧
        ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t) := rfl

@[simp, grind =]
theorem isFullRankRegression_iff {q p : ℕ} {M : ℝ → Matrix (Fin q) (Fin p) ℝ}
    {v : ℝ → Euc q} {θStar : Euc p} {θHat : ℝ → Euc p} :
    IsFullRankRegression M v θStar θHat ↔
      (∀ t ≥ 0, nullSpace (M t) = ⊥) ∧
        ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t := Iff.rfl

private lemma inv_toEuclideanLin_comp {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (w : Euc p) :
    Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin w) = w := by
  have hunit : IsUnit Γ.det := hΓ.det_pos.ne'.isUnit
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit]

private lemma hasDerivAt_euc1 {φ : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun τ ↦ (!₂[φ τ] : Euc 1)) (!₂[d] : Euc 1) t := by
  let emb : ℝ →L[ℝ] Euc 1 :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have heq : (fun τ ↦ (!₂[φ τ] : Euc 1)) = fun τ ↦ emb (φ τ) := by
    ext τ i; fin_cases i; simp [emb]
  have hd : (!₂[d] : Euc 1) = emb d := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [emb]
  rw [heq, hd]
  exact emb.hasFDerivAt.comp_hasDerivAt t h

/-- **Counterexample to `v1` Theorem 2 (absent from `v2`; negative regressor)**: with $p = q = 1$,
$\Gamma = 1 \succ 0$, $M(t) = -1$ (full column rank), $\theta^* = 0$, $\hat{\theta}(0) = 1$, and
$\dot{\hat{\theta}} = \Gamma v$, we have $\tilde{\theta}(t) = -e^t$, so $\|\tilde{\theta}(t)\| \to
\infty$. -/
theorem es_adaptation_negative_matrix_counterexample :
    ∃ (Γ : Matrix (Fin 1) (Fin 1) ℝ) (M : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (v : ℝ → Euc 1)
      (θStar : Euc 1) (θHat : ℝ → Euc 1),
      (∀ t ≥ 0, Function.Injective (M t).toEuclideanLin ∧ (M t).IsHermitian) ∧
      Γ.IsHermitian ∧ Γ.PosDef ∧
      IsFullRankRegression M v θStar θHat ∧
      (∀ t ≥ 0, HasDerivAt θHat (Γ.toEuclideanLin (v t)) t) ∧
      Tendsto (fun t ↦ ‖paramError θStar (θHat t)‖) atTop atTop := by
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  let M : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.diagonal ![-1]
  let θStar : Euc 1 := 0
  let θHat : ℝ → Euc 1 := fun t ↦ !₂[Real.exp t]
  let v : ℝ → Euc 1 := fun t ↦ (M t).toEuclideanLin (paramError θStar (θHat t))
  have hΓ_pd : Γ.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i; norm_num
  have hM_inj : ∀ t ≥ 0, Function.Injective (M t).toEuclideanLin := fun _ _ x y hxy ↦ by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    have hi := congrArg (fun u : Euc 1 ↦ u.ofLp 0) hxy
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero] at hi
    exact neg_inj.mp (by simpa using hi)
  have hM_herm : ∀ t ≥ 0, (M t).IsHermitian := fun _ _ ↦ Matrix.isHermitian_diagonal _
  have hderiv : ∀ t ≥ 0, HasDerivAt θHat (Γ.toEuclideanLin (v t)) t := fun t _ ↦ by
    have hval : Γ.toEuclideanLin (v t) = !₂[Real.exp t] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [Γ, M, v, paramError_def, θStar, θHat]
    rw [hval]
    exact hasDerivAt_euc1 (Real.hasDerivAt_exp t)
  refine ⟨Γ, M, v, θStar, θHat, fun t ht ↦ ⟨hM_inj t ht, hM_herm t ht⟩,
    Matrix.isHermitian_diagonal _, hΓ_pd, ⟨fun _ _ ↦ ?_, fun _ _ ↦ rfl⟩, hderiv, ?_⟩
  · rw [Submodule.eq_bot_iff]; intro w hw
    exact hM_inj 0 le_rfl (by simpa only [map_zero] using mem_nullSpace_iff.mp hw)
  · have hnorm : (fun t ↦ ‖paramError θStar (θHat t)‖) = Real.exp := by
      ext t
      rw [EuclideanSpace.norm_eq]
      simp [paramError_def, θStar, θHat, Real.exp_pos _ |>.le]
    rw [hnorm]
    exact Real.tendsto_exp_atTop

/-- **Counterexample to `v1` Theorem 2 (absent from `v2`; vanishing positive regressor)**: with
$p = q = 1$, $\Gamma = 1 \succ 0$, $M(t) = (1 + t)^{-2} \succ 0$ (full column rank),
$\theta^* = 0$, $\hat{\theta}(0) = -1$, and $\dot{\hat{\theta}} = \Gamma v$, we have
$\tilde{\theta}(t) = e^{-t / (1 + t)} \to e^{-1} \ne 0$. -/
theorem es_adaptation_vanishing_matrix_counterexample :
    ∃ (Γ : Matrix (Fin 1) (Fin 1) ℝ) (M : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (v : ℝ → Euc 1)
      (θStar : Euc 1) (θHat : ℝ → Euc 1),
      (∀ t ≥ 0, Function.Injective (M t).toEuclideanLin ∧ (M t).IsHermitian) ∧
      (∀ t ≥ 0, (M t).PosDef) ∧ Γ.PosDef ∧
      IsFullRankRegression M v θStar θHat ∧
      (∀ t ≥ 0, HasDerivAt θHat (Γ.toEuclideanLin (v t)) t) ∧
      Tendsto (fun t ↦ paramError θStar (θHat t)) atTop (𝓝 !₂[Real.exp (-1)]) ∧
      (!₂[Real.exp (-1)] : Euc 1) ≠ 0 := by
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1]
  let M : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.diagonal ![(1 + t) ^ (-2 : ℤ)]
  let θStar : Euc 1 := 0
  let θHat : ℝ → Euc 1 := fun t ↦ !₂[-Real.exp (-(t / (1 + t)))]
  let v : ℝ → Euc 1 := fun t ↦ (M t).toEuclideanLin (paramError θStar (θHat t))
  have hM_pd : ∀ t ≥ 0, (M t).PosDef := fun t ht ↦ by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i
    have hpos : 0 < 1 + t := by linarith
    change 0 < (1 + t) ^ (-2 : ℤ)
    rw [zpow_neg, zpow_two]
    exact inv_pos.mpr (mul_pos hpos hpos)
  have hΓ_pd : Γ.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i; norm_num
  refine ⟨Γ, M, v, θStar, θHat, fun t ht ↦ ⟨fun x y hxy ↦ ?_, (hM_pd t ht).isHermitian⟩,
    hM_pd, hΓ_pd, ⟨fun t ht ↦ ?_, fun _ _ ↦ rfl⟩, fun t ht ↦ ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; ext i; fin_cases i
    have hpos : (0 : ℝ) < (1 + t) ^ (-2 : ℤ) := by
      have h1 : 0 < 1 + t := by linarith
      positivity
    have hi := congrArg (fun u : Euc 1 ↦ u.ofLp 0) hxy
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero] at hi
    exact mul_left_cancel₀ hpos.ne' hi
  · rw [Submodule.eq_bot_iff]; intro w hw
    have hpos : (0 : ℝ) < (1 + t) ^ (-2 : ℤ) := by
      have h1 : 0 < 1 + t := by linarith
      positivity
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    have hi := congrArg (fun u : Euc 1 ↦ u.ofLp 0) (mem_nullSpace_iff.mp hw)
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      WithLp.ofLp_zero, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hpos.ne'
  · have hpos : 0 < 1 + t := by linarith
    have hq : HasDerivAt (fun τ ↦ -(τ / (1 + τ))) (-((1 + t) ^ (-2 : ℤ))) t := by
      have hdiv : HasDerivAt (fun τ ↦ τ / (1 + τ)) (1 / (1 + t) ^ 2) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ / (1 + τ))
            ((1 * (1 + t) - t * (0 + 1)) / (1 + t) ^ 2) t :=
          (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)) hpos.ne'
        refine h1.congr_deriv ?_
        ring
      refine hdiv.neg.congr_deriv ?_
      rw [zpow_neg, zpow_two, one_div, sq]
    have hexp : HasDerivAt (fun τ ↦ -Real.exp (-(τ / (1 + τ))))
        ((1 + t) ^ (-2 : ℤ) * Real.exp (-(t / (1 + t)))) t := by
      refine (hq.exp.neg).congr_deriv ?_
      ring
    have hval : Γ.toEuclideanLin (v t) =
        !₂[(1 + t) ^ (-2 : ℤ) * Real.exp (-(t / (1 + t)))] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [Γ, M, v, paramError_def, θStar, θHat]
    rw [hval]
    exact hasDerivAt_euc1 hexp
  · have hlim_arg : Tendsto (fun t : ℝ ↦ -(t / (1 + t))) atTop (𝓝 (-1)) := by
      have hrew : (fun t : ℝ ↦ -(t / (1 + t))) =ᶠ[atTop] fun t ↦ -1 + 1 / (1 + t) :=
        (eventually_gt_atTop (-1 : ℝ)).mono fun t ht ↦ by
          have hne : 1 + t ≠ 0 := by linarith
          field_simp [hne]; ring
      refine Tendsto.congr' hrew.symm ?_
      have h1add : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      have hzero : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1add
      simpa using tendsto_const_nhds.add hzero
    have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-(t / (1 + t)))) atTop (𝓝 (Real.exp (-1))) :=
      (Real.continuous_exp.tendsto (-1)).comp hlim_arg
    have hrew : (fun t ↦ paramError θStar (θHat t)) =
        fun t ↦ Real.exp (-(t / (1 + t))) • (!₂[1] : Euc 1) := by
      ext t i; fin_cases i; simp [paramError_def, θStar, θHat]
    have hlim_vec : (!₂[Real.exp (-1)] : Euc 1) = Real.exp (-1) • (!₂[1] : Euc 1) := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp
    rw [hrew, hlim_vec]
    exact hlim_exp.smul_const (!₂[1] : Euc 1)
  · intro h0
    have hcoord := congrArg (fun w : Euc 1 ↦ w.ofLp 0) h0
    simp only [Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    exact (Real.exp_pos (-1)).ne' hcoord

/-- **Exponentially stabilizing adaptation for uniformly coercive square regressors**: if
$M : \mathbb{R} \to \mathbb{R}^{p \times p}$ satisfies
$\langle w, M(t) w \rangle \ge \sigma \|w\|^2$ with $\sigma > 0$ for all $t \ge 0$,
$M(t)\tilde{\theta}(t) = v(t)$, and $\dot{\hat{\theta}} = \Gamma v$ with $\Gamma \succ 0$,
then $\tilde{\theta}(t)$ decays exponentially to $0$. -/
theorem es_adaptation_of_uniform_coercive {p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {M : ℝ → Matrix (Fin p) (Fin p) ℝ} {v : ℝ → Euc p} {θStar : Euc p} {θHat : ℝ → Euc p}
    {σ : ℝ} (hσ : 0 < σ)
    (hcoerc : ∀ t ≥ 0, ∀ w : Euc p, σ * ‖w‖ ^ 2 ≤ inner ℝ w ((M t).toEuclideanLin w))
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt θHat (Γ.toEuclideanLin (v t)) (Ici t) t) :
    (∀ t ≥ 0, ‖paramError θStar (θHat t)‖ ≤
      √(lambdaMax hΓ.isHermitian / lambdaMin hΓ.isHermitian) *
        Real.exp (-(σ * lambdaMin hΓ.isHermitian) * t) *
        ‖paramError θStar (θHat 0)‖) ∧
      Tendsto (fun t ↦ paramError θStar (θHat t)) atTop (𝓝 0) := by
  let lmin := lambdaMin hΓ.isHermitian
  let lmax := lambdaMax hΓ.isHermitian
  have hlmin : 0 < lmin := lambdaMin_pos_of_posDef hΓ
  have hlmax : 0 < lmax := hlmin.trans_le (lambdaMin_le_lambdaMax hΓ.isHermitian)
  let θTilde : ℝ → Euc p := fun t ↦ paramError θStar (θHat t)
  let L : Euc p →L[ℝ] Euc p := Matrix.toEuclideanCLM (𝕜 := ℝ) Γ⁻¹
  let V : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * inner ℝ (θTilde t) (L (θTilde t))
  have hθ_cont : ContinuousOn θTilde (Ici 0) := by
    have hrew : θTilde = fun t ↦ θStar - θHat t := funext fun t ↦ paramError_def θStar (θHat t)
    rw [hrew]
    exact continuousOn_const.sub hcont
  have hV_cont : ContinuousOn V (Ici 0) :=
    continuousOn_const.mul (hθ_cont.inner (L.continuous.comp_continuousOn hθ_cont))
  have hV_lower : ∀ t, ‖θTilde t‖ ^ 2 / (2 * lmax) ≤ V t := fun t ↦ by
    have hq := lambdaMin_mul_norm_sq_le_inner hΓ.inv.isHermitian (θTilde t)
    rw [lambdaMin_inv_of_posDef hΓ] at hq
    have h2 : ‖θTilde t‖ ^ 2 / (2 * lmax) = (1 / 2 : ℝ) * (lmax⁻¹ * ‖θTilde t‖ ^ 2) := by
      dsimp only [lmax]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hV_upper : ∀ t, V t ≤ ‖θTilde t‖ ^ 2 / (2 * lmin) := fun t ↦ by
    have hq := inner_le_lambdaMax_mul_norm_sq hΓ.inv.isHermitian (θTilde t)
    rw [lambdaMax_inv_of_posDef hΓ] at hq
    have h2 : (1 / 2 : ℝ) * (lmin⁻¹ * ‖θTilde t‖ ^ 2) = ‖θTilde t‖ ^ 2 / (2 * lmin) := by
      dsimp only [lmin]; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  let rate : ℝ := 2 * σ * lmin
  let W : ℝ → ℝ := fun t ↦ Real.exp (rate * t) * V t
  have hW_cont : ContinuousOn W (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hV_cont
  have hW_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ W t := fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (le_trans (by positivity) (hV_lower t))
  have hW_anti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_pos_hasDerivWithinAt_nonpos hW_cont hW_nonneg fun t ht _ ↦ ?_
    have hd_err := hasDerivWithinAt_paramError θStar (hderiv t ht)
    have hd_L : HasDerivWithinAt (fun τ ↦ L (θTilde τ)) (-v t) (Ici t) t := by
      refine (L.hasFDerivAt.comp_hasDerivWithinAt t hd_err).congr_deriv ?_
      change Γ⁻¹.toEuclideanLin (-(Γ.toEuclideanLin (v t))) = -v t
      rw [map_neg, inv_toEuclideanLin_comp hΓ]
    have hd_V : HasDerivWithinAt V (-inner ℝ (θTilde t) (v t)) (Ici t) t := by
      have hinner_d := hd_err.inner ℝ hd_L
      refine (hinner_d.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hsymm : inner ℝ (-Γ.toEuclideanLin (v t)) (L (θTilde t)) =
          inner ℝ (θTilde t) (-v t) := by
        have h1 : inner ℝ (Γ⁻¹.toEuclideanLin (-Γ.toEuclideanLin (v t))) (θTilde t) =
            inner ℝ (-Γ.toEuclideanLin (v t)) (L (θTilde t)) := by
          change inner ℝ (Γ⁻¹.toEuclideanLin _) _ = inner ℝ _ (Γ⁻¹.toEuclideanLin _)
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, star_trivial, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
          have hsym : Γ⁻¹ᵀ = Γ⁻¹ := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓ.inv.isHermitian.eq
          calc (θTilde t).ofLp ⬝ᵥ (Γ⁻¹ *ᵥ (-Γ.toEuclideanLin (v t)).ofLp)
              = ((θTilde t).ofLp ᵥ* Γ⁻¹) ⬝ᵥ (-Γ.toEuclideanLin (v t)).ofLp :=
                Matrix.dotProduct_mulVec _ _ _
            _ = (Γ⁻¹ᵀ *ᵥ (θTilde t).ofLp) ⬝ᵥ (-Γ.toEuclideanLin (v t)).ofLp := by
                rw [Matrix.mulVec_transpose]
            _ = (-Γ.toEuclideanLin (v t)).ofLp ⬝ᵥ (Γ⁻¹ *ᵥ (θTilde t).ofLp) := by
                rw [hsym, dotProduct_comm]
            _ = (Γ⁻¹ *ᵥ (θTilde t).ofLp) ⬝ᵥ (-Γ.toEuclideanLin (v t)).ofLp := dotProduct_comm _ _
        rw [map_neg, inv_toEuclideanLin_comp hΓ, real_inner_comm] at h1
        exact h1.symm
      rw [hsymm, inner_neg_right]
      ring
    have hd_exp : HasDerivWithinAt (fun τ ↦ Real.exp (rate * τ))
        (rate * Real.exp (rate * t)) (Ici t) t := by
      refine ((((hasDerivAt_id t).const_mul rate).exp).hasDerivWithinAt).congr_deriv ?_
      simp only [id, mul_comm rate, one_mul]
    refine ⟨rate * Real.exp (rate * t) * V t + Real.exp (rate * t) * (-inner ℝ (θTilde t) (v t)),
      hd_exp.mul hd_V, ?_⟩
    have hv_coerc : σ * ‖θTilde t‖ ^ 2 ≤ inner ℝ (θTilde t) (v t) := by
      rw [← hreg t ht]; exact hcoerc t ht (θTilde t)
    have hrate_V : rate * V t ≤ σ * ‖θTilde t‖ ^ 2 := by
      have h2l : 2 * lmin * V t ≤ ‖θTilde t‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (hV_upper t) (by positivity : 0 ≤ 2 * lmin)
        rwa [div_mul_cancel₀ _ (by positivity), mul_comm] at h
      have := mul_le_mul_of_nonneg_left h2l hσ.le
      dsimp only [rate]; linarith
    have hexp_pos : 0 < Real.exp (rate * t) := Real.exp_pos _
    nlinarith
  have hbound : ∀ t ≥ 0, ‖θTilde t‖ ≤
      √(lmax / lmin) * Real.exp (-(σ * lmin) * t) * ‖θTilde 0‖ := fun t ht ↦ by
    have hWt : W t ≤ W 0 := hW_anti le_rfl ht ht
    dsimp only [W] at hWt
    rw [mul_zero, Real.exp_zero, one_mul] at hWt
    have hVt : V t ≤ Real.exp (-rate * t) * V 0 := by
      rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hWt
    have hsq1 : ‖θTilde t‖ ^ 2 ≤
        2 * lmax * (Real.exp (-rate * t) * (‖θTilde 0‖ ^ 2 / (2 * lmin))) := by
      have h1 : ‖θTilde t‖ ^ 2 / (2 * lmax) ≤
          Real.exp (-rate * t) * (‖θTilde 0‖ ^ 2 / (2 * lmin)) :=
        (hV_lower t).trans (hVt.trans (mul_le_mul_of_nonneg_left (hV_upper 0) (Real.exp_pos _).le))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * lmax)
      rwa [mul_div_cancel₀ _ (by positivity)] at h2
    have hrhs_eq : 2 * lmax * (Real.exp (-rate * t) * (‖θTilde 0‖ ^ 2 / (2 * lmin))) =
        (√(lmax / lmin) * Real.exp (-(σ * lmin) * t) * ‖θTilde 0‖) ^ 2 := by
      have hexp_sq : (Real.exp (-(σ * lmin) * t)) ^ 2 = Real.exp (-rate * t) := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp only [rate]; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlmax.le hlmin.le), hexp_sq]
      field_simp [hlmin.ne']
    rw [hrhs_eq] at hsq1
    exact le_of_sq_le_sq hsq1 (by positivity)
  refine ⟨hbound, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hbound t ht) ?_
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(σ * lmin) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
  simpa using (hexp0.const_mul √(lmax / lmin)).mul_const ‖θTilde 0‖

/-- **Exponentially stabilizing adaptation for rectangular full-column-rank regressors**: if
$M : \mathbb{R} \to \mathbb{R}^{q \times p}$ has trivial nullspace and
$\underline{\sigma}(M(t)) \ge \sigma > 0$ for all $t \ge 0$, $M(t)\tilde{\theta}(t) = v(t)$, and
$\dot{\hat{\theta}} = \Gamma M(t)^\top v(t)$ with $\Gamma \succ 0$, then $\tilde{\theta}(t)$
converges exponentially to $0$ with rate $\sigma^2 \lambda_{\min}(\Gamma)$. -/
theorem es_adaptation_transpose_of_minSingularValue {q p : ℕ} [NeZero p]
    {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q} {θStar : Euc p} {θHat : ℝ → Euc p}
    {σ : ℝ} (hσ : 0 < σ)
    (hM : ∀ t ≥ 0, nullSpace (M t) = ⊥ ∧ σ ≤ minNonzeroSingularValue (M t))
    (hreg : ∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t)
    (hcont : ContinuousOn θHat (Ici 0))
    (hderiv : ∀ t ≥ 0,
      HasDerivWithinAt θHat (Γ.toEuclideanLin ((M t)ᵀ.toEuclideanLin (v t))) (Ici t) t) :
    (∀ t ≥ 0, ‖paramError θStar (θHat t)‖ ≤
      √(lambdaMax hΓ.isHermitian / lambdaMin hΓ.isHermitian) *
        Real.exp (-(σ ^ 2 * lambdaMin hΓ.isHermitian) * t) *
        ‖paramError θStar (θHat 0)‖) ∧
      Tendsto (fun t ↦ paramError θStar (θHat t)) atTop (𝓝 0) := by
  let M' : ℝ → Matrix (Fin p) (Fin p) ℝ := fun t ↦ (M t)ᵀ * M t
  let v' : ℝ → Euc p := fun t ↦ (M t)ᵀ.toEuclideanLin (v t)
  have hmul : ∀ (A : Matrix (Fin q) (Fin p) ℝ) (w : Euc p),
      (Aᵀ * A).toEuclideanLin w = Aᵀ.toEuclideanLin (A.toEuclideanLin w) := fun A w ↦ by
    apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  refine es_adaptation_of_uniform_coercive hΓ (pow_pos hσ 2) (M := M') (v := v')
    (fun t ht w ↦ ?_) (fun t ht ↦ by dsimp only [M', v']; rw [hmul, hreg t ht]) hcont hderiv
  have hct : (M t)ᴴ = (M t)ᵀ := by ext i j; simp
  have hadj : (M t)ᵀ.toEuclideanLin = LinearMap.adjoint (M t).toEuclideanLin := by
    rw [← hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hinner : inner ℝ w ((M' t).toEuclideanLin w) = ‖(M t).toEuclideanLin w‖ ^ 2 := by
    dsimp only [M']; rw [hmul, hadj, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hw_row : w ∈ rowSpace (M t) := by
    rw [rowSpace_def, (hM t ht).1, Submodule.bot_orthogonal_eq_top]; trivial
  have hlow : σ * ‖w‖ ≤ ‖(M t).toEuclideanLin w‖ :=
    (mul_le_mul_of_nonneg_right (hM t ht).2 (norm_nonneg w)).trans
      (minNonzeroSingularValue_mul_norm_le hw_row)
  rw [hinner, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hlow 2

end ExponentialAdaptation

/-! ## 2. Rank-Relaxed Regression, Rate Measurements, and State Predictor -/

section RegressionAndPredictor

/-- Rank-relaxed linear regression assumption on $(M, v)$ relative to $\Delta \circ x$:
$M(t)\tilde{\theta}(t) = v(t)$ for $t \ge 0$, $(v, M)$ are bounded on $[0, \infty)$ whenever $x$
is bounded on $[0, \infty)$, and $\mathcal{N}(M(t)) = \mathcal{N}(\Delta(x(t)))$ for $t \ge 0$. -/
def IsRankRelaxedRegression {n q p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : ℝ → Euc n) (M : ℝ → Matrix (Fin q) (Fin p) ℝ) (v : ℝ → Euc q)
    (θStar : Euc p) (θHat : ℝ → Euc p) : Prop :=
  (∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t) ∧
    (Bornology.IsBounded (x '' Ici 0) →
      Bornology.IsBounded (v '' Ici 0) ∧ Bornology.IsBounded (M '' Ici 0)) ∧
    (∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))

/-- Definitional equality for `IsRankRelaxedRegression`. -/
theorem isRankRelaxedRegression_def {n q p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : ℝ → Euc n) (M : ℝ → Matrix (Fin q) (Fin p) ℝ) (v : ℝ → Euc q)
    (θStar : Euc p) (θHat : ℝ → Euc p) :
    IsRankRelaxedRegression Δ x M v θStar θHat =
      ((∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t) ∧
        (Bornology.IsBounded (x '' Ici 0) →
          Bornology.IsBounded (v '' Ici 0) ∧ Bornology.IsBounded (M '' Ici 0)) ∧
        (∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))) := rfl

@[simp, grind =]
theorem isRankRelaxedRegression_iff {n q p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} :
    IsRankRelaxedRegression Δ x M v θStar θHat ↔
      (∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t) ∧
        (Bornology.IsBounded (x '' Ici 0) →
          Bornology.IsBounded (v '' Ici 0) ∧ Bornology.IsBounded (M '' Ici 0)) ∧
        (∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t))) := Iff.rfl

private lemma isBounded_comp_of_continuous {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {F : Euc n → Y} (hF : Continuous F) {x : ℝ → Euc n} (hx : Bornology.IsBounded (x '' Ici 0)) :
    Bornology.IsBounded ((fun t ↦ F (x t)) '' Ici 0) := by
  have hK : IsCompact (closure (x '' Ici 0)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hx.closure
  refine (hK.image hF).isBounded.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨x t, subset_closure ⟨t, ht, rfl⟩, rfl⟩

private lemma norm_toEuclideanLin_le_entrySum {q p : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (w : Euc p) :
    ‖M.toEuclideanLin w‖ ≤ (∑ _ : Fin q, ∑ _ : Fin p, ‖M‖) * ‖w‖ := by
  have hexp : M.toEuclideanLin w =
      ∑ i : Fin q, (∑ j : Fin p, M i j * w.ofLp j) •
        (EuclideanSpace.single i 1 : Euc q) := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hunit : ‖(EuclideanSpace.single i (1 : ℝ) : Euc q)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [norm_smul, hunit, mul_one, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  have hM : |M i j| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have hw : |w.ofLp j| ≤ ‖w‖ := PiLp.norm_apply_le w j
  exact mul_le_mul hM hw (abs_nonneg _) (norm_nonneg _)

private lemma isBounded_toEuclideanLin_image {q p : ℕ}
    {G : Euc q → Matrix (Fin q) (Fin p) ℝ} (hG : Continuous G)
    {x : ℝ → Euc q} (hx : Bornology.IsBounded (x '' Ici 0))
    {u : ℝ → Euc p} (hu : Bornology.IsBounded (u '' Ici 0)) :
    Bornology.IsBounded ((fun t ↦ (G (x t)).toEuclideanLin (u t)) '' Ici 0) := by
  obtain ⟨R_G, hRG⟩ := (isBounded_comp_of_continuous hG hx).subset_closedBall 0
  obtain ⟨R_u, hRu⟩ := hu.subset_closedBall 0
  set C := max R_G 0 * max R_u 0 * ((q : ℝ) * (p : ℝ))
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨C, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall_zero_iff]
  have h1 : ‖G (x t)‖ ≤ max R_G 0 :=
    (mem_closedBall_zero_iff.mp (hRG ⟨t, ht, rfl⟩)).trans (le_max_left _ _)
  have h2 : ‖u t‖ ≤ max R_u 0 :=
    (mem_closedBall_zero_iff.mp (hRu ⟨t, ht, rfl⟩)).trans (le_max_left _ _)
  refine (norm_toEuclideanLin_le_entrySum (G (x t)) (u t)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ((q : ℝ) * ((p : ℝ) * ‖G (x t)‖)) * ‖u t‖ ≤
      ((q : ℝ) * ((p : ℝ) * max R_G 0)) * max R_u 0 := by
    gcongr
  exact hle.trans_eq (by dsimp only [C]; ring)

/-- Rate-measurement residual vector
$v(t) = \dot{x}(t) - f(x(t)) - g(x(t))u(t) - \Delta(x(t))\hat{\theta}(t)$. -/
noncomputable def rateMeasurementVec {n m p : ℕ} (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x xDot : ℝ → Euc n) (u : ℝ → Euc m) (θHat : ℝ → Euc p) (t : ℝ) : Euc n :=
  xDot t - f (x t) - (g (x t)).toEuclideanLin (u t) - (Δ (x t)).toEuclideanLin (θHat t)

/-- Definitional equality for `rateMeasurementVec`. -/
theorem rateMeasurementVec_def {n m p : ℕ} (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x xDot : ℝ → Euc n) (u : ℝ → Euc m) (θHat : ℝ → Euc p) (t : ℝ) :
    rateMeasurementVec f g Δ x xDot u θHat t =
      xDot t - f (x t) - (g (x t)).toEuclideanLin (u t) -
        (Δ (x t)).toEuclideanLin (θHat t) := rfl

/-- Along solutions of $\dot{x} = f(x) + g(x)u + \Delta(x)\theta^*$,
$\Delta(x(t))\tilde{\theta}(t) = v(t)$. -/
theorem rateMeasurementVec_eq_toEuclideanLin_paramError {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x xDot : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p} {θHat : ℝ → Euc p} {t : ℝ}
    (hode : xDot t = uncertainField f g Δ (u t) θStar (x t)) :
    (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) =
      rateMeasurementVec f g Δ x xDot u θHat t := by
  rw [rateMeasurementVec_def, hode, uncertainField_def, paramError_def, map_sub]
  abel

/-- Boundedness of `rateMeasurementVec` when $x, \dot{x}, u, \hat{\theta}$ are bounded on
$[0, \infty)$ and $f, g, \Delta$ are continuous. -/
theorem isBounded_rateMeasurementVec {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x xDot : ℝ → Euc n} {u : ℝ → Euc m} {θHat : ℝ → Euc p}
    (hf : Continuous f) (hg : Continuous g) (hΔ : Continuous Δ)
    (hx : Bornology.IsBounded (x '' Ici 0)) (hxDot : Bornology.IsBounded (xDot '' Ici 0))
    (hu : Bornology.IsBounded (u '' Ici 0)) (hθHat : Bornology.IsBounded (θHat '' Ici 0)) :
    Bornology.IsBounded (rateMeasurementVec f g Δ x xDot u θHat '' Ici 0) := by
  obtain ⟨R₁, hR₁⟩ := hxDot.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (isBounded_comp_of_continuous hf hx).subset_closedBall 0
  obtain ⟨R₃, hR₃⟩ := (isBounded_toEuclideanLin_image hg hx hu).subset_closedBall 0
  obtain ⟨R₄, hR₄⟩ := (isBounded_toEuclideanLin_image hΔ hx hθHat).subset_closedBall 0
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R₁ + R₂ + R₃ + R₄, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall_zero_iff, rateMeasurementVec_def]
  have h1 : ‖xDot t‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hR₁ ⟨t, ht, rfl⟩)
  have h2 : ‖f (x t)‖ ≤ R₂ := mem_closedBall_zero_iff.mp (hR₂ ⟨t, ht, rfl⟩)
  have h3 : ‖(g (x t)).toEuclideanLin (u t)‖ ≤ R₃ := mem_closedBall_zero_iff.mp (hR₃ ⟨t, ht, rfl⟩)
  have h4 : ‖(Δ (x t)).toEuclideanLin (θHat t)‖ ≤ R₄ :=
    mem_closedBall_zero_iff.mp (hR₄ ⟨t, ht, rfl⟩)
  calc ‖xDot t - f (x t) - (g (x t)).toEuclideanLin (u t) - (Δ (x t)).toEuclideanLin (θHat t)‖
      ≤ ‖xDot t - f (x t) - (g (x t)).toEuclideanLin (u t)‖ +
          ‖(Δ (x t)).toEuclideanLin (θHat t)‖ := norm_sub_le _ _
    _ ≤ (‖xDot t - f (x t)‖ + ‖(g (x t)).toEuclideanLin (u t)‖) +
          ‖(Δ (x t)).toEuclideanLin (θHat t)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((‖xDot t‖ + ‖f (x t)‖) + ‖(g (x t)).toEuclideanLin (u t)‖) +
          ‖(Δ (x t)).toEuclideanLin (θHat t)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ R₁ + R₂ + R₃ + R₄ := by linarith

/-- **Rate-measurement satisfaction of `IsRankRelaxedRegression`**: taking
$M(t) = \Delta(x(t))$ and $v(t) = \dot{x}(t) - f(x(t)) - g(x(t))u(t) - \Delta(x(t))\hat{\theta}(t)$
satisfies all three clauses of `IsRankRelaxedRegression`. -/
theorem isRankRelaxedRegression_rateMeasurements {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x xDot : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p} {θHat : ℝ → Euc p}
    (hf : Continuous f) (hg : Continuous g) (hΔ : Continuous Δ)
    (hode : ∀ t ≥ 0, xDot t = uncertainField f g Δ (u t) θStar (x t))
    (hxDot : Bornology.IsBounded (x '' Ici 0) → Bornology.IsBounded (xDot '' Ici 0))
    (hu : Bornology.IsBounded (x '' Ici 0) → Bornology.IsBounded (u '' Ici 0))
    (hθHat : Bornology.IsBounded (x '' Ici 0) → Bornology.IsBounded (θHat '' Ici 0)) :
    IsRankRelaxedRegression Δ x (fun t ↦ Δ (x t))
      (rateMeasurementVec f g Δ x xDot u θHat) θStar θHat :=
  ⟨fun t ht ↦ rateMeasurementVec_eq_toEuclideanLin_paramError (hode t ht),
    fun hx ↦ ⟨isBounded_rateMeasurementVec hf hg hΔ hx (hxDot hx) (hu hx) (hθHat hx),
      isBounded_comp_of_continuous hΔ hx⟩,
    fun _ _ ↦ rfl⟩

/-- State-predictor observation error $e(t) = x(t) - z(t)$. -/
def predictorObsError {n : ℕ} (x z : ℝ → Euc n) (t : ℝ) : Euc n := x t - z t

/-- Definitional equality for `predictorObsError`. -/
theorem predictorObsError_def {n : ℕ} (x z : ℝ → Euc n) (t : ℝ) :
    predictorObsError x z t = x t - z t := rfl

/-- State-predictor auxiliary residual $\xi(t) = e(t) - W(t)\tilde{\theta}(t)$. -/
noncomputable def predictorAuxError {n p : ℕ} (x z : ℝ → Euc n)
    (W : ℝ → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (θHat : ℝ → Euc p) (t : ℝ) : Euc n :=
  predictorObsError x z t - (W t).toEuclideanLin (paramError θStar (θHat t))

/-- Definitional equality for `predictorAuxError`. -/
theorem predictorAuxError_def {n p : ℕ} (x z : ℝ → Euc n)
    (W : ℝ → Matrix (Fin n) (Fin p) ℝ) (θStar : Euc p) (θHat : ℝ → Euc p) (t : ℝ) :
    predictorAuxError x z W θStar θHat t =
      predictorObsError x z t - (W t).toEuclideanLin (paramError θStar (θHat t)) := rfl

private noncomputable def matrixEntryCLM {q p : ℕ} (i : Fin q) (j : Fin p) :
    Matrix (Fin q) (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_norm M)

private lemma toEuclideanLin_eq_sum_single {q p : ℕ} (M : Matrix (Fin q) (Fin p) ℝ)
    (u : Euc p) :
    M.toEuclideanLin u =
      ∑ i : Fin q, (∑ j : Fin p, M i j * u.ofLp j) •
        (EuclideanSpace.single i 1 : Euc q) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

private lemma hasDerivWithinAt_toEuclideanLin_mul {q p : ℕ}
    {W : ℝ → Matrix (Fin q) (Fin p) ℝ} {W' : Matrix (Fin q) (Fin p) ℝ}
    {w : ℝ → Euc p} {w' : Euc p} {s : Set ℝ} {t : ℝ}
    (hW : HasDerivWithinAt W W' s t) (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun τ ↦ (W τ).toEuclideanLin (w τ))
      (W'.toEuclideanLin (w t) + (W t).toEuclideanLin w') s t := by
  have hfun : (fun τ ↦ (W τ).toEuclideanLin (w τ)) = fun τ ↦
      ∑ i : Fin q, (∑ j : Fin p, W τ i j * (w τ).ofLp j) •
        (EuclideanSpace.single i 1 : Euc q) :=
    funext fun τ ↦ toEuclideanLin_eq_sum_single (W τ) (w τ)
  rw [hfun]
  have hd : HasDerivWithinAt
      (fun τ ↦ ∑ i : Fin q, (∑ j : Fin p, W τ i j * (w τ).ofLp j) •
        (EuclideanSpace.single i 1 : Euc q))
      (∑ i : Fin q, (∑ j : Fin p, (W' i j * (w t).ofLp j + W t i j * w'.ofLp j)) •
        (EuclideanSpace.single i 1 : Euc q)) s t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    refine (HasDerivWithinAt.fun_sum fun j _ ↦ ?_).smul_const (EuclideanSpace.single i 1)
    have hWij : HasDerivWithinAt (fun τ ↦ W τ i j) (W' i j) s t :=
      (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hW
    have hwm : HasDerivWithinAt (fun τ ↦ (w τ).ofLp j) (w'.ofLp j) s t :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hw
    exact hWij.mul hwm
  refine hd.congr_deriv ?_
  rw [toEuclideanLin_eq_sum_single W' (w t), toEuclideanLin_eq_sum_single (W t) w',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib, add_smul]

/-- Observation-error derivative $\dot{e} = \Delta(x)\tilde{\theta} - k_e e - W\dot{\hat{\theta}}$
along the state and predictor dynamics. -/
theorem hasDerivWithinAt_predictorObsError {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {ke t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) s t)
    (hz : HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) s t) :
    HasDerivWithinAt (predictorObsError x z)
      ((Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) - ke • predictorObsError x z t -
        (W t).toEuclideanLin (θHatDot t)) s t := by
  refine (hx.sub hz).congr_deriv ?_
  rw [uncertainField_def, predictorObsError_def, paramError_def, map_sub]
  abel

/-- Auxiliary-residual derivative $\dot{\xi}(t) = -k_e \xi(t)$ along the state, predictor, filter,
and parameter-estimate trajectories. -/
theorem hasDerivWithinAt_predictorAuxError {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {ke t : ℝ}
    (hx : HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hz : HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) (Ici t) t)
    (hW : HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    (hθHat : HasDerivWithinAt θHat (θHatDot t) (Ici t) t) :
    HasDerivWithinAt (predictorAuxError x z W θStar θHat)
      (-ke • predictorAuxError x z W θStar θHat t) (Ici t) t := by
  have he := hasDerivWithinAt_predictorObsError hx hz
  have hθTilde := hasDerivWithinAt_paramError θStar hθHat
  have hWθ := hasDerivWithinAt_toEuclideanLin_mul hW hθTilde
  refine (he.sub hWθ).congr_deriv ?_
  have hlin : (-ke • W t + Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) =
      -(ke • (W t).toEuclideanLin (paramError θStar (θHat t))) +
        (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toLpLin_apply]
  rw [hlin, map_neg, predictorAuxError_def, neg_smul, smul_sub]
  abel

/-- Any $C^1$ trajectory $\psi : [0, \infty) \to \mathbb{R}^n$ with zero right-derivative is
constant on $[0, \infty)$. -/
theorem eq_const_of_hasDerivWithinAt_zero {n : ℕ} {ψ : ℝ → Euc n}
    (hcont : ContinuousOn ψ (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt ψ 0 (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    ψ t = ψ 0 := by
  let φ : ℝ → ℝ := fun s ↦ inner ℝ (ψ s - ψ 0) (ψ s - ψ 0)
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (hcont.sub continuousOn_const).inner (hcont.sub continuousOn_const)
  have hφ_nn : ∀ s ∈ Ici (0 : ℝ), 0 ≤ φ s := fun s _ ↦ real_inner_self_nonneg
  have hanti : AntitoneOn φ (Ici 0) := by
    refine antitoneOn_of_pos_hasDerivWithinAt_nonpos hφ_cont hφ_nn fun s hs _ ↦ ?_
    have hd_sub : HasDerivWithinAt (fun τ ↦ ψ τ - ψ 0) 0 (Ici s) s := by
      simpa using (hderiv s hs).sub_const (ψ 0)
    refine ⟨0, (hd_sub.inner ℝ hd_sub).congr_deriv (by simp), le_rfl⟩
  have hle : φ t ≤ φ 0 := hanti le_rfl ht ht
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hsq0 : ‖ψ t - ψ 0‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [← real_inner_self_eq_norm_sq]; exact hle.trans_eq hφ0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Exponential solution $\xi(t) = e^{-k_e t}\,\xi(0)$ of $\dot{\xi} = -k_e \xi$ on $[0, \infty)$
for the state-predictor auxiliary residual, decaying to $0$ when $k_e > 0$. -/
theorem predictorAuxError_eq_exp_smul {n p : ℕ} {x z : ℝ → Euc n}
    {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {θStar : Euc p} {θHat : ℝ → Euc p} {ke : ℝ}
    (hcont : ContinuousOn (predictorAuxError x z W θStar θHat) (Ici 0))
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt (predictorAuxError x z W θStar θHat)
      (-ke • predictorAuxError x z W θStar θHat t) (Ici t) t) :
    (∀ t ≥ 0, predictorAuxError x z W θStar θHat t =
      Real.exp (-ke * t) • predictorAuxError x z W θStar θHat 0) ∧
      (0 < ke → Tendsto (predictorAuxError x z W θStar θHat) atTop (𝓝 0)) := by
  set ξ := predictorAuxError x z W θStar θHat
  let ψ : ℝ → Euc n := fun t ↦ Real.exp (ke * t) • ξ t
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hcont
  have hψ_deriv : ∀ t ≥ 0, HasDerivWithinAt ψ 0 (Ici t) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (ke * τ))
        (Real.exp (ke * t) * ke) (Ici t) t := by
      refine ((((hasDerivAt_id t).const_mul ke).exp).hasDerivWithinAt).congr_deriv ?_
      simp only [id, mul_one]
    refine (hexp.smul (hderiv t ht)).congr_deriv ?_
    calc Real.exp (ke * t) • (-ke • ξ t) + (Real.exp (ke * t) * ke) • ξ t
        = (-(Real.exp (ke * t) * ke)) • ξ t + (Real.exp (ke * t) * ke) • ξ t := by
          rw [smul_smul]; ring_nf
      _ = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
  have hsol : ∀ t ≥ 0, ξ t = Real.exp (-ke * t) • ξ 0 := fun t ht ↦ by
    have hc := eq_const_of_hasDerivWithinAt_zero hψ_cont hψ_deriv ht
    dsimp only [ψ] at hc
    rw [mul_zero, Real.exp_zero, one_smul] at hc
    rw [← hc, smul_smul, ← Real.exp_add, show -ke * t + ke * t = 0 by ring, Real.exp_zero,
      one_smul]
  refine ⟨hsol, fun hke ↦ ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-ke * t) • ξ 0) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-ke * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -ke * t) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hke) tendsto_id
      exact Real.tendsto_exp_atBot.comp harg
    simpa using hexp0.smul_const (ξ 0)
  exact hlim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hsol t ht).symm)

private lemma continuousOn_finset_sum_fun {ι X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_fun {ι X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [← continuousOn_univ]
  exact continuousOn_finset_sum_fun s fun i hi ↦ (hf i hi).continuousOn

/-- Under matched predictor initial conditions $z(0) = x(0)$ and $W(0) = 0$, $\xi(t) = 0$ and
$W(t)\tilde{\theta}(t) = e(t)$ hold identically for all $t \ge 0$. -/
theorem predictor_exact_regression {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {ke : ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (hz_cont : ContinuousOn z (Ici 0))
    (hW_cont : ContinuousOn W (Ici 0)) (hθHat_cont : ContinuousOn θHat (Ici 0))
    (hz0 : z 0 = x 0) (hW0 : W 0 = 0)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (uncertainField f g Δ (u t) θStar (x t)) (Ici t) t)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) (Ici t) t)
    (hW : ∀ t ≥ 0, HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    (hθHat : ∀ t ≥ 0, HasDerivWithinAt θHat (θHatDot t) (Ici t) t) :
    ∀ t ≥ 0, predictorAuxError x z W θStar θHat t = 0 ∧
      (W t).toEuclideanLin (paramError θStar (θHat t)) = predictorObsError x z t := by
  have hξ_cont : ContinuousOn (predictorAuxError x z W θStar θHat) (Ici 0) := by
    have hrew : predictorAuxError x z W θStar θHat = fun t ↦ (x t - z t) -
        ∑ i : Fin n, (∑ j : Fin p, W t i j * (θStar - θHat t).ofLp j) •
          (EuclideanSpace.single i 1 : Euc n) := by
      ext t k
      simp only [predictorAuxError_def, predictorObsError_def, paramError_def,
        toEuclideanLin_eq_sum_single]
    rw [hrew]
    refine (hx_cont.sub hz_cont).sub
      (continuousOn_finset_sum_fun (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_)
    have hscalar : ContinuousOn (fun t ↦ ∑ j : Fin p, W t i j * (θStar - θHat t).ofLp j)
        (Ici 0) :=
      continuousOn_finset_sum_fun (Finset.univ : Finset (Fin p)) fun j _ ↦
        ((matrixEntryCLM i j).continuous.comp_continuousOn hW_cont).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
            (continuousOn_const.sub hθHat_cont))
    exact hscalar.smul (continuousOn_const (c := (EuclideanSpace.single i 1 : Euc n)))
  have hsol := (predictorAuxError_eq_exp_smul (ke := ke) hξ_cont
    fun t ht ↦ hasDerivWithinAt_predictorAuxError (hx t ht) (hz t ht) (hW t ht) (hθHat t ht)).1
  have hξ0 : predictorAuxError x z W θStar θHat 0 = 0 := by
    simp [predictorAuxError_def, predictorObsError_def, hz0, hW0]
  intro t ht
  have h0 : predictorAuxError x z W θStar θHat t = 0 := by rw [hsol t ht, hξ0, smul_zero]
  refine ⟨h0, ?_⟩
  rw [predictorAuxError_def, sub_eq_zero] at h0
  exact h0.symm

/-- Duhamel representation $W(t) = \int_0^t e^{-k_e (t - s)} \Delta(x(s))\,\mathrm{d}s$ of the
state-predictor regressor filter. -/
theorem predictorFilter_eq_integral {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {ke : ℝ}
    (hΔ : Continuous Δ) (hx : ContinuousOn x (Ici 0)) (hW_cont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 0)
    (hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    W t = ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s) := by
  let F : ℝ → Matrix (Fin n) (Fin p) ℝ := fun s ↦ Real.exp (ke * s) • W s
  let F' : ℝ → Matrix (Fin n) (Fin p) ℝ := fun s ↦ Real.exp (ke * s) • Δ (x s)
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hW_cont.mono Icc_subset_Ici_self)
  have hF'_cont : ContinuousOn F' (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hΔ.comp_continuousOn (hx.mono Icc_subset_Ici_self))
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt F (F' s) (Ioi s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (ke * τ))
        (Real.exp (ke * s) * ke) (Ici s) s := by
      refine ((((hasDerivAt_id s).const_mul ke).exp).hasDerivWithinAt).congr_deriv ?_
      simp only [id, mul_one]
    have hd : HasDerivWithinAt F (F' s) (Ici s) s := by
      refine (hexp.smul (hW_deriv s hs.1.le)).congr_deriv ?_
      dsimp only [F']
      calc Real.exp (ke * s) • (-ke • W s + Δ (x s)) + (Real.exp (ke * s) * ke) • W s
          = (-(Real.exp (ke * s) * ke) • W s + (Real.exp (ke * s) * ke) • W s) +
              Real.exp (ke * s) • Δ (x s) := by
            rw [smul_add, smul_smul, mul_neg, neg_smul]; abel
        _ = Real.exp (ke * s) • Δ (x s) := by
            rw [← add_smul, neg_add_cancel, zero_smul, zero_add]
    exact hd.mono Ioi_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF_cont hF_deriv
    hF'_cont.intervalIntegrable
  dsimp only [F] at hftc
  rw [hW0, smul_zero, sub_zero] at hftc
  have hpull : Real.exp (-ke * t) • ∫ s in (0 : ℝ)..t, F' s =
      ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [F']
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  calc W t = Real.exp (-ke * t) • (Real.exp (ke * t) • W t) := by
        rw [smul_smul, ← Real.exp_add, show -ke * t + ke * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (-ke * t) • ∫ s in (0 : ℝ)..t, F' s := by rw [hftc]
    _ = ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s) := hpull

private lemma integral_exp_decay {ke t : ℝ} (hke : ke ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) = (1 - Real.exp (-ke * t)) / ke := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (-ke * (t - τ)) / ke) (Real.exp (-ke * (t - s))) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -ke * (t - τ)) ke s := by
        convert ((hasDerivAt_id s).const_sub t).const_mul (-ke) using 1
        · ext τ; simp
        · ring
      convert (hlin.exp).div_const ke using 1
      field_simp [hke]
  have hcont : ContinuousOn (fun s ↦ Real.exp (-ke * (t - s))) (Set.uIcc 0 t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

/-- Boundedness of the predictor filter $W$ on $[0, \infty)$ for $k_e > 0$ when $x$ is bounded on
$[0, \infty)$. -/
theorem isBounded_predictorFilter {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {ke : ℝ} (hke : 0 < ke)
    (hΔ : Continuous Δ) (hx_cont : ContinuousOn x (Ici 0)) (hW_cont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 0)
    (hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    (hx_bdd : Bornology.IsBounded (x '' Ici 0)) :
    Bornology.IsBounded (W '' Ici 0) := by
  obtain ⟨B, hB⟩ := (isBounded_comp_of_continuous hΔ hx_bdd).subset_closedBall 0
  set B' := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right _ _
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B' / ke, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_closedBall_zero_iff, predictorFilter_eq_integral hΔ hx_cont hW_cont hW0 hW_deriv ht]
  have hcont_int : ContinuousOn (fun s ↦ ‖Real.exp (-ke * (t - s)) • Δ (x s)‖) (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn.smul (hΔ.comp_continuousOn (hx_cont.mono
        Icc_subset_Ici_self))).norm
  have hcont_maj : ContinuousOn (fun s ↦ Real.exp (-ke * (t - s)) * B') (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn.mul continuousOn_const
  calc ‖∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s)‖
      ≤ ∫ s in (0 : ℝ)..t, ‖Real.exp (-ke * (t - s)) • Δ (x s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) * B' := by
        refine intervalIntegral.integral_mono_on ht
          (hcont_int.intervalIntegrable_of_Icc ht)
          (hcont_maj.intervalIntegrable_of_Icc ht) fun s hs ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left
          ((mem_closedBall_zero_iff.mp (hB ⟨s, hs.1, rfl⟩)).trans (le_max_left _ _))
          (Real.exp_pos _).le
    _ = ((1 - Real.exp (-ke * t)) / ke) * B' := by
        rw [intervalIntegral.integral_mul_const, integral_exp_decay hke.ne']
    _ ≤ B' / ke := by
        have h1 : 1 - Real.exp (-ke * t) ≤ 1 := by linarith [Real.exp_pos (-ke * t)]
        calc ((1 - Real.exp (-ke * t)) / ke) * B'
            ≤ (1 / ke) * B' := mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_right hke).mpr h1) hB'_nn
          _ = B' / ke := one_div_mul_eq_div ke B'

/-- If $\mathcal{N}(\Delta(x(s))) = \mathcal{N}(\Delta(x(0)))$ on $[0, t]$, then
$\mathcal{N}(\Delta(x(0))) \subseteq \mathcal{N}(W(t))$. -/
theorem nullSpace_le_predictorFilter {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {ke : ℝ}
    (hΔ : Continuous Δ) (hx : ContinuousOn x (Ici 0)) (hW_cont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 0)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (-ke • W s + Δ (x s)) (Ici s) s)
    {t : ℝ} (ht : 0 ≤ t)
    (hnull : ∀ s ∈ Icc 0 t, nullSpace (Δ (x s)) = nullSpace (Δ (x 0))) :
    nullSpace (Δ (x 0)) ≤ nullSpace (W t) := by
  intro w hw
  rw [mem_nullSpace_iff, predictorFilter_eq_integral hΔ hx hW_cont hW0 hW_deriv ht]
  apply WithLp.ofLp_injective 2; ext i
  rw [WithLp.ofLp_zero, Pi.zero_apply]
  change ((∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s)).toEuclideanLin w).ofLp i = 0
  rw [toEuclideanLin_eq_sum_single]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_one]
    have hproj : ∀ j : Fin p,
        (∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s)) i j =
          ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) * Δ (x s) i j := fun j ↦ by
      have hint_cont : ContinuousOn (fun s ↦ Real.exp (-ke * (t - s)) • Δ (x s)) (Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
          continuous_id))).continuousOn.smul (hΔ.comp_continuousOn (hx.mono Icc_subset_Ici_self))
      have hcomm := (matrixEntryCLM i j).intervalIntegral_comp_comm (μ := volume) (a := 0) (b := t)
        (hint_cont.intervalIntegrable_of_Icc ht)
      exact hcomm.symm
    have heval : (∑ j : Fin p, (∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • Δ (x s)) i j *
        w.ofLp j) =
        ∑ j : Fin p, ∫ s in (0 : ℝ)..t, (Real.exp (-ke * (t - s)) * Δ (x s) i j) * w.ofLp j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hproj j, ← intervalIntegral.integral_mul_const]
    rw [heval, ← intervalIntegral.integral_finsetSum]
    · have hzero : Set.EqOn
          (fun s ↦ ∑ j : Fin p, (Real.exp (-ke * (t - s)) * Δ (x s) i j) * w.ofLp j)
          (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 t) := fun s hs ↦ by
        rw [Set.uIcc_of_le ht] at hs
        have hw_s : (Δ (x s)).toEuclideanLin w = 0 :=
          mem_nullSpace_iff.mp ((hnull s hs).symm ▸ hw)
        have hi0 := congrArg (fun u : Euc n ↦ u.ofLp i) hw_s
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_zero,
          Pi.zero_apply] at hi0
        calc ∑ j : Fin p, (Real.exp (-ke * (t - s)) * Δ (x s) i j) * w.ofLp j
            = Real.exp (-ke * (t - s)) * ∑ j : Fin p, Δ (x s) i j * w.ofLp j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = Real.exp (-ke * (t - s)) * 0 := by rw [hi0]
          _ = 0 := mul_zero _
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    · intro j _
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      refine ContinuousOn.integrableOn_Icc ?_
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).continuousOn.mul ((matrixEntryCLM i j).continuous.comp_continuousOn
          (hΔ.comp_continuousOn (hx.mono Icc_subset_Ici_self)))).mul continuousOn_const
  · intro b _ hb; simp [hb.symm]
  · simp

/-- Scaling $M$ by $c \in \mathbb{R}$ scales `minNonzeroSingularValue` by $|c|$. -/
theorem minNonzeroSingularValue_smul {q p : ℕ} (c : ℝ) (M : Matrix (Fin q) (Fin p) ℝ) :
    minNonzeroSingularValue (c • M) = |c| * minNonzeroSingularValue M := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [minNonzeroSingularValue_def]
  rcases eq_or_ne M 0 with rfl | hM
  · simp [minNonzeroSingularValue_def]
  have hcM : c • M ≠ 0 := smul_ne_zero hc hM
  rw [minNonzeroSingularValue_def, minNonzeroSingularValue_def, ite_eq_right hcM, ite_eq_right hM]
  have hlin : (c • M).toEuclideanLin = c • M.toEuclideanLin := map_smul _ c M
  have hrange : LinearMap.range (c • M).toEuclideanLin = LinearMap.range M.toEuclideanLin := by
    rw [hlin]; ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨c • u, by rwa [map_smul]⟩, fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, ?_⟩⟩
    rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hu]
  rw [hrange, hlin, LinearMap.singularValues_smul, Finsupp.smul_apply, Real.norm_eq_abs,
    smul_eq_mul]

/-- Closed-form filter response $W(t) = \frac{1 - e^{-k_e t}}{k_e}\,\Delta_0$ for a constant
regressor $\Delta(x(s)) = \Delta_0$ on $[0, t]$ ($k_e > 0$). -/
theorem predictorFilter_eq_smul_of_const {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {Δ₀ : Matrix (Fin n) (Fin p) ℝ}
    {ke t : ℝ} (hke : 0 < ke) (ht : 0 ≤ t)
    (hΔ : Continuous Δ) (hx : ContinuousOn x (Ici 0)) (hW_cont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 0)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (-ke • W s + Δ (x s)) (Ici s) s)
    (hconst : ∀ s ∈ Icc 0 t, Δ (x s) = Δ₀) :
    W t = ((1 - Real.exp (-ke * t)) / ke) • Δ₀ := by
  rw [predictorFilter_eq_integral hΔ hx hW_cont hW0 hW_deriv ht]
  have hcongr : Set.EqOn (fun s ↦ Real.exp (-ke * (t - s)) • Δ (x s))
      (fun s ↦ Real.exp (-ke * (t - s)) • Δ₀) (Set.uIcc 0 t) := fun s hs ↦ by
    rw [Set.uIcc_of_le ht] at hs; dsimp only; rw [hconst s hs]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
    integral_exp_decay hke.ne']

/-- For a constant regressor $\Delta(x(s)) = \Delta_0$ and $k_e > 0$, $\mathcal{N}(W(t)) =
\mathcal{N}(\Delta_0)$ at every $t > 0$. -/
theorem nullSpace_predictorFilter_eq_of_const {n p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {Δ₀ : Matrix (Fin n) (Fin p) ℝ}
    {ke t : ℝ} (hke : 0 < ke) (ht : 0 < t)
    (hΔ : Continuous Δ) (hx : ContinuousOn x (Ici 0)) (hW_cont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 0)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (-ke • W s + Δ (x s)) (Ici s) s)
    (hconst : ∀ s ∈ Icc 0 t, Δ (x s) = Δ₀) :
    nullSpace (W t) = nullSpace Δ₀ := by
  rw [predictorFilter_eq_smul_of_const hke ht.le hΔ hx hW_cont hW0 hW_deriv hconst]
  have hc_pos : 0 < (1 - Real.exp (-ke * t)) / ke := by
    refine div_pos (sub_pos.mpr ?_) hke
    rw [Real.exp_lt_one_iff]; nlinarith
  ext w
  simp only [mem_nullSpace_iff, map_smul]
  exact smul_eq_zero.trans (or_iff_right hc_pos.ne')

/-- Warm-up singular-value lower bound for the predictor filter on a constant regressor: for
$t \ge T_w > 0$ and $k_e > 0$,
$\underline{\sigma}(W(t)) \ge \frac{1 - e^{-k_e T_w}}{k_e}\,\underline{\sigma}(\Delta_0)$. -/
theorem minNonzeroSingularValue_predictorFilter_ge_of_const {n p : ℕ}
    {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ} {x : ℝ → Euc n}
    {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {Δ₀ : Matrix (Fin n) (Fin p) ℝ}
    {ke Tw t : ℝ} (hke : 0 < ke) (hTw : 0 < Tw) (ht : Tw ≤ t)
    (hΔ : Continuous Δ) (hx : ContinuousOn x (Ici 0)) (hW_cont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 0)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (-ke • W s + Δ (x s)) (Ici s) s)
    (hconst : ∀ s ∈ Icc 0 t, Δ (x s) = Δ₀) :
    ((1 - Real.exp (-ke * Tw)) / ke) * minNonzeroSingularValue Δ₀ ≤
      minNonzeroSingularValue (W t) := by
  have ht_pos : 0 < t := hTw.trans_le ht
  rw [predictorFilter_eq_smul_of_const hke ht_pos.le hΔ hx hW_cont hW0 hW_deriv hconst,
    minNonzeroSingularValue_smul]
  have hc_pos : 0 < (1 - Real.exp (-ke * t)) / ke :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hke
  rw [abs_of_pos hc_pos]
  refine mul_le_mul_of_nonneg_right ?_ (minNonzeroSingularValue_nonneg Δ₀)
  refine (div_le_div_iff_of_pos_right hke).mpr ?_
  have hexp_le : Real.exp (-ke * t) ≤ Real.exp (-ke * Tw) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

end RegressionAndPredictor

/-! ## 3. Fixed-Time Adaptation Coefficients and Joint Continuity -/

section FixedTimeAdaptationDefs

/-- Subspace-coercivity gain factor $k_V = s\,\sqrt{2\,\lambda_{\min}(\Gamma)}$ for $\Gamma \succ 0$
and singular-value lower bound $s$. -/
noncomputable def fxtKV {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) (s : ℝ) : ℝ :=
  s * √(2 * lambdaMin hΓ.isHermitian)

/-- Definitional equality for `fxtKV`. -/
theorem fxtKV_def {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) (s : ℝ) :
    fxtKV hΓ s = s * √(2 * lambdaMin hΓ.isHermitian) := rfl

/-- Positivity of `fxtKV hΓ s` for `0 < s`. -/
theorem fxtKV_pos {p : ℕ} [NeZero p] {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) {s : ℝ}
    (hs : 0 < s) : 0 < fxtKV hΓ s := by
  rw [fxtKV_def]
  have hl : 0 < lambdaMin hΓ.isHermitian := lambdaMin_pos_of_posDef hΓ
  exact mul_pos hs (Real.sqrt_pos.mpr (by positivity))

/-- Upper-exponent bi-power Lyapunov coefficient $c_1 = a\,k_V^{2 + 2 / \mu}$. -/
noncomputable def fxtC1 (a μ kV : ℝ) : ℝ := a * kV ^ (2 + 2 / μ)

/-- Definitional equality for `fxtC1`. -/
theorem fxtC1_def (a μ kV : ℝ) : fxtC1 a μ kV = a * kV ^ (2 + 2 / μ) := rfl

/-- Positivity of `fxtC1 a μ kV` for `0 < a` and `0 < kV`. -/
theorem fxtC1_pos {a μ kV : ℝ} (ha : 0 < a) (hkV : 0 < kV) : 0 < fxtC1 a μ kV := by
  rw [fxtC1_def]; positivity

/-- Lower-exponent bi-power Lyapunov coefficient $c_2 = b\,k_V^{2 - 2 / \mu}$. -/
noncomputable def fxtC2 (b μ kV : ℝ) : ℝ := b * kV ^ (2 - 2 / μ)

/-- Definitional equality for `fxtC2`. -/
theorem fxtC2_def (b μ kV : ℝ) : fxtC2 b μ kV = b * kV ^ (2 - 2 / μ) := rfl

/-- Positivity of `fxtC2 b μ kV` for `0 < b` and `0 < kV`. -/
theorem fxtC2_pos {b μ kV : ℝ} (hb : 0 < b) (hkV : 0 < kV) : 0 < fxtC2 b μ kV := by
  rw [fxtC2_def]; positivity

/-- Fixed-time parameter adaptation settling-time bound
$T = \frac{\mu \pi}{2 k_V^2 \sqrt{a b}}$. -/
noncomputable def fxtTimeBound (a b μ kV : ℝ) : ℝ :=
  μ * Real.pi / (2 * kV ^ 2 * √(a * b))

/-- Definitional equality for `fxtTimeBound`. -/
theorem fxtTimeBound_def (a b μ kV : ℝ) :
    fxtTimeBound a b μ kV = μ * Real.pi / (2 * kV ^ 2 * √(a * b)) := rfl

/-- Positivity of `fxtTimeBound a b μ kV` for `0 < a`, `0 < b`, `0 < μ`, and `0 < kV`. -/
theorem fxtTimeBound_pos {a b μ kV : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hkV : 0 < kV) :
    0 < fxtTimeBound a b μ kV := by
  rw [fxtTimeBound_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : 0 < √(a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  positivity

/-- `parsegovTimeBound` specialized to `fxtC1` and `fxtC2` equals `fxtTimeBound`. -/
theorem parsegovTimeBound_fxtC1_fxtC2 {a b μ kV : ℝ}
    (_ha : 0 < a) (_hb : 0 < b) (hkV : 0 < kV) :
    parsegovTimeBound (fxtC1 a μ kV) (fxtC2 b μ kV) μ = fxtTimeBound a b μ kV := by
  rw [parsegovTimeBound_def, fxtC1_def, fxtC2_def, fxtTimeBound_def]
  have hprod : a * kV ^ (2 + 2 / μ) * (b * kV ^ (2 - 2 / μ)) = (kV ^ 2) ^ 2 * (a * b) := by
    calc a * kV ^ (2 + 2 / μ) * (b * kV ^ (2 - 2 / μ))
        = (kV ^ (2 + 2 / μ) * kV ^ (2 - 2 / μ)) * (a * b) := by ring
      _ = kV ^ ((2 + 2 / μ) + (2 - 2 / μ)) * (a * b) := by rw [← Real.rpow_add hkV]
      _ = kV ^ ((4 : ℕ) : ℝ) * (a * b) := by congr 2; ring
      _ = (kV ^ 2) ^ 2 * (a * b) := by rw [Real.rpow_natCast]; ring
  rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_assoc]

/-- Bi-power fixed-time parameter adaptation law
$\dot{\hat{\theta}} = \left(a\,\|v\|^{2/\mu} + \frac{b}{\|v\|^{2/\mu}}\right)\Gamma M^\top v$,
evaluating to $0$ at $v = 0$. -/
noncomputable def fxtUpdateLaw {q p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (a b μ : ℝ)
    (M : Matrix (Fin q) (Fin p) ℝ) (v : Euc q) : Euc p :=
  (a * ‖v‖ ^ (2 / μ) + b / ‖v‖ ^ (2 / μ)) • Γ.toEuclideanLin (Mᵀ.toEuclideanLin v)

/-- Definitional equality for `fxtUpdateLaw`. -/
theorem fxtUpdateLaw_def {q p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (a b μ : ℝ)
    (M : Matrix (Fin q) (Fin p) ℝ) (v : Euc q) :
    fxtUpdateLaw Γ a b μ M v =
      (a * ‖v‖ ^ (2 / μ) + b / ‖v‖ ^ (2 / μ)) • Γ.toEuclideanLin (Mᵀ.toEuclideanLin v) := rfl

@[simp, grind =]
theorem fxtUpdateLaw_zero_right {q p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (a b μ : ℝ)
    (M : Matrix (Fin q) (Fin p) ℝ) :
    fxtUpdateLaw Γ a b μ M 0 = 0 := by simp [fxtUpdateLaw]

private lemma norm_fxtUpdateLaw_le {q p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (a b : ℝ) {μ : ℝ}
    (hμ : 2 < μ) (M : Matrix (Fin q) (Fin p) ℝ) (v : Euc q) :
    ‖fxtUpdateLaw Γ a b μ M v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * (∑ _ : Fin p, ∑ _ : Fin q, ‖M‖) *
        (|a| * ‖v‖ ^ (1 + 2 / μ) + |b| * ‖v‖ ^ (1 - 2 / μ)) := by
  have hμ_pos : 0 < μ := by linarith
  have h1p : 0 < 1 + 2 / μ := by positivity
  have h1m : 0 < 1 - 2 / μ := sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Real.zero_rpow h1p.ne', Real.zero_rpow h1m.ne']
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [fxtUpdateLaw_def, norm_smul, Real.norm_eq_abs]
    have hcoeff : |a * ‖v‖ ^ (2 / μ) + b / ‖v‖ ^ (2 / μ)| ≤
        |a| * ‖v‖ ^ (2 / μ) + |b| * ‖v‖ ^ (-(2 / μ)) := by
      refine (abs_add_le _ _).trans ?_
      have hinv : |b / ‖v‖ ^ (2 / μ)| = |b| * ‖v‖ ^ (-(2 / μ)) := by
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hv_pos _), div_eq_mul_inv,
          Real.rpow_neg hv_pos.le]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv_pos _), hinv]
    have hΓM : ‖Γ.toEuclideanLin (Mᵀ.toEuclideanLin v)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * ((∑ _ : Fin p, ∑ _ : Fin q, ‖M‖) * ‖v‖) := by
      have h1 : ‖Γ.toEuclideanLin (Mᵀ.toEuclideanLin v)‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * ‖Mᵀ.toEuclideanLin v‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ).le_opNorm (Mᵀ.toEuclideanLin v)
      have h2 := norm_toEuclideanLin_le_entrySum Mᵀ v
      rw [Matrix.norm_transpose] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    refine (mul_le_mul hcoeff hΓM (norm_nonneg _) (by positivity)).trans_eq ?_
    have hp1 : ‖v‖ ^ (2 / μ) * ‖v‖ = ‖v‖ ^ (1 + 2 / μ) := by
      rw [← Real.rpow_add_one hv_pos.ne', add_comm]
    have hp2 : ‖v‖ ^ (-(2 / μ)) * ‖v‖ = ‖v‖ ^ (1 - 2 / μ) := by
      rw [← Real.rpow_add_one hv_pos.ne']; congr 1; ring
    calc (|a| * ‖v‖ ^ (2 / μ) + |b| * ‖v‖ ^ (-(2 / μ))) *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * ((∑ _ : Fin p, ∑ _ : Fin q, ‖M‖) * ‖v‖))
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * (∑ _ : Fin p, ∑ _ : Fin q, ‖M‖) *
            (|a| * (‖v‖ ^ (2 / μ) * ‖v‖) + |b| * (‖v‖ ^ (-(2 / μ)) * ‖v‖)) := by ring
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * (∑ _ : Fin p, ∑ _ : Fin q, ‖M‖) *
            (|a| * ‖v‖ ^ (1 + 2 / μ) + |b| * ‖v‖ ^ (1 - 2 / μ)) := by rw [hp1, hp2]

/-- For $\mu > 2$, `fxtUpdateLaw Γ a b μ` converges jointly to $0$ as $(M, v) \to (M_0, 0)$. -/
theorem tendsto_fxtUpdateLaw_zero {q p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (a b : ℝ) {μ : ℝ}
    (hμ : 2 < μ) (M₀ : Matrix (Fin q) (Fin p) ℝ) :
    Tendsto (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦ fxtUpdateLaw Γ a b μ P.1 P.2)
      (𝓝 (M₀, 0)) (𝓝 0) := by
  have hμ_pos : 0 < μ := by linarith
  have h1p : 0 < 1 + 2 / μ := by positivity
  have h1m : 0 < 1 - 2 / μ := sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)
  let maj : Matrix (Fin q) (Fin p) ℝ × Euc q → ℝ := fun P ↦
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * (∑ _ : Fin p, ∑ _ : Fin q, ‖P.1‖) *
      (|a| * ‖P.2‖ ^ (1 + 2 / μ) + |b| * ‖P.2‖ ^ (1 - 2 / μ))
  have hmaj_cont : Continuous maj :=
    (continuous_const.mul (continuous_finset_sum_fun Finset.univ fun _ _ ↦
      continuous_finset_sum_fun Finset.univ fun _ _ ↦ continuous_fst.norm)).mul
      ((continuous_const.mul (continuous_snd.norm.rpow_const fun _ ↦ Or.inr h1p.le)).add
        (continuous_const.mul (continuous_snd.norm.rpow_const fun _ ↦ Or.inr h1m.le)))
  have hmaj0 : maj (M₀, 0) = 0 := by
    simp [maj, Real.zero_rpow h1p.ne', Real.zero_rpow h1m.ne']
  exact squeeze_zero_norm (fun P ↦ norm_fxtUpdateLaw_le Γ a b hμ P.1 P.2)
    (hmaj0 ▸ hmaj_cont.tendsto (M₀, 0))

/-- Joint continuity of `(M, v) ↦ fxtUpdateLaw Γ a b μ M v` when $\mu > 2$. -/
theorem continuous_fxtUpdateLaw {q p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (a b : ℝ) {μ : ℝ}
    (hμ : 2 < μ) :
    Continuous (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦ fxtUpdateLaw Γ a b μ P.1 P.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨M₀, v₀⟩
  rcases eq_or_ne v₀ 0 with rfl | hv₀
  · simpa [ContinuousAt] using tendsto_fxtUpdateLaw_zero Γ a b hμ M₀
  · have hlin_cont : Continuous (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦
        Γ.toEuclideanLin (P.1ᵀ.toEuclideanLin P.2)) := by
      have hrew : (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦ P.1ᵀ.toEuclideanLin P.2) =
          fun P ↦ ∑ j : Fin p, (∑ i : Fin q, P.1 i j * P.2.ofLp i) •
            (EuclideanSpace.single j 1 : Euc p) := by
        ext P k
        simp only [toEuclideanLin_eq_sum_single, Matrix.transpose_apply, WithLp.ofLp_sum,
          WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single,
          Pi.single_apply]
      refine (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ).continuous.comp ?_
      rw [hrew]
      refine continuous_finset_sum_fun (Finset.univ : Finset (Fin p)) fun j _ ↦ ?_
      have hscalar : Continuous (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦
          ∑ i : Fin q, P.1 i j * P.2.ofLp i) :=
        continuous_finset_sum_fun (Finset.univ : Finset (Fin q)) fun i _ ↦
          ((matrixEntryCLM i j).continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
      exact hscalar.smul (continuous_const (y := (EuclideanSpace.single j 1 : Euc p)))
    have hnv₀ : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
    have hrpow_cont : ContinuousAt (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦ ‖P.2‖ ^ (2 / μ))
        (M₀, v₀) :=
      (continuous_snd.norm.continuousAt).rpow_const (Or.inl hnv₀)
    have hrpow_ne : ‖v₀‖ ^ (2 / μ) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv₀) _).ne'
    have hsc : ContinuousAt (fun P : Matrix (Fin q) (Fin p) ℝ × Euc q ↦
        a * ‖P.2‖ ^ (2 / μ) + b / ‖P.2‖ ^ (2 / μ)) (M₀, v₀) :=
      (continuousAt_const.mul hrpow_cont).add (continuousAt_const.div hrpow_cont hrpow_ne)
    exact hsc.smul hlin_cont.continuousAt

end FixedTimeAdaptationDefs

end Papers.arxiv_2204_10453
