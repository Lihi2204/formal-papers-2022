module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2204_11560.Defs

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2204_11560.EstimatingEquationsAndInformation
import Papers.arxiv_2204_11560.ModelAndDivergence
import Papers.arxiv_2204_11560.MultinomialCLT
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Consistency, Score CLT, and Asymptotic Normality of MDPDE and MLE

Asymptotic distribution theory for minimum density power divergence estimators (MDPDEs,
$\beta > 0$) and maximum likelihood estimators (MLEs, $\beta = 0$) in the multiple step-stress
accelerated life test (SSALT) cumulative exposure exponential model under canonical
`TauCeti.Probability.multinomialMeasure` sampling (`arXiv:2204.11560v1`, Section 3,
`thm:asymptoticestimator`, eq. `eq:JK`; see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2204_11560.tendstoInDistribution_dpdEstimatingVec_triangular`,
  `tendstoInDistribution_dpdEstimatingVec`, `tendstoInDistribution_mleScore`: Asymptotic normality
  of the DPD estimating vector under fixed and triangular-array multinomial laws.
- `Papers.arxiv_2204_11560.tendsto_bahadur_dpdEstimatingVec_triangular`,
  `tendstoInDistribution_zEstimator_triangular`, `tendstoInDistribution_zEstimator`,
  `tendstoInDistribution_localMin_dpdLoss`, `tendstoInDistribution_mle_localMin`: Bahadur linear
  representation and Result 3 asymptotic normality for consistent Z-estimators and local minimizers.
- `Papers.arxiv_2204_11560.compactMdpde`, `tendstoInDistribution_compactMdpde_triangular`,
  `tendstoInDistribution_compactMdpde`, `tendstoInDistribution_compactMle`: Existence,
  measurability, consistency, and asymptotic normality on compact interior subsets
  $K \subseteq \Theta$.
- `Papers.arxiv_2204_11560.iInf_dpdLoss_empProb_single_zero_eq_zero`,
  `not_exists_isMinOn_dpdLoss_empProb_single_zero`: Finite-sample boundary non-existence on the
  unrestricted parameter space $\Theta = (0, \infty) \times \mathbb{R}$.

## Source correspondence

Formalizes Section 3 (`sec:MDPDE`, Result 3 `thm:asymptoticestimator` and Appendix Proof of
Result 3) of `arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`).

## Formalization Notes

Result 3 requires $k \ge 2$ stress stages for nonsingular $\boldsymbol{J}_\beta,
\boldsymbol{K}_\beta, \boldsymbol{I}_F$ and either compact interior restriction (`compactMdpde`)
or consistent local-minimizer selection, since global minimizers need not exist on $\Theta$ for
boundary samples (`not_exists_isMinOn_dpdLoss_empProb_single_zero`). See
`README.md#formalization-notes`.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_11560

section PrivateHelpers

private noncomputable def scoreWeightMatrix {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin (L + 1)) ℝ :=
  (jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ

private lemma scoreWeightMatrix_apply {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) (j : Fin (L + 1)) :
    scoreWeightMatrix plan β θ r j = cellGrad plan θ j r * cellProb plan θ j ^ (β - 1) := by
  simp [scoreWeightMatrix, Matrix.mul_apply, diagProbPow_def, Matrix.diagonal_apply]

private lemma dpdEstimatingVec_self_eq_zero {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : dpdEstimatingVec plan β (cellProb plan θ) θ = 0 := by
  ext r; simp [dpdEstimatingVec_apply]

private lemma dpdEstimatingVec_sub_eq_toEuclideanLin {k L : ℕ} (plan : StepStressPlan k L)
    (β : ℝ) (p q : Fin (L + 1) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    dpdEstimatingVec plan β p θ - dpdEstimatingVec plan β q θ =
      (scoreWeightMatrix plan β θ).toEuclideanLin (WithLp.toLp 2 (fun j ↦ p j - q j)) := by
  ext r; simp only [PiLp.sub_apply, dpdEstimatingVec_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, scoreWeightMatrix_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuousAt_scoreWeightMatrix {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (β : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    ContinuousAt (scoreWeightMatrix plan β) θ :=
  continuousAt_pi.mpr fun r ↦ continuousAt_pi.mpr fun j ↦ by
    rw [show (fun θ' ↦ scoreWeightMatrix plan β θ' r j) =
        fun θ' ↦ jacobianW plan θ' j r * cellProb plan θ' j ^ (β - 1) from
      funext fun θ' ↦ by rw [scoreWeightMatrix_apply, jacobianW_apply]]
    exact ((continuous_apply r).continuousAt.comp ((continuous_apply j).continuousAt.comp
      (continuous_jacobianW plan).continuousAt)).mul (((continuous_apply j).continuousAt.comp
        (continuous_cellProb plan).continuousAt).rpow_const
        (Or.inl (cellProb_pos plan hk hθ j).ne'))

private lemma exists_hasStrictFDerivAt_cellGrad_apply {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : Fin (L + 1)) (r : Fin 2) :
    ∃ L_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ' ↦ cellGrad plan θ' j r) L_g θ := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hsr (i : Fin k) : ∃ L_sr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ' ↦ stageRate plan θ' i) L_sr θ :=
    (funext fun θ' ↦ stageRate_def plan θ' i) ▸ ⟨_, p₀.hasStrictFDerivAt.mul
      ((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt θ (p₁.hasStrictFDerivAt.mul_const _))⟩
  have hz (m : Fin (L + 1)) : ∃ L_z : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ' ↦ zVec plan θ' m r) L_z θ := by
    have hH := (funext fun θ' ↦ cumHazard_def plan θ' (plan.inspect m)) ▸
      HasStrictFDerivAt.fun_sum fun i _ ↦ (hsr i).choose_spec.const_mul _
    have hexp := (Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt θ hH.neg
    fin_cases r
    · simp only [Fin.zero_eta, zVec_apply_zero]
      exact ⟨_, hexp.mul (HasStrictFDerivAt.fun_sum fun i _ ↦ (((Real.hasStrictDerivAt_exp
        _).comp_hasStrictFDerivAt θ (p₁.hasStrictFDerivAt.mul_const _)).const_mul _))⟩
    · simp only [Fin.mk_one, zVec_apply_one]
      exact ⟨_, hexp.mul (HasStrictFDerivAt.fun_sum fun i _ ↦
        ((hsr i).choose_spec.const_mul _).mul_const _)⟩
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · simp only [cellGrad_last, PiLp.neg_apply]; exact ⟨_, (hz (Fin.last L)).choose_spec.neg⟩
  · simp only [cellGrad_castSucc, PiLp.sub_apply]
    exact ⟨_, (hz m.succ).choose_spec.sub (hz m.castSucc).choose_spec⟩

private lemma norm_toEuclideanLin_le_sum_abs {L : ℕ} (M : Matrix (Fin 2) (Fin (L + 1)) ℝ)
    (w : EuclideanSpace ℝ (Fin (L + 1))) :
    ‖M.toEuclideanLin w‖ ≤ (∑ r : Fin 2, ∑ j : Fin (L + 1), |M r j|) * ‖w‖ := by
  have hcoord (r : Fin 2) : |M.toEuclideanLin w r| ≤ (∑ j : Fin (L + 1), |M r j|) * ‖w‖ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        (by simpa using PiLp.norm_apply_le w j) (abs_nonneg _)))
  have hnorm2 : ‖M.toEuclideanLin w‖ ≤ ∑ r : Fin 2, |M.toEuclideanLin w r| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [abs_nonneg (M.toEuclideanLin w 0), abs_nonneg (M.toEuclideanLin w 1)]⟩
  rw [Finset.sum_mul]; exact hnorm2.trans (Finset.sum_le_sum fun r _ ↦ hcoord r)

private lemma exists_hasStrictFDerivAt_scoreWeightMatrix_apply {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (r : Fin 2) (j : Fin (L + 1)) :
    ∃ L_wt : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun θ ↦ scoreWeightMatrix plan β θ r j) L_wt θ₀ := by
  have hpow := (Real.hasStrictDerivAt_rpow_const_of_ne (cellProb_pos plan hk hθ₀ j).ne'
    (β - 1)).comp_hasStrictFDerivAt θ₀ (hasStrictFDerivAt_cellProb plan θ₀ j)
  dsimp only [Function.comp_def] at hpow; rw [funext fun θ ↦ scoreWeightMatrix_apply plan β θ r j]
  exact ⟨_, (exists_hasStrictFDerivAt_cellGrad_apply plan θ₀ j r).choose_spec.mul hpow⟩

private lemma eventually_norm_dpdEstimatingVec_add_infoJ_le {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) (β : ℝ) {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ N in atTop, ∀ θ ∈ Metric.ball θ₀ δ,
      ‖dpdEstimatingVec plan β (cellProb plan (θSeq N)) θ +
          (infoJ plan β θ₀).toEuclideanLin (θ - θSeq N)‖ ≤ η * ‖θ - θSeq N‖ := by
  let L_wt r j := (exists_hasStrictFDerivAt_scoreWeightMatrix_apply plan hk β hθ₀ r j).choose
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp <| Filter.eventually_all.mpr fun r ↦
    Filter.eventually_all.mpr fun j ↦ ((exists_hasStrictFDerivAt_scoreWeightMatrix_apply plan hk β
      hθ₀ r j).choose_spec.isLittleO.bound one_pos).mono fun _ hp ↦ by
        simpa only [Real.norm_eq_abs] using hp
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp
    ((hasStrictFDerivAt_dpdEstimatingVec_self plan hk β hθ₀).isLittleO.bound (half_pos hη))
  let δ := min δ₁ δ₂; let C_lip : ℝ := 1 + ∑ r : Fin 2, ∑ j : Fin (L + 1), (‖L_wt r j‖ + 1)
  have hC_pos : 0 < C_lip := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  let Δp (N : ℕ) := WithLp.toLp 2 (fun j ↦ cellProb plan (θSeq N) j - cellProb plan θ₀ j)
  have hΔp_tend : Tendsto (fun N ↦ ‖Δp N‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun θ ↦ WithLp.toLp 2 (cellProb plan θ)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (L + 1) ↦ ℝ)).comp (continuous_cellProb plan)
    have hsub : Tendsto (fun N ↦ Δp N) atTop (𝓝 0) :=
      (sub_self (WithLp.toLp 2 (cellProb plan θ₀))) ▸
        (((hcont.tendsto θ₀).comp hθSeq).sub (tendsto_const_nhds (x := WithLp.toLp 2
          (cellProb plan θ₀)))).congr (fun N ↦ by ext j; rfl)
    simpa only [norm_zero] using hsub.norm
  refine ⟨δ, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hθSeq δ (lt_min hδ₁_pos hδ₂_pos),
    hΔp_tend.eventually (gt_mem_nhds (div_pos (half_pos hη) hC_pos))] with N hN_δ hΔp_lt θ hθ
  have hball {d : ℝ} (hd : δ ≤ d) : (θ, θSeq N) ∈ Metric.ball (θ₀, θ₀) d := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hθ).trans_le hd) (hN_δ.trans_le hd)
  have hmain := hδ₂ (hball (min_le_right _ _)); rw [Set.mem_ofPred_eq] at hmain
  have hlip_sum : (∑ r : Fin 2, ∑ j : Fin (L + 1),
      |scoreWeightMatrix plan β θ r j - scoreWeightMatrix plan β (θSeq N) r j|) ≤
      C_lip * ‖θ - θSeq N‖ := by
    have hterm r j : |scoreWeightMatrix plan β θ r j - scoreWeightMatrix plan β (θSeq N) r j| ≤
        (‖L_wt r j‖ + 1) * ‖θ - θSeq N‖ := by
      have h1 : |scoreWeightMatrix plan β θ r j - scoreWeightMatrix plan β (θSeq N) r j -
          L_wt r j (θ - θSeq N)| ≤ ‖θ - θSeq N‖ := by
        simpa using hδ₁ (hball (min_le_left _ _)) r j
      have h2 : |L_wt r j (θ - θSeq N)| ≤ ‖L_wt r j‖ * ‖θ - θSeq N‖ := by
        simpa only [Real.norm_eq_abs] using (L_wt r j).le_opNorm (θ - θSeq N)
      have h3 := abs_add_le (scoreWeightMatrix plan β θ r j -
        scoreWeightMatrix plan β (θSeq N) r j - L_wt r j (θ - θSeq N)) (L_wt r j (θ - θSeq N))
      rw [sub_add_cancel] at h3; linarith
    have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm r j
    simp_rw [← Finset.sum_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_lip]; linarith) (norm_nonneg _))
  have hrem_norm : ‖(scoreWeightMatrix plan β θ -
      scoreWeightMatrix plan β (θSeq N)).toEuclideanLin (Δp N)‖ ≤ (η / 2) * ‖θ - θSeq N‖ :=
    (norm_toEuclideanLin_le_sum_abs _ _).trans <| (mul_le_mul hlip_sum hΔp_lt.le (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hC_pos.ne'])
  have hlin : (scoreWeightMatrix plan β θ -
      scoreWeightMatrix plan β (θSeq N)).toEuclideanLin (Δp N) =
      (scoreWeightMatrix plan β θ).toEuclideanLin (Δp N) -
        (scoreWeightMatrix plan β (θSeq N)).toEuclideanLin (Δp N) := by
    ext r; simp [Matrix.toEuclideanLin]
  have hdecomp : dpdEstimatingVec plan β (cellProb plan (θSeq N)) θ +
      (infoJ plan β θ₀).toEuclideanLin (θ - θSeq N) =
      (dpdEstimatingVec plan β (cellProb plan θ₀) θ -
        dpdEstimatingVec plan β (cellProb plan θ₀) (θSeq N) -
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(infoJ plan β θ₀))) (θ - θSeq N)) +
      (scoreWeightMatrix plan β θ - scoreWeightMatrix plan β (θSeq N)).toEuclideanLin (Δp N) := by
    have he1 := dpdEstimatingVec_sub_eq_toEuclideanLin plan β (cellProb plan (θSeq N))
      (cellProb plan θ₀) θ
    have he2 := dpdEstimatingVec_sub_eq_toEuclideanLin plan β (cellProb plan (θSeq N))
      (cellProb plan θ₀) (θSeq N)
    rw [dpdEstimatingVec_self_eq_zero, zero_sub] at he2
    have hclm : (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(infoJ plan β θ₀))) (θ - θSeq N) =
        -((infoJ plan β θ₀).toEuclideanLin (θ - θSeq N)) := by
      rw [Matrix.toEuclideanCLM_apply]; ext r; simp [Matrix.toEuclideanLin]
    rw [hlin, ← he1, ← he2, hclm]; abel
  rw [hdecomp]; exact (norm_add_le _ _).trans (by linarith)

private lemma tendstoInDistribution_multinomial_cellSimplex_triangular {k L : ℕ}
    (plan : StepStressPlan k L) (hk : 0 < k) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan hk (hpos N))) (P N)) :
    TendstoInDistribution (fun (N : ℕ) ω ↦
        √(N : ℝ) • (empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N))))
      atTop (id : EuclideanSpace ℝ (Fin (L + 1)) → _) P (multivariateGaussian 0
        (multinomialCovMatrix (fun j ↦ ((cellSimplex plan hk hθ₀).weights j : ℝ)))) :=
  tendstoInDistribution_multinomial_triangular (fun j ↦ by
    simpa only [Function.comp_def, cellSimplex_weights_apply] using
      (((continuous_apply j).comp (continuous_cellProb plan)).tendsto θ₀).comp hθSeq)
    hn_meas hn HasLaw.id

end PrivateHelpers

public section

/-! ### 1. Score Central Limit Theorems (Triangular-Array and Fixed-Parameter) -/

section ScoreAndAsymptotics

variable {k L : ℕ} (plan : StepStressPlan k L) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Triangular-array score central limit theorem**: under $\boldsymbol{\theta}_N \to
\boldsymbol{\theta}_0$ ($\theta_{0,0} > 0$, $k > 0$) and multinomial cell counts
$\boldsymbol{n}_N$, $\sqrt{N}\,\boldsymbol{\Psi}_\beta(\widehat{\boldsymbol{p}}_N,
\boldsymbol{\theta}_N) \xrightarrow{d}
\mathcal{N}(\boldsymbol{0}, \boldsymbol{K}_\beta(\boldsymbol{\theta}_0))$. -/
theorem tendstoInDistribution_dpdEstimatingVec_triangular (hk : 0 < k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan hk (hpos N))) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)} (hZ : HasLaw Z (multivariateGaussian 0 (infoK plan β θ₀))
      P') : TendstoInDistribution (fun (N : ℕ) ω ↦
      √(N : ℝ) • dpdEstimatingVec plan β (empProb N (n N ω)) (θSeq N)) atTop Z P P' := by
  let p₀ := cellSimplex plan hk hθ₀; let A₀ := scoreWeightMatrix plan β θ₀
  let S_mult := multinomialCovMatrix (fun j ↦ (p₀.weights j : ℝ))
  have hA_prob r c ε (hε : 0 < ε) : Tendsto (fun N ↦ (P N).real
      {ω : Ω N | ε ≤ |scoreWeightMatrix plan β (θSeq N) r c - A₀ r c|}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp (((continuous_apply c).continuousAt.comp
      ((continuous_apply r).continuousAt.comp
        (continuousAt_scoreWeightMatrix plan hk β hθ₀))).tendsto.comp hθSeq) ε hε).mono
      fun N hN ↦ by simp [Set.eq_empty_of_forall_notMem
        (s := {ω : Ω N | ε ≤ |scoreWeightMatrix plan β (θSeq N) r c - A₀ r c|})
        fun _ hge ↦ not_le_of_gt (Real.dist_eq _ _ ▸ hN) hge])
  have hslutsky := (tendstoInDistribution_multinomial_cellSimplex_triangular plan hk hθ₀ hpos
    hθSeq hn_meas hn).matrix_toEuclideanLin_of_tendsto_measure_entrywise
      (A := fun N _ ↦ scoreWeightMatrix plan β (θSeq N)) (fun _ ↦ aemeasurable_const) hA_prob
  have hfn_eq : (fun (N : ℕ) ω ↦ (scoreWeightMatrix plan β (θSeq N)).toEuclideanLin
      (√(N : ℝ) • (empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N))))) =
      fun (N : ℕ) ω ↦ √(N : ℝ) • dpdEstimatingVec plan β (empProb N (n N ω)) (θSeq N) := by
    funext N ω
    have hvec : empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N)) =
        WithLp.toLp 2 (fun j ↦ empProb N (n N ω) j - cellProb plan (θSeq N) j) := by
      ext j; simp [empFreqVec_apply, empProb_def]
    rw [map_smul, hvec, ← dpdEstimatingVec_sub_eq_toEuclideanLin, dpdEstimatingVec_self_eq_zero,
      sub_zero]
  have hmap : (multivariateGaussian 0 S_mult).map (fun z ↦ A₀.toEuclideanLin z) =
      multivariateGaussian 0 (infoK plan β θ₀) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin (L + 1))) (multinomialCovMatrix_posSemidef p₀) A₀ 0
    simp only [add_zero, map_zero] at haff
    rwa [show A₀ * S_mult * A₀ᵀ = infoK plan β θ₀ from by
      dsimp only [A₀, scoreWeightMatrix, S_mult, p₀]
      rw [funext (cellSimplex_weights_apply plan hk hθ₀), multinomialCovMatrix_def]
      exact (infoK_eq_conj_multinomialCov plan hk β hθ₀).symm] at haff
  exact (tendstoInDistribution_congr_target_law
    A₀.toEuclideanLin.toContinuousLinearMap.continuous.measurable.aemeasurable hZ.aemeasurable
    (hmap.trans hZ.map_eq.symm)).mp (hfn_eq ▸ hslutsky)

/-- **Fixed-parameter score central limit theorem**. -/
theorem tendstoInDistribution_dpdEstimatingVec (hk : 0 < k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N (cellSimplex plan hk hθ₀))
      (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (infoK plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      √(N : ℝ) • dpdEstimatingVec plan β (empProb N (n N ω)) θ₀) atTop Z P P' :=
  tendstoInDistribution_dpdEstimatingVec_triangular plan hk β hθ₀ (fun _ ↦ hθ₀) tendsto_const_nhds
    (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hZ

/-- **Maximum likelihood score central limit theorem ($\beta = 0$)**: $\sqrt{N}\,
\boldsymbol{\Psi}_0(\widehat{\boldsymbol{p}}_N, \boldsymbol{\theta}_0) \xrightarrow{d}
\mathcal{N}(\boldsymbol{0}, \boldsymbol{I}_F(\boldsymbol{\theta}_0))$. -/
theorem tendstoInDistribution_mleScore (hk : 0 < k) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N (cellSimplex plan hk hθ₀))
      (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo plan θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      √(N : ℝ) • dpdEstimatingVec plan 0 (empProb N (n N ω)) θ₀) atTop Z P P' :=
  tendstoInDistribution_dpdEstimatingVec plan hk 0 hθ₀ hn
    ((infoK_zero_eq_fisherInfo plan θ₀).symm ▸ hZ)

/-! ### 2. Bahadur Linearization and Asymptotic Normality of MDPDE and MLE -/

private lemma tendsto_measureReal_empRemainder_triangular (hk : 0 < k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan hk (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ √(N : ℝ) *
      ‖(scoreWeightMatrix plan β (θ_hat N ω) - scoreWeightMatrix plan β (θSeq N)).toEuclideanLin
        (empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N)))‖}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hevR⟩ := (tendstoInDistribution_multinomial_cellSimplex_triangular plan hk hθ₀
    hpos hθSeq hn_meas hn).exists_eventually_measureReal_norm_ge_lt (half_pos hη)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let dM (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑ r : Fin 2, ∑ j : Fin (L + 1),
    |scoreWeightMatrix plan β θ₁ r j - scoreWeightMatrix plan β θ₂ r j|
  have hdM_cont : ContinuousAt (fun θ ↦ dM θ θ₀) θ₀ := tendsto_finsetSum _ fun r _ ↦
    tendsto_finsetSum _ fun j _ ↦ (((continuous_apply j).continuousAt.comp
      ((continuous_apply r).continuousAt.comp (continuousAt_scoreWeightMatrix plan hk β hθ₀))).sub
        continuousAt_const).abs
  let c_op : ℝ := ε / (4 * R)
  obtain ⟨δ_g, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp hdM_cont c_op (by positivity)
  have hSeq_δ : ∀ᶠ N in atTop, ‖θSeq N - θ₀‖ < δ_g / 2 :=
    (Metric.tendsto_nhds.mp hθSeq (δ_g / 2) (half_pos hδg_pos)).mono fun _ h ↦
      (dist_eq_norm _ θ₀).symm ▸ h
  have hSeq_g : ∀ᶠ N in atTop, dM (θSeq N) θ₀ < c_op :=
    (Metric.tendsto_nhds.mp (hdM_cont.tendsto.comp hθSeq) c_op (by positivity)).mono fun _ h ↦
      (le_abs_self _).trans_lt (by simpa [dM, Real.dist_eq] using h)
  filter_upwards [hevR, hSeq_δ, hSeq_g,
    (hcons (δ_g / 2) (half_pos hδg_pos)).eventually (gt_mem_nhds (half_pos hη))]
    with N hiR hN_δ hN_g hi_cons
  let W := fun ω ↦ √(N : ℝ) • (empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N)))
  have hsub : {ω : Ω N | ε ≤ √(N : ℝ) *
      ‖(scoreWeightMatrix plan β (θ_hat N ω) - scoreWeightMatrix plan β (θSeq N)).toEuclideanLin
        (empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N)))‖} ⊆
      {ω | R ≤ ‖W ω‖} ∪ {ω | δ_g / 2 ≤ ‖θ_hat N ω - θSeq N‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood; obtain ⟨hW_lt, hθ_lt⟩ := hgood
    have hdist_θ : dist (θ_hat N ω) θ₀ < δ_g := by
      rw [dist_eq_norm]
      have htri := norm_add_le (θ_hat N ω - θSeq N) (θSeq N - θ₀)
      rw [sub_add_sub_cancel] at htri; linarith
    have hg_hat : dM (θ_hat N ω) θ₀ < c_op :=
      (le_abs_self _).trans_lt (by simpa [dM, Real.dist_eq] using hδg hdist_θ)
    have hg_diff : dM (θ_hat N ω) (θSeq N) < 2 * c_op := by
      have htri : dM (θ_hat N ω) (θSeq N) ≤ dM (θ_hat N ω) θ₀ + dM (θSeq N) θ₀ := by
        dsimp only [dM]; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ ↦
          abs_sub_comm (scoreWeightMatrix plan β θ₀ r j) (scoreWeightMatrix plan β (θSeq N) r j) ▸
            abs_sub_le _ (scoreWeightMatrix plan β θ₀ r j) _
      linarith
    let M_ω := scoreWeightMatrix plan β (θ_hat N ω) - scoreWeightMatrix plan β (θSeq N)
    have hsmul_eq : √(N : ℝ) * ‖M_ω.toEuclideanLin
        (empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N)))‖ =
        ‖M_ω.toEuclideanLin (W ω)‖ := by
      dsimp only [W]; rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h2c : (2 * c_op) * R = ε / 2 := by dsimp only [c_op]; field_simp [hR_pos.ne']; ring
    have hprod_le := (norm_toEuclideanLin_le_sum_abs M_ω (W ω)).trans
      (mul_le_mul hg_diff.le hW_lt.le (norm_nonneg _) (by positivity))
    exact not_le_of_gt (by linarith : √(N : ℝ) * _ < ε) hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt ((measureReal_mono (μ := P N) hsub).trans (measureReal_union_le _ _))
    (by linarith [hiR, hi_cons])

private lemma tendsto_measureReal_equicont_shifted (hk : 0 < k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan hk (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (P N).real {ω | ε * ((√(N : ℝ))⁻¹ + ‖(θ_hat N ω - θSeq N) - 0‖) ≤
      ‖(dpdEstimatingVec plan β (empProb N (n N ω)) (θSeq N + (θ_hat N ω - θSeq N)) -
          (-(infoJ plan β θ₀).toEuclideanLin (θ_hat N ω - θSeq N))) -
        (dpdEstimatingVec plan β (empProb N (n N ω)) (θSeq N + 0) -
          (-(infoJ plan β θ₀).toEuclideanLin 0))‖}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hev_lin⟩ := eventually_norm_dpdEstimatingVec_add_infoJ_le plan hk β hθ₀ hθSeq
    (half_pos hε)
  have hSeq_δ : ∀ᶠ N in atTop, ‖θSeq N - θ₀‖ < δ / 2 :=
    (Metric.tendsto_nhds.mp hθSeq (δ / 2) (half_pos hδ_pos)).mono fun _ h ↦
      (dist_eq_norm _ θ₀).symm ▸ h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using (hcons (δ / 2) (half_pos hδ_pos)).add
      (tendsto_measureReal_empRemainder_triangular plan hk β hθ₀ hpos hθSeq hn_meas hn hcons
        (half_pos hε)))
  filter_upwards [hev_lin, hSeq_δ, eventually_ge_atTop 1] with N hlin hN_δ hN1
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hgood
  obtain ⟨_, hemp_lt⟩ := hgood
  have hlin_ω := hlin (θ_hat N ω) (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]; have htri := norm_add_le (θ_hat N ω - θSeq N) (θSeq N - θ₀)
    rw [sub_add_sub_cancel] at htri; linarith))
  let p_hat := empProb N (n N ω); let p_N := cellProb plan (θSeq N)
  let v_emp := empFreqVec N (n N ω) - simplexVec (cellSimplex plan hk (hpos N))
  have hdecomp : (dpdEstimatingVec plan β p_hat (θSeq N + (θ_hat N ω - θSeq N)) -
        (-(infoJ plan β θ₀).toEuclideanLin (θ_hat N ω - θSeq N))) -
      (dpdEstimatingVec plan β p_hat (θSeq N + 0) - (-(infoJ plan β θ₀).toEuclideanLin 0)) =
      (dpdEstimatingVec plan β p_N (θ_hat N ω) +
        (infoJ plan β θ₀).toEuclideanLin (θ_hat N ω - θSeq N)) +
      (scoreWeightMatrix plan β (θ_hat N ω) - scoreWeightMatrix plan β (θSeq N)).toEuclideanLin
        v_emp := by
    have hvec_eq : WithLp.toLp 2 (fun j ↦ p_hat j - p_N j) = v_emp := by
      ext j; simp [p_hat, p_N, v_emp, empFreqVec_apply, empProb_def]
    have h1 := (dpdEstimatingVec_sub_eq_toEuclideanLin plan β p_hat p_N (θ_hat N ω)).trans
      (congrArg _ hvec_eq)
    have h2 : dpdEstimatingVec plan β p_hat (θSeq N) =
        (scoreWeightMatrix plan β (θSeq N)).toEuclideanLin v_emp := by
      simpa [dpdEstimatingVec_self_eq_zero, p_N] using
        (dpdEstimatingVec_sub_eq_toEuclideanLin plan β p_hat p_N (θSeq N)).trans
          (congrArg _ hvec_eq)
    have hlin_sub : (scoreWeightMatrix plan β (θ_hat N ω) -
        scoreWeightMatrix plan β (θSeq N)).toEuclideanLin v_emp =
        (scoreWeightMatrix plan β (θ_hat N ω)).toEuclideanLin v_emp -
          (scoreWeightMatrix plan β (θSeq N)).toEuclideanLin v_emp := by
      ext r; simp [Matrix.toEuclideanLin]
    rw [add_sub_cancel, add_zero, map_zero, neg_zero, sub_zero, sub_neg_eq_add, hlin_sub,
      ← h1, ← h2]; abel
  have hemp_div : ‖(scoreWeightMatrix plan β (θ_hat N ω) -
      scoreWeightMatrix plan β (θSeq N)).toEuclideanLin v_emp‖ < (ε / 2) * (√(N : ℝ))⁻¹ := by
    have hmul := mul_lt_mul_of_pos_right hemp_lt (inv_pos.mpr hsqrt_pos)
    rwa [mul_right_comm, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
  rw [sub_zero, hdecomp] at hω; nlinarith [norm_add_le
    (dpdEstimatingVec plan β p_N (θ_hat N ω) +
      (infoJ plan β θ₀).toEuclideanLin (θ_hat N ω - θSeq N))
    ((scoreWeightMatrix plan β (θ_hat N ω) - scoreWeightMatrix plan β (θSeq N)).toEuclideanLin
      v_emp), inv_pos.mpr hsqrt_pos, norm_nonneg (θ_hat N ω - θSeq N)]

/-- **Triangular-array Bahadur linearization of the MDPDE**. -/
theorem tendsto_bahadur_dpdEstimatingVec_triangular (hk : 2 ≤ k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    (hZ_tail : ∀ ε > 0, Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ √(N : ℝ) * ‖dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω)‖})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖√(N : ℝ) • (θ_hat N ω - θSeq N) -
      (infoJ plan β θ₀)⁻¹.toEuclideanLin
        (√(N : ℝ) • dpdEstimatingVec plan β (empProb N (n N ω)) (θSeq N))‖}) atTop (𝓝 0) := by
  let J₀ := infoJ plan β θ₀; let L_V := (-J₀).toEuclideanCLE (by
    simpa [Matrix.det_neg, Fintype.card_fin] using (infoJ_posDef plan hk β hθ₀).det_pos.ne')
  have hbah := ProbabilityTheory.tendsto_bahadur_representation_of_zEstimator
    (r := fun N : ℕ ↦ √(N : ℝ)) (Ψ := fun h ↦ L_V.toContinuousLinearMap h) (V := L_V) (θ₀ := 0)
    (Ψ_est := fun N ω h ↦ dpdEstimatingVec plan β (empProb N (n N ω)) (θSeq N + h))
    (θ_hat := fun N ω ↦ θ_hat N ω - θSeq N)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (map_zero L_V.toContinuousLinearMap) (L_V.toContinuousLinearMap.hasFDerivAt (x := 0))
    (fun c hc ↦ by simpa only [sub_zero] using hcons c hc)
    (fun c hc ↦ (hZ_tail c hc).congr fun N ↦ by
      congr 1; ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, add_sub_cancel, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    (fun c hc ↦ (tendsto_measureReal_equicont_shifted plan (by omega) β hθ₀ hpos hθSeq hn_meas
      hn hcons hc).congr fun N ↦ by congr 1; ext ω; simp [L_V, J₀])
    (by
      have hsc := tendstoInDistribution_dpdEstimatingVec_triangular plan (by omega) β hθ₀ hpos
        hθSeq hn_meas hn (HasLaw.id (μ := multivariateGaussian 0 (infoK plan β θ₀)))
      simpa only [add_zero] using hsc) hε
  refine hbah.congr fun N ↦ ?_; congr 1; ext ω
  have hsymm : ∀ y, L_V.symm y = -(J₀⁻¹.toEuclideanLin y) := fun y ↦ by
    have hinv : (-J₀)⁻¹ = -J₀⁻¹ := Matrix.inv_eq_left_inv (by
      rw [neg_mul_neg, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (infoJ_posDef plan hk β hθ₀).det_pos.ne')])
    ext r; simp [L_V, hinv]
  dsimp only [J₀] at hsymm
  rw [mem_ofPred_eq, mem_ofPred_eq, sub_zero, add_zero, hsymm, ← sub_eq_add_neg]

private lemma tendstoInDistribution_of_tail_triangular (hk : 2 ≤ k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    (hZ_tail : ∀ ε > 0, Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ √(N : ℝ) * ‖dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω)‖})
      atTop (𝓝 0)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θSeq N)) atTop Z P P' := by
  let J₀ := infoJ plan β θ₀; let L_J := Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹
  have hlin_lim := (tendstoInDistribution_dpdEstimatingVec_triangular plan (by omega) β hθ₀ hpos
    hθSeq hn_meas hn (HasLaw.id (μ := multivariateGaussian 0 (infoK plan β θ₀)))).continuous_comp
    (g := fun z ↦ J₀⁻¹.toEuclideanLin z) L_J.continuous
  have hsymm : (J₀⁻¹).transpose = J₀⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (infoJ_posDef plan hk β hθ₀).inv.isHermitian.eq
  have hmap : (multivariateGaussian 0 (infoK plan β θ₀)).map (fun z ↦ J₀⁻¹.toEuclideanLin z) =
      multivariateGaussian 0 (asympCov plan β θ₀) := by
    simpa only [add_zero, map_zero, hsymm, asympCov_def] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (infoK_posDef plan hk β hθ₀).posSemidef J₀⁻¹ 0
  have hU := tendstoInDistribution_of_tendsto_measure_dist_ge hlin_lim
    (fun N ↦ (measurable_const_smul (√(N : ℝ))).comp_aemeasurable
      ((hθ_meas N).sub_const (θSeq N))) fun ε hε ↦ by
      simpa only [dist_eq_norm, Function.comp_apply] using
        tendsto_bahadur_dpdEstimatingVec_triangular plan hk β hθ₀ hpos hθSeq hn_meas hn hcons
          hZ_tail hε
  exact (tendstoInDistribution_congr_target_law L_J.continuous.measurable.aemeasurable
    hZ.aemeasurable (hmap.trans hZ.map_eq.symm)).mp hU

/-- **Triangular-array asymptotic normality of consistent approximate $Z$-estimators**. -/
theorem tendstoInDistribution_zEstimator_triangular (hk : 2 ≤ k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    (hZ_est : IsApproxZEstimatorAtRate atTop P (fun N : ℕ ↦ √(N : ℝ))
      (fun N ω θ ↦ dpdEstimatingVec plan β (empProb N (n N ω)) θ) θ_hat)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θSeq N)) atTop Z P P' :=
  tendstoInDistribution_of_tail_triangular plan hk β hθ₀ hpos hθSeq hn_meas hn hθ_meas hcons
    (fun _ hε ↦ hZ_est.tendsto_measureReal hε) hZ

/-- **Fixed-parameter asymptotic normality of consistent approximate $Z$-estimators**. -/
theorem tendstoInDistribution_zEstimator (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn : ∀ N, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) hθ₀)) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hZ_est : IsApproxZEstimatorAtRate atTop P (fun N : ℕ ↦ √(N : ℝ))
      (fun N ω θ ↦ dpdEstimatingVec plan β (empProb N (n N ω)) θ) θ_hat)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P' :=
  tendstoInDistribution_zEstimator_triangular plan hk β hθ₀ (fun _ ↦ hθ₀) tendsto_const_nhds
    (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hθ_meas hcons hZ_est hZ

/-- **Triangular-array asymptotic normality of estimating-equation roots**. -/
theorem tendstoInDistribution_of_dpdEstimatingVec_eq_zero_triangular (hk : 2 ≤ k) (β : ℝ)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    (hzero : Tendsto (fun N ↦ (P N).real
      {ω | dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω) ≠ 0}) atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θSeq N)) atTop Z P P' :=
  tendstoInDistribution_of_tail_triangular plan hk β hθ₀ hpos hθSeq hn_meas hn hθ_meas hcons
    (fun _ hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono
      (s₂ := {ω | dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω) ≠ 0}) fun ω hω heq ↦
        not_le_of_gt hε (by simpa [heq] using hω)) hzero) hZ

/-- **Fixed-parameter asymptotic normality of estimating-equation roots**. -/
theorem tendstoInDistribution_of_dpdEstimatingVec_eq_zero (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) hθ₀)) (P N)) {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hzero : Tendsto (fun N ↦ (P N).real
      {ω | dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω) ≠ 0}) atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P' :=
  tendstoInDistribution_of_dpdEstimatingVec_eq_zero_triangular plan hk β hθ₀ (fun _ ↦ hθ₀)
    tendsto_const_nhds (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hθ_meas hcons
    hzero hZ

/-- **Triangular-array asymptotic normality of consistent local minimizers of the DPD loss**. -/
theorem tendstoInDistribution_localMin_dpdLoss_triangular (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0))
    (hmin : Tendsto (fun N ↦ (P N).real {ω | ¬ IsLocalMin
      (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) (θ_hat N ω)}) atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θSeq N)) atTop Z P P' := by
  have hzero : Tendsto (fun N ↦ (P N).real
      {ω | dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω) ≠ 0}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using (hcons (θ₀ 0 / 4) (by positivity)).add hmin)
    filter_upwards [(((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto θ₀).comp
      hθSeq).eventually (lt_mem_nhds (half_lt_self hθ₀))] with N hSeq_pos
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hgood
    have hcoord : |θ_hat N ω 0 - θSeq N 0| ≤ ‖θ_hat N ω - θSeq N‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (θ_hat N ω - θSeq N) 0
    have hpos0 : θ₀ 0 / 2 < θSeq N 0 := hSeq_pos
    exact hω (mdpde_estimating_equations plan (by omega) hβ (empProb N (n N ω))
      (by linarith [(abs_le.mp hcoord).1]) hgood.2)
  exact tendstoInDistribution_of_dpdEstimatingVec_eq_zero_triangular plan hk β hθ₀ hpos hθSeq
    hn_meas hn hθ_meas hcons hzero hZ

/-- **Fixed-parameter asymptotic normality of consistent local minimizers of the DPD loss**. -/
theorem tendstoInDistribution_localMin_dpdLoss (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) hθ₀)) (P N)) {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hmin : Tendsto (fun N ↦ (P N).real {ω | ¬ IsLocalMin
      (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) (θ_hat N ω)}) atTop (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P' :=
  tendstoInDistribution_localMin_dpdLoss_triangular plan hk hβ hθ₀ (fun _ ↦ hθ₀)
    tendsto_const_nhds (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hθ_meas hcons
    hmin hZ

/-- **Maximum likelihood asymptotic normality ($Z$-estimator form, $\beta = 0$)**:
$\sqrt{N}(\widehat{\boldsymbol{\theta}}_N^0 - \boldsymbol{\theta}_0) \xrightarrow{d}
\mathcal{N}(\boldsymbol{0}, \boldsymbol{I}_F(\boldsymbol{\theta}_0)^{-1})$. -/
theorem tendstoInDistribution_mle_zEstimator (hk : 2 ≤ k) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn : ∀ N, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) hθ₀)) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hZ_est : IsApproxZEstimatorAtRate atTop P (fun N : ℕ ↦ √(N : ℝ))
      (fun N ω θ ↦ dpdEstimatingVec plan 0 (empProb N (n N ω)) θ) θ_hat)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo plan θ₀)⁻¹) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P' :=
  tendstoInDistribution_zEstimator plan hk 0 hθ₀ hn hθ_meas hcons hZ_est
    ((asympCov_zero_eq_inv_fisherInfo plan hk hθ₀).symm ▸ hZ)

/-- **Maximum likelihood asymptotic normality (local KL-minimizer form, $\beta = 0$)**:
$\sqrt{N}(\widehat{\boldsymbol{\theta}}_N^0 - \boldsymbol{\theta}_0) \xrightarrow{d}
\mathcal{N}(\boldsymbol{0}, \boldsymbol{I}_F(\boldsymbol{\theta}_0)^{-1})$. -/
theorem tendstoInDistribution_mle_localMin (hk : 2 ≤ k) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn : ∀ N, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) hθ₀)) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    (hcons : ∀ ε > 0, Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0))
    (hmin : Tendsto (fun N ↦ (P N).real {ω | ¬ IsLocalMin
      (fun θ' ↦ InformationTheory.discreteKLDiv (empProb N (n N ω)) (cellProb plan θ'))
      (θ_hat N ω)}) atTop (𝓝 0)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo plan θ₀)⁻¹) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P' :=
  tendstoInDistribution_localMin_dpdLoss plan hk le_rfl hθ₀ hn hθ_meas hcons
    (by simpa only [dpdLoss_zero] using hmin)
    ((asympCov_zero_eq_inv_fisherInfo plan hk hθ₀).symm ▸ hZ)

end ScoreAndAsymptotics

/-! ### 3. Compact-Domain Global MDPDE, Automatic Consistency, and Unconditional Normality -/

section CompactMdpdeDefs

variable {k L : ℕ} (plan : StepStressPlan k L)

/-- Continuity of $\boldsymbol{\theta} \mapsto
d_\beta(\boldsymbol{p}, \boldsymbol{\pi}(\boldsymbol{\theta}))$ on $S$. -/
theorem continuousOn_dpdLoss_cellProb {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ⊆ {θ | 0 < θ 0}) {β : ℝ} (hβ : 0 ≤ β) (p : Fin (L + 1) → ℝ) :
    ContinuousOn (fun θ ↦ dpdLoss β p (cellProb plan θ)) S := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hconst θ : cellProb plan θ = cellProb plan 0 := by
      ext j; exact Fin.lastCases (by simp [cellProb_last, cumExpCdf_def, cumHazard_def])
        (fun m ↦ by simp [cellProb_castSucc, cumExpCdf_def, cumHazard_def]) j
    exact (funext fun θ ↦ congrArg (dpdLoss β p) (hconst θ)) ▸ continuousOn_const
  · cases hβ.eq_or_lt <;> exact fun θ hθ ↦
      (hasFDerivAt_dpdLoss_cellProb plan hk _ p (hS hθ)).continuousAt.continuousWithinAt

/-- Existence of a global minimizer of `dpdLoss β p (cellProb plan ·)` on compact $K$. -/
theorem exists_isMinOn_dpdLoss_compact {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_nonempty : K.Nonempty) (hK_pos : K ⊆ {θ | 0 < θ 0}) (β : ℝ)
    (hβ : 0 ≤ β) (p : Fin (L + 1) → ℝ) :
    ∃ θ ∈ K, IsMinOn (fun θ' ↦ dpdLoss β p (cellProb plan θ')) K θ :=
  hK_comp.exists_isMinOn hK_nonempty (continuousOn_dpdLoss_cellProb plan hK_pos hβ p)

/-- **Compact-domain global MDPDE**: measurable global minimizer of `dpdLoss` on $K$. -/
noncomputable def compactMdpde {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    (hK_nonempty : K.Nonempty) (hK_pos : K ⊆ {θ | 0 < θ 0}) (β : ℝ) (hβ : 0 ≤ β) (N : ℕ)
    (n : Fin (L + 1) → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (exists_isMinOn_dpdLoss_compact plan hK_comp hK_nonempty hK_pos β hβ (empProb N n)).choose

/-- `compactMdpde` always lies in $K$. -/
theorem compactMdpde_mem {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    (hK_nonempty : K.Nonempty) (hK_pos : K ⊆ {θ | 0 < θ 0}) (β : ℝ) (hβ : 0 ≤ β) (N : ℕ)
    (n : Fin (L + 1) → ℕ) : compactMdpde plan hK_comp hK_nonempty hK_pos β hβ N n ∈ K :=
  (exists_isMinOn_dpdLoss_compact plan hK_comp hK_nonempty hK_pos
    β hβ (empProb N n)).choose_spec.1

/-- `compactMdpde` globally minimizes `dpdLoss β (empProb N n) (cellProb plan ·)` on $K$. -/
theorem isMinOn_compactMdpde {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    (hK_nonempty : K.Nonempty) (hK_pos : K ⊆ {θ | 0 < θ 0}) (β : ℝ) (hβ : 0 ≤ β) (N : ℕ)
    (n : Fin (L + 1) → ℕ) : IsMinOn (fun θ' ↦ dpdLoss β (empProb N n) (cellProb plan θ')) K
      (compactMdpde plan hK_comp hK_nonempty hK_pos β hβ N n) :=
  (exists_isMinOn_dpdLoss_compact plan hK_comp hK_nonempty hK_pos
    β hβ (empProb N n)).choose_spec.2

/-- `compactMdpde` is Borel measurable as a function of the discrete count vector `n`. -/
theorem measurable_compactMdpde {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    (hK_nonempty : K.Nonempty) (hK_pos : K ⊆ {θ | 0 < θ 0}) (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) :
    Measurable (compactMdpde plan hK_comp hK_nonempty hK_pos β hβ N) := .of_discrete

end CompactMdpdeDefs

private lemma exists_uniform_dpdLoss_discrepancy_compact {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    (hK_nonempty : K.Nonempty) (hK_pos : K ⊆ {θ | 0 < θ 0}) {β : ℝ} (hβ : 0 ≤ β)
    {p₀ : Fin (L + 1) → ℝ} (hp₀ : ∀ j, 0 ≤ p₀ j) :
    ∃ Φ : (Fin (L + 1) → ℝ) → ℝ, Continuous Φ ∧ Φ p₀ = 0 ∧
      ∀ (p : Fin (L + 1) → ℝ), (∀ j, 0 ≤ p j) → ∀ θ ∈ K,
        |dpdLoss β p (cellProb plan θ) - dpdLoss β p₀ (cellProb plan θ)| ≤ Φ p := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · obtain ⟨θ_m, _, hmax⟩ := hK_comp.exists_isMaxOn hK_nonempty (show ContinuousOn
      (fun θ ↦ ∑ j : Fin (L + 1), |Real.log (cellProb plan θ j)|) K from fun θ hθ ↦
        tendsto_finsetSum _ fun j _ ↦ ((((continuous_apply j).continuousAt.comp
          (continuous_cellProb plan).continuousAt).log
            (cellProb_pos plan hk (hK_pos hθ) j).ne').abs).continuousWithinAt)
    let C_log := ∑ j : Fin (L + 1), |Real.log (cellProb plan θ_m j)|
    refine ⟨fun p ↦ (∑ j : Fin (L + 1), |p j * Real.log (p j) - p₀ j * Real.log (p₀ j)|) +
      C_log * ∑ j : Fin (L + 1), |p j - p₀ j|, by fun_prop, by simp, fun p _ θ hθ ↦ ?_⟩
    have hkl r : dpdLoss 0 r (cellProb plan θ) =
        ∑ j : Fin (L + 1), (r j * Real.log (r j) - r j * Real.log (cellProb plan θ j)) := by
      rw [dpdLoss_zero, InformationTheory.discreteKLDiv_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hrj : r j = 0 <;> [simp [hrj];
          (rw [Real.log_div hrj (cellProb_pos plan hk (hK_pos hθ) j).ne']; ring)]
    have hsplit : dpdLoss 0 p (cellProb plan θ) - dpdLoss 0 p₀ (cellProb plan θ) =
        (∑ j : Fin (L + 1), (p j * Real.log (p j) - p₀ j * Real.log (p₀ j))) -
          ∑ j : Fin (L + 1), (p j - p₀ j) * Real.log (cellProb plan θ j) := by
      rw [hkl p, hkl p₀, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine hsplit ▸ (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
    rw [Finset.mul_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      by rw [abs_mul, mul_comm C_log]; exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (hmax hθ)) (abs_nonneg _))
  · refine ⟨fun p ↦ (1 + 1 / β) * (∑ j : Fin (L + 1), |p j - p₀ j|) +
        (1 / β) * ∑ j : Fin (L + 1), |(|p j| ^ (1 + β) - p₀ j ^ (1 + β))|,
      (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).sub continuous_const).abs)).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          (((continuous_apply j).abs.rpow_const fun _ ↦ Or.inr (by linarith)).sub
            continuous_const).abs)), by simp [fun j ↦ abs_of_nonneg (hp₀ j)], fun p hp θ hθ ↦ ?_⟩
    have hsplit : dpdLoss β p (cellProb plan θ) - dpdLoss β p₀ (cellProb plan θ) =
        (-(1 + 1 / β) * ∑ j : Fin (L + 1), (p j - p₀ j) * cellProb plan θ j ^ β) +
          (1 / β) * ∑ j : Fin (L + 1), (|p j| ^ (1 + β) - p₀ j ^ (1 + β)) := by
      rw [dpdLoss_of_ne_zero hβ_pos.ne', dpdLoss_of_ne_zero hβ_pos.ne', ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hp j)]; ring
    refine hsplit ▸ (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
      have hq := cellProb_pos plan hk (hK_pos hθ) j
      have hq1 := sum_cellProb plan θ ▸ Finset.single_le_sum
        (fun i _ ↦ (cellProb_pos plan hk (hK_pos hθ) i).le) (Finset.mem_univ j)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hq β)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one hq.le hq1 hβ_pos.le)
    · rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

section CompactConsistencyAndNormality

variable {k L : ℕ} (plan : StepStressPlan k L) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Automatic consistency to $\boldsymbol{\theta}_0$ of compact-domain DPD minimizers**. -/
theorem tendsto_measureReal_norm_sub_limit_of_isMinOn_dpdLoss_triangular
    (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_pos : K ⊆ {θ | 0 < θ 0})
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀_mem : θ₀ ∈ K) (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ N ω, θ_hat N ω ∈ K)
    (hmin : ∀ N ω, IsMinOn (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) K
      (θ_hat N ω)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) := by
  obtain ⟨hk_pos, hθ₀⟩ : 0 < k ∧ 0 < θ₀ 0 := ⟨by omega, hK_pos hθ₀_mem⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let p₀ := cellProb plan θ₀; let x₀ : K := ⟨θ₀, hθ₀_mem⟩
  have hp₀_pos := cellProb_pos plan hk_pos hθ₀
  have hloss0 : dpdLoss β p₀ p₀ = 0 := (dpdLoss_eq_zero_iff hβ (fun j ↦ (hp₀_pos j).le) hp₀_pos
    (sum_cellProb plan θ₀) (sum_cellProb plan θ₀)).mpr rfl
  obtain ⟨δ, hδ_pos, hδ⟩ := (isWellSeparatedMaximizer_of_compact (θ₀ := x₀)
    ((continuousOn_dpdLoss_cellProb plan hK_pos hβ p₀).comp_continuous
      continuous_subtype_val fun x ↦ x.2).neg.upperSemicontinuous fun x hx ↦ by
      change -dpdLoss β p₀ (cellProb plan x.1) < -dpdLoss β p₀ (cellProb plan x₀.1)
      rw [show -dpdLoss β p₀ (cellProb plan x₀.1) = 0 from neg_eq_zero.mpr hloss0]
      exact neg_lt_zero.mpr (lt_of_le_of_ne (dpdLoss_nonneg hβ (fun j ↦ (hp₀_pos j).le)
        (cellProb_pos plan hk_pos (hK_pos x.2)) (sum_cellProb plan θ₀) (sum_cellProb plan x.1))
        fun h0 ↦ hx <| Subtype.ext <| (cellProb_injective plan hk hθ₀ (hK_pos x.2)
          ((dpdLoss_eq_zero_iff hβ (fun j ↦ (hp₀_pos j).le)
            (cellProb_pos plan hk_pos (hK_pos x.2)) (sum_cellProb plan θ₀)
            (sum_cellProb plan x.1)).mp h0.symm)).symm)) ε hε
  obtain ⟨Φ, hΦ_cont, hΦ_zero, hΦ_bound⟩ := exists_uniform_dpdLoss_discrepancy_compact plan hk_pos
    hK_comp ⟨θ₀, hθ₀_mem⟩ hK_pos hβ (fun j ↦ (hp₀_pos j).le)
  let s₀ := cellSimplex plan hk_pos hθ₀
  obtain ⟨r_p, hrp_pos, hrp⟩ := Metric.continuousAt_iff.mp ((hΦ_cont.comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin (L + 1) ↦ ℝ))).continuousAt (x := simplexVec s₀))
    (δ / 2) (half_pos hδ_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_norm_empFreqVec_sub_limit_ge (fun j ↦ by
      simpa only [Function.comp_def, s₀, cellSimplex_weights_apply] using
        (((continuous_apply j).comp (continuous_cellProb plan)).tendsto θ₀).comp hθSeq)
      hn_meas hn hrp_pos)
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt_r
  have hΦ_lt : Φ (empProb N (n N ω)) < δ / 2 := by
    have hd := hrp (by rwa [dist_eq_norm] : dist (empFreqVec N (n N ω)) (simplexVec s₀) < r_p)
    have hemp_vec : (empFreqVec N (n N ω)).ofLp = empProb N (n N ω) := by
      ext j; simp [empFreqVec_apply, empProb_def]
    have hs₀_vec : (simplexVec s₀).ofLp = p₀ := by ext j; simp [s₀, p₀]
    rw [Function.comp_apply, Function.comp_apply, hemp_vec, hs₀_vec, hΦ_zero, Real.dist_eq,
      sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hgap : δ ≤ dpdLoss β p₀ (cellProb plan (θ_hat N ω)) := by
    have hgap' : -dpdLoss β p₀ (cellProb plan (θ_hat N ω)) ≤ -dpdLoss β p₀ p₀ - δ :=
      hδ ⟨θ_hat N ω, hmem N ω⟩ (by simpa [Subtype.dist_eq, dist_eq_norm, x₀] using hω)
    rw [hloss0] at hgap'; linarith
  have hb_hat := (abs_le.mp (hΦ_bound (empProb N (n N ω)) (empProb_nonneg N (n N ω))
    (θ_hat N ω) (hmem N ω))).1
  have hb_0 := (abs_le.mp (hΦ_bound (empProb N (n N ω)) (empProb_nonneg N (n N ω))
    θ₀ hθ₀_mem)).2
  dsimp only [p₀] at hb_0 hloss0
  linarith [show dpdLoss β (empProb N (n N ω)) (cellProb plan (θ_hat N ω)) ≤
    dpdLoss β (empProb N (n N ω)) p₀ from hmin N ω hθ₀_mem]

/-- **Automatic triangular-array consistency to $\boldsymbol{\theta}_N$** on compact $K$. -/
theorem tendsto_measureReal_norm_sub_seq_of_isMinOn_dpdLoss_triangular
    (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_pos : K ⊆ {θ | 0 < θ 0})
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀_mem : θ₀ ∈ K) (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ N ω, θ_hat N ω ∈ K)
    (hmin : ∀ N ω, IsMinOn (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) K
      (θ_hat N ω)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ ‖θ_hat N ω - θSeq N‖}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_norm_sub_limit_of_isMinOn_dpdLoss_triangular plan hk hβ hK_comp hK_pos
      hθ₀_mem hpos hθSeq hn_meas hn hmem hmin (half_pos hε))
  filter_upwards [Metric.tendsto_nhds.mp hθSeq (ε / 2) (half_pos hε)] with N hN
  rw [dist_eq_norm] at hN; refine measureReal_mono fun ω (hω : ε ≤ ‖θ_hat N ω - θSeq N‖) ↦ ?_
  have htri := norm_sub_le (θ_hat N ω - θ₀) (θSeq N - θ₀)
  rw [sub_sub_sub_cancel_right] at htri; change ε / 2 ≤ ‖θ_hat N ω - θ₀‖; linarith

/-- **Interior-localization and exact root property of compact-domain DPD minimizers**. -/
theorem tendsto_measureReal_dpdEstimatingVec_ne_zero_of_isMinOn_dpdLoss_triangular
    (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_pos : K ⊆ {θ | 0 < θ 0})
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀_int : θ₀ ∈ interior K) (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} (hmem : ∀ N ω, θ_hat N ω ∈ K)
    (hmin : ∀ N ω, IsMinOn (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) K
      (θ_hat N ω)) :
    Tendsto (fun N ↦ (P N).real {ω | θ_hat N ω ∉ interior K}) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ (P N).real
      {ω | dpdEstimatingVec plan β (empProb N (n N ω)) (θ_hat N ω) ≠ 0}) atTop (𝓝 0) := by
  obtain ⟨r_int, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_int
  have hint : Tendsto (fun N ↦ (P N).real {ω | θ_hat N ω ∉ interior K}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hnot ↦ by
      simp only [Set.mem_ofPred_eq] at hnot ⊢
      exact not_lt.mp fun hlt ↦ hnot (hr_sub (by rwa [Metric.mem_ball, dist_eq_norm])))
      (tendsto_measureReal_norm_sub_limit_of_isMinOn_dpdLoss_triangular plan hk hβ hK_comp hK_pos
        (interior_subset hθ₀_int) hpos hθSeq hn_meas hn hmem hmin hr_pos)
  exact ⟨hint, squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono
    (s₂ := {ω | θ_hat N ω ∉ interior K}) fun ω hne hin ↦ hne (mdpde_estimating_equations plan
      (by omega) hβ (empProb N (n N ω)) (hK_pos (hmem N ω)) ((hmin N ω).isLocalMin
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hin) interior_subset)))) hint⟩

/-- **Unconditional triangular-array asymptotic normality of global DPD minimizers on compact
$K$** ($k \ge 2$, $\beta \ge 0$, $\boldsymbol{\theta}_0 \in \mathrm{int}(K)$). -/
theorem tendstoInDistribution_of_isMinOn_dpdLoss_triangular (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_pos : K ⊆ {θ | 0 < θ 0})
    {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀_int : θ₀ ∈ interior K) (hpos : ∀ N, 0 < θSeq N 0) (hθSeq : Tendsto θSeq atTop (𝓝 θ₀))
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)} (hn_meas : ∀ N, AEMeasurable (n N) (P N))
    (hn : ∀ᶠ N in atTop, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hpos N))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) (hmem : ∀ N ω, θ_hat N ω ∈ K)
    (hmin : ∀ N ω, IsMinOn (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) K
      (θ_hat N ω)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θSeq N)) atTop Z P P' :=
  tendstoInDistribution_of_dpdEstimatingVec_eq_zero_triangular plan hk β
    (hK_pos (interior_subset hθ₀_int)) hpos hθSeq hn_meas hn hθ_meas
    (fun _ ↦ tendsto_measureReal_norm_sub_seq_of_isMinOn_dpdLoss_triangular plan hk hβ hK_comp
      hK_pos (interior_subset hθ₀_int) hpos hθSeq hn_meas hn hmem hmin)
    (tendsto_measureReal_dpdEstimatingVec_ne_zero_of_isMinOn_dpdLoss_triangular plan hk hβ hK_comp
      hK_pos hθ₀_int hpos hθSeq hn_meas hn hmem hmin).2 hZ

/-- **Fixed-parameter asymptotic normality of global DPD minimizers on compact $K$**. -/
theorem tendstoInDistribution_of_isMinOn_dpdLoss (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_pos : K ⊆ {θ | 0 < θ 0})
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀_int : θ₀ ∈ interior K)
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hK_pos (interior_subset hθ₀_int)))) (P N))
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) (hmem : ∀ N ω, θ_hat N ω ∈ K)
    (hmin : ∀ N ω, IsMinOn (fun θ' ↦ dpdLoss β (empProb N (n N ω)) (cellProb plan θ')) K
      (θ_hat N ω)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P' :=
  tendstoInDistribution_of_isMinOn_dpdLoss_triangular plan hk hβ hK_comp hK_pos hθ₀_int
    (fun _ ↦ hK_pos (interior_subset hθ₀_int)) tendsto_const_nhds
    (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hθ_meas hmem hmin hZ

/-- **Unconditional triangular-array asymptotic normality of `compactMdpde`**. -/
theorem tendstoInDistribution_compactMdpde_triangular (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_nonempty : K.Nonempty)
    (hK_pos : K ⊆ {θ | 0 < θ 0}) {θSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀_int : θ₀ ∈ interior K) (hpos : ∀ N, 0 < θSeq N 0)
    (hθSeq : Tendsto θSeq atTop (𝓝 θ₀)) {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn_meas : ∀ N, AEMeasurable (n N) (P N)) (hn : ∀ᶠ N in atTop, HasLaw (n N)
      (TauCeti.Probability.multinomialMeasure N (cellSimplex plan (by omega) (hpos N))) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (compactMdpde plan hK_comp hK_nonempty
      hK_pos β hβ N (n N ω) - θSeq N)) atTop Z P P' :=
  tendstoInDistribution_of_isMinOn_dpdLoss_triangular plan hk hβ hK_comp hK_pos hθ₀_int hpos hθSeq
    hn_meas hn (fun N ↦ (measurable_compactMdpde plan _ _ _ _ _ N).comp_aemeasurable
      (hn_meas N)) (fun N ω ↦ compactMdpde_mem plan _ _ _ _ _ N (n N ω))
    (fun N ω ↦ isMinOn_compactMdpde plan _ _ _ _ _ N (n N ω)) hZ

/-- **Unconditional fixed-parameter asymptotic normality of `compactMdpde`**. -/
theorem tendstoInDistribution_compactMdpde (hk : 2 ≤ k) {β : ℝ} (hβ : 0 ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_nonempty : K.Nonempty)
    (hK_pos : K ⊆ {θ | 0 < θ 0}) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀_int : θ₀ ∈ interior K)
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hK_pos (interior_subset hθ₀_int)))) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) •
      (compactMdpde plan hK_comp hK_nonempty hK_pos β hβ N (n N ω) - θ₀)) atTop Z P P' :=
  tendstoInDistribution_compactMdpde_triangular plan hk hβ hK_comp hK_nonempty hK_pos hθ₀_int
    (fun _ ↦ hK_pos (interior_subset hθ₀_int)) tendsto_const_nhds
    (fun N ↦ (hn N).aemeasurable) (Eventually.of_forall hn) hZ

/-- **Unconditional asymptotic normality of compact-domain MLE (`compactMdpde`, $\beta = 0$)**. -/
theorem tendstoInDistribution_compactMle (hk : 2 ≤ k)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_nonempty : K.Nonempty)
    (hK_pos : K ⊆ {θ | 0 < θ 0}) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀_int : θ₀ ∈ interior K)
    {n : (N : ℕ) → Ω N → (Fin (L + 1) → ℕ)}
    (hn : ∀ N, HasLaw (n N) (TauCeti.Probability.multinomialMeasure N
      (cellSimplex plan (by omega) (hK_pos (interior_subset hθ₀_int)))) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfo plan θ₀)⁻¹) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) •
      (compactMdpde plan hK_comp hK_nonempty hK_pos 0 le_rfl N (n N ω) - θ₀)) atTop Z P P' :=
  tendstoInDistribution_compactMdpde plan hk le_rfl hK_comp hK_nonempty hK_pos hθ₀_int hn
    ((asympCov_zero_eq_inv_fisherInfo plan hk (hK_pos (interior_subset hθ₀_int))).symm ▸ hZ)

end CompactConsistencyAndNormality

/-! ### 4. Finite-Sample Boundary Non-Existence on the Non-Compact Full Parameter Space -/

/-- If $N \ge 1$ and all units fail before the first inspection (`Pi.single 0 N`), `dpdLoss` is
strictly positive at every interior parameter $\theta_0 > 0$. -/
theorem dpdLoss_empProb_single_zero_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    0 < dpdLoss β (empProb N (Pi.single (0 : Fin (L + 1)) N)) (cellProb plan θ) := by
  let k0 : Fin (L + 1) → ℕ := Pi.single 0 N
  have hsum_p : ∑ j : Fin (L + 1), empProb N k0 j = 1 := sum_empProb (by omega) (by simp [k0])
  have hL : 0 < L := plan.pos_inspect_of_pos hk
  have hne : empProb N k0 ≠ cellProb plan θ := fun heq ↦ by
    have hlast_ne : Fin.last L ≠ (0 : Fin (L + 1)) := fun h0 ↦ by
      have hv := congrArg Fin.val h0; simp only [Fin.val_last, Fin.val_zero] at hv; omega
    linarith [cellProb_pos plan hk hθ (Fin.last L), congrFun heq (Fin.last L),
      show empProb N k0 (Fin.last L) = 0 by simp [k0, empProb_def, Pi.single_eq_of_ne hlast_ne]]
  exact lt_of_le_of_ne (dpdLoss_nonneg hβ (empProb_nonneg N k0) (cellProb_pos plan hk hθ) hsum_p
    (sum_cellProb plan θ)) fun h0 ↦ hne <| (dpdLoss_eq_zero_iff hβ (empProb_nonneg N k0)
      (cellProb_pos plan hk hθ) hsum_p (sum_cellProb plan θ)).mp h0.symm

/-- When all $N \ge 1$ devices fail before the first inspection (`Pi.single 0 N`), the infimum of
`dpdLoss` over $\{\boldsymbol{\theta} \mid \theta_0 > 0\}$ equals $0$. -/
theorem iInf_dpdLoss_empProb_single_zero_eq_zero {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (⨅ θ : {θ : EuclideanSpace ℝ (Fin 2) // 0 < θ 0},
      dpdLoss β (empProb N (Pi.single (0 : Fin (L + 1)) N)) (cellProb plan θ.1)) = 0 := by
  let k0 : Fin (L + 1) → ℕ := Pi.single 0 N
  have hsum_p : ∑ j : Fin (L + 1), empProb N k0 j = 1 := sum_empProb (by omega) (by simp [k0])
  let θ_seq : ℕ → {θ : EuclideanSpace ℝ (Fin 2) // 0 < θ 0} :=
    fun m ↦ ⟨WithLp.toLp 2 ![(m : ℝ) + 1, 0], by
      simp only [Fin.isValue, Matrix.cons_val_zero]
      positivity⟩
  let j₀ : Fin L := ⟨0, plan.pos_inspect_of_pos hk⟩
  have hexp0 : 0 < stageExposure plan ⟨0, hk⟩ (plan.inspect j₀.succ) := by
    rw [stageExposure_def, show (⟨0, hk⟩ : Fin k).castSucc = 0 from rfl, plan.stressChange_zero]
    split_ifs <;> exact lt_max_of_lt_right (sub_pos.mpr (by first
      | exact plan.inspect_succ_pos j₀
      | exact lt_min (plan.inspect_succ_pos j₀) (plan.stressChange_succ_pos ⟨0, hk⟩)))
  have hhaz : Tendsto (fun m ↦ cumHazard plan (θ_seq m).1 (plan.inspect j₀.succ)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by
      rw [cumHazard_def]; simpa [θ_seq, stageRate_def] using Finset.single_le_sum (fun i _ ↦
        mul_nonneg (stageExposure_nonneg plan i _) (stageRate_pos plan (θ_seq m).2 i).le)
        (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
        hexp0)
  have hemp0 : empProb N k0 0 = 1 := by
    rw [empProb_def]; simp [k0, div_self (Nat.cast_ne_zero (R := ℝ).mpr (by omega : N ≠ 0))]
  have hlim0 : Tendsto (fun m : ℕ ↦ cellProb plan (θ_seq m).1 0) atTop (𝓝 1) := by
    have hp0 (m : ℕ) : cellProb plan (θ_seq m).1 0 =
        1 - Real.exp (-cumHazard plan (θ_seq m).1 (plan.inspect j₀.succ)) := by
      rw [show (0 : Fin (L + 1)) = j₀.castSucc from rfl, cellProb_castSucc,
        show j₀.castSucc = (0 : Fin (L + 1)) from rfl, plan.inspect_zero, cumExpCdf_zero,
        sub_zero, cumExpCdf_def]
    simpa only [hp0, Function.comp_def, sub_zero] using (tendsto_const_nhds (x := 1)).sub
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhaz))
  have hprob_lim (j : Fin (L + 1)) : Tendsto (fun m ↦ cellProb plan (θ_seq m).1 j) atTop
      (𝓝 (empProb N k0 j)) := by
    by_cases hj : j = 0
    · subst hj; rwa [hemp0]
    · rw [show empProb N k0 j = 0 by simp [k0, empProb_def, Pi.single_eq_of_ne hj]]
      refine squeeze_zero (fun m ↦ (cellProb_pos plan hk (θ_seq m).2 j).le) (fun m ↦ ?_)
        (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim0)
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, j} : Finset _))
        fun i _ _ ↦ (cellProb_pos plan hk (θ_seq m).2 i).le
      rw [Finset.sum_pair (Ne.symm hj), sum_cellProb] at hs; linarith
  have hloss_lim : Tendsto (fun m ↦ dpdLoss β (empProb N k0) (cellProb plan (θ_seq m).1))
      atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · have heq m : dpdLoss 0 (empProb N k0) (cellProb plan (θ_seq m).1) =
          -Real.log (cellProb plan (θ_seq m).1 0) := by
        rw [dpdLoss_zero, InformationTheory.discreteKLDiv_eq_sum, Finset.sum_eq_single 0]
        · rw [hemp0, one_mul, one_div, Real.log_inv]
        · intro j _ hj; simp [k0, empProb_def, Pi.single_eq_of_ne hj]
        · exact fun h ↦ absurd (Finset.mem_univ 0) h
      simpa only [hemp0, Real.log_one, neg_zero] using
        (((hprob_lim 0).log (by rw [hemp0]; exact one_ne_zero)).neg).congr fun m ↦ (heq m).symm
    · have hself0 : (∑ j : Fin (L + 1), (empProb N k0 j ^ (1 + β) -
          (1 + 1 / β) * empProb N k0 j * empProb N k0 j ^ β +
          (1 / β) * empProb N k0 j ^ (1 + β))) = 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [hemp0]; simp
        · intro j _ hj; simp [k0, empProb_def, Pi.single_eq_of_ne hj,
            Real.zero_rpow (by positivity : 1 + β ≠ 0), Real.zero_rpow hβ_pos.ne']
        · exact fun h ↦ absurd (Finset.mem_univ 0) h
      exact (hself0 ▸ (tendsto_finsetSum _ fun j _ ↦ (((hprob_lim j).rpow_const
        (Or.inr (by linarith))).sub (tendsto_const_nhds.mul ((hprob_lim j).rpow_const
          (Or.inr hβ_pos.le)))).add tendsto_const_nhds)).congr fun m ↦
            (dpdLoss_of_ne_zero hβ_pos.ne' _ _).symm
  have hbdd : BddBelow (Set.range fun θ : {θ : EuclideanSpace ℝ (Fin 2) // 0 < θ 0} ↦
      dpdLoss β (empProb N k0) (cellProb plan θ.1)) := ⟨0, fun _ ⟨θ, hθ⟩ ↦ hθ ▸
    dpdLoss_nonneg hβ (empProb_nonneg N k0) (cellProb_pos plan hk θ.2) hsum_p
      (sum_cellProb plan θ.1)⟩
  have : Nonempty {θ : EuclideanSpace ℝ (Fin 2) // 0 < θ 0} := ⟨θ_seq 0⟩
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hloss_lim fun m ↦
    ciInf_le hbdd (θ_seq m)) (Real.iInf_nonneg fun θ ↦ dpdLoss_nonneg hβ (empProb_nonneg N k0)
      (cellProb_pos plan hk θ.2) hsum_p (sum_cellProb plan θ.1))

/-- **Boundary non-existence of global MDPDEs on the non-compact parameter space**: when all
$N \ge 1$ devices fail before the first inspection (`Pi.single 0 N`), no minimizer exists on
$\{\boldsymbol{\theta} \mid \theta_0 > 0\}$ for any $\beta \ge 0$. -/
theorem not_exists_isMinOn_dpdLoss_empProb_single_zero {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 0 < k) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    ¬ ∃ θ ∈ ({θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0}),
      IsMinOn (fun θ' ↦ dpdLoss β (empProb N (Pi.single (0 : Fin (L + 1)) N))
        (cellProb plan θ')) {θ | 0 < θ 0} θ := by
  rintro ⟨θ, hθ, hmin⟩
  have : Nonempty {θ' : EuclideanSpace ℝ (Fin 2) // 0 < θ' 0} := ⟨⟨θ, hθ⟩⟩
  have hle := le_ciInf fun θ' : {θ' : EuclideanSpace ℝ (Fin 2) // 0 < θ' 0} ↦ hmin θ'.2
  rw [iInf_dpdLoss_empProb_single_zero_eq_zero plan hk hβ hN] at hle
  exact (dpdLoss_empProb_single_zero_pos plan hk hβ hN hθ).not_ge hle

end

end Papers.arxiv_2204_11560
