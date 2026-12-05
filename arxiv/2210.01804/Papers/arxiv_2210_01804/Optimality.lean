/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov,
   "Mean-field type discrete stochastic linear quadratic optimal control problems",
   arXiv:2210.01804 (v1), https://arxiv.org/abs/2210.01804. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01804.Riccati

/-!
# Repaired Optimal Control Synthesis and Uniqueness for Problem `(MF-LQ)`

Complete existence, explicit state-and-mean feedback synthesis, exact quadratic cost-difference
identity, and almost-sure uniqueness of the optimal control for the discrete-time mean-field
stochastic linear-quadratic problem (`arXiv:2210.01804v1`):

- Orthogonal $L^2$ decomposition of random quadratic forms into zero-mean fluctuation and
  deterministic mean components (`integral_symmQuadForm_decomp`), and martingale-difference
  second-moment propagation (`integral_symmQuadForm_drift_add_noise`).
- Exact telescoping completion-of-squares representation for `extendedCostFunctional` and
  `costFunctional` along arbitrary admissible controls (`extendedCostFunctional_eq_riccati_add_sq`,
  `costFunctional_eq_stdMeanRiccati_add_sq`).
- Closed-loop optimal feedback state trajectory `optimalStateTrajectory` and control law
  `optimalFeedbackControl` (and `stdOptimalFeedbackControl` for `\eqref{lq1}`):
  $$\widehat{u}_k = K_k (x_k - \mathbf{E}x_k) + \overline{K}_k \mathbf{E}x_k,$$
  together with global optimality, minimum value $J(\widehat{u}) = \xi^{\intercal} \Pi_0 \xi$, and
  almost-everywhere uniqueness (`isOptimalControl_stdOptimalFeedbackControl`,
  `isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl`, `existsUnique_ae_optimalControl_mfLQ`).
- Specialization to unit step variance $h = 1$ and classical non-mean-field systems
  ($\overline{A}_k = 0, \overline{C}_k = 0, \overline{Q}_k = 0$), recovering pure linear state
  feedback with the corrected `-` sign in `\eqref{ricc}`.

## Main declarations

- `Papers.arxiv_2210_01804.integral_symmQuadForm_decomp`,
  `Papers.arxiv_2210_01804.integral_symmQuadForm_drift_add_noise`.
- `Papers.arxiv_2210_01804.extendedCostFunctional_eq_riccati_add_sq`,
  `Papers.arxiv_2210_01804.costFunctional_eq_stdMeanRiccati_add_sq`.
- `Papers.arxiv_2210_01804.optimalStateTrajectory`,
  `Papers.arxiv_2210_01804.optimalFeedbackControl`,
  `Papers.arxiv_2210_01804.stdOptimalFeedbackControl`,
  `Papers.arxiv_2210_01804.isAdmissibleControl_optimalFeedbackControl`,
  `Papers.arxiv_2210_01804.isExtendedOptimalControl_optimalFeedbackControl`,
  `Papers.arxiv_2210_01804.isOptimalControl_stdOptimalFeedbackControl`,
  `Papers.arxiv_2210_01804.isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl`,
  `Papers.arxiv_2210_01804.existsUnique_ae_optimalControl_mfLQ`,
  `Papers.arxiv_2210_01804.stdOptimalFeedbackControl_classical_eq`.

## Source correspondence

- `\label{sec:6}`, Problem `(MF-LQ)` (`main.tex:125-132`) and repaired `\label{lqp}` and
  `\label{ricc}` (`main.tex:134-160`): `stdOptimalFeedbackControl`,
  `isOptimalControl_stdOptimalFeedbackControl`,
  `costFunctional_stdOptimalFeedbackControl`,
  `isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl`,
  `existsUnique_ae_optimalControl_mfLQ`, and general extended-cost counterparts
  `optimalFeedbackControl`, `isExtendedOptimalControl_optimalFeedbackControl`,
  `isExtendedOptimalControl_iff_ae_eq_optimalFeedbackControl`.
- Classical non-mean-field reduction (`main.tex:57`): `stdOptimalFeedbackControl_classical_eq`,
  `isOptimalControl_classical_pure_state_feedback`.

## Formalization Notes

Repairs the three discrepancies in `\label{lqp}` (`main.tex:134-160`): (1) replaces the `+` sign in
`\eqref{ricc}` with the Schur-complement `-` sign; (2) incorporates the coupled mean-state Riccati
sequence $\Pi_k$ (`stdMeanRiccati`) and mean-state feedback term $\overline{K}_k \mathbf{E}x_k$; and
(3) retains the step-variance parameter $h > 0$ from Setting 1, with unit-step
specialization at $h = 1$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2210_01804

private lemma integral_add₃ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {f₁ f₂ f₃ : Ω → E}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω ∂P = (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add₄ {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → E}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂P =
      (∫ ω, f₁ ω ∂P) + (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P := by
  have h₁₂₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := (h₁.add h₂).add h₃
  rw [integral_add h₁₂₃ h₄, integral_add₃ h₁ h₂ h₃]

private lemma integral_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : Integrable f P) :
    ∫ ω, M.toEuclideanLin (f ω) ∂P = M.toEuclideanLin (∫ ω, f ω ∂P) :=
  M.toEuclideanLin.toContinuousLinearMap.integral_comp_comm hf

/-! ### Orthogonal $L^2$ mean-fluctuation decomposition and stochastic quadratic moments -/

/-- Square-integrability of `z` ensures integrability of `symmQuadForm S (z ω)`. -/
theorem integrable_symmQuadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {z : Ω → EuclideanSpace ℝ (Fin m)} (hz : MemLp z 2 P) :
    Integrable (fun ω ↦ symmQuadForm S (z ω)) P := by
  have heq : (fun ω ↦ symmQuadForm S (z ω)) = fun ω ↦ ⟪S.toEuclideanLin (z ω), z ω⟫_ℝ := by
    ext ω
    rw [symmQuadForm_eq_inner, real_inner_comm]
  rw [heq]
  exact hz.integrable_inner_toEuclideanLin S

/-- Square-integrability of `y` and `z` ensures integrability of `symmBilinForm S (y ω) (z ω)`. -/
theorem integrable_symmBilinForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {y z : Ω → EuclideanSpace ℝ (Fin m)}
    (hy : MemLp y 2 P) (hz : MemLp z 2 P) :
    Integrable (fun ω ↦ symmBilinForm S (y ω) (z ω)) P := by
  have heq : (fun ω ↦ symmBilinForm S (y ω) (z ω)) =
      fun ω ↦ ⟪y ω, S.toEuclideanLin (z ω)⟫_ℝ := by
    ext ω
    exact symmBilinForm_eq_inner S (y ω) (z ω)
  rw [heq]
  exact hy.integrable_inner (hz.continuousLinearMap_comp S.toEuclideanLin.toContinuousLinearMap)

private lemma integral_fluct_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {z : Ω → EuclideanSpace ℝ (Fin m)}
    (hz : Integrable z P) :
    ∫ ω, (z ω - ∫ ω', z ω' ∂P) ∂P = 0 := by
  rw [integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem integral_symmBilinForm_fluct_const_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {z : Ω → EuclideanSpace ℝ (Fin m)} (hz : MemLp z 2 P)
    (c : EuclideanSpace ℝ (Fin m)) :
    ∫ ω, symmBilinForm S (z ω - ∫ ω', z ω' ∂P) c ∂P = 0 := by
  have heq : (fun ω ↦ symmBilinForm S (z ω - ∫ ω', z ω' ∂P) c) =
      fun ω ↦ ⟪z ω - ∫ ω', z ω' ∂P, S.toEuclideanLin c⟫_ℝ := by
    ext ω
    exact symmBilinForm_eq_inner S _ c
  have hint : Integrable (fun ω ↦ z ω - ∫ ω', z ω' ∂P) P :=
    (hz.integrable one_le_two).sub (integrable_const _)
  rw [heq, integral_inner_left hint (S.toEuclideanLin c),
    integral_fluct_eq_zero (hz.integrable one_le_two), inner_zero_left]

/-- Orthogonal mean-fluctuation decomposition of $\mathbf{E}[z^{\intercal} S z]$ for symmetric $S$
and $z \in L^2(\Omega, \mathbb{R}^m)$:
$$\mathbf{E}[z^{\intercal} S z] = \mathbf{E}[(z - \mathbf{E}z)^{\intercal} S (z - \mathbf{E}z)] +
(\mathbf{E}z)^{\intercal} S (\mathbf{E}z).$$ -/
theorem integral_symmQuadForm_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.IsSymm)
    {z : Ω → EuclideanSpace ℝ (Fin m)} (hz : MemLp z 2 P) :
    ∫ ω, symmQuadForm S (z ω) ∂P =
      (∫ ω, symmQuadForm S (z ω - ∫ ω', z ω' ∂P) ∂P) +
        symmQuadForm S (∫ ω', z ω' ∂P) := by
  set ez := ∫ ω', z ω' ∂P
  have hfluct : MemLp (fun ω ↦ z ω - ez) 2 P := hz.sub (memLp_const ez)
  have hpt : (fun ω ↦ symmQuadForm S (z ω)) =
      fun ω ↦ (symmQuadForm S (z ω - ez) + 2 * symmBilinForm S (z ω - ez) ez) +
        symmQuadForm S ez := by
    ext ω
    have hsplit : z ω = (z ω - ez) + ez := (sub_add_cancel (z ω) ez).symm
    conv_lhs => rw [hsplit]
    rw [symmQuadForm_add hS, add_assoc]
  have hint1 : Integrable (fun ω ↦ symmQuadForm S (z ω - ez)) P :=
    integrable_symmQuadForm S hfluct
  have hint2 : Integrable (fun ω ↦ 2 * symmBilinForm S (z ω - ez) ez) P :=
    (integrable_symmBilinForm S hfluct (memLp_const ez)).const_mul 2
  rw [hpt, integral_add₃ hint1 hint2 (integrable_const _),
    integral_const_mul, integral_symmBilinForm_fluct_const_eq_zero S hz ez, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]

/-- Zero expectation $\mathbf{E}[w_{k+1} Z_k] = 0$ when $Z_k \in L^2(\Omega, \mathfrak{F}_k,
\mathbb{R}^n)$ and $w$ is a scalar martingale-difference sequence. -/
theorem integral_smul_scalarNoise_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n : ℕ}
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : InFilteredL2 P ℱ k Z) :
    ∫ ω, w (k + 1) ω • Z ω ∂P = 0 := by
  have hint_prod : Integrable (fun ω ↦ w (k + 1) ω • Z ω) P :=
    (inFilteredL2_smul_scalarNoise hw hk hZ).integrable
  apply WithLp.ofLp_injective 2
  ext j
  change (∫ ω, w (k + 1) ω • Z ω ∂P) j = 0
  let evalj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have heval : (∫ ω, w (k + 1) ω • Z ω ∂P) j =
      evalj (∫ ω, w (k + 1) ω • Z ω ∂P) := rfl
  rw [heval, ← evalj.integral_comp_comm hint_prod]
  have hZj_meas : StronglyMeasurable[ℱ k] (fun ω ↦ Z ω j) :=
    evalj.continuous.comp_stronglyMeasurable hZ.1
  have hZj_lp2 : MemLp (fun ω ↦ Z ω j) 2 P := hZ.2.continuousLinearMap_comp evalj
  rcases hw with ⟨_, hw_lp4, hw_mean, _⟩
  have hw_lp2 : MemLp (w (k + 1)) 2 P := (hw_lp4 k hk).mono_exponent (by norm_num)
  have hint_mul : Integrable (fun ω ↦ Z ω j * w (k + 1) ω) P := hZj_lp2.integrable_mul hw_lp2
  have hw_int : Integrable (w (k + 1)) P := hw_lp2.integrable one_le_two
  have hpull := condExp_mul_of_stronglyMeasurable_left hZj_meas hint_mul hw_int
  have hcond_zero : P[fun ω ↦ Z ω j * w (k + 1) ω | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [hpull, hw_mean k hk] with ω h₁ h₂
    change P[(fun ω' ↦ Z ω' j) * w (k + 1) | ℱ k] ω = 0
    rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
  have hfun_eq : (fun x ↦ evalj (w (k + 1) x • Z x)) =
      fun ω ↦ Z ω j * w (k + 1) ω := by
    ext ω
    change w (k + 1) ω * Z ω j = Z ω j * w (k + 1) ω
    ring
  rw [hfun_eq, ← integral_condExp (ℱ.le k), integral_congr_ae hcond_zero]
  simp

/-- Conditional-variance second-moment identity: for symmetric $S$ and $Y, Z \in L^2(\Omega,
\mathfrak{F}_k, \mathbb{R}^n)$,
$$\mathbf{E}[(Y + w_{k+1} Z)^{\intercal} S (Y + w_{k+1} Z)] =
\mathbf{E}[Y^{\intercal} S Y] + h \mathbf{E}[Z^{\intercal} S Z].$$ -/
theorem integral_symmQuadForm_drift_add_noise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n : ℕ}
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : InFilteredL2 P ℱ k Y) (hZ : InFilteredL2 P ℱ k Z) :
    ∫ ω, symmQuadForm S (Y ω + w (k + 1) ω • Z ω) ∂P =
      (∫ ω, symmQuadForm S (Y ω) ∂P) + h * ∫ ω, symmQuadForm S (Z ω) ∂P := by
  have hwZ : InFilteredL2 P ℱ (k + 1) (fun ω ↦ w (k + 1) ω • Z ω) :=
    inFilteredL2_smul_scalarNoise hw hk hZ
  rcases hw with ⟨_, hw_lp4, hw_mean, hw_var⟩
  have hw2 : MemLp (w (k + 1)) 2 P := (hw_lp4 k hk).mono_exponent (by norm_num)
  have hw_int : Integrable (w (k + 1)) P := hw2.integrable one_le_two
  have hw_sq_int : Integrable (fun ω ↦ (w (k + 1) ω) ^ 2) P := hw2.integrable_sq
  have hpt : (fun ω ↦ symmQuadForm S (Y ω + w (k + 1) ω • Z ω)) =
      fun ω ↦ (symmQuadForm S (Y ω) + 2 * (symmBilinForm S (Y ω) (Z ω) * w (k + 1) ω)) +
        symmQuadForm S (Z ω) * (w (k + 1) ω) ^ 2 := by
    ext ω
    rw [symmQuadForm_add hS, symmBilinForm_smul_right, symmQuadForm_smul]
    ring
  have hint_Y : Integrable (fun ω ↦ symmQuadForm S (Y ω)) P :=
    integrable_symmQuadForm S hY.2
  have hint_cross : Integrable (fun ω ↦ symmBilinForm S (Y ω) (Z ω) * w (k + 1) ω) P := by
    have hcongr : (fun ω ↦ symmBilinForm S (Y ω) (Z ω) * w (k + 1) ω) =
        fun ω ↦ symmBilinForm S (Y ω) (w (k + 1) ω • Z ω) := by
      ext ω
      rw [symmBilinForm_smul_right]
      ring
    rw [hcongr]
    exact integrable_symmBilinForm S hY.2 hwZ.2
  have hcross_meas : StronglyMeasurable[ℱ k] (fun ω ↦ symmBilinForm S (Y ω) (Z ω)) := by
    have heq : (fun ω ↦ symmBilinForm S (Y ω) (Z ω)) =
        fun ω ↦ ⟪Y ω, S.toEuclideanLin (Z ω)⟫_ℝ := by
      ext ω
      exact symmBilinForm_eq_inner S (Y ω) (Z ω)
    rw [heq]
    exact hY.1.inner (hZ.toEuclideanLin S).1
  have hcross_zero : ∫ ω, symmBilinForm S (Y ω) (Z ω) * w (k + 1) ω ∂P = 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hcross_meas hint_cross hw_int
    have hcond : P[fun ω ↦ symmBilinForm S (Y ω) (Z ω) * w (k + 1) ω | ℱ k] =ᵐ[P] 0 := by
      filter_upwards [hpull, hw_mean k hk] with ω h₁ h₂
      change P[(fun ω' ↦ symmBilinForm S (Y ω') (Z ω')) * w (k + 1) | ℱ k] ω = 0
      rw [h₁, Pi.mul_apply, h₂, Pi.zero_apply, mul_zero]
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond]
    simp
  have hZquad_meas : StronglyMeasurable[ℱ k] (fun ω ↦ symmQuadForm S (Z ω)) := by
    have heq : (fun ω ↦ symmQuadForm S (Z ω)) = fun ω ↦ ⟪Z ω, S.toEuclideanLin (Z ω)⟫_ℝ := by
      ext ω
      exact symmQuadForm_eq_inner S (Z ω)
    rw [heq]
    exact hZ.1.inner (hZ.toEuclideanLin S).1
  have hZquad_int : Integrable (fun ω ↦ symmQuadForm S (Z ω)) P :=
    integrable_symmQuadForm S hZ.2
  have hint_diff : Integrable (fun ω ↦ symmQuadForm S (Z ω) * (w (k + 1) ω) ^ 2) P :=
    integrable_mul_of_condExp_const (ℱ.le k) hZquad_meas hZquad_int (fun ω ↦ sq_nonneg _)
      hw_sq_int (hw_var k hk)
  have hdiff_eq : ∫ ω, symmQuadForm S (Z ω) * (w (k + 1) ω) ^ 2 ∂P =
      h * ∫ ω, symmQuadForm S (Z ω) ∂P := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hZquad_meas hint_diff hw_sq_int
    have hcond : P[fun ω ↦ symmQuadForm S (Z ω) * (w (k + 1) ω) ^ 2 | ℱ k] =ᵐ[P]
        fun ω ↦ h * symmQuadForm S (Z ω) := by
      filter_upwards [hpull, hw_var k hk] with ω h₁ h₂
      change P[(fun ω' ↦ symmQuadForm S (Z ω')) * (fun ω' ↦ (w (k + 1) ω') ^ 2) | ℱ k] ω =
        h * symmQuadForm S (Z ω)
      rw [h₁, Pi.mul_apply, h₂, mul_comm]
    rw [← integral_condExp (ℱ.le k), integral_congr_ae hcond, integral_const_mul]
  rw [hpt, integral_add₃ hint_Y (hint_cross.const_mul 2) hint_diff,
    integral_const_mul, hcross_zero, mul_zero, add_zero, hdiff_eq]

/-! ### Mean and fluctuation recursions of `stateTrajectory` -/

/-- Deterministic evolution of the expected state $\mathbf{E}[x_{k+1}] =
(A_k + \overline{A}_k)\mathbf{E}[x_k] + B_k \mathbf{E}[u_k]$. -/
theorem integral_stateTrajectory_succ {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u)
    {k : ℕ} (hk : k < N) :
    ∫ ω, stateTrajectory P A Abar B C Cbar D w ξ u (k + 1) ω ∂P =
      (A ⟨k, hk⟩ + Abar ⟨k, hk⟩).toEuclideanLin
        (∫ ω, stateTrajectory P A Abar B C Cbar D w ξ u k ω ∂P) +
      (B ⟨k, hk⟩).toEuclideanLin (∫ ω, u ⟨k, hk⟩ ω ∂P) := by
  let idx : Fin N := ⟨k, hk⟩
  let xk := stateTrajectory P A Abar B C Cbar D w ξ u k
  let exk := ∫ ω, xk ω ∂P
  let uk := u idx
  let euk := ∫ ω, uk ω ∂P
  have hxk : InFilteredL2 P ℱ k xk :=
    inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu hk.le
  have huk : InFilteredL2 P ℱ k uk := hu idx
  let drift : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (A idx).toEuclideanLin (xk ω) + (Abar idx).toEuclideanLin exk + (B idx).toEuclideanLin (uk ω)
  let diff : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (C idx).toEuclideanLin (xk ω) + (Cbar idx).toEuclideanLin exk + (D idx).toEuclideanLin (uk ω)
  have hdiff : InFilteredL2 P ℱ k diff :=
    ((hxk.toEuclideanLin (C idx)).add (inFilteredL2_const P ℱ k _)).add
      (huk.toEuclideanLin (D idx))
  have hstep : stateTrajectory P A Abar B C Cbar D w ξ u (k + 1) =
      fun ω ↦ drift ω + w (k + 1) ω • diff ω := by
    ext ω j
    rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ u hk ω]
  have hint_Ax : Integrable (fun ω ↦ (A idx).toEuclideanLin (xk ω)) P :=
    (hxk.toEuclideanLin (A idx)).integrable
  have hint_Bu : Integrable (fun ω ↦ (B idx).toEuclideanLin (uk ω)) P :=
    (huk.toEuclideanLin (B idx)).integrable
  have hint_drift : Integrable drift P :=
    (hint_Ax.add (integrable_const _)).add hint_Bu
  have hint_noise : Integrable (fun ω ↦ w (k + 1) ω • diff ω) P :=
    (inFilteredL2_smul_scalarNoise hw hk hdiff).integrable
  rw [hstep, integral_add hint_drift hint_noise,
    integral_smul_scalarNoise_eq_zero hw hk hdiff, add_zero]
  dsimp only [drift]
  rw [integral_add₃ hint_Ax (integrable_const _) hint_Bu,
    integral_const, probReal_univ, one_smul]
  have hAx_eq : ∫ ω, (A idx).toEuclideanLin (xk ω) ∂P = (A idx).toEuclideanLin exk :=
    (A idx).toEuclideanLin.toContinuousLinearMap.integral_comp_comm hxk.integrable
  have hBu_eq : ∫ ω, (B idx).toEuclideanLin (uk ω) ∂P = (B idx).toEuclideanLin euk :=
    (B idx).toEuclideanLin.toContinuousLinearMap.integral_comp_comm huk.integrable
  rw [hAx_eq, hBu_eq]
  dsimp only [idx, exk, xk, euk, uk]
  simp [Matrix.toEuclideanLin, LinearMap.add_apply, add_assoc]

/-! ### Telescoping completion-of-squares identity along admissible controls -/

private noncomputable def coupledValueAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  let Pk := fluctRiccati A B C D Q QN R h k
  let Pik := meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k
  let exk := ∫ ω, x k ω ∂P
  (∫ ω, symmQuadForm Pk (x k ω - exk) ∂P) + symmQuadForm Pik exk

private lemma coupledValueAt_step_identity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u)
    (idx : Fin N) :
    let x := stateTrajectory P A Abar B C Cbar D w ξ u
    let exk := ∫ ω, x idx.1 ω ∂P
    let euk := ∫ ω, u idx ω ∂P
    let Wk := fluctHessian A B C D Q QN R h idx
    let Kk := fluctGain A B C D Q QN R h idx
    let Wbark := meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h idx
    let Kbark := meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h idx
    (∫ ω, (symmQuadForm (Q idx) (x idx.1 ω) +
        symmQuadForm (Qbar idx) exk +
        symmQuadForm (R idx) (u idx ω) +
        symmQuadForm (Rbar idx) euk) ∂P) +
      coupledValueAt P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h x (idx.1 + 1) =
    coupledValueAt P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h x idx.1 +
      (∫ ω, symmQuadForm Wk ((u idx ω - euk) - Kk.toEuclideanLin (x idx.1 ω - exk)) ∂P) +
      symmQuadForm Wbark (euk - Kbark.toEuclideanLin exk) := by
  let k := idx.1
  have hk : k < N := idx.2
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  let exk := ∫ ω, x k ω ∂P
  let euk := ∫ ω, u idx ω ∂P
  let xtilde : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ x k ω - exk
  let utilde : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦ u idx ω - euk
  have hxk : InFilteredL2 P ℱ k (x k) :=
    inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu hk.le
  have huk : InFilteredL2 P ℱ k (u idx) := hu idx
  have hxtilde : InFilteredL2 P ℱ k xtilde := hxk.sub (inFilteredL2_const P ℱ k exk)
  have hutilde : InFilteredL2 P ℱ k utilde := huk.sub (inFilteredL2_const P ℱ k euk)
  let Pnext := fluctRiccati A B C D Q QN R h (k + 1)
  let Pinext := meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h (k + 1)
  have hPnext : Pnext.PosSemidef := posSemidef_fluctRiccati A B C D hJ hh (k + 1)
  have hPinext : Pinext.PosSemidef := posSemidef_meanRiccati A Abar B C Cbar D hJ hh (k + 1)
  have hPnext_symm : Pnext.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPnext.isHermitian
  have hQsymm : (Q idx).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.1 idx).isHermitian
  have hRsymm : (R idx).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.2.2.1 idx).isHermitian
  -- Stage cost decomposition
  have hint_Qx : Integrable (fun ω ↦ symmQuadForm (Q idx) (x k ω)) P :=
    integrable_symmQuadForm (Q idx) hxk.2
  have hint_Ru : Integrable (fun ω ↦ symmQuadForm (R idx) (u idx ω)) P :=
    integrable_symmQuadForm (R idx) huk.2
  have hstage : ∫ ω, (symmQuadForm (Q idx) (x k ω) + symmQuadForm (Qbar idx) exk +
        symmQuadForm (R idx) (u idx ω) + symmQuadForm (Rbar idx) euk) ∂P =
      (∫ ω, symmQuadForm (Q idx) (xtilde ω) ∂P) +
      (∫ ω, symmQuadForm (R idx) (utilde ω) ∂P) +
      symmQuadForm (Q idx + Qbar idx) exk +
      symmQuadForm (R idx + Rbar idx) euk := by
    rw [integral_add₄ hint_Qx (integrable_const _) hint_Ru (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_symmQuadForm_decomp hQsymm hxk.2,
      integral_symmQuadForm_decomp hRsymm huk.2,
      symmQuadForm_add_matrix, symmQuadForm_add_matrix]
    ring
  -- Next-step value decomposition
  have hex_succ : ∫ ω, x (k + 1) ω ∂P =
      (A idx + Abar idx).toEuclideanLin exk + (B idx).toEuclideanLin euk :=
    integral_stateTrajectory_succ A Abar B C Cbar D hw ξ hu hk
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (A idx).toEuclideanLin (xtilde ω) + (B idx).toEuclideanLin (utilde ω)
  let Zfluct : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (C idx).toEuclideanLin (xtilde ω) + (D idx).toEuclideanLin (utilde ω)
  let zmean : EuclideanSpace ℝ (Fin n) :=
    (C idx + Cbar idx).toEuclideanLin exk + (D idx).toEuclideanLin euk
  let Z : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ Zfluct ω + zmean
  have hY : InFilteredL2 P ℱ k Y :=
    (hxtilde.toEuclideanLin (A idx)).add (hutilde.toEuclideanLin (B idx))
  have hZfluct : InFilteredL2 P ℱ k Zfluct :=
    (hxtilde.toEuclideanLin (C idx)).add (hutilde.toEuclideanLin (D idx))
  have hZ : InFilteredL2 P ℱ k Z := hZfluct.add (inFilteredL2_const P ℱ k zmean)
  have hxfluct_succ : ∀ ω, x (k + 1) ω - ∫ ω', x (k + 1) ω' ∂P =
      Y ω + w (k + 1) ω • Z ω := by
    intro ω
    have hidx : (⟨k, hk⟩ : Fin N) = idx := Fin.eta idx hk
    dsimp only [x]
    rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ u hk ω, hidx, hex_succ]
    dsimp only [Y, Z, Zfluct, zmean, xtilde, utilde, exk, euk, x]
    simp only [Matrix.toEuclideanLin, LinearMap.add_apply, map_sub, map_add, smul_add, smul_sub]
    abel
  have hZ_mean : ∫ ω, Z ω ∂P = zmean := by
    have hint_Cx : Integrable (fun ω ↦ (C idx).toEuclideanLin (xtilde ω)) P :=
      (hxtilde.toEuclideanLin (C idx)).integrable
    have hint_Du : Integrable (fun ω ↦ (D idx).toEuclideanLin (utilde ω)) P :=
      (hutilde.toEuclideanLin (D idx)).integrable
    dsimp only [Z, Zfluct]
    rw [integral_add₃ hint_Cx hint_Du (integrable_const _),
      integral_const, probReal_univ, one_smul,
      integral_toEuclideanLin (C idx) hxtilde.integrable,
      integral_toEuclideanLin (D idx) hutilde.integrable,
      integral_fluct_eq_zero hxk.integrable, integral_fluct_eq_zero huk.integrable,
      map_zero, map_zero, add_zero, zero_add]
  have hZ_decomp : ∫ ω, symmQuadForm Pnext (Z ω) ∂P =
      (∫ ω, symmQuadForm Pnext (Zfluct ω) ∂P) + symmQuadForm Pnext zmean := by
    rw [integral_symmQuadForm_decomp hPnext_symm hZ.2, hZ_mean]
    have hsub : ∀ ω, Z ω - zmean = Zfluct ω := fun ω ↦ add_sub_cancel_right (Zfluct ω) zmean
    simp only [hsub]
  have hVsucc : coupledValueAt P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h x (k + 1) =
      (∫ ω, symmQuadForm Pnext (Y ω) ∂P) +
      h * (∫ ω, symmQuadForm Pnext (Zfluct ω) ∂P) +
      symmQuadForm Pinext ((A idx + Abar idx).toEuclideanLin exk + (B idx).toEuclideanLin euk) +
      h * symmQuadForm Pnext zmean := by
    dsimp only [coupledValueAt]
    simp only [hxfluct_succ]
    rw [hex_succ, integral_symmQuadForm_drift_add_noise hw hk hPnext_symm hY hZ,
      hZ_decomp]
    ring
  -- Apply single-step completion of squares to fluctuation and mean parts
  let Wk := fluctHessian A B C D Q QN R h idx
  let Kk := fluctGain A B C D Q QN R h idx
  let Pk := fluctRiccati A B C D Q QN R h k
  let Wbark := meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h idx
  let Kbark := meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h idx
  let Pik := meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k
  have hPk_eq : Pk = twoWeightRiccatiStep (A idx) (B idx) (C idx) (D idx) (Q idx) (R idx)
      h Pnext Pnext := fluctRiccati_step A B C D Q QN R h hk
  have hPik_eq : Pik = twoWeightRiccatiStep (A idx + Abar idx) (B idx) (C idx + Cbar idx) (D idx)
      (Q idx + Qbar idx) (R idx + Rbar idx) h Pnext Pinext :=
    meanRiccati_step A Abar B C Cbar D Q Qbar QN QbarN R Rbar h hk
  have hfluct_pt : (fun ω ↦ symmQuadForm (Q idx) (xtilde ω) + symmQuadForm (R idx) (utilde ω) +
        symmQuadForm Pnext (Y ω) + h * symmQuadForm Pnext (Zfluct ω)) =
      fun ω ↦ symmQuadForm Pk (xtilde ω) +
        symmQuadForm Wk (utilde ω - Kk.toEuclideanLin (xtilde ω)) := by
    ext ω
    have hcs := twoWeight_completion_of_squares (A idx) (B idx) (C idx) (D idx) (Q idx)
      (hJ.2.2.2.2.1 idx) hh hPnext hPnext (xtilde ω) (utilde ω)
    rw [← hPk_eq] at hcs
    exact hcs
  have hint_Qxt : Integrable (fun ω ↦ symmQuadForm (Q idx) (xtilde ω)) P :=
    integrable_symmQuadForm (Q idx) hxtilde.2
  have hint_Rut : Integrable (fun ω ↦ symmQuadForm (R idx) (utilde ω)) P :=
    integrable_symmQuadForm (R idx) hutilde.2
  have hint_PY : Integrable (fun ω ↦ symmQuadForm Pnext (Y ω)) P :=
    integrable_symmQuadForm Pnext hY.2
  have hint_PZ : Integrable (fun ω ↦ symmQuadForm Pnext (Zfluct ω)) P :=
    integrable_symmQuadForm Pnext hZfluct.2
  have hint_Pk : Integrable (fun ω ↦ symmQuadForm Pk (xtilde ω)) P :=
    integrable_symmQuadForm Pk hxtilde.2
  have hint_Wk : Integrable (fun ω ↦ symmQuadForm Wk (utilde ω - Kk.toEuclideanLin (xtilde ω))) P :=
    integrable_symmQuadForm Wk (hutilde.sub (hxtilde.toEuclideanLin Kk)).2
  have hfluct_int : (∫ ω, symmQuadForm (Q idx) (xtilde ω) ∂P) +
        (∫ ω, symmQuadForm (R idx) (utilde ω) ∂P) +
        (∫ ω, symmQuadForm Pnext (Y ω) ∂P) +
        h * (∫ ω, symmQuadForm Pnext (Zfluct ω) ∂P) =
      (∫ ω, symmQuadForm Pk (xtilde ω) ∂P) +
        ∫ ω, symmQuadForm Wk (utilde ω - Kk.toEuclideanLin (xtilde ω)) ∂P := by
    have hlhs : ∫ ω, (symmQuadForm (Q idx) (xtilde ω) + symmQuadForm (R idx) (utilde ω) +
          symmQuadForm Pnext (Y ω) + h * symmQuadForm Pnext (Zfluct ω)) ∂P =
        (∫ ω, symmQuadForm (Q idx) (xtilde ω) ∂P) +
        (∫ ω, symmQuadForm (R idx) (utilde ω) ∂P) +
        (∫ ω, symmQuadForm Pnext (Y ω) ∂P) +
        h * (∫ ω, symmQuadForm Pnext (Zfluct ω) ∂P) := by
      rw [integral_add₄ hint_Qxt hint_Rut hint_PY (hint_PZ.const_mul h), integral_const_mul]
    have hrhs : ∫ ω, (symmQuadForm Pk (xtilde ω) +
          symmQuadForm Wk (utilde ω - Kk.toEuclideanLin (xtilde ω))) ∂P =
        (∫ ω, symmQuadForm Pk (xtilde ω) ∂P) +
        ∫ ω, symmQuadForm Wk (utilde ω - Kk.toEuclideanLin (xtilde ω)) ∂P :=
      integral_add hint_Pk hint_Wk
    rw [← hlhs, hfluct_pt, hrhs]
  have hmean_cs : symmQuadForm (Q idx + Qbar idx) exk +
        symmQuadForm (R idx + Rbar idx) euk +
        symmQuadForm Pinext ((A idx + Abar idx).toEuclideanLin exk + (B idx).toEuclideanLin euk) +
        h * symmQuadForm Pnext zmean =
      symmQuadForm Pik exk + symmQuadForm Wbark (euk - Kbark.toEuclideanLin exk) := by
    have hcs := twoWeight_completion_of_squares (A idx + Abar idx) (B idx)
      (C idx + Cbar idx) (D idx) (Q idx + Qbar idx) (hJ.2.2.2.2.2 idx) hh hPnext hPinext exk euk
    rw [← hPik_eq] at hcs
    exact hcs
  dsimp only
  change (∫ ω, (symmQuadForm (Q idx) (x k ω) + symmQuadForm (Qbar idx) exk +
        symmQuadForm (R idx) (u idx ω) + symmQuadForm (Rbar idx) euk) ∂P) +
      coupledValueAt P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h x (k + 1) =
    ((∫ ω, symmQuadForm Pk (xtilde ω) ∂P) + symmQuadForm Pik exk) +
      (∫ ω, symmQuadForm Wk (utilde ω - Kk.toEuclideanLin (xtilde ω)) ∂P) +
      symmQuadForm Wbark (euk - Kbark.toEuclideanLin exk)
  rw [hstage, hVsucc]
  linarith [hfluct_int, hmean_cs]

private lemma telescoping_fin_sum {N : ℕ} (V : ℕ → ℝ) (stage resid : Fin N → ℝ)
    (hstep : ∀ k : Fin N, stage k + V (k.1 + 1) = V k.1 + resid k) :
    V N + ∑ k : Fin N, stage k = V 0 + ∑ k : Fin N, resid k := by
  have htel : ∀ m ≤ N,
      V m + ∑ i ∈ Finset.range m, (if hi : i < N then stage ⟨i, hi⟩ else 0) =
        V 0 + ∑ i ∈ Finset.range m, (if hi : i < N then resid ⟨i, hi⟩ else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have ih_m := ih hm_lt.le
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [hm_lt, ↓reduceDIte]
      linarith [ih_m, hstep ⟨m, hm_lt⟩]
  have hN := htel N le_rfl
  have hsum_stage : (∑ i ∈ Finset.range N, (if hi : i < N then stage ⟨i, hi⟩ else 0)) =
      ∑ k : Fin N, stage k := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < N then stage ⟨i, hi⟩ else 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  have hsum_resid : (∑ i ∈ Finset.range N, (if hi : i < N then resid ⟨i, hi⟩ else 0)) =
      ∑ k : Fin N, resid k := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < N then resid ⟨i, hi⟩ else 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.2]
  linarith [hN, hsum_stage, hsum_resid]

/-- Exact completion-of-squares cost-difference identity for `extendedCostFunctional` along every
admissible control $u$. -/
theorem extendedCostFunctional_eq_riccati_add_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u) :
    let x := stateTrajectory P A Abar B C Cbar D w ξ u
    extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ u =
      symmQuadForm (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h 0) ξ +
      ∑ k : Fin N,
        ((∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
            ((u k ω - ∫ ω', u k ω' ∂P) -
              (fluctGain A B C D Q QN R h k).toEuclideanLin
                (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P) +
         symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
           ((∫ ω', u k ω' ∂P) -
             (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
               (∫ ω', x k.1 ω' ∂P))) := by
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  let V := coupledValueAt P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h x
  have hV0 : V 0 = symmQuadForm (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h 0) ξ := by
    dsimp only [V, coupledValueAt, x]
    simp [integral_const, probReal_univ]
  have hVN : V N = (∫ ω, symmQuadForm QN (x N ω) ∂P) +
      symmQuadForm QbarN (∫ ω, x N ω ∂P) := by
    have hxN : MemLp (x N) 2 P :=
      (inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu le_rfl).2
    have hQN_symm : QN.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.1.isHermitian
    dsimp only [V, coupledValueAt]
    rw [fluctRiccati_terminal, meanRiccati_terminal, symmQuadForm_add_matrix,
      integral_symmQuadForm_decomp hQN_symm hxN]
    ring
  have hint_stage : ∀ k : Fin N, Integrable (fun ω ↦
      symmQuadForm (Q k) (x k.1 ω) +
      symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
      symmQuadForm (R k) (u k ω) +
      symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P)) P := by
    intro k
    have hxk : MemLp (x k.1) 2 P :=
      (inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu k.2.le).2
    exact (((integrable_symmQuadForm (Q k) hxk).add (integrable_const _)).add
      (integrable_symmQuadForm (R k) (hu k).2)).add (integrable_const _)
  have hsum_int : (∫ ω, (∑ k : Fin N,
      (symmQuadForm (Q k) (x k.1 ω) +
       symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
       symmQuadForm (R k) (u k ω) +
       symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P))) ∂P) =
      ∑ k : Fin N, ∫ ω, (symmQuadForm (Q k) (x k.1 ω) +
        symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
        symmQuadForm (R k) (u k ω) +
        symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P)) ∂P :=
    integral_finsetSum Finset.univ fun k _ ↦ hint_stage k
  have htel := telescoping_fin_sum V
    (fun k ↦ ∫ ω, (symmQuadForm (Q k) (x k.1 ω) +
      symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
      symmQuadForm (R k) (u k ω) +
      symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P)) ∂P)
    (fun k ↦ (∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
        ((u k ω - ∫ ω', u k ω' ∂P) -
          (fluctGain A B C D Q QN R h k).toEuclideanLin
            (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P) +
      symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
        ((∫ ω', u k ω' ∂P) -
          (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
            (∫ ω', x k.1 ω' ∂P)))
    (fun k ↦ by
      have hst := coupledValueAt_step_identity hh A Abar B C Cbar D hJ hw ξ hu k
      dsimp only at hst
      linarith [hst])
  dsimp only
  rw [extendedCostFunctional_def, hsum_int]
  linarith [htel, hV0, hVN]

/-- Exact completion-of-squares cost-difference identity for `costFunctional`. -/
theorem costFunctional_eq_stdMeanRiccati_add_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u) :
    let x := stateTrajectory P A Abar B C Cbar D w ξ u
    costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u =
      symmQuadForm (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h 0) ξ +
      ∑ k : Fin N,
        ((∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
            ((u k ω - ∫ ω', u k ω' ∂P) -
              (fluctGain A B C D Q QN R h k).toEuclideanLin
                (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P) +
         symmQuadForm (stdMeanHessian A Abar B C Cbar D Q Qbar QN R h k)
           ((∫ ω', u k ω' ∂P) -
             (stdMeanGain A Abar B C Cbar D Q Qbar QN R h k).toEuclideanLin
               (∫ ω', x k.1 ω' ∂P))) := by
  have hJ_std : AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1
  simpa [stdMeanRiccati_def, stdMeanHessian_def, stdMeanGain_def] using
    extendedCostFunctional_eq_riccati_add_sq hh A Abar B C Cbar D hJ_std hw ξ hu

/-! ### Closed-loop optimal feedback trajectory, global optimality, and uniqueness -/

/-- Closed-loop optimal state trajectory evolving under the coupled state-and-mean Riccati feedback
law $\widehat{u}_k = K_k (\widehat{x}_k - \mathbf{E}\widehat{x}_k) + \overline{K}_k
\mathbf{E}\widehat{x}_k$. -/
noncomputable def optimalStateTrajectory {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0 => fun _ ↦ ξ
  | k + 1 =>
    if hk : k < N then
      let idx : Fin N := ⟨k, hk⟩
      let xk := optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k
      let exk := ∫ ω', xk ω' ∂P
      let Kk := fluctGain A B C D Q QN R h idx
      let Kbark := meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h idx
      let uk : Ω → EuclideanSpace ℝ (Fin r) :=
        fun ω ↦ Kk.toEuclideanLin (xk ω - exk) + Kbark.toEuclideanLin exk
      fun ω ↦
        (A idx).toEuclideanLin (xk ω) +
        (Abar idx).toEuclideanLin exk +
        (B idx).toEuclideanLin (uk ω) +
        w (k + 1) ω •
          ((C idx).toEuclideanLin (xk ω) +
           (Cbar idx).toEuclideanLin exk +
           (D idx).toEuclideanLin (uk ω))
    else
      optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k

/-- Optimal closed-loop state-and-mean feedback control
$$\widehat{u}_k = K_k (\widehat{x}_k - \mathbf{E}\widehat{x}_k) +
\overline{K}_k \mathbf{E}\widehat{x}_k.$$ -/
noncomputable def optimalFeedbackControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (k : Fin N) (ω : Ω) : EuclideanSpace ℝ (Fin r) :=
  let xk := optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1
  let exk := ∫ ω', xk ω' ∂P
  (fluctGain A B C D Q QN R h k).toEuclideanLin (xk ω - exk) +
    (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin exk

theorem optimalFeedbackControl_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (k : Fin N) (ω : Ω) :
    optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k ω =
      (fluctGain A B C D Q QN R h k).toEuclideanLin
        (optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1 ω -
          ∫ ω', optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1 ω' ∂P) +
        (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
          (∫ ω', optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ
            k.1 ω' ∂P) :=
  rfl

/-- Optimal closed-loop feedback control for `costFunctional`. -/
noncomputable def stdOptimalFeedbackControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Fin N → Ω → EuclideanSpace ℝ (Fin r) :=
  optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h w ξ

theorem stdOptimalFeedbackControl_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ =
      optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) h w ξ :=
  rfl

/-- `stateTrajectory` driven by `optimalFeedbackControl` coincides identically with
`optimalStateTrajectory` for all $k \le N$. -/
theorem stateTrajectory_optimalFeedbackControl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    stateTrajectory P A Abar B C Cbar D w ξ
      (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ) k =
      optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N
    · ext ω j
      rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ _ hk ω]
      simp only [optimalStateTrajectory, hk, ↓reduceDIte, optimalFeedbackControl_def, ih]
    · rw [stateTrajectory_succ_of_not_lt P A Abar B C Cbar D w ξ _ hk]
      simp [optimalStateTrajectory, hk, ih]

/-- Every state of `optimalStateTrajectory` belongs to $L^2(\Omega, \mathfrak{F}_k,
\mathbb{R}^n)$. -/
theorem inFilteredL2_optimalStateTrajectory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ≤ N) :
    InFilteredL2 P ℱ k
      (optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k) := by
  induction k with
  | zero =>
    simpa [optimalStateTrajectory] using inFilteredL2_const P ℱ 0 ξ
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have hxk := ih hk_lt.le
    let idx : Fin N := ⟨k, hk_lt⟩
    let xk := optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k
    let exk := ∫ ω', xk ω' ∂P
    let Kk := fluctGain A B C D Q QN R h idx
    let Kbark := meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h idx
    have huk : InFilteredL2 P ℱ k
        (fun ω ↦ Kk.toEuclideanLin (xk ω - exk) + Kbark.toEuclideanLin exk) :=
      ((hxk.sub (inFilteredL2_const P ℱ k exk)).toEuclideanLin Kk).add
        (inFilteredL2_const P ℱ k (Kbark.toEuclideanLin exk))
    have hdrift_k : InFilteredL2 P ℱ k
        (fun ω ↦ (A idx).toEuclideanLin (xk ω) + (Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin
            (Kk.toEuclideanLin (xk ω - exk) + Kbark.toEuclideanLin exk)) :=
      ((hxk.toEuclideanLin (A idx)).add (inFilteredL2_const P ℱ k _)).add
        (huk.toEuclideanLin (B idx))
    have hdrift_succ : InFilteredL2 P ℱ (k + 1) _ :=
      ⟨hdrift_k.1.mono (ℱ.mono (Nat.le_succ k)), hdrift_k.2⟩
    have hdiff_k : InFilteredL2 P ℱ k
        (fun ω ↦ (C idx).toEuclideanLin (xk ω) + (Cbar idx).toEuclideanLin exk +
          (D idx).toEuclideanLin
            (Kk.toEuclideanLin (xk ω - exk) + Kbark.toEuclideanLin exk)) :=
      ((hxk.toEuclideanLin (C idx)).add (inFilteredL2_const P ℱ k _)).add
        (huk.toEuclideanLin (D idx))
    have hdiff_succ := inFilteredL2_smul_scalarNoise hw hk_lt hdiff_k
    have heq : optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ (k + 1) =
        fun ω ↦ ((A idx).toEuclideanLin (xk ω) + (Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin
            (Kk.toEuclideanLin (xk ω - exk) + Kbark.toEuclideanLin exk)) +
          w (k + 1) ω • ((C idx).toEuclideanLin (xk ω) + (Cbar idx).toEuclideanLin exk +
            (D idx).toEuclideanLin
              (Kk.toEuclideanLin (xk ω - exk) + Kbark.toEuclideanLin exk)) := by
      funext ω
      simp only [optimalStateTrajectory, hk_lt, ↓reduceDIte]
      rfl
    rw [heq]
    exact hdrift_succ.add hdiff_succ

/-- Admissibility of `optimalFeedbackControl`. -/
theorem isAdmissibleControl_optimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleControl P ℱ N r
      (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ) := by
  intro k
  have hxk := inFilteredL2_optimalStateTrajectory A Abar B C Cbar D Q Qbar QN QbarN R Rbar hw
    ξ k.2.le
  let xk := optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1
  let exk := ∫ ω', xk ω' ∂P
  exact ((hxk.sub (inFilteredL2_const P ℱ k.1 exk)).toEuclideanLin _).add
    (inFilteredL2_const P ℱ k.1 _)

/-- Admissibility of `stdOptimalFeedbackControl`. -/
theorem isAdmissibleControl_stdOptimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleControl P ℱ N r
      (stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ) :=
  isAdmissibleControl_optimalFeedbackControl A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) hw ξ

private lemma integral_optimalFeedbackControl_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) (k : Fin N) :
    let xhat := optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1
    ∫ ω, optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k ω ∂P =
      (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
        (∫ ω', xhat ω' ∂P) := by
  let xhat := optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1
  let exhat := ∫ ω', xhat ω' ∂P
  have hxhat := inFilteredL2_optimalStateTrajectory A Abar B C Cbar D Q Qbar QN QbarN R Rbar hw
    ξ k.2.le
  let Kk := fluctGain A B C D Q QN R h k
  let Kbark := meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k
  have hfluct_int : Integrable (fun ω ↦ xhat ω - exhat) P :=
    (hxhat.sub (inFilteredL2_const P ℱ k.1 exhat)).integrable
  have hint1 : Integrable (fun ω ↦ Kk.toEuclideanLin (xhat ω - exhat)) P :=
    ((hxhat.sub (inFilteredL2_const P ℱ k.1 exhat)).toEuclideanLin Kk).integrable
  dsimp only [optimalFeedbackControl]
  rw [integral_add hint1 (integrable_const _),
    integral_toEuclideanLin Kk hfluct_int,
    integral_fluct_eq_zero hxhat.integrable, map_zero, zero_add, integral_const, probReal_univ,
    one_smul]

/-- Optimal value identity $J_{\mathrm{ext}}(\widehat{u}) = \xi^{\intercal} \Pi_0 \xi$. -/
theorem extendedCostFunctional_optimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ
      (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ) =
      symmQuadForm (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h 0) ξ := by
  have hu := isAdmissibleControl_optimalFeedbackControl A Abar B C Cbar D Q Qbar QN QbarN R Rbar
    hw ξ
  rw [extendedCostFunctional_eq_riccati_add_sq hh A Abar B C Cbar D hJ hw ξ hu]
  suffices hzero : (∑ k : Fin N,
      ((∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
          ((optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k ω -
            ∫ ω', optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k ω' ∂P) -
            (fluctGain A B C D Q QN R h k).toEuclideanLin
              (stateTrajectory P A Abar B C Cbar D w ξ
                (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ) k.1 ω -
               ∫ ω', stateTrajectory P A Abar B C Cbar D w ξ
                (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ)
                  k.1 ω' ∂P)) ∂P) +
       symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
         ((∫ ω', optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k ω' ∂P) -
           (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
             (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ
               (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ)
                 k.1 ω' ∂P)))) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [stateTrajectory_optimalFeedbackControl,
    integral_optimalFeedbackControl_eq A Abar B C Cbar D Q Qbar QN QbarN R Rbar hw ξ k]
  simp [optimalFeedbackControl_def]

/-- Global optimality of `optimalFeedbackControl` for `extendedCostFunctional` under `AssumptionJ`
and $h \ge 0$. -/
theorem isExtendedOptimalControl_optimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    IsExtendedOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ
      (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ) := by
  refine ⟨isAdmissibleControl_optimalFeedbackControl A Abar B C Cbar D Q Qbar QN QbarN R Rbar hw ξ,
    fun u hu ↦ ?_⟩
  rw [extendedCostFunctional_optimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ,
    extendedCostFunctional_eq_riccati_add_sq hh A Abar B C Cbar D hJ hw ξ hu]
  suffices hnonneg : 0 ≤ ∑ k : Fin N,
      ((∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
          ((u k ω - ∫ ω', u k ω' ∂P) -
            (fluctGain A B C D Q QN R h k).toEuclideanLin
              (stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω -
                ∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω' ∂P)) ∂P) +
       symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
         ((∫ ω', u k ω' ∂P) -
           (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
             (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω' ∂P))) by
    linarith
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · refine integral_nonneg fun ω ↦ ?_
    exact symmQuadForm_nonneg (posDef_fluctHessian A B C D hJ hh k).posSemidef _
  · exact symmQuadForm_nonneg (posDef_meanHessian A Abar B C Cbar D hJ hh k).posSemidef _

/-- Optimal value identity $J(\widehat{u}) = \xi^{\intercal} \Pi_0 \xi$ for `costFunctional`. -/
theorem costFunctional_stdOptimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ
      (stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ) =
      symmQuadForm (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h 0) ξ := by
  have hJ_std : AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1
  simpa [stdOptimalFeedbackControl_def, stdMeanRiccati_def] using
    extendedCostFunctional_optimalFeedbackControl hh A Abar B C Cbar D hJ_std hw ξ

/-- Sharp repaired main optimality theorem for Problem `(MF-LQ)`: under `AssumptionJ` and $h \ge 0$,
`stdOptimalFeedbackControl` globally minimizes `costFunctional` over all admissible controls. -/
theorem isOptimalControl_stdOptimalFeedbackControl {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} (hh : 0 ≤ h)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ
      (stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ) := by
  have hJ_std : AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1
  simpa [stdOptimalFeedbackControl] using
    isExtendedOptimalControl_optimalFeedbackControl hh A Abar B C Cbar D hJ_std hw ξ

private lemma stateTrajectory_ae_eq_of_control_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    {u v : Fin N → Ω → EuclideanSpace ℝ (Fin r)}
    (huv : ∀ k : Fin N, u k =ᵐ[P] v k) :
    ∀ k ≤ N,
      stateTrajectory P A Abar B C Cbar D w ξ u k =ᵐ[P]
        stateTrajectory P A Abar B C Cbar D w ξ v k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have ih_k := ih hk_lt.le
    have hex_eq : ∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k ω' ∂P =
        ∫ ω', stateTrajectory P A Abar B C Cbar D w ξ v k ω' ∂P :=
      integral_congr_ae ih_k
    let idx : Fin N := ⟨k, hk_lt⟩
    filter_upwards [ih_k, huv idx] with ω hx_eq hu_eq
    rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ u hk_lt ω,
      stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ v hk_lt ω, hx_eq, hu_eq, hex_eq]

private lemma extendedCostFunctional_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    {u v : Fin N → Ω → EuclideanSpace ℝ (Fin r)}
    (huv : ∀ k : Fin N, u k =ᵐ[P] v k) :
    extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ u =
      extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ v := by
  have hx := stateTrajectory_ae_eq_of_control_ae_eq P A Abar B C Cbar D w ξ huv
  rw [extendedCostFunctional_def, extendedCostFunctional_def]
  have hterm : (∫ ω, symmQuadForm QN (stateTrajectory P A Abar B C Cbar D w ξ u N ω) ∂P) =
      ∫ ω, symmQuadForm QN (stateTrajectory P A Abar B C Cbar D w ξ v N ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hx N le_rfl] with ω hω
    rw [hω]
  have hterm_mean : symmQuadForm QbarN (∫ ω, stateTrajectory P A Abar B C Cbar D w ξ u N ω ∂P) =
      symmQuadForm QbarN (∫ ω, stateTrajectory P A Abar B C Cbar D w ξ v N ω ∂P) := by
    rw [integral_congr_ae (hx N le_rfl)]
  have hrun : (∫ ω, (∑ k : Fin N,
        (symmQuadForm (Q k) (stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω) +
         symmQuadForm (Qbar k) (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω' ∂P) +
         symmQuadForm (R k) (u k ω) +
         symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P))) ∂P) =
      ∫ ω, (∑ k : Fin N,
        (symmQuadForm (Q k) (stateTrajectory P A Abar B C Cbar D w ξ v k.1 ω) +
         symmQuadForm (Qbar k) (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ v k.1 ω' ∂P) +
         symmQuadForm (R k) (v k ω) +
         symmQuadForm (Rbar k) (∫ ω', v k ω' ∂P))) ∂P := by
    refine integral_congr_ae ?_
    have hall_u : ∀ᵐ ω ∂P, ∀ k : Fin N, u k ω = v k ω := ae_all_iff.mpr huv
    have hall_x : ∀ᵐ ω ∂P, ∀ k : Fin N,
        stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω =
          stateTrajectory P A Abar B C Cbar D w ξ v k.1 ω :=
      ae_all_iff.mpr fun k ↦ hx k.1 k.2.le
    filter_upwards [hall_u, hall_x] with ω huω hxω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hxω k, huω k, integral_congr_ae (hx k.1 k.2.le), integral_congr_ae (huv k)]
  rw [hterm, hterm_mean, hrun]

/-- Necessary and sufficient almost-everywhere characterization of optimal controls for
`extendedCostFunctional`: an admissible control $u$ is optimal if and only if $u_k =^{\mathrm{a.e.}}
\widehat{u}_k$ for every $k \in \mathrm{Fin}\ N$. -/
theorem isExtendedOptimalControl_iff_ae_eq_optimalFeedbackControl {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {h : ℝ} (hh : 0 ≤ h) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    IsExtendedOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ u ↔
      IsAdmissibleControl P ℱ N r u ∧
        ∀ k : Fin N, u k =ᵐ[P]
          optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k := by
  let uhat := optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ
  have huhat_opt := isExtendedOptimalControl_optimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ
  constructor
  · intro hopt
    refine ⟨hopt.1, ?_⟩
    have hcost_eq : extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ u =
        symmQuadForm (meanRiccati A Abar B C Cbar D Q Qbar QN QbarN R Rbar h 0) ξ := by
      apply le_antisymm
      · rw [← extendedCostFunctional_optimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ]
        exact hopt.2 uhat huhat_opt.1
      · rw [← extendedCostFunctional_optimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ]
        exact huhat_opt.2 u hopt.1
    let x := stateTrajectory P A Abar B C Cbar D w ξ u
    have hdecomp := extendedCostFunctional_eq_riccati_add_sq hh A Abar B C Cbar D hJ hw ξ hopt.1
    dsimp only at hdecomp
    have hsum_zero : (∑ k : Fin N,
        ((∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
            ((u k ω - ∫ ω', u k ω' ∂P) -
              (fluctGain A B C D Q QN R h k).toEuclideanLin
                (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P) +
         symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
           ((∫ ω', u k ω' ∂P) -
             (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
               (∫ ω', x k.1 ω' ∂P)))) = 0 := by
      linarith [hcost_eq, hdecomp]
    have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
            ((u k ω - ∫ ω', u k ω' ∂P) -
              (fluctGain A B C D Q QN R h k).toEuclideanLin
                (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P) +
         symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
           ((∫ ω', u k ω' ∂P) -
             (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
               (∫ ω', x k.1 ω' ∂P)) := by
      intro k _
      refine add_nonneg (integral_nonneg fun ω ↦ ?_) ?_
      · exact symmQuadForm_nonneg (posDef_fluctHessian A B C D hJ hh k).posSemidef _
      · exact symmQuadForm_nonneg (posDef_meanHessian A Abar B C Cbar D hJ hh k).posSemidef _
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    have hfb_k : ∀ k : Fin N, u k =ᵐ[P] fun ω ↦
        (fluctGain A B C D Q QN R h k).toEuclideanLin (x k.1 ω - ∫ ω', x k.1 ω' ∂P) +
          (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
            (∫ ω', x k.1 ω' ∂P) := by
      intro k
      have hk0 := hall_zero k (Finset.mem_univ k)
      have hWpos := posDef_fluctHessian A B C D hJ hh k
      have hWbarpos := posDef_meanHessian A Abar B C Cbar D hJ hh k
      have h1_nn : 0 ≤ ∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
          ((u k ω - ∫ ω', u k ω' ∂P) -
            (fluctGain A B C D Q QN R h k).toEuclideanLin
              (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P :=
        integral_nonneg fun ω ↦ symmQuadForm_nonneg hWpos.posSemidef _
      have h2_nn : 0 ≤ symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
          ((∫ ω', u k ω' ∂P) -
            (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
              (∫ ω', x k.1 ω' ∂P)) :=
        symmQuadForm_nonneg hWbarpos.posSemidef _
      have hmean_eq : ∫ ω', u k ω' ∂P =
          (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
            (∫ ω', x k.1 ω' ∂P) := by
        have h2_zero : symmQuadForm (meanHessian A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k)
            ((∫ ω', u k ω' ∂P) -
              (meanGain A Abar B C Cbar D Q Qbar QN QbarN R Rbar h k).toEuclideanLin
                (∫ ω', x k.1 ω' ∂P)) = 0 := by linarith
        exact sub_eq_zero.mp ((symmQuadForm_eq_zero_iff hWbarpos).mp h2_zero)
      have h1_zero : ∫ ω, symmQuadForm (fluctHessian A B C D Q QN R h k)
          ((u k ω - ∫ ω', u k ω' ∂P) -
            (fluctGain A B C D Q QN R h k).toEuclideanLin
              (x k.1 ω - ∫ ω', x k.1 ω' ∂P)) ∂P = 0 := by linarith
      have hxk_l2 : InFilteredL2 P ℱ k.1 (x k.1) :=
        inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hopt.1 k.2.le
      have hres_int : Integrable (fun ω ↦ symmQuadForm (fluctHessian A B C D Q QN R h k)
          ((u k ω - ∫ ω', u k ω' ∂P) -
            (fluctGain A B C D Q QN R h k).toEuclideanLin
              (x k.1 ω - ∫ ω', x k.1 ω' ∂P))) P :=
        integrable_symmQuadForm _
          (((hopt.1 k).sub (inFilteredL2_const P ℱ k.1 _)).sub
            ((hxk_l2.sub (inFilteredL2_const P ℱ k.1 _)).toEuclideanLin _)).2
      have hae_quad_zero : (fun ω ↦ symmQuadForm (fluctHessian A B C D Q QN R h k)
          ((u k ω - ∫ ω', u k ω' ∂P) -
            (fluctGain A B C D Q QN R h k).toEuclideanLin
              (x k.1 ω - ∫ ω', x k.1 ω' ∂P))) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω ↦ symmQuadForm_nonneg hWpos.posSemidef _)
          hres_int).mp h1_zero
      filter_upwards [hae_quad_zero] with ω hω
      have hvec_zero : (u k ω - ∫ ω', u k ω' ∂P) -
          (fluctGain A B C D Q QN R h k).toEuclideanLin (x k.1 ω - ∫ ω', x k.1 ω' ∂P) = 0 :=
        (symmQuadForm_eq_zero_iff hWpos).mp hω
      have hu_sub : u k ω - ∫ ω', u k ω' ∂P =
          (fluctGain A B C D Q QN R h k).toEuclideanLin (x k.1 ω - ∫ ω', x k.1 ω' ∂P) :=
        sub_eq_zero.mp hvec_zero
      rw [← hu_sub, ← hmean_eq, sub_add_cancel]
    -- Forward induction showing x k =ᵐ[P] optimalStateTrajectory k and u k =ᵐ[P] uhat k
    have htraj_ae : ∀ m ≤ N,
        x m =ᵐ[P] optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        have ih_m := ih hm_lt.le
        let idx : Fin N := ⟨m, hm_lt⟩
        have hex_m : ∫ ω', x m ω' ∂P =
            ∫ ω', optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ m ω' ∂P :=
          integral_congr_ae ih_m
        have hu_m : u idx =ᵐ[P] uhat idx := by
          filter_upwards [hfb_k idx, ih_m] with ω hfb hx_eq
          dsimp only [uhat]
          rw [hfb, optimalFeedbackControl_def, hx_eq, hex_m]
        filter_upwards [ih_m, hu_m] with ω hx_eq hu_eq
        dsimp only [x, uhat] at hx_eq hu_eq hex_m ⊢
        rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ u hm_lt ω,
          ← stateTrajectory_optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ
            (m + 1),
          stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ
            (optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ) hm_lt ω,
          stateTrajectory_optimalFeedbackControl P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ m,
          hx_eq, hu_eq, hex_m]
    intro k
    have hxk_ae := htraj_ae k.1 k.2.le
    have hexk_eq : ∫ ω', x k.1 ω' ∂P =
        ∫ ω', optimalStateTrajectory P A Abar B C Cbar D Q Qbar QN QbarN R Rbar h w ξ k.1 ω' ∂P :=
      integral_congr_ae hxk_ae
    filter_upwards [hfb_k k, hxk_ae] with ω hfb hx_eq
    rw [hfb, optimalFeedbackControl_def, hx_eq, hexk_eq]
  · rintro ⟨hu_adm, huv⟩
    refine ⟨hu_adm, fun v hv ↦ ?_⟩
    rw [extendedCostFunctional_eq_of_ae_eq P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ huv]
    exact huhat_opt.2 v hv

/-- Necessary and sufficient almost-everywhere characterization of optimal controls for
`costFunctional`. -/
theorem isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {h : ℝ} (hh : 0 ≤ h) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u ↔
      IsAdmissibleControl P ℱ N r u ∧
        ∀ k : Fin N, u k =ᵐ[P]
          stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ k := by
  have hJ_std : AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
    assumptionJ_of_zero_terminal_and_control_mean hJ.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1
  simpa [stdOptimalFeedbackControl] using
    isExtendedOptimalControl_iff_ae_eq_optimalFeedbackControl hh A Abar B C Cbar D hJ_std hw ξ u

/-- Combined existence and almost-everywhere uniqueness theorem for Problem `(MF-LQ)`. -/
theorem existsUnique_ae_optimalControl_mfLQ {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {h : ℝ} (hh : 0 ≤ h) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ uhat : Fin N → Ω → EuclideanSpace ℝ (Fin r),
      IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ uhat ∧
      (∀ k ≤ N, (fluctRiccati A B C D Q QN R h k).PosSemidef ∧
        (stdMeanRiccati A Abar B C Cbar D Q Qbar QN R h k).PosSemidef) ∧
      (∀ u : Fin N → Ω → EuclideanSpace ℝ (Fin r),
        IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ u →
          ∀ k : Fin N, u k =ᵐ[P] uhat k) := by
  refine ⟨stdOptimalFeedbackControl P A Abar B C Cbar D Q Qbar QN R h w ξ,
    isOptimalControl_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ,
    fun k _ ↦ ⟨posSemidef_fluctRiccati A B C D hJ hh k,
      posSemidef_stdMeanRiccati A Abar B C Cbar D hJ hh k⟩,
    fun u hu ↦
      ((isOptimalControl_iff_ae_eq_stdOptimalFeedbackControl hh A Abar B C Cbar D hJ hw ξ u).mp
        hu).2⟩

/-! ### Classical non-mean-field reduction -/

/-- When $\overline{A}_k = 0$, $\overline{C}_k = 0$, and $\overline{Q}_k = 0$, the mean-field
feedback law `stdOptimalFeedbackControl` collapses to pure linear state feedback
$\widehat{u}_k = K_k \widehat{x}_k$. -/
theorem stdOptimalFeedbackControl_classical_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (h : ℝ) (w : ℕ → Ω → ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (k : Fin N) (ω : Ω) :
    stdOptimalFeedbackControl P A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN R h w ξ k ω =
      let xhat := stateTrajectory P A (fun _ ↦ 0) B C (fun _ ↦ 0) D w ξ
        (stdOptimalFeedbackControl P A (fun _ ↦ 0) B C (fun _ ↦ 0) D Q (fun _ ↦ 0) QN R h w ξ)
      (fluctGain A B C D Q QN R h k).toEuclideanLin (xhat k.1 ω) := by
  dsimp only [stdOptimalFeedbackControl]
  rw [stateTrajectory_optimalFeedbackControl, optimalFeedbackControl_def,
    meanGain_eq_fluctGain_of_zero_meanField, ← map_add, sub_add_cancel]

end Papers.arxiv_2210_01804
