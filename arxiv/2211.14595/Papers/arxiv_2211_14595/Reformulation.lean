module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengang Zhong, Ehecatl Antonio del Rio-Chanona, and Panagiotis Petsagkourakis, "Tube-based
Distributionally Robust Model Predictive Control for Nonlinear Process Systems via Linearization",
arXiv:2211.14595 (v1), https://arxiv.org/abs/2211.14595. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2211_14595.Defs
public import Papers.arxiv_2211_14595.Linearization

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tractable Conic and Linear Reformulation of Tube-Based DRMPC

Formalization of Section 4.2 (Assumption 3 and Theorem 1, Eqs. `\eqref{eq:approx_prob}`,
`\eqref{eq:seq_lin_MPC}`,
`\eqref{eq:input_reform1}`--`\eqref{eq:state_feasible}`) of Zhong, del Rio-Chanona, and
Petsagkourakis (`arXiv:2211.14595v1`).

## Main declarations

- **Zero-mean finite-variance disturbance and objective reformulation**:
  `Papers.arxiv_2211_14595.IsZeroMeanFiniteVarDisturbance`,
  `Papers.arxiv_2211_14595.tubeApproxExpectedObj`,
  `Papers.arxiv_2211_14595.tubeConicDetObj`,
  `Papers.arxiv_2211_14595.tubeErrorVarianceConst`,
  `Papers.arxiv_2211_14595.tubeApproxExpectedObj_eq_det_add_const`,
  `Papers.arxiv_2211_14595.tubeApproxExpectedObj_le_iff`.
- **Input and state dual constraint reformulations**:
  `Papers.arxiv_2211_14595.inputDualLhsVec`,
  `Papers.arxiv_2211_14595.worstCaseInputConstraint_iff_dual`,
  `Papers.arxiv_2211_14595.sSup_worstCaseInputConstraint_iff_dual`,
  `Papers.arxiv_2211_14595.stateDualVec`,
  `Papers.arxiv_2211_14595.drStateConstraint_iff_conicDual`.
- **Main Theorem 1**:
  `Papers.arxiv_2211_14595.IsApproxTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.IsConicTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.IsConicTubeDrmpcTupleFeasible`,
  `Papers.arxiv_2211_14595.exact_reformulation_feasible_iff`,
  `Papers.arxiv_2211_14595.exact_reformulation_tuple_feasible_iff`,
  `Papers.arxiv_2211_14595.exact_reformulation_optimal_iff`,
  `Papers.arxiv_2211_14595.exact_reformulation_tuple_optimal_iff`,
  `Papers.arxiv_2211_14595.exact_reformulation_optVal_eq`.

## Source correspondence

All references are to `main.tex` (`arXiv:2211.14595v1`):

- Assumption 3 (`\label{asp:iid}`, lines 442--446) and Proof Part 1 (line 514):
  `Papers.arxiv_2211_14595.IsZeroMeanFiniteVarDisturbance`,
  `Papers.arxiv_2211_14595.tubeApproxExpectedObj`,
  `Papers.arxiv_2211_14595.tubeConicDetObj`,
  `Papers.arxiv_2211_14595.tubeErrorVarianceConst`,
  `Papers.arxiv_2211_14595.tubeApproxExpectedObj_eq_det_add_const`.
- Proof Part 2, Eqs. `\eqref{eq:input_reform1}`--`\eqref{eq:input_reform2}` (lines 517--533):
  `Papers.arxiv_2211_14595.inputDualLhsVec`,
  `Papers.arxiv_2211_14595.worstCaseInputConstraint_iff_dual`,
  `Papers.arxiv_2211_14595.sSup_worstCaseInputConstraint_iff_dual`.
- Proof Part 3, Eqs. `\eqref{eq:state_constraints_reform}`--`\eqref{eq:state_feasible}`
  (lines 534--571):
  `Papers.arxiv_2211_14595.stateDualVec`,
  `Papers.arxiv_2211_14595.drStateConstraint_iff_conicDual`.
- Theorem 1 (`\label{th:exact_reform}`, Eq. `\eqref{eq:seq_lin_MPC}`, lines 450--511 and 574):
  `Papers.arxiv_2211_14595.IsApproxTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.IsConicTubeDrmpcFeasible`,
  `Papers.arxiv_2211_14595.IsConicTubeDrmpcTupleFeasible`,
  `Papers.arxiv_2211_14595.exact_reformulation_feasible_iff`,
  `Papers.arxiv_2211_14595.exact_reformulation_optimal_iff`,
  `Papers.arxiv_2211_14595.exact_reformulation_optVal_eq`.

## Formalization Notes

- Repaired Theorem 1 uses stage summation `i = 0, ..., N - 1` (retaining
  $v_{0\mid k}^\top R v_{0\mid k}$) and terminal penalty $Q_f$, and omits the duplicate
  $+\delta_k$ in `\eqref{eq:approx_prob}` lines 299 and 305
  (see `README.md#formalization-notes` and `Errata.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_14595

open MeasureTheory
open scoped ENNReal Matrix

/-! ### 1. Zero-mean finite-variance disturbance and expected quadratic objective -/

section ExpectedObjective

/-- Assumption 3: on probability space `(E, P)` identified with
`Fin N × Fin nw → ℝ` via `e`, the horizon disturbance process has finite second moment and zero
expectation `∫ ξ, e ξ ∂P = 0`. -/
def IsZeroMeanFiniteVarDisturbance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (P : Measure E) : Prop :=
  IsProbabilityMeasure P ∧
    Integrable (fun ξ : E ↦ ‖e ξ‖ ^ 2) P ∧
    (∫ ξ : E, e ξ ∂P) = 0

/-- Definitional equality for `Papers.arxiv_2211_14595.IsZeroMeanFiniteVarDisturbance`. -/
theorem isZeroMeanFiniteVarDisturbance_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (P : Measure E) :
    IsZeroMeanFiniteVarDisturbance e P =
      (IsProbabilityMeasure P ∧
        Integrable (fun ξ : E ↦ ‖e ξ‖ ^ 2) P ∧
        (∫ ξ : E, e ξ ∂P) = 0) := rfl

/-- Characterization of `Papers.arxiv_2211_14595.IsZeroMeanFiniteVarDisturbance`. -/
@[simp, grind =]
lemma isZeroMeanFiniteVarDisturbance_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {N nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (P : Measure E) :
    IsZeroMeanFiniteVarDisturbance e P ↔
      IsProbabilityMeasure P ∧
        Integrable (fun ξ : E ↦ ‖e ξ‖ ^ 2) P ∧
        (∫ ξ : E, e ξ ∂P) = 0 := Iff.rfl

private lemma integrable_finset_sum_univ {E ι : Type*} [MeasurableSpace E]
    {P : Measure E} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i : ι, Integrable (f i) P) :
    Integrable (fun ξ : E ↦ ∑ i ∈ s, f i ξ) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ : E ↦ ∑ i ∈ insert a t, f i ξ) =
        fun ξ : E ↦ f a ξ + ∑ i ∈ t, f i ξ := by
      ext ξ
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a).add ih

private lemma integrable_sum_univ {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {P : Measure E} {f : ι → E → ℝ} (hf : ∀ i : ι, Integrable (f i) P) :
    Integrable (fun ξ : E ↦ ∑ i : ι, f i ξ) P :=
  integrable_finset_sum_univ Finset.univ hf

private lemma integral_sum_univ {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {P : Measure E} {f : ι → E → ℝ} (hf : ∀ i : ι, Integrable (f i) P) :
    (∫ ξ : E, ∑ i : ι, f i ξ ∂P) = ∑ i : ι, ∫ ξ : E, f i ξ ∂P := by
  classical
  have hgen : ∀ s : Finset ι,
      (∫ ξ : E, ∑ i ∈ s, f i ξ ∂P) = ∑ i ∈ s, ∫ ξ : E, f i ξ ∂P := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun ξ : E ↦ ∑ i ∈ insert a s, f i ξ) =
          fun ξ : E ↦ f a ξ + ∑ i ∈ s, f i ξ := by
        ext ξ
        exact Finset.sum_insert ha
      rw [heq, integral_add (hf a) (integrable_finset_sum_univ s hf), ih, Finset.sum_insert ha]
  exact hgen Finset.univ

private lemma stackVec_stepDisturbance_eq {N nw : ℕ} (η : Fin N × Fin nw → ℝ) :
    Matrix.stackVec (fun m : Fin N ↦ stepDisturbance η m.1) = η := by
  ext ⟨m, c⟩
  simp

private lemma errorTubeState_stepDisturbance_eq_mulVec {nx nw : ℕ} (N : ℕ)
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (η : Fin N × Fin nw → ℝ) {i : ℕ} (hi : i ≤ N) :
    errorTubeState Acl D (stepDisturbance η) i =
      disturbanceStateConvBlock N Acl D ⟨i, Nat.lt_succ_of_le hi⟩ *ᵥ η := by
  rw [errorTubeState_eq_disturbanceStateConvBlock_mulVec N Acl D (stepDisturbance η) hi,
    stackVec_stepDisturbance_eq]

private lemma integrable_e_of_zeroMeanFiniteVar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) :
    Integrable e P := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  have : OpensMeasurableSpace E := inferInstance
  have : IsProbabilityMeasure P := hP.1
  refine (hP.2.1.add (integrable_const (1 : ℝ))).mono'
    e.toContinuousLinearMap.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.add_apply]
  nlinarith [norm_nonneg (e ξ)]

private lemma integrable_coord_of_zeroMeanFiniteVar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) (q : Fin N × Fin nw) :
    Integrable (fun ξ : E ↦ e ξ q) P :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nw ↦ ℝ) q).integrable_comp
    (integrable_e_of_zeroMeanFiniteVar hP)

private lemma integral_coord_eq_zero_of_zeroMeanFiniteVar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) (q : Fin N × Fin nw) :
    (∫ ξ : E, e ξ q ∂P) = 0 := by
  have hcomp := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N × Fin nw ↦ ℝ) q).integral_comp_comm
    (integrable_e_of_zeroMeanFiniteVar hP)
  change (∫ ξ : E, e ξ q ∂P) = (∫ ξ : E, e ξ ∂P) q at hcomp
  rw [hcomp, hP.2.2, Pi.zero_apply]

private lemma integrable_coord_mul_coord_of_zeroMeanFiniteVar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) (q₁ q₂ : Fin N × Fin nw) :
    Integrable (fun ξ : E ↦ e ξ q₁ * e ξ q₂) P := by
  have : FiniteDimensional ℝ E := e.symm.finiteDimensional
  have : SecondCountableTopology E := inferInstance
  have : OpensMeasurableSpace E := inferInstance
  have hcont : Continuous (fun ξ : E ↦ e ξ q₁ * e ξ q₂) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nw ↦ ℝ) q₁).comp
      e.toContinuousLinearMap).continuous.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin nw ↦ ℝ) q₂).comp
        e.toContinuousLinearMap).continuous
  refine hP.2.1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  have h1 : |e ξ q₁| ≤ ‖e ξ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (e ξ) q₁
  have h2 : |e ξ q₂| ≤ ‖e ξ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (e ξ) q₂
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

private lemma integrable_linear_mulVec_coord_of_zeroMeanFiniteVar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P)
    (M : Matrix (Fin nx) (Fin N × Fin nw) ℝ) (y : Fin nx → ℝ) :
    Integrable (fun ξ : E ↦ y ⬝ᵥ (M *ᵥ e ξ)) P := by
  have heq : (fun ξ : E ↦ y ⬝ᵥ (M *ᵥ e ξ)) =
      fun ξ : E ↦ ∑ r : Fin nx, ∑ q : Fin N × Fin nw, (y r * M r q) * e ξ q := by
    ext ξ
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [heq]
  exact integrable_sum_univ fun r ↦
    integrable_sum_univ fun q ↦
      (integrable_coord_of_zeroMeanFiniteVar hP q).const_mul _

private lemma integral_linear_mulVec_coord_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P)
    (M : Matrix (Fin nx) (Fin N × Fin nw) ℝ) (y : Fin nx → ℝ) :
    (∫ ξ : E, y ⬝ᵥ (M *ᵥ e ξ) ∂P) = 0 := by
  have heq : (fun ξ : E ↦ y ⬝ᵥ (M *ᵥ e ξ)) =
      fun ξ : E ↦ ∑ r : Fin nx, ∑ q : Fin N × Fin nw, (y r * M r q) * e ξ q := by
    ext ξ
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [heq, integral_sum_univ fun r ↦
    integrable_sum_univ fun q ↦
      (integrable_coord_of_zeroMeanFiniteVar hP q).const_mul _]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [integral_sum_univ fun q ↦
    (integrable_coord_of_zeroMeanFiniteVar hP q).const_mul _]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [integral_const_mul, integral_coord_eq_zero_of_zeroMeanFiniteVar hP q, mul_zero]

private lemma integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P)
    (M : Matrix (Fin nx) (Fin nx) ℝ) (C : Matrix (Fin nx) (Fin N × Fin nw) ℝ) :
    Integrable (fun ξ : E ↦ quadForm M (C *ᵥ e ξ)) P := by
  have heq : (fun ξ : E ↦ quadForm M (C *ᵥ e ξ)) =
      fun ξ : E ↦ ∑ r : Fin nx, ∑ s : Fin nx, ∑ q₁ : Fin N × Fin nw, ∑ q₂ : Fin N × Fin nw,
        (C r q₁ * (M r s * C s q₂)) * (e ξ q₁ * e ξ q₂) := by
    ext ξ
    simp only [quadForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by ring
  rw [heq]
  exact integrable_sum_univ (ι := Fin nx) fun r ↦
    integrable_sum_univ (ι := Fin nx) fun s ↦
      integrable_sum_univ (ι := Fin N × Fin nw) fun q₁ ↦
        integrable_sum_univ (ι := Fin N × Fin nw) fun q₂ ↦
          (integrable_coord_mul_coord_of_zeroMeanFiniteVar hP q₁ q₂).const_mul _

/-- Expected finite-horizon quadratic objective of the tube-based approximated DRMPC problem
(Eq. `\eqref{eq:approx_prob}` and Section 4.2, line 422):
`E_P [∑_{i=0}^{N-1} (‖z_i + e_i‖_Q^2 + ‖v_i + K e_i‖_R^2) + ‖z_N + e_N‖_{Qf}^2]`. -/
def tubeApproxExpectedObj {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) (P : Measure E) : ℝ :=
  ∫ ξ : E,
    ((∑ i : Fin N,
        (quadForm Q (z i.1 + errorTubeState Acl D (stepDisturbance (e ξ)) i.1) +
          quadForm R (v i.1 + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1))) +
      quadForm Qf (z N + errorTubeState Acl D (stepDisturbance (e ξ)) N)) ∂P

/-- Definitional equality for `Papers.arxiv_2211_14595.tubeApproxExpectedObj`. -/
theorem tubeApproxExpectedObj_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) (P : Measure E) :
    tubeApproxExpectedObj e Acl D K Q R Qf z v P =
      ∫ ξ : E,
        ((∑ i : Fin N,
            (quadForm Q (z i.1 + errorTubeState Acl D (stepDisturbance (e ξ)) i.1) +
              quadForm R (v i.1 + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1))) +
          quadForm Qf (z N + errorTubeState Acl D (stepDisturbance (e ξ)) N)) ∂P := rfl

/-- Deterministic nominal quadratic objective for the conic reformulation (repaired Eq.
`\eqref{eq:seq_lin_MPC}`): `∑_{i=0}^{N-1} (z_i^T Q z_i + v_i^T R v_i) + z_N^T Qf z_N`. -/
def tubeConicDetObj {nx nu : ℕ} (N : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : ℝ :=
  (∑ i : Fin N, (quadForm Q (z i.1) + quadForm R (v i.1))) + quadForm Qf (z N)

/-- Definitional equality for `Papers.arxiv_2211_14595.tubeConicDetObj`. -/
theorem tubeConicDetObj_def {nx nu : ℕ} (N : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    tubeConicDetObj N Q R Qf z v =
      (∑ i : Fin N, (quadForm Q (z i.1) + quadForm R (v i.1))) + quadForm Qf (z N) := rfl

/-- Evaluation formula for `Papers.arxiv_2211_14595.tubeConicDetObj`. -/
@[simp, grind =]
lemma tubeConicDetObj_apply {nx nu : ℕ} (N : ℕ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ) (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    tubeConicDetObj N Q R Qf z v =
      (∑ i : Fin N, (quadForm Q (z i.1) + quadForm R (v i.1))) + quadForm Qf (z N) := rfl

/-- Decision-independent error-covariance expectation constant `c(P)` in Proof Part 1 of
Theorem 1 (`main.tex`, line 514):
`E_P [∑_{i=0}^{N-1} (‖e_i‖_Q^2 + ‖K e_i‖_R^2) + ‖e_N‖_{Qf}^2]`. -/
def tubeErrorVarianceConst {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (P : Measure E) : ℝ :=
  ∫ ξ : E,
    ((∑ i : Fin N,
        (quadForm Q (errorTubeState Acl D (stepDisturbance (e ξ)) i.1) +
          quadForm R (K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1))) +
      quadForm Qf (errorTubeState Acl D (stepDisturbance (e ξ)) N)) ∂P

/-- Definitional equality for `Papers.arxiv_2211_14595.tubeErrorVarianceConst`. -/
theorem tubeErrorVarianceConst_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] {N nx nu nw : ℕ} (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (P : Measure E) :
    tubeErrorVarianceConst e Acl D K Q R Qf P =
      ∫ ξ : E,
        ((∑ i : Fin N,
            (quadForm Q (errorTubeState Acl D (stepDisturbance (e ξ)) i.1) +
              quadForm R (K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1))) +
          quadForm Qf (errorTubeState Acl D (stepDisturbance (e ξ)) N)) ∂P := rfl

private lemma quadForm_add_decomp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    quadForm M (x + y) =
      quadForm M x + (x ⬝ᵥ (M *ᵥ y) + (M *ᵥ x) ⬝ᵥ y) + quadForm M y := by
  rw [quadForm_add, dotProduct_comm y (M *ᵥ x)]
  ring

private lemma integrable_quadForm_shift_block {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P)
    (M : Matrix (Fin nx) (Fin nx) ℝ) (C : Matrix (Fin nx) (Fin N × Fin nw) ℝ)
    (x : Fin nx → ℝ) :
    Integrable (fun ξ : E ↦ quadForm M (x + C *ᵥ e ξ)) P := by
  have : IsProbabilityMeasure P := hP.1
  have heq : (fun ξ : E ↦ quadForm M (x + C *ᵥ e ξ)) =
      fun ξ : E ↦ quadForm M x + (x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ)) +
        quadForm M (C *ᵥ e ξ) := by
    ext ξ
    rw [quadForm_add_decomp, Matrix.mulVec_mulVec]
  rw [heq]
  have h1 : Integrable (fun ξ : E ↦ x ⬝ᵥ ((M * C) *ᵥ e ξ)) P :=
    integrable_linear_mulVec_coord_of_zeroMeanFiniteVar hP (M * C) x
  have h2 : Integrable (fun ξ : E ↦ (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ)) P :=
    integrable_linear_mulVec_coord_of_zeroMeanFiniteVar hP C (M *ᵥ x)
  have h3 : Integrable (fun ξ : E ↦ quadForm M (C *ᵥ e ξ)) P :=
    integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP M C
  exact ((integrable_const (quadForm M x)).add (h1.add h2)).add h3

private lemma integral_quadForm_shift_block {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nw : ℕ}
    {e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ)} {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P)
    (M : Matrix (Fin nx) (Fin nx) ℝ) (C : Matrix (Fin nx) (Fin N × Fin nw) ℝ)
    (x : Fin nx → ℝ) :
    (∫ ξ : E, quadForm M (x + C *ᵥ e ξ) ∂P) =
      quadForm M x + ∫ ξ : E, quadForm M (C *ᵥ e ξ) ∂P := by
  have : IsProbabilityMeasure P := hP.1
  have heq : (fun ξ : E ↦ quadForm M (x + C *ᵥ e ξ)) =
      fun ξ : E ↦ quadForm M x + (x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ)) +
        quadForm M (C *ᵥ e ξ) := by
    ext ξ
    rw [quadForm_add_decomp, Matrix.mulVec_mulVec]
  rw [heq]
  have h1 : Integrable (fun ξ : E ↦ x ⬝ᵥ ((M * C) *ᵥ e ξ)) P :=
    integrable_linear_mulVec_coord_of_zeroMeanFiniteVar hP (M * C) x
  have h2 : Integrable (fun ξ : E ↦ (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ)) P :=
    integrable_linear_mulVec_coord_of_zeroMeanFiniteVar hP C (M *ᵥ x)
  have h3 : Integrable (fun ξ : E ↦ quadForm M (C *ᵥ e ξ)) P :=
    integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP M C
  have h12 : Integrable (fun ξ : E ↦ x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ)) P :=
    h1.add h2
  have h012 : Integrable
      (fun ξ : E ↦ quadForm M x + (x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ))) P :=
    (integrable_const (quadForm M x)).add h12
  change (∫ ξ : E,
      (quadForm M x + (x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ))) +
        quadForm M (C *ᵥ e ξ) ∂P) = _
  rw [integral_add h012 h3]
  change (∫ ξ : E, quadForm M x + (x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ)) ∂P) +
      (∫ ξ : E, quadForm M (C *ᵥ e ξ) ∂P) = _
  rw [integral_add (integrable_const (quadForm M x)) h12]
  change (∫ _ : E, quadForm M x ∂P) +
      (∫ ξ : E, x ⬝ᵥ ((M * C) *ᵥ e ξ) + (M *ᵥ x) ⬝ᵥ (C *ᵥ e ξ) ∂P) +
      (∫ ξ : E, quadForm M (C *ᵥ e ξ) ∂P) = _
  rw [integral_add h1 h2, integral_linear_mulVec_coord_eq_zero hP (M * C) x,
    integral_linear_mulVec_coord_eq_zero hP C (M *ᵥ x)]
  simp

/-- **Expected quadratic objective decomposition (Theorem 1, Proof Part 1, `main.tex` line 514)**:
under Assumption 3 (`IsZeroMeanFiniteVarDisturbance e P`), for arbitrary cost matrices `Q, R, Qf`
and nominal trajectories `z, v`, the expected quadratic cost equals the deterministic nominal
quadratic cost `tubeConicDetObj N Q R Qf z v` plus the decision-independent disturbance covariance
constant `tubeErrorVarianceConst e Acl D K Q R Qf P`. -/
theorem tubeApproxExpectedObj_eq_det_add_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nu nw : ℕ}
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) :
    tubeApproxExpectedObj e Acl D K Q R Qf z v P =
      tubeConicDetObj N Q R Qf z v + tubeErrorVarianceConst e Acl D K Q R Qf P := by
  let Cx : Fin (N + 1) → Matrix (Fin nx) (Fin N × Fin nw) ℝ :=
    fun i ↦ disturbanceStateConvBlock N Acl D i
  let Cu : Fin (N + 1) → Matrix (Fin nu) (Fin N × Fin nw) ℝ :=
    fun i ↦ K * disturbanceStateConvBlock N Acl D i
  have hexp_lhs :
      (fun ξ : E ↦
        (∑ i : Fin N,
          (quadForm Q (z i.1 + errorTubeState Acl D (stepDisturbance (e ξ)) i.1) +
            quadForm R (v i.1 + K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1))) +
        quadForm Qf (z N + errorTubeState Acl D (stepDisturbance (e ξ)) N)) =
      fun ξ : E ↦
        (∑ i : Fin N,
          (quadForm Q (z i.1 + Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
            quadForm R (v i.1 + Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ))) +
        quadForm Qf (z N + Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ) := by
    ext ξ
    have hN : errorTubeState Acl D (stepDisturbance (e ξ)) N =
        Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ :=
      errorTubeState_stepDisturbance_eq_mulVec N Acl D (e ξ) le_rfl
    rw [hN]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : errorTubeState Acl D (stepDisturbance (e ξ)) i.1 =
        Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ :=
      errorTubeState_stepDisturbance_eq_mulVec N Acl D (e ξ) (Nat.le_of_lt i.2)
    rw [hi, Matrix.mulVec_mulVec]
  have hexp_rhs :
      (fun ξ : E ↦
        (∑ i : Fin N,
          (quadForm Q (errorTubeState Acl D (stepDisturbance (e ξ)) i.1) +
            quadForm R (K *ᵥ errorTubeState Acl D (stepDisturbance (e ξ)) i.1))) +
        quadForm Qf (errorTubeState Acl D (stepDisturbance (e ξ)) N)) =
      fun ξ : E ↦
        (∑ i : Fin N,
          (quadForm Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
            quadForm R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ))) +
        quadForm Qf (Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ) := by
    ext ξ
    have hN : errorTubeState Acl D (stepDisturbance (e ξ)) N =
        Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ :=
      errorTubeState_stepDisturbance_eq_mulVec N Acl D (e ξ) le_rfl
    rw [hN]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : errorTubeState Acl D (stepDisturbance (e ξ)) i.1 =
        Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ :=
      errorTubeState_stepDisturbance_eq_mulVec N Acl D (e ξ) (Nat.le_of_lt i.2)
    rw [hi, Matrix.mulVec_mulVec]
  rw [tubeApproxExpectedObj_def, tubeErrorVarianceConst_def, hexp_lhs, hexp_rhs]
  have hint_stage_lhs : ∀ i : Fin N,
      Integrable (fun ξ : E ↦
        quadForm Q (z i.1 + Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
        quadForm R (v i.1 + Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ)) P := fun i ↦
    (integrable_quadForm_shift_block hP Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (z i.1)).add
      (integrable_quadForm_shift_block hP R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v i.1))
  have hint_term_lhs :
      Integrable (fun ξ : E ↦ quadForm Qf (z N + Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ)) P :=
    integrable_quadForm_shift_block hP Qf (Cx ⟨N, Nat.lt_succ_self N⟩) (z N)
  have hint_stage_rhs : ∀ i : Fin N,
      Integrable (fun ξ : E ↦
        quadForm Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
        quadForm R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ)) P := fun i ↦
    (integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP Q
        (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).add
      (integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP R
        (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
  have hint_term_rhs :
      Integrable (fun ξ : E ↦ quadForm Qf (Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ)) P :=
    integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP Qf (Cx ⟨N, Nat.lt_succ_self N⟩)
  change (∫ ξ : E,
      (∑ i : Fin N,
        (quadForm Q (z i.1 + Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
          quadForm R (v i.1 + Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ))) +
      quadForm Qf (z N + Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ) ∂P) =
    tubeConicDetObj N Q R Qf z v +
    (∫ ξ : E,
      (∑ i : Fin N,
        (quadForm Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
          quadForm R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ))) +
      quadForm Qf (Cx ⟨N, Nat.lt_succ_self N⟩ *ᵥ e ξ) ∂P)
  rw [integral_add (integrable_sum_univ hint_stage_lhs) hint_term_lhs,
    integral_sum_univ hint_stage_lhs,
    integral_add (integrable_sum_univ hint_stage_rhs) hint_term_rhs,
    integral_sum_univ hint_stage_rhs]
  have hterm_eq := integral_quadForm_shift_block hP Qf (Cx ⟨N, Nat.lt_succ_self N⟩) (z N)
  have hstage_eq : ∀ i : Fin N,
      (∫ ξ : E,
        quadForm Q (z i.1 + Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
        quadForm R (v i.1 + Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) ∂P) =
      (quadForm Q (z i.1) + quadForm R (v i.1)) +
        (∫ ξ : E,
          quadForm Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) +
          quadForm R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ e ξ) ∂P) := by
    intro i
    rw [integral_add
        (integrable_quadForm_shift_block hP Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (z i.1))
        (integrable_quadForm_shift_block hP R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v i.1)),
      integral_add
        (integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP Q
          (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
        (integrable_quadForm_mulVec_coord_of_zeroMeanFiniteVar hP R
          (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩)),
      integral_quadForm_shift_block hP Q (Cx ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (z i.1),
      integral_quadForm_shift_block hP R (Cu ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v i.1)]
    ring
  simp_rw [hstage_eq, Finset.sum_add_distrib, hterm_eq, tubeConicDetObj_apply,
    Finset.sum_add_distrib]
  ring

/-- Order equivalence between expected tube DRMPC objectives and deterministic nominal conic
objectives under Assumption 3 (`IsZeroMeanFiniteVarDisturbance e P`). -/
theorem tubeApproxExpectedObj_le_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {N nx nu nw : ℕ}
    (e : E ≃ₗ[ℝ] (Fin N × Fin nw → ℝ))
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (z₁ z₂ : ℕ → Fin nx → ℝ) (v₁ v₂ : ℕ → Fin nu → ℝ) {P : Measure E}
    (hP : IsZeroMeanFiniteVarDisturbance e P) :
    tubeApproxExpectedObj e Acl D K Q R Qf z₁ v₁ P ≤
        tubeApproxExpectedObj e Acl D K Q R Qf z₂ v₂ P ↔
      tubeConicDetObj N Q R Qf z₁ v₁ ≤ tubeConicDetObj N Q R Qf z₂ v₂ := by
  rw [tubeApproxExpectedObj_eq_det_add_const e Acl D K Q R Qf z₁ v₁ hP,
    tubeApproxExpectedObj_eq_det_add_const e Acl D K Q R Qf z₂ v₂ hP]
  exact add_le_add_iff_right _

end ExpectedObjective

/-! ### 2. Worst-case input and distributionally robust state constraint dual reformulations -/

section ConstraintDualReformulations

/-- Dual right-hand-side vector `L_{ij} = ([D_u]_i)^T G^T I_j` for the `(i, j)`-th worst-case
input constraint in Theorem 1 (`\eqref{eq:seq_lin_MPC}`, line 510). -/
def inputDualLhsVec {N nx nu nw nG : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (G : Matrix (Fin nG) (Fin nu) ℝ)
    (i : Fin N) (j : Fin nG) : Fin N × Fin nw → ℝ :=
  (disturbanceInputConvBlock N Acl D K ⟨i.1, Nat.lt_succ_of_lt i.2⟩)ᵀ *ᵥ G j

/-- Definitional equality for `Papers.arxiv_2211_14595.inputDualLhsVec`. -/
theorem inputDualLhsVec_def {N nx nu nw nG : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (G : Matrix (Fin nG) (Fin nu) ℝ)
    (i : Fin N) (j : Fin nG) :
    inputDualLhsVec Acl D K G i j =
      (disturbanceInputConvBlock N Acl D K ⟨i.1, Nat.lt_succ_of_lt i.2⟩)ᵀ *ᵥ G j := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.inputDualLhsVec`. -/
@[simp, grind =]
lemma inputDualLhsVec_apply {N nx nu nw nG : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (G : Matrix (Fin nG) (Fin nu) ℝ)
    (i : Fin N) (j : Fin nG) (q : Fin N × Fin nw) :
    inputDualLhsVec Acl D K G i j q =
      ∑ r : Fin nu, disturbanceInputConvBlock N Acl D K ⟨i.1, Nat.lt_succ_of_lt i.2⟩ r q * G j r :=
  rfl

private lemma inputConstraint_row_eq_dotProduct {N nx nu nw nG : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (G : Matrix (Fin nG) (Fin nu) ℝ)
    (v_i : Fin nu → ℝ) (ξ : Fin N × Fin nw → ℝ) (i : Fin N) (j : Fin nG) :
    (G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v_i)) j =
      inputDualLhsVec Acl D K G i j ⬝ᵥ ξ + (G *ᵥ v_i) j := by
  have herr : K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 =
      disturbanceInputConvBlock N Acl D K ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ ξ := by
    rw [feedbackError_eq_disturbanceInputConvBlock_mulVec N Acl D K (stepDisturbance ξ)
        (Nat.le_of_lt i.2),
      stackVec_stepDisturbance_eq]
  rw [Matrix.mulVec_add, Pi.add_apply, herr]
  change (G j) ⬝ᵥ (disturbanceInputConvBlock N Acl D K ⟨i.1, Nat.lt_succ_of_lt i.2⟩ *ᵥ ξ) +
      (G *ᵥ v_i) j = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rfl

/-- **Worst-case polytopic input constraint LP dual equivalence** (Theorem 1, Proof Part 2,
Eqs. `\eqref{eq:input_reform1}`--`\eqref{eq:input_reform2}`, lines 517--533):
when `horizonDisturbanceSupport N Hw hw` is nonempty, robust satisfaction of `G (K e_i + v_i) ≤ g`
over all supported disturbance realizations holds if and only if there exist dual multipliers
`ξDual ≥ 0` solving `(horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec Acl D K G i j` and
`ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v_i) j`. -/
theorem worstCaseInputConstraint_iff_dual {N nx nu nw nh nG : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    (hSupportNe : (horizonDisturbanceSupport N Hw hw).Nonempty)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ) (v_i : Fin nu → ℝ) (i : Fin N) :
    (∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
        G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v_i) ≤ g) ↔
      ∀ j : Fin nG,
        ∃ ξDual : Fin N × Fin nh → ℝ,
          0 ≤ ξDual ∧
          (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec Acl D K G i j ∧
          ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v_i) j := by
  have hswap :
      (∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
        G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v_i) ≤ g) ↔
      ∀ j : Fin nG, ∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
        inputDualLhsVec Acl D K G i j ⬝ᵥ ξ ≤ g j - (G *ᵥ v_i) j := by
    constructor
    · intro h j ξ hξ
      have hj := h ξ hξ j
      rw [inputConstraint_row_eq_dotProduct] at hj
      linarith
    · intro h ξ hξ j
      have hj := h j ξ hξ
      rw [inputConstraint_row_eq_dotProduct]
      linarith
  rw [hswap]
  refine forall_congr' fun j ↦ ?_
  exact Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hSupportNe
    (inputDualLhsVec Acl D K G i j) (g j - (G *ᵥ v_i) j)

/-- Supremum (`sSup`) formulation of `worstCaseInputConstraint_iff_dual` matching
`\max_{e_{i|k}} G (K e_{i|k} + v_{i|k}) \le g` in Eq. `\eqref{eq:approx_prob}` (line 306) and
Eq. `\eqref{eq:state_constraints}` (line 427) when each row is bounded above on
`horizonDisturbanceSupport N Hw hw`. -/
theorem sSup_worstCaseInputConstraint_iff_dual {N nx nu nw nh nG : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) {Hw : Matrix (Fin nh) (Fin nw) ℝ} {hw : Fin nh → ℝ}
    (hSupportNe : (horizonDisturbanceSupport N Hw hw).Nonempty)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ) (v_i : Fin nu → ℝ) (i : Fin N)
    (hbdd : ∀ j : Fin nG, BddAbove
      ((fun ξ : Fin N × Fin nw → ℝ ↦
        (G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v_i)) j) ''
        horizonDisturbanceSupport N Hw hw)) :
    (∀ j : Fin nG,
        sSup ((fun ξ : Fin N × Fin nw → ℝ ↦
          (G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v_i)) j) ''
          horizonDisturbanceSupport N Hw hw) ≤ g j) ↔
      ∀ j : Fin nG,
        ∃ ξDual : Fin N × Fin nh → ℝ,
          0 ≤ ξDual ∧
          (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec Acl D K G i j ∧
          ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v_i) j := by
  rw [← worstCaseInputConstraint_iff_dual Acl D K hSupportNe G g v_i i]
  obtain ⟨ξ₀, hξ₀⟩ := hSupportNe
  have himg_ne : ∀ j : Fin nG,
      ((fun ξ : Fin N × Fin nw → ℝ ↦
        (G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v_i)) j) ''
        horizonDisturbanceSupport N Hw hw).Nonempty := fun j ↦ ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩
  simp_rw [csSup_le_iff (hbdd _) (himg_ne _), Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨fun h ξ hξ j ↦ h j ξ hξ, fun h j ξ hξ ↦ h ξ hξ j⟩

/-- Dual vector `([D_x]_i)^T F^T I_j` appearing inside the dual norm
`‖H_ξ^T γ_{ijl} - I_j^T (F [D_x]_i)‖_∞ ≤ λ_{ij}` of Theorem 1 (`\eqref{eq:seq_lin_MPC}`,
lines 481 and 492). -/
def stateDualVec {N nx nw nF : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (i : Fin (N + 1)) (j : Fin nF) : Fin N × Fin nw → ℝ :=
  (disturbanceStateConvBlock N Acl D i)ᵀ *ᵥ F j

/-- Definitional equality for `Papers.arxiv_2211_14595.stateDualVec`. -/
theorem stateDualVec_def {N nx nw nF : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (i : Fin (N + 1)) (j : Fin nF) :
    stateDualVec Acl D F i j = (disturbanceStateConvBlock N Acl D i)ᵀ *ᵥ F j := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2211_14595.stateDualVec`. -/
@[simp, grind =]
lemma stateDualVec_apply {N nx nw nF : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (i : Fin (N + 1)) (j : Fin nF) (q : Fin N × Fin nw) :
    stateDualVec Acl D F i j q =
      ∑ r : Fin nx, disturbanceStateConvBlock N Acl D i r q * F j r := rfl

private lemma stateConstraint_integrand_eq {N nx nw nF : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ) (z_i : Fin nx → ℝ)
    (i : Fin (N + 1)) (j : Fin nF) (η : Fin N × Fin nw → ℝ) :
    (F j) ⬝ᵥ (z_i + errorTubeState Acl D (stepDisturbance η) i.1) - f j =
      stateDualVec Acl D F i j ⬝ᵥ η + ((F j) ⬝ᵥ z_i - f j) := by
  rw [errorTubeState_stepDisturbance_eq_mulVec N Acl D η (Nat.le_of_lt_succ i.2),
    dotProduct_add]
  change (F j) ⬝ᵥ z_i + (F j) ⬝ᵥ (disturbanceStateConvBlock N Acl D i *ᵥ η) - f j = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  change (F j) ⬝ᵥ z_i + stateDualVec Acl D F i j ⬝ᵥ η - f j = _
  ring

private lemma stateConstraint_sample_eq {N nx nw nF : ℕ}
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ) (z_i : Fin nx → ℝ)
    (i : Fin (N + 1)) (j : Fin nF) (ξHat_l : Fin N × Fin nw → ℝ) :
    stateDualVec Acl D F i j ⬝ᵥ ξHat_l + ((F j) ⬝ᵥ z_i - f j) =
      (F j) ⬝ᵥ (z_i + disturbanceStateConvBlock N Acl D i *ᵥ ξHat_l) - f j := by
  rw [dotProduct_add]
  change stateDualVec Acl D F i j ⬝ᵥ ξHat_l + ((F j) ⬝ᵥ z_i - f j) =
    (F j) ⬝ᵥ z_i + (F j) ⬝ᵥ (disturbanceStateConvBlock N Acl D i *ᵥ ξHat_l) - f j
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  change stateDualVec Acl D F i j ⬝ᵥ ξHat_l + ((F j) ⬝ᵥ z_i - f j) =
    (F j) ⬝ᵥ z_i + stateDualVec Acl D F i j ⬝ᵥ ξHat_l - f j
  ring

/-- **Distributionally robust state constraint Wasserstein LP dual equivalence** (Theorem 1,
Proof Part 3, Eqs. `\eqref{eq:state_constraints_reform}`--`\eqref{eq:state_feasible}`,
lines 534--571):
on `PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)` (whose dual norm is `ℓ_∞`), for `Nk ≥ 1` empirical
samples `ξHat l ∈ horizonDisturbanceSupport N Hw hw` with uniform weights `1 / Nk` and radius
`ε ≥ 0`, the distributionally robust expected state constraint
`sup_{P ∈ B_ε(P_hat)} E_P [F_j · (z_i + e_i) - f_j] ≤ 0` holds (and is bounded above) if and
only if there exist `lam ≥ 0`, `s : Fin Nk → ℝ`, and `γ : Fin Nk → Fin N × Fin nh → ℝ` solving the
finite-dimensional linear inequalities of `\eqref{eq:seq_lin_MPC}`. -/
theorem drStateConstraint_iff_conicDual {N nx nw nh Nk nF : ℕ} [NeZero Nk]
    (Acl : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε) (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (z_i : Fin nx → ℝ) (i : Fin (N + 1)) :
    (∀ j : Fin nF,
        let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
        let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
        let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
          ((F j) ⬝ᵥ (z_i + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) i.1) - f j) ∂P
        BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ↔
      ∀ j : Fin nF,
        ∃ (lam : ℝ) (s : Fin Nk → ℝ) (γ : Fin Nk → Fin N × Fin nh → ℝ),
          0 ≤ lam ∧
          lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
          ∀ l : Fin Nk,
            0 ≤ γ l ∧
            ((F j) ⬝ᵥ (z_i + disturbanceStateConvBlock N Acl D i *ᵥ ξHat l) - f j) +
              γ l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
            ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l - stateDualVec Acl D F i j)‖ ≤
              lam := by
  let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
  have hwProb : IsWeightVec (uniformSampleWeights Nk) := isWeightVec_uniformSampleWeights Nk
  refine forall_congr' fun j ↦ ?_
  dsimp only
  let a : Unit → Fin N × Fin nw → ℝ := fun _ ↦ stateDualVec Acl D F i j
  let b : Unit → ℝ := fun _ ↦ (F j) ⬝ᵥ z_i - f j
  have hPset :
      wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε =
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε := by
    rw [wassersteinAmbiguitySet_eq_chanceConstrained]
    rfl
  have heval :
      (fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
        ((F j) ⬝ᵥ (z_i + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) i.1) - f j) ∂P) =
      fun P ↦ ∫ ξ : PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ),
        Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
          (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) ∂P := by
    ext P
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hsup : Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
        (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) =
        stateDualVec Acl D F i j ⬝ᵥ WithLp.ofLp ξ + (F j ⬝ᵥ z_i - f j) := by
      simp [a, b]
    rw [hsup]
    exact stateConstraint_integrand_eq Acl D F f z_i i j (WithLp.ofLp ξ)
  rw [hPset, heval]
  have hbdd_auto :
      BddAbove ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
        Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
          (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) ∂P) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) := by
    let φ := Optimization.piLpDotFunctional 1 (stateDualVec Acl D F i j)
    refine Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth hwProb hε
      (φ.continuous.add continuous_const).measurable
      (C₁ := |(F j) ⬝ᵥ z_i - f j|) (C₂ := ‖φ‖) fun ξ _ ↦ ?_
    have hsup : Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
        (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) = φ ξ + ((F j) ⬝ᵥ z_i - f j) := by
      simp [φ, a, b, Optimization.piLpDotFunctional_apply]
    rw [hsup]
    have h1 : |φ ξ + ((F j) ⬝ᵥ z_i - f j)| ≤ |φ ξ| + |(F j) ⬝ᵥ z_i - f j| := abs_add_le _ _
    have h2 : |φ ξ| ≤ ‖φ‖ * ‖ξ‖ := by
      simpa [Real.norm_eq_abs] using φ.le_opNorm ξ
    linarith
  have hdual := Optimization.sSup_integral_finsetSup_wassersteinAmbiguityBall_l1_le_iff
    (κ := Fin Nk) (m := Fin N × Fin nh) (k := Unit) (d := Fin N × Fin nw)
    (Finset.univ_nonempty (α := Unit)) hξ hwProb hε a b 0
  rw [← horizonDisturbanceSupport_def N Hw hw] at hdual
  have hand :
      (BddAbove ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
          Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
            (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) ∂P) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
            (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) ∧
        sSup ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
          Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
            (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) ∂P) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
            (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) ≤ 0) ↔
      sSup ((fun P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) ↦ ∫ ξ,
          Finset.univ.sup' (Finset.univ_nonempty (α := Unit))
            (fun u : Unit ↦ a u ⬝ᵥ WithLp.ofLp ξ + b u) ∂P) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (WithLp.toLp 1 '' horizonDisturbanceSupport N Hw hw)
            (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) (uniformSampleWeights Nk)) ε) ≤
        0 :=
    and_iff_right hbdd_auto
  rw [hand, hdual]
  constructor
  · rintro ⟨lam, s, γ, hlam, hsum, hcon⟩
    refine ⟨lam, s, fun l ↦ γ l (), hlam, ?_, fun l ↦ ?_⟩
    · simpa [uniformSampleWeights_apply, Finset.mul_sum] using hsum
    · obtain ⟨hγ0, hslack, hnorm⟩ := hcon l ()
      refine ⟨hγ0, ?_, ?_⟩
      · simpa [a, b, stateConstraint_sample_eq] using hslack
      · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam]
        intro q
        rw [Real.norm_eq_abs, abs_le]
        exact hnorm q
  · rintro ⟨lam, s, γ, hlam, hsum, hcon⟩
    refine ⟨lam, s, fun l _ ↦ γ l, hlam, ?_, fun l _ ↦ ?_⟩
    · simpa [uniformSampleWeights_apply, Finset.mul_sum] using hsum
    · obtain ⟨hγ0, hslack, hnorm⟩ := hcon l
      refine ⟨hγ0, ?_, fun r ↦ ?_⟩
      · simpa [a, b, stateConstraint_sample_eq] using hslack
      · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam] at hnorm
        have hq := hnorm r
        rwa [Real.norm_eq_abs, abs_le] at hq

end ConstraintDualReformulations

/-! ### 3. Main Theorem 1: Exact Conic/LP Reformulation -/

section ExactReformulation

/-- Feasibility predicate for the tube-based approximated DRMPC problem (`\eqref{eq:approx_prob}`
with repaired state evaluation `z_i + e_i` and stage/terminal matrices `(F, f)` and `(FN, fN)`). -/
def IsApproxTubeDrmpcFeasible {N nx nu nw nh Nk nF nFN nG : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : Prop :=
  let Acl := A + B * K
  let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
  let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
  z 0 = xk ∧
    (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
    (∀ (i : Fin (N - 1)) (j : Fin nF),
      let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
        ((F j) ⬝ᵥ
          (z (i.1 + 1) + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) (i.1 + 1)) -
          f j) ∂P
      BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ∧
    (∀ j : Fin nFN,
      let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
        ((FN j) ⬝ᵥ (z N + errorTubeState Acl D (stepDisturbance (WithLp.ofLp ξ)) N) - fN j) ∂P
      BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ∧
    (∀ i : Fin N, ∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
      G *ᵥ (K *ᵥ errorTubeState Acl D (stepDisturbance ξ) i.1 + v i.1) ≤ g)

/-- Projected `(z, v)` feasibility predicate for the finite-dimensional conic/linear program
`\eqref{eq:seq_lin_MPC}` in Theorem 1. -/
def IsConicTubeDrmpcFeasible {N nx nu nw nh Nk nF nFN nG : ℕ} (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) : Prop :=
  let Acl := A + B * K
  z 0 = xk ∧
    (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
    (∀ (i : Fin N) (j : Fin nG),
      ∃ ξDual : Fin N × Fin nh → ℝ,
        0 ≤ ξDual ∧
        (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec Acl D K G i j ∧
        ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v i.1) j) ∧
    (∀ (i : Fin (N - 1)) (j : Fin nF),
      have hi : i.1 + 1 < N + 1 := by omega
      ∃ (lam : ℝ) (s : Fin Nk → ℝ) (γ : Fin Nk → Fin N × Fin nh → ℝ),
        0 ≤ lam ∧
        lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
        ∀ l : Fin Nk,
          0 ≤ γ l ∧
          ((F j) ⬝ᵥ
            (z (i.1 + 1) + disturbanceStateConvBlock N Acl D ⟨i.1 + 1, hi⟩ *ᵥ ξHat l) - f j) +
            γ l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
          ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l -
            stateDualVec Acl D F ⟨i.1 + 1, hi⟩ j)‖ ≤ lam) ∧
    (∀ j : Fin nFN,
      ∃ (lam : ℝ) (s : Fin Nk → ℝ) (γ : Fin Nk → Fin N × Fin nh → ℝ),
        0 ≤ lam ∧
        lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
        ∀ l : Fin Nk,
          0 ≤ γ l ∧
          ((FN j) ⬝ᵥ
            (z N + disturbanceStateConvBlock N Acl D ⟨N, Nat.lt_succ_self N⟩ *ᵥ ξHat l) - fN j) +
            γ l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
          ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l -
            stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j)‖ ≤ lam)

/-- Joint tuple-variable feasibility predicate for `\eqref{eq:seq_lin_MPC}` with explicit auxiliary
decision variables `(ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm)`. -/
def IsConicTubeDrmpcTupleFeasible {N nx nu nw nh Nk nF nFN nG : ℕ} (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ)
    (ξDual : Fin N → Fin nG → Fin N × Fin nh → ℝ)
    (lamStage : Fin (N - 1) → Fin nF → ℝ)
    (sStage : Fin (N - 1) → Fin nF → Fin Nk → ℝ)
    (γStage : Fin (N - 1) → Fin nF → Fin Nk → Fin N × Fin nh → ℝ)
    (lamTerm : Fin nFN → ℝ)
    (sTerm : Fin nFN → Fin Nk → ℝ)
    (γTerm : Fin nFN → Fin Nk → Fin N × Fin nh → ℝ) : Prop :=
  let Acl := A + B * K
  z 0 = xk ∧
    (∀ i : Fin N, z (i.1 + 1) = A *ᵥ z i.1 + B *ᵥ v i.1 + δ) ∧
    (∀ (i : Fin N) (j : Fin nG),
      0 ≤ ξDual i j ∧
      (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual i j = inputDualLhsVec Acl D K G i j ∧
      ξDual i j ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v i.1) j) ∧
    (∀ (i : Fin (N - 1)) (j : Fin nF),
      have hi : i.1 + 1 < N + 1 := by omega
      0 ≤ lamStage i j ∧
      lamStage i j * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, sStage i j l ≤ 0 ∧
      ∀ l : Fin Nk,
        0 ≤ γStage i j l ∧
        ((F j) ⬝ᵥ (z (i.1 + 1) +
            disturbanceStateConvBlock N Acl D ⟨i.1 + 1, hi⟩ *ᵥ ξHat l) - f j) +
          γStage i j l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤
          sStage i j l ∧
        ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γStage i j l -
          stateDualVec Acl D F ⟨i.1 + 1, hi⟩ j)‖ ≤ lamStage i j) ∧
    (∀ j : Fin nFN,
      0 ≤ lamTerm j ∧
      lamTerm j * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, sTerm j l ≤ 0 ∧
      ∀ l : Fin Nk,
        0 ≤ γTerm j l ∧
        ((FN j) ⬝ᵥ (z N +
            disturbanceStateConvBlock N Acl D ⟨N, Nat.lt_succ_self N⟩ *ᵥ ξHat l) - fN j) +
          γTerm j l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤
          sTerm j l ∧
        ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γTerm j l -
          stateDualVec Acl D FN ⟨N, Nat.lt_succ_self N⟩ j)‖ ≤ lamTerm j)

/-- Equivalence between projected feasibility `IsConicTubeDrmpcFeasible` and existential
tuple-variable feasibility `IsConicTubeDrmpcTupleFeasible`. -/
theorem exact_reformulation_tuple_feasible_iff {N nx nu nw nh Nk nF nFN nG : ℕ} (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    (ξHat : Fin Nk → Fin N × Fin nw → ℝ) (ε : ℝ)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v ↔
      ∃ (ξDual : Fin N → Fin nG → Fin N × Fin nh → ℝ)
        (lamStage : Fin (N - 1) → Fin nF → ℝ)
        (sStage : Fin (N - 1) → Fin nF → Fin Nk → ℝ)
        (γStage : Fin (N - 1) → Fin nF → Fin Nk → Fin N × Fin nh → ℝ)
        (lamTerm : Fin nFN → ℝ)
        (sTerm : Fin nFN → Fin Nk → ℝ)
        (γTerm : Fin nFN → Fin Nk → Fin N × Fin nh → ℝ),
        IsConicTubeDrmpcTupleFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v
          ξDual lamStage sStage γStage lamTerm sTerm γTerm := by
  classical
  constructor
  · rintro ⟨hz0, hdyn, hin, hst, hterm⟩
    choose ξDual hξDual using fun i j ↦ hin i j
    have hst' : ∀ (i : Fin (N - 1)) (j : Fin nF),
        ∃ triple : ℝ × (Fin Nk → ℝ) × (Fin Nk → Fin N × Fin nh → ℝ),
          have hi : i.1 + 1 < N + 1 := by omega
          0 ≤ triple.1 ∧
          triple.1 * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, triple.2.1 l ≤ 0 ∧
          ∀ l : Fin Nk,
            0 ≤ triple.2.2 l ∧
            ((F j) ⬝ᵥ (z (i.1 + 1) +
                disturbanceStateConvBlock N (A + B * K) D ⟨i.1 + 1, hi⟩ *ᵥ ξHat l) - f j) +
              triple.2.2 l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤
              triple.2.1 l ∧
            ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ triple.2.2 l -
              stateDualVec (A + B * K) D F ⟨i.1 + 1, hi⟩ j)‖ ≤ triple.1 := by
      intro i j
      obtain ⟨lam, s, γ, h1, h2, h3⟩ := hst i j
      exact ⟨(lam, s, γ), h1, h2, h3⟩
    choose tripleStage htripleStage using hst'
    have hterm' : ∀ j : Fin nFN,
        ∃ triple : ℝ × (Fin Nk → ℝ) × (Fin Nk → Fin N × Fin nh → ℝ),
          0 ≤ triple.1 ∧
          triple.1 * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, triple.2.1 l ≤ 0 ∧
          ∀ l : Fin Nk,
            0 ≤ triple.2.2 l ∧
            ((FN j) ⬝ᵥ (z N +
                disturbanceStateConvBlock N (A + B * K) D ⟨N, Nat.lt_succ_self N⟩ *ᵥ ξHat l) -
              fN j) +
              triple.2.2 l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤
              triple.2.1 l ∧
            ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ triple.2.2 l -
              stateDualVec (A + B * K) D FN ⟨N, Nat.lt_succ_self N⟩ j)‖ ≤ triple.1 := by
      intro j
      obtain ⟨lam, s, γ, h1, h2, h3⟩ := hterm j
      exact ⟨(lam, s, γ), h1, h2, h3⟩
    choose tripleTerm htripleTerm using hterm'
    exact ⟨ξDual, fun i j ↦ (tripleStage i j).1, fun i j ↦ (tripleStage i j).2.1,
      fun i j ↦ (tripleStage i j).2.2, fun j ↦ (tripleTerm j).1, fun j ↦ (tripleTerm j).2.1,
      fun j ↦ (tripleTerm j).2.2, hz0, hdyn, hξDual, htripleStage, htripleTerm⟩
  · rintro ⟨ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm,
      hz0, hdyn, hin, hst, hterm⟩
    refine ⟨hz0, hdyn, fun i j ↦ ⟨ξDual i j, hin i j⟩,
      fun i j ↦ ⟨lamStage i j, sStage i j, γStage i j, hst i j⟩,
      fun j ↦ ⟨lamTerm j, sTerm j, γTerm j, hterm j⟩⟩

/-- **Main Theorem 1a: Exact Feasibility Equivalence**:
when the empirical sample set is nonempty (`Nk ≥ 1`), all empirical disturbance sequences lie in
the polyhedral horizon support `horizonDisturbanceSupport N Hw hw`, and `0 ≤ ε`, a nominal tube
trajectory `(z, v)` is feasible for the distributionally robust approximated optimization problem
`\eqref{eq:approx_prob}` if and only if it is feasible for the finite-dimensional conic/linear
program `\eqref{eq:seq_lin_MPC}`. -/
theorem exact_reformulation_feasible_iff {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    (z : ℕ → Fin nx → ℝ) (v : ℕ → Fin nu → ℝ) :
    IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v ↔
      IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v := by
  have hSupportNe : (horizonDisturbanceSupport N Hw hw).Nonempty :=
    ⟨ξHat 0, hξ 0⟩
  rw [IsApproxTubeDrmpcFeasible, IsConicTubeDrmpcFeasible]
  dsimp only
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hin :
      (∀ i : Fin N, ∀ ξ ∈ horizonDisturbanceSupport N Hw hw,
        G *ᵥ (K *ᵥ errorTubeState (A + B * K) D (stepDisturbance ξ) i.1 + v i.1) ≤ g) ↔
      (∀ (i : Fin N) (j : Fin nG),
        ∃ ξDual : Fin N × Fin nh → ℝ,
          0 ≤ ξDual ∧
          (horizonPolyMatrix N Hw)ᵀ *ᵥ ξDual = inputDualLhsVec (A + B * K) D K G i j ∧
          ξDual ⬝ᵥ horizonPolyRhs N hw ≤ g j - (G *ᵥ v i.1) j) :=
    forall_congr' fun i ↦ worstCaseInputConstraint_iff_dual (A + B * K) D K hSupportNe G g (v i.1) i
  have hstage :
      (∀ (i : Fin (N - 1)) (j : Fin nF),
        let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
        let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
        let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
          ((F j) ⬝ᵥ (z (i.1 + 1) +
            errorTubeState (A + B * K) D (stepDisturbance (WithLp.ofLp ξ)) (i.1 + 1)) - f j) ∂P
        BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ↔
      (∀ (i : Fin (N - 1)) (j : Fin nF),
        have hi : i.1 + 1 < N + 1 := by omega
        ∃ (lam : ℝ) (s : Fin Nk → ℝ) (γ : Fin Nk → Fin N × Fin nh → ℝ),
          0 ≤ lam ∧
          lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
          ∀ l : Fin Nk,
            0 ≤ γ l ∧
            ((F j) ⬝ᵥ (z (i.1 + 1) +
                disturbanceStateConvBlock N (A + B * K) D ⟨i.1 + 1, hi⟩ *ᵥ ξHat l) - f j) +
              γ l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
            ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l -
              stateDualVec (A + B * K) D F ⟨i.1 + 1, hi⟩ j)‖ ≤ lam) :=
    forall_congr' fun i ↦
      drStateConstraint_iff_conicDual (A + B * K) D Hw hw hξ hε F f (z (i.1 + 1))
        ⟨i.1 + 1, by omega⟩
  have hterm :
      (∀ j : Fin nFN,
        let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
        let Pset := wassersteinAmbiguitySet e1 Hw hw ξHat (uniformSampleWeights Nk) ε
        let eval : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ)) → ℝ := fun P ↦ ∫ ξ,
          ((FN j) ⬝ᵥ (z N +
            errorTubeState (A + B * K) D (stepDisturbance (WithLp.ofLp ξ)) N) - fN j) ∂P
        BddAbove (eval '' Pset) ∧ sSup (eval '' Pset) ≤ 0) ↔
      (∀ j : Fin nFN,
        ∃ (lam : ℝ) (s : Fin Nk → ℝ) (γ : Fin Nk → Fin N × Fin nh → ℝ),
          0 ≤ lam ∧
          lam * ε + (Nk : ℝ)⁻¹ * ∑ l : Fin Nk, s l ≤ 0 ∧
          ∀ l : Fin Nk,
            0 ≤ γ l ∧
            ((FN j) ⬝ᵥ (z N +
                disturbanceStateConvBlock N (A + B * K) D ⟨N, Nat.lt_succ_self N⟩ *ᵥ ξHat l) -
              fN j) +
              γ l ⬝ᵥ (horizonPolyRhs N hw - horizonPolyMatrix N Hw *ᵥ ξHat l) ≤ s l ∧
            ‖WithLp.toLp ⊤ ((horizonPolyMatrix N Hw)ᵀ *ᵥ γ l -
              stateDualVec (A + B * K) D FN ⟨N, Nat.lt_succ_self N⟩ j)‖ ≤ lam) :=
    drStateConstraint_iff_conicDual (A + B * K) D Hw hw hξ hε FN fN (z N)
      ⟨N, Nat.lt_succ_self N⟩
  rw [hin, hstage, hterm]
  tauto

/-- **Main Theorem 1b: Exact Global Optimality Equivalence**:
under Assumptions 1 and 3 (`hξ`, `hε`, `IsZeroMeanFiniteVarDisturbance`), a trajectory
`(zStar, vStar)` is a global minimizer of the stochastic tube DRMPC problem `\eqref{eq:approx_prob}`
if and only if it is a global minimizer of the finite-dimensional conic/linear program
`\eqref{eq:seq_lin_MPC}`. -/
theorem exact_reformulation_optimal_iff {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ))}
    (hP : IsZeroMeanFiniteVarDisturbance (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)) P)
    (zStar : ℕ → Fin nx → ℝ) (vStar : ℕ → Fin nu → ℝ) :
    (IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g zStar vStar ∧
        ∀ z v,
          IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v →
            tubeApproxExpectedObj (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
                (A + B * K) D K Q R Qf zStar vStar P ≤
              tubeApproxExpectedObj (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
                (A + B * K) D K Q R Qf z v P) ↔
      (IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g zStar vStar ∧
        ∀ z v,
          IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v →
            tubeConicDetObj N Q R Qf zStar vStar ≤ tubeConicDetObj N Q R Qf z v) := by
  simp_rw [exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ hε F f FN fN G g,
    tubeApproxExpectedObj_le_iff (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
      (A + B * K) D K Q R Qf _ _ _ _ hP]

/-- **Main Theorem 1c: Joint Tuple-Variable Optimality Equivalence**:
`(zStar, vStar)` is globally optimal for `\eqref{eq:approx_prob}` if and only if there exist
auxiliary dual multipliers `(ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm)` jointly
solving and minimizing the conic/linear program `\eqref{eq:seq_lin_MPC}`. -/
theorem exact_reformulation_tuple_optimal_iff {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ))}
    (hP : IsZeroMeanFiniteVarDisturbance (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)) P)
    (zStar : ℕ → Fin nx → ℝ) (vStar : ℕ → Fin nu → ℝ) :
    (IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g zStar vStar ∧
        ∀ z v,
          IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g z v →
            tubeApproxExpectedObj (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
                (A + B * K) D K Q R Qf zStar vStar P ≤
              tubeApproxExpectedObj (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
                (A + B * K) D K Q R Qf z v P) ↔
      ∃ (ξDual : Fin N → Fin nG → Fin N × Fin nh → ℝ)
        (lamStage : Fin (N - 1) → Fin nF → ℝ)
        (sStage : Fin (N - 1) → Fin nF → Fin Nk → ℝ)
        (γStage : Fin (N - 1) → Fin nF → Fin Nk → Fin N × Fin nh → ℝ)
        (lamTerm : Fin nFN → ℝ)
        (sTerm : Fin nFN → Fin Nk → ℝ)
        (γTerm : Fin nFN → Fin Nk → Fin N × Fin nh → ℝ),
        IsConicTubeDrmpcTupleFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g zStar vStar
          ξDual lamStage sStage γStage lamTerm sTerm γTerm ∧
        ∀ z v ξDual' lamStage' sStage' γStage' lamTerm' sTerm' γTerm',
          IsConicTubeDrmpcTupleFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v
            ξDual' lamStage' sStage' γStage' lamTerm' sTerm' γTerm' →
            tubeConicDetObj N Q R Qf zStar vStar ≤ tubeConicDetObj N Q R Qf z v := by
  rw [exact_reformulation_optimal_iff hN A B D K Q R Qf δ xk Hw hw hξ hε F f FN fN G g hP zStar
    vStar]
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm, htuple⟩ :=
      (exact_reformulation_tuple_feasible_iff hN A B D K δ xk Hw hw ξHat ε F f FN fN G g zStar
        vStar).mp hfeas
    refine ⟨ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm, htuple,
      fun z v ξD lS sS γS lT sT γT htv ↦ hopt z v ?_⟩
    exact (exact_reformulation_tuple_feasible_iff hN A B D K δ xk Hw hw ξHat ε F f FN fN G g
      z v).mpr ⟨ξD, lS, sS, γS, lT, sT, γT, htv⟩
  · rintro ⟨ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm, htuple, hopt⟩
    refine ⟨(exact_reformulation_tuple_feasible_iff hN A B D K δ xk Hw hw ξHat ε F f FN fN G g zStar
      vStar).mpr ⟨ξDual, lamStage, sStage, γStage, lamTerm, sTerm, γTerm, htuple⟩,
      fun z v hfv ↦ ?_⟩
    obtain ⟨ξD, lS, sS, γS, lT, sT, γT, htv⟩ :=
      (exact_reformulation_tuple_feasible_iff hN A B D K δ xk Hw hw ξHat ε F f FN fN G g z v).mp hfv
    exact hopt z v ξD lS sS γS lT sT γT htv

/-- **Main Theorem 1d: Optimal Value Identity**:
when the conic problem is feasible (`hne`), the infimal expected cost of `\eqref{eq:approx_prob}`
equals the infimal deterministic cost of `\eqref{eq:seq_lin_MPC}` plus `tubeErrorVarianceConst`. -/
theorem exact_reformulation_optVal_eq {N nx nu nw nh Nk nF nFN nG : ℕ}
    (hN : 0 < N) [NeZero Nk]
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (K : Matrix (Fin nu) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (Qf : Matrix (Fin nx) (Fin nx) ℝ)
    (δ : Fin nx → ℝ) (xk : Fin nx → ℝ)
    (Hw : Matrix (Fin nh) (Fin nw) ℝ) (hw : Fin nh → ℝ)
    {ξHat : Fin Nk → Fin N × Fin nw → ℝ}
    (hξ : ∀ l : Fin Nk, ξHat l ∈ horizonDisturbanceSupport N Hw hw)
    {ε : ℝ} (hε : 0 ≤ ε)
    (F : Matrix (Fin nF) (Fin nx) ℝ) (f : Fin nF → ℝ)
    (FN : Matrix (Fin nFN) (Fin nx) ℝ) (fN : Fin nFN → ℝ)
    (G : Matrix (Fin nG) (Fin nu) ℝ) (g : Fin nG → ℝ)
    {P : Measure (PiLp 1 (fun _ : Fin N × Fin nw ↦ ℝ))}
    (hP : IsZeroMeanFiniteVarDisturbance (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)) P)
    (hne : ∃ p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ),
      IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2)
    (hbdd : BddBelow ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
      tubeConicDetObj N Q R Qf p.1 p.2) ''
      {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2})) :
    sInf ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
        tubeApproxExpectedObj (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
          (A + B * K) D K Q R Qf p.1 p.2 P) ''
        {p | IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2}) =
      sInf ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
          tubeConicDetObj N Q R Qf p.1 p.2) ''
          {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2}) +
        tubeErrorVarianceConst (WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ))
          (A + B * K) D K Q R Qf P := by
  let e1 := WithLp.linearEquiv 1 ℝ (Fin N × Fin nw → ℝ)
  let c := tubeErrorVarianceConst e1 (A + B * K) D K Q R Qf P
  let S : Set ((ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ)) :=
    {p | IsConicTubeDrmpcFeasible hN A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2}
  let T : Set ℝ :=
    (fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦ tubeConicDetObj N Q R Qf p.1 p.2) '' S
  have hset :
      {p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) |
        IsApproxTubeDrmpcFeasible A B D K δ xk Hw hw ξHat ε F f FN fN G g p.1 p.2} = S := by
    ext p
    exact exact_reformulation_feasible_iff hN A B D K δ xk Hw hw hξ hε F f FN fN G g p.1 p.2
  have himg :
      ((fun p : (ℕ → Fin nx → ℝ) × (ℕ → Fin nu → ℝ) ↦
          tubeApproxExpectedObj e1 (A + B * K) D K Q R Qf p.1 p.2 P) '' S) =
        (· + c) '' T := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨tubeConicDetObj N Q R Qf p.1 p.2, ⟨p, hp, rfl⟩, ?_⟩
      exact (tubeApproxExpectedObj_eq_det_add_const e1 (A + B * K) D K Q R Qf p.1 p.2 hP).symm
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      exact tubeApproxExpectedObj_eq_det_add_const e1 (A + B * K) D K Q R Qf p.1 p.2 hP
  obtain ⟨p₀, hp₀⟩ := hne
  have hTne : T.Nonempty := ⟨_, ⟨p₀, hp₀, rfl⟩⟩
  have himg_ne : ((· + c) '' T).Nonempty := ⟨_, ⟨_, hTne.some_mem, rfl⟩⟩
  have hbdd_img : BddBelow ((· + c) '' T) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨m + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact by linarith [hm hy]
  rw [hset, himg]
  change sInf ((· + c) '' T) = sInf T + c
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf hTne fun x hx ↦ ?_
    exact sub_le_iff_le_add.mpr (csInf_le hbdd_img ⟨x, hx, rfl⟩)
  · refine le_csInf himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact by linarith [csInf_le hbdd hx]

end ExactReformulation

end Papers.arxiv_2211_14595
