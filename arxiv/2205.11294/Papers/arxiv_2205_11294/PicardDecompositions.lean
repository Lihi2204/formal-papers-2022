module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.PicardDiscretization
public import Papers.arxiv_2205_11294.ConformingQ1

/-!
# Picard Subtraction Identities, Bilinear Decompositions, and Contraction Rates

This module formalizes global state-Lipschitz coefficient classes and benchmark verification,
variational subtraction identities between frozen-state Picard iterates and nonlinear
backward-Euler solutions, two-state diffusion and inter-continuum exchange decompositions,
multi-continuum $L^2(\Omega)$ component and difference bounds, and the explicit Picard
contraction rate functions (`arXiv:2205.11294v1`, Appendix A) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.IsStateLipschitzConductivity`,
  `Papers.arxiv_2205_11294.IsStateLipschitzExchange`,
  `Papers.arxiv_2205_11294.isStateLipschitzConductivity_benchmarkConductivity`,
  `Papers.arxiv_2205_11294.isStateLipschitzExchange_benchmarkExchange`,
  `Papers.arxiv_2205_11294.isStateLipschitzConductivity_heteroConductivity`,
  `Papers.arxiv_2205_11294.isStateLipschitzExchange_heteroExchange`: global state-Lipschitz
  classes and verification on heterogeneous dual-continuum benchmark coefficients.
- `Papers.arxiv_2205_11294.picard_sub_backwardEuler_eq`,
  `Papers.arxiv_2205_11294.picard_error_identity`,
  `Papers.arxiv_2205_11294.picard_error_identity_coord`,
  `Papers.arxiv_2205_11294.picard_error_identity_q1_coord`: exact variational subtraction
  identities against backward-Euler solutions.
- `Papers.arxiv_2205_11294.richardsDiffusionIntegral_sub_decomp_gen`,
  `Papers.arxiv_2205_11294.richardsDiffusionIntegral_sub_decomp`,
  `Papers.arxiv_2205_11294.richardsExchangeIntegral_sub_decomp_gen`,
  `Papers.arxiv_2205_11294.richardsExchangeIntegral_sub_decomp`: two-state diffusion and
  inter-continuum exchange residual splittings.
- `Papers.arxiv_2205_11294.norm_valueL_le_multiContinuumValueL`,
  `Papers.arxiv_2205_11294.norm_multiContinuumValueL_le_sum`,
  `Papers.arxiv_2205_11294.norm_valueL_sub_le_sqrt_two_mul`,
  `Papers.arxiv_2205_11294.norm_valueL_sub_le_of_ae_nonneg`,
  `Papers.arxiv_2205_11294.norm_valueL_sub_fin_two_le`: multi-continuum $L^2(\Omega)$ bounds.
- `Papers.arxiv_2205_11294.picardLipschitzConst`,
  `Papers.arxiv_2205_11294.picardContractionRate`,
  `Papers.arxiv_2205_11294.picardMeshStepRate`,
  `Papers.arxiv_2205_11294.tendsto_picardMeshStepRate_zero`: explicit Picard contraction rate
  and joint $(h, \tau) \to (0^+, 0^+)$ vanishing.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Appendix A: `\eqref{in1}`, `\eqref{lhs}`, `\eqref{rhsin1}`, `\eqref{nvvf}`,
  and `\eqref{re5}`.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): Appendix A applies the unsigned
  bound $\|p_i - p_l\| \le \|\mathbf{p}\|$ (`\eqref{nvvf}`) to signed iterate errors; signed
  continuum differences satisfy the sharp bound
  $\|e_i - e_l\|_{L^2(\Omega)} \le \sqrt{2}\|\mathbf{e}\|_{[L^2(\Omega)]^N}$ formalized in
  `norm_valueL_sub_le_sqrt_two_mul`, while the unsigned bound holds under a.e. nonnegativity in
  `norm_valueL_sub_le_of_ae_nonneg`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Global State-Lipschitz Coefficient Classes and Benchmark Verification -/

section StateLipschitz

variable {d N : ℕ}

/-- Global state-Lipschitz continuity of a hydraulic conductivity family $\varkappa_i(x, s)$ with
uniform constant $L_\varkappa \ge 0$ independent of $x$. -/
def IsStateLipschitzConductivity (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (L_κ : ℝ) : Prop :=
  0 ≤ L_κ ∧ ∀ i x s₁ s₂, |κ i x s₁ - κ i x s₂| ≤ L_κ * |s₁ - s₂|

/-- Definitional characterization of `IsStateLipschitzConductivity`. -/
@[grind =]
theorem isStateLipschitzConductivity_iff
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {L_κ : ℝ} :
    IsStateLipschitzConductivity κ L_κ ↔
      0 ≤ L_κ ∧ ∀ i x s₁ s₂, |κ i x s₁ - κ i x s₂| ≤ L_κ * |s₁ - s₂| := by rfl

/-- Statewise continuity of $\varkappa_i(x, \cdot)$ deduced from `IsStateLipschitzConductivity`. -/
theorem IsStateLipschitzConductivity.continuous_in_state
    {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {L_κ : ℝ}
    (h : IsStateLipschitzConductivity κ L_κ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun s ↦ κ i x s) :=
  (LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L_κ h.1]; exact h.2 i x s₁ s₂).continuous

/-- Global Euclidean state-Lipschitz continuity of an inter-continuum exchange family
$Q_{il}(x, s_1, s_2)$ with uniform constant $L_Q \ge 0$ independent of $x$. -/
def IsStateLipschitzExchange
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ) (L_Q : ℝ) : Prop :=
  0 ≤ L_Q ∧ ∀ i l x s₁ s₂ t₁ t₂,
    |Q i l x s₁ s₂ - Q i l x t₁ t₂| ≤ L_Q * Real.sqrt ((s₁ - t₁) ^ 2 + (s₂ - t₂) ^ 2)

/-- Definitional characterization of `IsStateLipschitzExchange`. -/
@[grind =]
theorem isStateLipschitzExchange_iff
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {L_Q : ℝ} :
    IsStateLipschitzExchange Q L_Q ↔ 0 ≤ L_Q ∧ ∀ i l x s₁ s₂ t₁ t₂,
      |Q i l x s₁ s₂ - Q i l x t₁ t₂| ≤ L_Q * Real.sqrt ((s₁ - t₁) ^ 2 + (s₂ - t₂) ^ 2) := by rfl

/-- $\ell^1$ state-difference Lipschitz bound deduced from `IsStateLipschitzExchange`. -/
theorem IsStateLipschitzExchange.abs_sub_le_add_abs
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {L_Q : ℝ}
    (h : IsStateLipschitzExchange Q L_Q) (i l : Fin N) (x : EuclideanSpace ℝ (Fin d))
    (s₁ s₂ t₁ t₂ : ℝ) :
    |Q i l x s₁ s₂ - Q i l x t₁ t₂| ≤ L_Q * (|s₁ - t₁| + |s₂ - t₂|) := by
  refine (h.2 i l x s₁ s₂ t₁ t₂).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by
    positivity, ?_⟩) h.1)
  nlinarith [abs_nonneg (s₁ - t₁), abs_nonneg (s₂ - t₂), sq_abs (s₁ - t₁), sq_abs (s₂ - t₂)]

/-- Conversion from an $\ell^1$ state-Lipschitz bound to `IsStateLipschitzExchange` with constant
$\sqrt{2} L_1$. -/
theorem isStateLipschitzExchange_of_add_abs_le
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hb : ∀ i l x s₁ s₂ t₁ t₂,
      |Q i l x s₁ s₂ - Q i l x t₁ t₂| ≤ L₁ * (|s₁ - t₁| + |s₂ - t₂|)) :
    IsStateLipschitzExchange Q (Real.sqrt 2 * L₁) := by
  refine ⟨by positivity, fun i l x s₁ s₂ t₁ t₂ ↦ (hb i l x s₁ s₂ t₁ t₂).trans ?_⟩
  rw [mul_comm (Real.sqrt 2) L₁, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hL₁
  rw [← Real.sqrt_mul zero_le_two]
  exact Real.le_sqrt_of_sq_le (by
    nlinarith [sq_nonneg (|s₁ - t₁| - |s₂ - t₂|), sq_abs (s₁ - t₁), sq_abs (s₂ - t₂)])

/-- Joint continuity of $Q_{il}(x, \cdot, \cdot)$ deduced from `IsStateLipschitzExchange`. -/
theorem IsStateLipschitzExchange.continuous_in_state
    {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {L_Q : ℝ}
    (h : IsStateLipschitzExchange Q L_Q) (i l : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : ℝ × ℝ ↦ Q i l x p.1 p.2) :=
  (LipschitzWith.of_dist_le_mul (K := (2 * L_Q).toNNReal) fun p q ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal (2 * L_Q) (by linarith [h.1])]
    have hd : |p.1 - q.1| + |p.2 - q.2| ≤ 2 * dist p q := by
      have h1 : |p.1 - q.1| ≤ dist p q := le_max_left _ _
      have h2 : |p.2 - q.2| ≤ dist p q := le_max_right _ _
      linarith only [h1, h2]
    exact (h.abs_sub_le_add_abs i l x p.1 p.2 q.1 q.2).trans
      ((mul_le_mul_of_nonneg_left hd h.1).trans_eq (by ring))).continuous

private lemma abs_inv_one_add_sq_sub_le (s₁ s₂ : ℝ) :
    |(1 + s₁ ^ 2)⁻¹ - (1 + s₂ ^ 2)⁻¹| ≤ |s₁ - s₂| := by
  have h₁ : 0 < 1 + s₁ ^ 2 := by positivity
  have h₂ : 0 < 1 + s₂ ^ 2 := by positivity
  have hprod : 0 < (1 + s₁ ^ 2) * (1 + s₂ ^ 2) := mul_pos h₁ h₂
  rw [inv_sub_inv h₁.ne' h₂.ne', abs_div, abs_of_pos hprod, div_le_iff₀ hprod,
    show 1 + s₂ ^ 2 - (1 + s₁ ^ 2) = (s₂ + s₁) * (s₂ - s₁) by ring, abs_mul, abs_sub_comm s₂ s₁]
  have hs₁ : 2 * |s₁| ≤ (1 + s₁ ^ 2) * (1 + s₂ ^ 2) := by
    nlinarith [sq_nonneg (1 - |s₁|), sq_abs s₁, sq_nonneg s₂]
  have hs₂ : 2 * |s₂| ≤ (1 + s₁ ^ 2) * (1 + s₂ ^ 2) := by
    nlinarith [sq_nonneg (1 - |s₂|), sq_abs s₂, sq_nonneg s₁]
  have hsum : |s₂ + s₁| ≤ (1 + s₁ ^ 2) * (1 + s₂ ^ 2) :=
    (abs_add_le s₂ s₁).trans (by linarith only [hs₁, hs₂])
  exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- `benchmarkConductivity` satisfies `IsStateLipschitzConductivity` with constant $1 / 2$. -/
theorem isStateLipschitzConductivity_benchmarkConductivity :
    IsStateLipschitzConductivity benchmarkConductivity (1 / 2) := by
  refine ⟨by norm_num, fun i x s₁ s₂ ↦ ?_⟩
  rw [benchmarkConductivity_def, benchmarkConductivity_def,
    show ((i.val + 2 : ℝ) + 2⁻¹ * Real.cos (x 0) * (1 + s₁ ^ 2)⁻¹) -
      ((i.val + 2 : ℝ) + 2⁻¹ * Real.cos (x 0) * (1 + s₂ ^ 2)⁻¹) =
      (2⁻¹ * Real.cos (x 0)) * ((1 + s₁ ^ 2)⁻¹ - (1 + s₂ ^ 2)⁻¹) by ring, abs_mul]
  have hcos : |2⁻¹ * Real.cos (x 0)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith only [Real.abs_cos_le_one (x 0)]
  exact mul_le_mul hcos (abs_inv_one_add_sq_sub_le s₁ s₂) (abs_nonneg _) (by norm_num)

/-- `benchmarkExchange` satisfies `IsStateLipschitzExchange` with constant $\sqrt{2} / 2$. -/
theorem isStateLipschitzExchange_benchmarkExchange :
    IsStateLipschitzExchange benchmarkExchange (Real.sqrt 2 / 2) := by
  rw [show Real.sqrt 2 / 2 = Real.sqrt 2 * (1 / 2) by ring]
  refine isStateLipschitzExchange_of_add_abs_le (by norm_num) fun i l x s₁ s₂ t₁ t₂ ↦ ?_
  rw [benchmarkExchange_def, benchmarkExchange_def,
    show (2 + 2⁻¹ * Real.cos (x 1) * (1 + (s₁ - s₂) ^ 2)⁻¹) -
      (2 + 2⁻¹ * Real.cos (x 1) * (1 + (t₁ - t₂) ^ 2)⁻¹) =
      (2⁻¹ * Real.cos (x 1)) * ((1 + (s₁ - s₂) ^ 2)⁻¹ - (1 + (t₁ - t₂) ^ 2)⁻¹) by ring, abs_mul]
  have hcos : |2⁻¹ * Real.cos (x 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    linarith only [Real.abs_cos_le_one (x 1)]
  have hdiff : |(s₁ - s₂) - (t₁ - t₂)| ≤ |s₁ - t₁| + |s₂ - t₂| := by
    rw [show (s₁ - s₂) - (t₁ - t₂) = (s₁ - t₁) + (t₂ - s₂) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm t₂ s₂])
  exact mul_le_mul hcos ((abs_inv_one_add_sq_sub_le _ _).trans hdiff)
    (abs_nonneg _) (by norm_num)

/-- State-independent `heteroConductivity` satisfies `IsStateLipschitzConductivity` with $0$. -/
theorem isStateLipschitzConductivity_heteroConductivity :
    IsStateLipschitzConductivity heteroConductivity 0 :=
  ⟨le_rfl, fun i x s₁ s₂ ↦ by simp [heteroConductivity_def]⟩

/-- State-independent `heteroExchange` satisfies `IsStateLipschitzExchange` with $0$. -/
theorem isStateLipschitzExchange_heteroExchange :
    IsStateLipschitzExchange heteroExchange 0 :=
  ⟨le_rfl, fun i l x s₁ s₂ t₁ t₂ ↦ by simp [heteroExchange_def]⟩

end StateLipschitz

/-! ### 2. Subtraction Identity, Bilinear Decompositions, and Multi-Continuum Norm Bounds -/

section Decompositions

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Variational subtraction identity between a linearized Picard step `subspacePicardMap` and a
nonlinear backward-Euler solution `p_exact` against any test function $v \in W$. -/
theorem picard_sub_backwardEuler_eq (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} (p_curr : W) {p_exact : W}
    (hp_exact : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_exact)
    {v : MultiContinuumSpace N Ω} (hv : v ∈ W) :
    let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr
    τ⁻¹ * ⟪multiContinuumValueL N Ω ↑(p_next - p_exact), multiContinuumValueL N Ω v⟫_ℝ +
      coupledRichardsForm hκ hQ Ω ↑p_curr ↑p_next v -
      coupledRichardsForm hκ hQ Ω ↑p_exact ↑p_exact v = 0 := by
  intro p_next
  have hnext := (picardStepForm_eq_picardStepRHS_iff hκ hQ Ω τ p_prev f_curr ↑p_curr ↑p_next v).mp
    (picardStepForm_subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr ⟨v, hv⟩)
  have hexact := ((isSubspaceBackwardEulerStep_iff_coupledRichardsForm W hκ hQ τ p_prev f_curr
    p_exact).mp hp_exact).2 v hv
  have hsub : ((p_next - p_exact : W) : MultiContinuumSpace N Ω) =
      ((p_next : MultiContinuumSpace N Ω) - p_prev) -
        ((p_exact : MultiContinuumSpace N Ω) - p_prev) :=
    (Submodule.coe_sub W p_next p_exact).trans
      (sub_sub_sub_cancel_right (p_next : MultiContinuumSpace N Ω)
        (p_exact : MultiContinuumSpace N Ω) p_prev).symm
  have hval : multiContinuumValueL N Ω ↑(p_next - p_exact) =
      multiContinuumValueL N Ω (↑p_next - p_prev) -
        multiContinuumValueL N Ω (↑p_exact - p_prev) :=
    (congrArg (multiContinuumValueL N Ω) hsub).trans
      ((multiContinuumValueL N Ω).map_sub _ _)
  have hmul : τ⁻¹ * ⟪multiContinuumValueL N Ω ↑(p_next - p_exact),
        multiContinuumValueL N Ω v⟫_ℝ =
      τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_next - p_prev), multiContinuumValueL N Ω v⟫_ℝ -
        τ⁻¹ * ⟪multiContinuumValueL N Ω (↑p_exact - p_prev), multiContinuumValueL N Ω v⟫_ℝ := by
    rw [hval, inner_sub_left (𝕜 := ℝ), mul_sub]
  linarith only [hnext, hexact, hmul]

/-- Summed energy error identity obtained by testing the Picard--backward-Euler difference against
$\mathbf{e}^{n+1} = \mathbf{p}^{n+1} - \mathbf{p}_{\mathrm{exact}} \in W$. -/
theorem picard_error_identity (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} (p_curr : W) {p_exact : W}
    (hp_exact : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_exact) :
    let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr
    τ⁻¹ * ‖multiContinuumValueL N Ω ↑(p_next - p_exact)‖ ^ 2 +
      coupledRichardsForm hκ hQ Ω ↑p_curr ↑p_next ↑(p_next - p_exact) -
      coupledRichardsForm hκ hQ Ω ↑p_exact ↑p_exact ↑(p_next - p_exact) = 0 := by
  intro p_next
  have hid := picard_sub_backwardEuler_eq W hκ hQ hcoerc p_curr hp_exact (p_next - p_exact).2
  change τ⁻¹ * ⟪multiContinuumValueL N Ω ↑(p_next - p_exact),
      multiContinuumValueL N Ω ↑(p_next - p_exact)⟫_ℝ +
    coupledRichardsForm hκ hQ Ω ↑p_curr ↑p_next ↑(p_next - p_exact) -
    coupledRichardsForm hκ hQ Ω ↑p_exact ↑p_exact ↑(p_next - p_exact) = 0 at hid
  rwa [real_inner_self_eq_norm_sq] at hid

/-- Coordinatewise Picard error identity on any closed submodule $W$ closed under single-continuum
insertions. -/
theorem picard_error_identity_coord (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hW : ∀ w ∈ W, ∀ i : Fin N,
      (WithLp.toLp 2 (Pi.single i (w i)) : MultiContinuumSpace N Ω) ∈ W)
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} (p_curr : W) {p_exact : W}
    (hp_exact : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_exact) (i : Fin N) :
    let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr
    let e_i := (p_next : MultiContinuumSpace N Ω) i - (p_exact : MultiContinuumSpace N Ω) i
    τ⁻¹ * ‖TauCeti.W1p0.valueL e_i‖ ^ 2 +
      richardsDiffusionIntegral κ Ω i (p_curr.1 i) (p_next.1 i) e_i -
      richardsDiffusionIntegral κ Ω i (p_exact.1 i) (p_exact.1 i) e_i =
      -richardsExchangeIntegral Q Ω i ↑p_curr ↑p_next e_i +
        richardsExchangeIntegral Q Ω i ↑p_exact ↑p_exact e_i := by
  classical
  intro p_next e_i
  let e : MultiContinuumSpace N Ω := ↑(p_next - p_exact)
  let v : MultiContinuumSpace N Ω := WithLp.toLp 2 (Pi.single i (e i))
  have hv_mem : v ∈ W := hW e (p_next - p_exact).2 i
  have he0 : e i = e_i := congrFun (congrArg WithLp.ofLp (Submodule.coe_sub W p_next p_exact)) i
  have hvi : v i = e_i :=
    (Pi.single_eq_same (M := fun _ : Fin N ↦ RichardsSpace Ω) i (e i)).trans he0
  have hvj : ∀ j ≠ i, v j = 0 := fun j hj ↦
    Pi.single_eq_of_ne (M := fun _ : Fin N ↦ RichardsSpace Ω) hj (e i)
  have hid := picard_sub_backwardEuler_eq W hκ hQ hcoerc p_curr hp_exact hv_mem
  have hinner : ⟪multiContinuumValueL N Ω e, multiContinuumValueL N Ω v⟫_ℝ =
      ‖TauCeti.W1p0.valueL e_i‖ ^ 2 := by
    have hsum := inner_multiContinuumValueL_eq_sum (multiContinuumValueL N Ω e) v
    have hsingle : ∑ j : Fin N, ⟪(multiContinuumValueL N Ω e) j, TauCeti.W1p0.valueL (v j)⟫_ℝ =
        ⟪(multiContinuumValueL N Ω e) i, TauCeti.W1p0.valueL (v i)⟫_ℝ :=
      Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [hvj j hji, TauCeti.W1p0.valueL.map_zero, inner_zero_right])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hi1 : (multiContinuumValueL N Ω e) i = TauCeti.W1p0.valueL e_i :=
      (multiContinuumValueL_apply_eq_valueL e i).trans (congrArg TauCeti.W1p0.valueL he0)
    have hi2 : TauCeti.W1p0.valueL (v i) = TauCeti.W1p0.valueL e_i :=
      congrArg TauCeti.W1p0.valueL hvi
    exact hsum.trans (hsingle.trans ((congrArg₂ (⟪·, ·⟫_ℝ) hi1 hi2).trans
      (real_inner_self_eq_norm_sq (TauCeti.W1p0.valueL e_i))))
  have hform (u q : MultiContinuumSpace N Ω) : coupledRichardsForm hκ hQ Ω u q v =
      richardsDiffusionIntegral κ Ω i (u i) (q i) e_i + richardsExchangeIntegral Q Ω i u q e_i := by
    refine (coupledRichardsForm_apply hκ hQ Ω u q v).trans ?_
    refine (Finset.sum_eq_single i (fun j _ hji ↦ by rw [hvj j hji]; simp)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
    exact congrArg₂ (· + ·)
      (congrArg (richardsDiffusionIntegral κ Ω i (u i) (q i)) hvi)
      (congrArg (richardsExchangeIntegral Q Ω i u q) hvi)
  have hid' : τ⁻¹ * ⟪multiContinuumValueL N Ω e, multiContinuumValueL N Ω v⟫_ℝ +
      coupledRichardsForm hκ hQ Ω ↑p_curr ↑p_next v -
      coupledRichardsForm hκ hQ Ω ↑p_exact ↑p_exact v = 0 := hid
  have hτ_inner : τ⁻¹ * ⟪multiContinuumValueL N Ω e, multiContinuumValueL N Ω v⟫_ℝ =
      τ⁻¹ * ‖TauCeti.W1p0.valueL e_i‖ ^ 2 := congrArg (τ⁻¹ * ·) hinner
  linarith only [hid', hτ_inner, hform ↑p_curr ↑p_next, hform ↑p_exact ↑p_exact]

/-- Coordinatewise Picard error identity specialized to `multiContinuumQ1Submodule N G`. -/
theorem picard_error_identity_q1_coord {a b : Fin d → ℝ} (G : CartesianBoxGrid d a b)
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N (FiniteElement.openBox a b),
      IsCoercive (picardStepForm hκ hQ (FiniteElement.openBox a b) τ u))
    {p_prev : MultiContinuumSpace N (FiniteElement.openBox a b)}
    {f_curr : MultiContinuumL2 N (FiniteElement.openBox a b)}
    (p_curr : multiContinuumQ1Submodule N G) {p_exact : multiContinuumQ1Submodule N G}
    (hp_exact : IsSubspaceBackwardEulerStep (multiContinuumQ1Submodule N G) κ Q τ p_prev f_curr
      p_exact) (i : Fin N) :
    let p_next := subspacePicardMap (multiContinuumQ1Submodule N G) hκ hQ τ hcoerc p_prev f_curr
      p_curr
    let e_i := (p_next : MultiContinuumSpace N (FiniteElement.openBox a b)) i -
      (p_exact : MultiContinuumSpace N (FiniteElement.openBox a b)) i
    τ⁻¹ * ‖TauCeti.W1p0.valueL e_i‖ ^ 2 +
      richardsDiffusionIntegral κ (FiniteElement.openBox a b) i (p_curr.1 i) (p_next.1 i) e_i -
      richardsDiffusionIntegral κ (FiniteElement.openBox a b) i (p_exact.1 i) (p_exact.1 i) e_i =
      -richardsExchangeIntegral Q (FiniteElement.openBox a b) i ↑p_curr ↑p_next e_i +
        richardsExchangeIntegral Q (FiniteElement.openBox a b) i ↑p_exact ↑p_exact e_i := by
  refine picard_error_identity_coord (multiContinuumQ1Submodule N G) (fun w hw k ↦ ?_)
    hκ hQ hcoerc p_curr hp_exact i
  classical
  rw [mem_multiContinuumQ1Submodule_iff]; intro j
  by_cases hjk : j = k
  · subst hjk
    simpa only [WithLp.ofLp_toLp,
      Pi.single_eq_same (M := fun _ : Fin N ↦ RichardsSpace (FiniteElement.openBox a b)) j (w j)]
      using (mem_multiContinuumQ1Submodule_iff G).mp hw j
  · rw [WithLp.ofLp_toLp,
      Pi.single_eq_of_ne (M := fun _ : Fin N ↦ RichardsSpace (FiniteElement.openBox a b)) hjk]
    exact Submodule.zero_mem _

/-- Two-state left-hand diffusion integral splitting into a frozen-state coercive difference and a
conductivity-variation residual. -/
theorem richardsDiffusionIntegral_sub_decomp_gen (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u₁ u₂ p q v : RichardsSpace Ω) :
    richardsDiffusionIntegral κ Ω i u₁ p v - richardsDiffusionIntegral κ Ω i u₂ q v =
      richardsDiffusionIntegral κ Ω i u₁ (p - q) v +
        ∫ x in Ω, (κ i x (TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2) x) -
            κ i x (TauCeti.W1p.value (u₂ : TauCeti.W1p volume Ω 2) x)) *
          ⟪TauCeti.W1p.gradient (q : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := by
  have hlin : richardsDiffusionIntegral κ Ω i u₁ p v =
      richardsDiffusionIntegral κ Ω i u₁ (p - q) v + richardsDiffusionIntegral κ Ω i u₁ q v := by
    have hm := DFunLike.congr_fun ((richardsDiffusionForm hκ Ω i u₁).map_add (p - q) q) v
    rw [sub_add_cancel, add_apply] at hm
    simpa only [richardsDiffusionForm_apply] using hm
  have h1 := integrable_richardsDiffusionIntegrand hκ Ω i u₁ q v
  have h2 := integrable_richardsDiffusionIntegrand hκ Ω i u₂ q v
  have hres : richardsDiffusionIntegral κ Ω i u₁ q v - richardsDiffusionIntegral κ Ω i u₂ q v =
      ∫ x in Ω, (κ i x (TauCeti.W1p.value u₁.1 x) - κ i x (TauCeti.W1p.value u₂.1 x)) *
        ⟪TauCeti.W1p.gradient q.1 x, TauCeti.W1p.gradient v.1 x⟫_ℝ := by
    have hd1 := richardsDiffusionIntegral_def κ Ω i u₁ q v
    have hd2 := richardsDiffusionIntegral_def κ Ω i u₂ q v
    exact (congrArg₂ (· - ·) hd1 hd2).trans ((integral_sub h1 h2).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)))
  linarith only [hlin, hres]

/-- Left-hand diffusion decomposition for $v = p - q$ and $u_2 = q$. -/
theorem richardsDiffusionIntegral_sub_decomp (hκ : IsConductivityFamily κ κ_min κ_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p q : RichardsSpace Ω) :
    richardsDiffusionIntegral κ Ω i u p (p - q) - richardsDiffusionIntegral κ Ω i q q (p - q) =
      richardsDiffusionIntegral κ Ω i u (p - q) (p - q) +
        ∫ x in Ω, (κ i x (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) -
            κ i x (TauCeti.W1p.value (q : TauCeti.W1p volume Ω 2) x)) *
          ⟪TauCeti.W1p.gradient (q : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient ((p - q : RichardsSpace Ω) : TauCeti.W1p volume Ω 2) x⟫_ℝ :=
  richardsDiffusionIntegral_sub_decomp_gen hκ Ω i u q p q (p - q)

/-- Two-state right-hand inter-continuum exchange integral splitting into a frozen-state exchange
difference and an exchange-coefficient variation residual. -/
theorem richardsExchangeIntegral_sub_decomp_gen (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N)
    (u₁ u₂ p q : MultiContinuumSpace N Ω) (v : RichardsSpace Ω) :
    richardsExchangeIntegral Q Ω i u₁ p v - richardsExchangeIntegral Q Ω i u₂ q v =
      richardsExchangeIntegral Q Ω i u₁ (p - q) v +
        ∑ l : Fin N, ∫ x in Ω,
          (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
              Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
            (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
            TauCeti.W1p.value v.1 x := by
  have hlin : richardsExchangeIntegral Q Ω i u₁ p v =
      richardsExchangeIntegral Q Ω i u₁ (p - q) v + richardsExchangeIntegral Q Ω i u₁ q v := by
    have hm := DFunLike.congr_fun ((richardsExchangeForm hQ Ω i u₁).map_add (p - q) q) v
    rw [sub_add_cancel, add_apply] at hm
    simpa only [richardsExchangeForm_apply] using hm
  have hint (w : MultiContinuumSpace N Ω) (l : Fin N) :
      Integrable (fun x ↦ Q i l x (TauCeti.W1p.value (w i).1 x) (TauCeti.W1p.value (w l).1 x) *
        (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) * TauCeti.W1p.value v.1 x)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l w (TauCeti.W1p.value (q i).1)
        (TauCeti.W1p.value v.1)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l w (TauCeti.W1p.value (q l).1)
        (TauCeti.W1p.value v.1))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hres : richardsExchangeIntegral Q Ω i u₁ q v - richardsExchangeIntegral Q Ω i u₂ q v =
      ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          TauCeti.W1p.value v.1 x := by
    have hd1 := richardsExchangeIntegral_def Q Ω i u₁ q v
    have hd2 := richardsExchangeIntegral_def Q Ω i u₂ q v
    refine (congrArg₂ (· - ·) hd1 hd2).trans ((Finset.sum_sub_distrib _ _).symm.trans
      (Finset.sum_congr rfl fun l _ ↦ ?_))
    have h1 := hint u₁ l
    have h2 := hint u₂ l
    exact (integral_sub h1 h2).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))
  linarith only [hlin, hres]

/-- Right-hand exchange decomposition for $v = p_i - q_i$ and $u_2 = q$. -/
theorem richardsExchangeIntegral_sub_decomp (hQ : IsExchangeFamily Q β_min β_max)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i : Fin N) (u p q : MultiContinuumSpace N Ω) :
    richardsExchangeIntegral Q Ω i u p (p i - q i) -
        richardsExchangeIntegral Q Ω i q q (p i - q i) =
      richardsExchangeIntegral Q Ω i u (p - q) (p i - q i) +
        ∑ l : Fin N, ∫ x in Ω,
          (Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) -
              Q i l x (TauCeti.W1p.value (q i).1 x) (TauCeti.W1p.value (q l).1 x)) *
            (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
            TauCeti.W1p.value (p i - q i).1 x :=
  richardsExchangeIntegral_sub_decomp_gen hQ Ω i u q p q (p i - q i)

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [abs_le.mp (sq_le_sq.mp h)]

private lemma sq_le_two_mul_of_le_add {a b c r : ℝ} (ha : 0 ≤ a) (h1 : a ≤ b + c)
    (h2 : b ^ 2 + c ^ 2 ≤ r ^ 2) : a ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hsq : a ^ 2 ≤ (b + c) ^ 2 := pow_le_pow_left₀ ha h1 2
  nlinarith [sq_nonneg (b - c)]

/-- Single-continuum $L^2(\Omega)$ component bound $\|p_i\|_{L^2(\Omega)} \le
\|\mathbf{p}\|_{[L^2(\Omega)]^N}$. -/
theorem norm_valueL_le_multiContinuumValueL (p : MultiContinuumSpace N Ω) (i : Fin N) :
    ‖TauCeti.W1p0.valueL (p i)‖ ≤ ‖multiContinuumValueL N Ω p‖ := by
  rw [← multiContinuumValueL_apply_eq_valueL]
  exact PiLp.norm_apply_le (multiContinuumValueL N Ω p) i

/-- Euclidean-to-$\ell^1$ multi-continuum $L^2(\Omega)$ bound
$\|\mathbf{p}\|_{[L^2(\Omega)]^N} \le \sum_{l=1}^N \|p_l\|_{L^2(\Omega)}$. -/
theorem norm_multiContinuumValueL_le_sum (p : MultiContinuumSpace N Ω) :
    ‖multiContinuumValueL N Ω p‖ ≤ ∑ l : Fin N, ‖TauCeti.W1p0.valueL (p l)‖ := by
  refine le_of_sq_le_sq_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_congr rfl fun l _ ↦ by
    rw [multiContinuumValueL_apply_eq_valueL p l]).trans_le
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)

/-- Sharp signed continuum-difference bound $\|p_i - p_l\|_{L^2(\Omega)} \le \sqrt{2}
\|\mathbf{p}\|_{[L^2(\Omega)]^N}$ (attained with equality for $p_i = -p_l \ne 0$). -/
theorem norm_valueL_sub_le_sqrt_two_mul (p : MultiContinuumSpace N Ω) (i l : Fin N) :
    ‖TauCeti.W1p0.valueL (p i - p l)‖ ≤ Real.sqrt 2 * ‖multiContinuumValueL N Ω p‖ := by
  classical
  by_cases hil : i = l
  · subst hil; rw [sub_self, TauCeti.W1p0.valueL.map_zero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    have hpair : ‖TauCeti.W1p0.valueL (p i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (p l)‖ ^ 2 ≤
        ‖multiContinuumValueL N Ω p‖ ^ 2 := by
      have hp2 := (Finset.sum_pair hil (f := fun k : Fin N ↦ ‖TauCeti.W1p0.valueL (p k)‖ ^ 2)).symm
      rw [hp2, PiLp.norm_sq_eq_of_L2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        sq_nonneg _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
          rw [multiContinuumValueL_apply_eq_valueL p k])
    exact sq_le_two_mul_of_le_add (norm_nonneg _)
      (by rw [TauCeti.W1p0.valueL.map_sub]; exact norm_sub_le _ _) hpair

/-- Unsigned continuum-difference bound $\|p_i - p_l\|_{L^2(\Omega)} \le
\|\mathbf{p}\|_{[L^2(\Omega)]^N}$ valid when $p_i, p_l \ge 0$ a.e. on $\Omega$ and $i \ne l$. -/
theorem norm_valueL_sub_le_of_ae_nonneg (p : MultiContinuumSpace N Ω) {i l : Fin N} (hil : i ≠ l)
    (hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value (p i).1 x)
    (hl : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value (p l).1 x) :
    ‖TauCeti.W1p0.valueL (p i - p l)‖ ≤ ‖multiContinuumValueL N Ω p‖ := by
  classical
  refine le_of_sq_le_sq_nonneg (norm_nonneg _) ?_
  have hint (k : Fin N) : Integrable (fun x ↦ (TauCeti.W1p.value (p k).1 x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value (p k).1)).integrable_sq
  have hnorm_sq (w : RichardsSpace Ω) : ‖TauCeti.W1p0.valueL w‖ ^ 2 =
      ∫ x in Ω, (TauCeti.W1p.value w.1 x) ^ 2 :=
    (congrArg (fun z ↦ ‖z‖ ^ 2) (TauCeti.W1p0.valueL_apply w)).trans
      (TauCeti.W1p.integral_value_sq_eq_norm_value_sq w.1).symm
  have hsub_sq : ‖TauCeti.W1p0.valueL (p i - p l)‖ ^ 2 ≤
      ‖TauCeti.W1p0.valueL (p i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (p l)‖ ^ 2 := by
    have hsub_eq : TauCeti.W1p.value (p i - p l).1 =
        TauCeti.W1p.value (p i).1 - TauCeti.W1p.value (p l).1 := by
      rw [← TauCeti.W1p0.valueL_apply (p i - p l), TauCeti.W1p0.valueL.map_sub (p i) (p l),
        TauCeti.W1p0.valueL_apply (p i), TauCeti.W1p0.valueL_apply (p l)]
    have hmono : ∫ x in Ω, (TauCeti.W1p.value (p i - p l).1 x) ^ 2 ≤
        ∫ x in Ω, ((TauCeti.W1p.value (p i).1 x) ^ 2 + (TauCeti.W1p.value (p l).1 x) ^ 2) := by
      refine integral_mono_ae (Lp.memLp (TauCeti.W1p.value (p i - p l).1)).integrable_sq
        ((hint i).add (hint l)) ?_
      filter_upwards
        [hsub_eq ▸ Lp.coeFn_sub (TauCeti.W1p.value (p i).1) (TauCeti.W1p.value (p l).1),
          hi, hl] with x hx hxi hxl
      rw [hx, Pi.sub_apply]; nlinarith only [mul_nonneg hxi hxl]
    exact (hnorm_sq (p i - p l)).trans_le (hmono.trans_eq ((integral_add (hint i) (hint l)).trans
      (congrArg₂ (· + ·) (hnorm_sq (p i)).symm (hnorm_sq (p l)).symm)))
  have hp2 := (Finset.sum_pair hil (f := fun k : Fin N ↦ ‖TauCeti.W1p0.valueL (p k)‖ ^ 2)).symm
  refine hsub_sq.trans ?_
  rw [hp2, PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
    sq_nonneg _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [multiContinuumValueL_apply_eq_valueL p k])

/-- Dual-continuum ($N = 2$) norm bounds $\|p_0 - p_1\|_{L^2} \le \sqrt{2}\|\mathbf{p}\|_{[L^2]^2}$
and $\|\mathbf{p}\|_{[L^2]^2} \le \|p_0\|_{L^2} + \|p_1\|_{L^2}$. -/
theorem norm_valueL_sub_fin_two_le (p : MultiContinuumSpace 2 Ω) :
    ‖TauCeti.W1p0.valueL (p 0 - p 1)‖ ≤ Real.sqrt 2 * ‖multiContinuumValueL 2 Ω p‖ ∧
      ‖multiContinuumValueL 2 Ω p‖ ≤
        ‖TauCeti.W1p0.valueL (p 0)‖ + ‖TauCeti.W1p0.valueL (p 1)‖ :=
  ⟨norm_valueL_sub_le_sqrt_two_mul p 0 1,
    by simpa [Fin.sum_univ_two] using norm_multiContinuumValueL_le_sum p⟩

end Decompositions

/-! ### 3. Picard Contraction Rate Functions -/

section ContractionRates

/-- Explicit Lipschitz energy constant $C_{\mathrm{lip}} = \frac{L_\varkappa^2 M_{\mathrm{grad}}^2}
{2\underline{\varkappa}} + \frac{2 N M_{\mathrm{val}}^2 L_Q^2}{\underline{\beta}}$. -/
def picardLipschitzConst (N : ℕ) (κ_min β_min L_κ L_Q M_val M_grad : ℝ) : ℝ :=
  L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min) + 2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min

/-- Definitional unfolding of `picardLipschitzConst`. -/
theorem picardLipschitzConst_def (N : ℕ) (κ_min β_min L_κ L_Q M_val M_grad : ℝ) :
    picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad =
      L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min) + 2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min := by rfl

/-- Nonnegativity of `picardLipschitzConst` when $\underline{\varkappa}, \underline{\beta} > 0$. -/
theorem picardLipschitzConst_nonneg (N : ℕ) {κ_min β_min : ℝ} (hκ : 0 < κ_min) (hβ : 0 < β_min)
    (L_κ L_Q M_val M_grad : ℝ) :
    0 ≤ picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad := by
  rw [picardLipschitzConst_def]; positivity

/-- Monotonicity of `picardLipschitzConst` in $(M_{\mathrm{val}}, M_{\mathrm{grad}})$. -/
theorem picardLipschitzConst_mono (N : ℕ) {κ_min β_min L_κ L_Q M_val₁ M_val₂ M_grad₁ M_grad₂ : ℝ}
    (hκ : 0 < κ_min) (hβ : 0 < β_min) (hv₀ : 0 ≤ M_val₁) (hv : M_val₁ ≤ M_val₂)
    (hg₀ : 0 ≤ M_grad₁) (hg : M_grad₁ ≤ M_grad₂) :
    picardLipschitzConst N κ_min β_min L_κ L_Q M_val₁ M_grad₁ ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val₂ M_grad₂ := by
  rw [picardLipschitzConst_def, picardLipschitzConst_def]
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg₀ hg 2) (sq_nonneg _)) (by positivity))
    (div_le_div_of_nonneg_right ?_ hβ.le)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀ hv 2) (by positivity)) (sq_nonneg _)

/-- Sharp Picard contraction factor $\lambda_{\mathrm{Pic}}(\tau) =
\sqrt{C_{\mathrm{lip}} / (\tau^{-1} - C_\beta)}$. -/
def picardContractionRate (C_lip C_β τ : ℝ) : ℝ := Real.sqrt (C_lip / (τ⁻¹ - C_β))

/-- Definitional unfolding of `picardContractionRate`. -/
theorem picardContractionRate_def (C_lip C_β τ : ℝ) :
    picardContractionRate C_lip C_β τ = Real.sqrt (C_lip / (τ⁻¹ - C_β)) := by rfl

/-- Nonnegativity of `picardContractionRate`. -/
theorem picardContractionRate_nonneg (C_lip C_β τ : ℝ) : 0 ≤ picardContractionRate C_lip C_β τ :=
  Real.sqrt_nonneg _

/-- Strict contractivity `picardContractionRate C_lip C_β τ < 1` whenever $C_{\mathrm{lip}} +
C_\beta < \tau^{-1}$. -/
theorem picardContractionRate_lt_one {C_lip C_β τ : ℝ} (hC : 0 ≤ C_lip)
    (hτ_small : C_lip + C_β < τ⁻¹) : picardContractionRate C_lip C_β τ < 1 := by
  have hden : 0 < τ⁻¹ - C_β := by linarith only [hC, hτ_small]
  rw [picardContractionRate_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (div_nonneg hC hden.le)
    ((div_lt_one hden).mpr (by linarith only [hτ_small]))

/-- Strict contractivity under $0 < \tau < (C_{\mathrm{lip}} + C_\beta)^{-1}$ when
$0 < C_{\mathrm{lip}} + C_\beta$. -/
theorem picardContractionRate_lt_one_of_lt_inv {C_lip C_β τ : ℝ} (hC : 0 ≤ C_lip)
    (hpos : 0 < C_lip + C_β) (hτ_pos : 0 < τ) (hτ_lt : τ < (C_lip + C_β)⁻¹) :
    picardContractionRate C_lip C_β τ < 1 :=
  picardContractionRate_lt_one hC ((lt_inv_comm₀ hτ_pos hpos).mp hτ_lt)

/-- Exact $\sqrt{C_{\mathrm{lip}}} \sqrt{\tau}$ formula for `picardContractionRate` when
$C_\beta = 0$. -/
theorem picardContractionRate_eq_sqrt_mul_sqrt {C_lip : ℝ} (hC : 0 ≤ C_lip) (τ : ℝ) :
    picardContractionRate C_lip 0 τ = Real.sqrt C_lip * Real.sqrt τ := by
  rw [picardContractionRate_def, sub_zero, div_inv_eq_mul, Real.sqrt_mul hC]

/-- Explicit $O(\sqrt{\tau})$ upper bound $\lambda_{\mathrm{Pic}}(\tau) \le
\sqrt{2 C_{\mathrm{lip}}} \sqrt{\tau}$ whenever $2 C_\beta \le \tau^{-1}$ and $0 < \tau$. -/
theorem picardContractionRate_le_sqrt_two_mul_sqrt {C_lip C_β τ : ℝ} (hC : 0 ≤ C_lip)
    (hτ : 0 < τ) (hβ : 2 * C_β ≤ τ⁻¹) :
    picardContractionRate C_lip C_β τ ≤ Real.sqrt (2 * C_lip) * Real.sqrt τ := by
  rw [picardContractionRate_def, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc C_lip / (τ⁻¹ - C_β) ≤ C_lip / (τ⁻¹ / 2) :=
        div_le_div_of_nonneg_left hC (half_pos (inv_pos.mpr hτ)) (by linarith only [hβ])
    _ = 2 * C_lip * τ := by field_simp

/-- Joint mesh-and-timestep contraction rate under $M_{\mathrm{grad}}(h, \tau) \le C_U (h + \tau)
+ M_{U0}$ and $M_{\mathrm{val}} \le D_{\mathrm{slab}} M_{\mathrm{grad}}$. -/
def picardMeshStepRate (N : ℕ) (κ_min β_min L_κ L_Q D_slab C_U M_U0 C_β h τ : ℝ) : ℝ :=
  let M_g := C_U * (h + τ) + M_U0
  picardContractionRate (picardLipschitzConst N κ_min β_min L_κ L_Q (D_slab * M_g) M_g) C_β τ

/-- Definitional unfolding of `picardMeshStepRate`. -/
theorem picardMeshStepRate_def (N : ℕ) (κ_min β_min L_κ L_Q D_slab C_U M_U0 C_β h τ : ℝ) :
    picardMeshStepRate N κ_min β_min L_κ L_Q D_slab C_U M_U0 C_β h τ =
      picardContractionRate (picardLipschitzConst N κ_min β_min L_κ L_Q
        (D_slab * (C_U * (h + τ) + M_U0)) (C_U * (h + τ) + M_U0)) C_β τ := by rfl

/-- Joint $(h, \tau) \to (0^+, 0^+)$ vanishing of `picardMeshStepRate`: as fine mesh size $h > 0$
and time step $\tau > 0$ tend simultaneously to $0$, the Picard contraction factor tends to $0$. -/
theorem tendsto_picardMeshStepRate_zero (N : ℕ) (κ_min β_min L_κ L_Q D_slab C_U M_U0 C_β : ℝ) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦ picardMeshStepRate N κ_min β_min L_κ L_Q D_slab C_U M_U0 C_β p.1 p.2)
      (nhdsWithin (0, 0) (Ioi 0 ×ˢ Ioi 0)) (nhds 0) := by
  let C_fn (p : ℝ × ℝ) : ℝ := picardLipschitzConst N κ_min β_min L_κ L_Q
    (D_slab * (C_U * (p.1 + p.2) + M_U0)) (C_U * (p.1 + p.2) + M_U0)
  let q_fn (p : ℝ × ℝ) : ℝ := p.2 * C_fn p / (1 - p.2 * C_β)
  have hcont_C : Continuous C_fn := by
    have hC_eq : C_fn = fun p : ℝ × ℝ ↦
        L_κ ^ 2 * (C_U * (p.1 + p.2) + M_U0) ^ 2 / (2 * κ_min) +
          2 * (N : ℝ) * (D_slab * (C_U * (p.1 + p.2) + M_U0)) ^ 2 * L_Q ^ 2 / β_min := by
      funext p; exact picardLipschitzConst_def N κ_min β_min L_κ L_Q _ _
    rw [hC_eq]; fun_prop
  have hcont_q : ContinuousAt q_fn (0, 0) :=
    ((continuous_snd.mul hcont_C).continuousAt).div
      ((continuous_const.sub (continuous_snd.mul continuous_const)).continuousAt) (by norm_num)
  have htend : Filter.Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (q_fn p))
      (nhdsWithin (0, 0) (Ioi 0 ×ˢ Ioi 0)) (nhds (Real.sqrt (q_fn (0, 0)))) :=
    (Real.continuous_sqrt.continuousAt.comp hcont_q).tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Real.sqrt (q_fn (0, 0)) = 0 := by simp [q_fn]
  rw [h0] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hτ : p.2 ≠ 0 := hp.2.ne'
  rw [picardMeshStepRate_def, picardContractionRate_def]
  congr 1; dsimp only [q_fn, C_fn]; field_simp [hτ]

end ContractionRates

end Papers.arxiv_2205_11294
