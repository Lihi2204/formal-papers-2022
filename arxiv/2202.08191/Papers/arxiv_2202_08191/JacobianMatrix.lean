module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Rahm, "Sampling The Lowest Eigenfunction
   to Recover the Potential in a One-Dimensional Schrödinger Equation", arXiv:2202.08191 (v1,
   2022-02-16), https://arxiv.org/abs/2202.08191. Original paper copyright (c) 2022 Rob Rahm,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (CC BY 4.0 Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2202_08191.BasisSelection
public import Papers.arxiv_2202_08191.FrechetAndAsymptotics
public import Papers.arxiv_2202_08191.SchrodingerIVP

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Sampled Fréchet Jacobian Matrices, Continuity, and Invertibility

Formalizes the finite-dimensional sampled Fréchet and free-potential Jacobian matrices from Rob
Rahm's inverse Sturm--Liouville sampling method (`arXiv:2202.08191v1`, 2022-02-16), their joint
$(q, \lambda)$-perturbation and determinant-continuity theory, and concrete invertibility and
singularity witnesses.

## Main declarations

* **Eigenfunction normalization**:
  `Papers.arxiv_2202_08191.schrodingerY2_eq_inv_deriv_mul_of_eigenpair`.
* **Joint $(q, \lambda)$-stability and continuity**:
  `Papers.arxiv_2202_08191.norm_schrodingerSol_sub_le`,
  `Papers.arxiv_2202_08191.norm_schrodingerY1_sub_le`,
  `Papers.arxiv_2202_08191.norm_schrodingerY2_sub_joint_le`,
  `Papers.arxiv_2202_08191.continuous_schrodingerY1`,
  `Papers.arxiv_2202_08191.continuous_schrodingerY2`,
  `Papers.arxiv_2202_08191.frechetKernelFactor`,
  `Papers.arxiv_2202_08191.abs_frechetKernelFactor_sub_le`,
  `Papers.arxiv_2202_08191.abs_frechetKernel_sub_le`,
  `Papers.arxiv_2202_08191.abs_frechetKernel_zero_le_one_fourth`.
* **Jacobian matrices**: `Papers.arxiv_2202_08191.frechetJacobian`,
  `Papers.arxiv_2202_08191.freeJacobian`, `Papers.arxiv_2202_08191.appendixJacobian`,
  `Papers.arxiv_2202_08191.frechetJacobian_zero_eq_freeJacobian`,
  `Papers.arxiv_2202_08191.appendixJacobian_eq_neg_freeJacobian`,
  `Papers.arxiv_2202_08191.frechetJacobian_mulVec_eq_schrodingerFrechetCLM`.
* **Determinant continuity and invertibility**:
  `Papers.arxiv_2202_08191.continuous_frechetJacobian`,
  `Papers.arxiv_2202_08191.continuous_frechetJacobian_det`,
  `Papers.arxiv_2202_08191.isOpen_isUnit_frechetJacobian`,
  `Papers.arxiv_2202_08191.exists_isUnit_frechetJacobian_nhds`.
* **Explicit `Fin 2` witnesses**:
  `Papers.arxiv_2202_08191.freeJacobian_pi_sq_evenCosineUnnorm_eq`,
  `Papers.arxiv_2202_08191.isUnit_freeJacobian_pi_sq_evenCosineUnnorm`,
  `Papers.arxiv_2202_08191.freeJacobian_pi_sq_evenCosineMode_eq`,
  `Papers.arxiv_2202_08191.isUnit_freeJacobian_pi_sq_evenCosineMode`,
  `Papers.arxiv_2202_08191.exists_isUnit_frechetJacobian_nhds_pi_sq`,
  `Papers.arxiv_2202_08191.erratum_sec31_jacobian_arg_counterexample`,
  `Papers.arxiv_2202_08191.freeJacobian_two_pi_sq_row_eq_neg_two_smul`,
  `Papers.arxiv_2202_08191.det_freeJacobian_two_pi_sq_evenCosineUnnorm_eq_zero`,
  `Papers.arxiv_2202_08191.det_freeJacobian_two_pi_sq_evenShiftedLegendre_eq_zero`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.08191v1`, 2022-02-16):
* Section 2 (`lines 324–326`): eigenfunction derivative normalization
  `schrodingerY2_eq_inv_deriv_mul_of_eigenpair`.
* Section 3.1 (`lines 513–523`) and Section 4 (`lines 1017–1039`): `frechetJacobian`,
  `freeJacobian`, `appendixJacobian`, and `erratum_sec31_jacobian_arg_counterexample`.
* Section 3.2 (`lines 627–628, 641–656`): `abs_frechetKernel_zero_le_one_fourth`,
  `continuous_frechetJacobian_det`, `exists_isUnit_frechetJacobian_nhds`, and explicit
  invertibility/singularity computations at `√λ = π` and `√λ = 2π`.

## Formalization Notes

1. `lines 516–521`: prints `s_λ(1 - t)` inside the `j, l` Jacobian integral over `[0, x_j]` and
   the RHS `0 = y₂(1, λ, q_k) + J d` (corrected in `line 643` to `s_λ(x_j - t)`; refuted at
   `λ = π²`, `X = ![1/2, 1]` by `erratum_sec31_jacobian_arg_counterexample`).
2. `lines 652–656`: asserts without qualification that evenly spaced sample points at `√λ = kπ`
   yield an injective Jacobian. For `k = 2` (`λ = (2π)²`) and `X = ![1/2, 1]` (or any evenly
   spaced sample set containing both `1/2` and `1`), every continuous basis symmetric about `1/2`
   satisfies `row j = -2 • row i` and therefore `det = 0`
   (`freeJacobian_two_pi_sq_row_eq_neg_two_smul`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_08191

/-! ### 1. Eigenfunction Normalization and Joint $(q, \lambda)$-Stability -/

section JointStability

private lemma ae_Icc_of_ae_unitIntervalMeasure_local {P : ℝ → Prop}
    (h : ∀ᵐ t ∂unitIntervalMeasure, P t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 x → P t := by
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc] at h
  exact h.mono fun t ht hmem ↦ ht ⟨hmem.1, hmem.2.trans hx.2⟩

private lemma ae_uIoc_of_ae_unitIntervalMeasure_local {P : ℝ → Prop}
    (h : ∀ᵐ t ∂unitIntervalMeasure, P t) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 x → P t := by
  rw [unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc] at h
  exact h.mono fun t ht hmem ↦ by
    rw [uIoc_of_le hx.1] at hmem
    exact ht ⟨hmem.1.le, hmem.2.trans hx.2⟩

private lemma integral_weight_schrodinger_le_local {𝕜 : Type*} [RCLike 𝕜]
    (q : L2Unit 𝕜) (lam : 𝕜) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..x, (1 + ‖q s - lam‖) ≤ 1 + ‖q‖ + ‖lam‖ := by
  have hk_iv : IntervalIntegrable (fun s ↦ 1 + ‖q s - lam‖) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (isCaratheodoryLipschitzOn_schrodingerField q lam).integrableOn_bound
  have h1 := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Eventually.of_forall fun _ ↦ by positivity) hk_iv
  have hi_1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hi_q : IntervalIntegrable (fun s ↦ ‖q s‖) volume 0 1 := (intervalIntegrable_of_l2Unit q).norm
  have hi_lam : IntervalIntegrable (fun _ : ℝ ↦ ‖lam‖) volume 0 1 := intervalIntegrable_const
  have hi_ql : IntervalIntegrable (fun s ↦ ‖q s - lam‖) volume 0 1 :=
    ((intervalIntegrable_of_l2Unit q).sub intervalIntegrable_const).norm
  have h2 : ∫ s in (0 : ℝ)..1, (1 + ‖q s - lam‖) ≤
      ∫ s in (0 : ℝ)..1, (1 + (‖q s‖ + ‖lam‖)) :=
    intervalIntegral.integral_mono_ae zero_le_one (hi_1.add hi_ql) (hi_1.add (hi_q.add hi_lam))
      (Eventually.of_forall fun s ↦ by dsimp only; gcongr; exact norm_sub_le _ _)
  have h3 : ∫ s in (0 : ℝ)..1, (1 + (‖q s‖ + ‖lam‖)) =
      1 + (∫ s in (0 : ℝ)..1, ‖q s‖) + ‖lam‖ := by
    rw [intervalIntegral.integral_add hi_1 (hi_q.add hi_lam),
      intervalIntegral.integral_add hi_q hi_lam, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp; ring
  exact h1.trans (h2.trans (h3.le.trans (by linarith [l2Unit_l1_norm_le q])))

/-- **Eigenfunction initial-slope normalization**: any Dirichlet eigenfunction `y` of
`-y'' + q y = λ y` has nonzero initial slope `y₀' = derivWithin y (Icc 0 1) 0 ≠ 0`, and normalizing
by `y₀'⁻¹` recovers `schrodingerY2 q lam` identically on `[0, 1]`. -/
theorem schrodingerY2_eq_inv_deriv_mul_of_eigenpair {𝕜 : Type*} [RCLike 𝕜] {q : L2Unit 𝕜}
    {lam : 𝕜} {y : ℝ → 𝕜} (hy : IsSchrodingerDirichletEigenpair (⇑q) lam y) :
    derivWithin y (Set.Icc 0 1) 0 ≠ 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        schrodingerY2 q lam x = (derivWithin y (Set.Icc 0 1) 0)⁻¹ * y x := by
  have hy_eq : Set.EqOn y (schrodingerSol q lam 0 (derivWithin y (Set.Icc 0 1) 0))
      (Set.Icc 0 1) := by
    simpa only [hy.2.1] using eqOn_schrodingerSol_of_isSchrodingerSolOn hy.1
  have hne : derivWithin y (Set.Icc 0 1) 0 ≠ 0 := by
    intro h0
    rcases hy with ⟨_, _, _, t₀, ht₀, hyt₀⟩
    have hsol0 : schrodingerSol q lam (0 : 𝕜) 0 t₀ = 0 := by
      have h0eq : Set.EqOn (0 : ℝ → 𝕜) (schrodingerSol q lam 0 0) (Set.Icc 0 1) :=
        eqOn_schrodingerSol_of_isSchrodingerIVPSolOn
          ⟨0, continuousOn_const, continuousOn_const, by simp,
            rfl, rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      exact (h0eq ht₀).symm
    have ht₀_eq := hy_eq ht₀
    rw [h0, hsol0] at ht₀_eq
    exact hyt₀ ht₀_eq
  refine ⟨hne, fun x hx ↦ ?_⟩
  rw [hy_eq hx, schrodingerSol_eq_add q lam 0 (derivWithin y (Set.Icc 0 1) 0) hx,
    zero_mul, zero_add, inv_mul_cancel_left₀ hne]

/-- **Joint $(q, \lambda)$-perturbation bound** on `[0, 1]` for `schrodingerSol` and
`schrodingerSolDeriv`, proved via `ODE.norm_sub_le_of_eq_add_intervalIntegral`. -/
theorem norm_schrodingerSol_sub_le {𝕜 : Type*} [RCLike 𝕜] (q₁ q₂ : L2Unit 𝕜)
    (lam₁ lam₂ y₀ y₁ : 𝕜) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    max ‖schrodingerSol q₁ lam₁ y₀ y₁ x - schrodingerSol q₂ lam₂ y₀ y₁ x‖
        ‖schrodingerSolDeriv q₁ lam₁ y₀ y₁ x - schrodingerSolDeriv q₂ lam₂ y₀ y₁ x‖ ≤
      max ‖y₀‖ ‖y₁‖ * Real.exp (2 + ‖q₁‖ + ‖lam₁‖ + ‖q₂‖ + ‖lam₂‖) *
        (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by
  have hf₁ := isCaratheodoryLipschitzOn_schrodingerField q₁ lam₁
  have hf₂ := isCaratheodoryLipschitzOn_schrodingerField q₂ lam₂
  let x₁ : ℝ → 𝕜 × 𝕜 :=
    fun t ↦ (schrodingerSol q₁ lam₁ y₀ y₁ t, schrodingerSolDeriv q₁ lam₁ y₀ y₁ t)
  let x₂ : ℝ → 𝕜 × 𝕜 :=
    fun t ↦ (schrodingerSol q₂ lam₂ y₀ y₁ t, schrodingerSolDeriv q₂ lam₂ y₀ y₁ t)
  have hx₁_eq : x₁ = hf₁.forwardSol (y₀, y₁) := funext fun t ↦ by
    ext <;> simp [x₁, schrodingerSol_def, schrodingerSolDeriv_def]
  have hx₂_eq : x₂ = hf₂.forwardSol (y₀, y₁) := funext fun t ↦ by
    ext <;> simp [x₂, schrodingerSol_def, schrodingerSolDeriv_def]
  have hx₁_cont : ContinuousOn x₁ (Set.Icc 0 1) :=
    (continuousOn_schrodingerSol q₁ lam₁ y₀ y₁).prodMk
      (continuousOn_schrodingerSolDeriv q₁ lam₁ y₀ y₁)
  have hx₂_cont : ContinuousOn x₂ (Set.Icc 0 1) :=
    (continuousOn_schrodingerSol q₂ lam₂ y₀ y₁).prodMk
      (continuousOn_schrodingerSolDeriv q₂ lam₂ y₀ y₁)
  have hf₂_int : IntegrableOn (fun s ↦ schrodingerField (⇑q₂) lam₂ s (x₂ s)) (Set.Icc 0 1) := by
    rw [hx₂_eq]; exact hf₂.integrableOn_comp (hf₂.continuousOn_forwardSol (y₀, y₁))
  have hsol₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x₁ t = x₁ 0 + ∫ s in (0 : ℝ)..t, schrodingerField (⇑q₁) lam₁ s (x₁ s) := by
    intro t ht
    have hfw := hf₁.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ht
    rw [← hx₁_eq] at hfw
    simpa only [x₁, schrodingerSol_zero, schrodingerSolDeriv_zero] using hfw
  have hsol₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x₂ t = x₂ 0 + ∫ s in (0 : ℝ)..t, schrodingerField (⇑q₂) lam₂ s (x₂ s) := by
    intro t ht
    have hfw := hf₂.forwardSol_eq_add_intervalIntegral (y₀, y₁) t ht
    rw [← hx₂_eq] at hfw
    simpa only [x₂, schrodingerSol_zero, schrodingerSolDeriv_zero] using hfw
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁ hx₁_cont hx₂_cont hf₂_int
    hsol₁ hsol₂ x hx
  have hx0 : ‖x₁ 0 - x₂ 0‖ = 0 := by
    simp [x₁, x₂, schrodingerSol_zero, schrodingerSolDeriv_zero]
  let M₂ : ℝ := max ‖y₀‖ ‖y₁‖ * Real.exp (1 + ‖q₂‖ + ‖lam₂‖)
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hf₁_x₂_int : IntegrableOn (fun s ↦ schrodingerField (⇑q₁) lam₁ s (x₂ s)) (Set.Icc 0 1) :=
    hf₁.integrableOn_comp hx₂_cont
  have hdiff_int : IntervalIntegrable
      (fun s ↦ ‖schrodingerField (⇑q₁) lam₁ s (x₂ s) - schrodingerField (⇑q₂) lam₂ s (x₂ s)‖)
      volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((hf₁_x₂_int.sub hf₂_int).mono_set (Set.Icc_subset_Icc_right hx.2)).norm
  have hrhs_int : IntervalIntegrable (fun s ↦ M₂ * (‖(q₁ - q₂) s‖ + ‖lam₁ - lam₂‖)) volume 0 1 :=
    (((intervalIntegrable_of_l2Unit (q₁ - q₂)).norm).add intervalIntegrable_const).const_mul M₂
  have hdiff_ae : ∀ᵐ s ∂volume, s ∈ Set.Icc 0 x →
      ‖schrodingerField (⇑q₁) lam₁ s (x₂ s) - schrodingerField (⇑q₂) lam₂ s (x₂ s)‖ ≤
        M₂ * (‖(q₁ - q₂) s‖ + ‖lam₁ - lam₂‖) := by
    filter_upwards [ae_Icc_of_ae_unitIntervalMeasure_local
      (MeasureTheory.Lp.coeFn_sub q₁ q₂) hx] with s hs hmem
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1, hmem.2.trans hx.2⟩
    have hsol₂_bd : ‖schrodingerSol q₂ lam₂ y₀ y₁ s‖ ≤ M₂ :=
      norm_schrodingerSol_le q₂ lam₂ y₀ y₁ hs01
    have hsub_eq : schrodingerField (⇑q₁) lam₁ s (x₂ s) - schrodingerField (⇑q₂) lam₂ s (x₂ s) =
        (0, ((q₁ s - q₂ s) - (lam₁ - lam₂)) * schrodingerSol q₂ lam₂ y₀ y₁ s) := by
      ext <;> simp only [schrodingerField_def, x₂, Prod.fst_sub, Prod.snd_sub, sub_self]; ring
    rw [hsub_eq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_mul, mul_comm]
    calc ‖schrodingerSol q₂ lam₂ y₀ y₁ s‖ * ‖(q₁ s - q₂ s) - (lam₁ - lam₂)‖
      _ ≤ M₂ * (‖q₁ s - q₂ s‖ + ‖lam₁ - lam₂‖) :=
          mul_le_mul hsol₂_bd (norm_sub_le _ _) (norm_nonneg _) hM₂_nn
      _ = M₂ * (‖(q₁ - q₂) s‖ + ‖lam₁ - lam₂‖) := by rw [hs hmem, Pi.sub_apply]
  have hint_le : ∫ s in (0 : ℝ)..x,
      ‖schrodingerField (⇑q₁) lam₁ s (x₂ s) - schrodingerField (⇑q₂) lam₂ s (x₂ s)‖ ≤
      M₂ * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by
    calc ∫ s in (0 : ℝ)..x,
          ‖schrodingerField (⇑q₁) lam₁ s (x₂ s) - schrodingerField (⇑q₂) lam₂ s (x₂ s)‖
      _ ≤ ∫ s in (0 : ℝ)..x, M₂ * (‖(q₁ - q₂) s‖ + ‖lam₁ - lam₂‖) :=
          intervalIntegral.integral_mono_ae_restrict hx.1 hdiff_int
            (hrhs_int.mono_set (by
              rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hx.1]
              exact Set.Icc_subset_Icc_right hx.2))
            ((ae_restrict_iff' measurableSet_Icc).mpr hdiff_ae)
      _ ≤ ∫ s in (0 : ℝ)..1, M₂ * (‖(q₁ - q₂) s‖ + ‖lam₁ - lam₂‖) :=
          intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
            (Eventually.of_forall fun _ ↦ by positivity) hrhs_int
      _ = M₂ * ((∫ s in (0 : ℝ)..1, ‖(q₁ - q₂) s‖) + ‖lam₁ - lam₂‖) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (intervalIntegrable_of_l2Unit (q₁ - q₂)).norm
              intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, one_smul]
      _ ≤ M₂ * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by gcongr; exact l2Unit_l1_norm_le (q₁ - q₂)
  have hexp_le : Real.exp (∫ s in (0 : ℝ)..x, (1 + ‖q₁ s - lam₁‖)) ≤
      Real.exp (1 + ‖q₁‖ + ‖lam₁‖) :=
    Real.exp_le_exp.mpr (integral_weight_schrodinger_le_local q₁ lam₁ hx)
  have hexp_mul : M₂ * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) * Real.exp (1 + ‖q₁‖ + ‖lam₁‖) =
      max ‖y₀‖ ‖y₁‖ * Real.exp (2 + ‖q₁‖ + ‖lam₁‖ + ‖q₂‖ + ‖lam₂‖) *
        (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by
    dsimp only [M₂]
    calc max ‖y₀‖ ‖y₁‖ * Real.exp (1 + ‖q₂‖ + ‖lam₂‖) * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) *
          Real.exp (1 + ‖q₁‖ + ‖lam₁‖)
      _ = max ‖y₀‖ ‖y₁‖ * (Real.exp (1 + ‖q₂‖ + ‖lam₂‖) * Real.exp (1 + ‖q₁‖ + ‖lam₁‖)) *
          (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by ring
      _ = max ‖y₀‖ ‖y₁‖ * Real.exp ((1 + ‖q₂‖ + ‖lam₂‖) + (1 + ‖q₁‖ + ‖lam₁‖)) *
          (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by rw [← Real.exp_add]
      _ = _ := by
          rw [show (1 + ‖q₂‖ + ‖lam₂‖) + (1 + ‖q₁‖ + ‖lam₁‖) =
            2 + ‖q₁‖ + ‖lam₁‖ + ‖q₂‖ + ‖lam₂‖ by ring]
  rw [hx0, zero_add] at hgr
  refine hgr.trans ?_
  calc (∫ s in (0 : ℝ)..x,
          ‖schrodingerField (⇑q₁) lam₁ s (x₂ s) - schrodingerField (⇑q₂) lam₂ s (x₂ s)‖) *
          Real.exp (∫ s in (0 : ℝ)..x, (1 + ‖q₁ s - lam₁‖))
    _ ≤ (M₂ * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖)) * Real.exp (1 + ‖q₁‖ + ‖lam₁‖) :=
        mul_le_mul hint_le hexp_le (by positivity) (by positivity)
    _ = _ := hexp_mul

/-- Joint $(q, \lambda)$-Lipschitz bound for `schrodingerY1` on `[0, 1]`. -/
theorem norm_schrodingerY1_sub_le {𝕜 : Type*} [RCLike 𝕜] (q₁ q₂ : L2Unit 𝕜) (lam₁ lam₂ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY1 q₁ lam₁ x - schrodingerY1 q₂ lam₂ x‖ ≤
      Real.exp (2 + ‖q₁‖ + ‖lam₁‖ + ‖q₂‖ + ‖lam₂‖) * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by
  simpa only [schrodingerY1_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] using
    (le_max_left _ _).trans (norm_schrodingerSol_sub_le q₁ q₂ lam₁ lam₂ 1 0 hx)

/-- Joint $(q, \lambda)$-Lipschitz bound for `schrodingerY2` on `[0, 1]`. -/
theorem norm_schrodingerY2_sub_joint_le {𝕜 : Type*} [RCLike 𝕜] (q₁ q₂ : L2Unit 𝕜) (lam₁ lam₂ : 𝕜)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖schrodingerY2 q₁ lam₁ x - schrodingerY2 q₂ lam₂ x‖ ≤
      Real.exp (2 + ‖q₁‖ + ‖lam₁‖ + ‖q₂‖ + ‖lam₂‖) * (‖q₁ - q₂‖ + ‖lam₁ - lam₂‖) := by
  simpa only [schrodingerY2_def, norm_zero, norm_one, max_eq_right zero_le_one, one_mul] using
    (le_max_left _ _).trans (norm_schrodingerSol_sub_le q₁ q₂ lam₁ lam₂ 0 1 hx)

/-- Joint continuity of `(p, lam) ↦ schrodingerY1 p lam x` for `x ∈ [0, 1]`. -/
theorem continuous_schrodingerY1 {𝕜 : Type*} [RCLike 𝕜] {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun pl : L2Unit 𝕜 × 𝕜 ↦ schrodingerY1 pl.1 pl.2 x) := by
  rw [Metric.continuous_iff]
  rintro ⟨p₀, lam₀⟩ ε hε
  let M : ℝ := Real.exp (4 + 2 * ‖p₀‖ + 2 * ‖lam₀‖)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun ⟨p, lam⟩ hdist ↦ ?_⟩
  have hmax : dist (p, lam) (p₀, lam₀) = max (dist p p₀) (dist lam lam₀) := Prod.dist_eq
  have hp_lt : ‖p - p₀‖ < min 1 (ε / (2 * M)) := by
    rw [← dist_eq_norm]
    linarith [hmax, le_max_left (dist p p₀) (dist lam lam₀), hdist]
  have hl_lt : ‖lam - lam₀‖ < min 1 (ε / (2 * M)) := by
    rw [← dist_eq_norm]
    linarith [hmax, le_max_right (dist p p₀) (dist lam lam₀), hdist]
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 :=
    calc ‖p‖ = ‖(p - p₀) + p₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + 1 := by linarith [hp_lt.le.trans (min_le_left _ _)]
  have hl_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 :=
    calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
      _ ≤ ‖lam₀‖ + 1 := by linarith [hl_lt.le.trans (min_le_left _ _)]
  have hbd := norm_schrodingerY1_sub_le p p₀ lam lam₀ hx
  have hexp : Real.exp (2 + ‖p‖ + ‖lam‖ + ‖p₀‖ + ‖lam₀‖) ≤ M :=
    Real.exp_le_exp.mpr (by linarith)
  rw [dist_eq_norm]
  calc ‖schrodingerY1 p lam x - schrodingerY1 p₀ lam₀ x‖
    _ ≤ M * (‖p - p₀‖ + ‖lam - lam₀‖) := hbd.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
    _ < M * (2 * (ε / (2 * M))) := by
        gcongr; linarith [hp_lt.trans_le (min_le_right _ _), hl_lt.trans_le (min_le_right _ _)]
    _ = ε := by field_simp [hM.ne']

/-- Joint continuity of `(p, lam) ↦ schrodingerY2 p lam x` for `x ∈ [0, 1]`. -/
theorem continuous_schrodingerY2 {𝕜 : Type*} [RCLike 𝕜] {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun pl : L2Unit 𝕜 × 𝕜 ↦ schrodingerY2 pl.1 pl.2 x) := by
  rw [Metric.continuous_iff]
  rintro ⟨p₀, lam₀⟩ ε hε
  let M : ℝ := Real.exp (4 + 2 * ‖p₀‖ + 2 * ‖lam₀‖)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun ⟨p, lam⟩ hdist ↦ ?_⟩
  have hmax : dist (p, lam) (p₀, lam₀) = max (dist p p₀) (dist lam lam₀) := Prod.dist_eq
  have hp_lt : ‖p - p₀‖ < min 1 (ε / (2 * M)) := by
    rw [← dist_eq_norm]
    linarith [hmax, le_max_left (dist p p₀) (dist lam lam₀), hdist]
  have hl_lt : ‖lam - lam₀‖ < min 1 (ε / (2 * M)) := by
    rw [← dist_eq_norm]
    linarith [hmax, le_max_right (dist p p₀) (dist lam lam₀), hdist]
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 :=
    calc ‖p‖ = ‖(p - p₀) + p₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + 1 := by linarith [hp_lt.le.trans (min_le_left _ _)]
  have hl_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 :=
    calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
      _ ≤ ‖lam₀‖ + 1 := by linarith [hl_lt.le.trans (min_le_left _ _)]
  have hbd := norm_schrodingerY2_sub_joint_le p p₀ lam lam₀ hx
  have hexp : Real.exp (2 + ‖p‖ + ‖lam‖ + ‖p₀‖ + ‖lam₀‖) ≤ M :=
    Real.exp_le_exp.mpr (by linarith)
  rw [dist_eq_norm]
  calc ‖schrodingerY2 p lam x - schrodingerY2 p₀ lam₀ x‖
    _ ≤ M * (‖p - p₀‖ + ‖lam - lam₀‖) := hbd.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
    _ < M * (2 * (ε / (2 * M))) := by
        gcongr; linarith [hp_lt.trans_le (min_le_right _ _), hl_lt.trans_le (min_le_right _ _)]
    _ = ε := by field_simp [hM.ne']

/-- Interior factor `y₂(t) (y₁(t) y₂(x) - y₁(x) y₂(t))` of the Pöschel–Trubowitz Fréchet kernel. -/
noncomputable def frechetKernelFactor {𝕜 : Type*} [RCLike 𝕜] (p : L2Unit 𝕜) (lam : 𝕜)
    (t x : ℝ) : 𝕜 :=
  schrodingerY2 p lam t *
    (schrodingerY1 p lam t * schrodingerY2 p lam x - schrodingerY1 p lam x * schrodingerY2 p lam t)

/-- Definitional formula for `frechetKernelFactor`. -/
theorem frechetKernelFactor_def {𝕜 : Type*} [RCLike 𝕜] (p : L2Unit 𝕜) (lam : 𝕜) (t x : ℝ) :
    frechetKernelFactor p lam t x = schrodingerY2 p lam t *
      (schrodingerY1 p lam t * schrodingerY2 p lam x -
        schrodingerY1 p lam x * schrodingerY2 p lam t) := rfl

@[simp, grind =]
theorem frechetKernelFactor_apply {𝕜 : Type*} [RCLike 𝕜] (p : L2Unit 𝕜) (lam : 𝕜) (t x : ℝ) :
    frechetKernelFactor p lam t x = schrodingerY2 p lam t *
      (schrodingerY1 p lam t * schrodingerY2 p lam x -
        schrodingerY1 p lam x * schrodingerY2 p lam t) := rfl

private lemma norm_mul3_sub_mul3_le {𝕜 : Type*} [NormedRing 𝕜]
    {a₁ a₂ a₃ b₁ b₂ b₃ : 𝕜} {B : ℝ} (hB : 0 ≤ B)
    (_ha₁ : ‖a₁‖ ≤ B) (ha₂ : ‖a₂‖ ≤ B) (ha₃ : ‖a₃‖ ≤ B)
    (hb₁ : ‖b₁‖ ≤ B) (hb₂ : ‖b₂‖ ≤ B) (_hb₃ : ‖b₃‖ ≤ B) :
    ‖a₁ * a₂ * a₃ - b₁ * b₂ * b₃‖ ≤ B ^ 2 * (‖a₁ - b₁‖ + ‖a₂ - b₂‖ + ‖a₃ - b₃‖) := by
  have hsplit : a₁ * a₂ * a₃ - b₁ * b₂ * b₃ =
      (a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃) := by noncomm_ring
  rw [hsplit]
  have h1 : ‖(a₁ - b₁) * a₂ * a₃‖ ≤ B ^ 2 * ‖a₁ - b₁‖ := by
    calc ‖(a₁ - b₁) * a₂ * a₃‖ ≤ ‖a₁ - b₁‖ * ‖a₂‖ * ‖a₃‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖a₁ - b₁‖ * B * B := by gcongr
      _ = B ^ 2 * ‖a₁ - b₁‖ := by ring
  have h2 : ‖b₁ * (a₂ - b₂) * a₃‖ ≤ B ^ 2 * ‖a₂ - b₂‖ := by
    calc ‖b₁ * (a₂ - b₂) * a₃‖ ≤ ‖b₁‖ * ‖a₂ - b₂‖ * ‖a₃‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * ‖a₂ - b₂‖ * B := by gcongr
      _ = B ^ 2 * ‖a₂ - b₂‖ := by ring
  have h3 : ‖b₁ * b₂ * (a₃ - b₃)‖ ≤ B ^ 2 * ‖a₃ - b₃‖ := by
    calc ‖b₁ * b₂ * (a₃ - b₃)‖ ≤ ‖b₁‖ * ‖b₂‖ * ‖a₃ - b₃‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * B * ‖a₃ - b₃‖ := by gcongr
      _ = B ^ 2 * ‖a₃ - b₃‖ := by ring
  calc ‖(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃ + b₁ * b₂ * (a₃ - b₃)‖
    _ ≤ ‖(a₁ - b₁) * a₂ * a₃ + b₁ * (a₂ - b₂) * a₃‖ + ‖b₁ * b₂ * (a₃ - b₃)‖ := norm_add_le _ _
    _ ≤ (‖(a₁ - b₁) * a₂ * a₃‖ + ‖b₁ * (a₂ - b₂) * a₃‖) + ‖b₁ * b₂ * (a₃ - b₃)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ B ^ 2 * ‖a₁ - b₁‖ + B ^ 2 * ‖a₂ - b₂‖ + B ^ 2 * ‖a₃ - b₃‖ := by linarith
    _ = B ^ 2 * (‖a₁ - b₁‖ + ‖a₂ - b₂‖ + ‖a₃ - b₃‖) := by ring

/-- Uniform Lipschitz perturbation bound for `frechetKernelFactor` on `[0, 1] × [0, 1]` inside the
unit ball `‖p - p₀‖ ≤ 1, ‖lam - lam₀‖ ≤ 1`. -/
theorem abs_frechetKernelFactor_sub_le {𝕜 : Type*} [RCLike 𝕜] {p p₀ : L2Unit 𝕜}
    {lam lam₀ : 𝕜} (hp : ‖p - p₀‖ ≤ 1) (hl : ‖lam - lam₀‖ ≤ 1)
    {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖frechetKernelFactor p lam t x - frechetKernelFactor p₀ lam₀ t x‖ ≤
      6 * Real.exp (10 + 4 * ‖p₀‖ + 4 * ‖lam₀‖) * (‖p - p₀‖ + ‖lam - lam₀‖) := by
  let A : ℝ := 3 + ‖p₀‖ + ‖lam₀‖
  let B : ℝ := Real.exp A
  let E : ℝ := Real.exp (4 + 2 * ‖p₀‖ + 2 * ‖lam₀‖)
  have hp_norm : ‖p‖ ≤ ‖p₀‖ + 1 := by
    calc ‖p‖ = ‖(p - p₀) + p₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + 1 := by linarith
  have hl_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
    calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
      _ ≤ ‖lam₀‖ + 1 := by linarith
  have hy1t : ‖schrodingerY1 p lam t‖ ≤ B :=
    (norm_schrodingerY1_le p lam ht).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy1x : ‖schrodingerY1 p lam x‖ ≤ B :=
    (norm_schrodingerY1_le p lam hx).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy2t : ‖schrodingerY2 p lam t‖ ≤ B :=
    (norm_schrodingerY2_le p lam ht).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy2x : ‖schrodingerY2 p lam x‖ ≤ B :=
    (norm_schrodingerY2_le p lam hx).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy1t0 : ‖schrodingerY1 p₀ lam₀ t‖ ≤ B :=
    (norm_schrodingerY1_le p₀ lam₀ ht).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy1x0 : ‖schrodingerY1 p₀ lam₀ x‖ ≤ B :=
    (norm_schrodingerY1_le p₀ lam₀ hx).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy2t0 : ‖schrodingerY2 p₀ lam₀ t‖ ≤ B :=
    (norm_schrodingerY2_le p₀ lam₀ ht).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have hy2x0 : ‖schrodingerY2 p₀ lam₀ x‖ ≤ B :=
    (norm_schrodingerY2_le p₀ lam₀ hx).trans (Real.exp_le_exp.mpr (by dsimp only [A]; linarith))
  have d1t : ‖schrodingerY1 p lam t - schrodingerY1 p₀ lam₀ t‖ ≤ E * (‖p - p₀‖ + ‖lam - lam₀‖) :=
    (norm_schrodingerY1_sub_le p p₀ lam lam₀ ht).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have d1x : ‖schrodingerY1 p lam x - schrodingerY1 p₀ lam₀ x‖ ≤ E * (‖p - p₀‖ + ‖lam - lam₀‖) :=
    (norm_schrodingerY1_sub_le p p₀ lam lam₀ hx).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have d2t : ‖schrodingerY2 p lam t - schrodingerY2 p₀ lam₀ t‖ ≤ E * (‖p - p₀‖ + ‖lam - lam₀‖) :=
    (norm_schrodingerY2_sub_joint_le p p₀ lam lam₀ ht).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have d2x : ‖schrodingerY2 p lam x - schrodingerY2 p₀ lam₀ x‖ ≤ E * (‖p - p₀‖ + ‖lam - lam₀‖) :=
    (norm_schrodingerY2_sub_joint_le p p₀ lam lam₀ hx).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  have hT1 := norm_mul3_sub_mul3_le (by positivity) hy2t hy1t hy2x hy2t0 hy1t0 hy2x0
  have hT2 := norm_mul3_sub_mul3_le (by positivity) hy2t hy1x hy2t hy2t0 hy1x0 hy2t0
  have hsplit : frechetKernelFactor p lam t x - frechetKernelFactor p₀ lam₀ t x =
      (schrodingerY2 p lam t * schrodingerY1 p lam t * schrodingerY2 p lam x -
        schrodingerY2 p₀ lam₀ t * schrodingerY1 p₀ lam₀ t * schrodingerY2 p₀ lam₀ x) -
      (schrodingerY2 p lam t * schrodingerY1 p lam x * schrodingerY2 p lam t -
        schrodingerY2 p₀ lam₀ t * schrodingerY1 p₀ lam₀ x * schrodingerY2 p₀ lam₀ t) := by
    simp only [frechetKernelFactor_apply]; ring
  have hB2E : 6 * B ^ 2 * E = 6 * Real.exp (10 + 4 * ‖p₀‖ + 4 * ‖lam₀‖) := by
    dsimp only [B, A, E]
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [hsplit]
  calc ‖(schrodingerY2 p lam t * schrodingerY1 p lam t * schrodingerY2 p lam x -
          schrodingerY2 p₀ lam₀ t * schrodingerY1 p₀ lam₀ t * schrodingerY2 p₀ lam₀ x) -
        (schrodingerY2 p lam t * schrodingerY1 p lam x * schrodingerY2 p lam t -
          schrodingerY2 p₀ lam₀ t * schrodingerY1 p₀ lam₀ x * schrodingerY2 p₀ lam₀ t)‖
    _ ≤ ‖schrodingerY2 p lam t * schrodingerY1 p lam t * schrodingerY2 p lam x -
          schrodingerY2 p₀ lam₀ t * schrodingerY1 p₀ lam₀ t * schrodingerY2 p₀ lam₀ x‖ +
        ‖schrodingerY2 p lam t * schrodingerY1 p lam x * schrodingerY2 p lam t -
          schrodingerY2 p₀ lam₀ t * schrodingerY1 p₀ lam₀ x * schrodingerY2 p₀ lam₀ t‖ :=
        norm_sub_le _ _
    _ ≤ B ^ 2 * (‖schrodingerY2 p lam t - schrodingerY2 p₀ lam₀ t‖ +
          ‖schrodingerY1 p lam t - schrodingerY1 p₀ lam₀ t‖ +
          ‖schrodingerY2 p lam x - schrodingerY2 p₀ lam₀ x‖) +
        B ^ 2 * (‖schrodingerY2 p lam t - schrodingerY2 p₀ lam₀ t‖ +
          ‖schrodingerY1 p lam x - schrodingerY1 p₀ lam₀ x‖ +
          ‖schrodingerY2 p lam t - schrodingerY2 p₀ lam₀ t‖) := add_le_add hT1 hT2
    _ ≤ B ^ 2 * (3 * (E * (‖p - p₀‖ + ‖lam - lam₀‖))) +
        B ^ 2 * (3 * (E * (‖p - p₀‖ + ‖lam - lam₀‖))) := by gcongr <;> linarith
    _ = 6 * B ^ 2 * E * (‖p - p₀‖ + ‖lam - lam₀‖) := by ring
    _ = _ := by rw [hB2E]

/-- Uniform Lipschitz perturbation bound for `frechetKernel` on `[0, 1] × [0, 1]`. -/
theorem abs_frechetKernel_sub_le {𝕜 : Type*} [RCLike 𝕜] {p p₀ : L2Unit 𝕜} {lam lam₀ : 𝕜}
    (hp : ‖p - p₀‖ ≤ 1) (hl : ‖lam - lam₀‖ ≤ 1)
    {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖frechetKernel p lam t x - frechetKernel p₀ lam₀ t x‖ ≤
      6 * Real.exp (10 + 4 * ‖p₀‖ + 4 * ‖lam₀‖) * (‖p - p₀‖ + ‖lam - lam₀‖) := by
  by_cases htx : t ∈ Set.Icc 0 x
  · rw [frechetKernel_of_mem_Icc p lam htx, frechetKernel_of_mem_Icc p₀ lam₀ htx]
    exact abs_frechetKernelFactor_sub_le hp hl ht hx
  · rw [frechetKernel_of_notMem_Icc p lam htx, frechetKernel_of_notMem_Icc p₀ lam₀ htx,
      sub_self, norm_zero]
    positivity

/-- **Free-potential kernel bound**: for `0 < λ` and `0 ≤ t ≤ x ≤ 1`,
`|K₀(t, x; λ)| ≤ 1 / 4 ≤ 1`. -/
theorem abs_frechetKernel_zero_le_one_fourth {lam t x : ℝ} (hlam : 0 < lam)
    (ht0 : 0 ≤ t) (htx : t ≤ x) (hx1 : x ≤ 1) :
    |frechetKernel (0 : L2Unit ℝ) lam t x| ≤ 1 / 4 ∧
      |frechetKernel (0 : L2Unit ℝ) lam t x| ≤ 1 := by
  rw [frechetKernel_zero hlam ht0 htx hx1, abs_mul, freeKernelSin_apply, freeKernelSin_apply]
  have hw : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsin_mul (u : ℝ) (hu : 0 ≤ u) : |Real.sin (Real.sqrt lam * u) / Real.sqrt lam| ≤ u := by
    rw [abs_div, abs_of_pos hw]
    have h1 : |Real.sin (Real.sqrt lam * u)| ≤ |Real.sqrt lam * u| := Real.abs_sin_le_abs
    rw [abs_of_nonneg (mul_nonneg hw.le hu)] at h1
    exact (div_le_div_of_nonneg_right h1 hw.le).trans_eq (by field_simp [hw.ne'])
  have h1 := hsin_mul t ht0
  have h2 := hsin_mul (x - t) (sub_nonneg.mpr htx)
  have hprod : |Real.sin (Real.sqrt lam * t) / Real.sqrt lam| *
      |Real.sin (Real.sqrt lam * (x - t)) / Real.sqrt lam| ≤ t * (x - t) :=
    mul_le_mul h1 h2 (abs_nonneg _) ht0
  have hquarter : t * (x - t) ≤ 1 / 4 := by
    have hsq : 0 ≤ (t - x / 2) ^ 2 := sq_nonneg _
    have hxsq : x ^ 2 ≤ 1 := by nlinarith
    linarith
  exact ⟨hprod.trans hquarter, hprod.trans (hquarter.trans (by norm_num))⟩

end JointStability

/-! ### 2. Sampled Fréchet, Free-Potential, and Appendix Jacobian Matrices -/

section Jacobians

/-- Sampled `n × n` Fréchet Jacobian matrix at `(p, λ)` for sample points `X` and basis `φ`:
`J_{j, l} = ∫₀^{X j} K_p(t, X j; λ) φ_l(t) dt`. -/
noncomputable def frechetJacobian {n : ℕ} (p : L2Unit ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j l ↦ ∫ t in (0 : ℝ)..(X j), frechetKernelFactor p lam t (X j) * φ l t

/-- Definitional expansion of `frechetJacobian`. -/
theorem frechetJacobian_def {n : ℕ} (p : L2Unit ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) :
    frechetJacobian p lam X φ =
      Matrix.of fun j l ↦ ∫ t in (0 : ℝ)..(X j), frechetKernelFactor p lam t (X j) * φ l t := rfl

@[simp, grind =]
theorem frechetJacobian_apply {n : ℕ} (p : L2Unit ℝ) (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (j l : Fin n) :
    frechetJacobian p lam X φ j l =
      ∫ t in (0 : ℝ)..(X j), frechetKernelFactor p lam t (X j) * φ l t := rfl

/-- Sampled `n × n` free-potential (`p = 0`) Jacobian matrix:
`J_{j, l} = ∫₀^{X j} s_λ(t) s_λ(X j - t) φ_l(t) dt`. -/
noncomputable def freeJacobian {n : ℕ} (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j l ↦
    ∫ t in (0 : ℝ)..(X j), freeKernelSin lam t * freeKernelSin lam (X j - t) * φ l t

/-- Definitional expansion of `freeJacobian`. -/
theorem freeJacobian_def {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) :
    freeJacobian lam X φ =
      Matrix.of fun j l ↦
        ∫ t in (0 : ℝ)..(X j), freeKernelSin lam t * freeKernelSin lam (X j - t) * φ l t := rfl

@[simp, grind =]
theorem freeJacobian_apply {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (j l : Fin n) :
    freeJacobian lam X φ j l =
      ∫ t in (0 : ℝ)..(X j), freeKernelSin lam t * freeKernelSin lam (X j - t) * φ l t := rfl

/-- Sampled `n × n` Appendix Jacobian matrix with integrand
`sin(√λ t) sin(√λ (t - X j)) φ_l(t) / λ`. -/
noncomputable def appendixJacobian {n : ℕ} (lam : ℝ)
    (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j l ↦
    ∫ t in (0 : ℝ)..(X j),
      Real.sin (Real.sqrt lam * t) * Real.sin (Real.sqrt lam * (t - X j)) * φ l t / lam

/-- Definitional expansion of `appendixJacobian`. -/
theorem appendixJacobian_def {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) :
    appendixJacobian lam X φ =
      Matrix.of fun j l ↦
        ∫ t in (0 : ℝ)..(X j),
          Real.sin (Real.sqrt lam * t) * Real.sin (Real.sqrt lam * (t - X j)) * φ l t / lam := rfl

@[simp, grind =]
theorem appendixJacobian_apply {n : ℕ} (lam : ℝ) (X : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (j l : Fin n) :
    appendixJacobian lam X φ j l =
      ∫ t in (0 : ℝ)..(X j),
        Real.sin (Real.sqrt lam * t) * Real.sin (Real.sqrt lam * (t - X j)) * φ l t / lam := rfl

/-- At `p = 0`, `0 < λ`, and `X j ∈ [0, 1]`, `frechetJacobian 0 lam X φ` equals
`freeJacobian lam X φ`. -/
theorem frechetJacobian_zero_eq_freeJacobian {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) (φ : Fin n → ℝ → ℝ) :
    frechetJacobian (0 : L2Unit ℝ) lam X φ = freeJacobian lam X φ := by
  ext j l
  rw [frechetJacobian_apply, freeJacobian_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (hX j).1] at ht
  have hker := frechetKernel_zero hlam ht.1 ht.2 (hX j).2
  rw [frechetKernel_of_mem_Icc (0 : L2Unit ℝ) lam ht] at hker
  rw [frechetKernelFactor_apply, hker]

/-- The MATLAB Appendix matrix `appendixJacobian lam X φ` equals `-freeJacobian lam X φ`. -/
theorem appendixJacobian_eq_neg_freeJacobian {n : ℕ} (lam : ℝ) (X : Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) :
    appendixJacobian lam X φ = -freeJacobian lam X φ := by
  ext j l
  rw [appendixJacobian_apply, Matrix.neg_apply, freeJacobian_apply,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  by_cases hlam : lam ≤ 0
  · have hsqrt : Real.sqrt lam = 0 := Real.sqrt_eq_zero'.mpr hlam
    simp [freeKernelSin_apply, hsqrt]
  · push Not at hlam
    have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
    have hsin : Real.sin (Real.sqrt lam * (t - X j)) =
        -Real.sin (Real.sqrt lam * (X j - t)) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [freeKernelSin_apply, freeKernelSin_apply, hsin]
    field_simp [hlam.ne', (Real.sqrt_pos.mpr hlam).ne']
    rw [show Real.sqrt lam ^ 2 = Real.sqrt lam * Real.sqrt lam by ring, hsq]
    ring

/-- Matrix-vector action of `frechetJacobian` computes the directional Pöschel–Trubowitz Fréchet
derivative `schrodingerFrechetCLM`. -/
theorem frechetJacobian_mulVec_eq_schrodingerFrechetCLM {n : ℕ} (p : L2Unit ℝ) (lam : ℝ)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) (v : Fin n → ℝ)
    (j : Fin n) :
    (frechetJacobian p lam X φ *ᵥ v) j =
      schrodingerFrechetCLM p lam (X j) (∑ l : Fin n, v l • toL2Icc01 (φ l) (hφ l)) := by
  let ψ : Fin n → L2Unit ℝ := fun l ↦ toL2Icc01 (φ l) (hφ l)
  change (frechetJacobian p lam X φ *ᵥ v) j =
    schrodingerFrechetCLM p lam (X j) (∑ l : Fin n, v l • ψ l)
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, frechetJacobian_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_comm, schrodingerFrechetCLM_apply p lam (hX j) (ψ l)]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae : (⇑(ψ l) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] φ l := coeFn_toL2Icc01 (hφ l)
  filter_upwards [ae_uIoc_of_ae_unitIntervalMeasure_local hae (hX j)] with t ht hmem
  rw [ht hmem, frechetKernelFactor_apply]

end Jacobians

/-! ### 3. Determinant Continuity and Invertibility in Open Neighborhoods -/

section ContinuityAndInvertibility

private lemma continuous_frechetJacobian_entry {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) (j l : Fin n) :
    Continuous (fun pl : L2Unit ℝ × ℝ ↦ frechetJacobian pl.1 pl.2 X φ j l) := by
  obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ l)
  let Bφ' := max Bφ 0 + 1
  have hBφ' : 0 < Bφ' := by
    have : 0 ≤ max Bφ 0 := le_max_right _ _
    linarith
  rw [Metric.continuous_iff]
  rintro ⟨p₀, lam₀⟩ ε hε
  let M : ℝ := 6 * Real.exp (10 + 4 * ‖p₀‖ + 4 * |lam₀|)
  have hM : 0 < M := by positivity
  let δ := min 1 (ε / (2 * M * Bφ'))
  refine ⟨δ, lt_min one_pos (div_pos hε (by positivity)), fun ⟨p, lam⟩ hdist ↦ ?_⟩
  have hmax : dist (p, lam) (p₀, lam₀) = max (dist p p₀) (dist lam lam₀) := Prod.dist_eq
  have hp_lt : ‖p - p₀‖ < δ := by
    rw [← dist_eq_norm]
    linarith [hmax, le_max_left (dist p p₀) (dist lam lam₀), hdist]
  have hl_lt : |lam - lam₀| < δ := by
    rw [← Real.dist_eq]
    linarith [hmax, le_max_right (dist p p₀) (dist lam lam₀), hdist]
  have hp1 : ‖p - p₀‖ ≤ 1 := hp_lt.le.trans (min_le_left _ _)
  have hl1 : ‖lam - lam₀‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using hl_lt.le.trans (min_le_left _ _)
  have hcont (z : L2Unit ℝ) (μ : ℝ) :
      IntervalIntegrable (fun t ↦ frechetKernelFactor z μ t (X j) * φ l t) volume 0 (X j) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (hX j).1 ?_
    have hk_cont : ContinuousOn (fun t ↦ frechetKernelFactor z μ t (X j)) (Set.Icc 0 1) :=
      ((continuousOn_schrodingerSol z μ 0 1).mul
        (((continuousOn_schrodingerSol z μ 1 0).mul continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_schrodingerSol z μ 0 1))))
    exact (hk_cont.mono (Set.Icc_subset_Icc_right (hX j).2)).mul
      ((hφ l).mono (Set.Icc_subset_Icc_right (hX j).2))
  have hint_bnd :
      IntervalIntegrable (fun _ : ℝ ↦ M * (‖p - p₀‖ + |lam - lam₀|) * Bφ') volume 0 (X j) :=
    intervalIntegrable_const
  rw [Real.dist_eq, frechetJacobian_apply, frechetJacobian_apply,
    ← intervalIntegral.integral_sub (hcont p lam) (hcont p₀ lam₀)]
  calc |∫ t in (0 : ℝ)..(X j),
          (frechetKernelFactor p lam t (X j) * φ l t -
            frechetKernelFactor p₀ lam₀ t (X j) * φ l t)|
    _ ≤ ∫ t in (0 : ℝ)..(X j),
          |frechetKernelFactor p lam t (X j) * φ l t -
            frechetKernelFactor p₀ lam₀ t (X j) * φ l t| :=
        intervalIntegral.abs_integral_le_integral_abs (hX j).1
    _ ≤ ∫ t in (0 : ℝ)..(X j), M * (‖p - p₀‖ + |lam - lam₀|) * Bφ' := by
        refine intervalIntegral.integral_mono_on (hX j).1 ((hcont p lam).sub (hcont p₀ lam₀)).norm
          hint_bnd fun t ht ↦ ?_
        have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hX j).2⟩
        rw [← sub_mul, abs_mul]
        have hk := abs_frechetKernelFactor_sub_le hp1 hl1 ht01 (hX j)
        simp only [Real.norm_eq_abs] at hk
        have hφ_le : |φ l t| ≤ Bφ' := by
          have := hBφ t ht01
          rw [Real.norm_eq_abs] at this
          linarith [le_max_left Bφ 0]
        exact mul_le_mul hk hφ_le (abs_nonneg _) (by positivity)
    _ = (X j) * (M * (‖p - p₀‖ + |lam - lam₀|) * Bφ') := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ 1 * (M * (‖p - p₀‖ + |lam - lam₀|) * Bφ') :=
        mul_le_mul_of_nonneg_right (hX j).2 (by positivity)
    _ < M * (2 * (ε / (2 * M * Bφ'))) * Bφ' := by
        rw [one_mul]; gcongr
        linarith [hp_lt.trans_le (min_le_right _ _), hl_lt.trans_le (min_le_right _ _)]
    _ = ε := by field_simp [hM.ne', hBφ'.ne']

/-- Joint continuity of `(p, lam) ↦ frechetJacobian p lam X φ` on `L2Unit ℝ × ℝ`. -/
theorem continuous_frechetJacobian {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) :
    Continuous (fun pl : L2Unit ℝ × ℝ ↦ frechetJacobian pl.1 pl.2 X φ) :=
  continuous_matrix (continuous_frechetJacobian_entry hX hφ)

/-- Joint continuity of the Jacobian determinant `(p, lam) ↦ (frechetJacobian p lam X φ).det`. -/
theorem continuous_frechetJacobian_det {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) :
    Continuous (fun pl : L2Unit ℝ × ℝ ↦ (frechetJacobian pl.1 pl.2 X φ).det) :=
  (continuous_frechetJacobian hX hφ).matrix_det

/-- The set of pairs `(p, lam)` at which `frechetJacobian p lam X φ` is invertible is open in
`L2Unit ℝ × ℝ`. -/
theorem isOpen_isUnit_frechetJacobian {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1)) :
    IsOpen {pl : L2Unit ℝ × ℝ | IsUnit (frechetJacobian pl.1 pl.2 X φ)} := by
  have heq : {pl : L2Unit ℝ × ℝ | IsUnit (frechetJacobian pl.1 pl.2 X φ)} =
      (fun pl : L2Unit ℝ × ℝ ↦ (frechetJacobian pl.1 pl.2 X φ).det) ⁻¹' {d : ℝ | d ≠ 0} := by
    ext pl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_ne.preimage (continuous_frechetJacobian_det hX hφ)

/-- **Determinant-continuity invertibility**: if `freeJacobian lam₀ X φ` is invertible at
`(0, lam₀)` with `0 < lam₀`, then `frechetJacobian p lam X φ` remains invertible (and `mulVec` is
injective) on an open neighborhood `‖p‖ < δ, |lam - lam₀| < δ`. -/
theorem exists_isUnit_frechetJacobian_nhds {n : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {X : Fin n → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hunit : IsUnit (freeJacobian lam₀ X φ)) :
    ∃ δ > 0, ∀ p : L2Unit ℝ, ∀ lam : ℝ, ‖p‖ < δ → |lam - lam₀| < δ →
      IsUnit (frechetJacobian p lam X φ) ∧
        Function.Injective (frechetJacobian p lam X φ).mulVec := by
  have hmem : ((0 : L2Unit ℝ), lam₀) ∈
      {pl : L2Unit ℝ × ℝ | IsUnit (frechetJacobian pl.1 pl.2 X φ)} := by
    simpa only [Set.mem_ofPred_eq, frechetJacobian_zero_eq_freeJacobian hlam₀ hX φ] using hunit
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_isUnit_frechetJacobian hX hφ) _ hmem
  refine ⟨δ, hδ, fun p lam hp hl ↦ ?_⟩
  have hdist : dist (p, lam) ((0 : L2Unit ℝ), lam₀) < δ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero, Real.norm_eq_abs]
    exact max_lt hp hl
  have hu : IsUnit (frechetJacobian p lam X φ) := hball hdist
  exact ⟨hu, Matrix.mulVec_injective_iff_isUnit.mpr hu⟩

end ContinuityAndInvertibility

/-! ### 4. Concrete `Fin 2` Invertibility at `√λ = π` and Singularity at `√λ = 2π` -/

section ConcreteFinTwo

private lemma integral_sin_two_pi_half :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.sin (2 * Real.pi * t) = 1 / Real.pi := by
  have hsub := intervalIntegral.integral_comp_mul_left Real.sin
    (by positivity : 2 * Real.pi ≠ 0) (a := (0 : ℝ)) (b := 1 / 2)
  rw [mul_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, integral_sin,
    Real.cos_zero, Real.cos_pi, smul_eq_mul] at hsub
  rw [hsub]
  field_simp [Real.pi_ne_zero]
  ring

private lemma integral_sin_four_pi_half :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.sin (4 * Real.pi * t) = 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left Real.sin
    (by positivity : 4 * Real.pi ≠ 0) (a := (0 : ℝ)) (b := 1 / 2)
  rw [mul_zero, show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, integral_sin,
    Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero] at hsub
  exact hsub

/-- Exact `2 × 2` free Jacobian at `√λ = π` (`λ = π²`), sample points `X = ![1/2, 1]`, and the
unnormalized even cosine basis `{1, cos(2π t)}`. -/
theorem freeJacobian_pi_sq_evenCosineUnnorm_eq :
    freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineUnnorm l.val) =
      Matrix.of ![![1 / (2 * Real.pi ^ 3), 0],
        ![1 / (2 * Real.pi ^ 2), -(1 / (4 * Real.pi ^ 2))]] := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt (Real.pi ^ 2) = Real.pi := Real.sqrt_sq Real.pi_pos.le
  have hk_half (t : ℝ) :
      freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 / 2 - t) =
        Real.sin (2 * Real.pi * t) / (2 * Real.pi ^ 2) := by
    rw [freeKernelSin_apply, freeKernelSin_apply, hsqrt,
      show Real.pi * (1 / 2 - t) = Real.pi / 2 - Real.pi * t by ring,
      Real.sin_pi_div_two_sub, show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    field_simp [hpi]
  have hk_one (t : ℝ) :
      freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 - t) =
        (1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi ^ 2) := by
    rw [freeKernelSin_apply, freeKernelSin_apply, hsqrt,
      show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub,
      show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul,
      Real.cos_sq']
    field_simp [hpi]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, freeJacobian_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Fin.val_zero, evenCosineUnnorm_zero, mul_one]
    simp_rw [hk_half]
    rw [intervalIntegral.integral_div, integral_sin_two_pi_half]
    field_simp [hpi]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, freeJacobian_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one, evenCosineUnnorm_apply,
      Nat.cast_one, mul_one]
    have heq : (fun t ↦ freeKernelSin (Real.pi ^ 2) t *
        freeKernelSin (Real.pi ^ 2) (1 / 2 - t) * Real.cos (2 * Real.pi * t)) =
        fun t ↦ Real.sin (4 * Real.pi * t) / (4 * Real.pi ^ 2) := by
      ext t
      rw [hk_half, show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.sin_two_mul]
      field_simp [hpi]; ring
    rw [intervalIntegral.integral_congr fun t _ ↦ congrFun heq t, intervalIntegral.integral_div,
      integral_sin_four_pi_half, zero_div]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, freeJacobian_apply, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_zero, evenCosineUnnorm_zero, mul_one]
    simp_rw [hk_one]
    have hcos_int0 : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
      have h20 := integral_cosineHalfMode_mul 2 0
      simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h20
      have heq0 : (fun t ↦ Real.cos (2 * Real.pi * t)) =
          fun t ↦ cosineHalfMode 2 t * cosineHalfMode 0 t := by
        ext t
        have hcm0 : cosineHalfMode 0 t = 1 := cosineHalfMode_zero t
        have hcm2 : cosineHalfMode 2 t = Real.cos (2 * Real.pi * t) := by
          rw [cosineHalfMode_apply]; simp
        rw [hcm0, hcm2, mul_one]
      rw [intervalIntegral.integral_congr fun t _ ↦ congrFun heq0 t, h20]
    have hcos_int : IntervalIntegrable (fun t ↦ Real.cos (2 * Real.pi * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const hcos_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hcos_int0, sub_zero]
  · simp only [Fin.mk_one, Fin.isValue, freeJacobian_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.val_one, evenCosineUnnorm_apply, Nat.cast_one, mul_one]
    simp_rw [hk_one]
    have heq : (fun t ↦ (1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi ^ 2) *
          Real.cos (2 * Real.pi * t)) =
        fun t ↦ (cosineHalfMode 2 t * cosineHalfMode 0 t -
          cosineHalfMode 2 t * cosineHalfMode 2 t) / (2 * Real.pi ^ 2) := by
      ext t
      have hcm0 : cosineHalfMode 0 t = 1 := cosineHalfMode_zero t
      have hcm2 : cosineHalfMode 2 t = Real.cos (2 * Real.pi * t) := by
        rw [cosineHalfMode_apply]; simp
      rw [hcm0, hcm2]; ring
    have h20 := integral_cosineHalfMode_mul 2 0
    have h22 := integral_cosineHalfMode_mul 2 2
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h20 h22
    have hi0 : IntervalIntegrable
        (fun t ↦ cosineHalfMode 2 t * cosineHalfMode 0 t) volume 0 1 :=
      ((continuous_cosineHalfMode 2).mul (continuous_cosineHalfMode 0)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun t ↦ cosineHalfMode 2 t * cosineHalfMode 2 t) volume 0 1 :=
      ((continuous_cosineHalfMode 2).mul (continuous_cosineHalfMode 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_congr fun t _ ↦ congrFun heq t, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hi0 hi2, h20, h22, zero_sub]
    ring

/-- Invertibility of `freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l ↦ evenCosineUnnorm l.val)`. -/
theorem isUnit_freeJacobian_pi_sq_evenCosineUnnorm :
    IsUnit (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineUnnorm l.val)) ∧
      Function.Injective
        (freeJacobian (Real.pi ^ 2) ![1 / 2, 1]
          (fun l : Fin 2 ↦ evenCosineUnnorm l.val)).mulVec := by
  have hdet :
      (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineUnnorm l.val)).det =
        -(1 / (8 * Real.pi ^ 5)) := by
    rw [freeJacobian_pi_sq_evenCosineUnnorm_eq, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hne :
      (freeJacobian (Real.pi ^ 2) ![1 / 2, 1]
          (fun l : Fin 2 ↦ evenCosineUnnorm l.val)).det ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 5 Real.pi_ne_zero)))
  have hu : IsUnit
      (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineUnnorm l.val)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  exact ⟨hu, Matrix.mulVec_injective_iff_isUnit.mpr hu⟩

/-- Exact `2 × 2` free Jacobian at `√λ = π` (`λ = π²`), sample points `X = ![1/2, 1]`, and the
$L^2$-orthonormal even cosine basis `evenCosineMode`. -/
theorem freeJacobian_pi_sq_evenCosineMode_eq :
    freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val) =
      Matrix.of ![![1 / (2 * Real.pi ^ 3), 0],
        ![1 / (2 * Real.pi ^ 2), -(Real.sqrt 2 / (4 * Real.pi ^ 2))]] := by
  have hscale : ∀ i j : Fin 2,
      freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val) i j =
        (if j = 0 then (1 : ℝ) else Real.sqrt 2) *
          freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineUnnorm l.val) i j := by
    intro i j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_mul, freeJacobian_apply]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Fin.val_zero, evenCosineMode_zero, evenCosineUnnorm_zero]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, freeJacobian_apply]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Fin.val_one, evenCosineMode_succ, evenCosineUnnorm_apply]
      norm_num; ring
  ext i j
  rw [hscale i j, freeJacobian_pi_sq_evenCosineUnnorm_eq]
  fin_cases i <;> fin_cases j <;> simp; ring

/-- Invertibility of `freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l ↦ evenCosineMode l.val)`. -/
theorem isUnit_freeJacobian_pi_sq_evenCosineMode :
    IsUnit (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)) ∧
      Function.Injective
        (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)).mulVec := by
  have hdet :
      (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)).det =
        -(Real.sqrt 2 / (8 * Real.pi ^ 5)) := by
    rw [freeJacobian_pi_sq_evenCosineMode_eq, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hne :
      (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)).det ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 Real.pi_ne_zero)))
  have hu : IsUnit
      (freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  exact ⟨hu, Matrix.mulVec_injective_iff_isUnit.mpr hu⟩

/-- Open-neighborhood invertibility witness around `(0, π²)` for `X = ![1/2, 1]` and
`evenCosineMode`. -/
theorem exists_isUnit_frechetJacobian_nhds_pi_sq :
    ∃ δ > 0, ∀ p : L2Unit ℝ, ∀ lam : ℝ, ‖p‖ < δ → |lam - Real.pi ^ 2| < δ →
      IsUnit (frechetJacobian p lam ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)) ∧
        Function.Injective
          (frechetJacobian p lam ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val)).mulVec :=
  exists_isUnit_frechetJacobian_nhds (sq_pos_of_pos Real.pi_pos)
    (fun j ↦ by fin_cases j <;> simp; norm_num)
    (fun l ↦ (continuous_evenCosineMode l.val).continuousOn)
    isUnit_freeJacobian_pi_sq_evenCosineMode.1

/-- Concrete counterexample at `λ = π²`, `X = ![1/2, 1]`, and `φ = fun l ↦ evenCosineMode l.val`
refuting the `s_λ(1 - t)` kernel argument and `y₂(1, λ, q_k)` evaluation point in the printed
sampled equation: at `j = l = 0` (`X 0 = 1 / 2`), replacing `s_λ(X 0 - t)` by `s_λ(1 - t)` changes
the `(0, 0)` integral from `1 / (2 π³)` to `1 / (4 π²)`, and `schrodingerY2 0 (π²) (1 / 2) = 1 / π`
whereas `schrodingerY2 0 (π²) 1 = 0`. -/
theorem erratum_sec31_jacobian_arg_counterexample :
    (∫ t in (0 : ℝ)..((![1 / 2, 1] : Fin 2 → ℝ) 0),
        freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 - t) *
          evenCosineMode 0 t) = 1 / (4 * Real.pi ^ 2) ∧
      (∫ t in (0 : ℝ)..((![1 / 2, 1] : Fin 2 → ℝ) 0),
          freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 - t) *
            evenCosineMode 0 t) ≠
        freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val) 0 0 ∧
      schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2) ((![1 / 2, 1] : Fin 2 → ℝ) 0) =
        1 / Real.pi ∧
      schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2) 1 = 0 ∧
      schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2) ((![1 / 2, 1] : Fin 2 → ℝ) 0) ≠
        schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2) 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi ^ 2) = Real.pi := Real.sqrt_sq Real.pi_pos.le
  have hk_one (t : ℝ) :
      freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 - t) *
          evenCosineMode 0 t =
        (1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi ^ 2) := by
    rw [evenCosineMode_zero, mul_one, freeKernelSin_apply, freeKernelSin_apply, hsqrt,
      show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub,
      show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, Real.cos_sq']
    field_simp [hpi]; ring
  have hcos_half : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * t) = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_left Real.cos
      (by positivity : 2 * Real.pi ≠ 0) (a := (0 : ℝ)) (b := 1 / 2)
    rw [mul_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, integral_cos,
      Real.sin_pi, Real.sin_zero, sub_self, smul_zero] at hsub
    exact hsub
  have hint :
      (∫ t in (0 : ℝ)..((![1 / 2, 1] : Fin 2 → ℝ) 0),
          freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 - t) *
            evenCosineMode 0 t) = 1 / (4 * Real.pi ^ 2) := by
    simp only [Matrix.cons_val_zero]
    simp_rw [hk_one]
    have hcos_int :
        IntervalIntegrable (fun t ↦ Real.cos (2 * Real.pi * t)) volume 0 (1 / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 (1 / 2)
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub intervalIntegrable_const hcos_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hcos_half, sub_zero]
    ring
  have hj00 :
      freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val) 0 0 =
        1 / (2 * Real.pi ^ 3) := by
    rw [freeJacobian_pi_sq_evenCosineMode_eq]
    simp
  have hint_ne :
      (∫ t in (0 : ℝ)..((![1 / 2, 1] : Fin 2 → ℝ) 0),
          freeKernelSin (Real.pi ^ 2) t * freeKernelSin (Real.pi ^ 2) (1 - t) *
            evenCosineMode 0 t) ≠
        freeJacobian (Real.pi ^ 2) ![1 / 2, 1] (fun l : Fin 2 ↦ evenCosineMode l.val) 0 0 := by
    rw [hint, hj00]
    intro heq
    field_simp [hpi] at heq
    linarith [Real.pi_gt_three, heq]
  have hy_half :
      schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2) ((![1 / 2, 1] : Fin 2 → ℝ) 0) =
        1 / Real.pi := by
    simp only [Matrix.cons_val_zero]
    rw [schrodingerY2_zero_of_pos hlam (by norm_num), freeKernelSin_apply, hsqrt,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hy_one : schrodingerY2 (0 : L2Unit ℝ) (Real.pi ^ 2) 1 = 0 := by
    rw [schrodingerY2_zero_of_pos hlam (right_mem_Icc.mpr zero_le_one),
      freeKernelSin_apply, hsqrt, mul_one, Real.sin_pi, zero_div]
  refine ⟨hint, hint_ne, hy_half, hy_one, ?_⟩
  rw [hy_half, hy_one]
  exact div_ne_zero one_ne_zero hpi

/-- **Singularity at `√λ = 2π`**: for any reflection-symmetric continuous basis
`φ l (1 - x) = φ l x`, whenever sample points `X i = 1 / 2` and `X j = 1` appear at distinct indices
`i ≠ j`, row `j` of `freeJacobian ((2 * Real.pi) ^ 2) X φ` equals `-2 • row i`, so `det = 0`
and the Jacobian fails to be invertible or injective. -/
theorem freeJacobian_two_pi_sq_row_eq_neg_two_smul {n : ℕ} {X : Fin n → ℝ}
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ l, ContinuousOn (φ l) (Set.Icc 0 1))
    (hsym : ∀ l, ∀ x ∈ Set.Icc (0 : ℝ) 1, φ l (1 - x) = φ l x)
    {i j : Fin n} (hij : i ≠ j) (hXi : X i = 1 / 2) (hXj : X j = 1) :
    (∀ l : Fin n, freeJacobian ((2 * Real.pi) ^ 2) X φ j l =
        -2 * freeJacobian ((2 * Real.pi) ^ 2) X φ i l) ∧
      (freeJacobian ((2 * Real.pi) ^ 2) X φ).det = 0 ∧
      ¬ IsUnit (freeJacobian ((2 * Real.pi) ^ 2) X φ) ∧
      ¬ Function.Injective (freeJacobian ((2 * Real.pi) ^ 2) X φ).mulVec := by
  have hw_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt ((2 * Real.pi) ^ 2) = 2 * Real.pi := Real.sqrt_sq hw_pos.le
  have hk_half (t : ℝ) :
      freeKernelSin ((2 * Real.pi) ^ 2) t *
          freeKernelSin ((2 * Real.pi) ^ 2) (1 / 2 - t) =
        Real.sin (2 * Real.pi * t) ^ 2 / (2 * Real.pi) ^ 2 := by
    rw [freeKernelSin_apply, freeKernelSin_apply, hsqrt,
      show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.sin_pi_sub]
    ring
  have hk_one (t : ℝ) :
      freeKernelSin ((2 * Real.pi) ^ 2) t *
          freeKernelSin ((2 * Real.pi) ^ 2) (1 - t) =
        -(Real.sin (2 * Real.pi * t) ^ 2 / (2 * Real.pi) ^ 2) := by
    rw [freeKernelSin_apply, freeKernelSin_apply, hsqrt,
      show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
      Real.sin_two_pi_sub]
    ring
  have hrow : ∀ l : Fin n,
      freeJacobian ((2 * Real.pi) ^ 2) X φ j l =
        -2 * freeJacobian ((2 * Real.pi) ^ 2) X φ i l := by
    intro l
    let g : ℝ → ℝ := fun t ↦ (Real.sin (2 * Real.pi * t) ^ 2 / (2 * Real.pi) ^ 2) * φ l t
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).div_const _
        |>.continuousOn).mul (hφ l)
    have h1 : IntervalIntegrable g volume 0 (1 / 2) :=
      (hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num)
    have h2 : IntervalIntegrable g volume (1 / 2) 1 :=
      (hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
        (by norm_num)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hflip : ∫ t in (1 / 2 : ℝ)..1, g t = ∫ u in (0 : ℝ)..(1 / 2 : ℝ), g u := by
      have hsub := intervalIntegral.integral_comp_sub_left g (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by norm_num)⟩
      simp only [g]
      rw [hsym l u hu01,
        show 2 * Real.pi * (1 - u) = 2 * Real.pi - 2 * Real.pi * u by ring,
        Real.sin_two_pi_sub, neg_sq]
    have h_lhs : freeJacobian ((2 * Real.pi) ^ 2) X φ j l = -∫ t in (0 : ℝ)..1, g t := by
      rw [freeJacobian_apply, hXj, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [g, hk_one t]; ring
    have h_rhs : freeJacobian ((2 * Real.pi) ^ 2) X φ i l =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
      rw [freeJacobian_apply, hXi]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [g, hk_half t]
    rw [h_lhs, h_rhs, ← hsplit, hflip]
    ring
  let J := freeJacobian ((2 * Real.pi) ^ 2) X φ
  let w : Fin n → ℝ := Pi.single j (1 : ℝ) + (2 : ℝ) • Pi.single i (1 : ℝ)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hwj := congrFun hw0 j
    simp [w, hij] at hwj
  have hmul : Jᵀ *ᵥ w = 0 := by
    ext l
    rw [Matrix.mulVec_transpose, Matrix.add_vecMul, Matrix.smul_vecMul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.single_vecMul, Matrix.single_vecMul, one_smul, one_smul]
    simp only [Matrix.row_apply, Pi.zero_apply, J, hrow l]
    ring
  have hnot_inj_T : ¬ Function.Injective Jᵀ.mulVec := fun hinj ↦
    hw_ne (hinj (by rw [hmul, Matrix.mulVec_zero]))
  have hnot_unit_T : ¬ IsUnit Jᵀ := mt Matrix.mulVec_injective_iff_isUnit.mpr hnot_inj_T
  have hdet_zero : J.det = 0 := by
    rw [← Matrix.det_transpose]
    by_contra hne
    exact hnot_unit_T ((Matrix.isUnit_iff_isUnit_det Jᵀ).mpr (isUnit_iff_ne_zero.mpr hne))
  have hnot_unit : ¬ IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet_zero, isUnit_iff_ne_zero]
    exact not_not.mpr rfl
  exact ⟨hrow, hdet_zero, hnot_unit, mt Matrix.mulVec_injective_iff_isUnit.mp hnot_unit⟩

/-- Singularity refutation at `√λ = 2π`, `X = ![1/2, 1]`, for `evenCosineUnnorm`. -/
theorem det_freeJacobian_two_pi_sq_evenCosineUnnorm_eq_zero :
    (freeJacobian ((2 * Real.pi) ^ 2) ![1 / 2, 1]
        (fun l : Fin 2 ↦ evenCosineUnnorm l.val)).det = 0 ∧
      ¬ Function.Injective (freeJacobian ((2 * Real.pi) ^ 2) ![1 / 2, 1]
        (fun l : Fin 2 ↦ evenCosineUnnorm l.val)).mulVec :=
  let h := freeJacobian_two_pi_sq_row_eq_neg_two_smul
    (X := ![1 / 2, 1]) (fun l ↦ (continuous_evenCosineUnnorm l.val).continuousOn)
    (fun l x _ ↦ evenCosineUnnorm_one_sub l.val x) (i := 0) (j := 1) (by decide) rfl rfl
  ⟨h.2.1, h.2.2.2⟩

/-- Singularity refutation at `√λ = 2π`, `X = ![1/2, 1]`, for `evenShiftedLegendre`. -/
theorem det_freeJacobian_two_pi_sq_evenShiftedLegendre_eq_zero :
    (freeJacobian ((2 * Real.pi) ^ 2) ![1 / 2, 1]
        (fun l : Fin 2 ↦ evenShiftedLegendre l.val)).det = 0 ∧
      ¬ Function.Injective (freeJacobian ((2 * Real.pi) ^ 2) ![1 / 2, 1]
        (fun l : Fin 2 ↦ evenShiftedLegendre l.val)).mulVec :=
  let h := freeJacobian_two_pi_sq_row_eq_neg_two_smul
    (X := ![1 / 2, 1]) (fun l ↦ (continuous_evenShiftedLegendre l.val).continuousOn)
    (fun l x _ ↦ evenShiftedLegendre_one_sub l.val x) (i := 0) (j := 1) (by decide) rfl rfl
  ⟨h.2.1, h.2.2.2⟩

end ConcreteFinTwo

end Papers.arxiv_2202_08191

end
