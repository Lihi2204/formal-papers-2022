module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Philip E. Paré,
and Karl H. Johansson, "Feedback Design for Devising Optimal Epidemic Control Policies",
arXiv:2211.11258v2 (source file arXiv_-_01Apr23.tex, 2023-04-01; initial arXiv 2022-11-21),
https://arxiv.org/abs/2211.11258.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_11258.Observer
public import Papers.arxiv_2211_11258.SidherModel

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Closed-Loop Optimal Feedback Pipeline, SIDHER Control Setup, Witnesses, and Counterexamples

This module formalizes the end-to-end closed-loop optimal feedback control pipeline of Section 3
and Figure 1, the SIDHER quadratic optimal control specification and least-squares parameter
integral normalization analysis of Section 6.2, concrete non-vacuity witnesses, and Theorem 5.1
hypothesis counterexamples from Niazi, Paré, and Johansson, *Feedback Design for Devising Optimal
Epidemic Control Policies* (`arXiv:2211.11258v2`, source file `arXiv_-_01Apr23.tex`).

## Main declarations

- **Closed-loop feedback pipeline (Section 3 / Figure 1)**:
  `Papers.arxiv_2211_11258.IsFeedbackControlPipeline`,
  `Papers.arxiv_2211_11258.isFeedbackControlPipeline_iff`,
  `Papers.arxiv_2211_11258.isUncertainTrajectoryOn_of_isFeedbackControlPipeline`,
  `Papers.arxiv_2211_11258.feedbackControlPipeline_initial_error_bound`.
- **SIDHER Section 6.2 optimal control & parameter integral normalization**:
  `Papers.arxiv_2211_11258.sidherCostGamma`, `Papers.arxiv_2211_11258.sidherCostLambda`,
  `Papers.arxiv_2211_11258.sidherRunningCost`,
  `Papers.arxiv_2211_11258.sidherRunningCost_nonneg`,
  `Papers.arxiv_2211_11258.sidherOptControlBox`,
  `Papers.arxiv_2211_11258.sidherOptControlBox_subset_sidherControlBox`,
  `Papers.arxiv_2211_11258.sidherStateBoundInequalities`,
  `Papers.arxiv_2211_11258.sidherStateBoundInequalities_le_zero_iff`,
  `Papers.arxiv_2211_11258.sidher_unnormalized_lsq_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_normalized_lsq_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_unnormalized_lsq_phi_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_normalized_lsq_phi_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_unnormalized_lsq_sigma_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_normalized_lsq_sigma_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_unnormalized_lsq_xi_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_normalized_lsq_xi_integral_eq`.
- **Non-vacuity witnesses and Section 5 counterexamples**:
  `Papers.arxiv_2211_11258.witness_sdp_feasible_and_nonlinear_lipschitz`,
  `Papers.arxiv_2211_11258.witness_observer_theorem_and_pipeline`,
  `Papers.arxiv_2211_11258.exists_counterexample_local_lipschitz_theorem1`,
  `Papers.arxiv_2211_11258.not_uniform_beta_t1_theorem1`,
  `Papers.arxiv_2211_11258.exists_counterexample_discontinuous_noise_theorem1`.

## Source correspondence

- Source file: `arXiv_-_01Apr23.tex` (`arXiv:2211.11258v2`).
- Section 3 and Figure 1 (`arXiv_-_01Apr23.tex:239-313`):
  `Papers.arxiv_2211_11258.IsFeedbackControlPipeline`,
  `Papers.arxiv_2211_11258.isUncertainTrajectoryOn_of_isFeedbackControlPipeline`,
  `Papers.arxiv_2211_11258.feedbackControlPipeline_initial_error_bound`.
- Section 5 (`arXiv_-_01Apr23.tex:354-447`):
  `Papers.arxiv_2211_11258.witness_sdp_feasible_and_nonlinear_lipschitz`,
  `Papers.arxiv_2211_11258.witness_observer_theorem_and_pipeline`,
  `Papers.arxiv_2211_11258.exists_counterexample_local_lipschitz_theorem1`,
  `Papers.arxiv_2211_11258.not_uniform_beta_t1_theorem1`,
  `Papers.arxiv_2211_11258.exists_counterexample_discontinuous_noise_theorem1`.
- Section 6.2 (Simulation results, `arXiv_-_01Apr23.tex:628-722`):
  `Papers.arxiv_2211_11258.sidherCostGamma`, `Papers.arxiv_2211_11258.sidherCostLambda`,
  `Papers.arxiv_2211_11258.sidherRunningCost`, `Papers.arxiv_2211_11258.sidherOptControlBox`,
  `Papers.arxiv_2211_11258.sidherStateBoundInequalities`,
  `Papers.arxiv_2211_11258.sidher_unnormalized_lsq_integral_eq`,
  `Papers.arxiv_2211_11258.sidher_normalized_lsq_integral_eq`, and the `φ`, `σ`, `ξ` variants.

## Formalization Notes

Section 6.2 (`arXiv_-_01Apr23.tex:643-646`) writes least-squares parameter estimates as
unnormalized integrals `∫ t in t₀..t₁, (yBar_3(t)^T yBar_4(t)) / (yBar_3(t)^T yBar_3(t)) dt`
(and analogously for `φ`, `σ`, `ξ`), which evaluate to `(t₁ - t₀) * ρ` rather than `ρ` on exact
noiseless trajectories (`Papers.arxiv_2211_11258.sidher_unnormalized_lsq_integral_eq`) unless
normalized by `(t₁ - t₀)⁻¹` (`Papers.arxiv_2211_11258.sidher_normalized_lsq_integral_eq`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_11258

/-! ### 1. Closed-Loop Optimal Feedback Pipeline (Section 3 & Figure 1) -/

section FeedbackPipeline

/-- Closed-loop optimal feedback control pipeline (Section 3 & Figure 1),
connecting the process `(1)`, noisy data `(4)`, parameter estimation `(7)`,
observer synthesis `(11)`–`(12)`, and constrained optimal control `(9a)` on
`[t₁, t₂]` initialized at `xStar(t₁) = xHat(t₁)`. -/
def IsFeedbackControlPipeline {p nx nf nH ny nu k l : ℕ}
    (AParam : EuclideanSpace ℝ (Fin p) → Matrix (Fin nx) (Fin nx) ℝ)
    (GParam : EuclideanSpace ℝ (Fin p) → Matrix (Fin nx) (Fin nf) ℝ)
    (CParam : EuclideanSpace ℝ (Fin p) → Matrix (Fin ny) (Fin nx) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (U_dom : Set (EuclideanSpace ℝ (Fin nu)))
    (yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny))
    (qCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (rCon : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (sCon : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ)
    (θ θHat : EuclideanSpace ℝ (Fin p)) (ℓ μ : ℝ)
    (P Q : Matrix (Fin nx) (Fin nx) ℝ) (R S : Matrix (Fin nx) (Fin ny) ℝ)
    (K : Matrix (Fin nH) (Fin ny) ℝ) (u δu uBar : ℝ → EuclideanSpace ℝ (Fin nu))
    (x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)) (y δy yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny))
    (xStar : ℝ → EuclideanSpace ℝ (Fin nx)) (uStar : ℝ → EuclideanSpace ℝ (Fin nu))
    (t₀ t₁ t₂ : ℝ) : Prop :=
  0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ < t₂ ∧ θ ∈ Θ ∧
    IsSystemTrajectoryOn (AParam θ) (GParam θ) (CParam θ) H f rfl u x y t₀ t₁ ∧
    IsInputOutputDataOn u δu uBar y δy yBar t₀ t₁ ∧
    IsParamEstMinimizer Θ yBar yMap t₀ t₁ θHat ∧
    IsObserverSDPFeasible (AParam θHat) (GParam θHat) (CParam θHat) H ℓ P Q R S K μ ∧
    IsObserverTrajectoryOn (AParam θHat) (GParam θHat) (CParam θHat) H f
      (observerJ P S) (observerL P R) K uBar yBar z xHat yHat t₀ t₁ ∧
    IsOptimalControl (AParam θHat) (GParam θHat) H f U_dom qCost rCon sCon
      (xHat t₁) t₁ t₂ xStar uStar

section FeedbackPipelineAPI

variable {p nx nf nH ny nu k l : ℕ}
  {AParam : EuclideanSpace ℝ (Fin p) → Matrix (Fin nx) (Fin nx) ℝ}
  {GParam : EuclideanSpace ℝ (Fin p) → Matrix (Fin nx) (Fin nf) ℝ}
  {CParam : EuclideanSpace ℝ (Fin p) → Matrix (Fin ny) (Fin nx) ℝ}
  {H : Matrix (Fin nH) (Fin nx) ℝ}
  {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
  {Θ : Set (EuclideanSpace ℝ (Fin p))} {U_dom : Set (EuclideanSpace ℝ (Fin nu))}
  {yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny)}
  {qCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
  {rCon : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ}
  {sCon : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ}
  {θ θHat : EuclideanSpace ℝ (Fin p)} {ℓ μ : ℝ}
  {P Q : Matrix (Fin nx) (Fin nx) ℝ} {R S : Matrix (Fin nx) (Fin ny) ℝ}
  {K : Matrix (Fin nH) (Fin ny) ℝ} {u δu uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
  {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {y δy yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)}
  {xStar : ℝ → EuclideanSpace ℝ (Fin nx)} {uStar : ℝ → EuclideanSpace ℝ (Fin nu)} {t₀ t₁ t₂ : ℝ}

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsFeedbackControlPipeline`. -/
@[grind =]
theorem isFeedbackControlPipeline_iff :
    IsFeedbackControlPipeline AParam GParam CParam H f Θ U_dom yMap qCost rCon sCon
        θ θHat ℓ μ P Q R S K u δu uBar x z xHat y δy yBar yHat xStar uStar t₀ t₁ t₂ ↔
      0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ < t₂ ∧ θ ∈ Θ ∧
        IsSystemTrajectoryOn (AParam θ) (GParam θ) (CParam θ) H f rfl u x y t₀ t₁ ∧
        IsInputOutputDataOn u δu uBar y δy yBar t₀ t₁ ∧
        IsParamEstMinimizer Θ yBar yMap t₀ t₁ θHat ∧
        IsObserverSDPFeasible (AParam θHat) (GParam θHat) (CParam θHat) H ℓ P Q R S K μ ∧
        IsObserverTrajectoryOn (AParam θHat) (GParam θHat) (CParam θHat) H f
          (observerJ P S) (observerL P R) K uBar yBar z xHat yHat t₀ t₁ ∧
        IsOptimalControl (AParam θHat) (GParam θHat) H f U_dom qCost rCon sCon
          (xHat t₁) t₁ t₂ xStar uStar := Iff.rfl

/-- Any closed-loop feedback pipeline realizes an uncertain trajectory `(10)` at `θHat` with
explicit `inducedModelUncertainty` and `inducedMeasurementNoise`. -/
theorem isUncertainTrajectoryOn_of_isFeedbackControlPipeline
    (hpipe : IsFeedbackControlPipeline AParam GParam CParam H f Θ U_dom yMap qCost rCon sCon
      θ θHat ℓ μ P Q R S K u δu uBar x z xHat y δy yBar yHat xStar uStar t₀ t₁ t₂) :
    IsUncertainTrajectoryOn (AParam θHat) (GParam θHat) (CParam θHat) H f uBar
      (inducedModelUncertainty (AParam θ) (AParam θHat) (GParam θ) (GParam θHat) H f u uBar x)
      (inducedMeasurementNoise (CParam θ) (CParam θHat) x δy) x yBar t₀ t₁ := by
  rw [isFeedbackControlPipeline_iff] at hpipe
  rcases hpipe with ⟨_, _, _, _, hsys, hdata, _⟩
  exact isUncertainTrajectoryOn_of_isSystemTrajectoryOn hsys hdata

/-- **End-to-end pipeline guarantee (Section 3 + Theorem 5.1)**: for any estimated parameter `θHat`
with feasible observer SDP `(12)` and globally Lipschitz `f`, there exist uniform class-`KL` and
class-`K_∞` gains `(β, α₁, α₂)` such that every closed-loop feedback pipeline obeys the
initial-state discrepancy bound `‖x t₁ - xStar t₁‖ = ‖x t₁ - xHat t₁‖` from Theorem 5.1. -/
theorem feedbackControlPipeline_initial_error_bound
    (hfeas : IsObserverSDPFeasible (AParam θHat) (GParam θHat) (CParam θHat) H ℓ P Q R S K μ)
    (hlip : IsGlobalFirstArgLipschitz f U_dom ℓ) :
    ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ {k l : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
        {yMap : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin ny)}
        {qCost : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
        {rCon : Fin k → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ}
        {sCon : Fin l → (ℝ → EuclideanSpace ℝ (Fin nx)) → (ℝ → EuclideanSpace ℝ (Fin nu)) → ℝ}
        {θ : EuclideanSpace ℝ (Fin p)} {u δu uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)}
        {y δy yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)}
        {xStar : ℝ → EuclideanSpace ℝ (Fin nx)} {uStar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {t₀ t₁ t₂ : ℝ},
        IsFeedbackControlPipeline AParam GParam CParam H f Θ U_dom yMap qCost rCon sCon
          θ θHat ℓ μ P Q R S K u δu uBar x z xHat y δy yBar yHat xStar uStar t₀ t₁ t₂ →
        (∀ t ∈ Icc t₀ t₁, uBar t ∈ U_dom) → ContinuousOn δy (Icc t₀ t₁) →
        MemLp
          (inducedModelUncertainty (AParam θ) (AParam θHat) (GParam θ) (GParam θHat) H f u uBar x)
          ∞ (volume.restrict (Icc t₀ t₁)) →
        ‖x t₁ - xStar t₁‖ ≤ β ‖x t₀ - xHat t₀‖ (t₁ - t₀) +
          α₁ (signalLInfNorm
            (inducedModelUncertainty (AParam θ) (AParam θHat) (GParam θ) (GParam θHat) H f u uBar
              x)
            t₀ t₁) +
          α₂ (signalLInfNorm (inducedMeasurementNoise (CParam θ) (CParam θHat) x δy) t₀ t₁) := by
  obtain ⟨β, α₁, α₂, hβ, hα₁, hα₂, hbound⟩ := observer_iss_error_bound hfeas hlip
  refine ⟨β, α₁, α₂, hβ, hα₁, hα₂,
    fun {k l Θ yMap qCost rCon sCon θ u δu uBar x z xHat y δy yBar yHat xStar uStar t₀ t₁ t₂}
      hpipe huBar hδy hw ↦ ?_⟩
  have hunc := isUncertainTrajectoryOn_of_isFeedbackControlPipeline hpipe
  rw [isFeedbackControlPipeline_iff] at hpipe
  rcases hpipe with ⟨_, ht₀₁, _, _, hsys, _, _, _, hobs, hopt⟩
  rw [isSystemTrajectoryOn_iff] at hsys; rw [isOptimalControl_def] at hopt
  have hv_cont :
      ContinuousOn (inducedMeasurementNoise (CParam θ) (CParam θHat) x δy) (Icc t₀ t₁) := by
    have heq : inducedMeasurementNoise (CParam θ) (CParam θHat) x δy =
        fun t ↦ (CParam θ - CParam θHat).toEuclideanLin (x t) + δy t :=
      funext fun t ↦ inducedMeasurementNoise_apply _ _ _ _ t
    rw [heq]
    exact ((CParam θ -
      CParam θHat).toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hsys.1).add
      hδy
  rw [hopt.2.2.1]; exact hbound ht₀₁ huBar hv_cont hw hunc hobs

end FeedbackPipelineAPI

end FeedbackPipeline

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma norm_sq_eq_dot_local {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

private lemma fromBlocks_dot_mulVec_local {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks A B C D) *ᵥ (Sum.elim x y) =
      x ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ y + y ⬝ᵥ C *ᵥ x + y ⬝ᵥ D *ᵥ y := by
  simp only [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]; ring

private lemma posDef_scalar_mul_one {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul a)) fun v hv ↦ ?_
  rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact mul_pos ha (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩)

private lemma posDef_fromBlocks_scalar {n : ℕ} {a b c : ℝ}
    (hc : 0 < c) (hschur : 0 < a - b ^ 2 / c) :
    (Matrix.fromBlocks (a • (1 : Matrix (Fin n) (Fin n) ℝ)) (b • (1 : Matrix (Fin n) (Fin n) ℝ))
      (b • (1 : Matrix (Fin n) (Fin n) ℝ)) (c • (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef := by
  have hsym : (Matrix.fromBlocks (a • (1 : Matrix (Fin n) (Fin n) ℝ))
      (b • (1 : Matrix (Fin n) (Fin n) ℝ)) (b • (1 : Matrix (Fin n) (Fin n) ℝ))
      (c • (1 : Matrix (Fin n) (Fin n) ℝ))).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.IsSymm.fromBlocks (Matrix.isSymm_one.smul a) (by simp) (Matrix.isSymm_one.smul c)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr v, fromBlocks_dot_mulVec_local]
  let x : Fin n → ℝ := v ∘ Sum.inl; let y : Fin n → ℝ := v ∘ Sum.inr
  have hquad : x ⬝ᵥ (a • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x +
        x ⬝ᵥ (b • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y +
        y ⬝ᵥ (b • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x +
        y ⬝ᵥ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y =
      ∑ i : Fin n, ((a - b ^ 2 / c) * (x i) ^ 2 + c * (y i + (b / c) * x i) ^ 2) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hc.ne']; ring
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, x i ≠ 0 ∨ y i ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext (i | i) <;> [exact (h i).1; exact (h i).2]
  refine Finset.sum_pos' (fun i _ ↦
    add_nonneg (mul_nonneg hschur.le (sq_nonneg _)) (mul_nonneg hc.le (sq_nonneg _)))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rcases hi₀ with hx0 | hy0
  · exact add_pos_of_pos_of_nonneg (mul_pos hschur (sq_pos_of_ne_zero hx0))
      (mul_nonneg hc.le (sq_nonneg _))
  · by_cases hx0 : x i₀ = 0
    · simp only [hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add]; exact mul_pos hc (sq_pos_of_ne_zero hy0)
    · exact add_pos_of_pos_of_nonneg (mul_pos hschur (sq_pos_of_ne_zero hx0))
        (mul_nonneg hc.le (sq_nonneg _))

private noncomputable def witnessAhat : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • 1
private noncomputable def witnessGhat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
private def witnessChat : Matrix (Fin 2) (Fin 2) ℝ := 1
private def witnessH : Matrix (Fin 2) (Fin 2) ℝ := 1
private def witnessP : Matrix (Fin 2) (Fin 2) ℝ := 1
private noncomputable def witnessQ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
private noncomputable def witnessR : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
private def witnessS : Matrix (Fin 2) (Fin 2) ℝ := 1
private noncomputable def witnessK : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1

private lemma witness_sdp_feasible :
    IsObserverSDPFeasible witnessAhat witnessGhat witnessChat witnessH (1 : ℝ)
      witnessP witnessQ witnessR witnessS witnessK (1 : ℝ) := by
  rw [isObserverSDPFeasible_iff]
  refine ⟨zero_lt_one, by simpa [witnessP] using posDef_scalar_mul_one (n := 2) zero_lt_one,
    posDef_scalar_mul_one zero_lt_two, ?_, ?_, ?_⟩
  · have heq : -lmi1Mat witnessAhat witnessGhat witnessChat witnessP witnessQ witnessR witnessS =
        Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-(1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-(1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [lmi1Mat_def, Matrix.fromBlocks_neg, symPart_def]
      dsimp only [witnessAhat, witnessGhat, witnessChat, witnessP, witnessQ, witnessR, witnessS]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
      all_goals norm_num
    rw [heq]; exact posDef_fromBlocks_scalar zero_lt_one (by norm_num)
  · have heq : -lmi2Mat witnessChat witnessH witnessK witnessQ (1 : ℝ) =
        Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [lmi2Mat_def, Matrix.fromBlocks_neg]
      dsimp only [witnessChat, witnessH, witnessK, witnessQ]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [heq]; exact (posDef_fromBlocks_scalar zero_lt_one (by norm_num)).posSemidef
  · have heq : -lmi3Mat witnessR (1 : ℝ) =
        Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [lmi3Mat_def, Matrix.fromBlocks_neg]
      dsimp only [witnessR]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
    rw [heq]; exact (posDef_fromBlocks_scalar zero_lt_one (by norm_num)).posSemidef

private lemma witness_matrices_ne_zero :
    witnessAhat ≠ 0 ∧ witnessChat ≠ 0 ∧ witnessGhat ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [witnessAhat] at h0
  · intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [witnessChat] at h0
  · intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [witnessGhat] at h0

/-- **Non-degenerate `2 × 2` SDP + nonlinear Lipschitz witness** with `Ahat ≠ 0`, `Chat ≠ 0`,
`Ghat ≠ 0`, `ℓ > 0`, and nonlinear coordinate-sine map `f`. -/
theorem witness_sdp_feasible_and_nonlinear_lipschitz :
    ∃ (Ahat Ghat Chat H : Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ℓ μ : ℝ) (P Q R S K : Matrix (Fin 2) (Fin 2) ℝ),
      Ahat ≠ 0 ∧ Chat ≠ 0 ∧ Ghat ≠ 0 ∧ 0 < ℓ ∧
      IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ ∧
      IsGlobalFirstArgLipschitz f Set.univ ℓ := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z _ ↦ WithLp.toLp 2 (fun i ↦ Real.sin (z.ofLp i))
  have hlip : IsGlobalFirstArgLipschitz f Set.univ 1 := by
    rw [isGlobalFirstArgLipschitz_iff]
    refine ⟨zero_le_one, fun z zHat _ _ ↦ ?_⟩
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq_eq_dot_local, norm_sq_eq_dot_local]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsin : |Real.sin (z.ofLp i) - Real.sin (zHat.ofLp i)| ≤ |z.ofLp i - zHat.ofLp i| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (z.ofLp i) (zHat.ofLp i)
    simpa [f, sq] using sq_le_sq.mpr hsin
  exact ⟨witnessAhat, witnessGhat, witnessChat, witnessH, f, 1, 1,
    witnessP, witnessQ, witnessR, witnessS, witnessK,
    witness_matrices_ne_zero.1, witness_matrices_ne_zero.2.1, witness_matrices_ne_zero.2.2,
    zero_lt_one, witness_sdp_feasible, hlip⟩

/-- **Non-vacuity witness for Theorem 5.1 and `IsFeedbackControlPipeline`**. -/
theorem witness_observer_theorem_and_pipeline :
    (∃ (β : ℝ → ℝ → ℝ), ODE.IsClassKL β ∧
      ∃ (x xHat : ℝ → EuclideanSpace ℝ (Fin 2)),
        ‖x 0 - xHat 0‖ = 1 ∧ ‖x 1 - xHat 1‖ ≤ β 1 1) ∧
    (∃ (AParam GParam CParam : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (U_dom : Set (EuclideanSpace ℝ (Fin 2)))
      (yMap : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (qCost : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (rCon sCon : Fin 0 → (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ)
      (θ θHat : EuclideanSpace ℝ (Fin 1)) (ℓ μ : ℝ) (P Q R S K : Matrix (Fin 2) (Fin 2) ℝ)
      (u δu uBar : ℝ → EuclideanSpace ℝ (Fin 2)) (x z xHat : ℝ → EuclideanSpace ℝ (Fin 2))
      (y δy yBar yHat : ℝ → EuclideanSpace ℝ (Fin 2))
      (xStar uStar : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t₂ : ℝ),
      AParam θ ≠ 0 ∧ CParam θ ≠ 0 ∧ GParam θ ≠ 0 ∧ 0 < ℓ ∧
      IsFeedbackControlPipeline AParam GParam CParam H f Θ U_dom yMap qCost rCon sCon
        θ θHat ℓ μ P Q R S K u δu uBar x z xHat y δy yBar yHat xStar uStar t₀ t₁ t₂) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z _ ↦ (1 / 2 : ℝ) • z
  have hlip : IsGlobalFirstArgLipschitz f Set.univ 1 := by
    rw [isGlobalFirstArgLipschitz_iff]; refine ⟨zero_le_one, fun z zHat _ _ ↦ ?_⟩
    dsimp only [f]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num), one_mul]
    linarith [norm_nonneg (z - zHat)]
  obtain ⟨β, α₁, α₂, hβ, hα₁, hα₂, hbound⟩ :=
    observer_iss_error_bound witness_sdp_feasible hlip
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-(39 / 16 : ℝ) * t) • e₀
  let uBar : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let yBar : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let xHat : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ z t + (observerL witnessP witnessR).toEuclideanLin (yBar t)
  let yHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ witnessChat.toEuclideanLin (xHat t)
  have hunc : IsUncertainTrajectoryOn witnessAhat witnessGhat witnessChat witnessH f uBar w v x
      yBar 0 1 := by
    rw [isUncertainTrajectoryOn_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ by simp [x, v, yBar]⟩
    simpa [x, f, w] using hasDerivWithinAt_const t (Icc 0 1) (0 : EuclideanSpace ℝ (Fin 2))
  have hobs : IsObserverTrajectoryOn witnessAhat witnessGhat witnessChat witnessH f
      (observerJ witnessP witnessS) (observerL witnessP witnessR) witnessK
      uBar yBar z xHat yHat 0 1 := by
    rw [isObserverTrajectoryOn_iff]
    refine ⟨Continuous.continuousOn (by fun_prop), fun t _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hz_d : HasDerivAt z ((-(39 / 16 : ℝ) * Real.exp (-(39 / 16 : ℝ) * t)) • e₀) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(39 / 16 : ℝ) * s))
          (-(39 / 16 : ℝ) * Real.exp (-(39 / 16 : ℝ) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(39 / 16 : ℝ))).exp
      exact hexp.smul_const e₀
    refine hz_d.hasDerivWithinAt.congr_deriv ?_
    have hy0 : yBar t = 0 := rfl
    have hxHat_eq : xHat t = z t := by simp [xHat, hy0]
    have hq_eq : witnessH.toEuclideanLin (xHat t) +
        witnessK.toEuclideanLin (yBar t - witnessChat.toEuclideanLin (xHat t)) =
        (1 / 2 : ℝ) • z t := by
      rw [hxHat_eq, hy0, zero_sub, map_neg]
      ext i; fin_cases i <;> simp [witnessH, witnessK, witnessChat] <;> ring
    have hM_eq : (observerM witnessAhat witnessChat (observerJ witnessP witnessS)
        (observerL witnessP witnessR)).toEuclideanLin (z t) = -(5 / 2 : ℝ) • z t := by
      rw [observerM_def, observerJ_def, observerL_def]
      ext i; fin_cases i <;> simp [witnessAhat, witnessChat, witnessP, witnessR, witnessS] <;> ring
    have hNG_eq : (observerN witnessChat (observerL witnessP witnessR) * witnessGhat).toEuclideanLin
        (f (observerQ witnessH witnessK witnessChat (xHat t) (yBar t)) (uBar t)) =
        (1 / 16 : ℝ) • z t := by
      rw [observerQ_apply, hq_eq]; dsimp only [f]; rw [observerN_def, observerL_def]
      ext i; fin_cases i <;> simp [witnessChat, witnessP, witnessR, witnessGhat] <;> ring
    rw [hy0, map_zero, add_zero, hM_eq, hNG_eq]; dsimp only [z]
    rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  have hnorm0 : ‖x 0 - xHat 0‖ = 1 := by
    rw [show x 0 = 0 from rfl, show xHat 0 = e₀ by simp [xHat, z, yBar], zero_sub, norm_neg]
    simp [e₀]
  have hnorm1 : ‖x 1 - xHat 1‖ ≤ β 1 1 := by
    have h1 := hbound zero_lt_one (fun _ _ ↦ Set.mem_univ _) continuousOn_const
      (ContinuousOn.memLp_top_Icc continuousOn_const) hunc hobs
    have hw0 : signalLInfNorm (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0 1 = 0 :=
      signalLInfNorm_zero 0 1
    rw [hnorm0, sub_zero, hw0, hα₁.isClassK.map_zero, hα₂.isClassK.map_zero,
      add_zero, add_zero] at h1
    exact h1
  refine ⟨⟨β, hβ, x, xHat, hnorm0, hnorm1⟩, ?_⟩
  let AParam : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessAhat
  let GParam : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessGhat
  let CParam : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessChat
  let qCost : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun x' u' _ ↦ ‖x'‖ ^ 2 + ‖u'‖ ^ 2
  refine ⟨AParam, GParam, CParam, witnessH, f, Set.univ, Set.univ, fun _ _ ↦ 0,
    qCost, Fin.elim0, Fin.elim0, 0, 0, 1, 1, witnessP, witnessQ, witnessR, witnessS, witnessK,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    0, 1, 2, witness_matrices_ne_zero.1, witness_matrices_ne_zero.2.1,
    witness_matrices_ne_zero.2.2, zero_lt_one, ?_⟩
  rw [isFeedbackControlPipeline_iff]
  refine ⟨le_rfl, zero_lt_one, one_lt_two, Set.mem_univ _, ?_, ?_, ?_, witness_sdp_feasible, ?_, ?_⟩
  · rw [isSystemTrajectoryOn_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp [CParam]⟩
    simpa [AParam, GParam, f] using
      hasDerivWithinAt_const t (Icc 0 1) (0 : EuclideanSpace ℝ (Fin 2))
  · rw [isInputOutputDataOn_iff]; exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · rw [isParamEstMinimizer_iff]
    exact ⟨Set.mem_univ _, intervalIntegrable_const, fun _ _ _ ↦ by simp⟩
  · rw [isObserverTrajectoryOn_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    simpa [AParam, GParam, CParam, f] using
      hasDerivWithinAt_const t (Icc 0 1) (0 : EuclideanSpace ℝ (Fin 2))
  · rw [isOptimalControl_def]
    refine ⟨fun _ _ ↦ Set.mem_univ _, continuousOn_const, rfl, fun t _ ↦ ?_,
      trajectoryConstraintsHold_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩,
      by simp [qCost], fun x' u' _ _ _ _ _ _ ↦ ?_⟩
    · simpa [AParam, GParam, f] using
        hasDerivWithinAt_const t (Icc 1 2) (0 : EuclideanSpace ℝ (Fin 2))
    · have hz : predictedCost qCost 1 2 (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
        simp [predictedCost_def, qCost]
      rw [hz]; exact predictedCost_nonneg one_le_two fun t _ ↦ by dsimp only [qCost]; positivity

end NonVacuityWitnesses

/-! ### 3. Section 6.2 SIDHER Optimal Control Setup and Least-Squares Integral Normalization -/

section SidherSection62

/-- State penalty matrix `Γ = diag(0.01, 1, 0, 2, 10, 0)` from Section 6.2. -/
noncomputable def sidherCostGamma : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![0.01, 1, 0, 2, 10, 0]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherCostGamma`. -/
theorem sidherCostGamma_def :
    sidherCostGamma = Matrix.diagonal ![0.01, 1, 0, 2, 10, 0] := by rfl

/-- Control penalty matrix `Λ = diag(0.01, 0.01, 0.01, 0.01)` from Section 6.2. -/
noncomputable def sidherCostLambda : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![0.01, 0.01, 0.01, 0.01]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherCostLambda`. -/
theorem sidherCostLambda_def :
    sidherCostLambda = Matrix.diagonal ![0.01, 0.01, 0.01, 0.01] := by rfl

/-- Quadratic running cost `q(x, u, t) = xᵀ Γ x + uᵀ Λ u` from Section 6.2. -/
noncomputable def sidherRunningCost (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) (_t : ℝ) : ℝ :=
  x.ofLp ⬝ᵥ sidherCostGamma *ᵥ x.ofLp + u.ofLp ⬝ᵥ sidherCostLambda *ᵥ u.ofLp

/-- Coordinate expansion of `Papers.arxiv_2211_11258.sidherRunningCost`. -/
@[simp, grind =]
theorem sidherRunningCost_apply (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    sidherRunningCost x u t =
      0.01 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 3 ^ 2 + 10 * x 4 ^ 2 +
        0.01 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
  simp only [sidherRunningCost, sidherCostGamma_def, sidherCostLambda_def,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_six, Fin.sum_univ_four]
  norm_num
  ring

/-- Nonnegativity of `Papers.arxiv_2211_11258.sidherRunningCost` for all `x`, `u`, and `t`. -/
theorem sidherRunningCost_nonneg (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    0 ≤ sidherRunningCost x u t := by
  rw [sidherRunningCost_apply]
  positivity

/-- Admissible control box `[0, 1] × [0, 0.9] × [0.1, 0.7] × [0, 0.7]` for the Section 6.2
SIDHER optimal control problem. -/
def sidherOptControlBox : Set (EuclideanSpace ℝ (Fin 4)) :=
  {u | u 0 ∈ Icc 0 1 ∧ u 1 ∈ Icc 0 0.9 ∧ u 2 ∈ Icc 0.1 0.7 ∧ u 3 ∈ Icc 0 0.7}

/-- Characterization of membership in `Papers.arxiv_2211_11258.sidherOptControlBox`. -/
@[grind =]
theorem mem_sidherOptControlBox_iff {u : EuclideanSpace ℝ (Fin 4)} :
    u ∈ sidherOptControlBox ↔
      u 0 ∈ Icc 0 1 ∧ u 1 ∈ Icc 0 0.9 ∧ u 2 ∈ Icc 0.1 0.7 ∧ u 3 ∈ Icc 0 0.7 := Iff.rfl

/-- Every control in `sidherOptControlBox` lies in the general SIDHER control box `[0, 1]^4`. -/
theorem sidherOptControlBox_subset_sidherControlBox :
    sidherOptControlBox ⊆ sidherControlBox := by
  intro u hu
  rw [mem_sidherOptControlBox_iff] at hu
  rw [mem_sidherControlBox_iff]
  intro i
  fin_cases i
  · exact hu.1
  · exact ⟨hu.2.1.1, hu.2.1.2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0 : ℝ) ≤ 0.1).trans hu.2.2.1.1, hu.2.2.1.2.trans (by norm_num)⟩
  · exact ⟨hu.2.2.2.1, hu.2.2.2.2.trans (by norm_num)⟩

/-- State inequality constraint functions `(I(t) - 0.5, H(t) - 0.05, E(t) - 0.005)` from
Section 6.2 (`\bar{I} = 0.5`, `\bar{H} = 0.05`, `\bar{E} = 0.005`). -/
noncomputable def sidherStateBoundInequalities :
    Fin 3 → (ℝ → EuclideanSpace ℝ (Fin 6)) → (ℝ → EuclideanSpace ℝ (Fin 4)) → ℝ :=
  ![fun x _ ↦ sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t 1 - 0.5},
    fun x _ ↦ sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t 3 - 0.05},
    fun x _ ↦ sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t 4 - 0.005}]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherStateBoundInequalities`. -/
theorem sidherStateBoundInequalities_def :
    sidherStateBoundInequalities =
      ![fun x _ ↦ sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t 1 - 0.5},
        fun x _ ↦ sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t 3 - 0.05},
        fun x _ ↦ sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t 4 - 0.005}] := by rfl

/-- For continuous trajectories on `[30, 100]`, the `sSup` constraint predicate
`∀ j, sidherStateBoundInequalities j x u ≤ 0` is equivalent to the pointwise bounds
`x t 1 ≤ 0.5`, `x t 3 ≤ 0.05`, and `x t 4 ≤ 0.005` on `Icc 30 100`. -/
theorem sidherStateBoundInequalities_le_zero_iff
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} (hx : ContinuousOn x (Icc (30 : ℝ) 100))
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    (∀ j, sidherStateBoundInequalities j x u ≤ 0) ↔
      ∀ t ∈ Icc (30 : ℝ) 100, x t 1 ≤ 0.5 ∧ x t 3 ≤ 0.05 ∧ x t 4 ≤ 0.005 := by
  have h_sup_le : ∀ (k : Fin 6) (b : ℝ),
      sSup {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t k - b} ≤ 0 ↔
        ∀ t ∈ Icc (30 : ℝ) 100, x t k ≤ b := by
    intro k b
    have hcont_k : ContinuousOn (fun t ↦ x t k - b) (Icc (30 : ℝ) 100) :=
      ((EuclideanSpace.proj k).continuous.comp_continuousOn hx).sub continuousOn_const
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_k
    have hne : {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t k - b}.Nonempty :=
      ⟨x 30 k - b, 30, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hbdd : BddAbove {c : ℝ | ∃ t ∈ Icc (30 : ℝ) 100, c = x t k - b} :=
      ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact (le_abs_self _).trans (by simpa using hB t ht)⟩
    rw [csSup_le_iff hbdd hne]
    constructor
    · intro h t ht; linarith [h (x t k - b) ⟨t, ht, rfl⟩]
    · rintro h _ ⟨t, ht, rfl⟩; linarith [h t ht]
  simp only [sidherStateBoundInequalities, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, h_sup_le]
  aesop

private lemma sidher_lsq_ratio_integral_eq
    {denom num : ℝ → ℝ} {param t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hdenom : ∀ t ∈ Icc t₀ t₁, denom t ≠ 0)
    (hnum : ∀ t ∈ Icc t₀ t₁, num t = param * denom t) :
    (∫ t in t₀..t₁, (denom t * num t) / (denom t * denom t)) = (t₁ - t₀) * param := by
  have heq : EqOn (fun t ↦ (denom t * num t) / (denom t * denom t)) (fun _ ↦ param)
      (uIcc t₀ t₁) := by
    intro t ht
    rw [uIcc_of_le ht₀₁] at ht
    have hd := hdenom t ht
    dsimp only
    rw [hnum t ht]
    field_simp [hd]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]

private lemma sidherC_coord_eq (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6)) :
    (sidherC p).toEuclideanLin x 2 = x 2 ∧
      (sidherC p).toEuclideanLin x 3 = p.ρ * x 2 ∧
      (sidherC p).toEuclideanLin x 4 = p.φ * x 2 ∧
      (sidherC p).toEuclideanLin x 5 = x 3 ∧
      (sidherC p).toEuclideanLin x 6 = p.σ * x 3 ∧
      (sidherC p).toEuclideanLin x 7 = p.ξ * x 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- **Unnormalized least-squares integral identity (Section 6.2)**: along a noiseless SIDHER
trajectory `y(t) = (sidherC p) x(t)` with `y₃(t) = x₂(t) ≠ 0` on `[t₀, t₁]`, the unnormalized
integral `∫ t in t₀..t₁, (y₃(t) * y₄(t)) / (y₃(t) * y₃(t))` evaluates to `(t₁ - t₀) * p.ρ`
(e.g., `30 * p.ρ` when `t₀ = 0, t₁ = 30`). -/
theorem sidher_unnormalized_lsq_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy3 : ∀ t ∈ Icc t₀ t₁, y t 2 ≠ 0) :
    (∫ t in t₀..t₁, (y t 2 * y t 3) / (y t 2 * y t 2)) = (t₁ - t₀) * p.ρ :=
  sidher_lsq_ratio_integral_eq ht₀₁ hy3 fun t ht ↦ by
    have h := sidherC_coord_eq p (x t)
    rw [hy t ht, h.1, h.2.1]

/-- **Duration-normalized least-squares recovery (Section 6.2)**: dividing the least-squares
integral by `t₁ - t₀` (`t₀ < t₁`) recovers `p.ρ` identically on noiseless SIDHER trajectories. -/
theorem sidher_normalized_lsq_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy3 : ∀ t ∈ Icc t₀ t₁, y t 2 ≠ 0) :
    (t₁ - t₀)⁻¹ * (∫ t in t₀..t₁, (y t 2 * y t 3) / (y t 2 * y t 2)) = p.ρ := by
  rw [sidher_unnormalized_lsq_integral_eq p ht₀₁.le hy hy3]
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht₀₁.ne'
  field_simp [hne]

/-- **Unnormalized least-squares integral for `p.φ` (Section 6.2)**:
`∫ t in t₀..t₁, (y₃(t) * y₅(t)) / (y₃(t) * y₃(t))` evaluates to `(t₁ - t₀) * p.φ`. -/
theorem sidher_unnormalized_lsq_phi_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy3 : ∀ t ∈ Icc t₀ t₁, y t 2 ≠ 0) :
    (∫ t in t₀..t₁, (y t 2 * y t 4) / (y t 2 * y t 2)) = (t₁ - t₀) * p.φ :=
  sidher_lsq_ratio_integral_eq ht₀₁ hy3 fun t ht ↦ by
    have h := sidherC_coord_eq p (x t)
    rw [hy t ht, h.1, h.2.2.1]

/-- **Duration-normalized least-squares recovery for `p.φ` (Section 6.2)**. -/
theorem sidher_normalized_lsq_phi_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy3 : ∀ t ∈ Icc t₀ t₁, y t 2 ≠ 0) :
    (t₁ - t₀)⁻¹ * (∫ t in t₀..t₁, (y t 2 * y t 4) / (y t 2 * y t 2)) = p.φ := by
  rw [sidher_unnormalized_lsq_phi_integral_eq p ht₀₁.le hy hy3]
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht₀₁.ne'
  field_simp [hne]

/-- **Unnormalized least-squares integral for `p.σ` (Section 6.2)**:
`∫ t in t₀..t₁, (y₆(t) * y₇(t)) / (y₆(t) * y₆(t))` evaluates to `(t₁ - t₀) * p.σ`. -/
theorem sidher_unnormalized_lsq_sigma_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy6 : ∀ t ∈ Icc t₀ t₁, y t 5 ≠ 0) :
    (∫ t in t₀..t₁, (y t 5 * y t 6) / (y t 5 * y t 5)) = (t₁ - t₀) * p.σ :=
  sidher_lsq_ratio_integral_eq ht₀₁ hy6 fun t ht ↦ by
    have h := sidherC_coord_eq p (x t)
    rw [hy t ht, h.2.2.2.1, h.2.2.2.2.1]

/-- **Duration-normalized least-squares recovery for `p.σ` (Section 6.2)**. -/
theorem sidher_normalized_lsq_sigma_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy6 : ∀ t ∈ Icc t₀ t₁, y t 5 ≠ 0) :
    (t₁ - t₀)⁻¹ * (∫ t in t₀..t₁, (y t 5 * y t 6) / (y t 5 * y t 5)) = p.σ := by
  rw [sidher_unnormalized_lsq_sigma_integral_eq p ht₀₁.le hy hy6]
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht₀₁.ne'
  field_simp [hne]

/-- **Unnormalized least-squares integral for `p.ξ` (Section 6.2)**:
`∫ t in t₀..t₁, (y₆(t) * y₈(t)) / (y₆(t) * y₆(t))` evaluates to `(t₁ - t₀) * p.ξ`. -/
theorem sidher_unnormalized_lsq_xi_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy6 : ∀ t ∈ Icc t₀ t₁, y t 5 ≠ 0) :
    (∫ t in t₀..t₁, (y t 5 * y t 7) / (y t 5 * y t 5)) = (t₁ - t₀) * p.ξ :=
  sidher_lsq_ratio_integral_eq ht₀₁ hy6 fun t ht ↦ by
    have h := sidherC_coord_eq p (x t)
    rw [hy t ht, h.2.2.2.1, h.2.2.2.2.2]

/-- **Duration-normalized least-squares recovery for `p.ξ` (Section 6.2)**. -/
theorem sidher_normalized_lsq_xi_integral_eq (p : SidherParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)}
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁)
    (hy : ∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))
    (hy6 : ∀ t ∈ Icc t₀ t₁, y t 5 ≠ 0) :
    (t₁ - t₀)⁻¹ * (∫ t in t₀..t₁, (y t 5 * y t 7) / (y t 5 * y t 5)) = p.ξ := by
  rw [sidher_unnormalized_lsq_xi_integral_eq p ht₀₁.le hy hy6]
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht₀₁.ne'
  field_simp [hne]

end SidherSection62

/-! ### 4. Section 5 Hypothesis Counterexamples -/

section Theorem1Counterexamples

private lemma cex_sdp_1d :
    IsObserverSDPFeasible (-1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2 : ℝ) 1 1 0 1 0 1 := by
  rw [isObserverSDPFeasible_iff]
  refine ⟨by norm_num, by simpa using posDef_scalar_mul_one (n := 1) zero_lt_one,
    by simpa using posDef_scalar_mul_one (n := 1) zero_lt_one, ?_, ?_, ?_⟩
  · have heq : -lmi1Mat (-1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 1 =
        Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [lmi1Mat_def, Matrix.fromBlocks_neg, symPart_def]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [heq]; exact posDef_fromBlocks_scalar zero_lt_one (by norm_num)
  · have heq : -lmi2Mat (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1
        (1 / 2 : ℝ) =
        Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [lmi2Mat_def, Matrix.fromBlocks_neg]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [heq]; exact (posDef_fromBlocks_scalar (by norm_num) (by norm_num)).posSemidef
  · have heq : -lmi3Mat (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : ℝ) =
        Matrix.fromBlocks ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [lmi3Mat_def, Matrix.fromBlocks_neg]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
    rw [heq]; exact (posDef_fromBlocks_scalar zero_lt_one (by norm_num)).posSemidef

/-- **Counterexample for Theorem 5.1 under local-domain Lipschitz `(2)`**
(`arXiv_-_01Apr23.tex:184-186`): assuming `IsOutputLipschitzOn 1 f X_dom Set.univ (1 / 2)` with
`x(t) ∈ X_dom` and SDP feasibility does not yield an ISS error bound when `q(t)` leaves
`H '' X_dom`. -/
theorem exists_counterexample_local_lipschitz_theorem1 :
    ∃ (Ahat Ghat Chat H : Matrix (Fin 1) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (X_dom : Set (EuclideanSpace ℝ (Fin 1))) (ℓ μ : ℝ)
      (P Q R S K : Matrix (Fin 1) (Fin 1) ℝ)
      (uBar w v x z xHat yBar yHat : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ ∧
      IsOutputLipschitzOn H f X_dom Set.univ ℓ ∧
      (∀ t, x t ∈ X_dom) ∧ (∀ t, w t = 0) ∧ (∀ t, v t = 0) ∧
      (∀ t₁ > (0 : ℝ),
        IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar 0 t₁ ∧
        IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
          uBar yBar z xHat yHat 0 t₁) ∧
      ¬ ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
        ∀ t₁ > (0 : ℝ), ‖x t₁ - xHat t₁‖ ≤ β ‖x 0 - xHat 0‖ t₁ +
          α₁ (signalLInfNorm w 0 t₁) + α₂ (signalLInfNorm v 0 t₁) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun z _ ↦ WithLp.toLp 2 ![z 0 ^ 2]
  let X_dom : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (0 : ℝ) (1 / 4)}
  let z0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  refine ⟨-1, 1, 1, 1, f, X_dom, 1 / 2, 1, 1, 1, 0, 1, 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ z0, fun _ ↦ z0,
    fun _ ↦ 0, fun _ ↦ z0, cex_sdp_1d, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun t₁ _ ↦ ?_, ?_⟩
  · rw [isOutputLipschitzOn_iff]
    refine ⟨by norm_num, fun a ha b hb _ _ ↦ ?_⟩
    have hnorm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y 0| := fun y ↦ by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hdiff : ‖f ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin a) 0 -
        f ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin b) 0‖ = |a 0 ^ 2 - b 0 ^ 2| := by
      rw [hnorm]; simp [f]
    have hin : |a 0 + b 0| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
    rw [hdiff, show a 0 ^ 2 - b 0 ^ 2 = (a 0 + b 0) * (a 0 - b 0) by ring, abs_mul]
    calc |a 0 + b 0| * |a 0 - b 0| ≤ (1 / 2) * |a 0 - b 0| :=
          mul_le_mul_of_nonneg_right hin (abs_nonneg _)
      _ = (1 / 2) * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin a -
            (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin b‖ := by rw [hnorm]; simp
  · intro _; exact ⟨le_rfl, by norm_num⟩
  · rw [isUncertainTrajectoryOn_iff, isObserverTrajectoryOn_iff]
    refine ⟨⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp⟩,
      ⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
    · have h0x : (-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 1)) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
            (f ((1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin 0) 0) + 0 = 0 := by
        ext i; fin_cases i; simp [f]
      exact (hasDerivWithinAt_const t (Icc 0 t₁)
        (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv h0x.symm
    · let id1 : Matrix (Fin 1) (Fin 1) ℝ := 1
      have h0 : (observerM (-1 : Matrix (Fin 1) (Fin 1) ℝ) id1 (observerJ id1 id1)
          (observerL id1 0)).toEuclideanLin z0 + 0 +
          (observerN id1 (observerL id1 0) * id1).toEuclideanLin
            (f (observerQ id1 0 id1 z0 0) 0) = 0 := by
        ext i; fin_cases i
        simp [observerM_def, observerJ_def, observerL_def, observerN_def, observerQ_apply,
          id1, f, z0]
        norm_num
      have h0' : (observerM (-1 : Matrix (Fin 1) (Fin 1) ℝ) id1 (observerJ id1 id1)
          (observerL id1 0)).toEuclideanLin z0 +
          (observerM (-1 : Matrix (Fin 1) (Fin 1) ℝ) id1 (observerJ id1 id1)
            (observerL id1 0) * observerL id1 0 + observerJ id1 id1).toEuclideanLin 0 +
          (observerN id1 (observerL id1 0) * id1).toEuclideanLin
            (f (observerQ id1 0 id1 z0 0) 0) = 0 := by
        simpa using h0
      exact (hasDerivWithinAt_const t (Icc 0 t₁) z0).congr_deriv h0'.symm
  · rintro ⟨β, α₁, α₂, hβ, hα₁, hα₂, hb⟩
    have hnorm2 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - z0‖ = 2 := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]; simp [z0]
    have hlt : ∃ t₁ > (0 : ℝ), β 2 t₁ < 2 := by
      have ht := (hβ.tendsto_right (by norm_num : (0 : ℝ) ≤ 2)).eventually (gt_mem_nhds zero_lt_two)
      obtain ⟨T, hT⟩ := eventually_atTop.mp ht
      exact ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hT _ (le_max_left _ _)⟩
    obtain ⟨t₁, ht₁, hbt⟩ := hlt
    have h1 := hb t₁ ht₁
    have hsz : signalLInfNorm (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 t₁ = 0 :=
      signalLInfNorm_zero 0 t₁
    rw [hnorm2, hsz, hα₁.isClassK.map_zero, hα₂.isClassK.map_zero, add_zero, add_zero] at h1
    linarith

/-- **Counterexample to uniform `t₁` decay in Theorem 5.1** (`arXiv_-_01Apr23.tex:422-424`):
no `t₀`-independent `ODE.IsClassKL` function `β` can bound `‖x t₁ - xHat t₁‖` by
`β ‖x t₀ - xHat t₀‖ t₁` uniformly for all `t₀ ≥ 0` and `t₁ > t₀`. -/
theorem not_uniform_beta_t1_theorem1 :
    ∃ (Ahat Ghat Chat H : Matrix (Fin 1) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ℓ μ : ℝ) (P Q R S K : Matrix (Fin 1) (Fin 1) ℝ),
      IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ ∧
      IsGlobalFirstArgLipschitz f Set.univ ℓ ∧
      ¬ ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
        ∀ (t₀ t₁ : ℝ) (uBar w v x z xHat yBar yHat),
          0 ≤ t₀ → t₀ < t₁ → ContinuousOn v (Icc t₀ t₁) →
          MemLp w ∞ (volume.restrict (Icc t₀ t₁)) →
          IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁ →
          IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
            uBar yBar z xHat yHat t₀ t₁ →
          ‖x t₁ - xHat t₁‖ ≤ β ‖x t₀ - xHat t₀‖ t₁ +
            α₁ (signalLInfNorm w t₀ t₁) + α₂ (signalLInfNorm v t₀ t₁) := by
  let f0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  refine ⟨-1, 1, 1, 1, f0, 1 / 2, 1, 1, 1, 0, 1, 0, cex_sdp_1d, ?_, ?_⟩
  · rw [isGlobalFirstArgLipschitz_iff]; exact ⟨by norm_num, fun _ _ _ _ ↦ by simp [f0]⟩
  rintro ⟨β, α₁, α₂, hβ, hα₁, hα₂, hb⟩
  have ht := (hβ.tendsto_right zero_le_one).eventually (gt_mem_nhds (Real.exp_pos (-2)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ht
  let t₀ : ℝ := max T 0
  let t₁ : ℝ := t₀ + 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-2 * (t - t₀)) • e₀
  have hunc : IsUncertainTrajectoryOn (-1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) f0
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t₀ t₁ := by
    rw [isUncertainTrajectoryOn_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp⟩
    have h0x : (-1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 1)) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (f0 0 0) + 0 = 0 := by
      simp [f0]
    exact (hasDerivWithinAt_const t (Icc t₀ t₁) (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv h0x.symm
  have hobs : IsObserverTrajectoryOn (-1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) f0
      (observerJ 1 1) (observerL 1 0) 0 (fun _ ↦ 0) (fun _ ↦ 0) z z z t₀ t₁ := by
    rw [isObserverTrajectoryOn_iff]
    refine ⟨Continuous.continuousOn (by fun_prop), fun t _ ↦ ?_, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp⟩
    have hd : HasDerivAt z ((-2 * Real.exp (-2 * (t - t₀))) • e₀) t := by
      have hexp :
          HasDerivAt (fun s ↦ Real.exp (-2 * (s - t₀))) (-2 * Real.exp (-2 * (t - t₀))) t := by
        simpa [mul_comm] using (((hasDerivAt_id' t).sub_const t₀).const_mul (-2)).exp
      exact hexp.smul_const e₀
    refine hd.hasDerivWithinAt.congr_deriv ?_
    ext i; fin_cases i
    simp [observerM_def, observerJ_def, observerL_def, f0, z, e₀]; ring
  have h1 := hb t₀ t₁ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) z z (fun _ ↦ 0) z
    (le_max_right _ _) (lt_add_one t₀) continuousOn_const
    (ContinuousOn.memLp_top_Icc continuousOn_const) hunc hobs
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - z t₀‖ = 1 := by
    rw [zero_sub, norm_neg]; simp [z, e₀]
  have hn1 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - z t₁‖ = Real.exp (-2) := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [e₀, t₁]
  have hsz1 : signalLInfNorm (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t₀ t₁ = 0 :=
    signalLInfNorm_zero t₀ t₁
  rw [hn0, hn1, hsz1, hα₁.isClassK.map_zero, hα₂.isClassK.map_zero, add_zero, add_zero] at h1
  have hlt := hT t₁ (by dsimp only [t₁, t₀]; linarith [le_max_left T 0])
  linarith

/-- **Counterexample showing endpoint continuity of `v` is needed for `L^∞` ISS bounds**:
changing `v` at `{t₁}` alone leaves `signalLInfNorm v t₀ t₁ = 0` unchanged while producing
nonzero terminal error `‖x t₁ - xHat t₁‖ = 1`. -/
theorem exists_counterexample_discontinuous_noise_theorem1 :
    ∃ (Ahat : Matrix (Fin 1) (Fin 1) ℝ) (Ghat : Matrix (Fin 1) (Fin 1) ℝ)
      (Chat : Matrix (Fin 2) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ℓ μ : ℝ) (P Q : Matrix (Fin 1) (Fin 1) ℝ)
      (R S : Matrix (Fin 1) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ)
      (uBar : ℝ → EuclideanSpace ℝ (Fin 1)) (w : ℝ → EuclideanSpace ℝ (Fin 1))
      (v : ℝ → EuclideanSpace ℝ (Fin 2)) (x z xHat : ℝ → EuclideanSpace ℝ (Fin 1))
      (yBar yHat : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ ∧
      IsGlobalFirstArgLipschitz f Set.univ ℓ ∧
      MemLp w ∞ (volume.restrict (Icc 0 1)) ∧
      MemLp v ∞ (volume.restrict (Icc 0 1)) ∧
      IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar 0 1 ∧
      IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
        uBar yBar z xHat yHat 0 1 ∧
      ¬ ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
        ‖x 1 - xHat 1‖ ≤ β ‖x 0 - xHat 0‖ 1 +
          α₁ (signalLInfNorm w 0 1) + α₂ (signalLInfNorm v 0 1) := by
  let Ahat : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
  let Chat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2]]
  let S : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  let Ghat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have hfeas : IsObserverSDPFeasible Ahat Ghat Chat
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 R S (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 := by
    rw [isObserverSDPFeasible_iff]
    refine ⟨zero_lt_one, by simpa using posDef_scalar_mul_one (n := 1) zero_lt_one,
      by simpa using posDef_scalar_mul_one (n := 1) zero_lt_one, ?_, ?_, ?_⟩
    · have heq : -lmi1Mat Ahat Ghat Chat 1 1 R S =
          Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
        rw [lmi1Mat_def, Matrix.fromBlocks_neg, symPart_def]
        dsimp only [Ahat, Chat, R, S, Ghat]
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp; norm_num
      rw [heq]; exact posDef_fromBlocks_scalar zero_lt_one (by norm_num)
    · have hsym : (-lmi2Mat Chat 1 (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 1).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (isSymm_lmi2Mat _ _ _ Matrix.isSymm_one _).neg
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
      rw [star_trivial, ← Sum.elim_comp_inl_inr v, lmi2Mat_def, Matrix.fromBlocks_neg,
        fromBlocks_dot_mulVec_local]
      simp only [Function.comp_apply, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.neg_apply,
        Matrix.zero_mul, sub_zero, Matrix.one_apply_eq, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, one_pow, div_one, Fin.isValue]
      nlinarith [sq_nonneg (v (Sum.inl 0) - v (Sum.inr 0))]
    · have hsym : (-lmi3Mat R 1).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (isSymm_lmi3Mat _ _).neg
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
      rw [star_trivial, ← Sum.elim_comp_inl_inr v, lmi3Mat_def, Matrix.fromBlocks_neg,
        fromBlocks_dot_mulVec_local]
      simp only [Function.comp_apply, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.mulVec,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Fin.zero_ne_one,
        (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, Matrix.transpose_apply, R, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
      nlinarith [sq_nonneg (v (Sum.inl 0) - (1 / 2) * v (Sum.inr 1)),
        sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inr 1))]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 1 then WithLp.toLp 2 ![0, 2] else 0
  let xHat : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (observerL 1 R).toEuclideanLin (v t)
  have hv_ae : v =ᵐ[volume.restrict (Icc 0 1)] 0 := by
    have hnull : (volume.restrict (Icc (0 : ℝ) 1)) {1} = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht
    simp [v, ht]
  have hv_mem : MemLp v ∞ (volume.restrict (Icc 0 1)) :=
    memLp_top_of_bound (aestronglyMeasurable_const.congr hv_ae.symm) 0
      (by filter_upwards [hv_ae] with t ht; simp [ht])
  have hv_norm : signalLInfNorm v 0 1 = 0 := by
    rw [signalLInfNorm_def, ← MeasureTheory.toReal_eLpNorm, eLpNorm_congr_ae hv_ae,
      MeasureTheory.toReal_eLpNorm, ← signalLInfNorm_def, signalLInfNorm_zero]
  let f0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  refine ⟨Ahat, Ghat, Chat, 1, f0, 1, 1, 1, 1, R, S, 0,
    fun _ ↦ 0, fun _ ↦ 0, v, fun _ ↦ 0, fun _ ↦ 0, xHat, v, fun t ↦ Chat.toEuclideanLin (xHat t),
    hfeas, ?_, ContinuousOn.memLp_top_Icc continuousOn_const, hv_mem, ?_, ?_, ?_⟩
  · rw [isGlobalFirstArgLipschitz_iff]; exact ⟨zero_le_one, fun _ _ _ _ ↦ by simp [f0]⟩
  · rw [isUncertainTrajectoryOn_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp⟩
    have h0x : Ahat.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 1)) +
        Ghat.toEuclideanLin (f0 0 0) + 0 = 0 := by simp [f0]
    exact (hasDerivWithinAt_const t (Icc 0 1) (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv h0x.symm
  · rw [isObserverTrajectoryOn_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_, fun _ _ ↦ by simp [xHat], fun _ _ ↦ rfl⟩
    have h0' : (observerM Ahat Chat (observerJ 1 S) (observerL 1 R)).toEuclideanLin 0 +
        (observerM Ahat Chat (observerJ 1 S) (observerL 1 R) *
          observerL 1 R + observerJ 1 S).toEuclideanLin (v t) +
        (observerN Chat (observerL 1 R) * Ghat).toEuclideanLin (f0 0 0) = 0 := by
      ext i; fin_cases i
      simp [observerM_def, observerJ_def, observerL_def, Ahat, Chat, R, S, f0]
    exact (hasDerivWithinAt_const t (Icc 0 1) (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv h0'.symm
  · rintro ⟨β, α₁, α₂, hβ, hα₁, hα₂, hb⟩
    have hx0 : xHat 0 = 0 := by simp [xHat, v]
    have hx1 : ‖(0 : EuclideanSpace ℝ (Fin 1)) - xHat 1‖ = 1 := by
      have hx1_eq : xHat 1 = WithLp.toLp 2 ![1] := by
        ext i; fin_cases i
        simp [xHat, observerL_def, v, R]
      rw [hx1_eq, zero_sub, norm_neg, EuclideanSpace.norm_eq]; simp
    have hszw : signalLInfNorm (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 1 = 0 :=
      signalLInfNorm_zero 0 1
    rw [hx1, hx0, sub_zero, norm_zero, hβ.map_zero_left zero_le_one, hszw, hv_norm,
      hα₁.isClassK.map_zero, hα₂.isClassK.map_zero, add_zero, add_zero] at hb
    linarith

end Theorem1Counterexamples

attribute [nolint defsWithUnderscore]
  IsFeedbackControlPipeline sidherCostGamma sidherCostLambda sidherRunningCost sidherOptControlBox
  sidherStateBoundInequalities

end Papers.arxiv_2211_11258

end
