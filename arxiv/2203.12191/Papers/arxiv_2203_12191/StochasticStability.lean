module

/- Source paper attribution (adapted work):
Authors/Creators: Hailiang Liu, Xuping Tian
Title: An Adaptive Gradient Method with Energy and Momentum
Source: arXiv:2203.12191 (2022-03-23), https://arxiv.org/abs/2203.12191
Journal: Ann. Appl. Math. 38(2022)1-40, DOI: 10.4208/aam.OA-2021-0095
Copyright © 2022 Hailiang Liu and Xuping Tian
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: provided without warranties (CC BY 4.0 Section 5).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: no endorsement by the original authors or publisher is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2203_12191.Algorithm
public import TauCeti.Probability.Independence.DisjointBlocks

import Papers.arxiv_2203_12191.EnergyBounds
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stochastic Sampling, Adaptedness, and Energy Stability for AEGDM

This module formalizes the stochastic finite-sum and `b`-minibatch unbiased sampling setup
(Section 2, Eq. (2.3)), the stochastic AEGDM trajectory with natural filtration adaptedness
and independence freezing, and unconditional stochastic energy stability and solution properties
(Section 4.2 Theorem 4.5, Eqs. (4.4)–(4.5), and Appendix D) from Hailiang Liu and Xuping Tian,
*An Adaptive Gradient Method with Energy and Momentum* (`arXiv:2203.12191`).

## Main declarations

- **Finite-sum & `b`-minibatch sampling (Section 2, Eq. (2.3))**:
  `finiteSumObj`, `sampledFiniteSumObj`, `miniBatchVec`,
  `integral_sampledFiniteSumObj_eq`,
  `integral_gradient_sampledFiniteSumObj_eq`,
  `minibatch_expectation_coord_eq_one`,
  `minibatch_sampledFiniteSumObj_avg_eq`, and `minibatch_gradient_avg_eq`.
- **Stochastic AEGDM trajectory & adaptedness**: `stochAegdmTraj`,
  `stochAegdmTraj_energy_pos`, `stochAegdmTraj_energy_antitone`,
  `stochAegdmTraj_energy_succ_le`, `stochAegdmTraj_momentum_sum_eq`,
  `measurable_uncurry_of_continuous_grad`,
  `measurable_uncurry_of_countable`, `sampleSigma`,
  `measurable_stochAegdmTraj_theta`,
  `measurable_stochAegdmTraj_momentum`,
  `measurable_stochAegdmTraj_energy`, and `indep_sampleSigma_of_le`.
- **Stochastic energy stability & solution properties (Theorem 4.5)**:
  `stochAegdm_integral_energy_antitone`,
  `stochAegdm_integral_energy_succ_lt_iff`,
  `stochAegdm_integral_energy_tendsto`,
  `stochAegdm_integral_step_sq_sum_le`,
  `stochAegdm_summable_integral_step_sq`,
  `stochAegdm_tsum_integral_step_sq_le`,
  `stochAegdm_integral_step_norm_tendsto_zero`,
  `stochAegdm_avg_integral_transformedGrad_abs_le`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Section 2 (Eq. (2.3), lines 301–318): `finiteSumObj`,
  `sampledFiniteSumObj`, `miniBatchVec`,
  `integral_sampledFiniteSumObj_eq`,
  `integral_gradient_sampledFiniteSumObj_eq`,
  `minibatch_sampledFiniteSumObj_avg_eq`, `minibatch_gradient_avg_eq`.
- Section 4.2 & Appendix D (Theorem 4.5, Eqs. (4.4)–(4.5), Appendix D,
  lines 502–530, 1436–1439): `stochAegdmTraj`,
  `stochAegdm_integral_energy_antitone`,
  `stochAegdm_integral_energy_succ_lt_iff`,
  `stochAegdm_integral_energy_tendsto`,
  `stochAegdm_integral_step_sq_sum_le`,
  `stochAegdm_tsum_integral_step_sq_le`,
  `stochAegdm_integral_step_norm_tendsto_zero`,
  `stochAegdm_avg_integral_transformedGrad_abs_le`.

## Formalization Notes

See `README.md#formalization-notes`: Theorem 4.5 states `\mu < 1`
without `0 \le \mu` and claims strict monotonicity `\mathbb{E}[r_{t+1,i}] < \mathbb{E}[r_{t,i}]`,
whereas non-strict monotonicity holds unconditionally and strict decrease at step `t` holds if
and only if the transformed gradient `v_{t,i}` is nonzero on a set of positive measure
(`stochAegdm_integral_energy_succ_lt_iff`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2203_12191

/-! ### Finite-sum arbitrary sampling and `b`-minibatch unbiasedness -/

section Sampling

variable {m n : ℕ}

/-- Uniform finite-sum empirical objective `f(θ) = m⁻¹ * ∑ j : Fin m, L j θ`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteSumObj (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, L j θ

/-- Definitional unfolding of `finiteSumObj`. -/
theorem finiteSumObj_def (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    finiteSumObj L θ = (m : ℝ)⁻¹ * ∑ j : Fin m, L j θ := by rfl

@[simp, grind =]
theorem finiteSumObj_zero (L : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : finiteSumObj L θ = 0 := by
  simp [finiteSumObj_def]

/-- Arbitrarily sampled finite-sum objective `f(θ; ξ) = m⁻¹ * ∑ j : Fin m, ξ j * L j θ`. -/
@[nolint defsWithUnderscore]
noncomputable def sampledFiniteSumObj (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * L j θ

/-- Definitional unfolding of `sampledFiniteSumObj`. -/
theorem sampledFiniteSumObj_def (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    sampledFiniteSumObj L ξ θ = (m : ℝ)⁻¹ * ∑ j : Fin m, ξ j * L j θ := by rfl

@[simp, grind =]
theorem sampledFiniteSumObj_ones (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sampledFiniteSumObj L (fun _ ↦ 1) θ = finiteSumObj L θ := by
  simp [sampledFiniteSumObj_def, finiteSumObj_def]

private lemma differentiableAt_sum_weighted (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin m → ℝ) {θ : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ j : Fin m, DifferentiableAt ℝ (L j) θ) :
    gradient (fun y ↦ ∑ j : Fin m, ξ j * L j y) θ = ∑ j : Fin m, ξ j • gradient (L j) θ := by
  have hmul : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      DifferentiableAt ℝ (fun y ↦ ξ j * L j y) θ :=
    fun j _ ↦ (hL j).const_mul (ξ j)
  rw [show (fun y ↦ ∑ j : Fin m, ξ j * L j y) = fun y ↦ ∑ j : Fin m, (fun z ↦ ξ j * L j z) y
    from rfl]
  rw [PaperLib.Optimization.gradient_sum Finset.univ (fun j y ↦ ξ j * L j y) hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsm : (fun y ↦ ξ j * L j y) = ξ j • L j := funext fun y ↦ smul_eq_mul _ _
  rw [hsm, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]

/-- Gradient of `sampledFiniteSumObj L ξ` at a point where every component `L j` is
differentiable. -/
theorem gradient_sampledFiniteSumObj (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : Fin m → ℝ) {θ : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ j : Fin m, DifferentiableAt ℝ (L j) θ) :
    gradient (sampledFiniteSumObj L ξ) θ =
      (m : ℝ)⁻¹ • ∑ j : Fin m, ξ j • gradient (L j) θ := by
  have hsm0 : sampledFiniteSumObj L ξ = (m : ℝ)⁻¹ • fun y ↦ ∑ j : Fin m, ξ j * L j y :=
    funext fun y ↦ by simp [sampledFiniteSumObj_def, smul_eq_mul]
  rw [hsm0, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    differentiableAt_sum_weighted L ξ hL]

/-- Gradient of `finiteSumObj L` at a point where every component `L j` is differentiable. -/
theorem gradient_finiteSumObj (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hL : ∀ j : Fin m, DifferentiableAt ℝ (L j) θ) :
    gradient (finiteSumObj L) θ = (m : ℝ)⁻¹ • ∑ j : Fin m, gradient (L j) θ := by
  have hfn : finiteSumObj L = sampledFiniteSumObj L (fun _ ↦ 1) :=
    funext fun y ↦ (sampledFiniteSumObj_ones L y).symm
  rw [hfn, gradient_sampledFiniteSumObj L (fun _ ↦ 1) hL]
  simp_rw [one_smul]

/-- Unbiasedness of `sampledFiniteSumObj` under any random sampling vector `ξ : Ω → Fin m → ℝ`
with `∀ j, Integrable (fun ω ↦ ξ ω j) P` and `∀ j, ∫ ω, ξ ω j ∂P = 1`. -/
theorem integral_sampledFiniteSumObj_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ξ : Ω → Fin m → ℝ}
    (hξ_int : ∀ j : Fin m, Integrable (fun ω ↦ ξ ω j) P)
    (hξ_one : ∀ j : Fin m, ∫ ω, ξ ω j ∂P = 1) (θ : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, sampledFiniteSumObj L (ξ ω) θ ∂P = finiteSumObj L θ := by
  simp_rw [sampledFiniteSumObj_def]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hξ_int j).mul_const (L j θ)]
  simp_rw [integral_mul_const, hξ_one, one_mul, finiteSumObj_def]

/-- Gradient unbiasedness under any random sampling vector `ξ : Ω → Fin m → ℝ` with
`∀ j, Integrable (fun ω ↦ ξ ω j) P` and `∀ j, ∫ ω, ξ ω j ∂P = 1`. -/
theorem integral_gradient_sampledFiniteSumObj_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {ξ : Ω → Fin m → ℝ}
    (hξ_int : ∀ j : Fin m, Integrable (fun ω ↦ ξ ω j) P)
    (hξ_one : ∀ j : Fin m, ∫ ω, ξ ω j ∂P = 1) {θ : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ j : Fin m, DifferentiableAt ℝ (L j) θ) :
    ∫ ω, gradient (sampledFiniteSumObj L (ξ ω)) θ ∂P = gradient (finiteSumObj L) θ := by
  simp_rw [gradient_sampledFiniteSumObj L _ hL]
  rw [integral_smul, integral_finsetSum _ fun j _ ↦ (hξ_int j).smul_const (gradient (L j) θ)]
  simp_rw [integral_smul_const, hξ_one, one_smul]
  exact (gradient_finiteSumObj L hL).symm

/-- `b`-minibatch sampling vector `ξ = (m / b) ∑ i ∈ M, e_i` from Section 2. -/
@[nolint defsWithUnderscore]
noncomputable def miniBatchVec (m b : ℕ) (M : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ M then (m : ℝ) / (b : ℝ) else 0

/-- Definitional unfolding of `miniBatchVec`. -/
theorem miniBatchVec_def (m b : ℕ) (M : Finset (Fin m)) (j : Fin m) :
    miniBatchVec m b M j = if j ∈ M then (m : ℝ) / (b : ℝ) else 0 := by rfl

@[simp, grind =]
theorem miniBatchVec_apply_mem {m b : ℕ} {M : Finset (Fin m)} {j : Fin m} (hj : j ∈ M) :
    miniBatchVec m b M j = (m : ℝ) / (b : ℝ) := by
  simp [miniBatchVec_def, hj]

@[simp, grind =]
theorem miniBatchVec_apply_notMem {m b : ℕ} {M : Finset (Fin m)} {j : Fin m} (hj : j ∉ M) :
    miniBatchVec m b M j = 0 := by
  simp [miniBatchVec_def, hj]

private lemma sampledFiniteSumObj_miniBatchVec_eq_miniBatchAvg
    {L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hm : 0 < m) {b : ℕ} {M : Finset (Fin m)}
    (hM : M.card = b) (θ : EuclideanSpace ℝ (Fin n)) :
    sampledFiniteSumObj L (miniBatchVec m b M) θ =
      ProbabilityTheory.miniBatchAvg (fun j ↦ L j θ) M := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sampledFiniteSumObj_def, ProbabilityTheory.miniBatchAvg_def, hM]
  have hsum : ∑ j : Fin m, miniBatchVec m b M j * L j θ =
      ∑ j ∈ M, ((m : ℝ) / (b : ℝ)) * L j θ := by
    have hsplit : ∑ j : Fin m, miniBatchVec m b M j * L j θ =
        ∑ j ∈ Finset.univ, if j ∈ M then ((m : ℝ) / (b : ℝ)) * L j θ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ M <;> simp [hj]
    rw [hsplit, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, ← Finset.mul_sum, div_eq_mul_inv, smul_eq_mul]
  field_simp [hm_ne]

/-- Uniform `b`-minibatch sampling (`1 ≤ b ≤ m`) satisfies `E[ξ_j] = 1` for each `j : Fin m`. -/
theorem minibatch_expectation_coord_eq_one {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) (j : Fin m) :
    (Nat.choose m b : ℝ)⁻¹ *
        ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b, miniBatchVec m b M j = 1 := by
  have h1 := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin m))) hb1 (by simpa using hbm)
    (fun k ↦ if k = j then (m : ℝ) else 0)
  have hm_pos : 0 < m := hb1.trans hbm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hLHS : ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      ProbabilityTheory.miniBatchAvg (fun k ↦ if k = j then (m : ℝ) else 0) M =
      ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b, miniBatchVec m b M j := by
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hcard : M.card = b := (Finset.mem_powersetCard.mp hM).2
    rw [ProbabilityTheory.miniBatchAvg_def, hcard, smul_eq_mul, Finset.sum_ite_eq']
    split_ifs with hj
    · rw [miniBatchVec_apply_mem hj, div_eq_inv_mul]
    · rw [miniBatchVec_apply_notMem hj, mul_zero]
  have hRHS : ProbabilityTheory.miniBatchAvg (fun k ↦ if k = j then (m : ℝ) else 0) Finset.univ =
      1 := by
    rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_fin, smul_eq_mul, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h), inv_mul_cancel₀ hm_ne]
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hLHS, hRHS] using h1

/-- Uniform `b`-minibatch sampling (`1 ≤ b ≤ m`) yields an unbiased estimator of `finiteSumObj`. -/
theorem minibatch_sampledFiniteSumObj_avg_eq (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) (θ : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose m b : ℝ)⁻¹ *
        ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
          sampledFiniteSumObj L (miniBatchVec m b M) θ = finiteSumObj L θ := by
  have hm_pos : 0 < m := hb1.trans hbm
  have hLHS : ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      sampledFiniteSumObj L (miniBatchVec m b M) θ =
      ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
        ProbabilityTheory.miniBatchAvg (fun j ↦ L j θ) M :=
    Finset.sum_congr rfl fun M hM ↦
      sampledFiniteSumObj_miniBatchVec_eq_miniBatchAvg hm_pos
        (Finset.mem_powersetCard.mp hM).2 θ
  have h1 := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin m))) hb1 (by simpa using hbm) (fun j ↦ L j θ)
  have hRHS : ProbabilityTheory.miniBatchAvg (fun j ↦ L j θ) Finset.univ = finiteSumObj L θ := by
    rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      finiteSumObj_def]
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hLHS, hRHS] using h1

/-- Uniform `b`-minibatch sampling (`1 ≤ b ≤ m`) yields an unbiased gradient estimator when each
component `L j` is differentiable at `θ`. -/
theorem minibatch_gradient_avg_eq (L : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) {θ : EuclideanSpace ℝ (Fin n)}
    (hL : ∀ j : Fin m, DifferentiableAt ℝ (L j) θ) :
    (Nat.choose m b : ℝ)⁻¹ •
        ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
          gradient (sampledFiniteSumObj L (miniBatchVec m b M)) θ =
      gradient (finiteSumObj L) θ := by
  have hm_pos : 0 < m := hb1.trans hbm
  have hLHS : ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
      gradient (sampledFiniteSumObj L (miniBatchVec m b M)) θ =
      ∑ M ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
        ProbabilityTheory.miniBatchAvg (fun j ↦ gradient (L j) θ) M := by
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [gradient_sampledFiniteSumObj L _ hL, ProbabilityTheory.miniBatchAvg_def,
      (Finset.mem_powersetCard.mp hM).2]
    have hsplit : ∑ j : Fin m, miniBatchVec m b M j • gradient (L j) θ =
        ∑ j ∈ Finset.univ, if j ∈ M then ((m : ℝ) / (b : ℝ)) • gradient (L j) θ else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ M <;> simp [hj]
    rw [hsplit, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.smul_sum, smul_smul, div_eq_mul_inv]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    congr 1
    field_simp [hm_ne]
  have h1 := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin m))) hb1 (by simpa using hbm) (fun j ↦ gradient (L j) θ)
  have hRHS : ProbabilityTheory.miniBatchAvg (fun j ↦ gradient (L j) θ) Finset.univ =
      gradient (finiteSumObj L) θ := by
    rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin,
      gradient_finiteSumObj L hL]
  simpa only [Finset.card_univ, Fintype.card_fin, hLHS, hRHS] using h1

end Sampling

/-! ### Stochastic AEGDM trajectory, Carathéodory measurability, and adaptedness -/

section StochasticTrajectory

variable {Ω Ξ : Type*} {n : ℕ}

/-- Stochastic AEGDM trajectory `(θ_t, m_t, r_t)` driven by stochastic objective
`f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ` and random samples `ξ : ℕ → Ω → Ξ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stochAegdmTraj (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : AEGDMState n :=
  aegdmTraj (fun s θ ↦ f (ξ s ω) θ) η μ c θ₀ t

/-- Definitional unfolding of `stochAegdmTraj`. -/
theorem stochAegdmTraj_def (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    stochAegdmTraj f η μ c θ₀ ξ t ω =
      aegdmTraj (fun s θ ↦ f (ξ s ω) θ) η μ c θ₀ t := by rfl

@[simp, grind =]
theorem stochAegdmTraj_zero (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    stochAegdmTraj f η μ c θ₀ ξ 0 ω =
      AEGDMState.init θ₀ (Real.sqrt (f (ξ 0 ω) θ₀ + c)) := by rfl

@[simp, grind =]
theorem stochAegdmTraj_succ (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω =
      aegdmStep (f (ξ t ω)) η μ c (stochAegdmTraj f η μ c θ₀ ξ t ω) := by rfl

/-- Pathwise strict positivity of the stochastic energy coordinate `r_{t, i}`. -/
theorem stochAegdmTraj_energy_pos (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (ξ : ℕ → Ω → Ξ) {ω : Ω}
    (h0 : 0 < f (ξ 0 ω) θ₀ + c) (t : ℕ) (i : Fin n) :
    0 < (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i :=
  aegdm_energy_pos (fun s θ ↦ f (ξ s ω) θ) hη μ c h0 t i

/-- Pathwise one-step decrease `r_{t+1, i} ≤ r_{t, i}` along `stochAegdmTraj`. -/
theorem stochAegdmTraj_energy_succ_le (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (ξ : ℕ → Ω → Ξ) {ω : Ω}
    (h0 : 0 < f (ξ 0 ω) θ₀ + c) (t : ℕ) (i : Fin n) :
    (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i ≤
      (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i :=
  aegdm_energy_succ_le (fun s θ ↦ f (ξ s ω) θ) hη μ c h0 t i

/-- Pathwise antitone property of `t ↦ (stochAegdmTraj ... t ω).energy i`. -/
theorem stochAegdmTraj_energy_antitone (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (ξ : ℕ → Ω → Ξ) {ω : Ω}
    (h0 : 0 < f (ξ 0 ω) θ₀ + c) (i : Fin n) :
    Antitone (fun t ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i) :=
  aegdm_energy_antitone (fun s θ ↦ f (ξ s ω) θ) hη μ c h0 i

/-- Pathwise closed-form momentum sum along `stochAegdmTraj`. -/
theorem stochAegdmTraj_momentum_sum_eq (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) (η μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) (i : Fin n) :
    (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).momentum i =
      ∑ k ∈ Finset.range (t + 1),
        μ ^ k * transformedGrad (f (ξ (t - k) ω)) c
          (stochAegdmTraj f η μ c θ₀ ξ (t - k) ω).theta i :=
  aegdm_momentum_sum_eq (fun s θ ↦ f (ξ s ω) θ) η μ c θ₀ t i

/-- Carathéodory joint measurability helper for uncountable sample spaces `Ξ`:
continuous in `θ : EuclideanSpace ℝ (Fin n)` and measurable in `z : Ξ` implies jointly
measurable `(z, θ) ↦ h z θ`, for both objective values and gradients. -/
theorem measurable_uncurry_of_continuous_grad [MeasurableSpace Ξ]
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ z : Ξ, Continuous (f z))
    (hf_meas : ∀ θ : EuclideanSpace ℝ (Fin n), Measurable (fun z ↦ f z θ))
    (hg_cont : ∀ z : Ξ, Continuous (gradient (f z)))
    (hg_meas : ∀ θ : EuclideanSpace ℝ (Fin n), Measurable (fun z ↦ gradient (f z) θ)) :
    Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ) := by
  have hswap : Measurable (Prod.swap : Ξ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × Ξ) := measurable_swap
  have hf_unc : Measurable (Function.uncurry f) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun θ z ↦ f z θ) (fun z ↦ hf_cont z) hf_meas
    change Measurable ((Function.uncurry fun θ z ↦ f z θ) ∘ Prod.swap)
    exact h.comp hswap
  have hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun θ z ↦ gradient (f z) θ) (fun z ↦ hg_cont z) hg_meas
    change Measurable ((Function.uncurry fun θ z ↦ gradient (f z) θ) ∘ Prod.swap)
    exact h.comp hswap
  exact ⟨hf_unc, hg_unc⟩

/-- Joint measurability helper on countable discrete sample spaces `Ξ`: only measurability of each
component `f z` is needed; joint measurability of `gradient (f z)` is automatic from
`TauCeti.measurable_gradient`. -/
theorem measurable_uncurry_of_countable [MeasurableSpace Ξ] [Countable Ξ]
    [MeasurableSingletonClass Ξ] {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas_θ : ∀ z : Ξ, Measurable (f z)) :
    Measurable (Function.uncurry f) ∧
      Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ) :=
  ⟨measurable_from_prod_countable_right hf_meas_θ,
    measurable_from_prod_countable_right fun z ↦ TauCeti.measurable_gradient (f z)⟩

/-- Sub-`σ`-algebra generated by the first `k` samples `{ξ s | s < k}` on `Ω`. -/
@[implicit_reducible, nolint defsWithUnderscore]
def sampleSigma [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (k : ℕ) : MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma ξ {s | s < k}

/-- Definitional unfolding of `sampleSigma`. -/
theorem sampleSigma_def [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    sampleSigma ξ k = TauCeti.Probability.blockSigma ξ {s | s < k} := by rfl

/-- Monotonicity of `sampleSigma` in the sample horizon `k`. -/
theorem sampleSigma_mono [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) {j k : ℕ} (hjk : j ≤ k) :
    sampleSigma ξ j ≤ sampleSigma ξ k :=
  TauCeti.Probability.blockSigma_mono fun _ hs ↦ lt_of_lt_of_le hs hjk

/-- Each sample `ξ t` is measurable with respect to `sampleSigma ξ (t + 1)`. -/
theorem measurable_sample_sampleSigma [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[sampleSigma ξ (t + 1)] (ξ t) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_succ_self t)

/-- `sampleSigma ξ k` sits inside the ambient `σ`-algebra on `Ω`. -/
theorem sampleSigma_le [MeasurableSpace Ω] [MeasurableSpace Ξ] {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, Measurable (ξ t)) (k : ℕ) :
    sampleSigma ξ k ≤ (inferInstance : MeasurableSpace Ω) :=
  TauCeti.Probability.blockSigma_le {s | s < k} fun s _ ↦ hξ s

/-- Mutual independence of the sample process `ξ` makes the next sample `ξ t` independent of
`sampleSigma ξ k` for every `k ≤ t`. -/
theorem indep_sampleSigma_of_le [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hindep : iIndepFun ξ P) (hξ : ∀ s, Measurable (ξ s)) {k t : ℕ}
    (hkt : k ≤ t) :
    Indep (MeasurableSpace.comap (ξ t) inferInstance) (sampleSigma ξ k) P := by
  have hdisj : Disjoint ({t} : Set ℕ) {s | s < k} :=
    Set.disjoint_singleton_left.mpr fun ht ↦ absurd ht (not_lt.mpr hkt)
  have hb := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hξ hdisj
  have hsing : TauCeti.Probability.blockSigma ξ ({t} : Set ℕ) =
      MeasurableSpace.comap (ξ t) inferInstance := by
    simp [TauCeti.Probability.blockSigma_def]
  rwa [hsing] at hb

private theorem measurable_toLp_of_coord {α : Type*} {m : MeasurableSpace α}
    {u : Fin n → α → ℝ} (hu : ∀ i, Measurable[m] (u i)) :
    Measurable[m] (fun x ↦ WithLp.toLp 2 (fun i ↦ u i x) : α → EuclideanSpace ℝ (Fin n)) :=
  (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval hu)

private theorem measurable_stochAegdmTraj_all [MeasurableSpace Ξ]
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_unc : Measurable (Function.uncurry f))
    (hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ))
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[sampleSigma ξ t] (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) ∧
      Measurable[sampleSigma ξ t] (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).momentum) ∧
      Measurable[sampleSigma ξ (max t 1)] (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy) := by
  induction t with
  | zero =>
    refine ⟨measurable_const, measurable_const, ?_⟩
    have hf0 : Measurable[sampleSigma ξ 1] (fun ω ↦ f (ξ 0 ω) θ₀) := by
      have hcomp : (fun ω ↦ f (ξ 0 ω) θ₀) = Function.uncurry f ∘ (fun ω ↦ (ξ 0 ω, θ₀)) := rfl
      rw [hcomp]
      exact hf_unc.comp ((measurable_sample_sampleSigma ξ 0).prodMk measurable_const)
    exact measurable_toLp_of_coord fun _ ↦ (hf0.add_const c).sqrt
  | succ t ih =>
    rcases ih with ⟨ihθ, ihm, ihr⟩
    have hξt : Measurable[sampleSigma ξ (t + 1)] (ξ t) := measurable_sample_sampleSigma ξ t
    have hθ_le : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) :=
      ihθ.mono (sampleSigma_mono ξ (Nat.le_succ t)) le_rfl
    have hm_le : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).momentum) :=
      ihm.mono (sampleSigma_mono ξ (Nat.le_succ t)) le_rfl
    have hr_le : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy) :=
      ihr.mono (sampleSigma_mono ξ (by omega)) le_rfl
    have hv : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) := by
      have hval : Measurable[sampleSigma ξ (t + 1)]
          (fun ω ↦ f (ξ t ω) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) := by
        have hcomp : (fun ω ↦ f (ξ t ω) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) =
            Function.uncurry f ∘
              (fun ω ↦ (ξ t ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).theta)) := rfl
        rw [hcomp]
        exact hf_unc.comp (hξt.prodMk hθ_le)
      have hgrad : Measurable[sampleSigma ξ (t + 1)]
          (fun ω ↦ gradient (f (ξ t ω)) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) := by
        have hcomp : (fun ω ↦ gradient (f (ξ t ω)) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) =
            (Function.uncurry fun z θ ↦ gradient (f z) θ) ∘
              (fun ω ↦ (ξ t ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).theta)) := rfl
        rw [hcomp]
        exact hg_unc.comp (hξt.prodMk hθ_le)
      have hden : Measurable[sampleSigma ξ (t + 1)]
          (fun ω ↦ (2 * Real.sqrt (f (ξ t ω) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta + c))⁻¹) :=
        (((hval.add_const c).sqrt).const_mul 2).inv
      exact hden.smul hgrad
    have h_mNext : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).momentum) :=
      (hm_le.const_smul μ).add hv
    have h_rNext : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy) := by
      refine measurable_toLp_of_coord fun i ↦ ?_
      have hri := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hr_le
      have hvi := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hv
      exact hri.div (measurable_const.add ((hvi.pow_const 2).const_mul (2 * η)))
    have h_θNext : Measurable[sampleSigma ξ (t + 1)]
        (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta) := by
      refine measurable_toLp_of_coord fun i ↦ ?_
      have hθi := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hθ_le
      have hr1i := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp h_rNext
      have hm1i := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp h_mNext
      exact hθi.sub ((hr1i.const_mul (2 * η)).mul hm1i)
    have hmax_eq : max (t + 1) 1 = t + 1 := by omega
    rw [hmax_eq]
    exact ⟨h_θNext, h_mNext, h_rNext⟩

/-- Measurability of `(stochAegdmTraj f η μ c θ₀ ξ t ·).theta` with respect to
`sampleSigma ξ t`. -/
theorem measurable_stochAegdmTraj_theta [MeasurableSpace Ξ]
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_unc : Measurable (Function.uncurry f))
    (hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ))
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[sampleSigma ξ t] (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) :=
  (measurable_stochAegdmTraj_all hf_unc hg_unc η μ c θ₀ ξ t).1

/-- Measurability of `(stochAegdmTraj f η μ c θ₀ ξ t ·).momentum` with respect to
`sampleSigma ξ t`. -/
theorem measurable_stochAegdmTraj_momentum [MeasurableSpace Ξ]
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_unc : Measurable (Function.uncurry f))
    (hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ))
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[sampleSigma ξ t] (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).momentum) :=
  (measurable_stochAegdmTraj_all hf_unc hg_unc η μ c θ₀ ξ t).2.1

/-- Measurability of `(stochAegdmTraj f η μ c θ₀ ξ t ·).energy` with respect to
`sampleSigma ξ (max t 1)` (using `ξ 0` for the initialization `r₀ = √(f(θ₀; ξ₀) + c)`). -/
theorem measurable_stochAegdmTraj_energy [MeasurableSpace Ξ]
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_unc : Measurable (Function.uncurry f))
    (hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ))
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[sampleSigma ξ (max t 1)] (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy) :=
  (measurable_stochAegdmTraj_all hf_unc hg_unc η μ c θ₀ ξ t).2.2

/-- Ambient measurability of `transformedGrad (f (ξ t ·)) c (stochAegdmTraj ... t ·).theta`. -/
theorem measurable_stochAegdmTraj_transformedGrad [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_unc : Measurable (Function.uncurry f))
    (hg_unc : Measurable (Function.uncurry fun z θ ↦ gradient (f z) θ))
    (η μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ s, Measurable (ξ s)) (t : ℕ) :
    Measurable (fun ω ↦ transformedGrad (f (ξ t ω)) c
      (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) := by
  have hθ : Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) :=
    (measurable_stochAegdmTraj_theta hf_unc hg_unc η μ c θ₀ ξ t).mono (sampleSigma_le hξ t) le_rfl
  have hval : Measurable (fun ω ↦ f (ξ t ω) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) :=
    hf_unc.comp ((hξ t).prodMk hθ)
  have hgrad : Measurable (fun ω ↦
      gradient (f (ξ t ω)) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) := by
    have hcomp : (fun ω ↦ gradient (f (ξ t ω)) (stochAegdmTraj f η μ c θ₀ ξ t ω).theta) =
        (Function.uncurry fun z θ ↦ gradient (f z) θ) ∘
          (fun ω ↦ (ξ t ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).theta)) := rfl
    rw [hcomp]
    exact hg_unc.comp ((hξ t).prodMk hθ)
  exact ((measurable_const.mul (hval.add_const c).sqrt).inv).smul hgrad

end StochasticTrajectory

/-! ### Theorem 4.5 and Appendix D -/

section Theorem45

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n : ℕ}

private lemma integrable_energy_of_integrable_sqrt {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ}
    {η μ c : ℝ} (hη : 0 ≤ η) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) P)
    (hr_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy))
    (t : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i) P := by
  have hm : Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_meas t)
  refine hsqrt_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hpos := stochAegdmTraj_energy_pos f hη μ c ξ (h0 ω) t i
  have hle := stochAegdmTraj_energy_antitone f hη μ c ξ (h0 ω) i (Nat.zero_le t)
  simpa [Real.norm_of_nonneg hpos.le] using hle

/-- Integrability of `√(g ω)` for nonnegative integrable `g` on a finite measure space
(using `√x ≤ 1 + x`). -/
theorem integrable_sqrt_of_integrable_add [IsFiniteMeasure P]
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P) :
    Integrable (fun ω ↦ Real.sqrt (g ω)) P := by
  refine ((integrable_const (1 : ℝ)).add hg_int).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (g ω) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hsqrt_nonneg]
  change Real.sqrt (g ω) ≤ 1 + g ω
  have hsq : Real.sqrt (g ω) ^ 2 = g ω := Real.sq_sqrt (hg_nonneg ω)
  nlinarith [sq_nonneg (Real.sqrt (g ω) - 1)]

/-- **Theorem 4.5 (stochastic energy stability, Eq. (4.4))**: for `0 ≤ η`,
`0 < f (ξ 0 ω) θ₀ + c`, and integrable initial energy `√(f (ξ 0 ω) θ₀ + c)`, the expected energy
`t ↦ ∫ ω, r_{t, i}(ω) ∂P` is monotone nonincreasing. -/
theorem stochAegdm_integral_energy_antitone (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) P)
    (hr_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy))
    (i : Fin n) :
    Antitone (fun t ↦ ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  refine integral_mono
    (integrable_energy_of_integrable_sqrt hη h0 hsqrt_int hr_meas (t + 1) i)
    (integrable_energy_of_integrable_sqrt hη h0 hsqrt_int hr_meas t i)
    fun ω ↦ stochAegdmTraj_energy_succ_le f hη μ c ξ (h0 ω) t i

/-- Exact characterization of strict expected energy decrease at step `t`:
`E[r_{t+1,i}] < E[r_{t,i}]` if and only if the event `{ω | v_{t,i}(ω) ≠ 0}` has positive
measure. This replaces the paper's unconditional strict-decrease wording in Theorem 4.5, which
fails at stationary points where `v_{t,i} = 0` almost surely. -/
theorem stochAegdm_integral_energy_succ_lt_iff (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 < η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) P)
    (hr_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy))
    (t : ℕ) (i : Fin n) :
    ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i ∂P <
        ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P ↔
      0 < P {ω | transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i ≠ 0} := by
  have hint1 := integrable_energy_of_integrable_sqrt hη.le h0 hsqrt_int hr_meas (t + 1) i
  have hint0 := integrable_energy_of_integrable_sqrt hη.le h0 hsqrt_int hr_meas t i
  have hdiff_int : Integrable (fun ω ↦
      (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i -
        (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i) P := hint0.sub hint1
  have hdiff_nonneg : 0 ≤ fun ω ↦
      (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i -
        (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i := fun ω ↦
    sub_nonneg.mpr (stochAegdmTraj_energy_succ_le f hη.le μ c ξ (h0 ω) t i)
  have hlt_iff :
      ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i ∂P <
          ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P ↔
        0 < ∫ ω, ((stochAegdmTraj f η μ c θ₀ ξ t ω).energy i -
          (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i) ∂P := by
    rw [integral_sub hint0 hint1, sub_pos]
  rw [hlt_iff]
  have hpos_iff := integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int
  have hsupp : Function.support (fun ω ↦
      (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i -
        (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i) =
      {ω | transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i ≠ 0} := by
    ext ω
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
    have hle := stochAegdmTraj_energy_succ_le f hη.le μ c ξ (h0 ω) t i
    have hiff := aegdm_energy_succ_lt_iff (fun s θ ↦ f (ξ s ω) θ) hη μ c (h0 ω) t i
    change ((stochAegdmTraj f η μ c θ₀ ξ t ω).energy i -
      (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i ≠ 0) ↔ _
    constructor
    · intro hne
      exact hiff.mp (lt_of_le_of_ne hle fun heq ↦ hne (sub_eq_zero.mpr heq.symm))
    · intro hvne
      have hlt : (stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).energy i <
          (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i := hiff.mpr hvne
      linarith
  rw [hpos_iff, hsupp]

/-- **Theorem 4.5 (stochastic energy convergence)**:
`t ↦ ∫ ω, r_{t, i}(ω) ∂P` converges to `⨅ t, ∫ ω, r_{t, i}(ω) ∂P ≥ 0`. -/
theorem stochAegdm_integral_energy_tendsto (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hsqrt_int : Integrable (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) P)
    (hr_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy))
    (i : Fin n) :
    Tendsto (fun t ↦ ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P) atTop
        (𝓝 (⨅ t, ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P)) ∧
      0 ≤ ⨅ t, ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P := by
  have hanti := stochAegdm_integral_energy_antitone f hη μ c h0 hsqrt_int hr_meas i
  have hnn : ∀ t, 0 ≤ ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P := fun t ↦
    integral_nonneg fun ω ↦ (stochAegdmTraj_energy_pos f hη μ c ξ (h0 ω) t i).le
  have hbdd : BddBelow (Set.range fun t ↦ ∫ ω, (stochAegdmTraj f η μ c θ₀ ξ t ω).energy i ∂P) :=
    ⟨0, forall_mem_range.mpr hnn⟩
  exact ⟨tendsto_atTop_ciInf hanti hbdd, le_ciInf hnn⟩

private lemma integrable_step_norm_sq
    {f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ} {η μ c : ℝ} (hη : 0 < η)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀ + c) P)
    (hθ_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta)) (t : ℕ) :
    Integrable (fun ω ↦
      ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2) P := by
  have hm : Measurable (fun ω ↦
      ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2) :=
    (((hθ_meas (t + 1)).sub (hθ_meas t)).norm).pow_const 2
  have hdom : Integrable (fun ω ↦
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f (ξ 0 ω) θ₀ + c)) P :=
    hf0_int.const_mul _
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsum := aegdm_step_sq_sum_le (fun s θ ↦ f (ξ s ω) θ) hη hμ0 hμ1 c (h0 ω) (t + 1)
  have hterm : ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2 ≤
      ∑ s ∈ Finset.range (t + 1),
        ‖(stochAegdmTraj f η μ c θ₀ ξ (s + 1) ω).theta -
          (stochAegdmTraj f η μ c θ₀ ξ s ω).theta‖ ^ 2 :=
    Finset.single_le_sum (f := fun s ↦
        ‖(stochAegdmTraj f η μ c θ₀ ξ (s + 1) ω).theta -
          (stochAegdmTraj f η μ c θ₀ ξ s ω).theta‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self t))
  exact hterm.trans hsum

/-- **Theorem 4.5(i) finite partial-sum bound**:
`∑ t ∈ range T, E[‖θ_{t+1} - θ_t‖^2] ≤ 2 η n / (1 - μ)^2 * (f_mean θ₀ + c)`
under `∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀`. -/
theorem stochAegdm_integral_step_sq_sum_le [IsProbabilityMeasure P]
    (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀) P)
    (hθ_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta))
    {f_mean : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunbiased : ∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ∫ ω, ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
          (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2 ∂P ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f_mean θ₀ + c) := by
  have hf0c_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀ + c) P := hf0_int.add (integrable_const c)
  have hint_term : ∀ t ∈ Finset.range T,
      Integrable (fun ω ↦
        ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
          (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2) P :=
    fun t _ ↦ integrable_step_norm_sq hη hμ0 hμ1 h0 hf0c_int hθ_meas t
  rw [← integral_finsetSum _ hint_term]
  have hrhs_int : Integrable (fun ω ↦
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f (ξ 0 ω) θ₀ + c)) P :=
    hf0c_int.const_mul _
  have hle := integral_mono (integrable_finsetSum _ hint_term) hrhs_int fun ω ↦
    aegdm_step_sq_sum_le (fun s θ ↦ f (ξ s ω) θ) hη hμ0 hμ1 c (h0 ω) T
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_add hf0_int (integrable_const c), hunbiased,
    integral_const, probReal_univ, one_smul]

/-- Summability of `t ↦ E[‖θ_{t+1} - θ_t‖^2]`. -/
theorem stochAegdm_summable_integral_step_sq [IsProbabilityMeasure P]
    (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀) P)
    (hθ_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta))
    {f_mean : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunbiased : ∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀) :
    Summable (fun t ↦
      ∫ ω, ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2 ∂P) :=
  summable_of_sum_range_le
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (stochAegdm_integral_step_sq_sum_le f hη hμ0 hμ1 c h0 hf0_int hθ_meas hunbiased)

/-- **Theorem 4.5(i) infinite-series bound**:
`∑' t, E[‖θ_{t+1} - θ_t‖^2] ≤ 2 η n / (1 - μ)^2 * (f_mean θ₀ + c)`. -/
theorem stochAegdm_tsum_integral_step_sq_le [IsProbabilityMeasure P]
    (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀) P)
    (hθ_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta))
    {f_mean : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunbiased : ∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀) :
    ∑' t, ∫ ω, ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2 ∂P ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f_mean θ₀ + c) :=
  (stochAegdm_summable_integral_step_sq f hη hμ0 hμ1 c h0 hf0_int
    hθ_meas hunbiased).tsum_le_of_sum_range_le
    (stochAegdm_integral_step_sq_sum_le f hη hμ0 hμ1 c h0 hf0_int hθ_meas hunbiased)

/-- **Theorem 4.5(i) increment expectation convergence**:
`E[‖θ_{t+1} - θ_t‖] → 0` as `t → ∞`. -/
theorem stochAegdm_integral_step_norm_tendsto_zero [IsProbabilityMeasure P]
    (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀) P)
    (hθ_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).theta))
    {f_mean : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunbiased : ∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀) :
    Tendsto (fun t ↦
      ∫ ω, ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ∂P) atTop (𝓝 0) := by
  have hf0c_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀ + c) P := hf0_int.add (integrable_const c)
  have hsq_tendsto :
      Tendsto (fun t ↦ ∫ ω, ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2 ∂P) atTop (𝓝 0) :=
    (stochAegdm_summable_integral_step_sq f hη hμ0 hμ1 c h0 hf0_int
      hθ_meas hunbiased).tendsto_atTop_zero
  have hsqrt_tendsto :
      Tendsto (fun t ↦ Real.sqrt (∫ ω, ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
        (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖ ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_tendsto
    (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun t ↦ ?_
  have hmemLp : MemLp (fun ω ↦ ‖(stochAegdmTraj f η μ c θ₀ ξ (t + 1) ω).theta -
      (stochAegdmTraj f η μ c θ₀ ξ t ω).theta‖) 2 P :=
    (memLp_two_iff_integrable_sq
      (((hθ_meas (t + 1)).sub (hθ_meas t)).norm).aestronglyMeasurable).mpr
      (integrable_step_norm_sq hη hμ0 hμ1 h0 hf0c_int hθ_meas t)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := P) (memLp_const (1 : ℝ)) hmemLp
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **Theorem 4.5(ii)**:
for `0 < η`, `0 < T`, and `∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀`,
`(T : ℝ)⁻¹ * ∑ t ∈ range T, E[|v_{t,i}|] ≤ √(√(f_mean θ₀ + c) / 2) * √(E[(η T r_{T,i})⁻¹])`. -/
theorem stochAegdm_avg_integral_transformedGrad_abs_le [IsProbabilityMeasure P]
    (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η) (μ c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀) P)
    (hr_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ t ω).energy))
    {f_mean : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunbiased : ∫ ω, f (ξ 0 ω) θ₀ ∂P = f_mean θ₀)
    {T : ℕ} (hT : 0 < T) (i : Fin n)
    (hv_meas : ∀ t, Measurable (fun ω ↦
      transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i))
    (hinv_int : Integrable (fun ω ↦ ((stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹) P) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, |transformedGrad (f (ξ t ω)) c
          (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i| ∂P ≤
      Real.sqrt (Real.sqrt (f_mean θ₀ + c) / 2) *
        Real.sqrt (∫ ω, (η * (T : ℝ) *
          (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹ ∂P) := by
  have hf0c_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀ + c) P := hf0_int.add (integrable_const c)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrT_meas : Measurable (fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_meas T)
  have hr0_meas : Measurable (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) := by
    have h0' : (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) =
        fun ω ↦ (stochAegdmTraj f η μ c θ₀ ξ 0 ω).energy i := funext fun ω ↦ by simp
    rw [h0']
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_meas 0)
  have hF0_memLp2 : MemLp (fun ω ↦ Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2)) 2 P := by
    have hm : Measurable (fun ω ↦ Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2)) :=
      (hr0_meas.div_const 2).sqrt
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    have hsq_eq : (fun ω ↦ Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) ^ 2) =
        fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2 := funext fun ω ↦
      Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) two_pos.le)
    rw [hsq_eq]
    exact (integrable_sqrt_of_integrable_add (fun ω ↦ (h0 ω).le) hf0c_int).div_const 2
  have hinv_memLp2 : MemLp (fun ω ↦
      Real.sqrt ((η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹)) 2 P := by
    have hm : Measurable (fun ω ↦
        Real.sqrt ((η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹)) :=
      ((hrT_meas.const_mul (η * (T : ℝ))).inv).sqrt
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    have hsq_eq : (fun ω ↦
        Real.sqrt ((η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹) ^ 2) =
        fun ω ↦ (η * (T : ℝ))⁻¹ * ((stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹ :=
      funext fun ω ↦ by
        rw [Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg (mul_nonneg hη.le hT_pos.le)
          (stochAegdmTraj_energy_pos f hη.le μ c ξ (h0 ω) T i).le)), mul_inv]
    rw [hsq_eq]
    exact hinv_int.const_mul _
  have hprod_int : Integrable (fun ω ↦
      Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) *
        Real.sqrt ((η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹)) P :=
    hF0_memLp2.integrable_mul hinv_memLp2
  have hv_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦
      |transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i|) P := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    refine (hprod_int.const_mul (T : ℝ)).mono'
      (continuous_abs.measurable.comp (hv_meas t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hpath := seq_avg_abs_le
      (r := fun s ↦ (stochAegdmTraj f η μ c θ₀ ξ s ω).energy i)
      (v := fun s ↦ transformedGrad (f (ξ s ω)) c (stochAegdmTraj f η μ c θ₀ ξ s ω).theta i)
      hη (Real.sqrt_pos.mpr (h0 ω))
      (fun s ↦ aegdmStep_energy (f (ξ s ω)) η μ c (stochAegdmTraj f η μ c θ₀ ξ s ω) i) hT
    have h1 : |transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i| ≤
        ∑ s ∈ Finset.range T,
          |transformedGrad (f (ξ s ω)) c (stochAegdmTraj f η μ c θ₀ ξ s ω).theta i| :=
      Finset.single_le_sum (f := fun s ↦
          |transformedGrad (f (ξ s ω)) c (stochAegdmTraj f η μ c θ₀ ξ s ω).theta i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr htT)
    have h2 : (T : ℝ) * ((T : ℝ)⁻¹ * ∑ s ∈ Finset.range T,
        |transformedGrad (f (ξ s ω)) c (stochAegdmTraj f η μ c θ₀ ξ s ω).theta i|) ≤
        (T : ℝ) * (Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) /
          Real.sqrt (η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)) := by
      refine mul_le_mul_of_nonneg_left ?_ hT_pos.le
      simpa using hpath
    rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at h2
    refine h1.trans (h2.trans_eq ?_)
    rw [div_eq_mul_inv, Real.sqrt_inv]
  have hLHS_eq : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, |transformedGrad (f (ξ t ω)) c
          (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i| ∂P =
      ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        |transformedGrad (f (ξ t ω)) c
          (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i| ∂P := by
    rw [← integral_finsetSum _ hv_int, ← integral_const_mul]
  rw [hLHS_eq]
  have hsum_meas : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      |transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i|) P :=
    (integrable_finsetSum _ hv_int).const_mul _
  have hmono : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        |transformedGrad (f (ξ t ω)) c (stochAegdmTraj f η μ c θ₀ ξ t ω).theta i| ∂P ≤
      ∫ ω, Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) *
        Real.sqrt ((η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹) ∂P := by
    refine integral_mono hsum_meas hprod_int fun ω ↦ ?_
    have hpath := seq_avg_abs_le
      (r := fun s ↦ (stochAegdmTraj f η μ c θ₀ ξ s ω).energy i)
      (v := fun s ↦ transformedGrad (f (ξ s ω)) c (stochAegdmTraj f η μ c θ₀ ξ s ω).theta i)
      hη (Real.sqrt_pos.mpr (h0 ω))
      (fun s ↦ aegdmStep_energy (f (ξ s ω)) η μ c (stochAegdmTraj f η μ c θ₀ ξ s ω) i) hT
    refine hpath.trans_eq ?_
    simp only [stochAegdmTraj_zero, AEGDMState.init_energy, div_eq_mul_inv]
    congr 1
    rw [← Real.sqrt_inv]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := P) hF0_memLp2 hinv_memLp2
  have hF0_sq_int : (∫ ω, Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) ^ 2 ∂P) =
      (∫ ω, Real.sqrt (f (ξ 0 ω) θ₀ + c) ∂P) / 2 := by
    have hsq_eq : (fun ω ↦ Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) ^ 2) =
        fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2 := funext fun ω ↦
      Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) two_pos.le)
    rw [hsq_eq, integral_div]
  have hinv_sq_eq : (∫ ω, Real.sqrt ((η * (T : ℝ) *
        (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹) ^ 2 ∂P) =
      ∫ ω, (η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹ ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg (mul_nonneg hη.le hT_pos.le)
      (stochAegdmTraj_energy_pos f hη.le μ c ξ (h0 ω) T i).le))
  have hF0_jensen : ∫ ω, Real.sqrt (f (ξ 0 ω) θ₀ + c) ∂P ≤ Real.sqrt (f_mean θ₀ + c) := by
    have hmem2 : MemLp (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c)) 2 P := by
      refine (memLp_two_iff_integrable_sq hr0_meas.aestronglyMeasurable).mpr ?_
      have hsq : (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c) ^ 2) = fun ω ↦ f (ξ 0 ω) θ₀ + c :=
        funext fun ω ↦ Real.sq_sqrt (h0 ω).le
      rwa [hsq]
    have hcs0 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (μ := P) (memLp_const (1 : ℝ)) hmem2
    simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs0
    have hsq2 : (∫ ω, Real.sqrt (f (ξ 0 ω) θ₀ + c) ^ 2 ∂P) = f_mean θ₀ + c := by
      have hsq : (fun ω ↦ Real.sqrt (f (ξ 0 ω) θ₀ + c) ^ 2) = fun ω ↦ f (ξ 0 ω) θ₀ + c :=
        funext fun ω ↦ Real.sq_sqrt (h0 ω).le
      rw [hsq, integral_add hf0_int (integrable_const c), hunbiased, integral_const, probReal_univ,
        one_smul]
    rw [hsq2] at hcs0
    exact Real.le_sqrt_of_sq_le hcs0
  have hcs_bound : (∫ ω, Real.sqrt (Real.sqrt (f (ξ 0 ω) θ₀ + c) / 2) *
        Real.sqrt ((η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹) ∂P) ^ 2 ≤
      (Real.sqrt (f_mean θ₀ + c) / 2) *
        ∫ ω, (η * (T : ℝ) * (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹ ∂P := by
    rw [hF0_sq_int, hinv_sq_eq] at hcs
    have hinv_nn : 0 ≤ ∫ ω, (η * (T : ℝ) *
        (stochAegdmTraj f η μ c θ₀ ξ T ω).energy i)⁻¹ ∂P :=
      integral_nonneg fun ω ↦ inv_nonneg.mpr (mul_nonneg (mul_nonneg hη.le hT_pos.le)
        (stochAegdmTraj_energy_pos f hη.le μ c ξ (h0 ω) T i).le)
    exact hcs.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hF0_jensen two_pos.le)
      hinv_nn)
  have hsqrt_bound := Real.le_sqrt_of_sq_le hcs_bound
  rw [Real.sqrt_mul (div_nonneg (Real.sqrt_nonneg _) two_pos.le)] at hsqrt_bound
  exact hmono.trans hsqrt_bound

/-- Expectation form of the stochastic AEGD squared-energy identity (Eq. (2.2), Section 2):
for `0 < η`, `0 < f (ξ 0 ω) θ₀ + c`, and integrable initial objective `f (ξ 0 ω) θ₀ + c`,
`E[r_{t+1,i}^2] = E[r_{t,i}^2] - E[(r_{t+1,i} - r_{t,i})^2] - η⁻¹ E[(θ_{t+1,i} - θ_{t,i})^2]`. -/
theorem stochAegd_integral_energy_sq_identity (f : Ξ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 < η) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} {ξ : ℕ → Ω → Ξ}
    (h0 : ∀ ω, 0 < f (ξ 0 ω) θ₀ + c)
    (hf0c_int : Integrable (fun ω ↦ f (ξ 0 ω) θ₀ + c) P)
    (hr_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy))
    (hθ_meas : ∀ t, Measurable (fun ω ↦ (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta))
    (t : ℕ) (i : Fin n) :
    ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i) ^ 2 ∂P =
      ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 ∂P -
        ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 ∂P -
        η⁻¹ * ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta i -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta i) ^ 2 ∂P := by
  have hint_r_sq : ∀ s,
      Integrable (fun ω ↦ ((stochAegdmTraj f η 0 c θ₀ ξ s ω).energy i) ^ 2) P := by
    intro s
    have hm : Measurable (fun ω ↦ ((stochAegdmTraj f η 0 c θ₀ ξ s ω).energy i) ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_meas s)).pow_const 2
    refine hf0c_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpos := stochAegdmTraj_energy_pos f hη.le 0 c ξ (h0 ω) s i
    have hle := stochAegdmTraj_energy_antitone f hη.le 0 c ξ (h0 ω) i (Nat.zero_le s)
    have hsq : ((stochAegdmTraj f η 0 c θ₀ ξ s ω).energy i) ^ 2 ≤
        (Real.sqrt (f (ξ 0 ω) θ₀ + c)) ^ 2 :=
      pow_le_pow_left₀ hpos.le hle 2
    rwa [Real.sq_sqrt (h0 ω).le] at hsq
  have hint_rdiff : Integrable (fun ω ↦
      ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
        (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2) P := by
    have hm : Measurable (fun ω ↦
        ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_meas (t + 1))).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hr_meas t))).pow_const 2
    refine hf0c_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpos1 := stochAegdmTraj_energy_pos f hη.le 0 c ξ (h0 ω) (t + 1) i
    have hle1 := stochAegdmTraj_energy_succ_le f hη.le 0 c ξ (h0 ω) t i
    have hle0 : (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i ≤ Real.sqrt (f (ξ 0 ω) θ₀ + c) := by
      simpa only [stochAegdmTraj_zero, AEGDMState.init_energy] using
        stochAegdmTraj_energy_antitone f hη.le 0 c ξ (h0 ω) i (Nat.zero_le t)
    have hbound : ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
        (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 ≤
        (Real.sqrt (f (ξ 0 ω) θ₀ + c)) ^ 2 := by
      have h1 : (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i -
          (stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i ≤ Real.sqrt (f (ξ 0 ω) θ₀ + c) := by
        linarith
      have h2 : 0 ≤ (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i -
          (stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i := by linarith
      nlinarith
    rwa [Real.sq_sqrt (h0 ω).le] at hbound
  have hint_θdiff : Integrable (fun ω ↦
      ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta i -
        (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta i) ^ 2) P := by
    have hm : Measurable (fun ω ↦
        ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta i -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta i) ^ 2) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hθ_meas (t + 1))).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hθ_meas t))).pow_const 2
    refine (integrable_step_norm_sq hη le_rfl zero_lt_one h0 hf0c_int hθ_meas t).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun j : Fin n ↦
        ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta) j ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [PiLp.sub_apply] using hle
  have hpt : ∀ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i) ^ 2 =
      ((stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 -
        ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 -
        η⁻¹ * ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta i -
          (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta i) ^ 2 := by
    intro ω
    have hid := aegd_energy_sq_identity (fun s θ ↦ f (ξ s ω) θ) hη c θ₀ t i
    simpa only [aegdTraj_eq_aegdmTraj_zero, stochAegdmTraj_def] using hid
  have hsub : Integrable (fun ω ↦ ((stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 -
      ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
        (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2) P :=
    (hint_r_sq t).sub hint_rdiff
  calc ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i) ^ 2 ∂P
      = ∫ ω, (((stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 -
          ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
            (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 -
          η⁻¹ * ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta i -
            (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta i) ^ 2) ∂P :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 ∂P -
          ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).energy i -
            (stochAegdmTraj f η 0 c θ₀ ξ t ω).energy i) ^ 2 ∂P -
          η⁻¹ * ∫ ω, ((stochAegdmTraj f η 0 c θ₀ ξ (t + 1) ω).theta i -
            (stochAegdmTraj f η 0 c θ₀ ξ t ω).theta i) ^ 2 ∂P := by
        rw [integral_sub hsub (hint_θdiff.const_mul _),
          integral_sub (hint_r_sq t) hint_rdiff, integral_const_mul]

end Theorem45

end Papers.arxiv_2203_12191
