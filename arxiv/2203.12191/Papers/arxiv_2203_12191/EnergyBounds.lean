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

public import Papers.arxiv_2203_12191.Algorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Auxiliary Energy-Momentum Bounds and Solution Stability of AEGDM

This module formalizes the auxiliary energy-momentum estimates (Appendix A) and the online
energy stability and solution properties (Theorem 4.1 / Appendix B) for unprojected, general
closed-convex projected, and box-projected AEGDM trajectories on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Energy-momentum & energy-gradient accumulators**: `coordEnergyMomentumSum`,
  `coordEnergyGradSum` together with `_def`, `_zero`, `_succ`, and nonnegativity APIs.
- **General 1D recurrence estimates (Appendix A)**: `seq_energy_pos`,
  `seq_energy_succ_le`, `seq_energy_antitone`,
  `seq_energy_momentum_sum_le`,
  `seq_energy_grad_sum_eq`, `seq_energy_grad_sum_le`,
  and `seq_energy_momentum_sum_bound`.
- **Unprojected & projected trajectory bounds (Appendix A & Theorem 4.1)**:
  `aegdm_energy_momentum_sum_le`, `aegdm_energy_grad_sum_le`,
  `aegdm_energy_momentum_sum_bound`, `aegdm_step_sq_sum_le`,
  `aegdm_summable_step_sq`, `aegdm_tsum_step_sq_le`,
  `aegdm_step_norm_tendsto_zero`, `aegdm_avg_transformedGrad_abs_le`,
  their general closed-convex projected counterparts `projectedAegdm_energy_pos`,
  `projectedAegdm_energy_antitone`, `projectedAegdm_energy_momentum_sum_bound`,
  `projectedAegdm_step_sq_sum_le`, `projectedAegdm_tsum_step_sq_le`,
  `projectedAegdm_step_norm_tendsto_zero`, `projectedAegdm_avg_transformedGrad_abs_le`,
  and their coordinate-box specializations `boxProjectedAegdm_energy_pos`,
  `boxProjectedAegdm_energy_antitone`, `boxProjectedAegdm_energy_momentum_sum_bound`,
  `boxProjectedAegdm_step_sq_sum_le`, `boxProjectedAegdm_tsum_step_sq_le`,
  `boxProjectedAegdm_step_norm_tendsto_zero`, and `boxProjectedAegdm_avg_transformedGrad_abs_le`.
- **Non-vacuity witness**: `aegdm_energyBounds_nontrivial_fin2`.

## Source correspondence

Anchored to `AEGDM.tex`:
- Appendix A (Lemmas A.1–A.2, lines 1134–1206):
  `seq_energy_momentum_sum_le`, `seq_energy_grad_sum_le`,
  `seq_energy_momentum_sum_bound`, `aegdm_energy_momentum_sum_le`,
  `aegdm_energy_grad_sum_le`, `aegdm_energy_momentum_sum_bound`.
- Section 4.1 & Appendix B (Theorem 4.1, lines 394–413, 1286–1304): `aegdm_step_sq_sum_le`,
  `aegdm_summable_step_sq`, `aegdm_tsum_step_sq_le`, `aegdm_step_norm_tendsto_zero`,
  `aegdm_avg_transformedGrad_abs_le`, and `projectedAegdm_*` / `boxProjectedAegdm_*` counterparts.

## Formalization Notes

See `README.md#formalization-notes`: Lemma A.1 and Theorem 4.1 state `μ < 1` without `0 ≤ μ`,
whereas the proof requires `0 ≤ μ < 1` (stated explicitly here); Theorem 4.1 also claims strict
decrease of `r_{t,i}`, whereas non-strict decrease `r_{t+1,i} ≤ r_{t,i}` holds uniformly
including at stationary points.
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_2203_12191

/-! ### Energy-momentum and energy-gradient accumulators -/

section Accumulators

variable {n : ℕ}

/-- Coordinate-wise energy-weighted momentum sum
`G_i(T, μ) = ∑_{t=0}^{T-1} r_{t+1, i} m_{t+1, i}^2` along an `AEGDMState` trajectory `traj`. -/
@[nolint defsWithUnderscore]
noncomputable def coordEnergyMomentumSum (traj : ℕ → AEGDMState n) (T : ℕ) (i : Fin n) : ℝ :=
  ∑ t ∈ Finset.range T, (traj (t + 1)).energy i * ((traj (t + 1)).momentum i) ^ 2

/-- Definitional unfolding of `coordEnergyMomentumSum`. -/
theorem coordEnergyMomentumSum_def (traj : ℕ → AEGDMState n) (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum traj T i =
      ∑ t ∈ Finset.range T, (traj (t + 1)).energy i * ((traj (t + 1)).momentum i) ^ 2 := by rfl

@[simp, grind =]
theorem coordEnergyMomentumSum_zero (traj : ℕ → AEGDMState n) (i : Fin n) :
    coordEnergyMomentumSum traj 0 i = 0 := by
  simp [coordEnergyMomentumSum_def]

@[simp, grind =]
theorem coordEnergyMomentumSum_succ (traj : ℕ → AEGDMState n) (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum traj (T + 1) i =
      coordEnergyMomentumSum traj T i +
        (traj (T + 1)).energy i * ((traj (T + 1)).momentum i) ^ 2 := by
  simp [coordEnergyMomentumSum_def, Finset.sum_range_succ]

/-- Nonnegativity of `coordEnergyMomentumSum` when `energy` is nonnegative. -/
theorem coordEnergyMomentumSum_nonneg {traj : ℕ → AEGDMState n} {i : Fin n}
    (hr : ∀ t, 0 ≤ (traj t).energy i) (T : ℕ) :
    0 ≤ coordEnergyMomentumSum traj T i :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (hr (t + 1)) (sq_nonneg _)

/-- Coordinate-wise zero-momentum energy-gradient sum
`G_i(T, 0) = ∑_{t=0}^{T-1} r_{t+1, i} v_{t, i}^2` along an `AEGDMState` trajectory `traj`. -/
@[nolint defsWithUnderscore]
noncomputable def coordEnergyGradSum (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (traj : ℕ → AEGDMState n) (T : ℕ) (i : Fin n) : ℝ :=
  ∑ t ∈ Finset.range T,
    (traj (t + 1)).energy i * (transformedGrad (f t) c (traj t).theta i) ^ 2

/-- Definitional unfolding of `coordEnergyGradSum`. -/
theorem coordEnergyGradSum_def (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (traj : ℕ → AEGDMState n) (T : ℕ) (i : Fin n) :
    coordEnergyGradSum f c traj T i =
      ∑ t ∈ Finset.range T,
        (traj (t + 1)).energy i * (transformedGrad (f t) c (traj t).theta i) ^ 2 := by rfl

@[simp, grind =]
theorem coordEnergyGradSum_zero (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (traj : ℕ → AEGDMState n) (i : Fin n) :
    coordEnergyGradSum f c traj 0 i = 0 := by
  simp [coordEnergyGradSum_def]

@[simp, grind =]
theorem coordEnergyGradSum_succ (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (traj : ℕ → AEGDMState n) (T : ℕ) (i : Fin n) :
    coordEnergyGradSum f c traj (T + 1) i =
      coordEnergyGradSum f c traj T i +
        (traj (T + 1)).energy i * (transformedGrad (f T) c (traj T).theta i) ^ 2 := by
  simp [coordEnergyGradSum_def, Finset.sum_range_succ]

/-- Nonnegativity of `coordEnergyGradSum` when `energy` is nonnegative. -/
theorem coordEnergyGradSum_nonneg (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    {traj : ℕ → AEGDMState n} {i : Fin n} (hr : ∀ t, 0 ≤ (traj t).energy i) (T : ℕ) :
    0 ≤ coordEnergyGradSum f c traj T i :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (hr (t + 1)) (sq_nonneg _)

end Accumulators

/-! ### General 1D energy-momentum recurrence bounds (Appendix A) -/

section GeneralSequenceBounds

/-- Strict positivity for any 1D energy recurrence `r (t + 1) = r t / (1 + 2 * η * (v t)^2)` with
`0 ≤ η` and `0 < r 0`. -/
theorem seq_energy_pos {r v : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hr0 : 0 < r 0)
    (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2)) (t : ℕ) : 0 < r t := by
  induction t with
  | zero => exact hr0
  | succ t ih =>
    rw [hr_succ t]
    exact div_pos ih (by positivity)

/-- One-step energy decrease `r (t + 1) ≤ r t` for any 1D energy recurrence with `0 ≤ η` and
`0 ≤ r 0`. -/
theorem seq_energy_succ_le {r v : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hr0 : 0 ≤ r 0)
    (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2)) (t : ℕ) : r (t + 1) ≤ r t := by
  have hr_nonneg : ∀ k, 0 ≤ r k := by
    intro k
    induction k with
    | zero => exact hr0
    | succ k ih => rw [hr_succ k]; exact div_nonneg ih (by positivity)
  rw [hr_succ t]
  have hden : 1 ≤ 1 + 2 * η * (v t) ^ 2 := by
    linarith [mul_nonneg (mul_nonneg two_pos.le hη) (sq_nonneg (v t))]
  exact div_le_self (hr_nonneg t) hden

/-- Monotone nonincreasing property of any 1D energy recurrence `r`. -/
theorem seq_energy_antitone {r v : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hr0 : 0 ≤ r 0)
    (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2)) : Antitone r :=
  antitone_nat_of_succ_le (seq_energy_succ_le hη hr0 hr_succ)

/-- **Appendix A, Lemma A.1 in general 1D recurrence form**: for `0 ≤ μ < 1`,
any nonnegative nonincreasing sequence `r`, and momentum recurrence `m 0 = 0`,
`m (t + 1) = μ * m t + v t`,
`∑_{t < T} r (t + 1) * (m (t + 1))^2 ≤ (∑_{t < T} r (t + 1) * (v t)^2) / (1 - μ)^2`. -/
theorem seq_energy_momentum_sum_le {r m v : ℕ → ℝ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hr_nonneg : ∀ t, 0 ≤ r t) (hr_anti : ∀ t, r (t + 1) ≤ r t) (hm0 : m 0 = 0)
    (hm_succ : ∀ t, m (t + 1) = μ * m t + v t) (T : ℕ) :
    ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2 ≤
      (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) / (1 - μ) ^ 2 := by
  rcases hμ0.eq_or_lt with rfl | hμpos
  · have hmv : ∀ t, m (t + 1) = v t := fun t ↦ by simp [hm_succ t]
    simp_rw [hmv, sub_zero, one_pow, div_one, le_rfl]
  · have h1m_pos : 0 < 1 - μ := sub_pos.mpr hμ1
    have hstep : ∀ t, r (t + 1) * (m (t + 1)) ^ 2 ≤
        μ * (r t * (m t) ^ 2) + (1 - μ)⁻¹ * (r (t + 1) * (v t) ^ 2) := by
      intro t
      have hsq : (μ * m t + v t) ^ 2 ≤ μ⁻¹ * (μ * m t) ^ 2 + (1 - μ)⁻¹ * (v t) ^ 2 := by
        have hdiff : (μ⁻¹ * (μ * m t) ^ 2 + (1 - μ)⁻¹ * (v t) ^ 2) - (μ * m t + v t) ^ 2 =
            ((1 - μ) / μ)⁻¹ * (((1 - μ) * m t - v t) ^ 2) := by
          field_simp [hμpos.ne', h1m_pos.ne']
          ring
        have hrhs : 0 ≤ ((1 - μ) / μ)⁻¹ * (((1 - μ) * m t - v t) ^ 2) :=
          mul_nonneg (inv_nonneg.mpr (div_nonneg h1m_pos.le hμpos.le)) (sq_nonneg _)
        linarith
      have hr1_mul := mul_le_mul_of_nonneg_left hsq (hr_nonneg (t + 1))
      have hmon : r (t + 1) * (μ⁻¹ * (μ * m t) ^ 2) ≤ μ * (r t * (m t) ^ 2) := by
        have hid : r (t + 1) * (μ⁻¹ * (μ * m t) ^ 2) = μ * (r (t + 1) * (m t) ^ 2) := by
          field_simp [hμpos.ne']
        rw [hid]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hr_anti t) (sq_nonneg (m t))) hμ0
      rw [hm_succ t]
      calc r (t + 1) * (μ * m t + v t) ^ 2
          ≤ r (t + 1) * (μ⁻¹ * (μ * m t) ^ 2 + (1 - μ)⁻¹ * (v t) ^ 2) := hr1_mul
        _ = r (t + 1) * (μ⁻¹ * (μ * m t) ^ 2) + (1 - μ)⁻¹ * (r (t + 1) * (v t) ^ 2) := by ring
        _ ≤ μ * (r t * (m t) ^ 2) + (1 - μ)⁻¹ * (r (t + 1) * (v t) ^ 2) :=
            add_le_add hmon le_rfl
    have hsum : ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2 ≤
        μ * (∑ t ∈ Finset.range T, r t * (m t) ^ 2) +
          (1 - μ)⁻¹ * (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) := by
      calc ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2
          ≤ ∑ t ∈ Finset.range T,
              (μ * (r t * (m t) ^ 2) + (1 - μ)⁻¹ * (r (t + 1) * (v t) ^ 2)) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
        _ = μ * (∑ t ∈ Finset.range T, r t * (m t) ^ 2) +
              (1 - μ)⁻¹ * (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift : ∑ t ∈ Finset.range T, r t * (m t) ^ 2 ≤
        ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2 := by
      cases T with
      | zero => simp
      | succ K =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [hm0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero]
        exact le_add_of_nonneg_right (mul_nonneg (hr_nonneg (K + 1)) (sq_nonneg _))
    have hle1 : (1 - μ) * ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2 ≤
        (1 - μ)⁻¹ * ∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2 := by
      have hmul : μ * ∑ t ∈ Finset.range T, r t * (m t) ^ 2 ≤
          μ * ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left hshift hμ0
      linarith
    have hle2 := div_le_div_of_nonneg_right hle1 h1m_pos.le
    rw [mul_div_cancel_left₀ _ h1m_pos.ne'] at hle2
    calc ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2
        ≤ (1 - μ)⁻¹ * (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) / (1 - μ) := hle2
      _ = (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) / (1 - μ) ^ 2 := by
          field_simp [h1m_pos.ne']

/-- Exact telescoping identity: for any 1D energy recurrence
`r (t + 1) = r t / (1 + 2 * η * (v t)^2)` with `0 < η`,
`∑ t ∈ Finset.range T, r (t + 1) * (v t)^2 = (r 0 - r T) / (2 * η)`. -/
theorem seq_energy_grad_sum_eq {r v : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2)) (T : ℕ) :
    ∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2 = (r 0 - r T) / (2 * η) := by
  have hstep : ∀ t, r (t + 1) * (v t) ^ 2 = (r t - r (t + 1)) / (2 * η) := by
    intro t
    have hden : 1 + 2 * η * (v t) ^ 2 ≠ 0 := by positivity
    have hmul : r (t + 1) * (1 + 2 * η * (v t) ^ 2) = r t := by
      rw [hr_succ t, div_mul_cancel₀ _ hden]
    have h2η : 2 * η ≠ 0 := by positivity
    field_simp [h2η]
    linarith
  simp_rw [hstep, ← Finset.sum_div, Finset.sum_range_sub']

/-- Zero-momentum energy-gradient upper bound: for any 1D energy recurrence with
`0 < η` and `0 ≤ r 0`, `∑ t ∈ Finset.range T, r (t + 1) * (v t)^2 ≤ r 0 / (2 * η)`. -/
theorem seq_energy_grad_sum_le {r v : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (hr0 : 0 ≤ r 0)
    (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2)) (T : ℕ) :
    ∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2 ≤ r 0 / (2 * η) := by
  have hr_nonneg : ∀ t, 0 ≤ r t := by
    intro t
    induction t with
    | zero => exact hr0
    | succ t ih => rw [hr_succ t]; exact div_nonneg ih (by positivity)
  rw [seq_energy_grad_sum_eq hη hr_succ T]
  exact div_le_div_of_nonneg_right (sub_le_self (r 0) (hr_nonneg T)) (by positivity)

/-- **Appendix A, Lemma A.2 in general 1D recurrence form**: for `0 < η`,
`0 ≤ μ < 1`, and `0 ≤ r 0`,
`∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1))^2 ≤ r 0 / (2 * η * (1 - μ)^2)`. -/
theorem seq_energy_momentum_sum_bound {r m v : ℕ → ℝ} {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (hr0 : 0 ≤ r 0) (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2))
    (hm0 : m 0 = 0) (hm_succ : ∀ t, m (t + 1) = μ * m t + v t) (T : ℕ) :
    ∑ t ∈ Finset.range T, r (t + 1) * (m (t + 1)) ^ 2 ≤ r 0 / (2 * η * (1 - μ) ^ 2) := by
  have hr_nonneg : ∀ t, 0 ≤ r t := by
    intro t
    induction t with
    | zero => exact hr0
    | succ t ih => rw [hr_succ t]; exact div_nonneg ih (by positivity)
  have h1 := seq_energy_momentum_sum_le hμ0 hμ1 hr_nonneg
    (seq_energy_succ_le hη.le hr0 hr_succ) hm0 hm_succ T
  have h2 := seq_energy_grad_sum_le hη hr0 hr_succ T
  have hdiv : (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) / (1 - μ) ^ 2 ≤
      (r 0 / (2 * η)) / (1 - μ) ^ 2 :=
    div_le_div_of_nonneg_right h2 (sq_nonneg _)
  rw [div_div] at hdiv
  exact h1.trans hdiv

/-- Coordinate-wise transformed-gradient average bound (Theorem 4.1 helper): for any 1D energy
recurrence with `0 < η`, `0 < r 0`, and `0 < T`,
`(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, |v t| ≤ Real.sqrt (r 0 / 2) / Real.sqrt (η * T * r T)`. -/
theorem seq_avg_abs_le {r v : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (hr0 : 0 < r 0)
    (hr_succ : ∀ t, r (t + 1) = r t / (1 + 2 * η * (v t) ^ 2)) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, |v t| ≤
      Real.sqrt (r 0 / 2) / Real.sqrt (η * T * r T) := by
  have hr_pos : ∀ t, 0 < r t := seq_energy_pos hη.le hr0 hr_succ
  have hr_anti : Antitone r := seq_energy_antitone hη.le hr0.le hr_succ
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcs : (∑ t ∈ Finset.range T, |v t|) ^ 2 ≤
      (∑ t ∈ Finset.range T, (r (t + 1))⁻¹) *
        (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) := by
    have hdecomp : ∀ t ∈ Finset.range T,
        |v t| = (Real.sqrt (r (t + 1)))⁻¹ * (Real.sqrt (r (t + 1)) * |v t|) := by
      intro t _
      have hs : Real.sqrt (r (t + 1)) ≠ 0 := (Real.sqrt_pos.mpr (hr_pos (t + 1))).ne'
      field_simp [hs]
    rw [Finset.sum_congr rfl hdecomp]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
      (fun t ↦ (Real.sqrt (r (t + 1)))⁻¹) (fun t ↦ Real.sqrt (r (t + 1)) * |v t|)
    have hA : ∑ t ∈ Finset.range T, ((Real.sqrt (r (t + 1)))⁻¹) ^ 2 =
        ∑ t ∈ Finset.range T, (r (t + 1))⁻¹ := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [inv_pow, Real.sq_sqrt (hr_pos (t + 1)).le]
    have hB : ∑ t ∈ Finset.range T, (Real.sqrt (r (t + 1)) * |v t|) ^ 2 =
        ∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hr_pos (t + 1)).le, sq_abs]
    rwa [hA, hB] at hsq
  have hinv_le : ∑ t ∈ Finset.range T, (r (t + 1))⁻¹ ≤ (T : ℝ) / r T := by
    calc ∑ t ∈ Finset.range T, (r (t + 1))⁻¹
        ≤ ∑ _t ∈ Finset.range T, (r T)⁻¹ := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htT : t + 1 ≤ T := Finset.mem_range.mp ht
          exact inv_anti₀ (hr_pos T) (hr_anti htT)
      _ = (T : ℝ) / r T := by simp [div_eq_mul_inv]
  have hgrad_le := seq_energy_grad_sum_le hη hr0.le hr_succ T
  have hprod_le : (∑ t ∈ Finset.range T, (r (t + 1))⁻¹) *
      (∑ t ∈ Finset.range T, r (t + 1) * (v t) ^ 2) ≤ ((T : ℝ) / r T) * (r 0 / (2 * η)) :=
    mul_le_mul hinv_le hgrad_le
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hr_pos (t + 1)).le (sq_nonneg _))
      (div_nonneg hT_pos.le (hr_pos T).le)
  have hsqrt_le : ∑ t ∈ Finset.range T, |v t| ≤
      Real.sqrt (((T : ℝ) / r T) * (r 0 / (2 * η))) :=
    Real.le_sqrt_of_sq_le (hcs.trans hprod_le)
  have hmul_inv := mul_le_mul_of_nonneg_left hsqrt_le (inv_nonneg.mpr hT_pos.le)
  refine hmul_inv.trans_eq ?_
  have hrT_pos : 0 < r T := hr_pos T
  rw [← Real.sqrt_sq (inv_nonneg.mpr hT_pos.le), ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_div (div_nonneg hr0.le two_pos.le)]
  congr 1
  field_simp [hT_pos.ne', hη.ne', hrT_pos.ne']

end GeneralSequenceBounds

/-! ### Auxiliary lemmas and Theorem 4.1 for `aegdmTraj` -/

section OnlineTrajectory

variable {n : ℕ}

private lemma traj_step_sq_sum_le_of_step (traj : ℕ → AEGDMState n) {η μ f0c : ℝ}
    (hη : 0 < η) (hμ1 : μ < 1) (h0 : 0 < f0c) (T : ℕ)
    (hstep : ∀ t, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 ≤
      4 * η ^ 2 * Real.sqrt f0c *
        ∑ i : Fin n, (traj (t + 1)).energy i * ((traj (t + 1)).momentum i) ^ 2)
    (hbound : ∀ i : Fin n,
      coordEnergyMomentumSum traj T i ≤ Real.sqrt f0c / (2 * η * (1 - μ) ^ 2)) :
    ∑ t ∈ Finset.range T, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * f0c := by
  have h1m_ne : 1 - μ ≠ 0 := (sub_pos.mpr hμ1).ne'
  calc ∑ t ∈ Finset.range T, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2
      ≤ ∑ t ∈ Finset.range T,
          4 * η ^ 2 * Real.sqrt f0c *
            ∑ i : Fin n, (traj (t + 1)).energy i * ((traj (t + 1)).momentum i) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = 4 * η ^ 2 * Real.sqrt f0c * ∑ i : Fin n, coordEnergyMomentumSum traj T i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [coordEnergyMomentumSum_def]
    _ ≤ 4 * η ^ 2 * Real.sqrt f0c * ∑ _i : Fin n, (Real.sqrt f0c / (2 * η * (1 - μ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbound i) (by positivity)
    _ = 2 * η * (n : ℝ) / (1 - μ) ^ 2 * f0c := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hsq : Real.sqrt f0c * Real.sqrt f0c = f0c := Real.mul_self_sqrt h0.le
        field_simp [hη.ne', h1m_ne]
        nlinarith [hsq]

/-- **Lemma A.1 for AEGDM**: for `0 ≤ μ < 1`, `0 ≤ η`, and `0 < f 0 θ₀ + c`,
`G_i(T, μ) ≤ G_i(T, 0) / (1 - μ)^2`. -/
theorem aegdm_energy_momentum_sum_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ}
    (hη : 0 ≤ η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (h0 : 0 < f 0 θ₀ + c) (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum (aegdmTraj f η μ c θ₀) T i ≤
      coordEnergyGradSum f c (aegdmTraj f η μ c θ₀) T i / (1 - μ) ^ 2 := by
  rw [coordEnergyMomentumSum_def, coordEnergyGradSum_def]
  exact seq_energy_momentum_sum_le
    (r := fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i)
    (m := fun t ↦ (aegdmTraj f η μ c θ₀ t).momentum i)
    (v := fun t ↦ transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i)
    hμ0 hμ1
    (fun t ↦ (aegdm_energy_pos f hη μ c h0 t i).le)
    (fun t ↦ aegdm_energy_succ_le f hη μ c h0 t i)
    (by simp)
    (fun t ↦ by simp [aegdmStep_momentum]) T

/-- Exact telescoping formula for AEGDM: for `0 < η`,
`G_i(T, 0) = (r_{0,i} - r_{T,i}) / (2 η)`. -/
theorem aegdm_energy_grad_sum_eq (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η)
    (μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) (i : Fin n) :
    coordEnergyGradSum f c (aegdmTraj f η μ c θ₀) T i =
      ((aegdmTraj f η μ c θ₀ 0).energy i - (aegdmTraj f η μ c θ₀ T).energy i) / (2 * η) := by
  rw [coordEnergyGradSum_def]
  exact seq_energy_grad_sum_eq
    (r := fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i)
    (v := fun t ↦ transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i)
    hη (fun t ↦ by simp [aegdmStep_energy]) T

/-- Zero-momentum energy-gradient upper bound for AEGDM: for `0 < η`,
`G_i(T, 0) ≤ √(f 0 θ₀ + c) / (2 η)`. -/
theorem aegdm_energy_grad_sum_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η)
    (μ c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) (i : Fin n) :
    coordEnergyGradSum f c (aegdmTraj f η μ c θ₀) T i ≤ Real.sqrt (f 0 θ₀ + c) / (2 * η) := by
  rw [coordEnergyGradSum_def]
  simpa using seq_energy_grad_sum_le
    (r := fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i)
    (v := fun t ↦ transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i)
    hη (by simp [Real.sqrt_nonneg])
    (fun t ↦ by simp [aegdmStep_energy]) T

/-- **Lemma A.2 for AEGDM**: for `0 < η` and `0 ≤ μ < 1`,
`G_i(T, μ) ≤ √(f 0 θ₀ + c) / (2 η (1 - μ)^2)`. -/
theorem aegdm_energy_momentum_sum_bound (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ}
    (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum (aegdmTraj f η μ c θ₀) T i ≤
      Real.sqrt (f 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by
  rw [coordEnergyMomentumSum_def]
  simpa using seq_energy_momentum_sum_bound
    (r := fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i)
    (m := fun t ↦ (aegdmTraj f η μ c θ₀ t).momentum i)
    (v := fun t ↦ transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i)
    hη hμ0 hμ1 (by simp [Real.sqrt_nonneg])
    (fun t ↦ by simp [aegdmStep_energy])
    (by simp)
    (fun t ↦ by simp [aegdmStep_momentum]) T

/-- **Theorem 4.1(i) finite partial-sum bound**: for `0 < η`,
`0 ≤ μ < 1`, and `0 < f 0 θ₀ + c`,
`∑_{t=0}^{T-1} ‖θ_{t+1} - θ_t‖^2 ≤ 2 η n / (1 - μ)^2 * (f 0 θ₀ + c)`. -/
theorem aegdm_step_sq_sum_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (h0 : 0 < f 0 θ₀ + c) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(aegdmTraj f η μ c θ₀ (t + 1)).theta - (aegdmTraj f η μ c θ₀ t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f 0 θ₀ + c) := by
  refine traj_step_sq_sum_le_of_step (aegdmTraj f η μ c θ₀) hη hμ1 h0 T (fun t ↦ ?_)
    (fun i ↦ aegdm_energy_momentum_sum_bound f hη hμ0 hμ1 c θ₀ T i)
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff : (aegdmTraj f η μ c θ₀ (t + 1)).theta i - (aegdmTraj f η μ c θ₀ t).theta i =
      -(2 * η * (aegdmTraj f η μ c θ₀ (t + 1)).energy i *
        (aegdmTraj f η μ c θ₀ (t + 1)).momentum i) := by
    simp only [aegdmTraj_succ, aegdmStep_theta]
    ring
  have hr_le : (aegdmTraj f η μ c θ₀ (t + 1)).energy i ≤ Real.sqrt (f 0 θ₀ + c) := by
    simpa using aegdm_energy_antitone f hη.le μ c h0 i (Nat.zero_le (t + 1))
  have hr_nonneg : 0 ≤ (aegdmTraj f η μ c θ₀ (t + 1)).energy i :=
    (aegdm_energy_pos f hη.le μ c h0 (t + 1) i).le
  rw [PiLp.sub_apply, hdiff, neg_sq]
  calc (2 * η * (aegdmTraj f η μ c θ₀ (t + 1)).energy i *
          (aegdmTraj f η μ c θ₀ (t + 1)).momentum i) ^ 2
      = 4 * η ^ 2 * (aegdmTraj f η μ c θ₀ (t + 1)).energy i *
          ((aegdmTraj f η μ c θ₀ (t + 1)).energy i *
            ((aegdmTraj f η μ c θ₀ (t + 1)).momentum i) ^ 2) := by ring
    _ ≤ 4 * η ^ 2 * Real.sqrt (f 0 θ₀ + c) *
          ((aegdmTraj f η μ c θ₀ (t + 1)).energy i *
            ((aegdmTraj f η μ c θ₀ (t + 1)).momentum i) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hr_nonneg (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left hr_le (by positivity)

/-- Summability of squared parameter increments `‖θ_{t+1} - θ_t‖^2` along AEGDM. -/
theorem aegdm_summable_step_sq (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (h0 : 0 < f 0 θ₀ + c) :
    Summable (fun t ↦
      ‖(aegdmTraj f η μ c θ₀ (t + 1)).theta - (aegdmTraj f η μ c θ₀ t).theta‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (aegdm_step_sq_sum_le f hη hμ0 hμ1 c h0)

/-- **Theorem 4.1(i) infinite-series bound**:
`∑' t, ‖θ_{t+1} - θ_t‖^2 ≤ 2 η n / (1 - μ)^2 * (f 0 θ₀ + c)`. -/
theorem aegdm_tsum_step_sq_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η)
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (h0 : 0 < f 0 θ₀ + c) :
    ∑' t, ‖(aegdmTraj f η μ c θ₀ (t + 1)).theta - (aegdmTraj f η μ c θ₀ t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f 0 θ₀ + c) :=
  (aegdm_summable_step_sq f hη hμ0 hμ1 c h0).tsum_le_of_sum_range_le
    (aegdm_step_sq_sum_le f hη hμ0 hμ1 c h0)

/-- **Theorem 4.1(i) increment convergence**:
`‖θ_{t+1} - θ_t‖ → 0` as `t → ∞`. -/
theorem aegdm_step_norm_tendsto_zero (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ}
    (hη : 0 < η) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (h0 : 0 < f 0 θ₀ + c) :
    Tendsto (fun t ↦ ‖(aegdmTraj f η μ c θ₀ (t + 1)).theta - (aegdmTraj f η μ c θ₀ t).theta‖)
      atTop (𝓝 0) := by
  have hsq : Tendsto
      (fun t ↦ ‖(aegdmTraj f η μ c θ₀ (t + 1)).theta - (aegdmTraj f η μ c θ₀ t).theta‖ ^ 2)
      atTop (𝓝 0) :=
    (aegdm_summable_step_sq f hη hμ0 hμ1 c h0).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Theorem 4.1(ii)** for AEGDM: for `0 < η`, `0 < f 0 θ₀ + c`,
and `0 < T`, the average transformed-gradient magnitude in each coordinate satisfies
`(T : ℝ)⁻¹ * ∑_{t=0}^{T-1} |v_{t,i}| ≤ √(√(f 0 θ₀ + c) / 2) / √(η T r_{T,i})`. -/
theorem aegdm_avg_transformedGrad_abs_le (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ}
    (hη : 0 < η) (μ c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c)
    {T : ℕ} (hT : 0 < T) (i : Fin n) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        |transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i| ≤
      Real.sqrt (Real.sqrt (f 0 θ₀ + c) / 2) /
        Real.sqrt (η * T * (aegdmTraj f η μ c θ₀ T).energy i) := by
  simpa using seq_avg_abs_le
    (r := fun t ↦ (aegdmTraj f η μ c θ₀ t).energy i)
    (v := fun t ↦ transformedGrad (f t) c (aegdmTraj f η μ c θ₀ t).theta i)
    hη (by simp [Real.sqrt_pos.mpr h0])
    (fun t ↦ by simp [aegdmStep_energy]) hT

end OnlineTrajectory

/-! ### Energy stability and Theorem 4.1 for `boxProjectedAegdmTraj` -/

section BoxProjectedTrajectory

variable {n : ℕ}

/-- Strict positivity of `energy` along `boxProjectedAegdmTraj`. -/
theorem boxProjectedAegdm_energy_pos (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (t : ℕ) (i : Fin n) :
    0 < (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).energy i :=
  seq_energy_pos (r := fun s ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ s).energy i)
    (v := fun s ↦ transformedGrad (f s) c (boxProjectedAegdmTraj lo hi f η μ c θ₀ s).theta i)
    hη (by simp [Real.sqrt_pos.mpr h0])
    (fun s ↦ by simp [boxProjectedAegdmStep_energy]) t

/-- One-step energy decrease along `boxProjectedAegdmTraj`. -/
theorem boxProjectedAegdm_energy_succ_le (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (i : Fin n) :
    (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i ≤
      (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).energy i :=
  seq_energy_succ_le (r := fun s ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ s).energy i)
    (v := fun s ↦ transformedGrad (f s) c (boxProjectedAegdmTraj lo hi f η μ c θ₀ s).theta i)
    hη (by simp [Real.sqrt_nonneg])
    (fun s ↦ by simp [boxProjectedAegdmStep_energy]) t

/-- Monotone nonincreasing property of `t ↦ (boxProjectedAegdmTraj ... t).energy i`. -/
theorem boxProjectedAegdm_energy_antitone (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Antitone (fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).energy i) :=
  antitone_nat_of_succ_le fun t ↦ boxProjectedAegdm_energy_succ_le lo hi f hη μ c θ₀ t i

/-- **Lemma A.1 for box-projected AEGDM**. -/
theorem boxProjectedAegdm_energy_momentum_sum_le (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 ≤ η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c)
    (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum (boxProjectedAegdmTraj lo hi f η μ c θ₀) T i ≤
      coordEnergyGradSum f c (boxProjectedAegdmTraj lo hi f η μ c θ₀) T i / (1 - μ) ^ 2 := by
  rw [coordEnergyMomentumSum_def, coordEnergyGradSum_def]
  exact seq_energy_momentum_sum_le
    (r := fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).energy i)
    (m := fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).momentum i)
    (v := fun t ↦ transformedGrad (f t) c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i)
    hμ0 hμ1
    (fun t ↦ (boxProjectedAegdm_energy_pos lo hi f hη μ c h0 t i).le)
    (fun t ↦ boxProjectedAegdm_energy_succ_le lo hi f hη μ c θ₀ t i)
    (by simp)
    (fun t ↦ by simp [boxProjectedAegdmStep_momentum]) T

/-- **Lemma A.2 for box-projected AEGDM**. -/
theorem boxProjectedAegdm_energy_momentum_sum_bound (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n))
    (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum (boxProjectedAegdmTraj lo hi f η μ c θ₀) T i ≤
      Real.sqrt (f 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by
  rw [coordEnergyMomentumSum_def]
  simpa using seq_energy_momentum_sum_bound
    (r := fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).energy i)
    (m := fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).momentum i)
    (v := fun t ↦ transformedGrad (f t) c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i)
    hη hμ0 hμ1 (by simp [Real.sqrt_nonneg])
    (fun t ↦ by simp [boxProjectedAegdmStep_energy])
    (by simp)
    (fun t ↦ by simp [boxProjectedAegdmStep_momentum]) T

/-- **Theorem 4.1(i)** for box-projected AEGDM: when `lo ≤ hi`
and `θ₀ ∈ boxSet lo hi`, projection contracts step lengths so the exact same summability bound
holds. -/
theorem boxProjectedAegdm_step_sq_sum_le {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    (h0 : 0 < f 0 θ₀ + c) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta -
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f 0 θ₀ + c) := by
  refine traj_step_sq_sum_le_of_step (boxProjectedAegdmTraj lo hi f η μ c θ₀) hη hμ1 h0 T
    (fun t ↦ ?_) (fun i ↦ boxProjectedAegdm_energy_momentum_sum_bound lo hi f hη hμ0 hμ1 c θ₀ T i)
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmem : (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta ∈ boxSet lo hi :=
    boxProjectedAegdmTraj_mem hlo f η μ c hθ₀ t
  have hcontract := abs_boxClamp_sub_le hmem
    (u := (aegdmStep (f t) η μ c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t)).theta) i
  have hclamp_sq :
      |(boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta i -
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i| ^ 2 ≤
        |(aegdmStep (f t) η μ c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t)).theta i -
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i| ^ 2 := by
    rw [boxProjectedAegdmTraj_succ, boxProjectedAegdmStep_theta]
    exact pow_le_pow_left₀ (abs_nonneg _) hcontract 2
  have hdiff :
      (aegdmStep (f t) η μ c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t)).theta i -
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i =
        -(2 * η * (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i *
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).momentum i) := by
    simp only [aegdmStep_theta, boxProjectedAegdmTraj_succ, boxProjectedAegdmStep_energy,
      boxProjectedAegdmStep_momentum, aegdmStep_energy, aegdmStep_momentum]
    ring
  rw [PiLp.sub_apply]
  rw [sq_abs, sq_abs, hdiff, neg_sq] at hclamp_sq
  have hr_le : (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i ≤
      Real.sqrt (f 0 θ₀ + c) := by
    simpa using boxProjectedAegdm_energy_antitone lo hi f hη.le μ c θ₀ i (Nat.zero_le (t + 1))
  have hr_nonneg : 0 ≤ (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i :=
    (boxProjectedAegdm_energy_pos lo hi f hη.le μ c h0 (t + 1) i).le
  calc ((boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta i -
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i) ^ 2
      ≤ (2 * η * (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i *
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).momentum i) ^ 2 := hclamp_sq
    _ = 4 * η ^ 2 * (boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i *
          ((boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i *
            ((boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).momentum i) ^ 2) := by ring
    _ ≤ 4 * η ^ 2 * Real.sqrt (f 0 θ₀ + c) *
          ((boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).energy i *
            ((boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).momentum i) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hr_nonneg (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left hr_le (by positivity)

/-- Summability of squared step increments for `boxProjectedAegdmTraj`. -/
theorem boxProjectedAegdm_summable_step_sq {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    (h0 : 0 < f 0 θ₀ + c) :
    Summable (fun t ↦
      ‖(boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta -
        (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (boxProjectedAegdm_step_sq_sum_le hlo f hη hμ0 hμ1 c hθ₀ h0)

/-- Infinite-series step bound for `boxProjectedAegdmTraj`. -/
theorem boxProjectedAegdm_tsum_step_sq_le {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    (h0 : 0 < f 0 θ₀ + c) :
    ∑' t, ‖(boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta -
        (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f 0 θ₀ + c) :=
  (boxProjectedAegdm_summable_step_sq hlo f hη hμ0 hμ1 c hθ₀ h0).tsum_le_of_sum_range_le
    (boxProjectedAegdm_step_sq_sum_le hlo f hη hμ0 hμ1 c hθ₀ h0)

/-- Step increment convergence for `boxProjectedAegdmTraj`. -/
theorem boxProjectedAegdm_step_norm_tendsto_zero {lo hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ hi i)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ boxSet lo hi)
    (h0 : 0 < f 0 θ₀ + c) :
    Tendsto (fun t ↦
        ‖(boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta -
          (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta‖)
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun t ↦
      ‖(boxProjectedAegdmTraj lo hi f η μ c θ₀ (t + 1)).theta -
        (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta‖ ^ 2) atTop (𝓝 0) :=
    (boxProjectedAegdm_summable_step_sq hlo f hη hμ0 hμ1 c hθ₀ h0).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Theorem 4.1(ii)** for `boxProjectedAegdmTraj`. -/
theorem boxProjectedAegdm_avg_transformedGrad_abs_le (lo hi : Fin n → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η) (μ c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) {T : ℕ} (hT : 0 < T) (i : Fin n) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        |transformedGrad (f t) c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i| ≤
      Real.sqrt (Real.sqrt (f 0 θ₀ + c) / 2) /
        Real.sqrt (η * T * (boxProjectedAegdmTraj lo hi f η μ c θ₀ T).energy i) := by
  simpa using seq_avg_abs_le
    (r := fun t ↦ (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).energy i)
    (v := fun t ↦ transformedGrad (f t) c (boxProjectedAegdmTraj lo hi f η μ c θ₀ t).theta i)
    hη (by simp [Real.sqrt_pos.mpr h0])
    (fun t ↦ by simp [boxProjectedAegdmStep_energy]) hT

end BoxProjectedTrajectory

/-! ### Energy stability and Theorem 4.1 for general closed-convex `projectedAegdmTraj` -/

section ProjectedTrajectory

variable {n : ℕ}

/-- Strict positivity of `energy` along `projectedAegdmTraj`. -/
theorem projectedAegdm_energy_pos (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) (t : ℕ) (i : Fin n) :
    0 < (projectedAegdmTraj Θ f η μ c θ₀ t).energy i :=
  seq_energy_pos (r := fun s ↦ (projectedAegdmTraj Θ f η μ c θ₀ s).energy i)
    (v := fun s ↦ transformedGrad (f s) c (projectedAegdmTraj Θ f η μ c θ₀ s).theta i)
    hη (by simp [Real.sqrt_pos.mpr h0])
    (fun s ↦ by simp [projectedAegdmStep_energy]) t

/-- One-step energy decrease along `projectedAegdmTraj`. -/
theorem projectedAegdm_energy_succ_le (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) (i : Fin n) :
    (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i ≤
      (projectedAegdmTraj Θ f η μ c θ₀ t).energy i :=
  seq_energy_succ_le (r := fun s ↦ (projectedAegdmTraj Θ f η μ c θ₀ s).energy i)
    (v := fun s ↦ transformedGrad (f s) c (projectedAegdmTraj Θ f η μ c θ₀ s).theta i)
    hη (by simp [Real.sqrt_nonneg])
    (fun s ↦ by simp [projectedAegdmStep_energy]) t

/-- Monotone nonincreasing property of `t ↦ (projectedAegdmTraj Θ ... t).energy i`. -/
theorem projectedAegdm_energy_antitone (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 ≤ η) (μ c : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Antitone (fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).energy i) :=
  antitone_nat_of_succ_le fun t ↦ projectedAegdm_energy_succ_le Θ f hη μ c θ₀ t i

/-- **Lemma A.1 for projected AEGDM**. -/
theorem projectedAegdm_energy_momentum_sum_le (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 ≤ η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c)
    (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum (projectedAegdmTraj Θ f η μ c θ₀) T i ≤
      coordEnergyGradSum f c (projectedAegdmTraj Θ f η μ c θ₀) T i / (1 - μ) ^ 2 := by
  rw [coordEnergyMomentumSum_def, coordEnergyGradSum_def]
  exact seq_energy_momentum_sum_le
    (r := fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).energy i)
    (m := fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).momentum i)
    (v := fun t ↦ transformedGrad (f t) c (projectedAegdmTraj Θ f η μ c θ₀ t).theta i)
    hμ0 hμ1
    (fun t ↦ (projectedAegdm_energy_pos Θ f hη μ c h0 t i).le)
    (fun t ↦ projectedAegdm_energy_succ_le Θ f hη μ c θ₀ t i)
    (by simp)
    (fun t ↦ by simp [projectedAegdmStep_momentum]) T

/-- **Lemma A.2 for projected AEGDM**. -/
theorem projectedAegdm_energy_momentum_sum_bound (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) (i : Fin n) :
    coordEnergyMomentumSum (projectedAegdmTraj Θ f η μ c θ₀) T i ≤
      Real.sqrt (f 0 θ₀ + c) / (2 * η * (1 - μ) ^ 2) := by
  rw [coordEnergyMomentumSum_def]
  simpa using seq_energy_momentum_sum_bound
    (r := fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).energy i)
    (m := fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).momentum i)
    (v := fun t ↦ transformedGrad (f t) c (projectedAegdmTraj Θ f η μ c θ₀ t).theta i)
    hη hμ0 hμ1 (by simp [Real.sqrt_nonneg])
    (fun t ↦ by simp [projectedAegdmStep_energy])
    (by simp)
    (fun t ↦ by simp [projectedAegdmStep_momentum]) T

/-- **Theorem 4.1(i)** for projected AEGDM onto any closed convex set `Θ`:
when `θ₀ ∈ Θ`, non-expansiveness of `Optimization.metricProj Θ` contracts step lengths so the
exact same squared step-increment bound holds. -/
theorem projectedAegdm_step_sq_sum_le {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    (h0 : 0 < f 0 θ₀ + c) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f 0 θ₀ + c) := by
  refine traj_step_sq_sum_le_of_step (projectedAegdmTraj Θ f η μ c θ₀) hη hμ1 h0 T (fun t ↦ ?_)
    (fun i ↦ projectedAegdm_energy_momentum_sum_bound Θ f hη hμ0 hμ1 c θ₀ T i)
  have hmem : (projectedAegdmTraj Θ f η μ c θ₀ t).theta ∈ Θ :=
    projectedAegdmTraj_mem hclosed hconv f η μ c hθ₀ t
  have hcontract :
      ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ≤
        ‖(aegdmStep (f t) η μ c (projectedAegdmTraj Θ f η μ c θ₀ t)).theta -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ := by
    have hlip := (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul
      (aegdmStep (f t) η μ c (projectedAegdmTraj Θ f η μ c θ₀ t)).theta
      (projectedAegdmTraj Θ f η μ c θ₀ t).theta
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      Optimization.metricProj_eq_self hmem] at hlip
    simpa [projectedAegdmTraj_succ, projectedAegdmStep_theta] using hlip
  have hsq_le :
      ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ^ 2 ≤
        ‖(aegdmStep (f t) η μ c (projectedAegdmTraj Θ f η μ c θ₀ t)).theta -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcontract 2
  refine hsq_le.trans ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff :
      (aegdmStep (f t) η μ c (projectedAegdmTraj Θ f η μ c θ₀ t)).theta i -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta i =
        -(2 * η * (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i *
          (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).momentum i) := by
    simp only [aegdmStep_theta, projectedAegdmTraj_succ, projectedAegdmStep_energy,
      projectedAegdmStep_momentum, aegdmStep_energy, aegdmStep_momentum]
    ring
  have hr_le : (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i ≤ Real.sqrt (f 0 θ₀ + c) := by
    simpa using projectedAegdm_energy_antitone Θ f hη.le μ c θ₀ i (Nat.zero_le (t + 1))
  have hr_nonneg : 0 ≤ (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i :=
    (projectedAegdm_energy_pos Θ f hη.le μ c h0 (t + 1) i).le
  rw [PiLp.sub_apply, hdiff, neg_sq]
  calc (2 * η * (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i *
          (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).momentum i) ^ 2
      = 4 * η ^ 2 * (projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i *
          ((projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i *
            ((projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).momentum i) ^ 2) := by ring
    _ ≤ 4 * η ^ 2 * Real.sqrt (f 0 θ₀ + c) *
          ((projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).energy i *
            ((projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).momentum i) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hr_nonneg (sq_nonneg _))
        exact mul_le_mul_of_nonneg_left hr_le (by positivity)

/-- Summability of squared step increments for `projectedAegdmTraj`. -/
theorem projectedAegdm_summable_step_sq {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    (h0 : 0 < f 0 θ₀ + c) :
    Summable (fun t ↦
      ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
        (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (projectedAegdm_step_sq_sum_le hclosed hconv f hη hμ0 hμ1 c hθ₀ h0)

/-- Infinite-series step bound for `projectedAegdmTraj`. -/
theorem projectedAegdm_tsum_step_sq_le {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    (h0 : 0 < f 0 θ₀ + c) :
    ∑' t, ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
        (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ^ 2 ≤
      2 * η * (n : ℝ) / (1 - μ) ^ 2 * (f 0 θ₀ + c) :=
  (projectedAegdm_summable_step_sq hclosed hconv f hη hμ0 hμ1 c hθ₀ h0).tsum_le_of_sum_range_le
    (projectedAegdm_step_sq_sum_le hclosed hconv f hη hμ0 hμ1 c hθ₀ h0)

/-- Step increment convergence for `projectedAegdmTraj`. -/
theorem projectedAegdm_step_norm_tendsto_zero {Θ : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ0 : 0 ≤ μ)
    (hμ1 : μ < 1) (c : ℝ) {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ Θ)
    (h0 : 0 < f 0 θ₀ + c) :
    Tendsto (fun t ↦
        ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
          (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖)
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun t ↦
      ‖(projectedAegdmTraj Θ f η μ c θ₀ (t + 1)).theta -
        (projectedAegdmTraj Θ f η μ c θ₀ t).theta‖ ^ 2) atTop (𝓝 0) :=
    (projectedAegdm_summable_step_sq hclosed hconv f hη hμ0 hμ1 c hθ₀ h0).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- **Theorem 4.1(ii)** for `projectedAegdmTraj`. -/
theorem projectedAegdm_avg_transformedGrad_abs_le (Θ : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {η : ℝ} (hη : 0 < η) (μ c : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (h0 : 0 < f 0 θ₀ + c) {T : ℕ} (hT : 0 < T) (i : Fin n) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        |transformedGrad (f t) c (projectedAegdmTraj Θ f η μ c θ₀ t).theta i| ≤
      Real.sqrt (Real.sqrt (f 0 θ₀ + c) / 2) /
        Real.sqrt (η * T * (projectedAegdmTraj Θ f η μ c θ₀ T).energy i) := by
  simpa using seq_avg_abs_le
    (r := fun t ↦ (projectedAegdmTraj Θ f η μ c θ₀ t).energy i)
    (v := fun t ↦ transformedGrad (f t) c (projectedAegdmTraj Θ f η μ c θ₀ t).theta i)
    hη (by simp [Real.sqrt_pos.mpr h0])
    (fun t ↦ by simp [projectedAegdmStep_energy]) hT

end ProjectedTrajectory

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Non-vacuity witness for Appendix A and Theorem 4.1 on `EuclideanSpace ℝ (Fin 2)`:
for `f(θ) = ‖θ‖^2` with `aegdmDefaultParams` from `!₂[1, -2]`, the energy-momentum sums at
`T = 2` are strictly positive and bounded by Lemma A.2, and the full increment series is bounded
by `2 η n (f 0 θ₀ + c) / (1 - μ)^2 = 24`. -/
theorem aegdm_energyBounds_nontrivial_fin2 :
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ θ ↦ ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]
    let traj := aegdmTraj f aegdmDefaultParams.lr aegdmDefaultParams.momentum
      aegdmDefaultParams.shift θ₀
    0 < coordEnergyMomentumSum traj 2 0 ∧
      coordEnergyMomentumSum traj 2 0 ≤
        Real.sqrt (f 0 θ₀ + aegdmDefaultParams.shift) /
          (2 * aegdmDefaultParams.lr * (1 - aegdmDefaultParams.momentum) ^ 2) ∧
      ∑' t, ‖(traj (t + 1)).theta - (traj t).theta‖ ^ 2 ≤ 24 := by
  intro f θ₀ traj
  have hθ₀_norm : ‖θ₀‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [θ₀]
  have hf0 : f 0 θ₀ + aegdmDefaultParams.shift = 6 := by
    dsimp [f]; rw [hθ₀_norm]; norm_num
  have h0 : 0 < f 0 θ₀ + aegdmDefaultParams.shift := by rw [hf0]; norm_num
  have hadm := aegdmDefaultParams_isAdmissible
  have hsum_pos : 0 < coordEnergyMomentumSum traj 2 0 := by
    have hstep1 : 0 < (traj 1).energy 0 * ((traj 1).momentum 0) ^ 2 := by
      have hr1 := aegdm_energy_pos f hadm.lr_pos.le aegdmDefaultParams.momentum
        aegdmDefaultParams.shift h0 1 0
      have hm1 : (traj 1).momentum 0 ≠ 0 := by
        have hgrad : gradient (f 0) θ₀ = (2 : ℝ) • θ₀ := by
          have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
              ((2 : ℝ) • θ₀) θ₀ := by
            rw [hasGradientAt_iff_hasFDerivAt]
            refine (hasStrictFDerivAt_norm_sq θ₀).hasFDerivAt.congr_fderiv ?_
            ext v; simp
          exact hg.gradient
        have hm1_eq : (traj 1).momentum 0 =
            aegdmDefaultParams.momentum * 0 +
              transformedGrad (f 0) aegdmDefaultParams.shift θ₀ 0 := by
          simp [traj, aegdmTraj_succ, aegdmTraj_zero, aegdmStep_momentum]
        rw [hm1_eq, mul_zero, zero_add, transformedGrad_apply, hgrad, hf0]
        norm_num [θ₀]
      exact mul_pos hr1 (sq_pos_of_ne_zero hm1)
    have hstep2 : 0 ≤ (traj 2).energy 0 * ((traj 2).momentum 0) ^ 2 :=
      mul_nonneg (aegdm_energy_pos f hadm.lr_pos.le aegdmDefaultParams.momentum
        aegdmDefaultParams.shift h0 2 0).le (sq_nonneg _)
    rw [coordEnergyMomentumSum_succ, coordEnergyMomentumSum_succ, coordEnergyMomentumSum_zero,
      zero_add]
    linarith
  have hlemA2 := aegdm_energy_momentum_sum_bound f hadm.lr_pos hadm.momentum_nonneg
    hadm.momentum_lt_one aegdmDefaultParams.shift θ₀ 2 0
  have htsum := aegdm_tsum_step_sq_le f hadm.lr_pos hadm.momentum_nonneg
    hadm.momentum_lt_one aegdmDefaultParams.shift h0
  have hbound24 : 2 * aegdmDefaultParams.lr * ((2 : ℕ) : ℝ) /
      (1 - aegdmDefaultParams.momentum) ^ 2 * (f 0 θ₀ + aegdmDefaultParams.shift) = 24 := by
    rw [hf0]
    simp only [aegdmDefaultParams_lr, aegdmDefaultParams_momentum]
    norm_num
  rw [hbound24] at htsum
  exact ⟨hsum_pos, hlemA2, htsum⟩

end Witness

end Papers.arxiv_2203_12191
