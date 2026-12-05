module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Radu Ioan Boț and Dang-Khoa Nguyen, "Fast Krasnosel'skii-Mann algorithm with a convergence rate of
the fixed point iteration of o(1/k)", arXiv:2206.09462 (revised Aug 2023),
https://arxiv.org/abs/2206.09462. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2206_09462.Defs

import PaperLib.Optimization.MonotoneOperator.SpanLowerBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Papers.arxiv_2206_09462.Auxiliary
import Papers.arxiv_2206_09462.Lyapunov

/-!
# Convergence Analysis of the Fast Krasnosel'skiĭ–Mann Algorithm

Sections 2 and 3 of Boț and Nguyen (`arXiv:2206.09462`, revised Aug 2023;
`fastkm20230824.tex`):

- First-order finite-difference formulation (`firstOrderSeq`, `firstOrderSeq_succ_sub`,
  `firstOrderSeq_succ_sub_div`), affine weight sum identity and negative extrapolation weight
  (`fastKM_weights_sum_eq_one`, `fastKM_extrapolation_coeff_neg`), and step-size / Lipschitz
  comparisons (`step_bound_ogda_lt`, `IsAveragedIoc.lipschitzWith_id_sub_sqrt`,
  `two_mul_le_sqrt_div_one_sub`, `not_lipschitzWith_id_sub_remark2`).
- Proposition 3.3 (`fastKM_summable_and_energy_tendsto`): summability of variational inner
  products, squared iterate increments, squared fixed-point residuals, and step-slack
  second-order residual differences, convergence of the discrete Lyapunov energy on the feasible
  window `(lambdaLower α, lambdaUpper α)`, and boundedness of the iterates.
- Theorem 3.4 (`fastKM_tendsto_toWeakSpace`): weak convergence of the iterates to a unique fixed
  point of `T` in a complete real inner product space.
- Theorem 3.5 (`fastKM_rate`, `fastKM_isLittleO_inv_nat`): $o(1 / k)$ convergence rate for both
  the discrete velocity $\|x_k - x_{k-1}\|$ and the fixed-point residual $\|x_{k-1} - T(x_{k-1})\|$.
- Remark 3.6 (`fastKM_eventually_lt_two_mul_div`,
  `exists_nonexpansive_fastKM_lower_bound_and_eventually_lt`,
  `exists_fastKM_residual_ge_at_two_and_isLittleO`): full reconciliation of the $o(1 / k)$
  asymptotic rate with the Park–Ryu finite-horizon $O(1 / K)$ lower bound on affine-span
  iterations for arbitrary $K \ge 2$ and $d \ge K$.

## Main declarations

- `Papers.arxiv_2206_09462.firstOrderSeq`, `firstOrderSeq_def`, `firstOrderSeq_succ_sub`,
  `firstOrderSeq_succ_sub_div`
- `Papers.arxiv_2206_09462.fastKM_weights_sum_eq_one`, `fastKM_extrapolation_coeff_neg`,
  `step_bound_ogda_lt`, `two_mul_le_sqrt_div_one_sub`,
  `IsAveragedIoc.lipschitzWith_id_sub_sqrt`, `not_lipschitzWith_id_sub_remark2`
- `Papers.arxiv_2206_09462.fastKM_summable_and_energy_tendsto`
- `Papers.arxiv_2206_09462.fastKM_tendsto_toWeakSpace`
- `Papers.arxiv_2206_09462.fastKM_rate`, `Papers.arxiv_2206_09462.fastKM_isLittleO_inv_nat`
- `Papers.arxiv_2206_09462.fastKM_eventually_lt_two_mul_div`,
  `Papers.arxiv_2206_09462.exists_nonexpansive_fastKM_lower_bound_and_eventually_lt`,
  `Papers.arxiv_2206_09462.exists_fastKM_residual_ge_at_two_and_isLittleO`

## Source correspondence

- `\label{dis:fd-fo}`, `\label{dis:d-u:pre}`: `firstOrderSeq`, `firstOrderSeq_succ_sub`,
  `firstOrderSeq_succ_sub_div`.
- `\label{remark1}`, `\label{remark9}`: `fastKM_weights_sum_eq_one`,
  `fastKM_extrapolation_coeff_neg`.
- `\label{remark2}`: `step_bound_ogda_lt`, `two_mul_le_sqrt_div_one_sub`,
  `IsAveragedIoc.lipschitzWith_id_sub_sqrt`, `not_lipschitzWith_id_sub_remark2`.
- `\label{prop:sum}`,
  `\label{sum:d(I-T)}`: `fastKM_summable_and_energy_tendsto`.
- `\label{thm:conv}`: `fastKM_tendsto_toWeakSpace`.
- `\label{thm:rate}`: `fastKM_rate`, `fastKM_isLittleO_inv_nat`.
- `\label{remark8}`: `fastKM_eventually_lt_two_mul_div`,
  `exists_nonexpansive_fastKM_lower_bound_and_eventually_lt`,
  `exists_fastKM_residual_ge_at_two_and_isLittleO`.

## Formalization notes

- In `\label{remark2}` (`fastkm20230824.tex:310-314`), the text states that for a
  $\theta$-averaged operator $T$, $\mathrm{Id} - T$ is $L$-Lipschitz with
  $L = \min\{2\theta, \theta / (1 - \theta)\}$, omitting the square root on $\theta / (1 - \theta)$
  when inverting the quantitative contraction bound. `IsAveragedIoc.lipschitzWith_id_sub_sqrt`
  proves the $\sqrt{\theta / (1 - \theta)}$-Lipschitz bound, `two_mul_le_sqrt_div_one_sub` shows
  $2\theta \le \sqrt{\theta / (1 - \theta)}$ on $(0, 1)$, and `not_lipschitzWith_id_sub_remark2`
  exhibits a counterexample on $\mathbb{R}$ ($\theta = 1 / 3$, $T(x) = x / 3$) refuting the
  $\min\{2\theta, \theta / (1 - \theta)\}$-Lipschitz claim.
-/

public section

namespace Papers.arxiv_2206_09462

open Asymptotics Filter Finset MonotoneOperator Real Set Topology
open scoped InnerProductSpace

/-! ### Section 2: First-Order Discretization, Affine Weights, and Lipschitz Bounds -/

section SectionTwo

/-- First-order auxiliary sequence $u_k$ associated with the temporal discretization of the
second-order dynamical system. -/
@[expose] noncomputable def firstOrderSeq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (α s : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  (2 * (α - 1)) • fastKM T α s x₀ x₁ k +
    (2 * (k : ℝ)) • (fastKM T α s x₀ x₁ k - fastKM T α s x₀ x₁ (k - 1)) +
    (2 * s * (k : ℝ)) • (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))

/-- Definitional equation for `firstOrderSeq`. -/
@[simp] theorem firstOrderSeq_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (α s : ℝ) (x₀ x₁ : H) (k : ℕ) :
    firstOrderSeq T α s x₀ x₁ k =
      (2 * (α - 1)) • fastKM T α s x₀ x₁ k +
        (2 * (k : ℝ)) • (fastKM T α s x₀ x₁ k - fastKM T α s x₀ x₁ (k - 1)) +
        (2 * s * (k : ℝ)) • (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1))) := by
  rfl

/-- Finite-difference identity `u_{k+1} - u_k = (2 - α) s (x_k - T x_k)`
for `k ≥ 1` whenever `(k : ℝ) + α ≠ 0`. -/
theorem firstOrderSeq_succ_sub {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (α s : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) (hα : (k : ℝ) + α ≠ 0) :
    firstOrderSeq T α s x₀ x₁ (k + 1) - firstOrderSeq T α s x₀ x₁ k =
      ((2 - α) * s) • (fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  have hrec := fastKM_recurrence_eq T α s x₀ x₁ hk hα
  change (2 * ((k : ℝ) + α)) • (x (k + 1) - x k) =
    (2 * (k : ℝ)) • (x k - x (k - 1)) - (α * s) • (x k - T (x k)) -
      (2 * s * (k : ℝ)) • ((x k - T (x k)) - (x (k - 1) - T (x (k - 1)))) at hrec
  rw [firstOrderSeq_def, firstOrderSeq_def, Nat.add_sub_cancel]
  push_cast
  calc ((2 * (α - 1)) • x (k + 1) + (2 * ((k : ℝ) + 1)) • (x (k + 1) - x k) +
          (2 * s * ((k : ℝ) + 1)) • (x k - T (x k))) -
        ((2 * (α - 1)) • x k + (2 * (k : ℝ)) • (x k - x (k - 1)) +
          (2 * s * (k : ℝ)) • (x (k - 1) - T (x (k - 1))))
      = (2 * ((k : ℝ) + α)) • (x (k + 1) - x k) - (2 * (k : ℝ)) • (x k - x (k - 1)) +
          (2 * s) • (x k - T (x k)) +
          (2 * s * (k : ℝ)) • ((x k - T (x k)) - (x (k - 1) - T (x (k - 1)))) := by
          module
    _ = ((2 - α) * s) • (x k - T (x k)) := by
          rw [hrec]
          module

/-- Forward-difference equation `(u_{k+1} - u_k) / s = (2 - α)(x_k - T x_k)`
for `k ≥ 1`, `s ≠ 0`, and `(k : ℝ) + α ≠ 0`. -/
theorem firstOrderSeq_succ_sub_div {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H → H) (α s : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 1 ≤ k) (hs : s ≠ 0)
    (hα : (k : ℝ) + α ≠ 0) :
    s⁻¹ • (firstOrderSeq T α s x₀ x₁ (k + 1) - firstOrderSeq T α s x₀ x₁ k) =
      (2 - α) • (fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) := by
  rw [firstOrderSeq_succ_sub T α s x₀ x₁ hk hα, smul_smul, mul_comm (2 - α) s, ← mul_assoc,
    inv_mul_cancel₀ hs, one_mul]

/-- The affine combination weights in `fastKM` sum to `1` whenever
`(k : ℝ) + α ≠ 0`. -/
theorem fastKM_weights_sum_eq_one {α s : ℝ} {k : ℕ} (hα : (k : ℝ) + α ≠ 0) :
    ((1 - s * α / (2 * ((k : ℝ) + α))) + (1 - s) * (k : ℝ) / ((k : ℝ) + α)) +
      (-(1 - s) * (k : ℝ) / ((k : ℝ) + α)) +
      (s * α / (2 * ((k : ℝ) + α)) + s * (k : ℝ) / ((k : ℝ) + α)) +
      (-(s * (k : ℝ) / ((k : ℝ) + α))) = 1 := by
  field_simp [hα]
  ring

/-- The extrapolation weight on `T(x_{k-1})` in `fastKM` is strictly negative for `k ≥ 1`,
`s > 0`, and `α > 2`. -/
theorem fastKM_extrapolation_coeff_neg {α s : ℝ} {k : ℕ} (hk : 1 ≤ k) (hs : 0 < s)
    (hα : 2 < α) :
    -(s * (k : ℝ) / ((k : ℝ) + α)) < 0 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < (k : ℝ) + α := by linarith
  exact neg_lt_zero.mpr (div_pos (mul_pos hs hk0) hden)

/-- Comparison of step-size upper bounds: for all `θ > 0`,
`max (1 / (4 * θ)) ((1 - θ) / (2 * θ)) < 1 / θ`. -/
theorem step_bound_ogda_lt {θ : ℝ} (hθ0 : 0 < θ) :
    max (1 / (4 * θ)) ((1 - θ) / (2 * θ)) < 1 / θ := by
  refine max_lt ?_ ?_
  · rw [div_lt_div_iff₀ (by positivity) hθ0]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) hθ0]
    nlinarith

/-- For `θ ∈ (0, 1)`, the cocoercivity Lipschitz modulus `2 * θ` of `Id - T` is always bounded
above by `√(θ / (1 - θ))`. -/
theorem two_mul_le_sqrt_div_one_sub {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 * θ ≤ Real.sqrt (θ / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * θ)]
  refine Real.sqrt_le_sqrt ?_
  rw [le_div_iff₀ h1θ]
  have hsq : 0 ≤ θ * (2 * θ - 1) ^ 2 := mul_nonneg hθ0.le (sq_nonneg _)
  linarith

/-- From the quantitative contraction inequality, for `θ ∈ (0, 1)` and
`IsAveragedIoc θ T`, the displacement `Id - T` is `√(θ / (1 - θ))`-Lipschitz. -/
theorem IsAveragedIoc.lipschitzWith_id_sub_sqrt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {θ : ℝ} {T : H → H} (hT : IsAveragedIoc θ T) (hθ1 : θ < 1) :
    LipschitzWith (Real.toNNReal (Real.sqrt (θ / (1 - θ)))) (fun x ↦ x - T x) := by
  have hθ0 : 0 < θ := hT.1.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  have hnorm := hT.norm_sub_sq_add_div_le x y
  have hle : (1 - θ) / θ * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [sq_nonneg ‖T x - T y‖]
  have hsq : ‖(x - T x) - (y - T y)‖ ^ 2 ≤ (θ / (1 - θ)) * ‖x - y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hθ0.le h1θ.le)
    have hcancel : (θ / (1 - θ)) * ((1 - θ) / θ) = 1 := by
      field_simp [hθ0.ne', h1θ.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hθ0.le h1θ.le),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Counterexample refuting the printed `min (2 * θ) (θ / (1 - θ))`-Lipschitz claim in
`\label{remark2}` (missing square root on `θ / (1 - θ)`): for `θ = 1 / 3` on `ℝ` and
`T(x) = (1 / 3) x`, `T` is `(1 / 3)`-averaged yet `Id - T` (`x ↦ (2 / 3) x`) is not
`min (2 / 3) (1 / 2) = 1 / 2`-Lipschitz. -/
theorem not_lipschitzWith_id_sub_remark2 :
    ∃ (T : ℝ → ℝ) (θ : ℝ), θ ∈ Set.Ioo 0 1 ∧ IsAveraged θ T ∧
      ¬ LipschitzWith (Real.toNNReal (min (2 * θ) (θ / (1 - θ)))) (fun x ↦ x - T x) := by
  refine ⟨fun x ↦ (1 / 3 : ℝ) * x, 1 / 3, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, fun x ↦ -x, lipschitzWith_one_neg_id, fun x ↦ ?_⟩
    simp only [smul_eq_mul]
    ring
  · intro hlip
    have h := hlip.dist_le_mul 1 0
    have hmin : min (2 * (1 / 3 : ℝ)) ((1 / 3 : ℝ) / (1 - 1 / 3)) = 1 / 2 := by norm_num
    rw [hmin, Real.coe_toNNReal _ (by norm_num), dist_eq_norm, dist_eq_norm] at h
    norm_num at h

end SectionTwo

/-! ### Section 3: Helper Energy Identities and Prop 3.3 / Thm 3.4 / Thm 3.5 -/

section ConvergenceHelpers

private noncomputable def pSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) (α s : ℝ) (xStar : H) (x : ℕ → H) (k : ℕ) : ℝ :=
  (1 / 2) * (α - 1) * ‖x k - xStar‖ ^ 2 +
    (k : ℝ) * ⟪x k - xStar, (x k - x (k - 1)) + s • (x (k - 1) - T (x (k - 1)))⟫_ℝ

private noncomputable def qSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) (s : ℝ) (xStar : H) (x : ℕ → H) (k : ℕ) : ℝ :=
  (1 / 2) * ‖x k - xStar‖ ^ 2 +
    s * ∑ i ∈ Finset.range k, ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ

private noncomputable def hSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) (α s : ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 / 2 *
    (‖(2 : ℝ) • (x k - x (k - 1)) +
        ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖ ^ 2 +
      (α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 *
        ‖x (k - 1) - T (x (k - 1))‖ ^ 2)

private lemma discreteEnergy_eq_four_mul_pSeq_add_hSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H → H) {α s lam : ℝ} (hα : 2 < α)
    (xStar : H) (x : ℕ → H) (k : ℕ) :
    discreteEnergy T α s lam xStar x k =
      4 * lam * pSeq T α s xStar x k + hSeq T α s x k := by
  have hα1 : α - 1 ≠ 0 := by linarith
  set a : H := x k - xStar
  set d : H := x k - x (k - 1)
  set r : H := x (k - 1) - T (x (k - 1))
  set c : ℝ := (3 * α - 2) / (2 * (α - 1)) * s
  set v : H := (2 : ℝ) • d + c • r
  have hv_k : (k : ℝ) • v = (2 * (k : ℝ)) • d + (c * (k : ℝ)) • r := by
    dsimp only [v]
    module
  have hu : energyVec T α s lam xStar x k = (2 * lam) • a + (k : ℝ) • v := by
    rw [energyVec_def, hv_k]
    dsimp only [a, d, r, c]
    module
  have hnorm_u : ‖energyVec T α s lam xStar x k‖ ^ 2 =
      4 * lam ^ 2 * ‖a‖ ^ 2 + 4 * lam * (k : ℝ) * ⟪a, v⟫_ℝ + (k : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    rw [hu, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hav : ⟪a, v⟫_ℝ = 2 * ⟪a, d⟫_ℝ + c * ⟪a, r⟫_ℝ := by
    dsimp only [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hadsr : ⟪a, d + s • r⟫_ℝ = ⟪a, d⟫_ℝ + s * ⟪a, r⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
  rw [discreteEnergy_def, pSeq, hSeq]
  change (1 / 2) * ‖energyVec T α s lam xStar x k‖ ^ 2 + 2 * lam * (α - 1 - lam) * ‖a‖ ^ 2 +
      (α - 2) / (α - 1) * lam * s * (k : ℝ) * ⟪a, r⟫_ℝ +
      (α - 2) * (3 * α - 2) / (8 * (α - 1) ^ 2) * s ^ 2 * (k : ℝ) ^ 2 * ‖r‖ ^ 2 =
    4 * lam * ((1 / 2) * (α - 1) * ‖a‖ ^ 2 + (k : ℝ) * ⟪a, d + s • r⟫_ℝ) +
      (k : ℝ) ^ 2 / 2 * (‖v‖ ^ 2 + (α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 * ‖r‖ ^ 2)
  rw [hnorm_u, hav, hadsr]
  dsimp only [c]
  field_simp [hα1]
  ring

private lemma qSeq_ode_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H → H) (α s : ℝ) (xStar : H) (x : ℕ → H) (k : ℕ) :
    (α - 1) * qSeq T s xStar x (k + 1) +
        ((k + 1 : ℕ) : ℝ) * (qSeq T s xStar x (k + 1) - qSeq T s xStar x k) =
      pSeq T α s xStar x (k + 1) +
        (α - 1) * s * ∑ i ∈ Finset.range (k + 1), ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ -
        ((k + 1 : ℕ) : ℝ) / 2 * ‖x (k + 1) - x k‖ ^ 2 := by
  have hnorm_diff :
      (1 / 2) * ‖x (k + 1) - xStar‖ ^ 2 - (1 / 2) * ‖x k - xStar‖ ^ 2 =
        ⟪x (k + 1) - xStar, x (k + 1) - x k⟫_ℝ - (1 / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    have hxk : x k - xStar = (x (k + 1) - xStar) - (x (k + 1) - x k) := by abel
    rw [hxk, norm_sub_sq_real (x (k + 1) - xStar) (x (k + 1) - x k)]
    ring
  have hq_diff :
      qSeq T s xStar x (k + 1) - qSeq T s xStar x k =
        ⟪x (k + 1) - xStar, x (k + 1) - x k⟫_ℝ - (1 / 2) * ‖x (k + 1) - x k‖ ^ 2 +
          s * ⟪x (k + 1) - xStar, x k - T (x k)⟫_ℝ := by
    rw [qSeq, qSeq, Finset.sum_range_succ]
    linarith [hnorm_diff]
  have hinner :
      ⟪x (k + 1) - xStar, (x (k + 1) - x k) + s • (x k - T (x k))⟫_ℝ =
        ⟪x (k + 1) - xStar, x (k + 1) - x k⟫_ℝ + s * ⟪x (k + 1) - xStar, x k - T (x k)⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right]
  rw [hq_diff, qSeq, pSeq, Nat.add_sub_cancel, hinner]
  push_cast
  ring

private lemma summable_of_nonneg_add_le {b₁ b₂ b₃ b₄ b : ℕ → ℝ} {k₀ : ℕ}
    (hb₁ : ∀ k ≥ k₀, 0 ≤ b₁ k) (hb₂ : ∀ k ≥ k₀, 0 ≤ b₂ k)
    (hb₃ : ∀ k ≥ k₀, 0 ≤ b₃ k) (hb₄ : ∀ k ≥ k₀, 0 ≤ b₄ k)
    (hle : ∀ k ≥ k₀, b₁ k + b₂ k + b₃ k + b₄ k ≤ b k) (hb : Summable b) :
    Summable b₁ ∧ Summable b₂ ∧ Summable b₃ ∧ Summable b₄ := by
  have hle₁ : ∀ k ≥ k₀, b₁ k ≤ b k := fun k hk ↦ by
    linarith [hb₂ k hk, hb₃ k hk, hb₄ k hk, hle k hk]
  have hle₂ : ∀ k ≥ k₀, b₂ k ≤ b k := fun k hk ↦ by
    linarith [hb₁ k hk, hb₃ k hk, hb₄ k hk, hle k hk]
  have hle₃ : ∀ k ≥ k₀, b₃ k ≤ b k := fun k hk ↦ by
    linarith [hb₁ k hk, hb₂ k hk, hb₄ k hk, hle k hk]
  have hle₄ : ∀ k ≥ k₀, b₄ k ≤ b k := fun k hk ↦ by
    linarith [hb₁ k hk, hb₂ k hk, hb₃ k hk, hle k hk]
  have hsub (f : ℕ → ℝ) (hf0 : ∀ k ≥ k₀, 0 ≤ f k) (hfle : ∀ k ≥ k₀, f k ≤ b k) : Summable f := by
    rw [← summable_nat_add_iff k₀] at hb ⊢
    exact Summable.of_nonneg_of_le (fun k ↦ hf0 _ (Nat.le_add_left k₀ k))
      (fun k ↦ hfle _ (Nat.le_add_left k₀ k)) hb
  exact ⟨hsub b₁ hb₁ hle₁, hsub b₂ hb₂ hle₂, hsub b₃ hb₃ hle₃, hsub b₄ hb₄ hle₄⟩

private lemma summable_tail_convergent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} {θ α s : ℝ} (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ) (x₀ x₁ : H) {xStar : H}
    (hxStar : xStar ∈ Function.fixedPoints T) {lam : ℝ}
    (hlo : lambdaLower α < lam) (hhi : lam < lambdaUpper α) :
    Summable (fun k : ℕ ↦ ⟪fastKM T α s x₀ x₁ k - xStar,
        fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) * ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) * ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (1 / θ - s) * (k : ℝ) ^ 2 *
        ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
          (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2) ∧
      ∃ l : ℝ, Tendsto (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁)) atTop (𝓝 l) := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  have hlam0 : 0 < lam := (lambdaLower_pos hα).trans hlo
  have hlam34 : lam ≤ 3 * α / 4 - 1 / 2 := hhi.le.trans (lambdaUpper_le_three_fourth α)
  have hlam_sub : lam < α - 1 := hhi.trans (lambdaUpper_lt_sub_one hα)
  have hw1_neg : omega1 α lam < 0 := omega1_neg_of_lt hlam_sub
  have hw4_neg : omega4 α < 0 := omega4_neg hα
  have hfrac_lt : (5 * α - 2) / (2 * (3 * α - 2)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hc₀_nonneg : 0 ≤ Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) := Real.sqrt_nonneg _
  have hc₀_lt : Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2))) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith)) hfrac_lt
  set c₀ : ℝ := Real.sqrt ((5 * α - 2) / (2 * (3 * α - 2)))
  obtain ⟨k₀, hk₀, htrunc⟩ := exists_nat_truncQuad_nonpos (H := H) hα hlo hhi
  let b₁ : ℕ → ℝ := fun k ↦
    2 * (α - 2) * lam * s * ⟪x k - xStar, x k - T (x k)⟫_ℝ
  let b₂ : ℕ → ℝ := fun k ↦
    (1 - c₀) * (-omega1 α lam) * (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2
  let b₃ : ℕ → ℝ := fun k ↦
    (1 - c₀) * (-omega4 α) * s ^ 2 * (k : ℝ) * ‖x k - T (x k)‖ ^ 2
  let b₄ : ℕ → ℝ := fun k ↦
    (α - 2) / (2 * (α - 1)) * (1 / θ - s) * s * (k : ℝ) ^ 2 *
      ‖(x k - T (x k)) - (x (k - 1) - T (x (k - 1)))‖ ^ 2
  let b : ℕ → ℝ := fun k ↦ b₁ k + b₂ k + b₃ k + b₄ k
  have hb₁_nn : ∀ k, 0 ≤ b₁ k := fun k ↦
    mul_nonneg (by positivity) (hT.inner_sub_fixedPt_nonneg (x k) hxStar)
  have hb₂_nn : ∀ k, 0 ≤ b₂ k := fun k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₀_lt.le) (by linarith))
      (Nat.cast_nonneg k)) (sq_nonneg _)
  have hb₃_nn : ∀ k, 0 ≤ b₃ k := fun k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc₀_lt.le) (by linarith))
      (sq_nonneg s)) (Nat.cast_nonneg k)) (sq_nonneg _)
  have hb₄_nn : ∀ k, 0 ≤ b₄ k := fun k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
      (sub_nonneg.mpr hs1)) hs0.le) (sq_nonneg _)) (sq_nonneg _)
  have hb_nn : ∀ k ≥ k₀, 0 ≤ b k := fun k _ ↦ by
    dsimp only [b]
    linarith [hb₁_nn k, hb₂_nn k, hb₃_nn k, hb₄_nn k]
  have ha_nn : ∀ k ≥ k₀, (0 : ℝ) ≤ discreteEnergy T α s lam xStar x k := fun k _ ↦
    discreteEnergy_nonneg T hα hlam0.le hlam34 xStar x k
  have hrec : ∀ k ≥ k₀,
      discreteEnergy T α s lam xStar x (k + 1) ≤
        discreteEnergy T α s lam xStar x k - b k + (0 : ℕ → ℝ) k := fun k hk ↦ by
    have hk1 : 1 ≤ k := le_trans hk₀ hk
    have hdesc := discreteEnergy_sub_le hT.isCocoercive_id_sub hα hs0.le hlam_sub.le x₀ x₁ xStar hk1
    have hR := htrunc T x s k hk
    rw [truncQuad_def] at hR
    have hcross : s * (omega2 α lam * (k : ℝ) + omega3 α lam) * ⟪x (k + 1) - x k, x k - T (x k)⟫_ℝ ≤
        -(c₀ * omega1 α lam * (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
          c₀ * omega4 α * s ^ 2 * (k : ℝ) * ‖x k - T (x k)‖ ^ 2) := by
      dsimp only [c₀]
      linarith
    have hb_eq : -b k =
        2 * (2 - α) * lam * s * ⟪x k - xStar, x k - T (x k)⟫_ℝ +
          (1 - c₀) * omega1 α lam * (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2 +
          (1 - c₀) * omega4 α * s ^ 2 * (k : ℝ) * ‖x k - T (x k)‖ ^ 2 +
          (α - 2) / (2 * (α - 1)) * (s - 1 / θ) * s * (k : ℝ) ^ 2 *
            ‖(x k - T (x k)) - (x (k - 1) - T (x (k - 1)))‖ ^ 2 := by
      dsimp only [b, b₁, b₂, b₃, b₄]
      ring
    simp only [Pi.zero_apply, add_zero]
    linarith
  obtain ⟨hb_sum, l, hlim⟩ := quasiFejer_of_bddBelow ⟨0, ha_nn⟩ hb_nn (fun _ _ ↦ le_rfl)
    summable_zero hrec
  obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := summable_of_nonneg_add_le (k₀ := 0)
    (fun k _ ↦ hb₁_nn k) (fun k _ ↦ hb₂_nn k) (fun k _ ↦ hb₃_nn k) (fun k _ ↦ hb₄_nn k)
    (fun k _ ↦ le_rfl) hb_sum
  have hc1_ne : (2 * (α - 2) * lam * s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by linarith)) hlam0.ne') hs0.ne'
  have hc2_ne : ((1 - c₀) * (-omega1 α lam)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hc₀_lt.ne') (neg_ne_zero.mpr hw1_neg.ne)
  have hc3_ne : ((1 - c₀) * (-omega4 α) * s ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hc₀_lt.ne') (neg_ne_zero.mpr hw4_neg.ne))
      (pow_ne_zero 2 hs0.ne')
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hc4_ne : ((α - 2) / (2 * (α - 1)) * s) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by linarith) (by linarith)) hs0.ne'
  refine ⟨?_, ?_, ?_, ?_, l, hlim⟩
  · simpa only [b₁, inv_mul_cancel_left₀ hc1_ne] using hs₁.mul_left (2 * (α - 2) * lam * s)⁻¹
  · simpa only [b₂, ← mul_assoc, inv_mul_cancel₀ hc2_ne, one_mul] using
      hs₂.mul_left ((1 - c₀) * (-omega1 α lam))⁻¹
  · refine (hs₃.mul_left ((1 - c₀) * (-omega4 α) * s ^ 2)⁻¹).congr fun k ↦ ?_
    dsimp only [b₃]
    field_simp [hc3_ne, hw4_neg.ne]
  · have hsum4 := hs₄.mul_left ((α - 2) / (2 * (α - 1)) * s)⁻¹
    refine hsum4.congr fun k ↦ ?_
    dsimp only [b₄]
    field_simp [hc4_ne, hα1_ne]

end ConvergenceHelpers

/-! ### Section 3: Main Convergence and Rate Theorems -/

section MainTheorems

/-- For a `θ`-averaged operator `T` (`IsAveragedIoc θ T`) on a real inner product space `H`,
`α > 2`, `0 < s ≤ 1 / θ`, and a fixed point `xStar ∈ Function.fixedPoints T`, the four energy
dissipation series are summable, `discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁)` converges
for every `lam ∈ Set.Ioo (lambdaLower α) (lambdaUpper α)`, and the `fastKM` sequence is bounded. -/
theorem fastKM_summable_and_energy_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} {θ α s : ℝ}
    (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ)
    (x₀ x₁ : H) {xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) :
    Summable (fun k : ℕ ↦ ⟪fastKM T α s x₀ x₁ k - xStar,
        fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)⟫_ℝ) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) * ‖fastKM T α s x₀ x₁ (k + 1) - fastKM T α s x₀ x₁ k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) * ‖fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (1 / θ - s) * (k : ℝ) ^ 2 *
        ‖(fastKM T α s x₀ x₁ k - T (fastKM T α s x₀ x₁ k)) -
          (fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1)))‖ ^ 2) ∧
      (∀ lam ∈ Set.Ioo (lambdaLower α) (lambdaUpper α),
        ∃ l : ℝ, Tendsto (discreteEnergy T α s lam xStar (fastKM T α s x₀ x₁)) atTop (𝓝 l)) ∧
      Bornology.IsBounded (Set.range (fastKM T α s x₀ x₁)) := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  let lam₀ : ℝ := (lambdaLower α + lambdaUpper α) / 2
  have hlt : lambdaLower α < lambdaUpper α := lambdaLower_lt_lambdaUpper hα
  have hlo₀ : lambdaLower α < lam₀ := by dsimp only [lam₀]; linarith
  have hhi₀ : lam₀ < lambdaUpper α := by dsimp only [lam₀]; linarith
  obtain ⟨hs1', hs2', hs3', hs4', l₀, hlim₀⟩ :=
    summable_tail_convergent hT hα hs0 hs1 x₀ x₁ hxStar hlo₀ hhi₀
  have henergy : ∀ lam ∈ Set.Ioo (lambdaLower α) (lambdaUpper α),
      ∃ l : ℝ, Tendsto (discreteEnergy T α s lam xStar x) atTop (𝓝 l) := fun lam ⟨hlo, hhi⟩ ↦
    (summable_tail_convergent hT hα hs0 hs1 x₀ x₁ hxStar hlo hhi).2.2.2.2
  have hbdd : Bornology.IsBounded (Set.range x) := by
    obtain ⟨M, hM⟩ := hlim₀.bddAbove_range
    have hlam₀_pos : 0 < lam₀ := (lambdaLower_pos hα).trans hlo₀
    have hlam₀_34 : lam₀ < 3 * α / 4 - 1 / 2 :=
      hhi₀.trans_le (lambdaUpper_le_three_fourth α)
    have hc_pos : 0 < 2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2)) := by
      have h3α : 0 < 3 * α - 2 := by linarith
      have hfrac : 4 * lam₀ / (3 * α - 2) < 1 := (div_lt_one h3α).mpr (by linarith)
      exact mul_pos (mul_pos (by positivity) (by linarith)) (sub_pos.mpr hfrac)
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (max 0 M / (2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2)))) + ‖xStar‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hlb := mul_norm_sub_sq_le_discreteEnergy T (s := s) (lam := lam₀) hα xStar x k
    have hk_le : ‖x k - xStar‖ ^ 2 ≤
        max 0 M / (2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2))) := by
      rw [le_div_iff₀ hc_pos]
      calc ‖x k - xStar‖ ^ 2 * (2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2)))
          = 2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2)) * ‖x k - xStar‖ ^ 2 := by ring
        _ ≤ discreteEnergy T α s lam₀ xStar x k := hlb
        _ ≤ M := hM (mem_range_self k)
        _ ≤ max 0 M := le_max_right 0 M
    have hnorm_sub : ‖x k - xStar‖ ≤
        Real.sqrt (max 0 M / (2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2)))) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hk_le
    calc ‖x k‖ = ‖(x k - xStar) + xStar‖ := by abel_nf
      _ ≤ ‖x k - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt (max 0 M / (2 * lam₀ * (α - 1) * (1 - 4 * lam₀ / (3 * α - 2)))) + ‖xStar‖ :=
          add_le_add_left hnorm_sub _
  exact ⟨hs1', hs2', hs3', hs4', henergy, hbdd⟩

private lemma tendsto_pSeq_of_fixedPt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} {θ α s : ℝ} (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ) (x₀ x₁ : H) {xStar : H}
    (hxStar : xStar ∈ Function.fixedPoints T) :
    ∃ l : ℝ, Tendsto (pSeq T α s xStar (fastKM T α s x₀ x₁)) atTop (𝓝 l) := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  have hlt : lambdaLower α < lambdaUpper α := lambdaLower_lt_lambdaUpper hα
  let lam₁ : ℝ := (2 * lambdaLower α + lambdaUpper α) / 3
  let lam₂ : ℝ := (lambdaLower α + 2 * lambdaUpper α) / 3
  have hlam₁ : lam₁ ∈ Set.Ioo (lambdaLower α) (lambdaUpper α) :=
    ⟨by dsimp only [lam₁]; linarith, by dsimp only [lam₁]; linarith⟩
  have hlam₂ : lam₂ ∈ Set.Ioo (lambdaLower α) (lambdaUpper α) :=
    ⟨by dsimp only [lam₂]; linarith, by dsimp only [lam₂]; linarith⟩
  have henergy := (fastKM_summable_and_energy_tendsto hT hα hs0 hs1 x₀ x₁ hxStar).2.2.2.2.1
  obtain ⟨l₁, hl₁⟩ := henergy lam₁ hlam₁
  obtain ⟨l₂, hl₂⟩ := henergy lam₂ hlam₂
  have hdiff_ne : 4 * (lam₂ - lam₁) ≠ 0 := by
    dsimp only [lam₁, lam₂]
    linarith
  have hp_eq : pSeq T α s xStar x = fun k ↦
      (4 * (lam₂ - lam₁))⁻¹ *
        (discreteEnergy T α s lam₂ xStar x k - discreteEnergy T α s lam₁ xStar x k) := by
    funext k
    rw [discreteEnergy_eq_four_mul_pSeq_add_hSeq T hα xStar x k,
      discreteEnergy_eq_four_mul_pSeq_add_hSeq T hα xStar x k]
    have hsub :
        (4 * lam₂ * pSeq T α s xStar x k + hSeq T α s x k) -
          (4 * lam₁ * pSeq T α s xStar x k + hSeq T α s x k) =
          (4 * (lam₂ - lam₁)) * pSeq T α s xStar x k := by
      ring
    rw [hsub, inv_mul_cancel_left₀ hdiff_ne]
  rw [hp_eq]
  exact ⟨(4 * (lam₂ - lam₁))⁻¹ * (l₂ - l₁), (hl₂.sub hl₁).const_mul (4 * (lam₂ - lam₁))⁻¹⟩

/-- For a `θ`-averaged operator `T` (`IsAveragedIoc θ T`) on a complete real inner product space
`H` with `(Function.fixedPoints T).Nonempty`, `α > 2`, and `0 < s ≤ 1 / θ`, the `fastKM` sequence
converges weakly (`toWeakSpace ℝ H`) to a unique fixed point of `T`. -/
theorem fastKM_tendsto_toWeakSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H → H} {θ α s : ℝ}
    (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ x₁ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (fastKM T α s x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  obtain ⟨y₀, hy₀⟩ := hfix
  obtain ⟨_, hs_dx, hs_r, _⟩ :=
    fastKM_summable_and_energy_tendsto hT hα hs0 hs1 x₀ x₁ hy₀
  have hdx_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
    hs_dx.tendsto_atTop_zero
  have hr_sq_zero : Tendsto (fun k : ℕ ↦ ‖x k - T (x k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hs_r.tendsto_atTop_zero
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact le_mul_of_one_le_left (sq_nonneg _) hk1
  have hr_norm_zero : Tendsto (fun k : ℕ ↦ ‖x k - T (x k)‖) atTop (𝓝 0) := by
    have hsqrt := hr_sq_zero.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hlim_dist : ∀ xStar ∈ Function.fixedPoints T,
      ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l) := by
    intro xStar hxStar
    have hs_vi := (fastKM_summable_and_energy_tendsto hT hα hs0 hs1 x₀ x₁ hxStar).1
    have hsum_cross : Summable (fun i : ℕ ↦ ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ) := by
      have hnorm_sum : Summable (fun i : ℕ ↦
          1 / 2 * ((i : ℝ) * ‖x (i + 1) - x i‖ ^ 2) +
            1 / 2 * ((i : ℝ) * ‖x i - T (x i)‖ ^ 2) +
            ⟪x i - xStar, x i - T (x i)⟫_ℝ) :=
        ((hs_dx.mul_left (1 / 2)).add (hs_r.mul_left (1 / 2))).add hs_vi
      rw [← summable_nat_add_iff 1] at hnorm_sum ⊢
      refine Summable.of_norm_bounded hnorm_sum fun i ↦ ?_
      have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 i
      have hsplit : ⟪x ((i + 1) + 1) - xStar, x (i + 1) - T (x (i + 1))⟫_ℝ =
          ⟪x ((i + 1) + 1) - x (i + 1), x (i + 1) - T (x (i + 1))⟫_ℝ +
            ⟪x (i + 1) - xStar, x (i + 1) - T (x (i + 1))⟫_ℝ := by
        rw [← inner_add_left]
        congr 1
        abel
      have hcs : |⟪x ((i + 1) + 1) - x (i + 1), x (i + 1) - T (x (i + 1))⟫_ℝ| ≤
          1 / 2 * (((i + 1 : ℕ) : ℝ) * ‖x ((i + 1) + 1) - x (i + 1)‖ ^ 2) +
            1 / 2 * (((i + 1 : ℕ) : ℝ) * ‖x (i + 1) - T (x (i + 1))‖ ^ 2) := by
        calc |⟪x ((i + 1) + 1) - x (i + 1), x (i + 1) - T (x (i + 1))⟫_ℝ|
            ≤ ‖x ((i + 1) + 1) - x (i + 1)‖ * ‖x (i + 1) - T (x (i + 1))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 1 / 2 * ‖x ((i + 1) + 1) - x (i + 1)‖ ^ 2 +
                1 / 2 * ‖x (i + 1) - T (x (i + 1))‖ ^ 2 := by
              linarith [sq_nonneg (‖x ((i + 1) + 1) - x (i + 1)‖ - ‖x (i + 1) - T (x (i + 1))‖)]
          _ ≤ 1 / 2 * (((i + 1 : ℕ) : ℝ) * ‖x ((i + 1) + 1) - x (i + 1)‖ ^ 2) +
                1 / 2 * (((i + 1 : ℕ) : ℝ) * ‖x (i + 1) - T (x (i + 1))‖ ^ 2) := by
              nlinarith [sq_nonneg ‖x ((i + 1) + 1) - x (i + 1)‖,
                sq_nonneg ‖x (i + 1) - T (x (i + 1))‖]
      have hvi_nn : 0 ≤ ⟪x (i + 1) - xStar, x (i + 1) - T (x (i + 1))⟫_ℝ :=
        hT.inner_sub_fixedPt_nonneg (x (i + 1)) hxStar
      rw [Real.norm_eq_abs, hsplit]
      calc |⟪x ((i + 1) + 1) - x (i + 1), x (i + 1) - T (x (i + 1))⟫_ℝ +
              ⟪x (i + 1) - xStar, x (i + 1) - T (x (i + 1))⟫_ℝ|
          ≤ |⟪x ((i + 1) + 1) - x (i + 1), x (i + 1) - T (x (i + 1))⟫_ℝ| +
              |⟪x (i + 1) - xStar, x (i + 1) - T (x (i + 1))⟫_ℝ| := abs_add_le _ _
        _ = |⟪x ((i + 1) + 1) - x (i + 1), x (i + 1) - T (x (i + 1))⟫_ℝ| +
              ⟪x (i + 1) - xStar, x (i + 1) - T (x (i + 1))⟫_ℝ := by
            rw [abs_of_nonneg hvi_nn]
        _ ≤ _ := add_le_add_left hcs _
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range k,
        ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ) atTop
        (𝓝 (∑' i : ℕ, ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ)) :=
      hsum_cross.hasSum.tendsto_sum_nat
    obtain ⟨lp, hlp⟩ := tendsto_pSeq_of_fixedPt hT hα hs0 hs1 x₀ x₁ hxStar
    have hsucc_dx : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / 2 * ‖x (k + 1) - x k‖ ^ 2)
        atTop (𝓝 0) := by
      have hev : ∀ᶠ k : ℕ in atTop,
          ((k + 1 : ℕ) : ℝ) / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
            (k : ℝ) * ‖x (k + 1) - x k‖ ^ 2 := by
        refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hcoeff : ((k + 1 : ℕ) : ℝ) / 2 ≤ (k : ℝ) := by push_cast; linarith
        exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hev hdx_zero
    have hcomb_lim : Tendsto (fun k : ℕ ↦
        (α - 1) * qSeq T s xStar x (k + 1) +
          ((k + 1 : ℕ) : ℝ) * (qSeq T s xStar x (k + 1) - qSeq T s xStar x k))
        atTop
        (𝓝 (lp + (α - 1) * s * ∑' i : ℕ, ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ - 0)) := by
      have hcongr := (((tendsto_add_atTop_iff_nat 1).mpr hlp).add
        (((tendsto_add_atTop_iff_nat 1).mpr hsum_lim).const_mul ((α - 1) * s))).sub hsucc_dx
      refine hcongr.congr fun k ↦ ?_
      exact (qSeq_ode_eq T α s xStar x k).symm
    have hα1_pos : 0 < α - 1 := by linarith
    have hq_ode : Tendsto (fun k : ℕ ↦
        qSeq T s xStar x (k + 1) +
          (((k + 1 : ℕ) : ℝ) / (α - 1)) • (qSeq T s xStar x (k + 1) - qSeq T s xStar x k))
        atTop
        (𝓝 ((α - 1)⁻¹ *
          (lp + (α - 1) * s * ∑' i : ℕ, ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ - 0))) := by
      have hscaled := hcomb_lim.const_mul (α - 1)⁻¹
      refine hscaled.congr fun k ↦ ?_
      rw [smul_eq_mul]
      field_simp [hα1_pos.ne']
    have hq_lim := tendsto_of_tendsto_add_succ_div_smul_sub (by linarith : 1 ≤ α - 1) hq_ode
    have hnorm_sq_lim : Tendsto (fun k : ℕ ↦ ‖x k - xStar‖ ^ 2) atTop
        (𝓝 (2 * ((α - 1)⁻¹ *
          (lp + (α - 1) * s * ∑' i : ℕ, ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ - 0) -
          s * ∑' i : ℕ, ⟪x (i + 1) - xStar, x i - T (x i)⟫_ℝ))) := by
      have hsub := (hq_lim.sub (hsum_lim.const_mul s)).const_mul 2
      refine hsub.congr fun k ↦ ?_
      dsimp only [qSeq]
      ring
    have hsqrt := hnorm_sq_lim.sqrt
    exact ⟨_, by simpa only [Real.sqrt_sq (norm_nonneg _)] using hsqrt⟩
  have hcluster : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ Function.fixedPoints T := by
    intro φ hφ z hz_weak
    have hr_sub : Tendsto (fun n ↦ x (φ n) - T (x (φ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hr_norm_zero.comp hφ.tendsto_atTop)
    exact hT.isWeaklyDemiclosedAtZero (fun n ↦ x (φ n)) z hz_weak hr_sub
  exact opial_weak_convergence ⟨y₀, hy₀⟩ hlim_dist hcluster

/-- For a `θ`-averaged operator `T` (`IsAveragedIoc θ T`) on a real inner product space `H` with
`(Function.fixedPoints T).Nonempty`, `α > 2`, and `0 < s ≤ 1 / θ`, both
`(k : ℝ) * ‖fastKM T α s x₀ x₁ k - fastKM T α s x₀ x₁ (k - 1)‖` and
`(k : ℝ) * ‖fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1))‖` converge to `0` as
`k → ∞`. -/
theorem fastKM_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} {θ α s : ℝ} (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ x₁ : H) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖fastKM T α s x₀ x₁ k - fastKM T α s x₀ x₁ (k - 1)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) *
        ‖fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1))‖) atTop (𝓝 0) := by
  set x : ℕ → H := fastKM T α s x₀ x₁
  obtain ⟨xStar, hxStar⟩ := hfix
  let lam : ℝ := (lambdaLower α + lambdaUpper α) / 2
  have hlt : lambdaLower α < lambdaUpper α := lambdaLower_lt_lambdaUpper hα
  have hlam : lam ∈ Set.Ioo (lambdaLower α) (lambdaUpper α) :=
    ⟨by dsimp only [lam]; linarith, by dsimp only [lam]; linarith⟩
  obtain ⟨_, hs_dx, hs_r, _, henergy, _⟩ :=
    fastKM_summable_and_energy_tendsto hT hα hs0 hs1 x₀ x₁ hxStar
  obtain ⟨lE, hlE⟩ := henergy lam hlam
  obtain ⟨lp, hlp⟩ := tendsto_pSeq_of_fixedPt hT hα hs0 hs1 x₀ x₁ hxStar
  have hh_lim : Tendsto (hSeq T α s x) atTop (𝓝 (lE - 4 * lam * lp)) := by
    have hcongr : hSeq T α s x = fun k ↦
        discreteEnergy T α s lam xStar x k - 4 * lam * pSeq T α s xStar x k := by
      funext k
      linarith [discreteEnergy_eq_four_mul_pSeq_add_hSeq T (s := s) (lam := lam) hα xStar x k]
    rw [hcongr]
    exact hlE.sub (hlp.const_mul (4 * lam))
  have hα2_pos : 0 < α - 2 := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have h3α_pos : 0 < 3 * α - 2 := by linarith
  have hh_nn : ∀ k ≥ 1, 0 ≤ hSeq T α s x k := fun k _ ↦ by
    dsimp only [hSeq]
    exact mul_nonneg (by positivity)
      (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα2_pos.le h3α_pos.le) (by positivity))
          (sq_nonneg s)) (sq_nonneg _)))
  have hh_sum : Summable (fun k : ℕ ↦ hSeq T α s x k / (k : ℝ)) := by
    let c_r : ℝ := (3 * α - 2) * (7 * α - 6) / (8 * (α - 1) ^ 2) * s ^ 2
    have hc_r_nn : 0 ≤ c_r := by
      dsimp only [c_r]
      exact mul_nonneg (div_nonneg (mul_nonneg h3α_pos.le (by linarith)) (by positivity))
        (sq_nonneg s)
    have hshift_dx : Summable (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]
      simpa only [Nat.add_sub_cancel] using hs_dx
    have hshift_r : Summable (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) * ‖x (k - 1) - T (x (k - 1))‖ ^ 2) := by
      rw [← summable_nat_add_iff 1]
      simpa only [Nat.add_sub_cancel] using hs_r
    have hdom : Summable (fun k : ℕ ↦
        8 * (((k - 1 : ℕ) : ℝ) * ‖x k - x (k - 1)‖ ^ 2) +
          (2 * c_r) * (((k - 1 : ℕ) : ℝ) * ‖x (k - 1) - T (x (k - 1))‖ ^ 2)) :=
      (hshift_dx.mul_left 8).add (hshift_r.mul_left (2 * c_r))
    rw [← summable_nat_add_iff 2] at hdom ⊢
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hh_nn _ (by omega)) (by positivity))
      (fun k ↦ ?_) hdom
    set m : ℕ := k + 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
      dsimp only [m]
      have hm1 : k + 2 - 1 = k + 1 := by omega
      rw [hm1]
      push_cast
      linarith
    have hvec_bound :
        ‖(2 : ℝ) • (x m - x (m - 1)) +
            ((3 * α - 2) / (2 * (α - 1)) * s) • (x (m - 1) - T (x (m - 1)))‖ ^ 2 ≤
          8 * ‖x m - x (m - 1)‖ ^ 2 +
            2 * ((3 * α - 2) / (2 * (α - 1)) * s) ^ 2 * ‖x (m - 1) - T (x (m - 1))‖ ^ 2 := by
      set u : H := (2 : ℝ) • (x m - x (m - 1))
      set v : H := ((3 * α - 2) / (2 * (α - 1)) * s) • (x (m - 1) - T (x (m - 1)))
      have hpar : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
        have h := norm_add_sq_real u v
        have h' := norm_sub_sq_real u v
        linarith [sq_nonneg ‖u - v‖]
      have hu_sq : ‖u‖ ^ 2 = 4 * ‖x m - x (m - 1)‖ ^ 2 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_ofNat, mul_pow]
        ring
      have hv_sq : ‖v‖ ^ 2 = ((3 * α - 2) / (2 * (α - 1)) * s) ^ 2 *
          ‖x (m - 1) - T (x (m - 1))‖ ^ 2 := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
    have hcoeff_r :
        ((3 * α - 2) / (2 * (α - 1)) * s) ^ 2 +
          (α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 / 2 = c_r := by
      dsimp only [c_r]
      field_simp [hα1_pos.ne']
      ring
    have hdiv_le : hSeq T α s x m / (m : ℝ) ≤
        4 * (m : ℝ) * ‖x m - x (m - 1)‖ ^ 2 +
          c_r * (m : ℝ) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2 := by
      rw [hSeq, div_le_iff₀ hm_pos]
      calc (m : ℝ) ^ 2 / 2 *
            (‖(2 : ℝ) • (x m - x (m - 1)) +
                ((3 * α - 2) / (2 * (α - 1)) * s) • (x (m - 1) - T (x (m - 1)))‖ ^ 2 +
              (α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 *
                ‖x (m - 1) - T (x (m - 1))‖ ^ 2)
          ≤ (m : ℝ) ^ 2 / 2 *
              (8 * ‖x m - x (m - 1)‖ ^ 2 +
                2 * ((3 * α - 2) / (2 * (α - 1)) * s) ^ 2 * ‖x (m - 1) - T (x (m - 1))‖ ^ 2 +
                (α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 *
                  ‖x (m - 1) - T (x (m - 1))‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left (add_le_add_left hvec_bound _) (by positivity)
        _ = (4 * (m : ℝ) * ‖x m - x (m - 1)‖ ^ 2 +
              c_r * (m : ℝ) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2) * (m : ℝ) := by
              rw [← hcoeff_r]
              ring
    have hm_dx : 4 * (m : ℝ) * ‖x m - x (m - 1)‖ ^ 2 ≤
        8 * (((m - 1 : ℕ) : ℝ) * ‖x m - x (m - 1)‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x m - x (m - 1)‖]
    have hm_r : c_r * (m : ℝ) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2 ≤
        (2 * c_r) * (((m - 1 : ℕ) : ℝ) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2) := by
      have hmul : c_r * (m : ℝ) ≤ (2 * c_r) * ((m - 1 : ℕ) : ℝ) := by nlinarith
      calc c_r * (m : ℝ) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2
          ≤ ((2 * c_r) * ((m - 1 : ℕ) : ℝ)) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = (2 * c_r) * (((m - 1 : ℕ) : ℝ) * ‖x (m - 1) - T (x (m - 1))‖ ^ 2) := by ring
    linarith
  have hL_zero : lE - 4 * lam * lp = 0 :=
    tendsto_zero_of_tendsto_of_summable_div_nat hh_nn hh_lim hh_sum
  rw [hL_zero] at hh_lim
  let c₁ : ℝ := (α - 2) * (3 * α - 2) / (8 * (α - 1) ^ 2) * s ^ 2
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    exact mul_pos (div_pos (mul_pos hα2_pos h3α_pos) (by positivity)) (sq_pos_of_pos hs0)
  have hr_sq_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) * ‖x (k - 1) - T (x (k - 1))‖) ^ 2)
      atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, c₁ * ((k : ℝ) * ‖x (k - 1) - T (x (k - 1))‖) ^ 2 ≤ hSeq T α s x k := by
      intro k
      have h1 : 0 ≤ (k : ℝ) ^ 2 / 2 *
          ‖(2 : ℝ) • (x k - x (k - 1)) +
            ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖ ^ 2 := by
        positivity
      rw [hSeq, mul_add]
      have heq : c₁ * ((k : ℝ) * ‖x (k - 1) - T (x (k - 1))‖) ^ 2 =
          (k : ℝ) ^ 2 / 2 *
            ((α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 *
              ‖x (k - 1) - T (x (k - 1))‖ ^ 2) := by
        dsimp only [c₁]
        field_simp [hα1_pos.ne']
        ring
      linarith
    have hsq := squeeze_zero (fun _ ↦ by positivity) hbound hh_lim
    simpa only [← mul_assoc, inv_mul_cancel₀ hc₁_pos.ne', one_mul, mul_zero] using
      hsq.const_mul c₁⁻¹
  have hr_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x (k - 1) - T (x (k - 1))‖) atTop (𝓝 0) := by
    have hsqrt := hr_sq_lim.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' (Eventually.of_forall fun k ↦ ?_)
    exact Real.sqrt_sq (by positivity)
  have hcomb_sq_lim : Tendsto (fun k : ℕ ↦
      ((k : ℝ) * ‖(2 : ℝ) • (x k - x (k - 1)) +
        ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖) ^ 2)
      atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ,
        1 / 2 * ((k : ℝ) * ‖(2 : ℝ) • (x k - x (k - 1)) +
          ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖) ^ 2 ≤
          hSeq T α s x k := by
      intro k
      have h2 : 0 ≤ (k : ℝ) ^ 2 / 2 *
          ((α - 2) * (3 * α - 2) / (4 * (α - 1) ^ 2) * s ^ 2 *
            ‖x (k - 1) - T (x (k - 1))‖ ^ 2) :=
        mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα2_pos.le h3α_pos.le) (by positivity))
            (sq_nonneg s)) (sq_nonneg _))
      rw [hSeq, mul_add]
      have heq : 1 / 2 * ((k : ℝ) * ‖(2 : ℝ) • (x k - x (k - 1)) +
            ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖) ^ 2 =
          (k : ℝ) ^ 2 / 2 * ‖(2 : ℝ) • (x k - x (k - 1)) +
            ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖ ^ 2 := by
        ring
      linarith
    have hsq := squeeze_zero (fun _ ↦ by positivity) hbound hh_lim
    simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, mul_zero] using
      hsq.const_mul 2
  have hcomb_lim : Tendsto (fun k : ℕ ↦
      (k : ℝ) * ‖(2 : ℝ) • (x k - x (k - 1)) +
        ((3 * α - 2) / (2 * (α - 1)) * s) • (x (k - 1) - T (x (k - 1)))‖)
      atTop (𝓝 0) := by
    have hsqrt := hcomb_sq_lim.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' (Eventually.of_forall fun k ↦ ?_)
    exact Real.sqrt_sq (by positivity)
  have hdx_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) := by
    let c₂ : ℝ := (3 * α - 2) / (2 * (α - 1)) * s
    have htri : ∀ k : ℕ, 2 * ((k : ℝ) * ‖x k - x (k - 1)‖) ≤
        (k : ℝ) * ‖(2 : ℝ) • (x k - x (k - 1)) + c₂ • (x (k - 1) - T (x (k - 1)))‖ +
          c₂ * ((k : ℝ) * ‖x (k - 1) - T (x (k - 1))‖) := fun k ↦ by
      have hn : 2 * ‖x k - x (k - 1)‖ ≤
          ‖(2 : ℝ) • (x k - x (k - 1)) + c₂ • (x (k - 1) - T (x (k - 1)))‖ +
            c₂ * ‖x (k - 1) - T (x (k - 1))‖ := by
        calc 2 * ‖x k - x (k - 1)‖ = ‖(2 : ℝ) • (x k - x (k - 1))‖ := by
              rw [norm_smul, Real.norm_ofNat]
          _ = ‖((2 : ℝ) • (x k - x (k - 1)) + c₂ • (x (k - 1) - T (x (k - 1)))) -
                c₂ • (x (k - 1) - T (x (k - 1)))‖ := by
              congr 1
              abel
          _ ≤ ‖(2 : ℝ) • (x k - x (k - 1)) + c₂ • (x (k - 1) - T (x (k - 1)))‖ +
                ‖c₂ • (x (k - 1) - T (x (k - 1)))‖ := norm_sub_le _ _
          _ = ‖(2 : ℝ) • (x k - x (k - 1)) + c₂ • (x (k - 1) - T (x (k - 1)))‖ +
                c₂ * ‖x (k - 1) - T (x (k - 1))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by dsimp only [c₂]; positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsum_zero : Tendsto (fun k : ℕ ↦
        (k : ℝ) * ‖(2 : ℝ) • (x k - x (k - 1)) + c₂ • (x (k - 1) - T (x (k - 1)))‖ +
          c₂ * ((k : ℝ) * ‖x (k - 1) - T (x (k - 1))‖)) atTop (𝓝 0) := by
      simpa using hcomb_lim.add (hr_lim.const_mul c₂)
    have h2dx := squeeze_zero (fun _ ↦ by positivity) htri hsum_zero
    simpa only [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, mul_zero] using
      h2dx.const_mul (1 / 2 : ℝ)
  exact ⟨hdx_lim, hr_lim⟩

private lemma isLittleO_inv_nat_of_tendsto_nat_mul_norm {H : Type*} [NormedAddCommGroup H]
    {f : ℕ → H} (hf : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖f k‖) atTop (𝓝 0)) :
    f =o[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 c hc)
  refine eventually_atTop.mpr ⟨max 1 N, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left 1 N) hk
  have hkN : N ≤ k := le_trans (le_max_right 1 N) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlt : (k : ℝ) * ‖f k‖ < c := hN k hkN
  calc ‖f k‖ ≤ c / (k : ℝ) := (le_div_iff₀' hk_pos).mpr hlt.le
    _ = c * ‖(1 : ℝ) / (k : ℝ)‖ := by
        rw [Real.norm_of_nonneg (by positivity), mul_one_div]

/-- For a `θ`-averaged operator `T` (`IsAveragedIoc θ T`) on a real inner product space `H` with
`(Function.fixedPoints T).Nonempty`, `α > 2`, and `0 < s ≤ 1 / θ`, both the velocity
`fastKM T α s x₀ x₁ k - fastKM T α s x₀ x₁ (k - 1)` and fixed-point residual
`fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1))` are `=o[atTop] (fun k ↦ 1 / k)`. -/
theorem fastKM_isLittleO_inv_nat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} {θ α s : ℝ} (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ x₁ : H) :
    (fun k : ℕ ↦ fastKM T α s x₀ x₁ k - fastKM T α s x₀ x₁ (k - 1)) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
      (fun k : ℕ ↦ fastKM T α s x₀ x₁ (k - 1) - T (fastKM T α s x₀ x₁ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  obtain ⟨hdx, hr⟩ := fastKM_rate hT hα hs0 hs1 hfix x₀ x₁
  exact ⟨isLittleO_inv_nat_of_tendsto_nat_mul_norm hdx,
    isLittleO_inv_nat_of_tendsto_nat_mul_norm hr⟩

/-- For a `θ`-averaged operator `T` (`IsAveragedIoc θ T`) on a real inner product space `H`,
`α > 2`, `0 < s ≤ 1 / θ`, and a fixed point `xStar ∈ Function.fixedPoints T` with `x₀ ≠ xStar`,
every iterate `fastKM T α s x₀ x₀ k` lies in `x₀ + span {x_j - T x_j | j < k}` while
eventually satisfying `‖x_{k-1} - T x_{k-1}‖ < 2 * ‖x₀ - xStar‖ / k` beyond any horizon `K`. -/
theorem fastKM_eventually_lt_two_mul_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} {θ α s : ℝ}
    (hT : IsAveragedIoc θ T)
    (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1 / θ)
    {x₀ xStar : H} (hxStar : xStar ∈ Function.fixedPoints T) (hne : x₀ ≠ xStar) (K : ℕ) :
    (∀ k : ℕ, fastKM T α s x₀ x₀ k - x₀ ∈
        Submodule.span ℝ
          (Set.image (fun j : Fin k ↦ fastKM T α s x₀ x₀ j - T (fastKM T α s x₀ x₀ j))
            Set.univ)) ∧
      ∃ k₀ : ℕ, K < k₀ ∧ ∀ k ≥ k₀,
        ‖fastKM T α s x₀ x₀ (k - 1) - T (fastKM T α s x₀ x₀ (k - 1))‖ <
          2 * ‖x₀ - xStar‖ / (k : ℝ) := by
  refine ⟨fun k ↦ fastKM_mem_affine_span T α s x₀ k, ?_⟩
  have hr := (fastKM_rate hT hα hs0 hs1 ⟨xStar, hxStar⟩ x₀ x₀).2
  have hpos : 0 < 2 * ‖x₀ - xStar‖ := by
    have := norm_sub_pos_iff.mpr hne
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hr).2 (2 * ‖x₀ - xStar‖) hpos)
  refine ⟨max (K + 1) N, Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := le_trans (le_trans (Nat.le_add_left 1 K) (le_max_left _ _)) hk
    exact_mod_cast this
  have hlt : (k : ℝ) *
      ‖fastKM T α s x₀ x₀ (k - 1) - T (fastKM T α s x₀ x₀ (k - 1))‖ < 2 * ‖x₀ - xStar‖ :=
    hN k (le_trans (le_max_right _ _) hk)
  exact (lt_div_iff₀' hk_pos).mpr hlt

/-- Full reconciliation of Remark 3.6 with Park and Ryu (2022, Theorem 4.6):
for any horizon `K ≥ 2`, ambient dimension `d ≥ K`, initial point `x₀ ∈ EuclideanSpace ℝ (Fin d)`,
`α > 2`, and `0 < s ≤ 1`, there exist a `1`-Lipschitz (nonexpansive) operator
`T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` and a fixed point `xStar ≠ x₀` of `T`
such that the `fastKM T α s x₀ x₀` iterates lie in the span
`x₀ + span {x_j - T x_j | j < k}` for all `k`, satisfy the Park–Ryu finite-horizon lower bound
`‖x_{K-1} - T x_{K-1}‖ ≥ 2 ‖x₀ - xStar‖ / K` at step `K - 1`, and simultaneously enjoy the
asymptotic `o(1 / k)` residual decay and strict domination
`‖x_{k-1} - T x_{k-1}‖ < 2 ‖x₀ - xStar‖ / k` for all `k ≥ k₀` past some threshold `k₀ > K`. -/
theorem exists_nonexpansive_fastKM_lower_bound_and_eventually_lt {K d : ℕ}
    (hK : 2 ≤ K) (hKd : K ≤ d) (x₀ : EuclideanSpace ℝ (Fin d))
    {α s : ℝ} (hα : 2 < α) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xStar : EuclideanSpace ℝ (Fin d)),
      LipschitzWith 1 T ∧ Function.IsFixedPt T xStar ∧ x₀ ≠ xStar ∧
        (∀ k : ℕ, fastKM T α s x₀ x₀ k - x₀ ∈
          Submodule.span ℝ
            (Set.image (fun j : Fin k ↦ fastKM T α s x₀ x₀ j - T (fastKM T α s x₀ x₀ j))
              Set.univ)) ∧
        2 * ‖x₀ - xStar‖ / (K : ℝ) ≤
          ‖fastKM T α s x₀ x₀ (K - 1) - T (fastKM T α s x₀ x₀ (K - 1))‖ ∧
        (fun k : ℕ ↦ fastKM T α s x₀ x₀ (k - 1) - T (fastKM T α s x₀ x₀ (k - 1))) =o[atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) ∧
        ∃ k₀ : ℕ, K < k₀ ∧ ∀ k ≥ k₀,
          ‖fastKM T α s x₀ x₀ (k - 1) - T (fastKM T α s x₀ x₀ (k - 1))‖ <
            2 * ‖x₀ - xStar‖ / (k : ℝ) := by
  obtain ⟨T, xStar, hLip, hFix, hne, hBound⟩ :=
    MonotoneOperator.exists_nonexpansive_span_residual_lower_bound hK hKd x₀
  have hT : IsAveragedIoc (1 : ℝ) T := isAveragedIoc_one_iff.mpr hLip
  have hs1' : s ≤ 1 / (1 : ℝ) := by simpa only [div_one] using hs1
  have hxStar : xStar ∈ Function.fixedPoints T := hFix
  have hspan : ∀ k : ℕ, fastKM T α s x₀ x₀ k - x₀ ∈
      Submodule.span ℝ
        (Set.image (fun j : Fin k ↦ fastKM T α s x₀ x₀ j - T (fastKM T α s x₀ x₀ j))
          Set.univ) :=
    fun k ↦ fastKM_mem_affine_span T α s x₀ k
  have hPR : 2 * ‖x₀ - xStar‖ / (K : ℝ) ≤
      ‖fastKM T α s x₀ x₀ (K - 1) - T (fastKM T α s x₀ x₀ (K - 1))‖ :=
    hBound (fastKM T α s x₀ x₀) (fastKM_zero T α s x₀ x₀) fun k _ _ ↦ hspan k
  have ho :
      (fun k : ℕ ↦ fastKM T α s x₀ x₀ (k - 1) - T (fastKM T α s x₀ x₀ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
    (fastKM_isLittleO_inv_nat hT hα hs0 hs1' ⟨xStar, hxStar⟩ x₀ x₀).2
  obtain ⟨_, hk₀⟩ := fastKM_eventually_lt_two_mul_div hT hα hs0 hs1' hxStar hne K
  exact ⟨T, xStar, hLip, hFix, hne, hspan, hPR, ho, hk₀⟩

/-- Concrete witness on `ℝ` (`T(x) = -x`, `θ = 1`, `xStar = 0`, `x₀ = 1`) illustrating
`\label{remark8}`: at `K = 2` the residual satisfies `‖x₁ - T(x₁)‖ ≥ 2 ‖x₀ - xStar‖ / K`,
yet `‖x_{k-1} - T(x_{k-1})‖ = o(1 / k)` as `k → ∞`. -/
theorem exists_fastKM_residual_ge_at_two_and_isLittleO :
    ∃ (T : ℝ → ℝ) (θ α s x₀ xStar : ℝ),
      θ ∈ Set.Ioc 0 1 ∧ IsAveragedIoc θ T ∧ 2 < α ∧ 0 < s ∧ s ≤ 1 / θ ∧
      xStar ∈ Function.fixedPoints T ∧ x₀ ≠ xStar ∧
      2 * ‖x₀ - xStar‖ / ((2 : ℕ) : ℝ) ≤
        ‖fastKM T α s x₀ x₀ (2 - 1) - T (fastKM T α s x₀ x₀ (2 - 1))‖ ∧
      (fun k : ℕ ↦ fastKM T α s x₀ x₀ (k - 1) - T (fastKM T α s x₀ x₀ (k - 1))) =o[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
  refine ⟨fun x ↦ -x, 1, 3, 1, 1, 0, ⟨by norm_num, by norm_num⟩, isAveragedIoc_neg_id_one,
    by norm_num, by norm_num, by norm_num, by simp [Function.IsFixedPt], by norm_num, ?_, ?_⟩
  · simp only [Nat.reduceSub, fastKM_one, sub_neg_eq_add, sub_zero, Nat.cast_ofNat]
    norm_num
  · exact (fastKM_isLittleO_inv_nat isAveragedIoc_neg_id_one
      (by norm_num) (by norm_num) (by norm_num) ⟨0, by simp [Function.IsFixedPt]⟩ 1 1).2

end MainTheorems

end Papers.arxiv_2206_09462
