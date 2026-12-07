/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11783.VariationalPlasticity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rate KKT Equivalence and Time-Incremental Condensation (`arXiv:2212.11783`)

Formalization of the rate Karush--Kuhn--Tucker equivalence and time-incremental dissipation
minimization from Behr, Dolzmann, Hackl, and Jezdan (`arXiv:2212.11783v1`, Section 3,
lines 317--383).

## Main declarations

- **Rate KKT equivalence**: `VariationalPlasticity.signSet`, `VariationalPlasticity.radialSign`,
  `VariationalPlasticity.rateObjective`, `VariationalPlasticity.yieldFunction`,
  `VariationalPlasticity.IsKuhnTucker`,
  `VariationalPlasticity.isMinimizer_rateObjective_iff_isKuhnTucker`,
  and `VariationalPlasticity.isKuhnTucker_iff_mem_smul_signSet`.
- **Time-incremental minimization and closed-form update**:
  `VariationalPlasticity.dissipationDistance`, `VariationalPlasticity.dissipationDistance_triangle`,
  `VariationalPlasticity.incrementalObj`, `VariationalPlasticity.incrementalReducedObj`,
  `VariationalPlasticity.incrementalObj_p_min`,
  `VariationalPlasticity.isMinimizer_incrementalReducedObj_iff`,
  `VariationalPlasticity.exactPlasticUpdate`, `VariationalPlasticity.exactCondensedEnergy`,
  `VariationalPlasticity.exactPlasticUpdate_mem_subdiff`,
  `VariationalPlasticity.incrementalReducedObj_exactPlasticUpdate`,
  `VariationalPlasticity.exactPlasticUpdate_isUniqueMinimizer`, and
  `VariationalPlasticity.exactCondensedEnergy_le_incrementalObj`.
- **Source erratum witness on a compactly supported concave yield profile**:
  `VariationalPlasticity.paperPlasticUpdate15`, `VariationalPlasticity.paperCondensedEnergy17`,
  `VariationalPlasticity.exactPlasticUpdate_eq_paperPlasticUpdate15`,
  `VariationalPlasticity.exactCondensedEnergy_eq_paperCondensedEnergy17_add`,
  `VariationalPlasticity.erratum1Rho`, `VariationalPlasticity.erratum1Strain`,
  `VariationalPlasticity.not_subdiff_paperPlasticUpdate15`,
  `VariationalPlasticity.not_isMinimizer_paperPlasticUpdate15`,
  `VariationalPlasticity.exactPlasticUpdate_erratum1_eq`, and
  `VariationalPlasticity.exactCondensedEnergy_lt_paperCondensedEnergy17_add`.

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`):
- Section 3 (Eqs. (3.9)--(3.19), lines 317--383): rate subdifferential, KKT
  system, dissipation distance, and time-incremental condensation.

## Formalization Notes

In Section 3 (lines 365--378), Eqs. (3.17) and (3.19) omit the kinematic-hardening
backstress term `-β ε_p^n` inside the deviatoric driving force
`w = 2μ (dev ε - ε_p^n) - β ε_p^n` (and Eq. (3.19) omits `(β / 2) ‖ε_p^n‖²`). They agree
with the exact solution when `ε_p^n = 0` or `β = 0`, but fail optimality whenever `ε_p^n ≠ 0` and
`β > 0`, as shown with the compactly supported concave yield profile `erratum1Rho` and strain
`erratum1Strain` (`K = 1, μ = 1, β = 2, p_n = 0`).
-/

public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace Pointwise Topology

private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma frobenius_inner_smul_left_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_smul_left, RCLike.conj_to_real]

section RateKKT

variable {ι : Type*} [Fintype ι]

/-- Set-valued sign operator `signSet x`: `closedBall 0 1` at `0` and `{‖x‖⁻¹ • x}` for
`x ≠ 0`. -/
noncomputable def signSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : Set E :=
  by classical exact if x = 0 then Metric.closedBall 0 1 else {‖x‖⁻¹ • x}

theorem signSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    signSet x = by classical exact if x = 0 then Metric.closedBall 0 1 else {‖x‖⁻¹ • x} := by rfl

@[simp] theorem signSet_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    signSet (0 : E) = Metric.closedBall 0 1 := by classical simp only [signSet_def, ↓reduceIte]

@[simp] theorem signSet_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : signSet x = {‖x‖⁻¹ • x} := by classical simp only [signSet_def, hx, ↓reduceIte]

/-- Concrete selector `radialSign x` inside `signSet x`, equal to `0` at `0` and `‖x‖⁻¹ • x`
for `x ≠ 0`. -/
noncomputable def radialSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  by classical exact if x = 0 then 0 else ‖x‖⁻¹ • x

theorem radialSign_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    radialSign x = by classical exact if x = 0 then 0 else ‖x‖⁻¹ • x := by rfl

@[simp] theorem radialSign_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    radialSign (0 : E) = 0 := by classical simp only [radialSign_def, ↓reduceIte]

@[simp] theorem radialSign_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : radialSign x = ‖x‖⁻¹ • x := by
  classical simp only [radialSign_def, hx, ↓reduceIte]

/-- `radialSign x` always belongs to `signSet x`. -/
theorem radialSign_mem_signSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    radialSign x ∈ signSet x := by
  by_cases hx : x = 0
  · subst hx
    simp only [radialSign_zero, signSet_zero, Metric.mem_closedBall, dist_self, zero_le_one]
  · simp only [radialSign_of_ne_zero hx, signSet_of_ne_zero hx, mem_singleton_iff]

/-- Positive scalar scaling preserves `radialSign`. -/
theorem radialSign_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (x : E) : radialSign (c • x) = radialSign x := by
  by_cases hx : x = 0
  · subst hx; simp only [smul_zero, radialSign_zero]
  · rw [radialSign_of_ne_zero (smul_ne_zero hc.ne' hx), radialSign_of_ne_zero hx, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv, smul_smul]; congr 1; field_simp [hc.ne']

/-- Membership in `r • signSet 0` for `r ≥ 0` is equivalent to `‖y‖ ≤ r`. -/
theorem mem_smul_signSet_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {y : E} : y ∈ r • signSet (0 : E) ↔ ‖y‖ ≤ r := by
  rw [signSet_zero, Set.mem_smul_set]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst h; rw [Metric.mem_closedBall, dist_zero_right] at hs
    rw [norm_smul, Real.norm_of_nonneg hr]; exact mul_le_of_le_one_right hr hs
  · rcases hr.eq_or_lt with rfl | hpos
    · exact ⟨0, by simp only [Metric.mem_closedBall, dist_self, zero_le_one],
        by simp only [norm_eq_zero.mp (le_antisymm hy (norm_nonneg y)), smul_zero]⟩
    · refine ⟨r⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr)]
      calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr)
        _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Membership in `r • signSet x` for `x ≠ 0` is equivalent to `y = (r / ‖x‖) • x`. -/
theorem mem_smul_signSet_of_ne_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {x y : E} (hx : x ≠ 0) : y ∈ r • signSet x ↔ y = (r / ‖x‖) • x := by
  rw [signSet_of_ne_zero hx, Set.mem_smul_set]
  simp only [mem_singleton_iff, exists_eq_left, smul_smul, div_eq_mul_inv, eq_comm]

/-- Rate objective `ψ̇ + Δ = (ρtr * p_dot - ⟪q, ε_p_dot⟫) + Δ(ε_p_dot, p_dot)` in `EReal`. -/
noncomputable def rateObjective (q : Matrix ι ι ℝ) (ρtr : ℝ) (ε_p_dot : Matrix ι ι ℝ)
    (p_dot : ℝ) : EReal :=
  ((ρtr * p_dot - ⟪q, ε_p_dot⟫_ℝ : ℝ) : EReal) + dissipationPotential ε_p_dot p_dot

theorem rateObjective_def (q : Matrix ι ι ℝ) (ρtr : ℝ) (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    rateObjective q ρtr ε_p_dot p_dot =
      ((ρtr * p_dot - ⟪q, ε_p_dot⟫_ℝ : ℝ) : EReal) + dissipationPotential ε_p_dot p_dot := by rfl

@[simp] theorem rateObjective_zero (q : Matrix ι ι ℝ) (ρtr : ℝ) : rateObjective q ρtr 0 0 = 0 := by
  rw [rateObjective_def, mul_zero, inner_zero_right, sub_zero, EReal.coe_zero,
    dissipationPotential_of_le (norm_zero (E := Matrix ι ι ℝ)).le, add_zero]

/-- Along any plastic evolution ray `t ↦ (ε_p + t • ε_p_dot, p + t * p_dot)`, the rate of change
of `freeEnergy` at `t = 0` equals `ρ (tr ε) * p_dot - ⟪2μ (dev ε - ε_p) - β ε_p, ε_p_dot⟫`. -/
theorem hasDerivAt_freeEnergy_path_zero [DecidableEq ι] (K μ β : ℝ) (ρ : ℝ → ℝ)
    (ε ε_p ε_p_dot : Matrix ι ι ℝ) (p p_dot : ℝ) :
    HasDerivAt (fun t : ℝ ↦ freeEnergy K μ β ρ ε (ε_p + t • ε_p_dot) (p + t * p_dot))
      (ρ ε.trace * p_dot -
        ⟪(2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p, ε_p_dot⟫_ℝ) 0 := by
  let q : Matrix ι ι ℝ := (2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p
  let r' : ℝ := ρ ε.trace * p_dot - ⟪q, ε_p_dot⟫_ℝ
  have hq : ⟪q, ε_p_dot⟫_ℝ =
      2 * μ * ⟪Elasticity.deviatoric ε - ε_p, ε_p_dot⟫_ℝ - β * ⟪ε_p, ε_p_dot⟫_ℝ := by
    dsimp [q]; rw [inner_sub_left, frobenius_inner_smul_left_real, frobenius_inner_smul_left_real]
  have hfun : (fun t : ℝ ↦ freeEnergy K μ β ρ ε (ε_p + t • ε_p_dot) (p + t * p_dot)) =
      fun t : ℝ ↦ freeEnergy K μ β ρ ε ε_p p + r' * t +
        ((μ + β / 2) * ‖ε_p_dot‖ ^ 2) * t ^ 2 := by
    ext t
    have hdev : ‖Elasticity.deviatoric ε - (ε_p + t • ε_p_dot)‖ ^ 2 =
        ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 -
          2 * t * ⟪Elasticity.deviatoric ε - ε_p, ε_p_dot⟫_ℝ +
          t ^ 2 * ‖ε_p_dot‖ ^ 2 := by
      rw [show Elasticity.deviatoric ε - (ε_p + t • ε_p_dot) =
          (Elasticity.deviatoric ε - ε_p) - t • ε_p_dot by abel,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        frobenius_inner_smul_right_real, mul_pow, sq_abs]
      ring
    have hp2 : ‖ε_p + t • ε_p_dot‖ ^ 2 =
        ‖ε_p‖ ^ 2 + 2 * t * ⟪ε_p, ε_p_dot⟫_ℝ + t ^ 2 * ‖ε_p_dot‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        frobenius_inner_smul_right_real, mul_pow, sq_abs]
      ring
    simp only [freeEnergy_def]; rw [hdev, hp2]; dsimp [r']; rw [hq]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ freeEnergy K μ β ρ ε ε_p p + r' * t) r' 0 := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul r').const_add _
  have h2 : HasDerivAt (fun t : ℝ ↦ ((μ + β / 2) * ‖ε_p_dot‖ ^ 2) * t ^ 2) 0 0 := by
    convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((μ + β / 2) * ‖ε_p_dot‖ ^ 2) using 1
    norm_num
  simpa only [add_zero] using h1.fun_add h2

/-- Expressing the variational rate objective `ψ̇ + Δ` (Eq. (3.2)) in terms of the time
derivative of `freeEnergy` along `(ε_p_dot, p_dot)` and `dissipationPotential`. -/
theorem rateObjective_eq_deriv_freeEnergy [DecidableEq ι] (K μ β : ℝ) (ρ : ℝ → ℝ)
    (ε ε_p ε_p_dot : Matrix ι ι ℝ) (p p_dot : ℝ) :
    ((deriv (fun t : ℝ ↦ freeEnergy K μ β ρ ε (ε_p + t • ε_p_dot) (p + t * p_dot)) 0 : ℝ) : EReal) +
        dissipationPotential ε_p_dot p_dot =
      rateObjective ((2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p)
        (ρ ε.trace) ε_p_dot p_dot := by
  rw [(hasDerivAt_freeEnergy_path_zero K μ β ρ ε ε_p ε_p_dot p p_dot).deriv, rateObjective_def]

/-- Yield function `Φ = ‖q‖ - ρtr`. -/
noncomputable def yieldFunction (q : Matrix ι ι ℝ) (ρtr : ℝ) : ℝ := ‖q‖ - ρtr

theorem yieldFunction_def (q : Matrix ι ι ℝ) (ρtr : ℝ) :
    yieldFunction q ρtr = ‖q‖ - ρtr := by rfl

/-- Karush–Kuhn–Tucker optimality system for the plastic rate problem. -/
def IsKuhnTucker (q : Matrix ι ι ℝ) (ρtr : ℝ) (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) : Prop :=
  p_dot = ‖ε_p_dot‖ ∧
    ∃ κ ≥ 0, yieldFunction q ρtr ≤ 0 ∧ κ * yieldFunction q ρtr = 0 ∧ ε_p_dot = κ • q

theorem isKuhnTucker_def (q : Matrix ι ι ℝ) (ρtr : ℝ) (ε_p_dot : Matrix ι ι ℝ) (p_dot : ℝ) :
    IsKuhnTucker q ρtr ε_p_dot p_dot = (p_dot = ‖ε_p_dot‖ ∧
      ∃ κ ≥ 0, yieldFunction q ρtr ≤ 0 ∧ κ * yieldFunction q ρtr = 0 ∧ ε_p_dot = κ • q) := by rfl

@[simp, grind =]
theorem isKuhnTucker_iff {q : Matrix ι ι ℝ} {ρtr : ℝ} {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ} :
    IsKuhnTucker q ρtr ε_p_dot p_dot ↔ p_dot = ‖ε_p_dot‖ ∧
      ∃ κ ≥ 0, yieldFunction q ρtr ≤ 0 ∧ κ * yieldFunction q ρtr = 0 ∧ ε_p_dot = κ • q := Iff.rfl

/-- Any KKT multiplier witnesses `Elasticity.IsKuhnTuckerPlastic` from poromechanics. -/
theorem IsKuhnTucker.toElasticity {q : Matrix ι ι ℝ} {ρtr : ℝ} {ε_p_dot : Matrix ι ι ℝ}
    {p_dot : ℝ} (h : IsKuhnTucker q ρtr ε_p_dot p_dot) :
    ∃ κ : ℝ, Elasticity.IsKuhnTuckerPlastic κ (yieldFunction q ρtr) ∧ ε_p_dot = κ • q := by
  rcases h.2 with ⟨κ, hκ, hΦ, hcomp, hflow⟩
  exact ⟨κ, (Elasticity.isKuhnTuckerPlastic_iff _ _).mpr ⟨hκ, hΦ, hcomp⟩, hflow⟩

/-- A solution of the KKT conditions with `0 ≤ ρtr` globally minimizes `rateObjective`. -/
theorem IsKuhnTucker.isMinimizer_rateObjective {q : Matrix ι ι ℝ} {ρtr : ℝ} (hρ : 0 ≤ ρtr)
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ} (h : IsKuhnTucker q ρtr ε_p_dot p_dot) :
    ∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p' := by
  rcases h with ⟨hp_eq, κ, hκ, hΦ, hcomp, hflow⟩
  have hnorm_q : ‖q‖ ≤ ρtr := sub_nonpos.mp hΦ
  have hval : rateObjective q ρtr ε_p_dot p_dot = 0 := by
    rw [rateObjective_def, dissipationPotential_of_le hp_eq.ge, add_zero]; congr 1
    rw [hp_eq, hflow, norm_smul, Real.norm_of_nonneg hκ, frobenius_inner_smul_right_real,
      real_inner_self_eq_norm_sq]
    have hcomp' : κ * ‖q‖ - κ * ρtr = 0 := by simpa [yieldFunction_def, mul_sub] using hcomp
    nlinarith [norm_nonneg q]
  rw [hval]
  intro ε' p'
  by_cases hle : ‖ε'‖ ≤ p'
  · rw [rateObjective_def, dissipationPotential_of_le hle, add_zero, EReal.coe_nonneg]
    have hcs := real_inner_le_norm q ε'
    have h1 := mul_le_mul_of_nonneg_right hnorm_q (norm_nonneg ε')
    have h2 := mul_le_mul_of_nonneg_left hle hρ; linarith
  · rw [rateObjective_def, dissipationPotential_of_lt (lt_of_not_ge hle), EReal.coe_add_top]
    exact le_top

/-- A solution of the KKT conditions with `0 ≤ ρtr` satisfies `q ∈ ρtr • signSet ε_p_dot`. -/
theorem IsKuhnTucker.mem_smul_signSet {q : Matrix ι ι ℝ} {ρtr : ℝ} (hρ : 0 ≤ ρtr)
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ} (h : IsKuhnTucker q ρtr ε_p_dot p_dot) :
    q ∈ ρtr • signSet ε_p_dot := by
  rcases h with ⟨_, κ, hκ, hΦ, hcomp, hflow⟩
  by_cases hdot : ε_p_dot = 0
  · subst hdot; exact (mem_smul_signSet_zero_iff hρ).mpr (sub_nonpos.mp hΦ)
  · have hκ_pos : 0 < κ := hκ.lt_of_ne' fun h0 ↦ hdot (by simp [hflow, h0])
    have hq_ne : q ≠ 0 := fun hq0 ↦ hdot (by simp [hflow, hq0])
    have hq_norm : ‖q‖ = ρtr :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_left hκ_pos.ne')
    have hρ_pos : ρtr ≠ 0 := by rw [← hq_norm]; exact norm_ne_zero_iff.mpr hq_ne
    rw [mem_smul_signSet_of_ne_zero_iff hdot, hflow, norm_smul, Real.norm_of_nonneg hκ, hq_norm,
      smul_smul]
    conv_lhs => rw [← one_smul ℝ q]
    congr 1; field_simp [hκ_pos.ne', hρ_pos]

private lemma eq_smul_of_inner_eq_norm_mul {u v : Matrix ι ι ℝ} (hu : u ≠ 0)
    (huv : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖) :
    v = (‖v‖ / ‖u‖) • u := by
  have hnorm : ‖‖u‖ • v - ‖v‖ • u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v),
      frobenius_inner_smul_left_real, frobenius_inner_smul_right_real, real_inner_comm, huv]; ring
  have heq : ‖u‖ • v = ‖v‖ • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  calc v = (‖u‖⁻¹ * ‖u‖) • v := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    _ = ‖u‖⁻¹ • (‖u‖ • v) := mul_smul _ _ _
    _ = (‖v‖ / ‖u‖) • u := by rw [heq, smul_smul, div_eq_inv_mul, mul_comm]

/-- Global minimization of `rateObjective` implies admissibility `‖ε_p_dot‖ ≤ p_dot`. -/
theorem norm_le_of_isMinimizer_rateObjective {q : Matrix ι ι ℝ} {ρtr : ℝ}
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (hmin : ∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p') :
    ‖ε_p_dot‖ ≤ p_dot := by
  have h0 := hmin 0 0; rw [rateObjective_zero, rateObjective_def] at h0
  by_contra hnot
  rw [dissipationPotential_of_lt (lt_of_not_ge hnot), EReal.coe_add_top] at h0
  exact not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) h0

/-- Global minimization of `rateObjective` implies `0 ≤ ρtr`. -/
theorem nonneg_of_isMinimizer_rateObjective {q : Matrix ι ι ℝ} {ρtr : ℝ}
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (hmin : ∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p') :
    0 ≤ ρtr := by
  have hle := norm_le_of_isMinimizer_rateObjective hmin
  have h01 := hmin 0 1
  rw [rateObjective_def, rateObjective_def, dissipationPotential_of_le hle,
    dissipationPotential_of_le (by simp only [norm_zero, zero_le_one]), add_zero, add_zero,
    EReal.coe_le_coe_iff, inner_zero_right, sub_zero, mul_one] at h01
  have h2 := hmin (2 • ε_p_dot) (2 * p_dot)
  rw [rateObjective_def, rateObjective_def, dissipationPotential_of_le hle,
    dissipationPotential_of_le (by rw [two_smul]; exact (norm_add_le _ _).trans (by linarith)),
    add_zero, add_zero, EReal.coe_le_coe_iff, two_smul, inner_add_right] at h2
  linarith

/-- Global minimization of `rateObjective` implies `p_dot * ρtr = ⟪q, ε_p_dot⟫_ℝ`. -/
theorem mul_eq_inner_of_isMinimizer_rateObjective {q : Matrix ι ι ℝ} {ρtr : ℝ}
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (hmin : ∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p') :
    p_dot * ρtr = ⟪q, ε_p_dot⟫_ℝ := by
  have hle := norm_le_of_isMinimizer_rateObjective hmin
  have h0 := hmin 0 0
  rw [rateObjective_zero, rateObjective_def, dissipationPotential_of_le hle, add_zero,
    ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  have h2 := hmin (2 • ε_p_dot) (2 * p_dot)
  rw [rateObjective_def, rateObjective_def, dissipationPotential_of_le hle,
    dissipationPotential_of_le (by rw [two_smul]; exact (norm_add_le _ _).trans (by linarith)),
    add_zero, add_zero, EReal.coe_le_coe_iff, two_smul, inner_add_right] at h2
  linarith

/-- Global minimization of `rateObjective` implies `yieldFunction q ρtr ≤ 0`. -/
theorem yieldFunction_nonpos_of_isMinimizer_rateObjective {q : Matrix ι ι ℝ} {ρtr : ℝ}
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (hmin : ∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p') :
    yieldFunction q ρtr ≤ 0 := by
  rw [yieldFunction_def, sub_nonpos]
  by_cases hq : q = 0
  · subst hq; simpa only [norm_zero] using nonneg_of_isMinimizer_rateObjective hmin
  · have hpow := mul_eq_inner_of_isMinimizer_rateObjective hmin
    have htest := hmin q ‖q‖
    rw [rateObjective_def, rateObjective_def,
      dissipationPotential_of_le (norm_le_of_isMinimizer_rateObjective hmin),
      dissipationPotential_of_le le_rfl, add_zero, add_zero, EReal.coe_le_coe_iff,
      real_inner_self_eq_norm_sq] at htest
    have hprod : 0 ≤ ‖q‖ * (ρtr - ‖q‖) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right hprod (norm_pos_iff.mpr hq)]

/-- For `0 < ρtr`, global minimization of `rateObjective` implies the full KKT system. -/
theorem isKuhnTucker_of_isMinimizer_rateObjective {q : Matrix ι ι ℝ} {ρtr : ℝ} (hρ : 0 < ρtr)
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ}
    (hmin : ∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p') :
    IsKuhnTucker q ρtr ε_p_dot p_dot := by
  have hle := norm_le_of_isMinimizer_rateObjective hmin
  have hpow := mul_eq_inner_of_isMinimizer_rateObjective hmin
  have hΦ := yieldFunction_nonpos_of_isMinimizer_rateObjective hmin
  have hcs := real_inner_le_norm q ε_p_dot
  have h1 := mul_le_mul_of_nonneg_right (sub_nonpos.mp hΦ) (norm_nonneg ε_p_dot)
  have h2 := mul_le_mul_of_nonneg_left hle hρ.le
  refine ⟨(mul_left_cancel₀ hρ.ne' (by linarith)).symm, ?_⟩
  by_cases hdot : ε_p_dot = 0
  · subst hdot; exact ⟨0, le_rfl, hΦ, by ring, by simp only [zero_smul]⟩
  · have hq_norm : ‖q‖ = ρtr := mul_right_cancel₀ (norm_pos_iff.mpr hdot).ne' (by linarith)
    have hcol := eq_smul_of_inner_eq_norm_mul
      (norm_ne_zero_iff.mp (by rw [hq_norm]; exact hρ.ne')) (by linarith)
    refine ⟨‖ε_p_dot‖ / ρtr, div_nonneg (norm_nonneg _) hρ.le, hΦ,
      by rw [yieldFunction_def, hq_norm, sub_self, mul_zero], ?_⟩
    rwa [hq_norm] at hcol

/-- For `0 < ρtr`, global minimization of `rateObjective` is equivalent to `IsKuhnTucker`. -/
theorem isMinimizer_rateObjective_iff_isKuhnTucker {q : Matrix ι ι ℝ} {ρtr : ℝ} (hρ : 0 < ρtr)
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ} :
    (∀ ε' p', rateObjective q ρtr ε_p_dot p_dot ≤ rateObjective q ρtr ε' p') ↔
      IsKuhnTucker q ρtr ε_p_dot p_dot :=
  ⟨isKuhnTucker_of_isMinimizer_rateObjective hρ, fun h ↦ h.isMinimizer_rateObjective hρ.le⟩

/-- For `0 < ρtr`, `IsKuhnTucker` matches `p_dot = ‖ε_p_dot‖ ∧ q ∈ ρtr • signSet ε_p_dot`. -/
theorem isKuhnTucker_iff_mem_smul_signSet {q : Matrix ι ι ℝ} {ρtr : ℝ} (hρ : 0 < ρtr)
    {ε_p_dot : Matrix ι ι ℝ} {p_dot : ℝ} :
    IsKuhnTucker q ρtr ε_p_dot p_dot ↔ p_dot = ‖ε_p_dot‖ ∧ q ∈ ρtr • signSet ε_p_dot := by
  refine ⟨fun h ↦ ⟨h.1, IsKuhnTucker.mem_smul_signSet hρ.le h⟩, fun ⟨hp_eq, hmem⟩ ↦ ⟨hp_eq, ?_⟩⟩
  by_cases hdot : ε_p_dot = 0
  · subst hdot
    exact ⟨0, le_rfl, sub_nonpos.mpr ((mem_smul_signSet_zero_iff hρ.le).mp hmem), by ring,
      by simp only [zero_smul]⟩
  · rw [mem_smul_signSet_of_ne_zero_iff hdot] at hmem
    have hdot_pos : 0 < ‖ε_p_dot‖ := norm_pos_iff.mpr hdot
    have hq_norm : ‖q‖ = ρtr := by
      rw [hmem, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hdot_pos.le),
        div_mul_cancel₀ _ hdot_pos.ne']
    refine ⟨‖ε_p_dot‖ / ρtr, div_nonneg hdot_pos.le hρ.le,
      by rw [yieldFunction_def, hq_norm, sub_self],
      by rw [yieldFunction_def, hq_norm, sub_self, mul_zero], ?_⟩
    rw [hmem, smul_smul]; conv_lhs => rw [← one_smul ℝ ε_p_dot]
    congr 1; field_simp [hρ.ne', hdot_pos.ne']

end RateKKT

section IncrementalProblem

section DissipationDist

variable {ι : Type*} [Fintype ι]

/-- Dissipation distance `D((ε_p0, p_0), (ε_p, p)) = Δ(ε_p - ε_p0, p - p_0)`. -/
noncomputable def dissipationDistance (ε_p0 : Matrix ι ι ℝ) (p_0 : ℝ) (ε_p : Matrix ι ι ℝ)
    (p : ℝ) : EReal :=
  dissipationPotential (ε_p - ε_p0) (p - p_0)

theorem dissipationDistance_def (ε_p0 : Matrix ι ι ℝ) (p_0 : ℝ) (ε_p : Matrix ι ι ℝ) (p : ℝ) :
    dissipationDistance ε_p0 p_0 ε_p p = dissipationPotential (ε_p - ε_p0) (p - p_0) := by rfl

@[simp] theorem dissipationDistance_self (ε_p : Matrix ι ι ℝ) (p : ℝ) :
    dissipationDistance ε_p p ε_p p = 0 := by
  rw [dissipationDistance_def, sub_self, sub_self,
    dissipationPotential_of_le (norm_zero (E := Matrix ι ι ℝ)).le]

/-- `dissipationDistance` is nonnegative. -/
theorem dissipationDistance_nonneg (ε_p0 : Matrix ι ι ℝ) (p_0 : ℝ) (ε_p : Matrix ι ι ℝ) (p : ℝ) :
    0 ≤ dissipationDistance ε_p0 p_0 ε_p p := dissipationPotential_nonneg _ _

/-- Triangle inequality for `dissipationDistance`. -/
theorem dissipationDistance_triangle (ε₀ ε₁ ε₂ : Matrix ι ι ℝ) (p₀ p₁ p₂ : ℝ) :
    dissipationDistance ε₀ p₀ ε₂ p₂ ≤
      dissipationDistance ε₀ p₀ ε₁ p₁ + dissipationDistance ε₁ p₁ ε₂ p₂ := by
  rw [dissipationDistance_def, show ε₂ - ε₀ = (ε₁ - ε₀) + (ε₂ - ε₁) by abel,
    show p₂ - p₀ = (p₁ - p₀) + (p₂ - p₁) by ring]
  exact dissipationPotential_add_le _ _ _ _

end DissipationDist

section NormSignHelpers

variable {ι : Type*} [Fintype ι]

private lemma hasDerivAt_norm_add_smul_zero {d δ : Matrix ι ι ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ‖d + t • δ‖) (‖d‖⁻¹ * ⟪d, δ⟫_ℝ) 0 := by
  have hfun : (fun t : ℝ ↦ ‖d + t • δ‖) =
      fun t : ℝ ↦ Real.sqrt (‖d‖ ^ 2 + (2 * ⟪d, δ⟫_ℝ) * t + ‖δ‖ ^ 2 * t ^ 2) := by
    ext t; rw [← Real.sqrt_sq (norm_nonneg (d + t • δ)), norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, frobenius_inner_smul_right_real, mul_pow, sq_abs]; ring_nf
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ ‖d‖ ^ 2 + (2 * ⟪d, δ⟫_ℝ) * t) (2 * ⟪d, δ⟫_ℝ) 0 := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪d, δ⟫_ℝ)).const_add _
  have hquad : HasDerivAt (fun t : ℝ ↦ ‖δ‖ ^ 2 * t ^ 2) 0 0 := by
    convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖δ‖ ^ 2) using 1; norm_num
  have hpoly : HasDerivAt (fun t : ℝ ↦ ‖d‖ ^ 2 + (2 * ⟪d, δ⟫_ℝ) * t + ‖δ‖ ^ 2 * t ^ 2)
      (2 * ⟪d, δ⟫_ℝ) 0 := by simpa only [add_zero] using hlin.fun_add hquad
  have hpos : ‖d‖ ^ 2 + (2 * ⟪d, δ⟫_ℝ) * (0 : ℝ) + ‖δ‖ ^ 2 * (0 : ℝ) ^ 2 ≠ 0 := by
    rw [mul_zero, add_zero, zero_pow (by norm_num), mul_zero, add_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hsqrt := hpoly.sqrt hpos
  rwa [show (2 * ⟪d, δ⟫_ℝ) / (2 * Real.sqrt (‖d‖ ^ 2 + 2 * ⟪d, δ⟫_ℝ * 0 + ‖δ‖ ^ 2 * 0 ^ 2)) =
    ‖d‖⁻¹ * ⟪d, δ⟫_ℝ by rw [mul_zero, add_zero, zero_pow (by norm_num), mul_zero, add_zero,
      Real.sqrt_sq (norm_nonneg d), div_eq_inv_mul, mul_inv]; ring] at hsqrt

private lemma inner_le_mul_norm_sub_of_mem_smul_signSet {r : ℝ} (hr : 0 ≤ r)
    {d q : Matrix ι ι ℝ} (δ : Matrix ι ι ℝ) (hmem : q ∈ r • signSet d) :
    ⟪q, δ⟫_ℝ ≤ r * (‖d + δ‖ - ‖d‖) := by
  by_cases hd : d = 0
  · subst hd; rw [zero_add, norm_zero, sub_zero]
    exact (real_inner_le_norm q δ).trans
      (mul_le_mul_of_nonneg_right ((mem_smul_signSet_zero_iff hr).mp hmem) (norm_nonneg δ))
  · rw [mem_smul_signSet_of_ne_zero_iff hd] at hmem
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hcs : ‖d‖ ^ 2 + ⟪d, δ⟫_ℝ ≤ ‖d‖ * ‖d + δ‖ := by
      have h1 := real_inner_le_norm d (d + δ)
      rwa [inner_add_right, real_inner_self_eq_norm_sq] at h1
    have hmul : ‖d‖ * (‖d‖ + ‖d‖⁻¹ * ⟪d, δ⟫_ℝ) ≤ ‖d‖ * ‖d + δ‖ := by
      calc ‖d‖ * (‖d‖ + ‖d‖⁻¹ * ⟪d, δ⟫_ℝ) = ‖d‖ ^ 2 + ⟪d, δ⟫_ℝ := by field_simp [hd_pos.ne']
        _ ≤ ‖d‖ * ‖d + δ‖ := hcs
    have hdiv := (mul_le_mul_iff_right₀ hd_pos).mp hmul
    rw [hmem, frobenius_inner_smul_left_real, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hdiv]) hr

end NormSignHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Time-incremental minimization objective `ψ(ε, ε_p, p) + D((ε_pn, p_n), (ε_p, p))`. -/
noncomputable def incrementalObj (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) (p_n : ℝ)
    (ε_p : Matrix ι ι ℝ) (p : ℝ) : EReal :=
  (freeEnergy K μ β ρ ε ε_p p : EReal) + dissipationDistance ε_pn p_n ε_p p

theorem incrementalObj_def (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) (p_n : ℝ)
    (ε_p : Matrix ι ι ℝ) (p : ℝ) :
    incrementalObj K μ β ρ ε ε_pn p_n ε_p p =
      (freeEnergy K μ β ρ ε ε_p p : EReal) + dissipationDistance ε_pn p_n ε_p p := by rfl

/-- Reduced time-incremental objective obtained by substituting `p = p_n + ‖ε_p - ε_pn‖`. -/
noncomputable def incrementalReducedObj (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ)
    (p_n : ℝ) (ε_p : Matrix ι ι ℝ) : ℝ :=
  freeEnergy K μ β ρ ε ε_p (p_n + ‖ε_p - ε_pn‖)

theorem incrementalReducedObj_def (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) (p_n : ℝ)
    (ε_p : Matrix ι ι ℝ) :
    incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p =
      freeEnergy K μ β ρ ε ε_p (p_n + ‖ε_p - ε_pn‖) := by rfl

/-- Closed-form `p`-minimization: for fixed `ε_p` and `0 ≤ ρ (tr ε)`, `p_n + ‖ε_p - ε_pn‖`
minimizes `incrementalObj ... ε_p p` (and uniquely so when `0 < ρ (tr ε)`). -/
theorem incrementalObj_p_min (K μ β : ℝ) {ρ : ℝ → ℝ} {ε ε_pn : Matrix ι ι ℝ} {p_n : ℝ}
    (hρ : 0 ≤ ρ ε.trace) (ε_p : Matrix ι ι ℝ) :
    (∀ p, (incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p : EReal) ≤
      incrementalObj K μ β ρ ε ε_pn p_n ε_p p) ∧
    (0 < ρ ε.trace → ∀ p,
      (∀ p', incrementalObj K μ β ρ ε ε_pn p_n ε_p p ≤
        incrementalObj K μ β ρ ε ε_pn p_n ε_p p') →
      p = p_n + ‖ε_p - ε_pn‖) := by
  refine ⟨fun p ↦ ?_, fun hρ_pos p hp_min ↦ ?_⟩
  · by_cases hle : ‖ε_p - ε_pn‖ ≤ p - p_n
    · rw [incrementalObj_def, dissipationDistance_def, dissipationPotential_of_le hle, add_zero,
        incrementalReducedObj_def, EReal.coe_le_coe_iff, freeEnergy_def, freeEnergy_def]
      linarith [mul_le_mul_of_nonneg_left (show p_n + ‖ε_p - ε_pn‖ ≤ p by linarith) hρ]
    · rw [incrementalObj_def, dissipationDistance_def,
        dissipationPotential_of_lt (lt_of_not_ge hle), EReal.coe_add_top]; exact le_top
  · have hstar : incrementalObj K μ β ρ ε ε_pn p_n ε_p (p_n + ‖ε_p - ε_pn‖) =
        (incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p : EReal) := by
      rw [incrementalObj_def, dissipationDistance_def,
        dissipationPotential_of_le (by simp only [add_sub_cancel_left, le_refl]), add_zero,
        incrementalReducedObj_def]
    have hle_star := hp_min (p_n + ‖ε_p - ε_pn‖); rw [hstar] at hle_star
    by_cases hle : ‖ε_p - ε_pn‖ ≤ p - p_n
    · rw [incrementalObj_def, dissipationDistance_def, dissipationPotential_of_le hle, add_zero,
        incrementalReducedObj_def, EReal.coe_le_coe_iff, freeEnergy_def, freeEnergy_def] at hle_star
      exact le_antisymm (le_of_mul_le_mul_left (by linarith) hρ_pos) (by linarith)
    · rw [incrementalObj_def, dissipationDistance_def,
        dissipationPotential_of_lt (lt_of_not_ge hle), EReal.coe_add_top] at hle_star
      exact absurd hle_star (not_le_of_gt (EReal.coe_lt_top _))

private lemma incrementalReducedObj_sub_eq (K μ β : ℝ) (ρ : ℝ → ℝ)
    (ε ε_pn ε_p δ : Matrix ι ι ℝ) (p_n : ℝ) :
    incrementalReducedObj K μ β ρ ε ε_pn p_n (ε_p + δ) -
        incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p =
      ρ ε.trace * (‖ε_p - ε_pn + δ‖ - ‖ε_p - ε_pn‖) -
        ⟪(2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p, δ⟫_ℝ +
        (μ + β / 2) * ‖δ‖ ^ 2 := by
  simp only [incrementalReducedObj_def, freeEnergy_def]
  have h1 : ‖Elasticity.deviatoric ε - (ε_p + δ)‖ ^ 2 =
      ‖Elasticity.deviatoric ε - ε_p‖ ^ 2 - 2 * ⟪Elasticity.deviatoric ε - ε_p, δ⟫_ℝ + ‖δ‖ ^ 2 := by
    rw [show Elasticity.deviatoric ε - (ε_p + δ) = (Elasticity.deviatoric ε - ε_p) - δ by abel,
      norm_sub_sq_real]
  have hq : ⟪(2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p, δ⟫_ℝ =
      2 * μ * ⟪Elasticity.deviatoric ε - ε_p, δ⟫_ℝ - β * ⟪ε_p, δ⟫_ℝ := by
    rw [inner_sub_left, frobenius_inner_smul_left_real, frobenius_inner_smul_left_real]
  rw [h1, norm_add_sq_real ε_p δ, show ε_p + δ - ε_pn = ε_p - ε_pn + δ by abel, hq]; ring

/-- Subdifferential characterization (Eq. (3.16)) of global minimizers of
`incrementalReducedObj`: for `0 < μ`, `0 ≤ β`, and `0 ≤ ρ (tr ε)`, `ε_p` globally minimizes
`incrementalReducedObj` iff `(2 * μ) • (dev ε - ε_p) - β • ε_p ∈ ρ(tr ε) • signSet (ε_p - ε_pn)`. -/
theorem isMinimizer_incrementalReducedObj_iff {K μ β : ℝ} {ρ : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) {ε ε_pn : Matrix ι ι ℝ} (hρ : 0 ≤ ρ ε.trace)
    {p_n : ℝ} {ε_p : Matrix ι ι ℝ} :
    (∀ ε', incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p ≤
        incrementalReducedObj K μ β ρ ε ε_pn p_n ε') ↔
      (2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p ∈
        (ρ ε.trace) • signSet (ε_p - ε_pn) := by
  let q := (2 * μ) • (Elasticity.deviatoric ε - ε_p) - β • ε_p
  let d := ε_p - ε_pn
  refine ⟨fun hmin ↦ ?_, fun hmem ε' ↦ ?_⟩
  · by_cases hd : d = 0
    · have hd' : ε_p - ε_pn = 0 := hd
      rw [hd', mem_smul_signSet_zero_iff hρ]
      have hineq : ∀ (t : ℝ) (δ : Matrix ι ι ℝ), 0 < t →
          ⟪q, δ⟫_ℝ ≤ ρ ε.trace * ‖δ‖ + t * ((μ + β / 2) * ‖δ‖ ^ 2) := by
        intro t δ ht
        have hstep := sub_nonneg.mpr (hmin (ε_p + t • δ))
        rw [incrementalReducedObj_sub_eq, hd', zero_add, norm_zero, sub_zero,
          norm_smul, Real.norm_of_nonneg ht.le, frobenius_inner_smul_right_real, mul_pow] at hstep
        have hfact : 0 ≤ t * (ρ ε.trace * ‖δ‖ - ⟪q, δ⟫_ℝ + t * ((μ + β / 2) * ‖δ‖ ^ 2)) := by
          change 0 ≤ ρ ε.trace * (t * ‖δ‖) - t * ⟪q, δ⟫_ℝ +
            (μ + β / 2) * (t ^ 2 * ‖δ‖ ^ 2) at hstep; linarith [hstep]
        linarith [nonneg_of_mul_nonneg_right hfact ht]
      by_contra hnot
      have hgt : ρ ε.trace < ‖q‖ := lt_of_not_ge hnot
      have hq_pos : 0 < ‖q‖ := lt_of_le_of_lt hρ hgt
      have hdiff_pos : 0 < ‖q‖ * (‖q‖ - ρ ε.trace) := mul_pos hq_pos (sub_pos.mpr hgt)
      have hcoeff_pos : 0 < (μ + β / 2) * ‖q‖ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hq_pos)
      have hspec := hineq ((‖q‖ * (‖q‖ - ρ ε.trace)) / (2 * ((μ + β / 2) * ‖q‖ ^ 2))) q
        (div_pos hdiff_pos (by positivity))
      rw [real_inner_self_eq_norm_sq, show (‖q‖ * (‖q‖ - ρ ε.trace)) /
        (2 * ((μ + β / 2) * ‖q‖ ^ 2)) * ((μ + β / 2) * ‖q‖ ^ 2) =
        (‖q‖ * (‖q‖ - ρ ε.trace)) / 2 by field_simp [hcoeff_pos.ne']] at hspec
      linarith [hspec, hdiff_pos]
    · have hinner_zero : ∀ δ : Matrix ι ι ℝ, ⟪(ρ ε.trace * ‖d‖⁻¹) • d - q, δ⟫_ℝ = 0 := by
        intro δ
        let g : ℝ → ℝ := fun t ↦ incrementalReducedObj K μ β ρ ε ε_pn p_n (ε_p + t • δ) -
          incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p
        have hg_min : IsLocalMin g 0 := Filter.Eventually.of_forall fun t ↦ by
          dsimp [g]; rw [zero_smul, add_zero, sub_self]; exact sub_nonneg.mpr (hmin (ε_p + t • δ))
        have hg_fun : g = fun t : ℝ ↦
            ρ ε.trace * (‖d + t • δ‖ - ‖d‖) - ⟪q, δ⟫_ℝ * t + (μ + β / 2) * ‖δ‖ ^ 2 * t ^ 2 := by
          ext t; change incrementalReducedObj K μ β ρ ε ε_pn p_n (ε_p + t • δ) -
            incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p = _
          rw [incrementalReducedObj_sub_eq, norm_smul, Real.norm_eq_abs,
            frobenius_inner_smul_right_real, mul_pow, sq_abs]; ring
        have hd1 := ((hasDerivAt_norm_add_smul_zero (δ := δ) hd).sub_const ‖d‖).const_mul
          (ρ ε.trace)
        have hd2 : HasDerivAt (fun t : ℝ ↦ ⟪q, δ⟫_ℝ * t) ⟪q, δ⟫_ℝ 0 := by
          simpa only [mul_one, id_eq] using (hasDerivAt_id (0 : ℝ)).const_mul ⟪q, δ⟫_ℝ
        have hd3 : HasDerivAt (fun t : ℝ ↦ (μ + β / 2) * ‖δ‖ ^ 2 * t ^ 2) 0 0 := by
          convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((μ + β / 2) * ‖δ‖ ^ 2) using 1; norm_num
        have hg_deriv : HasDerivAt g (ρ ε.trace * (‖d‖⁻¹ * ⟪d, δ⟫_ℝ) - ⟪q, δ⟫_ℝ) 0 := by
          rw [hg_fun]; simpa only [add_zero] using (hd1.fun_sub hd2).fun_add hd3
        have h0 := hg_min.hasDerivAt_eq_zero hg_deriv
        rw [inner_sub_left, frobenius_inner_smul_left_real, mul_assoc]; exact h0
      have hdiff0 := hinner_zero ((ρ ε.trace * ‖d‖⁻¹) • d - q)
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff0
      dsimp only [q] at hdiff0
      exact (mem_smul_signSet_of_ne_zero_iff hd).mpr (by rw [← hdiff0, div_eq_mul_inv])
  · rw [show ε' = ε_p + (ε' - ε_p) by abel, ← sub_nonneg, incrementalReducedObj_sub_eq]
    have hgrad_le := inner_le_mul_norm_sub_of_mem_smul_signSet hρ (ε' - ε_p) hmem
    have hquad : 0 ≤ (μ + β / 2) * ‖ε' - ε_p‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith [hgrad_le, hquad]

/-- Exact closed-form plastic strain update solving Eq. (3.16). -/
noncomputable def exactPlasticUpdate (μ β : ℝ) (ρ : ℝ → ℝ)
    (ε ε_pn : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let w := (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn
  ε_pn + (max 0 (‖w‖ - ρ ε.trace) / (2 * μ + β)) • radialSign w

theorem exactPlasticUpdate_def (μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) :
    exactPlasticUpdate μ β ρ ε ε_pn =
      let w := (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn
      ε_pn + (max 0 (‖w‖ - ρ ε.trace) / (2 * μ + β)) • radialSign w := by rfl

/-- Exact condensed incremental energy `inf_{ε_p, p} (ψ(ε, ε_p, p) + D((ε_pn, p_n), (ε_p, p)))`. -/
noncomputable def exactCondensedEnergy (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ)
    (p_n : ℝ) : ℝ :=
  let w := (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn
  (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_pn‖ ^ 2 +
    ρ ε.trace * p_n + (β / 2) * ‖ε_pn‖ ^ 2 -
    (1 / (2 * (2 * μ + β))) * (max 0 (‖w‖ - ρ ε.trace)) ^ 2

theorem exactCondensedEnergy_def (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) (p_n : ℝ) :
    exactCondensedEnergy K μ β ρ ε ε_pn p_n =
      let w := (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn
      (K / 2) * ε.trace ^ 2 + μ * ‖Elasticity.deviatoric ε - ε_pn‖ ^ 2 +
        ρ ε.trace * p_n + (β / 2) * ‖ε_pn‖ ^ 2 -
        (1 / (2 * (2 * μ + β))) * (max 0 (‖w‖ - ρ ε.trace)) ^ 2 := by rfl

/-- `exactPlasticUpdate` satisfies the subdifferential condition (Eq. (3.16)) whenever `0 < μ`,
`0 ≤ β`, and `0 ≤ ρ (tr ε)`. -/
theorem exactPlasticUpdate_mem_subdiff {μ β : ℝ} {ρ : ℝ → ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    {ε ε_pn : Matrix ι ι ℝ} (hρ : 0 ≤ ρ ε.trace) :
    (2 * μ) • (Elasticity.deviatoric ε - exactPlasticUpdate μ β ρ ε ε_pn) -
        β • exactPlasticUpdate μ β ρ ε ε_pn ∈
      (ρ ε.trace) • signSet (exactPlasticUpdate μ β ρ ε ε_pn - ε_pn) := by
  let w : Matrix ι ι ℝ := (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn
  let c : ℝ := 2 * μ + β
  have hc : 0 < c := by dsimp [c]; linarith
  have hlhs : (2 * μ) • (Elasticity.deviatoric ε - exactPlasticUpdate μ β ρ ε ε_pn) -
      β • exactPlasticUpdate μ β ρ ε ε_pn = w - c • (exactPlasticUpdate μ β ρ ε ε_pn - ε_pn) := by
    rw [exactPlasticUpdate_def]; simp only [w, c, add_sub_cancel_left, smul_sub, smul_add, add_smul]
    abel
  rw [hlhs, exactPlasticUpdate_def]; dsimp only; rw [add_sub_cancel_left]
  change w - c • ((max 0 (‖w‖ - ρ ε.trace) / c) • radialSign w) ∈
    (ρ ε.trace) • signSet ((max 0 (‖w‖ - ρ ε.trace) / c) • radialSign w)
  by_cases hle : ‖w‖ ≤ ρ ε.trace
  · rw [max_eq_left (sub_nonpos.mpr hle), zero_div, zero_smul, smul_zero, sub_zero]
    exact (mem_smul_signSet_zero_iff hρ).mpr hle
  · have hlt : ρ ε.trace < ‖w‖ := lt_of_not_ge hle
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt hρ hlt).ne'
    have hpos : 0 < max 0 (‖w‖ - ρ ε.trace) / c := div_pos (lt_max_of_lt_right (sub_pos.mpr hlt)) hc
    have hmax := max_eq_right (sub_pos.mpr hlt).le
    let x := (max 0 (‖w‖ - ρ ε.trace) / c) • radialSign w
    have hx_ne : x ≠ 0 := by
      dsimp [x]; rw [radialSign_of_ne_zero hw_ne]
      exact smul_ne_zero hpos.ne' (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)) hw_ne)
    rw [mem_smul_signSet_of_ne_zero_iff hx_ne]
    have hx_norm : ‖x‖ = (‖w‖ - ρ ε.trace) / c := by
      dsimp [x]; rw [hmax, radialSign_of_ne_zero hw_ne, norm_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hlt).le hc.le),
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]
    have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    have hxw : w - c • x = (ρ ε.trace / ‖w‖) • w := by
      dsimp [x]; rw [hmax, radialSign_of_ne_zero hw_ne, smul_smul, smul_smul,
        mul_div_cancel₀ _ hc.ne']
      conv_lhs => arg 1; rw [← one_smul ℝ w]
      rw [← sub_smul]; congr 1; field_simp [hw_norm_ne]; ring
    have hrhs : (ρ ε.trace / ‖x‖) • x = (ρ ε.trace / ‖w‖) • w := by
      dsimp [x]; rw [hx_norm, hmax, radialSign_of_ne_zero hw_ne, smul_smul, smul_smul]
      congr 1; field_simp [hc.ne', hw_norm_ne, (sub_pos.mpr hlt).ne']
    rw [hxw, hrhs]

/-- Exact evaluation of `incrementalReducedObj` at `exactPlasticUpdate` equals
`exactCondensedEnergy` whenever `0 < 2 * μ + β` and `0 ≤ ρ (tr ε)`. -/
theorem incrementalReducedObj_exactPlasticUpdate (K : ℝ) {μ β : ℝ} {ρ : ℝ → ℝ}
    (hμβ : 0 < 2 * μ + β) {ε ε_pn : Matrix ι ι ℝ} (hρ : 0 ≤ ρ ε.trace) (p_n : ℝ) :
    incrementalReducedObj K μ β ρ ε ε_pn p_n (exactPlasticUpdate μ β ρ ε ε_pn) =
      exactCondensedEnergy K μ β ρ ε ε_pn p_n := by
  let w : Matrix ι ι ℝ := (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn
  let c : ℝ := 2 * μ + β
  let s : ℝ := max 0 (‖w‖ - ρ ε.trace) / c
  let x : Matrix ι ι ℝ := s • radialSign w
  rw [incrementalReducedObj_def, freeEnergy_def, show exactPlasticUpdate μ β ρ ε ε_pn = ε_pn + x
      from rfl, add_sub_cancel_left]
  have hdev : ‖Elasticity.deviatoric ε - (ε_pn + x)‖ ^ 2 =
      ‖Elasticity.deviatoric ε - ε_pn‖ ^ 2 -
        2 * ⟪Elasticity.deviatoric ε - ε_pn, x⟫_ℝ + ‖x‖ ^ 2 := by
    rw [show Elasticity.deviatoric ε - (ε_pn + x) = (Elasticity.deviatoric ε - ε_pn) - x by abel,
      norm_sub_sq_real]
  have hw_inner : ⟪w, x⟫_ℝ = 2 * μ * ⟪Elasticity.deviatoric ε - ε_pn, x⟫_ℝ - β * ⟪ε_pn, x⟫_ℝ := by
    dsimp [w]; rw [inner_sub_left, frobenius_inner_smul_left_real, frobenius_inner_smul_left_real]
  have hquad : (c / 2) * ‖x‖ ^ 2 + ρ ε.trace * ‖x‖ - ⟪w, x⟫_ℝ =
      -(1 / (2 * c)) * (max 0 (‖w‖ - ρ ε.trace)) ^ 2 := by
    by_cases hle : ‖w‖ ≤ ρ ε.trace
    · have hm := max_eq_left (sub_nonpos.mpr hle)
      rw [show x = 0 by simp only [x, s, hm, zero_div, zero_smul], norm_zero, inner_zero_right, hm]
      ring
    · have hlt : ρ ε.trace < ‖w‖ := lt_of_not_ge hle
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt hρ hlt).ne'
      have hm := max_eq_right (sub_pos.mpr hlt).le
      have hx_norm : ‖x‖ = s := by
        dsimp [x]; rw [radialSign_of_ne_zero hw_ne, norm_smul, norm_smul,
          Real.norm_of_nonneg (div_nonneg (le_max_left _ _) hμβ.le),
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]
      have hwx : ⟪w, x⟫_ℝ = s * ‖w‖ := by
        dsimp [x]; rw [radialSign_of_ne_zero hw_ne, smul_smul, frobenius_inner_smul_right_real,
          real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hw_ne]
      rw [hx_norm, hwx]; dsimp [s]; rw [hm]; field_simp [hμβ.ne']; ring
  rw [hdev, norm_add_sq_real ε_pn x, exactCondensedEnergy_def]; dsimp only
  linarith [hw_inner, hquad, show c = 2 * μ + β from rfl]

/-- For `0 < μ`, `0 ≤ β`, and `0 ≤ ρ (tr ε)`, `exactPlasticUpdate` is the unique global
minimizer of `incrementalReducedObj`. -/
theorem exactPlasticUpdate_isUniqueMinimizer (K : ℝ) {μ β : ℝ} {ρ : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) {ε ε_pn : Matrix ι ι ℝ} (hρ : 0 ≤ ρ ε.trace) (p_n : ℝ) :
    (∀ ε', incrementalReducedObj K μ β ρ ε ε_pn p_n (exactPlasticUpdate μ β ρ ε ε_pn) ≤
        incrementalReducedObj K μ β ρ ε ε_pn p_n ε') ∧
      (∀ ε', (∀ ε'', incrementalReducedObj K μ β ρ ε ε_pn p_n ε' ≤
          incrementalReducedObj K μ β ρ ε ε_pn p_n ε'') →
        ε' = exactPlasticUpdate μ β ρ ε ε_pn) := by
  have hsub := exactPlasticUpdate_mem_subdiff (ε_pn := ε_pn) hμ hβ hρ
  refine ⟨(isMinimizer_incrementalReducedObj_iff hμ hβ hρ).mpr hsub, fun ε' hε' ↦ ?_⟩
  by_contra hne
  let εstar := exactPlasticUpdate μ β ρ ε ε_pn; let δ := ε' - εstar
  have hdiff := incrementalReducedObj_sub_eq K μ β ρ ε ε_pn εstar δ p_n
  have hgrad := inner_le_mul_norm_sub_of_mem_smul_signSet hρ δ hsub
  have hquad : 0 < (μ + β / 2) * ‖δ‖ ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hstrict : incrementalReducedObj K μ β ρ ε ε_pn p_n εstar <
      incrementalReducedObj K μ β ρ ε ε_pn p_n ε' := by
    rw [show ε' = εstar + δ by dsimp [δ]; abel]; linarith [hdiff, hgrad, hquad]
  exact (not_le_of_gt hstrict) (hε' εstar)

/-- `exactCondensedEnergy` is the global lower bound (attained at `exactPlasticUpdate`) of
`incrementalReducedObj`. -/
theorem exactCondensedEnergy_le_incrementalReducedObj (K : ℝ) {μ β : ℝ} {ρ : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) {ε ε_pn : Matrix ι ι ℝ} (hρ : 0 ≤ ρ ε.trace) (p_n : ℝ)
    (ε' : Matrix ι ι ℝ) :
    exactCondensedEnergy K μ β ρ ε ε_pn p_n ≤
      incrementalReducedObj K μ β ρ ε ε_pn p_n ε' := by
  rw [← incrementalReducedObj_exactPlasticUpdate K (by linarith) hρ p_n]
  exact (exactPlasticUpdate_isUniqueMinimizer K hμ hβ hρ p_n).1 ε'

/-- `exactCondensedEnergy` bounds the full two-variable `incrementalObj` from below and is attained
at `(exactPlasticUpdate ..., p_n + ‖exactPlasticUpdate ... - ε_pn‖)`. -/
theorem exactCondensedEnergy_le_incrementalObj (K : ℝ) {μ β : ℝ} {ρ : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 ≤ β) {ε ε_pn : Matrix ι ι ℝ} (hρ : 0 ≤ ρ ε.trace) (p_n : ℝ) :
    (∀ ε_p p, (exactCondensedEnergy K μ β ρ ε ε_pn p_n : EReal) ≤
        incrementalObj K μ β ρ ε ε_pn p_n ε_p p) ∧
      incrementalObj K μ β ρ ε ε_pn p_n (exactPlasticUpdate μ β ρ ε ε_pn)
        (p_n + ‖exactPlasticUpdate μ β ρ ε ε_pn - ε_pn‖) =
          (exactCondensedEnergy K μ β ρ ε ε_pn p_n : EReal) := by
  refine ⟨fun ε_p p ↦ ?_, ?_⟩
  · calc (exactCondensedEnergy K μ β ρ ε ε_pn p_n : EReal)
        ≤ (incrementalReducedObj K μ β ρ ε ε_pn p_n ε_p : EReal) :=
          EReal.coe_le_coe_iff.mpr
            (exactCondensedEnergy_le_incrementalReducedObj K hμ hβ hρ p_n ε_p)
    _ ≤ incrementalObj K μ β ρ ε ε_pn p_n ε_p p := (incrementalObj_p_min K μ β hρ ε_p).1 p
  · rw [incrementalObj_def, dissipationDistance_def,
      dissipationPotential_of_le (by simp only [add_sub_cancel_left, le_refl]), add_zero,
      ← incrementalReducedObj_def, incrementalReducedObj_exactPlasticUpdate K (by linarith) hρ p_n]

/-- Paper incremental plastic strain update (Eq. (3.17)), omitting `- β • ε_pn` inside the
deviatoric driving term. -/
noncomputable def paperPlasticUpdate15 (μ β : ℝ) (ρ : ℝ → ℝ)
    (ε ε_pn : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let d := Elasticity.deviatoric ε - ε_pn
  ε_pn + (max 0 (2 * μ * ‖d‖ - ρ ε.trace) / (2 * μ + β)) • radialSign d

theorem paperPlasticUpdate15_def (μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) :
    paperPlasticUpdate15 μ β ρ ε ε_pn =
      let d := Elasticity.deviatoric ε - ε_pn
      ε_pn + (max 0 (2 * μ * ‖d‖ - ρ ε.trace) / (2 * μ + β)) • radialSign d := by rfl

/-- Paper condensed incremental energy (Eq. (3.19)), omitting `- β • ε_pn` and the additive
constant `(β / 2) * ‖ε_pn‖ ^ 2`. -/
noncomputable def paperCondensedEnergy17 (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ)
    (p_n : ℝ) : ℝ :=
  let d := Elasticity.deviatoric ε - ε_pn
  (K / 2) * ε.trace ^ 2 + μ * ‖d‖ ^ 2 + ρ ε.trace * p_n -
    (1 / (2 * (2 * μ + β))) * (max 0 (2 * μ * ‖d‖ - ρ ε.trace)) ^ 2

theorem paperCondensedEnergy17_def (K μ β : ℝ) (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) (p_n : ℝ) :
    paperCondensedEnergy17 K μ β ρ ε ε_pn p_n =
      let d := Elasticity.deviatoric ε - ε_pn
      (K / 2) * ε.trace ^ 2 + μ * ‖d‖ ^ 2 + ρ ε.trace * p_n -
        (1 / (2 * (2 * μ + β))) * (max 0 (2 * μ * ‖d‖ - ρ ε.trace)) ^ 2 := by rfl

/-- When `ε_pn = 0` or `β = 0` (with `0 < μ`), `exactPlasticUpdate` coincides with
`paperPlasticUpdate15`. -/
theorem exactPlasticUpdate_eq_paperPlasticUpdate15 {μ β : ℝ} (hμ : 0 < μ) (ρ : ℝ → ℝ)
    (ε ε_pn : Matrix ι ι ℝ) (hzero : ε_pn = 0 ∨ β = 0) :
    exactPlasticUpdate μ β ρ ε ε_pn = paperPlasticUpdate15 μ β ρ ε ε_pn := by
  have hw_eq : (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn =
      (2 * μ) • (Elasticity.deviatoric ε - ε_pn) := by
    rcases hzero with rfl | rfl <;> simp only [sub_zero, smul_zero, zero_smul]
  rw [exactPlasticUpdate_def, paperPlasticUpdate15_def]; dsimp only
  rw [hw_eq, norm_smul, Real.norm_of_nonneg (by linarith), radialSign_smul_of_pos (by linarith)]

/-- When `ε_pn = 0` or `β = 0` (with `0 ≤ μ`), `exactCondensedEnergy` equals
`paperCondensedEnergy17 + (β / 2) * ‖ε_pn‖ ^ 2`. -/
theorem exactCondensedEnergy_eq_paperCondensedEnergy17_add (K : ℝ) {μ β : ℝ} (hμ : 0 ≤ μ)
    (ρ : ℝ → ℝ) (ε ε_pn : Matrix ι ι ℝ) (p_n : ℝ) (hzero : ε_pn = 0 ∨ β = 0) :
    exactCondensedEnergy K μ β ρ ε ε_pn p_n =
      paperCondensedEnergy17 K μ β ρ ε ε_pn p_n + (β / 2) * ‖ε_pn‖ ^ 2 := by
  have hw_eq : (2 * μ) • (Elasticity.deviatoric ε - ε_pn) - β • ε_pn =
      (2 * μ) • (Elasticity.deviatoric ε - ε_pn) := by
    rcases hzero with rfl | rfl <;> simp only [sub_zero, smul_zero, zero_smul]
  rw [exactCondensedEnergy_def, paperCondensedEnergy17_def]; dsimp only
  rw [hw_eq, norm_smul, Real.norm_of_nonneg (by linarith)]; ring

end IncrementalProblem

section ErratumCounterexample

/-- Unit-norm diagonal symmetric trace-free 3×3 matrix `diag(1/√2, -1/√2, 0)`. -/
noncomputable def erratum1Strain : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 / Real.sqrt 2 : ℝ)
    else if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℝ)
    else 0

theorem erratum1Strain_def :
    erratum1Strain =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then (1 / Real.sqrt 2 : ℝ)
        else if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℝ)
        else 0 := by rfl

theorem isSymmTraceFree_erratum1Strain : IsSymmTraceFree erratum1Strain := by
  rw [isSymmTraceFree_iff]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [erratum1Strain], ?_⟩
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.isValue, erratum1Strain,
    Matrix.of_apply]; norm_num

private lemma frobenius_norm_sq_erratum1Strain : ‖erratum1Strain‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Fin.isValue, erratum1Strain, Matrix.of_apply]
  norm_num; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem frobenius_norm_erratum1Strain : ‖erratum1Strain‖ = 1 := by
  nlinarith [frobenius_norm_sq_erratum1Strain, norm_nonneg erratum1Strain]

/-- Smooth-on-interior compactly supported concave yield profile `ξ ↦ max 0 (1 - ξ²)` on
`[-1, 1]`, satisfying every standing assumption on `ρ` in Section 3 with `erratum1Rho 0 = 1`. -/
noncomputable def erratum1Rho (ξ : ℝ) : ℝ := max 0 (1 - ξ ^ 2)

theorem erratum1Rho_def (ξ : ℝ) : erratum1Rho ξ = max 0 (1 - ξ ^ 2) := by rfl

@[simp, grind =]
theorem erratum1Rho_zero : erratum1Rho 0 = 1 := by norm_num [erratum1Rho_def]

/-- Continuity of `erratum1Rho`. -/
@[fun_prop]
theorem continuous_erratum1Rho : Continuous erratum1Rho :=
  continuous_const.max (continuous_const.sub (continuous_id.pow 2))

/-- Global nonnegativity of `erratum1Rho`. -/
theorem erratum1Rho_nonneg (ξ : ℝ) : 0 ≤ erratum1Rho ξ := le_max_left _ _

/-- Topological support of `erratum1Rho` equals `[-1, 1]`. -/
theorem tsupport_erratum1Rho : tsupport erratum1Rho = Icc (-1 : ℝ) 1 := by
  have hsupp : Function.support erratum1Rho = Ioo (-1 : ℝ) 1 := by
    ext ξ
    rw [Function.mem_support, erratum1Rho_def, mem_Ioo]
    constructor
    · intro hne
      have hpos : 0 < 1 - ξ ^ 2 := by
        by_contra hle
        exact hne (max_eq_left (not_lt.mp hle))
      exact ⟨by nlinarith [sq_nonneg (1 + ξ)], by nlinarith [sq_nonneg (1 - ξ)]⟩
    · intro hmem
      have hsq : ξ ^ 2 < 1 := by nlinarith [hmem.1, hmem.2]
      exact (lt_max_of_lt_right (sub_pos.mpr hsq)).ne'
  rw [tsupport, hsupp, closure_Ioo (by norm_num)]

/-- Concavity of `erratum1Rho` on `[-1, 1]`. -/
theorem concaveOn_erratum1Rho : ConcaveOn ℝ (Icc (-1 : ℝ) 1) erratum1Rho := by
  refine ⟨convex_Icc (-1 : ℝ) 1, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hcomb : u • x + v • y ∈ Icc (-1 : ℝ) 1 := convex_Icc (-1 : ℝ) 1 hx hy hu hv huv
  simp only [smul_eq_mul] at hcomb ⊢
  have hsqx : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hsqy : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hsqc : (u * x + v * y) ^ 2 ≤ 1 := by nlinarith [hcomb.1, hcomb.2]
  rw [erratum1Rho_def, erratum1Rho_def, erratum1Rho_def,
    max_eq_right (sub_nonneg.mpr hsqx), max_eq_right (sub_nonneg.mpr hsqy),
    max_eq_right (sub_nonneg.mpr hsqc)]
  have hid : (1 - (u * x + v * y) ^ 2) - (u * (1 - x ^ 2) + v * (1 - y ^ 2)) =
      u * v * (x - y) ^ 2 := by
    have hu1 : u = 1 - v := by linarith
    rw [hu1]; ring
  nlinarith [mul_nonneg hu hv, sq_nonneg (x - y)]

/-- `erratum1Rho` is differentiable at `0` with derivative `0`. -/
theorem hasDerivAt_erratum1Rho_zero : HasDerivAt erratum1Rho 0 0 := by
  have hev : (fun ξ : ℝ ↦ 1 - ξ ^ 2) =ᶠ[𝓝 (0 : ℝ)] erratum1Rho := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ξ hξ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hξ
    have hsq : ξ ^ 2 < 1 := by nlinarith [hξ.1, hξ.2]
    rw [erratum1Rho_def, max_eq_right (sub_nonneg.mpr hsq.le)]
  have hd : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ ^ 2) (0 : ℝ) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ)) using 1
    norm_num
  exact hd.congr_of_eventuallyEq hev.symm

/-- On the 3D counterexample (`K = 1, μ = 1, β = 2, p_n = 0, ρ = erratum1Rho`,
`ε = ε_pn = erratum1Strain`), `paperPlasticUpdate15` remains at `erratum1Strain`. -/
theorem paperPlasticUpdate15_erratum1_eq :
    paperPlasticUpdate15 1 2 erratum1Rho erratum1Strain erratum1Strain = erratum1Strain := by
  rw [paperPlasticUpdate15_def]
  have hdev := Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_erratum1Strain.trace_eq_zero
  dsimp only
  rw [hdev, sub_self, norm_zero, mul_zero, isSymmTraceFree_erratum1Strain.trace_eq_zero,
    erratum1Rho_zero, zero_sub, max_eq_left (by norm_num), zero_div, zero_smul, add_zero]

/-- Counterexample showing `paperPlasticUpdate15` fails the subdifferential optimality condition
Eq. (3.16) when `ε_pn ≠ 0` and `β > 0`. -/
theorem not_subdiff_paperPlasticUpdate15 :
    ¬ ((2 * 1 : ℝ) •
          (Elasticity.deviatoric erratum1Strain -
            paperPlasticUpdate15 1 2 erratum1Rho erratum1Strain erratum1Strain) -
          (2 : ℝ) • paperPlasticUpdate15 1 2 erratum1Rho erratum1Strain erratum1Strain ∈
        ((erratum1Rho erratum1Strain.trace) • signSet
          (paperPlasticUpdate15 1 2 erratum1Rho erratum1Strain erratum1Strain -
            erratum1Strain))) := by
  rw [paperPlasticUpdate15_erratum1_eq,
    Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_erratum1Strain.trace_eq_zero,
    isSymmTraceFree_erratum1Strain.trace_eq_zero, erratum1Rho_zero,
    sub_self, smul_zero, zero_sub, mem_smul_signSet_zero_iff (by norm_num),
    norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), frobenius_norm_erratum1Strain]
  norm_num

/-- Counterexample showing `paperPlasticUpdate15` is not a minimizer of `incrementalReducedObj`
when `ε_pn ≠ 0` and `β > 0`. -/
theorem not_isMinimizer_paperPlasticUpdate15 :
    ¬ (∀ ε', incrementalReducedObj 1 1 2 erratum1Rho erratum1Strain erratum1Strain 0
          (paperPlasticUpdate15 1 2 erratum1Rho erratum1Strain erratum1Strain) ≤
        incrementalReducedObj 1 1 2 erratum1Rho erratum1Strain erratum1Strain 0 ε') := by
  have hρ : 0 ≤ erratum1Rho erratum1Strain.trace := erratum1Rho_nonneg _
  rw [isMinimizer_incrementalReducedObj_iff (by norm_num) (by norm_num) hρ]
  exact not_subdiff_paperPlasticUpdate15

/-- Exact optimal update on the 3D counterexample is `(3 / 4) • erratum1Strain`. -/
theorem exactPlasticUpdate_erratum1_eq :
    exactPlasticUpdate 1 2 erratum1Rho erratum1Strain erratum1Strain =
      (3 / 4 : ℝ) • erratum1Strain := by
  rw [exactPlasticUpdate_def]
  have hdev := Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_erratum1Strain.trace_eq_zero
  have hwnorm : ‖-((2 : ℝ) • erratum1Strain)‖ = 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), frobenius_norm_erratum1Strain]
    norm_num
  have hw_ne : (-((2 : ℝ) • erratum1Strain)) ≠ 0 := norm_ne_zero_iff.mp (by rw [hwnorm]; norm_num)
  have hrad : radialSign (-((2 : ℝ) • erratum1Strain)) = -erratum1Strain := by
    rw [radialSign_of_ne_zero hw_ne, hwnorm, smul_neg, smul_smul]; norm_num
  dsimp only
  rw [hdev, sub_self, smul_zero, zero_sub, hwnorm, hrad,
    isSymmTraceFree_erratum1Strain.trace_eq_zero, erratum1Rho_zero,
    show max (0 : ℝ) (2 - 1) / (2 * 1 + 2) = 1 / 4 by norm_num, smul_neg]
  conv_lhs => arg 1; rw [← one_smul ℝ erratum1Strain]
  rw [← sub_eq_add_neg, ← sub_smul]; norm_num

/-- Exact condensed energy on the 3D counterexample equals `7 / 8`. -/
theorem exactCondensedEnergy_erratum1_eq :
    exactCondensedEnergy 1 1 2 erratum1Rho erratum1Strain erratum1Strain 0 = 7 / 8 := by
  rw [exactCondensedEnergy_def]
  have hdev := Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_erratum1Strain.trace_eq_zero
  have hwnorm : ‖-((2 : ℝ) • erratum1Strain)‖ = 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), frobenius_norm_erratum1Strain]
    norm_num
  dsimp only
  rw [hdev, isSymmTraceFree_erratum1Strain.trace_eq_zero, erratum1Rho_zero, sub_self, smul_zero,
    zero_sub, norm_zero, hwnorm, frobenius_norm_erratum1Strain]
  norm_num

/-- Shifted paper condensed energy on the 3D counterexample equals `1`. -/
theorem paperCondensedEnergy17_erratum1_eq :
    paperCondensedEnergy17 1 1 2 erratum1Rho erratum1Strain erratum1Strain 0 +
        (2 / 2) * ‖erratum1Strain‖ ^ 2 = 1 := by
  rw [paperCondensedEnergy17_def]
  have hdev := Elasticity.deviatoric_eq_self_iff.mpr isSymmTraceFree_erratum1Strain.trace_eq_zero
  dsimp only
  rw [hdev, isSymmTraceFree_erratum1Strain.trace_eq_zero, erratum1Rho_zero, sub_self, norm_zero,
    frobenius_norm_erratum1Strain]
  norm_num

/-- Counterexample showing `paperCondensedEnergy17 + (β / 2) * ‖ε_pn‖ ^ 2` strictly exceeds
`exactCondensedEnergy` (`7 / 8 < 1`) when `ε_pn ≠ 0` and `β > 0`. -/
theorem exactCondensedEnergy_lt_paperCondensedEnergy17_add :
    exactCondensedEnergy 1 1 2 erratum1Rho erratum1Strain erratum1Strain 0 <
      paperCondensedEnergy17 1 1 2 erratum1Rho erratum1Strain erratum1Strain 0 +
        (2 / 2) * ‖erratum1Strain‖ ^ 2 := by
  rw [exactCondensedEnergy_erratum1_eq, paperCondensedEnergy17_erratum1_eq]; norm_num

end ErratumCounterexample

end Papers.arxiv_2212_11783.VariationalPlasticity
