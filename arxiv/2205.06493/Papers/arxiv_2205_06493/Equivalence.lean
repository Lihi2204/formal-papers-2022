module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Arndt, "Regularization Theory of
   the Analytic Deep Prior Approach", arXiv:2205.06493 (v2), https://arxiv.org/abs/2205.06493,
   DOI: https://doi.org/10.1088/1361-6420/ac9011. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06493.Basic

/-!
# Equivalence Between Analytic Deep Prior and Classical Regularization

This module establishes the equivalence between the Analytic Deep Prior (ADP) bilevel
inverse-problem formulation and constrained classical variational regularization over the
subdifferential side constraint
\[
  \exists v \in \partial R(x), \quad \alpha \langle v, x \rangle \le \frac{\|y^\delta\|^2}{4},
\]
together with its specialization to the quadratic Tikhonov penalty `R(x) = (1 / 2) * ‖x‖ ^ 2`
(Ivanov and Vasin-Tikhonov equivalences) and the two-dimensional non-convex feasible-set
counterexample.

## Main declarations

* `Papers.arxiv_2205_06493.exists_op_adjoint_sub_eq`,
  `Papers.arxiv_2205_06493.exists_op_isMinOn_erealTikhonovFunctional`,
  `Papers.arxiv_2205_06493.adpDualConstraintSet_subset_adpCandidateSet`:
  existence of a rank-one bounded linear operator `B : X →L[ℝ] Y` realizing `xHat` as a global
  minimizer of `B.erealTikhonovFunctional yδ α R` whenever `yδ ≠ 0`, `0 < α`, and some
  `v ∈ ∂R(xHat)` satisfies `α * ⟪v, xHat⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4`.
* `Papers.arxiv_2205_06493.not_exists_op_isMinOn_erealTikhonovFunctional`,
  `Papers.arxiv_2205_06493.adpCandidateSet_subset_adpDualConstraintSet`:
  necessary side constraint via the Fermat rule and Young's inequality, requiring `R ≢ ⊤`.
* `Papers.arxiv_2205_06493.adpCandidateSet_eq_adpDualConstraintSet`,
  `Papers.arxiv_2205_06493.isADPSolution_iff_dualConstraint`,
  `Papers.arxiv_2205_06493.exists_isADPSolution_iff_dualConstraint`:
  equivalence of the ADP candidate set `adpCandidateSet yδ α R` and the bilevel ADP problem
  with constrained minimization over `adpDualConstraintSet yδ α R`.
* `Papers.arxiv_2205_06493.not_adpCandidateSet_subset_adpDualConstraintSet_without_dom`:
  sharpness witness showing that omitting `R ≢ ⊤` invalidates the converse inclusion.
* `Papers.arxiv_2205_06493.mem_subdifferential_half_norm_sq_iff`,
  `Papers.arxiv_2205_06493.adpCandidateSet_half_norm_sq`,
  `Papers.arxiv_2205_06493.exists_isADPSolution_half_norm_sq_iff`,
  `Papers.arxiv_2205_06493.exists_isADPSolution_half_norm_sq_iff_tikhonov`:
  specialization to `R(x) = (1 / 2) * ‖x‖ ^ 2`, identifying ADP with Ivanov ball regularization
  (for all `yδ : Y`, including `yδ = 0`) and Vasin's Tikhonov problem (when `yδ ≠ 0`).
* `Papers.arxiv_2205_06493.badPenalty`, `Papers.arxiv_2205_06493.badPenalty_def`,
  `Papers.arxiv_2205_06493.badPenalty_apply`, `Papers.arxiv_2205_06493.badPenalty_nonneg`,
  `Papers.arxiv_2205_06493.convexOn_badPenalty`,
  `Papers.arxiv_2205_06493.continuous_badPenalty`,
  `Papers.arxiv_2205_06493.isWeakSeqLowerSemicontinuous_badPenalty_ereal`,
  `Papers.arxiv_2205_06493.isNormCoercive_badPenalty_ereal`,
  `Papers.arxiv_2205_06493.not_convex_adpDualConstraintSet_badPenalty`,
  `Papers.arxiv_2205_06493.not_convex_adpCandidateSet_badPenalty`:
  two-dimensional convex, continuous, norm-coercive, weakly lower semicontinuous penalty whose
  admissible ADP feasible set fails to be convex.

## Source correspondence

* `main_v2.tex`:
  * `\label{lem_existsB_allg}` (lines 204–213, proof lines 662–727):
    `Papers.arxiv_2205_06493.exists_op_adjoint_sub_eq`,
    `Papers.arxiv_2205_06493.exists_op_isMinOn_erealTikhonovFunctional`,
    `Papers.arxiv_2205_06493.adpDualConstraintSet_subset_adpCandidateSet`.
    `GENERALIZES`: drops the unused nonnegativity, convexity, coercivity, and weak lower
    semicontinuity assumptions on `R` (the subdifferential inequality for `v ∈ ∂R(xHat)` directly
    gives global optimality via
    `ContinuousLinearMap.erealTikhonovFunctional_ge_add_quad_of_mem_subdifferential`), and treats
    `xHat = 0` and `⟪v, xHat⟫_ℝ = 0` explicitly without dividing by zero.
  * `\label{lem_notexistsB_allg}` (lines 217–226, proof lines 733–758):
    `Papers.arxiv_2205_06493.not_exists_op_isMinOn_erealTikhonovFunctional`,
    `Papers.arxiv_2205_06493.adpCandidateSet_subset_adpDualConstraintSet`.
    `GENERALIZES`: omits unused coercivity and weak lower semicontinuity assumptions and works
    with properness `∀ z, R z ≠ ⊥` and `∃ x₁, R x₁ ≠ ⊤`.
  * `\label{theo_equivalence}` (lines 231–249):
    `Papers.arxiv_2205_06493.adpCandidateSet_eq_adpDualConstraintSet`,
    `Papers.arxiv_2205_06493.isADPSolution_iff_dualConstraint`,
    `Papers.arxiv_2205_06493.exists_isADPSolution_iff_dualConstraint`.
  * `\label{rem_l2_equivalence}` (lines 251–271):
    `Papers.arxiv_2205_06493.mem_subdifferential_half_norm_sq_iff`,
    `Papers.arxiv_2205_06493.adpCandidateSet_half_norm_sq`,
    `Papers.arxiv_2205_06493.exists_isADPSolution_half_norm_sq_iff`,
    `Papers.arxiv_2205_06493.exists_isADPSolution_half_norm_sq_iff_tikhonov`.
    `GENERALIZES`: `adpCandidateSet_half_norm_sq` and `exists_isADPSolution_half_norm_sq_iff` hold
    for every `yδ : Y`, including `yδ = 0` via `B = 0`.
  * `\label{rem_bad_penaltyterm}` (lines 274–285):
    `Papers.arxiv_2205_06493.badPenalty` and
    `Papers.arxiv_2205_06493.not_convex_adpCandidateSet_badPenalty`.

## Formalization Notes

* Erratum 4 (`\label{lem_notexistsB_allg}`, `main_v2.tex` lines 217–226): the source statement omits
  the properness requirement `R ≢ ∞` (`∃ x₁, R x₁ ≠ ⊤`), which is present in Assumption 2.1
  (`\label{def_assumptions}`, line 121). Without `∃ x₁, R x₁ ≠ ⊤`, the constant penalty
  `R ≡ ⊤` is convex, coercive, and weakly lower semicontinuous, yet every `xHat` is a global
  minimizer for `B = 0` while `∂R(xHat) = ∅`; see
  `Papers.arxiv_2205_06493.not_adpCandidateSet_subset_adpDualConstraintSet_without_dom`.
* Constructive edge cases in `\label{lem_existsB_allg}` (`main_v2.tex` lines 677–725): the source
  proof treats `xHat = 0` as trivial without writing an operator solving `-B† (B 0 - yδ) = α v`
  (when `v ≠ 0`) and resolves `σ₁ ‖xHat‖² = 1` via a case split on `μ = 0`. Taking the minus
  root `σ₁ = 1 / (2 ‖xHat‖²) - √Δ` ensures `1 - σ₁ ‖xHat‖² ≥ 1 / 2 > 0` uniformly.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2205_06493

section EquivalenceLemmas

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Constructive rank-one operator realization of the first-order optimality equation:
given `yδ ≠ 0` and `α * ⟪v, xHat⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4`, there exists a bounded linear operator
`B : X →L[ℝ] Y` satisfying `-(B.adjoint (B xHat - yδ)) = α • v`. -/
theorem exists_op_adjoint_sub_eq {yδ : Y} (hyδ : yδ ≠ 0) {α : ℝ} {xHat v : X}
    (hle : α * ⟪v, xHat⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4) :
    ∃ B : X →L[ℝ] Y, -(B.adjoint (B xHat - yδ)) = α • v := by
  by_cases hx0 : xHat = 0
  · subst hx0
    have hy2 : ‖yδ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hyδ)
    refine ⟨ContinuousLinearMap.smulRight ((α / ‖yδ‖ ^ 2) • innerSL ℝ v) yδ, ?_⟩
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_zero, zero_sub,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_smul_left]
    rw [neg_neg]
    field_simp [hy2]
  · set r2 : ℝ := ‖xHat‖ ^ 2
    have hr2 : 0 < r2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hy2 : 0 < ‖yδ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyδ)
    set μ : ℝ := ⟪v, xHat⟫_ℝ / r2
    set vBot : X := v - μ • xHat
    have hvBot_inner : ⟪vBot, xHat⟫_ℝ = 0 := by
      dsimp only [vBot]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [μ, r2]
      field_simp [hr2.ne']
      ring
    set Δ : ℝ := 1 / (4 * r2 ^ 2) - (α * μ) / (r2 * ‖yδ‖ ^ 2)
    have hΔ : 0 ≤ Δ := by
      dsimp only [Δ, μ]
      have hdiv1 :
          α * (⟪v, xHat⟫_ℝ / r2) / (r2 * ‖yδ‖ ^ 2) ≤ (‖yδ‖ ^ 2 / 4) / (r2 ^ 2 * ‖yδ‖ ^ 2) := by
        rw [show α * (⟪v, xHat⟫_ℝ / r2) / (r2 * ‖yδ‖ ^ 2) =
            (α * ⟪v, xHat⟫_ℝ) / (r2 ^ 2 * ‖yδ‖ ^ 2) by ring]
        exact div_le_div_of_nonneg_right hle (by positivity)
      have hdiv2 : (‖yδ‖ ^ 2 / 4) / (r2 ^ 2 * ‖yδ‖ ^ 2) = 1 / (4 * r2 ^ 2) := by
        field_simp [hy2.ne', hr2.ne']
      linarith
    set σ₁ : ℝ := 1 / (2 * r2) - Real.sqrt Δ
    have hden : 0 < 1 - σ₁ * r2 := by
      have hsq_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
      have hcalc : 1 - σ₁ * r2 = 1 / 2 + r2 * Real.sqrt Δ := by
        dsimp only [σ₁]
        field_simp [hr2.ne']
        ring
      linarith [mul_nonneg hr2.le hsq_nn]
    have hquad : (1 - σ₁ * r2) * σ₁ * ‖yδ‖ ^ 2 = α * μ := by
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      have hσ₁ : (1 - σ₁ * r2) * σ₁ = (α * μ) / ‖yδ‖ ^ 2 := by
        dsimp only [σ₁]
        have hexp :
            (1 - (1 / (2 * r2) - Real.sqrt Δ) * r2) * (1 / (2 * r2) - Real.sqrt Δ) =
              1 / (4 * r2) - r2 * Real.sqrt Δ ^ 2 := by
          field_simp [hr2.ne']
          ring
        rw [hexp, hsq]
        dsimp only [Δ]
        field_simp [hr2.ne', hy2.ne']
        ring
      rw [hσ₁, div_mul_cancel₀ _ hy2.ne']
    set σ₂ : ℝ := α / ((1 - σ₁ * r2) * ‖yδ‖ ^ 2)
    have hlin : (1 - σ₁ * r2) * σ₂ * ‖yδ‖ ^ 2 = α := by
      dsimp only [σ₂]
      field_simp [hden.ne', hy2.ne']
    refine ⟨ContinuousLinearMap.smulRight (σ₁ • innerSL ℝ xHat + σ₂ • innerSL ℝ vBot) yδ, ?_⟩
    refine ext_inner_right ℝ fun z ↦ ?_
    have hBx : (σ₁ • innerSL ℝ xHat + σ₂ • innerSL ℝ vBot) xHat = σ₁ * r2 := by
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hvBot_inner, mul_zero, add_zero, r2]
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.smulRight_apply, hBx, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, innerSL_apply_apply,
      show (σ₁ * r2) • yδ - yδ = (σ₁ * r2 - 1) • yδ by module,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hv_decomp : μ • xHat + vBot = v := by
      dsimp only [vBot]
      module
    have hinner_v : μ * ⟪xHat, z⟫_ℝ + ⟪vBot, z⟫_ℝ = ⟪v, z⟫_ℝ := by
      rw [← real_inner_smul_left, ← inner_add_left, hv_decomp]
    calc -((σ₁ * r2 - 1) * ((σ₁ * ⟪xHat, z⟫_ℝ + σ₂ * ⟪vBot, z⟫_ℝ) * ‖yδ‖ ^ 2))
        = ((1 - σ₁ * r2) * σ₁ * ‖yδ‖ ^ 2) * ⟪xHat, z⟫_ℝ +
            ((1 - σ₁ * r2) * σ₂ * ‖yδ‖ ^ 2) * ⟪vBot, z⟫_ℝ := by ring
      _ = (α * μ) * ⟪xHat, z⟫_ℝ + α * ⟪vBot, z⟫_ℝ := by rw [hquad, hlin]
      _ = α * (μ * ⟪xHat, z⟫_ℝ + ⟪vBot, z⟫_ℝ) := by ring
      _ = α * ⟪v, z⟫_ℝ := by rw [hinner_v]

/-- Sufficiency of the dual side constraint for ADP operator realizability: if `yδ ≠ 0`, `0 < α`,
`v ∈ ∂R(xHat)`, and `α * ⟪v, xHat⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4`, then there exists `B : X →L[ℝ] Y` such that
`xHat` globally minimizes `B.erealTikhonovFunctional yδ α R`. -/
theorem exists_op_isMinOn_erealTikhonovFunctional (yδ : Y) (hyδ : yδ ≠ 0) {α : ℝ} (hα : 0 < α)
    {R : X → EReal} {xHat v : X} (hv : v ∈ TauCeti.subdifferential (innerₗ X) R xHat)
    (hle : α * ⟪v, xHat⟫_ℝ ≤ ‖yδ‖ ^ 2 / 4) :
    ∃ B : X →L[ℝ] Y, IsMinOn (B.erealTikhonovFunctional yδ α R) univ xHat := by
  obtain ⟨B, hB⟩ := exists_op_adjoint_sub_eq hyδ hle
  refine ⟨B, isMinOn_iff.mpr fun x _ ↦ ?_⟩
  have hq := B.erealTikhonovFunctional_ge_add_quad_of_mem_subdifferential yδ hα hv hB x
  have hnn : (0 : EReal) ≤ (((1 / 2 : ℝ) * ‖B (x - xHat)‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  simpa only [add_zero] using
    (add_le_add (le_refl (B.erealTikhonovFunctional yδ α R xHat)) hnn).trans hq

/-- Every element of `adpDualConstraintSet yδ α R` belongs to `adpCandidateSet yδ α R` when
`yδ ≠ 0` and `0 < α`. -/
theorem adpDualConstraintSet_subset_adpCandidateSet {yδ : Y} (hyδ : yδ ≠ 0) {α : ℝ} (hα : 0 < α)
    (R : X → EReal) :
    adpDualConstraintSet yδ α R ⊆ adpCandidateSet yδ α R := by
  intro xHat hx
  rw [mem_adpDualConstraintSet_iff] at hx
  rw [mem_adpCandidateSet_iff]
  obtain ⟨v, hv, hle⟩ := hx
  exact exists_op_isMinOn_erealTikhonovFunctional yδ hyδ hα hv hle

/-- Necessity of the dual side constraint for ADP operator realizability: if `0 < α`, `R` has a
convex real epigraph, never takes `⊥`, and is finite somewhere (`∃ x₁, R x₁ ≠ ⊤`), and every
subgradient `v ∈ ∂R(xHat)` satisfies `‖yδ‖ ^ 2 / 4 < α * ⟪v, xHat⟫_ℝ`, then no `B : X →L[ℝ] Y`
makes `xHat` a global minimizer of `B.erealTikhonovFunctional yδ α R`. -/
theorem not_exists_op_isMinOn_erealTikhonovFunctional (yδ : Y) {α : ℝ} (hα : 0 < α)
    {R : X → EReal} (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) {xHat : X}
    (hgt : ∀ v ∈ TauCeti.subdifferential (innerₗ X) R xHat, ‖yδ‖ ^ 2 / 4 < α * ⟪v, xHat⟫_ℝ) :
    ¬ ∃ B : X →L[ℝ] Y, IsMinOn (B.erealTikhonovFunctional yδ α R) univ xHat := by
  rintro ⟨B, hmin⟩
  have hv : -(α⁻¹ • B.adjoint (B xHat - yδ)) ∈ TauCeti.subdifferential (innerₗ X) R xHat :=
    (B.isMinOn_erealTikhonovFunctional_iff_mem_subdifferential yδ hα hR_conv hR_bot hR_dom
      xHat).mp hmin
  have hlt := hgt _ hv
  have hcalc : α * ⟪-(α⁻¹ • B.adjoint (B xHat - yδ)), xHat⟫_ℝ =
      -‖B xHat‖ ^ 2 + ⟪yδ, B xHat⟫_ℝ := by
    rw [inner_neg_left, real_inner_smul_left, mul_neg, mul_inv_cancel_left₀ hα.ne',
      ContinuousLinearMap.adjoint_inner_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (B xHat) yδ]
    ring
  have hsq : 0 ≤ ‖B xHat - (1 / 2 : ℝ) • yδ‖ ^ 2 := sq_nonneg _
  have hexp : ‖B xHat - (1 / 2 : ℝ) • yδ‖ ^ 2 =
      ‖B xHat‖ ^ 2 - ⟪yδ, B xHat⟫_ℝ + ‖yδ‖ ^ 2 / 4 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      real_inner_comm]
    ring
  linarith

/-- For `0 < α` and proper convex `R` (`∀ z, R z ≠ ⊥`, `∃ x₁, R x₁ ≠ ⊤`), every global inner
minimizer belongs to `adpDualConstraintSet yδ α R` (valid for all `yδ : Y`, including `yδ = 0`). -/
theorem adpCandidateSet_subset_adpDualConstraintSet (yδ : Y) {α : ℝ} (hα : 0 < α)
    {R : X → EReal} (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    adpCandidateSet yδ α R ⊆ adpDualConstraintSet yδ α R := by
  intro xHat hx
  rw [mem_adpCandidateSet_iff] at hx
  rw [mem_adpDualConstraintSet_iff]
  by_contra! hgt
  exact not_exists_op_isMinOn_erealTikhonovFunctional yδ hα hR_conv hR_bot hR_dom hgt hx

/-- Equivalence between the ADP candidate set `adpCandidateSet yδ α R` and the subdifferential
side-constraint set `adpDualConstraintSet yδ α R` for `yδ ≠ 0`, `0 < α`, and proper convex `R`. -/
theorem adpCandidateSet_eq_adpDualConstraintSet {yδ : Y} (hyδ : yδ ≠ 0) {α : ℝ} (hα : 0 < α)
    {R : X → EReal} (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    adpCandidateSet yδ α R = adpDualConstraintSet yδ α R :=
  Subset.antisymm (adpCandidateSet_subset_adpDualConstraintSet yδ hα hR_conv hR_bot hR_dom)
    (adpDualConstraintSet_subset_adpCandidateSet hyδ hα R)

/-- Equivalent bilevel characterization of `IsADPSolution A yδ α R B x₀` using
`adpDualConstraintSet yδ α R` in the outer minimization. -/
theorem isADPSolution_iff_dualConstraint (A : X →L[ℝ] Y) {yδ : Y} (hyδ : yδ ≠ 0) {α : ℝ}
    (hα : 0 < α) {R : X → EReal}
    (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) (B : X →L[ℝ] Y) (x₀ : X) :
    IsADPSolution A yδ α R B x₀ ↔
      IsMinOn (B.erealTikhonovFunctional yδ α R) univ x₀ ∧
        IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2)
          (adpDualConstraintSet yδ α R) x₀ := by
  rw [isADPSolution_def, adpCandidateSet_eq_adpDualConstraintSet hyδ hα hR_conv hR_bot hR_dom]

/-- Equivalence between the ADP bilevel problem and the single-level constrained problem over
`adpDualConstraintSet yδ α R` (`yδ ≠ 0`, `0 < α`, proper convex `R`). -/
theorem exists_isADPSolution_iff_dualConstraint (A : X →L[ℝ] Y) {yδ : Y} (hyδ : yδ ≠ 0)
    {α : ℝ} (hα : 0 < α) {R : X → EReal}
    (hR_conv : Convex ℝ {p : X × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) (x₀ : X) :
    (∃ B : X →L[ℝ] Y, IsADPSolution A yδ α R B x₀) ↔
      x₀ ∈ adpDualConstraintSet yδ α R ∧
        IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2)
          (adpDualConstraintSet yδ α R) x₀ := by
  rw [exists_isADPSolution_iff,
    adpCandidateSet_eq_adpDualConstraintSet hyδ hα hR_conv hR_bot hR_dom]

end EquivalenceLemmas

section PropernessSharpness

/-- Properness sharpness witness: the constant penalty `R ≡ ⊤` on `ℝ` has convex epigraph,
is norm-coercive, is sequentially weakly lower semicontinuous, and never takes `⊥`, yet violates
the inclusion `adpCandidateSet yδ α R ⊆ adpDualConstraintSet yδ α R` because `R` has empty effective
domain. -/
theorem not_adpCandidateSet_subset_adpDualConstraintSet_without_dom :
    let R : ℝ → EReal := fun _ ↦ ⊤
    Convex ℝ {p : ℝ × ℝ | R p.1 ≤ (p.2 : EReal)} ∧ TauCeti.IsNormCoercive R ∧
      TauCeti.IsWeakSeqLowerSemicontinuous R ∧ (∀ z : ℝ, R z ≠ ⊥) ∧
      ¬ adpCandidateSet (1 : ℝ) 1 R ⊆ adpDualConstraintSet (1 : ℝ) 1 R := by
  intro R
  have hepi : {p : ℝ × ℝ | R p.1 ≤ (p.2 : EReal)} = ∅ := by
    ext ⟨x, t⟩
    simp [R, top_le_iff, EReal.coe_ne_top]
  have hcoerc : TauCeti.IsNormCoercive R := by
    rw [TauCeti.isNormCoercive_iff]
    intro t
    have hempty : {x : ℝ | R x ≤ (t : EReal)} = ∅ := by
      ext x
      simp [R, top_le_iff, EReal.coe_ne_top]
    rw [hempty]
    exact Bornology.isBounded_empty
  have hlsc : TauCeti.IsWeakSeqLowerSemicontinuous R := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro x u _
    simp [R, liminf_const]
  have hmem : (0 : ℝ) ∈ adpCandidateSet (1 : ℝ) 1 R := by
    rw [mem_adpCandidateSet_iff]
    refine ⟨0, isMinOn_iff.mpr fun x _ ↦ ?_⟩
    rw [ContinuousLinearMap.erealTikhonovFunctional_zero_op,
      ContinuousLinearMap.erealTikhonovFunctional_zero_op]
  have hnot : (0 : ℝ) ∉ adpDualConstraintSet (1 : ℝ) 1 R := by
    rw [mem_adpDualConstraintSet_iff]
    rintro ⟨v, hv, -⟩
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hv rfl
  refine ⟨hepi ▸ convex_empty, hcoerc, hlsc, fun _ ↦ by simp [R],
    fun hsub ↦ hnot (hsub hmem)⟩

end PropernessSharpness

section L2Subdifferential

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The subdifferential of `R(z) = (1 / 2) * ‖z‖ ^ 2` at `x` with respect to the inner product is
the singleton `{x}`. -/
theorem mem_subdifferential_half_norm_sq_iff {x v : X} :
    v ∈ TauCeti.subdifferential (innerₗ X)
      (fun z : X ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔ v = x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have hv := h v
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq] at hv
    have hexp : ‖v - x‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real v x
    have hsq0 : ‖v - x‖ ^ 2 ≤ 0 := by
      have hcomm : ⟪x, v⟫_ℝ = ⟪v, x⟫_ℝ := real_inner_comm v x
      linarith
    have hnorm0 : ‖v - x‖ = 0 := by
      nlinarith [sq_nonneg ‖v - x‖, norm_nonneg (v - x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ ‖z - v‖ ^ 2 := sq_nonneg _
    have hexp : ‖z - v‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real z v
    linarith

private lemma convex_epigraph_half_norm_sq :
    Convex ℝ {p : X × ℝ | (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, t₁⟩ hp ⟨x₂, t₂⟩ hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have htri : ‖a • x₁ + b • x₂‖ ≤ a * ‖x₁‖ + b * ‖x₂‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hsq : ‖a • x₁ + b • x₂‖ ^ 2 ≤ (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 ≤ a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 := by
    have hmul :
        a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - (a * ‖x₁‖ + b * ‖x₂‖) ^ 2 =
          a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by
      linear_combination (a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2) * hab.symm
    have hnn : 0 ≤ a * b * (‖x₁‖ - ‖x₂‖) ^ 2 := by positivity
    linarith
  nlinarith

end L2Subdifferential

section L2Equivalence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For the quadratic Tikhonov penalty `R(x) = (1 / 2) * ‖x‖ ^ 2` and every `yδ : Y` (including
`yδ = 0`) and `0 < α`, the ADP candidate set equals `{x | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)}`. -/
theorem adpCandidateSet_half_norm_sq (yδ : Y) {α : ℝ} (hα : 0 < α) :
    adpCandidateSet yδ α (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) =
      {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)} := by
  let R₂ : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hbot : ∀ z : X, R₂ z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : ∃ x₁ : X, R₂ x₁ ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hdual :
      adpDualConstraintSet yδ α R₂ = {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)} := by
    ext x
    rw [mem_adpDualConstraintSet_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, hle⟩
      rw [mem_subdifferential_half_norm_sq_iff] at hv
      subst hv
      rw [real_inner_self_eq_norm_sq] at hle
      rw [le_div_iff₀ (by positivity)]
      linarith
    · intro hle
      refine ⟨x, mem_subdifferential_half_norm_sq_iff.mpr rfl, ?_⟩
      rw [real_inner_self_eq_norm_sq]
      rw [le_div_iff₀ (by positivity)] at hle
      linarith
  by_cases hyδ : yδ = 0
  · subst hyδ
    refine Subset.antisymm ?_ ?_
    · exact (adpCandidateSet_subset_adpDualConstraintSet 0 hα convex_epigraph_half_norm_sq hbot
        hdom).trans_eq hdual
    · intro x hx
      rw [mem_ofPred_eq, norm_zero, zero_pow two_ne_zero, zero_div] at hx
      have hx0 : x = 0 := by
        have hnorm0 : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
        exact norm_eq_zero.mp hnorm0
      subst hx0
      rw [mem_adpCandidateSet_iff]
      refine ⟨0, isMinOn_iff.mpr fun z _ ↦ ?_⟩
      rw [ContinuousLinearMap.erealTikhonovFunctional_zero_op,
        ContinuousLinearMap.erealTikhonovFunctional_zero_op]
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add]
      exact mul_nonneg (EReal.coe_nonneg.mpr hα.le) (EReal.coe_nonneg.mpr (by positivity))
  · rw [adpCandidateSet_eq_adpDualConstraintSet hyδ hα convex_epigraph_half_norm_sq hbot hdom,
      hdual]

/-- Equivalence between the quadratic-penalty ADP problem and Ivanov ball-constrained
regularization `{x | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)}` for all `yδ : Y` (including `yδ = 0`) and
`0 < α`. -/
theorem exists_isADPSolution_half_norm_sq_iff (A : X →L[ℝ] Y) (yδ : Y) {α : ℝ} (hα : 0 < α)
    (x₀ : X) :
    (∃ B : X →L[ℝ] Y,
        IsADPSolution A yδ α (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) B x₀) ↔
      ‖x₀‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α) ∧
        IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2)
          {x : X | ‖x‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α)} x₀ := by
  rw [exists_isADPSolution_iff, adpCandidateSet_half_norm_sq yδ hα]
  rfl

/-- Equivalence between the quadratic-penalty ADP problem and classical Tikhonov regularization
with an implicit parameter `a' ≥ 0` via Vasin's theorem (`yδ ≠ 0`, `0 < α`). -/
theorem exists_isADPSolution_half_norm_sq_iff_tikhonov (A : X →L[ℝ] Y) {yδ : Y} (hyδ : yδ ≠ 0)
    {α : ℝ} (hα : 0 < α) (x₀ : X) :
    (∃ B : X →L[ℝ] Y,
        IsADPSolution A yδ α (fun x : X ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) B x₀) ↔
      ‖x₀‖ ^ 2 ≤ ‖yδ‖ ^ 2 / (4 * α) ∧
        ∃ a' : ℝ, 0 ≤ a' ∧ a' * (‖x₀‖ ^ 2 - ‖yδ‖ ^ 2 / (4 * α)) = 0 ∧
          IsMinOn (fun x : X ↦ (1 / 2 : ℝ) * ‖A x - yδ‖ ^ 2 + (a' / 2) * ‖x‖ ^ 2) univ x₀ := by
  rw [exists_isADPSolution_half_norm_sq_iff A yδ hα x₀]
  have hr : 0 < ‖yδ‖ ^ 2 / (4 * α) := by
    have hypos : 0 < ‖yδ‖ := norm_pos_iff.mpr hyδ
    positivity
  exact and_congr_right fun hx₀ ↦ A.vasin_normSq_equiv_tikhonov yδ hr hx₀

end L2Equivalence

section NonconvexCounterexample

/-- Two-dimensional convex penalty `R(x₁, x₂) = max (3 * |x₁ - 5|) |x₂|` with a non-centered
minimum at `(5, 0)` whose induced ADP dual constraint set is non-convex. -/
noncomputable def badPenalty (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (3 * |x 0 - 5|) |x 1|

/-- Definitional formula for `Papers.arxiv_2205_06493.badPenalty`. -/
theorem badPenalty_def (x : EuclideanSpace ℝ (Fin 2)) :
    badPenalty x = max (3 * |x 0 - 5|) |x 1| := by
  rfl

@[simp, grind =]
theorem badPenalty_apply (x : EuclideanSpace ℝ (Fin 2)) :
    badPenalty x = max (3 * |x 0 - 5|) |x 1| := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2205_06493.badPenalty`. -/
theorem badPenalty_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ badPenalty x := by
  rw [badPenalty_def]
  exact le_max_of_le_right (abs_nonneg _)

/-- Convexity of `Papers.arxiv_2205_06493.badPenalty` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_badPenalty : ConvexOn ℝ univ badPenalty := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [badPenalty_def, badPenalty_def, badPenalty_def]
  simp only [smul_eq_mul]
  have h1 : 3 * |(a • x + b • y) 0 - 5| ≤
      a * max (3 * |x 0 - 5|) |x 1| + b * max (3 * |y 0 - 5|) |y 1| := by
    have hsplit : (a • x + b • y) 0 - 5 = a * (x 0 - 5) + b * (y 0 - 5) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (a * x 0 + b * y 0) - 5
          = a * x 0 + b * y 0 - 5 * (a + b) := by rw [hab, mul_one]
        _ = a * (x 0 - 5) + b * (y 0 - 5) := by ring
    have htri : |(a • x + b • y) 0 - 5| ≤ a * |x 0 - 5| + b * |y 0 - 5| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hx_le : 3 * |x 0 - 5| ≤ max (3 * |x 0 - 5|) |x 1| := le_max_left _ _
    have hy_le : 3 * |y 0 - 5| ≤ max (3 * |y 0 - 5|) |y 1| := le_max_left _ _
    nlinarith
  have h2 : |(a • x + b • y) 1| ≤
      a * max (3 * |x 0 - 5|) |x 1| + b * max (3 * |y 0 - 5|) |y 1| := by
    have hsplit : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have htri : |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hx_le : |x 1| ≤ max (3 * |x 0 - 5|) |x 1| := le_max_right _ _
    have hy_le : |y 1| ≤ max (3 * |y 0 - 5|) |y 1| := le_max_right _ _
    nlinarith
  exact max_le h1 h2

private lemma convex_epigraph_badPenalty_ereal :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | (badPenalty p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, t₁⟩ hp ⟨x₂, t₂⟩ hq a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := convexOn_badPenalty.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hconv ⊢
  nlinarith

/-- Continuity of `Papers.arxiv_2205_06493.badPenalty`. -/
theorem continuous_badPenalty : Continuous badPenalty := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact ((continuous_const.mul (h0.sub continuous_const).abs)).max h1.abs

/-- Sequential weak lower semicontinuity of `x ↦ (badPenalty x : EReal)`. -/
theorem isWeakSeqLowerSemicontinuous_badPenalty_ereal :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (badPenalty x : EReal)) :=
  TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
    convexOn_badPenalty.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (continuous_badPenalty.lowerSemicontinuous.lowerSemicontinuousOn univ)

/-- Norm coercivity of `x ↦ (badPenalty x : EReal)`. -/
theorem isNormCoercive_badPenalty_ereal :
    TauCeti.IsNormCoercive (fun x ↦ (badPenalty x : EReal)) := by
  refine TauCeti.isNormCoercive_of_rpow_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    (le_refl 1) (β := 5 / 2) fun x ↦ ?_
  rw [Real.rpow_one, EReal.coe_le_coe_iff]
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnorm_le : ‖x‖ ≤ |x 0| + |x 1| := by
    have hsq_le : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
      rw [hsq, ← sq_abs (x 0), ← sq_abs (x 1)]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  have hx0 : |x 0| ≤ badPenalty x + 5 := by
    have htri : |x 0| ≤ |x 0 - 5| + 5 := by
      simpa [sub_add_cancel] using abs_add_le (x 0 - 5) 5
    have hpen : 3 * |x 0 - 5| ≤ badPenalty x := by
      rw [badPenalty_def]
      exact le_max_left _ _
    linarith [abs_nonneg (x 0 - 5)]
  have hx1 : |x 1| ≤ badPenalty x := by
    rw [badPenalty_def]
    exact le_max_right _ _
  linarith

private lemma inner_euclideanFin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Non-convexity of `adpDualConstraintSet (4 : ℝ) 1 (fun x ↦ (badPenalty x : EReal))`:
the points `!₂[6, 4]` and `!₂[6, -4]` lie in the dual constraint set (via subgradients `!₂[0, 1]`
and `!₂[0, -1]`), while their midpoint `!₂[6, 0]` does not. -/
theorem not_convex_adpDualConstraintSet_badPenalty :
    ¬ Convex ℝ
      (adpDualConstraintSet (4 : ℝ) 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (badPenalty x : EReal))) := by
  intro hconv
  set p₁ : EuclideanSpace ℝ (Fin 2) := !₂[6, 4]
  set p₂ : EuclideanSpace ℝ (Fin 2) := !₂[6, -4]
  set m : EuclideanSpace ℝ (Fin 2) := !₂[6, 0]
  have hp₁_pen : badPenalty p₁ = 4 := by
    rw [badPenalty_def]
    norm_num [p₁]
  have hp₂_pen : badPenalty p₂ = 4 := by
    rw [badPenalty_def]
    norm_num [p₂]
  have hm_pen : badPenalty m = 3 := by
    rw [badPenalty_def]
    norm_num [m]
  have hp₁_mem :
      p₁ ∈ adpDualConstraintSet (4 : ℝ) 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (badPenalty x : EReal)) := by
    rw [mem_adpDualConstraintSet_iff]
    refine ⟨!₂[0, 1], (TauCeti.mem_subdifferential_coe_iff _ _).mpr fun z ↦ ?_, ?_⟩
    · rw [innerₗ_apply_apply, inner_euclideanFin2, hp₁_pen, badPenalty_def]
      simp only [PiLp.sub_apply, p₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hz1 : z 1 ≤ |z 1| := le_abs_self (z 1)
      have hzmax : |z 1| ≤ max (3 * |z 0 - 5|) |z 1| := le_max_right _ _
      linarith
    · rw [inner_euclideanFin2]
      norm_num [p₁]
  have hp₂_mem :
      p₂ ∈ adpDualConstraintSet (4 : ℝ) 1
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (badPenalty x : EReal)) := by
    rw [mem_adpDualConstraintSet_iff]
    refine ⟨!₂[0, -1], (TauCeti.mem_subdifferential_coe_iff _ _).mpr fun z ↦ ?_, ?_⟩
    · rw [innerₗ_apply_apply, inner_euclideanFin2, hp₂_pen, badPenalty_def]
      simp only [PiLp.sub_apply, p₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hz1 : -z 1 ≤ |z 1| := neg_le_abs (z 1)
      have hzmax : |z 1| ≤ max (3 * |z 0 - 5|) |z 1| := le_max_right _ _
      linarith
    · rw [inner_euclideanFin2]
      norm_num [p₂]
  have hm_eq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = m := by
    ext i
    fin_cases i <;> norm_num [p₁, p₂, m]
  have hm_mem :=
    hconv hp₁_mem hp₂_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
  rw [hm_eq, mem_adpDualConstraintSet_iff] at hm_mem
  obtain ⟨v, hv, hle⟩ := hm_mem
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  have hz5 := hv !₂[5, 0]
  rw [innerₗ_apply_apply, inner_euclideanFin2, hm_pen, badPenalty_def] at hz5
  norm_num [m] at hz5
  rw [inner_euclideanFin2] at hle
  norm_num [m] at hle
  linarith

/-- Non-convexity of the ADP candidate set
`adpCandidateSet (4 : ℝ) 1 (fun x ↦ (badPenalty x : EReal))`. -/
theorem not_convex_adpCandidateSet_badPenalty :
    ¬ Convex ℝ
      (adpCandidateSet (4 : ℝ) 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (badPenalty x : EReal))) := by
  have heq :=
    adpCandidateSet_eq_adpDualConstraintSet (X := EuclideanSpace ℝ (Fin 2)) (Y := ℝ)
      (by norm_num : (4 : ℝ) ≠ 0) zero_lt_one convex_epigraph_badPenalty_ereal
      (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩
  rw [heq]
  exact not_convex_adpDualConstraintSet_badPenalty

end NonconvexCounterexample

end Papers.arxiv_2205_06493
