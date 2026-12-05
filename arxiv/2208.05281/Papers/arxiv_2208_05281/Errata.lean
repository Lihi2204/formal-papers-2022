module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05281.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compiled Source Discrepancies and Counterexamples

Formalization of the compiled formulas from Hui Huang and Hansol Park, *Optimal consensus control
models on the sphere* (`arXiv:2208.05281`, `optimal_consensus_HuPa.tex`) that differ from the
corrected Pontryagin Minimum Principle equations and existence proof, together with genuine-carrier
counterexamples under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_05281.paperFirstOrderGradErroneous`,
  `Papers.arxiv_2208_05281.erratum_gradfirst_sign_counterexample`: compiled formula in
  `\eqref{gradfirst}` (line 333) with `+ ⟪p_i, x_i⟫ x_i` instead of `- ⟪p_i, x_i⟫ x_i`, and a
  counterexample on `S^0` (`N = 1, d = 1`).
* `Papers.arxiv_2208_05281.paperFirstOrderAdjointNegRHSErroneous`,
  `Papers.arxiv_2208_05281.erratum_adjeqfirst_running_cost_counterexample`,
  `Papers.arxiv_2208_05281.erratum_adjeqfirst_coupling_index_counterexample`: compiled formula in
  `\eqref{adjeqfirst}` (lines 322–323) with `- ⟪x_i, x_j⟫ p_j` instead of `- ⟪x_i, x_j⟫ p_i` and
  `x_i - x̄ ⟪x_i, x̄⟫` instead of `x_i - x̄`, and counterexamples on `S^1` (`N = 2, d = 2`).
* `Papers.arxiv_2208_05281.paperSecondOrderAdjointNegPosRHSErroneous`,
  `Papers.arxiv_2208_05281.erratum_secondadj_running_cost_counterexample`: compiled formula in
  `\eqref{secondadj}` (line 278) with `- (2 / N) (⟪x̄, x̄_i⟫ x̄ - x_i)` instead of
  `- (2 / N) (x̄ - x_i)`, and a counterexample on `T S^1` (`N = 2, d = 2`).
* `Papers.arxiv_2208_05281.erratum_thmcon_L2_not_pointwise_bounded`: explicit admissible control
  `u_0(t) = t^{-1/4} e_0` in `L^2([0, 1]; ℝ^1)` that is unbounded on `[0, 1]`, refuting the
  pointwise `L^∞` bound `‖u_i^k(t)‖ ≤ M` used in the proof of Theorem 2.2 (line 234).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-! ### 1. First-order `L²`-gradient sign discrepancy (`\eqref{gradfirst}`, L333) -/

section GradFirstErratum

variable {N d : ℕ}

/-- Compiled first-order `L²`-gradient expression from `\eqref{gradfirst}` (line 333), which writes
`+ ⟪p_j, x_j⟫ x_j` instead of `- ⟪p_j, x_j⟫ x_j`. -/
noncomputable def paperFirstOrderGradErroneous (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x p : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ((2 * lam) / N) • u i t + (p t i + ⟪p t i, x t i⟫_ℝ • x t i)

theorem paperFirstOrderGradErroneous_def (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x p : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) :
    paperFirstOrderGradErroneous lam u x p i t =
      ((2 * lam) / N) • u i t + (p t i + ⟪p t i, x t i⟫_ℝ • x t i) := by
  rfl

@[simp]
theorem paperFirstOrderGradErroneous_apply (lam : ℝ)
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (x p : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ) :
    paperFirstOrderGradErroneous lam u x p i t =
      ((2 * lam) / N) • u i t + (p t i + ⟪p t i, x t i⟫_ℝ • x t i) := by
  rfl

/-- Counterexample on `S^0` (`N = 1, d = 1`) showing that `paperFirstOrderGradErroneous` differs
from the exact `L²`-gradient `firstOrderGrad` when `⟪p_0(0), x_0(0)⟫ ≠ 0`: at `λ = 1`, `u = 0`,
`x_0(0) = e_0`, `p_0(0) = e_0`, the compiled expression yields `2 • e_0` whereas `firstOrderGrad`
yields `0`. -/
theorem erratum_gradfirst_sign_counterexample :
    let x : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 1
    let p : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 1
    let u : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    (∀ t, IsOnSphereConfig (x t)) ∧
      paperFirstOrderGradErroneous 1 u x p 0 0 ≠ firstOrderGrad 1 u x p 0 0 := by
  dsimp only
  simp only [isOnSphereConfig_iff]
  refine ⟨fun t i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    simp
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [firstOrderGrad_def, PiLp.add_apply] at h0

end GradFirstErratum

/-! ### 2. First-order adjoint equation discrepancies (`\eqref{adjeqfirst}`, L322–323) -/

section AdjEqFirstErratum

variable {N d : ℕ}

/-- Compiled first-order backward adjoint right-hand side `-dp_i/dt` from `\eqref{adjeqfirst}`
(lines 322–323), featuring `- ⟪x_i, x_j⟫ p_j` (instead of `- ⟪x_i, x_j⟫ p_i`) and the running-cost
term `(2 / N) (x_i - x̄ ⟪x_i, x̄⟫)` (instead of `(2 / N) (x_i - x̄)`). -/
noncomputable def paperFirstOrderAdjointNegRHSErroneous (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (κ / N) • ∑ j : Fin N,
      (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p j) -
    ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t +
    ((2 : ℝ) / N) • (x t i - ⟪x t i, meanPos (x t)⟫_ℝ • meanPos (x t))

theorem paperFirstOrderAdjointNegRHSErroneous_def (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    paperFirstOrderAdjointNegRHSErroneous κ x u t p i =
      (κ / N) • ∑ j : Fin N,
          (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p j) -
        ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t +
        ((2 : ℝ) / N) • (x t i - ⟪x t i, meanPos (x t)⟫_ℝ • meanPos (x t)) := by
  rfl

@[simp]
theorem paperFirstOrderAdjointNegRHSErroneous_apply (κ : ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (p : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    paperFirstOrderAdjointNegRHSErroneous κ x u t p i =
      (κ / N) • ∑ j : Fin N,
          (p j - ⟪x t i, p i⟫_ℝ • x t j - ⟪x t j, p j⟫_ℝ • x t j - ⟪x t i, x t j⟫_ℝ • p j) -
        ⟪u i t, x t i⟫_ℝ • p i - ⟪x t i, p i⟫_ℝ • u i t +
        ((2 : ℝ) / N) • (x t i - ⟪x t i, meanPos (x t)⟫_ℝ • meanPos (x t)) := by
  rfl

/-- Counterexample on `S^1` (`N = 2, d = 2`) isolating the running-cost projection discrepancy in
`\eqref{adjeqfirst}`: for orthogonal unit positions `x_0 = e_0`, `x_1 = e_1` and `u = 0`, `p = 0`,
the `0`-th coordinate of `paperFirstOrderAdjointNegRHSErroneous` is `3/4` whereas that of
`firstOrderAdjointNegRHS` is `1/2`. -/
theorem erratum_adjeqfirst_running_cost_counterexample :
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ i ↦ if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ t, IsOnSphereConfig (x t)) ∧
      paperFirstOrderAdjointNegRHSErroneous 1 x u 0 p 0 ≠
        firstOrderAdjointNegRHS 1 x u 0 p 0 := by
  dsimp only
  simp only [isOnSphereConfig_iff]
  refine ⟨fun t i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [paperFirstOrderAdjointNegRHSErroneous_def, firstOrderAdjointNegRHS_def,
      Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      EuclideanSpace.inner_single_left, PiLp.single_apply, PiLp.sub_apply,
      PiLp.smul_apply, meanPos_apply, inner_zero_left, inner_zero_right, smul_zero,
      zero_smul, sub_zero, add_zero, zero_add, smul_eq_mul] at h0
    norm_num at h0

/-- Counterexample on `S^1` (`N = 2, d = 2`) isolating the coupling index discrepancy (`p_j` vs
`p_i` in `- ⟪x_i, x_j⟫ p_j`): with unit positions `x_0 = e_0`, `x_1 = (e_0 + e_1) / √2` and
tangent adjoint `p_0 = 0`, `p_1 = (-e_0 + e_1) / √2` (`⟪x_1, p_1⟫ = 0`), `u = 0`, `κ = 2`,
`paperFirstOrderAdjointNegRHSErroneous` and `firstOrderAdjointNegRHS` differ in coordinate `0`. -/
theorem erratum_adjeqfirst_coupling_index_counterexample :
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ i ↦
      if i = 0 then EuclideanSpace.single 0 1
      else (1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then 0
      else (1 / Real.sqrt 2) • (-EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    (∀ t, IsOnSphereConfig (x t)) ∧
      (∀ t i, ⟪x t i, p i⟫_ℝ = 0) ∧
      paperFirstOrderAdjointNegRHSErroneous 2 x u 0 p 0 ≠
        firstOrderAdjointNegRHS 2 x u 0 p 0 := by
  dsimp only
  simp only [isOnSphereConfig_iff]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq]
  refine ⟨fun t i ↦ ?_, fun t i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · simp
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1 :
          EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [PiLp.add_apply]
        norm_num
      rw [hnorm, abs_of_pos (by positivity)]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  · fin_cases i
    · simp
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, inner_add_left, inner_add_right, inner_neg_right,
        EuclideanSpace.inner_single_left, PiLp.single_apply, zero_ne_one, mul_one, mul_zero]
      ring
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [paperFirstOrderAdjointNegRHSErroneous_def, firstOrderAdjointNegRHS_def,
      Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left, inner_add_right,
      inner_neg_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
      zero_ne_one, mul_one, mul_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.neg_apply, meanPos_apply, inner_zero_left, inner_zero_right,
      smul_zero, zero_smul, sub_zero, add_zero, zero_add, smul_eq_mul] at h0
    have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsne] at h0
    ring_nf at h0
    rw [hcube] at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end AdjEqFirstErratum

/-! ### 3. Second-order adjoint running-cost discrepancy (`\eqref{secondadj}`, L278) -/

section SecondAdjErratum

variable {N d : ℕ}

/-- Compiled second-order backward adjoint right-hand side `-dp_i/dt` from `\eqref{secondadj}`
(line 278), which contains `- (2 / N) (⟪x̄, x̄_i⟫ x̄ - x_i)` (with `x̄_i` corresponding to `x_i`)
instead of `- (2 / N) (x̄ - x_i)`. -/
noncomputable def paperSecondOrderAdjointNegPosRHSErroneous (m κ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  -(‖v t i‖ ^ 2) • q i +
    (κ / (m * N)) • ∑ j : Fin N,
      (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j - ⟪x t j, q j⟫_ℝ • x t j) -
    ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t -
    ((2 : ℝ) / N) • (⟪meanPos (x t), x t i⟫_ℝ • meanPos (x t) - x t i)

theorem paperSecondOrderAdjointNegPosRHSErroneous_def (m κ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    paperSecondOrderAdjointNegPosRHSErroneous m κ x v u t q i =
      -(‖v t i‖ ^ 2) • q i +
        (κ / (m * N)) • ∑ j : Fin N,
          (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j - ⟪x t j, q j⟫_ℝ • x t j) -
        ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t -
        ((2 : ℝ) / N) • (⟪meanPos (x t), x t i⟫_ℝ • meanPos (x t) - x t i) := by
  rfl

@[simp]
theorem paperSecondOrderAdjointNegPosRHSErroneous_apply (m κ : ℝ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (u : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    paperSecondOrderAdjointNegPosRHSErroneous m κ x v u t q i =
      -(‖v t i‖ ^ 2) • q i +
        (κ / (m * N)) • ∑ j : Fin N,
          (q j - ⟪x t i, x t j⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • x t j - ⟪x t j, q j⟫_ℝ • x t j) -
        ⟪u i t, x t i⟫_ℝ • q i - ⟪x t i, q i⟫_ℝ • u i t -
        ((2 : ℝ) / N) • (⟪meanPos (x t), x t i⟫_ℝ • meanPos (x t) - x t i) := by
  rfl

/-- Counterexample on `T S^1` (`N = 2, d = 2`) showing that
`paperSecondOrderAdjointNegPosRHSErroneous` differs from `secondOrderAdjointNegPosRHS`: for
orthogonal unit positions `x_0 = e_0`, `x_1 = e_1` and `v = 0`, `u = 0`, `q = 0`, the `0`-th
coordinate of `paperSecondOrderAdjointNegPosRHSErroneous` is `3/4` whereas that of
`secondOrderAdjointNegPosRHS` is `1/2`. -/
theorem erratum_secondadj_running_cost_counterexample :
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ i ↦ if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    let v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let q : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ t, IsTangentConfig (x t) (v t)) ∧
      paperSecondOrderAdjointNegPosRHSErroneous 1 1 x v u 0 q 0 ≠
        secondOrderAdjointNegPosRHS 1 1 x v u 0 q 0 := by
  dsimp only
  simp only [isTangentConfig_iff]
  refine ⟨fun t i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [paperSecondOrderAdjointNegPosRHSErroneous_def, secondOrderAdjointNegPosRHS_def,
      Nat.cast_ofNat, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real, PiLp.single_apply,
      PiLp.sub_apply, PiLp.smul_apply, meanPos_apply, inner_zero_left, inner_zero_right,
      smul_zero, zero_smul, sub_zero, add_zero, smul_eq_mul] at h0
    norm_num at h0

end SecondAdjErratum

/-! ### 4. Theorem 2.2 proof step: `L²([0, T]; ℝ^d)` controls need not be in `L^∞` (L234) -/

section TheoremTwoTwoPointwiseErratum

private lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  rw [hasDerivAt_iff_tendsto]
  have hcont : ContinuousAt
      (fun y : ℝ ↦ |Real.sqrt y - Real.sqrt x| / (2 * Real.sqrt x * (Real.sqrt y + Real.sqrt x)))
      x := by
    refine (continuous_abs.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.sub continuousAt_const)).div ?_ ?_
    · exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.add continuousAt_const)
    · have : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      positivity
  have hlim : Tendsto
      (fun y : ℝ ↦ |Real.sqrt y - Real.sqrt x| / (2 * Real.sqrt x * (Real.sqrt y + Real.sqrt x)))
      (𝓝 x) (𝓝 0) := by
    simpa using hcont.tendsto
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  simp only [Real.norm_eq_abs, smul_eq_mul]
  set a := Real.sqrt y
  set b := Real.sqrt x
  have ha : 0 < a := Real.sqrt_pos.mpr hy
  have hb : 0 < b := Real.sqrt_pos.mpr hx
  have hdiff : y - x = (a - b) * (a + b) := by
    have ha2 : a ^ 2 = y := Real.sq_sqrt hy.le
    have hb2 : b ^ 2 = x := Real.sq_sqrt hx.le
    linarith [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
  have hnum : a - b - (y - x) * (1 / (2 * b)) = -(a - b) ^ 2 / (2 * b) := by
    rw [hdiff]
    field_simp [hb.ne']
    ring
  rw [hnum, hdiff, abs_mul, abs_div, abs_neg, abs_pow, abs_of_pos (by positivity : 0 < a + b),
    abs_of_pos (by positivity : 0 < 2 * b), mul_inv]
  by_cases hab : a = b
  · simp [hab]
  · have hab_ne : |a - b| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab)
    field_simp [hab_ne, hb.ne', (by positivity : 0 < a + b)]

private lemma integrableOn_rpow_neg_half_Icc :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Icc (0 : ℝ) 1) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * Real.sqrt t) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul Real.continuous_sqrt.continuousOn
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (t ^ (-(1 / 2 : ℝ))) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_real_sqrt ht.1).const_mul 2
    have hval : 2 * (1 / (2 * Real.sqrt t)) = t ^ (-(1 / 2 : ℝ)) := by
      have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
      rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
      field_simp [hsq]
    rwa [hval] at h1
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ t ^ (-(1 / 2 : ℝ)) :=
    fun t ht ↦ Real.rpow_nonneg ht.1.le _
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos

/-- Explicit counterexample on `[0, 1]` (`N = 1, d = 1`) showing that an admissible control
`u ∈ L²([0, 1]; ℝ^1)` need not satisfy a pointwise uniform bound `‖u_0(t)‖ ≤ M` for all
`t ∈ [0, 1]`, refuting the estimate `max_i ‖u_i^k(t)‖ ≤ M` at line 234 in the proof of
Theorem 2.2. -/
theorem erratum_thmcon_L2_not_pointwise_bounded :
    let u : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ t ↦
      if 0 < t then EuclideanSpace.single 0 (t ^ (-(1 / 4 : ℝ))) else 0
    IsAdmissibleControl 1 u ∧ ∀ C : ℝ, ∃ t ∈ Icc (0 : ℝ) 1, C < ‖u 0 t‖ := by
  dsimp only
  simp only [isAdmissibleControl_iff]
  refine ⟨fun i ↦ ?_, fun C ↦ ?_⟩
  · fin_cases i
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ if 0 < t then EuclideanSpace.single (0 : Fin 1) (t ^ (-(1 / 4 : ℝ))) else 0)
        (volume.restrict (Icc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (t ^ (-(1 / 4 : ℝ))) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
          (Ioc (0 : ℝ) 1) :=
        (continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioc (0 : ℝ) 1) ↦ Or.inl ht.1.ne').smul
          continuousOn_const
      refine (hcont.aestronglyMeasurable measurableSet_Ioc).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [ht.1, ↓reduceIte]
      ext k
      fin_cases k
      simp [PiLp.smul_apply]
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine integrableOn_rpow_neg_half_Icc.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    by_cases ht0 : 0 < t
    · simp only [ht0, ↓reduceIte, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      norm_num
    · have hteq : t = 0 := le_antisymm (not_lt.mp ht0) ht.1
      subst hteq
      simp
  · set B : ℝ := max C 1 + 1
    have hB1 : 1 < B := by
      have : 1 ≤ max C 1 := le_max_right C 1
      linarith
    have hB0 : 0 < B := by linarith
    refine ⟨B ^ (-4 : ℝ), ⟨Real.rpow_nonneg hB0.le _, ?_⟩, ?_⟩
    · calc B ^ (-4 : ℝ) ≤ (1 : ℝ) ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hB1.le (by norm_num)
        _ = 1 := Real.one_rpow _
    · have htpos : 0 < B ^ (-4 : ℝ) := Real.rpow_pos_of_pos hB0 _
      simp only [htpos, ↓reduceIte, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg htpos.le _)]
      rw [← Real.rpow_mul hB0.le]
      norm_num
      have : C ≤ max C 1 := le_max_left C 1
      linarith [show B ^ (1 : ℝ) = B from Real.rpow_one B]

end TheoremTwoTwoPointwiseErratum

end Papers.arxiv_2208_05281
