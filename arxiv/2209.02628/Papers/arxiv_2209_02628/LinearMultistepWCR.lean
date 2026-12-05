module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.LinearAlgebra.Matrix.SkewSymmetric.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.StabilityRegion
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2209_02628.Defs
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Multistep Schemes, WCR Assembly, Complexity, Cholesky, and Regression Bridge

Formalization of Sections 2.3–2.4 and Appendices B–D of Lu, Zeng, Jiang, Zhu, and Hu
(`arXiv:2209.02628`) under standard Lean axioms (with Algorithm 1 and STRidge in
`Papers.arxiv_2209_02628.STRidge`):

- **Section 2.3 (Linear Multistep Methods)**: trapezoidal rule (`am2`), higher-order Adams-Moulton
  schemes (`adamsMoulton2`, `adamsMoulton3`, `adamsMoulton4`), backward differentiation formulas
  (`bdf1`, `bdf2`, `bdf3`), fourth-order Milne method (`milneMethod`, zero-stability
  `isZeroStable_milneMethod`, weak instability `exists_real_instability_milneMethod`), variable
  step-size trapezoidal rule (`varStepTrapDefect`), and variable step-size BDF2
  (`varStepBDF2Defect`).
- **Section 2.4 (Polynomial Basis, WCR Assembly, and Trapezoidal Example)**: cardinality
  $\binom{p+d}{p}$ of the degree-$\le p$ polynomial dictionary (`card_polyMultiIndices`),
  `HasAlgebraicGrowth` of polynomial monomials (`hasAlgebraicGrowth_polyMonomial`), WCR assembly
  identities (`snapshotMatrix_mulVec_eq`, `stackedRhs_eq_residual_add_mulVec`), and the
  trapezoidal example linear system (`trapezoidal_example_system_eq`).
- **Appendices B–D (Complexity, Cholesky, and OLS/Tikhonov Bridge)**: linear-in-dimension WCR
  complexity bound (`wcr_complexity_linear_in_dim`), diffusion symmetrization and Cholesky
  factorization (`exists_cholesky_sigma_of_posDef`, `existsUnique_cholesky_sigma_of_posDef`,
  `exists_cholesky_sigma_of_posSemidef`), global optimality of OLS and Tikhonov/ridge regression
  via `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`
  (`isMinOn_sum_sq_sub_mulVec_iff_eq_pinv_mulVec`,
  `isMinOn_sum_sq_add_mul_sum_sq_iff_eq_tikhonovMatrix_mulVec`,
  `isMinOn_tikhonovObjective_toLp_iff`), and left-invertibility of full-column-rank pseudoinverses
  (`pinv_mul_self_of_mulVec_injective`).
-/

public section

namespace Papers.arxiv_2209_02628

open LinearMultistep Polynomial
open scoped BigOperators Matrix

/-! ### 1. Section 2.3: Equal-Step and Variable-Step Linear Multistep Methods -/

/-- Explicit scalar defect formula for the 1-step Adams-Moulton trapezoidal rule `am2`:
$\mathcal{L}_{\mathrm{am2}}[y, f; t, h] = (y(t + h) - y(t)) - \frac{h}{2}(f(t + h) + f(t))$. -/
theorem am2_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    am2.multistepDefect y f t h = (y (t + h) - y t) - (h / 2) * (f (t + h) + f t) := by
  rw [multistepDefect_apply, am2_def, adamsMethod_alpha, adamsMethod_beta, Fin.sum_univ_two]
  simp [adamsAlpha_def]; ring

/-- The trapezoidal rule equation $y(t + h) - y(t) = \frac{h}{2}(f(t + h) + f(t))$ holds iff the
`am2` multistep defect vanishes. -/
theorem am2_multistepDefect_eq_zero_iff (y f : ℝ → ℝ) (t h : ℝ) :
    am2.multistepDefect y f t h = 0 ↔ y (t + h) - y t = (h / 2) * (f (t + h) + f t) := by
  rw [am2_multistepDefect_eq, sub_eq_zero]

/-- The 1-step Adams-Moulton trapezoidal rule `am2` is zero-stable. -/
theorem isZeroStable_am2 : am2.IsZeroStable :=
  am2_def ▸ isZeroStable_adamsMethod (by decide : 1 ≤ 1) _

/-- Section 2.3 properties of `am2`: normalized, implicit, exact order $2$ ($C_3 = -1/12$),
zero-stable, and $A$-stable. -/
theorem am2_properties :
    am2.IsNormalized ∧ ¬ am2.IsExplicit ∧ am2.IsConsistentOfOrder 2 ∧
      am2.errorConstant 3 = -1 / 12 ∧ ¬ am2.IsConsistentOfOrder 3 ∧
      am2.IsZeroStable ∧ am2.IsMultistepAStable :=
  ⟨isNormalized_am2, not_isExplicit_am2, isConsistentOfOrder_am2, errorConstant_am2_three,
    not_isConsistentOfOrder_am2_three, isZeroStable_am2, isMultistepAStable_am2⟩

/-- Explicit scalar defect formula for the 2-step Adams-Moulton method `adamsMoulton2`. -/
theorem adamsMoulton2_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    adamsMoulton2.multistepDefect y f t h =
      (y (t + 2 * h) - y (t + h)) -
        (h / 12) * (5 * f (t + 2 * h) + 8 * f (t + h) - f t) := by
  rw [multistepDefect_apply, adamsMoulton2_def, adamsMethod_alpha, adamsMethod_beta,
    Fin.sum_univ_three]
  simp [adamsAlpha_def]; ring

/-- Section 2.3 properties of `adamsMoulton2`: normalized, implicit, exact order $3$
($C_4 = -1/24$), and zero-stable. -/
theorem adamsMoulton2_properties :
    adamsMoulton2.IsNormalized ∧ ¬ adamsMoulton2.IsExplicit ∧
      adamsMoulton2.IsConsistentOfOrder 3 ∧ adamsMoulton2.errorConstant 4 = -1 / 24 ∧
      ¬ adamsMoulton2.IsConsistentOfOrder 4 ∧ adamsMoulton2.IsZeroStable :=
  ⟨isNormalized_adamsMoulton2, not_isExplicit_adamsMoulton2, isConsistentOfOrder_adamsMoulton2,
    errorConstant_four_adamsMoulton2,
    fun h4 ↦ by have h0 := h4 4 le_rfl; rw [errorConstant_four_adamsMoulton2] at h0; norm_num at h0,
    isZeroStable_adamsMoulton2⟩

/-- Explicit scalar defect formula for the 3-step Adams-Moulton method `adamsMoulton3`. -/
theorem adamsMoulton3_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    adamsMoulton3.multistepDefect y f t h =
      (y (t + 3 * h) - y (t + 2 * h)) -
        (h / 24) * (9 * f (t + 3 * h) + 19 * f (t + 2 * h) - 5 * f (t + h) + f t) := by
  rw [multistepDefect_apply, adamsMoulton3_def, adamsMethod_alpha, adamsMethod_beta,
    Fin.sum_univ_four]
  simp [adamsAlpha_def]; ring

/-- Section 2.3 properties of `adamsMoulton3`: normalized, implicit, exact order $4$
($C_5 = -19/720$), and zero-stable. -/
theorem adamsMoulton3_properties :
    adamsMoulton3.IsNormalized ∧ ¬ adamsMoulton3.IsExplicit ∧
      adamsMoulton3.IsConsistentOfOrder 4 ∧ adamsMoulton3.errorConstant 5 = -19 / 720 ∧
      ¬ adamsMoulton3.IsConsistentOfOrder 5 ∧ adamsMoulton3.IsZeroStable :=
  ⟨isNormalized_adamsMoulton3, not_isExplicit_adamsMoulton3, isConsistentOfOrder_adamsMoulton3,
    errorConstant_five_adamsMoulton3,
    fun h5 ↦ by have h0 := h5 5 le_rfl; rw [errorConstant_five_adamsMoulton3] at h0; norm_num at h0,
    isZeroStable_adamsMoulton3⟩

/-- Explicit scalar defect formula for the 4-step Adams-Moulton method `adamsMoulton4`. -/
theorem adamsMoulton4_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    adamsMoulton4.multistepDefect y f t h =
      (y (t + 4 * h) - y (t + 3 * h)) -
        (h / 720) * (251 * f (t + 4 * h) + 646 * f (t + 3 * h) -
          264 * f (t + 2 * h) + 106 * f (t + h) - 19 * f t) := by
  rw [multistepDefect_apply, adamsMoulton4_def, adamsMethod_alpha, adamsMethod_beta,
    Fin.sum_univ_five]
  simp [adamsAlpha_def]; ring

/-- Section 2.3 properties of `adamsMoulton4`: normalized, implicit, exact order $5$
($C_6 = -3/160$), and zero-stable. -/
theorem adamsMoulton4_properties :
    adamsMoulton4.IsNormalized ∧ ¬ adamsMoulton4.IsExplicit ∧
      adamsMoulton4.IsConsistentOfOrder 5 ∧ adamsMoulton4.errorConstant 6 = -3 / 160 ∧
      ¬ adamsMoulton4.IsConsistentOfOrder 6 ∧ adamsMoulton4.IsZeroStable :=
  ⟨isNormalized_adamsMoulton4, not_isExplicit_adamsMoulton4, isConsistentOfOrder_adamsMoulton4,
    errorConstant_six_adamsMoulton4,
    fun h6 ↦ by have h0 := h6 6 le_rfl; rw [errorConstant_six_adamsMoulton4] at h0; norm_num at h0,
    isZeroStable_adamsMoulton4⟩

/-- Explicit scalar defect formula for `bdf1` (Backward Euler). -/
theorem bdf1_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    bdf1.multistepDefect y f t h = (y (t + h) - y t) - h * f (t + h) := by
  have hbdf1 : bdf1 = ⟨![-1, 1], ![0, 1]⟩ := rfl
  rw [multistepDefect_apply, hbdf1, Fin.sum_univ_two]; simp; ring

/-- Section 2.3 properties of `bdf1`: normalized, implicit, exact order $1$, zero- and $A$-stable.
-/
theorem bdf1_properties :
    bdf1.IsNormalized ∧ ¬ bdf1.IsExplicit ∧ bdf1.IsConsistentOfOrder 1 ∧
      bdf1.errorConstant 2 = -1 / 2 ∧ ¬ bdf1.IsConsistentOfOrder 2 ∧
      bdf1.IsZeroStable ∧ bdf1.IsMultistepAStable :=
  ⟨isNormalized_bdf1, not_isExplicit_bdf1, isConsistentOfOrder_bdf1, errorConstant_two_bdf1,
    fun h2 ↦ by have h0 := h2 2 le_rfl; rw [errorConstant_two_bdf1] at h0; norm_num at h0,
    isZeroStable_bdf1, isMultistepAStable_bdf1⟩

/-- Explicit scalar defect formula for `bdf2`. -/
theorem bdf2_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    bdf2.multistepDefect y f t h =
      (y (t + 2 * h) - (4 / 3 : ℝ) * y (t + h) + (1 / 3 : ℝ) * y t) -
        (2 / 3 : ℝ) * h * f (t + 2 * h) := by
  have hbdf2 : bdf2 = ⟨![1 / 3, -4 / 3, 1], ![0, 0, 2 / 3]⟩ := rfl
  rw [multistepDefect_apply, hbdf2, Fin.sum_univ_three]; simp; ring

/-- Section 2.3 properties of `bdf2`: normalized, implicit, exact order $2$, zero- and $A$-stable.
-/
theorem bdf2_properties :
    bdf2.IsNormalized ∧ ¬ bdf2.IsExplicit ∧ bdf2.IsConsistentOfOrder 2 ∧
      bdf2.errorConstant 3 = -2 / 9 ∧ ¬ bdf2.IsConsistentOfOrder 3 ∧
      bdf2.IsZeroStable ∧ bdf2.IsMultistepAStable := by
  have hbdf2 : bdf2 = ⟨![1 / 3, -4 / 3, 1], ![0, 0, 2 / 3]⟩ := rfl
  refine ⟨isNormalized_bdf2, by rw [isExplicit_iff, hbdf2]; simp, isConsistentOfOrder_bdf2,
    errorConstant_three_bdf2,
    fun h3 ↦ by have h0 := h3 3 le_rfl; rw [errorConstant_three_bdf2] at h0; norm_num at h0,
    isZeroStable_bdf2, isMultistepAStable_bdf2⟩

/-- Explicit scalar defect formula for `bdf3`. -/
theorem bdf3_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    bdf3.multistepDefect y f t h =
      (y (t + 3 * h) - (18 / 11 : ℝ) * y (t + 2 * h) + (9 / 11 : ℝ) * y (t + h) -
        (2 / 11 : ℝ) * y t) - (6 / 11 : ℝ) * h * f (t + 3 * h) := by
  have hbdf3 : bdf3 = ⟨![-2 / 11, 9 / 11, -18 / 11, 1], ![0, 0, 0, 6 / 11]⟩ := rfl
  rw [multistepDefect_apply, hbdf3, Fin.sum_univ_four]; simp; ring

/-- Section 2.3 properties of `bdf3`: normalized, implicit, exact order $3$, zero-stable,
and not $A$-stable. -/
theorem bdf3_properties :
    bdf3.IsNormalized ∧ ¬ bdf3.IsExplicit ∧ bdf3.IsConsistentOfOrder 3 ∧
      bdf3.errorConstant 4 = -3 / 22 ∧ ¬ bdf3.IsConsistentOfOrder 4 ∧
      bdf3.IsZeroStable ∧ ¬ bdf3.IsMultistepAStable := by
  have hbdf3 : bdf3 = ⟨![-2 / 11, 9 / 11, -18 / 11, 1], ![0, 0, 0, 6 / 11]⟩ := rfl
  refine ⟨isNormalized_bdf3, by rw [isExplicit_iff, hbdf3]; simp, isConsistentOfOrder_bdf3,
    errorConstant_four_bdf3,
    fun h4 ↦ by have h0 := h4 4 le_rfl; rw [errorConstant_four_bdf3] at h0; norm_num at h0,
    isZeroStable_bdf3, not_isMultistepAStable_bdf3⟩

/-- The 2-step Milne linear multistep method
$y_{n+2} - y_n = \frac{h}{3}(f_{n+2} + 4 f_{n+1} + f_n)$. -/
noncomputable def milneMethod : LinearMultistep 2 :=
  ⟨![-1, 0, 1], ![1 / 3, 4 / 3, 1 / 3]⟩

lemma milneMethod_def : milneMethod = ⟨![-1, 0, 1], ![1 / 3, 4 / 3, 1 / 3]⟩ := by rfl
@[simp] lemma milneMethod_alpha : milneMethod.alpha = ![-1, 0, 1] := by rfl
@[simp] lemma milneMethod_beta : milneMethod.beta = ![1 / 3, 4 / 3, 1 / 3] := by rfl

/-- The Milne method is normalized ($\alpha_2 = 1$). -/
theorem isNormalized_milneMethod : milneMethod.IsNormalized := by simp [isNormalized_iff]

/-- The Milne method is implicit ($\beta_2 = 1/3 \ne 0$). -/
theorem not_isExplicit_milneMethod : ¬ milneMethod.IsExplicit := by
  rw [isExplicit_iff, milneMethod_beta]; simp

/-- Explicit scalar defect formula for the 2-step Milne method. -/
theorem milneMethod_multistepDefect_eq (y f : ℝ → ℝ) (t h : ℝ) :
    milneMethod.multistepDefect y f t h =
      (y (t + 2 * h) - y t) - (h / 3) * (f (t + 2 * h) + 4 * f (t + h) + f t) := by
  rw [multistepDefect_apply, milneMethod_alpha, milneMethod_beta, Fin.sum_univ_three]; simp; ring

/-- The Milne method equation $y(t + 2h) - y(t) = \frac{h}{3}(f(t + 2h) + 4 f(t + h) + f(t))$
holds iff the `milneMethod` multistep defect vanishes. -/
theorem milneMethod_multistepDefect_eq_zero_iff (y f : ℝ → ℝ) (t h : ℝ) :
    milneMethod.multistepDefect y f t h = 0 ↔
      y (t + 2 * h) - y t = (h / 3) * (f (t + 2 * h) + 4 * f (t + h) + f t) := by
  rw [milneMethod_multistepDefect_eq, sub_eq_zero]

/-- The 2-step Milne method is consistent of order $4$. -/
theorem isConsistentOfOrder_milneMethod : milneMethod.IsConsistentOfOrder 4 := by
  intro q hq; interval_cases q
  · simp [milneMethod_alpha, Fin.sum_univ_three]
  all_goals simp [milneMethod_alpha, milneMethod_beta, Fin.sum_univ_three, Nat.factorial]; norm_num

/-- The fifth error constant of the Milne method is $C_5 = -1/90$. -/
theorem errorConstant_milneMethod_five : milneMethod.errorConstant 5 = -1 / 90 := by
  simp [milneMethod_alpha, milneMethod_beta, Fin.sum_univ_three, Nat.factorial]; norm_num

/-- The 2-step Milne method is not consistent of order $5$ (so its exact order is $4$). -/
theorem not_isConsistentOfOrder_milneMethod_five : ¬ milneMethod.IsConsistentOfOrder 5 := by
  intro h5; have h0 := h5 5 le_rfl; rw [errorConstant_milneMethod_five] at h0; norm_num at h0

/-- The 2-step Milne method is zero-stable (sharing $\alpha = (-1, 0, 1)$ with `leapFrog`). -/
theorem isZeroStable_milneMethod : milneMethod.IsZeroStable := by
  have hcomp : milneMethod.companionMatrix = leapFrog.companionMatrix := by
    ext r s; simp [companionMatrix_apply, milneMethod_alpha, leapFrog_def]
  simpa [isZeroStable_def, hcomp] using isZeroStable_leapFrog

/-- The first generating polynomial of `milneMethod` has parasitic unit-circle root
$\zeta = -1$. -/
theorem aeval_neg_one_rhoPoly_milneMethod : aeval (-1 : ℂ) milneMethod.rhoPoly = 0 := by
  simp [rhoPoly_def, milneMethod_alpha, Fin.sum_univ_three]

/-- Weak instability of the 2-step Milne method at the parasitic root $\zeta = -1$: for every
real $q < 0$, the stability polynomial $\pi_{\mathrm{Milne}}(\zeta; q)$ has a real root
$\zeta < -1$ (so $|\zeta| > 1$ and the parasitic mode grows). -/
theorem exists_real_instability_milneMethod {q : ℝ} (hq : q < 0) :
    ∃ ζ : ℝ, ζ < -1 ∧ (milneMethod.stabilityPoly (q : ℂ)).eval (ζ : ℂ) = 0 := by
  let r : ℝ := Real.sqrt (3 * q ^ 2 + 9)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = 3 * q ^ 2 + 9 := Real.sq_sqrt (by positivity)
  have hden : 0 < 3 - q := by linarith
  let ζ : ℝ := (2 * q - r) / (3 - q)
  refine ⟨ζ, ?_, ?_⟩
  · rw [div_lt_iff₀ hden]
    have hlt : q + 3 < r := by
      by_cases hq3 : q + 3 ≤ 0
      · linarith
      · have hsq : (q + 3) ^ 2 < r ^ 2 := by rw [hrsq]; nlinarith
        exact (sq_lt_sq₀ (by linarith) hrpos.le).mp (by linarith)
    linarith
  · have hquad : (3 - q) * ζ ^ 2 - 4 * q * ζ - (3 + q) = 0 := by
      dsimp [ζ]; field_simp [hden.ne']; linear_combination hrsq
    have hrho : aeval (ζ : ℂ) milneMethod.rhoPoly = (ζ : ℂ) ^ 2 - 1 := by
      simp [rhoPoly_def, milneMethod_alpha, Fin.sum_univ_three]; ring
    have hsig : aeval (ζ : ℂ) milneMethod.sigmaPoly =
        (1 / 3 : ℂ) * ((ζ : ℂ) ^ 2 + 4 * (ζ : ℂ) + 1) := by
      simp [sigmaPoly_def, milneMethod_beta, Fin.sum_univ_three]; ring
    rw [eval_stabilityPoly, hrho, hsig]
    have hquadC : (3 - (q : ℂ)) * (ζ : ℂ) ^ 2 - 4 * (q : ℂ) * (ζ : ℂ) - (3 + (q : ℂ)) = 0 := by
      exact_mod_cast hquad
    linear_combination hquadC / 3

/-- The 2-step Milne method is not $A$-stable (failing for every $q < 0$, e.g. $q = -1$, via
weak instability at the parasitic root $-1$). -/
theorem not_isMultistepAStable_milneMethod : ¬ milneMethod.IsMultistepAStable := by
  rw [isMultistepAStable_iff]; intro h
  obtain ⟨ζ, hζ_lt, hζ_root⟩ := exists_real_instability_milneMethod (q := -1) (by norm_num)
  have hnorm := (h (-1 : ℂ) (by simp)).2 (ζ : ℂ) (by simpa using hζ_root)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith [neg_le_abs ζ]

/-- Section 2.3 properties of `milneMethod`: normalized, implicit, exact order $4$
($C_5 = -1/90$), zero-stable, and not $A$-stable (weakly unstable at root $-1$). -/
theorem milneMethod_properties :
    milneMethod.IsNormalized ∧ ¬ milneMethod.IsExplicit ∧
      milneMethod.IsConsistentOfOrder 4 ∧ milneMethod.errorConstant 5 = -1 / 90 ∧
      ¬ milneMethod.IsConsistentOfOrder 5 ∧ milneMethod.IsZeroStable ∧
      ¬ milneMethod.IsMultistepAStable :=
  ⟨isNormalized_milneMethod, not_isExplicit_milneMethod, isConsistentOfOrder_milneMethod,
    errorConstant_milneMethod_five, not_isConsistentOfOrder_milneMethod_five,
    isZeroStable_milneMethod, not_isMultistepAStable_milneMethod⟩

/-- Defect of the variable step-size trapezoidal rule on $[t_0, t_1]$. -/
noncomputable def varStepTrapDefect (y f : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  (y t₁ - y t₀) - ((t₁ - t₀) / 2) * (f t₁ + f t₀)

lemma varStepTrapDefect_def (y f : ℝ → ℝ) : varStepTrapDefect y f =
    fun t₀ t₁ ↦ (y t₁ - y t₀) - ((t₁ - t₀) / 2) * (f t₁ + f t₀) := by rfl
@[simp] lemma varStepTrapDefect_apply (y f : ℝ → ℝ) (t₀ t₁ : ℝ) :
    varStepTrapDefect y f t₀ t₁ = (y t₁ - y t₀) - ((t₁ - t₀) / 2) * (f t₁ + f t₀) := by rfl

private lemma poly_eq_quadratic {P : ℝ[X]} (hP : P.degree ≤ 2) :
    P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
  have hnat : P.natDegree ≤ 2 := Polynomial.natDegree_le_of_degree_le hP
  have hsum : P = ∑ k ∈ Finset.range 3, C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (n := 3) (by omega)
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_zero, pow_one]

private lemma poly_eval_and_deriv_quadratic {P : ℝ[X]} (hP : P.degree ≤ 2) :
    (∀ t, P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2) ∧
    (∀ t, P.derivative.eval t = P.coeff 1 + 2 * P.coeff 2 * t) := by
  have hquad := poly_eq_quadratic hP
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · (conv_lhs => rw [hquad]); simp
  · (conv_lhs => rw [hquad]); simp [Polynomial.derivative_pow]; ring

/-- The variable step-size trapezoidal rule is exact on all real polynomials of degree $\le 2$. -/
theorem varStepTrapDefect_polynomial_eq_zero (P : ℝ[X]) (hP : P.degree ≤ 2) (t₀ t₁ : ℝ) :
    varStepTrapDefect (fun t ↦ P.eval t) (fun t ↦ P.derivative.eval t) t₀ t₁ = 0 := by
  obtain ⟨heval, hderiv⟩ := poly_eval_and_deriv_quadratic hP
  simp only [varStepTrapDefect_apply, heval, hderiv]; ring

/-- Defect of the variable step-size 2-step BDF2 scheme on $t_0 < t_1 < t_2$. -/
noncomputable def varStepBDF2Defect (y f : ℝ → ℝ) (t₀ t₁ t₂ : ℝ) : ℝ :=
  let h₀ := t₁ - t₀; let h₁ := t₂ - t₁; let ω := h₁ / h₀
  y t₂ - ((1 + ω) ^ 2 / (1 + 2 * ω)) * y t₁ + (ω ^ 2 / (1 + 2 * ω)) * y t₀ -
    h₁ * ((1 + ω) / (1 + 2 * ω)) * f t₂

lemma varStepBDF2Defect_def (y f : ℝ → ℝ) : varStepBDF2Defect y f = fun t₀ t₁ t₂ ↦
    let h₀ := t₁ - t₀; let h₁ := t₂ - t₁; let ω := h₁ / h₀
    y t₂ - ((1 + ω) ^ 2 / (1 + 2 * ω)) * y t₁ + (ω ^ 2 / (1 + 2 * ω)) * y t₀ -
      h₁ * ((1 + ω) / (1 + 2 * ω)) * f t₂ := by rfl

@[simp] lemma varStepBDF2Defect_apply (y f : ℝ → ℝ) (t₀ t₁ t₂ : ℝ) :
    varStepBDF2Defect y f t₀ t₁ t₂ =
      y t₂ - ((1 + (t₂ - t₁) / (t₁ - t₀)) ^ 2 / (1 + 2 * ((t₂ - t₁) / (t₁ - t₀)))) * y t₁ +
        (((t₂ - t₁) / (t₁ - t₀)) ^ 2 / (1 + 2 * ((t₂ - t₁) / (t₁ - t₀)))) * y t₀ -
        (t₂ - t₁) * ((1 + (t₂ - t₁) / (t₁ - t₀)) / (1 + 2 * ((t₂ - t₁) / (t₁ - t₀)))) *
          f t₂ := by rfl

/-- For positive step sizes $h_0 = t_1 - t_0 > 0$ and $h_1 = t_2 - t_1 > 0$, the variable
step-size 2-step BDF2 scheme is exact on all real polynomials of degree $\le 2$. -/
theorem varStepBDF2Defect_polynomial_eq_zero (P : ℝ[X]) (hP : P.degree ≤ 2) {t₀ t₁ t₂ : ℝ}
    (h₀ : 0 < t₁ - t₀) (h₁ : 0 < t₂ - t₁) :
    varStepBDF2Defect (fun t ↦ P.eval t) (fun t ↦ P.derivative.eval t) t₀ t₁ t₂ = 0 := by
  obtain ⟨heval, hderiv⟩ := poly_eval_and_deriv_quadratic hP
  have h0ne : t₁ - t₀ ≠ 0 := ne_of_gt h₀
  have hωpos : 0 < (t₂ - t₁) / (t₁ - t₀) := div_pos h₁ h₀
  have hden : 1 + 2 * ((t₂ - t₁) / (t₁ - t₀)) ≠ 0 := by linarith
  simp only [varStepBDF2Defect_apply, heval, hderiv]; field_simp [h0ne, hden]; ring

/-- When $h_1 = h_0 = h \ne 0$ ($\omega = 1$), the variable step-size BDF2 defect reduces
identically to the normalized `bdf2` multistep defect. -/
theorem varStepBDF2Defect_eq_bdf2_of_equal_step (y f : ℝ → ℝ) (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    varStepBDF2Defect y f t₀ (t₀ + h) (t₀ + 2 * h) = bdf2.multistepDefect y f t₀ h := by
  have hsub1 : t₀ + h - t₀ = h := by ring
  have hsub2 : t₀ + 2 * h - (t₀ + h) = h := by ring
  have hbdf2 : bdf2 = ⟨![1 / 3, -4 / 3, 1], ![0, 0, 2 / 3]⟩ := rfl
  rw [varStepBDF2Defect_apply, hsub1, hsub2, div_self hh, multistepDefect_apply, hbdf2,
    Fin.sum_univ_three]; simp; ring

/-! ### 2. Section 2.4: Polynomial Multi-Index Basis, WCR Assembly, and Trapezoidal Example -/

/-- The complete $d$-variable polynomial dictionary of total degree $\le p$
(`Polynomial.Chebyshev.boundedDegreeMultiIndices d p`) has cardinality $\binom{p + d}{p}$. -/
theorem card_polyMultiIndices (d p : ℕ) :
    (Polynomial.Chebyshev.boundedDegreeMultiIndices d p).card = Nat.choose (p + d) p := by
  rw [Polynomial.Chebyshev.card_boundedDegreeMultiIndices]
  simpa [Nat.add_sub_cancel_left] using Nat.choose_symm (Nat.le_add_right p d)

/-- Every multivariate polynomial basis monomial $\mathbf{x} \mapsto \prod_{i=1}^d x_i^{\alpha_i}$
satisfies `HasAlgebraicGrowth` with exponent $\sum_{i=1}^d \alpha_i$. -/
theorem hasAlgebraicGrowth_polyMonomial (d : ℕ) (α : Fin d → ℕ) :
    HasAlgebraicGrowth (fun x : Fin d → ℝ ↦ ∏ i : Fin d, (x i) ^ (α i)) := by
  rw [hasAlgebraicGrowth_iff]
  refine ⟨1, zero_le_one, ∑ i : Fin d, α i, fun x ↦ ?_⟩
  rw [one_mul, Finset.abs_prod]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)), |x i ^ α i| ≤ (1 + ‖x‖) ^ (α i) := by
    intro i _; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((norm_le_pi_norm x i).trans (le_add_of_nonneg_left zero_le_one)) (α i)
  have hprod : ∀ s : Finset (Fin d),
      ∏ i ∈ s, |x i ^ α i| ≤ ∏ i ∈ s, (1 + ‖x‖) ^ (α i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (hle i (Finset.mem_univ i)) ih
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  calc ∏ i : Fin d, |x i ^ α i| ≤ ∏ i : Fin d, (1 + ‖x‖) ^ (α i) := hprod Finset.univ
    _ = (1 + ‖x‖) ^ ∑ i : Fin d, α i := Finset.prod_pow_eq_pow_sum Finset.univ α (1 + ‖x‖)

/-- Every finite linear combination of multivariate polynomial basis monomials satisfies
`HasAlgebraicGrowth`. -/
theorem hasAlgebraicGrowth_polyCombination (d : ℕ) (S : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) :
    HasAlgebraicGrowth (fun x : Fin d → ℝ ↦ ∑ α ∈ S, c α * ∏ i : Fin d, (x i) ^ (α i)) :=
  hasAlgebraicGrowth_sum S c _ fun α _ ↦ hasAlgebraicGrowth_polyMonomial d α

/-- Exact snapshot regression identity: multiplying `snapshotMatrix Λ samples ψ` by `ζ`
evaluates the empirical average of the Fokker-Planck backward generator. -/
theorem snapshotMatrix_mulVec_eq {d b L N : ℕ}
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζ : CoeffIdx d b → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ) (l : Fin L) :
    (snapshotMatrix Λ samples ψ).mulVec ζ l =
      empiricalAvg (samples l)
        (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζ y)
          (fun y _ ↦ evalDiffusion Λ ζ y) ψ x 0) := by
  simp only [Matrix.mulVec, dotProduct, snapshotMatrix_apply, empiricalAvg_apply]
  have hmul : ∀ col : CoeffIdx d b,
      (N : ℝ)⁻¹ * (∑ n : Fin N, basisTestFeature Λ ψ col (samples l n)) * ζ col =
        (N : ℝ)⁻¹ * ∑ n : Fin N, basisTestFeature Λ ψ col (samples l n) * ζ col := fun col ↦ by
    rw [mul_assoc, Finset.sum_mul]
  simp_rw [hmul, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [generatorAction_apply, evalDrift_apply, evalDiffusion_apply, basisTestFeature_inl]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [basisTestFeature_inr]; ring

/-- Exact WCR linear system decomposition (`stackedRhs = empiricalDiscreteResidual + A ζ*`). -/
theorem stackedRhs_eq_residual_add_mulVec {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζstar : CoeffIdx d b → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (Δt : ℝ) (r : Fin Mtest × Fin (L - k)) :
    stackedRhs M samples ψ Δt r =
      empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
        samples (ψ r.1) Δt r.2 +
        (stackedMatrix M Λ samples ψ).mulVec ζstar r := by
  have hmv : (stackedMatrix M Λ samples ψ).mulVec ζstar r =
      ∑ j : Fin (k + 1), M.beta j *
        empiricalAvg (samples ⟨r.2.1 + j.1, by omega⟩)
          (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
            (fun y _ ↦ evalDiffusion Λ ζstar y) (ψ r.1) x 0) := by
    simp only [Matrix.mulVec, dotProduct, stackedMatrix_apply, lmmBlockMatrix_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← snapshotMatrix_mulVec_eq Λ ζstar samples (ψ r.1) ⟨r.2.1 + j.1, by omega⟩]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hmv, empiricalDiscreteResidual_apply, stackedRhs_apply, sub_add_cancel]

/-- The WCR stacked linear system `(stackedMatrix M Λ samples ψ) *ᵥ ζ = stackedRhs M samples ψ Δt`
holds iff the empirical discrete residual vanishes at every test function and snapshot step. -/
theorem stackedMatrix_mulVec_eq_stackedRhs_iff_residual_zero {d b k L N Mtest : ℕ}
    (M : LinearMultistep k) (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζstar : CoeffIdx d b → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt : ℝ) :
    (stackedMatrix M Λ samples ψ).mulVec ζstar = stackedRhs M samples ψ Δt ↔
      ∀ r : Fin Mtest × Fin (L - k),
        empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
          samples (ψ r.1) Δt r.2 = 0 := by
  rw [funext_iff]; refine forall_congr' fun r ↦ ?_
  rw [stackedRhs_eq_residual_add_mulVec M Λ ζstar samples ψ Δt r, eq_comm, add_eq_right]

/-- Explicit entry formula for the trapezoidal rule (`am2`) LMM block matrix. -/
theorem lmmBlockMatrix_am2_apply {d b L N : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ)
    (i : Fin (L - 1)) (col : CoeffIdx d b) :
    lmmBlockMatrix am2 Λ samples ψ i col =
      (1 / 2 : ℝ) * (snapshotMatrix Λ samples ψ ⟨i.1, by omega⟩ col +
        snapshotMatrix Λ samples ψ ⟨i.1 + 1, by omega⟩ col) := by
  rw [lmmBlockMatrix_apply, am2_def, adamsMethod_beta, Fin.sum_univ_two]; simp; ring

/-- Scaled trapezoidal example matrix entry $A_{\text{ex}} = h A_{\mathrm{am2}}$. -/
theorem trapezoidal_example_matrix_apply {d b L N : ℕ} (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ) (h : ℝ)
    (i : Fin (L - 1)) (col : CoeffIdx d b) :
    (h • lmmBlockMatrix am2 Λ samples ψ) i col =
      (h / 2) * (snapshotMatrix Λ samples ψ ⟨i.1, by omega⟩ col +
        snapshotMatrix Λ samples ψ ⟨i.1 + 1, by omega⟩ col) := by
  rw [Matrix.smul_apply, smul_eq_mul, lmmBlockMatrix_am2_apply]; ring

/-- Explicit entry formula for the trapezoidal rule (`am2`) stacked right-hand side. -/
theorem stackedRhs_am2_apply {d L N Mtest : ℕ}
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (h : ℝ)
    (r : Fin Mtest × Fin (L - 1)) :
    stackedRhs am2 samples ψ h r =
      (1 / h) * (empiricalAvg (samples ⟨r.2.1 + 1, by omega⟩) (ψ r.1) -
        empiricalAvg (samples ⟨r.2.1, by omega⟩) (ψ r.1)) := by
  rw [stackedRhs_apply, am2_def, adamsMethod_alpha, Fin.sum_univ_two]
  congr 1; simp [adamsAlpha_def]; ring

/-- Scaled trapezoidal example right-hand side $\hat{y}_{\text{ex}} = h \, b_{\mathrm{am2}}$:
for $h \ne 0$, the entry reduces to the adjacent snapshot difference $y_{i+1} - y_i$. -/
theorem trapezoidal_example_rhs_apply {d L N Mtest : ℕ}
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    {h : ℝ} (hh : h ≠ 0) (r : Fin Mtest × Fin (L - 1)) :
    h * stackedRhs am2 samples ψ h r =
      empiricalAvg (samples ⟨r.2.1 + 1, by omega⟩) (ψ r.1) -
        empiricalAvg (samples ⟨r.2.1, by omega⟩) (ψ r.1) := by
  rw [stackedRhs_am2_apply]; field_simp [hh]

/-- Row-wise matrix-vector action of $h \cdot \mathbf{A}_{\mathrm{am2}} \boldsymbol{\zeta}$. -/
theorem trapezoidal_example_row_eq {d b L N Mtest : ℕ}
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζ : CoeffIdx d b → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (h : ℝ) (r : Fin Mtest × Fin (L - 1)) :
    (h • stackedMatrix am2 Λ samples ψ).mulVec ζ r =
      (h / 2) *
        (empiricalAvg (samples ⟨r.2.1, by omega⟩)
           (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζ y)
             (fun y _ ↦ evalDiffusion Λ ζ y) (ψ r.1) x 0) +
         empiricalAvg (samples ⟨r.2.1 + 1, by omega⟩)
           (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζ y)
             (fun y _ ↦ evalDiffusion Λ ζ y) (ψ r.1) x 0)) := by
  have hrow : (h • stackedMatrix am2 Λ samples ψ).mulVec ζ r =
      ∑ col : CoeffIdx d b,
        (h / 2) * (snapshotMatrix Λ samples (ψ r.1) ⟨r.2.1, by omega⟩ col +
          snapshotMatrix Λ samples (ψ r.1) ⟨r.2.1 + 1, by omega⟩ col) * ζ col := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, stackedMatrix_apply,
      lmmBlockMatrix_am2_apply]
    refine Finset.sum_congr rfl fun col _ ↦ by ring
  have hsplit : ∑ col : CoeffIdx d b,
      (h / 2) * (snapshotMatrix Λ samples (ψ r.1) ⟨r.2.1, by omega⟩ col +
        snapshotMatrix Λ samples (ψ r.1) ⟨r.2.1 + 1, by omega⟩ col) * ζ col =
      (h / 2) * ((snapshotMatrix Λ samples (ψ r.1)).mulVec ζ ⟨r.2.1, by omega⟩ +
        (snapshotMatrix Λ samples (ψ r.1)).mulVec ζ ⟨r.2.1 + 1, by omega⟩) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ ↦ by ring
  rw [hrow, hsplit, snapshotMatrix_mulVec_eq, snapshotMatrix_mulVec_eq]

/-- Full linear-system equivalence for the Section 2.4 trapezoidal rule example
(`main.tex:403–434`): for $h \ne 0$, $(h \cdot \mathbf{A}_{\mathrm{am2}})\boldsymbol{\zeta} =
h \cdot \mathbf{b}_{\mathrm{am2}}$ holds iff for each test function $\psi_m$ the $L - 1$
trapezoidal integral-difference equations hold across consecutive snapshots. -/
theorem trapezoidal_example_system_eq {d b L N Mtest : ℕ}
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζ : CoeffIdx d b → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    (h • stackedMatrix am2 Λ samples ψ).mulVec ζ = h • stackedRhs am2 samples ψ h ↔
      ∀ (m : Fin Mtest) (i : Fin (L - 1)),
        (h / 2) *
          (empiricalAvg (samples ⟨i.1, by omega⟩)
             (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζ y)
               (fun y _ ↦ evalDiffusion Λ ζ y) (ψ m) x 0) +
           empiricalAvg (samples ⟨i.1 + 1, by omega⟩)
             (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζ y)
               (fun y _ ↦ evalDiffusion Λ ζ y) (ψ m) x 0)) =
          empiricalAvg (samples ⟨i.1 + 1, by omega⟩) (ψ m) -
            empiricalAvg (samples ⟨i.1, by omega⟩) (ψ m) := by
  rw [funext_iff, Prod.forall]; refine forall₂_congr fun m i ↦ ?_
  rw [trapezoidal_example_row_eq Λ ζ samples ψ h (m, i), Pi.smul_apply, smul_eq_mul,
    trapezoidal_example_rhs_apply samples ψ hh (m, i)]

/-! ### 3. Appendix B: Computational Complexity of WCR (Diagonal Diffusion) -/

/-- Explicit arithmetic operation count for WCR assembly with diagonal diffusion. -/
def wcrDiagOpCount (L N M d b k : ℕ) : ℕ :=
  3 * (L * N * M * d) + 2 * b * (L * N * M * d) + L * N * M +
    M * (L - k) * (k + 1) * (2 * b * d + 1)

lemma wcrDiagOpCount_def (L N M d b k : ℕ) : wcrDiagOpCount L N M d b k =
    3 * (L * N * M * d) + 2 * b * (L * N * M * d) + L * N * M +
      M * (L - k) * (k + 1) * (2 * b * d + 1) := by rfl

@[simp] lemma wcrDiagOpCount_apply (L N M d b k : ℕ) : wcrDiagOpCount L N M d b k =
    3 * (L * N * M * d) + 2 * b * (L * N * M * d) + L * N * M +
      M * (L - k) * (k + 1) * (2 * b * d + 1) := by rfl

/-- Constant factor $C(b, k) = 4 + 2 b + (k + 1)(2 b + 1)$ for the linear complexity bound. -/
def wcrComplexityConst (b k : ℕ) : ℕ := 4 + 2 * b + (k + 1) * (2 * b + 1)

lemma wcrComplexityConst_def (b k : ℕ) :
    wcrComplexityConst b k = 4 + 2 * b + (k + 1) * (2 * b + 1) := by rfl

/-- Linear-in-dimension WCR complexity bound ($\mathcal{O}(LNMd)$ for $N \ge 1, d \ge 1$). -/
theorem wcr_complexity_linear_in_dim {L N M d b k : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    wcrDiagOpCount L N M d b k ≤ wcrComplexityConst b k * (L * N * M * d) := by
  rw [wcrDiagOpCount_apply, wcrComplexityConst_def]
  have hY : L * N * M ≤ L * N * M * d := Nat.le_mul_of_pos_right _ (by omega)
  have hML : M * (L - k) ≤ L * N * M := by
    calc M * (L - k) ≤ M * L := Nat.mul_le_mul_left M (Nat.sub_le L k)
      _ = L * M := Nat.mul_comm M L
      _ ≤ L * M * N := Nat.le_mul_of_pos_right _ (by omega)
      _ = L * N * M := by ring
  have hcol : 2 * b * d + 1 ≤ (2 * b + 1) * d := by
    calc 2 * b * d + 1 ≤ 2 * b * d + d := Nat.add_le_add_left hd _
      _ = (2 * b + 1) * d := by ring
  have hLMM : M * (L - k) * (k + 1) * (2 * b * d + 1) ≤
      (k + 1) * (2 * b + 1) * (L * N * M * d) := by
    calc M * (L - k) * (k + 1) * (2 * b * d + 1)
        ≤ (L * N * M) * (k + 1) * ((2 * b + 1) * d) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (k + 1) hML) hcol
      _ = (k + 1) * (2 * b + 1) * (L * N * M * d) := by ring
  calc 3 * (L * N * M * d) + 2 * b * (L * N * M * d) + L * N * M +
        M * (L - k) * (k + 1) * (2 * b * d + 1)
      ≤ 3 * (L * N * M * d) + 2 * b * (L * N * M * d) + L * N * M * d +
          (k + 1) * (2 * b + 1) * (L * N * M * d) := by omega
    _ = (4 + 2 * b + (k + 1) * (2 * b + 1)) * (L * N * M * d) := by ring

/-! ### 4. Appendix C: Diffusion Matrix Symmetrization and Cholesky Factorization -/

/-- Symmetrizing a diffusion matrix via canonical `Matrix.symmetricPart` preserves its quadratic
form: $v^T \hat{D} v = v^T D v$ for all $v \in \mathbb{R}^d$. -/
theorem symmetricPart_quadForm {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    dotProduct v (D.symmetricPart *ᵥ v) = dotProduct v (D *ᵥ v) := by
  have hT : dotProduct v (Dᵀ *ᵥ v) = dotProduct v (D *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  rw [Matrix.symmetricPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hT, smul_eq_mul]; norm_num; ring

private lemma diag_mul_of_isLowerTriangular {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) (i : Fin d) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · rw [hB hki, mul_zero]
    · rw [hA hik, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma diag_mul_of_isUpperTriangular {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin d) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik <;> [rw [hA hki, zero_mul]; rw [hB hik, mul_zero]]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma posDiagLowerTriangular_eq_of_mul_transpose_eq {d : ℕ}
    {L₁ L₂ : TauCeti.PosDiagLowerTriangular d} (hgram : L₁.1 * L₁.1ᵀ = L₂.1 * L₂.1ᵀ) :
    L₁ = L₂ := by
  have hL1 := L₁.2.1; have hL2 := L₂.2.1
  have hL1pos := L₁.2.2; have hL2pos := L₂.2.2
  have hdet1 : IsUnit L₁.1.det := by
    rw [Matrix.det_of_isLowerTriangular L₁.1 hL1, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hL1pos i).ne'
  have hdet1T : IsUnit L₁.1ᵀ.det := by rwa [Matrix.det_transpose]
  let _ : Invertible L₁.1 := Matrix.invertibleOfIsUnitDet L₁.1 hdet1
  have hL1inv : L₁.1⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL1
  let Q : Matrix (Fin d) (Fin d) ℝ := L₁.1⁻¹ * L₂.1
  have hQtri : Q.IsLowerTriangular := hL1inv.mul hL2
  have hQdiag : ∀ i, 0 < Q i i := fun i ↦ by
    change 0 < (L₁.1⁻¹ * L₂.1) i i
    rw [diag_mul_of_isLowerTriangular hL1inv hL2 i]
    refine mul_pos ?_ (hL2pos i)
    have hinvdiag : L₁.1⁻¹ i i * L₁.1 i i = 1 := by
      rw [← diag_mul_of_isLowerTriangular hL1inv hL1 i, Matrix.nonsing_inv_mul _ hdet1,
        Matrix.one_apply_eq]
    nlinarith [hL1pos i]
  have hQorth : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = L₁.1⁻¹ * (L₂.1 * L₂.1ᵀ) * (L₁.1⁻¹)ᵀ := by
          dsimp [Q]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = L₁.1⁻¹ * (L₁.1 * L₁.1ᵀ) * (L₁.1ᵀ)⁻¹ := by
          rw [← hgram, Matrix.transpose_nonsing_inv]
      _ = (L₁.1⁻¹ * L₁.1) * (L₁.1ᵀ * (L₁.1ᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hdet1, Matrix.mul_nonsing_inv _ hdet1T, Matrix.one_mul]
  let _ : Invertible Q := invertibleOfRightInverse Q Qᵀ hQorth
  have hQTtri : Qᵀ.IsLowerTriangular := by
    rw [← Matrix.inv_eq_right_inv hQorth]
    exact Matrix.blockTriangular_inv_of_blockTriangular hQtri
  have hQupper : Q.IsUpperTriangular := fun i j hij ↦ by
    simpa [Matrix.transpose_apply] using hQTtri hij
  have hQone : Q = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hQtri hij, Matrix.one_apply_ne hij.ne]
    · have hii : Q i i * Q i i = 1 := by
        calc Q i i * Q i i = Q i i * Qᵀ i i := by rw [Matrix.transpose_apply]
          _ = (Q * Qᵀ) i i := (diag_mul_of_isUpperTriangular hQupper hQtri.transpose i).symm
          _ = 1 := by rw [hQorth, Matrix.one_apply_eq]
      rw [Matrix.one_apply_eq]; nlinarith [hQdiag i]
    · rw [Matrix.one_apply_ne hij.ne']
      simpa [Matrix.transpose_apply] using hQTtri hij
  apply Subtype.ext
  calc L₁.1 = L₁.1 * 1 := (Matrix.mul_one L₁.1).symm
    _ = L₁.1 * Q := by rw [hQone]
    _ = L₂.1 := by dsimp [Q]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet1,
        Matrix.one_mul]

/-- Lower-triangular Cholesky diffusion factor $\boldsymbol{\sigma}$ via `TauCeti.cholesky`
when $\hat{D} = D.\mathrm{symmetricPart}$ is positive definite. -/
noncomputable def choleskySigmaOfPosDef {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.symmetricPart.PosDef) : TauCeti.PosDiagLowerTriangular d :=
  let h2D : ((2 : ℝ) • D.symmetricPart).PosDef := hD.smul (by norm_num)
  TauCeti.cholesky ⟨⟨(2 : ℝ) • D.symmetricPart,
    Matrix.isHermitian_iff_isSelfAdjoint.mp h2D.isHermitian⟩, h2D⟩

/-- `choleskySigmaOfPosDef` satisfies $\frac{1}{2}\sigma\sigma^T = \hat{D}$. -/
theorem diffusionOfSigma_choleskySigmaOfPosDef {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.symmetricPart.PosDef) :
    diffusionOfSigma (fun _ _ ↦ (choleskySigmaOfPosDef hD).1) =
      fun _ _ ↦ D.symmetricPart := by
  ext x t i j
  have hmul : (choleskySigmaOfPosDef hD).1 * (choleskySigmaOfPosDef hD).1ᵀ =
      (2 : ℝ) • D.symmetricPart := TauCeti.cholesky_mul_transpose _
  rw [diffusionOfSigma_def, hmul, smul_smul]; norm_num

/-- Appendix C (`main.tex:1329`, positive-definite case): when
$\hat{D} = \frac{1}{2}(D + D^T)$ (`Matrix.symmetricPart`) is positive definite, there exists
lower-triangular $\boldsymbol{\sigma}$ with positive diagonal and
$\frac{1}{2}\boldsymbol{\sigma}\boldsymbol{\sigma}^T = \hat{D}$. -/
theorem exists_cholesky_sigma_of_posDef {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.symmetricPart.PosDef) :
    ∃ σ : Matrix (Fin d) (Fin d) ℝ,
      σ.IsLowerTriangular ∧ (∀ i, 0 < σ i i) ∧
        diffusionOfSigma (fun _ _ ↦ σ) = fun _ _ ↦ D.symmetricPart :=
  ⟨(choleskySigmaOfPosDef hD).1, (choleskySigmaOfPosDef hD).2.1, (choleskySigmaOfPosDef hD).2.2,
    diffusionOfSigma_choleskySigmaOfPosDef hD⟩

/-- Uniqueness of the `TauCeti.PosDiagLowerTriangular` diffusion factor in the positive-definite
case (`main.tex:1329`). -/
theorem cholesky_sigma_unique_of_posDef {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (_hD : D.symmetricPart.PosDef) {σ₁ σ₂ : TauCeti.PosDiagLowerTriangular d}
    (h₁ : diffusionOfSigma (fun _ _ ↦ σ₁.1) = fun _ _ ↦ D.symmetricPart)
    (h₂ : diffusionOfSigma (fun _ _ ↦ σ₂.1) = fun _ _ ↦ D.symmetricPart) :
    σ₁ = σ₂ := by
  have heq : diffusionOfSigma (fun _ _ ↦ σ₁.1) 0 0 = diffusionOfSigma (fun _ _ ↦ σ₂.1) 0 0 := by
    rw [h₁, h₂]
  simp only [diffusionOfSigma_def] at heq
  have hgram : σ₁.1 * σ₁.1ᵀ = σ₂.1 * σ₂.1ᵀ := by
    have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (2 : ℝ) • M) heq
    simpa [smul_smul] using hmul
  exact posDiagLowerTriangular_eq_of_mul_transpose_eq hgram

/-- Existence and uniqueness of the `TauCeti.PosDiagLowerTriangular` diffusion factor for
positive-definite $\hat{D} = D.\mathrm{symmetricPart}$ (`main.tex:1329`). -/
theorem existsUnique_cholesky_sigma_of_posDef {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.symmetricPart.PosDef) :
    ∃! σ : TauCeti.PosDiagLowerTriangular d,
      diffusionOfSigma (fun _ _ ↦ σ.1) = fun _ _ ↦ D.symmetricPart :=
  ⟨choleskySigmaOfPosDef hD, diffusionOfSigma_choleskySigmaOfPosDef hD,
    fun _ hσ ↦ cholesky_sigma_unique_of_posDef hD hσ (diffusionOfSigma_choleskySigmaOfPosDef hD)⟩

/-- Appendix C (`main.tex:1329`, positive-semidefinite case): when
$\hat{D} = \frac{1}{2}(D + D^T)$ (`Matrix.symmetricPart`) is positive semidefinite, there exists
lower-triangular $\boldsymbol{\sigma}$ with nonnegative diagonal (via
`PaperLib.Analysis.Matrix.Cholesky`) and
$\frac{1}{2}\boldsymbol{\sigma}\boldsymbol{\sigma}^T = \hat{D}$. -/
theorem exists_cholesky_sigma_of_posSemidef {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.symmetricPart.PosSemidef) :
    ∃ σ : Matrix (Fin d) (Fin d) ℝ,
      σ.IsLowerTriangular ∧ (∀ i, 0 ≤ σ i i) ∧
        diffusionOfSigma (fun _ _ ↦ σ) = fun _ _ ↦ D.symmetricPart := by
  have h2D : ((2 : ℝ) • D.symmetricPart).PosSemidef := hD.smul (by norm_num)
  obtain ⟨σ, htri, hdiag, hmul⟩ := h2D.exists_isLowerTriangular_mul_transpose_self
  refine ⟨σ, htri, hdiag, ?_⟩
  ext x t i j; rw [diffusionOfSigma_def, ← hmul, smul_smul]; norm_num

/-! ### 5. Appendix D: OLS / Tikhonov Regression and STRidge with OLS Refit -/

/-- Unweighted sum-of-squares residual identity bridging `∑ i, (b i - (A *ᵥ w) i) ^ 2` to
`‖A.toEuclideanLin (WithLp.toLp 2 w) - WithLp.toLp 2 b‖ ^ 2`. -/
theorem sum_sq_sub_mulVec_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (w : n → ℝ) :
    ∑ i : m, (b i - (A *ᵥ w) i) ^ 2 =
      ‖A.toEuclideanLin (WithLp.toLp 2 w) - WithLp.toLp 2 b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Unweighted ridge objective identity bridging `∑ i, (b i - (A *ᵥ w) i) ^ 2 + lam * ∑ j,
w j ^ 2` to `Matrix.tikhonovObjective`. -/
theorem sum_sq_sub_mulVec_add_mul_sum_sq_eq_tikhonovObjective
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (w : n → ℝ) :
    (∑ i : m, (b i - (A *ᵥ w) i) ^ 2) + lam * ∑ j : n, w j ^ 2 =
      A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 w) := by
  rw [Matrix.tikhonovObjective_def, ← sum_sq_sub_mulVec_eq_norm_sq, EuclideanSpace.norm_sq_eq]; simp

/-- Equivalence between `Matrix.IsLeastSquaresSol` and unweighted sum-of-squares minimization. -/
theorem isLeastSquaresSol_toLp_iff_sum_sq_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (w : n → ℝ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 w) ↔
      ∀ y : n → ℝ, ∑ i : m, (b i - (A *ᵥ w) i) ^ 2 ≤ ∑ i : m, (b i - (A *ᵥ y) i) ^ 2 := by
  rw [Matrix.isLeastSquaresSol_iff]
  constructor
  · intro h y
    rw [sum_sq_sub_mulVec_eq_norm_sq, sum_sq_sub_mulVec_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 y)) 2
  · intro h y
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← sum_sq_sub_mulVec_eq_norm_sq, ← sum_sq_sub_mulVec_eq_norm_sq]
    exact h y.ofLp

/-- When `A.mulVec` is injective, `A.pinv *ᵥ b` is the unique `Matrix.IsLeastSquaresSol`
minimizer. -/
theorem isLeastSquaresSol_toLp_iff_eq_pinv_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hA : Function.Injective A.mulVec) (w : n → ℝ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 w) ↔ w = A.pinv *ᵥ b := by
  classical
  have hpinv : A.IsLeastSquaresSol (WithLp.toLp 2 b) (A.pinv.toEuclideanLin (WithLp.toLp 2 b)) :=
    Matrix.isLeastSquaresSol_pinv A (WithLp.toLp 2 b)
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec] at hpinv ⊢
  have hnormal_inj : Function.Injective (Aᴴ * A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (A.isUnit_conjTranspose_mul_self_iff_mulVec_injective.mpr hA)
  have hpinv_ofLp : (A.pinv.toEuclideanLin (WithLp.toLp 2 b)).ofLp = A.pinv *ᵥ b := rfl
  rw [hpinv_ofLp] at hpinv
  exact ⟨fun hw ↦ hnormal_inj (hw.trans hpinv.symm), by rintro rfl; exact hpinv⟩

/-- When `A.mulVec` is injective, `A.pinv *ᵥ b` is the unique global minimizer of the
unweighted sum-of-squares residual `∑ i, (b i - (A *ᵥ v) i) ^ 2`. -/
theorem isMinOn_sum_sq_sub_mulVec_iff_eq_pinv_mulVec {m n : Type*} [Fintype m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (hA : Function.Injective A.mulVec) (w : n → ℝ) :
    IsMinOn (fun v : n → ℝ ↦ ∑ i : m, (b i - (A *ᵥ v) i) ^ 2) Set.univ w ↔
      w = A.pinv *ᵥ b := by
  classical
  rw [← isLeastSquaresSol_toLp_iff_eq_pinv_mulVec A b hA w,
    isLeastSquaresSol_toLp_iff_sum_sq_le]
  exact ⟨fun h y ↦ h (Set.mem_univ y), fun h y _ ↦ h y⟩

/-- For `0 < lam`, `A.tikhonovMatrix lam *ᵥ b` is the unique global minimizer of
`Matrix.tikhonovObjective` on `n → ℝ` via `WithLp.toLp 2`. -/
lemma isMinOn_tikhonovObjective_toLp_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (w : n → ℝ) :
    IsMinOn (fun v : n → ℝ ↦ A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 v))
        Set.univ w ↔
      w = A.tikhonovMatrix lam *ᵥ b := by
  classical
  have hleast := Matrix.isLeast_tikhonovObjective A (WithLp.toLp 2 b) hlam
  have htoLp : WithLp.toLp 2 (A.tikhonovMatrix lam *ᵥ b) =
      (A.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 b) := rfl
  constructor
  · intro hmin
    have hle : A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 w) ≤
        A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 (A.tikhonovMatrix lam *ᵥ b)) :=
      hmin (Set.mem_univ (A.tikhonovMatrix lam *ᵥ b))
    rw [htoLp] at hle
    have heq := (Matrix.tikhonovObjective_eq_iff A (WithLp.toLp 2 b) hlam (WithLp.toLp 2 w)).mp
      (le_antisymm hle (hleast.2 ⟨WithLp.toLp 2 w, rfl⟩))
    exact congrArg WithLp.ofLp heq
  · rintro rfl y _
    change A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 (A.tikhonovMatrix lam *ᵥ b)) ≤
      A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 y)
    rw [htoLp]; exact hleast.2 ⟨WithLp.toLp 2 y, rfl⟩

/-- For `0 < lam`, `A.tikhonovMatrix lam *ᵥ b` is the unique global minimizer of the
unweighted ridge objective `∑ i, (b i - (A *ᵥ v) i) ^ 2 + lam * ∑ j, v j ^ 2`. -/
theorem isMinOn_sum_sq_add_mul_sum_sq_iff_eq_tikhonovMatrix_mulVec {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (w : n → ℝ) :
    IsMinOn (fun v : n → ℝ ↦ (∑ i : m, (b i - (A *ᵥ v) i) ^ 2) + lam * ∑ j : n, v j ^ 2)
        Set.univ w ↔ w = A.tikhonovMatrix lam *ᵥ b := by
  simp_rw [sum_sq_sub_mulVec_add_mul_sum_sq_eq_tikhonovObjective]
  exact isMinOn_tikhonovObjective_toLp_iff A b hlam w

/-- When `A.mulVec` is injective, `A.pinv * A = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᵀ * A).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hpinv := Matrix.pinv_eq_of_mulVec_injective hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial A] at hpinv
  rw [hpinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

end Papers.arxiv_2209_02628
