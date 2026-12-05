module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weishi Liu, Hamid Mofidi, "Local
   Hard-Sphere Poisson-Nernst-Planck Models for Ionic Channels with Permanent Charges",
   arXiv:2203.09113 (v1), https://arxiv.org/abs/2203.09113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_09113.Defs
public import Papers.arxiv_2203_09113.MiddleSlowZeroth

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Middle-Layer Slow System: First-Order Solution and Flux-Current Matching

First-order (in hard-sphere diameter $d$) limiting slow dynamics on the charged subinterval
$[a, b]$ ($Q \neq 0$), variation-of-constants integration, algebraic simplification identities,
repaired first-order flux equation, and existence/uniqueness of the connecting orbit for the 1D
local hard-sphere Poisson–Nernst–Planck model (`arXiv:2203.09113v1`, Section 3 and Appendix).

## Main declarations

* `IsMidSlowFirstRescaledSol`, `IsMidSlowFirstSol`, `Z1Func`, `midC11_rhs_eq_linear`:
  rescaled and original first-order middle-layer slow ODE systems and linear rewrite for $c_{11}'$.
* `exp_midIntZ0_eq`, `exp_neg_midIntZ0_eq`, `exp_eq_ratio_midC10`, `midC10_sub_div_eq`,
  `mb2_simp_one`, `mb2_simp_two`, `mb2_simp_three`: exponential integrating-factor identities and
  rational simplifications.
* `midC11`, `midPhi1`, `midC11_eq_printed`, `midPhi1_eq_printed`, `hasDerivAt_midC11`,
  `midC11_eq_variation_of_constants`, `midC11_eq_MB2`, `midC11_unique`, `hasDerivAt_midPhi1`,
  `midPhi1_eq_2sB27`, `midPhi1_unique`: closed-form first-order profiles, exact ODE verification,
  integral representations, and uniqueness on $[0, y^*]$.
* `midT1RhsRepaired`, `midT1_equation_repaired`, `lemma_2slow1st_eq70J1_literal_counterexample`,
  `lemma_2slow1st_existsUnique`: repaired first-order total-flux relation, counterexample to the
  literal printed equation, and full existence and uniqueness of $(\phi_1, c_{11}, J_{11}, J_{21})$.

## Source correspondence

* `arXiv:2203.09113v1`, `main.tex`, lines 1103–1146 and Appendix
  lines 1544–1668:
  * `\eqref{Mfirst}`, `\eqref{2sB:4.1}`: `IsMidSlowFirstSol`, `IsMidSlowFirstRescaledSol`
  * `\eqref{2sB:61}`, `\eqref{2sB:62}`: `Z1Func`, `midC11_rhs_eq_linear`
  * `\eqref{c11y}`, `\eqref{eJ-pn}`, `\eqref{MB2-c11}`, `\eqref{MB2-simp}`: `exp_midIntZ0_eq`,
    `exp_neg_midIntZ0_eq`, `exp_eq_ratio_midC10`, `mb2_simp_one`–`mb2_simp_three`,
    `midC11_eq_variation_of_constants`, `midC11_eq_MB2`
  * `\eqref{2sB:26}`, `\eqref{2sB:27}`: `midPhi1_eq_2sB27`
  * , `\eqref{70J_1}`: `midC11`, `midPhi1`, `midT1_equation_repaired`,
    `lemma_2slow1st_eq70J1_literal_counterexample`, `lemma_2slow1st_existsUnique`.

## Formalization Notes

* In `arXiv:2203.09113v1` (`\eqref{70J_1}`, lines 1137–1138), the printed first-order total-flux
  equation omits the $O(Q^2)$ logarithmic term
  $\frac{2\lambda Q^2}{z_1(z_1 - z_2)}(\ln \sigma(y^*) - \ln \sigma^{a,m})$ and writes
  $-\frac{2\lambda z_2 T_0 y^*}{z_1 - z_2} Q^2$ instead of
  $-\frac{\lambda z_2 T_0 y^*}{z_1 - z_2} Q^2$ (`lemma_2slow1st_eq70J1_literal_counterexample`).
  The sharp identity is proved in `midT1_equation_repaired` and used in
  `lemma_2slow1st_existsUnique`.
-/

public section

namespace Papers.arxiv_2203_09113

open MeasureTheory

private lemma exp_sub_one_ne_zero {w : ℝ} (hw : w ≠ 0) : Real.exp w - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hw (Real.exp_injective (by simpa using h))

private lemma eq_of_hasDerivWithinAt_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f y = f x := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ 0) (C := 0)
    hf (fun _ _ ↦ by simp) (convex_Icc a b) hx hy
  simpa [sub_eq_zero] using h

/-! ### Rescaled and original first-order slow systems and linear rewrite -/

/-- A rescaled first-order middle-layer slow solution $(\phi_1, c_{11}, J_{11}, J_{21})$ on
$[0, y^*]$ coupled to a zeroth-order concentration profile $c_{10}$ and fluxes $(J_{10}, J_{20})$.
-/
def IsMidSlowFirstRescaledSol (z₁ z₂ lam Q yStar : ℝ) (c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ)
    (φ₁ c₁₁ : ℝ → ℝ) (J₁₁ J₂₁ : ℝ) : Prop :=
  ∀ y ∈ Set.Icc 0 yStar,
    HasDerivWithinAt φ₁
      ((currentI z₁ z₂ J₁₀ J₂₀ / sigmaVal z₁ z₂ Q (c₁₀ y)) *
          ((z₁ - z₂) * z₁ * c₁₁ y + 2 * (1 - lam) * z₁ * c₁₀ y * Q - 2 * lam * Q ^ 2) +
        ((1 - lam) * z₁ * c₁₀ y - lam * Q) * totalFluxT J₁₀ J₂₀ -
        currentI z₁ z₂ J₁₁ J₂₁ - weightedFlux lam J₁₀ J₂₀ * Q) (Set.Icc 0 yStar) y ∧
    HasDerivWithinAt c₁₁
      (2 * (lam * z₁ - z₂) * z₁ * (c₁₀ y) ^ 2 * totalFluxT J₁₀ J₂₀ +
        z₁ * z₂ * c₁₀ y * totalFluxT J₁₁ J₂₁ +
        ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ y + z₂ * J₁₁) * Q -
        (currentI z₁ z₂ J₁₀ J₂₀ * Q / sigmaVal z₁ z₂ Q (c₁₀ y)) *
          (z₁ * z₂ * c₁₁ y + z₁ * c₁₀ y * (2 * (1 - lam) * z₁ * c₁₀ y - 2 * lam * Q)))
      (Set.Icc 0 yStar) y

/-- Characterization of `IsMidSlowFirstRescaledSol`. -/
lemma isMidSlowFirstRescaledSol_iff {z₁ z₂ lam Q yStar : ℝ} {c₁₀ : ℝ → ℝ} {J₁₀ J₂₀ : ℝ}
    {φ₁ c₁₁ : ℝ → ℝ} {J₁₁ J₂₁ : ℝ} :
    IsMidSlowFirstRescaledSol z₁ z₂ lam Q yStar c₁₀ J₁₀ J₂₀ φ₁ c₁₁ J₁₁ J₂₁ ↔
      ∀ y ∈ Set.Icc 0 yStar,
        HasDerivWithinAt φ₁
          ((currentI z₁ z₂ J₁₀ J₂₀ / sigmaVal z₁ z₂ Q (c₁₀ y)) *
              ((z₁ - z₂) * z₁ * c₁₁ y + 2 * (1 - lam) * z₁ * c₁₀ y * Q - 2 * lam * Q ^ 2) +
            ((1 - lam) * z₁ * c₁₀ y - lam * Q) * totalFluxT J₁₀ J₂₀ -
            currentI z₁ z₂ J₁₁ J₂₁ - weightedFlux lam J₁₀ J₂₀ * Q) (Set.Icc 0 yStar) y ∧
        HasDerivWithinAt c₁₁
          (2 * (lam * z₁ - z₂) * z₁ * (c₁₀ y) ^ 2 * totalFluxT J₁₀ J₂₀ +
            z₁ * z₂ * c₁₀ y * totalFluxT J₁₁ J₂₁ +
            ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ y + z₂ * J₁₁) * Q -
            (currentI z₁ z₂ J₁₀ J₂₀ * Q / sigmaVal z₁ z₂ Q (c₁₀ y)) *
              (z₁ * z₂ * c₁₁ y + z₁ * c₁₀ y * (2 * (1 - lam) * z₁ * c₁₀ y - 2 * lam * Q)))
          (Set.Icc 0 yStar) y := by rfl

/-- Unrescaled first-order middle-layer slow solution $(\phi_1, c_{11}, J_{11}, J_{21})$ on
$[a, b]$. -/
def IsMidSlowFirstSol (z₁ z₂ lam Q : ℝ) (h : ℝ → ℝ) (a b : ℝ) (c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ)
    (φ₁ c₁₁ : ℝ → ℝ) (J₁₁ J₂₁ : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b,
    HasDerivWithinAt φ₁
      ((currentI z₁ z₂ J₁₀ J₂₀ / (h x * sigmaVal z₁ z₂ Q (c₁₀ x) ^ 2)) *
          ((z₁ - z₂) * z₁ * c₁₁ x + 2 * (1 - lam) * z₁ * c₁₀ x * Q - 2 * lam * Q ^ 2) +
        (((1 - lam) * z₁ * c₁₀ x - lam * Q) * totalFluxT J₁₀ J₂₀ -
          currentI z₁ z₂ J₁₁ J₂₁ - weightedFlux lam J₁₀ J₂₀ * Q) /
          (h x * sigmaVal z₁ z₂ Q (c₁₀ x))) (Set.Icc a b) x ∧
    HasDerivWithinAt c₁₁
      ((2 * (lam * z₁ - z₂) * z₁ * (c₁₀ x) ^ 2 * totalFluxT J₁₀ J₂₀ +
          z₁ * z₂ * c₁₀ x * totalFluxT J₁₁ J₂₁) / (h x * sigmaVal z₁ z₂ Q (c₁₀ x)) +
        ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ x + z₂ * J₁₁) /
          (h x * sigmaVal z₁ z₂ Q (c₁₀ x)) * Q -
        (currentI z₁ z₂ J₁₀ J₂₀ * Q / (h x * sigmaVal z₁ z₂ Q (c₁₀ x) ^ 2)) *
          (z₁ * z₂ * c₁₁ x + z₁ * c₁₀ x * (2 * (1 - lam) * z₁ * c₁₀ x - 2 * lam * Q)))
      (Set.Icc a b) x

/-- Characterization of `IsMidSlowFirstSol`. -/
lemma isMidSlowFirstSol_iff {z₁ z₂ lam Q : ℝ} {h : ℝ → ℝ} {a b : ℝ} {c₁₀ : ℝ → ℝ} {J₁₀ J₂₀ : ℝ}
    {φ₁ c₁₁ : ℝ → ℝ} {J₁₁ J₂₁ : ℝ} :
    IsMidSlowFirstSol z₁ z₂ lam Q h a b c₁₀ J₁₀ J₂₀ φ₁ c₁₁ J₁₁ J₂₁ ↔
      ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt φ₁
          ((currentI z₁ z₂ J₁₀ J₂₀ / (h x * sigmaVal z₁ z₂ Q (c₁₀ x) ^ 2)) *
              ((z₁ - z₂) * z₁ * c₁₁ x + 2 * (1 - lam) * z₁ * c₁₀ x * Q - 2 * lam * Q ^ 2) +
            (((1 - lam) * z₁ * c₁₀ x - lam * Q) * totalFluxT J₁₀ J₂₀ -
              currentI z₁ z₂ J₁₁ J₂₁ - weightedFlux lam J₁₀ J₂₀ * Q) /
              (h x * sigmaVal z₁ z₂ Q (c₁₀ x))) (Set.Icc a b) x ∧
        HasDerivWithinAt c₁₁
          ((2 * (lam * z₁ - z₂) * z₁ * (c₁₀ x) ^ 2 * totalFluxT J₁₀ J₂₀ +
              z₁ * z₂ * c₁₀ x * totalFluxT J₁₁ J₂₁) / (h x * sigmaVal z₁ z₂ Q (c₁₀ x)) +
            ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ x + z₂ * J₁₁) /
              (h x * sigmaVal z₁ z₂ Q (c₁₀ x)) * Q -
            (currentI z₁ z₂ J₁₀ J₂₀ * Q / (h x * sigmaVal z₁ z₂ Q (c₁₀ x) ^ 2)) *
              (z₁ * z₂ * c₁₁ x + z₁ * c₁₀ x * (2 * (1 - lam) * z₁ * c₁₀ x - 2 * lam * Q)))
          (Set.Icc a b) x := by rfl

/-- Inhomogeneous forcing term $Z_1(c_{10})$ in the linear ODE $c_{11}' = -Z_0 c_{11} + Z_1$. -/
noncomputable def Z1Func (z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁ c₁₀ : ℝ) : ℝ :=
  2 * (lam * z₁ - z₂) * z₁ * c₁₀ ^ 2 * totalFluxT J₁₀ J₂₀ +
    z₁ * z₂ * c₁₀ * totalFluxT J₁₁ J₂₁ +
    ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ + z₂ * J₁₁) * Q -
    (2 * z₁ * c₁₀ * currentI z₁ z₂ J₁₀ J₂₀ * Q / sigmaVal z₁ z₂ Q c₁₀) *
      ((1 - lam) * z₁ * c₁₀ - lam * Q)

/-- Definitional equation for `Z1Func`. -/
lemma Z1Func_def (z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁ c₁₀ : ℝ) :
    Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁ c₁₀ =
      2 * (lam * z₁ - z₂) * z₁ * c₁₀ ^ 2 * totalFluxT J₁₀ J₂₀ +
        z₁ * z₂ * c₁₀ * totalFluxT J₁₁ J₂₁ +
        ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ + z₂ * J₁₁) * Q -
        (2 * z₁ * c₁₀ * currentI z₁ z₂ J₁₀ J₂₀ * Q / sigmaVal z₁ z₂ Q c₁₀) *
          ((1 - lam) * z₁ * c₁₀ - lam * Q) := by rfl

/-- Linear rewrite of the rescaled $c_{11}'$ right-hand side as $-Z_0 c_{11} + Z_1$. -/
theorem midC11_rhs_eq_linear (z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁ c₁₀ c₁₁ : ℝ) :
    2 * (lam * z₁ - z₂) * z₁ * c₁₀ ^ 2 * totalFluxT J₁₀ J₂₀ +
      z₁ * z₂ * c₁₀ * totalFluxT J₁₁ J₂₁ +
      ((2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) * c₁₀ + z₂ * J₁₁) * Q -
      (currentI z₁ z₂ J₁₀ J₂₀ * Q / sigmaVal z₁ z₂ Q c₁₀) *
        (z₁ * z₂ * c₁₁ + z₁ * c₁₀ * (2 * (1 - lam) * z₁ * c₁₀ - 2 * lam * Q)) =
      -Z0Val z₁ z₂ (currentI z₁ z₂ J₁₀ J₂₀) Q c₁₀ * c₁₁ +
        Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁ c₁₀ := by
  simp only [Z0Val_apply, Z1Func_def]; ring

/-! ### Exponential integrating-factor and rational simplification identities -/

/-- Exponential of $\int_0^y Z_0(s)\,ds$ in terms of $\sigma(y)$ and $e^{-z_1 z_2 T_0 y}$. -/
theorem exp_midIntZ0_eq {z₁ z₂ Q c₁₀am J₁₀ J₂₀ y : ℝ}
    (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am)
    (hσy : 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) :
    Real.exp (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) =
      midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y / sigmaVal z₁ z₂ Q c₁₀am *
        Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) := by
  rw [midIntZ0_def, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_log hσy, Real.exp_neg, Real.exp_log hσa, div_eq_mul_inv]; ring

/-- Reciprocal integrating factor $\exp(-\int_0^y Z_0(s)\,ds)$. -/
theorem exp_neg_midIntZ0_eq {z₁ z₂ Q c₁₀am J₁₀ J₂₀ y : ℝ}
    (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am)
    (hσy : 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) :
    Real.exp (-midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) =
      sigmaVal z₁ z₂ Q c₁₀am / midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y *
        Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) := by
  rw [Real.exp_neg, exp_midIntZ0_eq hσa hσy,
    show -z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y = -(z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) by ring,
    Real.exp_neg]
  field_simp [hσa.ne', hσy.ne', Real.exp_ne_zero (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)]

/-- Ratio expression for $e^{z_1 z_2 T_0 y}$ along `midC10`. -/
theorem exp_eq_ratio_midC10 {z₁ z₂ Q c₁₀am J₁₀ T₀ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hT₀ : T₀ ≠ 0) (hden : z₁ * T₀ * c₁₀am + J₁₀ * Q ≠ 0) :
    Real.exp (z₁ * z₂ * T₀ * y) =
      (z₁ * T₀ * midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y + J₁₀ * Q) / (z₁ * T₀ * c₁₀am + J₁₀ * Q) := by
  rw [midC10_def]; field_simp [hz₁, hT₀, hden]; ring

/-- Removable-singularity identity relating $(c_{10}(y) - c_{10}^{a,m}) / (z_1 T_0 c_{10}^{a,m} +
J_{10} Q)$ to $(e^{z_1 z_2 T_0 y} - 1) / (z_1 T_0)$. -/
theorem midC10_sub_div_eq {z₁ z₂ Q c₁₀am J₁₀ T₀ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hT₀ : T₀ ≠ 0) (hden : z₁ * T₀ * c₁₀am + J₁₀ * Q ≠ 0) :
    (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y - c₁₀am) / (z₁ * T₀ * c₁₀am + J₁₀ * Q) =
      (Real.exp (z₁ * z₂ * T₀ * y) - 1) / (z₁ * T₀) := by
  rw [midC10_def]; field_simp [hz₁, hT₀, hden]; ring

/-- First rational partial-fraction identity in Appendix Section 6. -/
theorem mb2_simp_one {z₁ z₂ Q J₁₀ J₂₀ c₁₀ : ℝ}
    (hz : z₁ - z₂ ≠ 0) (hσ : sigmaVal z₁ z₂ Q c₁₀ ≠ 0) :
    (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀ + J₁₀ * Q) / sigmaVal z₁ z₂ Q c₁₀ =
      totalFluxT J₁₀ J₂₀ / (z₁ - z₂) +
        currentI z₁ z₂ J₁₀ J₂₀ * Q / ((z₁ - z₂) * sigmaVal z₁ z₂ Q c₁₀) := by
  set σ := sigmaVal z₁ z₂ Q c₁₀ with hσ_def
  field_simp [hz, hσ]; rw [hσ_def]; simp only [sigmaVal_apply, totalFluxT_apply, currentI_apply]
  ring

/-- Second rational partial-fraction identity in Appendix Section 6. -/
theorem mb2_simp_two {z₁ z₂ Q c₁₀am J₁₀ J₂₀ : ℝ}
    (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hden : z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q ≠ 0) :
    sigmaVal z₁ z₂ Q c₁₀am / (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) =
      (z₁ - z₂) / totalFluxT J₁₀ J₂₀ -
        currentI z₁ z₂ J₁₀ J₂₀ * Q /
          (totalFluxT J₁₀ J₂₀ * (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q)) := by
  set D := z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q with hD_def
  field_simp [hT₀, hden]; rw [hD_def]; simp only [totalFluxT_apply, currentI_apply, sigmaVal_apply]
  ring

/-- Third rational partial-fraction identity in Appendix Section 6. -/
theorem mb2_simp_three {z₁ z₂ Q c₁₀am J₁₀ J₂₀ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσy : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0)
    (hden : z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q ≠ 0) :
    sigmaVal z₁ z₂ Q c₁₀am / midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y *
        Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) =
      1 + z₁ * (c₁₀am - midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) *
            currentI z₁ z₂ J₁₀ J₂₀ * Q /
          (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y *
            (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q)) := by
  rw [exp_eq_ratio_midC10 hz₁ hT₀ hden]
  set σy := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσy_def
  field_simp [hσy, hden]
  rw [hσy_def, midSigma_def]
  simp only [sigmaVal_apply, totalFluxT_apply, currentI_apply]; ring

/-! ### Explicit first-order profiles `midC11` and `midPhi1`, ODEs, and uniqueness -/

section FirstOrderProfiles
variable (z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ : ℝ)

/-- Common rational-exponential combination appearing inside both `midC11` and `midPhi1`. -/
noncomputable def midPhi1Brace (y : ℝ) : ℝ :=
  let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
  let T₁ := totalFluxT J₁₁ J₂₁; let E := Real.exp (z₁ * z₂ * T₀ * y)
  let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y
  (E - 1) * c₁₁am - (lam * z₁ - z₂) / z₂ * (c₁₀ ^ 2 - c₁₀am ^ 2) -
    z₁ * z₂ * T₁ * (midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y - E * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) +
    2 * z₁ * (z₁ - z₂) * T₀ * E * midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y -
    2 * z₁ * Λ₀ * Q * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y - z₂ * J₁₁ * y * Q +
    J₁₁ / (z₁ * T₀) * (E - 1) * Q + 2 * (z₁ - z₂) * J₁₀ * E * Q * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y

/-- Explicit first-order concentration profile $c_{11}(y)$ on $[0, y^*]$. -/
noncomputable def midC11 (y : ℝ) : ℝ :=
  let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
  let T₁ := totalFluxT J₁₁ J₂₁; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
  let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
  c₁₁am + z₁ * z₂ * T₁ * S₁ + 2 * z₁ * (lam * z₁ - z₂) * T₀ * S₂ + z₂ * J₁₁ * Q * y +
    (2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ * Q -
    I₀ * Q / (T₀ * σ) * midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y

/-- Explicit first-order electrostatic potential profile $\phi_1(y)$ on $[0, y^*]$. -/
noncomputable def midPhi1 (y : ℝ) : ℝ :=
  let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
  let Λ₀ := weightedFlux lam J₁₀ J₂₀; let I₁ := currentI z₁ z₂ J₁₁ J₂₁
  let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
  φ₁am + (lam - 1) / (z₂ ^ 2 * T₀) * ((z₁ - z₂) * J₁₀ + I₀) * (c₁₀ - c₁₀am) - I₁ * y +
    (z₁ - z₂) * I₀ / (z₂ * T₀ * σ) *
      midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y +
    2 * (z₁ - z₂) * Λ₀ / (z₂ * T₀) * J₁₀ * y * Q

/-- Definitional equation for `midPhi1Brace`. -/
lemma midPhi1Brace_def (y : ℝ) :
    midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
      let T₁ := totalFluxT J₁₁ J₂₁; let E := Real.exp (z₁ * z₂ * T₀ * y)
      let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y
      (E - 1) * c₁₁am - (lam * z₁ - z₂) / z₂ * (c₁₀ ^ 2 - c₁₀am ^ 2) -
        z₁ * z₂ * T₁ * (midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y - E * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) +
        2 * z₁ * (z₁ - z₂) * T₀ * E * midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y -
        2 * z₁ * Λ₀ * Q * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y - z₂ * J₁₁ * y * Q +
        J₁₁ / (z₁ * T₀) * (E - 1) * Q +
        2 * (z₁ - z₂) * J₁₀ * E * Q * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y := by rfl

/-- Definitional equation for `midC11`. -/
lemma midC11_def (y : ℝ) :
    midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
      let T₁ := totalFluxT J₁₁ J₂₁; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
      let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
      c₁₁am + z₁ * z₂ * T₁ * S₁ + 2 * z₁ * (lam * z₁ - z₂) * T₀ * S₂ + z₂ * J₁₁ * Q * y +
        (2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ * Q -
        I₀ * Q / (T₀ * σ) * midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y := by rfl

/-- Definitional equation for `midPhi1`. -/
lemma midPhi1_def (y : ℝ) :
    midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
      let Λ₀ := weightedFlux lam J₁₀ J₂₀; let I₁ := currentI z₁ z₂ J₁₁ J₂₁
      let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
      φ₁am + (lam - 1) / (z₂ ^ 2 * T₀) * ((z₁ - z₂) * J₁₀ + I₀) * (c₁₀ - c₁₀am) - I₁ * y +
        (z₁ - z₂) * I₀ / (z₂ * T₀ * σ) *
          midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y +
        2 * (z₁ - z₂) * Λ₀ / (z₂ * T₀) * J₁₀ * y * Q := by rfl

@[simp] lemma midPhi1Brace_zero :
    midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ 0 = 0 := by simp [midPhi1Brace_def]

/-- Initial value `midC11 ... 0 = c₁₁am`. -/
@[simp] lemma midC11_zero :
    midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ 0 = c₁₁am := by simp [midC11_def]

/-- Initial value `midPhi1 ... 0 = φ₁am`. -/
@[simp] lemma midPhi1_zero :
    midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ 0 = φ₁am := by simp [midPhi1_def]

end FirstOrderProfiles

/-- Exact agreement of `midC11` with the printed formula whenever $z_1 T_0 c_{10}^{a,m} +
J_{10} Q \neq 0$. -/
theorem midC11_eq_printed {z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hden : z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q ≠ 0) :
    let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
    let T₁ := totalFluxT J₁₁ J₂₁; let E := Real.exp (z₁ * z₂ * T₀ * y)
    let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
    let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    let S₃ := midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₄ := midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      c₁₁am + z₁ * z₂ * T₁ * S₁ + 2 * z₁ * (lam * z₁ - z₂) * T₀ * S₂ + z₂ * J₁₁ * Q * y +
        (2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ * Q +
        I₀ / (T₀ * σ) *
          (z₁ * T₀ * (c₁₀am - c₁₀) * c₁₁am * Q / (z₁ * T₀ * c₁₀am + J₁₀ * Q) +
            2 * z₁ * (lam * z₁ - z₂) * T₀ * Q * S₂ + z₁ * z₂ * T₁ * Q * (S₁ - E * S₃) -
            2 * z₁ * (z₁ - z₂) * T₀ * E * Q * S₄ +
            (2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * Q ^ 2 * S₁ +
            z₂ * J₁₁ * y * Q ^ 2 + J₁₁ / (z₁ * T₀) * (1 - E) * Q ^ 2 -
            2 * (z₁ - z₂) * J₁₀ * E * Q ^ 2 * S₃) := by
  dsimp only
  have hrat := midC10_sub_div_eq (z₂ := z₂) (Q := Q) (J₁₀ := J₁₀) (y := y) hz₁ hT₀ hden
  have hneg : (c₁₀am - midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) /
      (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) =
      (1 - Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) / (z₁ * totalFluxT J₁₀ J₂₀) := by
    have := congrArg Neg.neg hrat; rw [← neg_div, ← neg_div, neg_sub, neg_sub] at this; exact this
  rw [midC11_def, midPhi1Brace_def]; dsimp only
  have hterm : z₁ * totalFluxT J₁₀ J₂₀ *
      (c₁₀am - midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) * c₁₁am * Q /
      (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) =
      (1 - Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) * c₁₁am * Q := by
    have h1 : z₁ * totalFluxT J₁₀ J₂₀ *
        (c₁₀am - midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) * c₁₁am * Q /
        (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) =
        (z₁ * totalFluxT J₁₀ J₂₀) *
          ((c₁₀am - midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) /
            (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q)) * c₁₁am * Q := by ring
    rw [h1, hneg]; field_simp [hz₁, hT₀]
  rw [hterm, midS2_def, midS1_def]
  simp only [totalFluxT_apply, weightedFlux_apply] at hz₁ hz₂ hT₀ ⊢
  field_simp [hz₁, hz₂, hT₀]; ring

/-- Exact agreement of `midPhi1` with the printed formula whenever $z_1 T_0 c_{10}^{a,m} +
J_{10} Q \neq 0$. -/
theorem midPhi1_eq_printed {z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hden : z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q ≠ 0) :
    let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
    let Λ₀ := weightedFlux lam J₁₀ J₂₀; let I₁ := currentI z₁ z₂ J₁₁ J₂₁
    let T₁ := totalFluxT J₁₁ J₂₁; let E := Real.exp (z₁ * z₂ * T₀ * y)
    let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
    let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₃ := midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    let S₄ := midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      φ₁am + (lam - 1) / (z₂ ^ 2 * T₀) * ((z₁ - z₂) * J₁₀ + I₀) * (c₁₀ - c₁₀am) - I₁ * y +
        (z₁ - z₂) * I₀ / (z₂ * T₀ * σ) *
          (z₁ * T₀ * (c₁₀ - c₁₀am) * c₁₁am / (z₁ * T₀ * c₁₀am + J₁₀ * Q) -
            (lam * z₁ - z₂) / z₂ * (c₁₀ ^ 2 - c₁₀am ^ 2) -
            z₁ * z₂ * T₁ * (S₁ - E * S₃) + 2 * z₁ * (z₁ - z₂) * T₀ * E * S₄ -
            2 * z₁ * Λ₀ * Q * S₁ - z₂ * J₁₁ * y * Q +
            J₁₁ * (c₁₀ - c₁₀am) / (z₁ * T₀ * c₁₀am + J₁₀ * Q) * Q +
            2 * (z₁ - z₂) * J₁₀ * E * Q * S₃) +
        2 * (z₁ - z₂) * Λ₀ / (z₂ * T₀) * J₁₀ * y * Q := by
  dsimp only
  have hrat := midC10_sub_div_eq (z₂ := z₂) (Q := Q) (J₁₀ := J₁₀) (y := y) hz₁ hT₀ hden
  rw [midPhi1_def, midPhi1Brace_def]; dsimp only
  have ht1 : z₁ * totalFluxT J₁₀ J₂₀ *
      (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) * c₁₁am /
      (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) =
      (Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) - 1) * c₁₁am := by
    have h1 : z₁ * totalFluxT J₁₀ J₂₀ *
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) * c₁₁am /
        (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) =
        (z₁ * totalFluxT J₁₀ J₂₀) *
          ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) /
            (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q)) * c₁₁am := by ring
    rw [h1, hrat]; field_simp [hz₁, hT₀]
  have ht2 : J₁₁ * (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) /
      (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) * Q =
      J₁₁ / (z₁ * totalFluxT J₁₀ J₂₀) *
        (Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) - 1) * Q := by
    have h1 : J₁₁ * (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) /
        (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q) * Q =
        J₁₁ * ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - c₁₀am) /
          (z₁ * totalFluxT J₁₀ J₂₀ * c₁₀am + J₁₀ * Q)) * Q := by ring
    rw [h1, hrat]; ring
  rw [ht1, ht2]

private theorem hasDerivAt_midPhi1Brace
    {z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (y : ℝ) :
    HasDerivAt (midPhi1Brace z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁)
      (let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
       let T₁ := totalFluxT J₁₁ J₂₁; let E := Real.exp (z₁ * z₂ * T₀ * y)
       let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y
       let dc₁₀ := z₁ * z₂ * T₀ * c₁₀ + z₂ * Q * J₁₀; let dE := z₁ * z₂ * T₀ * E
       dE * c₁₁am - (lam * z₁ - z₂) / z₂ * (2 * c₁₀ * dc₁₀) -
         z₁ * z₂ * T₁ * (c₁₀ - (dE * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y + c₁₀)) +
         2 * z₁ * (z₁ - z₂) * T₀ * (dE * midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y + c₁₀ ^ 2) -
         2 * z₁ * Λ₀ * Q * c₁₀ - z₂ * J₁₁ * Q +
         J₁₁ / (z₁ * T₀) * dE * Q +
         2 * (z₁ - z₂) * J₁₀ * Q * (dE * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y + c₁₀)) y := by
  unfold midPhi1Brace; dsimp only
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  have he : HasDerivAt (fun s ↦ Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s))
      (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) y := by
    simpa [mul_comm] using (hasDerivAt_const_mul (z₁ * z₂ * totalFluxT J₁₀ J₂₀) (x := y)).exp
  have hs1 := hasDerivAt_midS1 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  have hs3 := hasDerivAt_midS3 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  have hs4 := hasDerivAt_midS4 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  have hexp : Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
      Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) = 1 := by
    rw [← Real.exp_add]; simp
  have hes3 : HasDerivAt
      (fun s ↦ Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s)
      (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y +
        midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) y := by
    convert he.fun_mul hs3 using 1
    have hring : z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y +
        Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y *
            Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) =
        z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y +
        midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y *
          (Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
            Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) := by ring
    rw [hring, hexp, mul_one]
  have hes4 : HasDerivAt
      (fun s ↦ Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) * midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s)
      (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y +
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2) y := by
    convert he.fun_mul hs4 using 1
    have hring : z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y +
        Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          ((midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 *
            Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) =
        z₁ * z₂ * totalFluxT J₁₀ J₂₀ * Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
          midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y +
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) ^ 2 *
          (Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) *
            Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)) := by ring
    rw [hring, hexp, mul_one]
  have h1 := ((he.sub_const 1).mul_const c₁₁am).fun_sub
    (((hc.fun_pow 2).sub_const (c₁₀am ^ 2)).const_mul ((lam * z₁ - z₂) / z₂))
  have h2 := (h1.fun_sub ((hs1.fun_sub hes3).const_mul (z₁ * z₂ * totalFluxT J₁₁ J₂₁))).fun_add
    (hes4.const_mul (2 * z₁ * (z₁ - z₂) * totalFluxT J₁₀ J₂₀))
  have h3 := (h2.fun_sub (hs1.const_mul (2 * z₁ * weightedFlux lam J₁₀ J₂₀ * Q))).fun_sub
    ((hasDerivAt_const_mul (z₂ * J₁₁) (x := y)).mul_const Q)
  have h4 := (h3.fun_add (((he.sub_const 1).const_mul
    (J₁₁ / (z₁ * totalFluxT J₁₀ J₂₀))).mul_const Q)).fun_add
    (hes3.const_mul (2 * (z₁ - z₂) * J₁₀ * Q))
  refine (h4.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun _ ↦ by ring))).congr_deriv ?_
  simp only [Nat.cast_ofNat]; ring

/-- Exact derivative of `midC11` satisfying $c_{11}' = -Z_0 c_{11} + Z_1$. -/
theorem hasDerivAt_midC11 {z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσ : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0) :
    HasDerivAt (midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁)
      (-Z0Val z₁ z₂ (currentI z₁ z₂ J₁₀ J₂₀) Q
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) *
          midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y +
        Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y)) y := by
  unfold midC11; dsimp only
  have hs1 := hasDerivAt_midS1 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  have hs2 := hasDerivAt_midS2 (Q := Q) (c₁₀am := c₁₀am) hz₁ hz₂ hT₀ y
  have hb := hasDerivAt_midPhi1Brace (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
    (c₁₁am := c₁₁am) (J₁₁ := J₁₁) (J₂₁ := J₂₁) hz₁ hz₂ hT₀ y
  have hσd := (hasDerivAt_midSigma (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) hz₁ hT₀ y).const_mul
    (totalFluxT J₁₀ J₂₀)
  have hden := mul_ne_zero hT₀ hσ
  have h1 := (((hasDerivAt_const y c₁₁am).fun_add
    (hs1.const_mul (z₁ * z₂ * totalFluxT J₁₁ J₂₁))).fun_add
    (hs2.const_mul (2 * z₁ * (lam * z₁ - z₂) * totalFluxT J₁₀ J₂₀))).fun_add
    (hasDerivAt_const_mul (z₂ * J₁₁ * Q) (x := y))
  have h2 := h1.fun_add ((hs1.const_mul
    (2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀)).mul_const Q)
  have h3 := h2.fun_sub ((hb.fun_div hσd hden).const_mul (currentI z₁ z₂ J₁₀ J₂₀ * Q))
  refine (h3.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun _ ↦ by ring))).congr_deriv ?_
  simp only [Z0Val_apply, Z1Func_def, midS2_def, midPhi1Brace_def, ← midSigma_def]
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσ_def
  field_simp [hz₁, hz₂, hT₀, hσ, pow_ne_zero 2 hσ, hden]
  rw [hσ_def, midSigma_def]
  simp only [sigmaVal_apply, totalFluxT_apply, currentI_apply, weightedFlux_apply]; ring

/-- Variation-of-constants representation of `midC11`. -/
theorem midC11_eq_variation_of_constants {z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (hy : 0 ≤ y)
    (hσ : ∀ s ∈ Set.Icc 0 y,
      0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) :
    midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      c₁₁am * Real.exp (-midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) +
        Real.exp (-midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y) *
          ∫ s in (0 : ℝ)..y,
            Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
                (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) *
              Real.exp (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s) := by
  let F : ℝ → ℝ := fun s ↦
    midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ s *
      Real.exp (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s) - c₁₁am
  have hFd : ∀ s ∈ Set.Icc 0 y, HasDerivAt F
      (Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) *
        Real.exp (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s)) s := fun s hs ↦ by
    have hc := hasDerivAt_midC11 (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
      (c₁₁am := c₁₁am) (J₁₁ := J₁₁) (J₂₁ := J₂₁) hz₁ hz₂ hT₀ (hσ s hs).ne'
    have he := (hasDerivAt_midIntZ0 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am)
      hz₁ hT₀ (hσ s hs).ne').exp
    convert (hc.fun_mul he).sub_const c₁₁am using 1; ring
  have hFc : ContinuousOn (fun s ↦
      Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) *
        Real.exp (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s)) (Set.Icc 0 y) := by
    have hc10 : Continuous (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀)) := by
      rw [show midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) = fun s ↦
        Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) * c₁₀am +
          J₁₀ * Q / (z₁ * totalFluxT J₁₀ J₂₀) *
            (Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) - 1) from
        funext fun s ↦ midC10_def z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s]
      fun_prop
    have hsig : Continuous (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀)) := by
      rw [show midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) = fun s ↦
        (z₁ - z₂) * z₁ * midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s - z₂ * Q from
        funext fun s ↦ by rw [midSigma_def, sigmaVal_apply]]
      fun_prop
    have hZ1 : ContinuousOn (fun s ↦ Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s)) (Set.Icc 0 y) := by
      simp only [Z1Func_def, ← midSigma_def]
      have hc10On : ContinuousOn (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀)) (Set.Icc 0 y) :=
        hc10.continuousOn
      have hsigOn : ContinuousOn (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀)) (Set.Icc 0 y) :=
        hsig.continuousOn
      refine ContinuousOn.sub (by fun_prop) ?_
      exact (((hc10On.const_mul (2 * z₁)).mul_const (currentI z₁ z₂ J₁₀ J₂₀)).mul_const Q |>.div
        hsigOn fun s hs ↦ (hσ s hs).ne').mul
        ((hc10On.const_mul ((1 - lam) * z₁)).sub continuousOn_const)
    have hIZ : ContinuousOn (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀) (Set.Icc 0 y) := by
      rw [show midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ = fun s ↦
        Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) -
          Real.log (sigmaVal z₁ z₂ Q c₁₀am) - z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s from
        funext fun s ↦ midIntZ0_def z₁ z₂ Q c₁₀am J₁₀ J₂₀ s]
      exact ((hsig.continuousOn.log fun s hs ↦ (hσ s hs).ne').sub
        continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
    exact hZ1.mul (Real.continuous_exp.comp_continuousOn hIZ)
  have hint : ∫ s in (0 : ℝ)..y,
      Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s) *
        Real.exp (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ s) = F y :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
      (fun s hs ↦ hFd s (by rwa [Set.uIcc_of_le hy] at hs))
      (hFc.intervalIntegrable_of_Icc hy)).trans (by simp [F])
  rw [hint]; dsimp only [F]; rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero (midIntZ0 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y)]; ring

/-- Equivalence of `midC11` with the expanded Appendix expression. -/
theorem midC11_eq_MB2 {z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσy : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0) :
    let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
    let T₁ := totalFluxT J₁₁ J₂₁; let E := Real.exp (z₁ * z₂ * T₀ * y)
    let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y; let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y
    let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    let S₃ := midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₄ := midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      c₁₁am * (sigmaVal z₁ z₂ Q c₁₀am / σ) * E +
        z₁ * z₂ * T₁ * (z₁ - z₂) / (T₀ * σ) * (z₁ * T₀ * c₁₀ + J₁₀ * Q) * S₁ +
        2 * z₁ * (lam * z₁ - z₂) * (z₁ - z₂) / σ * (z₁ * T₀ * c₁₀ + J₁₀ * Q) * S₂ -
        2 * z₁ * (lam * z₁ - z₂) * I₀ * Q / σ * E * S₄ -
        z₁ * z₂ * T₁ * I₀ * Q / (T₀ * σ) * E * S₃ +
        (z₁ - z₂) * Q / (T₀ * σ) * (2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) *
          (z₁ * T₀ * c₁₀ + J₁₀ * Q) * S₁ -
        (2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * I₀ * Q ^ 2 / (T₀ * σ) * E * S₃ +
        z₂ * J₁₁ * (z₁ - z₂) * Q / (T₀ * σ) * (z₁ * T₀ * c₁₀ + J₁₀ * Q) * y +
        J₁₁ * I₀ * Q ^ 2 / (z₁ * T₀ ^ 2 * σ) * (1 - E) +
        2 * I₀ * E * Q / σ * (lam * z₁ * Q * S₃ - (1 - lam) * z₁ ^ 2 * S₄) := by
  dsimp only
  rw [midC11_def, midPhi1Brace_def]; dsimp only
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσ_def
  set c := midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hc_def
  have h1 := mb2_simp_one (z₂ := z₂) (Q := Q) (J₁₀ := J₁₀) (J₂₀ := J₂₀) hz
    (by rw [← midSigma_def, ← hσ_def]; exact hσy)
  have hmul : (z₁ - z₂) / (totalFluxT J₁₀ J₂₀ * σ) *
      (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) =
      1 + currentI z₁ z₂ J₁₀ J₂₀ * Q / (totalFluxT J₁₀ J₂₀ * σ) := by
    have h0 : (z₁ - z₂) / (totalFluxT J₁₀ J₂₀ * σ) *
        (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) =
        ((z₁ - z₂) / totalFluxT J₁₀ J₂₀) *
          ((z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) / σ) := by ring
    rw [h0, hσ_def, midSigma_def, h1]; field_simp [hz, hT₀, hσy]
  have hmul2 : (z₁ - z₂) / σ * (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) =
      totalFluxT J₁₀ J₂₀ + currentI z₁ z₂ J₁₀ J₂₀ * Q / σ := by
    have h0 : (z₁ - z₂) / σ * (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) =
        (z₁ - z₂) * ((z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) / σ) := by ring
    rw [h0, hσ_def, midSigma_def, h1]; field_simp [hz, hσy]
  have hI₀ : currentI z₁ z₂ J₁₀ J₂₀ = (z₁ - z₂) * J₁₀ + z₂ * totalFluxT J₁₀ J₂₀ := by
    simp only [currentI_apply, totalFluxT_apply]; ring
  have hc_term : c₁₁am * (sigmaVal z₁ z₂ Q c₁₀am / σ) *
      Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) =
      c₁₁am - currentI z₁ z₂ J₁₀ J₂₀ * Q / (totalFluxT J₁₀ J₂₀ * σ) *
        ((Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y) - 1) * c₁₁am) := by
    rw [hσ_def, midSigma_def, midC10_def] at hσy ⊢
    set E := Real.exp (z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y)
    simp only [sigmaVal_apply] at hσy ⊢
    set D := (z₁ - z₂) * z₁ * (E * c₁₀am + J₁₀ * Q / (z₁ * totalFluxT J₁₀ J₂₀) * (E - 1)) - z₂ * Q
    have hD_eq : D = E * ((z₁ - z₂) * z₁ * c₁₀am - z₂ * Q) +
        (E - 1) * ((z₁ - z₂) * J₁₀ + z₂ * totalFluxT J₁₀ J₂₀) * Q / totalFluxT J₁₀ J₂₀ := by
      dsimp only [D]; field_simp [hz₁, hT₀]; ring
    have hD_ne : D ≠ 0 := hσy
    rw [hI₀]
    field_simp [hT₀, hD_ne]
    rw [hD_eq]; field_simp [hT₀]; ring
  have hs1_term : z₁ * z₂ * totalFluxT J₁₁ J₂₁ * (z₁ - z₂) / (totalFluxT J₁₀ J₂₀ * σ) *
      (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
      z₁ * z₂ * totalFluxT J₁₁ J₂₁ * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y *
        ((z₁ - z₂) / (totalFluxT J₁₀ J₂₀ * σ) *
          (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q)) := by ring
  have hs2_term : 2 * z₁ * (lam * z₁ - z₂) * (z₁ - z₂) / σ *
      (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) * midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
      2 * z₁ * (lam * z₁ - z₂) * midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y *
        ((z₁ - z₂) / σ * (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q)) := by ring
  have hs1q_term : (z₁ - z₂) * Q / (totalFluxT J₁₀ J₂₀ * σ) *
      (2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) *
      (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
      (2 * lam * z₁ * totalFluxT J₁₀ J₂₀ + 2 * (z₁ - z₂) * J₁₀) *
        midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y * Q *
        ((z₁ - z₂) / (totalFluxT J₁₀ J₂₀ * σ) *
          (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q)) := by ring
  have hy_term : z₂ * J₁₁ * (z₁ - z₂) * Q / (totalFluxT J₁₀ J₂₀ * σ) *
      (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q) * y =
      z₂ * J₁₁ * y * Q *
        ((z₁ - z₂) / (totalFluxT J₁₀ J₂₀ * σ) *
          (z₁ * totalFluxT J₁₀ J₂₀ * c + J₁₀ * Q)) := by ring
  rw [hc_term, hs1_term, hs2_term, hs1q_term, hy_term, hmul, hmul2, midS2_def, hc_def, midC10_def]
  have hΛ₀ : weightedFlux lam J₁₀ J₂₀ = J₁₀ + lam * (totalFluxT J₁₀ J₂₀ - J₁₀) := by
    simp only [weightedFlux_apply, totalFluxT_apply]; ring
  rw [hI₀, hΛ₀]
  field_simp [hz₁, hT₀, hσy]
  rw [hσ_def, midSigma_def, sigmaVal_apply]; ring

/-- Uniqueness of solutions $c_{11}$ on $[0, y^*]$ to $c_{11}' = -Z_0(y) c_{11} + Z_1(y)$ with
$c_{11}(0) = c_{11}^{a,m}$. -/
theorem midC11_unique {z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ yStar : ℝ} {c₁₁ : ℝ → ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (hyStar : 0 ≤ yStar)
    (hσ : ∀ y ∈ Set.Icc 0 yStar,
      midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0)
    (hc0 : c₁₁ 0 = c₁₁am)
    (hd : ∀ y ∈ Set.Icc 0 yStar, HasDerivWithinAt c₁₁
      (-Z0Val z₁ z₂ (currentI z₁ z₂ J₁₀ J₂₀) Q
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) * c₁₁ y +
        Z1Func z₁ z₂ lam Q J₁₀ J₂₀ J₁₁ J₂₁
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y)) (Set.Icc 0 yStar) y) :
    Set.EqOn c₁₁ (midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁) (Set.Icc 0 yStar) := by
  intro y hy
  let g : ℝ → ℝ := fun s ↦
    midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) s *
      Real.exp (-z₁ * z₂ * totalFluxT J₁₀ J₂₀ * s) *
      (c₁₁ s - midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ s)
  have hgd : ∀ s ∈ Set.Icc 0 yStar, HasDerivWithinAt g 0 (Set.Icc 0 yStar) s := fun s hs ↦ by
    have hσs := hσ s hs
    have hσd := (hasDerivAt_midSigma (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) hz₁ hT₀
      s).hasDerivWithinAt (s := Set.Icc 0 yStar)
    have hed := (hasDerivAt_const_mul (-z₁ * z₂ * totalFluxT J₁₀ J₂₀)
      (x := s)).exp.hasDerivWithinAt (s := Set.Icc 0 yStar)
    have hcd := (hd s hs).fun_sub ((hasDerivAt_midC11 (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
      (c₁₁am := c₁₁am) (J₁₁ := J₁₁) (J₂₁ := J₂₁) hz₁ hz₂ hT₀ hσs).hasDerivWithinAt
      (s := Set.Icc 0 yStar))
    convert (hσd.fun_mul hed).fun_mul hcd using 1
    simp only [Z0Val_apply, ← midSigma_def]; field_simp [hσs, pow_ne_zero 2 hσs]; ring
  have hgy := eq_of_hasDerivWithinAt_zero hgd (Set.left_mem_Icc.mpr hyStar) hy
  simp only [g, hc0, midC11_zero, sub_self, mul_zero] at hgy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgy).resolve_left
    (mul_ne_zero (hσ y hy) (Real.exp_ne_zero _)))

/-- Exact derivative of `midPhi1` matching the first-order potential equation in \eqref{2sB:4.1}. -/
theorem hasDerivAt_midPhi1 {z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hσ : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0) :
    HasDerivAt (midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁)
      ((currentI z₁ z₂ J₁₀ J₂₀ /
          midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) *
          ((z₁ - z₂) * z₁ * midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y +
            2 * (1 - lam) * z₁ * midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y * Q -
            2 * lam * Q ^ 2) +
        ((1 - lam) * z₁ * midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - lam * Q) *
          totalFluxT J₁₀ J₂₀ -
        currentI z₁ z₂ J₁₁ J₂₁ - weightedFlux lam J₁₀ J₂₀ * Q) y := by
  unfold midPhi1; dsimp only
  have hc := hasDerivAt_midC10 (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀) hz₁ hT₀ y
  have hb := hasDerivAt_midPhi1Brace (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
    (c₁₁am := c₁₁am) (J₁₁ := J₁₁) (J₂₁ := J₂₁) hz₁ hz₂ hT₀ y
  have hσd := (hasDerivAt_midSigma (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) hz₁ hT₀ y).const_mul
    (z₂ * totalFluxT J₁₀ J₂₀)
  have hden := mul_ne_zero (mul_ne_zero hz₂ hT₀) hσ
  have h1 := ((hasDerivAt_const y φ₁am).fun_add
    ((hc.sub_const c₁₀am).const_mul ((lam - 1) / (z₂ ^ 2 * totalFluxT J₁₀ J₂₀) *
      ((z₁ - z₂) * J₁₀ + currentI z₁ z₂ J₁₀ J₂₀)))).fun_sub
    (hasDerivAt_const_mul (currentI z₁ z₂ J₁₁ J₂₁))
  have h2 := (h1.fun_add ((hb.fun_div hσd hden).const_mul
    ((z₁ - z₂) * currentI z₁ z₂ J₁₀ J₂₀))).fun_add
    ((hasDerivAt_const_mul (2 * (z₁ - z₂) * weightedFlux lam J₁₀ J₂₀ /
      (z₂ * totalFluxT J₁₀ J₂₀) * J₁₀) (x := y)).mul_const Q)
  refine (h2.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun _ ↦ by ring))).congr_deriv ?_
  rw [midC11_def]; dsimp only
  simp only [midS2_def, midPhi1Brace_def]
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσ_def
  field_simp [hz₁, hz₂, hT₀, hσ, pow_ne_zero 2 hσ, hden]
  rw [hσ_def, midSigma_def]
  simp only [sigmaVal_apply, totalFluxT_apply, currentI_apply, weightedFlux_apply]; ring

/-- Integrated form \eqref{2sB:27} of $\phi_1(y)$ for $Q \neq 0$. -/
theorem midPhi1_eq_2sB27 {z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0)
    (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (hQ : Q ≠ 0) :
    let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
    let I₁ := currentI z₁ z₂ J₁₁ J₂₁; let T₁ := totalFluxT J₁₁ J₂₁
    let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y; let σam := sigmaVal z₁ z₂ Q c₁₀am
    let Sz := midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₅ := midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    let c₁₁ := midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y
    midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      φ₁am + (z₁ - z₂) / (z₂ * Q) * (z₁ * z₂ * T₁ * S₁ + 2 * (lam * z₁ - z₂) * z₁ * T₀ * S₂) +
        (z₁ - z₂) / z₂ * ((2 * lam * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ + z₂ * y * J₁₁) +
        (z₁ - z₂) / z₂ * (2 * lam * Q * Sz - 2 * (1 - lam) * z₁ * S₅) -
        (z₁ - z₂) / (z₂ * Q) * (c₁₁ - c₁₁am) + 2 * (1 - lam) * Q * Sz -
        2 * lam * Q / (z₁ * z₂) * (Real.log σ - Real.log σam - z₁ * z₂ * T₀ * y) +
        T₀ * ((1 - lam) * z₁ * S₁ - lam * y * Q) - I₁ * y - Λ₀ * y * Q := by
  dsimp only
  rw [midPhi1_def, midC11_def, midSz_def, midS5_def, midS1_def]; dsimp only
  simp only [totalFluxT_apply, currentI_apply, weightedFlux_apply] at hz₁ hz₂ hz hT₀ hQ ⊢
  field_simp [hz₁, hz₂, hz, hT₀, hQ]; ring

/-- Uniqueness of solutions $\phi_1$ on $[0, y^*]$ to the first-order potential equation with
$\phi_1(0) = \phi_1^{a,m}$ once $c_{11}$ agrees with `midC11`. -/
theorem midPhi1_unique {z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ yStar : ℝ}
    {φ₁ c₁₁ : ℝ → ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) (hyStar : 0 ≤ yStar)
    (hσ : ∀ y ∈ Set.Icc 0 yStar,
      midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y ≠ 0)
    (hc11 : Set.EqOn c₁₁ (midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁) (Set.Icc 0 yStar))
    (hφ0 : φ₁ 0 = φ₁am)
    (hd : ∀ y ∈ Set.Icc 0 yStar, HasDerivWithinAt φ₁
      ((currentI z₁ z₂ J₁₀ J₂₀ /
          midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) *
          ((z₁ - z₂) * z₁ * c₁₁ y +
            2 * (1 - lam) * z₁ * midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y * Q -
            2 * lam * Q ^ 2) +
        ((1 - lam) * z₁ * midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y - lam * Q) *
          totalFluxT J₁₀ J₂₀ -
        currentI z₁ z₂ J₁₁ J₂₁ - weightedFlux lam J₁₀ J₂₀ * Q) (Set.Icc 0 yStar) y) :
    Set.EqOn φ₁ (midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁) (Set.Icc 0 yStar) := by
  intro y hy
  have h0 := eq_of_hasDerivWithinAt_zero
    (f := fun s ↦ φ₁ s - midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ s)
    (fun s hs ↦ by
      have h1 := hd s hs; rw [hc11 hs] at h1
      simpa only [sub_self] using h1.fun_sub
        ((hasDerivAt_midPhi1 (z₂ := z₂) (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
          (c₁₁am := c₁₁am) (φ₁am := φ₁am) (J₁₁ := J₁₁) (J₂₁ := J₂₁)
          hz₁ hz₂ hT₀ (hσ s hs)).hasDerivWithinAt (s := Set.Icc 0 yStar)))
    (Set.left_mem_Icc.mpr hyStar) hy
  simp only [hφ0, midPhi1_zero, sub_self] at h0; linarith

/-! ### Repaired equation \eqref{70J_1} and counterexample to printed version -/

/-- Repaired right-hand side of the first-order total-flux equation \eqref{70J_1} at $y^*$. -/
noncomputable def midT1RhsRepaired
    (z₁ z₂ lam Q c₁₀am c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ yStar : ℝ) : ℝ :=
  let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
  let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ yStar; let σam := sigmaVal z₁ z₂ Q c₁₀am
  let Sz := midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar; let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
  let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar; let S₅ := midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
  c₁₁bm - c₁₁am - 2 * (lam * z₁ - z₂) * z₁ * T₀ * S₂ -
    ((2 * lam + (1 - lam) * z₂ / (z₁ - z₂)) * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ * Q +
    z₂ * (φ₁bm - φ₁am) * Q / (z₁ - z₂) + 2 * (1 - lam) * z₁ * S₅ * Q -
    2 * lam * Sz * Q ^ 2 - 2 * (1 - lam) * z₂ / (z₁ - z₂) * Sz * Q ^ 2 +
    2 * lam * Q ^ 2 / (z₁ * (z₁ - z₂)) * (Real.log σ - Real.log σam) -
    lam * z₂ * T₀ * yStar / (z₁ - z₂) * Q ^ 2 + z₂ / (z₁ - z₂) * Λ₀ * yStar * Q ^ 2

/-- Definitional equation for `midT1RhsRepaired`. -/
lemma midT1RhsRepaired_def (z₁ z₂ lam Q c₁₀am c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ yStar : ℝ) :
    midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ yStar =
      let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
      let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ yStar; let σam := sigmaVal z₁ z₂ Q c₁₀am
      let Sz := midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar; let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
      let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar; let S₅ := midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
      c₁₁bm - c₁₁am - 2 * (lam * z₁ - z₂) * z₁ * T₀ * S₂ -
        ((2 * lam + (1 - lam) * z₂ / (z₁ - z₂)) * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ * Q +
        z₂ * (φ₁bm - φ₁am) * Q / (z₁ - z₂) + 2 * (1 - lam) * z₁ * S₅ * Q -
        2 * lam * Sz * Q ^ 2 - 2 * (1 - lam) * z₂ / (z₁ - z₂) * Sz * Q ^ 2 +
        2 * lam * Q ^ 2 / (z₁ * (z₁ - z₂)) * (Real.log σ - Real.log σam) -
        lam * z₂ * T₀ * yStar / (z₁ - z₂) * Q ^ 2 + z₂ / (z₁ - z₂) * Λ₀ * yStar * Q ^ 2 := by rfl

/-- Exact algebraic identity linking `midC11` and `midPhi1` to the repaired total-flux equation.
-/
theorem midT1_identity {z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) :
    let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
    let T₁ := totalFluxT J₁₁ J₂₁; let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y
    let c₁₁ := midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ y
    let φ₁ := midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y
    T₁ / T₀ * (c₁₀ - c₁₀am) - T₁ / ((z₁ - z₂) * T₀) * z₂ * y * I₀ * Q -
        midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am c₁₁ φ₁am φ₁ J₁₀ J₂₀ y = 0 := by
  dsimp only
  rw [midT1RhsRepaired_def, midC11_def, midPhi1_def, midSz_def, midS5_def, midS1_def]; dsimp only
  simp only [totalFluxT_apply, currentI_apply, weightedFlux_apply] at hz₁ hz₂ hz hT₀ ⊢
  field_simp [hz₁, hz₂, hz, hT₀, pow_ne_zero 2 hz₁, pow_ne_zero 2 hz]; ring

/-- Repaired first-order total-flux equation \eqref{70J_1} at $y^*$ when
$c_{10}(y^*) = c_{10}^{b,m}$, $c_{11}(y^*) = c_{11}^{b,m}$, and $\phi_1(y^*) = \phi_1^{b,m}$. -/
theorem midT1_equation_repaired
    {z₁ z₂ lam Q c₁₀am c₁₀bm c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ J₁₁ J₂₁ yStar : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hc10 : midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar = c₁₀bm)
    (hc11 : midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ yStar = c₁₁bm)
    (hφ1 : midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ yStar = φ₁bm) :
    totalFluxT J₁₁ J₂₁ / totalFluxT J₁₀ J₂₀ * (c₁₀bm - c₁₀am) -
        totalFluxT J₁₁ J₂₁ / ((z₁ - z₂) * totalFluxT J₁₀ J₂₀) *
          z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q =
      midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ yStar := by
  have hid := midT1_identity (lam := lam) (Q := Q) (c₁₀am := c₁₀am) (c₁₁am := c₁₁am)
    (φ₁am := φ₁am) (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁) (J₂₁ := J₂₁) (y := yStar)
    hz₁ hz₂ hz hT₀
  dsimp only at hid; rw [hc10, hc11, hφ1] at hid; exact sub_eq_zero.mp hid

/-- Counterexample showing that the literal printed equation \eqref{70J_1} fails on valid
zeroth- and first-order middle-layer solutions because of the omitted logarithmic $O(Q^2)$ term
and the $-2\lambda$ vs $-\lambda$ coefficient error. -/
theorem lemma_2slow1st_eq70J1_literal_counterexample :
    ∃ (z₁ z₂ lam Q a b c₁₀am c₁₀bm c₁₁am c₁₁bm φ₀am φ₀bm φ₁am φ₁bm : ℝ)
      (h : ℝ → ℝ) (yStar : ℝ) (φ₀ c₁₀ : ℝ → ℝ) (J₁₀ J₂₀ : ℝ) (τ : ℝ → ℝ)
      (φ₁ c₁₁ : ℝ → ℝ) (J₁₁ J₂₁ : ℝ),
      0 < z₁ ∧ z₂ < 0 ∧ 0 < lam ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 0 < yStar ∧ Q ≠ 0 ∧
      totalFluxT J₁₀ J₂₀ ≠ 0 ∧ ContinuousOn h (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, 0 < h x) ∧
      (∀ y ∈ Set.Icc 0 yStar, 0 < c₁₀ y ∧ 0 < -(z₁ * c₁₀ y + Q) / z₂) ∧
      0 < sigmaVal z₁ z₂ Q c₁₀am ∧ 0 < sigmaVal z₁ z₂ Q c₁₀bm ∧
      IsMidSlowZeroRescaledSol z₁ z₂ Q h yStar φ₀ c₁₀ J₁₀ J₂₀ τ ∧
      φ₀ 0 = φ₀am ∧ c₁₀ 0 = c₁₀am ∧ τ 0 = a ∧
      φ₀ yStar = φ₀bm ∧ c₁₀ yStar = c₁₀bm ∧ τ yStar = b ∧
      IsMidSlowFirstRescaledSol z₁ z₂ lam Q yStar c₁₀ J₁₀ J₂₀ φ₁ c₁₁ J₁₁ J₂₁ ∧
      φ₁ 0 = φ₁am ∧ c₁₁ 0 = c₁₁am ∧ φ₁ yStar = φ₁bm ∧ c₁₁ yStar = c₁₁bm ∧
      let T₀ := totalFluxT J₁₀ J₂₀; let Λ₀ := weightedFlux lam J₁₀ J₂₀
      let I₀ := currentI z₁ z₂ J₁₀ J₂₀; let T₁ := totalFluxT J₁₁ J₂₁
      let Sz := midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar; let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
      let S₂ := midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar; let S₅ := midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
      T₁ / T₀ * (c₁₀bm - c₁₀am) - T₁ / ((z₁ - z₂) * T₀) * z₂ * yStar * I₀ * Q ≠
        c₁₁bm - c₁₁am - 2 * (lam * z₁ - z₂) * z₁ * T₀ * S₂ -
          ((2 * lam + (1 - lam) * z₂ / (z₁ - z₂)) * z₁ * T₀ + 2 * (z₁ - z₂) * J₁₀) * S₁ * Q +
          z₂ * (φ₁bm - φ₁am) * Q / (z₁ - z₂) + 2 * (1 - lam) * z₁ * S₅ * Q -
          2 * lam * Sz * Q ^ 2 - 2 * (1 - lam) * z₂ / (z₁ - z₂) * Sz * Q ^ 2 -
          2 * lam * z₂ * T₀ * yStar / (z₁ - z₂) * Q ^ 2 + z₂ / (z₁ - z₂) * Λ₀ * yStar * Q ^ 2 := by
  let z₁ : ℝ := 1; let z₂ : ℝ := -1; let lam : ℝ := 1; let Q : ℝ := 1
  let a : ℝ := 1 / 8; let c₁₀am : ℝ := 1; let c₁₁am : ℝ := 0; let φ₀am : ℝ := 0
  let φ₁am : ℝ := 0; let J₁₀ : ℝ := 1; let J₂₀ : ℝ := 1; let J₁₁ : ℝ := 0; let J₂₁ : ℝ := 0
  let yStar : ℝ := 1 / 4; let h : ℝ → ℝ := fun _ ↦ 1
  let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
  let φ₀ := midPhi0 φ₀am I₀; let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀
  let τ : ℝ → ℝ := fun y ↦ a + midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ y
  let b : ℝ := τ yStar; let c₁₀bm : ℝ := c₁₀ yStar; let φ₀bm : ℝ := φ₀ yStar
  let φ₁ := midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁
  let c₁₁ := midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁
  have hT₀ : T₀ = 2 := by dsimp only [T₀]; rw [totalFluxT_apply]; norm_num
  have hT₀_ne : totalFluxT J₁₀ J₂₀ ≠ 0 := by rw [totalFluxT_apply]; norm_num
  have hI₀ : I₀ = 0 := by simp [I₀, z₁, z₂, J₁₀, J₂₀, currentI_apply]
  have hσ_eq : ∀ y, midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y = 3 * Real.exp (-2 * y) := fun y ↦ by
    rw [midSigma_def, sigmaVal_apply, midC10_def]; simp only [hT₀, z₁, z₂, Q, c₁₀am, J₁₀]; ring
  have hσ_pos : ∀ y, 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y := fun y ↦ by rw [hσ_eq]; positivity
  have hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am := by simpa [midSigma_def] using hσ_pos 0
  have hσb : 0 < sigmaVal z₁ z₂ Q c₁₀bm := by simpa [midSigma_def, c₁₀bm, c₁₀] using hσ_pos yStar
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have h1 := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have hab : a < b := by
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 yStar)
      (f' := fun y ↦ sigmaVal z₁ z₂ Q (c₁₀ y))
      (fun y _ ↦ (hasDerivAt_midSigmaInt (by norm_num) (by norm_num) hT₀_ne
        y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_midSigmaInt (by norm_num) (by norm_num) hT₀_ne
        y).hasDerivWithinAt)
      (fun y _ ↦ by simpa [midSigma_def, c₁₀] using hσ_pos y)
    have hlt := hmono (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
      (by norm_num)
    rw [midSigmaInt_zero] at hlt
    dsimp only [b, τ]; linarith
  have hb1 : b < 1 := by
    have hm : midSigmaInt z₁ z₂ Q c₁₀am J₁₀ T₀ yStar = 3 / 2 * (1 - Real.exp (-1 / 2)) := by
      rw [midSigmaInt_def]; simp only [hT₀, z₁, z₂, Q, c₁₀am, J₁₀, yStar]; ring_nf
    dsimp only [b, τ]; rw [hm]; dsimp only [a]; linarith
  have hc_pos : ∀ y ∈ Set.Icc 0 yStar, 0 < c₁₀ y ∧ 0 < -(z₁ * c₁₀ y + Q) / z₂ := fun y hy ↦ by
    have hc_eq : c₁₀ y = 3 / 2 * Real.exp (-2 * y) - 1 / 2 := by
      dsimp only [c₁₀]; rw [midC10_def]; simp only [hT₀, z₁, z₂, Q, c₁₀am, J₁₀]; ring
    have hy_le : -1 / 2 ≤ -2 * y := by have := hy.2; dsimp only [yStar] at this; linarith
    have hexp_ge : (1 / 2 : ℝ) < Real.exp (-2 * y) :=
      lt_of_lt_of_le hexp_half (Real.exp_le_exp.mpr hy_le)
    have hc1 : 0 < c₁₀ y := by rw [hc_eq]; linarith
    refine ⟨hc1, ?_⟩
    simp only [z₁, z₂, Q]; linarith
  have hrep := midT1_equation_repaired (z₁ := z₁) (z₂ := z₂) (lam := lam) (Q := Q)
    (c₁₀am := c₁₀am) (c₁₀bm := c₁₀bm) (c₁₁am := c₁₁am) (c₁₁bm := c₁₁ yStar)
    (φ₁am := φ₁am) (φ₁bm := φ₁ yStar) (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁) (J₂₁ := J₂₁)
    (yStar := yStar) (by norm_num) (by norm_num) (by norm_num) hT₀_ne
    (by dsimp only [c₁₀bm, c₁₀, T₀])
    (by dsimp only [c₁₁])
    (by dsimp only [φ₁])
  refine ⟨z₁, z₂, lam, Q, a, b, c₁₀am, c₁₀bm, c₁₁am, c₁₁ yStar, φ₀am, φ₀bm, φ₁am, φ₁ yStar,
    h, yStar, φ₀, c₁₀, J₁₀, J₂₀, τ, φ₁, c₁₁, J₁₁, J₂₁,
    by norm_num, by norm_num, by norm_num, by norm_num, hab, hb1, by norm_num, one_ne_zero,
    hT₀_ne, continuousOn_const, fun _ _ ↦ zero_lt_one, hc_pos,
    hσa, hσb, ?_, midPhi0_zero .., midC10_zero .., by simp [τ], rfl, rfl, rfl,
    ?_, midPhi1_zero .., midC11_zero .., rfl, rfl, ?_⟩
  · rw [isMidSlowZeroRescaledSol_iff]; intro y _
    dsimp only [φ₀, c₁₀, τ, h, T₀, I₀]
    refine ⟨?_, ?_, ?_⟩
    · simpa [currentI_apply, z₁, z₂, J₁₀, J₂₀] using
        (hasDerivAt_midPhi0 φ₀am (currentI z₁ z₂ J₁₀ J₂₀) y).hasDerivWithinAt
          (s := Set.Icc 0 yStar)
    · simpa [totalFluxT_apply, z₁, z₂, J₁₀, J₂₀] using
        (hasDerivAt_midC10 (z₁ := z₁) (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀)
          (by norm_num) hT₀_ne y).hasDerivWithinAt (s := Set.Icc 0 yStar)
    · simpa using
        ((hasDerivAt_const y a).fun_add
          (hasDerivAt_midSigmaInt (z₁ := z₁) (z₂ := z₂) (Q := Q) (c₁₀am := c₁₀am) (J₁₀ := J₁₀)
            (by norm_num) (by norm_num) hT₀_ne y)).hasDerivWithinAt (s := Set.Icc 0 yStar)
  · rw [isMidSlowFirstRescaledSol_iff]; intro y _
    refine ⟨?_, ?_⟩
    · have hφ1d := hasDerivAt_midPhi1 (z₁ := z₁) (z₂ := z₂) (lam := lam) (Q := Q)
        (c₁₀am := c₁₀am) (c₁₁am := c₁₁am) (φ₁am := φ₁am) (J₁₀ := J₁₀) (J₂₀ := J₂₀)
        (J₁₁ := J₁₁) (J₂₁ := J₂₁) (y := y) (by norm_num) (by norm_num) hT₀_ne (hσ_pos y).ne'
      rw [midSigma_def] at hφ1d; exact hφ1d.hasDerivWithinAt
    · have hc11d := hasDerivAt_midC11 (z₁ := z₁) (z₂ := z₂) (lam := lam) (Q := Q)
        (c₁₀am := c₁₀am) (c₁₁am := c₁₁am) (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁) (J₂₁ := J₂₁)
        (y := y) (by norm_num) (by norm_num) hT₀_ne (hσ_pos y).ne'
      have hc11d' := hc11d.hasDerivWithinAt (s := Set.Icc 0 yStar)
      rw [← midC11_rhs_eq_linear] at hc11d'; exact hc11d'
  · dsimp only
    intro heq
    have hlog_neg : Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar) -
        Real.log (sigmaVal z₁ z₂ Q c₁₀am) < 0 := by
      have h1 : midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar =
          3 * Real.exp (-2 * (1 / 4)) := by simpa [T₀, yStar] using hσ_eq (1 / 4)
      have h2 : sigmaVal z₁ z₂ Q c₁₀am = 3 := by
        simp only [sigmaVal_apply, z₁, z₂, Q, c₁₀am]; norm_num
      have hexp : Real.exp (-2 * (1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact sub_neg.mpr (Real.log_lt_log (hσ_pos yStar) (by rw [h1, h2]; linarith))
    have hT0' : totalFluxT J₁₀ J₂₀ = 2 := hT₀
    have hval : 2 * lam * Q ^ 2 / (z₁ * (z₁ - z₂)) *
        (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar) -
          Real.log (sigmaVal z₁ z₂ Q c₁₀am)) +
        lam * z₂ * totalFluxT J₁₀ J₂₀ * yStar / (z₁ - z₂) * Q ^ 2 =
        (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar) -
          Real.log (sigmaVal z₁ z₂ Q c₁₀am)) - 1 / 4 := by
      rw [hT0']; simp only [z₁, z₂, lam, Q, yStar]; norm_num; ring
    have hdiff :
        midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am (c₁₁ yStar) φ₁am (φ₁ yStar) J₁₀ J₂₀ yStar -
          (c₁₁ yStar - c₁₁am - 2 * (lam * z₁ - z₂) * z₁ * totalFluxT J₁₀ J₂₀ *
            midS2 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar -
            ((2 * lam + (1 - lam) * z₂ / (z₁ - z₂)) * z₁ * totalFluxT J₁₀ J₂₀ +
              2 * (z₁ - z₂) * J₁₀) * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar * Q +
            z₂ * (φ₁ yStar - φ₁am) * Q / (z₁ - z₂) +
            2 * (1 - lam) * z₁ * midS5 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar * Q -
            2 * lam * midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar * Q ^ 2 -
            2 * (1 - lam) * z₂ / (z₁ - z₂) * midSz z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar * Q ^ 2 -
            2 * lam * z₂ * totalFluxT J₁₀ J₂₀ * yStar / (z₁ - z₂) * Q ^ 2 +
            z₂ / (z₁ - z₂) * weightedFlux lam J₁₀ J₂₀ * yStar * Q ^ 2) =
          2 * lam * Q ^ 2 / (z₁ * (z₁ - z₂)) *
            (Real.log (midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar) -
              Real.log (sigmaVal z₁ z₂ Q c₁₀am)) +
          lam * z₂ * totalFluxT J₁₀ J₂₀ * yStar / (z₁ - z₂) * Q ^ 2 := by
      rw [midT1RhsRepaired_def]; dsimp only; norm_num; ring
    rw [hrep] at heq
    have h0 := sub_eq_zero.mpr heq
    rw [hdiff, hval] at h0
    linarith

/-! ### Existence and uniqueness of `(J₁₁, J₂₁)` and Lemma  -/

/-- Linear coefficient of $I_1$ in $\phi_1(y)$ when $T_1$ is held fixed. -/
noncomputable def midPhi1CoeffI1 (z₁ z₂ Q c₁₀am J₁₀ J₂₀ y : ℝ) : ℝ :=
  let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
  let E := Real.exp (z₁ * z₂ * T₀ * y); let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y;
  -y + I₀ / (z₂ * T₀ * σ) * (-z₂ * y * Q + (E - 1) * Q / (z₁ * T₀))

/-- Exact decomposition of `midPhi1` into a linear term in $I_1$ plus a remainder depending only
on $T_1$. -/
theorem midPhi1_linear_I1 {z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz : z₁ - z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0) :
    let T₀ := totalFluxT J₁₀ J₂₀; let I₀ := currentI z₁ z₂ J₁₀ J₂₀
    let Λ₀ := weightedFlux lam J₁₀ J₂₀
    let T₁ := totalFluxT J₁₁ J₂₁; let I₁ := currentI z₁ z₂ J₁₁ J₂₁
    let E := Real.exp (z₁ * z₂ * T₀ * y); let c₁₀ := midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ y
    let σ := midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ y; let S₁ := midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    let S₃ := midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y; let S₄ := midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y
    midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ y =
      midPhi1CoeffI1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y * I₁ +
        (φ₁am + (lam - 1) / (z₂ ^ 2 * T₀) * ((z₁ - z₂) * J₁₀ + I₀) * (c₁₀ - c₁₀am) +
          (z₁ - z₂) * I₀ / (z₂ * T₀ * σ) *
            ((E - 1) * c₁₁am - (lam * z₁ - z₂) / z₂ * (c₁₀ ^ 2 - c₁₀am ^ 2) -
              z₁ * z₂ * T₁ * (S₁ - E * S₃) + 2 * z₁ * (z₁ - z₂) * T₀ * E * S₄ -
              2 * z₁ * Λ₀ * Q * S₁ + z₂ ^ 2 * T₁ / (z₁ - z₂) * y * Q -
              z₂ * T₁ / ((z₁ - z₂) * z₁ * T₀) * (E - 1) * Q +
              2 * (z₁ - z₂) * J₁₀ * E * Q * S₃) +
          2 * (z₁ - z₂) * Λ₀ / (z₂ * T₀) * J₁₀ * y * Q) := by
  dsimp only
  rw [midPhi1_def, midPhi1Brace_def, midPhi1CoeffI1]; dsimp only
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y
  have hσs : ∀ x, x / (z₂ * totalFluxT J₁₀ J₂₀ * σ) = (x / (z₂ * totalFluxT J₁₀ J₂₀)) / σ :=
    fun x ↦ by ring
  rw [hσs, hσs]
  simp only [totalFluxT_apply, currentI_apply, weightedFlux_apply] at hz₁ hz₂ hz hT₀ ⊢
  field_simp [hz₁, hz₂, hz, hT₀]; ring

/-- Strict negativity of `midPhi1CoeffI1` for $y > 0$, $\sigma(0) > 0$, $\sigma(y) > 0$, and
$z_1 z_2 T_0 \neq 0$. -/
theorem midPhi1CoeffI1_neg {z₁ z₂ Q c₁₀am J₁₀ J₂₀ y : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hT₀ : totalFluxT J₁₀ J₂₀ ≠ 0)
    (hy : 0 < y) (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am)
    (hσy : 0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y) :
    midPhi1CoeffI1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y < 0 := by
  set w := z₁ * z₂ * totalFluxT J₁₀ J₂₀ * y with hw_def
  set E := Real.exp w with hE_def
  set σ := midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y with hσ_def
  set σa := sigmaVal z₁ z₂ Q c₁₀am
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hz₁ hz₂) hT₀) hy.ne'
  have hE1 : E - 1 ≠ 0 := exp_sub_one_ne_zero hw
  have hfactor : midPhi1CoeffI1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ y =
      -(y / σ) * (σa * (E * (E - 1 - w) / (w * (E - 1))) +
        σ * ((w * E - E + 1) / (w * (E - 1)))) := by
    unfold midPhi1CoeffI1; dsimp only
    have hσ_eq : σ =
        (z₁ - z₂) * z₁ * (E * c₁₀am + J₁₀ * Q / (z₁ * totalFluxT J₁₀ J₂₀) * (E - 1)) - z₂ * Q := by
      rw [hσ_def, midSigma_def, midC10_def, sigmaVal_apply, ← hw_def, ← hE_def]
    have hσa_eq : σa = (z₁ - z₂) * z₁ * c₁₀am - z₂ * Q := sigmaVal_apply ..
    have hI₀ : currentI z₁ z₂ J₁₀ J₂₀ = (z₁ - z₂) * J₁₀ + z₂ * totalFluxT J₁₀ J₂₀ := by
      simp only [currentI_apply, totalFluxT_apply]; ring
    rw [← hw_def, ← hE_def, ← hσ_def, hσa_eq, hI₀]
    field_simp [hz₁, hz₂, hT₀, hσy.ne', hw, hE1, mul_ne_zero hw hE1]
    rw [hσ_eq]; field_simp [hz₁, hT₀]; rw [hw_def]; ring
  rw [hfactor]
  have hden : 0 < w * (E - 1) := by
    rcases lt_or_gt_of_ne hw with hwn | hwp
    · exact mul_pos_of_neg_of_neg hwn (sub_neg.mpr (Real.exp_lt_one_iff.mpr hwn))
    · exact mul_pos hwp (sub_pos.mpr (Real.one_lt_exp_iff.mpr hwp))
  have ht1 : 0 < E * (E - 1 - w) / (w * (E - 1)) :=
    div_pos (mul_pos (Real.exp_pos w) (by linarith [Real.add_one_lt_exp hw])) hden
  have ht2 : 0 < (w * E - E + 1) / (w * (E - 1)) := by
    have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr hw)) (Real.exp_pos w)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    exact div_pos (by linarith) hden
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hy hσy))
    (add_pos (mul_pos hσa ht1) (mul_pos hσy ht2))

/-- Full existence and uniqueness of the rescaled first-order middle-layer slow connecting orbit
$(\phi_1, c_{11}, J_{11}, J_{21})$ on $[0, y^*]$ matching $(\phi_1^{a,m}, c_{11}^{a,m})$ at $y = 0$
and $(\phi_1^{b,m}, c_{11}^{b,m})$ at $y = y^*$. -/
theorem lemma_2slow1st_existsUnique
    {z₁ z₂ lam Q a b c₁₀am c₁₀bm φ₀am φ₀bm c₁₁am c₁₁bm φ₁am φ₁bm yStar J₁₀ J₂₀ : ℝ}
    {h : ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : z₂ < 0) (hab : a < b)
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_pos : ∀ x ∈ Set.Icc a b, 0 < h x)
    (hh_int : IntervalIntegrable (fun s ↦ (h s)⁻¹) volume 0 a)
    (hσa : 0 < sigmaVal z₁ z₂ Q c₁₀am) (hσb : 0 < sigmaVal z₁ z₂ Q c₁₀bm)
    (hT₀ : totalFluxT J₁₀ J₂₀ = midT0 z₁ z₂ Q h a b c₁₀am c₁₀bm φ₀am φ₀bm)
    (hT₀_ne : totalFluxT J₁₀ J₂₀ ≠ 0) (hyStar : 0 < yStar)
    (hI₀ : currentI z₁ z₂ J₁₀ J₂₀ = (φ₀am - φ₀bm) / yStar)
    (hc10_end : midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) yStar = c₁₀bm) :
    ∃ (φ₁ c₁₁ : ℝ → ℝ) (J₁₁ J₂₁ : ℝ),
      IsMidSlowFirstRescaledSol z₁ z₂ lam Q yStar
        (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀)) J₁₀ J₂₀ φ₁ c₁₁ J₁₁ J₂₁ ∧
      φ₁ 0 = φ₁am ∧ c₁₁ 0 = c₁₁am ∧ φ₁ yStar = φ₁bm ∧ c₁₁ yStar = c₁₁bm ∧
      φ₁ = midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁ ∧
      c₁₁ = midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁ ∧
      totalFluxT J₁₁ J₂₁ / totalFluxT J₁₀ J₂₀ * (c₁₀bm - c₁₀am) -
        totalFluxT J₁₁ J₂₁ / ((z₁ - z₂) * totalFluxT J₁₀ J₂₀) *
          z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q =
        midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ yStar ∧
      (∀ (φ₁' c₁₁' : ℝ → ℝ) (J₁₁' J₂₁' : ℝ),
        IsMidSlowFirstRescaledSol z₁ z₂ lam Q yStar
          (midC10 z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀)) J₁₀ J₂₀ φ₁' c₁₁' J₁₁' J₂₁' →
        φ₁' 0 = φ₁am → c₁₁' 0 = c₁₁am → φ₁' yStar = φ₁bm → c₁₁' yStar = c₁₁bm →
        J₁₁' = J₁₁ ∧ J₂₁' = J₂₁ ∧
        Set.EqOn φ₁' φ₁ (Set.Icc 0 yStar) ∧ Set.EqOn c₁₁' c₁₁ (Set.Icc 0 yStar)) := by
  have hz : z₁ - z₂ ≠ 0 := by linarith
  have hσ_pos : ∀ y ∈ Set.Icc 0 yStar,
      0 < midSigma z₁ z₂ Q c₁₀am J₁₀ (totalFluxT J₁₀ J₂₀) y := fun y hy ↦ by
    rw [midSigma_def]
    exact sigmaVal_midC10_pos hz₁.ne' hz₂.ne hT₀_ne hyStar hσa hσb hc10_end y hy
  have hΔH_pos : 0 < channelH h b - channelH h a := by
    have hd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (channelH h) (h x)⁻¹ (Set.Icc a b) x := by
      have hinv := hh_cont.inv₀ (fun s hs ↦ (hh_pos s hs).ne')
      rw [show channelH h = fun u ↦ ∫ s in (0 : ℝ)..u, (h s)⁻¹ from funext (channelH_def h)]
      intro x hx
      exact @intervalIntegral.integral_hasDerivWithinAt_right _ _ _ _ _ _ _
        (hh_int.trans ((hinv.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1))
        (Set.Icc a b) (Set.Icc a b) (@intervalIntegral.FTCFilter.nhdsIcc x a b ⟨hx⟩)
        ⟨Set.Icc a b, self_mem_nhdsWithin, hinv.aestronglyMeasurable measurableSet_Icc⟩ (hinv x hx)
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (f' := fun x ↦ (h x)⁻¹)
      (fun x hx ↦ (hd x hx).continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ inv_pos.mpr (hh_pos x (interior_subset hx)))
    exact sub_pos.mpr (hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab)
  set T₀ := totalFluxT J₁₀ J₂₀
  set cT1 := (c₁₀bm - c₁₀am) / T₀ - z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q / ((z₁ - z₂) * T₀)
  have hcT1_eq : cT1 = z₂ * (channelH h b - channelH h a) / (z₁ - z₂) := by
    have h1 : z₂ * T₀ * (channelH h b - channelH h a) =
        -((z₁ - z₂) * (c₁₀am - c₁₀bm) + z₂ * (φ₀am - φ₀bm) * Q) := by
      rw [hT₀, midT0_def]; field_simp [hz₂.ne, hΔH_pos.ne']
    dsimp only [cT1]; rw [hI₀]; field_simp [hz₂.ne, hz, hT₀_ne, hyStar.ne']; linarith
  have hcT1_ne : cT1 ≠ 0 := by
    rw [hcT1_eq]; exact div_ne_zero (mul_ne_zero hz₂.ne hΔH_pos.ne') hz
  set RhsT1 := midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am c₁₁bm φ₁am φ₁bm J₁₀ J₂₀ yStar
  set T₁ := RhsT1 / cT1
  set cI1 := midPhi1CoeffI1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar
  have hcI1_ne : cI1 ≠ 0 := (midPhi1CoeffI1_neg hz₁.ne' hz₂.ne hT₀_ne hyStar hσa
    (hσ_pos yStar (Set.right_mem_Icc.mpr hyStar.le))).ne
  set R0 := φ₁am + (lam - 1) / (z₂ ^ 2 * T₀) *
      ((z₁ - z₂) * J₁₀ + currentI z₁ z₂ J₁₀ J₂₀) *
      (midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ yStar - c₁₀am) +
    (z₁ - z₂) * currentI z₁ z₂ J₁₀ J₂₀ /
      (z₂ * T₀ * midSigma z₁ z₂ Q c₁₀am J₁₀ T₀ yStar) *
      ((Real.exp (z₁ * z₂ * T₀ * yStar) - 1) * c₁₁am -
        (lam * z₁ - z₂) / z₂ * ((midC10 z₁ z₂ Q c₁₀am J₁₀ T₀ yStar) ^ 2 - c₁₀am ^ 2) -
        z₁ * z₂ * T₁ * (midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar -
          Real.exp (z₁ * z₂ * T₀ * yStar) * midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar) +
        2 * z₁ * (z₁ - z₂) * T₀ * Real.exp (z₁ * z₂ * T₀ * yStar) *
          midS4 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar -
        2 * z₁ * weightedFlux lam J₁₀ J₂₀ * Q * midS1 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar +
        z₂ ^ 2 * T₁ / (z₁ - z₂) * yStar * Q -
        z₂ * T₁ / ((z₁ - z₂) * z₁ * T₀) * (Real.exp (z₁ * z₂ * T₀ * yStar) - 1) * Q +
        2 * (z₁ - z₂) * J₁₀ * Real.exp (z₁ * z₂ * T₀ * yStar) * Q *
          midS3 z₁ z₂ Q c₁₀am J₁₀ J₂₀ yStar) +
    2 * (z₁ - z₂) * weightedFlux lam J₁₀ J₂₀ / (z₂ * T₀) * J₁₀ * yStar * Q
  set I₁ := (φ₁bm - R0) / cI1
  set J₁₁ := (I₁ - z₂ * T₁) / (z₁ - z₂)
  set J₂₁ := (z₁ * T₁ - I₁) / (z₁ - z₂)
  have hTJ1 : totalFluxT J₁₁ J₂₁ = T₁ := by
    simp only [totalFluxT_apply, J₁₁, J₂₁]; field_simp [hz]; ring
  have hIJ1 : currentI z₁ z₂ J₁₁ J₂₁ = I₁ := by
    simp only [currentI_apply, J₁₁, J₂₁]; field_simp [hz]; ring
  set φ₁ := midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁ J₂₁
  set c₁₁ := midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁ J₂₁
  have hφ1_end : φ₁ yStar = φ₁bm := by
    have hlin := midPhi1_linear_I1 (lam := lam) (Q := Q) (c₁₀am := c₁₀am) (c₁₁am := c₁₁am)
      (φ₁am := φ₁am) (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁) (J₂₁ := J₂₁) (y := yStar)
      hz₁.ne' hz₂.ne hz hT₀_ne
    dsimp only at hlin; rw [hTJ1, hIJ1] at hlin
    change φ₁ yStar = cI1 * I₁ + R0 at hlin
    rw [hlin]; dsimp only [I₁]; field_simp [hcI1_ne]; ring
  have hc11_end : c₁₁ yStar = c₁₁bm := by
    have hid := midT1_identity (lam := lam) (Q := Q) (c₁₀am := c₁₀am) (c₁₁am := c₁₁am)
      (φ₁am := φ₁am) (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁) (J₂₁ := J₂₁) (y := yStar)
      hz₁.ne' hz₂.ne hz hT₀_ne
    dsimp only at hid; rw [hc10_end, hTJ1] at hid
    change T₁ / T₀ * (c₁₀bm - c₁₀am) -
        T₁ / ((z₁ - z₂) * T₀) * z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q -
        midT1RhsRepaired z₁ z₂ lam Q c₁₀am c₁₁am (c₁₁ yStar) φ₁am (φ₁ yStar) J₁₀ J₂₀ yStar = 0
      at hid
    rw [hφ1_end, midT1RhsRepaired_def] at hid
    have hT1_eq : T₁ / T₀ * (c₁₀bm - c₁₀am) -
        T₁ / ((z₁ - z₂) * T₀) * z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q = RhsT1 := by
      have h0 : T₁ / T₀ * (c₁₀bm - c₁₀am) -
          T₁ / ((z₁ - z₂) * T₀) * z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q = cT1 * T₁ := by
        dsimp only [cT1]; ring
      rw [h0]; dsimp only [T₁]; field_simp [hcT1_ne]
    dsimp only [RhsT1] at hT1_eq; rw [midT1RhsRepaired_def] at hT1_eq
    dsimp only at hid hT1_eq; linarith
  refine ⟨φ₁, c₁₁, J₁₁, J₂₁, ?_, midPhi1_zero .., midC11_zero .., hφ1_end, hc11_end,
    rfl, rfl, midT1_equation_repaired hz₁.ne' hz₂.ne hz hT₀_ne hc10_end hc11_end hφ1_end, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · have hφ1d := (hasDerivAt_midPhi1 (z₂ := z₂) (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
        (c₁₁am := c₁₁am) (φ₁am := φ₁am) (J₁₁ := J₁₁) (J₂₁ := J₂₁) hz₁.ne' hz₂.ne hT₀_ne
        (hσ_pos y hy).ne').hasDerivWithinAt (s := Set.Icc 0 yStar)
      rw [midSigma_def] at hφ1d; exact hφ1d
    · have hc11d := (hasDerivAt_midC11 (lam := lam) (Q := Q) (c₁₀am := c₁₀am) (c₁₁am := c₁₁am)
        (J₁₁ := J₁₁) (J₂₁ := J₂₁) hz₁.ne' hz₂.ne hT₀_ne (hσ_pos y hy).ne').hasDerivWithinAt
        (s := Set.Icc 0 yStar)
      rw [← midC11_rhs_eq_linear] at hc11d; exact hc11d
  · intro φ₁' c₁₁' J₁₁' J₂₁' hsol' hφ0' hc0' hφ1' hc1'
    have hc11'_eq : Set.EqOn c₁₁'
        (midC11 z₁ z₂ lam Q c₁₀am c₁₁am J₁₀ J₂₀ J₁₁' J₂₁') (Set.Icc 0 yStar) :=
      midC11_unique hz₁.ne' hz₂.ne hT₀_ne hyStar.le (fun y hy ↦ (hσ_pos y hy).ne') hc0'
        (fun y hy ↦ by have h1 := (hsol' y hy).2; rw [midC11_rhs_eq_linear] at h1; exact h1)
    have hφ1'_eq : Set.EqOn φ₁'
        (midPhi1 z₁ z₂ lam Q c₁₀am c₁₁am φ₁am J₁₀ J₂₀ J₁₁' J₂₁') (Set.Icc 0 yStar) :=
      midPhi1_unique hz₁.ne' hz₂.ne hT₀_ne hyStar.le (fun y hy ↦ (hσ_pos y hy).ne') hc11'_eq
        hφ0' (fun y hy ↦ by have h1 := (hsol' y hy).1; rw [← midSigma_def] at h1; exact h1)
    have hT1'_eq : totalFluxT J₁₁' J₂₁' = T₁ := by
      have hrep' := midT1_equation_repaired (lam := lam) (Q := Q) (c₁₀am := c₁₀am)
        (c₁₀bm := c₁₀bm) (c₁₁am := c₁₁am) (c₁₁bm := c₁₁bm) (φ₁am := φ₁am) (φ₁bm := φ₁bm)
        (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁') (J₂₁ := J₂₁') (yStar := yStar)
        hz₁.ne' hz₂.ne hz hT₀_ne hc10_end
        ((hc11'_eq (Set.right_mem_Icc.mpr hyStar.le)).symm.trans hc1')
        ((hφ1'_eq (Set.right_mem_Icc.mpr hyStar.le)).symm.trans hφ1')
      have hmul : cT1 * totalFluxT J₁₁' J₂₁' = RhsT1 := by
        have h0 : cT1 * totalFluxT J₁₁' J₂₁' =
            totalFluxT J₁₁' J₂₁' / totalFluxT J₁₀ J₂₀ * (c₁₀bm - c₁₀am) -
              totalFluxT J₁₁' J₂₁' / ((z₁ - z₂) * totalFluxT J₁₀ J₂₀) *
                z₂ * yStar * currentI z₁ z₂ J₁₀ J₂₀ * Q := by
          dsimp only [cT1, T₀]; ring
        rw [h0]; exact hrep'
      dsimp only [T₁]; rw [← hmul]; field_simp [hcT1_ne]
    have hI1'_eq : currentI z₁ z₂ J₁₁' J₂₁' = I₁ := by
      have hlin' := midPhi1_linear_I1 (lam := lam) (Q := Q) (c₁₀am := c₁₀am) (c₁₁am := c₁₁am)
        (φ₁am := φ₁am) (J₁₀ := J₁₀) (J₂₀ := J₂₀) (J₁₁ := J₁₁') (J₂₁ := J₂₁') (y := yStar)
        hz₁.ne' hz₂.ne hz hT₀_ne
      dsimp only at hlin'
      rw [hT1'_eq, ← hφ1'_eq (Set.right_mem_Icc.mpr hyStar.le), hφ1'] at hlin'
      change φ₁bm = cI1 * currentI z₁ z₂ J₁₁' J₂₁' + R0 at hlin'
      dsimp only [I₁]; rw [hlin']; field_simp [hcI1_ne]; ring
    have hJ11'_eq : J₁₁' = J₁₁ := by
      dsimp only [J₁₁]; rw [← hT1'_eq, ← hI1'_eq]
      simp only [totalFluxT_apply, currentI_apply]; field_simp [hz]; ring
    have hJ21'_eq : J₂₁' = J₂₁ := by
      dsimp only [J₂₁]; rw [← hT1'_eq, ← hI1'_eq]
      simp only [totalFluxT_apply, currentI_apply]; field_simp [hz]; ring
    refine ⟨hJ11'_eq, hJ21'_eq,
      fun y hy ↦ by rw [hφ1'_eq hy, hJ11'_eq, hJ21'_eq],
      fun y hy ↦ by rw [hc11'_eq hy, hJ11'_eq, hJ21'_eq]⟩

end Papers.arxiv_2203_09113
