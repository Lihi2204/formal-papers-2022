module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sirendaoreji, "Weierstrass type projective
   Riccati equation expansion method and solutions of KdV equation", arXiv:2205.05766 (v1),
   https://arxiv.org/abs/2205.05766. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2205_05766.ProjectiveRiccati

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degenerate Weierstrass Conversion Formulas and Truncated Riccati Ansatz

Formalization of Section 2 (Equations (`eq2:13`)–(`eq2:16`) and (`eq2:20`)) and Section 3
(Equation (`eq3:3`)) of Sirendaoreji, *Weierstrass type projective Riccati equation expansion
method and solutions of KdV equation* (`arXiv:2205.05766v1`).

## Main declarations

- `Papers.arxiv_2205_05766.degenerateWeierstrassSech`,
  `Papers.arxiv_2205_05766.degenerateWeierstrassCsch`,
  `Papers.arxiv_2205_05766.degenerateWeierstrassSec`,
  `Papers.arxiv_2205_05766.degenerateWeierstrassCsc`: the hyperbolic ($\theta > 0$) and
  trigonometric ($\theta < 0$) conversion formulas (`eq2:13`)–(`eq2:16`) expressing degenerate
  Weierstrass functions with invariants $g_2 = \theta^2 / 12$ and $g_3 = -\theta^3 / 216$.
- `Papers.arxiv_2205_05766.isWeierstrassODE_degenerateWeierstrassSech`..
  `Papers.arxiv_2205_05766.isWeierstrassODE_degenerateWeierstrassCsc`: proofs that each
  conversion formula satisfies `IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216)` on its natural
  open domain.
- `Papers.arxiv_2205_05766.weierstrassG2_eq_degenerate`,
  `Papers.arxiv_2205_05766.weierstrassG3_eq_degenerate`, and
  `Papers.arxiv_2205_05766.isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSech`..
  `Papers.arxiv_2205_05766.isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsc`:
  specialization at $\theta = -p q$ matching the invariants (`eq2:12`).
- `Papers.arxiv_2205_05766.riccatiAnsatz`, `Papers.arxiv_2205_05766.riccatiAnsatz2`, and
  `Papers.arxiv_2205_05766.riccatiAnsatz2_eq_riccatiAnsatz`: the general truncated projective
  Riccati traveling-wave ansatz (`eq2:20`) and its $n = 2$ specialization (`eq3:3`) for the
  KdV equation.

## Source correspondence

- `SD39.tex` (`arXiv:2205.05766v1`), Section 2, Equations (`eq2:13`)–(`eq2:16`) (lines 150–166),
  Equation (`eq2:20`) (lines 189–197), and Section 3, Equation (`eq3:3`) (lines 228–233).
-/

public noncomputable section

namespace Papers.arxiv_2205_05766

/-! ### Degenerate Weierstrass conversion formulas (`eq2:13`–`eq2:16`) -/

/-- Hyperbolic secant degenerate Weierstrass conversion formula (`eq2:13`, $\theta > 0$):
$\frac{\theta}{12} - \frac{\theta}{4} \mathrm{sech}^2\left(\frac{\sqrt{\theta}}{2}\xi\right)$. -/
@[nolint defsWithUnderscore]
def degenerateWeierstrassSech (θ ξ : ℝ) : ℝ :=
  θ / 12 - θ / 4 * (1 / Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2

/-- Definitional equation for `degenerateWeierstrassSech`. -/
lemma degenerateWeierstrassSech_def (θ : ℝ) :
    degenerateWeierstrassSech θ =
      fun ξ ↦ θ / 12 - θ / 4 * (1 / Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassSech; rfl

/-- Evaluation lemma for `degenerateWeierstrassSech`. -/
@[simp] lemma degenerateWeierstrassSech_apply (θ ξ : ℝ) :
    degenerateWeierstrassSech θ ξ =
      θ / 12 - θ / 4 * (1 / Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassSech; rfl

/-- Hyperbolic cosecant degenerate Weierstrass conversion formula (`eq2:14`, $\theta > 0$):
$\frac{\theta}{12} + \frac{\theta}{4} \mathrm{csch}^2\left(\frac{\sqrt{\theta}}{2}\xi\right)$. -/
@[nolint defsWithUnderscore]
def degenerateWeierstrassCsch (θ ξ : ℝ) : ℝ :=
  θ / 12 + θ / 4 * (1 / Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2

/-- Definitional equation for `degenerateWeierstrassCsch`. -/
lemma degenerateWeierstrassCsch_def (θ : ℝ) :
    degenerateWeierstrassCsch θ =
      fun ξ ↦ θ / 12 + θ / 4 * (1 / Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassCsch; rfl

/-- Evaluation lemma for `degenerateWeierstrassCsch`. -/
@[simp] lemma degenerateWeierstrassCsch_apply (θ ξ : ℝ) :
    degenerateWeierstrassCsch θ ξ =
      θ / 12 + θ / 4 * (1 / Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassCsch; rfl

/-- Trigonometric secant degenerate Weierstrass conversion formula (`eq2:15`, $\theta < 0$):
$\frac{\theta}{12} - \frac{\theta}{4} \sec^2\left(\frac{\sqrt{-\theta}}{2}\xi\right)$. -/
@[nolint defsWithUnderscore]
def degenerateWeierstrassSec (θ ξ : ℝ) : ℝ :=
  θ / 12 - θ / 4 * (1 / Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2

/-- Definitional equation for `degenerateWeierstrassSec`. -/
lemma degenerateWeierstrassSec_def (θ : ℝ) :
    degenerateWeierstrassSec θ =
      fun ξ ↦ θ / 12 - θ / 4 * (1 / Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassSec; rfl

/-- Evaluation lemma for `degenerateWeierstrassSec`. -/
@[simp] lemma degenerateWeierstrassSec_apply (θ ξ : ℝ) :
    degenerateWeierstrassSec θ ξ =
      θ / 12 - θ / 4 * (1 / Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassSec; rfl

/-- Trigonometric cosecant degenerate Weierstrass conversion formula (`eq2:16`, $\theta < 0$):
$\frac{\theta}{12} - \frac{\theta}{4} \csc^2\left(\frac{\sqrt{-\theta}}{2}\xi\right)$. -/
@[nolint defsWithUnderscore]
def degenerateWeierstrassCsc (θ ξ : ℝ) : ℝ :=
  θ / 12 - θ / 4 * (1 / Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2

/-- Definitional equation for `degenerateWeierstrassCsc`. -/
lemma degenerateWeierstrassCsc_def (θ : ℝ) :
    degenerateWeierstrassCsc θ =
      fun ξ ↦ θ / 12 - θ / 4 * (1 / Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassCsc; rfl

/-- Evaluation lemma for `degenerateWeierstrassCsc`. -/
@[simp] lemma degenerateWeierstrassCsc_apply (θ ξ : ℝ) :
    degenerateWeierstrassCsc θ ξ =
      θ / 12 - θ / 4 * (1 / Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2 := by
  unfold degenerateWeierstrassCsc; rfl

/-! ### Derivatives and Weierstrass ODE for hyperbolic formulas (`eq2:13`, `eq2:14`) -/

/-- First derivative of `degenerateWeierstrassSech θ` at any $\xi \in \mathbb{R}$ when
$\theta > 0$. -/
theorem hasDerivAt_degenerateWeierstrassSech {θ : ℝ} (_hθ : 0 < θ) (ξ : ℝ) :
    HasDerivAt (degenerateWeierstrassSech θ)
      (θ * Real.sqrt θ / 4 *
        (Real.sinh (Real.sqrt θ / 2 * ξ) / (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 3)) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt θ / 2 * x) (Real.sqrt θ / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt θ / 2)
  have hcosh : HasDerivAt (fun x ↦ Real.cosh (Real.sqrt θ / 2 * x))
      (Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)) ξ :=
    (Real.hasDerivAt_cosh (Real.sqrt θ / 2 * ξ)).comp ξ hu
  have hCne : Real.cosh (Real.sqrt θ / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have hpow : HasDerivAt (fun x ↦ (Real.cosh (Real.sqrt θ / 2 * x)) ^ 2)
      (2 * Real.cosh (Real.sqrt θ / 2 * ξ) ^ 1 *
        (Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2))) ξ :=
    hcosh.pow 2
  have hinv : HasDerivAt (fun x ↦ (1 / Real.cosh (Real.sqrt θ / 2 * x)) ^ 2)
      (-(2 * Real.cosh (Real.sqrt θ / 2 * ξ) ^ 1 *
          (Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2))) /
        ((Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2) ^ 2) ξ := by
    have h1 : (fun x ↦ (1 / Real.cosh (Real.sqrt θ / 2 * x)) ^ 2) =
        fun x ↦ ((Real.cosh (Real.sqrt θ / 2 * x)) ^ 2)⁻¹ := by
      ext x; simp [one_div]
    rw [h1]
    exact hpow.inv (pow_ne_zero 2 hCne)
  rw [degenerateWeierstrassSech_def]
  refine ((hasDerivAt_const ξ (θ / 12)).sub (hinv.const_mul (θ / 4))).congr_deriv ?_
  generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C at hCne ⊢
  field_simp
  ring

/-- `deriv` evaluation for `degenerateWeierstrassSech θ` when $\theta > 0$. -/
theorem deriv_degenerateWeierstrassSech {θ : ℝ} (hθ : 0 < θ) (ξ : ℝ) :
    deriv (degenerateWeierstrassSech θ) ξ =
      θ * Real.sqrt θ / 4 *
        (Real.sinh (Real.sqrt θ / 2 * ξ) / (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 3) :=
  (hasDerivAt_degenerateWeierstrassSech hθ ξ).deriv

private lemma hasDerivAt_deriv_degenerateWeierstrassSech {θ : ℝ} (hθ : 0 < θ) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ θ * Real.sqrt θ / 4 *
        (Real.sinh (Real.sqrt θ / 2 * x) / (Real.cosh (Real.sqrt θ / 2 * x)) ^ 3))
      (θ ^ 2 / 8 *
        ((Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2 - 3 * (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2) /
          (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 4) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt θ / 2 * x) (Real.sqrt θ / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt θ / 2)
  have hsinh : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt θ / 2 * x))
      (Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)) ξ :=
    (Real.hasDerivAt_sinh (Real.sqrt θ / 2 * ξ)).comp ξ hu
  have hcosh : HasDerivAt (fun x ↦ Real.cosh (Real.sqrt θ / 2 * x))
      (Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)) ξ :=
    (Real.hasDerivAt_cosh (Real.sqrt θ / 2 * ξ)).comp ξ hu
  have hCne : Real.cosh (Real.sqrt θ / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
  have hquot : HasDerivAt
      (fun x ↦ Real.sinh (Real.sqrt θ / 2 * x) / (Real.cosh (Real.sqrt θ / 2 * x)) ^ 3)
      ((Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2) *
          (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 3 -
        Real.sinh (Real.sqrt θ / 2 * ξ) *
          (3 * Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2 *
            (Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)))) /
        ((Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 3) ^ 2) ξ :=
    hsinh.div (hcosh.pow 3) (pow_ne_zero 3 hCne)
  refine (hquot.const_mul (θ * Real.sqrt θ / 4)).congr_deriv ?_
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C at hCne ⊢
  generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S
  have hnum : θ * Real.sqrt θ / 4 *
      (C * (Real.sqrt θ / 2) * C ^ 3 - S * (3 * C ^ 2 * (S * (Real.sqrt θ / 2)))) =
      θ * Real.sqrt θ ^ 2 / 8 * C ^ 2 * (C ^ 2 - 3 * S ^ 2) := by
    ring
  rw [← mul_div_assoc, hnum, hsq]
  field_simp

/-- The hyperbolic secant formula (`eq2:13`) solves the Weierstrass ODE with invariants
$g_2 = \theta^2 / 12$ and $g_3 = -\theta^3 / 216$ on all of $\mathbb{R}$ when $\theta > 0$. -/
theorem isWeierstrassODE_degenerateWeierstrassSech {θ : ℝ} (hθ : 0 < θ) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degenerateWeierstrassSech θ) Set.univ := by
  let w' : ℝ → ℝ := fun ξ ↦
    θ * Real.sqrt θ / 4 *
      (Real.sinh (Real.sqrt θ / 2 * ξ) / (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 3)
  let w'' : ℝ → ℝ := fun ξ ↦
    θ ^ 2 / 8 *
      ((Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2 - 3 * (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2) /
        (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 4
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  refine isWeierstrassODE_of_hasDerivAt isOpen_univ
    (fun ξ _ ↦ hasDerivAt_degenerateWeierstrassSech hθ ξ)
    (fun ξ _ ↦ hasDerivAt_deriv_degenerateWeierstrassSech hθ ξ) ?_ ?_
  · intro ξ _
    simp only [degenerateWeierstrassSech_apply]
    have hCne : Real.cosh (Real.sqrt θ / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hid : Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2 - Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C at hCne hid ⊢
    generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S at hid ⊢
    have hS2 : S ^ 2 = C ^ 2 - 1 := by linear_combination -hid
    rw [hS2]
    field_simp
    ring
  · intro ξ _
    simp only [degenerateWeierstrassSech_apply]
    have hCne : Real.cosh (Real.sqrt θ / 2 * ξ) ≠ 0 := (Real.cosh_pos _).ne'
    have hid : Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2 - Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C at hCne hid ⊢
    generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S at hid ⊢
    have hS2 : S ^ 2 = C ^ 2 - 1 := by linear_combination -hid
    have hlhs : (θ * Real.sqrt θ / 4 * (S / C ^ 3)) ^ 2 =
        θ ^ 2 * Real.sqrt θ ^ 2 * S ^ 2 / (16 * C ^ 6) := by
      ring
    rw [hlhs, hsq, hS2]
    field_simp
    ring

/-- First derivative of `degenerateWeierstrassCsch θ` away from the zeros of
$\sinh\left(\frac{\sqrt{\theta}}{2}\xi\right)$ when $\theta > 0$. -/
theorem hasDerivAt_degenerateWeierstrassCsch {θ ξ : ℝ} (_hθ : 0 < θ)
    (hsinh : Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0) :
    HasDerivAt (degenerateWeierstrassCsch θ)
      (-(θ * Real.sqrt θ / 4) *
        (Real.cosh (Real.sqrt θ / 2 * ξ) / (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 3)) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt θ / 2 * x) (Real.sqrt θ / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt θ / 2)
  have hs : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt θ / 2 * x))
      (Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)) ξ :=
    (Real.hasDerivAt_sinh (Real.sqrt θ / 2 * ξ)).comp ξ hu
  have hpow : HasDerivAt (fun x ↦ (Real.sinh (Real.sqrt θ / 2 * x)) ^ 2)
      (2 * Real.sinh (Real.sqrt θ / 2 * ξ) ^ 1 *
        (Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2))) ξ :=
    hs.pow 2
  have hinv : HasDerivAt (fun x ↦ (1 / Real.sinh (Real.sqrt θ / 2 * x)) ^ 2)
      (-(2 * Real.sinh (Real.sqrt θ / 2 * ξ) ^ 1 *
          (Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2))) /
        ((Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2) ^ 2) ξ := by
    have h1 : (fun x ↦ (1 / Real.sinh (Real.sqrt θ / 2 * x)) ^ 2) =
        fun x ↦ ((Real.sinh (Real.sqrt θ / 2 * x)) ^ 2)⁻¹ := by
      ext x; simp [one_div]
    rw [h1]
    exact hpow.inv (pow_ne_zero 2 hsinh)
  rw [degenerateWeierstrassCsch_def]
  refine ((hasDerivAt_const ξ (θ / 12)).add (hinv.const_mul (θ / 4))).congr_deriv ?_
  generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S at hsinh ⊢
  field_simp
  ring

/-- `deriv` evaluation for `degenerateWeierstrassCsch θ` when $\theta > 0$ and
$\sinh\left(\frac{\sqrt{\theta}}{2}\xi\right) \neq 0$. -/
theorem deriv_degenerateWeierstrassCsch {θ ξ : ℝ} (hθ : 0 < θ)
    (hsinh : Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0) :
    deriv (degenerateWeierstrassCsch θ) ξ =
      -(θ * Real.sqrt θ / 4) *
        (Real.cosh (Real.sqrt θ / 2 * ξ) / (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 3) :=
  (hasDerivAt_degenerateWeierstrassCsch hθ hsinh).deriv

private lemma hasDerivAt_deriv_degenerateWeierstrassCsch {θ ξ : ℝ} (hθ : 0 < θ)
    (hsinh : Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0) :
    HasDerivAt
      (fun x ↦ -(θ * Real.sqrt θ / 4) *
        (Real.cosh (Real.sqrt θ / 2 * x) / (Real.sinh (Real.sqrt θ / 2 * x)) ^ 3))
      (θ ^ 2 / 8 *
        (3 * (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2 - (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2) /
          (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 4) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt θ / 2 * x) (Real.sqrt θ / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt θ / 2)
  have hcosh : HasDerivAt (fun x ↦ Real.cosh (Real.sqrt θ / 2 * x))
      (Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)) ξ :=
    (Real.hasDerivAt_cosh (Real.sqrt θ / 2 * ξ)).comp ξ hu
  have hs : HasDerivAt (fun x ↦ Real.sinh (Real.sqrt θ / 2 * x))
      (Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)) ξ :=
    (Real.hasDerivAt_sinh (Real.sqrt θ / 2 * ξ)).comp ξ hu
  have hquot : HasDerivAt
      (fun x ↦ Real.cosh (Real.sqrt θ / 2 * x) / (Real.sinh (Real.sqrt θ / 2 * x)) ^ 3)
      ((Real.sinh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2) *
          (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 3 -
        Real.cosh (Real.sqrt θ / 2 * ξ) *
          (3 * Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2 *
            (Real.cosh (Real.sqrt θ / 2 * ξ) * (Real.sqrt θ / 2)))) /
        ((Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 3) ^ 2) ξ :=
    hcosh.div (hs.pow 3) (pow_ne_zero 3 hsinh)
  refine (hquot.const_mul (-(θ * Real.sqrt θ / 4))).congr_deriv ?_
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S at hsinh ⊢
  generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C
  have hnum : -(θ * Real.sqrt θ / 4) *
      (S * (Real.sqrt θ / 2) * S ^ 3 - C * (3 * S ^ 2 * (C * (Real.sqrt θ / 2)))) =
      θ * Real.sqrt θ ^ 2 / 8 * S ^ 2 * (3 * C ^ 2 - S ^ 2) := by
    ring
  rw [← mul_div_assoc, hnum, hsq]
  field_simp

/-- The hyperbolic cosecant formula (`eq2:14`) solves the Weierstrass ODE with invariants
$g_2 = \theta^2 / 12$ and $g_3 = -\theta^3 / 216$ on
$\{\xi \in \mathbb{R} \mid \sinh(\frac{\sqrt{\theta}}{2}\xi) \neq 0\}$ when $\theta > 0$. -/
theorem isWeierstrassODE_degenerateWeierstrassCsch {θ : ℝ} (hθ : 0 < θ) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degenerateWeierstrassCsch θ)
      {ξ | Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0} := by
  let w' : ℝ → ℝ := fun ξ ↦
    -(θ * Real.sqrt θ / 4) *
      (Real.cosh (Real.sqrt θ / 2 * ξ) / (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 3)
  let w'' : ℝ → ℝ := fun ξ ↦
    θ ^ 2 / 8 *
      (3 * (Real.cosh (Real.sqrt θ / 2 * ξ)) ^ 2 - (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 2) /
        (Real.sinh (Real.sqrt θ / 2 * ξ)) ^ 4
  have hopen : IsOpen {ξ : ℝ | Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  refine isWeierstrassODE_of_hasDerivAt hopen
    (fun _ hξ ↦ hasDerivAt_degenerateWeierstrassCsch hθ hξ)
    (fun _ hξ ↦ hasDerivAt_deriv_degenerateWeierstrassCsch hθ hξ) ?_ ?_
  · intro ξ hξ
    have hne : Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0 := hξ
    simp only [degenerateWeierstrassCsch_apply]
    have hid : Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2 - Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S at hne hid ⊢
    generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C at hid ⊢
    have hC2 : C ^ 2 = S ^ 2 + 1 := by linear_combination hid
    rw [hC2]
    field_simp
    ring
  · intro ξ hξ
    have hne : Real.sinh (Real.sqrt θ / 2 * ξ) ≠ 0 := hξ
    simp only [degenerateWeierstrassCsch_apply]
    have hid : Real.cosh (Real.sqrt θ / 2 * ξ) ^ 2 - Real.sinh (Real.sqrt θ / 2 * ξ) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    generalize hS : Real.sinh (Real.sqrt θ / 2 * ξ) = S at hne hid ⊢
    generalize hC : Real.cosh (Real.sqrt θ / 2 * ξ) = C at hid ⊢
    have hC2 : C ^ 2 = S ^ 2 + 1 := by linear_combination hid
    have hlhs : (-(θ * Real.sqrt θ / 4) * (C / S ^ 3)) ^ 2 =
        θ ^ 2 * Real.sqrt θ ^ 2 * C ^ 2 / (16 * S ^ 6) := by
      ring
    rw [hlhs, hsq, hC2]
    field_simp
    ring

/-! ### Derivatives and Weierstrass ODE for trigonometric formulas (`eq2:15`, `eq2:16`) -/

/-- First derivative of `degenerateWeierstrassSec θ` away from the zeros of
$\cos\left(\frac{\sqrt{-\theta}}{2}\xi\right)$ when $\theta < 0$. -/
theorem hasDerivAt_degenerateWeierstrassSec {θ ξ : ℝ} (_hθ : θ < 0)
    (hcos : Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    HasDerivAt (degenerateWeierstrassSec θ)
      (-(θ * Real.sqrt (-θ) / 4) *
        (Real.sin (Real.sqrt (-θ) / 2 * ξ) / (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 3)) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt (-θ) / 2 * x) (Real.sqrt (-θ) / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt (-θ) / 2)
  have hc : HasDerivAt (fun x ↦ Real.cos (Real.sqrt (-θ) / 2 * x))
      (-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)) ξ :=
    (Real.hasDerivAt_cos (Real.sqrt (-θ) / 2 * ξ)).comp ξ hu
  have hpow : HasDerivAt (fun x ↦ (Real.cos (Real.sqrt (-θ) / 2 * x)) ^ 2)
      (2 * Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 1 *
        (-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2))) ξ :=
    hc.pow 2
  have hinv : HasDerivAt (fun x ↦ (1 / Real.cos (Real.sqrt (-θ) / 2 * x)) ^ 2)
      (-(2 * Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 1 *
          (-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2))) /
        ((Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2) ^ 2) ξ := by
    have h1 : (fun x ↦ (1 / Real.cos (Real.sqrt (-θ) / 2 * x)) ^ 2) =
        fun x ↦ ((Real.cos (Real.sqrt (-θ) / 2 * x)) ^ 2)⁻¹ := by
      ext x; simp [one_div]
    rw [h1]
    exact hpow.inv (pow_ne_zero 2 hcos)
  rw [degenerateWeierstrassSec_def]
  refine ((hasDerivAt_const ξ (θ / 12)).sub (hinv.const_mul (θ / 4))).congr_deriv ?_
  generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C at hcos ⊢
  field_simp
  ring

/-- `deriv` evaluation for `degenerateWeierstrassSec θ` when $\theta < 0$ and
$\cos\left(\frac{\sqrt{-\theta}}{2}\xi\right) \neq 0$. -/
theorem deriv_degenerateWeierstrassSec {θ ξ : ℝ} (hθ : θ < 0)
    (hcos : Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    deriv (degenerateWeierstrassSec θ) ξ =
      -(θ * Real.sqrt (-θ) / 4) *
        (Real.sin (Real.sqrt (-θ) / 2 * ξ) / (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 3) :=
  (hasDerivAt_degenerateWeierstrassSec hθ hcos).deriv

private lemma hasDerivAt_deriv_degenerateWeierstrassSec {θ ξ : ℝ} (hθ : θ < 0)
    (hcos : Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    HasDerivAt
      (fun x ↦ -(θ * Real.sqrt (-θ) / 4) *
        (Real.sin (Real.sqrt (-θ) / 2 * x) / (Real.cos (Real.sqrt (-θ) / 2 * x)) ^ 3))
      (θ ^ 2 / 8 *
        ((Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2 + 3 * (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2) /
          (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 4) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt (-θ) / 2 * x) (Real.sqrt (-θ) / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt (-θ) / 2)
  have hsin : HasDerivAt (fun x ↦ Real.sin (Real.sqrt (-θ) / 2 * x))
      (Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)) ξ :=
    (Real.hasDerivAt_sin (Real.sqrt (-θ) / 2 * ξ)).comp ξ hu
  have hc : HasDerivAt (fun x ↦ Real.cos (Real.sqrt (-θ) / 2 * x))
      (-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)) ξ :=
    (Real.hasDerivAt_cos (Real.sqrt (-θ) / 2 * ξ)).comp ξ hu
  have hquot : HasDerivAt
      (fun x ↦ Real.sin (Real.sqrt (-θ) / 2 * x) / (Real.cos (Real.sqrt (-θ) / 2 * x)) ^ 3)
      ((Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2) *
          (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 3 -
        Real.sin (Real.sqrt (-θ) / 2 * ξ) *
          (3 * Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2 *
            (-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)))) /
        ((Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 3) ^ 2) ξ :=
    hsin.div (hc.pow 3) (pow_ne_zero 3 hcos)
  refine (hquot.const_mul (-(θ * Real.sqrt (-θ) / 4))).congr_deriv ?_
  have hsq : Real.sqrt (-θ) ^ 2 = -θ := Real.sq_sqrt (neg_pos.mpr hθ).le
  generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C at hcos ⊢
  generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S
  have hnum : -(θ * Real.sqrt (-θ) / 4) *
      (C * (Real.sqrt (-θ) / 2) * C ^ 3 - S * (3 * C ^ 2 * (-S * (Real.sqrt (-θ) / 2)))) =
      -θ * Real.sqrt (-θ) ^ 2 / 8 * C ^ 2 * (C ^ 2 + 3 * S ^ 2) := by
    ring
  rw [← mul_div_assoc, hnum, hsq]
  field_simp

/-- The trigonometric secant formula (`eq2:15`) solves the Weierstrass ODE with invariants
$g_2 = \theta^2 / 12$ and $g_3 = -\theta^3 / 216$ on
$\{\xi \in \mathbb{R} \mid \cos(\frac{\sqrt{-\theta}}{2}\xi) \neq 0\}$ when $\theta < 0$. -/
theorem isWeierstrassODE_degenerateWeierstrassSec {θ : ℝ} (hθ : θ < 0) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degenerateWeierstrassSec θ)
      {ξ | Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0} := by
  let w' : ℝ → ℝ := fun ξ ↦
    -(θ * Real.sqrt (-θ) / 4) *
      (Real.sin (Real.sqrt (-θ) / 2 * ξ) / (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 3)
  let w'' : ℝ → ℝ := fun ξ ↦
    θ ^ 2 / 8 *
      ((Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2 + 3 * (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2) /
        (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 4
  have hopen : IsOpen {ξ : ℝ | Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsq : Real.sqrt (-θ) ^ 2 = -θ := Real.sq_sqrt (neg_pos.mpr hθ).le
  refine isWeierstrassODE_of_hasDerivAt hopen
    (fun _ hξ ↦ hasDerivAt_degenerateWeierstrassSec hθ hξ)
    (fun _ hξ ↦ hasDerivAt_deriv_degenerateWeierstrassSec hθ hξ) ?_ ?_
  · intro ξ hξ
    have hne : Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0 := hξ
    simp only [degenerateWeierstrassSec_apply]
    have hid : Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2 + Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C at hne hid ⊢
    generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S at hid ⊢
    have hS2 : S ^ 2 = 1 - C ^ 2 := by linear_combination hid
    rw [hS2]
    field_simp
    ring
  · intro ξ hξ
    have hne : Real.cos (Real.sqrt (-θ) / 2 * ξ) ≠ 0 := hξ
    simp only [degenerateWeierstrassSec_apply]
    have hid : Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2 + Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C at hne hid ⊢
    generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S at hid ⊢
    have hS2 : S ^ 2 = 1 - C ^ 2 := by linear_combination hid
    have hlhs : (-(θ * Real.sqrt (-θ) / 4) * (S / C ^ 3)) ^ 2 =
        θ ^ 2 * Real.sqrt (-θ) ^ 2 * S ^ 2 / (16 * C ^ 6) := by
      ring
    rw [hlhs, hsq, hS2]
    field_simp
    ring

/-- First derivative of `degenerateWeierstrassCsc θ` away from the zeros of
$\sin\left(\frac{\sqrt{-\theta}}{2}\xi\right)$ when $\theta < 0$. -/
theorem hasDerivAt_degenerateWeierstrassCsc {θ ξ : ℝ} (_hθ : θ < 0)
    (hsin : Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    HasDerivAt (degenerateWeierstrassCsc θ)
      (θ * Real.sqrt (-θ) / 4 *
        (Real.cos (Real.sqrt (-θ) / 2 * ξ) / (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 3)) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt (-θ) / 2 * x) (Real.sqrt (-θ) / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt (-θ) / 2)
  have hs : HasDerivAt (fun x ↦ Real.sin (Real.sqrt (-θ) / 2 * x))
      (Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)) ξ :=
    (Real.hasDerivAt_sin (Real.sqrt (-θ) / 2 * ξ)).comp ξ hu
  have hpow : HasDerivAt (fun x ↦ (Real.sin (Real.sqrt (-θ) / 2 * x)) ^ 2)
      (2 * Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 1 *
        (Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2))) ξ :=
    hs.pow 2
  have hinv : HasDerivAt (fun x ↦ (1 / Real.sin (Real.sqrt (-θ) / 2 * x)) ^ 2)
      (-(2 * Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 1 *
          (Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2))) /
        ((Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2) ^ 2) ξ := by
    have h1 : (fun x ↦ (1 / Real.sin (Real.sqrt (-θ) / 2 * x)) ^ 2) =
        fun x ↦ ((Real.sin (Real.sqrt (-θ) / 2 * x)) ^ 2)⁻¹ := by
      ext x; simp [one_div]
    rw [h1]
    exact hpow.inv (pow_ne_zero 2 hsin)
  rw [degenerateWeierstrassCsc_def]
  refine ((hasDerivAt_const ξ (θ / 12)).sub (hinv.const_mul (θ / 4))).congr_deriv ?_
  generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S at hsin ⊢
  field_simp
  ring

/-- `deriv` evaluation for `degenerateWeierstrassCsc θ` when $\theta < 0$ and
$\sin\left(\frac{\sqrt{-\theta}}{2}\xi\right) \neq 0$. -/
theorem deriv_degenerateWeierstrassCsc {θ ξ : ℝ} (hθ : θ < 0)
    (hsin : Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    deriv (degenerateWeierstrassCsc θ) ξ =
      θ * Real.sqrt (-θ) / 4 *
        (Real.cos (Real.sqrt (-θ) / 2 * ξ) / (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 3) :=
  (hasDerivAt_degenerateWeierstrassCsc hθ hsin).deriv

private lemma hasDerivAt_deriv_degenerateWeierstrassCsc {θ ξ : ℝ} (hθ : θ < 0)
    (hsin : Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0) :
    HasDerivAt
      (fun x ↦ θ * Real.sqrt (-θ) / 4 *
        (Real.cos (Real.sqrt (-θ) / 2 * x) / (Real.sin (Real.sqrt (-θ) / 2 * x)) ^ 3))
      (θ ^ 2 / 8 *
        ((Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2 + 3 * (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2) /
          (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 4) ξ := by
  have hu : HasDerivAt (fun x ↦ Real.sqrt (-θ) / 2 * x) (Real.sqrt (-θ) / 2) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (Real.sqrt (-θ) / 2)
  have hcos : HasDerivAt (fun x ↦ Real.cos (Real.sqrt (-θ) / 2 * x))
      (-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)) ξ :=
    (Real.hasDerivAt_cos (Real.sqrt (-θ) / 2 * ξ)).comp ξ hu
  have hs : HasDerivAt (fun x ↦ Real.sin (Real.sqrt (-θ) / 2 * x))
      (Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)) ξ :=
    (Real.hasDerivAt_sin (Real.sqrt (-θ) / 2 * ξ)).comp ξ hu
  have hquot : HasDerivAt
      (fun x ↦ Real.cos (Real.sqrt (-θ) / 2 * x) / (Real.sin (Real.sqrt (-θ) / 2 * x)) ^ 3)
      ((-Real.sin (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2) *
          (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 3 -
        Real.cos (Real.sqrt (-θ) / 2 * ξ) *
          (3 * Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2 *
            (Real.cos (Real.sqrt (-θ) / 2 * ξ) * (Real.sqrt (-θ) / 2)))) /
        ((Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 3) ^ 2) ξ :=
    hcos.div (hs.pow 3) (pow_ne_zero 3 hsin)
  refine (hquot.const_mul (θ * Real.sqrt (-θ) / 4)).congr_deriv ?_
  have hsq : Real.sqrt (-θ) ^ 2 = -θ := Real.sq_sqrt (neg_pos.mpr hθ).le
  generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S at hsin ⊢
  generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C
  have hnum : θ * Real.sqrt (-θ) / 4 *
      (-S * (Real.sqrt (-θ) / 2) * S ^ 3 - C * (3 * S ^ 2 * (C * (Real.sqrt (-θ) / 2)))) =
      -θ * Real.sqrt (-θ) ^ 2 / 8 * S ^ 2 * (S ^ 2 + 3 * C ^ 2) := by
    ring
  rw [← mul_div_assoc, hnum, hsq]
  field_simp

/-- The trigonometric cosecant formula (`eq2:16`) solves the Weierstrass ODE with invariants
$g_2 = \theta^2 / 12$ and $g_3 = -\theta^3 / 216$ on
$\{\xi \in \mathbb{R} \mid \sin(\frac{\sqrt{-\theta}}{2}\xi) \neq 0\}$ when $\theta < 0$. -/
theorem isWeierstrassODE_degenerateWeierstrassCsc {θ : ℝ} (hθ : θ < 0) :
    IsWeierstrassODE (θ ^ 2 / 12) (-θ ^ 3 / 216) (degenerateWeierstrassCsc θ)
      {ξ | Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0} := by
  let w' : ℝ → ℝ := fun ξ ↦
    θ * Real.sqrt (-θ) / 4 *
      (Real.cos (Real.sqrt (-θ) / 2 * ξ) / (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 3)
  let w'' : ℝ → ℝ := fun ξ ↦
    θ ^ 2 / 8 *
      ((Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 2 + 3 * (Real.cos (Real.sqrt (-θ) / 2 * ξ)) ^ 2) /
        (Real.sin (Real.sqrt (-θ) / 2 * ξ)) ^ 4
  have hopen : IsOpen {ξ : ℝ | Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hsq : Real.sqrt (-θ) ^ 2 = -θ := Real.sq_sqrt (neg_pos.mpr hθ).le
  refine isWeierstrassODE_of_hasDerivAt hopen
    (fun _ hξ ↦ hasDerivAt_degenerateWeierstrassCsc hθ hξ)
    (fun _ hξ ↦ hasDerivAt_deriv_degenerateWeierstrassCsc hθ hξ) ?_ ?_
  · intro ξ hξ
    have hne : Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0 := hξ
    simp only [degenerateWeierstrassCsc_apply]
    have hid : Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2 + Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S at hne hid ⊢
    generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C at hid ⊢
    have hC2 : C ^ 2 = 1 - S ^ 2 := by linear_combination hid
    rw [hC2]
    field_simp
    ring
  · intro ξ hξ
    have hne : Real.sin (Real.sqrt (-θ) / 2 * ξ) ≠ 0 := hξ
    simp only [degenerateWeierstrassCsc_apply]
    have hid : Real.sin (Real.sqrt (-θ) / 2 * ξ) ^ 2 + Real.cos (Real.sqrt (-θ) / 2 * ξ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    generalize hS : Real.sin (Real.sqrt (-θ) / 2 * ξ) = S at hne hid ⊢
    generalize hC : Real.cos (Real.sqrt (-θ) / 2 * ξ) = C at hid ⊢
    have hC2 : C ^ 2 = 1 - S ^ 2 := by linear_combination hid
    have hlhs : (θ * Real.sqrt (-θ) / 4 * (C / S ^ 3)) ^ 2 =
        θ ^ 2 * Real.sqrt (-θ) ^ 2 * C ^ 2 / (16 * S ^ 6) := by
      ring
    rw [hlhs, hsq, hC2]
    field_simp
    ring

/-! ### Specialization at $\theta = -p q$ (`eq2:12`) -/

/-- Matching the Weierstrass invariant $g_2 = p^2 q^2 / 12$ (`eq2:12`) with $\theta^2 / 12$ at
$\theta = -p q$. -/
theorem weierstrassG2_eq_degenerate (p q : ℝ) :
    weierstrassG2 p q = (-p * q) ^ 2 / 12 := by
  simp only [weierstrassG2_apply]
  ring

/-- Matching the Weierstrass invariant $g_3 = p^3 q^3 / 216$ (`eq2:12`) with $-\theta^3 / 216$ at
$\theta = -p q$. -/
theorem weierstrassG3_eq_degenerate (p q : ℝ) :
    weierstrassG3 p q = -((-p * q) ^ 3 / 216) := by
  simp only [weierstrassG3_apply]
  ring

/-- When $p q < 0$, `degenerateWeierstrassSech (-p * q)` solves the Weierstrass ODE with
invariants `weierstrassG2 p q` and `weierstrassG3 p q` on all of $\mathbb{R}$. -/
theorem isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSech {p q : ℝ} (hpq : p * q < 0) :
    IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q)
      (degenerateWeierstrassSech (-p * q)) Set.univ := by
  have hθ : 0 < -p * q := by linarith
  rw [weierstrassG2_eq_degenerate, weierstrassG3_eq_degenerate, ← neg_div]
  exact isWeierstrassODE_degenerateWeierstrassSech hθ

/-- When $p q < 0$, `degenerateWeierstrassCsch (-p * q)` solves the Weierstrass ODE with
invariants `weierstrassG2 p q` and `weierstrassG3 p q` away from the zeros of
$\sinh\left(\frac{\sqrt{-p q}}{2}\xi\right)$. -/
theorem isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsch {p q : ℝ} (hpq : p * q < 0) :
    IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q)
      (degenerateWeierstrassCsch (-p * q))
      {ξ | Real.sinh (Real.sqrt (-p * q) / 2 * ξ) ≠ 0} := by
  have hθ : 0 < -p * q := by linarith
  rw [weierstrassG2_eq_degenerate, weierstrassG3_eq_degenerate, ← neg_div]
  exact isWeierstrassODE_degenerateWeierstrassCsch hθ

/-- When $p q > 0$, `degenerateWeierstrassSec (-p * q)` solves the Weierstrass ODE with
invariants `weierstrassG2 p q` and `weierstrassG3 p q` away from the zeros of
$\cos\left(\frac{\sqrt{p q}}{2}\xi\right)$. -/
theorem isWeierstrassODE_weierstrassPQ_degenerateWeierstrassSec {p q : ℝ} (hpq : 0 < p * q) :
    IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q)
      (degenerateWeierstrassSec (-p * q))
      {ξ | Real.cos (Real.sqrt (p * q) / 2 * ξ) ≠ 0} := by
  have hθ : -p * q < 0 := by linarith
  have hneg : -(-p * q) = p * q := by ring
  rw [weierstrassG2_eq_degenerate, weierstrassG3_eq_degenerate, ← neg_div, ← hneg]
  exact isWeierstrassODE_degenerateWeierstrassSec hθ

/-- When $p q > 0$, `degenerateWeierstrassCsc (-p * q)` solves the Weierstrass ODE with
invariants `weierstrassG2 p q` and `weierstrassG3 p q` away from the zeros of
$\sin\left(\frac{\sqrt{p q}}{2}\xi\right)$. -/
theorem isWeierstrassODE_weierstrassPQ_degenerateWeierstrassCsc {p q : ℝ} (hpq : 0 < p * q) :
    IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q)
      (degenerateWeierstrassCsc (-p * q))
      {ξ | Real.sin (Real.sqrt (p * q) / 2 * ξ) ≠ 0} := by
  have hθ : -p * q < 0 := by linarith
  have hneg : -(-p * q) = p * q := by ring
  rw [weierstrassG2_eq_degenerate, weierstrassG3_eq_degenerate, ← neg_div, ← hneg]
  exact isWeierstrassODE_degenerateWeierstrassCsc hθ

/-! ### Truncated projective Riccati expansion ansatz (`eq2:20`, `eq3:3`) -/

/-- General truncated projective Riccati traveling-wave ansatz (`eq2:20`):
$u(\xi) = a_0 + \sum_{i=1}^n F^{i-1}(\xi)\bigl(a_i F(\xi) + b_i G(\xi)\bigr)$. -/
@[nolint defsWithUnderscore]
def riccatiAnsatz (a₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) (F G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  a₀ + ∑ i ∈ Finset.Icc 1 n, (F ξ) ^ (i - 1) * (a i * F ξ + b i * G ξ)

/-- Definitional equation for `riccatiAnsatz`. -/
lemma riccatiAnsatz_def (a₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) (F G : ℝ → ℝ) :
    riccatiAnsatz a₀ a b n F G =
      fun ξ ↦ a₀ + ∑ i ∈ Finset.Icc 1 n, (F ξ) ^ (i - 1) * (a i * F ξ + b i * G ξ) := by
  unfold riccatiAnsatz; rfl

/-- Evaluation lemma for `riccatiAnsatz`. -/
@[simp] lemma riccatiAnsatz_apply (a₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) (F G : ℝ → ℝ) (ξ : ℝ) :
    riccatiAnsatz a₀ a b n F G ξ =
      a₀ + ∑ i ∈ Finset.Icc 1 n, (F ξ) ^ (i - 1) * (a i * F ξ + b i * G ξ) := by
  unfold riccatiAnsatz; rfl

/-- At $n = 0$, the truncated ansatz reduces to the constant term $a_0$. -/
theorem riccatiAnsatz_zero (a₀ : ℝ) (a b : ℕ → ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    riccatiAnsatz a₀ a b 0 F G ξ = a₀ := by
  simp [riccatiAnsatz_apply]

/-- Step-by-step recurrence for the truncated projective Riccati ansatz (`eq2:20`). -/
theorem riccatiAnsatz_succ (a₀ : ℝ) (a b : ℕ → ℝ) (n : ℕ) (F G : ℝ → ℝ) (ξ : ℝ) :
    riccatiAnsatz a₀ a b (n + 1) F G ξ =
      riccatiAnsatz a₀ a b n F G ξ + (F ξ) ^ n * (a (n + 1) * F ξ + b (n + 1) * G ξ) := by
  simp only [riccatiAnsatz_apply, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
  simp only [Nat.add_sub_cancel]
  ring

/-- Second-order ($n = 2$) truncated projective Riccati expansion ansatz (`eq3:3`) for the KdV
equation:
$u(\xi) = a_0 + a_1 F(\xi) + b_1 G(\xi) + a_2 F^2(\xi) + b_2 F(\xi) G(\xi)$. -/
@[nolint defsWithUnderscore]
def riccatiAnsatz2 (a₀ a₁ b₁ a₂ b₂ : ℝ) (F G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * (F ξ) ^ 2 + b₂ * F ξ * G ξ

/-- Definitional equation for `riccatiAnsatz2`. -/
lemma riccatiAnsatz2_def (a₀ a₁ b₁ a₂ b₂ : ℝ) (F G : ℝ → ℝ) :
    riccatiAnsatz2 a₀ a₁ b₁ a₂ b₂ F G =
      fun ξ ↦ a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * (F ξ) ^ 2 + b₂ * F ξ * G ξ := by
  unfold riccatiAnsatz2; rfl

/-- Evaluation lemma for `riccatiAnsatz2`. -/
@[simp] lemma riccatiAnsatz2_apply (a₀ a₁ b₁ a₂ b₂ : ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    riccatiAnsatz2 a₀ a₁ b₁ a₂ b₂ F G ξ =
      a₀ + a₁ * F ξ + b₁ * G ξ + a₂ * (F ξ) ^ 2 + b₂ * F ξ * G ξ := by
  unfold riccatiAnsatz2; rfl

/-- The KdV ansatz (`eq3:3`) agrees with the general truncated ansatz (`eq2:20`) at $n = 2$. -/
theorem riccatiAnsatz2_eq_riccatiAnsatz (a₀ : ℝ) (a b : ℕ → ℝ) (F G : ℝ → ℝ) (ξ : ℝ) :
    riccatiAnsatz2 a₀ (a 1) (b 1) (a 2) (b 2) F G ξ = riccatiAnsatz a₀ a b 2 F G ξ := by
  rw [riccatiAnsatz_succ, riccatiAnsatz_succ, riccatiAnsatz_zero, riccatiAnsatz2_apply]
  ring

/-- Explicit coefficient-sequence realization of `riccatiAnsatz2` as `riccatiAnsatz` at $n = 2$. -/
theorem riccatiAnsatz2_eq_riccatiAnsatz_of_coeffs (a₀ a₁ b₁ a₂ b₂ : ℝ)
    (F G : ℝ → ℝ) (ξ : ℝ) :
    riccatiAnsatz2 a₀ a₁ b₁ a₂ b₂ F G ξ =
      riccatiAnsatz a₀ (fun i ↦ if i = 1 then a₁ else a₂)
        (fun i ↦ if i = 1 then b₁ else b₂) 2 F G ξ := by
  simpa using riccatiAnsatz2_eq_riccatiAnsatz a₀
    (fun i ↦ if i = 1 then a₁ else a₂) (fun i ↦ if i = 1 then b₁ else b₂) F G ξ

end Papers.arxiv_2205_05766
