module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Integral Inequality and Isoperimetric Defect Bound for Centrally-Symmetric Billiards

This module formalizes Section 4 of Misha Bialy's paper *Effective rigidity away from the boundary
for centrally-symmetric billiards* (`arXiv:2209.12743`), establishing the sharp integral inequality
that bounds the phase-space integral $I$ (and its reduced kernel $U$) from below by the
isoperimetric defect $P^2 - 4\pi A$ of a centrally-symmetric billiard curve admitting an invariant
curve of $4$-periodic orbits.

The proof proceeds in three analytic stages on a $C^2$ profile $d : \mathbb{R} \to (0, \pi/2)$
satisfying the quarter-turn reflection law $d(\psi + \pi/2) = \pi/2 - d(\psi)$:
1. **Symmetrization** under $\psi \mapsto \psi + \pi/2$, pairing $U(\psi)$ with $U(\psi + \pi/2)$.
2. **Integration by parts** on $[0, \pi]$ using $\pi$-periodicity to eliminate linear terms in
   $d''$ and obtain the quadratic-quartic form $X_1 + X_2 + X_3$.
3. **Wirtinger's inequality** applied on $[0, \pi]$ to the $\pi$-periodic zero-mean function
   $Y(\psi) = d'(\psi)\sqrt{f(d(\psi))}$, combined with positivity of the two algebraic brackets
   $\sin(2d) + 3f(d) \ge 3\pi/2$ and $f_2(d) + f''(d)/3 - f'(d)^2 / (4f(d)) > 0$, followed by the
   Cauchy--Schwarz inequality for the support function $h(\psi) = R\sin(d(\psi))$.

## Main declarations

- `Papers.arxiv_2209_12743.weightFactor`,
  `Papers.arxiv_2209_12743.integral_sin_sq_Icc`: the inner $\delta$-integral
  $\int_d^{\pi - d} \sin^2\delta\,d\delta = \pi/2 - d + \tfrac{1}{2}\sin(2d)$.
- `Papers.arxiv_2209_12743.integrandU`,
  `Papers.arxiv_2209_12743.symWeightF`,
  `Papers.arxiv_2209_12743.symWeightF2`,
  `Papers.arxiv_2209_12743.symWeightF3`,
  `Papers.arxiv_2209_12743.symWeightFDeriv`,
  `Papers.arxiv_2209_12743.symWeightFSecondDeriv`,
  `Papers.arxiv_2209_12743.bracketOne`,
  `Papers.arxiv_2209_12743.bracketTwo`: the integrand $U$, symmetrized weights, and
  algebraic brackets.
- `Papers.arxiv_2209_12743.symWeightF_mem_Ico`,
  `Papers.arxiv_2209_12743.bracketOne_ge_three_pi_div_two`,
  `Papers.arxiv_2209_12743.bracketTwo_eq`,
  `Papers.arxiv_2209_12743.brackets_pos`: sharp bounds and positivity of both brackets.
- `Papers.arxiv_2209_12743.two_mul_integral_U_eq_integral_X`: Steps 1 and 2 combining
  quarter-turn symmetrization and periodic integration by parts.
- `Papers.arxiv_2209_12743.two_mul_integral_U_ge_three_pi_div_two_mul_integral_deriv_sq`,
  `Papers.arxiv_2209_12743.integral_U_ge_three_pi_div_four_mul_integral_cos_mul_deriv_sq`:
  Step 3 Wirtinger lower bounds.
- `Papers.arxiv_2209_12743.integral_U_ge_isoperimetric_defect`,
  `Papers.arxiv_2209_12743.integral_I_eq_two_mul_R_sq_mul_integral_U`,
  `Papers.arxiv_2209_12743.integral_I_ge_three_eighths_isoperimetric_defect`: main lower
  bounds on $\int_0^\pi U$ and $I$ in terms of $P^2 - 4\pi A$.
- `Papers.arxiv_2209_12743.circleProfile`,
  `Papers.arxiv_2209_12743.ellipseProfile`: concrete circular and non-circular elliptic
  profiles satisfying all hypotheses, with equality verified on the circle.

## Source correspondence

- Equations `\label{eq-integral-delta}`, `\label{krokodil1}`:
  `Papers.arxiv_2209_12743.integral_sin_sq_Icc`,
  `Papers.arxiv_2209_12743.integral_I_eq_two_mul_R_sq_mul_integral_U`.
- Equation `\label{eq:UX}`: `Papers.arxiv_2209_12743.two_mul_integral_U_eq_integral_X`.
- Lemma `\label{lm:brackets}` and Equation `\label{eq:f}`:
  `Papers.arxiv_2209_12743.bracketOne_ge_three_pi_div_two`,
  `Papers.arxiv_2209_12743.bracketTwo_eq`,
  `Papers.arxiv_2209_12743.brackets_pos`.
- Equation `\label{eq:Uh}`:
  `Papers.arxiv_2209_12743.two_mul_integral_U_ge_three_pi_div_two_mul_integral_deriv_sq`,
  `Papers.arxiv_2209_12743.integral_U_ge_three_pi_div_four_mul_integral_cos_mul_deriv_sq`.
- Theorem `\label{thm:U-below}`:
  `Papers.arxiv_2209_12743.integral_U_ge_isoperimetric_defect`.
- Theorem `\label{thm:I-below}`:
  `Papers.arxiv_2209_12743.integral_I_ge_three_eighths_isoperimetric_defect`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Real

namespace Papers.arxiv_2209_12743

/-! ### Section 4 definitions and algebraic API -/

/-- The angular weight factor $\pi/2 - d + \frac{1}{2}\sin(2d)$ arising from integrating
$\sin^2\delta$ over $[d, \pi - d]$. -/
noncomputable def weightFactor (d : ℝ) : ℝ :=
  Real.pi / 2 - d + (1 / 2 : ℝ) * Real.sin (2 * d)

theorem weightFactor_def :
    weightFactor = fun d ↦ Real.pi / 2 - d + (1 / 2 : ℝ) * Real.sin (2 * d) :=
  rfl

@[simp, grind =]
theorem weightFactor_apply (d : ℝ) :
    weightFactor d = Real.pi / 2 - d + (1 / 2 : ℝ) * Real.sin (2 * d) :=
  rfl

/-- Evaluation of the inner $\delta$-integral $\int_d^{\pi - d} \sin^2\delta\,d\delta$. -/
theorem integral_sin_sq_Icc (d : ℝ) :
    ∫ δ in d..(Real.pi - d), Real.sin δ ^ 2 = weightFactor d := by
  let F : ℝ → ℝ := fun δ ↦ δ / 2 - Real.sin (2 * δ) / 4
  have hderiv : ∀ δ ∈ uIcc d (Real.pi - d), HasDerivAt F (Real.sin δ ^ 2) δ := by
    intro δ _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) δ := by
      simpa using (hasDerivAt_id' δ).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * δ) / 2) δ := by
      have hc : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 δ := by
        simpa using (hasDerivAt_id' δ).const_mul (2 : ℝ)
      have hs : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * δ) * 2) δ :=
        (Real.hasDerivAt_sin (2 * δ)).comp δ hc
      convert hs.div_const (4 : ℝ) using 1
      ring
    convert h1.sub h2 using 1
    rw [Real.cos_two_mul]
    linear_combination (1 : ℝ) * Real.sin_sq_add_cos_sq δ
  have hint : IntervalIntegrable (fun δ ↦ Real.sin δ ^ 2) volume d (Real.pi - d) :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, weightFactor_apply]
  have hsin : Real.sin (2 * (Real.pi - d)) = -Real.sin (2 * d) := by
    have heq : 2 * (Real.pi - d) = 2 * Real.pi - 2 * d := by ring
    rw [heq, Real.sin_two_pi_sub]
  rw [hsin]
  ring

/-- The reduced integrand $U(d, d', d'')$ obtained after expressing $h(\psi) = R\sin(d(\psi))$
and integrating out $\delta \in [d(\psi), \pi - d(\psi)]$. -/
noncomputable def integrandU (d d' d'' : ℝ) : ℝ :=
  (Real.sin d - Real.sin d * d' ^ 2 + Real.cos d * d'') *
    (-Real.sin d * d' ^ 2 + Real.cos d * d'') * weightFactor d

theorem integrandU_def :
    integrandU = fun d d' d'' ↦
      (Real.sin d - Real.sin d * d' ^ 2 + Real.cos d * d'') *
        (-Real.sin d * d' ^ 2 + Real.cos d * d'') * weightFactor d :=
  rfl

@[simp, grind =]
theorem integrandU_apply (d d' d'' : ℝ) :
    integrandU d d' d'' =
      (Real.sin d - Real.sin d * d' ^ 2 + Real.cos d * d'') *
        (-Real.sin d * d' ^ 2 + Real.cos d * d'') * weightFactor d :=
  rfl

/-- The primary symmetrized weight $f(d) = \frac{\pi}{4} + (\frac{\pi}{4} - d)\cos(2d) +
\frac{1}{2}\sin(2d)$ multiplying $(d'')^2$ in $X_1$. -/
noncomputable def symWeightF (d : ℝ) : ℝ :=
  Real.pi / 4 + (Real.pi / 4 - d) * Real.cos (2 * d) + (1 / 2 : ℝ) * Real.sin (2 * d)

theorem symWeightF_def :
    symWeightF = fun d ↦
      Real.pi / 4 + (Real.pi / 4 - d) * Real.cos (2 * d) + (1 / 2 : ℝ) * Real.sin (2 * d) :=
  rfl

@[simp, grind =]
theorem symWeightF_apply (d : ℝ) :
    symWeightF d =
      Real.pi / 4 + (Real.pi / 4 - d) * Real.cos (2 * d) + (1 / 2 : ℝ) * Real.sin (2 * d) :=
  rfl

/-- The quartic-derivative symmetrized weight
$f_2(d) = \frac{\pi}{4} - \frac{1}{3}(d - \frac{\pi}{4})\cos(2d) - \frac{1}{6}\sin(2d)$
multiplying $(d')^4$ in $X_2$. -/
noncomputable def symWeightF2 (d : ℝ) : ℝ :=
  Real.pi / 4 - (1 / 3 : ℝ) * (d - Real.pi / 4) * Real.cos (2 * d) -
    (1 / 6 : ℝ) * Real.sin (2 * d)

theorem symWeightF2_def :
    symWeightF2 = fun d ↦
      Real.pi / 4 - (1 / 3 : ℝ) * (d - Real.pi / 4) * Real.cos (2 * d) -
        (1 / 6 : ℝ) * Real.sin (2 * d) :=
  rfl

@[simp, grind =]
theorem symWeightF2_apply (d : ℝ) :
    symWeightF2 d =
      Real.pi / 4 - (1 / 3 : ℝ) * (d - Real.pi / 4) * Real.cos (2 * d) -
        (1 / 6 : ℝ) * Real.sin (2 * d) :=
  rfl

/-- The quadratic-derivative symmetrized weight
$f_3(d) = -\frac{\pi}{4} + (d - \frac{\pi}{4})\cos(2d) + \frac{1}{2}\sin(2d)$
multiplying $(d')^2$ in $X_3$. -/
noncomputable def symWeightF3 (d : ℝ) : ℝ :=
  -Real.pi / 4 + (d - Real.pi / 4) * Real.cos (2 * d) + (1 / 2 : ℝ) * Real.sin (2 * d)

theorem symWeightF3_def :
    symWeightF3 = fun d ↦
      -Real.pi / 4 + (d - Real.pi / 4) * Real.cos (2 * d) + (1 / 2 : ℝ) * Real.sin (2 * d) :=
  rfl

@[simp, grind =]
theorem symWeightF3_apply (d : ℝ) :
    symWeightF3 d =
      -Real.pi / 4 + (d - Real.pi / 4) * Real.cos (2 * d) + (1 / 2 : ℝ) * Real.sin (2 * d) :=
  rfl

/-- First derivative $f'(d) = -2(\frac{\pi}{4} - d)\sin(2d)$ of `symWeightF`. -/
noncomputable def symWeightFDeriv (d : ℝ) : ℝ :=
  -2 * (Real.pi / 4 - d) * Real.sin (2 * d)

theorem symWeightFDeriv_def :
    symWeightFDeriv = fun d ↦ -2 * (Real.pi / 4 - d) * Real.sin (2 * d) :=
  rfl

@[simp, grind =]
theorem symWeightFDeriv_apply (d : ℝ) :
    symWeightFDeriv d = -2 * (Real.pi / 4 - d) * Real.sin (2 * d) :=
  rfl

/-- Second derivative $f''(d) = -4(\frac{\pi}{4} - d)\cos(2d) + 2\sin(2d)$ of `symWeightF`. -/
noncomputable def symWeightFSecondDeriv (d : ℝ) : ℝ :=
  -4 * (Real.pi / 4 - d) * Real.cos (2 * d) + 2 * Real.sin (2 * d)

theorem symWeightFSecondDeriv_def :
    symWeightFSecondDeriv = fun d ↦
      -4 * (Real.pi / 4 - d) * Real.cos (2 * d) + 2 * Real.sin (2 * d) :=
  rfl

@[simp, grind =]
theorem symWeightFSecondDeriv_apply (d : ℝ) :
    symWeightFSecondDeriv d =
      -4 * (Real.pi / 4 - d) * Real.cos (2 * d) + 2 * Real.sin (2 * d) :=
  rfl

/-- First bracket $\sin(2d) + 3 f(d)$ multiplying $(d')^2$ after Wirtinger's inequality. -/
noncomputable def bracketOne (d : ℝ) : ℝ :=
  Real.sin (2 * d) + 3 * symWeightF d

theorem bracketOne_def :
    bracketOne = fun d ↦ Real.sin (2 * d) + 3 * symWeightF d :=
  rfl

@[simp, grind =]
theorem bracketOne_apply (d : ℝ) :
    bracketOne d = Real.sin (2 * d) + 3 * symWeightF d :=
  rfl

/-- Second bracket $f_2(d) + \frac{f''(d)}{3} - \frac{f'(d)^2}{4 f(d)}$ multiplying $(d')^4$
after Wirtinger's inequality. -/
noncomputable def bracketTwo (d : ℝ) : ℝ :=
  symWeightF2 d + symWeightFSecondDeriv d / 3 - symWeightFDeriv d ^ 2 / (4 * symWeightF d)

theorem bracketTwo_def :
    bracketTwo = fun d ↦
      symWeightF2 d + symWeightFSecondDeriv d / 3 - symWeightFDeriv d ^ 2 / (4 * symWeightF d) :=
  rfl

@[simp, grind =]
theorem bracketTwo_apply (d : ℝ) :
    bracketTwo d =
      symWeightF2 d + symWeightFSecondDeriv d / 3 - symWeightFDeriv d ^ 2 / (4 * symWeightF d) :=
  rfl

/-! ### Derivatives and sharp bracket bounds -/

/-- `symWeightF` has derivative `symWeightFDeriv d` at every `d : ℝ`. -/
theorem hasDerivAt_symWeightF (d : ℝ) :
    HasDerivAt symWeightF (symWeightFDeriv d) d := by
  have h2d : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 d := by
    simpa using (hasDerivAt_id' d).const_mul (2 : ℝ)
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.pi / 4 - x) (-1) d := by
    simpa using (hasDerivAt_id' d).const_sub (Real.pi / 4)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * d) * 2) d :=
    (Real.hasDerivAt_cos (2 * d)).comp d h2d
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * d) * 2) d :=
    (Real.hasDerivAt_sin (2 * d)).comp d h2d
  have hterm2 := hsub.mul hcos
  have hterm3 := hsin.const_mul (1 / 2 : ℝ)
  have hall := ((hasDerivAt_const d (Real.pi / 4)).add hterm2).add hterm3
  rw [symWeightF_def, symWeightFDeriv_apply]
  convert hall using 1
  ring

/-- `symWeightFDeriv` has derivative `symWeightFSecondDeriv d` at every `d : ℝ`. -/
theorem hasDerivAt_symWeightFDeriv (d : ℝ) :
    HasDerivAt symWeightFDeriv (symWeightFSecondDeriv d) d := by
  have h2d : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 d := by
    simpa using (hasDerivAt_id' d).const_mul (2 : ℝ)
  have hlin : HasDerivAt (fun x : ℝ ↦ -2 * (Real.pi / 4 - x)) 2 d := by
    have hsub : HasDerivAt (fun x : ℝ ↦ Real.pi / 4 - x) (-1) d := by
      simpa using (hasDerivAt_id' d).const_sub (Real.pi / 4)
    convert hsub.const_mul (-2 : ℝ) using 1
    ring
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * d) * 2) d :=
    (Real.hasDerivAt_sin (2 * d)).comp d h2d
  rw [symWeightFDeriv_def, symWeightFSecondDeriv_apply]
  convert hlin.mul hsin using 1
  ring

/-- Sharp range of `symWeightF` on `(0, π / 2)`:
`symWeightF d ∈ [1 / 2 + π / 4, π / 2)`. -/
theorem symWeightF_mem_Ico {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    symWeightF d ∈ Ico (1 / 2 + Real.pi / 4) (Real.pi / 2) := by
  have hcont : Continuous symWeightF := by
    rw [symWeightF_def]
    fun_prop
  have hanti : StrictAntiOn symWeightF (Icc 0 (Real.pi / 4)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 4)) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_symWeightF x).deriv, symWeightFDeriv_apply]
    have hpos1 : 0 < Real.pi / 4 - x := sub_pos.mpr hx.2
    have hpos2 : 0 < Real.sin (2 * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    nlinarith
  have hmono : StrictMonoOn symWeightF (Icc (Real.pi / 4) (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (Real.pi / 4) (Real.pi / 2)) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_symWeightF x).deriv, symWeightFDeriv_apply]
    have hneg1 : Real.pi / 4 - x < 0 := sub_neg.mpr hx.1
    have hpos2 : 0 < Real.sin (2 * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])
    nlinarith
  have hf0 : symWeightF 0 = Real.pi / 2 := by
    simp only [symWeightF_apply, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, mul_one]
    ring
  have hfmid : symWeightF (Real.pi / 4) = 1 / 2 + Real.pi / 4 := by
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp only [symWeightF_apply, sub_self, zero_mul, add_zero, h2, Real.sin_pi_div_two, mul_one]
    ring
  have hfend : symWeightF (Real.pi / 2) = Real.pi / 2 := by
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    simp only [symWeightF_apply, h2, Real.cos_pi, Real.sin_pi, mul_zero, add_zero]
    ring
  rcases le_total d (Real.pi / 4) with hle | hge
  · refine ⟨?_, ?_⟩
    · rw [← hfmid]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hanti ⟨hd.1.le, hle⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt).le
    · rw [← hf0]
      exact hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hd.1.le, hle⟩ hd.1
  · refine ⟨?_, ?_⟩
    · rw [← hfmid]
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · exact (hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hge, hd.2.le⟩ hlt).le
    · rw [← hfend]
      exact hmono ⟨hge, hd.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hd.2

/-- `symWeightF d` is strictly positive for `d ∈ (0, π / 2)`. -/
theorem symWeightF_pos {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    0 < symWeightF d := by
  have hmem := symWeightF_mem_Ico hd
  linarith [hmem.1, Real.pi_pos]

private lemma bracketOne_phi_ge (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 4)) :
    3 * Real.pi / 4 ≤ 3 * t * Real.sin (2 * t) + (5 / 2 : ℝ) * Real.cos (2 * t) := by
  let φ : ℝ → ℝ := fun s ↦ 3 * s * Real.sin (2 * s) + (5 / 2 : ℝ) * Real.cos (2 * s)
  let ξ : ℝ → ℝ := fun s ↦ 3 * s * Real.cos (2 * s) - Real.sin (2 * s)
  let ξ' : ℝ → ℝ := fun s ↦ Real.cos (2 * s) - 6 * s * Real.sin (2 * s)
  let ξ'' : ℝ → ℝ := fun s ↦ -8 * Real.sin (2 * s) - 12 * s * Real.cos (2 * s)
  have hderiv_φ : ∀ s, HasDerivAt φ (2 * ξ s) s := by
    intro s
    have h2s : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    have h3s : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 s := by
      simpa using (hasDerivAt_id' s).const_mul (3 : ℝ)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * s) * 2) s :=
      (Real.hasDerivAt_sin (2 * s)).comp s h2s
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * s) * 2) s :=
      (Real.hasDerivAt_cos (2 * s)).comp s h2s
    convert (h3s.mul hsin).add (hcos.const_mul (5 / 2 : ℝ)) using 1
    simp only [ξ]
    ring
  have hderiv_ξ : ∀ s, HasDerivAt ξ (ξ' s) s := by
    intro s
    have h2s : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    have h3s : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 s := by
      simpa using (hasDerivAt_id' s).const_mul (3 : ℝ)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * s) * 2) s :=
      (Real.hasDerivAt_sin (2 * s)).comp s h2s
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * s) * 2) s :=
      (Real.hasDerivAt_cos (2 * s)).comp s h2s
    convert (h3s.mul hcos).sub hsin using 1
    simp only [ξ']
    ring
  have hderiv_ξ' : ∀ s, HasDerivAt ξ' (ξ'' s) s := by
    intro s
    have h2s : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    have h6s : HasDerivAt (fun x : ℝ ↦ 6 * x) 6 s := by
      simpa using (hasDerivAt_id' s).const_mul (6 : ℝ)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * s) * 2) s :=
      (Real.hasDerivAt_sin (2 * s)).comp s h2s
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * s) * 2) s :=
      (Real.hasDerivAt_cos (2 * s)).comp s h2s
    convert hcos.sub (h6s.mul hsin) using 1
    simp only [ξ'']
    ring
  have hconc : ConcaveOn ℝ (Icc 0 (Real.pi / 4)) ξ := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (Real.pi / 4))
      (fun s _ ↦ (hderiv_ξ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv_ξ s).hasDerivWithinAt)
      (fun s _ ↦ (hderiv_ξ' s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    simp only [ξ'']
    have hsin_pos : 0 ≤ Real.sin (2 * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2, Real.pi_pos])
    have hcos_pos : 0 ≤ Real.cos (2 * s) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
    nlinarith [hs.1]
  have hξ0 : ξ 0 = 0 := by simp [ξ]
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hderiv_φ x).continuousAt
  rcases le_total 0 (ξ t) with hξ_nonneg | hξ_nonpos
  · have hmono : MonotoneOn φ (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hφ_cont.continuousOn
        (fun s _ ↦ (hderiv_φ s).differentiableAt.differentiableWithinAt)
      intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv_φ s).deriv]
      have ht_pos : 0 < t := lt_trans hs.1 hs.2
      have hsec := hconc.2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ht
        (show 0 ≤ 1 - s / t by
          rw [sub_nonneg, div_le_one ht_pos]
          exact hs.2.le)
        (div_nonneg hs.1.le ht_pos.le)
        (by ring)
      have hcomb : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ s ht_pos.ne'
      rw [hcomb, hξ0] at hsec
      simp only [smul_eq_mul, mul_zero, zero_add] at hsec
      have hdiv_nonneg : 0 ≤ s / t := div_nonneg hs.1.le ht_pos.le
      have hξs : 0 ≤ ξ s := le_trans (mul_nonneg hdiv_nonneg hξ_nonneg) hsec
      linarith
    have hφ0_le : φ 0 ≤ φ t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    have hφ0 : φ 0 = 5 / 2 := by simp [φ]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    change 3 * Real.pi / 4 ≤ φ t
    linarith
  · rcases eq_or_lt_of_le ht.1 with htz | ht_pos
    · subst htz
      have hφ0 : φ 0 = 5 / 2 := by simp [φ]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      change 3 * Real.pi / 4 ≤ φ 0
      linarith
    · have hanti : AntitoneOn φ (Icc t (Real.pi / 4)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t (Real.pi / 4)) hφ_cont.continuousOn
          (fun s _ ↦ (hderiv_φ s).differentiableAt.differentiableWithinAt)
        intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv_φ s).deriv]
        suffices hξs : ξ s ≤ 0 by linarith
        by_contra hpos
        push Not at hpos
        have hs_pos : 0 < s := lt_trans ht_pos hs.1
        have hsec := hconc.2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hs_pos.le, hs.2.le⟩
          (show 0 ≤ 1 - t / s by
            rw [sub_nonneg, div_le_one hs_pos]
            exact hs.1.le)
          (div_nonneg ht_pos.le hs_pos.le)
          (by ring)
        have hcomb : (1 - t / s) • (0 : ℝ) + (t / s) • s = t := by
          simp only [smul_eq_mul, mul_zero, zero_add]
          exact div_mul_cancel₀ t hs_pos.ne'
        rw [hcomb, hξ0] at hsec
        simp only [smul_eq_mul, mul_zero, zero_add] at hsec
        have hprod_pos : 0 < (t / s) * ξ s := mul_pos (div_pos ht_pos hs_pos) hpos
        linarith
      have hφ_end_le : φ (Real.pi / 4) ≤ φ t := hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
      have hφ_end : φ (Real.pi / 4) = 3 * Real.pi / 4 := by
        have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
        simp only [φ, h2, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, add_zero]
        ring
      change 3 * Real.pi / 4 ≤ φ t
      linarith

/-- Sharp lower bound $\sin(2d) + 3 f(d) \ge \frac{3\pi}{2}$ on $[0, \pi / 2]$
(Equation `\label{eq:f}`). -/
theorem bracketOne_ge_three_pi_div_two {d : ℝ} (hd : d ∈ Icc 0 (Real.pi / 2)) :
    3 * Real.pi / 2 ≤ bracketOne d := by
  let t : ℝ := |Real.pi / 4 - d|
  have ht : t ∈ Icc 0 (Real.pi / 4) := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hd.2], by linarith [hd.1]⟩⟩
  have hphi := bracketOne_phi_ge t ht
  have heq : bracketOne d = 3 * Real.pi / 4 + (3 * t * Real.sin (2 * t) +
      (5 / 2 : ℝ) * Real.cos (2 * t)) := by
    simp only [bracketOne_apply, symWeightF_apply, t]
    rcases le_total d (Real.pi / 4) with hle | hge
    · have habs : |Real.pi / 4 - d| = Real.pi / 4 - d := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [habs]
      have hsin : Real.sin (2 * (Real.pi / 4 - d)) = Real.cos (2 * d) := by
        have harg : 2 * (Real.pi / 4 - d) = Real.pi / 2 - 2 * d := by ring
        rw [harg, Real.sin_pi_div_two_sub]
      have hcos : Real.cos (2 * (Real.pi / 4 - d)) = Real.sin (2 * d) := by
        have harg : 2 * (Real.pi / 4 - d) = Real.pi / 2 - 2 * d := by ring
        rw [harg, Real.cos_pi_div_two_sub]
      rw [hsin, hcos]
      ring
    · have habs : |Real.pi / 4 - d| = d - Real.pi / 4 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hge)]
        ring
      rw [habs]
      have hsin : Real.sin (2 * (d - Real.pi / 4)) = -Real.cos (2 * d) := by
        have harg : 2 * (d - Real.pi / 4) = -(Real.pi / 2 - 2 * d) := by ring
        rw [harg, Real.sin_neg, Real.sin_pi_div_two_sub]
      have hcos : Real.cos (2 * (d - Real.pi / 4)) = Real.sin (2 * d) := by
        have harg : 2 * (d - Real.pi / 4) = -(Real.pi / 2 - 2 * d) := by ring
        rw [harg, Real.cos_neg, Real.cos_pi_div_two_sub]
      rw [hsin, hcos]
      ring
  linarith

/-- `bracketOne d` is strictly positive for `d ∈ (0, π / 2)`. -/
theorem bracketOne_pos {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    0 < bracketOne d := by
  have hge := bracketOne_ge_three_pi_div_two ⟨hd.1.le, hd.2.le⟩
  linarith [Real.pi_pos]

/-- Algebraic identity reducing `bracketTwo d` to a difference of squares over `symWeightF d`. -/
theorem bracketTwo_eq {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    bracketTwo d = ((Real.pi / 4 + (1 / 2 : ℝ) * Real.sin (2 * d)) ^ 2 - (d - Real.pi / 4) ^ 2) /
      symWeightF d := by
  have hf_ne : symWeightF d ≠ 0 := (symWeightF_pos hd).ne'
  rw [bracketTwo_apply]
  apply (eq_div_iff hf_ne).mpr
  have hsub :
      (symWeightF2 d + symWeightFSecondDeriv d / 3 - symWeightFDeriv d ^ 2 / (4 * symWeightF d)) *
        symWeightF d =
      (symWeightF2 d + symWeightFSecondDeriv d / 3) * symWeightF d -
        symWeightFDeriv d ^ 2 / 4 := by
    field_simp
  rw [hsub]
  simp only [symWeightF2_apply, symWeightFSecondDeriv_apply, symWeightFDeriv_apply,
    symWeightF_apply]
  have hpyth : Real.cos (2 * d) ^ 2 + Real.sin (2 * d) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * d)
  linear_combination -((d - Real.pi / 4) ^ 2) * hpyth

/-- `bracketTwo d` is strictly positive for `d ∈ (0, π / 2)`. -/
theorem bracketTwo_pos {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    0 < bracketTwo d := by
  rw [bracketTwo_eq hd]
  apply div_pos
  · have hsin_nonneg : 0 ≤ Real.sin (2 * d) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hd.1]) (by linarith [hd.2])
    have habs : |d - Real.pi / 4| < Real.pi / 4 :=
      abs_lt.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hlt : |d - Real.pi / 4| < |Real.pi / 4 + (1 / 2 : ℝ) * Real.sin (2 * d)| := by
      have hpos : 0 < Real.pi / 4 + (1 / 2 : ℝ) * Real.sin (2 * d) := by
        linarith [Real.pi_pos, hsin_nonneg]
      rw [abs_of_pos hpos]
      linarith
    have hsq : (d - Real.pi / 4) ^ 2 < (Real.pi / 4 + (1 / 2 : ℝ) * Real.sin (2 * d)) ^ 2 :=
      sq_lt_sq.mpr hlt
    linarith
  · exact symWeightF_pos hd

/-- Both algebraic brackets in Step 3 are strictly positive on `(0, π / 2)`
(Lemma `\label{lm:brackets}`). -/
theorem brackets_pos {d : ℝ} (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    0 < bracketOne d ∧ 0 < bracketTwo d :=
  ⟨bracketOne_pos hd, bracketTwo_pos hd⟩

/-! ### Steps 1 and 2: Quarter-turn symmetrization and integration by parts -/

private lemma periodic_pi_of_quarter_turn {d : ℝ → ℝ}
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ) :
    Function.Periodic d Real.pi := fun ψ ↦ by
  have h1 := hqt (ψ + Real.pi / 2)
  have h2 := hqt ψ
  have harg : ψ + Real.pi / 2 + Real.pi / 2 = ψ + Real.pi := by ring
  rw [harg] at h1
  linarith

private lemma deriv_quarter_turn {d : ℝ → ℝ}
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ) (ψ : ℝ) :
    deriv d (ψ + Real.pi / 2) = -deriv d ψ := by
  have h1 : deriv (fun t ↦ d (t + Real.pi / 2)) ψ = deriv d (ψ + Real.pi / 2) :=
    deriv_comp_add_const d (Real.pi / 2) ψ
  have h2 : (fun t ↦ d (t + Real.pi / 2)) = fun t ↦ Real.pi / 2 - d t := funext hqt
  rw [← h1, h2, deriv_const_sub]

private lemma deriv_deriv_quarter_turn {d : ℝ → ℝ}
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ) (ψ : ℝ) :
    deriv (deriv d) (ψ + Real.pi / 2) = -deriv (deriv d) ψ := by
  have h1 : deriv (fun t ↦ deriv d (t + Real.pi / 2)) ψ = deriv (deriv d) (ψ + Real.pi / 2) :=
    deriv_comp_add_const (deriv d) (Real.pi / 2) ψ
  have h2 : (fun t ↦ deriv d (t + Real.pi / 2)) = -(deriv d) :=
    funext (deriv_quarter_turn hqt)
  rw [← h1, h2, deriv.neg]

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun ψ ↦ by
  rw [← deriv_comp_add_const f T ψ]
  exact congrArg (fun g ↦ deriv g ψ) (funext hper)

private lemma integral_zero_two_pi_of_periodic_pi {f : ℝ → ℝ} (hcont : Continuous f)
    (hper : Function.Periodic f Real.pi) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ = 2 * ∫ ψ in (0 : ℝ)..Real.pi, f ψ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hshift : ∫ ψ in Real.pi..(2 * Real.pi), f ψ = ∫ ψ in (0 : ℝ)..Real.pi, f ψ := by
    have h := hper.intervalIntegral_add_eq Real.pi 0
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, zero_add] at h
    exact h
  linarith

private lemma contDiff_regularity {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d) :
    Continuous d ∧ Continuous (deriv d) ∧ Continuous (deriv (deriv d)) ∧
      Differentiable ℝ d ∧ Differentiable ℝ (deriv d) := by
  have hd1 : ContDiff ℝ 1 d := hd.of_le (by norm_num)
  have hdd1 : ContDiff ℝ 1 (deriv d) := (contDiff_succ_iff_deriv.mp hd).2.2
  exact ⟨hd.continuous, hd1.continuous_deriv le_rfl, hdd1.continuous_deriv le_rfl,
    hd1.differentiable one_ne_zero, hdd1.differentiable one_ne_zero⟩

private lemma integrandU_add_shift (a b c : ℝ) :
    integrandU a b c + integrandU (Real.pi / 2 - a) (-b) (-c) =
      c ^ 2 * symWeightF a +
        c * b ^ 2 * Real.sin (2 * a) * (2 * a - Real.pi / 2) +
        c * Real.sin (2 * a) * (Real.pi / 4 - a) +
        b ^ 4 * (Real.pi / 4 + (a - Real.pi / 4) * Real.cos (2 * a) +
          (1 / 2 : ℝ) * Real.sin (2 * a)) -
        b ^ 2 * (Real.pi / 4 + (a - Real.pi / 4) * Real.cos (2 * a) +
          (1 / 2 : ℝ) * Real.sin (2 * a)) := by
  have hsin_shift : Real.sin (Real.pi / 2 - a) = Real.cos a := Real.sin_pi_div_two_sub a
  have hcos_shift : Real.cos (Real.pi / 2 - a) = Real.sin a := Real.cos_pi_div_two_sub a
  have hsin2_shift : Real.sin (2 * (Real.pi / 2 - a)) = Real.sin (2 * a) := by
    rw [show 2 * (Real.pi / 2 - a) = Real.pi - 2 * a by ring, Real.sin_pi_sub]
  simp only [integrandU_apply, weightFactor_apply, symWeightF_apply,
    hsin_shift, hcos_shift, hsin2_shift]
  have h2sin : Real.sin (2 * a) = 2 * Real.sin a * Real.cos a := Real.sin_two_mul a
  have h2cos : Real.cos (2 * a) = Real.cos a ^ 2 - Real.sin a ^ 2 := Real.cos_two_mul' a
  have hpyth : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  rw [h2sin, h2cos]
  linear_combination
    (c ^ 2 * (Real.pi / 4 + Real.sin a * Real.cos a) -
      b ^ 2 * (Real.pi / 4 + Real.sin a * Real.cos a) +
      b ^ 4 * (Real.pi / 4 + Real.sin a * Real.cos a)) * hpyth

private lemma symmetrized_sub_X_hasDerivAt {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d) (ψ : ℝ) :
    HasDerivAt
      (fun t ↦ (1 / 3 : ℝ) * deriv d t ^ 3 * (2 * d t - Real.pi / 2) * Real.sin (2 * d t) +
        deriv d t * (Real.pi / 4 - d t) * Real.sin (2 * d t))
      (integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) +
        integrandU (Real.pi / 2 - d ψ) (-deriv d ψ) (-deriv (deriv d) ψ) -
        (deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) +
          deriv d ψ ^ 4 * symWeightF2 (d ψ) +
          deriv d ψ ^ 2 * symWeightF3 (d ψ))) ψ := by
  obtain ⟨_, _, _, hdiff_d, hdiff_d'⟩ := contDiff_regularity hd
  have hd_at : HasDerivAt d (deriv d ψ) ψ := (hdiff_d ψ).hasDerivAt
  have hd'_at : HasDerivAt (deriv d) (deriv (deriv d) ψ) ψ := (hdiff_d' ψ).hasDerivAt
  have hsin2 : HasDerivAt (fun t ↦ Real.sin (2 * d t))
      (Real.cos (2 * d ψ) * (2 * deriv d ψ)) ψ :=
    (hd_at.const_mul (2 : ℝ)).sin
  have hlin1 : HasDerivAt (fun t ↦ 2 * d t - Real.pi / 2) (2 * deriv d ψ) ψ :=
    (hd_at.const_mul (2 : ℝ)).sub_const (Real.pi / 2)
  have hlin2 : HasDerivAt (fun t ↦ Real.pi / 4 - d t) (-deriv d ψ) ψ :=
    hd_at.const_sub (Real.pi / 4)
  have hterm1 : HasDerivAt
      (fun t ↦ (1 / 3 : ℝ) * deriv d t ^ 3 * (2 * d t - Real.pi / 2) * Real.sin (2 * d t))
      (((1 / 3 : ℝ) * (3 * deriv d ψ ^ 2 * deriv (deriv d) ψ) * (2 * d ψ - Real.pi / 2) +
          (1 / 3 : ℝ) * deriv d ψ ^ 3 * (2 * deriv d ψ)) * Real.sin (2 * d ψ) +
        (1 / 3 : ℝ) * deriv d ψ ^ 3 * (2 * d ψ - Real.pi / 2) *
          (Real.cos (2 * d ψ) * (2 * deriv d ψ))) ψ := by
    have hp3 : HasDerivAt (fun t ↦ (1 / 3 : ℝ) * deriv d t ^ 3)
        ((1 / 3 : ℝ) * (3 * deriv d ψ ^ 2 * deriv (deriv d) ψ)) ψ := by
      simpa [Nat.cast_ofNat] using (hd'_at.pow 3).const_mul (1 / 3 : ℝ)
    exact (hp3.mul hlin1).mul hsin2
  have hterm2 : HasDerivAt
      (fun t ↦ deriv d t * (Real.pi / 4 - d t) * Real.sin (2 * d t))
      ((deriv (deriv d) ψ * (Real.pi / 4 - d ψ) + deriv d ψ * (-deriv d ψ)) * Real.sin (2 * d ψ) +
        deriv d ψ * (Real.pi / 4 - d ψ) * (Real.cos (2 * d ψ) * (2 * deriv d ψ))) ψ :=
    (hd'_at.mul hlin2).mul hsin2
  refine (hterm1.add hterm2).congr_deriv ?_
  rw [integrandU_add_shift, symWeightF2_apply, symWeightF3_apply]
  ring

/-- Steps 1 and 2 of the integral inequality (Equation `\label{eq:UX}`): for a $C^2$ profile
$d : \mathbb{R} \to \mathbb{R}$ satisfying the quarter-turn law
$d(\psi + \pi / 2) = \pi / 2 - d(\psi)$, symmetrization and periodic integration by parts give
$2 \int_0^\pi U\,d\psi = \int_0^\pi (X_1 + X_2 + X_3)\,d\psi$. -/
theorem two_mul_integral_U_eq_integral_X {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ) :
    2 * ∫ ψ in (0 : ℝ)..Real.pi, integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) =
      ∫ ψ in (0 : ℝ)..Real.pi,
        (deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) +
          deriv d ψ ^ 4 * symWeightF2 (d ψ) +
          deriv d ψ ^ 2 * symWeightF3 (d ψ)) := by
  obtain ⟨hcont_d, hcont_d', hcont_d'', _, _⟩ := contDiff_regularity hd
  have hper_d : Function.Periodic d Real.pi := periodic_pi_of_quarter_turn hqt
  have hper_d' : Function.Periodic (deriv d) Real.pi := periodic_deriv_of_periodic hper_d
  have hper_d'' : Function.Periodic (deriv (deriv d)) Real.pi :=
    periodic_deriv_of_periodic hper_d'
  let Uf : ℝ → ℝ := fun ψ ↦ integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ)
  let Xf : ℝ → ℝ := fun ψ ↦
    deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) +
      deriv d ψ ^ 4 * symWeightF2 (d ψ) +
      deriv d ψ ^ 2 * symWeightF3 (d ψ)
  have hcont_Uf : Continuous Uf := by
    dsimp only [Uf, integrandU_def, weightFactor_def]
    fun_prop
  have hcont_Xf : Continuous Xf := by
    dsimp only [Xf, symWeightF_def, symWeightF2_def, symWeightF3_def]
    fun_prop
  have hper_Uf : Function.Periodic Uf Real.pi := fun ψ ↦ by
    simp only [Uf, hper_d ψ, hper_d' ψ, hper_d'' ψ]
  have hshift_eq : ∫ ψ in (0 : ℝ)..Real.pi, Uf (ψ + Real.pi / 2) =
      ∫ ψ in (0 : ℝ)..Real.pi, Uf ψ := by
    rw [intervalIntegral.integral_comp_add_right Uf (Real.pi / 2)]
    simpa [zero_add, add_comm] using hper_Uf.intervalIntegral_add_eq (Real.pi / 2) 0
  have hcont_Uf_shift : Continuous (fun ψ ↦ Uf (ψ + Real.pi / 2)) :=
    hcont_Uf.comp (continuous_id.add continuous_const)
  have h2U : 2 * ∫ ψ in (0 : ℝ)..Real.pi, Uf ψ =
      ∫ ψ in (0 : ℝ)..Real.pi, (Uf ψ + Uf (ψ + Real.pi / 2)) := by
    rw [intervalIntegral.integral_add (hcont_Uf.intervalIntegrable _ _)
      (hcont_Uf_shift.intervalIntegrable _ _), hshift_eq]
    ring
  have hUf_shift_val : ∀ ψ, Uf (ψ + Real.pi / 2) =
      integrandU (Real.pi / 2 - d ψ) (-deriv d ψ) (-deriv (deriv d) ψ) := fun ψ ↦ by
    simp only [Uf, hqt ψ, deriv_quarter_turn hqt ψ, deriv_deriv_quarter_turn hqt ψ]
  have hdiff_zero : ∫ ψ in (0 : ℝ)..Real.pi, ((Uf ψ + Uf (ψ + Real.pi / 2)) - Xf ψ) = 0 := by
    let P : ℝ → ℝ := fun t ↦
      (1 / 3 : ℝ) * deriv d t ^ 3 * (2 * d t - Real.pi / 2) * Real.sin (2 * d t) +
        deriv d t * (Real.pi / 4 - d t) * Real.sin (2 * d t)
    have hP_deriv : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt P ((Uf ψ + Uf (ψ + Real.pi / 2)) - Xf ψ) ψ := fun ψ _ ↦ by
      rw [hUf_shift_val ψ]
      exact symmetrized_sub_X_hasDerivAt hd ψ
    have hcont_diff : Continuous (fun ψ ↦ (Uf ψ + Uf (ψ + Real.pi / 2)) - Xf ψ) :=
      (hcont_Uf.add hcont_Uf_shift).sub hcont_Xf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hcont_diff.intervalIntegrable _ _)]
    have h1 := hper_d 0
    have h2 := hper_d' 0
    rw [zero_add] at h1 h2
    simp only [P, h1, h2, sub_self]
  have hint_sub := intervalIntegral.integral_sub (μ := volume)
    ((hcont_Uf.add hcont_Uf_shift).intervalIntegrable 0 Real.pi)
    (hcont_Xf.intervalIntegrable 0 Real.pi)
  have heq : ∫ ψ in (0 : ℝ)..Real.pi, (Uf ψ + Uf (ψ + Real.pi / 2)) =
      ∫ ψ in (0 : ℝ)..Real.pi, Xf ψ :=
    sub_eq_zero.mp (hint_sub.symm.trans hdiff_zero)
  exact h2U.trans heq

/-! ### Step 3: Wirtinger inequality and lower bounds on $\int_0^\pi U$ -/

private lemma symWeight_continuous :
    Continuous symWeightF ∧ Continuous symWeightFDeriv ∧ Continuous symWeightFSecondDeriv ∧
      Continuous symWeightF2 ∧ Continuous symWeightF3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [symWeightF_def]; fun_prop
  · rw [symWeightFDeriv_def]; fun_prop
  · rw [symWeightFSecondDeriv_def]; fun_prop
  · rw [symWeightF2_def]; fun_prop
  · rw [symWeightF3_def]; fun_prop

private lemma wirtinger_nonneg_of_profile {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hper_d : Function.Periodic d Real.pi) (hd_mem : ∀ ψ, d ψ ∈ Ioo 0 (Real.pi / 2)) :
    0 ≤ ∫ ψ in (0 : ℝ)..Real.pi,
      (deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) -
        symWeightFSecondDeriv (d ψ) / 3 * deriv d ψ ^ 4 +
        symWeightFDeriv (d ψ) ^ 2 / (4 * symWeightF (d ψ)) * deriv d ψ ^ 4 -
        4 * symWeightF (d ψ) * deriv d ψ ^ 2) := by
  obtain ⟨hcont_d, hcont_d', hcont_d'', hdiff_d, hdiff_d'⟩ := contDiff_regularity hd
  obtain ⟨hcont_f, hcont_f', hcont_f'', _, _⟩ := symWeight_continuous
  have hper_d' : Function.Periodic (deriv d) Real.pi := periodic_deriv_of_periodic hper_d
  have hf_pos : ∀ ψ, 0 < symWeightF (d ψ) := fun ψ ↦ symWeightF_pos (hd_mem ψ)
  let Y : ℝ → ℝ := fun ψ ↦ deriv d ψ * Real.sqrt (symWeightF (d ψ))
  let Y' : ℝ → ℝ := fun ψ ↦
    deriv (deriv d) ψ * Real.sqrt (symWeightF (d ψ)) +
      deriv d ψ ^ 2 * symWeightFDeriv (d ψ) / (2 * Real.sqrt (symWeightF (d ψ)))
  have hY_deriv : ∀ ψ, HasDerivAt Y (Y' ψ) ψ := fun ψ ↦ by
    have hf_comp : HasDerivAt (fun t ↦ symWeightF (d t))
        (symWeightFDeriv (d ψ) * deriv d ψ) ψ :=
      (hasDerivAt_symWeightF (d ψ)).comp ψ (hdiff_d ψ).hasDerivAt
    refine ((hdiff_d' ψ).hasDerivAt.mul (hf_comp.sqrt (hf_pos ψ).ne')).congr_deriv ?_
    dsimp only [Y']; ring
  have hcont_Y : Continuous Y := hcont_d'.mul ((hcont_f.comp hcont_d).sqrt)
  have hcont_Y' : Continuous Y' :=
    (hcont_d''.mul (hcont_f.comp hcont_d).sqrt).add
      (((hcont_d'.pow 2).mul (hcont_f'.comp hcont_d)).div
        (continuous_const.mul (hcont_f.comp hcont_d).sqrt)
        fun ψ ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (hf_pos ψ))).ne')
  have hY_avg_zero : ⨍ ψ in (0 : ℝ)..Real.pi, Y ψ = 0 := by
    let G : ℝ → ℝ := fun ψ ↦ ∫ t in (Real.pi / 4)..(d ψ), Real.sqrt (symWeightF t)
    have hG_deriv : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt G (Y ψ) ψ := fun ψ _ ↦ by
      have hFTC := intervalIntegral.integral_hasDerivAt_right (a := Real.pi / 4)
        (hcont_f.sqrt.intervalIntegrable _ _)
        (hcont_f.sqrt.stronglyMeasurableAtFilter volume (nhds (d ψ))) hcont_f.sqrt.continuousAt
      refine (hFTC.comp ψ (hdiff_d ψ).hasDerivAt).congr_deriv ?_
      simp only [Y, mul_comm]
    have hzero : ∫ ψ in (0 : ℝ)..Real.pi, Y ψ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_Y.intervalIntegrable _ _)]
      have h1 := hper_d 0; rw [zero_add] at h1
      simp only [G, h1, sub_self]
    rw [interval_average_eq, hzero, smul_zero]
  have hwirt := TauCeti.integral_norm_sub_average_sq_le Real.pi_pos
    (hcont_Y.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      Set.countable_empty (fun t _ ↦ hY_deriv t) (hcont_Y'.intervalIntegrable 0 Real.pi))
    (Filter.Eventually.of_forall fun t _ ↦ hY_deriv t)
    (by have h1 := hper_d 0; have h2 := hper_d' 0; rw [zero_add] at h1 h2; simp only [Y, h1, h2])
    (hcont_Y'.continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
  have hconst : ((Real.pi - 0) / (2 * Real.pi)) ^ 2 = (1 / 4 : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  rw [hY_avg_zero, hconst] at hwirt
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at hwirt
  have hwirt_diff : 0 ≤ ∫ ψ in (0 : ℝ)..Real.pi, (Y' ψ ^ 2 - 4 * Y ψ ^ 2) := by
    have h1 : IntervalIntegrable (fun ψ ↦ Y' ψ ^ 2) volume 0 Real.pi :=
      (hcont_Y'.pow 2).intervalIntegrable 0 Real.pi
    have h2 : IntervalIntegrable (fun ψ ↦ 4 * Y ψ ^ 2) volume 0 Real.pi :=
      (continuous_const.mul (hcont_Y.pow 2)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]; linarith
  let g : ℝ → ℝ := fun ψ ↦
    deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) -
      symWeightFSecondDeriv (d ψ) / 3 * deriv d ψ ^ 4 +
      symWeightFDeriv (d ψ) ^ 2 / (4 * symWeightF (d ψ)) * deriv d ψ ^ 4 -
      4 * symWeightF (d ψ) * deriv d ψ ^ 2
  have hcont_g : Continuous g :=
    (((hcont_d''.pow 2).mul (hcont_f.comp hcont_d)).sub
      (((hcont_f''.comp hcont_d).div_const 3).mul (hcont_d'.pow 4))).add
      ((((hcont_f'.comp hcont_d).pow 2).div (continuous_const.mul (hcont_f.comp hcont_d))
        fun ψ ↦ (mul_pos (by norm_num) (hf_pos ψ)).ne').mul (hcont_d'.pow 4))
      |>.sub ((continuous_const.mul (hcont_f.comp hcont_d)).mul (hcont_d'.pow 2))
  have hcont_w : Continuous (fun ψ ↦ Y' ψ ^ 2 - 4 * Y ψ ^ 2) :=
    (hcont_Y'.pow 2).sub (continuous_const.mul (hcont_Y.pow 2))
  have hibp : ∫ ψ in (0 : ℝ)..Real.pi, ((Y' ψ ^ 2 - 4 * Y ψ ^ 2) - g ψ) = 0 := by
    let Q : ℝ → ℝ := fun ψ ↦ (1 / 3 : ℝ) * symWeightFDeriv (d ψ) * deriv d ψ ^ 3
    have hQ_deriv : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt Q ((Y' ψ ^ 2 - 4 * Y ψ ^ 2) - g ψ) ψ := fun ψ _ ↦ by
      have hf'_comp : HasDerivAt (fun t ↦ symWeightFDeriv (d t))
          (symWeightFSecondDeriv (d ψ) * deriv d ψ) ψ :=
        (hasDerivAt_symWeightFDeriv (d ψ)).comp ψ (hdiff_d ψ).hasDerivAt
      have hp3 : HasDerivAt (fun t ↦ deriv d t ^ 3)
          (3 * deriv d ψ ^ 2 * deriv (deriv d) ψ) ψ :=
        ((hdiff_d' ψ).hasDerivAt.pow 3).congr_deriv (by norm_num)
      refine ((hf'_comp.const_mul (1 / 3 : ℝ)).mul hp3).congr_deriv ?_
      have hsq : Real.sqrt (symWeightF (d ψ)) ^ 2 = symWeightF (d ψ) :=
        Real.sq_sqrt (hf_pos ψ).le
      have hne : Real.sqrt (symWeightF (d ψ)) ≠ 0 := (Real.sqrt_pos.mpr (hf_pos ψ)).ne'
      have hfne : symWeightF (d ψ) ≠ 0 := (hf_pos ψ).ne'
      dsimp only [Y, Y', g]
      field_simp [hne, hfne]
      have hsq4 : Real.sqrt (symWeightF (d ψ)) ^ 4 = symWeightF (d ψ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
      rw [hsq, hsq4]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv
      ((hcont_w.sub hcont_g).intervalIntegrable _ _)]
    have h1 := hper_d 0; have h2 := hper_d' 0; rw [zero_add] at h1 h2
    simp only [Q, h1, h2, sub_self]
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (hcont_w.intervalIntegrable 0 Real.pi) (hcont_g.intervalIntegrable 0 Real.pi)
  have heq := (sub_eq_zero.mp (hsub.symm.trans hibp)).symm
  change 0 ≤ ∫ ψ in (0 : ℝ)..Real.pi, g ψ
  linarith

/-- Step 3 of the integral inequality (Equation `\label{eq:Uh}`): applying Wirtinger's inequality
on $[0, \pi]$ to $Y(\psi) = d'(\psi)\sqrt{f(d(\psi))}$ yields
$\frac{3\pi}{2} \int_0^\pi (d')^2\,d\psi \le 2 \int_0^\pi U\,d\psi$. -/
theorem two_mul_integral_U_ge_three_pi_div_two_mul_integral_deriv_sq {d : ℝ → ℝ}
    (hd : ContDiff ℝ 2 d)
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ)
    (hd_mem : ∀ ψ, d ψ ∈ Ioo 0 (Real.pi / 2)) :
    3 * Real.pi / 2 * ∫ ψ in (0 : ℝ)..Real.pi, deriv d ψ ^ 2 ≤
      2 * ∫ ψ in (0 : ℝ)..Real.pi, integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) := by
  obtain ⟨hcont_d, hcont_d', hcont_d'', _, _⟩ := contDiff_regularity hd
  obtain ⟨hcont_f, hcont_f', hcont_f'', hcont_f2, _⟩ := symWeight_continuous
  have hf_pos : ∀ ψ, 0 < symWeightF (d ψ) := fun ψ ↦ symWeightF_pos (hd_mem ψ)
  have hg_nonneg := wirtinger_nonneg_of_profile hd (periodic_pi_of_quarter_turn hqt) hd_mem
  let g : ℝ → ℝ := fun ψ ↦
    deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) -
      symWeightFSecondDeriv (d ψ) / 3 * deriv d ψ ^ 4 +
      symWeightFDeriv (d ψ) ^ 2 / (4 * symWeightF (d ψ)) * deriv d ψ ^ 4 -
      4 * symWeightF (d ψ) * deriv d ψ ^ 2
  let Rf : ℝ → ℝ := fun ψ ↦
    deriv d ψ ^ 4 * bracketTwo (d ψ) + deriv d ψ ^ 2 * bracketOne (d ψ)
  have hfne : ∀ ψ, 4 * symWeightF (d ψ) ≠ 0 := fun ψ ↦ (mul_pos (by norm_num) (hf_pos ψ)).ne'
  have hcont_g : Continuous g :=
    (((hcont_d''.pow 2).mul (hcont_f.comp hcont_d)).sub
      (((hcont_f''.comp hcont_d).div_const 3).mul (hcont_d'.pow 4))).add
      ((((hcont_f'.comp hcont_d).pow 2).div
        (continuous_const.mul (hcont_f.comp hcont_d)) hfne).mul (hcont_d'.pow 4))
      |>.sub ((continuous_const.mul (hcont_f.comp hcont_d)).mul (hcont_d'.pow 2))
  have hcont_Rf : Continuous Rf := by
    have hb2 : Continuous (fun ψ ↦ bracketTwo (d ψ)) := by
      simp only [bracketTwo_def]
      exact ((hcont_f2.comp hcont_d).add ((hcont_f''.comp hcont_d).div_const 3)).sub
        (((hcont_f'.comp hcont_d).pow 2).div (continuous_const.mul (hcont_f.comp hcont_d)) hfne)
    have hb1 : Continuous (fun ψ ↦ bracketOne (d ψ)) := by
      simp only [bracketOne_def]
      exact (Real.continuous_sin.comp (continuous_const.mul hcont_d)).add
        (continuous_const.mul (hcont_f.comp hcont_d))
    exact ((hcont_d'.pow 4).mul hb2).add ((hcont_d'.pow 2).mul hb1)
  have hR_ge : 3 * Real.pi / 2 * ∫ ψ in (0 : ℝ)..Real.pi, deriv d ψ ^ 2 ≤
      ∫ ψ in (0 : ℝ)..Real.pi, Rf ψ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((continuous_const.mul (hcont_d'.pow 2)).intervalIntegrable 0 Real.pi)
      (hcont_Rf.intervalIntegrable 0 Real.pi) fun ψ _ ↦ ?_
    have hb2 : 0 ≤ deriv d ψ ^ 4 * bracketTwo (d ψ) :=
      mul_nonneg (by positivity) (bracketTwo_pos (hd_mem ψ)).le
    have hb1 := bracketOne_ge_three_pi_div_two ⟨(hd_mem ψ).1.le, (hd_mem ψ).2.le⟩
    dsimp only [Rf]
    nlinarith [sq_nonneg (deriv d ψ)]
  have hX_split : (fun ψ ↦ deriv (deriv d) ψ ^ 2 * symWeightF (d ψ) +
      deriv d ψ ^ 4 * symWeightF2 (d ψ) + deriv d ψ ^ 2 * symWeightF3 (d ψ)) =
      fun ψ ↦ g ψ + Rf ψ := funext fun ψ ↦ by
    dsimp only [g, Rf]
    simp only [bracketOne_apply, bracketTwo_apply, symWeightF_apply, symWeightF3_apply]
    ring
  rw [two_mul_integral_U_eq_integral_X hd hqt, hX_split,
    intervalIntegral.integral_add (hcont_g.intervalIntegrable 0 Real.pi)
      (hcont_Rf.intervalIntegrable 0 Real.pi)]
  linarith

/-- Consequence of Equation `\label{eq:Uh}` inserting $\cos^2 d \le 1$:
$\frac{3\pi}{4} \int_0^\pi (\cos(d(\psi))\,d'(\psi))^2\,d\psi \le \int_0^\pi U\,d\psi$. -/
theorem integral_U_ge_three_pi_div_four_mul_integral_cos_mul_deriv_sq {d : ℝ → ℝ}
    (hd : ContDiff ℝ 2 d)
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ)
    (hd_mem : ∀ ψ, d ψ ∈ Ioo 0 (Real.pi / 2)) :
    (3 * Real.pi / 4) * ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos (d ψ) * deriv d ψ) ^ 2 ≤
      ∫ ψ in (0 : ℝ)..Real.pi, integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) := by
  obtain ⟨hcont_d, hcont_d', _, _, _⟩ := contDiff_regularity hd
  have hcos_le : ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos (d ψ) * deriv d ψ) ^ 2 ≤
      ∫ ψ in (0 : ℝ)..Real.pi, deriv d ψ ^ 2 := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((((Real.continuous_cos.comp hcont_d).mul hcont_d').pow 2).intervalIntegrable 0 Real.pi)
      ((hcont_d'.pow 2).intervalIntegrable 0 Real.pi) fun ψ _ ↦ ?_
    rw [mul_pow]
    nlinarith [Real.cos_sq_le_one (d ψ), sq_nonneg (deriv d ψ)]
  have hmain := two_mul_integral_U_ge_three_pi_div_two_mul_integral_deriv_sq hd hqt hd_mem
  nlinarith [Real.pi_pos]

/-! ### Theorems `\label{thm:U-below}` and `\label{thm:I-below}` on `SupportConvexCurve` -/

private lemma hasDerivAt_support_from_profile {γ : Geometry.SupportConvexCurve} {R : ℝ} {d : ℝ → ℝ}
    (hd : ContDiff ℝ 2 d) (hh : ∀ ψ, γ.h ψ = R * Real.sin (d ψ)) :
    (∀ ψ, deriv γ.h ψ = R * Real.cos (d ψ) * deriv d ψ) ∧
      (∀ ψ, deriv (deriv γ.h) ψ =
        R * (Real.cos (d ψ) * deriv (deriv d) ψ - Real.sin (d ψ) * deriv d ψ ^ 2)) := by
  obtain ⟨_, _, _, hdiff_d, hdiff_d'⟩ := contDiff_regularity hd
  have h1 : ∀ ψ, HasDerivAt γ.h (R * Real.cos (d ψ) * deriv d ψ) ψ := fun ψ ↦ by
    rw [show γ.h = fun t ↦ R * Real.sin (d t) from funext hh]
    refine (((Real.hasDerivAt_sin (d ψ)).comp ψ (hdiff_d ψ).hasDerivAt).const_mul R).congr_deriv ?_
    ring
  have hd1 : ∀ ψ, deriv γ.h ψ = R * Real.cos (d ψ) * deriv d ψ := fun ψ ↦ (h1 ψ).deriv
  have h2 : ∀ ψ, HasDerivAt (deriv γ.h)
      (R * (Real.cos (d ψ) * deriv (deriv d) ψ - Real.sin (d ψ) * deriv d ψ ^ 2)) ψ := fun ψ ↦ by
    rw [show deriv γ.h = fun t ↦ R * (Real.cos (d t) * deriv d t) from
      funext fun t ↦ by rw [hd1 t]; ring]
    have hcos : HasDerivAt (fun t ↦ Real.cos (d t)) (-Real.sin (d ψ) * deriv d ψ) ψ :=
      (Real.hasDerivAt_cos (d ψ)).comp ψ (hdiff_d ψ).hasDerivAt
    refine ((hcos.mul (hdiff_d' ψ).hasDerivAt).const_mul R).congr_deriv ?_
    ring
  exact ⟨hd1, fun ψ ↦ (h2 ψ).deriv⟩

/-- Theorem `\label{thm:U-below}`: for a support-parametrized strictly convex curve `γ` whose
support function takes the form $h(\psi) = R \sin(d(\psi))$ with $R > 0$ and a $C^2$ quarter-turn
profile $d : \mathbb{R} \to (0, \pi / 2)$,
$\frac{3}{16 R^2} (P^2 - 4\pi A) \le \int_0^\pi U\,d\psi$. -/
theorem integral_U_ge_isoperimetric_defect (γ : Geometry.SupportConvexCurve) {R : ℝ}
    (hR : 0 < R) {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hd_mem : ∀ ψ, d ψ ∈ Ioo 0 (Real.pi / 2))
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ)
    (hh : ∀ ψ, γ.h ψ = R * Real.sin (d ψ)) :
    (3 : ℝ) / (16 * R ^ 2) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      ∫ ψ in (0 : ℝ)..Real.pi, integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) := by
  obtain ⟨hd1, _⟩ := hasDerivAt_support_from_profile hd hh
  have hper_d : Function.Periodic d Real.pi := periodic_pi_of_quarter_turn hqt
  have hper_d' : Function.Periodic (deriv d) Real.pi := periodic_deriv_of_periodic hper_d
  have hper_h'sq : Function.Periodic (fun ψ ↦ deriv γ.h ψ ^ 2) Real.pi := fun ψ ↦ by
    simp only [hd1, hper_d ψ, hper_d' ψ]
  have hsplit : ∫ ψ in (0 : ℝ)..(2 * Real.pi), deriv γ.h ψ ^ 2 =
      2 * ∫ ψ in (0 : ℝ)..Real.pi, deriv γ.h ψ ^ 2 :=
    integral_zero_two_pi_of_periodic_pi (γ.continuous_deriv_h.pow 2) hper_h'sq
  have hdef := γ.isoperimetric_defect_le_two_pi_mul_integral_deriv_sq
  have hR_factor : ∫ ψ in (0 : ℝ)..Real.pi, deriv γ.h ψ ^ 2 =
      R ^ 2 * ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos (d ψ) * deriv d ψ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    rw [hd1 ψ]
    ring
  have hU := integral_U_ge_three_pi_div_four_mul_integral_cos_mul_deriv_sq hd hqt hd_mem
  have hR2_pos : 0 < R ^ 2 := pow_pos hR 2
  have h16R2_pos : 0 < 16 * R ^ 2 := by positivity
  rw [hsplit, hR_factor] at hdef
  have hstep : 3 * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      16 * R ^ 2 * ∫ ψ in (0 : ℝ)..Real.pi, integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) := by
    nlinarith [Real.pi_pos]
  rw [div_mul_eq_mul_div, div_le_iff₀ h16R2_pos]
  linarith

/-- Evaluation of the phase-space integral $I$ in terms of $\int_0^\pi U\,d\psi$
(Equations `\label{krok}` and `\label{krokodil1}`). -/
theorem integral_I_eq_two_mul_R_sq_mul_integral_U (γ : Geometry.SupportConvexCurve) {R : ℝ}
    {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ)
    (hh : ∀ ψ, γ.h ψ = R * Real.sin (d ψ)) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv γ.h) ψ * γ.radiusOfCurvature ψ *
          ∫ δ in (d ψ)..(Real.pi - d ψ), Real.sin δ ^ 2) =
      2 * R ^ 2 *
        ∫ ψ in (0 : ℝ)..Real.pi, integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ) := by
  obtain ⟨_, hd2⟩ := hasDerivAt_support_from_profile hd hh
  obtain ⟨hcont_d, hcont_d', hcont_d'', _, _⟩ := contDiff_regularity hd
  have hper_d : Function.Periodic d Real.pi := periodic_pi_of_quarter_turn hqt
  have hper_d' : Function.Periodic (deriv d) Real.pi := periodic_deriv_of_periodic hper_d
  have hper_d'' : Function.Periodic (deriv (deriv d)) Real.pi :=
    periodic_deriv_of_periodic hper_d'
  let Uf : ℝ → ℝ := fun ψ ↦ integrandU (d ψ) (deriv d ψ) (deriv (deriv d) ψ)
  have hcont_Uf : Continuous Uf := by
    dsimp only [Uf, integrandU_def, weightFactor_def]
    fun_prop
  have hper_Uf : Function.Periodic Uf Real.pi := fun ψ ↦ by
    simp only [Uf, hper_d ψ, hper_d' ψ, hper_d'' ψ]
  have hpt : ∀ ψ, deriv (deriv γ.h) ψ * γ.radiusOfCurvature ψ *
      (∫ δ in (d ψ)..(Real.pi - d ψ), Real.sin δ ^ 2) = R ^ 2 * Uf ψ := fun ψ ↦ by
    rw [integral_sin_sq_Icc, Geometry.SupportConvexCurve.radiusOfCurvature_apply, hh ψ, hd2 ψ]
    simp only [Uf, integrandU_apply]
    ring
  have hcongr : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (deriv (deriv γ.h) ψ * γ.radiusOfCurvature ψ *
        ∫ δ in (d ψ)..(Real.pi - d ψ), Real.sin δ ^ 2) =
      R ^ 2 * ∫ ψ in (0 : ℝ)..(2 * Real.pi), Uf ψ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ψ _ ↦ hpt ψ
  rw [hcongr, integral_zero_two_pi_of_periodic_pi hcont_Uf hper_Uf]
  ring

/-- Theorem `\label{thm:I-below}`: the phase-space integral $I$ satisfies the sharp lower bound
$\frac{3}{8}(P^2 - 4\pi A) \le I$ in terms of the isoperimetric defect of `γ`. -/
theorem integral_I_ge_three_eighths_isoperimetric_defect (γ : Geometry.SupportConvexCurve) {R : ℝ}
    (hR : 0 < R) {d : ℝ → ℝ} (hd : ContDiff ℝ 2 d)
    (hd_mem : ∀ ψ, d ψ ∈ Ioo 0 (Real.pi / 2))
    (hqt : ∀ ψ, d (ψ + Real.pi / 2) = Real.pi / 2 - d ψ)
    (hh : ∀ ψ, γ.h ψ = R * Real.sin (d ψ)) :
    (3 / 8 : ℝ) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) ≤
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv γ.h) ψ * γ.radiusOfCurvature ψ *
          ∫ δ in (d ψ)..(Real.pi - d ψ), Real.sin δ ^ 2) := by
  rw [integral_I_eq_two_mul_R_sq_mul_integral_U γ hd hqt hh]
  have hU := integral_U_ge_isoperimetric_defect γ hR hd hd_mem hqt hh
  have h2R2 : 0 ≤ 2 * R ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hU h2R2
  have hR2_ne : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
  have hcoef : 2 * R ^ 2 * ((3 : ℝ) / (16 * R ^ 2) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area)) =
      (3 / 8 : ℝ) * (γ.perimeter ^ 2 - 4 * Real.pi * γ.area) := by
    field_simp [hR2_ne]
    ring
  linarith

/-! ### Concrete circular and elliptic witnesses -/

/-- The constant angle profile $d(\psi) = \pi / 4$ corresponding to a circle. -/
noncomputable def circleProfile (_ψ : ℝ) : ℝ :=
  Real.pi / 4

theorem circleProfile_def : circleProfile = fun _ ↦ Real.pi / 4 :=
  rfl

@[simp, grind =]
theorem circleProfile_apply (ψ : ℝ) : circleProfile ψ = Real.pi / 4 :=
  rfl

/-- `circleProfile` is $C^2$. -/
theorem contDiff_circleProfile : ContDiff ℝ 2 circleProfile := by
  rw [circleProfile_def]
  exact contDiff_const

/-- `circleProfile` takes values in `(0, π / 2)`. -/
theorem circleProfile_mem_Ioo (ψ : ℝ) : circleProfile ψ ∈ Ioo 0 (Real.pi / 2) := by
  rw [circleProfile_apply]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- `circleProfile` satisfies the quarter-turn law $d(\psi + \pi / 2) = \pi / 2 - d(\psi)$. -/
theorem circleProfile_quarter_turn (ψ : ℝ) :
    circleProfile (ψ + Real.pi / 2) = Real.pi / 2 - circleProfile ψ := by
  simp only [circleProfile_apply]
  ring

/-- Representation of the circular support function $h(\psi) = r$ as
$\sqrt{2}\,r \sin(\pi / 4)$. -/
theorem circle_h_eq_mul_sin_circleProfile (r : ℝ) (hr : 0 < r) (ψ : ℝ) :
    (Geometry.SupportConvexCurve.circle r hr).h ψ =
      (Real.sqrt 2 * r) * Real.sin (circleProfile ψ) := by
  rw [Geometry.SupportConvexCurve.circle_h, circleProfile_apply, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

/-- On a circle of radius `r > 0`, both sides of `integral_I_ge_three_eighths_isoperimetric_defect`
vanish identically (equality case `0 = 0`). -/
theorem circle_integral_I_eq_zero (r : ℝ) (hr : 0 < r) :
    (3 / 8 : ℝ) *
        ((Geometry.SupportConvexCurve.circle r hr).perimeter ^ 2 -
          4 * Real.pi * (Geometry.SupportConvexCurve.circle r hr).area) = 0 ∧
      ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (deriv (deriv (Geometry.SupportConvexCurve.circle r hr).h) ψ *
          (Geometry.SupportConvexCurve.circle r hr).radiusOfCurvature ψ *
          ∫ δ in (circleProfile ψ)..(Real.pi - circleProfile ψ), Real.sin δ ^ 2) = 0 := by
  constructor
  · simp only [Geometry.SupportConvexCurve.circle_perimeter,
      Geometry.SupportConvexCurve.circle_area]
    ring
  · rw [integral_I_eq_two_mul_R_sq_mul_integral_U (Geometry.SupportConvexCurve.circle r hr)
      contDiff_circleProfile circleProfile_quarter_turn (circle_h_eq_mul_sin_circleProfile r hr)]
    have hd1 : deriv circleProfile = fun _ ↦ (0 : ℝ) :=
      funext fun ψ ↦ by rw [circleProfile_def]; exact deriv_const ψ (Real.pi / 4)
    simp [hd1, integrandU_apply]

/-- The elliptic angle profile
$d(\psi) = \arctan\bigl(\sqrt{a^2\cos^2\psi + b^2\sin^2\psi} /
\sqrt{a^2\sin^2\psi + b^2\cos^2\psi}\bigr)$ for an axis-aligned ellipse with semi-axes `a, b`. -/
noncomputable def ellipseProfile (a b : ℝ) (ψ : ℝ) : ℝ :=
  Real.arctan
    (Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
      Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2))

theorem ellipseProfile_def (a b : ℝ) :
    ellipseProfile a b = fun ψ ↦
      Real.arctan
        (Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
          Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2)) :=
  rfl

@[simp, grind =]
theorem ellipseProfile_apply (a b : ℝ) (ψ : ℝ) :
    ellipseProfile a b ψ =
      Real.arctan
        (Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
          Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2)) :=
  rfl

private lemma ellipse_quad_pos' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    0 < a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2 := by
  have hcs := Real.sin_sq_add_cos_sq ψ
  have hm : 0 < min (a ^ 2) (b ^ 2) := lt_min (pow_pos ha 2) (pow_pos hb 2)
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left (a ^ 2) (b ^ 2)) (sq_nonneg (Real.cos ψ)),
    mul_le_mul_of_nonneg_right (min_le_right (a ^ 2) (b ^ 2)) (sq_nonneg (Real.sin ψ))]

private lemma ellipse_quad_swap_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    0 < a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2 := by
  simpa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq] using
    ellipse_quad_pos' ha hb (ψ + Real.pi / 2)

/-- `ellipseProfile a b` is $C^2$ whenever `a > 0` and `b > 0`. -/
theorem contDiff_ellipseProfile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiff ℝ 2 (ellipseProfile a b) := by
  rw [ellipseProfile_def]
  have hnum : ContDiff ℝ 2 (fun ψ ↦ Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2)) :=
    ((contDiff_const.mul (Real.contDiff_cos.pow 2)).add
      (contDiff_const.mul (Real.contDiff_sin.pow 2))).sqrt fun ψ ↦ (ellipse_quad_pos' ha hb ψ).ne'
  have hden : ContDiff ℝ 2 (fun ψ ↦ Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2)) :=
    ((contDiff_const.mul (Real.contDiff_sin.pow 2)).add
      (contDiff_const.mul (Real.contDiff_cos.pow 2))).sqrt fun ψ ↦
        (ellipse_quad_swap_pos ha hb ψ).ne'
  exact (hnum.div hden fun ψ ↦ (Real.sqrt_pos.mpr (ellipse_quad_swap_pos ha hb ψ)).ne').arctan

/-- `ellipseProfile a b` takes values in `(0, π / 2)` for `a, b > 0`. -/
theorem ellipseProfile_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    ellipseProfile a b ψ ∈ Ioo 0 (Real.pi / 2) := by
  rw [ellipseProfile_apply]
  exact ⟨Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr (ellipse_quad_pos' ha hb ψ))
    (Real.sqrt_pos.mpr (ellipse_quad_swap_pos ha hb ψ))), Real.arctan_lt_pi_div_two _⟩

/-- `ellipseProfile a b` satisfies the quarter-turn law
$d(\psi + \pi / 2) = \pi / 2 - d(\psi)$ for `a, b > 0`. -/
theorem ellipseProfile_quarter_turn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    ellipseProfile a b (ψ + Real.pi / 2) = Real.pi / 2 - ellipseProfile a b ψ := by
  simp only [ellipseProfile_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  have hpos : 0 < Real.sqrt (a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2) /
      Real.sqrt (a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2) :=
    div_pos (Real.sqrt_pos.mpr (ellipse_quad_pos' ha hb ψ))
      (Real.sqrt_pos.mpr (ellipse_quad_swap_pos ha hb ψ))
  rw [← inv_div, Real.arctan_inv_of_pos hpos]

/-- Representation of the elliptic support function
$h(\psi) = \sqrt{a^2 + b^2}\,\sin(\mathrm{ellipseProfile}\;a\;b\;\psi)$. -/
theorem ellipse_h_eq_mul_sin_ellipseProfile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ψ : ℝ) :
    (Geometry.SupportConvexCurve.ellipse a b ha hb).h ψ =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (ellipseProfile a b ψ) := by
  rw [Geometry.SupportConvexCurve.ellipse_h, ellipseProfile_apply, Real.sin_arctan]
  set p : ℝ := a ^ 2 * Real.cos ψ ^ 2 + b ^ 2 * Real.sin ψ ^ 2
  set q : ℝ := a ^ 2 * Real.sin ψ ^ 2 + b ^ 2 * Real.cos ψ ^ 2
  have hp_pos : 0 < p := ellipse_quad_pos' ha hb ψ
  have hq_pos : 0 < q := ellipse_quad_swap_pos ha hb ψ
  have hpq : p + q = a ^ 2 + b ^ 2 := by
    dsimp only [p, q]
    linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq ψ
  have h1 : 1 + (Real.sqrt p / Real.sqrt q) ^ 2 = (a ^ 2 + b ^ 2) / q := by
    rw [div_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le]
    field_simp [hq_pos.ne']; linarith
  rw [h1, Real.sqrt_div (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)]
  have hab_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < a ^ 2 + b ^ 2)).ne'
  field_simp [hab_ne, (Real.sqrt_pos.mpr hq_pos).ne']

/-- Non-degenerate witness: for any non-circular ellipse (`a ≠ b`), the phase-space integral $I$
associated to `ellipseProfile a b` is strictly positive, bounded below by
$\frac{3}{8}(P^2 - 4\pi A) > 0$. -/
theorem ellipse_integral_I_pos_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (deriv (deriv (Geometry.SupportConvexCurve.ellipse a b ha hb).h) ψ *
        (Geometry.SupportConvexCurve.ellipse a b ha hb).radiusOfCurvature ψ *
        ∫ δ in (ellipseProfile a b ψ)..(Real.pi - ellipseProfile a b ψ), Real.sin δ ^ 2) := by
  have hlow := integral_I_ge_three_eighths_isoperimetric_defect
    (Geometry.SupportConvexCurve.ellipse a b ha hb)
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < a ^ 2 + b ^ 2))
    (contDiff_ellipseProfile ha hb) (ellipseProfile_mem_Ioo ha hb)
    (ellipseProfile_quarter_turn ha hb) (ellipse_h_eq_mul_sin_ellipseProfile ha hb)
  have hdef_pos := Geometry.SupportConvexCurve.isoperimetric_defect_pos_ellipse_of_ne a b ha hb hne
  linarith

end Papers.arxiv_2209_12743
