module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v1), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fourier $L^1$ Bounds, Pointwise Inversion, and Hyperbolic Multiplier Kernels

This module formalizes the one-dimensional $H^1(\mathbb{R})$ Fourier $L^1$ estimate, pointwise
Fourier synthesis inversion, and smoothness and $H^1(\mathbb{R})$ integrability of the hyperbolic
multiplier kernels in Shih Yu Chang, *Random Parametrization Double Tensors Integrals and Their
Applications* (`arXiv:2205.03523v1`).

Given $g, dg \in L^2(\mathbb{R}, \mathbb{C})$ satisfying $g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$
for all $a, b \in \mathbb{R}$, both the unitary $L^2$ Fourier transform
$\tilde{g}_{\mathrm{unit}}(s) = (2\pi)^{-1/2} (\mathcal{F}g)(s / (2\pi))$ and the angular synthesis
density $\tilde{g}_{\mathrm{syn}}(s) = (2\pi)^{-1} (\mathcal{F}g)(s / (2\pi))$ lie in
$L^1(\mathbb{R})$ with $L^1$ norm at most
$\inf_{c > 0} (\sqrt{2c}\,\|g\|_2 + \sqrt{2/c}\,\|dg\|_2) = 2\sqrt{2\,\|g\|_2\,\|dg\|_2}$, and
$g(t) = \int_{\mathbb{R}} \tilde{g}_{\mathrm{syn}}(s)\,e^{i t s}\,\mathrm{d}s$ holds everywhere on
$\mathbb{R}$. We also establish real-analyticity, exponential decay, and $H^1(\mathbb{R})$
membership for the hyperbolic multiplier kernels `smoothExpDiffRatio` and `expSumRatio`.

## Main declarations

* `l2Norm`, `fourierBoundTerm`, `fourierBoundInf`, `realFourierBoundInf`,
  `fourierBoundInf_eq_two_mul_sqrt`, `eFourierBoundTerm`, `eFourierBoundInf`,
  `eRealFourierBoundInf`, `eFourierBoundInf_eq_ofReal_fourierBoundInf`,
  `eRealFourierBoundInf_eq_top_of_not_memLp`: $L^2(\mathbb{R})$ norm, real and untruncated
  `ℝ≥0∞`-valued Bernstein–Carlson $H^1(\mathbb{R})$ bound quantities, and divergence outside
  $L^2(\mathbb{R})$.
* `unitaryFourierL2`, `fourierSynthesisDensity`: unitary angular-frequency $L^2$ Fourier transform
  and synthesis density on $\mathbb{R}$.
* `lemma3_unitaryFourierL2_l1_bound`, `lemma3_unitaryFourierL2_l1_bound_of_hasDerivAt`,
  `fourierSynthesisDensity_l1_bound`, `eq_integral_fourierSynthesisDensity`,
  `norm_apply_le_fourierBoundInf`: $L^1(\mathbb{R})$ Fourier transform bound, pointwise Fourier
  inversion, and uniform supremum estimate on $H^1(\mathbb{R})$.
* `rawExpDiffRatio`, `smoothExpDiffRatio`, `contDiff_smoothExpDiffRatio`,
  `memLp_smoothExpDiffRatio`, `memLp_deriv_smoothExpDiffRatio`,
  `realFourierBoundInf_rawExpDiffRatio_eq_smoothExpDiffRatio`,
  `abs_div_two_mul_le_realFourierBoundInf_rawExpDiffRatio`: difference-of-exponentials hyperbolic
  kernels and $H^1(\mathbb{R})$ bounds.
* `expSumRatio`, `contDiff_expSumRatio`, `memLp_expSumRatio`, `memLp_deriv_expSumRatio`:
  sum-of-exponentials hyperbolic kernels and $H^1(\mathbb{R})$ integrability.

## Source correspondence

* `paraDTI_v2.tex` (`arXiv:2205.03523v1`), Section 3:
  * `\label{lma:FT bound}` — `lemma3_unitaryFourierL2_l1_bound`,
    `lemma3_unitaryFourierL2_l1_bound_of_hasDerivAt`, `fourierSynthesisDensity_l1_bound`.
  * `\label{eq2:cor:bound for psi norm Fourier}` — `eq_integral_fourierSynthesisDensity`,
    `eq_integral_fourierSynthesisDensity_of_hasDerivAt`.
* `paraDTI_v2.tex` (`arXiv:2205.03523v1`), Section 6:
  * `\label{eq2:thm:11lma}`,
    `\label{eq2:thm:17lma}` — `rawExpDiffRatio`, `smoothExpDiffRatio`,
    `contDiff_smoothExpDiffRatio`, `memLp_smoothExpDiffRatio`, `memLp_deriv_smoothExpDiffRatio`,
    `realFourierBoundInf_rawExpDiffRatio_eq_smoothExpDiffRatio`,
    `abs_div_two_mul_le_realFourierBoundInf_rawExpDiffRatio`.
  * `\label{eq2:cor:11lma}`, `\label{eq2:cor:17lma}` — `expSumRatio`, `contDiff_expSumRatio`,
    `memLp_expSumRatio`, `memLp_deriv_expSumRatio`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap RealInnerProductSpace Real LineDeriv ENNReal Topology
  ContDiff

namespace Papers.arxiv_2205_03523

/-! ### Part 1: Fourier $H^1(\mathbb{R})$ Bound Quantities -/

/-- The $L^2(\mathbb{R})$ norm $\|g\|_2 = (\int_{\mathbb{R}} \|g(t)\|^2\,\mathrm{d}t)^{1/2}$ of a
complex-valued function on $\mathbb{R}$ with respect to Lebesgue measure. -/
noncomputable def l2Norm (g : ℝ → ℂ) : ℝ :=
  ENNReal.toReal (eLpNorm g 2 volume)

theorem l2Norm_def (g : ℝ → ℂ) : l2Norm g = ENNReal.toReal (eLpNorm g 2 volume) := by rfl

@[simp, grind =]
theorem l2Norm_zero : l2Norm (0 : ℝ → ℂ) = 0 := by simp [l2Norm_def]

@[simp, grind =]
theorem l2Norm_neg (g : ℝ → ℂ) : l2Norm (-g) = l2Norm g := by simp [l2Norm_def]

/-- The $L^2(\mathbb{R})$ norm of any function $g : \mathbb{R} \to \mathbb{C}$ is nonnegative. -/
theorem l2Norm_nonneg (g : ℝ → ℂ) : 0 ≤ l2Norm g := ENNReal.toReal_nonneg

/-- Functions on $\mathbb{R}$ that agree almost everywhere have the same $L^2(\mathbb{R})$ norm. -/
theorem l2Norm_congr_ae {g₁ g₂ : ℝ → ℂ} (h : g₁ =ᵐ[volume] g₂) : l2Norm g₁ = l2Norm g₂ := by
  rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae h]

/-- For a square-integrable function $g$, `l2Norm g` coincides with the norm of its $L^2$ class. -/
theorem l2Norm_eq_norm_toLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) : l2Norm g = ‖hg.toLp g‖ :=
  (Lp.norm_toLp g hg).symm

/-- For $g \in L^2(\mathbb{R}, \mathbb{C})$, `l2Norm g ^ 2` equals
$\int_{\mathbb{R}} \|g(t)\|^2\,\mathrm{d}t$. -/
theorem l2Norm_sq_eq_integral_norm_sq {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    l2Norm g ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := by
  rw [l2Norm_eq_norm_toLp hg, hg.norm_toLp_sq]

/-- For $g \in L^2(\mathbb{R}, \mathbb{C})$, `l2Norm g` equals
$(\int_{\mathbb{R}} \|g(t)\|^2\,\mathrm{d}t)^{1/2}$. -/
theorem l2Norm_eq_sqrt_integral_norm_sq {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    l2Norm g = Real.sqrt (∫ t : ℝ, ‖g t‖ ^ 2) := by
  rw [← l2Norm_sq_eq_integral_norm_sq hg, Real.sqrt_sq (l2Norm_nonneg g)]

/-- The parameterized $H^1(\mathbb{R})$ Fourier $L^1$ bound objective
$\sqrt{2c}\,\|g\|_2 + \sqrt{2/c}\,\|dg\|_2$ at scale $c \in \mathbb{R}$. -/
noncomputable def fourierBoundTerm (g dg : ℝ → ℂ) (c : ℝ) : ℝ :=
  Real.sqrt (2 * c) * l2Norm g + Real.sqrt (2 / c) * l2Norm dg

theorem fourierBoundTerm_def (g dg : ℝ → ℂ) (c : ℝ) :
    fourierBoundTerm g dg c = Real.sqrt (2 * c) * l2Norm g + Real.sqrt (2 / c) * l2Norm dg := by
  rfl

@[simp, grind =]
theorem fourierBoundTerm_zero_left (dg : ℝ → ℂ) (c : ℝ) :
    fourierBoundTerm 0 dg c = Real.sqrt (2 / c) * l2Norm dg := by simp [fourierBoundTerm_def]

@[simp, grind =]
theorem fourierBoundTerm_zero_right (g : ℝ → ℂ) (c : ℝ) :
    fourierBoundTerm g 0 c = Real.sqrt (2 * c) * l2Norm g := by simp [fourierBoundTerm_def]

/-- For every scale $c \in \mathbb{R}$, `fourierBoundTerm g dg c` is nonnegative. -/
theorem fourierBoundTerm_nonneg (g dg : ℝ → ℂ) (c : ℝ) : 0 ≤ fourierBoundTerm g dg c := by
  rw [fourierBoundTerm_def]
  exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg g))
    (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg dg))

/-- `fourierBoundTerm` depends on $g$ and $dg$ only through their almost-everywhere classes. -/
theorem fourierBoundTerm_congr_ae {g₁ g₂ dg₁ dg₂ : ℝ → ℂ}
    (hg : g₁ =ᵐ[volume] g₂) (hdg : dg₁ =ᵐ[volume] dg₂) (c : ℝ) :
    fourierBoundTerm g₁ dg₁ c = fourierBoundTerm g₂ dg₂ c := by
  rw [fourierBoundTerm_def, fourierBoundTerm_def, l2Norm_congr_ae hg, l2Norm_congr_ae hdg]

/-- The optimal Bernstein–Carlson $H^1(\mathbb{R})$ Fourier $L^1$ bound
$\inf_{c > 0} (\sqrt{2c}\,\|g\|_2 + \sqrt{2/c}\,\|dg\|_2)$. -/
noncomputable def fourierBoundInf (g dg : ℝ → ℂ) : ℝ :=
  sInf (fourierBoundTerm g dg '' Set.Ioi 0)

theorem fourierBoundInf_def (g dg : ℝ → ℂ) :
    fourierBoundInf g dg = sInf (fourierBoundTerm g dg '' Set.Ioi 0) := by rfl

private lemma bddBelow_fourierBoundTerm_image (g dg : ℝ → ℂ) :
    BddBelow (fourierBoundTerm g dg '' Set.Ioi 0) :=
  ⟨0, by rintro _ ⟨c, -, rfl⟩; exact fourierBoundTerm_nonneg g dg c⟩

/-- `fourierBoundInf g dg` is nonnegative for all $g, dg : \mathbb{R} \to \mathbb{C}$. -/
theorem fourierBoundInf_nonneg (g dg : ℝ → ℂ) : 0 ≤ fourierBoundInf g dg := by
  rw [fourierBoundInf_def]
  exact le_csInf (Set.nonempty_Ioi.image _)
    (by rintro _ ⟨c, -, rfl⟩; exact fourierBoundTerm_nonneg g dg c)

/-- For every $c > 0$, `fourierBoundInf g dg` is bounded above by `fourierBoundTerm g dg c`. -/
theorem fourierBoundInf_le_of_pos {g dg : ℝ → ℂ} {c : ℝ} (hc : 0 < c) :
    fourierBoundInf g dg ≤ fourierBoundTerm g dg c := by
  rw [fourierBoundInf_def]
  exact csInf_le (bddBelow_fourierBoundTerm_image g dg) ⟨c, hc, rfl⟩

/-- A real number $B$ is at most `fourierBoundInf g dg` if and only if it is at most
`fourierBoundTerm g dg c` for every $c > 0$. -/
theorem le_fourierBoundInf_iff {g dg : ℝ → ℂ} {B : ℝ} :
    B ≤ fourierBoundInf g dg ↔ ∀ c : ℝ, 0 < c → B ≤ fourierBoundTerm g dg c := by
  rw [fourierBoundInf_def, le_csInf_iff (bddBelow_fourierBoundTerm_image g dg)
    (Set.nonempty_Ioi.image _)]
  exact ⟨fun h c hc ↦ h _ ⟨c, hc, rfl⟩, by rintro h _ ⟨c, hc, rfl⟩; exact h c hc⟩

/-- `fourierBoundInf` is invariant under almost-everywhere modification of $g$ and $dg$. -/
theorem fourierBoundInf_congr_ae {g₁ g₂ dg₁ dg₂ : ℝ → ℂ}
    (hg : g₁ =ᵐ[volume] g₂) (hdg : dg₁ =ᵐ[volume] dg₂) :
    fourierBoundInf g₁ dg₁ = fourierBoundInf g₂ dg₂ := by
  rw [fourierBoundInf_def, fourierBoundInf_def,
    show fourierBoundTerm g₁ dg₁ = fourierBoundTerm g₂ dg₂ from
      funext fun c ↦ fourierBoundTerm_congr_ae hg hdg c]

/-- Closed-form AM–GM evaluation of `fourierBoundInf`:
$\inf_{c > 0} (\sqrt{2c}\,\|g\|_2 + \sqrt{2/c}\,\|dg\|_2) = 2\sqrt{2\,\|g\|_2\,\|dg\|_2}$. -/
theorem fourierBoundInf_eq_two_mul_sqrt (g dg : ℝ → ℂ) :
    fourierBoundInf g dg = 2 * Real.sqrt (2 * l2Norm g * l2Norm dg) := by
  set A := l2Norm g; set B := l2Norm dg
  have hA : 0 ≤ A := l2Norm_nonneg g
  have hB : 0 ≤ B := l2Norm_nonneg dg
  apply le_antisymm
  · rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · rw [← hA0, mul_zero, zero_mul, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hc : 0 < 2 * (B + 1) ^ 2 / ε ^ 2 := by positivity
      refine (fourierBoundInf_le_of_pos hc).trans ?_
      rw [fourierBoundTerm_def]
      change Real.sqrt (2 * (2 * (B + 1) ^ 2 / ε ^ 2)) * A +
        Real.sqrt (2 / (2 * (B + 1) ^ 2 / ε ^ 2)) * B ≤ ε
      rw [← hA0, mul_zero, zero_add,
        show 2 / (2 * (B + 1) ^ 2 / ε ^ 2) = (ε / (B + 1)) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rcases eq_or_lt_of_le hB with hB0 | hB_pos
      · rw [← hB0, mul_zero, Real.sqrt_zero, mul_zero]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        have hc : 0 < ε ^ 2 / (2 * A ^ 2) := by positivity
        refine (fourierBoundInf_le_of_pos hc).trans ?_
        rw [fourierBoundTerm_def]
        change Real.sqrt (2 * (ε ^ 2 / (2 * A ^ 2))) * A +
          Real.sqrt (2 / (ε ^ 2 / (2 * A ^ 2))) * B ≤ ε
        rw [← hB0, mul_zero, add_zero,
          show 2 * (ε ^ 2 / (2 * A ^ 2)) = (ε / A) ^ 2 by field_simp,
          Real.sqrt_sq (by positivity), div_mul_cancel₀ ε hA_pos.ne']
      · refine (fourierBoundInf_le_of_pos (div_pos hB_pos hA_pos)).trans ?_
        rw [fourierBoundTerm_def]
        change Real.sqrt (2 * (B / A)) * A + Real.sqrt (2 / (B / A)) * B ≤
          2 * Real.sqrt (2 * A * B)
        have h1 : Real.sqrt (2 * (B / A)) * A = Real.sqrt (2 * A * B) := by
          calc Real.sqrt (2 * (B / A)) * A
              = Real.sqrt (2 * (B / A)) * Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hA]
            _ = Real.sqrt (2 * (B / A) * A ^ 2) := (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt (2 * A * B) := by congr 1; field_simp
        have h2 : Real.sqrt (2 / (B / A)) * B = Real.sqrt (2 * A * B) := by
          calc Real.sqrt (2 / (B / A)) * B
              = Real.sqrt (2 / (B / A)) * Real.sqrt (B ^ 2) := by rw [Real.sqrt_sq hB]
            _ = Real.sqrt (2 / (B / A) * B ^ 2) := (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt (2 * A * B) := by congr 1; field_simp
        linarith
  · refine le_fourierBoundInf_iff.mpr fun c hc ↦ ?_
    rw [fourierBoundTerm_def]
    change 2 * Real.sqrt (2 * A * B) ≤ Real.sqrt (2 * c) * A + Real.sqrt (2 / c) * B
    have hprod : Real.sqrt (2 * c) * Real.sqrt (2 / c) = 2 := by
      rw [← Real.sqrt_mul (by positivity), show (2 * c) * (2 / c) = 2 ^ 2 by field_simp,
        Real.sqrt_sq zero_le_two]
    have hsq : (2 * Real.sqrt (2 * A * B)) ^ 2 ≤
        (Real.sqrt (2 * c) * A + Real.sqrt (2 / c) * B) ^ 2 := by
      have hdiff : 0 ≤ (Real.sqrt (2 * c) * A - Real.sqrt (2 / c) * B) ^ 2 := sq_nonneg _
      have hlhs : (2 * Real.sqrt (2 * A * B)) ^ 2 = 8 * A * B := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hrhs : (Real.sqrt (2 * c) * A + Real.sqrt (2 / c) * B) ^ 2 -
          (Real.sqrt (2 * c) * A - Real.sqrt (2 / c) * B) ^ 2 = 8 * A * B := by
        linear_combination 4 * A * B * hprod
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA) (mul_nonneg (Real.sqrt_nonneg _) hB))
      (by rwa [← sq, ← sq])

@[simp, grind =]
theorem fourierBoundInf_zero_left (dg : ℝ → ℂ) : fourierBoundInf 0 dg = 0 := by
  simp [fourierBoundInf_eq_two_mul_sqrt]

@[simp, grind =]
theorem fourierBoundInf_zero_right (g : ℝ → ℂ) : fourierBoundInf g 0 = 0 := by
  simp [fourierBoundInf_eq_two_mul_sqrt]

/-- The optimal Bernstein–Carlson $H^1(\mathbb{R})$ Fourier $L^1$ bound for a real-valued
function $g : \mathbb{R} \to \mathbb{R}$, using its canonical derivative $\mathrm{deriv}\,g$. -/
noncomputable def realFourierBoundInf (g : ℝ → ℝ) : ℝ :=
  fourierBoundInf (fun t ↦ (g t : ℂ)) (fun t ↦ ((deriv g t : ℝ) : ℂ))

theorem realFourierBoundInf_def (g : ℝ → ℝ) :
    realFourierBoundInf g =
      fourierBoundInf (fun t ↦ (g t : ℂ)) (fun t ↦ ((deriv g t : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem realFourierBoundInf_zero : realFourierBoundInf 0 = 0 := by
  rw [realFourierBoundInf_def, show (fun t : ℝ ↦ ((0 : ℝ → ℝ) t : ℂ)) = 0 by ext; simp,
    fourierBoundInf_zero_left]

/-- `realFourierBoundInf g` is nonnegative for every $g : \mathbb{R} \to \mathbb{R}$. -/
theorem realFourierBoundInf_nonneg (g : ℝ → ℝ) : 0 ≤ realFourierBoundInf g := by
  rw [realFourierBoundInf_def]; exact fourierBoundInf_nonneg _ _

/-- `realFourierBoundInf` agrees on real functions whose values and canonical derivatives agree
almost everywhere. -/
theorem realFourierBoundInf_congr_ae {g₁ g₂ : ℝ → ℝ}
    (hg : g₁ =ᵐ[volume] g₂) (hdg : deriv g₁ =ᵐ[volume] deriv g₂) :
    realFourierBoundInf g₁ = realFourierBoundInf g₂ := by
  rw [realFourierBoundInf_def, realFourierBoundInf_def]
  exact fourierBoundInf_congr_ae (hg.mono fun _ h ↦ congrArg Complex.ofReal h)
    (hdg.mono fun _ h ↦ congrArg Complex.ofReal h)

/-- Closed-form AM–GM evaluation of `realFourierBoundInf`. -/
theorem realFourierBoundInf_eq_two_mul_sqrt (g : ℝ → ℝ) :
    realFourierBoundInf g =
      2 * Real.sqrt
        (2 * l2Norm (fun t ↦ (g t : ℂ)) * l2Norm (fun t ↦ ((deriv g t : ℝ) : ℂ))) := by
  rw [realFourierBoundInf_def, fourierBoundInf_eq_two_mul_sqrt]

/-- Untruncated extended-nonnegative-real (`ℝ≥0∞`) $H^1(\mathbb{R})$ Fourier $L^1$ bound objective
$\sqrt{2c}\,\|g\|_{L^2} + \sqrt{2/c}\,\|dg\|_{L^2}$ at scale $c \in \mathbb{R}$, avoiding
`ENNReal.toReal` collapse to `0` when $g \notin L^2(\mathbb{R})$ or $dg \notin L^2(\mathbb{R})$. -/
noncomputable def eFourierBoundTerm (g dg : ℝ → ℂ) (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (2 * c)) * eLpNorm g 2 volume +
    ENNReal.ofReal (Real.sqrt (2 / c)) * eLpNorm dg 2 volume

theorem eFourierBoundTerm_def (g dg : ℝ → ℂ) (c : ℝ) :
    eFourierBoundTerm g dg c =
      ENNReal.ofReal (Real.sqrt (2 * c)) * eLpNorm g 2 volume +
        ENNReal.ofReal (Real.sqrt (2 / c)) * eLpNorm dg 2 volume := by rfl

/-- Untruncated extended-nonnegative-real (`ℝ≥0∞`) Bernstein–Carlson $H^1(\mathbb{R})$ Fourier
$L^1$ bound $\inf_{c > 0} (\sqrt{2c}\,\|g\|_{L^2} + \sqrt{2/c}\,\|dg\|_{L^2})$. -/
noncomputable def eFourierBoundInf (g dg : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ c : Set.Ioi (0 : ℝ), eFourierBoundTerm g dg c.1

theorem eFourierBoundInf_def (g dg : ℝ → ℂ) :
    eFourierBoundInf g dg = ⨅ c : Set.Ioi (0 : ℝ), eFourierBoundTerm g dg c.1 := by rfl

/-- Untruncated extended-nonnegative-real (`ℝ≥0∞`) Bernstein–Carlson $H^1(\mathbb{R})$ bound for a
real-valued function $g : \mathbb{R} \to \mathbb{R}$ and its canonical derivative
$\mathrm{deriv}\,g$. -/
noncomputable def eRealFourierBoundInf (g : ℝ → ℝ) : ℝ≥0∞ :=
  eFourierBoundInf (fun t ↦ (g t : ℂ)) (fun t ↦ ((deriv g t : ℝ) : ℂ))

theorem eRealFourierBoundInf_def (g : ℝ → ℝ) :
    eRealFourierBoundInf g =
      eFourierBoundInf (fun t ↦ (g t : ℂ)) (fun t ↦ ((deriv g t : ℝ) : ℂ)) := by rfl

/-- When both $g$ and $dg$ belong to $L^2(\mathbb{R}, \mathbb{C})$, the untruncated `ℝ≥0∞` bound
`eFourierBoundInf g dg` equals `ENNReal.ofReal (fourierBoundInf g dg)` (and in particular is
strictly finite). -/
theorem eFourierBoundInf_eq_ofReal_fourierBoundInf {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) :
    eFourierBoundInf g dg = ENNReal.ofReal (fourierBoundInf g dg) := by
  have hterm : ∀ c : ℝ, eFourierBoundTerm g dg c = ENNReal.ofReal (fourierBoundTerm g dg c) :=
    fun c ↦ by
      rw [eFourierBoundTerm_def, fourierBoundTerm_def, ENNReal.ofReal_add
        (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg g))
        (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg dg)),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        l2Norm_def, l2Norm_def, ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
        ENNReal.ofReal_toReal hdg.eLpNorm_ne_top]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨y, ⟨c, hc, rfl⟩, hy⟩ := exists_lt_of_csInf_lt
      (Set.nonempty_Ioi.image (fourierBoundTerm g dg))
      (lt_add_of_pos_right (fourierBoundInf g dg) (by exact_mod_cast hε))
    calc eFourierBoundInf g dg
        ≤ eFourierBoundTerm g dg c := by
          rw [eFourierBoundInf_def]
          exact iInf_le (fun s : Set.Ioi (0 : ℝ) ↦ eFourierBoundTerm g dg s.1) ⟨c, hc⟩
      _ = ENNReal.ofReal (fourierBoundTerm g dg c) := hterm c
      _ ≤ ENNReal.ofReal (fourierBoundInf g dg + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hy.le
      _ = ENNReal.ofReal (fourierBoundInf g dg) + ε := by
          rw [ENNReal.ofReal_add (fourierBoundInf_nonneg g dg) ε.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
  · rw [eFourierBoundInf_def]
    exact le_iInf fun c ↦ (ENNReal.ofReal_le_ofReal (fourierBoundInf_le_of_pos c.2)).trans_eq
      (hterm c.1).symm

/-- When $g$ and $\mathrm{deriv}\,g$ belong to $L^2(\mathbb{R})$, `eRealFourierBoundInf g` equals
`ENNReal.ofReal (realFourierBoundInf g)`. -/
theorem eRealFourierBoundInf_eq_ofReal_realFourierBoundInf {g : ℝ → ℝ}
    (hg : MemLp (fun t ↦ (g t : ℂ)) 2 volume)
    (hdg : MemLp (fun t ↦ ((deriv g t : ℝ) : ℂ)) 2 volume) :
    eRealFourierBoundInf g = ENNReal.ofReal (realFourierBoundInf g) :=
  eFourierBoundInf_eq_ofReal_fourierBoundInf hg hdg

/-- If $\|g\|_{L^2} = \infty$ (`eLpNorm g 2 volume = ⊤`), then `eFourierBoundInf g dg = ⊤` for
every $dg$ (whereas `l2Norm g` collapses `⊤` to `0` via `ENNReal.toReal`). -/
theorem eFourierBoundInf_eq_top_of_eLpNorm_eq_top_left {g dg : ℝ → ℂ}
    (hg : eLpNorm g 2 volume = ⊤) :
    eFourierBoundInf g dg = ⊤ := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  rw [eFourierBoundInf_def, eq_top_iff]
  refine le_iInf fun c ↦ ?_
  rw [eFourierBoundTerm_def]
  refine le_trans ?_ le_self_add
  have hc_pos : 0 < Real.sqrt (2 * c.1) := Real.sqrt_pos.mpr (mul_pos zero_lt_two c.2)
  rw [hg, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']

/-- For any function $g : \mathbb{R} \to \mathbb{R}$ failing to lie in $L^2(\mathbb{R})$, the
untruncated $H^1(\mathbb{R})$ bound `eRealFourierBoundInf g` equals `⊤`. -/
theorem eRealFourierBoundInf_eq_top_of_not_memLp {g : ℝ → ℝ}
    (hg : ¬ MemLp (fun t ↦ (g t : ℂ)) 2 volume) :
    eRealFourierBoundInf g = ⊤ :=
  eFourierBoundInf_eq_top_of_eLpNorm_eq_top_left (top_unique (not_lt.mp (memLp_iff.not.mp hg)))

/-! ### Part 2: $H^1(\mathbb{R})$ Fourier $L^1$ Bound and Pointwise Synthesis Inversion -/

/-- The unitary angular-frequency $L^2(\mathbb{R})$ Fourier transform
$\tilde{g}_{\mathrm{unit}}(s) = (2\pi)^{-1/2} (\mathcal{F}g)(s / (2\pi))$ of $g \in L^2$. -/
noncomputable def unitaryFourierL2 {g : ℝ → ℂ} (hg : MemLp g 2 volume) (s : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi))⁻¹ •
    ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) (s / (2 * Real.pi))

theorem unitaryFourierL2_def {g : ℝ → ℂ} (hg : MemLp g 2 volume) (s : ℝ) :
    unitaryFourierL2 hg s =
      (Real.sqrt (2 * Real.pi))⁻¹ •
        ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) (s / (2 * Real.pi)) := by rfl

/-- The angular-frequency Fourier synthesis density
$\tilde{g}_{\mathrm{syn}}(s) = (2\pi)^{-1} (\mathcal{F}g)(s / (2\pi))$, normalized so that
$g(t) = \int_{\mathbb{R}} \tilde{g}_{\mathrm{syn}}(s)\,e^{i t s}\,\mathrm{d}s$. -/
noncomputable def fourierSynthesisDensity {g : ℝ → ℂ} (hg : MemLp g 2 volume) (s : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ •
    ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) (s / (2 * Real.pi))

theorem fourierSynthesisDensity_def {g : ℝ → ℂ} (hg : MemLp g 2 volume) (s : ℝ) :
    fourierSynthesisDensity hg s =
      (2 * Real.pi)⁻¹ •
        ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) (s / (2 * Real.pi)) := by rfl

/-- `fourierSynthesisDensity` equals $(2\pi)^{-1/2}$ times `unitaryFourierL2`. -/
@[grind =]
theorem fourierSynthesisDensity_eq_smul_unitaryFourierL2 {g : ℝ → ℂ}
    (hg : MemLp g 2 volume) (s : ℝ) :
    fourierSynthesisDensity hg s = (Real.sqrt (2 * Real.pi))⁻¹ • unitaryFourierL2 hg s := by
  rw [fourierSynthesisDensity_def, unitaryFourierL2_def, smul_smul, ← mul_inv,
    ← sq, Real.sq_sqrt Real.two_pi_pos.le]

private lemma eLpNorm_comp_div_two_pi (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun s : ℝ ↦ f (s / (2 * Real.pi))) p volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / p.toReal)) * eLpNorm f p volume := by
  simpa only [smul_eq_mul, inv_mul_eq_div, Module.finrank_self, Nat.cast_one,
    abs_of_pos Real.two_pi_pos] using
    Measure.eLpNorm_comp_inv_smul (volume : Measure ℝ) f Real.two_pi_pos.ne' p

/-- For $g \in L^2(\mathbb{R}, \mathbb{C})$, `unitaryFourierL2 hg` belongs to
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_unitaryFourierL2 {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (unitaryFourierL2 hg) 2 volume := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg.toLp g)
  have hcomp : MemLp (fun s : ℝ ↦ F (s / (2 * Real.pi))) 2 volume := by
    rw [memLp_iff, eLpNorm_comp_div_two_pi]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top F)
  have hsmul : MemLp (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ • F (s / (2 * Real.pi))) 2 volume :=
    hcomp.const_smul (Real.sqrt (2 * Real.pi))⁻¹
  exact hsmul.ae_eq (Eventually.of_forall fun s ↦ (unitaryFourierL2_def hg s).symm)

/-- Plancherel identity for `unitaryFourierL2`: $\|\tilde{g}_{\mathrm{unit}}\|_2 = \|g\|_2$. -/
@[simp, grind =]
theorem l2Norm_unitaryFourierL2 {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    l2Norm (unitaryFourierL2 hg) = l2Norm g := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg.toLp g)
  have heq : unitaryFourierL2 hg =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) • fun s : ℝ ↦ F (s / (2 * Real.pi)) :=
    funext (unitaryFourierL2_def hg)
  rw [l2Norm_def, heq, eLpNorm_const_smul, eLpNorm_comp_div_two_pi, ENNReal.toReal_mul,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow,
    inv_mul_cancel_left₀ (by positivity), ← Lp.norm_def, Lp.norm_fourier_eq,
    l2Norm_eq_norm_toLp hg]

/-- For $g \in L^2(\mathbb{R}, \mathbb{C})$, `fourierSynthesisDensity hg` belongs to
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_fourierSynthesisDensity {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fourierSynthesisDensity hg) 2 volume := by
  have h : MemLp ((Real.sqrt (2 * Real.pi))⁻¹ • unitaryFourierL2 hg) 2 volume :=
    (memLp_unitaryFourierL2 hg).const_smul (Real.sqrt (2 * Real.pi))⁻¹
  exact h.ae_eq (Eventually.of_forall fun s ↦
    (fourierSynthesisDensity_eq_smul_unitaryFourierL2 hg s).symm)

private lemma intervalIntegrable_of_memLp_two {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    (((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)

private lemma intervalIntegral_eq_sub_of_hasDerivAt_l2 {g dg : ℝ → ℂ}
    (hdg : MemLp dg 2 volume) (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) (a b : ℝ) :
    g b - g a = ∫ t in a..b, dg t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (intervalIntegrable_of_memLp_two hdg a b)).symm

/-- Any function $g : \mathbb{R} \to \mathbb{C}$ satisfying
$g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ with $dg \in L^2(\mathbb{R}, \mathbb{C})$ is continuous
on $\mathbb{R}$. -/
theorem continuous_of_intervalIntegral_eq_sub {g dg : ℝ → ℂ}
    (hdg : MemLp dg 2 volume) (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    Continuous g := by
  rw [show g = fun t ↦ g 0 + ∫ s in (0 : ℝ)..t, dg s from
    funext fun t ↦ eq_add_of_sub_eq' (hftc 0 t)]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (intervalIntegrable_of_memLp_two hdg) 0)

private lemma norm_le_linear_of_intervalIntegral_eq_sub {g dg : ℝ → ℂ}
    (hdg : MemLp dg 2 volume) (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖g t‖ ≤ C * (1 + ‖t‖) := by
  have hdg2 : Integrable (fun s : ℝ ↦ ‖dg s‖ ^ 2) volume := hdg.integrable_norm_pow two_ne_zero
  set E := ∫ s : ℝ, ‖dg s‖ ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨‖g 0‖ + E + 1, by positivity, fun t ↦ ?_⟩
  have hsub_norm : ‖g t - g 0‖ = ‖∫ s in (min 0 t)..(max 0 t), dg s‖ := by
    rcases le_total 0 t with ht | ht
    · rw [min_eq_left ht, max_eq_right ht, ← hftc 0 t]
    · rw [min_eq_right ht, max_eq_left ht, ← hftc t 0, norm_sub_rev]
  have hint_dom : IntervalIntegrable (fun s : ℝ ↦ 1 + ‖dg s‖ ^ 2) volume (min 0 t) (max 0 t) :=
    (intervalIntegrable_const (μ := volume)).add hdg2.intervalIntegrable
  have hstep1 : ‖g t - g 0‖ ≤ ∫ s in (min 0 t)..(max 0 t), (1 + ‖dg s‖ ^ 2) := by
    rw [hsub_norm]
    refine (intervalIntegral.norm_integral_le_integral_norm min_le_max).trans ?_
    refine intervalIntegral.integral_mono_on min_le_max
      ((intervalIntegrable_of_memLp_two hdg _ _).norm) hint_dom fun s _ ↦ ?_
    nlinarith [sq_nonneg (‖dg s‖ - 1), norm_nonneg (dg s)]
  rw [intervalIntegral.integral_add intervalIntegrable_const hdg2.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_of_le min_le_max] at hstep1
  have hset_le : ∫ s in Ioc (min 0 t) (max 0 t), ‖dg s‖ ^ 2 ≤ E :=
    setIntegral_le_integral hdg2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hmax_min : max 0 t - min 0 t = ‖t‖ := by
    rw [Real.norm_eq_abs]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht, min_eq_left ht, sub_zero, abs_of_nonneg ht]
    · rw [max_eq_left ht, min_eq_right ht, zero_sub, abs_of_nonpos ht]
  have hnorm_g : ‖g t‖ ≤ ‖g 0‖ + ‖g t - g 0‖ := by
    simpa [add_sub_cancel] using norm_add_le (g 0) (g t - g 0)
  rw [hmax_min] at hstep1
  nlinarith [norm_nonneg t, norm_nonneg (g 0)]

private lemma integral_mul_eq_neg_integral_mul_lineDeriv_of_ftc {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, dg t * ψ t = -∫ t : ℝ, g t * ∂_{(1 : ℝ)} ψ t := by
  have hloc := hdg.locallyIntegrable (by norm_num)
  have hint_mul {f : ℝ → ℂ} (hf : MemLp f 2 volume) (φ : 𝓢(ℝ, ℂ)) :
      Integrable (fun t : ℝ ↦ f t * φ t) volume :=
    (memLp_one_iff_integrable.mp (hf.smul (φ.memLp 2 volume))).congr
      (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul])
  have hint_dgψ := hint_mul hdg ψ
  have hint_gdψ := hint_mul hg (∂_{(1 : ℝ)} ψ)
  have hg_prim : ∀ t : ℝ, g t = g 0 + ∫ s in (0 : ℝ)..t, dg s :=
    fun t ↦ eq_add_of_sub_eq' (hftc 0 t)
  have hae_deriv_g : ∀ᵐ t : ℝ, HasDerivAt g (dg t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
    have h0 := (hasDerivAt_const t (g 0)).add (ht 0)
    rw [zero_add] at h0
    exact h0.congr_of_eventuallyEq (Eventually.of_forall hg_prim)
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt (ψ : ℝ → ℂ) (∂_{(1 : ℝ)} ψ t) t := fun t ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact ((ψ.smooth 1).differentiable one_ne_zero t).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_id t)
  have hibp : ∀ R : ℝ, 0 < R →
      ∫ t in (-R)..R, g t * ∂_{(1 : ℝ)} ψ t =
        g R * ψ R - g (-R) * ψ (-R) - ∫ t in (-R)..R, dg t * ψ t := fun R hR ↦ by
    have h0_mem : (0 : ℝ) ∈ uIcc (-R) R := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    have hg_ac : AbsolutelyContinuousOnInterval g (-R) R := by
      have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ g 0) (-R) R :=
        (LipschitzWith.const (g 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      have hi := (intervalIntegrable_of_memLp_two hdg (-R) R
        ).absolutelyContinuousOnInterval_intervalIntegral' h0_mem
      exact (hc.add hi).congr fun t _ ↦ (hg_prim t).symm
    have hψ_ac : AbsolutelyContinuousOnInterval (ψ : ℝ → ℂ) (-R) R :=
      ((ψ.smooth 1).contDiffOn (s := uIcc (-R) R)).absolutelyContinuousOnInterval
    exact hg_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hψ_ac
      (hae_deriv_g.mono fun t ht _ ↦ ht) (Eventually.of_forall fun t _ ↦ hderiv_ψ t)
  obtain ⟨C, hC_nn, hC⟩ := norm_le_linear_of_intervalIntegral_eq_sub hdg hftc
  set M₂ : ℝ := 2 ^ 2 * (Finset.Iic (2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hprod_bound (x : ℝ) : ‖g x * ψ x‖ ≤ C * M₂ / (1 + ‖x‖) := by
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have hdec := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) le_rfl le_rfl x
    rw [norm_iteratedFDeriv_zero] at hdec
    rw [norm_mul, le_div_iff₀ h1x]
    calc ‖g x‖ * ‖ψ x‖ * (1 + ‖x‖)
        ≤ C * (1 + ‖x‖) * ‖ψ x‖ * (1 + ‖x‖) := by gcongr; exact hC x
      _ = C * ((1 + ‖x‖) ^ 2 * ‖ψ x‖) := by ring
      _ ≤ C * M₂ := by gcongr
  have hinv : Tendsto (fun x : ℝ ↦ C * M₂ / (1 + x)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id)
  have hlim_pos : Tendsto (fun x : ℝ ↦ g x * ψ x) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa [Real.norm_of_nonneg hx] using hprod_bound x
  have hlim_neg : Tendsto (fun x : ℝ ↦ g (-x) * ψ (-x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa [norm_neg, Real.norm_of_nonneg hx] using hprod_bound (-x)
  have hlim_lhs := intervalIntegral_tendsto_integral hint_gdψ tendsto_neg_atTop_atBot tendsto_id
  have hlim_rhs : Tendsto
      (fun R : ℝ ↦ g R * ψ R - g (-R) * ψ (-R) - ∫ t in (-R)..R, dg t * ψ t)
      atTop (𝓝 (0 - 0 - ∫ t : ℝ, dg t * ψ t)) :=
    (hlim_pos.sub hlim_neg).sub
      (intervalIntegral_tendsto_integral hint_dgψ tendsto_neg_atTop_atBot tendsto_id)
  have heq := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (hibp R hR).symm))
  simp only [sub_zero, zero_sub] at heq
  exact neg_eq_iff_eq_neg.mp heq.symm

/-- **Distributional derivative Plancherel multiplier on $\mathbb{R}$**: if
$g, dg \in L^2(\mathbb{R}, \mathbb{C})$ satisfy $g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ for all
$a, b \in \mathbb{R}$, then $\mathcal{F}(dg)(\xi) = 2\pi i \xi (\mathcal{F}g)(\xi)$ almost
everywhere on $\mathbb{R}$. -/
theorem coeFn_fourier_toLp_of_intervalIntegral_eq_sub {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    ⇑(𝓕 (hdg.toLp dg) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
  have hloc : LocallyIntegrable
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    ((Lp.memLp (𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable
      (by norm_num)).continuous_mul (by fun_prop)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun φ ↦ ?_
  have htemp : (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ))).HasTemperateGrowth := by fun_prop
  set ψ : 𝓢(ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ))) φ
  have h3 : -∂_{(1 : ℝ)} (𝓕 φ) = 𝓕 ψ := by
    have hneg : -(∂_{(1 : ℝ)} (𝓕 φ)) =
        𝓕 ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) φ) := by
      rw [SchwartzMap.lineDerivOp_fourier_eq φ (1 : ℝ), ← FourierTransform.fourier_neg,
        neg_smul, neg_neg]
    rw [hneg]; congr 1; ext ξ
    simp only [ψ, smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply htemp,
      SchwartzMap.smulLeftCLM_apply_apply
        (show (inner ℝ · (1 : ℝ) : ℝ → ℝ).HasTemperateGrowth by fun_prop),
      Complex.real_smul]
    simp [RCLike.inner_apply]; ring
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  calc ∫ t : ℝ, 𝓕 φ t • (hdg.toLp dg) t
      = ∫ t : ℝ, dg t * 𝓕 φ t := integral_congr_ae (hdg.coeFn_toLp.mono fun t ht ↦ by
          dsimp only; rw [ht, smul_eq_mul, mul_comm])
    _ = -∫ t : ℝ, g t * ∂_{(1 : ℝ)} (𝓕 φ) t :=
        integral_mul_eq_neg_integral_mul_lineDeriv_of_ftc hg hdg hftc (𝓕 φ)
    _ = ∫ t : ℝ, 𝓕 ψ t • (hg.toLp g) t := by
        rw [← integral_neg]
        refine integral_congr_ae (hg.coeFn_toLp.mono fun t ht ↦ ?_)
        have hpt : -(∂_{(1 : ℝ)} (𝓕 φ)) t = 𝓕 ψ t := congrFun (congrArg DFunLike.coe h3) t
        dsimp only; rw [ht, smul_eq_mul, ← mul_neg, hpt, mul_comm]
    _ = ((𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ψ := by
        rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
          Lp.toTemperedDistribution_apply]
    _ = ∫ ξ : ℝ, φ ξ • ((2 * Real.pi * Complex.I * (ξ : ℂ)) *
          ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ) := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul]; ring

/-- Frequency-moment Plancherel identity for `unitaryFourierL2`: if
$g, dg \in L^2(\mathbb{R}, \mathbb{C})$ satisfy $g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$, then
$s \mapsto s\,\tilde{g}_{\mathrm{unit}}(s)$ belongs to $L^2(\mathbb{R}, \mathbb{C})$ with
$\|s\,\tilde{g}_{\mathrm{unit}}(s)\|_2 = \|dg\|_2$. -/
theorem l2Norm_mul_unitaryFourierL2 {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    MemLp (fun s : ℝ ↦ (s : ℂ) * unitaryFourierL2 hg s) 2 volume ∧
      l2Norm (fun s : ℝ ↦ (s : ℂ) * unitaryFourierL2 hg s) = l2Norm dg := by
  have hae_xi := coeFn_fourier_toLp_of_intervalIntegral_eq_sub hg hdg hftc
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero Real.two_pi_pos.ne')
  have hae_s : unitaryFourierL2 hdg =ᵐ[volume]
      fun s : ℝ ↦ Complex.I * ((s : ℂ) * unitaryFourierL2 hg s) := by
    filter_upwards [hqmp.ae_eq_comp hae_xi] with s hs
    dsimp only [Function.comp_apply] at hs ⊢
    rw [unitaryFourierL2_def, unitaryFourierL2_def]
    have hs' : ⇑(𝓕 (hdg.toLp dg) : Lp ℂ 2 (volume : Measure ℝ)) (s / (2 * Real.pi)) =
        (2 * Real.pi * Complex.I * ((s / (2 * Real.pi) : ℝ) : ℂ)) *
          ⇑(𝓕 (hg.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) (s / (2 * Real.pi)) := by
      simpa only [smul_eq_mul, inv_mul_eq_div] using hs
    rw [hs', Complex.real_smul, Complex.real_smul]
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hpi]
  have hae_su : (fun s : ℝ ↦ (s : ℂ) * unitaryFourierL2 hg s) =ᵐ[volume]
      ((-Complex.I) • unitaryFourierL2 hdg) := by
    filter_upwards [hae_s] with s hs
    rw [Pi.smul_apply, hs, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hsmul : MemLp ((-Complex.I) • unitaryFourierL2 hdg) 2 volume :=
    (memLp_unitaryFourierL2 hdg).const_smul (-Complex.I)
  refine ⟨hsmul.ae_eq hae_su.symm, ?_⟩
  rw [l2Norm_congr_ae hae_su, l2Norm_def, eLpNorm_const_smul, eNorm_neg,
    show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one],
    one_mul, ← l2Norm_def, l2Norm_unitaryFourierL2 hdg]

private lemma integrableOn_inv_sq_compl_Icc {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ (|s|⁻¹) ^ 2) ((Set.Icc (-c) c)ᶜ) volume ∧
      ∫ s in (Set.Icc (-c) c)ᶜ, (|s|⁻¹) ^ 2 = 2 / c := by
  have hcompl : (Set.Icc (-c) c)ᶜ = Set.Iio (-c) ∪ Set.Ioi c := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or,
      not_le]
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hs1 hs2; linarith
  have h_ioi_eq : EqOn (fun s : ℝ ↦ (|s|⁻¹) ^ 2) (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Set.Ioi c) := by
    intro s hs; have hs_pos : 0 < s := hc.trans hs; dsimp only
    rw [abs_of_pos hs_pos, inv_pow, ← Real.rpow_natCast s 2, ← Real.rpow_neg hs_pos.le]; norm_num
  have hint_ioi : IntegrableOn (fun s : ℝ ↦ (|s|⁻¹) ^ 2) (Set.Ioi c) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).congr_fun
      h_ioi_eq.symm measurableSet_Ioi
  have hval_ioi : ∫ s in Set.Ioi c, (|s|⁻¹) ^ 2 = c⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_ioi_eq,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc]
    norm_num [Real.rpow_neg_one]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi c) = Set.Iio (-c) := by ext s; simp
  have hint_iio : IntegrableOn (fun s : ℝ ↦ (|s|⁻¹) ^ 2) (Set.Iio (-c)) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (|-s|⁻¹) ^ 2) ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi c) volume :=
      (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_ioi
    rw [hpre] at h1
    exact h1.congr_fun (fun _ _ ↦ by simp) measurableSet_Iio
  have hval_iio : ∫ s in Set.Iio (-c), (|s|⁻¹) ^ 2 = c⁻¹ := by
    have h := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun s : ℝ ↦ (|s|⁻¹) ^ 2) (Set.Ioi c)
    rw [hpre] at h
    calc ∫ s in Set.Iio (-c), (|s|⁻¹) ^ 2
        = ∫ s in Set.Iio (-c), (|-s|⁻¹) ^ 2 := by simp only [abs_neg]
      _ = c⁻¹ := h.trans hval_ioi
  rw [hcompl]
  exact ⟨hint_iio.union hint_ioi, by
    rw [setIntegral_union hdisj measurableSet_Ioi hint_iio hint_ioi, hval_iio, hval_ioi]; ring⟩

/-- **Optimal $H^1(\mathbb{R})$ Fourier $L^1$ bound**: if $g, dg \in L^2(\mathbb{R}, \mathbb{C})$
satisfy $g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ for all $a, b \in \mathbb{R}$, then the unitary
Fourier transform `unitaryFourierL2 hg` is integrable on $\mathbb{R}$ and satisfies
$\int_{\mathbb{R}} \|\tilde{g}_{\mathrm{unit}}(s)\|\,\mathrm{d}s \le
\inf_{c > 0} (\sqrt{2c}\,\|g\|_2 + \sqrt{2/c}\,\|dg\|_2)$. -/
theorem lemma3_unitaryFourierL2_l1_bound {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    Integrable (unitaryFourierL2 hg) volume ∧
      ∫ s : ℝ, ‖unitaryFourierL2 hg s‖ ≤ fourierBoundInf g dg := by
  set u := unitaryFourierL2 hg
  have hu₂ : MemLp u 2 volume := memLp_unitaryFourierL2 hg
  obtain ⟨hsu₂, hl2_su⟩ := l2Norm_mul_unitaryFourierL2 hg hdg hftc
  have hbound_at (c : ℝ) (hc : 0 < c) :
      Integrable u volume ∧ ∫ s : ℝ, ‖u s‖ ≤ fourierBoundTerm g dg c := by
    set K := Set.Icc (-c) c
    have hK_meas : MeasurableSet K := measurableSet_Icc
    have hK_vol : volume K = ENNReal.ofReal (2 * c) := by rw [Real.volume_Icc]; congr 1; ring
    have hK_fin : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr (by rw [hK_vol]; exact ENNReal.ofReal_ne_top)
    have hu_K : MemLp u 2 (volume.restrict K) := hu₂.restrict K
    have hint_K : IntegrableOn u K volume := hu_K.integrable one_le_two
    have hle_K : ∫ s in K, ‖u s‖ ≤ Real.sqrt (2 * c) * l2Norm g := by
      have h1 := hu_K.integral_norm_le_mul_eLpNorm one_le_two
      have hm : ((volume.restrict K) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
          Real.sqrt (2 * c) := by
        rw [Measure.restrict_apply_univ, hK_vol, ENNReal.toReal_ofNat,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity),
          Real.sqrt_eq_rpow]
      have he : (eLpNorm u 2 (volume.restrict K)).toReal ≤ l2Norm g := by
        rw [← l2Norm_unitaryFourierL2 hg, l2Norm_def]
        exact ENNReal.toReal_mono hu₂.eLpNorm_ne_top
          (eLpNorm_mono_measure u Measure.restrict_le_self)
      rw [hm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
    obtain ⟨hw_sq_int, hw_sq_val⟩ := integrableOn_inv_sq_compl_Icc hc
    have hw₂' : MemLp (fun s : ℝ ↦ |s|⁻¹) 2 (volume.restrict Kᶜ) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr hw_sq_int
    have hsu_norm : MemLp (fun s : ℝ ↦ ‖(s : ℂ) * u s‖) 2 (volume.restrict Kᶜ) :=
      (hsu₂.restrict Kᶜ).norm
    have hv₂' : MemLp (fun s : ℝ ↦ |s| * ‖u s‖) 2 (volume.restrict Kᶜ) :=
      hsu_norm.ae_eq (Eventually.of_forall fun s ↦ by simp)
    have hw₂ : MemLp (fun s : ℝ ↦ |s|⁻¹) (ENNReal.ofReal 2) (volume.restrict Kᶜ) := by
      rwa [show ENNReal.ofReal 2 = 2 by norm_num]
    have hv₂ : MemLp (fun s : ℝ ↦ |s| * ‖u s‖) (ENNReal.ofReal 2) (volume.restrict Kᶜ) := by
      rwa [show ENNReal.ofReal 2 = 2 by norm_num]
    have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict Kᶜ)
      Real.HolderConjugate.two_two hw₂ hv₂
    have heq_Kc : EqOn (fun s : ℝ ↦ ‖|s|⁻¹‖ * ‖|s| * ‖u s‖‖) (fun s : ℝ ↦ ‖u s‖) Kᶜ := by
      intro s hs; dsimp only
      have hs0 : s ≠ 0 := fun h0 ↦ hs (by simp [K, h0, hc.le])
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg s)),
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg s) (norm_nonneg (u s))),
        ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs0), one_mul]
    have hint_Kc : IntegrableOn u Kᶜ volume := by
      have hprod : IntegrableOn (fun s : ℝ ↦ (|s| * ‖u s‖) * |s|⁻¹) Kᶜ volume :=
        memLp_one_iff_integrable.mp (MemLp.mul (p := 2) (q := 2) hv₂' hw₂')
      refine (integrable_norm_iff hu₂.aestronglyMeasurable.restrict).mp
        (hprod.congr_fun (fun s hs ↦ ?_) hK_meas.compl)
      have hs0 : s ≠ 0 := fun h0 ↦ hs (by simp [K, h0, hc.le])
      dsimp only; rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs0), one_mul]
    have hint_u : Integrable u volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self K]; exact hint_K.union hint_Kc
    have hle_Kc : ∫ s in Kᶜ, ‖u s‖ ≤ Real.sqrt (2 / c) * l2Norm dg := by
      rw [← setIntegral_congr_fun hK_meas.compl heq_Kc]
      refine hcs.trans ?_
      have hfactor1 : (∫ s in Kᶜ, ‖|s|⁻¹‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (2 / c) := by
        rw [← Real.sqrt_eq_rpow, ← hw_sq_val]; congr 1
        exact setIntegral_congr_fun hK_meas.compl fun s _ ↦ by
          rw [Real.rpow_two, Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg s))]
      have hfactor2 : (∫ s in Kᶜ, ‖|s| * ‖u s‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ l2Norm dg := by
        rw [← Real.sqrt_eq_rpow, ← hl2_su, l2Norm_eq_sqrt_integral_norm_sq hsu₂]
        refine Real.sqrt_le_sqrt ?_
        rw [show (fun s : ℝ ↦ ‖|s| * ‖u s‖‖ ^ (2 : ℝ)) = fun s : ℝ ↦ ‖(s : ℂ) * u s‖ ^ 2 by
          ext s; rw [Real.rpow_two,
            Real.norm_of_nonneg (mul_nonneg (abs_nonneg s) (norm_nonneg (u s))),
            norm_mul, Complex.norm_real, Real.norm_eq_abs]]
        exact setIntegral_le_integral (hsu₂.integrable_norm_pow two_ne_zero)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rw [hfactor1]; exact mul_le_mul_of_nonneg_left hfactor2 (Real.sqrt_nonneg _)
    refine ⟨hint_u, ?_⟩
    rw [← integral_add_compl hK_meas hint_u.norm, fourierBoundTerm_def]
    exact add_le_add hle_K hle_Kc
  exact ⟨(hbound_at 1 zero_lt_one).1, le_fourierBoundInf_iff.mpr fun c hc ↦ (hbound_at c hc).2⟩

/-- Integrability of `unitaryFourierL2 hg` under the interval fundamental theorem of calculus. -/
theorem integrable_unitaryFourierL2 {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    Integrable (unitaryFourierL2 hg) volume :=
  (lemma3_unitaryFourierL2_l1_bound hg hdg hftc).1

/-- Integrability of `unitaryFourierL2 hg` when $g$ has pointwise derivative $dg$ everywhere. -/
theorem integrable_unitaryFourierL2_of_hasDerivAt {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) :
    Integrable (unitaryFourierL2 hg) volume :=
  integrable_unitaryFourierL2 hg hdg (intervalIntegral_eq_sub_of_hasDerivAt_l2 hdg hderiv)

/-- **Optimal $H^1(\mathbb{R})$ Fourier $L^1$ bound** for everywhere differentiable $g \in L^2$ with
$dg \in L^2$. -/
theorem lemma3_unitaryFourierL2_l1_bound_of_hasDerivAt {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) :
    Integrable (unitaryFourierL2 hg) volume ∧
      ∫ s : ℝ, ‖unitaryFourierL2 hg s‖ ≤ fourierBoundInf g dg :=
  lemma3_unitaryFourierL2_l1_bound hg hdg (intervalIntegral_eq_sub_of_hasDerivAt_l2 hdg hderiv)

/-- **$L^1(\mathbb{R})$ bound for the angular-frequency synthesis density**: under
$g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ with $g, dg \in L^2(\mathbb{R}, \mathbb{C})$,
`fourierSynthesisDensity hg` is integrable and has $L^1$ norm at most `fourierBoundInf g dg`. -/
theorem fourierSynthesisDensity_l1_bound {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    Integrable (fourierSynthesisDensity hg) volume ∧
      ∫ s : ℝ, ‖fourierSynthesisDensity hg s‖ ≤ fourierBoundInf g dg := by
  obtain ⟨hint_u, hbound_u⟩ := lemma3_unitaryFourierL2_l1_bound hg hdg hftc
  have heq : fourierSynthesisDensity hg =
      fun s ↦ (Real.sqrt (2 * Real.pi))⁻¹ • unitaryFourierL2 hg s :=
    funext (fourierSynthesisDensity_eq_smul_unitaryFourierL2 hg)
  have hint_s : Integrable (fourierSynthesisDensity hg) volume := by
    rw [heq]; exact hint_u.smul (Real.sqrt (2 * Real.pi))⁻¹
  refine ⟨hint_s, ?_⟩
  have hsqrt_ge_one : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hinv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge_one
  have hint_norm : ∫ s : ℝ, ‖fourierSynthesisDensity hg s‖ =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ, ‖unitaryFourierL2 hg s‖ := by
    rw [heq, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (by positivity)])
  rw [hint_norm]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) hinv_le_one).trans hbound_u

/-- Integrability of `fourierSynthesisDensity hg` under the interval fundamental theorem of
calculus. -/
theorem integrable_fourierSynthesisDensity {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) :
    Integrable (fourierSynthesisDensity hg) volume :=
  (fourierSynthesisDensity_l1_bound hg hdg hftc).1

/-- Integrability of `fourierSynthesisDensity hg` when $g$ has pointwise derivative $dg$
everywhere. -/
theorem integrable_fourierSynthesisDensity_of_hasDerivAt {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) :
    Integrable (fourierSynthesisDensity hg) volume :=
  integrable_fourierSynthesisDensity hg hdg (intervalIntegral_eq_sub_of_hasDerivAt_l2 hdg hderiv)

/-- **$L^1(\mathbb{R})$ bound for `fourierSynthesisDensity`** when $g$ has pointwise derivative
$dg$ everywhere. -/
theorem fourierSynthesisDensity_l1_bound_of_hasDerivAt {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) :
    Integrable (fourierSynthesisDensity hg) volume ∧
      ∫ s : ℝ, ‖fourierSynthesisDensity hg s‖ ≤ fourierBoundInf g dg :=
  fourierSynthesisDensity_l1_bound hg hdg (intervalIntegral_eq_sub_of_hasDerivAt_l2 hdg hderiv)

/-- For every $t \in \mathbb{R}$, the Fourier synthesis integrand
$s \mapsto \tilde{g}_{\mathrm{syn}}(s)\,e^{i t s}$ is integrable on $\mathbb{R}$. -/
theorem integrable_fourierSynthesisDensity_mul_exp {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) (t : ℝ) :
    Integrable
      (fun s : ℝ ↦ fourierSynthesisDensity hg s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
      volume := by
  have hint := integrable_fourierSynthesisDensity hg hdg hftc
  refine hint.norm.mono' (hint.aestronglyMeasurable.mul (by fun_prop))
    (Eventually.of_forall fun s ↦ ?_)
  rw [norm_mul, show Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Pointwise Fourier synthesis inversion on $H^1(\mathbb{R})$**: if
$g, dg \in L^2(\mathbb{R}, \mathbb{C})$ satisfy $g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ for all
$a, b \in \mathbb{R}$, then for every $t \in \mathbb{R}$,
$g(t) = \int_{\mathbb{R}} \tilde{g}_{\mathrm{syn}}(s)\,e^{i t s}\,\mathrm{d}s$. -/
theorem eq_integral_fourierSynthesisDensity {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) (t : ℝ) :
    g t = ∫ s : ℝ, fourierSynthesisDensity hg s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg.toLp g)
  have hint_syn := integrable_fourierSynthesisDensity hg hdg hftc
  have hF_int : Integrable (F : ℝ → ℂ) volume :=
    ((hint_syn.comp_smul Real.two_pi_pos.ne').smul (2 * Real.pi)).congr
      (Eventually.of_forall fun ξ ↦ by
        rw [Pi.smul_apply, fourierSynthesisDensity_def, smul_eq_mul, smul_smul,
          mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul,
          mul_div_cancel_left₀ ξ Real.two_pi_pos.ne'])
  have hcont_inv : Continuous (𝓕⁻ (F : ℝ → ℂ)) := hF_int.continuous_fourierInv
  have hae_inv : ⇑(𝓕⁻ F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ (F : ℝ → ℂ) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕⁻ F) hcont_inv.locallyIntegrable fun φ ↦ by
      rw [← Lp.fourierInv_toTemperedDistribution_eq,
        Lp.fourierInv_toTemperedDistribution_apply F hF_int .rfl]
  have hFF : 𝓕⁻ F = hg.toLp g := FourierTransform.fourierInv_fourier_eq (hg.toLp g)
  have hae_g : g =ᵐ[volume] 𝓕⁻ (F : ℝ → ℂ) := hg.coeFn_toLp.symm.trans (hFF ▸ hae_inv)
  have hg_eq : g = 𝓕⁻ (F : ℝ → ℂ) :=
    ((continuous_of_intervalIntegral_eq_sub hdg hftc).ae_eq_iff_eq volume hcont_inv).mp hae_g
  rw [congrFun hg_eq t, Real.fourierInv_eq']
  have hcov := Measure.integral_comp_div
    (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫) * Complex.I) • (F : ℝ → ℂ) ξ) (2 * Real.pi)
  rw [abs_of_pos Real.two_pi_pos] at hcov
  have hcov' : ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫) * Complex.I) • (F : ℝ → ℂ) ξ =
      (2 * Real.pi)⁻¹ • ∫ s : ℝ,
        Complex.exp (↑(2 * Real.pi * ⟪s / (2 * Real.pi), t⟫) * Complex.I) •
          (F : ℝ → ℂ) (s / (2 * Real.pi)) := by
    rw [hcov, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [hcov', ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [fourierSynthesisDensity_def, Complex.real_smul, Complex.real_smul, smul_eq_mul]
  have hexp : ↑(2 * Real.pi * ⟪s / (2 * Real.pi), t⟫) * Complex.I =
      Complex.I * (t : ℂ) * (s : ℂ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    simp only [RCLike.inner_apply, conj_trivial]; push_cast; field_simp [hpi]
  rw [hexp]; ring

/-- **Pointwise Fourier synthesis inversion** when $g$ has pointwise derivative $dg$ everywhere. -/
theorem eq_integral_fourierSynthesisDensity_of_hasDerivAt {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) (t : ℝ) :
    g t = ∫ s : ℝ, fourierSynthesisDensity hg s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) :=
  eq_integral_fourierSynthesisDensity hg hdg
    (intervalIntegral_eq_sub_of_hasDerivAt_l2 hdg hderiv) t

/-- **Point-evaluation supremum bound on $H^1(\mathbb{R})$**: if
$g, dg \in L^2(\mathbb{R}, \mathbb{C})$ satisfy $g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ for all
$a, b \in \mathbb{R}$, then $\|g(t)\| \le \mathrm{fourierBoundInf}\,g\,dg$ for every
$t \in \mathbb{R}$. -/
theorem norm_apply_le_fourierBoundInf {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t) (t : ℝ) :
    ‖g t‖ ≤ fourierBoundInf g dg := by
  rw [eq_integral_fourierSynthesisDensity hg hdg hftc t]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm (s : ℝ) :
      ‖fourierSynthesisDensity hg s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ))‖ =
        ‖fourierSynthesisDensity hg s‖ := by
    rw [norm_mul, show Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp_rw [hnorm]
  exact (fourierSynthesisDensity_l1_bound hg hdg hftc).2

/-- **Point-evaluation supremum bound** when $g$ has pointwise derivative $dg$ everywhere. -/
theorem norm_apply_le_fourierBoundInf_of_hasDerivAt {g dg : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t) (t : ℝ) :
    ‖g t‖ ≤ fourierBoundInf g dg :=
  norm_apply_le_fourierBoundInf hg hdg (intervalIntegral_eq_sub_of_hasDerivAt_l2 hdg hderiv) t

/-- For a differentiable real-valued function $g : \mathbb{R} \to \mathbb{R}$ with
$g, \mathrm{deriv}\,g \in L^2(\mathbb{R})$, $|g(t)| \le \mathrm{realFourierBoundInf}\,g$ for every
$t \in \mathbb{R}$. -/
theorem abs_apply_le_realFourierBoundInf {g : ℝ → ℝ}
    (hdiff : Differentiable ℝ g)
    (hg : MemLp (fun t ↦ (g t : ℂ)) 2 volume)
    (hdg : MemLp (fun t ↦ ((deriv g t : ℝ) : ℂ)) 2 volume) (t : ℝ) :
    |g t| ≤ realFourierBoundInf g := by
  rw [realFourierBoundInf_def, ← Real.norm_eq_abs, ← Complex.norm_real]
  exact norm_apply_le_fourierBoundInf_of_hasDerivAt hg hdg
    (fun s ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hdiff s).hasDerivAt) t

/-! ### Part 3: Section 6 Hyperbolic Multiplier Kernels -/

/-- The raw difference-of-exponentials hyperbolic multiplier kernel
$(\exp(u t) - \exp(v t)) / (\exp(c t) - \exp(-c t))$ on $\mathbb{R}$. -/
noncomputable def rawExpDiffRatio (u v c : ℝ) (t : ℝ) : ℝ :=
  (Real.exp (u * t) - Real.exp (v * t)) / (Real.exp (c * t) - Real.exp (-c * t))

theorem rawExpDiffRatio_def (u v c t : ℝ) :
    rawExpDiffRatio u v c t =
      (Real.exp (u * t) - Real.exp (v * t)) / (Real.exp (c * t) - Real.exp (-c * t)) := by rfl

@[simp, grind =]
theorem rawExpDiffRatio_zero (u v c : ℝ) : rawExpDiffRatio u v c 0 = 0 := by
  simp [rawExpDiffRatio_def]

@[simp, grind =]
theorem rawExpDiffRatio_self (u c t : ℝ) : rawExpDiffRatio u u c t = 0 := by
  simp [rawExpDiffRatio_def]

/-- The smooth extension across $t = 0$ of `rawExpDiffRatio u v c`, taking the removable-singularity
limit $(u - v) / (2c)$ at $t = 0$. -/
noncomputable def smoothExpDiffRatio (u v c : ℝ) (t : ℝ) : ℝ :=
  if t = 0 then (u - v) / (2 * c) else rawExpDiffRatio u v c t

theorem smoothExpDiffRatio_def (u v c t : ℝ) :
    smoothExpDiffRatio u v c t =
      if t = 0 then (u - v) / (2 * c) else rawExpDiffRatio u v c t := by rfl

@[simp, grind =]
theorem smoothExpDiffRatio_zero (u v c : ℝ) :
    smoothExpDiffRatio u v c 0 = (u - v) / (2 * c) := by simp [smoothExpDiffRatio_def]

/-- Away from $t = 0$, `smoothExpDiffRatio u v c t` agrees with `rawExpDiffRatio u v c t`. -/
@[grind =]
theorem smoothExpDiffRatio_of_ne_zero (u v c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    smoothExpDiffRatio u v c t = rawExpDiffRatio u v c t := by simp [smoothExpDiffRatio_def, ht]

@[simp, grind =]
theorem smoothExpDiffRatio_self (u c t : ℝ) : smoothExpDiffRatio u u c t = 0 := by
  by_cases ht : t = 0 <;> simp [smoothExpDiffRatio_def, ht]

private lemma hasDerivAt_exp_mul_left (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t :=
  ((Real.hasDerivAt_exp (a * t)).scomp t ((hasDerivAt_id' t).const_mul a)).congr_deriv (by simp)

private lemma hasDerivAt_exp_sub_exp (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s) - Real.exp (b * s))
      (a * Real.exp (a * t) - b * Real.exp (b * t)) t :=
  (hasDerivAt_exp_mul_left a t).sub (hasDerivAt_exp_mul_left b t)

private lemma smoothExpDiffRatio_eq_dslope_div (u v c t : ℝ) :
    smoothExpDiffRatio u v c t =
      dslope (fun s : ℝ ↦ Real.exp (u * s) - Real.exp (v * s)) 0 t /
        dslope (fun s : ℝ ↦ Real.exp (c * s) - Real.exp (-c * s)) 0 t := by
  by_cases ht : t = 0
  · subst ht
    rw [smoothExpDiffRatio_zero, dslope_same, dslope_same,
      (hasDerivAt_exp_sub_exp u v 0).deriv, (hasDerivAt_exp_sub_exp c (-c) 0).deriv]
    simp; ring
  · rw [smoothExpDiffRatio_of_ne_zero u v c ht, rawExpDiffRatio_def,
      dslope_of_ne _ ht, dslope_of_ne _ ht, slope_def_field, slope_def_field]
    simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]
    exact (div_div_div_cancel_right₀ ht _ _).symm

private lemma exp_sub_exp_neg_ne_zero {c t : ℝ} (hc : 0 < c) (ht : t ≠ 0) :
    Real.exp (c * t) - Real.exp (-c * t) ≠ 0 := fun h ↦
  (mul_ne_zero hc.ne' ht) (by linarith [Real.exp_injective (sub_eq_zero.mp h)])

private lemma dslope_exp_sub_exp_neg_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) :
    dslope (fun s : ℝ ↦ Real.exp (c * s) - Real.exp (-c * s)) 0 t ≠ 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [dslope_same, (hasDerivAt_exp_sub_exp c (-c) 0).deriv]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]; linarith
  · rw [dslope_of_ne _ ht, slope_def_field]
    simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]
    exact div_ne_zero (exp_sub_exp_neg_ne_zero hc ht) ht

/-- For $c > 0$, `smoothExpDiffRatio u v c` is real-analytic at every point $t \in \mathbb{R}$. -/
theorem analyticAt_smoothExpDiffRatio {u v c : ℝ} (hc : 0 < c) (t : ℝ) :
    AnalyticAt ℝ (smoothExpDiffRatio u v c) t := by
  rw [funext (smoothExpDiffRatio_eq_dslope_div u v c)]
  have hlin (a b : ℝ) : AnalyticOnNhd ℝ (fun s : ℝ ↦ Real.exp (a * s) - Real.exp (b * s))
      Set.univ := fun _ _ ↦
    (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).sub
      (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  exact ((hlin u v).dslope 0 t (Set.mem_univ t)).div
    ((hlin c (-c)).dslope 0 t (Set.mem_univ t)) (dslope_exp_sub_exp_neg_ne_zero hc t)

/-- For $c > 0$, `smoothExpDiffRatio u v c` is $C^n$ (including $C^\infty$ and $C^\omega$) on
$\mathbb{R}$. -/
theorem contDiff_smoothExpDiffRatio {u v c : ℝ} {n : WithTop ℕ∞} (hc : 0 < c) :
    ContDiff ℝ n (smoothExpDiffRatio u v c) :=
  (AnalyticOnNhd.contDiff (fun t _ ↦ analyticAt_smoothExpDiffRatio hc t)).of_le le_top

/-- For $c > 0$, `smoothExpDiffRatio u v c` is everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_smoothExpDiffRatio {u v c : ℝ} (hc : 0 < c) :
    Differentiable ℝ (smoothExpDiffRatio u v c) :=
  (contDiff_smoothExpDiffRatio (n := 1) hc).differentiable one_ne_zero

private lemma exp_le_exp_max_abs (u v t : ℝ) :
    Real.exp (u * t) ≤ Real.exp (max |u| |v| * |t|) ∧
      Real.exp (v * t) ≤ Real.exp (max |u| |v| * |t|) :=
  ⟨Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul u t).le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t)))),
    Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul v t).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t))))⟩

private lemma kappa_mul_exp_le_abs_exp_sub {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ |t|) :
    (1 - Real.exp (-2 * c)) * Real.exp (c * |t|) ≤
      |Real.exp (c * t) - Real.exp (-c * t)| := by
  have habs_eq : |Real.exp (c * t) - Real.exp (-c * t)| =
      Real.exp (c * |t|) - Real.exp (-c * |t|) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
    · have hle : Real.exp (c * t) ≤ Real.exp (-c * t) := Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_of_nonpos ht0, abs_of_nonpos (sub_nonpos.mpr hle), mul_neg]
      ring_nf
  rw [habs_eq]
  have hexp_le : Real.exp (-2 * c * |t|) ≤ Real.exp (-2 * c) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : Real.exp (c * |t|) * Real.exp (-2 * c * |t|) = Real.exp (-c * |t|) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [Real.exp_pos (c * |t|)]

private lemma continuous_and_exp_decay_imp_memLp {f : ℝ → ℝ} (hf : Continuous f)
    {C δ : ℝ} (hδ : 0 < δ) (hbound : ∀ t : ℝ, |f t| ≤ C * Real.exp (-δ * |t|)) :
    MemLp (fun t : ℝ ↦ (f t : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hdom : Integrable (fun t : ℝ ↦ C ^ 2 * Real.exp (-(2 * δ * |t|))) volume :=
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 2 * δ)).const_mul (C ^ 2)
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg (f t)) (hbound t) 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private lemma exists_global_exp_decay_of_tail {f : ℝ → ℝ} (hf : Continuous f)
    {δ C_tail : ℝ} (hC_pos : 0 < C_tail)
    (htail : ∀ t : ℝ, 1 ≤ |t| → |f t| ≤ C_tail * Real.exp (-δ * |t|)) :
    ∃ C > 0, ∀ t : ℝ, |f t| ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc (-1) 1))
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  set C := max C_tail ((M + 1) * Real.exp |δ|)
  refine ⟨C, lt_of_lt_of_le hC_pos (le_max_left _ _), fun t ↦ ?_⟩
  rcases le_or_gt 1 |t| with ht | ht
  · exact (htail t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hft : |f t| ≤ M + 1 := by
      have h1 := hM t (abs_le.mp ht.le); rw [Real.norm_eq_abs] at h1; linarith
    have hexp_ge : 1 ≤ Real.exp |δ| * Real.exp (-δ * |t|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hdt : δ * |t| ≤ |δ| := (le_abs_self _).trans ((abs_mul δ |t|).le.trans
        (by rw [abs_abs]; exact mul_le_of_le_one_right (abs_nonneg δ) ht.le))
      linarith
    calc |f t| ≤ (M + 1) * 1 := by linarith
      _ ≤ (M + 1) * (Real.exp |δ| * Real.exp (-δ * |t|)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = ((M + 1) * Real.exp |δ|) * Real.exp (-δ * |t|) := (mul_assoc _ _ _).symm
      _ ≤ C * Real.exp (-δ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Exponential bound on `smoothExpDiffRatio u v c` for $c > 0$: there exists $C > 0$ such that
$|g(t)| \le C \exp(-(c - \max(|u|, |v|))\,|t|)$ for all $t \in \mathbb{R}$. -/
theorem exists_exp_decay_smoothExpDiffRatio {u v c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ t : ℝ,
      |smoothExpDiffRatio u v c t| ≤ C * Real.exp (-(c - max |u| |v|) * |t|) := by
  set m := max |u| |v|; set δ := c - m; set κ := 1 - Real.exp (-2 * c)
  have hκ_pos : 0 < κ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine exists_global_exp_decay_of_tail (contDiff_smoothExpDiffRatio (n := 1) hc).continuous
    (by positivity : 0 < 2 / κ) fun t ht ↦ ?_
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht; linarith
  rw [smoothExpDiffRatio_of_ne_zero u v c ht0, rawExpDiffRatio_def, abs_div]
  have hden := kappa_mul_exp_le_abs_exp_sub hc ht
  obtain ⟨hu_exp, hv_exp⟩ := exp_le_exp_max_abs u v t
  have hnum : |Real.exp (u * t) - Real.exp (v * t)| ≤ 2 * Real.exp (m * |t|) :=
    (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
  have hden_pos : 0 < κ * Real.exp (c * |t|) := by positivity
  calc |Real.exp (u * t) - Real.exp (v * t)| / |Real.exp (c * t) - Real.exp (-c * t)|
      ≤ (2 * Real.exp (m * |t|)) / (κ * Real.exp (c * |t|)) := by gcongr
    _ = (2 / κ) * (Real.exp (m * |t|) / Real.exp (c * |t|)) :=
        (div_mul_div_comm 2 κ _ _).symm
    _ = (2 / κ) * Real.exp (-δ * |t|) := by
        rw [← Real.exp_sub]; congr 1; congr 1; simp only [δ]; ring

/-- Exponential decay of `deriv (smoothExpDiffRatio u v c)` for $0 < c$, $|u| < c$, $|v| < c$. -/
theorem exists_exp_decay_deriv_smoothExpDiffRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    ∃ C > 0, ∀ t : ℝ,
      |deriv (smoothExpDiffRatio u v c) t| ≤ C * Real.exp (-(c - max |u| |v|) * |t|) := by
  set m := max |u| |v|; set δ := c - m; set κ := 1 - Real.exp (-2 * c)
  have hκ_pos : 0 < κ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine exists_global_exp_decay_of_tail
    ((contDiff_smoothExpDiffRatio (n := 2) hc).continuous_deriv (by norm_num))
    (by positivity : 0 < 2 * c / κ + 4 * c / κ ^ 2) fun t ht ↦ ?_
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht; linarith
  have hev : smoothExpDiffRatio u v c =ᶠ[𝓝 t] rawExpDiffRatio u v c :=
    Eventually.mono (isOpen_ne.mem_nhds ht0) fun _ hs ↦ smoothExpDiffRatio_of_ne_zero u v c hs
  have hd_raw : HasDerivAt (rawExpDiffRatio u v c)
      (((u * Real.exp (u * t) - v * Real.exp (v * t)) * (Real.exp (c * t) - Real.exp (-c * t)) -
        (Real.exp (u * t) - Real.exp (v * t)) *
          (c * Real.exp (c * t) - (-c) * Real.exp (-c * t))) /
        (Real.exp (c * t) - Real.exp (-c * t)) ^ 2) t :=
    ((hasDerivAt_exp_sub_exp u v t).div (hasDerivAt_exp_sub_exp c (-c) t)
      (exp_sub_exp_neg_ne_zero hc ht0)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (rawExpDiffRatio_def u v c s).symm)
  rw [hev.deriv_eq, hd_raw.deriv]
  set N := Real.exp (u * t) - Real.exp (v * t)
  set N' := u * Real.exp (u * t) - v * Real.exp (v * t)
  set D := Real.exp (c * t) - Real.exp (-c * t)
  set D' := c * Real.exp (c * t) - (-c) * Real.exp (-c * t)
  obtain ⟨hu_exp, hv_exp⟩ := exp_le_exp_max_abs u v t
  obtain ⟨hc_pos_exp, hc_neg_exp⟩ :
      Real.exp (c * t) ≤ Real.exp (c * |t|) ∧ Real.exp (-c * t) ≤ Real.exp (c * |t|) := by
    simpa [abs_of_pos hc] using exp_le_exp_max_abs c (-c) t
  have hN_le : |N| ≤ 2 * Real.exp (m * |t|) :=
    (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
  have hN'_le : |N'| ≤ 2 * c * Real.exp (m * |t|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (u * t), Real.exp_pos (v * t), abs_nonneg u, abs_nonneg v]
  have hD_ge : κ * Real.exp (c * |t|) ≤ |D| := kappa_mul_exp_le_abs_exp_sub hc ht
  have hD_pos : 0 < |D| := lt_of_lt_of_le (by positivity) hD_ge
  have hD'_le : |D'| ≤ 2 * c * Real.exp (c * |t|) := by
    rw [show D' = c * (Real.exp (c * t) + Real.exp (-c * t)) by simp [D']; ring, abs_mul,
      abs_of_pos hc, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    nlinarith
  have hsplit : |(N' * D - N * D') / D ^ 2| ≤ |N'| / |D| + |N| * |D'| / |D| ^ 2 := by
    have hD_ne : D ≠ 0 := exp_sub_exp_neg_ne_zero hc ht0
    calc |(N' * D - N * D') / D ^ 2|
        = |N' / D - N * D' / D ^ 2| := by congr 1; field_simp [hD_ne]
      _ ≤ |N' / D| + |N * D' / D ^ 2| := abs_sub _ _
      _ = |N'| / |D| + |N| * |D'| / |D| ^ 2 := by rw [abs_div, abs_div, abs_mul, abs_pow]
  have hexp_ratio : Real.exp (m * |t|) / Real.exp (c * |t|) = Real.exp (-δ * |t|) := by
    rw [← Real.exp_sub]; congr 1; simp only [δ]; ring
  have hterm1 : |N'| / |D| ≤ (2 * c / κ) * Real.exp (-δ * |t|) := by
    calc |N'| / |D|
        ≤ (2 * c * Real.exp (m * |t|)) / (κ * Real.exp (c * |t|)) := by gcongr
      _ = (2 * c / κ) * Real.exp (-δ * |t|) := by
          rw [← hexp_ratio, div_mul_div_comm]
  have hterm2 : |N| * |D'| / |D| ^ 2 ≤ (4 * c / κ ^ 2) * Real.exp (-δ * |t|) := by
    have hD2_ge : (κ * Real.exp (c * |t|)) ^ 2 ≤ |D| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD_ge 2
    have hnum2 : |N| * |D'| ≤ 4 * c * Real.exp (m * |t|) * Real.exp (c * |t|) :=
      (mul_le_mul hN_le hD'_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hexp_ne : Real.exp (c * |t|) ≠ 0 := (Real.exp_pos _).ne'
    calc |N| * |D'| / |D| ^ 2
        ≤ (4 * c * Real.exp (m * |t|) * Real.exp (c * |t|)) /
            (κ * Real.exp (c * |t|)) ^ 2 := by gcongr
      _ = (4 * c / κ ^ 2) * Real.exp (-δ * |t|) := by
          rw [← hexp_ratio]; field_simp [hκ_pos.ne', hexp_ne]
  linarith [hsplit.trans (add_le_add hterm1 hterm2)]

/-- For $0 < c$, $|u| < c$, and $|v| < c$, `smoothExpDiffRatio u v c` belongs to
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_smoothExpDiffRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    MemLp (fun t ↦ (smoothExpDiffRatio u v c t : ℂ)) 2 volume := by
  obtain ⟨C, -, hC⟩ := exists_exp_decay_smoothExpDiffRatio (u := u) (v := v) hc
  exact continuous_and_exp_decay_imp_memLp
    (contDiff_smoothExpDiffRatio (n := 1) hc).continuous (sub_pos.mpr (max_lt hu hv)) hC

/-- For $0 < c$, $|u| < c$, and $|v| < c$, `deriv (smoothExpDiffRatio u v c)` belongs to
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_deriv_smoothExpDiffRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    MemLp (fun t ↦ ((deriv (smoothExpDiffRatio u v c) t : ℝ) : ℂ)) 2 volume := by
  obtain ⟨C, -, hC⟩ := exists_exp_decay_deriv_smoothExpDiffRatio hc hu hv
  exact continuous_and_exp_decay_imp_memLp
    ((contDiff_smoothExpDiffRatio (n := 2) hc).continuous_deriv (by norm_num))
    (sub_pos.mpr (max_lt hu hv)) hC

/-- `rawExpDiffRatio u v c` agrees almost everywhere with `smoothExpDiffRatio u v c`. -/
theorem rawExpDiffRatio_ae_eq_smoothExpDiffRatio (u v c : ℝ) :
    rawExpDiffRatio u v c =ᵐ[volume] smoothExpDiffRatio u v c := by
  filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with t ht
  exact (smoothExpDiffRatio_of_ne_zero u v c ht).symm

/-- `deriv (rawExpDiffRatio u v c)` agrees almost everywhere with
`deriv (smoothExpDiffRatio u v c)`. -/
theorem deriv_rawExpDiffRatio_ae_eq_deriv_smoothExpDiffRatio (u v c : ℝ) :
    deriv (rawExpDiffRatio u v c) =ᵐ[volume] deriv (smoothExpDiffRatio u v c) := by
  filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with t ht
  have hev : rawExpDiffRatio u v c =ᶠ[𝓝 t] smoothExpDiffRatio u v c :=
    Eventually.mono (isOpen_ne.mem_nhds ht) fun _ hs ↦ (smoothExpDiffRatio_of_ne_zero u v c hs).symm
  exact hev.deriv_eq

/-- Removing the single-point singularity at $t = 0$ leaves `realFourierBoundInf` unchanged:
`realFourierBoundInf (rawExpDiffRatio u v c) = realFourierBoundInf (smoothExpDiffRatio u v c)`. -/
theorem realFourierBoundInf_rawExpDiffRatio_eq_smoothExpDiffRatio (u v c : ℝ) :
    realFourierBoundInf (rawExpDiffRatio u v c) =
      realFourierBoundInf (smoothExpDiffRatio u v c) :=
  realFourierBoundInf_congr_ae (rawExpDiffRatio_ae_eq_smoothExpDiffRatio u v c)
    (deriv_rawExpDiffRatio_ae_eq_deriv_smoothExpDiffRatio u v c)

/-- For $0 < c$, $|u| < c$, and $|v| < c$, the $H^1(\mathbb{R})$ Fourier bound of
`rawExpDiffRatio u v c` is bounded below by its limit magnitude $|u - v| / (2c)$ at $t = 0$. -/
theorem abs_div_two_mul_le_realFourierBoundInf_rawExpDiffRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    |u - v| / (2 * c) ≤ realFourierBoundInf (rawExpDiffRatio u v c) := by
  rw [realFourierBoundInf_rawExpDiffRatio_eq_smoothExpDiffRatio]
  have h0 := abs_apply_le_realFourierBoundInf (differentiable_smoothExpDiffRatio hc)
    (memLp_smoothExpDiffRatio hc hu hv) (memLp_deriv_smoothExpDiffRatio hc hu hv) 0
  rwa [smoothExpDiffRatio_zero, abs_div, abs_of_pos (by positivity : 0 < 2 * c)] at h0

/-- The sum-of-exponentials hyperbolic multiplier kernel
$(\exp(u t) + \exp(v t)) / (\exp(c t) + \exp(-c t))$ on $\mathbb{R}$. -/
noncomputable def expSumRatio (u v c : ℝ) (t : ℝ) : ℝ :=
  (Real.exp (u * t) + Real.exp (v * t)) / (Real.exp (c * t) + Real.exp (-c * t))

theorem expSumRatio_def (u v c t : ℝ) :
    expSumRatio u v c t =
      (Real.exp (u * t) + Real.exp (v * t)) / (Real.exp (c * t) + Real.exp (-c * t)) := by rfl

@[simp, grind =]
theorem expSumRatio_zero (u v c : ℝ) : expSumRatio u v c 0 = 1 := by norm_num [expSumRatio_def]

private lemma exp_add_exp_neg_pos (c t : ℝ) : 0 < Real.exp (c * t) + Real.exp (-c * t) :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma exp_mul_abs_le_exp_add_exp_neg (c t : ℝ) :
    Real.exp (c * |t|) ≤ Real.exp (c * t) + Real.exp (-c * t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-c * t)]
  · rw [abs_of_nonpos ht, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * t)]

/-- `expSumRatio u v c` is $C^n$ (including $C^\infty$ and $C^\omega$) everywhere on $\mathbb{R}$
for all $u, v, c \in \mathbb{R}$. -/
theorem contDiff_expSumRatio {n : WithTop ℕ∞} (u v c : ℝ) :
    ContDiff ℝ n (expSumRatio u v c) := by
  refine (AnalyticOnNhd.contDiff fun t _ ↦ ?_).of_le le_top
  rw [funext (expSumRatio_def u v c)]
  have hsum (a b : ℝ) : AnalyticAt ℝ (fun s : ℝ ↦ Real.exp (a * s) + Real.exp (b * s)) t :=
    (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
  exact (hsum u v).div (hsum c (-c)) (exp_add_exp_neg_pos c t).ne'

/-- `expSumRatio u v c` is everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_expSumRatio (u v c : ℝ) : Differentiable ℝ (expSumRatio u v c) :=
  (contDiff_expSumRatio (n := 1) u v c).differentiable one_ne_zero

/-- Exponential bound on `expSumRatio u v c` for all $u, v, c \in \mathbb{R}$. -/
theorem exists_exp_decay_expSumRatio (u v c : ℝ) :
    ∃ C > 0, ∀ t : ℝ,
      |expSumRatio u v c t| ≤ C * Real.exp (-(c - max |u| |v|) * |t|) := by
  set m := max |u| |v|; set δ := c - m
  refine ⟨2, zero_lt_two, fun t ↦ ?_⟩
  rw [expSumRatio_def, abs_div, abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)),
    abs_of_pos (exp_add_exp_neg_pos c t)]
  obtain ⟨hu_exp, hv_exp⟩ := exp_le_exp_max_abs u v t
  have hden := exp_mul_abs_le_exp_add_exp_neg c t
  have hnum : Real.exp (u * t) + Real.exp (v * t) ≤ 2 * Real.exp (m * |t|) := by linarith
  calc (Real.exp (u * t) + Real.exp (v * t)) / (Real.exp (c * t) + Real.exp (-c * t))
      ≤ (2 * Real.exp (m * |t|)) / Real.exp (c * |t|) := by gcongr
    _ = 2 * Real.exp (-δ * |t|) := by
        rw [mul_div_assoc, ← Real.exp_sub]; congr 1; congr 1; simp only [δ]; ring

/-- Exponential decay of `deriv (expSumRatio u v c)` for $0 < c$, $|u| < c$, $|v| < c$. -/
theorem exists_exp_decay_deriv_expSumRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    ∃ C > 0, ∀ t : ℝ,
      |deriv (expSumRatio u v c) t| ≤ C * Real.exp (-(c - max |u| |v|) * |t|) := by
  set m := max |u| |v|; set δ := c - m
  refine ⟨4 * c, by positivity, fun t ↦ ?_⟩
  have hN_d := (hasDerivAt_exp_mul_left u t).add (hasDerivAt_exp_mul_left v t)
  have hD_d : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) + Real.exp (-c * s))
      (c * Real.exp (c * t) - c * Real.exp (-c * t)) t :=
    ((hasDerivAt_exp_mul_left c t).add (hasDerivAt_exp_mul_left (-c) t)).congr_deriv (by ring)
  have hd : HasDerivAt (expSumRatio u v c)
      (((u * Real.exp (u * t) + v * Real.exp (v * t)) * (Real.exp (c * t) + Real.exp (-c * t)) -
        (Real.exp (u * t) + Real.exp (v * t)) *
          (c * Real.exp (c * t) - c * Real.exp (-c * t))) /
        (Real.exp (c * t) + Real.exp (-c * t)) ^ 2) t :=
    (hN_d.div hD_d (exp_add_exp_neg_pos c t).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (expSumRatio_def u v c s).symm)
  rw [hd.deriv]
  set N := Real.exp (u * t) + Real.exp (v * t)
  set N' := u * Real.exp (u * t) + v * Real.exp (v * t)
  set D := Real.exp (c * t) + Real.exp (-c * t)
  set D' := c * Real.exp (c * t) - c * Real.exp (-c * t)
  have hD_pos : 0 < D := exp_add_exp_neg_pos c t
  obtain ⟨hu_exp, hv_exp⟩ := exp_le_exp_max_abs u v t
  have hN_le : |N| ≤ 2 * Real.exp (m * |t|) := by
    rw [abs_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))]; linarith
  have hN'_le : |N'| ≤ 2 * c * Real.exp (m * |t|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (u * t), Real.exp_pos (v * t), abs_nonneg u, abs_nonneg v]
  have hD'_le : |D'| ≤ c * D := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    simp only [D]; linarith
  have hD_ge : Real.exp (c * |t|) ≤ D := exp_mul_abs_le_exp_add_exp_neg c t
  have hsplit : |(N' * D - N * D') / D ^ 2| ≤ |N'| / D + |N| * |D'| / D ^ 2 := by
    calc |(N' * D - N * D') / D ^ 2|
        = |N' / D - N * D' / D ^ 2| := by congr 1; field_simp [hD_pos.ne']
      _ ≤ |N' / D| + |N * D' / D ^ 2| := abs_sub _ _
      _ = |N'| / D + |N| * |D'| / D ^ 2 := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos hD_pos, abs_of_pos (sq_pos_of_pos hD_pos)]
  have hexp_ratio : Real.exp (m * |t|) / Real.exp (c * |t|) = Real.exp (-δ * |t|) := by
    rw [← Real.exp_sub]; congr 1; simp only [δ]; ring
  have hterm1 : |N'| / D ≤ 2 * c * Real.exp (-δ * |t|) := by
    calc |N'| / D ≤ (2 * c * Real.exp (m * |t|)) / Real.exp (c * |t|) := by gcongr
      _ = 2 * c * Real.exp (-δ * |t|) := by rw [← hexp_ratio]; ring
  have hterm2 : |N| * |D'| / D ^ 2 ≤ 2 * c * Real.exp (-δ * |t|) := by
    calc |N| * |D'| / D ^ 2
        ≤ (2 * Real.exp (m * |t|)) * (c * D) / D ^ 2 := by gcongr
      _ = (2 * c * Real.exp (m * |t|)) / D := by field_simp [hD_pos.ne']
      _ ≤ (2 * c * Real.exp (m * |t|)) / Real.exp (c * |t|) := by gcongr
      _ = 2 * c * Real.exp (-δ * |t|) := by rw [← hexp_ratio]; ring
  linarith [hsplit.trans (add_le_add hterm1 hterm2)]

/-- For $|u| < c$ and $|v| < c$, `expSumRatio u v c` belongs to $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_expSumRatio {u v c : ℝ} (hu : |u| < c) (hv : |v| < c) :
    MemLp (fun t ↦ (expSumRatio u v c t : ℂ)) 2 volume := by
  obtain ⟨C, -, hC⟩ := exists_exp_decay_expSumRatio u v c
  exact continuous_and_exp_decay_imp_memLp
    (contDiff_expSumRatio (n := 1) u v c).continuous (sub_pos.mpr (max_lt hu hv)) hC

/-- For $0 < c$, $|u| < c$, and $|v| < c$, `deriv (expSumRatio u v c)` belongs to
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_deriv_expSumRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    MemLp (fun t ↦ ((deriv (expSumRatio u v c) t : ℝ) : ℂ)) 2 volume := by
  obtain ⟨C, -, hC⟩ := exists_exp_decay_deriv_expSumRatio hc hu hv
  exact continuous_and_exp_decay_imp_memLp
    ((contDiff_expSumRatio (n := 2) u v c).continuous_deriv (by norm_num))
    (sub_pos.mpr (max_lt hu hv)) hC

/-- For $0 < c$, $|u| < c$, and $|v| < c$, the $H^1(\mathbb{R})$ Fourier bound of
`expSumRatio u v c` is at least $1$. -/
theorem one_le_realFourierBoundInf_expSumRatio {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    1 ≤ realFourierBoundInf (expSumRatio u v c) := by
  have h0 := abs_apply_le_realFourierBoundInf (differentiable_expSumRatio u v c)
    (memLp_expSumRatio hu hv) (memLp_deriv_expSumRatio hc hu hv) 0
  rwa [expSumRatio_zero, abs_one] at h0

end Papers.arxiv_2205_03523
