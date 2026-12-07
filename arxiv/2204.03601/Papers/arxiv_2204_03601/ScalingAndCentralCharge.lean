module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v3),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Analytical Scaling Formulas and Effective Central Charge for Ising Defects

Formalization in Lean 4 under standard Lean axioms of the exact analytical scaling formulas,
definite integrals, complex dilogarithm identities, monotonicity and strict convexity properties of
the interface effective central charge, and finite-size chord-length estimates from Rogerson,
Pollmann, and Roy, *"Entanglement entropy and negativity in the Ising model with defects"*
(`arXiv:2204.03601v3`).

## Main declarations

* **Casimir ground-state energy amplitude**: `Papers.arxiv_2204_03601.casimirF`,
  `Papers.arxiv_2204_03601.openCasimirAmplitude`,
  `Papers.arxiv_2204_03601.periodicCasimirAmplitude`, special values at $b \in \{-1, 0, 1\}$,
  evenness, sharp range $(-\pi/3, \pi/6]$, and Kramers–Wannier inversion symmetry
  $A_2^{\mathrm{per}}(b^{-1}) = A_2^{\mathrm{per}}(b)$ for $b > 0$.
* **Klich–Roy zero-mode entanglement contribution**: `Papers.arxiv_2204_03601.klichRoyDeltaS`,
  half-line integrability (`integrableOn_klichRoyIntegrand`), nonnegativity, evenness,
  monotonicity on $[0, \infty)$, exact evaluations $\Delta S(1) = \ln 2$ and
  $\frac{1}{2}\Delta S(1/2) = -\frac{1}{4} + \frac{1}{2}\ln 2$, global quadratic bound
  $\Delta S(x) \le \frac{\pi^2}{12} x^2$, and small-$x$ limit
  $\lim_{x \to 0^+} \Delta S(x) / x^2 = \pi^2 / 12$.
* **Eisler–Peschel–Brehm–Brunner interface effective central charge**:
  `Papers.arxiv_2204_03601.ceffLiteral`, `Papers.arxiv_2204_03601.ceff`,
  `Papers.arxiv_2204_03601.transmissionParam`, `Papers.arxiv_2204_03601.ceffDefect`,
  `Papers.arxiv_2204_03601.abs_sin_two_mul_of_cot`, exact first and second derivatives on
  $(0, 1)$, continuity on $[0, 1]$, strict positivity of $c_{\mathrm{eff}}''$ and
  $c_{\mathrm{eff}}'$ on $(0, 1)$, strict convexity and strict monotonicity on $[0, 1]$, range
  $[0, 1/2]$, and coupling-strength symmetries.
* **Finite-size chord-length geometry**: `Papers.arxiv_2204_03601.chordLength`, reflection
  symmetry, midpoint maximum $L / \pi$, positivity on $(0, L)$, upper bound by $l$, and cubic
  asymptotic error $0 \le l - \frac{L}{\pi}\sin(\frac{\pi l}{L}) \le \frac{\pi^2 l^3}{6 L^2}$,
  together with definitional unfolding lemmas (`*_def`) for all public definitions.

## Source correspondence

Corresponds to `EE_EN_TFI_defect.tex` (`arXiv:2204.03601v3`):
* Section 2 (Eqs. (2.2)–(2.3) and Footnote 1):
  `casimirF`, `openCasimirAmplitude`, `periodicCasimirAmplitude`, and their evaluations, bounds,
  and inversion symmetries.
* Section 3.1 (Eq. (3.1) and Footnote 3) and Section 4.1 (Eqs. (4.1)–(4.2)): `chordLength`,
  `chordLength_symm`, `chordLength_half`, `chordLength_pos`, `chordLength_le`,
  `sub_chordLength_bounds`.
* Section 3.2.1 (Eqs. (3.6)–(3.7)) and Section 3.2.2 (Eq. (3.9)): `klichRoyDeltaS`,
  `integrableOn_klichRoyIntegrand`, `klichRoyDeltaS_one`, `half_klichRoyDeltaS_half`,
  `klichRoyDeltaS_le_pi_sq_div_twelve_mul_sq`, `tendsto_klichRoyDeltaS_div_sq`.
* Section 3.2.2 (Eq. (3.8)): `ceffLiteral`, `ceff`, `transmissionParam`, `ceffDefect`,
  `abs_sin_two_mul_of_cot`, `hasDerivWithinAt_ceff`, `hasDerivWithinAt_ceffDeriv`,
  `strictConvexOn_ceff`, `strictMonoOn_ceff`, and corollaries.

## Formalization Notes

* **Missing factor of $3$ in Eq. (3.8) (Section 3.2.2, `EE_EN_TFI_defect.tex:229-233`)**:
  Eq. (3.8) in `arXiv:2204.03601v3` writes
  $c_{\mathrm{eff}}(s) = \frac{s}{6} - \frac{1}{6} - \frac{1}{\pi^2}[(s+1)\ln(s+1)\ln s +
  (s-1)\mathrm{Li}_2(1-s) + (s+1)\mathrm{Li}_2(-s)]$, omitting an overall factor of $3$.
  At $s = 1$ ($b_\epsilon = \pm 1$), the literal formula yields $1/6$ (`ceffLiteral_one_eq`)
  rather than the Ising central charge $1/2$ (`ceffLiteral_one_ne_half`), whereas the paper's
  text and numerical plot (`22-02-17_sigmas.tikz`) use $3$ times this expression (`ceff`,
  satisfying `ceff_one : ceff 1 = 1 / 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03601

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### Casimir Ground-State Energy Amplitude -/

section CasimirAmplitude

/-- Auxiliary angle function $F(b) = \frac{1}{4} - \frac{1}{\pi}\arctan b$ entering the finite-size
Casimir ground-state energy amplitude of the critical Ising chain with a defect of strength $b$. -/
def casimirF (b : ℝ) : ℝ :=
  1 / 4 - (1 / Real.pi) * Real.arctan b

/-- Definitional unfolding of `casimirF`. -/
theorem casimirF_def (b : ℝ) : casimirF b = 1 / 4 - (1 / Real.pi) * Real.arctan b := by
  rfl

/-- Finite-size Casimir ground-state energy amplitude
$A_2(b) = \frac{\pi}{6} - 2\pi [F(b) - F(0)]^2$ for an open critical Ising chain with an
energy defect of strength $b$. -/
def openCasimirAmplitude (b : ℝ) : ℝ :=
  Real.pi / 6 - 2 * Real.pi * (casimirF b - casimirF 0) ^ 2

/-- Definitional unfolding of `openCasimirAmplitude`. -/
theorem openCasimirAmplitude_def (b : ℝ) :
    openCasimirAmplitude b = Real.pi / 6 - 2 * Real.pi * (casimirF b - casimirF 0) ^ 2 := by
  rfl

/-- Finite-size Casimir ground-state energy amplitude
$A_2^{\mathrm{per}}(b) = \frac{\pi}{6} - 2\pi F(b)^2$ for a periodic critical Ising ring with a
single energy defect of strength $b$. -/
def periodicCasimirAmplitude (b : ℝ) : ℝ :=
  Real.pi / 6 - 2 * Real.pi * (casimirF b) ^ 2

/-- Definitional unfolding of `periodicCasimirAmplitude`. -/
theorem periodicCasimirAmplitude_def (b : ℝ) :
    periodicCasimirAmplitude b = Real.pi / 6 - 2 * Real.pi * (casimirF b) ^ 2 := by
  rfl

/-- Exact value of the Casimir angle function at zero coupling: $F(0) = 1/4$. -/
theorem casimirF_zero : casimirF 0 = 1 / 4 := by
  simp [casimirF]

/-- Exact value of the Casimir angle function at ferromagnetic homogeneous coupling: $F(1) = 0$. -/
theorem casimirF_one : casimirF 1 = 0 := by
  rw [casimirF, Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact value of the Casimir angle function at antiferromagnetic coupling: $F(-1) = 1/2$. -/
theorem casimirF_neg_one : casimirF (-1) = 1 / 2 := by
  rw [casimirF, Real.arctan_neg, Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Closed-form expression for the open-chain Casimir amplitude in terms of $\arctan b$:
$A_2(b) = \frac{\pi}{6} - \frac{2}{\pi}(\arctan b)^2$. -/
theorem openCasimirAmplitude_eq (b : ℝ) :
    openCasimirAmplitude b = Real.pi / 6 - (2 / Real.pi) * Real.arctan b ^ 2 := by
  rw [openCasimirAmplitude, casimirF, casimirF_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- Parity symmetry of the open-chain Casimir amplitude: $A_2(-b) = A_2(b)$. -/
theorem openCasimirAmplitude_even (b : ℝ) :
    openCasimirAmplitude (-b) = openCasimirAmplitude b := by
  rw [openCasimirAmplitude_eq, openCasimirAmplitude_eq, Real.arctan_neg, neg_sq]

/-- Open-chain Casimir amplitude at the homogeneous ferromagnetic point $b = 1$:
$A_2(1) = \pi / 24$. -/
theorem openCasimirAmplitude_one : openCasimirAmplitude 1 = Real.pi / 24 := by
  rw [openCasimirAmplitude, casimirF_one, casimirF_zero]
  ring

/-- Open-chain Casimir amplitude at the antiferromagnetic defect point $b = -1$:
$A_2(-1) = \pi / 24$. -/
theorem openCasimirAmplitude_neg_one : openCasimirAmplitude (-1) = Real.pi / 24 := by
  rw [openCasimirAmplitude_even, openCasimirAmplitude_one]

/-- Open-chain Casimir amplitude at the severed-chain point $b = 0$: $A_2(0) = \pi / 6$. -/
theorem openCasimirAmplitude_zero : openCasimirAmplitude 0 = Real.pi / 6 := by
  rw [openCasimirAmplitude_eq, Real.arctan_zero]
  ring

/-- Sharp global range bounds for the open-chain Casimir amplitude:
$-\pi / 3 < A_2(b) \le \pi / 6$ for all $b \in \mathbb{R}$. -/
theorem openCasimirAmplitude_bounds (b : ℝ) :
    -Real.pi / 3 < openCasimirAmplitude b ∧ openCasimirAmplitude b ≤ Real.pi / 6 := by
  rw [openCasimirAmplitude_eq]
  have habs : |Real.arctan b| < |Real.pi / 2| := by
    rw [abs_of_pos (half_pos Real.pi_pos)]
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan b, Real.arctan_lt_pi_div_two b⟩
  have hsq_lt : Real.arctan b ^ 2 < Real.pi ^ 2 / 4 := by
    calc Real.arctan b ^ 2 < (Real.pi / 2) ^ 2 := sq_lt_sq.mpr habs
      _ = Real.pi ^ 2 / 4 := by ring
  have hterm_lt : (2 / Real.pi) * Real.arctan b ^ 2 < Real.pi / 2 := by
    calc (2 / Real.pi) * Real.arctan b ^ 2
        < (2 / Real.pi) * (Real.pi ^ 2 / 4) :=
          mul_lt_mul_of_pos_left hsq_lt (div_pos two_pos Real.pi_pos)
      _ = Real.pi / 2 := by field_simp [Real.pi_ne_zero]; ring
  have hterm_nonneg : 0 ≤ (2 / Real.pi) * Real.arctan b ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Periodic-ring Casimir amplitude at the homogeneous ferromagnetic point $b = 1$:
$A_2^{\mathrm{per}}(1) = \pi / 6$. -/
theorem periodicCasimirAmplitude_one : periodicCasimirAmplitude 1 = Real.pi / 6 := by
  rw [periodicCasimirAmplitude, casimirF_one]
  ring

/-- Periodic-ring Casimir amplitude at the antiperiodic point $b = -1$:
$A_2^{\mathrm{per}}(-1) = -\pi / 3$. -/
theorem periodicCasimirAmplitude_neg_one : periodicCasimirAmplitude (-1) = -Real.pi / 3 := by
  rw [periodicCasimirAmplitude, casimirF_neg_one]
  ring

/-- Periodic-ring Casimir amplitude at the severed-ring point $b = 0$:
$A_2^{\mathrm{per}}(0) = \pi / 24$. -/
theorem periodicCasimirAmplitude_zero : periodicCasimirAmplitude 0 = Real.pi / 24 := by
  rw [periodicCasimirAmplitude, casimirF_zero]
  ring

/-- Kramers–Wannier inversion symmetry of the periodic-ring Casimir amplitude for positive
defect couplings: $A_2^{\mathrm{per}}(b^{-1}) = A_2^{\mathrm{per}}(b)$ for $b > 0$. -/
theorem periodicCasimirAmplitude_inv {b : ℝ} (hb : 0 < b) :
    periodicCasimirAmplitude b⁻¹ = periodicCasimirAmplitude b := by
  have hF : casimirF b⁻¹ = -casimirF b := by
    rw [casimirF, casimirF, Real.arctan_inv_of_pos hb]
    field_simp [Real.pi_ne_zero]
    ring
  rw [periodicCasimirAmplitude, periodicCasimirAmplitude, hF, neg_sq]

end CasimirAmplitude

/-! ### Klich–Roy Zero-Mode Entanglement Contribution -/

section KlichRoyZeroMode

/-- Klich–Roy zero-mode entanglement entropy correction
$\Delta S(x) = \pi x \int_0^\infty \tanh(\pi x h)(\coth(\pi h) - 1)\,dh$. -/
def klichRoyDeltaS (x : ℝ) : ℝ :=
  Real.pi * x *
    ∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1)

/-- Definitional unfolding of `klichRoyDeltaS`. -/
theorem klichRoyDeltaS_def (x : ℝ) :
    klichRoyDeltaS x = Real.pi * x *
      ∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1) := by
  rfl

private lemma coth_sub_one_eq_two_div_exp_sub_one {u : ℝ} (hu : 0 < u) :
    Real.coth u - 1 = 2 / (Real.exp (2 * u) - 1) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ two_ne_zero,
    Real.exp_neg, show Real.exp (2 * u) = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h1 : Real.exp u - (Real.exp u)⁻¹ ≠ 0 := by
    have hinv : (Real.exp u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hexp_gt
    linarith
  have h2 : Real.exp u ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [(Real.exp_pos u).ne', h1, h2]
  ring

private lemma coth_sub_one_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ Real.coth u - 1 := by
  linarith [Real.one_lt_coth_of_pos hu]

private lemma abs_tanh_le_self (u : ℝ) : |Real.tanh u| ≤ |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (Real.tanh_nonneg hu), abs_of_nonneg hu]
    exact Real.tanh_le_self hu
  · have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    calc |Real.tanh u| = |Real.tanh (-u)| := by rw [Real.tanh_neg, abs_neg]
      _ ≤ |-u| := by
        rw [abs_of_nonneg (Real.tanh_nonneg hneg), abs_of_nonneg hneg]
        exact Real.tanh_le_self hneg
      _ = |u| := abs_neg u

private lemma integrableOn_t_div_exp_two_pi_sub_one :
    IntegrableOn (fun t : ℝ ↦ t / (Real.exp (2 * Real.pi * t) - 1)) (Set.Ioi 0) := by
  by_contra hnot
  have hval := Real.integral_t_div_exp_two_pi_sub_one
  rw [MeasureTheory.integral_undef hnot] at hval
  norm_num at hval

private lemma continuousOn_klichRoyIntegrand (x : ℝ) :
    ContinuousOn (fun h : ℝ ↦ Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1))
      (Set.Ioi 0) := by
  refine (Real.continuous_tanh.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
  refine ContinuousOn.sub ?_ continuousOn_const
  intro h hh
  have hc : ContinuousAt Real.coth (Real.pi * h) :=
    Real.continuousAt_coth (mul_pos Real.pi_pos hh).ne'
  exact (hc.comp (continuous_const.mul continuous_id).continuousAt).continuousWithinAt

/-- Half-line integrability of the Klich–Roy zero-mode integrand for every real parameter $x$. -/
theorem integrableOn_klichRoyIntegrand (x : ℝ) :
    IntegrableOn (fun h : ℝ ↦ Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1))
      (Set.Ioi 0) := by
  refine (integrableOn_t_div_exp_two_pi_sub_one.const_mul (2 * Real.pi * |x|)).mono'
    ((continuousOn_klichRoyIntegrand x).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  have hh_pos : 0 < h := hh
  have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coth_sub_one_nonneg hpih),
    coth_sub_one_eq_two_div_exp_sub_one hpih]
  have h_tanh : |Real.tanh (Real.pi * x * h)| ≤ Real.pi * |x| * h := by
    refine (abs_tanh_le_self _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh_pos]
  have hexp2 : 1 < Real.exp (2 * (Real.pi * h)) := Real.one_lt_exp_iff.mpr (by positivity)
  calc |Real.tanh (Real.pi * x * h)| * (2 / (Real.exp (2 * (Real.pi * h)) - 1))
      ≤ (Real.pi * |x| * h) * (2 / (Real.exp (2 * (Real.pi * h)) - 1)) :=
        mul_le_mul_of_nonneg_right h_tanh (by positivity)
    _ = (2 * Real.pi * |x|) * (h / (Real.exp (2 * Real.pi * h) - 1)) := by ring_nf

/-- Vanishing of the Klich–Roy zero-mode correction at $x = 0$: $\Delta S(0) = 0$. -/
theorem klichRoyDeltaS_zero : klichRoyDeltaS 0 = 0 := by
  simp [klichRoyDeltaS]

/-- Parity symmetry of the Klich–Roy zero-mode correction: $\Delta S(-x) = \Delta S(x)$. -/
theorem klichRoyDeltaS_even (x : ℝ) : klichRoyDeltaS (-x) = klichRoyDeltaS x := by
  simp only [klichRoyDeltaS, mul_neg, neg_mul, Real.tanh_neg, integral_neg]
  ring

/-- Nonnegativity of the Klich–Roy zero-mode correction for $x \ge 0$. -/
theorem klichRoyDeltaS_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klichRoyDeltaS x := by
  refine mul_nonneg (mul_nonneg Real.pi_pos.le hx) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun h hh ↦ ?_
  exact mul_nonneg (Real.tanh_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hx) hh.le))
    (coth_sub_one_nonneg (mul_pos Real.pi_pos hh))

/-- Monotonicity of the Klich–Roy zero-mode correction on $[0, \infty)$. -/
theorem klichRoyDeltaS_monoOn : MonotoneOn klichRoyDeltaS (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hint_x := integrableOn_klichRoyIntegrand x
  have hint_y := integrableOn_klichRoyIntegrand y
  have hint_le :
      (∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1)) ≤
        ∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * y * h) * (Real.coth (Real.pi * h) - 1) := by
    refine setIntegral_mono_on hint_x hint_y measurableSet_Ioi fun h hh ↦ ?_
    have hcoth : 0 ≤ Real.coth (Real.pi * h) - 1 := coth_sub_one_nonneg (mul_pos Real.pi_pos hh)
    have harg : Real.pi * x * h ≤ Real.pi * y * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le) hh.le
    exact mul_le_mul_of_nonneg_right (Real.tanh_strictMono.monotone harg) hcoth
  have hint_nonneg :
      0 ≤ ∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun h hh ↦ ?_
    exact mul_nonneg (Real.tanh_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hx0) hh.le))
      (coth_sub_one_nonneg (mul_pos Real.pi_pos hh))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hxy Real.pi_pos.le) hint_le hint_nonneg
    (mul_nonneg Real.pi_pos.le hy0)

/-- Exact evaluation of the Klich–Roy zero-mode correction at $x = 1$: $\Delta S(1) = \ln 2$. -/
theorem klichRoyDeltaS_one : klichRoyDeltaS 1 = Real.log 2 := by
  let F : ℝ → ℝ := fun h ↦ -Real.log (1 + Real.exp (-2 * Real.pi * h))
  have hF_cont : Continuous F := by
    refine Continuous.neg ?_
    exact Real.continuousOn_log.comp_continuous (by fun_prop)
      fun h ↦ (by positivity : 0 < 1 + Real.exp (-2 * Real.pi * h)).ne'
  have hF_deriv : ∀ h ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F
        (Real.pi * (Real.tanh (Real.pi * 1 * h) * (Real.coth (Real.pi * h) - 1))) h := by
    intro h hh
    have hh_pos : 0 < h := hh
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-2 * Real.pi * t))
        (-2 * Real.pi * Real.exp (-2 * Real.pi * h)) h := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (-2 * Real.pi) * t) (-2 * Real.pi) h := by
        simpa using (hasDerivAt_id h).const_mul (-2 * Real.pi)
      have hlin' : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * t) (-2 * Real.pi) h := by
        simpa [mul_assoc] using hlin
      simpa [mul_comm] using (hlin'.exp).const_add 1
    have hpos_arg : 1 + Real.exp (-2 * Real.pi * h) ≠ 0 :=
      (by positivity : 0 < 1 + Real.exp (-2 * Real.pi * h)).ne'
    refine (hinner.log hpos_arg).neg.congr_deriv ?_
    have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
    rw [mul_one, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero, coth_sub_one_eq_two_div_exp_sub_one hpih,
      Real.exp_neg, show Real.exp (2 * (Real.pi * h)) = Real.exp (Real.pi * h) ^ 2 by
        rw [sq, ← Real.exp_add]; ring_nf,
      show Real.exp (-2 * Real.pi * h) = (Real.exp (Real.pi * h) ^ 2)⁻¹ by
        rw [show -2 * Real.pi * h = -(2 * (Real.pi * h)) by ring, Real.exp_neg, sq,
          ← Real.exp_add]
        congr 2; ring]
    have hexp_gt : 1 < Real.exp (Real.pi * h) := Real.one_lt_exp_iff.mpr hpih
    have hd1 : Real.exp (Real.pi * h) + (Real.exp (Real.pi * h))⁻¹ ≠ 0 := by positivity
    have hd2 : Real.exp (Real.pi * h) ^ 2 - 1 ≠ 0 := by nlinarith
    have hd3 : 1 + (Real.exp (Real.pi * h) ^ 2)⁻¹ ≠ 0 := by positivity
    field_simp [(Real.exp_pos (Real.pi * h)).ne', hd1, hd2, hd3]
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun h : ℝ ↦ Real.exp (-2 * Real.pi * h)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hneg : (-2 * Real.pi : ℝ) < 0 := by linarith [Real.pi_pos]
      have ht := tendsto_id.const_mul_atTop_of_neg hneg
      refine ht.congr fun h ↦ ?_
      simp only [id_eq]
    have h1_lim : Tendsto (fun h : ℝ ↦ 1 + Real.exp (-2 * Real.pi * h)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp_lim
    have hlog_lim : Tendsto (fun h : ℝ ↦ -Real.log (1 + Real.exp (-2 * Real.pi * h)))
        atTop (𝓝 (-Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1_lim).neg
    simpa [F] using hlog_lim
  have hint : IntegrableOn
      (fun h : ℝ ↦ Real.pi * (Real.tanh (Real.pi * 1 * h) * (Real.coth (Real.pi * h) - 1)))
      (Set.Ioi 0) :=
    (integrableOn_klichRoyIntegrand 1).const_mul Real.pi
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    hF_cont.continuousWithinAt hF_deriv hint hF_lim
  simp only [mul_one] at hftc
  have hF0 : F 0 = -Real.log 2 := by
    simp only [F, mul_zero, Real.exp_zero]
    norm_num
  rw [klichRoyDeltaS, mul_one, ← MeasureTheory.integral_const_mul, hftc, hF0, sub_neg_eq_add,
    zero_add]

/-- Exact evaluation of the half-chain Klich–Roy interface entanglement offset at $x = 1/2$:
$\frac{1}{2}\Delta S(1/2) = -\frac{1}{4} + \frac{1}{2}\ln 2$. -/
theorem half_klichRoyDeltaS_half :
    (1 / 2 : ℝ) * klichRoyDeltaS (1 / 2) = -1 / 4 + (1 / 2 : ℝ) * Real.log 2 := by
  let G : ℝ → ℝ := fun h ↦
    -(2 * (1 + Real.exp (-Real.pi * h)))⁻¹ - (1 / 2 : ℝ) * Real.log (1 + Real.exp (-Real.pi * h))
  have hG_cont : Continuous G := by
    refine Continuous.sub ?_ (Continuous.mul continuous_const
      (Real.continuousOn_log.comp_continuous (by fun_prop)
        fun h ↦ (by positivity : 0 < 1 + Real.exp (-Real.pi * h)).ne'))
    exact Continuous.neg (Continuous.inv₀ (by fun_prop)
      fun h ↦ (by positivity : 0 < 2 * (1 + Real.exp (-Real.pi * h))).ne')
  have hG_deriv : ∀ h ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G
        ((Real.pi / 4) *
          (Real.tanh (Real.pi * (1 / 2) * h) * (Real.coth (Real.pi * h) - 1))) h := by
    intro h hh
    have hh_pos : 0 < h := hh
    have hexp_d : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-Real.pi * t))
        (-Real.pi * Real.exp (-Real.pi * h)) h := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (-Real.pi) * t) (-Real.pi) h := by
        simpa using (hasDerivAt_id h).const_mul (-Real.pi)
      have hlin' : HasDerivAt (fun t : ℝ ↦ -Real.pi * t) (-Real.pi) h := by
        simpa [mul_assoc] using hlin
      simpa [mul_comm] using (hlin'.exp).const_add 1
    have h1_ne : 1 + Real.exp (-Real.pi * h) ≠ 0 :=
      (by positivity : 0 < 1 + Real.exp (-Real.pi * h)).ne'
    have h2_ne : 2 * (1 + Real.exp (-Real.pi * h)) ≠ 0 :=
      (by positivity : 0 < 2 * (1 + Real.exp (-Real.pi * h))).ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(2 * (1 + Real.exp (-Real.pi * t)))⁻¹)
        (-(-(2 * (-Real.pi * Real.exp (-Real.pi * h))) / (2 * (1 + Real.exp (-Real.pi * h))) ^ 2))
        h :=
      ((hexp_d.const_mul 2).inv h2_ne).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + Real.exp (-Real.pi * t)))
        ((1 / 2 : ℝ) * ((-Real.pi * Real.exp (-Real.pi * h)) / (1 + Real.exp (-Real.pi * h)))) h :=
      (hexp_d.log h1_ne).const_mul (1 / 2 : ℝ)
    refine (hd1.sub hd2).congr_deriv ?_
    set u : ℝ := Real.pi * (1 / 2) * h
    have hu_pos : 0 < u := by positivity
    have hpih : Real.pi * h = 2 * u := by dsimp [u]; ring
    rw [hpih, show -Real.pi * h = -(2 * u) by dsimp [u]; ring, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
      coth_sub_one_eq_two_div_exp_sub_one (by positivity), Real.exp_neg, Real.exp_neg,
      show Real.exp (2 * u) = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
      show Real.exp (2 * (2 * u)) = Real.exp u ^ 4 by
        rw [show 2 * (2 * u) = 4 * u by ring, show (4 : ℝ) * u = (u + u) + (u + u) by ring,
          Real.exp_add, Real.exp_add]; ring]
    have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
    have hden1 : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp u ^ 4 - 1 ≠ 0 := by
      have : 1 < Real.exp u ^ 4 := one_lt_pow₀ hexp_gt (by norm_num)
      linarith
    have hden3 : 1 + (Real.exp u ^ 2)⁻¹ ≠ 0 := by positivity
    field_simp [(Real.exp_pos u).ne', hden1, hden2, hden3]
    ring
  have hG_lim : Tendsto G atTop (𝓝 (-1 / 2)) := by
    have hexp_lim : Tendsto (fun h : ℝ ↦ Real.exp (-Real.pi * h)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have ht := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
      refine ht.congr fun h ↦ ?_
      simp only [id_eq]
    have h1_lim : Tendsto (fun h : ℝ ↦ 1 + Real.exp (-Real.pi * h)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp_lim
    have hterm1 : Tendsto (fun h : ℝ ↦ -(2 * (1 + Real.exp (-Real.pi * h)))⁻¹)
        atTop (𝓝 (-(2 * (1 : ℝ))⁻¹)) :=
      ((h1_lim.const_mul 2).inv₀ (by norm_num)).neg
    have hterm2 : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + Real.exp (-Real.pi * h)))
        atTop (𝓝 ((1 / 2 : ℝ) * Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1_lim).const_mul (1 / 2 : ℝ)
    convert hterm1.sub hterm2 using 2
    rw [Real.log_one]; norm_num
  have hint : IntegrableOn
      (fun h : ℝ ↦ (Real.pi / 4) *
        (Real.tanh (Real.pi * (1 / 2) * h) * (Real.coth (Real.pi * h) - 1)))
      (Set.Ioi 0) :=
    (integrableOn_klichRoyIntegrand (1 / 2)).const_mul (Real.pi / 4)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    hG_cont.continuousWithinAt hG_deriv hint hG_lim
  have hG0 : G 0 = -1 / 4 - (1 / 2 : ℝ) * Real.log 2 := by
    simp only [G, mul_zero, Real.exp_zero]
    ring_nf
  have hmul : (1 / 2 : ℝ) * klichRoyDeltaS (1 / 2) =
      ∫ h in Set.Ioi (0 : ℝ),
        (Real.pi / 4) * (Real.tanh (Real.pi * (1 / 2) * h) * (Real.coth (Real.pi * h) - 1)) := by
    rw [klichRoyDeltaS, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext h; ring
  rw [hmul, hftc, hG0]
  ring

/-- Sharp global quadratic upper bound on the Klich–Roy zero-mode contribution:
$\Delta S(x) \le \frac{\pi^2}{12} x^2$ for all $x \ge 0$. -/
theorem klichRoyDeltaS_le_pi_sq_div_twelve_mul_sq {x : ℝ} (hx : 0 ≤ x) :
    klichRoyDeltaS x ≤ Real.pi ^ 2 / 12 * x ^ 2 := by
  have hint_x := integrableOn_klichRoyIntegrand x
  have hint_dom : IntegrableOn
      (fun h : ℝ ↦ (2 * Real.pi * x) * (h / (Real.exp (2 * Real.pi * h) - 1))) (Set.Ioi 0) :=
    integrableOn_t_div_exp_two_pi_sub_one.const_mul (2 * Real.pi * x)
  have hint_le :
      (∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1)) ≤
        ∫ h in Set.Ioi (0 : ℝ), (2 * Real.pi * x) * (h / (Real.exp (2 * Real.pi * h) - 1)) := by
    refine setIntegral_mono_on hint_x hint_dom measurableSet_Ioi fun h hh ↦ ?_
    have hh_pos : 0 < h := hh
    have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
    rw [coth_sub_one_eq_two_div_exp_sub_one hpih]
    have htanh : Real.tanh (Real.pi * x * h) ≤ Real.pi * x * h :=
      Real.tanh_le_self (mul_nonneg (mul_nonneg Real.pi_pos.le hx) hh_pos.le)
    have hexp2 : 1 < Real.exp (2 * (Real.pi * h)) := Real.one_lt_exp_iff.mpr (by positivity)
    calc Real.tanh (Real.pi * x * h) * (2 / (Real.exp (2 * (Real.pi * h)) - 1))
        ≤ (Real.pi * x * h) * (2 / (Real.exp (2 * (Real.pi * h)) - 1)) :=
          mul_le_mul_of_nonneg_right htanh (by positivity)
      _ = (2 * Real.pi * x) * (h / (Real.exp (2 * Real.pi * h) - 1)) := by ring_nf
  calc klichRoyDeltaS x
      = Real.pi * x *
          ∫ h in Set.Ioi (0 : ℝ), Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1) := by
        rfl
    _ ≤ Real.pi * x *
          ∫ h in Set.Ioi (0 : ℝ), (2 * Real.pi * x) * (h / (Real.exp (2 * Real.pi * h) - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (mul_nonneg Real.pi_pos.le hx)
    _ = Real.pi * x * ((2 * Real.pi * x) * (1 / 24)) := by
        rw [MeasureTheory.integral_const_mul, Real.integral_t_div_exp_two_pi_sub_one]
    _ = Real.pi ^ 2 / 12 * x ^ 2 := by ring

/-- Small-$x$ quadratic asymptotic limit of the Klich–Roy zero-mode correction:
$\lim_{x \to 0^+} \frac{\Delta S(x)}{x^2} = \frac{\pi^2}{12}$. -/
theorem tendsto_klichRoyDeltaS_div_sq :
    Filter.Tendsto (fun x : ℝ ↦ klichRoyDeltaS x / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 12)) := by
  let F : ℝ → ℝ → ℝ := fun x h ↦
    (Real.pi * Real.tanh (Real.pi * x * h) / x) * (Real.coth (Real.pi * h) - 1)
  let bound : ℝ → ℝ := fun h ↦ 2 * Real.pi ^ 2 * (h / (Real.exp (2 * Real.pi * h) - 1))
  have hF_meas : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards with x
    have heq : F x = fun h ↦ (Real.pi / x) *
        (Real.tanh (Real.pi * x * h) * (Real.coth (Real.pi * h) - 1)) := by
      ext h; ring
    rw [heq]
    exact ((integrableOn_klichRoyIntegrand x).const_mul (Real.pi / x)).aestronglyMeasurable
  have hF_bound : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ h ∂(volume.restrict (Set.Ioi 0)), ‖F x h‖ ≤ bound h := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hh_pos : 0 < h := hh
    have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
    simp only [F, bound, Real.norm_eq_abs]
    rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hx_pos,
      abs_of_nonneg (coth_sub_one_nonneg hpih), coth_sub_one_eq_two_div_exp_sub_one hpih]
    have htanh : |Real.tanh (Real.pi * x * h)| ≤ Real.pi * x * h :=
      (abs_tanh_le_self _).trans_eq
        (abs_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hx_pos.le) hh_pos.le))
    have hexp2 : 1 < Real.exp (2 * (Real.pi * h)) := Real.one_lt_exp_iff.mpr (by positivity)
    calc Real.pi * |Real.tanh (Real.pi * x * h)| / x * (2 / (Real.exp (2 * (Real.pi * h)) - 1))
        ≤ Real.pi * (Real.pi * x * h) / x * (2 / (Real.exp (2 * (Real.pi * h)) - 1)) := by
          gcongr
      _ = 2 * Real.pi ^ 2 * (h / (Real.exp (2 * Real.pi * h) - 1)) := by
          field_simp [hx_pos.ne']
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    integrableOn_t_div_exp_two_pi_sub_one.const_mul (2 * Real.pi ^ 2)
  have hF_lim : ∀ᵐ h ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun x ↦ F x h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (bound h)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hh_pos : 0 < h := hh
    have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh_pos
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.tanh (Real.pi * x * h)) (Real.pi * h) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (Real.pi * h) * x) (Real.pi * h) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi * h)
      have hlin' : HasDerivAt (fun x : ℝ ↦ Real.pi * x * h) (Real.pi * h) 0 := by
        refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
        ring
      have hc := (Real.hasDerivAt_tanh (Real.pi * 0 * h)).comp 0 hlin'
      change HasDerivAt (fun x : ℝ ↦ Real.tanh (Real.pi * x * h))
        ((1 / Real.cosh (Real.pi * 0 * h) ^ 2) * (Real.pi * h)) 0 at hc
      refine hc.congr_deriv ?_
      simp
    have hslope : Tendsto (fun x : ℝ ↦ Real.tanh (Real.pi * x * h) / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * h)) := by
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
      simpa [div_eq_inv_mul, Real.tanh_zero] using hs
    have hlim_eq : Real.pi * (Real.pi * h) * (Real.coth (Real.pi * h) - 1) = bound h := by
      rw [coth_sub_one_eq_two_div_exp_sub_one hpih]
      dsimp [bound]
      ring_nf
    rw [← hlim_eq]
    refine ((hslope.const_mul Real.pi).mul_const (Real.coth (Real.pi * h) - 1)).congr fun x ↦ ?_
    dsimp [F]
    ring
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas hF_bound hbound_int hF_lim
  have hlim_val : ∫ h in Set.Ioi (0 : ℝ), bound h = Real.pi ^ 2 / 12 := by
    dsimp [bound]
    rw [MeasureTheory.integral_const_mul, Real.integral_t_div_exp_two_pi_sub_one]
    ring
  rw [hlim_val] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
  rw [klichRoyDeltaS, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
  dsimp [F]
  field_simp [hx0]

end KlichRoyZeroMode

/-! ### Eisler–Peschel–Brehm–Brunner Interface Effective Central Charge -/

section EffectiveCentralCharge

/-- Literal formula for the interface effective central charge $c_{\mathrm{eff}}(s)$ as printed
in the source preprint (which omits an overall factor of $3$; see `ceff`). -/
def ceffLiteral (s : ℝ) : ℝ :=
  s / 6 - 1 / 6 - (1 / Real.pi ^ 2) *
    ((s + 1) * Real.log (s + 1) * Real.log s +
     (s - 1) * (TauCeti.Polylog.polylog 2 (1 - s)).re +
     (s + 1) * (TauCeti.Polylog.polylog 2 (-s)).re)

/-- Definitional unfolding of `ceffLiteral`. -/
theorem ceffLiteral_def (s : ℝ) :
    ceffLiteral s = s / 6 - 1 / 6 - (1 / Real.pi ^ 2) *
      ((s + 1) * Real.log (s + 1) * Real.log s +
       (s - 1) * (TauCeti.Polylog.polylog 2 (1 - s)).re +
       (s + 1) * (TauCeti.Polylog.polylog 2 (-s)).re) := by
  rfl

/-- Corrected Eisler–Peschel–Brehm–Brunner interface effective central charge
$c_{\mathrm{eff}}(s) = 3\,c_{\mathrm{eff}}^{\mathrm{lit}}(s)$ for transmission parameter
$s \in [0, 1]$, normalized so that $c_{\mathrm{eff}}(1) = 1/2$. -/
def ceff (s : ℝ) : ℝ :=
  3 * ceffLiteral s

/-- Definitional unfolding of `ceff`. -/
theorem ceff_def (s : ℝ) : ceff s = 3 * ceffLiteral s := by
  rfl

/-- Transmission parameter $s(b) = \frac{2|b|}{1 + b^2} \in [0, 1]$ associated with a defect
coupling $b \in \mathbb{R}$. -/
def transmissionParam (b : ℝ) : ℝ :=
  2 * |b| / (1 + b ^ 2)

/-- Definitional unfolding of `transmissionParam`. -/
theorem transmissionParam_def (b : ℝ) : transmissionParam b = 2 * |b| / (1 + b ^ 2) := by
  rfl

/-- Interface effective central charge $c_{\mathrm{eff}}(s(b))$ as a function of the defect
coupling strength $b \in \mathbb{R}$. -/
def ceffDefect (b : ℝ) : ℝ :=
  ceff (transmissionParam b)

/-- Definitional unfolding of `ceffDefect`. -/
theorem ceffDefect_def (b : ℝ) : ceffDefect b = ceff (transmissionParam b) := by
  rfl

/-- Trigonometric parametrization of the transmission parameter:
$|\sin(2\varphi)| = \frac{2|\cot\varphi|}{1 + \cot^2\varphi}$ for all $\varphi \in \mathbb{R}$
(at $\sin\varphi = 0$, Mathlib's $\cot\varphi = 0$ gives $0 = 0$, matching the $b \to \pm\infty$
limit). -/
theorem abs_sin_two_mul_of_cot (φ : ℝ) :
    |Real.sin (2 * φ)| = transmissionParam (Real.cot φ) := by
  by_cases hsin : Real.sin φ = 0
  · rw [Real.sin_two_mul, hsin, mul_zero, zero_mul, abs_zero, Real.cot_eq_cos_div_sin, hsin,
      div_zero, transmissionParam, abs_zero, mul_zero, zero_div]
  · rw [Real.sin_two_mul, transmissionParam, Real.cot_eq_cos_div_sin, abs_div, div_pow,
      abs_mul, abs_mul, abs_two, ← sq_abs (Real.sin φ)]
    have habs_sin : |Real.sin φ| ≠ 0 := abs_ne_zero.mpr hsin
    have hden : 1 + Real.cos φ ^ 2 / |Real.sin φ| ^ 2 ≠ 0 := by positivity
    field_simp [habs_sin, hden]
    rw [sq_abs (Real.sin φ), Real.sin_sq_add_cos_sq]
    ring

/-- Nonnegativity of the transmission parameter: $0 \le s(b)$ for all $b \in \mathbb{R}$. -/
theorem transmissionParam_nonneg (b : ℝ) : 0 ≤ transmissionParam b := by
  rw [transmissionParam]
  positivity

/-- Upper bound on the transmission parameter: $s(b) \le 1$ for all $b \in \mathbb{R}$. -/
theorem transmissionParam_le_one (b : ℝ) : transmissionParam b ≤ 1 := by
  rw [transmissionParam, div_le_one (by positivity)]
  nlinarith [sq_nonneg (1 - |b|), sq_abs b]

/-- Characterization of unit transmission: $s(b) = 1 \iff |b| = 1$. -/
theorem transmissionParam_eq_one_iff (b : ℝ) : transmissionParam b = 1 ↔ |b| = 1 := by
  rw [transmissionParam, div_eq_one_iff_eq (by positivity)]
  have hsq : (|b| - 1) ^ 2 = (1 + b ^ 2) - 2 * |b| := by
    rw [sub_sq, sq_abs]
    ring
  constructor
  · intro h
    have h0 : (|b| - 1) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h
    have h0 : (|b| - 1) ^ 2 = 0 := by rw [h, sub_self, zero_pow two_ne_zero]
    linarith

/-- Transmission parameter at zero coupling: $s(0) = 0$. -/
theorem transmissionParam_zero : transmissionParam 0 = 0 := by
  simp [transmissionParam]

/-- Parity symmetry of the transmission parameter: $s(-b) = s(b)$. -/
theorem transmissionParam_neg (b : ℝ) : transmissionParam (-b) = transmissionParam b := by
  simp [transmissionParam]

/-- Inversion symmetry of the transmission parameter:
$s(b^{-1}) = s(b)$ for all $b \in \mathbb{R}$. -/
theorem transmissionParam_inv (b : ℝ) : transmissionParam b⁻¹ = transmissionParam b := by
  by_cases hb : b = 0
  · subst hb; simp [transmissionParam]
  · rw [transmissionParam, transmissionParam, abs_inv, inv_pow]
    have habs : |b| ≠ 0 := abs_ne_zero.mpr hb
    have h1 : 1 + (b ^ 2)⁻¹ ≠ 0 := by positivity
    have h2 : 1 + b ^ 2 ≠ 0 := by positivity
    field_simp [hb, habs, h1, h2]
    rw [sq_abs b]
    ring

/-- Literal preprint formula evaluation at $s = 1$: $c_{\mathrm{eff}}^{\mathrm{lit}}(1) = 1/6$. -/
theorem ceffLiteral_one_eq : ceffLiteral 1 = 1 / 6 := by
  rw [ceffLiteral]
  simp only [sub_self, zero_mul, add_zero, Real.log_one, mul_zero, zero_add]
  have hneg1 : (TauCeti.Polylog.polylog 2 (-(1 : ℝ))).re = -(Real.pi ^ 2 / 12) := by
    have h : (-(1 : ℝ) : ℂ) = (-1 : ℂ) := by push_cast; rfl
    rw [h, TauCeti.Polylog.polylog_two_neg_one]
    have hpi : (-(Real.pi ^ 2 / 12 : ℂ)) = ((-(Real.pi ^ 2 / 12) : ℝ) : ℂ) := by push_cast; rfl
    rw [hpi, Complex.ofReal_re]
  rw [hneg1]
  field_simp [Real.pi_ne_zero]
  ring

/-- Preprint discrepancy witness: at $s = 1$, the literal formula yields $1/6 \ne 1/2$. -/
theorem ceffLiteral_one_ne_half : ceffLiteral 1 ≠ 1 / 2 := by
  rw [ceffLiteral_one_eq]
  norm_num

/-- Interface effective central charge at zero transmission: $c_{\mathrm{eff}}(0) = 0$. -/
theorem ceff_zero : ceff 0 = 0 := by
  rw [ceff, ceffLiteral]
  simp only [zero_div, zero_sub, zero_add, Real.log_one, Real.log_zero, mul_zero]
  have hone : (TauCeti.Polylog.polylog 2 (1 - (0 : ℝ))).re = Real.pi ^ 2 / 6 := by
    have h : (1 - ((0 : ℝ) : ℂ)) = (1 : ℂ) := by push_cast; ring
    rw [h, TauCeti.Polylog.polylog_two_one]
    have hpi : ((Real.pi ^ 2 / 6 : ℂ)) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [hpi, Complex.ofReal_re]
  have hzero : (TauCeti.Polylog.polylog 2 (-(0 : ℝ))).re = 0 := by
    simp
  rw [hone, hzero]
  field_simp [Real.pi_ne_zero]
  ring_nf

/-- Interface effective central charge at unit transmission: $c_{\mathrm{eff}}(1) = 1/2$. -/
theorem ceff_one : ceff 1 = 1 / 2 := by
  rw [ceff, ceffLiteral_one_eq]
  norm_num

/-- First derivative of the interface effective central charge on $(0, 1)$:
$c_{\mathrm{eff}}'(s) = \frac{1}{2} - \frac{3}{\pi^2}\big[\ln(s+1)\ln s +
\mathrm{Re}\,\mathrm{Li}_2(1-s) + \mathrm{Re}\,\mathrm{Li}_2(-s)\big]$. -/
def ceffDeriv (s : ℝ) : ℝ :=
  1 / 2 - (3 / Real.pi ^ 2) *
    (Real.log (s + 1) * Real.log s +
     (TauCeti.Polylog.polylog 2 (1 - s)).re +
     (TauCeti.Polylog.polylog 2 (-s)).re)

/-- Definitional unfolding of `ceffDeriv`. -/
theorem ceffDeriv_def (s : ℝ) :
    ceffDeriv s = 1 / 2 - (3 / Real.pi ^ 2) *
      (Real.log (s + 1) * Real.log s +
       (TauCeti.Polylog.polylog 2 (1 - s)).re +
       (TauCeti.Polylog.polylog 2 (-s)).re) := by
  rfl

/-- Second derivative of the interface effective central charge on $(0, 1)$:
$c_{\mathrm{eff}}''(s) = -\frac{6 \ln s}{\pi^2 (1 - s^2)}$. -/
def ceffSecondDeriv (s : ℝ) : ℝ :=
  -(6 * Real.log s) / (Real.pi ^ 2 * (1 - s ^ 2))

/-- Definitional unfolding of `ceffSecondDeriv`. -/
theorem ceffSecondDeriv_def (s : ℝ) :
    ceffSecondDeriv s = -(6 * Real.log s) / (Real.pi ^ 2 * (1 - s ^ 2)) := by
  rfl

private lemma hasDerivAt_re_polylog_one_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun x : ℝ ↦ (TauCeti.Polylog.polylog 2 (1 - (x : ℂ))).re)
      (Real.log s / (1 - s)) s := by
  let w : ℝ → ℂ := fun x ↦ 1 - (x : ℂ)
  have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := by
    change HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (Complex.ofRealCLM 1) s
    exact Complex.ofRealCLM.hasDerivAt
  have hw : HasDerivAt w (-1 : ℂ) s := hof.const_sub (1 : ℂ)
  have hw0 : w s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [w, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have h1w : 1 - w s ∈ Complex.slitPlane := by
    left
    simp only [w, sub_sub_cancel, Complex.ofReal_re]
    exact hs0
  have hpoly : HasDerivAt (fun x : ℝ ↦ TauCeti.Polylog.polylog 2 (w x))
      ((-Complex.log (1 - w s) / w s) * (-1 : ℂ)) s := by
    have hd := (TauCeti.Polylog.hasDerivAt_polylog_two h1w hw0).hasFDerivAt.restrictScalars ℝ
    simpa [Function.comp_def, smul_eq_mul] using hd.comp_hasDerivAt s hw
  have hre : HasDerivAt (fun x : ℝ ↦ (TauCeti.Polylog.polylog 2 (w x)).re)
      (((-Complex.log (1 - w s) / w s) * (-1 : ℂ)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hpoly
  refine hre.congr_deriv ?_
  have hrew : (-Complex.log (1 - w s) / w s) * (-1 : ℂ) = ((Real.log s / (1 - s) : ℝ) : ℂ) := by
    have hlog : Complex.log (1 - w s) = (Real.log s : ℂ) := by
      simp only [w, sub_sub_cancel]
      exact (Complex.ofReal_log hs0.le).symm
    have hden : w s = ((1 - s : ℝ) : ℂ) := by
      simp only [w]
      push_cast; rfl
    rw [hlog, hden]
    push_cast
    ring
  rw [hrew, Complex.ofReal_re]

private lemma hasDerivAt_re_polylog_neg {s : ℝ} (hs0 : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (TauCeti.Polylog.polylog 2 (-(x : ℂ))).re)
      (-Real.log (s + 1) / s) s := by
  let w : ℝ → ℂ := fun x ↦ -(x : ℂ)
  have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := by
    change HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (Complex.ofRealCLM 1) s
    exact Complex.ofRealCLM.hasDerivAt
  have hw : HasDerivAt w (-1 : ℂ) s := hof.neg
  have hw0 : w s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [w, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have h1w : 1 - w s ∈ Complex.slitPlane := by
    left
    simp only [w, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hpoly : HasDerivAt (fun x : ℝ ↦ TauCeti.Polylog.polylog 2 (w x))
      ((-Complex.log (1 - w s) / w s) * (-1 : ℂ)) s := by
    have hd := (TauCeti.Polylog.hasDerivAt_polylog_two h1w hw0).hasFDerivAt.restrictScalars ℝ
    simpa [Function.comp_def, smul_eq_mul] using hd.comp_hasDerivAt s hw
  have hre : HasDerivAt (fun x : ℝ ↦ (TauCeti.Polylog.polylog 2 (w x)).re)
      (((-Complex.log (1 - w s) / w s) * (-1 : ℂ)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hpoly
  refine hre.congr_deriv ?_
  have hrew : (-Complex.log (1 - w s) / w s) * (-1 : ℂ) =
      ((-Real.log (s + 1) / s : ℝ) : ℂ) := by
    have hlog : Complex.log (1 - w s) = (Real.log (s + 1) : ℂ) := by
      have h1 : 1 - w s = ((s + 1 : ℝ) : ℂ) := by
        simp only [w, sub_neg_eq_add]
        push_cast; ring
      rw [h1]
      exact (Complex.ofReal_log (by linarith)).symm
    rw [hlog]
    dsimp [w]
    push_cast
    ring
  rw [hrew, Complex.ofReal_re]

private lemma hasDerivAt_ceff {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ceff (ceffDeriv s) s := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hs1_pos : 0 < s + 1 := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x / 6 - 1 / 6) (1 / 6) s := by
    simpa using ((hasDerivAt_id s).div_const 6).sub_const (1 / 6 : ℝ)
  have hd_add1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := by
    simpa using (hasDerivAt_id s).add_const (1 : ℝ)
  have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (s + 1)) s := by
    simpa [one_div] using hd_add1.log hs1_pos.ne'
  have hd_log : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0.ne'
  have hd_term1 : HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.log (x + 1) * Real.log x)
      ((1 * Real.log (s + 1) + (s + 1) * (1 / (s + 1))) * Real.log s +
        (s + 1) * Real.log (s + 1) * s⁻¹) s :=
    (hd_add1.mul hd_log1).mul hd_log
  have hd_sub1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
  have hd_term2 : HasDerivAt (fun x : ℝ ↦ (x - 1) * (TauCeti.Polylog.polylog 2 (1 - x)).re)
      (1 * (TauCeti.Polylog.polylog 2 (1 - s)).re + (s - 1) * (Real.log s / (1 - s))) s :=
    hd_sub1.mul (hasDerivAt_re_polylog_one_sub hs0 hs1)
  have hd_term3 : HasDerivAt (fun x : ℝ ↦ (x + 1) * (TauCeti.Polylog.polylog 2 (-x)).re)
      (1 * (TauCeti.Polylog.polylog 2 (-s)).re + (s + 1) * (-Real.log (s + 1) / s)) s :=
    hd_add1.mul (hasDerivAt_re_polylog_neg hs0)
  have hd_sum := (hd_term1.add hd_term2).add hd_term3
  have hd_lit := hd_lin.sub (hd_sum.const_mul (1 / Real.pi ^ 2))
  refine (hd_lit.const_mul 3).congr_deriv ?_
  rw [ceffDeriv]
  field_simp [hs0.ne', hs1_pos.ne', h1s_pos.ne', Real.pi_ne_zero]
  ring

/-- Differentiability of the interface effective central charge on $(0, 1)$ with derivative
`ceffDeriv`. -/
theorem hasDerivWithinAt_ceff {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt ceff (ceffDeriv s) (Set.Ioo 0 1) s :=
  (hasDerivAt_ceff hs).hasDerivWithinAt

private lemma hasDerivAt_ceffDeriv {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ceffDeriv (ceffSecondDeriv s) s := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hs1_pos : 0 < s + 1 := by linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have hd_add1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := by
    simpa using (hasDerivAt_id s).add_const (1 : ℝ)
  have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (s + 1)) s := by
    simpa [one_div] using hd_add1.log hs1_pos.ne'
  have hd_log : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0.ne'
  have hd_term1 : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1) * Real.log x)
      ((1 / (s + 1)) * Real.log s + Real.log (s + 1) * s⁻¹) s :=
    hd_log1.mul hd_log
  have hd_term2 := hasDerivAt_re_polylog_one_sub hs0 hs1
  have hd_term3 := hasDerivAt_re_polylog_neg hs0
  have hd_sum := (hd_term1.add hd_term2).add hd_term3
  have hd_all := (hd_sum.const_mul (3 / Real.pi ^ 2)).const_sub (1 / 2 : ℝ)
  refine hd_all.congr_deriv ?_
  rw [ceffSecondDeriv]
  have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith
  field_simp [hs0.ne', hs1_pos.ne', h1s_pos.ne', h1s2, Real.pi_ne_zero]
  ring

/-- Second differentiability of the interface effective central charge on $(0, 1)$ with
second derivative `ceffSecondDeriv`. -/
theorem hasDerivWithinAt_ceffDeriv {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt ceffDeriv (ceffSecondDeriv s) (Set.Ioo 0 1) s :=
  (hasDerivAt_ceffDeriv hs).hasDerivWithinAt

/-- Strict positivity of the second derivative $c_{\mathrm{eff}}''(s) > 0$ on $(0, 1)$. -/
theorem ceffSecondDeriv_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ceffSecondDeriv s := by
  rw [ceffSecondDeriv]
  have hlog : Real.log s < 0 := Real.log_neg hs.1 hs.2
  have hsq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  exact div_pos (by linarith) (mul_pos (sq_pos_of_pos Real.pi_pos) (by linarith))

private lemma continuousOn_log_add_one_mul_log :
    ContinuousOn (fun s : ℝ ↦ Real.log (s + 1) * Real.log s) (Set.Ici 0) := by
  let q : ℝ → ℝ := fun s ↦ if s = 0 then 1 else Real.log (s + 1) / s
  have hq_cont : ContinuousOn q (Set.Ici 0) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) 1 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
        have hne : (0 : ℝ) + 1 ≠ 0 := by norm_num
        simpa using h1.log hne
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope
      have hcat : ContinuousAt q 0 := by
        rw [ContinuousAt, show q 0 = 1 by simp [q], Metric.tendsto_nhds_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hslope ε hε
        refine ⟨δ, hδ, fun x hx ↦ ?_⟩
        by_cases hx0 : x = 0
        · subst hx0; simpa [q] using hε
        · simpa [q, hx0, div_eq_inv_mul] using hball hx0 hx
      exact hcat.continuousWithinAt
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h1pos : 0 < s + 1 := by linarith
      have hcat : ContinuousAt (fun x : ℝ ↦ Real.log (x + 1) / x) s := by
        fun_prop (disch := positivity)
      have hev : (fun x : ℝ ↦ Real.log (x + 1) / x) =ᶠ[𝓝 s] q := by
        filter_upwards [eventually_ne_nhds hs0] with x hx
        simp [q, hx]
      exact (hcat.congr hev).continuousWithinAt
  have hprod : ContinuousOn (fun s : ℝ ↦ q s * (s * Real.log s)) (Set.Ici 0) :=
    hq_cont.mul Real.continuous_mul_log.continuousOn
  refine hprod.congr fun s _ ↦ ?_
  by_cases hs0 : s = 0
  · subst hs0; simp [q]
  · simp only [q, hs0, ↓reduceIte]
    field_simp [hs0]

private lemma continuousOn_polylog_one_sub_Icc :
    ContinuousOn (fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (1 - s)).re) (Set.Icc 0 1) := by
  have hmap : MapsTo (fun s : ℝ ↦ (1 - (s : ℂ))) (Set.Icc (0 : ℝ) 1) (Metric.closedBall 0 1) := by
    intro s hs
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right,
      show 1 - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  have hcomp := TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp
    (continuous_const.sub Complex.continuous_ofReal).continuousOn hmap
  exact Complex.continuous_re.continuousOn.comp hcomp (mapsTo_univ _ _)

private lemma continuousOn_polylog_neg_Icc :
    ContinuousOn (fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (-s)).re) (Set.Icc 0 1) := by
  have hmap : MapsTo (fun s : ℝ ↦ (-(s : ℂ))) (Set.Icc (0 : ℝ) 1) (Metric.closedBall 0 1) := by
    intro s hs
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_of_nonneg hs.1]
    exact hs.2
  have hcomp := TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp
    Complex.continuous_ofReal.neg.continuousOn hmap
  exact Complex.continuous_re.continuousOn.comp hcomp (mapsTo_univ _ _)

/-- Continuity of the interface effective central charge $c_{\mathrm{eff}}$ on $[0, 1]$. -/
theorem continuousOn_ceff : ContinuousOn ceff (Set.Icc 0 1) := by
  have hlin : ContinuousOn (fun s : ℝ ↦ s / 6 - 1 / 6) (Set.Icc 0 1) := by fun_prop
  have hlog : ContinuousOn (fun s : ℝ ↦ (s + 1) * (Real.log (s + 1) * Real.log s))
      (Set.Icc 0 1) :=
    (continuous_id.add continuous_const).continuousOn.mul
      (continuousOn_log_add_one_mul_log.mono Set.Icc_subset_Ici_self)
  have hp1 : ContinuousOn (fun s : ℝ ↦ (s - 1) * (TauCeti.Polylog.polylog 2 (1 - s)).re)
      (Set.Icc 0 1) :=
    (continuous_id.sub continuous_const).continuousOn.mul continuousOn_polylog_one_sub_Icc
  have hp2 : ContinuousOn (fun s : ℝ ↦ (s + 1) * (TauCeti.Polylog.polylog 2 (-s)).re)
      (Set.Icc 0 1) :=
    (continuous_id.add continuous_const).continuousOn.mul continuousOn_polylog_neg_Icc
  have hbr : ContinuousOn (fun s : ℝ ↦
      (s + 1) * Real.log (s + 1) * Real.log s +
      (s - 1) * (TauCeti.Polylog.polylog 2 (1 - s)).re +
      (s + 1) * (TauCeti.Polylog.polylog 2 (-s)).re) (Set.Icc 0 1) :=
    ((hlog.congr fun s _ ↦ by ring).add hp1).add hp2
  exact continuousOn_const.mul (hlin.sub (continuousOn_const.mul hbr))

private lemma tendsto_ceffDeriv_zero_right :
    Tendsto ceffDeriv (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_to_Icc : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Icc 0 1) :=
    nhdsWithin_le_of_mem (mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num,
      fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩)
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (s + 1) * Real.log s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := (continuousOn_log_add_one_mul_log 0 (by simp)).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    simpa using ht
  have hp1 : Tendsto (fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (1 - s)).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 / 6)) := by
    have ht := (continuousOn_polylog_one_sub_Icc 0 (by simp)).tendsto.mono_left h_to_Icc
    have hone : (TauCeti.Polylog.polylog 2 (1 - (0 : ℝ))).re = Real.pi ^ 2 / 6 := by
      have h : (1 - ((0 : ℝ) : ℂ)) = (1 : ℂ) := by push_cast; ring
      rw [h, TauCeti.Polylog.polylog_two_one]
      have hpi : ((Real.pi ^ 2 / 6 : ℂ)) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
      rw [hpi, Complex.ofReal_re]
    rwa [hone] at ht
  have hp2 : Tendsto (fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (-s)).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := (continuousOn_polylog_neg_Icc 0 (by simp)).tendsto.mono_left h_to_Icc
    have hzero : (TauCeti.Polylog.polylog 2 (-(0 : ℝ))).re = 0 := by simp
    rwa [hzero] at ht
  have hcomb := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
    (((hlog.add hp1).add hp2).const_mul (3 / Real.pi ^ 2))
  have hlim : (1 / 2 : ℝ) - (3 / Real.pi ^ 2) * (0 + Real.pi ^ 2 / 6 + 0) = 0 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hlim] at hcomb
  exact hcomb

private lemma strictMonoOn_ceffDeriv_Ioo : StrictMonoOn ceffDeriv (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun s hs ↦ (hasDerivAt_ceffDeriv hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  rw [(hasDerivAt_ceffDeriv hs).deriv]
  exact ceffSecondDeriv_pos hs

/-- Strict positivity of the first derivative $c_{\mathrm{eff}}'(s) > 0$ on $(0, 1)$. -/
theorem ceffDeriv_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < ceffDeriv s := by
  let m : ℝ := s / 2
  have hm_mem : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hs.1, by dsimp [m]; linarith [hs.1, hs.2]⟩
  have hm_lt : m < s := half_lt_self hs.1
  have hm_nonneg : 0 ≤ ceffDeriv m := by
    refine le_of_tendsto tendsto_ceffDeriv_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with x hx
    exact (strictMonoOn_ceffDeriv_Ioo ⟨hx.1, hx.2.trans hm_mem.2⟩ hm_mem hx.2).le
  exact hm_nonneg.trans_lt (strictMonoOn_ceffDeriv_Ioo hm_mem hs hm_lt)

/-- Strict convexity of the interface effective central charge $c_{\mathrm{eff}}$ on $[0, 1]$. -/
theorem strictConvexOn_ceff : StrictConvexOn ℝ (Set.Icc 0 1) ceff := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) continuousOn_ceff fun s hs ↦ ?_
  rw [interior_Icc] at hs
  change 0 < deriv (deriv ceff) s
  have hev : deriv ceff =ᶠ[𝓝 s] ceffDeriv :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx ↦ (hasDerivAt_ceff hx).deriv
  rw [hev.deriv_eq, (hasDerivAt_ceffDeriv hs).deriv]
  exact ceffSecondDeriv_pos hs

/-- Strict monotonicity of the interface effective central charge $c_{\mathrm{eff}}$ on $[0, 1]$. -/
theorem strictMonoOn_ceff : StrictMonoOn ceff (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_ceff fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_ceff hs).deriv]
  exact ceffDeriv_pos hs

/-- Range of the interface effective central charge on $[0, 1]$:
$c_{\mathrm{eff}}(s) \in [0, 1/2]$ for all $s \in [0, 1]$. -/
theorem ceff_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ceff s ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [ceff_zero] using strictMonoOn_ceff.monotoneOn h0 hs hs.1
  · simpa [ceff_one] using strictMonoOn_ceff.monotoneOn hs h1 hs.2

/-- Characterization of vanishing interface effective central charge on $[0, 1]$:
$c_{\mathrm{eff}}(s) = 0 \iff s = 0$. -/
theorem ceff_eq_zero_iff {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ceff s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact ceff_zero⟩
  by_contra hne
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
  have hlt := strictMonoOn_ceff ⟨le_rfl, zero_le_one⟩ hs hs_pos
  linarith [ceff_zero]

/-- Characterization of maximal interface effective central charge on $[0, 1]$:
$c_{\mathrm{eff}}(s) = 1/2 \iff s = 1$. -/
theorem ceff_eq_half_iff {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ceff s = 1 / 2 ↔ s = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact ceff_one⟩
  by_contra hne
  have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hne
  have hlt := strictMonoOn_ceff hs ⟨zero_le_one, le_rfl⟩ hs_lt
  linarith [ceff_one]

/-- Interface effective central charge at severed defect coupling $b = 0$:
$c_{\mathrm{eff}}^{\mathrm{def}}(0) = 0$. -/
theorem ceffDefect_zero : ceffDefect 0 = 0 := by
  rw [ceffDefect, transmissionParam_zero, ceff_zero]

/-- Interface effective central charge at homogeneous ferromagnetic coupling $b = 1$:
$c_{\mathrm{eff}}^{\mathrm{def}}(1) = 1/2$. -/
theorem ceffDefect_one : ceffDefect 1 = 1 / 2 := by
  rw [ceffDefect, (transmissionParam_eq_one_iff 1).mpr (by simp), ceff_one]

/-- Interface effective central charge at antiferromagnetic homogeneous coupling $b = -1$:
$c_{\mathrm{eff}}^{\mathrm{def}}(-1) = 1/2$. -/
theorem ceffDefect_neg_one : ceffDefect (-1) = 1 / 2 := by
  rw [ceffDefect, (transmissionParam_eq_one_iff (-1)).mpr (by simp), ceff_one]

/-- Kramers–Wannier inversion symmetry of the defect effective central charge:
$c_{\mathrm{eff}}^{\mathrm{def}}(b^{-1}) = c_{\mathrm{eff}}^{\mathrm{def}}(b)$ for all
$b \in \mathbb{R}$. -/
theorem ceffDefect_inv (b : ℝ) : ceffDefect b⁻¹ = ceffDefect b := by
  rw [ceffDefect, ceffDefect, transmissionParam_inv]

/-- Parity symmetry of the defect effective central charge:
$c_{\mathrm{eff}}^{\mathrm{def}}(-b) = c_{\mathrm{eff}}^{\mathrm{def}}(b)$ for all
$b \in \mathbb{R}$. -/
theorem ceffDefect_even (b : ℝ) : ceffDefect (-b) = ceffDefect b := by
  rw [ceffDefect, ceffDefect, transmissionParam_neg]

/-- Global range bounds for the defect effective central charge:
$c_{\mathrm{eff}}^{\mathrm{def}}(b) \in [0, 1/2]$ for all $b \in \mathbb{R}$. -/
theorem ceffDefect_mem_Icc (b : ℝ) : ceffDefect b ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ceff_mem_Icc ⟨transmissionParam_nonneg b, transmissionParam_le_one b⟩

/-- Strict monotonicity of the defect effective central charge on $[0, 1]$. -/
theorem ceffDefect_strictMonoOn : StrictMonoOn ceffDefect (Set.Icc 0 1) := by
  intro a ha b hb hab
  have ha_mem : transmissionParam a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨transmissionParam_nonneg a, transmissionParam_le_one a⟩
  have hb_mem : transmissionParam b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨transmissionParam_nonneg b, transmissionParam_le_one b⟩
  refine strictMonoOn_ceff ha_mem hb_mem ?_
  rw [transmissionParam, transmissionParam, abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  have hden1 : 0 < 1 + a ^ 2 := by positivity
  have hden2 : 0 < 1 + b ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hab1 : a * b < 1 := by nlinarith [ha.1, hb.2]
  nlinarith

end EffectiveCentralCharge

/-! ### Finite-Size Chord-Length Scaling -/

section ChordLength

/-- Finite-size conformal chord length $\ell_{\mathrm{chord}}(L, l) =
\frac{L}{\pi}\sin\!\left(\frac{\pi l}{L}\right)$ for a subsystem of size $l$ in a system of
total size $L$. -/
def chordLength (L l : ℝ) : ℝ :=
  (L / Real.pi) * Real.sin (Real.pi * l / L)

/-- Definitional unfolding of `chordLength`. -/
theorem chordLength_def (L l : ℝ) :
    chordLength L l = (L / Real.pi) * Real.sin (Real.pi * l / L) := by
  rfl

/-- Reflection symmetry of the finite-size chord length under subsystem complementation:
$\ell_{\mathrm{chord}}(L, L - l) = \ell_{\mathrm{chord}}(L, l)$. -/
theorem chordLength_symm (L l : ℝ) : chordLength L (L - l) = chordLength L l := by
  by_cases hL : L = 0
  · subst hL; simp [chordLength]
  · rw [chordLength, chordLength,
      show Real.pi * (L - l) / L = Real.pi - Real.pi * l / L by field_simp [hL],
      Real.sin_pi_sub]

/-- Midpoint evaluation of the finite-size chord length:
$\ell_{\mathrm{chord}}(L, L / 2) = L / \pi$. -/
theorem chordLength_half (L : ℝ) : chordLength L (L / 2) = L / Real.pi := by
  by_cases hL : L = 0
  · subst hL; simp [chordLength]
  · rw [chordLength, show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL],
      Real.sin_pi_div_two, mul_one]

/-- Positivity of the finite-size chord length for $0 < l < L$. -/
theorem chordLength_pos {L l : ℝ} (hL : 0 < L) (hl0 : 0 < l) (hlL : l < L) :
    0 < chordLength L l := by
  rw [chordLength]
  have harg_pos : 0 < Real.pi * l / L := by positivity
  have harg_lt : Real.pi * l / L < Real.pi := by
    rw [div_lt_iff₀ hL]
    nlinarith [Real.pi_pos]
  exact mul_pos (div_pos hL Real.pi_pos) (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- Linear upper bound on the finite-size chord length: $\ell_{\mathrm{chord}}(L, l) \le l$
for $0 < L$ and $0 \le l$. -/
theorem chordLength_le {L l : ℝ} (hL : 0 < L) (hl : 0 ≤ l) : chordLength L l ≤ l := by
  rw [chordLength]
  have harg : 0 ≤ Real.pi * l / L := by positivity
  calc (L / Real.pi) * Real.sin (Real.pi * l / L)
      ≤ (L / Real.pi) * (Real.pi * l / L) :=
        mul_le_mul_of_nonneg_left (Real.sin_le harg) (div_pos hL Real.pi_pos).le
    _ = l := by field_simp [hL.ne', Real.pi_ne_zero]

/-- Two-sided cubic asymptotic error bound for the finite-size chord length on $0 \le l \le L$:
$0 \le l - \ell_{\mathrm{chord}}(L, l) \le \frac{\pi^2 l^3}{6 L^2}$ for $0 < L$. -/
theorem sub_chordLength_bounds {L l : ℝ} (hL : 0 < L) (hl0 : 0 ≤ l) (hlL : l ≤ L) :
    0 ≤ l - chordLength L l ∧ l - chordLength L l ≤ Real.pi ^ 2 * l ^ 3 / (6 * L ^ 2) := by
  refine ⟨sub_nonneg.mpr (chordLength_le hL hl0), ?_⟩
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · simp [chordLength]
  · have hu : 0 < Real.pi * l / L := by positivity
    have hcube := Real.sin_gt_sub_cube hu
    have hmul : (L / Real.pi) * (Real.pi * l / L - (Real.pi * l / L) ^ 3 / 6) <
        (L / Real.pi) * Real.sin (Real.pi * l / L) :=
      mul_lt_mul_of_pos_left hcube (div_pos hL Real.pi_pos)
    have hid : (L / Real.pi) * (Real.pi * l / L - (Real.pi * l / L) ^ 3 / 6) =
        l - Real.pi ^ 2 * l ^ 3 / (6 * L ^ 2) := by
      field_simp [hL.ne', Real.pi_ne_zero]
    rw [← chordLength, hid] at hmul
    linarith

end ChordLength

end Papers.arxiv_2204_03601

end

end
