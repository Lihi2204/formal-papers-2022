module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Viscous Advection-Diffusion Transfer Function, Inviscid Limit, and Open-Loop Pole

Lean 4 formalization under standard Lean axioms of the principal complex square root, spatial
characteristic roots, entire viscous transfer denominator, viscous boundary-to-boundary transfer
functions $f_{\eta,\varepsilon}(s)$ and $f_\eta(s)$, real-line and zero-frequency evaluations,
inviscid limit as $\eta \to 0^+$, and open-loop pole at the origin from Georges Bastin,
Jean-Michel Coron, and Amaury Hayat, *Diffusion and robustness of boundary feedback stabilization
of hyperbolic systems* (`arXiv:2212.04879v1`, Section 3 and Section 5 setup).

## Main declarations

- **Principal complex square root**:
  - `Papers.arxiv_2212_04879.cSqrt`, `Papers.arxiv_2212_04879.cSqrt_def`,
    `Papers.arxiv_2212_04879.cSqrt_zero`, `Papers.arxiv_2212_04879.cSqrt_one`,
    `Papers.arxiv_2212_04879.sq_cSqrt`, `Papers.arxiv_2212_04879.cSqrt_eq_zero`,
    `Papers.arxiv_2212_04879.cSqrt_re_nonneg`, `Papers.arxiv_2212_04879.norm_cSqrt`,
    `Papers.arxiv_2212_04879.two_mul_sq_cSqrt_re`,
    `Papers.arxiv_2212_04879.two_mul_sq_cSqrt_im`,
    `Papers.arxiv_2212_04879.le_cSqrt_re_of_re_nonneg`,
    `Papers.arxiv_2212_04879.cSqrt_of_re_pos_sq`,
    `Papers.arxiv_2212_04879.cSqrt_ofReal_sq_of_nonneg`,
    `Papers.arxiv_2212_04879.analyticAt_cSqrt`,
    `Papers.arxiv_2212_04879.continuousAt_cSqrt`,
    `Papers.arxiv_2212_04879.continuousAt_cSqrt_zero`,
    `Papers.arxiv_2212_04879.continuous_comp_cSqrt_of_even`: principal complex square root
    $w \mapsto w^{1/2}$, real-part lower bounds, analyticity on `Complex.slitPlane`, and global
    continuity of even functions composed with `cSqrt` across the negative real branch cut.
- **Characteristic roots and entire viscous transfer denominator**:
  - `Papers.arxiv_2212_04879.viscousDisc`, `Papers.arxiv_2212_04879.viscousLambda1`,
    `Papers.arxiv_2212_04879.viscousLambda2`, `Papers.arxiv_2212_04879.lambda1`,
    `Papers.arxiv_2212_04879.lambda2`, `Papers.arxiv_2212_04879.viscousLambda1_char_eq`,
    `Papers.arxiv_2212_04879.viscousLambda2_char_eq`,
    `Papers.arxiv_2212_04879.viscousLambda1_add_viscousLambda2`,
    `Papers.arxiv_2212_04879.viscousLambda1_sub_viscousLambda2`,
    `Papers.arxiv_2212_04879.viscousLambda1_mul_viscousLambda2`,
    `Papers.arxiv_2212_04879.viscousLambda1_ne_viscousLambda2_iff`: characteristic discriminant,
    roots, and Vieta relations for $\eta \lambda^2 - (1 + \varepsilon)\lambda - s = 0$.
  - `Papers.arxiv_2212_04879.sinhOverZ`, `Papers.arxiv_2212_04879.sinhOverZ_zero`,
    `Papers.arxiv_2212_04879.sinhOverZ_of_ne_zero`, `Papers.arxiv_2212_04879.sinhOverZ_neg`,
    `Papers.arxiv_2212_04879.analyticAt_sinhOverZ`,
    `Papers.arxiv_2212_04879.continuous_sinhOverZ`: removable-singularity quotient
    $\mathrm{sinh}(z)/z$ via `dslope Complex.sinh 0`.
  - `Papers.arxiv_2212_04879.viscousTransferDenom`, `Papers.arxiv_2212_04879.viscousTransfer`,
    `Papers.arxiv_2212_04879.unperturbedTransfer`,
    `Papers.arxiv_2212_04879.viscousTransferDenom_eq_div`,
    `Papers.arxiv_2212_04879.viscousTransfer_eq_div`,
    `Papers.arxiv_2212_04879.unperturbedTransfer_eq_div`,
    `Papers.arxiv_2212_04879.viscousTransferDenom_of_viscousDisc_eq_zero`,
    `Papers.arxiv_2212_04879.cSqrt_mul_viscousTransferDenom`,
    `Papers.arxiv_2212_04879.continuous_viscousTransferDenom`: analytic transfer denominator,
    transfer functions $f_{\eta,\varepsilon}(s)$ and $f_\eta(s)$, distinct-root and double-root
    formulas, and joint continuity in $(\varepsilon, s)$.
- **Real-line evaluations, inviscid limit, and open-loop pole**:
  - `Papers.arxiv_2212_04879.viscousTransferDenom_im_ofReal`,
    `Papers.arxiv_2212_04879.viscousTransferDenom_re_pos_of_pos`,
    `Papers.arxiv_2212_04879.viscousTransferDenom_zero_of_pos`,
    `Papers.arxiv_2212_04879.exists_real_viscousTransferDenom_eq_zero`: real-valuedness on the
    real axis, positivity for positive real frequencies, unit value at $s = 0$, and existence of a
    negative real pole of $f_{\eta,\varepsilon}$.
  - `Papers.arxiv_2212_04879.tendsto_viscousTransfer_nhds_zero_right`,
    `Papers.arxiv_2212_04879.tendsto_unperturbedTransfer_nhds_zero_right`: inviscid limit
    $\lim_{\eta \to 0^+} f_\eta(s) = e^{-s}$.
  - `Papers.arxiv_2212_04879.viscousOpenLoopTransfer`,
    `Papers.arxiv_2212_04879.viscousOpenLoopSpectrum`,
    `Papers.arxiv_2212_04879.unperturbedTransfer_zero`,
    `Papers.arxiv_2212_04879.zero_mem_viscousOpenLoopSpectrum`: open-loop input-output transfer
    function and unstable pole at $s = 0$ for every $\eta > 0$.

## Source correspondence

- `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`):
  - Section 3 (`\label{sectionopenloop}`, lines 267–311):
    - `\eqref{lambda12}`, `\eqref{transfer}`: `lambda1`, `lambda2`, `unperturbedTransfer`,
      `unperturbedTransfer_eq_div`.
    - Line 290 (inviscid limit $\eta \to 0^+$): `tendsto_unperturbedTransfer_nhds_zero_right`.
    - Lines 303–311 (open-loop transfer function, characteristic equation, and pole at $s = 0$):
      `viscousOpenLoopTransfer`, `viscousOpenLoopSpectrum`, `unperturbedTransfer_zero`,
      `zero_mem_viscousOpenLoopSpectrum`.
  - Section 5 setup (`\label{sectionrobustness}`, lines 604–612):
    - `\eqref{transfer-2}`, lines 609–611: `viscousDisc`, `viscousLambda1`, `viscousLambda2`,
      `viscousTransferDenom`, `viscousTransfer`, `viscousTransfer_eq_div`.
-/

public section

namespace Papers.arxiv_2212_04879

/-! ### Principal complex square root -/

/-- The principal complex square root $w \mapsto w^{1/2}$, defined via `Complex.cpow`. -/
noncomputable def cSqrt (w : ℂ) : ℂ := w ^ (1 / 2 : ℂ)

/-- Unfolding equation for `cSqrt`. -/
theorem cSqrt_def (w : ℂ) : cSqrt w = w ^ (1 / 2 : ℂ) := by rfl

@[simp, grind =]
theorem cSqrt_zero : cSqrt 0 = 0 := by
  simp [cSqrt]

@[simp, grind =]
theorem cSqrt_one : cSqrt 1 = 1 := by
  simp [cSqrt]

/-- For every complex number $w$, the square of `cSqrt w` equals $w$. -/
@[simp, grind =]
theorem sq_cSqrt (w : ℂ) : cSqrt w ^ 2 = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [cSqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have hexp : ((2 : ℕ) : ℂ) * (Complex.log w * (1 / 2 : ℂ)) = Complex.log w := by ring
    rw [hexp, Complex.exp_log hw]

@[simp, grind =]
theorem cSqrt_eq_zero {w : ℂ} : cSqrt w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← sq_cSqrt w, h, sq, zero_mul]

/-- If $w \neq 0$, then `cSqrt w` is nonzero. -/
theorem cSqrt_ne_zero {w : ℂ} (hw : w ≠ 0) : cSqrt w ≠ 0 :=
  cSqrt_eq_zero.not.mpr hw

/-- Every value of the principal complex square root `cSqrt w` has nonnegative real part. -/
theorem cSqrt_re_nonneg (w : ℂ) : 0 ≤ (cSqrt w).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [cSqrt, Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    apply mul_nonneg (Real.exp_nonneg _)
    have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have him0 : (1 / 2 : ℂ).im = 0 := by norm_num
      rw [Complex.mul_im, hre, him0, Complex.log_im]
      ring
    rw [him]
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩

/-- For every $w \in \mathbb{C}$, $1 + \mathrm{cSqrt}(w) \neq 0$ because its real part is at
least $1$. -/
theorem one_add_cSqrt_ne_zero (w : ℂ) : 1 + cSqrt w ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [cSqrt_re_nonneg w]

/-- The complex norm of `cSqrt w` equals the real square root of `‖w‖`. -/
theorem norm_cSqrt (w : ℂ) : ‖cSqrt w‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖cSqrt w‖ ^ 2 = Real.sqrt ‖w‖ ^ 2 := by
    rw [← norm_pow, sq_cSqrt, Real.sq_sqrt (norm_nonneg w)]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

/-- Real-part algebraic identity $2 (\mathrm{Re}\,\sqrt{w})^2 = |w| + \mathrm{Re}\,w$. -/
theorem two_mul_sq_cSqrt_re (w : ℂ) : 2 * (cSqrt w).re ^ 2 = ‖w‖ + w.re := by
  have hdiff : (cSqrt w).re ^ 2 - (cSqrt w).im ^ 2 = w.re := by
    have h := congrArg Complex.re (sq_cSqrt w)
    simpa [sq, Complex.mul_re] using h
  have hsum : (cSqrt w).re ^ 2 + (cSqrt w).im ^ 2 = ‖w‖ := by
    have h := Complex.normSq_eq_norm_sq (cSqrt w)
    rw [Complex.normSq_apply, ← sq, ← sq, ← norm_pow, sq_cSqrt] at h
    exact h
  linarith

/-- Imaginary-part algebraic identity $2 (\mathrm{Im}\,\sqrt{w})^2 = |w| - \mathrm{Re}\,w$. -/
theorem two_mul_sq_cSqrt_im (w : ℂ) : 2 * (cSqrt w).im ^ 2 = ‖w‖ - w.re := by
  have hdiff : (cSqrt w).re ^ 2 - (cSqrt w).im ^ 2 = w.re := by
    have h := congrArg Complex.re (sq_cSqrt w)
    simpa [sq, Complex.mul_re] using h
  have hsum : (cSqrt w).re ^ 2 + (cSqrt w).im ^ 2 = ‖w‖ := by
    have h := Complex.normSq_eq_norm_sq (cSqrt w)
    rw [Complex.normSq_apply, ← sq, ← sq, ← norm_pow, sq_cSqrt] at h
    exact h
  linarith

/-- When $\mathrm{Re}\,w \ge 0$, the real part of `cSqrt w` is bounded below by
$\sqrt{\mathrm{Re}\,w}$. -/
theorem le_cSqrt_re_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : Real.sqrt w.re ≤ (cSqrt w).re := by
  have hsq : Real.sqrt w.re ^ 2 ≤ (cSqrt w).re ^ 2 := by
    rw [Real.sq_sqrt hw]
    linarith [two_mul_sq_cSqrt_re w, Complex.re_le_norm w]
  nlinarith [Real.sqrt_nonneg w.re, cSqrt_re_nonneg w]

/-- If $\mathrm{Re}\,z > 0$, then the principal square root of $z^2$ is $z$. -/
theorem cSqrt_of_re_pos_sq {z : ℂ} (hz : 0 < z.re) : cSqrt (z ^ 2) = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_cSqrt (z ^ 2)) with h | h
  · exact h
  · exfalso
    have hnn := cSqrt_re_nonneg (z ^ 2)
    rw [h, Complex.neg_re] at hnn
    linarith

/-- If $x \ge 0$ is real, then the principal complex square root of $(x : \mathbb{C})^2$ is $x$. -/
theorem cSqrt_ofReal_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cSqrt ((x : ℂ) ^ 2) = (x : ℂ) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact cSqrt_of_re_pos_sq (by simpa using hpos)

/-- If $x \ge 0$ is real, then `cSqrt (x : ℂ)` equals `(Real.sqrt x : ℂ)`. -/
theorem cSqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hsq : (x : ℂ) = (Real.sqrt x : ℂ) ^ 2 := by
    norm_cast
    exact (Real.sq_sqrt hx).symm
  rw [hsq, cSqrt_ofReal_sq_of_nonneg (Real.sqrt_nonneg x)]

/-- The principal square root `cSqrt` is complex analytic at every point of `Complex.slitPlane`. -/
theorem analyticAt_cSqrt {w : ℂ} (hw : w ∈ Complex.slitPlane) : AnalyticAt ℂ cSqrt w :=
  analyticAt_id.cpow analyticAt_const hw

/-- The principal square root `cSqrt` is continuous at every point of `Complex.slitPlane`. -/
theorem continuousAt_cSqrt {w : ℂ} (hw : w ∈ Complex.slitPlane) : ContinuousAt cSqrt w :=
  (analyticAt_cSqrt hw).continuousAt

/-- The principal square root `cSqrt` is continuous at the origin. -/
theorem continuousAt_cSqrt_zero : ContinuousAt cSqrt 0 :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)

/-- Composing any continuous even function $f : \mathbb{C} \to \mathbb{C}$ with `cSqrt` produces a
globally continuous function on $\mathbb{C}$, because the sign jump across the negative real axis
cancels under $f(-z) = f(z)$. -/
theorem continuous_comp_cSqrt_of_even {f : ℂ → ℂ} (hf : Continuous f)
    (heven : ∀ z, f (-z) = f z) : Continuous (fun w ↦ f (cSqrt w)) := by
  have hglobal : (fun w ↦ f (cSqrt w)) = fun w ↦ f (Complex.I * cSqrt (-w)) := by
    ext w
    have hsq : cSqrt w ^ 2 = (Complex.I * cSqrt (-w)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, sq_cSqrt, sq_cSqrt, neg_one_mul, neg_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]
    · rw [h, heven]
  rw [continuous_iff_continuousAt]
  intro w₀
  rcases eq_or_ne w₀ 0 with rfl | hw₀
  · exact hf.continuousAt.comp continuousAt_cSqrt_zero
  · rcases lt_or_ge w₀.re 0 with hneg | hnonneg
    · rw [hglobal]
      have hslit : -w₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hneg))
      exact hf.continuousAt.comp
        (continuousAt_const.mul ((continuousAt_cSqrt hslit).comp continuousAt_neg))
    · have hslit : w₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        rcases hnonneg.eq_or_lt with hre0 | hpos
        · refine Or.inr fun him0 ↦ hw₀ (Complex.ext hre0.symm him0)
        · exact Or.inl hpos
      exact hf.continuousAt.comp (continuousAt_cSqrt hslit)

/-! ### Characteristic roots and analytic viscous transfer function -/

/-- Characteristic discriminant $(1 + \varepsilon)^2 + 4 \eta s$ of the spatial advection-diffusion
operator in the Laplace variable $s$. -/
def viscousDisc (η ε : ℝ) (s : ℂ) : ℂ := ((1 + ε : ℝ) : ℂ) ^ 2 + 4 * (η : ℂ) * s

/-- Unfolding equation for `viscousDisc`. -/
theorem viscousDisc_def (η ε : ℝ) (s : ℂ) :
    viscousDisc η ε s = ((1 + ε : ℝ) : ℂ) ^ 2 + 4 * (η : ℂ) * s := by rfl

@[simp, grind =]
theorem viscousDisc_zero_eps (η : ℝ) (s : ℂ) :
    viscousDisc η 0 s = 1 + 4 * (η : ℂ) * s := by
  simp [viscousDisc]

@[simp, grind =]
theorem viscousDisc_zero_s (η ε : ℝ) :
    viscousDisc η ε 0 = ((1 + ε : ℝ) : ℂ) ^ 2 := by
  simp [viscousDisc]

@[simp, grind =]
theorem viscousDisc_zero_eta (ε : ℝ) (s : ℂ) :
    viscousDisc 0 ε s = ((1 + ε : ℝ) : ℂ) ^ 2 := by
  simp [viscousDisc]

/-- First spatial characteristic root
$\lambda_1(s) = \frac{(1 + \varepsilon) + \sqrt{(1 + \varepsilon)^2 + 4 \eta s}}{2 \eta}$ of the
perturbed viscous advection-diffusion equation. -/
noncomputable def viscousLambda1 (η ε : ℝ) (s : ℂ) : ℂ :=
  (((1 + ε : ℝ) : ℂ) + cSqrt (viscousDisc η ε s)) / (2 * (η : ℂ))

/-- Second spatial characteristic root
$\lambda_2(s) = \frac{(1 + \varepsilon) - \sqrt{(1 + \varepsilon)^2 + 4 \eta s}}{2 \eta}$ of the
perturbed viscous advection-diffusion equation. -/
noncomputable def viscousLambda2 (η ε : ℝ) (s : ℂ) : ℂ :=
  (((1 + ε : ℝ) : ℂ) - cSqrt (viscousDisc η ε s)) / (2 * (η : ℂ))

/-- First spatial characteristic root $\lambda_1(s) = \frac{1 + \sqrt{1 + 4 \eta s}}{2 \eta}$ at
nominal unit transport velocity ($\varepsilon = 0$). -/
noncomputable def lambda1 (η : ℝ) (s : ℂ) : ℂ := viscousLambda1 η 0 s

/-- Second spatial characteristic root $\lambda_2(s) = \frac{1 - \sqrt{1 + 4 \eta s}}{2 \eta}$ at
nominal unit transport velocity ($\varepsilon = 0$). -/
noncomputable def lambda2 (η : ℝ) (s : ℂ) : ℂ := viscousLambda2 η 0 s

/-- Unfolding equation for `viscousLambda1`. -/
theorem viscousLambda1_def (η ε : ℝ) (s : ℂ) :
    viscousLambda1 η ε s =
      (((1 + ε : ℝ) : ℂ) + cSqrt (viscousDisc η ε s)) / (2 * (η : ℂ)) := by rfl

/-- Unfolding equation for `viscousLambda2`. -/
theorem viscousLambda2_def (η ε : ℝ) (s : ℂ) :
    viscousLambda2 η ε s =
      (((1 + ε : ℝ) : ℂ) - cSqrt (viscousDisc η ε s)) / (2 * (η : ℂ)) := by rfl

/-- Unfolding equation for `lambda1`. -/
theorem lambda1_def (η : ℝ) (s : ℂ) : lambda1 η s = viscousLambda1 η 0 s := by rfl

/-- Unfolding equation for `lambda2`. -/
theorem lambda2_def (η : ℝ) (s : ℂ) : lambda2 η s = viscousLambda2 η 0 s := by rfl

/-- Explicit radical formula for `lambda1`. -/
theorem lambda1_eq (η : ℝ) (s : ℂ) :
    lambda1 η s = (1 + cSqrt (1 + 4 * (η : ℂ) * s)) / (2 * (η : ℂ)) := by
  simp [lambda1, viscousLambda1]

/-- Explicit radical formula for `lambda2`. -/
theorem lambda2_eq (η : ℝ) (s : ℂ) :
    lambda2 η s = (1 - cSqrt (1 + 4 * (η : ℂ) * s)) / (2 * (η : ℂ)) := by
  simp [lambda2, viscousLambda2]

/-- For $\eta \neq 0$, `viscousLambda1 η ε s` solves the quadratic characteristic equation
$\eta \lambda^2 - (1 + \varepsilon) \lambda - s = 0$. -/
theorem viscousLambda1_char_eq {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    (η : ℂ) * viscousLambda1 η ε s ^ 2 - ((1 + ε : ℝ) : ℂ) * viscousLambda1 η ε s - s = 0 := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [viscousLambda1]
  have hsq : (((1 + ε : ℝ) : ℂ) + cSqrt (viscousDisc η ε s)) ^ 2 =
      ((1 + ε : ℝ) : ℂ) ^ 2 + 2 * ((1 + ε : ℝ) : ℂ) * cSqrt (viscousDisc η ε s) +
        viscousDisc η ε s := by
    calc (((1 + ε : ℝ) : ℂ) + cSqrt (viscousDisc η ε s)) ^ 2
        = ((1 + ε : ℝ) : ℂ) ^ 2 + 2 * ((1 + ε : ℝ) : ℂ) * cSqrt (viscousDisc η ε s) +
            cSqrt (viscousDisc η ε s) ^ 2 := by ring
      _ = ((1 + ε : ℝ) : ℂ) ^ 2 + 2 * ((1 + ε : ℝ) : ℂ) * cSqrt (viscousDisc η ε s) +
            viscousDisc η ε s := by rw [sq_cSqrt]
  rw [div_pow, hsq, viscousDisc]
  field_simp [hηc]
  ring

/-- For $\eta \neq 0$, `viscousLambda2 η ε s` solves the quadratic characteristic equation
$\eta \lambda^2 - (1 + \varepsilon) \lambda - s = 0$. -/
theorem viscousLambda2_char_eq {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    (η : ℂ) * viscousLambda2 η ε s ^ 2 - ((1 + ε : ℝ) : ℂ) * viscousLambda2 η ε s - s = 0 := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [viscousLambda2]
  have hsq : (((1 + ε : ℝ) : ℂ) - cSqrt (viscousDisc η ε s)) ^ 2 =
      ((1 + ε : ℝ) : ℂ) ^ 2 - 2 * ((1 + ε : ℝ) : ℂ) * cSqrt (viscousDisc η ε s) +
        viscousDisc η ε s := by
    calc (((1 + ε : ℝ) : ℂ) - cSqrt (viscousDisc η ε s)) ^ 2
        = ((1 + ε : ℝ) : ℂ) ^ 2 - 2 * ((1 + ε : ℝ) : ℂ) * cSqrt (viscousDisc η ε s) +
            cSqrt (viscousDisc η ε s) ^ 2 := by ring
      _ = ((1 + ε : ℝ) : ℂ) ^ 2 - 2 * ((1 + ε : ℝ) : ℂ) * cSqrt (viscousDisc η ε s) +
            viscousDisc η ε s := by rw [sq_cSqrt]
  rw [div_pow, hsq, viscousDisc]
  field_simp [hηc]
  ring

/-- For $\eta \neq 0$, `lambda1 η s` solves $\eta \lambda^2 - \lambda - s = 0$. -/
theorem lambda1_char_eq {η : ℝ} (hη : η ≠ 0) (s : ℂ) :
    (η : ℂ) * lambda1 η s ^ 2 - lambda1 η s - s = 0 := by
  simpa [lambda1] using viscousLambda1_char_eq hη 0 s

/-- For $\eta \neq 0$, `lambda2 η s` solves $\eta \lambda^2 - \lambda - s = 0$. -/
theorem lambda2_char_eq {η : ℝ} (hη : η ≠ 0) (s : ℂ) :
    (η : ℂ) * lambda2 η s ^ 2 - lambda2 η s - s = 0 := by
  simpa [lambda2] using viscousLambda2_char_eq hη 0 s

/-- Vieta sum relation $\lambda_1(s) + \lambda_2(s) = (1 + \varepsilon) / \eta$ when
$\eta \neq 0$. -/
theorem viscousLambda1_add_viscousLambda2 {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    viscousLambda1 η ε s + viscousLambda2 η ε s = ((1 + ε : ℝ) : ℂ) / (η : ℂ) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [viscousLambda1, viscousLambda2]
  field_simp [hηc]
  ring

/-- Difference relation $\lambda_1(s) - \lambda_2(s) = \sqrt{(1 + \varepsilon)^2 + 4\eta s} / \eta$
for $\eta \neq 0$. -/
theorem viscousLambda1_sub_viscousLambda2 {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    viscousLambda1 η ε s - viscousLambda2 η ε s = cSqrt (viscousDisc η ε s) / (η : ℂ) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [viscousLambda1, viscousLambda2]
  field_simp [hηc]
  ring

/-- Vieta product relation $\lambda_1(s) \lambda_2(s) = -s / \eta$ for $\eta \neq 0$. -/
theorem viscousLambda1_mul_viscousLambda2 {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    viscousLambda1 η ε s * viscousLambda2 η ε s = -s / (η : ℂ) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [viscousLambda1, viscousLambda2, div_mul_div_comm]
  have hnum : (((1 + ε : ℝ) : ℂ) + cSqrt (viscousDisc η ε s)) *
      (((1 + ε : ℝ) : ℂ) - cSqrt (viscousDisc η ε s)) = -4 * (η : ℂ) * s := by
    calc (((1 + ε : ℝ) : ℂ) + cSqrt (viscousDisc η ε s)) *
          (((1 + ε : ℝ) : ℂ) - cSqrt (viscousDisc η ε s))
        = ((1 + ε : ℝ) : ℂ) ^ 2 - cSqrt (viscousDisc η ε s) ^ 2 := by ring
      _ = ((1 + ε : ℝ) : ℂ) ^ 2 - viscousDisc η ε s := by rw [sq_cSqrt]
      _ = -4 * (η : ℂ) * s := by rw [viscousDisc]; ring
  rw [hnum]
  field_simp [hηc]
  ring

/-- For $\eta \neq 0$, the two characteristic roots are distinct if and only if the discriminant
`viscousDisc η ε s` is nonzero. -/
theorem viscousLambda1_ne_viscousLambda2_iff {η : ℝ} (hη : η ≠ 0) {ε : ℝ} {s : ℂ} :
    viscousLambda1 η ε s ≠ viscousLambda2 η ε s ↔ viscousDisc η ε s ≠ 0 := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [← sub_ne_zero, viscousLambda1_sub_viscousLambda2 hη, div_ne_zero_iff, and_iff_left hηc,
    ne_eq, cSqrt_eq_zero]

/-- Entire removable-singularity quotient $z \mapsto \mathrm{sinh}(z) / z$ with value $1$ at
$z = 0$, defined via `dslope Complex.sinh 0`. -/
noncomputable def sinhOverZ (z : ℂ) : ℂ := dslope Complex.sinh 0 z

/-- Unfolding equation for `sinhOverZ`. -/
theorem sinhOverZ_def (z : ℂ) : sinhOverZ z = dslope Complex.sinh 0 z := by rfl

@[simp, grind =]
theorem sinhOverZ_zero : sinhOverZ 0 = 1 := by
  rw [sinhOverZ, dslope_same, Complex.deriv_sinh, Complex.cosh_zero]

/-- Away from $0$, `sinhOverZ z` equals $\mathrm{sinh}(z) / z$. -/
theorem sinhOverZ_of_ne_zero {z : ℂ} (hz : z ≠ 0) : sinhOverZ z = Complex.sinh z / z := by
  rw [sinhOverZ, dslope_of_ne _ hz, slope_def_field, Complex.sinh_zero, sub_zero, sub_zero]

@[simp, grind =]
theorem mul_sinhOverZ (z : ℂ) : z * sinhOverZ z = Complex.sinh z := by
  simpa [sinhOverZ] using sub_smul_dslope_of_zero Complex.sinh_zero z

@[simp, grind =]
theorem sinhOverZ_mul (z : ℂ) : sinhOverZ z * z = Complex.sinh z := by
  rw [mul_comm, mul_sinhOverZ]

/-- The quotient `sinhOverZ` is an even function on $\mathbb{C}$. -/
@[simp, grind =]
theorem sinhOverZ_neg (z : ℂ) : sinhOverZ (-z) = sinhOverZ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sinhOverZ_of_ne_zero (neg_ne_zero.mpr hz), sinhOverZ_of_ne_zero hz, Complex.sinh_neg,
      neg_div_neg_eq]

/-- The function `sinhOverZ` is complex analytic at every point of $\mathbb{C}$. -/
theorem analyticAt_sinhOverZ (z : ℂ) : AnalyticAt ℂ sinhOverZ z :=
  Complex.analyticAt_sinh.dslope 0

/-- The function `sinhOverZ` is complex differentiable everywhere on $\mathbb{C}$. -/
theorem differentiable_sinhOverZ : Differentiable ℂ sinhOverZ :=
  fun z ↦ (analyticAt_sinhOverZ z).differentiableAt

/-- The function `sinhOverZ` is continuous on $\mathbb{C}$. -/
theorem continuous_sinhOverZ : Continuous sinhOverZ :=
  differentiable_sinhOverZ.continuous

/-- Analytic denominator $e^{-\alpha}(\mathrm{cosh}\,\mu + \alpha\,\mathrm{sinh}(\mu)/\mu)$ of the
viscous advection-diffusion transfer function, with $\alpha = \frac{1 + \varepsilon}{2 \eta}$ and
$\mu = \frac{\sqrt{(1 + \varepsilon)^2 + 4 \eta s}}{2 \eta}$. -/
noncomputable def viscousTransferDenom (η ε : ℝ) (s : ℂ) : ℂ :=
  let α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
  let μ : ℂ := cSqrt (viscousDisc η ε s) / (2 * (η : ℂ))
  Complex.exp (-α) * (Complex.cosh μ + α * sinhOverZ μ)

/-- Perturbed viscous boundary-to-boundary transfer function
$f_{\eta,\varepsilon}(s) = (\mathrm{viscousTransferDenom}(\eta, \varepsilon, s))^{-1}$. -/
noncomputable def viscousTransfer (η ε : ℝ) (s : ℂ) : ℂ :=
  (viscousTransferDenom η ε s)⁻¹

/-- Unperturbed viscous boundary-to-boundary transfer function
$f_\eta(s) = f_{\eta,0}(s)$ at nominal unit transport velocity. -/
noncomputable def unperturbedTransfer (η : ℝ) (s : ℂ) : ℂ :=
  viscousTransfer η 0 s

/-- Unfolding equation for `viscousTransferDenom`. -/
theorem viscousTransferDenom_def (η ε : ℝ) (s : ℂ) :
    viscousTransferDenom η ε s =
      let α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
      let μ : ℂ := cSqrt (viscousDisc η ε s) / (2 * (η : ℂ))
      Complex.exp (-α) * (Complex.cosh μ + α * sinhOverZ μ) := by rfl

/-- Unfolding equation for `viscousTransfer`. -/
theorem viscousTransfer_def (η ε : ℝ) (s : ℂ) :
    viscousTransfer η ε s = (viscousTransferDenom η ε s)⁻¹ := by rfl

/-- Unfolding equation for `unperturbedTransfer`. -/
theorem unperturbedTransfer_def (η : ℝ) (s : ℂ) :
    unperturbedTransfer η s = viscousTransfer η 0 s := by rfl

/-- When $\eta \neq 0$ and the characteristic discriminant is nonzero, `viscousTransferDenom` equals
$\frac{\lambda_1(s) e^{-\lambda_2(s)} -
\lambda_2(s) e^{-\lambda_1(s)}}{\lambda_1(s) - \lambda_2(s)}$. -/
theorem viscousTransferDenom_eq_div {η : ℝ} (hη : η ≠ 0) {ε : ℝ} {s : ℂ}
    (hdisc : viscousDisc η ε s ≠ 0) :
    viscousTransferDenom η ε s =
      (viscousLambda1 η ε s * Complex.exp (-viscousLambda2 η ε s) -
        viscousLambda2 η ε s * Complex.exp (-viscousLambda1 η ε s)) /
      (viscousLambda1 η ε s - viscousLambda2 η ε s) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  set α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
  set μ : ℂ := cSqrt (viscousDisc η ε s) / (2 * (η : ℂ))
  have hμ : μ ≠ 0 := div_ne_zero (cSqrt_ne_zero hdisc) (mul_ne_zero two_ne_zero hηc)
  have hl1 : viscousLambda1 η ε s = α + μ := by
    simp only [viscousLambda1, α, μ, add_div]
  have hl2 : viscousLambda2 η ε s = α - μ := by
    simp only [viscousLambda2, α, μ, sub_div]
  have hexp1 : Complex.exp (-viscousLambda1 η ε s) = Complex.exp (-α) * Complex.exp (-μ) := by
    rw [hl1, neg_add, Complex.exp_add]
  have hexp2 : Complex.exp (-viscousLambda2 η ε s) = Complex.exp (-α) * Complex.exp μ := by
    rw [hl2, neg_sub, sub_eq_neg_add, Complex.exp_add]
  rw [viscousTransferDenom_def]
  change Complex.exp (-α) * (Complex.cosh μ + α * sinhOverZ μ) = _
  rw [sinhOverZ_of_ne_zero hμ, hexp1, hexp2, hl1, hl2, Complex.cosh, Complex.sinh]
  field_simp [hμ]
  ring

/-- When $\eta \neq 0$ and the characteristic discriminant is nonzero, `viscousTransfer` satisfies
$f_{\eta,\varepsilon}(s) = \frac{\lambda_1(s) - \lambda_2(s)}{\lambda_1(s) e^{-\lambda_2(s)} -
\lambda_2(s) e^{-\lambda_1(s)}}$. -/
theorem viscousTransfer_eq_div {η : ℝ} (hη : η ≠ 0) {ε : ℝ} {s : ℂ}
    (hdisc : viscousDisc η ε s ≠ 0) :
    viscousTransfer η ε s =
      (viscousLambda1 η ε s - viscousLambda2 η ε s) /
      (viscousLambda1 η ε s * Complex.exp (-viscousLambda2 η ε s) -
        viscousLambda2 η ε s * Complex.exp (-viscousLambda1 η ε s)) := by
  rw [viscousTransfer_def, viscousTransferDenom_eq_div hη hdisc, inv_div]

/-- When $\eta \neq 0$ and $1 + 4 \eta s \neq 0$, `unperturbedTransfer` satisfies
$f_\eta(s) = \frac{\lambda_1(s) - \lambda_2(s)}{\lambda_1(s) e^{-\lambda_2(s)} -
\lambda_2(s) e^{-\lambda_1(s)}}$. -/
theorem unperturbedTransfer_eq_div {η : ℝ} (hη : η ≠ 0) {s : ℂ}
    (hdisc : 1 + 4 * (η : ℂ) * s ≠ 0) :
    unperturbedTransfer η s =
      (lambda1 η s - lambda2 η s) /
      (lambda1 η s * Complex.exp (-lambda2 η s) -
        lambda2 η s * Complex.exp (-lambda1 η s)) := by
  have hdisc' : viscousDisc η 0 s ≠ 0 := by simpa using hdisc
  exact viscousTransfer_eq_div hη hdisc'

/-- At the double characteristic root where `viscousDisc η ε s = 0`, `viscousTransferDenom`
evaluates to $e^{-(1 + \varepsilon)/(2\eta)} (1 + \frac{1 + \varepsilon}{2\eta})$. -/
theorem viscousTransferDenom_of_viscousDisc_eq_zero {η ε : ℝ} {s : ℂ}
    (hdisc : viscousDisc η ε s = 0) :
    viscousTransferDenom η ε s =
      Complex.exp (-((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))) *
        (1 + ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))) := by
  rw [viscousTransferDenom_def]
  simp only [hdisc, cSqrt_zero, zero_div, Complex.cosh_zero, sinhOverZ_zero, mul_one, ← neg_div]

/-- Global identity relating `cSqrt (viscousDisc η ε s) * viscousTransferDenom η ε s` to the
exponential combination $\frac{1 + \varepsilon + z}{2} e^{-\lambda_2} -
\frac{1 + \varepsilon - z}{2} e^{-\lambda_1}$ for all $s \in \mathbb{C}$ (including at $z = 0$). -/
theorem cSqrt_mul_viscousTransferDenom {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (s : ℂ) :
    let z := cSqrt (viscousDisc η ε s)
    z * viscousTransferDenom η ε s =
      (((1 + ε : ℝ) : ℂ) + z) / 2 * Complex.exp (-viscousLambda2 η ε s) -
        (((1 + ε : ℝ) : ℂ) - z) / 2 * Complex.exp (-viscousLambda1 η ε s) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  dsimp only
  rcases eq_or_ne (viscousDisc η ε s) 0 with hdisc | hdisc
  · simp [viscousLambda1, viscousLambda2, hdisc]
  · rw [viscousTransferDenom_eq_div hη hdisc, viscousLambda1_sub_viscousLambda2 hη]
    have hz : cSqrt (viscousDisc η ε s) ≠ 0 := cSqrt_ne_zero hdisc
    rw [viscousLambda1, viscousLambda2]
    field_simp [hηc, hz]

/-- For every nonzero viscosity $\eta \neq 0$, the transfer denominator
$(\varepsilon, s) \mapsto \mathrm{viscousTransferDenom}(\eta, \varepsilon, s)$ is jointly continuous
on $\mathbb{R} \times \mathbb{C}$. -/
theorem continuous_viscousTransferDenom {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun p : ℝ × ℂ ↦ viscousTransferDenom η p.1 p.2) := by
  have h2η : (2 * (η : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hη)
  have hα : Continuous (fun p : ℝ × ℂ ↦ ((1 + p.1 : ℝ) : ℂ) / (2 * (η : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).div
      continuous_const (fun _ ↦ h2η)
  have hdisc : Continuous (fun p : ℝ × ℂ ↦ viscousDisc η p.1 p.2) := by
    simp only [viscousDisc]
    exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).pow 2).add
      (continuous_const.mul continuous_snd)
  have hcosh : Continuous (fun w : ℂ ↦ Complex.cosh (cSqrt w / (2 * (η : ℂ)))) := by
    refine continuous_comp_cSqrt_of_even
      (Complex.continuous_cosh.comp (continuous_id.div_const (2 * (η : ℂ)))) (fun z ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [neg_div, Complex.cosh_neg]
  have hsinh : Continuous (fun w : ℂ ↦ sinhOverZ (cSqrt w / (2 * (η : ℂ)))) := by
    refine continuous_comp_cSqrt_of_even
      (continuous_sinhOverZ.comp (continuous_id.div_const (2 * (η : ℂ)))) (fun z ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    rw [neg_div, sinhOverZ_neg]
  change Continuous (fun p : ℝ × ℂ ↦
    Complex.exp (-(((1 + p.1 : ℝ) : ℂ) / (2 * (η : ℂ)))) *
      (Complex.cosh (cSqrt (viscousDisc η p.1 p.2) / (2 * (η : ℂ))) +
        (((1 + p.1 : ℝ) : ℂ) / (2 * (η : ℂ))) *
          sinhOverZ (cSqrt (viscousDisc η p.1 p.2) / (2 * (η : ℂ)))))
  exact (Complex.continuous_exp.comp hα.neg).mul
    ((hcosh.comp hdisc).add (hα.mul (hsinh.comp hdisc)))

/-! ### Real-line and zero-frequency evaluations -/

private lemma sinhOverZ_mul_I_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    sinhOverZ ((ω : ℂ) * Complex.I) = ((Real.sin ω / ω : ℝ) : ℂ) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hne : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero hωc Complex.I_ne_zero
  rw [sinhOverZ_of_ne_zero hne, Complex.sinh_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero,
    ← Complex.ofReal_sin, ← Complex.ofReal_div]

private lemma viscousTransferDenom_of_viscousDisc_eq_neg_sq {η ε ω : ℝ} (hη : 0 < η)
    (hω : ω ≠ 0) {x : ℝ}
    (hdisc : viscousDisc η ε (x : ℂ) = (((2 * η * ω : ℝ) : ℂ) * Complex.I) ^ 2) :
    viscousTransferDenom η ε (x : ℂ) =
      ((Real.exp (-((1 + ε) / (2 * η))) *
        (Real.cos ω + ((1 + ε) / (2 * η)) * (Real.sin ω / ω)) : ℝ) : ℂ) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  set αR : ℝ := (1 + ε) / (2 * η)
  have hα : ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ)) = (αR : ℂ) := by
    simp only [αR]
    push_cast
    rfl
  have hsq : cSqrt (viscousDisc η ε (x : ℂ)) ^ 2 = (((2 * η * ω : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [sq_cSqrt, hdisc]
  have hμ_cases : cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ)) = (ω : ℂ) * Complex.I ∨
      cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ)) = -((ω : ℂ) * Complex.I) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left
      rw [h]
      push_cast
      field_simp [hηc]
    · right
      rw [h]
      push_cast
      field_simp [hηc]
  rw [viscousTransferDenom_def]
  change Complex.exp (-(((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ)))) *
      (Complex.cosh (cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ))) +
        (((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))) *
          sinhOverZ (cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ)))) = _
  have h_even : Complex.cosh (cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ))) +
      (((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))) *
        sinhOverZ (cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ))) =
      Complex.cosh ((ω : ℂ) * Complex.I) + (αR : ℂ) * sinhOverZ ((ω : ℂ) * Complex.I) := by
    rw [hα]
    rcases hμ_cases with hμ | hμ
    · rw [hμ]
    · rw [hμ, Complex.cosh_neg, sinhOverZ_neg]
  rw [h_even, hα, Complex.cosh_mul_I, ← Complex.ofReal_cos, sinhOverZ_mul_I_of_ne_zero hω,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- For every $\eta > 0$, $\varepsilon \in \mathbb{R}$, and real frequency $x \in \mathbb{R}$,
`viscousTransferDenom η ε (x : ℂ)` is purely real (its imaginary part vanishes), both above and
below the discriminant branch point. -/
theorem viscousTransferDenom_im_ofReal (η ε x : ℝ) (hη : 0 < η) :
    (viscousTransferDenom η ε (x : ℂ)).im = 0 := by
  set d : ℝ := (1 + ε) ^ 2 + 4 * η * x
  have hdisc_eq : viscousDisc η ε (x : ℂ) = (d : ℂ) := by
    simp only [viscousDisc, d]
    push_cast
    ring
  rcases le_or_gt 0 d with hd | hd
  · set αR : ℝ := (1 + ε) / (2 * η)
    set μR : ℝ := Real.sqrt d / (2 * η)
    have hα : ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ)) = (αR : ℂ) := by
      simp only [αR]
      push_cast
      rfl
    have hμ : cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ)) = (μR : ℂ) := by
      rw [hdisc_eq, cSqrt_ofReal_of_nonneg hd]
      simp only [μR]
      push_cast
      rfl
    set sR : ℝ := if μR = 0 then 1 else Real.sinh μR / μR
    have hsinh : sinhOverZ (μR : ℂ) = (sR : ℂ) := by
      rcases eq_or_ne μR 0 with h0 | h0
      · simp [sR, h0]
      · have h0c : (μR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        simp only [sR, ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h))]
        rw [sinhOverZ_of_ne_zero h0c, ← Complex.ofReal_sinh, ← Complex.ofReal_div]
    have hreal : viscousTransferDenom η ε (x : ℂ) =
        ((Real.exp (-αR) * (Real.cosh μR + αR * sR) : ℝ) : ℂ) := by
      rw [viscousTransferDenom_def]
      change Complex.exp (-(((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ)))) *
          (Complex.cosh (cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ))) +
            (((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))) *
              sinhOverZ (cSqrt (viscousDisc η ε (x : ℂ)) / (2 * (η : ℂ)))) = _
      rw [hα, hμ, hsinh, ← Complex.ofReal_cosh, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      push_cast
      ring
    rw [hreal, Complex.ofReal_im]
  · set r : ℝ := Real.sqrt (-d)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    set ω : ℝ := r / (2 * η)
    have hω_pos : 0 < ω := div_pos hr_pos (by positivity)
    have h2ηω : 2 * η * ω = r := by
      simp only [ω]
      field_simp [hη.ne']
    have hdisc_neg : viscousDisc η ε (x : ℂ) = (((2 * η * ω : ℝ) : ℂ) * Complex.I) ^ 2 := by
      rw [hdisc_eq, h2ηω, mul_pow, Complex.I_sq]
      have hr2 : r ^ 2 = -d := Real.sq_sqrt (by linarith)
      have hd_eq : d = -(r ^ 2) := by linarith
      rw [hd_eq]
      push_cast
      ring
    rw [viscousTransferDenom_of_viscousDisc_eq_neg_sq hη hω_pos.ne' hdisc_neg, Complex.ofReal_im]

/-- For every $\eta > 0$, $\varepsilon \in \mathbb{R}$, and strictly positive real frequency
$x > 0$, the real part of `viscousTransferDenom η ε (x : ℂ)` is strictly positive. -/
theorem viscousTransferDenom_re_pos_of_pos {η : ℝ} (hη : 0 < η) (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < (viscousTransferDenom η ε (x : ℂ)).re := by
  set d : ℝ := (1 + ε) ^ 2 + 4 * η * x
  have hd_gt : (1 + ε) ^ 2 < d := by
    simp only [d]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hη) hx]
  have hd_pos : 0 < d := lt_of_le_of_lt (sq_nonneg _) hd_gt
  set r : ℝ := Real.sqrt d
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hr_sq : r ^ 2 = d := Real.sq_sqrt hd_pos.le
  have hr_gt_abs : |1 + ε| < r := by
    have hsq : |1 + ε| ^ 2 < r ^ 2 := by rwa [sq_abs, hr_sq]
    nlinarith [abs_nonneg (1 + ε)]
  have habs := abs_lt.mp hr_gt_abs
  set l1R : ℝ := (1 + ε + r) / (2 * η)
  set l2R : ℝ := (1 + ε - r) / (2 * η)
  have hl1_pos : 0 < l1R := div_pos (by linarith) (by positivity)
  have hl2_neg : l2R < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hdiff_pos : 0 < l1R - l2R := by linarith
  have hdisc_eq : viscousDisc η ε (x : ℂ) = (d : ℂ) := by
    simp only [viscousDisc, d]
    push_cast
    ring
  have hdisc_ne : viscousDisc η ε (x : ℂ) ≠ 0 := by
    rw [hdisc_eq]
    exact Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hcSqrt : cSqrt (viscousDisc η ε (x : ℂ)) = (r : ℂ) := by
    rw [hdisc_eq, cSqrt_ofReal_of_nonneg hd_pos.le]
  have hl1 : viscousLambda1 η ε (x : ℂ) = (l1R : ℂ) := by
    rw [viscousLambda1_def, hcSqrt]
    simp only [l1R]
    push_cast
    rfl
  have hl2 : viscousLambda2 η ε (x : ℂ) = (l2R : ℂ) := by
    rw [viscousLambda2_def, hcSqrt]
    simp only [l2R]
    push_cast
    rfl
  have hval : viscousTransferDenom η ε (x : ℂ) =
      (((l1R * Real.exp (-l2R) - l2R * Real.exp (-l1R)) / (l1R - l2R) : ℝ) : ℂ) := by
    rw [viscousTransferDenom_eq_div hη.ne' hdisc_ne, hl1, hl2, ← Complex.ofReal_neg,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hval, Complex.ofReal_re]
  refine div_pos ?_ hdiff_pos
  have hterm1 : 0 < l1R * Real.exp (-l2R) := mul_pos hl1_pos (Real.exp_pos _)
  have hterm2 : 0 < -l2R * Real.exp (-l1R) := mul_pos (by linarith) (Real.exp_pos _)
  linarith

/-- For $\eta > 0$ and $1 + \varepsilon \ge 0$, the viscous transfer denominator evaluates to $1$
at $s = 0$. -/
theorem viscousTransferDenom_zero_of_pos {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ 1 + ε) :
    viscousTransferDenom η ε 0 = 1 := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  set α : ℂ := ((1 + ε : ℝ) : ℂ) / (2 * (η : ℂ))
  have hμ : cSqrt (viscousDisc η ε 0) / (2 * (η : ℂ)) = α := by
    rw [viscousDisc_zero_s, cSqrt_ofReal_sq_of_nonneg hε]
  rw [viscousTransferDenom_def]
  change Complex.exp (-α) *
      (Complex.cosh (cSqrt (viscousDisc η ε 0) / (2 * (η : ℂ))) +
        α * sinhOverZ (cSqrt (viscousDisc η ε 0) / (2 * (η : ℂ)))) = 1
  rw [hμ]
  rcases hε.eq_or_lt with hε0 | hε_pos
  · have hα0 : α = 0 := by simp [α, ← hε0]
    simp [hα0]
  · have hα_ne : α ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hε_pos.ne') (mul_ne_zero two_ne_zero hηc)
    rw [sinhOverZ_of_ne_zero hα_ne, mul_div_cancel₀ _ hα_ne, Complex.cosh, Complex.sinh]
    have hsum : (Complex.exp α + Complex.exp (-α)) / 2 +
        (Complex.exp α - Complex.exp (-α)) / 2 = Complex.exp α := by ring
    rw [hsum, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- For every $\eta > 0$ and $\varepsilon \in \mathbb{R}$, `viscousTransferDenom η ε` vanishes at
some strictly negative real frequency $x < 0$. -/
theorem exists_real_viscousTransferDenom_eq_zero {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    ∃ x : ℝ, x < 0 ∧ viscousTransferDenom η ε (x : ℂ) = 0 := by
  set α : ℝ := (1 + ε) / (2 * η)
  let ψ : ℝ → ℝ := fun ω ↦ Real.cos ω + α * (Real.sin ω / ω)
  have hpi_le : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hcont : ContinuousOn ψ (Set.Icc Real.pi (2 * Real.pi)) :=
    Real.continuous_cos.continuousOn.add (continuousOn_const.mul
      (Real.continuous_sin.continuousOn.div continuousOn_id
        (fun ω hω ↦ by linarith [hω.1, Real.pi_pos])))
  have hψ_pi : ψ Real.pi = -1 := by
    simp [ψ, Real.cos_pi, Real.sin_pi]
  have hψ_2pi : ψ (2 * Real.pi) = 1 := by
    simp [ψ, Real.cos_two_pi, Real.sin_two_pi]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (ψ Real.pi) (ψ (2 * Real.pi)) := by
    rw [hψ_pi, hψ_2pi]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨ω, hω_mem, hψ0⟩ := intermediate_value_Icc hpi_le hcont h0_mem
  have hω_pos : 0 < ω := lt_of_lt_of_le Real.pi_pos hω_mem.1
  let x : ℝ := -((1 + ε) ^ 2 + 4 * η ^ 2 * ω ^ 2) / (4 * η)
  have hx_neg : x < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hpos : 0 < 4 * η ^ 2 * ω ^ 2 := by positivity
    nlinarith [sq_nonneg (1 + ε)]
  have hdisc : viscousDisc η ε (x : ℂ) = (((2 * η * ω : ℝ) : ℂ) * Complex.I) ^ 2 := by
    have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    rw [viscousDisc_def, mul_pow, Complex.I_sq]
    simp only [x]
    push_cast
    field_simp [hηc]
    ring
  refine ⟨x, hx_neg, ?_⟩
  rw [viscousTransferDenom_of_viscousDisc_eq_neg_sq hη hω_pos.ne' hdisc]
  change ((Real.exp (-α) * ψ ω : ℝ) : ℂ) = 0
  rw [hψ0, mul_zero, Complex.ofReal_zero]

/-! ### Inviscid limit and open-loop pole at the origin -/

/-- Inviscid limit for positive transport speed $1 + \varepsilon > 0$: as $\eta \to 0^+$, the
viscous transfer function $f_{\eta,\varepsilon}(s)$ converges to $e^{-s / (1 + \varepsilon)}$. -/
theorem tendsto_viscousTransfer_nhds_zero_right {ε : ℝ} (hε : 0 < 1 + ε) (s : ℂ) :
    Filter.Tendsto (fun η : ℝ ↦ viscousTransfer η ε s)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (-s / ((1 + ε : ℝ) : ℂ)))) := by
  set v : ℂ := ((1 + ε : ℝ) : ℂ)
  have hv_ne : v ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hv_re : 0 < v.re := by simpa [v] using hε
  have hdisc_tendsto : Filter.Tendsto (fun η : ℝ ↦ viscousDisc η ε s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (v ^ 2)) := by
    have h0 : Filter.Tendsto (fun η : ℝ ↦ ((1 + ε : ℝ) : ℂ) ^ 2 + 4 * (η : ℂ) * s) (nhds 0)
        (nhds (v ^ 2 + 4 * (0 : ℂ) * s)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul Complex.continuous_ofReal.continuousAt).mul
        tendsto_const_nhds)
    simpa [viscousDisc, v] using h0.mono_left nhdsWithin_le_nhds
  have hv2_slit : v ^ 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    refine Or.inl ?_
    have hv_im : v.im = 0 := Complex.ofReal_im (1 + ε)
    simp only [sq, Complex.mul_re, hv_im, mul_zero, sub_zero]
    exact mul_pos hv_re hv_re
  have hz_tendsto : Filter.Tendsto (fun η : ℝ ↦ cSqrt (viscousDisc η ε s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := by
    have h1 := (continuousAt_cSqrt hv2_slit).tendsto.comp hdisc_tendsto
    rwa [cSqrt_of_re_pos_sq hv_re] at h1
  have hl2_tendsto : Filter.Tendsto (fun η : ℝ ↦ -viscousLambda2 η ε s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (s / v)) := by
    have haux : Filter.Tendsto (fun η : ℝ ↦ 2 * s / (v + cSqrt (viscousDisc η ε s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * s / (v + v))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hz_tendsto) (by
        have : v + v = 2 * v := (two_mul v).symm
        rw [this]
        exact mul_ne_zero two_ne_zero hv_ne)
    have hlim_eq : 2 * s / (v + v) = s / v := by
      have : v + v = 2 * v := (two_mul v).symm
      rw [this, mul_div_mul_left s v two_ne_zero]
    rw [hlim_eq] at haux
    refine haux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_pos : 0 < η := hη
    have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
    have hsum_ne : v + cSqrt (viscousDisc η ε s) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re] at hre
      linarith [cSqrt_re_nonneg (viscousDisc η ε s)]
    rw [viscousLambda2, ← neg_div]
    have hdiff_sq : (cSqrt (viscousDisc η ε s) - v) * (v + cSqrt (viscousDisc η ε s)) =
        4 * (η : ℂ) * s := by
      calc (cSqrt (viscousDisc η ε s) - v) * (v + cSqrt (viscousDisc η ε s))
          = cSqrt (viscousDisc η ε s) ^ 2 - v ^ 2 := by ring
        _ = viscousDisc η ε s - v ^ 2 := by rw [sq_cSqrt]
        _ = 4 * (η : ℂ) * s := by simp [viscousDisc, v]
    rw [div_eq_div_iff hsum_ne (mul_ne_zero two_ne_zero hηc)]
    have hneg_sub : -(v - cSqrt (viscousDisc η ε s)) = cSqrt (viscousDisc η ε s) - v := by ring
    rw [hneg_sub]
    linear_combination -hdiff_sq
  have hexp1_tendsto : Filter.Tendsto (fun η : ℝ ↦ Complex.exp (-viscousLambda1 η ε s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_tendsto : Filter.Tendsto (fun η : ℝ ↦ Real.exp (-((1 + ε) / 2 * η⁻¹)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
      exact Filter.Tendsto.const_mul_atTop (half_pos hε) tendsto_inv_nhdsGT_zero
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tendsto
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_pos : 0 < η := hη
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-viscousLambda1 η ε s).re =
        -(1 + ε + (cSqrt (viscousDisc η ε s)).re) / (2 * η) := by
      have h2η : (2 * (η : ℂ)) = ((2 * η : ℝ) : ℂ) := by push_cast; ring
      rw [viscousLambda1, h2η, ← neg_div, Complex.div_ofReal_re, Complex.neg_re, Complex.add_re,
        Complex.ofReal_re]
    rw [hre]
    have hnn := cSqrt_re_nonneg (viscousDisc η ε s)
    have hnum_le : -(1 + ε + (cSqrt (viscousDisc η ε s)).re) ≤ -(1 + ε) := by linarith
    calc -(1 + ε + (cSqrt (viscousDisc η ε s)).re) / (2 * η)
        ≤ -(1 + ε) / (2 * η) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = -((1 + ε) / 2 * η⁻¹) := by ring
  have hdenom_tendsto : Filter.Tendsto (fun η : ℝ ↦ viscousTransferDenom η ε s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (s / v))) := by
    have hc1 : Filter.Tendsto
        (fun η : ℝ ↦ (v + cSqrt (viscousDisc η ε s)) / (2 * cSqrt (viscousDisc η ε s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h := ((tendsto_const_nhds (x := v)).add hz_tendsto).div
        ((tendsto_const_nhds (x := (2 : ℂ))).mul hz_tendsto) (mul_ne_zero two_ne_zero hv_ne)
      have h1 : (v + v) / (2 * v) = 1 := by
        have hvv : v + v = 2 * v := (two_mul v).symm
        rw [hvv, div_self (mul_ne_zero two_ne_zero hv_ne)]
      rwa [h1] at h
    have hc2 : Filter.Tendsto
        (fun η : ℝ ↦ (v - cSqrt (viscousDisc η ε s)) / (2 * cSqrt (viscousDisc η ε s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := ((tendsto_const_nhds (x := v)).sub hz_tendsto).div
        ((tendsto_const_nhds (x := (2 : ℂ))).mul hz_tendsto) (mul_ne_zero two_ne_zero hv_ne)
      rwa [sub_self, zero_div] at h
    have hcomb : Filter.Tendsto (fun η : ℝ ↦
        (v + cSqrt (viscousDisc η ε s)) / (2 * cSqrt (viscousDisc η ε s)) *
          Complex.exp (-viscousLambda2 η ε s) -
        (v - cSqrt (viscousDisc η ε s)) / (2 * cSqrt (viscousDisc η ε s)) *
          Complex.exp (-viscousLambda1 η ε s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (s / v))) := by
      have h := (hc1.mul (Complex.continuous_exp.continuousAt.tendsto.comp hl2_tendsto)).sub
        (hc2.mul hexp1_tendsto)
      simpa using h
    refine hcomb.congr' ?_
    have hdisc_ev_ne : ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), viscousDisc η ε s ≠ 0 :=
      hdisc_tendsto.eventually_ne (pow_ne_zero 2 hv_ne)
    filter_upwards [self_mem_nhdsWithin, hdisc_ev_ne] with η hη hdisc_ne
    have hη_pos : 0 < η := hη
    have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
    have hz_ne : cSqrt (viscousDisc η ε s) ≠ 0 := cSqrt_ne_zero hdisc_ne
    rw [viscousTransferDenom_eq_div hη_pos.ne' hdisc_ne,
      viscousLambda1_sub_viscousLambda2 hη_pos.ne', viscousLambda1, viscousLambda2]
    field_simp [hηc, hz_ne, v]
    ring
  have hinv := hdenom_tendsto.inv₀ (Complex.exp_ne_zero (s / v))
  rw [← Complex.exp_neg, ← neg_div] at hinv
  simpa only [viscousTransfer_def] using hinv

/-- Inviscid limit at unit nominal transport velocity ($\varepsilon = 0$): for every
$s \in \mathbb{C}$, $\lim_{\eta \to 0^+} f_\eta(s) = e^{-s}$. -/
theorem tendsto_unperturbedTransfer_nhds_zero_right (s : ℂ) :
    Filter.Tendsto (fun η : ℝ ↦ unperturbedTransfer η s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (-s))) := by
  simpa [unperturbedTransfer] using tendsto_viscousTransfer_nhds_zero_right (ε := 0) (by norm_num) s

/-- Overall input-output transfer function $G(s) = \frac{f_\eta(s)}{1 - f_\eta(s)^2}$ of the
interconnected open-loop viscous system. -/
noncomputable def viscousOpenLoopTransfer (η : ℝ) (s : ℂ) : ℂ :=
  unperturbedTransfer η s / (1 - unperturbedTransfer η s ^ 2)

/-- Open-loop characteristic spectrum $\{s \in \mathbb{C} \mid f_\eta(s)^2 - 1 = 0\}$ of the
interconnected viscous system. -/
def viscousOpenLoopSpectrum (η : ℝ) : Set ℂ :=
  {s : ℂ | unperturbedTransfer η s ^ 2 - 1 = 0}

/-- Unfolding equation for `viscousOpenLoopTransfer`. -/
theorem viscousOpenLoopTransfer_def (η : ℝ) (s : ℂ) :
    viscousOpenLoopTransfer η s =
      unperturbedTransfer η s / (1 - unperturbedTransfer η s ^ 2) := by rfl

/-- Unfolding equation for `viscousOpenLoopSpectrum`. -/
theorem viscousOpenLoopSpectrum_def (η : ℝ) :
    viscousOpenLoopSpectrum η = {s : ℂ | unperturbedTransfer η s ^ 2 - 1 = 0} := by rfl

@[simp, grind =]
theorem mem_viscousOpenLoopSpectrum_iff {η : ℝ} {s : ℂ} :
    s ∈ viscousOpenLoopSpectrum η ↔ unperturbedTransfer η s ^ 2 - 1 = 0 := by rfl

/-- For every $\eta > 0$, the unperturbed viscous transfer function satisfies $f_\eta(0) = 1$. -/
theorem unperturbedTransfer_zero {η : ℝ} (hη : 0 < η) : unperturbedTransfer η 0 = 1 := by
  rw [unperturbedTransfer_def, viscousTransfer_def,
    viscousTransferDenom_zero_of_pos hη (by norm_num), inv_one]

/-- For every $\eta > 0$, the origin $s = 0$ lies in `viscousOpenLoopSpectrum η`, proving that the
open-loop viscous system has a pole at the origin for every positive viscosity. -/
theorem zero_mem_viscousOpenLoopSpectrum {η : ℝ} (hη : 0 < η) :
    (0 : ℂ) ∈ viscousOpenLoopSpectrum η := by
  simp [viscousOpenLoopSpectrum, unperturbedTransfer_zero hη]

end Papers.arxiv_2212_04879
