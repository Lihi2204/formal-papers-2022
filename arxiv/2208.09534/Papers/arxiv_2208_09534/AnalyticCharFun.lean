module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Behavior of Analytic Characteristic Functions and Complex Log-Laplace Transforms Near Zero

This module formalizes Section 4 ("Behavior of Characteristic Functions near Zero") of
S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local limit theorem, its refinement,
and related results* (`arXiv:2208.09534v2`), under standard Lean axioms.

Given a real-valued random variable $X$ on a probability space $(\Omega, \mu)$ with finite
exponential moment $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), we define the analytic
characteristic function $f(z) = \mathbb{E}[e^{i z X}]$ (`complexCharFun`) and
the complex log-Laplace transform $K(z) = \log \mathbb{E}[e^{z X}] = \log f(-i z)$
(`complexCGF`), establish their strip and disc analyticity and their bridge to
classical cumulants `ProbabilityTheory.cumulant`, prove quantitative derivative and deviation
bounds for $f$ and $K$ near the origin, deduce the sharp Orlicz-scale upper bound $\alpha < 1$
under unit second moment along with the exponential-moment rescaling reduction, establish
Cauchy factorial bounds for $K^{(k)}$ together with refined third- and second-derivative bounds,
and prove the sub-Gaussian sector decay $|f(t + i y)| \le e^{-t^2 / 5}$ for $|t| \le \alpha^3 / 8$
and $|y| \le |t| / 2$.

## Main declarations

- `complexCharFun`, `complexCGF`: the analytic characteristic
  function $f(z) = \mathbb{E}[e^{i z X}]$ and complex cumulant-generating (log-Laplace) function
  $K(z) = \log \mathbb{E}[e^{z X}]$, with evaluation, real-axis restriction, and `IdentDistrib`
  congruence APIs.
- `Icc_neg_subset_integrableExpSet`,
  `Ioo_neg_subset_interior_integrableExpSet`,
  `zero_mem_interior_integrableExpSet_of_integrable_exp_abs`,
  `memLp_of_integrable_exp_abs`,
  `analyticOnNhd_complexMGF_of_integrable_exp_abs`,
  `analyticOnNhd_complexCharFun_of_integrable_exp_abs`,
  `iteratedDeriv_complexCGF_zero_eq_cumulant`: strip analyticity of `complexMGF`
  and `complexCharFun`, automatic $L^p$ integrability of all polynomial orders, and identification
  of $K^{(k)}(0)$ with `(ProbabilityTheory.cumulant X k μ : ℂ)`.
- `norm_deriv_complexCharFun_le`,
  `norm_complexCharFun_sub_one_le_mul_norm`,
  `norm_complexCharFun_sub_one_le`: quantitative bounds on $|f'(z)|$ and
  $|f(z) - 1|$ on $|z| \le \alpha / 2$.
- `analyticOnNhd_complexCGF_closedBall`,
  `deriv_complexCGF_eq_neg_I_mul_deriv_complexCharFun_div`,
  `norm_deriv_complexCGF_le`,
  `norm_complexCGF_le`: analyticity of $K$ on $|z| \le \alpha / 2$, logarithmic
  derivative identity, and bounds $|K'(z)| \le 6 / \alpha$ and $|K(z)| \le 3$.
- `lt_one_of_exp_abs_le_two`,
  `exp_abs_rescaled_le_two`: upper bound $\alpha < 1$ when
  $\mathbb{E}[X^2] = 1$ and $\mathbb{E}[e^{\alpha |X|}] \le 2$, and rescaling
  $\alpha = b / \log_2(\max(B, 2))$ from any finite exponential moment $B = \mathbb{E}[e^{b |X|}]$.
- `norm_iteratedDeriv_complexCGF_le`,
  `iteratedDeriv_three_complexCGF_eq`,
  `norm_iteratedDeriv_three_complexCGF_le`,
  `iteratedDeriv_two_complexCGF_zero`,
  `norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm`,
  `norm_iteratedDeriv_two_complexCGF_sub_one_le`: Cauchy factorial bounds for
  $K^{(k)}(z)$ on $|z| \le \alpha / 4$ and refined bounds $|K'''(z)| \le 8 / \alpha^3$ on
  $|z| \le \alpha / 16$ and $|K''(z) - 1| \le 1 / 2$ on $|z| \le \alpha^3 / 16$.
- `norm_complexCharFun_le_exp_neg_sq_div_five`,
  `norm_complexCharFun_le_exp_neg_re_sq_div_five`: sector modulus bound
  $|f(t + i y)| \le e^{-t^2 / 5}$ for $|t| \le \alpha^3 / 8$ and $|y| \le |t| / 2$.
- `exists_pos_exp_abs_le_two_gaussianReal_std`: concrete standard Gaussian
  inhabitation witness satisfying all standing exponential-moment and normalization hypotheses.

## Source correspondence

- `main.tex`, Section 4 (lines 698–970):
  - Analytic characteristic function, strip analyticity, and condition (4.1) (lines 708–718):
    `complexCharFun`,
    `Icc_neg_subset_integrableExpSet`,
    `Ioo_neg_subset_interior_integrableExpSet`,
    `zero_mem_interior_integrableExpSet_of_integrable_exp_abs`,
    `memLp_of_integrable_exp_abs`,
    `analyticOnNhd_complexMGF_of_integrable_exp_abs`,
    `analyticOnNhd_complexCharFun_of_integrable_exp_abs`.
  - Lemma 4.1 (lines 720–739):
    `norm_deriv_complexCharFun_le_of_abs_im_le`,
    `norm_deriv_complexCharFun_le`,
    `norm_complexCharFun_sub_one_le_mul_norm`,
    `norm_complexCharFun_sub_one_le`.
  - Complex log-Laplace transform and Equation (4.2) (lines 742–755):
    `complexCGF`,
    `analyticOnNhd_complexCGF_closedBall`,
    `deriv_complexCGF_eq_div_complexMGF`,
    `deriv_complexCGF_eq_neg_I_mul_deriv_complexCharFun_div`,
    `norm_deriv_complexCGF_le`,
    `norm_complexCGF_le_mul_norm`,
    `norm_complexCGF_le`.
  - Lemma 4.2 and Equations (4.3)–(4.7) (lines 760–835):
    `norm_iteratedDeriv_complexMGF_le`,
    `norm_iteratedDeriv_complexCGF_le`,
    `iteratedDeriv_three_complexCGF_eq`,
    `norm_iteratedDeriv_three_complexCGF_le`,
    `iteratedDeriv_two_complexCGF_zero`,
    `norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm_of_le_div_sixteen`,
    `norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm`,
    `norm_iteratedDeriv_two_complexCGF_sub_one_le`.
  - Lemma 4.3 and Equations (4.8)–(4.10) (lines 843–908):
    `norm_complexCharFun_le_one_sub_re_sq_div_five`,
    `norm_complexCharFun_le_exp_neg_re_sq_div_five`,
    `norm_complexCharFun_le_exp_neg_sq_div_five`.
  - Lemma 4.4 and Equation (4.11) (lines 935–969):
    `lt_one_of_exp_abs_le_two`,
    `exp_abs_rescaled_le_two`.

## Formalization Notes

In `arXiv:2208.09534v2`, Section 4 contains two minor typographical slips in surrounding prose and
proof displays that do not affect any lemma statement or constant:
- On line 712, for $z = t + i y$ ($t, y \in \mathbb{R}$), $|y|$ is written as $|\mathrm{Re}(z)|$
  rather than $|\mathrm{Im}(z)|$; the characteristic function $f(z) = \mathbb{E}[e^{i z X}]$ is
  analytic on the horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im}(z)| < b\}$, while the
  Laplace transform $L(z) = \mathbb{E}[e^{z X}]$ is analytic on $\{z \in \mathbb{C} :
  |\mathrm{Re}(z)| < b\}$.
- On line 787, the Cauchy integral display over $|w - z| = r$ writes $w^{k + 1}$ in place of
  $(w - z)^{k + 1}$ in the denominator; using $(w - z)^{k + 1}$ yields the stated bound (4.3).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

/-! ### Analytic characteristic function and complex log-Laplace transform -/

section BasicAPI

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- The complex-analytic characteristic function $f(z) = \mathbb{E}[e^{i z X}]$ of a real-valued
random variable $X : \Omega \to \mathbb{R}$ with respect to a measure $\mu$, defined via
`ProbabilityTheory.complexMGF` evaluated at $i z$. -/
noncomputable def complexCharFun (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) : ℂ :=
  complexMGF X μ (Complex.I * z)

/-- The complex cumulant-generating (log-Laplace) function
$K(z) = \log \mathbb{E}[e^{z X}] = \log f(-i z)$ of a real-valued random variable
$X : \Omega \to \mathbb{R}$ with respect to a measure $\mu$, defined via the principal complex
logarithm `Complex.log` of `ProbabilityTheory.complexMGF`. -/
noncomputable def complexCGF (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) : ℂ :=
  Complex.log (complexMGF X μ z)

/-- Definitional unfolding of `complexCharFun`. -/
theorem complexCharFun_def (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) :
    complexCharFun X μ z = complexMGF X μ (Complex.I * z) := rfl

/-- Definitional unfolding of `complexCGF`. -/
theorem complexCGF_def (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) :
    complexCGF X μ z = Complex.log (complexMGF X μ z) := rfl

private lemma complexMGF_zero_measure (X : Ω → ℝ) (z : ℂ) : complexMGF X (0 : Measure Ω) z = 0 := by
  simp [complexMGF]

@[simp, grind =]
theorem complexCharFun_zero_measure (X : Ω → ℝ) (z : ℂ) :
    complexCharFun X (0 : Measure Ω) z = 0 := by simp [complexCharFun, complexMGF_zero_measure]

@[simp, grind =]
theorem complexCGF_zero_measure (X : Ω → ℝ) (z : ℂ) : complexCGF X (0 : Measure Ω) z = 0 := by
  simp [complexCGF, complexMGF_zero_measure]

private lemma complexMGF_zero (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    complexMGF X μ 0 = 1 := by simpa [mgf_zero] using complexMGF_ofReal (X := X) (μ := μ) 0

@[simp, grind =]
theorem complexCharFun_zero (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    complexCharFun X μ 0 = 1 := by simp [complexCharFun, complexMGF_zero]

@[simp, grind =]
theorem complexCGF_zero (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    complexCGF X μ 0 = 0 := by simp [complexCGF, complexMGF_zero]

@[simp, grind =]
theorem complexCharFun_neg_mul_I_left (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) :
    complexCharFun X μ (-(Complex.I * z)) = complexMGF X μ z := by
  rw [complexCharFun_def]; congr 1
  calc Complex.I * -(Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
    _ = z := by simp

/-- Evaluating `complexCharFun X μ` at `-Complex.I * z` recovers `complexMGF X μ z`. -/
@[grind =]
theorem complexCharFun_neg_I_mul (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) :
    complexCharFun X μ (-Complex.I * z) = complexMGF X μ z := by
  rw [neg_mul, complexCharFun_neg_mul_I_left]

/-- Expresses the complex log-Laplace transform as $K(z) = \log f(-i z)$. -/
theorem complexCGF_eq_log_complexCharFun (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ) :
    complexCGF X μ z = Complex.log (complexCharFun X μ (-Complex.I * z)) := by
  rw [complexCharFun_neg_I_mul, complexCGF_def]

/-- Along the real axis, `complexCharFun X μ` restricts to `MeasureTheory.charFun (μ.map X)`
whenever $X$ is almost-everywhere measurable. -/
theorem complexCharFun_ofReal {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (t : ℝ) :
    complexCharFun X μ (t : ℂ) = charFun (μ.map X) t := by
  rw [complexCharFun_def, mul_comm, complexMGF_mul_I hX t]

@[simp, grind =]
theorem complexCharFun_id_ofReal (μ : Measure ℝ) (t : ℝ) :
    complexCharFun id μ (t : ℂ) = charFun μ t := by
  rw [complexCharFun_def, mul_comm, complexMGF_id_mul_I]

/-- Along the real axis, `complexCGF X μ` restricts to `(cgf X μ t : ℂ)`. -/
@[simp, grind =]
theorem complexCGF_ofReal (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    complexCGF X μ (t : ℂ) = (cgf X μ t : ℂ) := by
  rw [complexCGF_def, complexMGF_ofReal, cgf, Complex.ofReal_log mgf_nonneg]

/-- Almost-everywhere equal random variables have equal `complexMGF`. -/
theorem complexMGF_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    complexMGF X μ = complexMGF Y μ := by
  ext z; exact integral_congr_ae (hXY.mono fun _ hω ↦ by simp only [hω])

/-- Almost-everywhere equal random variables have equal `complexCharFun`. -/
theorem complexCharFun_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    complexCharFun X μ = complexCharFun Y μ := by
  ext z; rw [complexCharFun_def, complexCharFun_def, complexMGF_congr_ae hXY]

/-- Almost-everywhere equal random variables have equal `complexCGF`. -/
theorem complexCGF_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    complexCGF X μ = complexCGF Y μ := by
  ext z; rw [complexCGF_def, complexCGF_def, complexMGF_congr_ae hXY]

/-- Pushforward invariance of `complexCharFun` for an almost-everywhere measurable variable. -/
theorem complexCharFun_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    complexCharFun id (μ.map X) = complexCharFun X μ := by
  ext z; rw [complexCharFun_def, complexCharFun_def, complexMGF_id_map hX]

/-- Pushforward invariance of `complexCGF` for an almost-everywhere measurable variable. -/
theorem complexCGF_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    complexCGF id (μ.map X) = complexCGF X μ := by
  ext z; rw [complexCGF_def, complexCGF_def, complexMGF_id_map hX]

/-- Identically distributed random variables have identical `complexCharFun`. -/
theorem complexCharFun_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    complexCharFun X μ = complexCharFun Y μ' := by
  ext z; rw [complexCharFun_def, complexCharFun_def, complexMGF_congr_identDistrib h]

/-- Identically distributed random variables have identical `complexCGF`. -/
theorem complexCGF_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {μ' : Measure Ω'} (h : IdentDistrib X Y μ μ') :
    complexCGF X μ = complexCGF Y μ' := by
  ext z; rw [complexCGF_def, complexCGF_def, complexMGF_congr_identDistrib h]

end BasicAPI

/-! ### Strip analyticity, polynomial moments, and cumulant bridge at zero -/

section StripAnalyticityAndCumulants

private lemma iteratedDeriv_comp_ofReal {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (k : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ U) :
    iteratedDeriv k (fun s : ℝ ↦ F s) t = iteratedDeriv k F t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hev : iteratedDeriv k (fun s : ℝ ↦ F s) =ᶠ[𝓝 t] fun s : ℝ ↦ iteratedDeriv k F s := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds ht)]
        with s hs using ih hs
    have hdiff : DifferentiableAt ℂ (iteratedDeriv k F) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]; exact (hF.iterated_deriv k (t : ℂ) ht).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, hdiff.hasDerivAt.comp_ofReal.deriv, ← iteratedDeriv_succ]

private lemma iteratedDeriv_ofReal_comp {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g U) (k : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv k (fun s : ℝ ↦ Complex.ofReal (g s)) t =
      Complex.ofReal (iteratedDeriv k g t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hev : iteratedDeriv k (fun s : ℝ ↦ Complex.ofReal (g s)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Complex.ofReal (iteratedDeriv k g s) := by
      filter_upwards [hU.eventually_mem ht] with s hs using ih hs
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k g) t := by
      rw [iteratedDeriv_eq_iterate]; exact (hg.iterated_deriv k t ht).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, hdiff.hasDerivAt.ofReal_comp.deriv, iteratedDeriv_succ]

private lemma iteratedDeriv_comp_const_mul_complex {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (a : ℂ) (k : ℕ) {z : ℂ} (hz : a * z ∈ U) :
    iteratedDeriv k (fun w ↦ F (a * w)) z = a ^ k * iteratedDeriv k F (a * z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun w ↦ F (a * w)) =ᶠ[𝓝 z]
        fun w ↦ a ^ k * iteratedDeriv k F (a * w) := by
      filter_upwards [(continuous_const_mul a).continuousAt.eventually (hU.mem_nhds hz)]
        with w hw using ih hw
    have hdiff : DifferentiableAt ℂ (iteratedDeriv k F) (a * z) := by
      rw [iteratedDeriv_eq_iterate]; exact (hF.iterated_deriv k (a * z) hz).differentiableAt
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field,
      ← Function.comp_def (iteratedDeriv k F) (fun w ↦ a * w),
      deriv_comp z hdiff (differentiableAt_id.const_mul a),
      deriv_const_mul_field, deriv_id'', mul_one, ← iteratedDeriv_succ]
    ring

section GeneralMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}

/-- If $X$ is almost-everywhere measurable and $\exp(\alpha |X|)$ is integrable, then the closed
interval $[-\alpha, \alpha]$ lies inside `integrableExpSet X μ`. -/
theorem Icc_neg_subset_integrableExpSet (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) :
    Set.Icc (-α) α ⊆ integrableExpSet X μ := fun t ht ↦
  hint.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr <| (le_abs_self _).trans <|
      (abs_mul t (X ω)).trans_le (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg _)))

/-- If $X$ is almost-everywhere measurable and $\exp(\alpha |X|)$ is integrable, then the open
interval $(-\alpha, \alpha)$ lies inside the interior of `integrableExpSet X μ`. -/
theorem Ioo_neg_subset_interior_integrableExpSet (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) :
    Set.Ioo (-α) α ⊆ interior (integrableExpSet X μ) :=
  interior_maximal (Set.Ioo_subset_Icc_self.trans (Icc_neg_subset_integrableExpSet hX hint))
    isOpen_Ioo

/-- If $X$ is almost-everywhere measurable and $\exp(\alpha |X|)$ is integrable for $\alpha > 0$,
then $0$ belongs to the interior of `integrableExpSet X μ`. -/
theorem zero_mem_interior_integrableExpSet_of_integrable_exp_abs (hX : AEMeasurable X μ)
    (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
  Ioo_neg_subset_interior_integrableExpSet hX hint ⟨by linarith, hα⟩

/-- Finite exponential-moment integrability of $\exp(\alpha |X|)$ with $\alpha > 0$ automatically
implies `MemLp X p μ` for every finite exponent $p \in \mathbb{R}_{\ge 0}$. -/
theorem memLp_of_integrable_exp_abs (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) (p : ℝ≥0) : MemLp X p μ :=
  memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint) p

/-- Under integrability of $\exp(\alpha |X|)$, `complexMGF X μ` is complex-analytic on the
vertical strip $\{z \in \mathbb{C} : |\mathrm{Re}(z)| < \alpha\}$. -/
theorem analyticOnNhd_complexMGF_of_integrable_exp_abs (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) :
    AnalyticOnNhd ℂ (complexMGF X μ) {z : ℂ | |z.re| < α} :=
  analyticOnNhd_complexMGF.mono fun _ hz ↦
    Ioo_neg_subset_interior_integrableExpSet hX hint (abs_lt.mp hz)

/-- Under integrability of $\exp(\alpha |X|)$, `complexCharFun X μ` is complex-analytic on the
horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im}(z)| < \alpha\}$. -/
theorem analyticOnNhd_complexCharFun_of_integrable_exp_abs (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ) :
    AnalyticOnNhd ℂ (complexCharFun X μ) {z : ℂ | |z.im| < α} := fun z hz ↦
  (analyticOnNhd_complexMGF_of_integrable_exp_abs hX hint (Complex.I * z)
    (by simpa [Complex.mul_re] using hz)).comp (analyticAt_const.mul analyticAt_id)

/-- At any $z \in \mathbb{C}$ with $-\mathrm{Im}(z) \in \mathrm{int}(\mathcal{D}_{X,\mu})$,
`complexCharFun X μ` has complex derivative
$i \int_\Omega X(\omega) e^{i z X(\omega)}\, d\mu(\omega)$. -/
theorem hasDerivAt_complexCharFun {z : ℂ} (hz : -z.im ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (complexCharFun X μ)
      (Complex.I * ∫ ω, (X ω : ℂ) * Complex.exp (Complex.I * z * X ω) ∂μ) z := by
  have hre : (Complex.I * z).re ∈ interior (integrableExpSet X μ) := by
    simpa [Complex.mul_re] using hz
  exact ((hasDerivAt_complexMGF (X := X) (μ := μ) hre).comp z
    ((hasDerivAt_id z).const_mul Complex.I)).congr_deriv (by ring)

/-- Formula for `deriv (complexCharFun X μ) z` when
$-\mathrm{Im}(z) \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem deriv_complexCharFun {z : ℂ} (hz : -z.im ∈ interior (integrableExpSet X μ)) :
    deriv (complexCharFun X μ) z =
      Complex.I * ∫ ω, (X ω : ℂ) * Complex.exp (Complex.I * z * X ω) ∂μ :=
  (hasDerivAt_complexCharFun hz).deriv

/-- Formula for the $k$-th complex derivative of `complexCharFun X μ` at $z$ when
$-\mathrm{Im}(z) \in \mathrm{int}(\mathcal{D}_{X,\mu})$. -/
theorem iteratedDeriv_complexCharFun {z : ℂ} (hz : -z.im ∈ interior (integrableExpSet X μ))
    (k : ℕ) :
    iteratedDeriv k (complexCharFun X μ) z =
      Complex.I ^ k * ∫ ω, (X ω : ℂ) ^ k * Complex.exp (Complex.I * z * X ω) ∂μ := by
  have hopen : IsOpen {w : ℂ | w.re ∈ interior (integrableExpSet X μ)} :=
    isOpen_interior.preimage Complex.continuous_re
  have hre : (Complex.I * z).re ∈ interior (integrableExpSet X μ) := by
    simpa [Complex.mul_re] using hz
  rw [show complexCharFun X μ = fun w ↦ complexMGF X μ (Complex.I * w) from rfl,
    iteratedDeriv_comp_const_mul_complex hopen analyticOnNhd_complexMGF Complex.I k hre,
    iteratedDeriv_complexMGF hre k]

end GeneralMeasure

section ProbabilityCumulantBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- When $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ on a probability space, `complexCGF X μ` is
complex-analytic at the origin. -/
theorem analyticAt_complexCGF_zero (h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ)) :
    AnalyticAt ℂ (complexCGF X μ) 0 := by
  refine (analyticAt_complexMGF (by simpa using h0)).clog ?_
  rw [complexMGF_zero]; exact Complex.one_mem_slitPlane

/-- **Bridge between complex log-Laplace derivatives and classical cumulants**: on a probability
space, if $0$ lies in the interior of `integrableExpSet X μ`, then for every $k \in \mathbb{N}$
the $k$-th complex derivative of `complexCGF X μ` at $0$ equals `(cumulant X k μ : ℂ)`. -/
theorem iteratedDeriv_complexCGF_zero_eq_cumulant
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (k : ℕ) :
    iteratedDeriv k (complexCGF X μ) 0 = (cumulant X k μ : ℂ) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_analyticAt ℂ (complexCGF X μ)) 0 (analyticAt_complexCGF_zero h0)
  have h1 := iteratedDeriv_comp_ofReal Metric.isOpen_ball (fun _ hw ↦ hball hw) k
    (t := 0) (by simp [hr])
  simp only [Complex.ofReal_zero] at h1
  rw [← h1, funext (complexCGF_ofReal X μ),
    iteratedDeriv_ofReal_comp isOpen_interior analyticOnNhd_cgf k h0, cumulant_def]

end ProbabilityCumulantBridge

end StripAnalyticityAndCumulants

/-! ### Disc bounds for `complexCharFun` and `complexCGF` near zero -/

section DiscBounds

private lemma pow_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    x ^ p * Real.exp (-x) ≤ ((p : ℝ) / Real.exp 1) ^ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [neg_nonpos.mpr hx]
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have h1 : x / p ≤ Real.exp (x / p) / Real.exp 1 := by
      have h := Real.add_one_le_exp (x / p - 1)
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv] at h; linarith
    have h2 : x ≤ ((p : ℝ) / Real.exp 1) * Real.exp (x / p) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hp_pos.le
      rw [div_mul_cancel₀ x hp_pos.ne'] at hmul
      exact hmul.trans_eq (by ring)
    have h3 : x ^ p ≤ ((p : ℝ) / Real.exp 1) ^ p * Real.exp x :=
      (pow_le_pow_left₀ hx h2 p).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ x hp_pos.ne'])
    exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; simp)

private lemma pow_mul_exp_neg_mul_le {y β : ℝ} (hy : 0 ≤ y) (hβ : 0 < β) (p : ℕ) :
    y ^ p * Real.exp (-(β * y)) ≤ ((p : ℝ) / (β * Real.exp 1)) ^ p := by
  have h := pow_mul_exp_neg_le (mul_nonneg hβ.le hy) p
  rw [mul_pow] at h
  have hβp : 0 < β ^ p := pow_pos hβ p
  calc y ^ p * Real.exp (-(β * y)) = (β ^ p * (y ^ p * Real.exp (-(β * y)))) / β ^ p := by
        rw [mul_div_cancel_left₀ _ hβp.ne']
    _ ≤ ((p : ℝ) / Real.exp 1) ^ p / β ^ p := by gcongr; linarith
    _ = ((p : ℝ) / (β * Real.exp 1)) ^ p := by rw [← div_pow, div_div, mul_comm (Real.exp 1) β]

private lemma one_sixty_three_div_sixty_le_exp_one : (163 / 60 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h

private lemma norm_sub_zero_le_of_closedBall_deriv_le (F : ℂ → ℂ) {R C : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ R) (hdiff : ∀ w, ‖w‖ ≤ R → DifferentiableAt ℂ F w)
    (hderiv : ∀ w, ‖w‖ ≤ R → ‖deriv F w‖ ≤ C) :
    ‖F z - F 0‖ ≤ C * ‖z‖ := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  simpa using Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Metric.closedBall (0 : ℂ) R)
    (fun w hw ↦ hdiff w (by simpa using hw)) (fun w hw ↦ hderiv w (by simpa using hw))
    (convex_closedBall 0 R) (Metric.mem_closedBall_self hR) (by simpa using hz)

section StripAndDiscEstimates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}

/-- General moment-generating derivative bound under $\int \exp(\alpha |X|)\, d\mu \le 2$:
for every $c > 0$, $p \in \mathbb{N}$, and $z \in \mathbb{C}$ with
$|\mathrm{Re}(z)| \le (1 - c) \alpha$, one has
$\|L^{(p)}(z)\| \le 2 \left(\frac{p}{c \alpha e}\right)^p$. -/
theorem norm_iteratedDeriv_complexMGF_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {c : ℝ} (hc0 : 0 < c)
    (p : ℕ) {z : ℂ} (hz : |z.re| ≤ (1 - c) * α) :
    ‖iteratedDeriv p (complexMGF X μ) z‖ ≤ 2 * ((p : ℝ) / (c * α * Real.exp 1)) ^ p := by
  have hre_lt : |z.re| < α := by nlinarith
  rw [iteratedDeriv_complexMGF
    (Ioo_neg_subset_interior_integrableExpSet hX hint (abs_lt.mp hre_lt)) p]
  set C := ((p : ℝ) / (c * α * Real.exp 1)) ^ p
  have hpt : ∀ ω, ‖(X ω : ℂ) ^ p * Complex.exp (z * X ω)‖ ≤ C * Real.exp (α * |X ω|) := fun ω ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre_mul : (z * (X ω : ℂ)).re ≤ (1 - c) * α * |X ω| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right hz (abs_nonneg _)))
    calc |X ω| ^ p * Real.exp (z * (X ω : ℂ)).re
        ≤ |X ω| ^ p * Real.exp ((1 - c) * α * |X ω|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_mul) (by positivity)
      _ = (|X ω| ^ p * Real.exp (-(c * α * |X ω|))) * Real.exp (α * |X ω|) := by
        symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C * Real.exp (α * |X ω|) :=
        mul_le_mul_of_nonneg_right (pow_mul_exp_neg_mul_le (abs_nonneg _) (mul_pos hc0 hα) p)
          (Real.exp_pos _).le
  calc ‖∫ ω, (X ω : ℂ) ^ p * Complex.exp (z * X ω) ∂μ‖
      ≤ ∫ ω, ‖(X ω : ℂ) ^ p * Complex.exp (z * X ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C * Real.exp (α * |X ω|) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hint.const_mul C)
        (ae_of_all _ hpt)
    _ = C * ∫ ω, Real.exp (α * |X ω|) ∂μ := integral_const_mul C _
    _ ≤ 2 * C := by linarith [mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ C)]

/-- On the horizontal strip $|\mathrm{Im}(z)| \le \alpha / 2$, `deriv (complexCharFun X μ) z`
satisfies $\|f'(z)\| \le \frac{4}{\alpha e}$ whenever $\int \exp(\alpha |X|)\, d\mu \le 2$. -/
theorem norm_deriv_complexCharFun_le_of_abs_im_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : |z.im| ≤ α / 2) :
    ‖deriv (complexCharFun X μ) z‖ ≤ 4 / (α * Real.exp 1) := by
  have hz_int : -z.im ∈ interior (integrableExpSet X μ) :=
    Ioo_neg_subset_interior_integrableExpSet hX hint (abs_lt.mp (by rw [abs_neg]; linarith))
  have hre : |(Complex.I * z).re| ≤ (1 - (1 / 2 : ℝ)) * α := by
    have : (Complex.I * z).re = -z.im := by simp
    rw [this, abs_neg]; linarith
  have hM := norm_iteratedDeriv_complexMGF_le hX hα hint hbound (by norm_num : (0 : ℝ) < 1 / 2)
    1 hre
  have hre_int : (Complex.I * z).re ∈ interior (integrableExpSet X μ) := by
    simpa [Complex.mul_re] using hz_int
  rw [← iteratedDeriv_one, iteratedDeriv_complexCharFun hz_int 1,
    ← iteratedDeriv_complexMGF hre_int 1]
  simp only [pow_one, norm_mul, Complex.norm_I, one_mul]
  exact hM.trans_eq (by ring)

/-- On the closed disc $\|z\| \le \alpha / 2$, `deriv (complexCharFun X μ) z` satisfies
$\|f'(z)\| \le \frac{4}{\alpha e}$ whenever $\int \exp(\alpha |X|)\, d\mu \le 2$. -/
theorem norm_deriv_complexCharFun_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    ‖deriv (complexCharFun X μ) z‖ ≤ 4 / (α * Real.exp 1) :=
  norm_deriv_complexCharFun_le_of_abs_im_le hX hα hint hbound ((Complex.abs_im_le_norm z).trans hz)

end StripAndDiscEstimates

section ProbDiscEstimates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- On a probability space with $\int \exp(\alpha |X|)\, d\mu \le 2$, every point in the closed
disc $\|z\| \le \alpha / 2$ satisfies $\|f(z) - 1\| \le \frac{4}{\alpha e} \|z\|$. -/
theorem norm_complexCharFun_sub_one_le_mul_norm (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    ‖complexCharFun X μ z - 1‖ ≤ 4 / (α * Real.exp 1) * ‖z‖ := by
  simpa [complexCharFun_zero] using norm_sub_zero_le_of_closedBall_deriv_le (complexCharFun X μ) hz
    (fun w hw ↦ (analyticOnNhd_complexCharFun_of_integrable_exp_abs hX hint w
      ((Complex.abs_im_le_norm w).trans_lt (by linarith))).differentiableAt)
    (fun _ hw ↦ norm_deriv_complexCharFun_le hX hα hint hbound hw)

/-- On a probability space with $\int \exp(\alpha |X|)\, d\mu \le 2$, every point in the closed
disc $\|z\| \le \alpha / 2$ satisfies $\|f(z) - 1\| \le \frac{2}{e}$. -/
theorem norm_complexCharFun_sub_one_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    ‖complexCharFun X μ z - 1‖ ≤ 2 / Real.exp 1 :=
  (norm_complexCharFun_sub_one_le_mul_norm hX hα hint hbound hz).trans
    ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by field_simp [hα.ne']; ring))

private lemma norm_complexMGF_sub_one_le_of_norm_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {c : ℝ} (hc0 : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ (1 - c) * α) :
    ‖complexMGF X μ z - 1‖ ≤ 2 / (c * α * Real.exp 1) * ‖z‖ := by
  simpa [complexMGF_zero] using norm_sub_zero_le_of_closedBall_deriv_le (complexMGF X μ) hz
    (fun w hw ↦ (analyticOnNhd_complexMGF_of_integrable_exp_abs hX hint w
      ((Complex.abs_re_le_norm w).trans_lt (by nlinarith))).differentiableAt)
    (fun w hw ↦ by
      rw [← iteratedDeriv_one]
      exact (norm_iteratedDeriv_complexMGF_le hX hα hint hbound hc0 1
        ((Complex.abs_re_le_norm w).trans hw)).trans_eq (by ring))

private lemma complexMGF_mem_slitPlane_of_norm_le_eleven_twentieths (hX : AEMeasurable X μ)
    (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ 11 * α / 20) :
    complexMGF X μ z ∈ Complex.slitPlane := by
  have hz' : ‖z‖ ≤ (1 - (9 / 20 : ℝ)) * α := by linarith
  have hsub := norm_complexMGF_sub_one_le_of_norm_le hX hα hint hbound
    (by norm_num : (0 : ℝ) < 9 / 20) hz'
  have he := one_sixty_three_div_sixty_le_exp_one
  have hlt1 : ‖complexMGF X μ z - 1‖ < 1 := by
    have h1 : 2 / ((9 / 20 : ℝ) * α * Real.exp 1) * ‖z‖ ≤ 22 / (9 * Real.exp 1) :=
      (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by field_simp [hα.ne']; ring)
    have h2 : 22 / (9 * Real.exp 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact hsub.trans_lt (h1.trans_lt h2)
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre' : -‖complexMGF X μ z - 1‖ ≤ (complexMGF X μ z).re - 1 := by
    simpa using (abs_le.mp (Complex.abs_re_le_norm (complexMGF X μ z - 1))).1
  linarith

/-- On a probability space with $\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), `complexCGF`
is complex-analytic on a neighborhood of `Metric.closedBall 0 (α / 2)`. -/
theorem analyticOnNhd_complexCGF_closedBall (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) :
    AnalyticOnNhd ℂ (complexCGF X μ) (Metric.closedBall 0 (α / 2)) := by
  have hM : AnalyticOnNhd ℂ (complexMGF X μ) (Metric.ball 0 (11 * α / 20)) :=
    (analyticOnNhd_complexMGF_of_integrable_exp_abs hX hint).mono fun z hz ↦
      (Complex.abs_re_le_norm z).trans_lt (by rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
  refine (hM.clog fun z hz ↦ ?_).mono (Metric.closedBall_subset_ball (by linarith))
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact complexMGF_mem_slitPlane_of_norm_le_eleven_twentieths hX hα hint hbound hz.le

/-- On the closed disc $\|z\| \le \alpha / 2$, `deriv (complexCGF X μ) z` equals the logarithmic
derivative `deriv (complexMGF X μ) z / complexMGF X μ z`. -/
theorem deriv_complexCGF_eq_div_complexMGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    deriv (complexCGF X μ) z = deriv (complexMGF X μ) z / complexMGF X μ z :=
  ((analyticOnNhd_complexMGF_of_integrable_exp_abs hX hint z
    ((Complex.abs_re_le_norm z).trans_lt (by linarith))).differentiableAt.hasDerivAt.clog
    (complexMGF_mem_slitPlane_of_norm_le_eleven_twentieths hX hα hint hbound (by linarith))).deriv

/-- On the closed disc $\|z\| \le \alpha / 2$, `deriv (complexCGF X μ) z` satisfies
$K'(z) = -i \frac{f'(-i z)}{f(-i z)}$. -/
theorem deriv_complexCGF_eq_neg_I_mul_deriv_complexCharFun_div (hX : AEMeasurable X μ)
    (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    deriv (complexCGF X μ) z =
      -Complex.I * deriv (complexCharFun X μ) (-Complex.I * z) /
        complexCharFun X μ (-Complex.I * z) := by
  rw [deriv_complexCGF_eq_div_complexMGF hX hα hint hbound hz, complexCharFun_neg_I_mul]
  congr 1
  have him : |(-Complex.I * z).im| < α := by
    have hnorm : ‖-Complex.I * z‖ = ‖z‖ := by simp
    exact (Complex.abs_im_le_norm _).trans_lt (by linarith)
  have hdiff : DifferentiableAt ℂ (complexCharFun X μ) (-Complex.I * z) :=
    (analyticOnNhd_complexCharFun_of_integrable_exp_abs hX hint _ him).differentiableAt
  rw [funext fun w ↦ (complexCharFun_neg_I_mul X μ w).symm,
    ← Function.comp_def (complexCharFun X μ) (fun w ↦ -Complex.I * w),
    deriv_comp z hdiff (differentiableAt_id.const_mul (-Complex.I)),
    deriv_const_mul_field, deriv_id'', mul_one, mul_comm]

/-- On the closed disc $\|z\| \le \alpha / 2$, `deriv (complexCGF X μ) z` satisfies
$\|K'(z)\| \le \frac{6}{\alpha}$ whenever $\int \exp(\alpha |X|)\, d\mu \le 2$. -/
theorem norm_deriv_complexCGF_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    ‖deriv (complexCGF X μ) z‖ ≤ 6 / α := by
  rw [deriv_complexCGF_eq_neg_I_mul_deriv_complexCharFun_div hX hα hint hbound hz,
    norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hnz : ‖-Complex.I * z‖ ≤ α / 2 := by simpa using hz
  have hnum := norm_deriv_complexCharFun_le hX hα hint hbound hnz
  have hsub := norm_complexCharFun_sub_one_le hX hα hint hbound hnz
  have he := one_sixty_three_div_sixty_le_exp_one
  have hden_pos : 0 < 1 - 2 / Real.exp 1 := by
    rw [sub_pos, div_lt_one (Real.exp_pos 1)]; linarith
  have hden : 1 - 2 / Real.exp 1 ≤ ‖complexCharFun X μ (-Complex.I * z)‖ := by
    have htri : (1 : ℝ) ≤ ‖complexCharFun X μ (-Complex.I * z)‖ +
        ‖1 - complexCharFun X μ (-Complex.I * z)‖ := by
      simpa using norm_add_le (complexCharFun X μ (-Complex.I * z))
        (1 - complexCharFun X μ (-Complex.I * z))
    rw [norm_sub_rev] at htri; linarith
  calc ‖deriv (complexCharFun X μ) (-Complex.I * z)‖ / ‖complexCharFun X μ (-Complex.I * z)‖
      ≤ (4 / (α * Real.exp 1)) / (1 - 2 / Real.exp 1) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 4 / (α * (Real.exp 1 - 2)) := by field_simp [hα.ne', (Real.exp_pos 1).ne']
    _ ≤ 6 / α := by rw [div_le_div_iff₀ (mul_pos hα (by linarith)) hα]; nlinarith

/-- On the closed disc $\|z\| \le \alpha / 2$, `complexCGF X μ` satisfies the Lipschitz bound
$\|K(z)\| \le \frac{6}{\alpha} \|z\|$. -/
theorem norm_complexCGF_le_mul_norm (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    ‖complexCGF X μ z‖ ≤ 6 / α * ‖z‖ := by
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  simpa [complexCGF_zero] using norm_sub_zero_le_of_closedBall_deriv_le (complexCGF X μ) hz
    (fun w hw ↦ (hA w (by simpa using hw)).differentiableAt)
    (fun _ hw ↦ norm_deriv_complexCGF_le hX hα hint hbound hw)

/-- On the closed disc $\|z\| \le \alpha / 2$, `complexCGF X μ` satisfies $\|K(z)\| \le 3$
whenever $\int \exp(\alpha |X|)\, d\mu \le 2$. -/
theorem norm_complexCGF_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    ‖complexCGF X μ z‖ ≤ 3 :=
  (norm_complexCGF_le_mul_norm hX hα hint hbound hz).trans
    ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by field_simp [hα.ne']; ring))

end ProbDiscEstimates

end DiscBounds

/-! ### Orlicz parameter bound `α < 1` and exponential-moment rescaling -/

section OrliczScaleAndRescaling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- If a random variable $X$ on a probability space has unit second moment
$\int X^2\, d\mu = 1$ and satisfies $\int \exp(\alpha |X|)\, d\mu \le 2$ with $\alpha > 0$, then
strictly $\alpha < 1$. -/
theorem lt_one_of_exp_abs_le_two {α : ℝ} (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) : α < 1 := by
  by_contra! hge
  have hint_sq : Integrable (fun ω ↦ X ω ^ 2) μ :=
    integrable_pow_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint) 2
  have hint_exp1 : Integrable (fun ω ↦ Real.exp |X ω|) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg _) hge))
  have hpt : ∀ ω, 1 + (13 / 10 : ℝ) * X ω ^ 2 ≤ Real.exp |X ω| := fun ω ↦ by
    set y := |X ω|
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg (X ω)) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hy_sq : y ^ 2 = X ω ^ 2 := sq_abs (X ω)
    have hpos : 0 ≤ y * ((5 * y - 12) ^ 2 + 6) := by positivity
    nlinarith
  have hlow : (23 / 10 : ℝ) ≤ ∫ ω, Real.exp |X ω| ∂μ := by
    calc (23 / 10 : ℝ) = ∫ ω, (1 + (13 / 10 : ℝ) * X ω ^ 2) ∂μ := by
          rw [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul, hsq]; norm_num
      _ ≤ ∫ ω, Real.exp |X ω| ∂μ :=
        integral_mono ((integrable_const _).add (hint_sq.const_mul _)) hint_exp1 hpt
  have hup : ∫ ω, Real.exp |X ω| ∂μ ≤ 2 :=
    (integral_mono hint_exp1 hint fun ω ↦
      Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg _) hge)).trans hbound
  linarith

/-- **Exponential-moment rescaling**: if $B = \int \exp(b |X|)\, d\mu < \infty$ with $b > 0$ on a
probability space, then setting $\alpha = b / \log_2(\max(B, 2))$ yields $\alpha > 0$,
integrability of $\exp(\alpha |X|)$, and $\int \exp(\alpha |X|)\, d\mu \le 2$. -/
theorem exp_abs_rescaled_le_two {b : ℝ} (hX : AEMeasurable X μ) (hb : 0 < b)
    (hint : Integrable (fun ω ↦ Real.exp (b * |X ω|)) μ) :
    let B := ∫ ω, Real.exp (b * |X ω|) ∂μ
    let α := b / Real.logb 2 (max B 2)
    0 < α ∧ Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ ∧
      ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2 := by
  intro B α
  set M := max B 2
  have hM2 : (2 : ℝ) ≤ M := le_max_right B 2
  have hM_pos : 0 < M := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM_ge : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have hlogb_ge : 1 ≤ Real.logb 2 M := by rw [Real.logb, one_le_div hlog2_pos]; exact hlogM_ge
  have hlogb_pos : 0 < Real.logb 2 M := by linarith
  have hα_le : α ≤ b := div_le_self hb.le hlogb_ge
  have hintα : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ :=
    hint.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)))
  refine ⟨div_pos hb hlogb_pos, hintα, ?_⟩
  set ε := (Real.logb 2 M)⁻¹
  have hlogM_pos : 0 < Real.log M := lt_of_lt_of_le hlog2_pos hlogM_ge
  have hε_logM : ε * Real.log M = Real.log 2 := by
    simp only [ε, Real.logb, inv_div]; exact div_mul_cancel₀ _ hlogM_pos.ne'
  have hpt : ∀ ω, Real.exp (α * |X ω|) ≤ 2 * (ε / M * Real.exp (b * |X ω|) + (1 - ε)) := fun ω ↦ by
    have hconv := convexOn_exp.2 (Set.mem_univ (b * |X ω| - Real.log M)) (Set.mem_univ (0 : ℝ))
      (inv_nonneg.mpr hlogb_pos.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlogb_ge))
      (add_sub_cancel ε 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have hlhs : Real.exp (ε * (b * |X ω| - Real.log M)) = Real.exp (α * |X ω|) / 2 := by
      have hexp : ε * (b * |X ω| - Real.log M) = α * |X ω| - Real.log 2 := by
        calc ε * (b * |X ω| - Real.log M) = (ε * b) * |X ω| - ε * Real.log M := by ring
          _ = α * |X ω| - Real.log 2 := by rw [hε_logM]; dsimp only [α, ε, M]; ring
      rw [hexp, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hrhs : ε * Real.exp (b * |X ω| - Real.log M) + (1 - ε) =
        ε / M * Real.exp (b * |X ω|) + (1 - ε) := by rw [Real.exp_sub, Real.exp_log hM_pos]; ring
    linarith
  calc ∫ ω, Real.exp (α * |X ω|) ∂μ
      ≤ ∫ ω, 2 * (ε / M * Real.exp (b * |X ω|) + (1 - ε)) ∂μ :=
      integral_mono hintα (((hint.const_mul _).add (integrable_const _)).const_mul 2) hpt
    _ = 2 * (ε / M * B + (1 - ε)) := by
      rw [integral_const_mul, integral_add (hint.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (ε / M * M + (1 - ε)) := by gcongr; exact le_max_left B 2
    _ = 2 := by rw [div_mul_cancel₀ ε hM_pos.ne']; ring

end OrliczScaleAndRescaling

/-! ### Higher-derivative bounds for `complexCGF` -/

section HigherDerivativesCGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- **Cauchy factorial derivative bound for `complexCGF`**: on a probability space with
$\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), for every $k \in \mathbb{N}$ and every
$z \in \mathbb{C}$ in the disc $\|z\| \le \alpha / 4$,
$\|K^{(k)}(z)\| \le 3 k!\, (4 / \alpha)^k$. -/
theorem norm_iteratedDeriv_complexCGF_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ α / 4) :
    ‖iteratedDeriv k (complexCGF X μ) z‖ ≤ 3 * (k.factorial : ℝ) * (4 / α) ^ k := by
  have hsub : Metric.closedBall z (α / 4) ⊆ Metric.closedBall 0 (α / 2) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (w - z) z
    rw [sub_add_cancel] at htri; linarith
  have hdcc : DiffContOnCl ℂ (complexCGF X μ) (Metric.ball z (α / 4)) :=
    (((analyticOnNhd_complexCGF_closedBall hX hα hint hbound).mono hsub).differentiableOn.mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  have hC : ∀ w ∈ Metric.sphere z (α / 4), ‖complexCGF X μ w‖ ≤ 3 := fun w hw ↦
    norm_complexCGF_le hX hα hint hbound (by simpa using hsub (Metric.sphere_subset_closedBall hw))
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity) hdcc
    hC).trans_eq (by rw [div_pow, div_div_eq_mul_div, mul_div_assoc]; ring)

/-- Third logarithmic derivative identity for `complexCGF` in terms of `L = complexMGF X μ`:
for $\|z\| \le \alpha / 2$,
$K'''(z) = \frac{L'''(z)}{L(z)} - 3 \frac{L''(z) L'(z)}{L(z)^2} + 2 \frac{L'(z)^3}{L(z)^3}$. -/
theorem iteratedDeriv_three_complexCGF_eq (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 2) :
    iteratedDeriv 3 (complexCGF X μ) z =
      iteratedDeriv 3 (complexMGF X μ) z / complexMGF X μ z -
        3 * (iteratedDeriv 2 (complexMGF X μ) z * deriv (complexMGF X μ) z /
          complexMGF X μ z ^ 2) +
        2 * (deriv (complexMGF X μ) z ^ 3 / complexMGF X μ z ^ 3) := by
  set L := complexMGF X μ
  set U := Metric.ball (0 : ℂ) (11 * α / 20)
  have hzU : z ∈ U := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hLU : AnalyticOnNhd ℂ L U :=
    (analyticOnNhd_complexMGF_of_integrable_exp_abs hX hint).mono fun w hw ↦
      (Complex.abs_re_le_norm w).trans_lt (by rw [Metric.mem_ball, dist_zero_right] at hw; linarith)
  have hL_ne : ∀ w ∈ U, L w ≠ 0 := fun w hw ↦ Complex.slitPlane_ne_zero
    (complexMGF_mem_slitPlane_of_norm_le_eleven_twentieths hX hα hint hbound
      (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le))
  have hd0 : ∀ w ∈ U, DifferentiableAt ℂ L w := fun w hw ↦ (hLU w hw).differentiableAt
  have hd1 : ∀ w ∈ U, DifferentiableAt ℂ (deriv L) w :=
    fun w hw ↦ (hLU.deriv w hw).differentiableAt
  have hd2 : ∀ w ∈ U, DifferentiableAt ℂ (iteratedDeriv 2 L) w := fun w hw ↦ by
    rw [iteratedDeriv_eq_iterate]; exact (hLU.iterated_deriv 2 w hw).differentiableAt
  have hev2 : iteratedDeriv 2 (complexCGF X μ) =ᶠ[𝓝 z]
      fun w ↦ iteratedDeriv 2 L w / L w - (deriv L w / L w) ^ 2 := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hzU] with w hw
    have hw_eq : deriv (complexCGF X μ) =ᶠ[𝓝 w] fun u ↦ deriv L u / L u := by
      filter_upwards [Metric.isOpen_ball.eventually_mem hw] with u hu
      exact ((hd0 u hu).hasDerivAt.clog
        (complexMGF_mem_slitPlane_of_norm_le_eleven_twentieths hX hα hint hbound
          (by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le))).deriv
    have hd1w : deriv (deriv L) w = iteratedDeriv 2 L w := by
      rw [← iteratedDeriv_one (f := L), ← iteratedDeriv_succ]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hw_eq.deriv_eq,
      deriv_fun_div (hd1 w hw) (hd0 w hw) (hL_ne w hw), hd1w]
    have hne := hL_ne w hw; field_simp [hne]
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev2.deriv_eq]
  have hdiv2 : DifferentiableAt ℂ (fun w ↦ iteratedDeriv 2 L w / L w) z :=
    (hd2 z hzU).div (hd0 z hzU) (hL_ne z hzU)
  have hdiv1 : DifferentiableAt ℂ (fun w ↦ deriv L w / L w) z :=
    (hd1 z hzU).div (hd0 z hzU) (hL_ne z hzU)
  have hsq1 : DifferentiableAt ℂ (fun w ↦ (deriv L w / L w) ^ 2) z := hdiv1.pow 2
  have hd2z : deriv (iteratedDeriv 2 L) z = iteratedDeriv 3 L z := by rw [← iteratedDeriv_succ]
  have hd1z : deriv (deriv L) z = iteratedDeriv 2 L z := by
    rw [← iteratedDeriv_one (f := L), ← iteratedDeriv_succ]
  rw [deriv_fun_sub hdiv2 hsq1, deriv_fun_div (hd2 z hzU) (hd0 z hzU) (hL_ne z hzU),
    deriv_fun_pow hdiv1 2, deriv_fun_div (hd1 z hzU) (hd0 z hzU) (hL_ne z hzU), hd2z, hd1z]
  have hne := hL_ne z hzU
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hne]; ring

/-- **Refined third-derivative bound for `complexCGF`**: on a probability space with
$\int \exp(\alpha |X|)\, d\mu \le 2$ ($\alpha > 0$), every $z \in \mathbb{C}$ in the disc
$\|z\| \le \alpha / 16$ satisfies $\|K'''(z)\| \le \frac{8}{\alpha^3}$. -/
theorem norm_iteratedDeriv_three_complexCGF_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {z : ℂ} (hz : ‖z‖ ≤ α / 16) :
    ‖iteratedDeriv 3 (complexCGF X μ) z‖ ≤ 8 / α ^ 3 := by
  set c : ℝ := 15 / 16
  set L := complexMGF X μ
  have hc0 : 0 < c := by norm_num [c]
  have hz_c : ‖z‖ ≤ (1 - c) * α := by simp only [c]; linarith
  have hre_c : |z.re| ≤ (1 - c) * α := (Complex.abs_re_le_norm z).trans hz_c
  rw [iteratedDeriv_three_complexCGF_eq hX hα hint hbound (by linarith)]
  set D := c * α * Real.exp 1
  have hD_pos : 0 < D := by positivity
  have hL1 : ‖deriv L z‖ ≤ 2 / D := by
    rw [← iteratedDeriv_one]
    exact (norm_iteratedDeriv_complexMGF_le hX hα hint hbound hc0 1 hre_c).trans_eq
      (by simp only [D]; ring)
  have hL2 : ‖iteratedDeriv 2 L z‖ ≤ 8 / D ^ 2 :=
    (norm_iteratedDeriv_complexMGF_le hX hα hint hbound hc0 2 hre_c).trans_eq (by ring)
  have hL3 : ‖iteratedDeriv 3 L z‖ ≤ 54 / D ^ 3 :=
    (norm_iteratedDeriv_complexMGF_le hX hα hint hbound hc0 3 hre_c).trans_eq (by ring)
  have he := one_sixty_three_div_sixty_le_exp_one
  have hL_sub : ‖L z - 1‖ ≤ 2 / (15 * Real.exp 1) :=
    (norm_complexMGF_sub_one_le_of_norm_le hX hα hint hbound hc0 hz_c).trans
      ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq
        (by simp only [c]; field_simp [hα.ne', (Real.exp_pos 1).ne']))
  have hL_low : 309 / 325 ≤ ‖L z‖ := by
    have htri : (1 : ℝ) ≤ ‖L z‖ + ‖1 - L z‖ := by simpa using norm_add_le (L z) (1 - L z)
    rw [norm_sub_rev] at htri
    have h2 : 2 / (15 * Real.exp 1) ≤ 16 / 325 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set q : ℝ := 325 / 309
  have hinv_le : ‖L z‖⁻¹ ≤ q := by
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    exact (by norm_num [q] : q⁻¹ ≤ 309 / 325).trans hL_low
  have hterm1 : ‖iteratedDeriv 3 L z / L z‖ ≤ 54 * q / D ^ 3 := by
    rw [norm_div, div_eq_mul_inv]
    exact (mul_le_mul hL3 hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans_eq
      (by ring)
  have hterm2 : ‖3 * (iteratedDeriv 2 L z * deriv L z / L z ^ 2)‖ ≤ 48 * q ^ 2 / D ^ 3 := by
    rw [norm_mul, Complex.norm_ofNat, norm_div, norm_mul, norm_pow, div_eq_mul_inv, ← inv_pow]
    have hprod : ‖iteratedDeriv 2 L z‖ * ‖deriv L z‖ ≤ 16 / D ^ 3 :=
      (mul_le_mul hL2 hL1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hprod (pow_le_pow_left₀ (by positivity) hinv_le 2)
      (by positivity) (by positivity)) (by norm_num)).trans_eq (by ring)
  have hterm3 : ‖2 * (deriv L z ^ 3 / L z ^ 3)‖ ≤ 16 * q ^ 3 / D ^ 3 := by
    rw [norm_mul, Complex.norm_ofNat, norm_div, norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL1 3)
      (pow_le_pow_left₀ (by positivity) hinv_le 3) (by positivity) (by positivity))
      (by norm_num)).trans_eq (by ring)
  have htri1 := norm_add_le
    (iteratedDeriv 3 L z / L z - 3 * (iteratedDeriv 2 L z * deriv L z / L z ^ 2))
    (2 * (deriv L z ^ 3 / L z ^ 3))
  have htri2 := norm_sub_le (iteratedDeriv 3 L z / L z)
    (3 * (iteratedDeriv 2 L z * deriv L z / L z ^ 2))
  have hce : (325 / 128 : ℝ) ≤ c * Real.exp 1 := by simp only [c]; linarith
  have hD_low : (325 / 128 : ℝ) ^ 3 * α ^ 3 ≤ D ^ 3 :=
    (by ring : (325 / 128 : ℝ) ^ 3 * α ^ 3 = ((325 / 128 : ℝ) * α) ^ 3).trans_le
      (pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right hce hα.le).trans_eq (by simp only [D]; ring)) 3)
  calc ‖iteratedDeriv 3 L z / L z - 3 * (iteratedDeriv 2 L z * deriv L z / L z ^ 2) +
        2 * (deriv L z ^ 3 / L z ^ 3)‖
      ≤ 54 * q / D ^ 3 + 48 * q ^ 2 / D ^ 3 + 16 * q ^ 3 / D ^ 3 := by linarith
    _ = (54 * q + 48 * q ^ 2 + 16 * q ^ 3) / D ^ 3 := by ring
    _ ≤ (54 * q + 48 * q ^ 2 + 16 * q ^ 3) / ((325 / 128 : ℝ) ^ 3 * α ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD_low
    _ = ((54 * q + 48 * q ^ 2 + 16 * q ^ 3) / (325 / 128 : ℝ) ^ 3) / α ^ 3 := by
      rw [div_mul_eq_div_div]
    _ ≤ 8 / α ^ 3 := div_le_div_of_nonneg_right (by norm_num [q]) (by positivity)

/-- Under zero mean $\int X\, d\mu = 0$, unit second moment $\int X^2\, d\mu = 1$, and finite
exponential moment $\exp(\alpha |X|)$ ($\alpha > 0$), `iteratedDeriv 2 (complexCGF X μ) 0 = 1`. -/
theorem iteratedDeriv_two_complexCGF_zero (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    iteratedDeriv 2 (complexCGF X μ) 0 = 1 := by
  have h0 := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  rw [iteratedDeriv_complexCGF_zero_eq_cumulant h0 2, cumulant_two_eq_moment h0, moment_one,
    moment_def, hmean]
  change (((∫ ω, X ω ^ 2 ∂μ) - 0 ^ 2 : ℝ) : ℂ) = 1
  rw [hsq]; norm_num

/-- On the disc $\|z\| \le \alpha / 16$, under $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and
$\int \exp(\alpha |X|)\, d\mu \le 2$, one has $\|K''(z) - 1\| \le \frac{8}{\alpha^3} \|z\|$. -/
theorem norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm_of_le_div_sixteen
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α / 16) :
    ‖iteratedDeriv 2 (complexCGF X μ) z - 1‖ ≤ 8 / α ^ 3 * ‖z‖ := by
  have hA := analyticOnNhd_complexCGF_closedBall hX hα hint hbound
  simpa [iteratedDeriv_two_complexCGF_zero hX hα hint hmean hsq] using
    norm_sub_zero_le_of_closedBall_deriv_le (iteratedDeriv 2 (complexCGF X μ)) hz
      (fun w hw ↦ by
        rw [iteratedDeriv_eq_iterate]
        exact (hA.iterated_deriv 2 w
          (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).differentiableAt)
      (fun _ hw ↦ by
        rw [← iteratedDeriv_succ]
        exact norm_iteratedDeriv_three_complexCGF_le hX hα hint hbound hw)

/-- On the disc $\|z\| \le \alpha^3 / 16$, under $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and
$\int \exp(\alpha |X|)\, d\mu \le 2$, one has $\|K''(z) - 1\| \le \frac{8}{\alpha^3} \|z\|$. -/
theorem norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α ^ 3 / 16) :
    ‖iteratedDeriv 2 (complexCGF X μ) z - 1‖ ≤ 8 / α ^ 3 * ‖z‖ := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3 : α ^ 3 ≤ α := by nlinarith
  exact norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm_of_le_div_sixteen hX hα hint hbound
    hmean hsq (hz.trans (by linarith))

/-- On the disc $\|z\| \le \alpha^3 / 16$, under $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and
$\int \exp(\alpha |X|)\, d\mu \le 2$, one has $\|K''(z) - 1\| \le \frac{1}{2}$. -/
theorem norm_iteratedDeriv_two_complexCGF_sub_one_le
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hz : ‖z‖ ≤ α ^ 3 / 16) :
    ‖iteratedDeriv 2 (complexCGF X μ) z - 1‖ ≤ 1 / 2 :=
  (norm_iteratedDeriv_two_complexCGF_sub_one_le_mul_norm hX hα hint hbound hmean hsq hz).trans
    ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by field_simp [hα.ne']; ring))

end HigherDerivativesCGF

/-! ### Sub-Gaussian sector modulus bound for `complexCharFun` near zero -/

section SectorBound

private lemma norm_le_of_deriv_le_pow (h h' : ℝ → ℂ) {C : ℝ} (k : ℕ) (h0 : h 0 = 0)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s)
    (hb : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖h' s‖ ≤ C * s ^ k / k !) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h s‖ ≤ C * s ^ (k + 1) / (k + 1)! :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [h0])
    (fun s ↦ by
      convert (((hasDerivAt_pow (k + 1) s).const_mul C).div_const ((k + 1)! : ℝ)) using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk, hkf]) hb

private lemma norm_sub_quadratic_taylor_le {F : ℂ → ℂ} {r A : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 r))
    (hF3 : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖iteratedDeriv 3 F w‖ ≤ A)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖F z - (F 0 + deriv F 0 * z + iteratedDeriv 2 F 0 / 2 * z ^ 2)‖ ≤ A / 6 * ‖z‖ ^ 3 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.closedBall (0 : ℂ) r := by
    rintro s ⟨hs0, hs1⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans hz
  have hd_path : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z s := fun s ↦ by
    simpa using ((hasDerivAt_id (s : ℂ)).mul_const z).comp_ofReal
  have hd0_at : ∀ w ∈ Metric.closedBall (0 : ℂ) r, HasDerivAt F (deriv F w) w :=
    fun w hw ↦ (hF w hw).differentiableAt.hasDerivAt
  have hd1_at : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
      HasDerivAt (deriv F) (iteratedDeriv 2 F w) w := fun w hw ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hF.deriv w hw).differentiableAt.hasDerivAt
  have hd2_at : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
      HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 3 F w) w := fun w hw ↦ by
    have hdiff : DifferentiableAt ℂ (iteratedDeriv 2 F) w := by
      rw [iteratedDeriv_eq_iterate]; exact (hF.iterated_deriv 2 w hw).differentiableAt
    convert hdiff.hasDerivAt using 2; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  set C := A * ‖z‖ ^ 3
  let h₂ : ℝ → ℂ := fun s ↦ z ^ 2 * (iteratedDeriv 2 F ((s : ℂ) * z) - iteratedDeriv 2 F 0)
  have hh₂_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h₂ s‖ ≤ C * s ^ 1 / 1! :=
    norm_le_of_deriv_le_pow h₂ (fun s ↦ z ^ 3 * iteratedDeriv 3 F ((s : ℂ) * z)) 0 (by simp [h₂])
      (fun s hs ↦ (((hd2_at _ (hmem s hs)).comp s (hd_path s)).sub_const _).const_mul (z ^ 2)
        |>.congr_deriv (by ring))
      fun s hs ↦ by
        rw [norm_mul, norm_pow]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
          div_one]
        exact (mul_le_mul_of_nonneg_left (hF3 _ (hmem s (Set.Ico_subset_Icc_self hs)))
          (by positivity)).trans_eq (mul_comm _ _)
  let h₁ : ℝ → ℂ := fun s ↦
    z * (deriv F ((s : ℂ) * z) - deriv F 0 - iteratedDeriv 2 F 0 * ((s : ℂ) * z))
  have hh₁_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h₁ s‖ ≤ C * s ^ 2 / 2! :=
    norm_le_of_deriv_le_pow h₁ h₂ 1 (by simp [h₁])
      (fun s hs ↦ ((((hd1_at _ (hmem s hs)).comp s (hd_path s)).sub_const _).sub
        ((hd_path s).const_mul _)).const_mul z |>.congr_deriv (by simp only [h₂]; ring))
      (fun s hs ↦ hh₂_bound s (Set.Ico_subset_Icc_self hs))
  let h₀ : ℝ → ℂ := fun s ↦ F ((s : ℂ) * z) -
    (F 0 + deriv F 0 * ((s : ℂ) * z) + iteratedDeriv 2 F 0 / 2 * ((s : ℂ) * z) ^ 2)
  have hh₀_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h₀ s‖ ≤ C * s ^ 3 / 3! :=
    norm_le_of_deriv_le_pow h₀ h₁ 2 (by simp [h₀])
      (fun s hs ↦ (((hd0_at _ (hmem s hs)).comp s (hd_path s)).sub
        ((((hd_path s).const_mul _).const_add _).add (((hd_path s).pow 2).const_mul _))).congr_deriv
        (by simp only [h₁]; ring))
      (fun s hs ↦ hh₁_bound s (Set.Ico_subset_Icc_self hs))
  have h1 := hh₀_bound 1 ⟨zero_le_one, le_rfl⟩
  norm_num [h₀, C, Nat.factorial] at h1; linarith

private lemma norm_one_sub_half_sq_le {z : ℂ} (ht : |z.re| ≤ 1 / 4) (hy : |z.im| ≤ |z.re| / 2) :
    ‖(1 : ℂ) - z ^ 2 / 2‖ ≤ 1 - z.re ^ 2 / 3 := by
  set t := z.re; set y := z.im
  have hy_sq : y ^ 2 ≤ t ^ 2 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs, div_pow, sq_abs] at h1; linarith
  have ht_sq : t ^ 2 ≤ 1 / 16 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h1; linarith
  have hre : ((1 : ℂ) - z ^ 2 / 2).re = 1 - (t ^ 2 - y ^ 2) / 2 := by
    rw [sq]; simp [Complex.mul_re, t, y]; ring
  have him : ((1 : ℂ) - z ^ 2 / 2).im = -(t * y) := by rw [sq]; simp [Complex.mul_im, t, y]; ring
  have hsq_le : ‖(1 : ℂ) - z ^ 2 / 2‖ ^ 2 ≤ (1 - t ^ 2 / 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have halg : (1 - (t ^ 2 - y ^ 2) / 2) * (1 - (t ^ 2 - y ^ 2) / 2) + -(t * y) * -(t * y) =
        1 - (t ^ 2 - y ^ 2) + (t ^ 2 + y ^ 2) ^ 2 / 4 := by ring
    rw [halg]
    have hsum_sq : (t ^ 2 + y ^ 2) ^ 2 ≤ 25 / 16 * t ^ 4 := by
      have h2 := pow_le_pow_left₀ (by positivity) (show t ^ 2 + y ^ 2 ≤ 5 / 4 * t ^ 2 by linarith) 2
      linarith
    nlinarith [sq_nonneg t]
  nlinarith [norm_nonneg ((1 : ℂ) - z ^ 2 / 2)]

section SectorTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Quadratic modulus bound for `complexCharFun` in the sector $|\mathrm{Re}(z)| \le \alpha^3 / 8$,
$|\mathrm{Im}(z)| \le |\mathrm{Re}(z)| / 2$: under $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$,
and $\int \exp(\alpha |X|)\, d\mu \le 2$, $\|f(z)\| \le 1 - \mathrm{Re}(z)^2 / 5$. -/
theorem norm_complexCharFun_le_one_sub_re_sq_div_five
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hre : |z.re| ≤ α ^ 3 / 8)
    (him : |z.im| ≤ |z.re| / 2) :
    ‖complexCharFun X μ z‖ ≤ 1 - z.re ^ 2 / 5 := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα2 : α ^ 2 ≤ α := by nlinarith
  have hα3_le : α ^ 3 ≤ α := by nlinarith
  have h0_int := zero_mem_interior_integrableExpSet_of_integrable_exp_abs hX hα hint
  have hnorm_le_re : ‖z‖ ≤ (9 / 8 : ℝ) * |z.re| := by
    have hy_sq : z.im ^ 2 ≤ z.re ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) him 2
      rw [sq_abs, div_pow, sq_abs] at h1; linarith
    have hsq_z : ‖z‖ ^ 2 ≤ ((9 / 8 : ℝ) * |z.re|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]; nlinarith [sq_nonneg z.re]
    nlinarith [norm_nonneg z, abs_nonneg z.re]
  set r : ℝ := 9 / 64 * α ^ 3; set c : ℝ := 55 / 64
  have hz_r : z ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm_le_re.trans ((mul_le_mul_of_nonneg_left hre (by positivity)).trans_eq (by ring))
  have hr_sub : ∀ w ∈ Metric.closedBall (0 : ℂ) r, |w.im| < α := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    simp only [r] at hw; nlinarith [Complex.abs_im_le_norm w]
  set A : ℝ := 54 / (c * α * Real.exp 1) ^ 3
  have hF3 : ∀ w ∈ Metric.closedBall (0 : ℂ) r,
      ‖iteratedDeriv 3 (complexCharFun X μ) w‖ ≤ A := fun w hw ↦ by
    have hw_im : -w.im ∈ interior (integrableExpSet X μ) :=
      Ioo_neg_subset_interior_integrableExpSet hX hint
        (abs_lt.mp (by rw [abs_neg]; exact hr_sub w hw))
    have hre_Iw : (Complex.I * w).re ∈ interior (integrableExpSet X μ) := by
      simpa [Complex.mul_re] using hw_im
    rw [iteratedDeriv_complexCharFun hw_im 3, ← iteratedDeriv_complexMGF hre_Iw 3,
      norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hre_bound : |(Complex.I * w).re| ≤ (1 - c) * α := by
      have : |(Complex.I * w).re| = |w.im| := by simp
      rw [this]; have := (Complex.abs_im_le_norm w).trans hw
      simp only [r, c] at this ⊢; nlinarith
    exact (norm_iteratedDeriv_complexMGF_le hX hα hint hbound
      (by norm_num [c]) 3 hre_bound).trans_eq (by simp only [A]; ring)
  have hdf0 : deriv (complexCharFun X μ) 0 = 0 := by
    rw [deriv_complexCharFun (by simpa using h0_int)]
    simp [integral_complex_ofReal, hmean]
  have hd2f0 : iteratedDeriv 2 (complexCharFun X μ) 0 = -1 := by
    rw [iteratedDeriv_complexCharFun (by simpa using h0_int) 2]
    simp only [Complex.I_sq, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    simp_rw [← Complex.ofReal_pow]; rw [integral_complex_ofReal, hsq, Complex.ofReal_one, mul_one]
  have htay := norm_sub_quadratic_taylor_le
    ((analyticOnNhd_complexCharFun_of_integrable_exp_abs hX hint).mono hr_sub) hF3 hz_r
  rw [complexCharFun_zero, hdf0, hd2f0] at htay
  have htay' : ‖complexCharFun X μ z - (1 - z ^ 2 / 2)‖ ≤ A / 6 * ‖z‖ ^ 3 := by
    convert htay using 2; ring
  have htri : ‖complexCharFun X μ z‖ ≤ ‖(1 : ℂ) - z ^ 2 / 2‖ + A / 6 * ‖z‖ ^ 3 := by
    have h1 := norm_add_le ((1 : ℂ) - z ^ 2 / 2) (complexCharFun X μ z - (1 - z ^ 2 / 2))
    rw [add_sub_cancel] at h1; linarith
  have hquad := norm_one_sub_half_sq_le (by linarith : |z.re| ≤ 1 / 4) him
  have he := one_sixty_three_div_sixty_le_exp_one
  have hce : (1793 / 768 : ℝ) ≤ c * Real.exp 1 := by simp only [c]; linarith
  have hA_le : A / 6 ≤ (9 / (1793 / 768 : ℝ) ^ 3) / α ^ 3 :=
    (by simp only [A]; ring : A / 6 = 9 / (c * α * Real.exp 1) ^ 3).trans_le
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_right hce hα.le).trans_eq (by ring)) 3)).trans_eq
        (by rw [mul_pow, div_mul_eq_div_div]))
  have hnorm3_le : ‖z‖ ^ 3 ≤ (729 / 4096 : ℝ) * α ^ 3 * z.re ^ 2 := by
    calc ‖z‖ ^ 3 ≤ ((9 / 8 : ℝ) * |z.re|) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hnorm_le_re 3
      _ = (729 / 512 : ℝ) * |z.re| * z.re ^ 2 := by rw [← sq_abs]; ring
      _ ≤ (729 / 512 : ℝ) * (α ^ 3 / 8) * z.re ^ 2 := by gcongr
      _ = (729 / 4096 : ℝ) * α ^ 3 * z.re ^ 2 := by ring
  have hcub_le : A / 6 * ‖z‖ ^ 3 ≤ (2 / 15 : ℝ) * z.re ^ 2 := by
    calc A / 6 * ‖z‖ ^ 3
        ≤ ((9 / (1793 / 768 : ℝ) ^ 3) / α ^ 3) * ((729 / 4096 : ℝ) * α ^ 3 * z.re ^ 2) :=
        mul_le_mul hA_le hnorm3_le (by positivity) (by positivity)
      _ = ((9 / (1793 / 768 : ℝ) ^ 3) * (729 / 4096 : ℝ)) * z.re ^ 2 := by field_simp [hα.ne']
      _ ≤ (2 / 15 : ℝ) * z.re ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

/-- **Sub-Gaussian sector modulus bound for `complexCharFun`** (`z : ℂ` form): on a probability
space with $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$
($\alpha > 0$), every $z \in \mathbb{C}$ satisfying $|\mathrm{Re}(z)| \le \alpha^3 / 8$ and
$|\mathrm{Im}(z)| \le |\mathrm{Re}(z)| / 2$ obeys $\|f(z)\| \le \exp(-\mathrm{Re}(z)^2 / 5)$. -/
theorem norm_complexCharFun_le_exp_neg_re_sq_div_five
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {z : ℂ} (hre : |z.re| ≤ α ^ 3 / 8)
    (him : |z.im| ≤ |z.re| / 2) :
    ‖complexCharFun X μ z‖ ≤ Real.exp (-z.re ^ 2 / 5) := by
  linarith [norm_complexCharFun_le_one_sub_re_sq_div_five hX hα hint hbound hmean hsq hre him,
    Real.add_one_le_exp (-z.re ^ 2 / 5)]

/-- **Sub-Gaussian sector modulus bound for `complexCharFun`** (`t + i y` form): on a probability
space with $\int X\, d\mu = 0$, $\int X^2\, d\mu = 1$, and $\int \exp(\alpha |X|)\, d\mu \le 2$
($\alpha > 0$), for all $t, y \in \mathbb{R}$ with $|t| \le \alpha^3 / 8$ and $|y| \le |t| / 2$,
$\|f(t + i y)\| \le \exp(-t^2 / 5)$. -/
theorem norm_complexCharFun_le_exp_neg_sq_div_five
    (hX : AEMeasurable X μ) (hα : 0 < α) (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {t y : ℝ} (ht : |t| ≤ α ^ 3 / 8) (hy : |y| ≤ |t| / 2) :
    ‖complexCharFun X μ ((t : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.exp (-t ^ 2 / 5) := by
  simpa using norm_complexCharFun_le_exp_neg_re_sq_div_five hX hα hint hbound hmean hsq
    (z := (t : ℂ) + Complex.I * (y : ℂ)) (by simpa using ht) (by simpa using hy)

end SectorTheorems

end SectorBound

/-! ### Standard Gaussian non-vacuity witness -/

section GaussianWitness

/-- Concrete inhabitation witness on the standard Gaussian measure `gaussianReal 0 1` confirming
that all standing exponential-moment and normalization hypotheses are jointly satisfied on a
continuous law with bounded smooth density. -/
theorem exists_pos_exp_abs_le_two_gaussianReal_std :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      AEMeasurable (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      Integrable (fun x : ℝ ↦ Real.exp (α * |x|)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp (α * |x|) ∂(gaussianReal 0 1) ≤ 2 ∧
      ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 ∧
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (integrable_exp_mul_gaussianReal 1)
      (integrable_exp_mul_gaussianReal (-1))
  obtain ⟨hα, hintα, hboundα⟩ := exp_abs_rescaled_le_two aemeasurable_id zero_lt_one hint1
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    simp [integrableExpSet_id_gaussianReal]
  have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_of_mem_interior_integrableExpSet h0 2)] at hvar
    simp only [id_eq, Pi.pow_apply, hmean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, NNReal.coe_one] at hvar
    exact hvar
  exact ⟨_, hα, lt_one_of_exp_abs_le_two aemeasurable_id hα hintα hboundα hsq,
    aemeasurable_id, hintα, hboundα, hmean, hsq⟩

end GaussianWitness

end Papers.arxiv_2208_09534
