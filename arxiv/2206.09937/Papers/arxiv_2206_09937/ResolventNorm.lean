module

/- Source paper attribution (adapted work):
Author: Thomas Ransford.
Title: "The norm of the resolvent of the Volterra operator",
arXiv:2206.09937 (v2, 25 July 2022), https://arxiv.org/abs/2206.09937
Copyright (c) 2022 Thomas Ransford. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the
source preprint; Thomas Ransford does not endorse this adaptation (no endorsement). -/

public import PaperLib.Analysis.IntegralEquation.ClassicalVolterra
public import Papers.arxiv_2206_09937.TranscendentalRoots

import Papers.arxiv_2206_09937.BoundaryValueODE
import Papers.arxiv_2206_09937.CompactSpectralNorm

/-!
# Exact Norm of the Resolvent of the Classical Volterra Operator

Let $V \colon L^2([0, 1]; \mathbb{C}) \to L^2([0, 1]; \mathbb{C})$ denote the classical Volterra
operator $(Vf)(x) = \int_0^x f(t)\,dt$ (`MeasureTheory.volterraL2CLM ℂ`), whose operator norm is
$\|V\| = 2 / \pi$ (`MeasureTheory.norm_volterraL2CLM`). Combining the compact self-adjoint spectral
reduction of $(V - \mu I)^* (V - \mu I)$ (`Papers.arxiv_2206_09937.CompactSpectralNorm`), the
second-order boundary-value ODE characterization of subthreshold singular values
(`Papers.arxiv_2206_09937.BoundaryValueODE`), and the analysis of the resulting hyperbolic and
trigonometric characteristic root equations (`Papers.arxiv_2206_09937.TranscendentalRoots`), this
module establishes the exact formula for $\|(V - \mu I)^{-1}\|$ across $\mathbb{C} \setminus \{0\}$
together with its consequences along the real and imaginary axes:

1. **Four-regime resolvent norm formula**: for
   $\mu = \alpha + i\beta \in \mathbb{C} \setminus \{0\}$,
   - if $\beta^2 < \alpha$, then $\|(V - \mu I)^{-1}\| = 1 / \sqrt{\alpha^2 - \gamma^2}$, where
     $\gamma \in (0, \alpha)$ is the unique root of
     $\coth(\gamma / (\beta^2 + \gamma^2)) = \alpha / \gamma$;
   - if $\alpha = \beta^2$, then $\|(V - \mu I)^{-1}\| = 1 / \alpha$;
   - if $\alpha < \beta^2$ and $\beta \ne 0$, then
     $\|(V - \mu I)^{-1}\| = 1 / \sqrt{\alpha^2 + \gamma^2}$, where $\gamma > 0$ is the unique root
     with $\gamma / (\beta^2 - \gamma^2) \in (0, \pi)$ of
     $\cot(\gamma / (\beta^2 - \gamma^2)) = \alpha / \gamma$;
   - if $\alpha < 0$ and $\beta = 0$, then $\|(V - \mu I)^{-1}\| = 1 / |\alpha|$.
2. **Contractive characterization of $(I - \nu V)^{-1}$**: $\|(I - \nu V)^{-1}\| \ge 1$ for every
   $\nu \in \mathbb{C}$, with equality $\|(I - \nu V)^{-1}\| = 1$ if and only if
   $\nu \in (-\infty, 0]$.
3. **Imaginary-axis closed form and Pedersen consequence**: for $\beta \ne 0$,
   $\|(V - i\beta I)^{-1}\| = (1 + \sqrt{1 + \beta^2 \pi^2}) / (\pi \beta^2)$; equivalently, for
   every $\tau \in \mathbb{R}$,
   $$\|(I - i\tau V)^{-1}\| = \|I + i\tau V\|
     = \frac{|\tau|}{\pi} + \sqrt{1 + \frac{\tau^2}{\pi^2}}.$$
4. **Positive real-axis singular explosion**: for $\alpha > 0$,
   $\|(V - \alpha I)^{-1}\| = \cosh(1 / \gamma) / \alpha$, and as $\alpha \to 0^+$,
   $$\|(V - \alpha I)^{-1}\| = \frac{e^{1/\alpha}}{2\alpha}
     + O\Bigl(\frac{e^{-1/\alpha}}{\alpha^2}\Bigr).$$
5. **Concrete evaluations across all four domain regions**: explicit evaluations and bounds at
   $\mu = 2 + i$, $\mu = 1 + i$, $\mu = i$, and $\mu = -1$.

## Main declarations

* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_case_i`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re`: hyperbolic regime
  ($\mathrm{Im}(\mu)^2 < \mathrm{Re}(\mu)$).
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_re_eq_im_sq`: parabolic boundary curve
  ($\mathrm{Re}(\mu) = \mathrm{Im}(\mu)^2$, $\mu \ne 0$).
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_case_iii`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq`: trigonometric regime
  ($\mathrm{Re}(\mu) < \mathrm{Im}(\mu)^2$, $\mathrm{Im}(\mu) \ne 0$).
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_of_neg`: negative real ray
  ($\mathrm{Re}(\mu) < 0$, $\mathrm{Im}(\mu) = 0$).
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_main`,
  `Papers.arxiv_2206_09937.volterraResolventNorm`,
  `Papers.arxiv_2206_09937.volterraResolventNorm_def`,
  `Papers.arxiv_2206_09937.volterraResolventNorm_zero`,
  `Papers.arxiv_2206_09937.volterraResolventNorm_conj`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_volterraResolventNorm`: unified
  four-part main theorem and totalized resolvent norm function on $\mathbb{C}$.
* `Papers.arxiv_2206_09937.norm_one_sub_real_smul_volterraL2CLM_inv_of_nonpos`,
  `Papers.arxiv_2206_09937.one_lt_norm_one_sub_smul_volterraL2CLM_inv`,
  `Papers.arxiv_2206_09937.norm_one_sub_smul_volterraL2CLM_inv_eq_one_iff`,
  `Papers.arxiv_2206_09937.one_le_norm_one_sub_smul_volterraL2CLM_inv`: unit-norm
  characterization of $(I - \nu V)^{-1}$ along $(-\infty, 0]$ and strict lower bound $> 1$ off
  $(-\infty, 0]$.
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_imag_inv`,
  `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv`,
  `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_of_nonneg`,
  `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_ne_of_neg`,
  `Papers.arxiv_2206_09937.norm_one_sub_imag_neg_pi_volterraL2CLM_inv_counterexample`,
  `Papers.arxiv_2206_09937.norm_one_add_imag_smul_volterraL2CLM`: imaginary-axis resolvent norm,
  all-real reformulation for $(I - i\tau V)^{-1}$, negative-$\tau$ sign check, and norm of
  $I + i\tau V$.
* `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_eq_cosh_div`,
  `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_explosion_isBigO`: positive real-axis
  $\cosh$ representation and exponential explosion asymptotic as $\alpha \to 0^+$.
* `Papers.arxiv_2206_09937.volterraResolvent_four_regions_nonvacuous`: concrete evaluations and
  strict bounds witnessing all four regions.

## Source correspondence

* `manuscript.tex` (`arXiv:2206.09937v2`):
  - Section 1, Halmos's norm formula: imported via
    `MeasureTheory.norm_volterraL2CLM` in
    `PaperLib.Analysis.IntegralEquation.ClassicalVolterra`.
  - Section 2, Theorem 2.1 (`\label{T:main}`, parts `\label{I:i}`–
    `\label{I:iv}`) and Section 4:
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_case_i`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_re_eq_im_sq`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_case_iii`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_of_neg`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_main`,
    `Papers.arxiv_2206_09937.volterraResolventNorm`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_eq_volterraResolventNorm`.
  - Section 2, Figure 1:
    `Papers.arxiv_2206_09937.volterraResolvent_four_regions_nonvacuous`.
  - Section 3, Remark (1), lines 184–192:
    `Papers.arxiv_2206_09937.volterraResolventNorm_conj` (together with
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_inv_conj` in
    `Papers.arxiv_2206_09937.CompactSpectralNorm`).
  - Section 3, Remark (2), lines 196–204:
    `Papers.arxiv_2206_09937.norm_one_sub_real_smul_volterraL2CLM_inv_of_nonpos`,
    `Papers.arxiv_2206_09937.one_lt_norm_one_sub_smul_volterraL2CLM_inv`,
    `Papers.arxiv_2206_09937.norm_one_sub_smul_volterraL2CLM_inv_eq_one_iff`,
    `Papers.arxiv_2206_09937.one_le_norm_one_sub_smul_volterraL2CLM_inv`.
  - Section 3, Remark (3) and Theorem 3.1, lines 210–239:
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_imag_inv`,
    `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv`,
    `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_of_nonneg`,
    `Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_ne_of_neg`,
    `Papers.arxiv_2206_09937.norm_one_sub_imag_neg_pi_volterraL2CLM_inv_counterexample`,
    `Papers.arxiv_2206_09937.norm_one_add_imag_smul_volterraL2CLM`.
  - Section 3, Remark (4) and Theorem 3.2, lines
    242–268: `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_eq_cosh_div`,
    `Papers.arxiv_2206_09937.norm_volterraL2CLM_sub_real_inv_explosion_isBigO`.

## Formalization Notes

* In Section 3, Remark (3), line 228, the displayed reformulation of Theorem 3.1
  for all $\tau \in \mathbb{R}$ writes
  $\|(I - i\tau V)^{-1}\| = \tau / \pi + \sqrt{1 + \tau^2/\pi^2}$.
  Because substituting $\beta = -1/\tau$ extracts $\sqrt{\tau^2} = |\tau|$, the formula valid for
  all $\tau \in \mathbb{R}$ requires $|\tau| / \pi + \sqrt{1 + \tau^2 / \pi^2}$ when $\tau < 0$
  (`Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv`); the literal expression
  without absolute value agrees for $\tau \ge 0$
  (`Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_of_nonneg`) and differs for
  every $\tau < 0$ (`Papers.arxiv_2206_09937.norm_one_sub_imag_smul_volterraL2CLM_inv_ne_of_neg`),
  as illustrated at $\tau = -\pi$ where $\|(I + i\pi V)^{-1}\| = 1 + \sqrt{2}$ whereas
  $(-\pi)/\pi + \sqrt{1 + (-\pi)^2/\pi^2} = -1 + \sqrt{2}$
  (`Papers.arxiv_2206_09937.norm_one_sub_imag_neg_pi_volterraL2CLM_inv_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09937

open Filter Set MeasureTheory
open scoped Ring Topology Asymptotics ComplexConjugate

/-! ### 1. Eigenvalue classification and the four-regime resolvent norm theorem -/

section MainTheorem

private def HasVolterraGramEig (μ : ℂ) (r : ℝ) : Prop :=
  ∃ f : Lp ℂ 2 unitIccMeasure, f ≠ 0 ∧
    ((volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
      (volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) f =
      (r : ℂ) • f

private lemma norm_sq_eq_re_sq_add_im_sq (μ : ℂ) : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma not_hasVolterraGramEig_of_lt_re_sq_of_re_le_im_sq {μ : ℂ} (hle : μ.re ≤ μ.im ^ 2)
    {r : ℝ} (hr : r ∈ Ioo 0 (‖μ‖ ^ 2)) (hr_lt : r < μ.re ^ 2) :
    ¬ HasVolterraGramEig μ r := by
  intro heig
  set δ : ℝ := ‖μ‖ ^ 2 - r
  have hδ : δ ∈ Ioo 0 (‖μ‖ ^ 2) := ⟨sub_pos.2 hr.2, sub_lt_self _ hr.1⟩
  have hδ_sub : δ - μ.im ^ 2 = μ.re ^ 2 - r := by
    dsimp only [δ]
    rw [norm_sq_eq_re_sq_add_im_sq]
    ring
  have hcase : μ.im ^ 2 < δ := by linarith
  have heig' : HasVolterraGramEig μ (‖μ‖ ^ 2 - δ) := by
    dsimp only [δ]
    rwa [sub_sub_cancel]
  have hcoth := (exists_eigenvector_sub_iff_coth_of_im_sq_lt hδ hcase).1 heig'
  set γ : ℝ := √(δ - μ.im ^ 2)
  have hγ_pos : 0 < γ := Real.sqrt_pos.2 (sub_pos.2 hcase)
  have hδ_eq : δ = μ.im ^ 2 + γ ^ 2 := by
    dsimp only [γ]
    rw [Real.sq_sqrt (sub_nonneg.2 hcase.le)]
    ring
  rw [hδ_eq] at hcoth
  exact not_exists_pos_coth_eq_div_of_le_sq hle ⟨γ, hγ_pos, hcoth⟩

private lemma eq_hyperbolic_lam_of_hasVolterraGramEig_of_lt_re_sq {μ : ℂ}
    {r : ℝ} (hr : r ∈ Ioo 0 (‖μ‖ ^ 2)) (hr_lt : r < μ.re ^ 2) (heig : HasVolterraGramEig μ r) :
    r = μ.re ^ 2 - (volterraHyperbolicRoot μ.re μ.im) ^ 2 := by
  set δ : ℝ := ‖μ‖ ^ 2 - r
  have hδ : δ ∈ Ioo 0 (‖μ‖ ^ 2) := ⟨sub_pos.2 hr.2, sub_lt_self _ hr.1⟩
  have hδ_sub : δ - μ.im ^ 2 = μ.re ^ 2 - r := by
    dsimp only [δ]
    rw [norm_sq_eq_re_sq_add_im_sq]
    ring
  have hcase : μ.im ^ 2 < δ := by linarith
  have heig' : HasVolterraGramEig μ (‖μ‖ ^ 2 - δ) := by
    dsimp only [δ]
    rwa [sub_sub_cancel]
  have hcoth := (exists_eigenvector_sub_iff_coth_of_im_sq_lt hδ hcase).1 heig'
  set γ : ℝ := √(δ - μ.im ^ 2)
  have hγ_pos : 0 < γ := Real.sqrt_pos.2 (sub_pos.2 hcase)
  have hδ_eq : δ = μ.im ^ 2 + γ ^ 2 := by
    dsimp only [γ]
    rw [Real.sq_sqrt (sub_nonneg.2 hcase.le)]
    ring
  rw [hδ_eq] at hcoth
  have hγ_root : γ = volterraHyperbolicRoot μ.re μ.im :=
    eq_volterraHyperbolicRoot_of_coth_eq hγ_pos hcoth
  have hγ_sq : γ ^ 2 = μ.re ^ 2 - r := by
    dsimp only [γ]
    rw [Real.sq_sqrt (sub_nonneg.2 hcase.le), hδ_sub]
  linarith [hγ_sq, congrArg (· ^ 2) hγ_root]

/-- In the hyperbolic regime $\mathrm{Im}(\mu)^2 < \mathrm{Re}(\mu)$, the operator norm of
$(V - \mu I)^{-1}$ on $L^2([0, 1]; \mathbb{C})$ equals
$1 / \sqrt{\mathrm{Re}(\mu)^2 - (\mathrm{volterraHyperbolicRoot}(\mathrm{Re}(\mu),
\mathrm{Im}(\mu)))^2}$. -/
theorem norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re {μ : ℂ} (h : μ.im ^ 2 < μ.re) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      1 / √(μ.re ^ 2 - (volterraHyperbolicRoot μ.re μ.im) ^ 2) := by
  have hre_pos : 0 < μ.re := lt_of_le_of_lt (sq_nonneg _) h
  have hμ : μ ≠ 0 := fun h0 ↦ by simp [h0] at hre_pos
  set γ₀ : ℝ := volterraHyperbolicRoot μ.re μ.im
  have hγ₀_mem : γ₀ ∈ Ioo 0 μ.re := volterraHyperbolicRoot_mem_Ioo h
  have hγ₀_sq_lt : γ₀ ^ 2 < μ.re ^ 2 := pow_lt_pow_left₀ hγ₀_mem.2 hγ₀_mem.1.le two_ne_zero
  set lam : ℝ := μ.re ^ 2 - γ₀ ^ 2
  have hlam_pos : 0 < lam := sub_pos.2 hγ₀_sq_lt
  have hlam_lt : lam < ‖μ‖ ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]
    dsimp only [lam]
    linarith [sq_pos_of_pos hγ₀_mem.1, sq_nonneg μ.im]
  set δ₀ : ℝ := ‖μ‖ ^ 2 - lam
  have hδ₀ : δ₀ ∈ Ioo 0 (‖μ‖ ^ 2) := ⟨sub_pos.2 hlam_lt, sub_lt_self _ hlam_pos⟩
  have hδ₀_eq : δ₀ = μ.im ^ 2 + γ₀ ^ 2 := by
    dsimp only [δ₀, lam]
    rw [norm_sq_eq_re_sq_add_im_sq]
    ring
  have hcase₀ : μ.im ^ 2 < δ₀ := by linarith [sq_pos_of_pos hγ₀_mem.1]
  have hsqrt₀ : √(δ₀ - μ.im ^ 2) = γ₀ := by
    rw [show δ₀ - μ.im ^ 2 = γ₀ ^ 2 by linarith, Real.sqrt_sq hγ₀_mem.1.le]
  have heig₀ : HasVolterraGramEig μ lam := by
    have hcoth : Real.coth (√(δ₀ - μ.im ^ 2) / δ₀) = μ.re / √(δ₀ - μ.im ^ 2) := by
      rw [hsqrt₀, hδ₀_eq]
      exact coth_volterraHyperbolicRoot h
    have heig' := (exists_eigenvector_sub_iff_coth_of_im_sq_lt hδ₀ hcase₀).2 hcoth
    dsimp only [δ₀] at heig'
    rwa [sub_sub_cancel] at heig'
  refine norm_volterraL2CLM_sub_inv_of_min_eigenvalue hμ hlam_pos hlam_lt heig₀ fun r hr heig ↦ ?_
  rcases lt_or_ge r (μ.re ^ 2) with hr_lt | hr_ge
  · exact (eq_hyperbolic_lam_of_hasVolterraGramEig_of_lt_re_sq hr hr_lt heig).ge
  · dsimp only [lam]
    linarith [sq_pos_of_pos hγ₀_mem.1]

/-- For $\mu \in \mathbb{C}$ satisfying $\mathrm{Im}(\mu)^2 < \mathrm{Re}(\mu)$, the hyperbolic
characteristic equation
$\coth(\gamma / (\mathrm{Im}(\mu)^2 + \gamma^2)) = \mathrm{Re}(\mu) / \gamma$ has a unique solution
$\gamma \in (0, \mathrm{Re}(\mu))$, and
$\|(V - \mu I)^{-1}\| = 1 / \sqrt{\mathrm{Re}(\mu)^2 - \gamma^2}$. -/
theorem norm_volterraL2CLM_sub_inv_case_i {μ : ℂ} (h : μ.im ^ 2 < μ.re) :
    (∃! γ : ℝ, γ ∈ Set.Ioo 0 μ.re ∧ Real.coth (γ / (μ.im ^ 2 + γ ^ 2)) = μ.re / γ) ∧
      ∀ γ ∈ Set.Ioo 0 μ.re, Real.coth (γ / (μ.im ^ 2 + γ ^ 2)) = μ.re / γ →
        ‖(volterraL2CLM ℂ -
            μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
          1 / √(μ.re ^ 2 - γ ^ 2) := by
  refine ⟨existsUnique_volterraHyperbolicRoot h, fun γ hγ hcoth ↦ ?_⟩
  rw [norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re h,
    eq_volterraHyperbolicRoot_of_coth_eq hγ.1 hcoth]

/-- On the nonzero parabolic curve $\mathrm{Re}(\mu) = \mathrm{Im}(\mu)^2$ with $\mu \ne 0$, the
operator norm of $(V - \mu I)^{-1}$ on $L^2([0, 1]; \mathbb{C})$ equals $1 / \mathrm{Re}(\mu)$. -/
theorem norm_volterraL2CLM_sub_inv_of_re_eq_im_sq {μ : ℂ} (hμ : μ ≠ 0) (h : μ.re = μ.im ^ 2) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / μ.re := by
  have him : μ.im ≠ 0 := by
    intro him0
    apply hμ
    apply Complex.ext
    · simp [h, him0]
    · simp [him0]
  have hre_pos : 0 < μ.re := h ▸ sq_pos_of_ne_zero him
  set lam : ℝ := μ.re ^ 2
  have hlam_pos : 0 < lam := sq_pos_of_pos hre_pos
  have hlam_lt : lam < ‖μ‖ ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]
    dsimp only [lam]
    linarith [sq_pos_of_ne_zero him]
  set δ₀ : ℝ := ‖μ‖ ^ 2 - lam
  have hδ₀ : δ₀ ∈ Ioo 0 (‖μ‖ ^ 2) := ⟨sub_pos.2 hlam_lt, sub_lt_self _ hlam_pos⟩
  have hδ₀_im : δ₀ = μ.im ^ 2 := by
    dsimp only [δ₀, lam]
    rw [norm_sq_eq_re_sq_add_im_sq]
    ring
  have heig₀ : HasVolterraGramEig μ lam := by
    have heig' := (exists_eigenvector_sub_iff_eq_re_of_eq_im_sq hδ₀ hδ₀_im).2 (hδ₀_im.trans h.symm)
    dsimp only [δ₀] at heig'
    rwa [sub_sub_cancel] at heig'
  have hnorm := norm_volterraL2CLM_sub_inv_of_min_eigenvalue hμ hlam_pos hlam_lt heig₀
    fun r hr heig ↦ by
      by_contra! hlt
      exact not_hasVolterraGramEig_of_lt_re_sq_of_re_le_im_sq h.le hr hlt heig
  dsimp only [lam] at hnorm
  rwa [Real.sqrt_sq hre_pos.le] at hnorm

/-- In the trigonometric regime $\mathrm{Re}(\mu) < \mathrm{Im}(\mu)^2$ with
$\mathrm{Im}(\mu) \ne 0$, the operator norm of $(V - \mu I)^{-1}$ on $L^2([0, 1]; \mathbb{C})$
equals $1 / \sqrt{\mathrm{Re}(\mu)^2 + (\mathrm{volterraTrigRoot}(\mathrm{Re}(\mu),
\mathrm{Im}(\mu)))^2}$. -/
theorem norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq {μ : ℂ} (hre : μ.re < μ.im ^ 2)
    (him : μ.im ≠ 0) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      1 / √(μ.re ^ 2 + (volterraTrigRoot μ.re μ.im) ^ 2) := by
  have hμ : μ ≠ 0 := fun h0 ↦ him (by simp [h0])
  set γ₀ : ℝ := volterraTrigRoot μ.re μ.im
  have hγ₀_pos : 0 < γ₀ := volterraTrigRoot_pos hre him
  have hγ₀_lt : γ₀ < |μ.im| := volterraTrigRoot_lt_abs hre him
  have hγ₀_sq_lt : γ₀ ^ 2 < μ.im ^ 2 := by
    have hsq := pow_lt_pow_left₀ hγ₀_lt hγ₀_pos.le two_ne_zero
    rwa [sq_abs] at hsq
  set lam : ℝ := μ.re ^ 2 + γ₀ ^ 2
  have hlam_pos : 0 < lam := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hγ₀_pos)
  have hlam_lt : lam < ‖μ‖ ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]
    dsimp only [lam]
    linarith
  set δ₀ : ℝ := ‖μ‖ ^ 2 - lam
  have hδ₀ : δ₀ ∈ Ioo 0 (‖μ‖ ^ 2) := ⟨sub_pos.2 hlam_lt, sub_lt_self _ hlam_pos⟩
  have hδ₀_eq : δ₀ = μ.im ^ 2 - γ₀ ^ 2 := by
    dsimp only [δ₀, lam]
    rw [norm_sq_eq_re_sq_add_im_sq]
    ring
  have hcase₀ : δ₀ < μ.im ^ 2 := by linarith [sq_pos_of_pos hγ₀_pos]
  have hsqrt₀ : √(μ.im ^ 2 - δ₀) = γ₀ := by
    rw [show μ.im ^ 2 - δ₀ = γ₀ ^ 2 by linarith, Real.sqrt_sq hγ₀_pos.le]
  have heig₀ : HasVolterraGramEig μ lam := by
    have htrig : Real.sin (√(μ.im ^ 2 - δ₀) / δ₀) ≠ 0 ∧
        Real.cot (√(μ.im ^ 2 - δ₀) / δ₀) = μ.re / √(μ.im ^ 2 - δ₀) := by
      rw [hsqrt₀, hδ₀_eq]
      exact ⟨sin_volterraTrigRoot_ne_zero hre him, cot_volterraTrigRoot hre him⟩
    have heig' := (exists_eigenvector_sub_iff_cot_of_lt_im_sq hδ₀ hcase₀).2 htrig
    dsimp only [δ₀] at heig'
    rwa [sub_sub_cancel] at heig'
  refine norm_volterraL2CLM_sub_inv_of_min_eigenvalue hμ hlam_pos hlam_lt heig₀ fun r hr heig ↦ ?_
  set δ : ℝ := ‖μ‖ ^ 2 - r
  have hδ : δ ∈ Ioo 0 (‖μ‖ ^ 2) := ⟨sub_pos.2 hr.2, sub_lt_self _ hr.1⟩
  have heig' : HasVolterraGramEig μ (‖μ‖ ^ 2 - δ) := by
    dsimp only [δ]
    rwa [sub_sub_cancel]
  rcases lt_trichotomy δ (μ.im ^ 2) with hlt | heq | hgt
  · obtain ⟨hsin, hcot⟩ := (exists_eigenvector_sub_iff_cot_of_lt_im_sq hδ hlt).1 heig'
    set γ : ℝ := √(μ.im ^ 2 - δ)
    have hγ_pos : 0 < γ := Real.sqrt_pos.2 (sub_pos.2 hlt)
    have hγ_sq : γ ^ 2 = μ.im ^ 2 - δ := Real.sq_sqrt (sub_nonneg.2 hlt.le)
    have hδ_eq : δ = μ.im ^ 2 - γ ^ 2 := by linarith
    have hγ_lt : γ < |μ.im| := by
      have hsq : γ ^ 2 < |μ.im| ^ 2 := by rw [sq_abs]; linarith [hδ.1]
      exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hsq
    rw [hδ_eq] at hsin hcot
    have hle_root : γ₀ ≤ γ :=
      volterraTrigRoot_le_of_cot_eq hre him hγ_pos hγ_lt hsin hcot
    have hle_sq : γ₀ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hγ₀_pos.le hle_root 2
    have hr_eq : r = μ.re ^ 2 + γ ^ 2 := by
      have hnorm_sq := norm_sq_eq_re_sq_add_im_sq μ
      dsimp only [δ] at hγ_sq
      linarith
    dsimp only [lam]
    linarith
  · have hδ_re := (exists_eigenvector_sub_iff_eq_re_of_eq_im_sq hδ heq).1 heig'
    linarith
  · have hr_lt : r < μ.re ^ 2 := by
      have hnorm_sq := norm_sq_eq_re_sq_add_im_sq μ
      dsimp only [δ] at hgt
      linarith
    exact (not_hasVolterraGramEig_of_lt_re_sq_of_re_le_im_sq hre.le hr hr_lt heig).elim

/-- For $\mu \in \mathbb{C}$ satisfying $\mathrm{Re}(\mu) < \mathrm{Im}(\mu)^2$ and
$\mathrm{Im}(\mu) \ne 0$, the trigonometric characteristic equation
$\cot(\gamma / (\mathrm{Im}(\mu)^2 - \gamma^2)) = \mathrm{Re}(\mu) / \gamma$ has a unique solution
$\gamma > 0$ with $\gamma / (\mathrm{Im}(\mu)^2 - \gamma^2) \in (0, \pi)$, and
$\|(V - \mu I)^{-1}\| = 1 / \sqrt{\mathrm{Re}(\mu)^2 + \gamma^2}$. -/
theorem norm_volterraL2CLM_sub_inv_case_iii {μ : ℂ} (hre : μ.re < μ.im ^ 2) (him : μ.im ≠ 0) :
    (∃! γ : ℝ, 0 < γ ∧ γ / (μ.im ^ 2 - γ ^ 2) ∈ Set.Ioo 0 Real.pi ∧
        Real.cot (γ / (μ.im ^ 2 - γ ^ 2)) = μ.re / γ) ∧
      ∀ γ : ℝ, 0 < γ → γ / (μ.im ^ 2 - γ ^ 2) ∈ Set.Ioo 0 Real.pi →
        Real.cot (γ / (μ.im ^ 2 - γ ^ 2)) = μ.re / γ →
          ‖(volterraL2CLM ℂ -
              μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
            1 / √(μ.re ^ 2 + γ ^ 2) := by
  refine ⟨existsUnique_volterraTrigRoot hre him, fun γ hγ hv hcot ↦ ?_⟩
  rw [norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq hre him,
    eq_volterraTrigRoot_of_cot_eq hγ hv hcot]

/-- Along the negative real ray $\mathrm{Re}(\mu) < 0$, $\mathrm{Im}(\mu) = 0$, the operator norm of
$(V - \mu I)^{-1}$ on $L^2([0, 1]; \mathbb{C})$ equals $1 / |\mathrm{Re}(\mu)|$. -/
theorem norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero {μ : ℂ} (hre : μ.re < 0) (him : μ.im = 0) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / |μ.re| := by
  have hμ : μ ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
  have hnorm_μ : ‖μ‖ = |μ.re| := by
    conv_lhs => rw [hμ_eq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm_μ]
  refine norm_volterraL2CLM_sub_inv_of_no_eigenvalue_lt hμ fun r hr heig ↦ ?_
  have hr_lt : r < μ.re ^ 2 := by
    have hnorm_sq := norm_sq_eq_re_sq_add_im_sq μ
    rw [him] at hnorm_sq
    linarith [hr.2]
  have hle : μ.re ≤ μ.im ^ 2 := by rw [him]; linarith
  exact not_hasVolterraGramEig_of_lt_re_sq_of_re_le_im_sq hle hr hr_lt heig

/-- For every negative real scalar $\alpha < 0$, the operator norm of $(V - \alpha I)^{-1}$ on
$L^2([0, 1]; \mathbb{C})$ equals $1 / |\alpha|$. -/
theorem norm_volterraL2CLM_sub_real_inv_of_neg {α : ℝ} (hα : α < 0) :
    ‖(volterraL2CLM ℂ -
        (α : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / |α| :=
  norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero (by simpa using hα) (by simp)

/-- Complete four-regime characterization of the operator norm $\|(V - \mu I)^{-1}\|$ on
$L^2([0, 1]; \mathbb{C})$ for every $\mu \in \mathbb{C} \setminus \{0\}$. -/
theorem norm_volterraL2CLM_sub_inv_main {μ : ℂ} (hμ : μ ≠ 0) :
    (μ.im ^ 2 < μ.re →
      (∃! γ : ℝ, γ ∈ Set.Ioo 0 μ.re ∧ Real.coth (γ / (μ.im ^ 2 + γ ^ 2)) = μ.re / γ) ∧
        ∀ γ ∈ Set.Ioo 0 μ.re, Real.coth (γ / (μ.im ^ 2 + γ ^ 2)) = μ.re / γ →
          ‖(volterraL2CLM ℂ -
              μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
            1 / √(μ.re ^ 2 - γ ^ 2)) ∧
    (μ.re = μ.im ^ 2 →
      ‖(volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / μ.re) ∧
    (μ.re < μ.im ^ 2 → μ.im ≠ 0 →
      (∃! γ : ℝ, 0 < γ ∧ γ / (μ.im ^ 2 - γ ^ 2) ∈ Set.Ioo 0 Real.pi ∧
          Real.cot (γ / (μ.im ^ 2 - γ ^ 2)) = μ.re / γ) ∧
        ∀ γ : ℝ, 0 < γ → γ / (μ.im ^ 2 - γ ^ 2) ∈ Set.Ioo 0 Real.pi →
          Real.cot (γ / (μ.im ^ 2 - γ ^ 2)) = μ.re / γ →
            ‖(volterraL2CLM ℂ -
                μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
              1 / √(μ.re ^ 2 + γ ^ 2)) ∧
    (μ.re < 0 → μ.im = 0 →
      ‖(volterraL2CLM ℂ -
          μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 / |μ.re|) :=
  ⟨fun h ↦ norm_volterraL2CLM_sub_inv_case_i h,
   fun h ↦ norm_volterraL2CLM_sub_inv_of_re_eq_im_sq hμ h,
   fun hre him ↦ norm_volterraL2CLM_sub_inv_case_iii hre him,
   fun hre him ↦ norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero hre him⟩

/-- Piecewise total formula for the operator norm $\|(V - \mu I)^{-1}\|$ on
$L^2([0, 1]; \mathbb{C})$, extended by $0$ at $\mu = 0$. -/
def volterraResolventNorm (μ : ℂ) : ℝ :=
  if μ = 0 then 0
  else if μ.im ^ 2 < μ.re then
    1 / √(μ.re ^ 2 - (volterraHyperbolicRoot μ.re μ.im) ^ 2)
  else if μ.re = μ.im ^ 2 then
    1 / μ.re
  else if μ.im ≠ 0 then
    1 / √(μ.re ^ 2 + (volterraTrigRoot μ.re μ.im) ^ 2)
  else
    1 / |μ.re|

/-- Definitional unfolding of `Papers.arxiv_2206_09937.volterraResolventNorm`. -/
theorem volterraResolventNorm_def (μ : ℂ) :
    volterraResolventNorm μ =
      if μ = 0 then 0
      else if μ.im ^ 2 < μ.re then
        1 / √(μ.re ^ 2 - (volterraHyperbolicRoot μ.re μ.im) ^ 2)
      else if μ.re = μ.im ^ 2 then
        1 / μ.re
      else if μ.im ≠ 0 then
        1 / √(μ.re ^ 2 + (volterraTrigRoot μ.re μ.im) ^ 2)
      else
        1 / |μ.re| := by
  rw [volterraResolventNorm]

@[simp, grind =]
theorem volterraResolventNorm_zero : volterraResolventNorm 0 = 0 := by
  rw [volterraResolventNorm_def]
  simp only [↓reduceIte]

/-- Complex-conjugation symmetry of `Papers.arxiv_2206_09937.volterraResolventNorm`:
$\mathrm{volterraResolventNorm}(\overline{\mu}) = \mathrm{volterraResolventNorm}(\mu)$ for every
$\mu \in \mathbb{C}$. -/
@[simp, grind =]
theorem volterraResolventNorm_conj (μ : ℂ) :
    volterraResolventNorm ((starRingEnd ℂ) μ) = volterraResolventNorm μ := by
  rw [volterraResolventNorm_def, volterraResolventNorm_def]
  simp only [map_eq_zero, Complex.conj_re, Complex.conj_im, neg_sq, neg_ne_zero,
    volterraHyperbolicRoot_neg_right, volterraTrigRoot_neg_right]

/-- `star`-form of `Papers.arxiv_2206_09937.volterraResolventNorm_conj`. -/
theorem volterraResolventNorm_star (μ : ℂ) :
    volterraResolventNorm (star μ) = volterraResolventNorm μ :=
  volterraResolventNorm_conj μ

/-- For every nonzero $\mu \in \mathbb{C} \setminus \{0\}$, the operator norm of $(V - \mu I)^{-1}$
equals `Papers.arxiv_2206_09937.volterraResolventNorm μ`. -/
theorem norm_volterraL2CLM_sub_inv_eq_volterraResolventNorm {μ : ℂ} (hμ : μ ≠ 0) :
    ‖(volterraL2CLM ℂ -
        μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      volterraResolventNorm μ := by
  rw [volterraResolventNorm_def]
  simp only [hμ, ↓reduceIte]
  split_ifs with h1 h2 h3
  · exact norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re h1
  · exact norm_volterraL2CLM_sub_inv_of_re_eq_im_sq hμ h2
  · have hlt : μ.re < μ.im ^ 2 := lt_of_le_of_ne (not_lt.1 h1) h2
    exact norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq hlt h3
  · push Not at h3
    have hlt : μ.re < μ.im ^ 2 := lt_of_le_of_ne (not_lt.1 h1) h2
    have hre_neg : μ.re < 0 := by simpa [h3] using hlt
    exact norm_volterraL2CLM_sub_inv_of_re_neg_of_im_zero hre_neg h3

end MainTheorem

/-! ### 2. Contractive characterization of $(I - \nu V)^{-1}$ -/

section SecondKindNorm

private lemma nontrivial_lp_unitIcc : Nontrivial (Lp ℂ 2 unitIccMeasure) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hzero : volterraL2CLM ℂ = 0 := ContinuousLinearMap.ext fun f ↦ Subsingleton.elim _ _
  have hnorm := norm_volterraL2CLM ℂ
  rw [hzero, norm_zero] at hnorm
  have hpos : (0 : ℝ) < 2 / Real.pi := by positivity
  linarith

private lemma inverse_smul_clm {c : ℂ} (hc : c ≠ 0)
    {A : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure} (hA : IsUnit A) :
    (c • A)⁻¹ʳ = c⁻¹ • A⁻¹ʳ := by
  let u : (Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)ˣ :=
    { val := c • A
      inv := c⁻¹ • A⁻¹ʳ
      val_inv := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Ring.mul_inverse_cancel A hA, one_smul]
      inv_val := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Ring.inverse_mul_cancel A hA, one_smul] }
  exact Ring.inverse_unit u

private lemma norm_one_sub_smul_volterraL2CLM_inv_eq_of_ne_zero {ν : ℂ} (hν : ν ≠ 0) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) - ν • volterraL2CLM ℂ)⁻¹ʳ‖ =
      ‖ν⁻¹‖ *
        ‖(volterraL2CLM ℂ -
          ν⁻¹ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ := by
  set I₁ : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  have hrel : I₁ - ν • volterraL2CLM ℂ = (-ν) • (volterraL2CLM ℂ - ν⁻¹ • I₁) := by
    rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hν, neg_smul, neg_smul, sub_neg_eq_add,
      one_smul, sub_eq_add_neg, add_comm]
  have hunit : IsUnit (volterraL2CLM ℂ - ν⁻¹ • I₁) :=
    isUnit_volterraL2CLM_sub_smul (inv_ne_zero hν)
  rw [hrel, inverse_smul_clm (neg_ne_zero.mpr hν) hunit, norm_smul, norm_inv, norm_neg, ← norm_inv]

/-- For every nonpositive real scalar $\nu \le 0$, the inverse $(I - \nu V)^{-1}$ on
$L^2([0, 1]; \mathbb{C})$ has operator norm $1$. -/
theorem norm_one_sub_real_smul_volterraL2CLM_inv_of_nonpos {ν : ℝ} (hν : ν ≤ 0) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (ν : ℂ) • volterraL2CLM ℂ)⁻¹ʳ‖ = 1 := by
  rcases eq_or_lt_of_le hν with rfl | hlt
  · have : Nontrivial (Lp ℂ 2 unitIccMeasure) := nontrivial_lp_unitIcc
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, Ring.inverse_one]
    exact ContinuousLinearMap.norm_id
  · have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlt.ne
    have hinv_neg : ν⁻¹ < 0 := inv_lt_zero.2 hlt
    rw [norm_one_sub_smul_volterraL2CLM_inv_eq_of_ne_zero hνC, ← Complex.ofReal_inv,
      norm_volterraL2CLM_sub_real_inv_of_neg hinv_neg, Complex.norm_real, Real.norm_eq_abs,
      mul_one_div_cancel (abs_ne_zero.2 hinv_neg.ne)]

/-- For every complex scalar $\nu \notin (-\infty, 0]$, the inverse $(I - \nu V)^{-1}$ on
$L^2([0, 1]; \mathbb{C})$ satisfies $1 < \|(I - \nu V)^{-1}\|$. -/
theorem one_lt_norm_one_sub_smul_volterraL2CLM_inv {ν : ℂ}
    (hν : ν ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) :
    1 < ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        ν • volterraL2CLM ℂ)⁻¹ʳ‖ := by
  have hν_ne : ν ≠ 0 := fun h0 ↦ hν ⟨0, le_rfl, h0.symm⟩
  set μ : ℂ := ν⁻¹
  have hμ_ne : μ ≠ 0 := inv_ne_zero hν_ne
  have hμ_norm_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ_ne
  rw [norm_one_sub_smul_volterraL2CLM_inv_eq_of_ne_zero hν_ne]
  change 1 < ‖μ‖ *
    ‖(volterraL2CLM ℂ - μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖
  have hnot_ray : ¬ (μ.re < 0 ∧ μ.im = 0) := by
    rintro ⟨hre, him⟩
    apply hν
    have hμ_eq : (μ.re : ℂ) = μ := Complex.ext rfl (by simp [him])
    refine ⟨(μ.re)⁻¹, (inv_lt_zero.2 hre).le, ?_⟩
    rw [Complex.ofReal_inv, hμ_eq, inv_inv]
  have hgt_of_sqrt : ∀ {lam : ℝ}, 0 < lam → lam < ‖μ‖ ^ 2 → 1 < ‖μ‖ * (1 / √lam) :=
    fun {lam} hpos hlt ↦ by
      have hsqrt_pos : 0 < √lam := Real.sqrt_pos.2 hpos
      have hsqrt_lt : √lam < ‖μ‖ := by
        have h1 := Real.sqrt_lt_sqrt hpos.le hlt
        rwa [Real.sqrt_sq hμ_norm_pos.le] at h1
      rw [mul_one_div, one_lt_div hsqrt_pos]
      exact hsqrt_lt
  rcases lt_trichotomy μ.re (μ.im ^ 2) with hlt | heq | hgt
  · by_cases him : μ.im = 0
    · exact (hnot_ray ⟨by simpa [him] using hlt, him⟩).elim
    · rw [norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq hlt him]
      set γ := volterraTrigRoot μ.re μ.im
      have hγ_pos : 0 < γ := volterraTrigRoot_pos hlt him
      have hγ_sq : γ ^ 2 < μ.im ^ 2 := by
        have hsq := pow_lt_pow_left₀ (volterraTrigRoot_lt_abs hlt him) hγ_pos.le two_ne_zero
        rwa [sq_abs] at hsq
      exact hgt_of_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hγ_pos))
        (by rw [norm_sq_eq_re_sq_add_im_sq]; linarith)
  · rw [norm_volterraL2CLM_sub_inv_of_re_eq_im_sq hμ_ne heq]
    have him : μ.im ≠ 0 := fun him0 ↦ hμ_ne (Complex.ext (by simp [heq, him0]) (by simp [him0]))
    have hre_pos : 0 < μ.re := heq ▸ sq_pos_of_ne_zero him
    rw [← Real.sqrt_sq hre_pos.le]
    exact hgt_of_sqrt (sq_pos_of_pos hre_pos)
      (by rw [norm_sq_eq_re_sq_add_im_sq]; linarith [sq_pos_of_ne_zero him])
  · rw [norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re hgt]
    set γ := volterraHyperbolicRoot μ.re μ.im
    have hγ_mem : γ ∈ Ioo 0 μ.re := volterraHyperbolicRoot_mem_Ioo hgt
    have hγ_sq : γ ^ 2 < μ.re ^ 2 := pow_lt_pow_left₀ hγ_mem.2 hγ_mem.1.le two_ne_zero
    exact hgt_of_sqrt (sub_pos.2 hγ_sq)
      (by rw [norm_sq_eq_re_sq_add_im_sq]; linarith [sq_pos_of_pos hγ_mem.1, sq_nonneg μ.im])

/-- For $\nu \in \mathbb{C}$, the operator norm $\|(I - \nu V)^{-1}\|$ on
$L^2([0, 1]; \mathbb{C})$ equals $1$ if and only if $\nu \in (-\infty, 0]$. -/
theorem norm_one_sub_smul_volterraL2CLM_inv_eq_one_iff (ν : ℂ) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        ν • volterraL2CLM ℂ)⁻¹ʳ‖ = 1 ↔
      ν ∈ Complex.ofReal '' Set.Iic (0 : ℝ) := by
  constructor
  · intro heq
    by_contra hnot
    exact (one_lt_norm_one_sub_smul_volterraL2CLM_inv hnot).ne' heq
  · rintro ⟨x, hx, rfl⟩
    exact norm_one_sub_real_smul_volterraL2CLM_inv_of_nonpos hx

/-- For every $\nu \in \mathbb{C}$, the inverse $(I - \nu V)^{-1}$ on $L^2([0, 1]; \mathbb{C})$
satisfies $1 \le \|(I - \nu V)^{-1}\|$. -/
theorem one_le_norm_one_sub_smul_volterraL2CLM_inv (ν : ℂ) :
    1 ≤ ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        ν • volterraL2CLM ℂ)⁻¹ʳ‖ := by
  by_cases h : ν ∈ Complex.ofReal '' Set.Iic (0 : ℝ)
  · exact ((norm_one_sub_smul_volterraL2CLM_inv_eq_one_iff ν).2 h).ge
  · exact (one_lt_norm_one_sub_smul_volterraL2CLM_inv h).le

end SecondKindNorm

/-! ### 3. Imaginary-axis closed form and Pedersen's unitary norm consequence -/

section ImaginaryAxis

/-- For every nonzero real scalar $\beta \ne 0$, the imaginary-axis resolvent norm on
$L^2([0, 1]; \mathbb{C})$ is given explicitly by
$\|(V - i\beta I)^{-1}\| = (1 + \sqrt{1 + \beta^2 \pi^2}) / (\pi \beta^2)$. -/
theorem norm_volterraL2CLM_sub_imag_inv {β : ℝ} (hβ : β ≠ 0) :
    ‖(volterraL2CLM ℂ -
        (Complex.I * (β : ℂ)) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      (1 + √(1 + β ^ 2 * Real.pi ^ 2)) / (Real.pi * β ^ 2) := by
  have hre : (Complex.I * (β : ℂ)).re < (Complex.I * (β : ℂ)).im ^ 2 := by
    simpa using sq_pos_of_ne_zero hβ
  have him : (Complex.I * (β : ℂ)).im ≠ 0 := by simpa using hβ
  rw [norm_volterraL2CLM_sub_inv_eq_of_re_lt_im_sq hre him]
  simpa using inv_sqrt_volterraTrigRoot_zero hβ

/-- For every real scalar $\tau \in \mathbb{R}$, the operator norm of $(I - i\tau V)^{-1}$ on
$L^2([0, 1]; \mathbb{C})$ equals $|\tau| / \pi + \sqrt{1 + \tau^2 / \pi^2}$. -/
theorem norm_one_sub_imag_smul_volterraL2CLM_inv (τ : ℝ) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ‖ =
      |τ| / Real.pi + √(1 + τ ^ 2 / Real.pi ^ 2) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · have h0 := norm_one_sub_real_smul_volterraL2CLM_inv_of_nonpos (le_rfl : (0 : ℝ) ≤ 0)
    simpa using h0
  · set ν : ℂ := Complex.I * (τ : ℂ)
    have hν : ν ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hτ)
    set β : ℝ := -τ⁻¹
    have hβ : β ≠ 0 := neg_ne_zero.2 (inv_ne_zero hτ)
    have hν_inv : ν⁻¹ = Complex.I * (β : ℂ) := by
      apply mul_left_cancel₀ hν
      rw [mul_inv_cancel₀ hν]
      dsimp only [ν, β]
      have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
      have hmul : (τ : ℂ) * ((-τ⁻¹ : ℝ) : ℂ) = -1 := by
        push_cast
        rw [mul_neg, mul_inv_cancel₀ hτC]
      symm
      calc (Complex.I * (τ : ℂ)) * (Complex.I * ((-τ⁻¹ : ℝ) : ℂ))
          = Complex.I ^ 2 * ((τ : ℂ) * ((-τ⁻¹ : ℝ) : ℂ)) := by ring
        _ = 1 := by rw [Complex.I_sq, hmul]; ring
    have hnorm_inv : ‖ν⁻¹‖ = |τ|⁻¹ := by
      rw [norm_inv]
      dsimp only [ν]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_one_sub_smul_volterraL2CLM_inv_eq_of_ne_zero hν, hnorm_inv, hν_inv,
      norm_volterraL2CLM_sub_imag_inv hβ]
    have habs_pos : 0 < |τ| := abs_pos.2 hτ
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hβ_sq : β ^ 2 = (τ ^ 2)⁻¹ := by
      dsimp only [β]
      rw [neg_sq, inv_pow]
    have hsq_abs : |τ| ^ 2 = τ ^ 2 := sq_abs τ
    have hrad : √(τ ^ 2 / Real.pi ^ 2) * √(1 + (τ ^ 2)⁻¹ * Real.pi ^ 2) =
        √(1 + τ ^ 2 / Real.pi ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hτ, hpi_pos.ne']
      ring
    have hsqrt_div : √(τ ^ 2 / Real.pi ^ 2) = |τ| / Real.pi := by
      rw [← hsq_abs, ← div_pow, Real.sqrt_sq (by positivity)]
    rw [hsqrt_div] at hrad
    rw [hβ_sq]
    calc |τ|⁻¹ * ((1 + √(1 + (τ ^ 2)⁻¹ * Real.pi ^ 2)) / (Real.pi * (τ ^ 2)⁻¹))
        = (|τ|⁻¹ * (τ ^ 2 / Real.pi)) * (1 + √(1 + (τ ^ 2)⁻¹ * Real.pi ^ 2)) := by
          field_simp [habs_pos.ne', hτ, hpi_pos.ne']
      _ = (|τ| / Real.pi) * (1 + √(1 + (τ ^ 2)⁻¹ * Real.pi ^ 2)) := by
          rw [← hsq_abs]
          congr 1
          field_simp [habs_pos.ne', hpi_pos.ne']
      _ = |τ| / Real.pi + (|τ| / Real.pi) * √(1 + (τ ^ 2)⁻¹ * Real.pi ^ 2) := by ring
      _ = |τ| / Real.pi + √(1 + τ ^ 2 / Real.pi ^ 2) := by rw [hrad]

/-- For every nonnegative real scalar $\tau \ge 0$, the operator norm of $(I - i\tau V)^{-1}$ on
$L^2([0, 1]; \mathbb{C})$ equals $\tau / \pi + \sqrt{1 + \tau^2 / \pi^2}$. -/
theorem norm_one_sub_imag_smul_volterraL2CLM_inv_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ‖ =
      τ / Real.pi + √(1 + τ ^ 2 / Real.pi ^ 2) := by
  rw [norm_one_sub_imag_smul_volterraL2CLM_inv, abs_of_nonneg hτ]

/-- For every negative real scalar $\tau < 0$, $\|(I - i\tau V)^{-1}\|$ strictly disagrees with the
un-absoluted expression $\tau / \pi + \sqrt{1 + \tau^2 / \pi^2}$. -/
theorem norm_one_sub_imag_smul_volterraL2CLM_inv_ne_of_neg {τ : ℝ} (hτ : τ < 0) :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ‖ ≠
      τ / Real.pi + √(1 + τ ^ 2 / Real.pi ^ 2) := by
  rw [norm_one_sub_imag_smul_volterraL2CLM_inv, abs_of_neg hτ]
  intro heq
  have hdiv : -τ / Real.pi = τ / Real.pi := by linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlin : -τ = τ := (div_left_inj₀ hpi.ne').1 hdiv
  linarith

/-- Concrete evaluation at $\tau = -\pi$ demonstrating that
$\|(I - i(-\pi) V)^{-1}\| = 1 + \sqrt{2}$ whereas
$(-\pi) / \pi + \sqrt{1 + (-\pi)^2 / \pi^2} = -1 + \sqrt{2}$. -/
theorem norm_one_sub_imag_neg_pi_volterraL2CLM_inv_counterexample :
    ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        (Complex.I * ((-Real.pi : ℝ) : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ‖ = 1 + √2 ∧
      ((-Real.pi) / Real.pi + √(1 + (-Real.pi) ^ 2 / Real.pi ^ 2)) = -1 + √2 ∧
      ‖((1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
          (Complex.I * ((-Real.pi : ℝ) : ℂ)) • volterraL2CLM ℂ)⁻¹ʳ‖ ≠
        (-Real.pi) / Real.pi + √(1 + (-Real.pi) ^ 2 / Real.pi ^ 2) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, norm_one_sub_imag_smul_volterraL2CLM_inv_ne_of_neg (neg_lt_zero.2 Real.pi_pos)⟩
  · rw [norm_one_sub_imag_smul_volterraL2CLM_inv, abs_neg, abs_of_pos Real.pi_pos,
      div_self hpi_ne, neg_sq, div_self (pow_ne_zero 2 hpi_ne)]
    norm_num
  · rw [neg_div, div_self hpi_ne, neg_sq, div_self (pow_ne_zero 2 hpi_ne)]
    norm_num

/-- Operator norm of $I + i\tau V$ on $L^2([0, 1]; \mathbb{C})$ for every $\tau \in \mathbb{R}$,
obtained by combining the imaginary-axis resolvent norm with Pedersen's exponential unitary
conjugation: $\|I + i\tau V\| = |\tau| / \pi + \sqrt{1 + \tau^2 / \pi^2}$. -/
theorem norm_one_add_imag_smul_volterraL2CLM (τ : ℝ) :
    ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
        (Complex.I * (τ : ℂ)) • volterraL2CLM ℂ‖ =
      |τ| / Real.pi + √(1 + τ ^ 2 / Real.pi ^ 2) := by
  rw [← norm_one_sub_imag_smul_volterraL2CLM_inv_eq, norm_one_sub_imag_smul_volterraL2CLM_inv]

end ImaginaryAxis

/-! ### 4. Positive real-axis $\cosh$ representation and singular origin explosion -/

section PositiveRealExplosion

/-- For every positive real scalar $\alpha > 0$, the operator norm of $(V - \alpha I)^{-1}$ on
$L^2([0, 1]; \mathbb{C})$ equals
$\cosh(1 / \mathrm{volterraHyperbolicRoot}(\alpha, 0)) / \alpha$. -/
theorem norm_volterraL2CLM_sub_real_inv_eq_cosh_div {α : ℝ} (hα : 0 < α) :
    ‖(volterraL2CLM ℂ -
        (α : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      Real.cosh (1 / volterraHyperbolicRoot α 0) / α := by
  have h : ((α : ℂ)).im ^ 2 < ((α : ℂ)).re := by simpa using hα
  rw [norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re h]
  simpa using inv_sqrt_sq_sub_volterraHyperbolicRoot_zero_sq hα

/-- Singular right-hand origin explosion of the Volterra resolvent norm along the positive real
axis: as $\alpha \to 0^+$,
$\|(V - \alpha I)^{-1}\| - e^{1/\alpha} / (2\alpha) = O(e^{-1/\alpha} / \alpha^2)$. -/
theorem norm_volterraL2CLM_sub_real_inv_explosion_isBigO :
    (fun α : ℝ ↦
      ‖(volterraL2CLM ℂ -
          (α : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ -
        Real.exp (1 / α) / (2 * α)) =O[𝓝[>] (0 : ℝ)]
      (fun α : ℝ ↦ Real.exp (-1 / α) / α ^ 2) := by
  refine volterraHyperbolicRoot_zero_explosion_isBigO.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have h : ((α : ℂ)).im ^ 2 < ((α : ℂ)).re := by simpa using hα
  rw [norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re h]
  simp

end PositiveRealExplosion

/-! ### 5. Concrete evaluations across all four regions -/

section ConcreteEvaluations

/-- Concrete evaluations and strict bounds witnessing all four spectral regions of
$(V - \mu I)^{-1}$ on $L^2([0, 1]; \mathbb{C})$: $\mu = 2 + i$ in the hyperbolic region,
$\mu = 1 + i$ on the parabolic boundary curve, $\mu = i$ in the trigonometric region, and
$\mu = -1$ on the negative real ray. -/
theorem volterraResolvent_four_regions_nonvacuous :
    ‖(volterraL2CLM ℂ -
        (2 + Complex.I) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      1 / √(4 - (volterraHyperbolicRoot 2 1) ^ 2) ∧
    1 / 2 <
      ‖(volterraL2CLM ℂ -
        (2 + Complex.I) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ ∧
    ‖(volterraL2CLM ℂ -
        (1 + Complex.I) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 ∧
    ‖(volterraL2CLM ℂ -
        Complex.I • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
      (1 + √(1 + Real.pi ^ 2)) / Real.pi ∧
    ‖(volterraL2CLM ℂ -
        (-1 : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ = 1 := by
  have h21_lt : ((2 + Complex.I : ℂ)).im ^ 2 < ((2 + Complex.I : ℂ)).re := by simp
  have h21_eq :
      ‖(volterraL2CLM ℂ -
          (2 + Complex.I) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))⁻¹ʳ‖ =
        1 / √(4 - (volterraHyperbolicRoot 2 1) ^ 2) := by
    rw [norm_volterraL2CLM_sub_inv_eq_of_im_sq_lt_re h21_lt]
    norm_num
  refine ⟨h21_eq, ?_, ?_, ?_, ?_⟩
  · rw [h21_eq]
    have hγ : volterraHyperbolicRoot 2 1 ∈ Ioo (0 : ℝ) 2 :=
      volterraHyperbolicRoot_mem_Ioo (by norm_num : (1 : ℝ) ^ 2 < 2)
    have hsq_pos : 0 < 4 - (volterraHyperbolicRoot 2 1) ^ 2 := by
      have hlt : (volterraHyperbolicRoot 2 1) ^ 2 < (2 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hγ.2 hγ.1.le two_ne_zero
      linarith
    have hsq_lt : 4 - (volterraHyperbolicRoot 2 1) ^ 2 < 4 := by
      linarith [sq_pos_of_pos hγ.1]
    have hsqrt_pos : 0 < √(4 - (volterraHyperbolicRoot 2 1) ^ 2) :=
      Real.sqrt_pos.2 hsq_pos
    have hsqrt_lt : √(4 - (volterraHyperbolicRoot 2 1) ^ 2) < 2 := by
      have h := Real.sqrt_lt_sqrt hsq_pos.le hsq_lt
      have hsqrt4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rwa [hsqrt4] at h
    exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  · have hne : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      norm_num at hre
    have heq : (1 + Complex.I : ℂ).re = (1 + Complex.I : ℂ).im ^ 2 := by simp
    rw [norm_volterraL2CLM_sub_inv_of_re_eq_im_sq hne heq]
    simp
  · simpa using norm_volterraL2CLM_sub_imag_inv one_ne_zero
  · simpa using norm_volterraL2CLM_sub_real_inv_of_neg (by norm_num : (-1 : ℝ) < 0)

end ConcreteEvaluations

end Papers.arxiv_2206_09937
