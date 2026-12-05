module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manfred Marvin Marchione and Enzo Orsingher, "Pseudoprocesses related to higher-order equations
of vibrations of rods", arXiv:2212.06913 (v1), https://arxiv.org/abs/2212.06913. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Airy

import PaperLib.Probability.LevyProcess.StableDifferenceMoment
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Generalized Airy Function $\mathrm{Ai}_\alpha(x)$ and Symmetric Fractional Airy Kernel

Formalizes the generalized Airy function $\mathrm{Ai}_\alpha(x)$ for $\alpha > 1$ from
Marchione and Orsingher (`arXiv:2212.06913v1`, Section 1 Eq. (9) and Section 2 Eq. (21)) via
the improper oscillatory integral
$$\mathrm{Ai}_\alpha(x) = \frac{1}{\pi} \int_0^{+\infty}
  \cos\!\left(s x + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s,$$
proves its convergence by integration by parts, establishes the Abel-damped Laplace–Fourier limit
$\lim_{\varepsilon \to 0^+} \int_0^\infty e^{-\varepsilon s^\alpha / \alpha}
\cos(s x + s^\alpha / \alpha)\,\mathrm{d}s = \pi \mathrm{Ai}_\alpha(x)$, derives the
everywhere-convergent power series expansion (Eq. (21)), verifies the classical Airy specialization
$\mathrm{Ai}_3(x) = \mathrm{Ai}(x)$, and proves the even power series representation of the
symmetric fundamental kernel
$$u_{2\alpha}(x, t) = \frac{1}{2 (\alpha t)^{1/\alpha}}
  \left[\mathrm{Ai}_\alpha\!\left(\frac{x}{(\alpha t)^{1/\alpha}}\right) +
    \mathrm{Ai}_\alpha\!\left(-\frac{x}{(\alpha t)^{1/\alpha}}\right)\right].$$

## Main declarations

- `Papers.arxiv_2212_06913.fractionalAiry`,
  `Papers.arxiv_2212_06913.fractionalAiry_def`,
  `Papers.arxiv_2212_06913.fractionalAiry_of_le_one`: generalized Airy function
  $\mathrm{Ai}_\alpha(x)$ defined via the improper oscillatory integral for $1 < \alpha$
  (and $0$ for $\alpha \le 1$).
- `Papers.arxiv_2212_06913.tendsto_integral_cos_fractionalAiry`: convergence of the truncated
  oscillatory integrals $\int_0^R \cos(s x + s^\alpha / \alpha)\,\mathrm{d}s \to \pi
  \mathrm{Ai}_\alpha(x)$ as $R \to +\infty$.
- `Papers.arxiv_2212_06913.tendsto_integral_exp_neg_cos_fractionalAiry`: Abel-damped limit
  $\int_0^\infty e^{-\varepsilon s^\alpha / \alpha} \cos(s x + s^\alpha / \alpha)\,\mathrm{d}s
  \to \pi \mathrm{Ai}_\alpha(x)$ as $\varepsilon \to 0^+$.
- `Papers.arxiv_2212_06913.summable_fractionalAiry_term`,
  `Papers.arxiv_2212_06913.fractionalAiry_eq_tsum`,
  `Papers.arxiv_2212_06913.fractionalAiry_zero`: power series expansion (Eq. (21)) and value at
  $x = 0$.
- `Papers.arxiv_2212_06913.fractionalAiry_three_zero`,
  `Papers.arxiv_2212_06913.fractionalAiry_three_eq_airyAi`: identification $\mathrm{Ai}_3(x) =
  \mathrm{Ai}(x)$ with the classical Airy function of the first kind.
- `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_def`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_neg`,
  `Papers.arxiv_2212_06913.summable_symmetricFractionalAiryKernel_term`,
  `Papers.arxiv_2212_06913.symmetricFractionalAiryKernel_eq_tsum`: symmetric fractional Airy
  pseudo-density kernel and its even power series representation (Eq. (22) / Eq. (32)).

## Source correspondence

* `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`,
  compiled text before `\end{document}`):
  - Section 1, Eq. (9): `fractionalAiry`, `fractionalAiry_def`,
    `tendsto_integral_cos_fractionalAiry`, `fractionalAiry_three_zero`,
    `fractionalAiry_three_eq_airyAi`.
  - Section 2, Eq. (21): `summable_fractionalAiry_term`,
    `fractionalAiry_eq_tsum`, `fractionalAiry_zero`.
  - Section 2, Eq. (19), Eq. (22),
    and Section 3, Eqs. (30), (32):
    `symmetricFractionalAiryKernel`, `symmetricFractionalAiryKernel_def`,
    `symmetricFractionalAiryKernel_neg`, `summable_symmetricFractionalAiryKernel_term`,
    `symmetricFractionalAiryKernel_eq_tsum`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Nat Real Topology

namespace Papers.arxiv_2212_06913

/-! ### Definition and Improper Oscillatory Integral Convergence -/

/-- The generalized Airy function $\mathrm{Ai}_\alpha(x)$ for $\alpha > 1$ (and $0$ for
$\alpha \le 1$), defined by the improper oscillatory integral
$$\mathrm{Ai}_\alpha(x) = \frac{1}{\pi} \int_0^{+\infty}
  \cos\!\left(s x + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s.$$ -/
def fractionalAiry (α x : ℝ) : ℝ :=
  if 1 < α then
    (Real.pi)⁻¹ * limUnder atTop fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.cos (s * x + s ^ α / α)
  else 0

/-- Definitional unfolding of `fractionalAiry α x` for `1 < α`. -/
theorem fractionalAiry_def {α : ℝ} (hα : 1 < α) (x : ℝ) :
    fractionalAiry α x =
      (Real.pi)⁻¹ * limUnder atTop fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.cos (s * x + s ^ α / α) :=
  ite_eq_left_iff.mpr fun h ↦ (h hα).elim

/-- Outside the regime `1 < α`, `fractionalAiry α x` defaults to `0`. -/
theorem fractionalAiry_of_le_one {α : ℝ} (hα : α ≤ 1) (x : ℝ) :
    fractionalAiry α x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hα) h).elim

private lemma continuous_cos_phase {α : ℝ} (hα : 1 < α) (x : ℝ) :
    Continuous fun s : ℝ ↦ Real.cos (s * x + s ^ α / α) :=
  Real.continuous_cos.comp
    ((continuous_id.mul continuous_const).add
      ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α)).div_const α))

private lemma hasDerivAt_phase {α s : ℝ} (hα : 1 < α) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * x + t ^ α / α) (x + s ^ (α - 1)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * x) x s := by
    simpa using (hasDerivAt_id s).mul_const x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ α / α) (s ^ (α - 1)) s := by
    have hp := (Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := α)).div_const α
    have hα0 : α ≠ 0 := by linarith
    convert hp using 1
    field_simp [hα0]
  exact h1.add h2

private lemma hasDerivAt_inv_phaseDeriv {α s : ℝ} (hs : 0 < s) (x : ℝ)
    (hpos : 0 < x + s ^ (α - 1)) :
    HasDerivAt (fun t : ℝ ↦ (x + t ^ (α - 1))⁻¹)
      (-((α - 1) * s ^ (α - 2)) / (x + s ^ (α - 1)) ^ 2) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t ^ (α - 1)) ((α - 1) * s ^ (α - 2)) s := by
    have hp := Real.hasDerivAt_rpow_const (Or.inl hs.ne') (p := α - 1)
    rw [show α - 1 - 1 = α - 2 by ring] at hp
    simpa using hp.const_add x
  convert h1.inv hpos.ne' using 1

private lemma phaseDeriv_ge_one {α : ℝ} (hα : 1 < α) (x : ℝ) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → 1 ≤ x + s ^ (α - 1) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  refine ⟨max 1 ((|x| + 1) ^ (α - 1)⁻¹), le_max_left _ _, fun s hs ↦ ?_⟩
  have hle : (|x| + 1) ^ (α - 1)⁻¹ ≤ s := (le_max_right _ _).trans hs
  have hrpow : |x| + 1 ≤ s ^ (α - 1) := by
    have h1 := Real.rpow_le_rpow (by positivity) hle hα1.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα1.ne', Real.rpow_one] at h1
  linarith [neg_abs_le x]

private lemma intervalIntegral_cos_ibp_bound {α : ℝ} (hα : 1 < α) (x : ℝ)
    {R₁ R₂ : ℝ} (hR₁ : ∀ s : ℝ, R₁ ≤ s → 1 ≤ x + s ^ (α - 1)) (hR₁_pos : 0 < R₁)
    (hR₁₂ : R₁ ≤ R₂) :
    ‖∫ s in R₁..R₂, Real.cos (s * x + s ^ α / α)‖ ≤ 2 * (x + R₁ ^ (α - 1))⁻¹ := by
  let u : ℝ → ℝ := fun s ↦ (x + s ^ (α - 1))⁻¹
  let u' : ℝ → ℝ := fun s ↦ -((α - 1) * s ^ (α - 2)) / (x + s ^ (α - 1)) ^ 2
  let v : ℝ → ℝ := fun s ↦ Real.sin (s * x + s ^ α / α)
  let v' : ℝ → ℝ := fun s ↦ (x + s ^ (α - 1)) * Real.cos (s * x + s ^ α / α)
  have hu_deriv : ∀ s ∈ uIcc R₁ R₂, HasDerivAt u (u' s) s := by
    intro s hs
    have hs1 : R₁ ≤ s := (uIcc_of_le hR₁₂ ▸ hs).1
    exact hasDerivAt_inv_phaseDeriv (hR₁_pos.trans_le hs1) x
      (zero_lt_one.trans_le (hR₁ s hs1))
  have hv_deriv : ∀ s ∈ uIcc R₁ R₂, HasDerivAt v (v' s) s := by
    intro s hs
    have hs1 : R₁ ≤ s := (uIcc_of_le hR₁₂ ▸ hs).1
    have hp := (Real.hasDerivAt_sin (s * x + s ^ α / α)).comp s
      (hasDerivAt_phase hα (hR₁_pos.trans_le hs1) x)
    exact hp.congr_deriv (by dsimp only [v']; ring)
  have hu'_cont : ContinuousOn u' (uIcc R₁ R₂) := by
    rw [uIcc_of_le hR₁₂]
    intro s hs
    have hs_pos : 0 < s := hR₁_pos.trans_le hs.1
    have hden : (x + s ^ (α - 1)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (zero_lt_one.trans_le (hR₁ s hs.1)).ne'
    have hr1 : ContinuousAt (fun t : ℝ ↦ t ^ (α - 2)) s :=
      Real.continuousAt_rpow_const s (α - 2) (Or.inl hs_pos.ne')
    have hr2 : ContinuousAt (fun t : ℝ ↦ t ^ (α - 1)) s :=
      Real.continuousAt_rpow_const s (α - 1) (Or.inl hs_pos.ne')
    exact (((hr1.const_mul (α - 1)).neg).div ((hr2.const_add x).pow 2) hden).continuousWithinAt
  have hv'_cont : ContinuousOn v' (uIcc R₁ R₂) := by
    rw [uIcc_of_le hR₁₂]
    intro s hs
    have hs_pos : 0 < s := hR₁_pos.trans_le hs.1
    have hr2 : ContinuousAt (fun t : ℝ ↦ t ^ (α - 1)) s :=
      Real.continuousAt_rpow_const s (α - 1) (Or.inl hs_pos.ne')
    exact ((hr2.const_add x).mul (continuous_cos_phase hα x).continuousAt).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu_deriv hv_deriv hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
  have hleft : ∫ s in R₁..R₂, Real.cos (s * x + s ^ α / α) = ∫ s in R₁..R₂, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs1 : R₁ ≤ s := (uIcc_of_le hR₁₂ ▸ hs).1
    have hne : x + s ^ (α - 1) ≠ 0 := (zero_lt_one.trans_le (hR₁ s hs1)).ne'
    dsimp only [u, v']
    field_simp [hne]
  have hu_pos {s : ℝ} (hs : R₁ ≤ s) : 0 < u s :=
    inv_pos.mpr (zero_lt_one.trans_le (hR₁ s hs))
  have hb1 : ‖u R₂ * v R₂‖ ≤ u R₂ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hu_pos hR₁₂)]
    exact mul_le_of_le_one_right (hu_pos hR₁₂).le (Real.abs_sin_le_one _)
  have hb2 : ‖u R₁ * v R₁‖ ≤ u R₁ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hu_pos le_rfl)]
    exact mul_le_of_le_one_right (hu_pos le_rfl).le (Real.abs_sin_le_one _)
  have hb3 : ‖∫ s in R₁..R₂, u' s * v s‖ ≤ u R₁ - u R₂ := by
    have hnorm : ‖∫ s in R₁..R₂, u' s * v s‖ ≤ ∫ s in R₁..R₂, ‖u' s * v s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hR₁₂
    have hmono : ∫ s in R₁..R₂, ‖u' s * v s‖ ≤ ∫ s in R₁..R₂, -u' s := by
      refine intervalIntegral.integral_mono_on hR₁₂
        (hu'_cont.mul (Real.continuous_sin.comp_continuousOn
          ((continuousOn_id.mul continuousOn_const).add
            ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α)).continuousOn.div_const α)))
          |>.norm.intervalIntegrable)
        (hu'_cont.neg.intervalIntegrable) fun s hs ↦ ?_
      have hs_pos : 0 < s := hR₁_pos.trans_le hs.1
      have hu'_nonpos : u' s ≤ 0 := by
        dsimp only [u']
        have hnum : 0 ≤ (α - 1) * s ^ (α - 2) :=
          mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg hs_pos.le _)
        have hden : 0 < (x + s ^ (α - 1)) ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le (hR₁ s hs.1))
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hu'_nonpos]
      exact mul_le_of_le_one_right (neg_nonneg.mpr hu'_nonpos) (Real.abs_sin_le_one _)
    have hftc : ∫ s in R₁..R₂, -u' s = u R₁ - u R₂ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ (hu_deriv s hs).neg) (hu'_cont.neg.intervalIntegrable (μ := volume))
      simpa [sub_eq_add_neg, add_comm] using h
    exact hnorm.trans (hmono.trans_eq hftc)
  rw [hleft, hibp]
  calc ‖u R₂ * v R₂ - u R₁ * v R₁ - ∫ s in R₁..R₂, u' s * v s‖
      ≤ ‖u R₂ * v R₂ - u R₁ * v R₁‖ + ‖∫ s in R₁..R₂, u' s * v s‖ := norm_sub_le _ _
    _ ≤ ‖u R₂ * v R₂‖ + ‖u R₁ * v R₁‖ + ‖∫ s in R₁..R₂, u' s * v s‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ u R₂ + u R₁ + (u R₁ - u R₂) := add_le_add (add_le_add hb1 hb2) hb3
    _ = 2 * u R₁ := by ring

private lemma tendsto_inv_phaseDeriv_atTop {α : ℝ} (hα : 1 < α) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ (x + R ^ (α - 1))⁻¹) atTop (𝓝 0) := by
  have hp : Tendsto (fun R : ℝ ↦ x + R ^ (α - 1)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x (tendsto_rpow_atTop (sub_pos.mpr hα))
  exact tendsto_inv_atTop_zero.comp hp

private lemma exists_tendsto_integral_cos {α : ℝ} (hα : 1 < α) (x : ℝ) :
    ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.cos (s * x + s ^ α / α)) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨s₀, hs₀_one, hs₀⟩ := phaseDeriv_ge_one hα x
  have htend := tendsto_inv_phaseDeriv_atTop hα x
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  refine ⟨max s₀ N, fun R₁ hR₁ R₂ hR₂ ↦ ?_⟩
  wlog hle : R₁ ≤ R₂ generalizing R₁ R₂
  · rw [dist_comm]
    exact this R₂ hR₂ R₁ hR₁ (le_of_not_ge hle)
  have hR₁_s₀ : s₀ ≤ R₁ := (le_max_left _ _).trans hR₁
  have hR₁_N : N ≤ R₁ := (le_max_right _ _).trans hR₁
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cos_phase hα x).intervalIntegrable (μ := volume) 0 R₁)
    ((continuous_cos_phase hα x).intervalIntegrable (μ := volume) R₁ R₂)
  rw [dist_eq_norm, ← hadj, show (∫ s in (0 : ℝ)..R₁, Real.cos (s * x + s ^ α / α)) -
      ((∫ s in (0 : ℝ)..R₁, Real.cos (s * x + s ^ α / α)) +
        ∫ s in R₁..R₂, Real.cos (s * x + s ^ α / α)) =
      -(∫ s in R₁..R₂, Real.cos (s * x + s ^ α / α)) by ring, norm_neg]
  have hb := intervalIntegral_cos_ibp_bound hα x (fun s hs ↦ hs₀ s (hR₁_s₀.trans hs))
    (zero_lt_one.trans_le (hs₀_one.trans hR₁_s₀)) hle
  have hN1 := hN R₁ hR₁_N
  rw [Real.dist_eq, sub_zero, abs_of_pos
    (inv_pos.mpr (zero_lt_one.trans_le (hs₀ R₁ hR₁_s₀)))] at hN1
  linarith

/-- Convergence of the improper oscillatory integral defining $\mathrm{Ai}_\alpha(x)$ for
`1 < α`: $\int_0^R \cos(s x + s^\alpha / \alpha)\,\mathrm{d}s \to \pi \mathrm{Ai}_\alpha(x)$
as $R \to +\infty$. -/
theorem tendsto_integral_cos_fractionalAiry {α : ℝ} (hα : 1 < α) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Real.cos (s * x + s ^ α / α))
      atTop (𝓝 (Real.pi * fractionalAiry α x)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_integral_cos hα x
  rw [fractionalAiry_def hα, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, hL.limUnder_eq]
  exact hL

private lemma exists_bound_integral_cos {α : ℝ} (hα : 1 < α) (x : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 0 ≤ R →
      |∫ s in (0 : ℝ)..R, Real.cos (s * x + s ^ α / α)| ≤ M := by
  obtain ⟨s₀, hs₀_one, hs₀⟩ := phaseDeriv_ge_one hα x
  refine ⟨s₀ + 2, by linarith, fun R hR ↦ ?_⟩
  rcases le_or_gt R s₀ with hle | hgt
  · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ ↦ Real.cos (s * x + s ^ α / α)) (a := 0) (b := R) (C := 1)
      fun s _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hR] at hnorm
    linarith
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cos_phase hα x).intervalIntegrable (μ := volume) 0 s₀)
      ((continuous_cos_phase hα x).intervalIntegrable (μ := volume) s₀ R)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ ↦ Real.cos (s * x + s ^ α / α)) (a := 0) (b := s₀) (C := 1)
      fun s _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have h2 := intervalIntegral_cos_ibp_bound hα x hs₀ (zero_lt_one.trans_le hs₀_one) hgt.le
    have hu_le : (x + s₀ ^ (α - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hs₀ s₀ le_rfl)
    rw [← hadj, ← Real.norm_eq_abs]
    have hnorm1 : ‖∫ s in (0 : ℝ)..s₀, Real.cos (s * x + s ^ α / α)‖ ≤ s₀ := by
      have hs₀_nn : 0 ≤ s₀ := zero_le_one.trans hs₀_one
      rwa [sub_zero, abs_of_nonneg hs₀_nn, one_mul] at h1
    have hnorm2 : ‖∫ s in s₀..R, Real.cos (s * x + s ^ α / α)‖ ≤ 2 := by
      have h2le : 2 * (x + s₀ ^ (α - 1))⁻¹ ≤ 2 := by linarith
      exact h2.trans h2le
    exact (norm_add_le _ _).trans (by linarith)

/-! ### Abel-Damped Laplace–Fourier Limit as $\varepsilon \to 0^+$ -/

private lemma hasDerivAt_exp_neg_rpow_div {α ε s : ℝ} (hα : 1 < α) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-ε * t ^ α / α))
      (-ε * s ^ (α - 1) * Real.exp (-ε * s ^ α / α)) s := by
  have hp := Real.hasDerivAt_rpow_const (Or.inr (by linarith : (1 : ℝ) ≤ α)) (p := α) (x := s)
  have h1 : HasDerivAt (fun t : ℝ ↦ -ε * t ^ α / α) (-ε * s ^ (α - 1)) s := by
    have hα0 : α ≠ 0 := by linarith
    convert (hp.const_mul (-ε)).div_const α using 1
    field_simp [hα0]
  have h2 := h1.exp
  simpa [mul_comm] using h2

private lemma integrableOn_exp_neg_mul_rpow_Ioi {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-r * s ^ α)) (Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 0) hα hr
  refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  simp

private lemma integrableOn_exp_neg_mul_cos_Ioi {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α))
      (Ioi (0 : ℝ)) volume := by
  have hdom := integrableOn_exp_neg_mul_rpow_Ioi (by linarith : (0 : ℝ) < α)
    (div_pos hε (by linarith : (0 : ℝ) < α))
  refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-ε * s ^ α / α) * |Real.cos (s * x + s ^ α / α)|
      ≤ Real.exp (-ε * s ^ α / α) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
    _ = Real.exp (-(ε / α) * s ^ α) := by ring_nf

private lemma integrableOn_rpow_mul_exp_neg_mul_primitive_Ioi {α ε : ℝ} (hα : 1 < α)
    (hε : 0 < ε) (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      s ^ (α - 1) * Real.exp (-ε * s ^ α / α) *
        ∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α))
      (Ioi (0 : ℝ)) volume := by
  obtain ⟨M, _, hM⟩ := exists_bound_integral_cos hα x
  have hdom := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < α - 1)
    (by linarith : (0 : ℝ) < α) (div_pos hε (by linarith : (0 : ℝ) < α))).const_mul M
  refine hdom.mono' ?_ ?_
  · have hF_cont : Continuous fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_cos_phase hα x).intervalIntegrable a b) 0
    exact (by fun_prop : Measurable fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-ε * s ^ α / α)).mul
      hF_cont.measurable |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
      abs_of_pos (Real.exp_pos _)]
    calc s ^ (α - 1) * Real.exp (-ε * s ^ α / α) *
          |∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α)|
        ≤ s ^ (α - 1) * Real.exp (-ε * s ^ α / α) * M := by
          gcongr; exact hM s hs.le
      _ = M * (s ^ (α - 1) * Real.exp (-(ε / α) * s ^ α)) := by ring

private lemma integral_exp_neg_cos_eq_integral_primitive {α ε : ℝ} (hα : 1 < α)
    (hε : 0 < ε) (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α)) =
      ε * ∫ s in Ioi (0 : ℝ),
        s ^ (α - 1) * Real.exp (-ε * s ^ α / α) *
          ∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α) := by
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-ε * s ^ α / α)
  let g' : ℝ → ℝ := fun s ↦ -ε * s ^ (α - 1) * Real.exp (-ε * s ^ α / α)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (Real.cos (s * x + s ^ α / α)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_cos_phase hα x).intervalIntegrable 0 s)
      ((continuous_cos_phase hα x).stronglyMeasurableAtFilter _ _)
      (continuous_cos_phase hα x).continuousAt
  have hg'_cont : Continuous g' := by
    refine ((continuous_const.mul
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α - 1))).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul
          (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α))).div_const α)))
  have hibp (R : ℝ) :
      ∫ s in (0 : ℝ)..R, g s * Real.cos (s * x + s ^ α / α) =
        g R * F R + ε * ∫ s in (0 : ℝ)..R, s ^ (α - 1) * g s * F s := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ hasDerivAt_exp_neg_rpow_div hα (ε := ε) (s := s))
      (fun s _ ↦ hF_deriv s)
      (hg'_cont.intervalIntegrable 0 R)
      ((continuous_cos_phase hα x).intervalIntegrable 0 R)
    change ∫ s in (0 : ℝ)..R, g s * Real.cos (s * x + s ^ α / α) =
      g R * F R - g 0 * F 0 - ∫ s in (0 : ℝ)..R, g' s * F s at h
    have hgF0 : g 0 * F 0 = 0 := by
      have hF0 : F 0 = 0 := intervalIntegral.integral_same
      simp [hF0]
    have hsub : -∫ s in (0 : ℝ)..R, g' s * F s =
        ε * ∫ s in (0 : ℝ)..R, s ^ (α - 1) * g s * F s := by
      have hcongr : ∫ s in (0 : ℝ)..R, g' s * F s =
          ∫ s in (0 : ℝ)..R, (-ε) * (s ^ (α - 1) * g s * F s) :=
        intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g', g]; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
      ring
    linarith
  have htend_lhs :
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, g s * Real.cos (s * x + s ^ α / α))
        atTop (𝓝 (∫ s in Ioi (0 : ℝ), g s * Real.cos (s * x + s ^ α / α))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_neg_mul_cos_Ioi hα hε x) tendsto_id
  have htend_rhs :
      Tendsto (fun R : ℝ ↦ g R * F R + ε * ∫ s in (0 : ℝ)..R, s ^ (α - 1) * g s * F s)
        atTop (𝓝 (0 + ε * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * g s * F s)) := by
    refine Tendsto.add ?_ ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_rpow_mul_exp_neg_mul_primitive_Ioi hα hε x) tendsto_id).const_mul ε)
    obtain ⟨M, _, hM⟩ := exists_bound_integral_cos hα x
    have h1 : Tendsto (fun R : ℝ ↦ (ε / α) * R ^ α) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hε (by linarith : (0 : ℝ) < α))
        (tendsto_rpow_atTop (by linarith : (0 : ℝ) < α))
    have h2 : Tendsto (fun R : ℝ ↦ -((ε / α) * R ^ α)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    have hg_tend : Tendsto g atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp h2).congr fun R ↦ by dsimp [g]; ring_nf
    refine squeeze_zero_norm' ?_ (by simpa using hg_tend.const_mul M)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc g R * |F R| ≤ g R * M := mul_le_mul_of_nonneg_left (hM R hR) (Real.exp_nonneg _)
      _ = M * g R := mul_comm _ _
  rw [funext hibp] at htend_lhs
  have hlim := tendsto_nhds_unique htend_lhs htend_rhs
  dsimp only [g, F] at hlim
  simpa using hlim

private lemma integral_exp_neg_cos_eq_change_var {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α)) =
      ∫ v in Ioi (0 : ℝ),
        Real.exp (-v) * ∫ t in (0 : ℝ)..((α * v / ε) ^ α⁻¹), Real.cos (t * x + t ^ α / α) := by
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α)
  have hα_pos : 0 < α := by linarith
  have hsub1 := integral_comp_rpow_Ioi_of_pos
    (g := fun s : ℝ ↦ s ^ (α - 1) * Real.exp (-ε * s ^ α / α) * F s)
    (p := α⁻¹) (inv_pos.mpr hα_pos)
  have hcongr1 :
      (∫ u in Ioi (0 : ℝ),
        (α⁻¹ * u ^ (α⁻¹ - 1)) •
          ((u ^ α⁻¹) ^ (α - 1) * Real.exp (-ε * (u ^ α⁻¹) ^ α / α) * F (u ^ α⁻¹))) =
      α⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-(ε / α) * u) * F (u ^ α⁻¹) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have huα : (u ^ α⁻¹) ^ α = u := by
      rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    rw [smul_eq_mul, huα, ← Real.rpow_mul hu.le]
    have hpow0 : u ^ (α⁻¹ - 1) * u ^ (α⁻¹ * (α - 1)) = 1 := by
      rw [← Real.rpow_add hu]
      have hexp : α⁻¹ - 1 + α⁻¹ * (α - 1) = 0 := by
        field_simp [hα_pos.ne']
        ring
      rw [hexp, Real.rpow_zero]
    calc α⁻¹ * u ^ (α⁻¹ - 1) * (u ^ (α⁻¹ * (α - 1)) * Real.exp (-ε * u / α) * F (u ^ α⁻¹))
        = α⁻¹ * (u ^ (α⁻¹ - 1) * u ^ (α⁻¹ * (α - 1))) * Real.exp (-ε * u / α) * F (u ^ α⁻¹) := by
          ring
      _ = α⁻¹ * (Real.exp (-(ε / α) * u) * F (u ^ α⁻¹)) := by
          rw [hpow0]; ring_nf
  have hsub2 := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-(ε / α) * u) * F (u ^ α⁻¹)) 0 (div_pos hα_pos hε)
  rw [mul_zero, smul_eq_mul] at hsub2
  have hsub2' :
      (∫ u in Ioi (0 : ℝ), Real.exp (-(ε / α) * u) * F (u ^ α⁻¹)) =
      (α / ε) * ∫ v in Ioi (0 : ℝ),
        Real.exp (-(ε / α) * ((α / ε) * v)) * F (((α / ε) * v) ^ α⁻¹) := by
    rw [hsub2, mul_inv_cancel_left₀ (div_pos hα_pos hε).ne']
  have hcongr2 :
      (∫ v in Ioi (0 : ℝ), Real.exp (-(ε / α) * ((α / ε) * v)) * F (((α / ε) * v) ^ α⁻¹)) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-v) * F ((α * v / ε) ^ α⁻¹) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    have hc1 : -(ε / α) * ((α / ε) * v) = -v := by
      field_simp [hα_pos.ne', hε.ne']
    have hc2 : (α / ε) * v = α * v / ε := by ring
    rw [hc1, hc2]
  change (∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α)) =
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * F ((α * v / ε) ^ α⁻¹)
  rw [integral_exp_neg_cos_eq_integral_primitive hα hε x, ← hsub1, hcongr1, hsub2', hcongr2]
  have hscale : ε * (α⁻¹ * ((α / ε) * ∫ v in Ioi (0 : ℝ), Real.exp (-v) * F ((α * v / ε) ^ α⁻¹))) =
      1 * ∫ v in Ioi (0 : ℝ), Real.exp (-v) * F ((α * v / ε) ^ α⁻¹) := by
    field_simp [hα_pos.ne', hε.ne']
  rw [hscale, one_mul]

/-- Abel-damped limit for the generalized Airy integral: as $\varepsilon \to 0^+$,
$$\int_0^{+\infty} e^{-\varepsilon s^\alpha / \alpha}
  \cos\!\left(s x + \frac{s^\alpha}{\alpha}\right)\,\mathrm{d}s
  \to \pi \mathrm{Ai}_\alpha(x).$$ -/
theorem tendsto_integral_exp_neg_cos_fractionalAiry {α : ℝ} (hα : 1 < α) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦
      ∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α))
      (𝓝[>] 0) (𝓝 (Real.pi * fractionalAiry α x)) := by
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, Real.cos (t * x + t ^ α / α)
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_cos_phase hα x).intervalIntegrable a b) 0
  obtain ⟨M, _, hM⟩ := exists_bound_integral_cos hα x
  have hα_pos : 0 < α := by linarith
  have hdom : IntegrableOn (fun v : ℝ ↦ M * Real.exp (-v)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_neg_Ioi 0).const_mul M
  have hlim :
      Tendsto (fun ε : ℝ ↦ ∫ v in Ioi (0 : ℝ), Real.exp (-v) * F ((α * v / ε) ^ α⁻¹))
        (𝓝[>] 0) (𝓝 (∫ v in Ioi (0 : ℝ), Real.exp (-v) * (Real.pi * fractionalAiry α x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v : ℝ ↦ M * Real.exp (-v))
      ?_ ?_ hdom ?_
    · refine Eventually.of_forall fun ε ↦ ?_
      have hm : Measurable fun v : ℝ ↦ Real.exp (-v) * F ((α * v / ε) ^ α⁻¹) :=
        (Real.continuous_exp.comp continuous_neg).measurable.mul
          (hF_cont.measurable.comp
            ((Real.continuous_rpow_const (inv_nonneg.mpr hα_pos.le)).measurable.comp
              ((continuous_const.mul continuous_id).div_const ε).measurable))
      exact hm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-v) * |F ((α * v / ε) ^ α⁻¹)|
          ≤ Real.exp (-v) * M :=
            mul_le_mul_of_nonneg_left (hM _ (Real.rpow_nonneg (by positivity) _))
              (Real.exp_nonneg _)
        _ = M * Real.exp (-v) := mul_comm _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hdiv : Tendsto (fun ε : ℝ ↦ (α * v) * ε⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (mul_pos hα_pos hv) tendsto_inv_nhdsGT_zero
      have harg : Tendsto (fun ε : ℝ ↦ (α * v / ε) ^ α⁻¹) (𝓝[>] 0) atTop := by
        refine ((tendsto_rpow_atTop (inv_pos.mpr hα_pos)).comp hdiv).congr fun ε ↦ ?_
        dsimp only [Function.comp_apply]
        rw [div_eq_mul_inv]
      exact ((tendsto_integral_cos_fractionalAiry hα x).comp harg).const_mul (Real.exp (-v))
  have hrhs : (∫ v in Ioi (0 : ℝ), Real.exp (-v) * (Real.pi * fractionalAiry α x)) =
      Real.pi * fractionalAiry α x := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [hrhs] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_exp_neg_cos_eq_change_var hα hε x).symm

/-! ### Power Series Expansion Eq. (21) via Complex Gamma–Laplace Integral -/

private lemma gamma_add_le_rpow_mul_gamma {y δ : ℝ} (hy : 0 < y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.Gamma (y + δ) ≤ y ^ δ * Real.Gamma y := by
  have hy1 : 0 < y + 1 := by linarith
  have hyδ : 0 < y + δ := by linarith
  have hconv := Real.convexOn_log_Gamma.2 hy hy1 (sub_nonneg.mpr hδ1) hδ0 (sub_add_cancel 1 δ)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hlin : (1 - δ) * y + δ * (y + 1) = y + δ := by ring
  rw [hlin, Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne'] at hconv
  have hlog : Real.log (Real.Gamma (y + δ)) ≤ Real.log (y ^ δ * Real.Gamma y) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hy δ).ne' (Real.Gamma_pos_of_pos hy).ne',
      Real.log_rpow hy]
    linarith
  exact (Real.log_le_log_iff (Real.Gamma_pos_of_pos hyδ)
    (mul_pos (Real.rpow_pos_of_pos hy δ) (Real.Gamma_pos_of_pos hy))).mp hlog

private lemma summable_rpow_div_factorial_mul_gamma {α C : ℝ} (hα : 1 < α) (hC : 0 ≤ C) :
    Summable fun k : ℕ ↦ (C ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α) := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · have hα_pos : 0 < α := by linarith
    have hpos (k : ℕ) : 0 < (C ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α) :=
      mul_pos (div_pos (pow_pos hC_pos k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
        (Real.Gamma_pos_of_pos (by positivity))
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun k ↦ (hpos k).ne') ?_
    refine squeeze_zero
      (f := fun k : ℕ ↦
        ‖(C ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / α)‖ /
          ‖(C ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α)‖)
      (g := fun k : ℕ ↦ (C / α ^ (1 / α)) * ((k : ℝ) + 1) ^ (1 / α - 1))
      (fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k ↦ ?_) ?_
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hy : (0 : ℝ) < ((k : ℝ) + 1) / α := div_pos hk1 hα_pos
      have hwend := gamma_add_le_rpow_mul_gamma hy (by positivity)
        ((div_le_one hα_pos).mpr hα.le)
      have harg : ((k : ℝ) + 1) / α + 1 / α = (((k + 1 : ℕ) : ℝ) + 1) / α := by
        push_cast; ring
      rw [harg] at hwend
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hpos (k + 1)), abs_of_pos (hpos k)]
      have hrat :
          ((C ^ (k + 1) / ((k + 1).factorial : ℝ)) * Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / α)) /
            ((C ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α)) =
          (C / ((k : ℝ) + 1)) *
            (Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / α) / Real.Gamma (((k : ℝ) + 1) / α)) := by
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hG : Real.Gamma (((k : ℝ) + 1) / α) ≠ 0 :=
          (Real.Gamma_pos_of_pos hy).ne'
        field_simp [hfac, hk1.ne', hG]
      rw [hrat]
      calc (C / ((k : ℝ) + 1)) *
            (Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / α) / Real.Gamma (((k : ℝ) + 1) / α))
          ≤ (C / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / α) ^ (1 / α) := by
            gcongr
            exact (div_le_iff₀ (Real.Gamma_pos_of_pos hy)).mpr hwend
        _ = (C / α ^ (1 / α)) * ((k : ℝ) + 1) ^ (1 / α - 1) := by
            rw [Real.div_rpow hk1.le hα_pos.le, Real.rpow_sub hk1, Real.rpow_one]
            ring
    · have hexp : 1 / α - 1 < 0 := sub_neg.mpr ((div_lt_one hα_pos).mpr hα)
      have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hadd
      simpa [sub_eq_add_neg, add_comm] using ht.const_mul (C / α ^ (1 / α))

/-- Summability of the generalized Airy power series for all `1 < α` and `x : ℝ`. -/
theorem summable_fractionalAiry_term {α : ℝ} (hα : 1 < α) (x : ℝ) :
    Summable fun k : ℕ ↦
      (x ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
        Real.Gamma (((k : ℝ) + 1) / α) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  refine Summable.of_norm_bounded
    (g := fun k : ℕ ↦ ((|x| * α ^ (1 / α)) ^ k / (k.factorial : ℝ)) *
      Real.Gamma (((k : ℝ) + 1) / α))
    (summable_rpow_div_factorial_mul_gamma hα (mul_nonneg (abs_nonneg x)
      (Real.rpow_nonneg hα_pos.le (1 / α)))) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg hα_pos.le _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial),
    abs_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  calc (|x| ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
        Real.Gamma (((k : ℝ) + 1) / α) *
        |Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))|
      ≤ (|x| ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
          Real.Gamma (((k : ℝ) + 1) / α) * 1 := by
        gcongr; exact Real.abs_sin_le_one _
    _ = ((|x| * α ^ (1 / α)) ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hα_pos.le, one_div_mul_eq_div, mul_one]

private lemma norm_cpow_ofReal_eq {w : ℂ} (hw : w ≠ 0) (r : ℝ) :
    ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  congr 1
  simp [Complex.log_re, mul_comm]

private lemma integral_exp_neg_cos_eq_tsum {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α)) =
      ∑' k : ℕ,
        (((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
          ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
          ((((ε : ℂ) - Complex.I) / (α : ℂ)) ^ (-(((k : ℝ) + 1) / α) : ℂ))).re := by
  have hα_pos : 0 < α := by linarith
  let w : ℂ := ((ε : ℂ) - Complex.I) / (α : ℂ)
  have hw_re_eq : w.re = ε / α := by
    dsimp only [w]
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero]
  have hw_re : 0 < w.re := hw_re_eq ▸ div_pos hε hα_pos
  let F : ℕ → ℝ → ℂ := fun k s ↦
    ((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
      ((s ^ (k : ℝ) : ℝ) : ℂ) * Complex.exp (-w * ((s ^ α : ℝ) : ℂ))
  have hterm (k : ℕ) :
      (∫ s in Ioi (0 : ℝ), F k s) =
        ((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
          ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
          (w ^ (-(((k : ℝ) + 1) / α) : ℂ)) := by
    have hcongr : (∫ s in Ioi (0 : ℝ), F k s) =
        ((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
          ∫ s in Ioi (0 : ℝ),
            ((s ^ ((((k : ℝ) + 1) - 1) : ℝ) : ℝ) : ℂ) * Complex.exp (-w * ((s ^ α : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      dsimp only [F]
      rw [add_sub_cancel_right]
      ring
    rw [hcongr, ProbabilityTheory.integral_Ioi_rpow_mul_cexp_neg_mul_rpow hα_pos
      (by positivity) hw_re]
    push_cast
    ring
  have hre_exp (s : ℝ) : (-w * ((s ^ α : ℝ) : ℂ)).re = -(ε / α) * s ^ α := by
    rw [neg_mul, Complex.neg_re, mul_comm w, Complex.re_ofReal_mul, hw_re_eq]
    ring
  have hF_int (k : ℕ) : IntegrableOn (F k) (Ioi (0 : ℝ)) volume := by
    have hdom := (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < (k : ℝ))
      hα_pos (div_pos hε hα_pos)).const_mul (|x| ^ k / (k.factorial : ℝ))
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), Complex.norm_exp, hre_exp, mul_assoc]
  have hF_sum_norm : Summable fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖F k s‖ := by
    have hsum := (summable_rpow_div_factorial_mul_gamma hα
      (mul_nonneg (abs_nonneg x)
        (Real.rpow_nonneg (div_pos hε hα_pos).le (-(1 / α))))).mul_right
      (α⁻¹ * (ε / α) ^ (-(1 / α)))
    refine hsum.congr fun k ↦ ?_
    have hcongr : (∫ s in Ioi (0 : ℝ), ‖F k s‖) =
        (|x| ^ k / (k.factorial : ℝ)) *
          ∫ s in Ioi (0 : ℝ), s ^ ((((k : ℝ) + 1) - 1) : ℝ) * Real.exp (-(ε / α) * s ^ α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), Complex.norm_exp, hre_exp,
        add_sub_cancel_right]
      ring
    rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow hα_pos
      (by linarith : (-1 : ℝ) < ((k : ℝ) + 1) - 1) (div_pos hε hα_pos)]
    simp only [sub_add_cancel]
    have hpow_split : (ε / α) ^ (-((k : ℝ) + 1) / α) =
        ((ε / α) ^ (-(1 / α))) ^ k * (ε / α) ^ (-(1 / α)) := by
      rw [← Real.rpow_mul_natCast (div_pos hε hα_pos).le,
        ← Real.rpow_add (div_pos hε hα_pos)]
      congr 1; ring
    rw [mul_pow, hpow_split]; ring
  have hsum_fubini := integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hptwise : EqOn (fun s : ℝ ↦ ∑' k : ℕ, F k s)
      (fun s : ℝ ↦ Complex.exp (Complex.I * ((s * x : ℝ) : ℂ) - w * ((s ^ α : ℝ) : ℂ)))
      (Ioi (0 : ℝ)) := by
    intro s _
    have hexp : Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) =
        ∑' k : ℕ, (Complex.I * ((s * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      refine tsum_congr fun k ↦ ?_
      simp [div_eq_mul_inv, mul_comm]
    have hcongr : (fun k : ℕ ↦ F k s) =
        fun k : ℕ ↦ ((Complex.I * ((s * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) *
          Complex.exp (-w * ((s ^ α : ℝ) : ℂ)) := by
      ext k
      dsimp only [F]
      rw [Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_mul]
      ring
    dsimp only
    rw [hcongr, tsum_mul_right, ← hexp, ← Complex.exp_add]
    congr 1; ring
  have hint_total :
      IntegrableOn (fun s : ℝ ↦ Complex.exp (Complex.I * ((s * x : ℝ) : ℂ) - w * ((s ^ α : ℝ) : ℂ)))
        (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_neg_mul_rpow_Ioi hα_pos (div_pos hε hα_pos)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    rw [Complex.norm_exp, sub_eq_add_neg, Complex.add_re, mul_comm Complex.I,
      Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add, ← neg_mul, hre_exp]
  have hre_int :
      (∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α)) =
      (∫ s in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((s * x : ℝ) : ℂ) - w * ((s ^ α : ℝ) : ℂ))).re := by
    simp only [← RCLike.re_eq_complex_re, ← integral_re hint_total]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hexp_arg : Complex.I * ((s * x : ℝ) : ℂ) - w * ((s ^ α : ℝ) : ℂ) =
        ((-ε * s ^ α / α : ℝ) : ℂ) + ((s * x + s ^ α / α : ℝ) : ℂ) * Complex.I := by
      dsimp only [w]; push_cast; ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero]
    ring
  have hsum_int : Summable fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), F k s :=
    Summable.of_norm_bounded hF_sum_norm fun k ↦ norm_integral_le_integral_norm _
  rw [hre_int, ← setIntegral_congr_fun measurableSet_Ioi hptwise, ← hsum_fubini,
    Complex.re_tsum hsum_int]
  exact tsum_congr fun k ↦ by rw [hterm k]

private lemma term_limit_re_eq {α : ℝ} (hα : 1 < α) (x : ℝ) (k : ℕ) :
    (((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
      ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
      ((-Complex.I / (α : ℂ)) ^ (-(((k : ℝ) + 1) / α) : ℂ))).re =
    (α ^ ((α - 1) / α))⁻¹ *
      ((x ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
        Real.Gamma (((k : ℝ) + 1) / α) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) := by
  have hα_pos : 0 < α := by linarith
  have hIk : Complex.I ^ k = Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) := by
    calc Complex.I ^ k
        = (Complex.exp ((Real.pi : ℂ) / 2 * Complex.I)) ^ k := by
            rw [Complex.exp_pi_div_two_mul_I]
      _ = Complex.exp ((k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I)) := by
            rw [← Complex.exp_nat_mul]
      _ = Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) := by
            congr 1; push_cast; ring
  have hI_pow : (Complex.I * (x : ℂ)) ^ k =
      ((x ^ k : ℝ) : ℂ) * Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) := by
    rw [mul_pow, Complex.ofReal_pow, mul_comm (Complex.I ^ k), hIk]
  have hbase_eq : -Complex.I / (α : ℂ) = ((α⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
    rw [div_eq_mul_inv, Complex.ofReal_inv, mul_comm]
  have harg : (((α⁻¹ : ℝ) : ℂ)).arg + (-Complex.I).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr hα_pos.le), Complex.arg_neg_I, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne1 : (((α⁻¹ : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hα_pos.ne')
  have hne2 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  let p : ℝ := ((k : ℝ) + 1) / α
  have hcpow : (-Complex.I / (α : ℂ)) ^ (-(((k : ℝ) + 1) / α) : ℂ) =
      ((α ^ p : ℝ) : ℂ) * Complex.exp (((Real.pi * p / 2 : ℝ) : ℂ) * Complex.I) := by
    have hcast : (-(((k : ℝ) + 1) / α) : ℂ) = ((-p : ℝ) : ℂ) := by dsimp only [p]; push_cast; rfl
    rw [hcast, hbase_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero hne1 hne2),
      Complex.log_mul hne1 hne2 harg, ← Complex.ofReal_log (inv_nonneg.mpr hα_pos.le),
      Real.log_inv, Complex.log_neg_I, add_mul, Complex.exp_add]
    have h1 : Complex.exp (((-Real.log α : ℝ) : ℂ) * ((-p : ℝ) : ℂ)) = ((α ^ p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, neg_mul_neg, Real.rpow_def_of_pos hα_pos,
        mul_comm]
    have h2 : Complex.exp ((-(Real.pi / 2) * Complex.I) * ((-p : ℝ) : ℂ)) =
        Complex.exp (((Real.pi * p / 2 : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2]
  rw [hI_pow, hcpow]
  have hprod :
      (((x ^ k : ℝ) : ℂ) * Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) /
        (k.factorial : ℂ)) *
        ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
        (((α ^ p : ℝ) : ℂ) * Complex.exp (((Real.pi * p / 2 : ℝ) : ℂ) * Complex.I)) =
      (((x ^ k / (k.factorial : ℝ) * (Real.Gamma p / α) * α ^ p : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) * Real.pi / 2 + Real.pi * p / 2 : ℝ) : ℂ) * Complex.I)) := by
    have hexp_mul :
        Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) *
          Complex.exp (((Real.pi * p / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((k : ℝ) * Real.pi / 2 + Real.pi * p / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [p] at hexp_mul ⊢
    calc (((x ^ k : ℝ) : ℂ) * Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) /
            (k.factorial : ℂ)) *
          ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
          (((α ^ (((k : ℝ) + 1) / α) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * (((k : ℝ) + 1) / α) / 2 : ℝ) : ℂ) * Complex.I))
        = (((x ^ k : ℝ) : ℂ) / (k.factorial : ℂ) *
            ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
            ((α ^ (((k : ℝ) + 1) / α) : ℝ) : ℂ)) *
          (Complex.exp (((k : ℝ) * Real.pi / 2 : ℝ) * Complex.I) *
            Complex.exp (((Real.pi * (((k : ℝ) + 1) / α) / 2 : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (((x ^ k / (k.factorial : ℝ) *
              (Real.Gamma (((k : ℝ) + 1) / α) / α) * α ^ (((k : ℝ) + 1) / α) : ℝ) : ℂ) *
            Complex.exp ((((k : ℝ) * Real.pi / 2 +
              Real.pi * (((k : ℝ) + 1) / α) / 2 : ℝ) : ℂ) * Complex.I)) := by
          rw [hexp_mul]; push_cast; rfl
  rw [hprod, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, mul_zero, sub_zero, zero_mul, add_zero]
  have htrig : Real.cos ((k : ℝ) * Real.pi / 2 + Real.pi * p / 2) =
      Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
    have hang : (k : ℝ) * Real.pi / 2 + Real.pi * p / 2 =
        Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α) - Real.pi / 2 := by
      dsimp only [p]
      field_simp [hα_pos.ne']
      ring
    rw [hang, Real.cos_sub_pi_div_two]
  have hpow_α : α⁻¹ * α ^ p = (α ^ ((α - 1) / α))⁻¹ * α ^ ((k : ℝ) / α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hα_pos, ← Real.rpow_neg hα_pos.le,
      ← Real.rpow_add hα_pos]
    congr 1
    dsimp only [p]
    field_simp [hα_pos.ne']
    ring
  dsimp only [p] at hpow_α ⊢
  rw [htrig]
  calc x ^ k / (k.factorial : ℝ) * (Real.Gamma (((k : ℝ) + 1) / α) / α) *
        α ^ (((k : ℝ) + 1) / α) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))
      = (x ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α) *
          (α⁻¹ * α ^ (((k : ℝ) + 1) / α)) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by ring
    _ = (α ^ ((α - 1) / α))⁻¹ *
          ((x ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
            Real.Gamma (((k : ℝ) + 1) / α) *
            Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) := by
        rw [hpow_α]; ring

/-- Power series representation of the generalized Airy function for `1 < α` and `x : ℝ`:
$$\mathrm{Ai}_\alpha(x) = \frac{1}{\pi \alpha^{(\alpha - 1)/\alpha}} \sum_{k=0}^\infty
  \frac{x^k \alpha^{k/\alpha}}{k!} \Gamma\!\left(\frac{k + 1}{\alpha}\right)
  \sin\!\left(\pi \frac{(k + 1)(\alpha + 1)}{2\alpha}\right).$$ -/
theorem fractionalAiry_eq_tsum {α : ℝ} (hα : 1 < α) (x : ℝ) :
    fractionalAiry α x =
      (Real.pi * α ^ ((α - 1) / α))⁻¹ *
        ∑' k : ℕ,
          (x ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
            Real.Gamma (((k : ℝ) + 1) / α) *
            Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  let f : ℝ → ℕ → ℝ := fun ε k ↦
    (((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
      ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
      ((((ε : ℂ) - Complex.I) / (α : ℂ)) ^ (-(((k : ℝ) + 1) / α) : ℂ))).re
  let g : ℕ → ℝ := fun k ↦
    (((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
      ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
      ((-Complex.I / (α : ℂ)) ^ (-(((k : ℝ) + 1) / α) : ℂ))).re
  let bound : ℕ → ℝ := fun k ↦
    (α ^ ((α - 1) / α))⁻¹ *
      (((|x| * α ^ (1 / α)) ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α))
  have hbound_sum : Summable bound :=
    (summable_rpow_div_factorial_mul_gamma hα
      (mul_nonneg (abs_nonneg x) (Real.rpow_nonneg hα_pos.le _))).mul_left _
  have htend_k (k : ℕ) : Tendsto (fun ε : ℝ ↦ f ε k) (𝓝[>] 0) (𝓝 (g k)) := by
    have hw_tend : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) - Complex.I) / (α : ℂ))
        (𝓝[>] 0) (𝓝 (-Complex.I / (α : ℂ))) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (h0.sub tendsto_const_nhds).div_const (α : ℂ)
    have hslit : -Complex.I / (α : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      refine Or.inr ?_
      rw [Complex.div_ofReal_im, Complex.neg_im, Complex.I_im]
      exact div_ne_zero (by norm_num) hα_pos.ne'
    have hcpow_tend :=
      (continuousAt_cpow_const hslit (b := (-(((k : ℝ) + 1) / α) : ℂ))).tendsto.comp hw_tend
    exact (Complex.continuous_re.tendsto _).comp
      (hcpow_tend.const_mul (((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
        ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ)))
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ℕ, ‖f ε k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) k
    let w : ℂ := ((ε : ℂ) - Complex.I) / (α : ℂ)
    have hw_ne : w ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im,
        Complex.zero_im] at him
      exact div_ne_zero (by norm_num) hα_pos.ne' him
    have hw_norm : α⁻¹ ≤ ‖w‖ := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, div_eq_mul_inv]
      refine le_mul_of_one_le_left (inv_nonneg.mpr hα_pos.le) ?_
      have hsq : (1 : ℝ) ≤ ‖(ε : ℂ) - Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
          Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, mul_neg, mul_one, neg_neg]
        nlinarith
      nlinarith [norm_nonneg ((ε : ℂ) - Complex.I)]
    have hcpow_norm : ‖w ^ (-(((k : ℝ) + 1) / α) : ℂ)‖ ≤ α ^ (((k : ℝ) + 1) / α) := by
      have hcast : (-(((k : ℝ) + 1) / α) : ℂ) = ((-(((k : ℝ) + 1) / α) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, norm_cpow_ofReal_eq hw_ne]
      calc ‖w‖ ^ (-(((k : ℝ) + 1) / α))
          ≤ (α⁻¹) ^ (-(((k : ℝ) + 1) / α)) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hα_pos) hw_norm
              (neg_nonpos.mpr (by positivity))
        _ = α ^ (((k : ℝ) + 1) / α) := by
            rw [Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le, neg_neg]
    calc ‖f ε k‖
        ≤ ‖((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) *
            ((Real.Gamma (((k : ℝ) + 1) / α) / α : ℝ) : ℂ) *
            (w ^ (-(((k : ℝ) + 1) / α) : ℂ))‖ := Complex.abs_re_le_norm _
      _ = (|x| ^ k / (k.factorial : ℝ)) * (Real.Gamma (((k : ℝ) + 1) / α) / α) *
            ‖w ^ (-(((k : ℝ) + 1) / α) : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le hα_pos.le)]
      _ ≤ (|x| ^ k / (k.factorial : ℝ)) * (Real.Gamma (((k : ℝ) + 1) / α) / α) *
            α ^ (((k : ℝ) + 1) / α) := by
          gcongr
      _ = bound k := by
          dsimp only [bound]
          have hpow_α : α⁻¹ * α ^ (((k : ℝ) + 1) / α) =
              (α ^ ((α - 1) / α))⁻¹ * α ^ ((k : ℝ) / α) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hα_pos, ← Real.rpow_neg hα_pos.le,
              ← Real.rpow_add hα_pos]
            congr 1; field_simp [hα_pos.ne']; ring
          rw [mul_pow, ← Real.rpow_mul_natCast hα_pos.le, one_div_mul_eq_div]
          calc (|x| ^ k / (k.factorial : ℝ)) * (Real.Gamma (((k : ℝ) + 1) / α) / α) *
                α ^ (((k : ℝ) + 1) / α)
              = (|x| ^ k / (k.factorial : ℝ)) * Real.Gamma (((k : ℝ) + 1) / α) *
                  (α⁻¹ * α ^ (((k : ℝ) + 1) / α)) := by ring
            _ = (α ^ ((α - 1) / α))⁻¹ *
                  (((|x| ^ k * α ^ ((k : ℝ) / α)) / (k.factorial : ℝ)) *
                    Real.Gamma (((k : ℝ) + 1) / α)) := by rw [hpow_α]; ring
  have htsum_tend := tendsto_tsum_of_dominated_convergence hbound_sum htend_k hdom
  have htsum_tend' :
      Tendsto (fun ε : ℝ ↦
        ∫ s in Ioi (0 : ℝ), Real.exp (-ε * s ^ α / α) * Real.cos (s * x + s ^ α / α))
        (𝓝[>] 0) (𝓝 (∑' k : ℕ, g k)) := by
    refine htsum_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integral_exp_neg_cos_eq_tsum hα hε x).symm
  have heq_pi : Real.pi * fractionalAiry α x = ∑' k : ℕ, g k :=
    tendsto_nhds_unique (tendsto_integral_exp_neg_cos_fractionalAiry hα x) htsum_tend'
  have hg_eq : ∑' k : ℕ, g k =
      (α ^ ((α - 1) / α))⁻¹ *
        ∑' k : ℕ,
          (x ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ)) *
            Real.Gamma (((k : ℝ) + 1) / α) *
            Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ term_limit_re_eq hα x k
  rw [show fractionalAiry α x = (Real.pi)⁻¹ * (Real.pi * fractionalAiry α x) by
      rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul],
    heq_pi, hg_eq, ← mul_assoc, ← mul_inv]

/-- Value of $\mathrm{Ai}_\alpha(0)$ for $1 < \alpha$:
$$\mathrm{Ai}_\alpha(0) = \frac{\Gamma(1/\alpha)}{\pi \alpha^{(\alpha - 1)/\alpha}}
  \cos\!\left(\frac{\pi}{2\alpha}\right).$$ -/
theorem fractionalAiry_zero {α : ℝ} (hα : 1 < α) :
    fractionalAiry α 0 =
      (Real.pi * α ^ ((α - 1) / α))⁻¹ * Real.Gamma (1 / α) * Real.cos (Real.pi / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  rw [fractionalAiry_eq_tsum hα 0, tsum_eq_single 0]
  · simp only [pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add]
    have hsin : Real.sin (Real.pi * (1 * (α + 1)) / (2 * α)) = Real.cos (Real.pi / (2 * α)) := by
      have hang : Real.pi * (1 * (α + 1)) / (2 * α) = Real.pi / (2 * α) + Real.pi / 2 := by
        field_simp [hα_pos.ne']; ring
      rw [hang, Real.sin_add_pi_div_two]
    rw [hsin]; ring
  · intro k hk
    simp [zero_pow hk]

/-! ### Specialization $\alpha = 3$ to the Classical Airy Function $\mathrm{Ai}(x)$ -/

private lemma triple_factorial_eq (n : ℕ) :
    ((3 * n).factorial : ℝ) =
      (3 : ℝ) ^ (3 * n) * (n.factorial : ℝ) *
        (∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 3)) *
        (∏ j ∈ Finset.range n, ((j : ℝ) + 2 / 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by ring
    rw [hsucc, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    rw [ih]
    ring

private lemma gamma_nat_add_eq_prod {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma ((n : ℝ) + a) = (∏ j ∈ Finset.range n, ((j : ℝ) + a)) * Real.Gamma a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ,
      show (n : ℝ) + 1 + a = ((n : ℝ) + a) + 1 by ring,
      Real.Gamma_add_one (by positivity : (n : ℝ) + a ≠ 0), ih]
    ring

private lemma gamma_one_third_mul_gamma_two_third :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [href]; field_simp [hsq3]

private def natProdFinThreeEquiv : ℕ × Fin 3 ≃ ℕ where
  toFun p := 3 * p.1 + p.2.1
  invFun k := ⟨k / 3, ⟨k % 3, Nat.mod_lt k (by norm_num)⟩⟩
  left_inv := by
    rintro ⟨n, ⟨i, hi⟩⟩
    ext <;> dsimp only <;> omega
  right_inv k := by
    dsimp only
    omega

private lemma cancel_triple_even {x3 p3 p3n F P1 P2 G1 G2 sq3 pi' c23 : ℝ}
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hG1 : G1 ≠ 0) (hG2 : G2 ≠ 0) (hF : F ≠ 0)
    (hsq3 : sq3 ≠ 0) (hpi : pi' ≠ 0) (hG : G1 * G2 = 2 * pi' / sq3) :
    (pi' * c23⁻¹)⁻¹ *
      ((x3 * p3 / (p3n * F * P1 * P2)) * (P1 * G1) * (sq3 / 2)) =
    c23 * ((x3 * (p3 / p3n)) / (F * (P2 * G2))) := by
  have h1 : (pi' * c23⁻¹)⁻¹ * ((x3 * p3 / (p3n * F * P1 * P2)) * (P1 * G1) * (sq3 / 2)) =
      c23 * ((x3 * (p3 / p3n)) / (F * (P2 * G2))) * ((G1 * G2) * sq3 / (2 * pi')) := by
    field_simp [hP1, hP2, hG1, hG2, hF, hpi]
  rw [h1, hG]
  have h2 : (2 * pi' / sq3) * sq3 / (2 * pi') = 1 := by field_simp [hsq3, hpi]
  rw [h2, mul_one]

private lemma cancel_triple_odd {x3 x p3 p3n n13 F P1 P2 G1 G2 sq3 pi' c23 c13 c43 : ℝ}
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hn13 : n13 ≠ 0) (hG1 : G1 ≠ 0) (hG2 : G2 ≠ 0)
    (hF : F ≠ 0) (hsq3 : sq3 ≠ 0) (hpi : pi' ≠ 0)
    (hG : G1 * G2 = 2 * pi' / sq3) (hc : c23 * c13 / 3 = c43) :
    (pi' * c23⁻¹)⁻¹ *
      (((x3 * x) * (p3 * c13) / (3 * n13 * (p3n * F * P1 * P2))) * (P2 * G2) * (-(sq3 / 2))) =
    -(c43 * x * ((x3 * (p3 / p3n)) / (F * (P1 * n13 * G1)))) := by
  have h1 : (pi' * c23⁻¹)⁻¹ *
      (((x3 * x) * (p3 * c13) / (3 * n13 * (p3n * F * P1 * P2))) * (P2 * G2) * (-(sq3 / 2))) =
      -((c23 * c13 / 3) * x * ((x3 * (p3 / p3n)) / (F * (P1 * n13 * G1))) *
        ((G1 * G2) * sq3 / (2 * pi'))) := by
    field_simp [hP1, hP2, hn13, hG1, hG2, hF, hpi]
  rw [h1, hc, hG]
  have h2 : (2 * pi' / sq3) * sq3 / (2 * pi') = 1 := by field_simp [hsq3, hpi]
  rw [h2, mul_one]

private lemma fractionalAiry_three_term_zero_mod (x : ℝ) (n : ℕ) :
    (Real.pi * (3 : ℝ) ^ (((3 : ℝ) - 1) / 3))⁻¹ *
      ((x ^ (3 * n) * (3 : ℝ) ^ (((3 * n : ℕ) : ℝ) / 3) / ((3 * n).factorial : ℝ)) *
        Real.Gamma ((((3 * n : ℕ) : ℝ) + 1) / 3) *
        Real.sin (Real.pi * ((((3 * n : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3))) =
    (3 : ℝ) ^ (-2 / 3 : ℝ) * ((x ^ 3 / 9) ^ n / ((n.factorial : ℝ) * Real.Gamma (2 / 3 + n))) := by
  have hsin :
      Real.sin (Real.pi * ((((3 * n : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3)) = Real.sqrt 3 / 2 := by
    have hang : Real.pi * ((((3 * n : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3) =
        2 * Real.pi / 3 + (n : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hang, Real.sin_add_nat_mul_two_pi,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hrpow_n : (3 : ℝ) ^ (((3 * n : ℕ) : ℝ) / 3) = (3 : ℝ) ^ n := by
    have hdiv : (((3 * n : ℕ) : ℝ) / 3) = (n : ℝ) := by push_cast; ring
    rw [hdiv, Real.rpow_natCast]
  have hG_arg : (((3 * n : ℕ) : ℝ) + 1) / 3 = (n : ℝ) + 1 / 3 := by push_cast; ring
  have hG2_arg : 2 / 3 + (n : ℝ) = (n : ℝ) + 2 / 3 := by ring
  have h3_neg : (3 : ℝ) ^ (((3 : ℝ) - 1) / 3) = ((3 : ℝ) ^ (-2 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; norm_num
  have h3_pow : (3 : ℝ) ^ n / (3 : ℝ) ^ (3 * n) = (1 / 9 : ℝ) ^ n := by
    rw [show 3 * n = n + 2 * n by ring, pow_add, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num,
      ← div_div, div_self (pow_ne_zero n (by norm_num : (3 : ℝ) ≠ 0)), one_div_pow]
  rw [hsin, hrpow_n, hG_arg, hG2_arg, h3_neg, triple_factorial_eq n,
    gamma_nat_add_eq_prod (by norm_num : (0 : ℝ) < 1 / 3) n,
    gamma_nat_add_eq_prod (by norm_num : (0 : ℝ) < 2 / 3) n,
    show x ^ (3 * n) = (x ^ 3) ^ n by rw [pow_mul]]
  rw [cancel_triple_even
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity)
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (by positivity) Real.pi_ne_zero gamma_one_third_mul_gamma_two_third,
    h3_pow, ← mul_pow, ← div_eq_mul_one_div]

private lemma fractionalAiry_three_term_one_mod (x : ℝ) (n : ℕ) :
    (Real.pi * (3 : ℝ) ^ (((3 : ℝ) - 1) / 3))⁻¹ *
      ((x ^ (3 * n + 1) * (3 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 3) / ((3 * n + 1).factorial : ℝ)) *
        Real.Gamma ((((3 * n + 1 : ℕ) : ℝ) + 1) / 3) *
        Real.sin (Real.pi * ((((3 * n + 1 : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3))) =
    -((3 : ℝ) ^ (-4 / 3 : ℝ) * x *
      ((x ^ 3 / 9) ^ n / ((n.factorial : ℝ) * Real.Gamma (4 / 3 + n)))) := by
  have hsin :
      Real.sin (Real.pi * ((((3 * n + 1 : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3)) =
        -(Real.sqrt 3 / 2) := by
    have hang : Real.pi * ((((3 * n + 1 : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3) =
        (Real.pi / 3 + Real.pi) + (n : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hang, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
  have hrpow_n : (3 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 3) = (3 : ℝ) ^ n * (3 : ℝ) ^ (1 / 3 : ℝ) := by
    have hdiv : (((3 * n + 1 : ℕ) : ℝ) / 3) = (n : ℝ) + (1 / 3 : ℝ) := by push_cast; ring
    rw [hdiv, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
  have hfac_succ : ((3 * n + 1).factorial : ℝ) =
      3 * ((n : ℝ) + 1 / 3) * ((3 * n).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast; ring
  have hG_arg : (((3 * n + 1 : ℕ) : ℝ) + 1) / 3 = (n : ℝ) + 2 / 3 := by push_cast; ring
  have hG4_arg : 4 / 3 + (n : ℝ) = (n + 1 : ℕ) + (1 / 3 : ℝ) := by push_cast; ring
  have h3_neg : (3 : ℝ) ^ (((3 : ℝ) - 1) / 3) = ((3 : ℝ) ^ (-2 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; norm_num
  have h3_43 : (3 : ℝ) ^ (-2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) / 3 = (3 : ℝ) ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1; norm_num
  have h3_pow : (3 : ℝ) ^ n / (3 : ℝ) ^ (3 * n) = (1 / 9 : ℝ) ^ n := by
    rw [show 3 * n = n + 2 * n by ring, pow_add, pow_mul, show (3 : ℝ) ^ 2 = 9 by norm_num,
      ← div_div, div_self (pow_ne_zero n (by norm_num : (3 : ℝ) ≠ 0)), one_div_pow]
  rw [hsin, hrpow_n, hfac_succ, hG_arg, hG4_arg, h3_neg, triple_factorial_eq n,
    gamma_nat_add_eq_prod (by norm_num : (0 : ℝ) < 2 / 3) n,
    gamma_nat_add_eq_prod (by norm_num : (0 : ℝ) < 1 / 3) (n + 1),
    Finset.prod_range_succ,
    show x ^ (3 * n + 1) = (x ^ 3) ^ n * x by rw [pow_succ, pow_mul]]
  rw [cancel_triple_odd
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity)
    (by positivity)
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (by positivity) Real.pi_ne_zero gamma_one_third_mul_gamma_two_third h3_43,
    h3_pow, ← mul_pow, ← div_eq_mul_one_div]

private lemma fractionalAiry_three_term_two_mod (x : ℝ) (n : ℕ) :
    (Real.pi * (3 : ℝ) ^ (((3 : ℝ) - 1) / 3))⁻¹ *
      ((x ^ (3 * n + 2) * (3 : ℝ) ^ (((3 * n + 2 : ℕ) : ℝ) / 3) / ((3 * n + 2).factorial : ℝ)) *
        Real.Gamma ((((3 * n + 2 : ℕ) : ℝ) + 1) / 3) *
        Real.sin (Real.pi * ((((3 * n + 2 : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3))) = 0 := by
  have hsin : Real.sin (Real.pi * ((((3 * n + 2 : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3)) = 0 := by
    have hang : Real.pi * ((((3 * n + 2 : ℕ) : ℝ) + 1) * (3 + 1)) / (2 * 3) =
        ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [hang, Real.sin_nat_mul_pi]
  rw [hsin, mul_zero, mul_zero]

/-- Value of $\mathrm{Ai}_3(0)$ matching the classical Airy value `Real.airyAi 0`. -/
theorem fractionalAiry_three_zero : fractionalAiry 3 0 = Real.airyAi 0 := by
  rw [Real.airyAi_zero]
  have h0 := fractionalAiry_three_term_zero_mod 0 0
  simp only [mul_zero, add_zero, pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, zero_add] at h0
  rw [fractionalAiry_eq_tsum (by norm_num : (1 : ℝ) < 3) 0, tsum_eq_single 0]
  · simpa [div_eq_mul_inv] using h0
  · intro k hk
    simp [zero_pow hk]

/-- Identification of the order-`3` generalized Airy function $\mathrm{Ai}_3(x)$ with the
classical Airy function of the first kind `Real.airyAi x` for all `x : ℝ`. -/
theorem fractionalAiry_three_eq_airyAi (x : ℝ) : fractionalAiry 3 x = Real.airyAi x := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  let a : ℕ → ℝ := fun k ↦
    (Real.pi * (3 : ℝ) ^ (((3 : ℝ) - 1) / 3))⁻¹ *
      ((x ^ k * (3 : ℝ) ^ ((k : ℝ) / 3) / (k.factorial : ℝ)) *
        Real.Gamma (((k : ℝ) + 1) / 3) *
        Real.sin (Real.pi * (((k : ℝ) + 1) * (3 + 1)) / (2 * 3)))
  have ha_sum : Summable a := (summable_fractionalAiry_term h3 x).mul_left _
  have haprod_sum : Summable (fun p : ℕ × Fin 3 ↦ a (natProdFinThreeEquiv p)) :=
    natProdFinThreeEquiv.summable_iff.mpr ha_sum
  rw [fractionalAiry_eq_tsum h3 x, ← tsum_mul_left, (Real.hasSum_airyAi_gamma x).tsum_eq.symm]
  change ∑' k : ℕ, a k = _
  rw [← natProdFinThreeEquiv.tsum_eq a, haprod_sum.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_three]
  dsimp only [natProdFinThreeEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two, a]
  rw [add_zero, fractionalAiry_three_term_zero_mod, fractionalAiry_three_term_one_mod,
    fractionalAiry_three_term_two_mod]
  ring

/-! ### Symmetric Fractional Airy Kernel $u_{2\alpha}(x, t)$ -/

/-- Symmetric fractional Airy pseudo-density kernel:
$$u_{2\alpha}(x, t) = \frac{1}{2 (\alpha t)^{1/\alpha}}
  \left[\mathrm{Ai}_\alpha\!\left(\frac{x}{(\alpha t)^{1/\alpha}}\right) +
    \mathrm{Ai}_\alpha\!\left(-\frac{x}{(\alpha t)^{1/\alpha}}\right)\right].$$ -/
def symmetricFractionalAiryKernel (α x t : ℝ) : ℝ :=
  (2 * (α * t) ^ (1 / α))⁻¹ *
    (fractionalAiry α (x / (α * t) ^ (1 / α)) +
      fractionalAiry α (-x / (α * t) ^ (1 / α)))

/-- Definitional unfolding of `symmetricFractionalAiryKernel`. -/
theorem symmetricFractionalAiryKernel_def (α x t : ℝ) :
    symmetricFractionalAiryKernel α x t =
      (2 * (α * t) ^ (1 / α))⁻¹ *
        (fractionalAiry α (x / (α * t) ^ (1 / α)) +
          fractionalAiry α (-x / (α * t) ^ (1 / α))) :=
  rfl

/-- Spatial symmetry $u_{2\alpha}(-x, t) = u_{2\alpha}(x, t)$. -/
theorem symmetricFractionalAiryKernel_neg (α x t : ℝ) :
    symmetricFractionalAiryKernel α (-x) t = symmetricFractionalAiryKernel α x t := by
  simp only [symmetricFractionalAiryKernel_def, neg_neg, add_comm]

private def natProdFinTwoEquiv : ℕ × Fin 2 ≃ ℕ where
  toFun p := 2 * p.1 + p.2.1
  invFun k := ⟨k / 2, ⟨k % 2, Nat.mod_lt k (by norm_num)⟩⟩
  left_inv := by
    rintro ⟨n, ⟨i, hi⟩⟩
    ext <;> dsimp only <;> omega
  right_inv k := by
    dsimp only
    omega

private lemma scaled_even_rpow_eq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) (k : ℕ) :
    (x / (α * t) ^ (1 / α)) ^ (2 * k) * α ^ (((2 * k : ℕ) : ℝ) / α) =
      (x / t ^ (1 / α)) ^ (2 * k) := by
  have hdiv_cast : (1 / α) * ((2 * k : ℕ) : ℝ) = (((2 * k : ℕ) : ℝ) / α) := one_div_mul_eq_div _ _
  have hα_ne : α ^ (((2 * k : ℕ) : ℝ) / α) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [Real.mul_rpow hα.le ht.le, div_pow, div_pow, mul_pow,
    ← Real.rpow_mul_natCast hα.le, hdiv_cast]
  calc x ^ (2 * k) / (α ^ (((2 * k : ℕ) : ℝ) / α) * (t ^ (1 / α)) ^ (2 * k)) *
        α ^ (((2 * k : ℕ) : ℝ) / α)
      = (x ^ (2 * k) / (t ^ (1 / α)) ^ (2 * k)) *
          (α ^ (((2 * k : ℕ) : ℝ) / α) * (α ^ (((2 * k : ℕ) : ℝ) / α))⁻¹) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = x ^ (2 * k) / (t ^ (1 / α)) ^ (2 * k) := by
        rw [mul_inv_cancel₀ hα_ne, mul_one]

/-- Summability of the even power series for `symmetricFractionalAiryKernel` when `1 < α`
and `0 < t`. -/
theorem summable_symmetricFractionalAiryKernel_term {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    Summable fun k : ℕ ↦
      (x / t ^ (1 / α)) ^ (2 * k) *
        (Real.Gamma ((2 * (k : ℝ) + 1) / α) / ((2 * k).factorial : ℝ)) *
        Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  have hsum_even :
      Summable fun k : ℕ ↦
        ((x / (α * t) ^ (1 / α)) ^ (2 * k) * α ^ (((2 * k : ℕ) : ℝ) / α) /
          ((2 * k).factorial : ℝ)) *
          Real.Gamma ((((2 * k : ℕ) : ℝ) + 1) / α) *
          Real.sin (Real.pi * ((((2 * k : ℕ) : ℝ) + 1) * (α + 1)) / (2 * α)) :=
    (summable_fractionalAiry_term hα (x / (α * t) ^ (1 / α))).comp_injective
      (mul_right_injective₀ (by norm_num))
  refine hsum_even.congr fun k ↦ ?_
  rw [scaled_even_rpow_eq hα_pos ht x k]
  push_cast
  ring

/-- Even power series representation of the symmetric fractional Airy kernel for `1 < α`,
`0 < t`, and `x : ℝ`:
$$u_{2\alpha}(x, t) = \frac{1}{\alpha \pi t^{1/\alpha}} \sum_{k=0}^\infty
  \left(\frac{x}{t^{1/\alpha}}\right)^{2k} \frac{\Gamma\!\left(\frac{2k + 1}{\alpha}\right)}{(2k)!}
  \sin\!\left(\pi \frac{(2k + 1)(\alpha + 1)}{2\alpha}\right).$$ -/
theorem symmetricFractionalAiryKernel_eq_tsum {α t : ℝ} (hα : 1 < α) (ht : 0 < t) (x : ℝ) :
    symmetricFractionalAiryKernel α x t =
      (α * Real.pi * t ^ (1 / α))⁻¹ *
        ∑' k : ℕ,
          (x / t ^ (1 / α)) ^ (2 * k) *
            (Real.Gamma ((2 * (k : ℝ) + 1) / α) / ((2 * k).factorial : ℝ)) *
            Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
  have hα_pos : 0 < α := by linarith
  let y : ℝ := x / (α * t) ^ (1 / α)
  let c : ℕ → ℝ := fun m ↦
    (α ^ ((m : ℝ) / α) / (m.factorial : ℝ)) *
      Real.Gamma (((m : ℝ) + 1) / α) *
      Real.sin (Real.pi * (((m : ℝ) + 1) * (α + 1)) / (2 * α))
  let term : ℕ → ℝ := fun m ↦ (y ^ m + (-y) ^ m) * c m
  have hs1 : Summable (fun m : ℕ ↦ y ^ m * c m) :=
    (summable_fractionalAiry_term hα y).congr fun m ↦ by dsimp only [c]; ring
  have hs2 : Summable (fun m : ℕ ↦ (-y) ^ m * c m) :=
    (summable_fractionalAiry_term hα (-y)).congr fun m ↦ by dsimp only [c]; ring
  have hterm_sum : Summable term :=
    (hs1.add hs2).congr fun m ↦ by dsimp only [term]; ring
  have hprod_sum : Summable (fun p : ℕ × Fin 2 ↦ term (natProdFinTwoEquiv p)) :=
    natProdFinTwoEquiv.summable_iff.mpr hterm_sum
  have hsum_even : ∑' m : ℕ, term m = ∑' k : ℕ, 2 * y ^ (2 * k) * c (2 * k) := by
    rw [← natProdFinTwoEquiv.tsum_eq term, hprod_sum.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_two]
    dsimp only [natProdFinTwoEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, term]
    rw [add_zero, Even.neg_pow (even_two_mul k), Odd.neg_pow ⟨k, rfl⟩]
    ring
  have hpref :
      (2 * (α * t) ^ (1 / α))⁻¹ * (Real.pi * α ^ ((α - 1) / α))⁻¹ * 2 =
        (α * Real.pi * t ^ (1 / α))⁻¹ := by
    have hα_split : α ^ ((α - 1) / α) * α ^ (1 / α) = α := by
      rw [← Real.rpow_add hα_pos]
      have hexp : (α - 1) / α + 1 / α = 1 := by field_simp [hα_pos.ne']; ring
      rw [hexp, Real.rpow_one]
    have hα_inv : (α ^ (1 / α))⁻¹ * (α ^ ((α - 1) / α))⁻¹ = α⁻¹ := by
      rw [← mul_inv, mul_comm, hα_split]
    rw [Real.mul_rpow hα_pos.le ht.le]
    calc (2 * ((α ^ (1 / α)) * (t ^ (1 / α))))⁻¹ * (Real.pi * α ^ ((α - 1) / α))⁻¹ * 2
        = ((α ^ (1 / α))⁻¹ * (α ^ ((α - 1) / α))⁻¹) * (Real.pi)⁻¹ * (t ^ (1 / α))⁻¹ *
            (2⁻¹ * 2) := by rw [mul_inv, mul_inv, mul_inv]; ring
      _ = α⁻¹ * (Real.pi)⁻¹ * (t ^ (1 / α))⁻¹ := by
            rw [hα_inv, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]
      _ = (α * Real.pi * t ^ (1 / α))⁻¹ := by
            rw [← mul_inv, ← mul_inv]
  have hsum12 :
      (∑' k : ℕ, y ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ) *
        Real.Gamma (((k : ℝ) + 1) / α) * Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) +
      (∑' k : ℕ, (-y) ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ) *
        Real.Gamma (((k : ℝ) + 1) / α) * Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) =
      ∑' m : ℕ, term m := by
    have hs1' :
        (∑' k : ℕ, y ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ) *
          Real.Gamma (((k : ℝ) + 1) / α) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) =
        ∑' m : ℕ, y ^ m * c m := tsum_congr fun m ↦ by dsimp only [c]; ring
    have hs2' :
        (∑' k : ℕ, (-y) ^ k * α ^ ((k : ℝ) / α) / (k.factorial : ℝ) *
          Real.Gamma (((k : ℝ) + 1) / α) *
          Real.sin (Real.pi * (((k : ℝ) + 1) * (α + 1)) / (2 * α))) =
        ∑' m : ℕ, (-y) ^ m * c m := tsum_congr fun m ↦ by dsimp only [c]; ring
    rw [hs1', hs2', ← hs1.tsum_add hs2]
    exact tsum_congr fun m ↦ by dsimp only [term]; ring
  have hfactor : (∑' k : ℕ, 2 * y ^ (2 * k) * c (2 * k)) =
      2 * ∑' k : ℕ, y ^ (2 * k) * c (2 * k) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [symmetricFractionalAiryKernel_def, show -x / (α * t) ^ (1 / α) = -y by dsimp only [y]; ring,
    fractionalAiry_eq_tsum hα y, fractionalAiry_eq_tsum hα (-y), ← mul_add, hsum12, hsum_even,
    hfactor, ← mul_assoc, ← mul_assoc, hpref]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hy_pow := scaled_even_rpow_eq hα_pos ht x k
  dsimp only [y, c]
  have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  calc (x / (α * t) ^ (1 / α)) ^ (2 * k) *
        (α ^ (((2 * k : ℕ) : ℝ) / α) / ((2 * k).factorial : ℝ) *
          Real.Gamma ((((2 * k : ℕ) : ℝ) + 1) / α) *
          Real.sin (Real.pi * ((((2 * k : ℕ) : ℝ) + 1) * (α + 1)) / (2 * α)))
      = ((x / (α * t) ^ (1 / α)) ^ (2 * k) * α ^ (((2 * k : ℕ) : ℝ) / α)) *
          (Real.Gamma ((2 * (k : ℝ) + 1) / α) / ((2 * k).factorial : ℝ)) *
          Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
          rw [h2k]; ring
    _ = (x / t ^ (1 / α)) ^ (2 * k) * (Real.Gamma ((2 * (k : ℝ) + 1) / α) /
          ((2 * k).factorial : ℝ)) *
          Real.sin (Real.pi * ((2 * (k : ℝ) + 1) * (α + 1)) / (2 * α)) := by
          rw [hy_pow]

end Papers.arxiv_2212_06913
