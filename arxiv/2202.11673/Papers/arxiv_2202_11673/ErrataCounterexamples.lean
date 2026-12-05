module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stan Tendijck, Jonathan Tawn, Philip
   Jonathan, "Extremal Characteristics of Conditional Models", arXiv:2202.11673 (v1),
   https://arxiv.org/abs/2202.11673, DOI: https://doi.org/10.1007/s10687-022-00453-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Compiled Discrepancies in `arXiv:2202.11673v1`

This module formalizes rigorous counterexamples on canonical real-analytic carriers to the three
compiled discrepancies in Section 2 of Stan Tendijck, Jonathan Tawn, and Philip Jonathan,
*Extremal characteristics of conditional models*
(`paper3_extremes.tex`, `arXiv:2202.11673v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Shrinking rescaled domain in Proposition 2 (,
   lines 342–351)**: On $I = [0, 1]$ with $k_0 = 1$, $g_n(x) = -x/(n+1)$, and $x_n^* = 0$, every
   literal hypothesis of Proposition 2 holds, yet the rescaled domain
   $\{y \in (-\delta, \delta) : x_n^* + y(-g_n'(x_n^*))^{-1} \in I\} = [0, (n+1)^{-1}) \cap
   (-\delta, \delta)$ shrinks to measure zero and the conclusion fails.
2. **Pointwise versus uniform curvature ratio in Proposition 2 (line 345)**: On $I = \mathbb{R}$
   with $k_0 = 2$ and $x_n^* = 0$, an explicit $C^\infty$ phase sequence $g_n$ with
   $g_n'(0) = 0$, $g_n''(0) = -1$, unique strict global maximum at $0$, and pointwise convergence
   $g_n''(x)/g_n''(0) \to 1 < 3/2$ for every $x \in \mathbb{R}$ still exhibits narrow curvature
   spikes whose total integral satisfies $\int_{\mathbb{R}} \mathrm{e}^{g_n(x)-g_n(0)}\,\mathrm{d}x
   \to 0$.
3. **Divergent integrand in Example 1 (line 365)**: For every integer $p \ge 1$, the printed
   integrand $y^{-1/p - 1}\mathrm{e}^{-y}$ has a non-integrable singularity at $0^+$ on
   $(0, \infty)$; the change of variables $y = n x^p$ yields $y^{1/p - 1}\mathrm{e}^{-y}$, whose
   integral equals $p\,\Gamma(1/p + 1)$.

## Main declarations

- `Papers.arxiv_2202_11673.erratum_prop2_shrinking_domain_counterexample`
- `Papers.arxiv_2202_11673.erratum_prop2_pointwise_vs_uniform_counterexample`
- `Papers.arxiv_2202_11673.erratum_example1_negative_exponent_diverges`
- `Papers.arxiv_2202_11673.example1_corrected_gamma_integral`
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2202_11673

/-! ### 1. Shrinking-Domain Counterexample to Literal Proposition 2 -/

private noncomputable def shrinkingDomainPhase (n : ℕ) (x : ℝ) : ℝ := -(x / (n + 1 : ℝ))

private lemma shrinkingDomainPhase_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (shrinkingDomainPhase n) (-((n + 1 : ℝ)⁻¹)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / (n + 1 : ℝ))) (-(1 / (n + 1 : ℝ))) x :=
    ((hasDerivAt_id x).div_const (n + 1 : ℝ)).neg
  unfold shrinkingDomainPhase
  simpa [one_div] using h1

private lemma shrinkingDomainPhase_contDiffOn (n : ℕ) :
    ContDiffOn ℝ 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) := by
  have h : ContDiff ℝ 1 (fun x : ℝ ↦ -(x / (n + 1 : ℝ))) :=
    (contDiff_id.div_const (n + 1 : ℝ)).neg
  exact h.contDiffOn

private lemma shrinkingDomainPhase_strictMax (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ 0) :
    shrinkingDomainPhase n x < shrinkingDomainPhase n 0 := by
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1 hne.symm
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  simp only [shrinkingDomainPhase, zero_div, neg_zero, Left.neg_neg_iff]
  exact div_pos hx_pos hn_pos

private lemma shrinkingDomainPhase_iteratedDerivWithin_one (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) x =
      -((n + 1 : ℝ)⁻¹) := by
  rw [iteratedDerivWithin_one]
  exact (shrinkingDomainPhase_hasDerivAt n x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)

private lemma shrinkingDomainPhase_curvRatio_eq_one (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) x /
      iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) 0 = 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rw [shrinkingDomainPhase_iteratedDerivWithin_one n hx,
    shrinkingDomainPhase_iteratedDerivWithin_one n h0]
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hn_ne : -((n + 1 : ℝ)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hn_pos.ne')
  exact div_self hn_ne

private lemma shrinkingDomainPhase_curvRatio_le_one (n : ℕ) (x : ℝ) :
    iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1)
        (0 + x * (-iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) 0) ^
          (-(1 : ℝ) / (1 : ℝ))) /
      iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) 0 ≤ 1 := by
  set y : ℝ :=
    0 + x * (-iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) 0) ^
      (-(1 : ℝ) / (1 : ℝ))
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · exact (shrinkingDomainPhase_curvRatio_eq_one n hy).le
  · have hnotcl : y ∉ closure (Set.Icc (0 : ℝ) 1) := by
      rwa [closure_Icc]
    have hzero : iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) y = 0 := by
      rw [iteratedDerivWithin_one]
      exact derivWithin_zero_of_notMem_closure hnotcl
    rw [hzero, zero_div]
    exact zero_le_one

private lemma shrinkingDomainPhase_integral_tendsto_zero :
    Tendsto
      (fun n : ℕ ↦
        (∫ x in Set.Icc (0 : ℝ) 1,
          Real.exp (shrinkingDomainPhase n x - shrinkingDomainPhase n 0)) *
          (-iteratedDerivWithin 1 (shrinkingDomainPhase n) (Set.Icc (0 : ℝ) 1) 0))
      atTop (𝓝 0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hupper : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [shrinkingDomainPhase_iteratedDerivWithin_one n h0_mem, neg_neg]
    have hinv_nonneg : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    exact mul_nonneg
      (setIntegral_nonneg (μ := volume) measurableSet_Icc
        fun x _ ↦ (Real.exp_pos (shrinkingDomainPhase n x - shrinkingDomainPhase n 0)).le)
      hinv_nonneg
  · rw [shrinkingDomainPhase_iteratedDerivWithin_one n h0_mem, neg_neg]
    have hint_le :
        ∫ x in Set.Icc (0 : ℝ) 1,
          Real.exp (shrinkingDomainPhase n x - shrinkingDomainPhase n 0) ≤ 1 := by
      have hfin : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
      have hcont_on :
          ContinuousOn (fun x : ℝ ↦ Real.exp (shrinkingDomainPhase n x - shrinkingDomainPhase n 0))
            (Set.Icc (0 : ℝ) 1) :=
        Real.continuous_exp.comp_continuousOn
          ((shrinkingDomainPhase_contDiffOn n).continuousOn.sub continuousOn_const)
      calc ∫ x in Set.Icc (0 : ℝ) 1,
              Real.exp (shrinkingDomainPhase n x - shrinkingDomainPhase n 0)
          ≤ ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) := by
            refine setIntegral_mono_on hcont_on.integrableOn_Icc
              (integrableOn_const (hs := hfin.ne)) measurableSet_Icc fun x hx ↦ ?_
            rw [Real.exp_le_one_iff]
            rcases eq_or_ne x 0 with rfl | hne
            · simp
            · linarith [shrinkingDomainPhase_strictMax n hx hne]
        _ = 1 := by
            rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc]
            norm_num
    have hinv_nonneg : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    calc (∫ x in Set.Icc (0 : ℝ) 1,
            Real.exp (shrinkingDomainPhase n x - shrinkingDomainPhase n 0)) * (n + 1 : ℝ)⁻¹
        ≤ 1 * (n + 1 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hint_le hinv_nonneg
      _ = (n + 1 : ℝ)⁻¹ := one_mul _

/-- **Counterexample to Literal Proposition 2 (`paper3_extremes.tex:342–351`, Shrinking Domain).**
On $I = [0, 1]$ with $k_0 = 1$, $g_n(x) = -x/(n+1)$, and $x_n^* = 0$:
- $I$ is measurable, convex, and has positive Lebesgue measure;
- each $g_n \in C^1(I)$ attains a unique strict global maximum at $0 \in I$;
- $g_n'(0) = -(n+1)^{-1} < 0$, and the first-derivative ratio is identically $1 < 3/2$ on $I$
  (and bounded above by $1$ everywhere);
- yet $\left(\int_I \mathrm{e}^{g_n(x) - g_n(0)}\,\mathrm{d}x\right)(-g_n'(0)) \to 0$, so no
  uniform positive lower bound $C_1 > 0$ exists for large $n$. -/
theorem erratum_prop2_shrinking_domain_counterexample :
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let g : ℕ → ℝ → ℝ := fun n x ↦ -(x / (n + 1 : ℝ))
    MeasurableSet I ∧
    Convex ℝ I ∧
    0 < volume I ∧
    (∀ n : ℕ, ContDiffOn ℝ 1 (g n) I) ∧
    (∀ _n : ℕ, (0 : ℝ) ∈ I) ∧
    (∀ n : ℕ, ∀ x ∈ I, x ≠ 0 → g n x < g n 0) ∧
    (∀ n : ℕ, iteratedDerivWithin 1 (g n) I 0 < 0) ∧
    (∀ δ > 0, ∀ x ∈ Set.Ioo (-δ) δ,
      Tendsto
        (fun n : ℕ ↦
          iteratedDerivWithin 1 (g n) I
              (0 + x * (-iteratedDerivWithin 1 (g n) I 0) ^ (-(1 : ℝ) / (1 : ℝ))) /
            iteratedDerivWithin 1 (g n) I 0)
        atTop (𝓝 0) ∨
      ∀ n : ℕ,
        iteratedDerivWithin 1 (g n) I
            (0 + x * (-iteratedDerivWithin 1 (g n) I 0) ^ (-(1 : ℝ) / (1 : ℝ))) /
          iteratedDerivWithin 1 (g n) I 0 ≤ 1) ∧
    Tendsto
      (fun n : ℕ ↦
        (∫ x in I, Real.exp (g n x - g n 0)) * (-iteratedDerivWithin 1 (g n) I 0))
      atTop (𝓝 0) ∧
    ¬ ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N,
      C₁ ≤ (∫ x in I, Real.exp (g n x - g n 0)) * (-iteratedDerivWithin 1 (g n) I 0) := by
  intro I g
  have hg_eq : g = shrinkingDomainPhase := rfl
  rw [hg_eq]
  have h0_mem : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  refine ⟨measurableSet_Icc, convex_Icc 0 1, ?_, shrinkingDomainPhase_contDiffOn,
    fun _ ↦ h0_mem, fun n x hx hne ↦ shrinkingDomainPhase_strictMax n hx hne, fun n ↦ ?_,
    fun _ _ x _ ↦ Or.inr fun n ↦ shrinkingDomainPhase_curvRatio_le_one n x,
    shrinkingDomainPhase_integral_tendsto_zero, ?_⟩
  · rw [Real.volume_Icc]
    norm_num
  · rw [shrinkingDomainPhase_iteratedDerivWithin_one n h0_mem]
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    exact neg_lt_zero.mpr (inv_pos.mpr hn_pos)
  · rintro ⟨C₁, hC₁, N, hN⟩
    have hlim := shrinkingDomainPhase_integral_tendsto_zero
    have hge : ∀ᶠ n in atTop,
        C₁ ≤ (∫ x in I, Real.exp (shrinkingDomainPhase n x - shrinkingDomainPhase n 0)) *
          (-iteratedDerivWithin 1 (shrinkingDomainPhase n) I 0) :=
      (eventually_ge_atTop N).mono hN
    have hle : C₁ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hge
    linarith

/-! ### 2. Pointwise-vs-Uniform Curvature Counterexample to Literal Proposition 2 -/

private noncomputable def bumpHalfOne (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1 / 2) * expNegInvGlue (1 - t)

private lemma bumpHalfOne_contDiff : ContDiff ℝ 2 bumpHalfOne :=
  ((expNegInvGlue.contDiff (n := (2 : ℕ∞))).comp (contDiff_id.sub contDiff_const)).mul
    ((expNegInvGlue.contDiff (n := (2 : ℕ∞))).comp (contDiff_const.sub contDiff_id))

private lemma bumpHalfOne_nonneg (t : ℝ) : 0 ≤ bumpHalfOne t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private lemma bumpHalfOne_eq_zero_of_not_mem_Ioo {t : ℝ}
    (ht : t ∉ Set.Ioo (1 / 2 : ℝ) 1) : bumpHalfOne t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  dsimp only [bumpHalfOne]
  rcases ht with hle | hge
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hle), zero_mul]
  · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hge), mul_zero]

private lemma bumpHalfOne_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 1) : 0 < bumpHalfOne t :=
  mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr ht.1))
    (expNegInvGlue.pos_of_pos (sub_pos.mpr ht.2))

private lemma bumpHalfOne_integral_pos : 0 < ∫ t in (1 / 2 : ℝ)..1, bumpHalfOne t := by
  refine intervalIntegral.integral_pos (by norm_num : (1 / 2 : ℝ) < 1)
    bumpHalfOne_contDiff.continuous.continuousOn
    (fun t _ ↦ bumpHalfOne_nonneg t) ⟨3 / 4, ?_, ?_⟩
  · rw [Set.mem_Icc]
    norm_num
  · refine bumpHalfOne_pos_of_mem_Ioo ?_
    rw [Set.mem_Ioo]
    norm_num

private noncomputable def spikeCurvature (n : ℕ) (t : ℝ) : ℝ :=
  1 + Real.exp ((n : ℝ) ^ 2) *
    (bumpHalfOne ((n + 1 : ℝ) * t) + bumpHalfOne (-(n + 1 : ℝ) * t))

private lemma spikeCurvature_contDiff (n : ℕ) : ContDiff ℝ 2 (spikeCurvature n) :=
  contDiff_const.add (contDiff_const.mul
    ((bumpHalfOne_contDiff.comp (contDiff_const.mul contDiff_id)).add
      (bumpHalfOne_contDiff.comp (contDiff_const.mul contDiff_id))))

private lemma spikeCurvature_one_le (n : ℕ) (t : ℝ) : 1 ≤ spikeCurvature n t := by
  have hnonneg :
      0 ≤ Real.exp ((n : ℝ) ^ 2) *
        (bumpHalfOne ((n + 1 : ℝ) * t) + bumpHalfOne (-(n + 1 : ℝ) * t)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (bumpHalfOne_nonneg _) (bumpHalfOne_nonneg _))
  dsimp only [spikeCurvature]
  linarith

private lemma spikeCurvature_neg (n : ℕ) (t : ℝ) :
    spikeCurvature n (-t) = spikeCurvature n t := by
  dsimp only [spikeCurvature]
  simp only [mul_neg, neg_mul, neg_neg, add_comm]

private lemma spikeCurvature_zero (n : ℕ) : spikeCurvature n 0 = 1 := by
  have h0 : (0 : ℝ) ∉ Set.Ioo (1 / 2 : ℝ) 1 := by
    rw [Set.mem_Ioo]
    norm_num
  dsimp only [spikeCurvature]
  rw [mul_zero, mul_zero, bumpHalfOne_eq_zero_of_not_mem_Ioo h0, add_zero, mul_zero, add_zero]

private lemma spikeCurvature_tendsto_one (x : ℝ) :
    Tendsto (fun n : ℕ ↦ spikeCurvature n x) atTop (𝓝 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [spikeCurvature_zero]
  · have hx_abs : 0 < |x| := abs_pos.mpr hx
    have hev : ∀ᶠ n : ℕ in atTop, spikeCurvature n x = 1 := by
      refine (eventually_ge_atTop (⌈1 / |x|⌉₊ + 1)).mono fun n hn ↦ ?_
      have hn_ge : 1 / |x| ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / |x|⌉₊ ≤ n))
      have hprod : 1 ≤ (n + 1 : ℝ) * |x| := by
        have h1 : 1 ≤ (n : ℝ) * |x| := (div_le_iff₀ hx_abs).mp hn_ge
        nlinarith
      have hnot1 : (n + 1 : ℝ) * x ∉ Set.Ioo (1 / 2 : ℝ) 1 := by
        intro hmem
        have habs : |(n + 1 : ℝ) * x| < 1 := abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at habs
        linarith
      have hnot2 : -(n + 1 : ℝ) * x ∉ Set.Ioo (1 / 2 : ℝ) 1 := by
        intro hmem
        have habs : |-(n + 1 : ℝ) * x| < 1 := abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at habs
        linarith
      dsimp only [spikeCurvature]
      rw [bumpHalfOne_eq_zero_of_not_mem_Ioo hnot1, bumpHalfOne_eq_zero_of_not_mem_Ioo hnot2,
        add_zero, mul_zero, add_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private noncomputable def pointwiseCurvPhaseDeriv (n : ℕ) (x : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..x, spikeCurvature n t

private noncomputable def pointwiseCurvPhase (n : ℕ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, pointwiseCurvPhaseDeriv n s

private lemma pointwiseCurvPhaseDeriv_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (pointwiseCurvPhaseDeriv n) (-spikeCurvature n x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    ((spikeCurvature_contDiff n).continuous.intervalIntegrable 0 x)
    ((spikeCurvature_contDiff n).continuous.stronglyMeasurableAtFilter _ _)
    ((spikeCurvature_contDiff n).continuous.continuousAt)
  exact h.neg

private lemma pointwiseCurvPhaseDeriv_contDiff (n : ℕ) :
    ContDiff ℝ 1 (pointwiseCurvPhaseDeriv n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (pointwiseCurvPhaseDeriv_hasDerivAt n x).differentiableAt, ?_⟩
  have hderiv : deriv (pointwiseCurvPhaseDeriv n) = fun x ↦ -spikeCurvature n x :=
    funext fun x ↦ (pointwiseCurvPhaseDeriv_hasDerivAt n x).deriv
  rw [hderiv]
  exact (spikeCurvature_contDiff n).continuous.neg

private lemma pointwiseCurvPhase_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (pointwiseCurvPhase n) (pointwiseCurvPhaseDeriv n x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((pointwiseCurvPhaseDeriv_contDiff n).continuous.intervalIntegrable 0 x)
    ((pointwiseCurvPhaseDeriv_contDiff n).continuous.stronglyMeasurableAtFilter _ _)
    ((pointwiseCurvPhaseDeriv_contDiff n).continuous.continuousAt)

private lemma pointwiseCurvPhase_contDiff (n : ℕ) :
    ContDiff ℝ 2 (pointwiseCurvPhase n) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (pointwiseCurvPhase_hasDerivAt n x).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (pointwiseCurvPhase n) = pointwiseCurvPhaseDeriv n :=
    funext fun x ↦ (pointwiseCurvPhase_hasDerivAt n x).deriv
  rw [hderiv]
  exact pointwiseCurvPhaseDeriv_contDiff n

private lemma pointwiseCurvPhase_iteratedDeriv_one (n : ℕ) (x : ℝ) :
    iteratedDeriv 1 (pointwiseCurvPhase n) x = pointwiseCurvPhaseDeriv n x := by
  rw [iteratedDeriv_one]
  exact (pointwiseCurvPhase_hasDerivAt n x).deriv

private lemma pointwiseCurvPhase_iteratedDeriv_two (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (pointwiseCurvPhase n) x = -spikeCurvature n x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (pointwiseCurvPhase n) = pointwiseCurvPhaseDeriv n :=
    funext fun y ↦ (pointwiseCurvPhase_hasDerivAt n y).deriv
  rw [hderiv]
  exact (pointwiseCurvPhaseDeriv_hasDerivAt n x).deriv

private lemma pointwiseCurvPhaseDeriv_neg (n : ℕ) (x : ℝ) :
    pointwiseCurvPhaseDeriv n (-x) = -pointwiseCurvPhaseDeriv n x := by
  dsimp only [pointwiseCurvPhaseDeriv]
  have hcomp :
      ∫ t in (-x)..(0 : ℝ), spikeCurvature n (-t) = ∫ t in (0 : ℝ)..x, spikeCurvature n t := by
    have h := intervalIntegral.integral_comp_neg (fun t ↦ spikeCurvature n t) (a := -x) (b := 0)
    simp only [neg_zero, neg_neg] at h
    exact h
  simp_rw [spikeCurvature_neg] at hcomp
  rw [← intervalIntegral.integral_symm, hcomp, neg_neg]

private lemma pointwiseCurvPhase_neg (n : ℕ) (x : ℝ) :
    pointwiseCurvPhase n (-x) = pointwiseCurvPhase n x := by
  dsimp only [pointwiseCurvPhase]
  have hcomp :
      ∫ s in (-x)..(0 : ℝ), pointwiseCurvPhaseDeriv n (-s) =
        ∫ s in (0 : ℝ)..x, pointwiseCurvPhaseDeriv n s := by
    have h := intervalIntegral.integral_comp_neg (fun s ↦ pointwiseCurvPhaseDeriv n s)
      (a := -x) (b := 0)
    simp only [neg_zero, neg_neg] at h
    exact h
  simp_rw [pointwiseCurvPhaseDeriv_neg, intervalIntegral.integral_neg] at hcomp
  have hsymm :
      ∫ s in (0 : ℝ)..(-x), pointwiseCurvPhaseDeriv n s =
        -∫ s in (-x)..(0 : ℝ), pointwiseCurvPhaseDeriv n s :=
    intervalIntegral.integral_symm (-x) 0
  linarith

private lemma pointwiseCurvPhaseDeriv_nonpos_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    pointwiseCurvPhaseDeriv n x ≤ 0 := by
  dsimp only [pointwiseCurvPhaseDeriv]
  rw [neg_nonpos]
  exact intervalIntegral.integral_nonneg hx fun t _ ↦ by linarith [spikeCurvature_one_le n t]

private lemma pointwiseCurvPhaseDeriv_neg_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    pointwiseCurvPhaseDeriv n x < 0 := by
  dsimp only [pointwiseCurvPhaseDeriv]
  rw [neg_lt_zero]
  exact intervalIntegral.integral_pos hx (spikeCurvature_contDiff n).continuous.continuousOn
    (fun t _ ↦ by linarith [spikeCurvature_one_le n t])
    ⟨x / 2, ⟨by linarith, by linarith⟩, by linarith [spikeCurvature_one_le n (x / 2)]⟩

private lemma pointwiseCurvPhase_neg_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ s in (0 : ℝ)..x, pointwiseCurvPhaseDeriv n s < 0 := by
  have hcont_neg : Continuous (fun s : ℝ ↦ -pointwiseCurvPhaseDeriv n s) :=
    (pointwiseCurvPhaseDeriv_contDiff n).continuous.neg
  have hpos : 0 < ∫ s in (0 : ℝ)..x, (-pointwiseCurvPhaseDeriv n s) := by
    refine intervalIntegral.integral_pos hx hcont_neg.continuousOn
      (fun s hs ↦ neg_nonneg.mpr (pointwiseCurvPhaseDeriv_nonpos_of_nonneg n hs.1.le))
      ⟨x / 2, ⟨by linarith, by linarith⟩,
        neg_pos.mpr (pointwiseCurvPhaseDeriv_neg_of_pos n (by linarith))⟩
  rw [intervalIntegral.integral_neg] at hpos
  linarith

private lemma pointwiseCurvPhase_strictMax (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    pointwiseCurvPhase n x < pointwiseCurvPhase n 0 := by
  have h0 : pointwiseCurvPhase n 0 = 0 := intervalIntegral.integral_same
  rw [h0]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [← pointwiseCurvPhase_neg n x]
    exact pointwiseCurvPhase_neg_of_pos n (neg_pos.mpr hneg)
  · exact absurd rfl hx
  · exact pointwiseCurvPhase_neg_of_pos n hpos

private noncomputable def bumpMass : ℝ := ∫ t in (1 / 2 : ℝ)..1, bumpHalfOne t

private lemma bumpMass_pos : 0 < bumpMass := bumpHalfOne_integral_pos

private lemma pointwiseCurvPhaseDeriv_upper_on_tail (n : ℕ) {s : ℝ}
    (hs : 1 / (n + 1 : ℝ) ≤ s) :
    pointwiseCurvPhaseDeriv n s ≤ -(bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have ha_pos : 0 < 1 / (n + 1 : ℝ) := one_div_pos.mpr hn_pos
  dsimp only [pointwiseCurvPhaseDeriv]
  rw [neg_le_neg_iff]
  have hcont := (spikeCurvature_contDiff n).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (1 / (n + 1 : ℝ)))
    (hcont.intervalIntegrable (1 / (n + 1 : ℝ)) s)
  have htail_nonneg : (0 : ℝ) ≤ ∫ t in (1 / (n + 1 : ℝ))..s, spikeCurvature n t :=
    intervalIntegral.integral_nonneg hs fun t _ ↦ by linarith [spikeCurvature_one_le n t]
  have hlower_fn : ∀ t : ℝ,
      Real.exp ((n : ℝ) ^ 2) * bumpHalfOne ((n + 1 : ℝ) * t) ≤ spikeCurvature n t := by
    intro t
    have h1 : 0 ≤ Real.exp ((n : ℝ) ^ 2) * bumpHalfOne (-(n + 1 : ℝ) * t) :=
      mul_nonneg (Real.exp_pos _).le (bumpHalfOne_nonneg _)
    dsimp only [spikeCurvature]
    linarith
  have hhead_ge :
      bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ) ≤
        ∫ t in (0 : ℝ)..(1 / (n + 1 : ℝ)), spikeCurvature n t := by
    have hmono :
        ∫ t in (0 : ℝ)..(1 / (n + 1 : ℝ)),
          Real.exp ((n : ℝ) ^ 2) * bumpHalfOne ((n + 1 : ℝ) * t) ≤
        ∫ t in (0 : ℝ)..(1 / (n + 1 : ℝ)), spikeCurvature n t :=
      intervalIntegral.integral_mono_on ha_pos.le
        ((continuous_const.mul (bumpHalfOne_contDiff.continuous.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) fun t _ ↦ hlower_fn t
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u ↦ bumpHalfOne u) hn_pos.ne' (a := (0 : ℝ)) (b := 1 / (n + 1 : ℝ))
    have hmul_zero : (n + 1 : ℝ) * 0 = 0 := mul_zero _
    have hmul_one : (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
    rw [hmul_zero, hmul_one, smul_eq_mul] at hcomp
    have hzero_half : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), bumpHalfOne u = 0 := by
      have h0 : ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) = 0 := by
        rw [intervalIntegral.integral_const, smul_zero]
      conv_rhs => rw [← h0]
      refine intervalIntegral.integral_congr (f := bumpHalfOne) (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hu
      refine bumpHalfOne_eq_zero_of_not_mem_Ioo ?_
      rw [Set.mem_Ioo]
      exact fun h ↦ by linarith [hu.2, h.1]
    have hsplit_bump := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (bumpHalfOne_contDiff.continuous.intervalIntegrable 0 (1 / 2))
      (bumpHalfOne_contDiff.continuous.intervalIntegrable (1 / 2) 1)
    rw [hzero_half, zero_add] at hsplit_bump
    rw [intervalIntegral.integral_const_mul, hcomp, ← hsplit_bump] at hmono
    calc bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)
        = Real.exp ((n : ℝ) ^ 2) * ((n + 1 : ℝ)⁻¹ * bumpMass) := by
          dsimp [bumpMass]
          ring
      _ ≤ ∫ t in (0 : ℝ)..(1 / (n + 1 : ℝ)), spikeCurvature n t := hmono
  linarith

private lemma pointwiseCurvPhase_upper_on_tail (n : ℕ) {x : ℝ}
    (hx : 1 / (n + 1 : ℝ) ≤ x) :
    pointwiseCurvPhase n x ≤
      -(bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)) * (x - 1 / (n + 1 : ℝ)) := by
  have ha_pos : 0 < 1 / (n + 1 : ℝ) := one_div_pos.mpr (by positivity)
  have hcont := (pointwiseCurvPhaseDeriv_contDiff n).continuous
  dsimp only [pointwiseCurvPhase]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / (n + 1 : ℝ)))
      (hcont.intervalIntegrable (1 / (n + 1 : ℝ)) x)]
  have hhead_nonpos : ∫ s in (0 : ℝ)..(1 / (n + 1 : ℝ)), pointwiseCurvPhaseDeriv n s ≤ 0 := by
    have hnonneg :
        0 ≤ ∫ s in (0 : ℝ)..(1 / (n + 1 : ℝ)), (-pointwiseCurvPhaseDeriv n s) :=
      intervalIntegral.integral_nonneg ha_pos.le
        fun s hs ↦ neg_nonneg.mpr (pointwiseCurvPhaseDeriv_nonpos_of_nonneg n hs.1)
    rw [intervalIntegral.integral_neg] at hnonneg
    linarith
  have htail_le :
      ∫ s in (1 / (n + 1 : ℝ))..x, pointwiseCurvPhaseDeriv n s ≤
        -(bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)) * (x - 1 / (n + 1 : ℝ)) := by
    calc ∫ s in (1 / (n + 1 : ℝ))..x, pointwiseCurvPhaseDeriv n s
        ≤ ∫ _ in (1 / (n + 1 : ℝ))..x, -(bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)) :=
          intervalIntegral.integral_mono_on hx (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ pointwiseCurvPhaseDeriv_upper_on_tail n hs.1
      _ = -(bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)) * (x - 1 / (n + 1 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  linarith

private lemma integrableOn_exp_neg_mul_Ioi_zero {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-A * u)) (Set.Ioi 0) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := A)
    (by norm_num) zero_lt_one hA
  simpa using h

private lemma integral_exp_neg_mul_Ioi_zero {A : ℝ} (hA : 0 < A) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-A * u) = A⁻¹ := by
  have h := integral_exp_neg_mul_rpow (p := 1) zero_lt_one hA
  simp only [Real.rpow_one] at h
  rw [h]
  norm_num [Real.rpow_neg_one]

private lemma integrableOn_exp_neg_mul_shift_Ioi {A a : ℝ} (hA : 0 < A) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-A * (x - a))) (Set.Ioi a) volume := by
  have h0 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-A * u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_mul_Ioi_zero hA)
  have hshift := h0.comp_add_right (-a)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hshift.congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : a < x <;> simp [hx, sub_eq_add_neg]

private lemma integral_exp_neg_mul_shift_Ioi {A a : ℝ} (hA : 0 < A) :
    ∫ x in Set.Ioi a, Real.exp (-A * (x - a)) = A⁻¹ := by
  have h1 :
      ∫ x in Set.Ioi a, Real.exp (-A * (x - a)) =
        ∫ x : ℝ, (Set.Ioi a).indicator (fun x : ℝ ↦ Real.exp (-A * (x - a))) x :=
    (integral_indicator (μ := volume) measurableSet_Ioi).symm
  have h2 :
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-A * u) =
        ∫ x : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-A * t)) (x + -a) := by
    rw [← integral_indicator (μ := volume) measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume)
        (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-A * t)) u) (-a)]
  have hcongr :
      (∫ x : ℝ, (Set.Ioi a).indicator (fun x : ℝ ↦ Real.exp (-A * (x - a))) x) =
        ∫ x : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-A * t)) (x + -a) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : a < x <;> simp [hx, sub_eq_add_neg]
  rw [h1, hcongr, ← h2, integral_exp_neg_mul_Ioi_zero hA]

private lemma pointwiseCurvPhase_integrable (n : ℕ) :
    Integrable (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)) volume := by
  set a : ℝ := 1 / (n + 1 : ℝ)
  set A : ℝ := bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)
  have ha_pos : 0 < a := one_div_pos.mpr (by positivity)
  have hA_pos : 0 < A := div_pos (mul_pos bumpMass_pos (Real.exp_pos _)) (by positivity)
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)) :=
    Real.continuous_exp.comp (pointwiseCurvPhase_contDiff n).continuous
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)) (Set.Ioi 0) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a :=
      (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
    rw [hsplit]
    have hcont_on :
        ContinuousOn (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)) (Set.Icc 0 a) :=
      hcont.continuousOn
    refine IntegrableOn.union (hcont_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
    refine (integrableOn_exp_neg_mul_shift_Ioi hA_pos).mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact pointwiseCurvPhase_upper_on_tail n (le_of_lt hx)
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)) (Set.Iic 0) := by
    have h0_ind :
        Integrable ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)))
          volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
    have hneg_ind := h0_ind.comp_neg
    have hIio : IntegrableOn (fun x : ℝ ↦ Real.exp (pointwiseCurvPhase n x)) (Set.Iio 0) := by
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine hneg_ind.congr (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x < 0 <;> simp [hx, pointwiseCurvPhase_neg]
    rw [IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact hIio
  simpa [Set.Iic_union_Ioi] using hIic.union hIoi

private lemma pointwiseCurvPhase_integral_tendsto_zero :
    Tendsto
      (fun n : ℕ ↦
        (∫ x : ℝ, Real.exp (pointwiseCurvPhase n x - pointwiseCurvPhase n 0)) *
          (-iteratedDeriv 2 (pointwiseCurvPhase n) 0) ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) := by
  have hlim_rhs :
      Tendsto
        (fun n : ℕ ↦
          2 * (1 / (n + 1 : ℝ) + (bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ))⁻¹))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [one_div] using hcomp
    have h2 : Tendsto (fun n : ℕ ↦ (bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ))⁻¹)
        atTop (𝓝 0) := by
      have hrew : ∀ n : ℕ,
          (bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ))⁻¹ =
            bumpMass⁻¹ * ((n + 1 : ℝ) * Real.exp (-((n : ℝ) ^ 2))) := fun n ↦ by
        rw [Real.exp_neg]
        field_simp [bumpMass_pos.ne', (Real.exp_pos ((n : ℝ) ^ 2)).ne',
          (by positivity : (n + 1 : ℝ) ≠ 0)]
      simp_rw [hrew]
      have hexp_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) * Real.exp (-((n : ℝ) ^ 2)))
          atTop (𝓝 0) := by
        have hle_exp : ∀ n : ℕ,
            0 ≤ (n + 1 : ℝ) * Real.exp (-((n : ℝ) ^ 2)) ∧
              (n + 1 : ℝ) * Real.exp (-((n : ℝ) ^ 2)) ≤ (n + 1 : ℝ) * Real.exp (-(n : ℝ)) := by
          intro n
          refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
          rw [Real.exp_le_exp]
          have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · norm_num
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
            nlinarith
        have hlin : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
          have h0 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
            simpa [Real.exp_neg, div_eq_mul_inv] using
              Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
          have h1' :
              Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) * Real.exp (-(n + 1 : ℝ))) atTop (𝓝 0) :=
            h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hscale : ∀ n : ℕ,
              (n + 1 : ℝ) * Real.exp (-(n : ℝ)) =
                Real.exp 1 * ((n + 1 : ℝ) * Real.exp (-(n + 1 : ℝ))) := fun n ↦ by
            rw [← mul_assoc, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
            congr 2
            ring
          simp_rw [hscale]
          simpa using h1'.const_mul (Real.exp 1)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlin
          (fun n ↦ (hle_exp n).1) (fun n ↦ (hle_exp n).2)
      simpa using hexp_lim.const_mul bumpMass⁻¹
    simpa using (h1.add h2).const_mul 2
  have hzero_val : ∀ n : ℕ, pointwiseCurvPhase n 0 = 0 := fun _ ↦ intervalIntegral.integral_same
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun n ↦ ?_) (fun n ↦ ?_)
  · simp only [hzero_val, sub_zero, pointwiseCurvPhase_iteratedDeriv_two, spikeCurvature_zero,
      neg_neg, Real.one_rpow, mul_one]
    exact integral_nonneg fun x ↦ (Real.exp_pos _).le
  · simp only [hzero_val, sub_zero, pointwiseCurvPhase_iteratedDeriv_two, spikeCurvature_zero,
      neg_neg, Real.one_rpow, mul_one]
    set a : ℝ := 1 / (n + 1 : ℝ)
    set A : ℝ := bumpMass * Real.exp ((n : ℝ) ^ 2) / (n + 1 : ℝ)
    have ha_pos : 0 < a := one_div_pos.mpr (by positivity)
    have hA_pos : 0 < A := div_pos (mul_pos bumpMass_pos (Real.exp_pos _)) (by positivity)
    have hint_all := pointwiseCurvPhase_integrable n
    have hsplit_R :
        ∫ x : ℝ, Real.exp (pointwiseCurvPhase n x) =
          (∫ x in Set.Iic 0, Real.exp (pointwiseCurvPhase n x)) +
            (∫ x in Set.Ioi 0, Real.exp (pointwiseCurvPhase n x)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have heven_int :
        ∫ x in Set.Iic 0, Real.exp (pointwiseCurvPhase n x) =
          ∫ x in Set.Ioi 0, Real.exp (pointwiseCurvPhase n x) := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic,
        ← integral_indicator (μ := volume) measurableSet_Iio,
        ← integral_indicator (μ := volume) measurableSet_Ioi,
        ← integral_neg_eq_self
          (fun x : ℝ ↦
            (Set.Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ Real.exp (pointwiseCurvPhase n y)) x)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x < 0 <;> simp [hx, pointwiseCurvPhase_neg]
    have hIoi_split :
        ∫ x in Set.Ioi 0, Real.exp (pointwiseCurvPhase n x) =
          (∫ x in Set.Ioc 0 a, Real.exp (pointwiseCurvPhase n x)) +
            (∫ x in Set.Ioi a, Real.exp (pointwiseCurvPhase n x)) := by
      rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Ioc_union_Ioi_eq_Ioi ha_pos.le]
    have hhead_le : ∫ x in Set.Ioc 0 a, Real.exp (pointwiseCurvPhase n x) ≤ a := by
      have hfin : volume (Set.Ioc 0 a) < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      calc ∫ x in Set.Ioc 0 a, Real.exp (pointwiseCurvPhase n x)
          ≤ ∫ _ in Set.Ioc 0 a, (1 : ℝ) := by
            refine setIntegral_mono_on hint_all.integrableOn (integrableOn_const (hs := hfin.ne))
              measurableSet_Ioc fun x hx ↦ ?_
            rw [Real.exp_le_one_iff]
            linarith [pointwiseCurvPhase_strictMax n hx.1.ne', hzero_val n]
        _ = a := by
            rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal ha_pos.le]
    have htail_le : ∫ x in Set.Ioi a, Real.exp (pointwiseCurvPhase n x) ≤ A⁻¹ := by
      calc ∫ x in Set.Ioi a, Real.exp (pointwiseCurvPhase n x)
          ≤ ∫ x in Set.Ioi a, Real.exp (-A * (x - a)) :=
            setIntegral_mono_on hint_all.integrableOn (integrableOn_exp_neg_mul_shift_Ioi hA_pos)
              measurableSet_Ioi fun x hx ↦
              Real.exp_le_exp.mpr (pointwiseCurvPhase_upper_on_tail n (le_of_lt hx))
        _ = A⁻¹ := integral_exp_neg_mul_shift_Ioi hA_pos
    linarith

/-- **Counterexample to Literal Proposition 2 (`paper3_extremes.tex:345`, Pointwise Curvature).**
On $I = \mathbb{R}$ with $k_0 = 2$ and $x_n^* = 0$, the explicit $C^\infty$ phase sequence
`pointwiseCurvPhase n` satisfies:
- each $g_n \in C^2(\mathbb{R})$ attains its unique strict global maximum at $0$ with
  $g_n'(0) = 0$ and $g_n''(0) = -1$;
- for every $x \in \mathbb{R}$,
  $g_n''\bigl(x(-g_n''(0))^{-1/2}\bigr) / g_n''(0) \to 1 < 3/2$ as $n \to \infty$;
- yet $\left(\int_{\mathbb{R}} \mathrm{e}^{g_n(x) - g_n(0)}\,\mathrm{d}x\right)
  (-g_n''(0))^{1/2} \to 0$, refuting the existence of a uniform positive lower bound $C_1 > 0$
  without uniform-in-$x$ control on a neighborhood $(-\delta, \delta)$. -/
theorem erratum_prop2_pointwise_vs_uniform_counterexample :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ 2 (g n)) ∧
      (∀ n : ℕ, g n 0 = 0) ∧
      (∀ n : ℕ, ∀ x : ℝ, x ≠ 0 → g n x < g n 0) ∧
      (∀ n : ℕ, iteratedDeriv 1 (g n) 0 = 0) ∧
      (∀ n : ℕ, iteratedDeriv 2 (g n) 0 = -1) ∧
      (∀ x : ℝ,
        Tendsto
          (fun n : ℕ ↦
            iteratedDeriv 2 (g n)
                (0 + x * (-iteratedDeriv 2 (g n) 0) ^ (-(1 : ℝ) / 2)) /
              iteratedDeriv 2 (g n) 0)
          atTop (𝓝 1)) ∧
      Tendsto
        (fun n : ℕ ↦
          (∫ x : ℝ, Real.exp (g n x - g n 0)) * (-iteratedDeriv 2 (g n) 0) ^ ((1 : ℝ) / 2))
        atTop (𝓝 0) ∧
      ¬ ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N,
        C₁ ≤ (∫ x : ℝ, Real.exp (g n x - g n 0)) * (-iteratedDeriv 2 (g n) 0) ^ ((1 : ℝ) / 2) := by
  refine ⟨pointwiseCurvPhase, pointwiseCurvPhase_contDiff,
    fun _ ↦ intervalIntegral.integral_same,
    fun n x hx ↦ pointwiseCurvPhase_strictMax n hx,
    fun n ↦ ?_,
    fun n ↦ ?_,
    fun x ↦ ?_,
    pointwiseCurvPhase_integral_tendsto_zero,
    ?_⟩
  · rw [pointwiseCurvPhase_iteratedDeriv_one]
    exact neg_eq_zero.mpr intervalIntegral.integral_same
  · rw [pointwiseCurvPhase_iteratedDeriv_two, spikeCurvature_zero]
  · have hrew :
        (fun n : ℕ ↦
          iteratedDeriv 2 (pointwiseCurvPhase n)
              (0 + x * (-iteratedDeriv 2 (pointwiseCurvPhase n) 0) ^ (-(1 : ℝ) / 2)) /
            iteratedDeriv 2 (pointwiseCurvPhase n) 0) =
        fun n : ℕ ↦ spikeCurvature n x := by
      ext n
      rw [pointwiseCurvPhase_iteratedDeriv_two, pointwiseCurvPhase_iteratedDeriv_two,
        spikeCurvature_zero]
      simp
    rw [hrew]
    exact spikeCurvature_tendsto_one x
  · rintro ⟨C₁, hC₁, N, hN⟩
    have hge : ∀ᶠ n in atTop,
        C₁ ≤ (∫ x : ℝ, Real.exp (pointwiseCurvPhase n x - pointwiseCurvPhase n 0)) *
          (-iteratedDeriv 2 (pointwiseCurvPhase n) 0) ^ ((1 : ℝ) / 2) :=
      (eventually_ge_atTop N).mono hN
    have hle : C₁ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds pointwiseCurvPhase_integral_tendsto_zero hge
    linarith

/-! ### 3. Divergent Negative-Exponent Integrand in Example 1 -/

/-- **Counterexample to Printed Exponent in Example 1 (`paper3_extremes.tex:365`).**
For every integer $p \ge 1$, the integrand $y^{-1/p - 1}\mathrm{e}^{-y}$ is not integrable on
$(0, \infty)$ because $-1/p - 1 < -1$ creates a non-integrable singularity at $0^+$. -/
theorem erratum_example1_negative_exponent_diverges {p : ℕ} (hp : 1 ≤ p) :
    ¬ IntegrableOn (fun y : ℝ ↦ y ^ (-(1 : ℝ) / p - 1) * Real.exp (-y)) (Set.Ioi 0) := by
  intro hint
  set s : ℝ := -(1 : ℝ) / p - 1
  have hint_Ioc : IntegrableOn (fun y : ℝ ↦ y ^ s * Real.exp (-y)) (Set.Ioc (0 : ℝ) 1) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_lt : s < -1 := by
    have hdiv : 0 < (1 : ℝ) / (p : ℝ) := one_div_pos.mpr hp_pos
    dsimp only [s]
    rw [neg_div]
    linarith
  have hrpow_Ioc_scaled : IntegrableOn (fun y : ℝ ↦ Real.exp (-1) * y ^ s) (Set.Ioc (0 : ℝ) 1) := by
    refine hint_Ioc.mono' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    have hy_pos : 0 < y := hy.1
    have hy_le : y ≤ 1 := hy.2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy_pos.le _))]
    have hexp : Real.exp (-1) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-1) * y ^ s
        ≤ Real.exp (-y) * y ^ s :=
          mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hy_pos.le _)
      _ = y ^ s * Real.exp (-y) := mul_comm _ _
  have hrpow_Ioc : IntegrableOn (fun y : ℝ ↦ y ^ s) (Set.Ioc (0 : ℝ) 1) := by
    have hmul : IntegrableOn (fun y : ℝ ↦ (Real.exp (-1))⁻¹ * (Real.exp (-1) * y ^ s))
        (Set.Ioc (0 : ℝ) 1) :=
      hrpow_Ioc_scaled.const_mul (Real.exp (-1))⁻¹
    refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioc
    exact inv_mul_cancel_left₀ (Real.exp_pos (-1 : ℝ)).ne' (y ^ s)
  have hrpow_Ioi1 : IntegrableOn (fun y : ℝ ↦ y ^ s) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hs_lt zero_lt_one
  have hrpow_Ioi0 : IntegrableOn (fun y : ℝ ↦ y ^ s) (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    exact hrpow_Ioc.union hrpow_Ioi1
  exact not_integrableOn_Ioi_rpow s hrpow_Ioi0

/-- **Corrected Gamma-Function Evaluation for Example 1 (`paper3_extremes.tex:365`).**
Substituting $y = n x^p$ yields the integrable exponent $+1/p - 1$, and
$\frac{1}{p} \int_0^\infty y^{1/p - 1}\mathrm{e}^{-y}\,\mathrm{d}y = \Gamma(1/p + 1)$ for every
integer $p \ge 1$. -/
theorem example1_corrected_gamma_integral {p : ℕ} (hp : 1 ≤ p) :
    (1 / (p : ℝ)) * ∫ y in Set.Ioi (0 : ℝ), y ^ ((1 : ℝ) / p - 1) * Real.exp (-y) =
      Real.Gamma (1 / (p : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (1 : ℝ) / p := one_div_pos.mpr hp_pos
  have hgamma := Real.Gamma_eq_integral hpos
  have hint_comm :
      ∫ y in Set.Ioi (0 : ℝ), y ^ ((1 : ℝ) / p - 1) * Real.exp (-y) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((1 : ℝ) / p - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
  rw [hint_comm, ← hgamma, Real.Gamma_add_one hpos.ne']

end Papers.arxiv_2202_11673
