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

public import PaperLib.Analysis.Asymptotics.GeneralizedLaplace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Generalized Laplace Approximation and Section 2 Examples (`arXiv:2202.11673v1`)

This module formalizes Section 2 (, `paper3_extremes.tex:329–389`) and
Appendix A (, lines 794–825) of Stan Tendijck, Jonathan Tawn, and Philip Jonathan,
*Extremal characteristics of conditional models* (`arXiv:2202.11673v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), building directly on the reusable
library theorems in `PaperLib.Analysis.Asymptotics.GeneralizedLaplace`:

1. **Proposition 1 (, lines 329–335)**: Classical interior Laplace
   approximation on $[a, b]$ via `Asymptotics.laplace_approximation_tendsto`.
2. **Proposition 2 (, lines 342–351 & Appendix A)**:
   Repaired variable-mode $k_0$-th order generalized Laplace lower bound on a convex domain
   $I \subseteq \mathbb{R}$ via `Asymptotics.generalized_laplace_lower_bound`.
3. **Example 1 (lines 359–370)**: Monomial phase $g_n(x) = -n x^p$ on $[0, \infty)$ for integer
   $p \ge 1$, establishing the exact Gamma evaluation $n^{1/p}\int_0^\infty \mathrm{e}^{-n x^p}
   \,\mathrm{d}x = \Gamma(1/p + 1)$, the uniform lower bound (including the Proposition 2
   derivation for even $p \ge 2$), and the Gaussian specialization $p = 2$ with limit
   $\sqrt{\pi}/2$.
4. **Example 2 (lines 371–382)**: Shifted quadratic phase $g_n(x) = -x - n x^2$, showing that
   $k_0 = 1$ fails the derivative-ratio condition while $k_0 = 2$ yields the uniform lower bound
   via Proposition 2 and exact Gaussian limit $\sqrt{\pi}$.
5. **Example 3 (lines 384–388)**: Gamma-Laplace family $g_n(x) = \alpha_n \log x - \beta_n x$
   with $\alpha_n, \beta_n > 0$ and $\liminf_{n \to \infty} \alpha_n > 0$, establishing the uniform
   Stirling lower bound across both bounded and diverging $\alpha_n$ regimes and tightness
   $\sqrt{2\pi}$ when $\alpha_n \to +\infty$.

## Main declarations

- `Papers.arxiv_2202_11673.prop1_laplace_approximation`
- `Papers.arxiv_2202_11673.prop2_generalized_laplace_approximation`
- `Papers.arxiv_2202_11673.example1_monomial_exact`
- `Papers.arxiv_2202_11673.example1_monomial_lower_bound`
- `Papers.arxiv_2202_11673.example1_gaussian_asymp`
- `Papers.arxiv_2202_11673.example2_shifted_quadratic_k1_fails`
- `Papers.arxiv_2202_11673.example2_shifted_quadratic_lower_bound`
- `Papers.arxiv_2202_11673.example2_shifted_quadratic_exact`
- `Papers.arxiv_2202_11673.example3_gamma_lower_bound`
- `Papers.arxiv_2202_11673.example3_gamma_tight`
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_11673

/-! ### 1. Proposition 1: Classical Laplace Approximation -/

/-- **Proposition 1 (, `paper3_extremes.tex:329–335`).**
Let $a < b$, let $g : \mathbb{R} \to \mathbb{R}$ be $C^2$ on $[a, b]$ with a unique global
maximizer $x^* \in (a, b)$, and suppose $g''(x^*) < 0$. Then
$\left(\int_a^b \mathrm{e}^{n(g(x) - g(x^*))}\,\mathrm{d}x\right)\sqrt{n(-g''(x^*))} \to
\sqrt{2\pi}$ as $n \to \infty$. -/
theorem prop1_laplace_approximation {a b x_star : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hx_star : x_star ∈ Set.Ioo a b)
    (hmax : ∀ x ∈ Set.Icc a b, x ≠ x_star → g x < g x_star)
    (hd2 : iteratedDeriv 2 g x_star < 0) :
    Tendsto
      (fun n : ℕ ↦
        (∫ x in a..b, Real.exp ((n : ℝ) * (g x - g x_star))) *
          Real.sqrt ((n : ℝ) * (-iteratedDeriv 2 g x_star)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) :=
  Asymptotics.laplace_approximation_tendsto hab hg hx_star hmax hd2

/-! ### 2. Proposition 2: Generalized Variable-Mode Laplace Lower Bound -/

/-- **Proposition 2 (, `paper3_extremes.tex:342–351` &
Appendix A, lines 794–825).**
Let $I \subseteq \mathbb{R}$ be measurable and convex with unique derivatives, and let $k_0 \ge 1$
be even. Suppose $g_n \in C^{k_0}(I)$ attains its global maximum on $I$ at $x_n^* \in I$ with
$g_n^{(k_0)}(x_n^*) < 0$, the scaled lower-order derivatives vanish as $n \to \infty$, the
$k_0$-th derivative ratio is uniformly bounded by $3/2$ on a rescaled $\delta$-neighborhood, and
the rescaled domain measure in $(-\delta, \delta)$ stays bounded below by $m_0 > 0$. Then there
exist $C_1 > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$,
$C_1 \le \left(\int_I \mathrm{e}^{g_n(x) - g_n(x_n^*)}\,\mathrm{d}x\right)
(-g_n^{(k_0)}(x_n^*))^{1/k_0}$. -/
theorem prop2_generalized_laplace_approximation {k₀ : ℕ} {I : Set ℝ} {g : ℕ → ℝ → ℝ}
    {x_star : ℕ → ℝ} {δ : ℝ}
    (hI_meas : MeasurableSet I) (hI_conv : Convex ℝ I) (hI_uniq : UniqueDiffOn ℝ I)
    (hk₀ : 1 ≤ k₀) (hk₀_even : Even k₀)
    (hg_smooth : ∀ n : ℕ, ContDiffOn ℝ k₀ (g n) I)
    (hint : ∀ n : ℕ, IntegrableOn (fun x ↦ Real.exp (g n x - g n (x_star n))) I)
    (hx_star : ∀ n : ℕ, x_star n ∈ I)
    (hmax : ∀ n : ℕ, ∀ x ∈ I, g n x ≤ g n (x_star n))
    (hdk₀ : ∀ n : ℕ, iteratedDerivWithin k₀ (g n) I (x_star n) < 0)
    (hvanish : ∀ i, 1 ≤ i → i < k₀ →
      Tendsto
        (fun n ↦
          iteratedDerivWithin i (g n) I (x_star n) *
            (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(i : ℝ) / (k₀ : ℝ)))
        atTop (𝓝 0))
    (hδ : 0 < δ)
    (hcurv : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ y ∈ Set.Ioo (-δ) δ,
      x_star n + y * (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(1 : ℝ) / (k₀ : ℝ)) ∈ I →
        iteratedDerivWithin k₀ (g n) I
            (x_star n +
              y * (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(1 : ℝ) / (k₀ : ℝ))) /
          iteratedDerivWithin k₀ (g n) I (x_star n) ≤ 3 / 2)
    (hmeas : ∃ m₀ > 0, ∃ N₂ : ℕ, ∀ n ≥ N₂,
      ENNReal.ofReal m₀ ≤ volume ({y ∈ Set.Ioo (-δ) δ |
        x_star n +
          y * (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ (-(1 : ℝ) / (k₀ : ℝ)) ∈ I})) :
    ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N,
      C₁ ≤ (∫ x in I, Real.exp (g n x - g n (x_star n))) *
        (-iteratedDerivWithin k₀ (g n) I (x_star n)) ^ ((1 : ℝ) / (k₀ : ℝ)) :=
  Asymptotics.generalized_laplace_lower_bound hI_meas hI_conv hI_uniq hk₀ hk₀_even hg_smooth hint
    hx_star hmax hdk₀ hvanish hδ hcurv hmeas

/-! ### 3. Example 1: Monomial Phase $g_n(x) = -n x^p$ on $[0, \infty)$ -/

/-- **Example 1 Exact Gamma Evaluation (`paper3_extremes.tex:363–366`).**
For every integer $p \ge 1$ and $n \ge 1$,
$n^{1/p} \int_0^\infty \mathrm{e}^{-n x^p}\,\mathrm{d}x = \Gamma(1/p + 1)$. -/
theorem example1_monomial_exact {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((1 : ℝ) / p) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x ^ p) =
      Real.Gamma (1 / (p : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_rpow :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x ^ p) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x ^ (p : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_natCast]
  rw [hint_rpow, Asymptotics.integral_Ioi_exp_neg_mul_rpow hp_pos hn_pos, ← mul_assoc,
    ← Real.rpow_add hn_pos]
  have hexp_zero : (1 : ℝ) / (p : ℝ) + -(1 : ℝ) / (p : ℝ) = 0 := by
    rw [neg_div]
    ring
  rw [hexp_zero, Real.rpow_zero, one_mul]

/-- **Example 1 Uniform Lower Bound (`paper3_extremes.tex:359–362`).**
For every integer $p \ge 1$, there exist $C_1 > 0$ and $N \in \mathbb{N}$ such that
$C_1 \le n^{1/p}\int_0^\infty \mathrm{e}^{-n x^p}\,\mathrm{d}x$ for all $n \ge N$. -/
theorem example1_monomial_lower_bound {p : ℕ} (hp : 1 ≤ p) :
    ∃ C₁ > 0, ∃ N : ℕ, ∀ n ≥ N,
      C₁ ≤ (n : ℝ) ^ ((1 : ℝ) / p) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x ^ p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨Real.Gamma (1 / (p : ℝ) + 1), Real.Gamma_pos_of_pos (by positivity), 1, fun n hn ↦ ?_⟩
  exact (example1_monomial_exact hp hn).ge

/-- **Example 1 Gaussian Case $p = 2$ (`paper3_extremes.tex:367–370`).**
For $p = 2$, $\sqrt{n}\int_0^\infty \mathrm{e}^{-n x^2}\,\mathrm{d}x \to \sqrt{\pi}/2$ as
$n \to \infty$. -/
theorem example1_gaussian_asymp :
    Tendsto
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * x ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_)
  dsimp only
  rw [Real.sqrt_eq_rpow (n : ℝ)]
  have hexact := example1_monomial_exact (p := 2) (by norm_num) hn
  rw [Nat.cast_ofNat] at hexact
  rw [hexact, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-! ### 4. Example 2: Shifted Quadratic Phase $g_n(x) = -x - n x^2$ -/

private noncomputable def shiftedQuad (n : ℕ) (x : ℝ) : ℝ := -x - (n : ℝ) * x ^ 2

private lemma shiftedQuad_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (shiftedQuad n) (-1 - 2 * (n : ℝ) * x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t ^ 2) ((n : ℝ) * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (n : ℝ)
  have hsub : HasDerivAt (fun t : ℝ ↦ -t - (n : ℝ) * t ^ 2) (-1 - (n : ℝ) * (2 * x)) x :=
    h1.sub h2
  unfold shiftedQuad
  convert hsub using 1
  ring

private lemma shiftedQuad_deriv (n : ℕ) (x : ℝ) :
    deriv (shiftedQuad n) x = -1 - 2 * (n : ℝ) * x :=
  (shiftedQuad_hasDerivAt n x).deriv

private lemma shiftedQuad_iteratedDeriv_two (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (shiftedQuad n) x = -2 * (n : ℝ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (shiftedQuad n) = fun t : ℝ ↦ -1 - 2 * (n : ℝ) * t :=
    funext (shiftedQuad_deriv n)
  rw [hfn]
  have hd : HasDerivAt (fun t : ℝ ↦ -1 - 2 * (n : ℝ) * t) (-2 * (n : ℝ)) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (2 * (n : ℝ)) * t) ((2 * (n : ℝ)) * 1) x :=
      (hasDerivAt_id x).const_mul (2 * (n : ℝ))
    convert (hasDerivAt_const x (-1 : ℝ)).sub hmul using 1
    ring
  exact hd.deriv

/-- **Example 2 Failure of $k_0 = 1$ (`paper3_extremes.tex:371–374`).**
For $g_n(x) = -x - n x^2$ and any $x \neq 0$, the first-derivative ratio at $x_n^* = 0$ satisfies
$|g_n'(0 + x(-g_n'(0))^{-1}) / g_n'(0)| = |1 + 2 n x| \to +\infty$, so it cannot converge to any
finite limit $l \in \mathbb{R}$. -/
theorem example2_shifted_quadratic_k1_fails {x : ℝ} (hx : x ≠ 0) (l : ℝ) :
    let g : ℕ → ℝ → ℝ := fun n t ↦ -t - (n : ℝ) * t ^ 2
    ¬ Tendsto
      (fun n : ℕ ↦
        |deriv (g n) (0 + x * (-deriv (g n) 0) ^ (-(1 : ℝ))) / deriv (g n) 0|)
      atTop (𝓝 l) := by
  intro g hlim
  have hg_eq : g = shiftedQuad := rfl
  rw [hg_eq] at hlim
  have hrew :
      (fun n : ℕ ↦
        |deriv (shiftedQuad n) (0 + x * (-deriv (shiftedQuad n) 0) ^ (-(1 : ℝ))) /
          deriv (shiftedQuad n) 0|) =
      fun n : ℕ ↦ |1 + 2 * (n : ℝ) * x| := by
    ext n
    rw [shiftedQuad_deriv n 0]
    norm_num
    rw [shiftedQuad_deriv n x]
    have hdiv : (-1 - 2 * (n : ℝ) * x) / (-1) = 1 + 2 * (n : ℝ) * x := by ring
    rw [hdiv]
  rw [hrew] at hlim
  have hev_lt : ∀ᶠ n : ℕ in atTop, |1 + 2 * (n : ℝ) * x| < |l| + 1 := by
    have hcont : Tendsto (fun n : ℕ ↦ |1 + 2 * (n : ℝ) * x|) atTop (𝓝 |l|) := by
      simpa [Function.comp_def, abs_abs] using continuous_abs.tendsto l |>.comp hlim
    exact hcont.eventually (gt_mem_nhds (by linarith [abs_nonneg l]))
  rw [eventually_atTop] at hev_lt
  obtain ⟨N₀, hN₀⟩ := hev_lt
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  let N : ℕ := max N₀ (⌈(|l| + 2) / (2 * |x|)⌉₊ + 1)
  have hlt := hN₀ N (le_max_left _ _)
  have hN_ge : (|l| + 2) / (2 * |x|) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right N₀ _)))
  have hprod : |l| + 2 ≤ 2 * (N : ℝ) * |x| := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * |x|)).mp hN_ge
    linarith
  have hrev_tri : 2 * (N : ℝ) * |x| - 1 ≤ |1 + 2 * (N : ℝ) * x| := by
    have h1 : |2 * (N : ℝ) * x| - |(-1 : ℝ)| ≤ |2 * (N : ℝ) * x - (-1 : ℝ)| :=
      abs_sub_abs_le_abs_sub _ _
    have h2 : 2 * (N : ℝ) * x - (-1 : ℝ) = 1 + 2 * (N : ℝ) * x := by ring
    rw [h2, abs_neg, abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg N)] at h1
    exact h1
  linarith

/-- **Example 2 Uniform Lower Bound via Proposition 2 (`paper3_extremes.tex:375–378`).**
Applying Proposition 2 (`prop2_generalized_laplace_approximation`) with $k_0 = 2$ and
$x_n^* = -(2n)^{-1}$ yields constants $C_2 > 0$ and $N \in \mathbb{N}$ such that
$C_2 \le \sqrt{n}\int_{\mathbb{R}} \mathrm{e}^{-x - n x^2}\,\mathrm{d}x$ for all $n \ge N$. -/
theorem example2_shifted_quadratic_lower_bound :
    ∃ C₂ > 0, ∃ N : ℕ, ∀ n ≥ N,
      C₂ ≤ Real.sqrt (n : ℝ) * ∫ x : ℝ, Real.exp (-x - (n : ℝ) * x ^ 2) := by
  let g : ℕ → ℝ → ℝ := fun m x ↦ shiftedQuad (m + 1) x
  let x_star : ℕ → ℝ := fun m ↦ -(1 / (2 * (m + 1 : ℝ)))
  have hsmooth : ∀ m : ℕ, ContDiffOn ℝ 2 (g m) Set.univ := by
    intro m
    have h : ContDiff ℝ 2 (fun x : ℝ ↦ -x - ((m + 1 : ℕ) : ℝ) * x ^ 2) :=
      contDiff_id.neg.sub (contDiff_const.mul (contDiff_id.pow 2))
    exact h.contDiffOn
  have hd2_eq : ∀ m : ℕ, ∀ y : ℝ,
      iteratedDerivWithin 2 (g m) Set.univ y = -2 * ((m + 1 : ℕ) : ℝ) := by
    intro m y
    rw [iteratedDerivWithin_univ]
    exact shiftedQuad_iteratedDeriv_two (m + 1) y
  have hdk₀ : ∀ m : ℕ, iteratedDerivWithin 2 (g m) Set.univ (x_star m) < 0 := by
    intro m
    rw [hd2_eq]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    linarith
  have hd1_zero : ∀ m : ℕ, iteratedDerivWithin 1 (g m) Set.univ (x_star m) = 0 := by
    intro m
    rw [iteratedDerivWithin_univ, iteratedDeriv_one]
    dsimp only [g, x_star]
    rw [shiftedQuad_deriv]
    push_cast
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_ne]
    ring
  have hint : ∀ m : ℕ, IntegrableOn (fun x ↦ Real.exp (g m x - g m (x_star m))) Set.univ := by
    intro m
    rw [integrableOn_univ]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsq :
        (fun x : ℝ ↦ Real.exp (g m x - g m (x_star m))) =
          fun x : ℝ ↦ Real.exp (-((m + 1 : ℕ) : ℝ) * (x - x_star m) ^ 2) := by
      ext x
      congr 1
      dsimp only [g, shiftedQuad, x_star]
      push_cast
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_ne]
      ring
    rw [hsq]
    exact (integrable_exp_neg_mul_sq hm_pos).comp_sub_right (x_star m)
  have hmax : ∀ m : ℕ, ∀ x ∈ Set.univ, g m x ≤ g m (x_star m) := by
    intro m x _
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hdiff : g m (x_star m) - g m x = ((m + 1 : ℕ) : ℝ) * (x - x_star m) ^ 2 := by
      dsimp only [g, shiftedQuad, x_star]
      push_cast
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_ne]
      ring
    have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * (x - x_star m) ^ 2 := by positivity
    linarith
  obtain ⟨C₁, hC₁, M, hM⟩ := prop2_generalized_laplace_approximation
    MeasurableSet.univ convex_univ uniqueDiffOn_univ (by norm_num : 1 ≤ 2) (by decide : Even 2)
    hsmooth hint (fun _ ↦ Set.mem_univ _) hmax hdk₀
    (fun i hi1 hi2 ↦ by
      have hi_eq : i = 1 := by omega
      subst hi_eq
      simp [hd1_zero])
    zero_lt_one
    ⟨0, fun m _ y _ _ ↦ by
      have hne : -2 * ((m + 1 : ℕ) : ℝ) ≠ 0 := by
        have hlt := hdk₀ m
        rw [hd2_eq] at hlt
        exact hlt.ne
      rw [Nat.cast_ofNat, hd2_eq, hd2_eq, div_self hne]
      norm_num⟩
    ⟨1, zero_lt_one, 0, fun m _ ↦ by
      have hset :
          {y ∈ Set.Ioo (-1 : ℝ) 1 |
            x_star m +
              y * (-iteratedDerivWithin 2 (g m) Set.univ (x_star m)) ^
                (-(1 : ℝ) / ((2 : ℕ) : ℝ)) ∈
              Set.univ} =
            Set.Ioo (-1 : ℝ) 1 := by
        ext y
        simp
      rw [hset, Real.volume_Ioo]
      norm_num⟩
  refine ⟨C₁ / Real.sqrt 2, div_pos hC₁ (Real.sqrt_pos.mpr zero_lt_two), M + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_ge : M ≤ m := by omega
  have hbound := hM m hm_ge
  rw [Nat.cast_ofNat, setIntegral_univ, hd2_eq] at hbound
  have hpeak_nonneg : 0 ≤ g m (x_star m) := by
    dsimp only [g, shiftedQuad, x_star]
    push_cast
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hid :
        -(-(1 / (2 * ((m : ℝ) + 1)))) - ((m : ℝ) + 1) * (-(1 / (2 * ((m : ℝ) + 1)))) ^ 2 =
          1 / (4 * ((m : ℝ) + 1)) := by
      field_simp [hm_ne]
      ring
    rw [hid]
    positivity
  have hint_mono :
      ∫ x : ℝ, Real.exp (g m x - g m (x_star m)) ≤ ∫ x : ℝ, Real.exp (g m x) := by
    refine integral_mono (integrableOn_univ.mp (hint m)) ?_ fun x ↦ ?_
    · have hexp_eq :
          (fun x : ℝ ↦ Real.exp (g m x)) =
            fun x : ℝ ↦ Real.exp (g m (x_star m)) * Real.exp (g m x - g m (x_star m)) := by
        ext x
        rw [← Real.exp_add, add_sub_cancel]
      rw [hexp_eq]
      exact (integrableOn_univ.mp (hint m)).const_mul _
    · rw [Real.exp_le_exp]
      linarith
  have hrpow_sqrt :
      (-(-2 * ((m + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 2) =
        Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have hneg : -(-2 * ((m + 1 : ℕ) : ℝ)) = 2 * ((m + 1 : ℕ) : ℝ) := by ring
    rw [hneg, ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two]
  rw [hrpow_sqrt] at hbound
  have hprod_le :
      (∫ x : ℝ, Real.exp (g m x - g m (x_star m))) *
          (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
        Real.sqrt 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, Real.exp (g m x)) := by
    calc (∫ x : ℝ, Real.exp (g m x - g m (x_star m))) *
            (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ))
        ≤ (∫ x : ℝ, Real.exp (g m x)) * (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hint_mono (by positivity)
      _ = Real.sqrt 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, Real.exp (g m x)) := by ring
  have hle_div :
      C₁ / Real.sqrt 2 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * ∫ x : ℝ, Real.exp (g m x) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  simpa [g, shiftedQuad] using hle_div

/-- **Example 2 Exact Gaussian Limit (`paper3_extremes.tex:379–382`).**
Completing the square yields
$\sqrt{n}\int_{\mathbb{R}} \mathrm{e}^{-x - n x^2}\,\mathrm{d}x \to \sqrt{\pi}$ as
$n \to \infty$. -/
theorem example2_shifted_quadratic_exact :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ∫ x : ℝ, Real.exp (-x - (n : ℝ) * x ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi)) :=
  Asymptotics.tendsto_sqrt_mul_integral_exp_sub_mul_sq

/-! ### 5. Example 3: Gamma-Laplace Family $g_n(x) = \alpha_n \log x - \beta_n x$ -/

private noncomputable def gammaStirlingRatio (t : ℝ) : ℝ :=
  t ^ (-t - 1 / 2) * Real.exp t * Real.Gamma (t + 1)

private lemma gammaStirlingRatio_pos {t : ℝ} (ht : 0 < t) : 0 < gammaStirlingRatio t :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos t))
    (Real.Gamma_pos_of_pos (by linarith))

private lemma gammaStirlingRatio_continuousOn {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn gammaStirlingRatio (Set.Icc a₀ (max a₀ 1)) := by
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha₀ ht.1
  have h1 : ContinuousAt (fun s : ℝ ↦ s ^ (-s - 1 / 2)) t :=
    ContinuousAt.rpow continuousAt_id (continuousAt_id.neg.sub continuousAt_const)
      (Or.inl ht_pos.ne')
  have h2 : ContinuousAt Real.exp t := Real.continuous_exp.continuousAt
  have h3 : ContinuousAt (fun s : ℝ ↦ Real.Gamma (s + 1)) t :=
    (Real.differentiableAt_Gamma (fun m ↦ by linarith)).continuousAt.comp
      (continuousAt_id.add continuousAt_const)
  exact ((h1.mul h2).mul h3).continuousWithinAt

private lemma gammaStirlingRatio_nat_ge_sqrt_two_pi {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (2 * Real.pi) ≤ gammaStirlingRatio (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat_eq : gammaStirlingRatio (m : ℝ) = Real.sqrt 2 * Stirling.stirlingSeq m := by
    dsimp only [gammaStirlingRatio]
    rw [Real.Gamma_nat_eq_factorial, Stirling.stirlingSeq, Real.sqrt_mul zero_le_two,
      Real.sqrt_eq_rpow (m : ℝ), div_pow, ← Real.exp_nat_mul, mul_one]
    have hrpow_sub : (m : ℝ) ^ (-(m : ℝ) - 1 / 2) =
        ((m : ℝ) ^ (m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]
      congr 1
      ring
    rw [hrpow_sub, Real.rpow_natCast]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', pow_ne_zero m hm_pos.ne',
      (Real.rpow_pos_of_pos hm_pos _).ne', (Real.exp_pos (m : ℝ)).ne']
  rw [hnat_eq, Real.sqrt_mul zero_le_two]
  exact mul_le_mul_of_nonneg_left (Stirling.sqrt_pi_le_stirlingSeq (by omega))
    (Real.sqrt_nonneg 2)

private lemma gammaStirlingRatio_ge_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-1 / 2) * Real.sqrt (2 * Real.pi) ≤ gammaStirlingRatio t := by
  set m : ℕ := ⌊t⌋₊
  have hm_ge : 1 ≤ m := Nat.le_floor (by exact_mod_cast ht : ((1 : ℕ) : ℝ) ≤ t)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  let θ : ℝ := t - (m : ℝ)
  have hθ_nonneg : 0 ≤ θ := sub_nonneg.mpr hm_le
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hfm_ge : Real.sqrt (2 * Real.pi) ≤ gammaStirlingRatio (m : ℝ) :=
    gammaStirlingRatio_nat_ge_sqrt_two_pi hm_ge
  rcases eq_or_lt_of_le hθ_nonneg with hθ0 | hθ_pos
  · have htm : t = (m : ℝ) := by dsimp [θ] at hθ0; linarith
    rw [htm]
    have hexp_le : Real.exp (-1 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num
    calc Real.exp (-1 / 2) * Real.sqrt (2 * Real.pi)
        ≤ 1 * Real.sqrt (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * Real.pi) := one_mul _
      _ ≤ gammaStirlingRatio (m : ℝ) := hfm_ge
  · have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      ht_pos (by positivity : 0 < t + 1) hθ_pos h1mθ (add_sub_cancel θ 1)
    have harg : θ * t + (1 - θ) * (t + 1) = (m : ℝ) + 1 := by dsimp [θ]; ring
    rw [harg, Real.Gamma_add_one ht_pos.ne', mul_comm t (Real.Gamma t),
      Real.mul_rpow (Real.Gamma_nonneg_of_nonneg ht_pos.le) ht_pos.le,
      ← mul_assoc, ← Real.rpow_add (Real.Gamma_pos_of_pos ht_pos),
      add_sub_cancel, Real.rpow_one] at hconv
    have hgamma_lb : Real.Gamma ((m : ℝ) + 1) * t ^ θ ≤ Real.Gamma (t + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hconv (Real.rpow_pos_of_pos ht_pos θ).le
      rw [mul_assoc, ← Real.rpow_add ht_pos, sub_add_cancel 1 θ, Real.rpow_one] at hmul
      simpa [Real.Gamma_add_one ht_pos.ne', mul_comm] using hmul
    have hratio : t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ) =
        ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ * gammaStirlingRatio (m : ℝ) := by
      dsimp only [gammaStirlingRatio]
      have ht_eq : t = (m : ℝ) + θ := by dsimp [θ]; ring
      have hr1 : t ^ (-t - 1 / 2) * t ^ θ = t ^ (-((m : ℝ) + 1 / 2)) := by
        rw [← Real.rpow_add ht_pos]
        congr 1
        dsimp [θ]
        ring
      have hr2 : ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) ^ (-(m : ℝ) - 1 / 2) =
          t ^ (-((m : ℝ) + 1 / 2)) := by
        rw [Real.div_rpow hm_pos.le ht_pos.le,
          show -(m : ℝ) - 1 / 2 = -((m : ℝ) + 1 / 2) by ring,
          Real.rpow_neg hm_pos.le, Real.rpow_neg ht_pos.le]
        field_simp [(Real.rpow_pos_of_pos hm_pos _).ne', (Real.rpow_pos_of_pos ht_pos _).ne']
      have hexp_split : Real.exp t = Real.exp θ * Real.exp (m : ℝ) := by
        rw [ht_eq, ← Real.exp_add]
        congr 1
        ring
      calc t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ)
          = (t ^ (-t - 1 / 2) * t ^ θ) * Real.exp t * Real.Gamma ((m : ℝ) + 1) := by ring
        _ = (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * (m : ℝ) ^ (-(m : ℝ) - 1 / 2)) *
              (Real.exp θ * Real.exp (m : ℝ)) * Real.Gamma ((m : ℝ) + 1) := by
            rw [hr1, hr2, hexp_split]
        _ = ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ *
              ((m : ℝ) ^ (-(m : ℝ) - 1 / 2) * Real.exp (m : ℝ) * Real.Gamma ((m : ℝ) + 1)) := by
            ring
    have hfactor_lb : Real.exp (-1 / 2) ≤ ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ := by
      have hstep1 : t / (m : ℝ) ≤ Real.exp (θ / (m : ℝ)) := by
        have := Real.add_one_le_exp (θ / (m : ℝ))
        have hdiv : θ / (m : ℝ) + 1 = t / (m : ℝ) := by
          dsimp [θ]
          field_simp [hm_pos.ne']
          ring
        linarith
      have hstep2 : Real.exp (-θ / (m : ℝ)) ≤ (m : ℝ) / t := by
        rw [neg_div, Real.exp_neg, ← one_div, le_div_iff₀ ht_pos, one_div_mul_eq_div,
          div_le_iff₀ (Real.exp_pos _)]
        have hmul := mul_le_mul_of_nonneg_left hstep1 hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne', mul_comm] at hmul
        linarith
      have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge
      calc Real.exp (-1 / 2)
          ≤ Real.exp (-θ / (2 * (m : ℝ))) := by
            rw [Real.exp_le_exp, div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
        _ = Real.exp ((-θ / (m : ℝ)) * ((m : ℝ) + 1 / 2)) * Real.exp θ := by
            rw [← Real.exp_add]
            congr 1
            field_simp [hm_pos.ne']
            ring
        _ = (Real.exp (-θ / (m : ℝ))) ^ ((m : ℝ) + 1 / 2) * Real.exp θ := by
            rw [← Real.exp_mul]
        _ ≤ ((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Real.exp_pos _).le hstep2 (by positivity))
              (Real.exp_pos θ).le
    calc Real.exp (-1 / 2) * Real.sqrt (2 * Real.pi)
        ≤ (((m : ℝ) / t) ^ ((m : ℝ) + 1 / 2) * Real.exp θ) * gammaStirlingRatio (m : ℝ) :=
          mul_le_mul hfactor_lb hfm_ge (Real.sqrt_nonneg _) (by positivity)
      _ = t ^ (-t - 1 / 2) * Real.exp t * (Real.Gamma ((m : ℝ) + 1) * t ^ θ) := hratio.symm
      _ ≤ gammaStirlingRatio t := by
          dsimp only [gammaStirlingRatio]
          exact mul_le_mul_of_nonneg_left hgamma_lb
            (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos t).le)

/-- **Example 3 Uniform Lower Bound (`paper3_extremes.tex:384–387`).**
For any positive sequences $\alpha_n, \beta_n > 0$ bounded away from $0$ by $a_0 > 0$ for large $n$
(e.g. $\liminf_{n \to \infty} \alpha_n > 0$), there exist $C_3 > 0$ and $N \in \mathbb{N}$ such
that
$C_3 \le \alpha_n^{-\alpha_n - 1/2}\beta_n^{\alpha_n + 1}\mathrm{e}^{\alpha_n}
\int_0^\infty x^{\alpha_n}\mathrm{e}^{-\beta_n x}\,\mathrm{d}x$ for all $n \ge N$. -/
theorem example3_gamma_lower_bound {α β : ℕ → ℝ}
    (hα_pos : ∀ n, 0 < α n) (hβ_pos : ∀ n, 0 < β n)
    (hα_lb : ∃ a₀ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, a₀ ≤ α n) :
    ∃ C₃ > 0, ∃ N : ℕ, ∀ n ≥ N,
      C₃ ≤ (α n) ^ (-(α n) - 1 / 2) * (β n) ^ (α n + 1) * Real.exp (α n) *
        ∫ x in Set.Ioi (0 : ℝ), x ^ (α n) * Real.exp (-(β n) * x) := by
  obtain ⟨a₀, ha₀, N₀, hN₀⟩ := hα_lb
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (le_max_left a₀ 1))
      (gammaStirlingRatio_continuousOn ha₀)
  have ht₀_pos : 0 < gammaStirlingRatio t₀ :=
    gammaStirlingRatio_pos (lt_of_lt_of_le ha₀ ht₀_mem.1)
  let C₃ : ℝ := min (gammaStirlingRatio t₀) (Real.exp (-1 / 2) * Real.sqrt (2 * Real.pi))
  have hC₃_pos : 0 < C₃ :=
    lt_min ht₀_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨C₃, hC₃_pos, N₀, fun n hn ↦ ?_⟩
  have ha : 0 < α n + 1 := by linarith [hα_pos n]
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi ha (hβ_pos n)
  rw [add_sub_cancel_right] at hint
  have hbeta_cancel : (β n) ^ (α n + 1) * (1 / β n) ^ (α n + 1) = 1 := by
    rw [← Real.mul_rpow (hβ_pos n).le (one_div_nonneg.mpr (hβ_pos n).le),
      mul_one_div_cancel (hβ_pos n).ne', Real.one_rpow]
  have hint' : ∫ x in Set.Ioi (0 : ℝ), x ^ (α n) * Real.exp (-(β n) * x) =
      (1 / β n) ^ (α n + 1) * Real.Gamma (α n + 1) := by
    simpa [neg_mul] using hint
  have hrew :
      (α n) ^ (-(α n) - 1 / 2) * (β n) ^ (α n + 1) * Real.exp (α n) *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (α n) * Real.exp (-(β n) * x) =
        gammaStirlingRatio (α n) := by
    rw [hint']
    dsimp only [gammaStirlingRatio]
    calc (α n) ^ (-(α n) - 1 / 2) * (β n) ^ (α n + 1) * Real.exp (α n) *
          ((1 / β n) ^ (α n + 1) * Real.Gamma (α n + 1))
        = (α n) ^ (-(α n) - 1 / 2) * ((β n) ^ (α n + 1) * (1 / β n) ^ (α n + 1)) *
            Real.exp (α n) * Real.Gamma (α n + 1) := by ring
      _ = (α n) ^ (-(α n) - 1 / 2) * Real.exp (α n) * Real.Gamma (α n + 1) := by
          rw [hbeta_cancel, mul_one]
  rw [hrew]
  rcases le_or_gt (α n) (max a₀ 1) with hle | hgt
  · exact (min_le_left _ _).trans (ht₀_min ⟨hN₀ n hn, hle⟩)
  · have h1_le : 1 ≤ α n := (le_max_right a₀ 1).trans hgt.le
    exact (min_le_right _ _).trans (gammaStirlingRatio_ge_of_one_le h1_le)

/-- **Example 3 Stirling Tightness (`paper3_extremes.tex:388`).**
When $\alpha_n \to +\infty$ and $\beta_n > 0$, the rescaled Gamma-Laplace integral converges to
$\sqrt{2\pi}$ as $n \to \infty$. -/
theorem example3_gamma_tight {α β : ℕ → ℝ}
    (hα_pos : ∀ n, 0 < α n) (hβ_pos : ∀ n, 0 < β n)
    (hα_top : Tendsto α atTop atTop) :
    Tendsto
      (fun n ↦
        (α n) ^ (-(α n) - 1 / 2) * (β n) ^ (α n + 1) * Real.exp (α n) *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (α n) * Real.exp (-(β n) * x))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) :=
  Asymptotics.tendsto_gamma_stirling_integral hα_pos hβ_pos hα_top

end Papers.arxiv_2202_11673
