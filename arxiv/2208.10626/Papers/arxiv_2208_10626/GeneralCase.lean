module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Alejandro Mas, Dragan
   Vukotić, "Estimates for truncated area functionals on the Bloch space", arXiv:2208.10626,
   https://arxiv.org/abs/2208.10626, DOI: https://doi.org/10.1090/proc/16382. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BlochCarleson.BlochMoebius
public import Papers.arxiv_2208_10626.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# General-Case Truncated Area Bounds, Marty Variation, and Non-Solidity Examples

This module formalizes, under standard Lean axioms, the general-case analysis of the $n$-th
truncated area functional $\Phi_n(f) = \sum_{k=1}^n k |b_k|^2$ on `Complex.DiskBlochSpace`
($\mathcal{B}$) from Efraimidis, Mas, and Vukotić, *Estimates for truncated area functionals on
the Bloch space* (`arXiv:2208.10626v2`).

## Main declarations

* `Papers.arxiv_2208_10626.sum_mul_norm_taylorCoeff_sq_mul_pow_le`,
  `Papers.arxiv_2208_10626.truncatedArea_le_one_div_pow_mul_one_sub`,
  `Papers.arxiv_2208_10626.pow_div_pow_le_one_div_pow_mul_one_sub`,
  `Papers.arxiv_2208_10626.truncatedArea_le_pow_div_pow`,
  `Papers.arxiv_2208_10626.maxTruncatedArea_le_pow_div_pow`:
  integrated radial Parseval inequality and the general upper bound
  $\Phi_n(f) \le \frac{n^n}{(n - 1)^{n - 1}}$ for $n \ge 2$.
* `Papers.arxiv_2208_10626.pow_div_pow_div_mul_wirthsBound_sq`,
  `Papers.arxiv_2208_10626.strictMonoOn_pow_div_pow_div_mul_wirthsBound_sq`,
  `Papers.arxiv_2208_10626.tendsto_pow_div_pow_div_mul_wirthsBound_sq`,
  `Papers.arxiv_2208_10626.thirtyTwo_div_twentySeven_mul_le_pow_div_pow`,
  `Papers.arxiv_2208_10626.pow_div_pow_le_four_div_exp_mul`,
  `Papers.arxiv_2208_10626.mul_wirthsBound_sq_le_pow_div_pow_and_le`,
  `Papers.arxiv_2208_10626.truncatedArea_le_four_div_exp_mul_wirthsBound_sq`,
  `Papers.arxiv_2208_10626.maxTruncatedArea_le_four_div_exp_mul_wirthsBound_sq`:
  ratio formula, strict monotonicity, limit $4 / e$, and two-sided asymptotic-order comparison
  $\frac{32}{27} n B_n^2 \le \frac{n^n}{(n - 1)^{n - 1}} \le \frac{4}{e} n B_n^2$.
* `Papers.arxiv_2208_10626.isNormalizedBlochBall_compMoebius`,
  `Papers.arxiv_2208_10626.truncatedArea_compMoebius_le_of_isExtremalTruncatedArea`,
  `Papers.arxiv_2208_10626.marty_relation_of_isExtremalTruncatedArea`,
  `Papers.arxiv_2208_10626.taylorCoeff_eq_zero_or_succ_eq_zero_of_isExtremalTruncatedArea`,
  `Papers.arxiv_2208_10626.monotone_maxTruncatedArea`,
  `Papers.arxiv_2208_10626.strictMonoOn_maxTruncatedArea_iff`:
  conformal Marty variation for extremal Bloch functions ($b_{n+1} \overline{b_n} = 0$) and the
  equivalence between strict monotonicity of $(M_n)_{n \ge 1}$ and nonvanishing of $b_n$ for all
  extremal functions.
* `Papers.arxiv_2208_10626.norm_le_of_taylorCoeff_eq_norm`,
  `Papers.arxiv_2208_10626.not_isExtremalTruncatedArea_of_taylorCoeff_eq_norm_of_norm_lt`,
  `Papers.arxiv_2208_10626.examplePoly`, `Papers.arxiv_2208_10626.exampleMinus`,
  `Papers.arxiv_2208_10626.examplePlus`, `Papers.arxiv_2208_10626.one_lt_norm_examplePoly`,
  `Papers.arxiv_2208_10626.norm_examplePoly_lt_norm_examplePlus`,
  `Papers.arxiv_2208_10626.norm_exampleMinus_lt_norm_examplePoly`,
  `Papers.arxiv_2208_10626.norm_exampleMinus_lt_examplePoly_lt_examplePlus`,
  `Papers.arxiv_2208_10626.exists_unit_bloch_one_lt_norm_taylorPoly`,
  `Papers.arxiv_2208_10626.exists_unit_bloch_not_solid`:
  majorant Bloch-norm inequality, strict norm separation $\|F\|_{\mathcal{B}} >
  \|p_n\|_{\mathcal{B}} > \|f\|_{\mathcal{B}}$ for $0 < \varepsilon \le 1/5$, Taylor-polynomial
  overshoot $\|p_n(g)\|_{\mathcal{B}} > 1$ on the unit ball, and non-solidity of the Bloch unit
  ball.

## Source correspondence

Corresponds to `arXiv:2208.10626v2`, Section 4:
* Subsection 4.1: Proposition 4, upper bound, optimal value, and asymptotic ratio analysis.
* Subsection 4.2: Marty variation via disc automorphisms and
  strict monotonicity characterization of $(M_n)_{n \ge 1}$.
* Subsection 4.3: polynomial truncation vs. global extremum, failure
  of solidity, and Example 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10626

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Section 1: Integrated Radial Parseval Bound and Asymptotic-Order Upper Estimate -/

private lemma integral_one_div_one_sub_sq_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ ρ in (0 : ℝ)..x, 1 / (1 - ρ) ^ 2 = x / (1 - x) := by
  have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ 1 / (1 - t)) (1 / (1 - ρ) ^ 2) ρ := fun ρ hρ ↦ by
    rw [uIcc_of_le hx0] at hρ
    have h1ρ : 1 - ρ ≠ 0 := by linarith [hρ.2.trans_lt hx1]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 / (1 - t))
        ((0 * (1 - ρ) - 1 * (0 - 1)) / (1 - ρ) ^ 2) ρ :=
      (hasDerivAt_const ρ (1 : ℝ)).div
        ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id' ρ)) h1ρ
    exact hd.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ 1 / (1 - ρ) ^ 2) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx0]
    exact continuousOn_const.div ((continuous_const.sub continuous_id').pow 2).continuousOn
      fun ρ hρ ↦ pow_ne_zero 2 (by linarith [hρ.2.trans_lt hx1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  field_simp [h1x]; ring

private lemma continuous_sum_Icc (n : ℕ) (h : ℕ → ℝ → ℝ) (hc : ∀ k, Continuous (h k)) :
    Continuous fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, h k t := by
  induction n with
  | zero => simpa using continuous_const
  | succ m ihm =>
    have heq : (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 (m + 1), h k t) =
        fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 m, h k t) + h (m + 1) t :=
      funext fun t ↦ Finset.sum_Icc_succ_top (by omega) (fun k ↦ h k t)
    rw [heq]
    exact ihm.add (hc (m + 1))

private lemma sum_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm (f : DiskBlochSpace) (n : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * x ^ (k - 1) ≤
      f.seminorm ^ 2 / (1 - x) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [sub_zero, div_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [f.seminorm_nonneg]
    · have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
          (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * (0 : ℝ) ^ (k - 1) =
            ‖DiskBlochSpace.taylorCoeffCLM 1 f‖ ^ 2 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k hk hk1; rw [Finset.mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
        · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hn_pos⟩))
      have h1 := norm_taylorCoeff_le_wirthsBound_mul_seminorm f le_rfl
      rw [wirthsBound_one, one_mul] at h1
      rw [hsum_eq]; nlinarith [norm_nonneg (DiskBlochSpace.taylorCoeffCLM 1 f), f.seminorm_nonneg]
  · set G : ℝ → ℝ := fun ρ ↦
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ k
    set g : ℝ → ℝ := fun ρ ↦
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (k - 1)
    have hG_deriv : ∀ ρ : ℝ, HasDerivAt G (g ρ) ρ := fun ρ ↦ by
      have hterm_d : ∀ k ∈ Finset.Icc 1 n,
          HasDerivAt
            (fun t : ℝ ↦ (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * t ^ k)
            ((k : ℝ) ^ 2 * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * ρ ^ (k - 1)) ρ :=
        fun k _ ↦ by
          convert (hasDerivAt_pow k ρ).const_mul
            ((k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2) using 1
          ring
      have hd := HasDerivAt.sum hterm_d
      have hG_eq : (∑ k ∈ Finset.Icc 1 n,
          fun t : ℝ ↦ (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * t ^ k) = G := by
        ext t; simp [G, Finset.sum_apply]
      rwa [hG_eq] at hd
    have hg_cont : Continuous g :=
      continuous_sum_Icc n _ fun k ↦ continuous_const.mul (continuous_pow (k - 1))
    have hint_lhs : IntervalIntegrable g volume 0 x := hg_cont.intervalIntegrable 0 x
    have hint_rhs : IntervalIntegrable (fun ρ : ℝ ↦ f.seminorm ^ 2 / (1 - ρ) ^ 2) volume 0 x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx_pos.le]
      exact continuousOn_const.div ((continuous_const.sub continuous_id').pow 2).continuousOn
        fun ρ hρ ↦ pow_ne_zero 2 (by linarith [hρ.2.trans_lt hx1])
    have hmono := intervalIntegral.integral_mono_on hx_pos.le hint_lhs hint_rhs fun ρ hρ ↦
      sum_sq_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f n hρ.1 (hρ.2.trans_lt hx1)
    have hlhs_eq : ∫ ρ in (0 : ℝ)..x, g ρ =
        x * ∑ k ∈ Finset.Icc 1 n,
          (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * x ^ (k - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hG_deriv ρ) hint_lhs]
      have hG0 : G 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
      rw [hG0, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hpow : x ^ k = x * x ^ (k - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk.1, Nat.pred_eq_sub_one, pow_succ']
      rw [hpow]; ring
    have hrhs_eq : (∫ ρ in (0 : ℝ)..x, f.seminorm ^ 2 / (1 - ρ) ^ 2) =
        x * (f.seminorm ^ 2 / (1 - x)) := by
      have hpull : (fun ρ : ℝ ↦ f.seminorm ^ 2 / (1 - ρ) ^ 2) =
          fun ρ : ℝ ↦ f.seminorm ^ 2 * (1 / (1 - ρ) ^ 2) := by ext ρ; ring
      rw [hpull, intervalIntegral.integral_const_mul,
        integral_one_div_one_sub_sq_eq hx_pos.le hx1]; ring
    rw [hlhs_eq, hrhs_eq] at hmono
    exact le_of_mul_le_mul_left hmono hx_pos

/-- Integrated radial Parseval inequality for `f : DiskBlochSpace` with `‖f‖ ≤ 1` and `f 0 = 0`:
for every `n : ℕ` and `0 ≤ x < 1`,
$\sum_{k=1}^n k |b_k|^2 x^{k - 1} \le \frac{1}{1 - x}$. -/
theorem sum_mul_norm_taylorCoeff_sq_mul_pow_le {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1)
    (hf0 : f 0 = 0) (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * x ^ (k - 1) ≤
      1 / (1 - x) := by
  have hsem : f.seminorm ≤ 1 := by
    rw [f.norm_eq_norm_zero_add_seminorm, hf0, norm_zero, zero_add] at hf; exact hf
  exact (sum_mul_norm_taylorCoeff_sq_mul_pow_le_seminorm f n hx0 hx1).trans
    (div_le_div_of_nonneg_right (by nlinarith [f.seminorm_nonneg]) (sub_pos.mpr hx1).le)

/-- Parametric radial upper bound on `truncatedArea n f`: for `‖f‖ ≤ 1`, `f 0 = 0`, `1 ≤ n`, and
`0 < x < 1`, $\Phi_n(f) \le \frac{1}{x^{n - 1}(1 - x)}$. -/
theorem truncatedArea_le_one_div_pow_mul_one_sub {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1)
    (hf0 : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    truncatedArea n f ≤ 1 / (x ^ (n - 1) * (1 - x)) := by
  have hmul : x ^ (n - 1) * truncatedArea n f ≤
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * x ^ (k - 1) := by
    rw [truncatedArea_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpow : x ^ (n - 1) ≤ x ^ (k - 1) := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
    calc x ^ (n - 1) * ((k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2)
        = (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * x ^ (n - 1) := by ring
      _ ≤ (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k f‖ ^ 2 * x ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hbd := hmul.trans (sum_mul_norm_taylorCoeff_sq_mul_pow_le hf hf0 n hx0.le hx1)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [le_div_iff₀ (mul_pos (pow_pos hx0 _) h1x)]
  calc truncatedArea n f * (x ^ (n - 1) * (1 - x))
      = (x ^ (n - 1) * truncatedArea n f) * (1 - x) := by ring
    _ ≤ (1 / (1 - x)) * (1 - x) := mul_le_mul_of_nonneg_right hbd h1x.le
    _ = 1 := div_mul_cancel₀ 1 h1x.ne'

/-- On `(0, 1)`, the function $x \mapsto \frac{1}{x^{n - 1}(1 - x)}$ (`2 ≤ n`) attains its global
minimum $\frac{n^n}{(n - 1)^{n - 1}}$ at $x = \frac{n - 1}{n}$. -/
theorem pow_div_pow_le_one_div_pow_mul_one_sub {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) ≤ 1 / (x ^ (n - 1) * (1 - x)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  set u₁ : ℝ := (n : ℝ) * x / ((n : ℝ) - 1)
  set u₂ : ℝ := (n : ℝ) * (1 - x)
  have hu₁ : 0 < u₁ := div_pos (mul_pos hn_pos hx0) hn1_pos
  have hu₂ : 0 < u₂ := mul_pos hn_pos (sub_pos.mpr hx1)
  have hexp₁ : u₁ ^ (n - 1) ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (u₁ - 1)) := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ hu₁.le
      (by linarith [Real.add_one_le_exp (u₁ - 1)] : u₁ ≤ Real.exp (u₁ - 1)) (n - 1)
  have hexp₂ : u₂ ≤ Real.exp (u₂ - 1) := by linarith [Real.add_one_le_exp (u₂ - 1)]
  have hprod_le : u₁ ^ (n - 1) * u₂ ≤ 1 := by
    have hzero : ((n - 1 : ℕ) : ℝ) * (u₁ - 1) + (u₂ - 1) = 0 := by
      rw [hsub_cast]; dsimp [u₁, u₂]; field_simp [hn1_pos.ne']; ring
    exact (mul_le_mul hexp₁ hexp₂ hu₂.le (Real.exp_nonneg _)).trans_eq
      ((Real.exp_add _ _).symm.trans (by rw [hzero, Real.exp_zero]))
  have hprod_eq : u₁ ^ (n - 1) * u₂ =
      ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1)) * (x ^ (n - 1) * (1 - x)) := by
    have hp : (n : ℝ) ^ (n - 1) * (n : ℝ) = (n : ℝ) ^ n := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    dsimp [u₁, u₂]; rw [div_pow, mul_pow]
    field_simp [(pow_pos hn1_pos (n - 1)).ne']
    rw [← hp]
  rw [hprod_eq] at hprod_le
  exact (le_div_iff₀ (mul_pos (pow_pos hx0 _) (sub_pos.mpr hx1))).mpr hprod_le

/-- General truncated area upper bound on the normalized Bloch unit ball: for `‖f‖ ≤ 1`, `f 0 = 0`,
and `2 ≤ n`, $\Phi_n(f) \le \frac{n^n}{(n - 1)^{n - 1}}$. -/
theorem truncatedArea_le_pow_div_pow {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1) (hf0 : f 0 = 0) {n : ℕ}
    (hn : 2 ≤ n) :
    truncatedArea n f ≤ (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set x : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  have hx0 : 0 < x := div_pos hn1_pos hn_pos
  have hx1 : x < 1 := (div_lt_one hn_pos).mpr (by linarith)
  refine (truncatedArea_le_one_div_pow_mul_one_sub hf hf0 (by omega) hx0 hx1).trans_eq ?_
  have h1x : 1 - x = 1 / (n : ℝ) := by dsimp [x]; field_simp [hn_pos.ne']; ring
  have hp : (n : ℝ) * (n : ℝ) ^ (n - 1) = (n : ℝ) ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [h1x]; dsimp [x]; rw [div_pow]
  field_simp [hn_pos.ne', (pow_pos hn_pos (n - 1)).ne', (pow_pos hn1_pos (n - 1)).ne']
  exact hp

/-- Supremum version of the general truncated area upper bound: for `2 ≤ n`,
$M_n \le \frac{n^n}{(n - 1)^{n - 1}}$. -/
theorem maxTruncatedArea_le_pow_div_pow {n : ℕ} (hn : 2 ≤ n) :
    maxTruncatedArea n ≤ (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) := by
  obtain ⟨F, hF⟩ := exists_isExtremalTruncatedArea n
  rw [isExtremalTruncatedArea_iff, isNormalizedBlochBall_iff] at hF
  exact hF.2 ▸ truncatedArea_le_pow_div_pow hF.1.2 hF.1.1 hn

/-- Exact algebraic ratio between the general bound $\frac{n^n}{(n - 1)^{n - 1}}$ and the
monomial value $n B_n^2$ for `2 ≤ n`:
$\frac{n^n / (n - 1)^{n - 1}}{n B_n^2} = \frac{4}{((n + 1)/n)^{n + 1}}$. -/
theorem pow_div_pow_div_mul_wirthsBound_sq {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1)) / ((n : ℝ) * wirthsBound n ^ 2) =
      4 / (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [wirthsBound_sq_of_two_le hn, div_pow]
  field_simp [hn_pos.ne', (pow_pos hn_pos (n + 1)).ne', (pow_pos hn1_pos (n - 1)).ne',
    (pow_pos hnp1_pos (n + 1)).ne']
  rw [pow_succ (n : ℝ) n]

private noncomputable def upperExpLogAux (x : ℝ) : ℝ :=
  (x + 1) * Real.log ((x + 1) / x)

private lemma hasDerivAt_upperExpLogAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt upperExpLogAux (Real.log ((x + 1) / x) - 1 / x) x := by
  have hxp1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id' x).add_const 1
  have hl1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x := by
    simpa [one_div] using ((hasDerivAt_id' x).add_const 1).log hxp1.ne'
  have hl2 : HasDerivAt Real.log (1 / x) x := by
    simpa [one_div] using (hasDerivAt_id' x).log hx.ne'
  have hcongr : upperExpLogAux =ᶠ[𝓝 x]
      fun t : ℝ ↦ (t + 1) * (Real.log (t + 1) - Real.log t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have htp0 : 0 < t := mem_Ioi.mp ht
    simp only [upperExpLogAux, Real.log_div (by linarith : t + 1 ≠ 0) htp0.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
  convert h1.fun_mul (hl1.fun_sub hl2) using 1
  rw [Real.log_div hxp1.ne' hx.ne']; field_simp [hx.ne', hxp1.ne']; ring

private lemma one_lt_upperExpLogAux_and_lt {x : ℝ} (hx : 0 < x) :
    1 < upperExpLogAux x ∧ upperExpLogAux x < 1 + 1 / x := by
  have hxp1 : 0 < x + 1 := by linarith
  have hlow_exp : x / (x + 1) < Real.exp (-(1 / (x + 1))) := by
    have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr (one_div_ne_zero hxp1.ne'))
    rwa [show -(1 / (x + 1)) + 1 = x / (x + 1) by field_simp [hxp1.ne']; ring] at h1
  have hlow_log : 1 / (x + 1) < Real.log ((x + 1) / x) := by
    have h1 := Real.log_lt_log (div_pos hx hxp1) hlow_exp
    rw [Real.log_exp, show x / (x + 1) = (((x + 1) / x))⁻¹ by field_simp [hx.ne', hxp1.ne'],
      Real.log_inv] at h1
    linarith
  have hhigh_exp : (x + 1) / x < Real.exp (1 / x) := by
    have h1 := Real.add_one_lt_exp (one_div_ne_zero hx.ne')
    rwa [show 1 / x + 1 = (x + 1) / x by field_simp [hx.ne']; ring] at h1
  have hhigh_log : Real.log ((x + 1) / x) < 1 / x := by
    simpa [Real.log_exp] using Real.log_lt_log (div_pos hxp1 hx) hhigh_exp
  exact ⟨by calc (1 : ℝ) = (x + 1) * (1 / (x + 1)) := by field_simp [hxp1.ne']
    _ < (x + 1) * Real.log ((x + 1) / x) := mul_lt_mul_of_pos_left hlow_log hxp1,
    by calc (x + 1) * Real.log ((x + 1) / x) < (x + 1) * (1 / x) :=
          mul_lt_mul_of_pos_left hhigh_log hxp1
      _ = 1 + 1 / x := by field_simp [hx.ne']⟩

private lemma strictAntiOn_upperExpLogAux : StrictAntiOn upperExpLogAux (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_upperExpLogAux (mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [(hasDerivAt_upperExpLogAux hx0).deriv]
  have h1 := Real.add_one_lt_exp (one_div_ne_zero hx0.ne')
  rw [show 1 / x + 1 = (x + 1) / x by field_simp [hx0.ne']; ring] at h1
  have hlog : Real.log ((x + 1) / x) < 1 / x := by
    simpa [Real.log_exp] using Real.log_lt_log (div_pos (by linarith) hx0) h1
  linarith

private lemma exp_upperExpLogAux_nat {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (upperExpLogAux (n : ℝ)) = (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_pos : 0 < ((n : ℝ) + 1) / (n : ℝ) := div_pos (by linarith) hn_pos
  calc Real.exp (upperExpLogAux (n : ℝ))
      = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ))) := by
          rw [upperExpLogAux]; push_cast; rfl
    _ = (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) := by rw [Real.exp_nat_mul, Real.exp_log hdiv_pos]

private lemma exp_one_lt_one_add_div_pow_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 < (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) := by
  rw [← exp_upperExpLogAux_nat hn]
  exact Real.exp_lt_exp.mpr (one_lt_upperExpLogAux_and_lt (Nat.cast_pos.mpr hn)).1

/-- The ratio sequence $n \mapsto \frac{n^n / (n - 1)^{n - 1}}{n B_n^2}$ is strictly increasing on
`{n : ℕ | 2 ≤ n}`. -/
theorem strictMonoOn_pow_div_pow_div_mul_wirthsBound_sq :
    StrictMonoOn
      (fun n : ℕ ↦ ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1)) / ((n : ℝ) * wirthsBound n ^ 2))
      (Set.Ici 2) := by
  intro m hm n hn hmn
  dsimp only
  rw [pow_div_pow_div_mul_wirthsBound_sq (mem_Ici.mp hm),
    pow_div_pow_div_mul_wirthsBound_sq (mem_Ici.mp hn)]
  have hm2 : 2 ≤ m := mem_Ici.mp hm
  have hlog : upperExpLogAux (n : ℝ) < upperExpLogAux (m : ℝ) :=
    strictAntiOn_upperExpLogAux
      (show (0 : ℝ) < (m : ℝ) by exact_mod_cast (by omega : 0 < m))
      (show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hmn)
  have hpow : (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) < (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) := by
    rw [← exp_upperExpLogAux_nat (by omega), ← exp_upperExpLogAux_nat (by omega)]
    exact Real.exp_lt_exp.mpr hlog
  exact div_lt_div_of_pos_left (by norm_num)
    ((Real.exp_pos 1).trans (exp_one_lt_one_add_div_pow_succ (by omega))) hpow

/-- The ratio sequence $n \mapsto \frac{n^n / (n - 1)^{n - 1}}{n B_n^2}$ converges to $4 / e$ as
$n \to \infty$. -/
theorem tendsto_pow_div_pow_div_mul_wirthsBound_sq :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1)) / ((n : ℝ) * wirthsBound n ^ 2))
      atTop (𝓝 (4 / Real.exp 1)) := by
  have hlog_lim : Tendsto (fun n : ℕ ↦ upperExpLogAux (n : ℝ)) atTop (𝓝 1) := by
    have hup_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa [one_div] using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact (one_lt_upperExpLogAux_and_lt (Nat.cast_pos.mpr hn)).1.le
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact (one_lt_upperExpLogAux_and_lt (Nat.cast_pos.mpr hn)).2.le
  have hexp_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1))
      atTop (𝓝 (Real.exp 1)) := by
    refine ((Real.continuous_exp.tendsto 1).comp hlog_lim).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact exp_upperExpLogAux_nat hn
  refine (tendsto_const_nhds.div hexp_lim (Real.exp_ne_zero 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact (pow_div_pow_div_mul_wirthsBound_sq hn).symm

/-- Lower comparison $\frac{32}{27} n B_n^2 \le \frac{n^n}{(n - 1)^{n - 1}}$ for all `2 ≤ n`. -/
theorem thirtyTwo_div_twentySeven_mul_le_pow_div_pow {n : ℕ} (hn : 2 ≤ n) :
    (32 / 27 : ℝ) * ((n : ℝ) * wirthsBound n ^ 2) ≤ (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) := by
  have hden_pos : 0 < (n : ℝ) * wirthsBound n ^ 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (wirthsBound_pos (by omega)))
  have hmono : (((2 : ℕ) : ℝ) ^ 2 / (((2 : ℕ) : ℝ) - 1) ^ (2 - 1)) /
      (((2 : ℕ) : ℝ) * wirthsBound 2 ^ 2) ≤
      ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1)) / ((n : ℝ) * wirthsBound n ^ 2) :=
    strictMonoOn_pow_div_pow_div_mul_wirthsBound_sq.monotoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn) hn
  rw [pow_div_pow_div_mul_wirthsBound_sq (le_rfl : 2 ≤ 2)] at hmono
  norm_num at hmono
  exact (le_div_iff₀ hden_pos).mp hmono

/-- Upper comparison $\frac{n^n}{(n - 1)^{n - 1}} \le \frac{4}{e} n B_n^2$ for all `2 ≤ n`. -/
theorem pow_div_pow_le_four_div_exp_mul {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) ≤
      (4 / Real.exp 1) * ((n : ℝ) * wirthsBound n ^ 2) := by
  have hden_pos : 0 < (n : ℝ) * wirthsBound n ^ 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos (wirthsBound_pos (by omega)))
  have hlt : ((n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1)) / ((n : ℝ) * wirthsBound n ^ 2) <
      4 / Real.exp 1 := by
    rw [pow_div_pow_div_mul_wirthsBound_sq hn]
    exact div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1)
      (exp_one_lt_one_add_div_pow_succ (by omega))
  exact (div_le_iff₀ hden_pos).mp hlt.le

/-- Two-sided asymptotic-order comparison for all `2 ≤ n`:
$\frac{32}{27} n B_n^2 \le \frac{n^n}{(n - 1)^{n - 1}} \le \frac{4}{e} n B_n^2$. -/
theorem mul_wirthsBound_sq_le_pow_div_pow_and_le {n : ℕ} (hn : 2 ≤ n) :
    (32 / 27 : ℝ) * ((n : ℝ) * wirthsBound n ^ 2) ≤ (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) ∧
      (n : ℝ) ^ n / ((n : ℝ) - 1) ^ (n - 1) ≤
        (4 / Real.exp 1) * ((n : ℝ) * wirthsBound n ^ 2) :=
  ⟨thirtyTwo_div_twentySeven_mul_le_pow_div_pow hn, pow_div_pow_le_four_div_exp_mul hn⟩

/-- Asymptotic-order truncated area bound on the normalized Bloch unit ball: for `‖f‖ ≤ 1`,
`f 0 = 0`, and `2 ≤ n`, $\Phi_n(f) \le \frac{4}{e} n B_n^2$. -/
theorem truncatedArea_le_four_div_exp_mul_wirthsBound_sq {f : DiskBlochSpace} (hf : ‖f‖ ≤ 1)
    (hf0 : f 0 = 0) {n : ℕ} (hn : 2 ≤ n) :
    truncatedArea n f ≤ (4 / Real.exp 1) * ((n : ℝ) * wirthsBound n ^ 2) :=
  (truncatedArea_le_pow_div_pow hf hf0 hn).trans (pow_div_pow_le_four_div_exp_mul hn)

/-- Asymptotic-order bound on the extremal constant $M_n$: for `2 ≤ n`,
$M_n \le \frac{4}{e} n B_n^2$. -/
theorem maxTruncatedArea_le_four_div_exp_mul_wirthsBound_sq {n : ℕ} (hn : 2 ≤ n) :
    maxTruncatedArea n ≤ (4 / Real.exp 1) * ((n : ℝ) * wirthsBound n ^ 2) :=
  (maxTruncatedArea_le_pow_div_pow hn).trans (pow_div_pow_le_four_div_exp_mul hn)

/-! ### Section 2: Marty Variation and Strict Monotonicity Characterization of $(M_n)$ -/

/-- Conformal invariance of the normalized Bloch unit ball: for any `F : DiskBlochSpace` with
`‖F‖ ≤ 1` and `w ∈ Metric.ball (0 : ℂ) 1`, `F.compMoebius hw` lies in the normalized Bloch unit
ball. -/
theorem isNormalizedBlochBall_compMoebius {F : DiskBlochSpace} (hF : ‖F‖ ≤ 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    IsNormalizedBlochBall (F.compMoebius hw) := by
  rw [isNormalizedBlochBall_iff]
  refine ⟨F.compMoebius_zero hw, ?_⟩
  rw [F.norm_compMoebius hw]
  linarith [F.norm_eq_norm_zero_add_seminorm, norm_nonneg (F 0)]

/-- Extremal competition under disc automorphisms: if `F` is extremal for `maxTruncatedArea n` and
`w ∈ Metric.ball (0 : ℂ) 1`, then `truncatedArea n (F.compMoebius hw) ≤ truncatedArea n F`. -/
theorem truncatedArea_compMoebius_le_of_isExtremalTruncatedArea {n : ℕ} {F : DiskBlochSpace}
    (hF : IsExtremalTruncatedArea n F) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    truncatedArea n (F.compMoebius hw) ≤ truncatedArea n F := by
  rw [isExtremalTruncatedArea_iff] at hF
  exact hF.2.symm ▸ truncatedArea_le_maxTruncatedArea
    (isNormalizedBlochBall_compMoebius (isNormalizedBlochBall_iff.mp hF.1).2 hw)

private noncomputable def martyIntegrand (F : DiskBlochSpace) (u : ℂ) (k : ℕ) (t : ℝ)
    (z : ℂ) : ℂ :=
  (z ^ (k + 1))⁻¹ * (F ((z + (t : ℂ) * u) / (1 + (t : ℂ) * star u * z)) - F ((t : ℂ) * u))

private noncomputable def martyIntegrandDeriv (F : DiskBlochSpace) (u : ℂ) (k : ℕ) (t : ℝ)
    (z : ℂ) : ℂ :=
  (z ^ (k + 1))⁻¹ *
    (deriv F ((z + (t : ℂ) * u) / (1 + (t : ℂ) * star u * z)) *
        ((u - star u * z ^ 2) / (1 + (t : ℂ) * star u * z) ^ 2) -
      deriv F ((t : ℂ) * u) * u)

private noncomputable def martyCoeff (F : DiskBlochSpace) (u : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), martyIntegrand F u k t z

private lemma marty_moebius_bounds {u w z : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 1 / 4)
    (hz : ‖z‖ ≤ 1 / 2) :
    w * u ∈ ball (0 : ℂ) 1 ∧ 1 + w * star u * z ≠ 0 ∧
      (z + w * u) / (1 + w * star u * z) ∈ ball (0 : ℂ) 1 := by
  have hwu : ‖w * u‖ ≤ 1 / 4 := by rw [norm_mul, hu, mul_one]; exact hw
  have hwuz : ‖w * star u * z‖ ≤ 1 / 8 := by
    rw [norm_mul, norm_mul, norm_star, hu, mul_one]; nlinarith [norm_nonneg w, norm_nonneg z]
  have hden_ge : 7 / 8 ≤ ‖1 + w * star u * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(w * star u * z))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
  have hden_pos : 0 < ‖1 + w * star u * z‖ := by linarith
  have hnum_le : ‖z + w * u‖ ≤ 3 / 4 := (norm_add_le z (w * u)).trans (by linarith)
  refine ⟨mem_ball_zero_iff.mpr (hwu.trans_lt (by norm_num)), norm_ne_zero_iff.mp hden_pos.ne',
    mem_ball_zero_iff.mpr ?_⟩
  rw [norm_div, div_lt_one hden_pos]; linarith

private lemma taylorCoeffCLM_eq_circleIntegral (g : DiskBlochSpace) (k : ℕ) :
    DiskBlochSpace.taylorCoeffCLM k g =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * g z := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) (1 / 2)) :=
    (g.differentiableOn.mono
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))).diffContOnCl_ball subset_rfl
  have hci : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * g z =
      (2 * π * I / k.factorial) * iteratedDeriv k g 0 := by
    simpa only [sub_zero, one_div, smul_eq_mul] using
      hdiff.circleIntegral_one_div_sub_pow_smul k (mem_ball_self hR)
  rw [DiskBlochSpace.taylorCoeffCLM_apply, hci]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2pi]

private lemma martyCoeff_eq_taylorCoeff_compMoebius (F : DiskBlochSpace) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) {t : ℝ} (ht : t ∈ closedBall (0 : ℝ) (1 / 4)) :
    martyCoeff F u k t =
      DiskBlochSpace.taylorCoeffCLM k (F.compMoebius (by
        have ht_le : |t| ≤ 1 / 4 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
        exact (marty_moebius_bounds hu (w := (t : ℂ)) (z := 0)
          (by simpa [Complex.norm_real] using ht_le) (by simp)).1)) := by
  have ht_le : |t| ≤ 1 / 4 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
  have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 :=
    (marty_moebius_bounds hu (w := (t : ℂ)) (z := 0)
      (by simpa [Complex.norm_real] using ht_le) (by simp)).1
  rw [martyCoeff, taylorCoeffCLM_eq_circleIntegral (F.compMoebius htu) k]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
  have hz_mem : z ∈ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (sphere_subset_closedBall hz)
  rw [martyIntegrand, F.compMoebius_apply_of_mem htu hz_mem]
  have hstar : (starRingEnd ℂ) ((t : ℂ) * u) = (t : ℂ) * star u := by simp [mul_comm]
  rw [hstar]

private lemma martyCoeff_zero (F : DiskBlochSpace) {u : ℂ} (hu : ‖u‖ = 1) (hF0 : F 0 = 0)
    (k : ℕ) :
    martyCoeff F u k 0 = DiskBlochSpace.taylorCoeffCLM k F := by
  rw [martyCoeff_eq_taylorCoeff_compMoebius F hu k (mem_closedBall_self (by norm_num))]
  congr 1
  refine DiskBlochSpace.ext_on_ball fun z hz ↦ ?_
  rw [F.compMoebius_apply_of_mem _ hz]; simp [hF0]

private lemma hasDerivAt_martyIntegrand (F : DiskBlochSpace) {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |(1 / 2 : ℝ)|) {t : ℝ}
    (ht : t ∈ closedBall (0 : ℝ) (1 / 4)) :
    HasDerivAt (fun x : ℝ ↦ martyIntegrand F u k x z) (martyIntegrandDeriv F u k t z) t := by
  have hz_le : ‖z‖ ≤ 1 / 2 :=
    (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hz : ‖z‖ = 1 / 2).le
  have ht_le : ‖(t : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real]; simpa [Real.dist_eq] using mem_closedBall.mp ht
  obtain ⟨hbu, hden_ne, hbmoeb⟩ := marty_moebius_bounds hu ht_le hz_le
  have hnum_d : HasDerivAt (fun w : ℂ ↦ z + w * u) u (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const u).const_add z
  have hden_d : HasDerivAt (fun w : ℂ ↦ 1 + w * star u * z) (star u * z) (t : ℂ) := by
    simpa [mul_assoc] using ((hasDerivAt_id (t : ℂ)).mul_const (star u * z)).const_add 1
  have hmoeb_d : HasDerivAt (fun w : ℂ ↦ (z + w * u) / (1 + w * star u * z))
      ((u - star u * z ^ 2) / (1 + (t : ℂ) * star u * z) ^ 2) (t : ℂ) := by
    convert hnum_d.div hden_d hden_ne using 1; ring
  have hF1 := (F.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hbmoeb)).hasDerivAt.comp
    (t : ℂ) hmoeb_d
  have hF2 := (F.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hbu)).hasDerivAt.comp
    (t : ℂ) (by simpa using (hasDerivAt_id (t : ℂ)).mul_const u)
  exact ((hF1.sub hF2).const_mul (z ^ (k + 1))⁻¹).comp_ofReal

private lemma continuousOn_martyIntegrand_prod (F : DiskBlochSpace) {u : ℂ} (hu : ‖u‖ = 1)
    (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℂ ↦ martyIntegrand F u k p.1 p.2)
      (closedBall (0 : ℝ) (1 / 4) ×ˢ sphere (0 : ℂ) (1 / 2)) ∧
      ContinuousOn (fun p : ℝ × ℂ ↦ martyIntegrandDeriv F u k p.1 p.2)
        (closedBall (0 : ℝ) (1 / 4) ×ˢ sphere (0 : ℂ) (1 / 2)) := by
  set K : Set (ℝ × ℂ) := closedBall (0 : ℝ) (1 / 4) ×ˢ sphere (0 : ℂ) (1 / 2)
  have hmem : ∀ p ∈ K, (p.1 : ℂ) * u ∈ ball (0 : ℂ) 1 ∧
      1 + (p.1 : ℂ) * star u * p.2 ≠ 0 ∧
      (p.2 + (p.1 : ℂ) * u) / (1 + (p.1 : ℂ) * star u * p.2) ∈ ball (0 : ℂ) 1 ∧
      p.2 ^ (k + 1) ≠ 0 := fun p hp ↦ by
    have ht_le : ‖(p.1 : ℂ)‖ ≤ 1 / 4 := by
      rw [Complex.norm_real]; simpa [Real.dist_eq] using mem_closedBall.mp hp.1
    have hz_eq : ‖p.2‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hp.2
    obtain ⟨h1, h2, h3⟩ := marty_moebius_bounds hu ht_le hz_eq.le
    exact ⟨h1, h2, h3, pow_ne_zero (k + 1) (norm_ne_zero_iff.mp (by linarith))⟩
  have hc_t : ContinuousOn (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) K :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have hc_z : ContinuousOn (fun p : ℝ × ℂ ↦ p.2) K := continuous_snd.continuousOn
  have hc_tu : ContinuousOn (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * u) K := hc_t.mul continuousOn_const
  have hc_den : ContinuousOn (fun p : ℝ × ℂ ↦ 1 + (p.1 : ℂ) * star u * p.2) K :=
    continuousOn_const.add ((hc_t.mul continuousOn_const).mul hc_z)
  have hc_moeb : ContinuousOn
      (fun p : ℝ × ℂ ↦ (p.2 + (p.1 : ℂ) * u) / (1 + (p.1 : ℂ) * star u * p.2)) K :=
    (hc_z.add hc_tu).div hc_den fun p hp ↦ (hmem p hp).2.1
  have hc_invz : ContinuousOn (fun p : ℝ × ℂ ↦ (p.2 ^ (k + 1))⁻¹) K :=
    (hc_z.pow (k + 1)).inv₀ fun p hp ↦ (hmem p hp).2.2.2
  refine ⟨hc_invz.mul
    ((F.differentiableOn.continuousOn.comp hc_moeb fun p hp ↦ (hmem p hp).2.2.1).sub
      (F.differentiableOn.continuousOn.comp hc_tu fun p hp ↦ (hmem p hp).1)), ?_⟩
  have hc_dF1 : ContinuousOn
      (fun p : ℝ × ℂ ↦ deriv F ((p.2 + (p.1 : ℂ) * u) / (1 + (p.1 : ℂ) * star u * p.2))) K :=
    F.analyticOnNhd.deriv.continuousOn.comp hc_moeb fun p hp ↦ (hmem p hp).2.2.1
  have hc_dF2 : ContinuousOn (fun p : ℝ × ℂ ↦ deriv F ((p.1 : ℂ) * u)) K :=
    F.analyticOnNhd.deriv.continuousOn.comp hc_tu fun p hp ↦ (hmem p hp).1
  have hc_rat : ContinuousOn
      (fun p : ℝ × ℂ ↦ (u - star u * p.2 ^ 2) / (1 + (p.1 : ℂ) * star u * p.2) ^ 2) K :=
    (continuousOn_const.sub (continuousOn_const.mul (hc_z.pow 2))).div (hc_den.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hmem p hp).2.1
  exact hc_invz.mul ((hc_dF1.mul hc_rat).sub (hc_dF2.mul continuousOn_const))

private lemma circleIntegral_inv_pow_deriv_eq (F : DiskBlochSpace) (j : ℕ) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (j + 1))⁻¹ * deriv F z =
      ((j + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (j + 1) F := by
  have hR : (0 : ℝ) < 1 / 2 := by norm_num
  have hdiff : DiffContOnCl ℂ (deriv F) (ball (0 : ℂ) (1 / 2)) :=
    (F.analyticOnNhd.deriv.differentiableOn.mono
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))).diffContOnCl_ball subset_rfl
  have hci : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (j + 1))⁻¹ * deriv F z =
      (2 * π * I / j.factorial) * iteratedDeriv j (deriv F) 0 := by
    simpa only [sub_zero, one_div, smul_eq_mul] using
      hdiff.circleIntegral_one_div_sub_pow_smul j (mem_ball_self hR)
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hci, DiskBlochSpace.taylorCoeffCLM_apply, iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [h2pi, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)]

private lemma circleIntegral_inv_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hdiff : DiffContOnCl ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball (0 : ℂ) (1 / 2)) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl_ball subset_rfl
  simpa [iteratedDeriv_const, hk0] using hdiff.circleIntegral_one_div_sub_pow_smul k
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))

private lemma circleIntegral_martyIntegrandDeriv_zero (F : DiskBlochSpace) (u : ℂ) {k : ℕ}
    (hk : 1 ≤ k) :
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), martyIntegrandDeriv F u k 0 z =
      ((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) F * u -
        ((k - 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k - 1) F * star u := by
  have hR_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hderiv_cont : ContinuousOn (deriv F) (sphere (0 : ℂ) (1 / 2)) :=
    F.analyticOnNhd.deriv.continuousOn.mono
      (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))
  have hinv_cont : ∀ m : ℕ, ContinuousOn (fun z : ℂ ↦ (z ^ m)⁻¹) (sphere (0 : ℂ) (1 / 2)) :=
    fun m ↦ (continuous_id'.continuousOn.pow m).inv₀ fun z hz ↦ by
      have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
      exact pow_ne_zero m (norm_ne_zero_iff.mp (by linarith))
  have hint1 : CircleIntegrable (fun z : ℂ ↦ u * ((z ^ (k + 1))⁻¹ * deriv F z)) 0 (1 / 2) :=
    (continuousOn_const.mul ((hinv_cont (k + 1)).mul hderiv_cont)).circleIntegrable hR_nn
  have hint2 : CircleIntegrable
      (fun z : ℂ ↦ star u * ((z ^ (k + 1))⁻¹ * z ^ 2 * deriv F z)) 0 (1 / 2) :=
    (continuousOn_const.mul
      (((hinv_cont (k + 1)).mul (continuous_id'.continuousOn.pow 2)).mul
        hderiv_cont)).circleIntegrable hR_nn
  have hint12 : CircleIntegrable
      (fun z : ℂ ↦ u * ((z ^ (k + 1))⁻¹ * deriv F z) -
        star u * ((z ^ (k + 1))⁻¹ * z ^ 2 * deriv F z)) 0 (1 / 2) := hint1.sub hint2
  have hint3 : CircleIntegrable (fun z : ℂ ↦ (deriv F 0 * u) * (z ^ (k + 1))⁻¹) 0 (1 / 2) :=
    (continuousOn_const.mul (hinv_cont (k + 1))).circleIntegrable hR_nn
  have hcongr : ∮ z in C(0, (1 / 2 : ℝ)), martyIntegrandDeriv F u k 0 z =
      ∮ z in C(0, (1 / 2 : ℝ)),
        ((u * ((z ^ (k + 1))⁻¹ * deriv F z) -
            star u * ((z ^ (k + 1))⁻¹ * z ^ 2 * deriv F z)) -
          (deriv F 0 * u) * (z ^ (k + 1))⁻¹) := by
    refine circleIntegral.integral_congr hR_nn fun z _ ↦ ?_
    simp only [martyIntegrandDeriv, Complex.ofReal_zero, zero_mul, add_zero, one_pow, div_one]; ring
  rw [hcongr, circleIntegral.integral_sub hint12 hint3, circleIntegral.integral_sub hint1 hint2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul, circleIntegral_inv_pow_eq_zero hk, mul_zero, sub_zero]
  have hfirst : (2 * π * I : ℂ)⁻¹ *
        (u * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * deriv F z) =
      ((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) F * u := by
    rw [show (2 * π * I : ℂ)⁻¹ * (u * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * deriv F z) =
        ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * deriv F z) * u by ring,
      circleIntegral_inv_pow_deriv_eq F k]
  have hsecond : (2 * π * I : ℂ)⁻¹ *
        (star u * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * z ^ 2 * deriv F z) =
      ((k - 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k - 1) F * star u := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hc0 : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ 2)⁻¹ * z ^ 2 * deriv F z = 0 := by
        have hc_eq : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ 2)⁻¹ * z ^ 2 * deriv F z =
            ∮ z in C(0, (1 / 2 : ℝ)), deriv F z :=
          circleIntegral.integral_congr hR_nn fun z hz ↦ by
            have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
            rw [inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mp (by linarith))), one_mul]
        rw [hc_eq]
        exact ((F.analyticOnNhd.deriv.differentiableOn.mono
          (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))).diffContOnCl_ball
            subset_rfl).circleIntegral_eq_zero hR_nn
      change (2 * π * I : ℂ)⁻¹ *
          (star u * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ 2)⁻¹ * z ^ 2 * deriv F z) =
        ((0 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM 0 F * star u
      rw [hc0]; simp
    · have hc_eq : ∮ z in C(0, (1 / 2 : ℝ)), (z ^ (k + 1))⁻¹ * z ^ 2 * deriv F z =
          ∮ z in C(0, (1 / 2 : ℝ)), (z ^ ((k - 2) + 1))⁻¹ * deriv F z :=
        circleIntegral.integral_congr hR_nn fun z hz ↦ by
          have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
          have hpow_eq : z ^ (k + 1) = z ^ ((k - 2) + 1) * z ^ 2 := by
            rw [← pow_add, show (k - 2) + 1 + 2 = k + 1 by omega]
          rw [hpow_eq, mul_inv, mul_assoc ((z ^ ((k - 2) + 1))⁻¹),
            inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mp (by linarith))), mul_one]
      rw [hc_eq,
        show (2 * π * I : ℂ)⁻¹ *
            (star u * ∮ z in C(0, (1 / 2 : ℝ)), (z ^ ((k - 2) + 1))⁻¹ * deriv F z) =
          ((2 * π * I : ℂ)⁻¹ *
            ∮ z in C(0, (1 / 2 : ℝ)), (z ^ ((k - 2) + 1))⁻¹ * deriv F z) * star u by ring,
        circleIntegral_inv_pow_deriv_eq F (k - 2), show (k - 2) + 1 = k - 1 by omega]
  rw [mul_sub, hfirst, hsecond]

private lemma hasDerivAt_martyCoeff (F : DiskBlochSpace) {u : ℂ} (hu : ‖u‖ = 1) {k : ℕ}
    (hk : 1 ≤ k) :
    HasDerivAt (martyCoeff F u k)
      (((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) F * u -
        ((k - 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k - 1) F * star u) 0 := by
  set s : Set ℝ := closedBall (0 : ℝ) (1 / 4)
  have hs : s ∈ 𝓝 (0 : ℝ) := closedBall_mem_nhds 0 (by norm_num)
  obtain ⟨hc_int, hc_der⟩ := continuousOn_martyIntegrand_prod F hu k
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) (1 / 4)).prod
    (isCompact_sphere (0 : ℂ) (1 / 2))).exists_bound_of_continuousOn hc_der
  have hslice_int : ∀ t ∈ s, ContinuousOn (martyIntegrand F u k t) (sphere (0 : ℂ) (1 / 2)) :=
    fun t ht ↦ hc_int.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨ht, hz⟩
  have hslice_der0 : ContinuousOn (martyIntegrandDeriv F u k 0) (sphere (0 : ℂ) (1 / 2)) :=
    hc_der.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz ↦ ⟨mem_closedBall_self (by norm_num), hz⟩
  have hparam := (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (c := 0) (R := 1 / 2) (bound := fun _ : ℂ ↦ M) hs
    (Filter.eventually_of_mem hs fun t ht ↦
      ((hslice_int t ht).comp_continuous (continuous_circleMap 0 (1 / 2))
        fun θ ↦ circleMap_mem_sphere 0 (by norm_num) θ).aestronglyMeasurable)
    ((hslice_int 0 (mem_closedBall_self (by norm_num))).circleIntegrable (by norm_num))
    ((hslice_der0.comp_continuous (continuous_circleMap 0 (1 / 2))
      fun θ ↦ circleMap_mem_sphere 0 (by norm_num) θ).aestronglyMeasurable)
    (fun z hz t ht ↦ hM (t, z)
      ⟨ht, by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hz⟩)
    (circleIntegrable_const M 0 (1 / 2))
    (fun z hz t ht ↦ hasDerivAt_martyIntegrand F hu k hz ht)).2
  rw [← circleIntegral_martyIntegrandDeriv_zero F u hk]
  exact hparam.const_mul (2 * π * I : ℂ)⁻¹

private lemma hasDerivAt_norm_sq_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {t₀ : ℝ}
    (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t : ℝ ↦ ‖g t‖ ^ 2) (2 * (g' * star (g t₀)).re) t₀ := by
  have hre : HasDerivAt (fun t : ℝ ↦ (g t).re) g'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hg
  have him : HasDerivAt (fun t : ℝ ↦ (g t).im) g'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hg
  have heq : (fun t : ℝ ↦ ‖g t‖ ^ 2) = fun t : ℝ ↦ (g t).re ^ 2 + (g t).im ^ 2 := by
    ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [heq]
  convert (hre.pow 2).add (him.pow 2) using 1
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma sum_Icc_one_sub_telescope (A : ℕ → ℝ) (hA0 : A 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (A k - A (k - 1)) = A n := by
  induction n with
  | zero => simp [hA0]
  | succ m ihm =>
    rw [Finset.sum_Icc_succ_top (by omega), ihm, Nat.add_sub_cancel]; ring

private lemma hasDerivAt_martyArea (F : DiskBlochSpace) (hF0 : F 0 = 0) {u : ℂ} (hu : ‖u‖ = 1)
    (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖martyCoeff F u k t‖ ^ 2)
      (2 * ((n : ℂ) * ((n + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (n + 1) F *
        star (DiskBlochSpace.taylorCoeffCLM n F) * u).re) 0 := by
  set b : ℕ → ℂ := fun j ↦ DiskBlochSpace.taylorCoeffCLM j F
  set A : ℕ → ℝ := fun j ↦ 2 * ((j : ℂ) * ((j + 1 : ℕ) : ℂ) * b (j + 1) * star (b j) * u).re
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      HasDerivAt (fun t : ℝ ↦ (k : ℝ) * ‖martyCoeff F u k t‖ ^ 2) (A k - A (k - 1)) 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hd := (hasDerivAt_norm_sq_of_hasDerivAt (hasDerivAt_martyCoeff F hu hk.1)).const_mul
      (k : ℝ)
    rw [martyCoeff_zero F hu hF0 k] at hd
    refine hd.congr_deriv ?_
    have hsub_idx : (k - 1) + 1 = k := by omega
    simp only [A, b, hsub_idx, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im]
    ring
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ i ∈ Finset.Icc 1 n, fun t : ℝ ↦ (i : ℝ) * ‖martyCoeff F u i t‖ ^ 2) =
      fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖martyCoeff F u k t‖ ^ 2 := by
    ext t; simp [Finset.sum_apply]
  rw [sum_Icc_one_sub_telescope A (by simp [A]) n, hfun] at hsum
  exact hsum

/-- Marty variational relation for extremal Bloch functions: if `1 ≤ n` and `F` is extremal for
`maxTruncatedArea n`, then $b_{n + 1} \overline{b_n} = 0$. -/
theorem marty_relation_of_isExtremalTruncatedArea {n : ℕ} (hn : 1 ≤ n) {F : DiskBlochSpace}
    (hF : IsExtremalTruncatedArea n F) :
    DiskBlochSpace.taylorCoeffCLM (n + 1) F * star (DiskBlochSpace.taylorCoeffCLM n F) = 0 := by
  have hF0 : F 0 = 0 := (isNormalizedBlochBall_iff.mp (isExtremalTruncatedArea_iff.mp hF).1).1
  have hre_zero : ∀ {u : ℂ}, ‖u‖ = 1 →
      ((n : ℂ) * ((n + 1 : ℕ) : ℂ) *
        (DiskBlochSpace.taylorCoeffCLM (n + 1) F *
          star (DiskBlochSpace.taylorCoeffCLM n F)) * u).re = 0 := by
    intro u hu
    set Φ : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖martyCoeff F u k t‖ ^ 2
    have hΦ0 : Φ 0 = truncatedArea n F := by
      dsimp [Φ]; rw [truncatedArea_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [martyCoeff_zero F hu hF0 k]
    have hmax : IsLocalMax Φ 0 := by
      refine Filter.eventually_of_mem (closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
        fun t ht ↦ ?_
      have ht_le : |t| ≤ 1 / 4 := by simpa [Real.dist_eq] using mem_closedBall.mp ht
      have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 :=
        (marty_moebius_bounds hu (w := (t : ℂ)) (z := 0)
          (by simpa [Complex.norm_real] using ht_le) (by simp)).1
      have hΦt : Φ t = truncatedArea n (F.compMoebius htu) := by
        dsimp [Φ]; rw [truncatedArea_def]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [martyCoeff_eq_taylorCoeff_compMoebius F hu k ht]
      rw [hΦt, hΦ0]
      exact truncatedArea_compMoebius_le_of_isExtremalTruncatedArea hF htu
    have hd0 := hmax.hasDerivAt_eq_zero (hasDerivAt_martyArea F hF0 hu n)
    rw [mul_assoc ((n : ℂ) * ((n + 1 : ℕ) : ℂ))] at hd0
    linarith
  set w : ℂ := (n : ℂ) * ((n + 1 : ℕ) : ℂ) *
    (DiskBlochSpace.taylorCoeffCLM (n + 1) F * star (DiskBlochSpace.taylorCoeffCLM n F))
  have hw_re : w.re = 0 := by simpa [w] using hre_zero (u := 1) norm_one
  have hw_im : w.im = 0 := by simpa [w, Complex.mul_re] using hre_zero (u := -Complex.I) (by simp)
  have hn_ne : (n : ℂ) * ((n + 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_eq_zero.mp (Complex.ext hw_re hw_im)).resolve_left hn_ne

/-- For every extremal function `F` of `maxTruncatedArea n` (`1 ≤ n`), at least one of the Taylor
coefficients $b_n$ and $b_{n + 1}$ vanishes. -/
theorem taylorCoeff_eq_zero_or_succ_eq_zero_of_isExtremalTruncatedArea {n : ℕ} (hn : 1 ≤ n)
    {F : DiskBlochSpace} (hF : IsExtremalTruncatedArea n F) :
    DiskBlochSpace.taylorCoeffCLM n F = 0 ∨ DiskBlochSpace.taylorCoeffCLM (n + 1) F = 0 := by
  rcases mul_eq_zero.mp (marty_relation_of_isExtremalTruncatedArea hn hF) with hsucc | hcurr
  · exact Or.inr hsucc
  · exact Or.inl (star_eq_zero.mp hcurr)

/-- The sequence $(M_n)_{n \ge 0}$ of extremal truncated area values is monotone nondecreasing. -/
theorem monotone_maxTruncatedArea : Monotone maxTruncatedArea := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  obtain ⟨F, hF⟩ := exists_isExtremalTruncatedArea n
  rw [isExtremalTruncatedArea_iff] at hF
  calc maxTruncatedArea n
      = truncatedArea n F := hF.2.symm
    _ ≤ truncatedArea (n + 1) F := by
        rw [truncatedArea_succ]; linarith [mul_nonneg (Nat.cast_nonneg (n + 1))
          (sq_nonneg ‖DiskBlochSpace.taylorCoeffCLM (n + 1) F‖)]
    _ ≤ maxTruncatedArea (n + 1) := truncatedArea_le_maxTruncatedArea hF.1

/-- The sequence $(M_n)_{n \ge 1}$ is strictly increasing if and only if for every `n ≥ 1` and
every extremal function `F` of `maxTruncatedArea n`, the $n$-th Taylor coefficient of `F` is
nonzero. -/
theorem strictMonoOn_maxTruncatedArea_iff :
    StrictMonoOn maxTruncatedArea (Set.Ici 1) ↔
      ∀ n ≥ 1, ∀ F : DiskBlochSpace, IsExtremalTruncatedArea n F →
        DiskBlochSpace.taylorCoeffCLM n F ≠ 0 := by
  constructor
  · intro hstrict n hn F hF hbn
    rw [isExtremalTruncatedArea_iff] at hF
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have harea1 : truncatedArea 1 F = 0 := by
        rw [truncatedArea_succ 0, truncatedArea_zero, hbn, norm_zero]; ring
      have hM1 : maxTruncatedArea 1 = 0 := hF.2.symm.trans harea1
      rw [maxTruncatedArea_one] at hM1; norm_num at hM1
    · have hpred_eq : truncatedArea n F = truncatedArea (n - 1) F := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < n)]
        rw [Nat.pred_eq_sub_one, truncatedArea_succ (n - 1),
          show n - 1 + 1 = n by omega, hbn, norm_zero]; ring
      have hle : maxTruncatedArea n ≤ maxTruncatedArea (n - 1) :=
        hF.2.symm.trans_le (hpred_eq.trans_le (truncatedArea_le_maxTruncatedArea hF.1))
      have hlt : maxTruncatedArea (n - 1) < maxTruncatedArea n :=
        hstrict (mem_Ici.mpr (by omega)) (mem_Ici.mpr hn) (by omega)
      linarith
  · intro hne
    have hstep : ∀ m ≥ 1, maxTruncatedArea m < maxTruncatedArea (m + 1) := by
      intro m hm
      rcases eq_or_lt_of_le (monotone_maxTruncatedArea (Nat.le_succ m)) with hEq | hlt
      · exfalso
        obtain ⟨G, hG⟩ := exists_isExtremalTruncatedArea m
        rw [isExtremalTruncatedArea_iff] at hG
        have hle1 : truncatedArea m G ≤ truncatedArea (m + 1) G := by
          rw [truncatedArea_succ]; linarith [mul_nonneg (Nat.cast_nonneg (m + 1))
            (sq_nonneg ‖DiskBlochSpace.taylorCoeffCLM (m + 1) G‖)]
        have hle2 : truncatedArea (m + 1) G ≤ maxTruncatedArea (m + 1) :=
          truncatedArea_le_maxTruncatedArea hG.1
        have hG_succ : IsExtremalTruncatedArea (m + 1) G :=
          isExtremalTruncatedArea_iff.mpr ⟨hG.1, by linarith⟩
        have hterm0 : ((m + 1 : ℕ) : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM (m + 1) G‖ ^ 2 = 0 := by
          have hsucc := truncatedArea_succ m G; linarith
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcoeff0 : DiskBlochSpace.taylorCoeffCLM (m + 1) G = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hpos.ne'))
        exact hne (m + 1) (by omega) G hG_succ hcoeff0
      · exact hlt
    intro a ha b hb hab
    have ha1 : 1 ≤ a := mem_Ici.mp ha
    clear hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero => simpa using hstep a ha1
    | succ d ih =>
      exact ih.trans (by
        rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega]
        exact hstep (a + d + 1) (by omega))

/-! ### Section 3: Non-Solidity of the Bloch Unit Ball and Norm-Separation Examples -/

private lemma seminorm_le_of_taylorCoeff_eq_norm {f F : DiskBlochSpace}
    (hcoeff : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k F =
      (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ)) :
    f.seminorm ≤ F.seminorm := by
  rw [f.seminorm_le_iff]
  intro z hz
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  set a : ℕ → ℝ := fun k ↦
    ((k + 1 : ℕ) : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM (k + 1) f‖ * r ^ k
  have hF_sum : HasSum (fun k : ℕ ↦ (a k : ℂ)) (deriv F (r : ℂ)) := by
    refine (hasSum_deriv_taylorCoeff F hr_mem).congr_fun fun k ↦ ?_
    rw [hcoeff (k + 1) (by omega)]; dsimp [a]; push_cast; rfl
  have ha_re : HasSum a (deriv F (r : ℂ)).re := by
    simpa [Function.comp_def] using Complex.reCLM.hasSum hF_sum
  have hf_sum := hasSum_deriv_taylorCoeff f hz
  have hnorm_term : (fun k : ℕ ↦
      ‖((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * z ^ k‖) = a := by
    ext k; dsimp [a, r]; rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  have hderiv_le : ‖deriv f z‖ ≤ ‖deriv F (r : ℂ)‖ := by
    rw [← hf_sum.tsum_eq]
    have hsum_norm : Summable fun k : ℕ ↦
        ‖((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * z ^ k‖ :=
      hnorm_term.symm ▸ ha_re.summable
    calc ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * z ^ k‖
        ≤ ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * DiskBlochSpace.taylorCoeffCLM (k + 1) f * z ^ k‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' k : ℕ, a k := by rw [hnorm_term]
      _ = (deriv F (r : ℂ)).re := ha_re.tsum_eq
      _ ≤ ‖deriv F (r : ℂ)‖ := Complex.re_le_norm _
  have h1r : 0 ≤ 1 - ‖z‖ ^ 2 := by dsimp [r] at hr1; nlinarith
  calc (1 - ‖z‖ ^ 2) * ‖deriv f z‖
      ≤ (1 - ‖(r : ℂ)‖ ^ 2) * ‖deriv F (r : ℂ)‖ := by
          rw [Complex.norm_of_nonneg hr0]; exact mul_le_mul_of_nonneg_left hderiv_le h1r
    _ ≤ F.seminorm := F.one_sub_sq_mul_norm_deriv_le_seminorm hr_mem

/-- Triangle-inequality Bloch norm bound for the absolute-coefficient majorant: if `f 0 = 0`,
`F 0 = 0`, and $b_k(F) = |b_k(f)|$ for all `k ≥ 1`, then `‖f‖ ≤ ‖F‖`. -/
theorem norm_le_of_taylorCoeff_eq_norm {f F : DiskBlochSpace} (hf0 : f 0 = 0) (hF0 : F 0 = 0)
    (hcoeff : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k F =
      (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ)) :
    ‖f‖ ≤ ‖F‖ := by
  rw [f.norm_eq_norm_zero_add_seminorm, F.norm_eq_norm_zero_add_seminorm, hf0, hF0,
    norm_zero, zero_add, zero_add]
  exact seminorm_le_of_taylorCoeff_eq_norm hcoeff

/-- Non-extremality of a strict majorant: if `1 ≤ n`, `f 0 = 0`,
$b_k(F) = |b_k(f)|$ for all `k ≥ 1`, and `‖f‖ < ‖F‖` with `‖F‖ = 1`, then `F` cannot be extremal
for `maxTruncatedArea n`. -/
theorem not_isExtremalTruncatedArea_of_taylorCoeff_eq_norm_of_norm_lt {n : ℕ} (hn : 1 ≤ n)
    {f F : DiskBlochSpace} (hf0 : f 0 = 0)
    (hcoeff : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k F =
      (‖DiskBlochSpace.taylorCoeffCLM k f‖ : ℂ))
    (hlt : ‖f‖ < ‖F‖) (hF1 : ‖F‖ = 1) :
    ¬ IsExtremalTruncatedArea n F := by
  intro hF_ext
  have harea_eq : truncatedArea n f = truncatedArea n F := by
    rw [truncatedArea_def, truncatedArea_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hcoeff k hk.1, Complex.norm_of_nonneg (norm_nonneg _)]
  have hf_lt1 : ‖f‖ < 1 := hlt.trans_eq hF1
  have hf_ext : IsExtremalTruncatedArea n f :=
    isExtremalTruncatedArea_iff.mpr
      ⟨isNormalizedBlochBall_iff.mpr ⟨hf0, hf_lt1.le⟩,
        harea_eq.trans (isExtremalTruncatedArea_iff.mp hF_ext).2⟩
  linarith [norm_eq_one_of_isExtremalTruncatedArea hn hf_ext]

/-- The polynomial $p_n(z) = z + B_n z^n$ in `Complex.DiskBlochSpace`. -/
noncomputable def examplePoly (n : ℕ) : DiskBlochSpace :=
  DiskBlochSpace.monomial 1 + (wirthsBound n : ℂ) • DiskBlochSpace.monomial n

/-- Definitional unfolding of `examplePoly`. -/
theorem examplePoly_def (n : ℕ) :
    examplePoly n =
      DiskBlochSpace.monomial 1 + (wirthsBound n : ℂ) • DiskBlochSpace.monomial n := by rfl

/-- Pointwise evaluation of `examplePoly n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp] theorem examplePoly_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    examplePoly n z = z + (wirthsBound n : ℂ) * z ^ n := by
  rw [examplePoly_def, DiskBlochSpace.add_apply, DiskBlochSpace.smul_apply,
    DiskBlochSpace.monomial_apply_of_mem 1 hz, DiskBlochSpace.monomial_apply_of_mem n hz, pow_one]

/-- For `1 ≤ n`, `examplePoly n` vanishes at the origin. -/
theorem examplePoly_zero_apply {n : ℕ} (hn : 1 ≤ n) : examplePoly n 0 = 0 := by
  rw [examplePoly_apply_of_mem n (mem_ball_self one_pos), zero_pow (by omega), mul_zero, add_zero]

/-- The perturbed polynomial $f(z) = z + B_n z^n - \frac{\varepsilon}{2n - 1} z^{2n - 1}$ in
`Complex.DiskBlochSpace`. -/
noncomputable def exampleMinus (n : ℕ) (ε : ℝ) : DiskBlochSpace :=
  examplePoly n - ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) • DiskBlochSpace.monomial (2 * n - 1)

/-- Definitional unfolding of `exampleMinus`. -/
theorem exampleMinus_def (n : ℕ) (ε : ℝ) :
    exampleMinus n ε =
      examplePoly n -
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) • DiskBlochSpace.monomial (2 * n - 1) := by rfl

/-- Pointwise evaluation of `exampleMinus n ε` on `Metric.ball (0 : ℂ) 1`. -/
@[simp] theorem exampleMinus_apply_of_mem (n : ℕ) (ε : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    exampleMinus n ε z =
      z + (wirthsBound n : ℂ) * z ^ n -
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) * z ^ (2 * n - 1) := by
  rw [exampleMinus_def, DiskBlochSpace.sub_apply, examplePoly_apply_of_mem n hz,
    DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem _ hz]

/-- For `1 ≤ n`, `exampleMinus n ε` vanishes at the origin. -/
theorem exampleMinus_zero_apply {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) : exampleMinus n ε 0 = 0 := by
  rw [exampleMinus_apply_of_mem n ε (mem_ball_self one_pos), zero_pow (by omega),
    zero_pow (by omega), mul_zero, mul_zero, add_zero, sub_zero]

/-- The absolute-coefficient polynomial $F(z) = z + B_n z^n + \frac{\varepsilon}{2n - 1} z^{2n - 1}$
in `Complex.DiskBlochSpace`. -/
noncomputable def examplePlus (n : ℕ) (ε : ℝ) : DiskBlochSpace :=
  examplePoly n + ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) • DiskBlochSpace.monomial (2 * n - 1)

/-- Definitional unfolding of `examplePlus`. -/
theorem examplePlus_def (n : ℕ) (ε : ℝ) :
    examplePlus n ε =
      examplePoly n +
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) • DiskBlochSpace.monomial (2 * n - 1) := by rfl

/-- Pointwise evaluation of `examplePlus n ε` on `Metric.ball (0 : ℂ) 1`. -/
@[simp] theorem examplePlus_apply_of_mem (n : ℕ) (ε : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    examplePlus n ε z =
      z + (wirthsBound n : ℂ) * z ^ n +
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) * z ^ (2 * n - 1) := by
  rw [examplePlus_def, DiskBlochSpace.add_apply, examplePoly_apply_of_mem n hz,
    DiskBlochSpace.smul_apply, DiskBlochSpace.monomial_apply_of_mem _ hz]

/-- For `1 ≤ n`, `examplePlus n ε` vanishes at the origin. -/
theorem examplePlus_zero_apply {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) : examplePlus n ε 0 = 0 := by
  rw [examplePlus_apply_of_mem n ε (mem_ball_self one_pos), zero_pow (by omega),
    zero_pow (by omega), mul_zero, mul_zero, add_zero, add_zero]

/-- For `2 ≤ n`, the $n$-th Taylor polynomial of `exampleMinus n ε` equals `examplePoly n`. -/
theorem taylorPoly_exampleMinus {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    taylorPoly n (exampleMinus n ε) = examplePoly n := by
  refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun k ↦ ?_
  rw [taylorCoeffCLM_taylorPoly, exampleMinus_def, examplePoly_def, map_sub, map_add,
    (DiskBlochSpace.taylorCoeffCLM k).map_smul, DiskBlochSpace.taylorCoeffCLM_monomial, smul_eq_mul]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hne : k ≠ 2 * n - 1 := by omega
    simp [hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hk1 : k ≠ 1 := by omega
    have hkn : k ≠ n := by omega
    simp [hk1, hkn]

/-- For `2 ≤ n` and `0 ≤ ε`, every Taylor coefficient of `examplePlus n ε` (`k ≥ 1`) equals the
norm of the corresponding Taylor coefficient of `exampleMinus n ε`. -/
theorem taylorCoeffCLM_examplePlus_eq_norm {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : 1 ≤ k) :
    DiskBlochSpace.taylorCoeffCLM k (examplePlus n ε) =
      (‖DiskBlochSpace.taylorCoeffCLM k (exampleMinus n ε)‖ : ℂ) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_nn : 0 ≤ ε / (2 * (n : ℝ) - 1) := div_nonneg hε (by linarith)
  rw [examplePlus_def, exampleMinus_def, examplePoly_def]
  simp only [map_add, map_sub, (DiskBlochSpace.taylorCoeffCLM k).map_smul,
    DiskBlochSpace.taylorCoeffCLM_monomial, smul_eq_mul]
  by_cases hk1 : k = 1
  · subst k
    have h1n : (1 : ℕ) ≠ n := by omega
    have h1m : (1 : ℕ) ≠ 2 * n - 1 := by omega
    simp [h1n, h1m]
  · by_cases hkn : k = n
    · subst k
      have hn1 : n ≠ 1 := by omega
      have hnm : n ≠ 2 * n - 1 := by omega
      simp only [hn1, hnm, ↓reduceIte, zero_add, add_zero, sub_zero, mul_one, mul_zero,
        Complex.norm_of_nonneg (wirthsBound_nonneg n)]
    · by_cases hkm : k = 2 * n - 1
      · subst k
        simp only [hk1, hkn, ↓reduceIte, zero_add, add_zero, zero_sub, mul_one, mul_zero,
          norm_neg, Complex.norm_of_nonneg hc_nn]
      · simp [hk1, hkn, hkm]

private noncomputable def polyRadialWeight (n : ℕ) (r : ℝ) : ℝ :=
  (1 - r ^ 2) * (1 + (n : ℝ) * wirthsBound n * r ^ (n - 1))

private noncomputable def plusRadialWeight (n : ℕ) (ε r : ℝ) : ℝ :=
  (1 - r ^ 2) * (1 + (n : ℝ) * wirthsBound n * r ^ (n - 1) + ε * r ^ (2 * n - 2))

private noncomputable def minusRadialWeight (n : ℕ) (ε r : ℝ) : ℝ :=
  (1 - r ^ 2) * (1 + (n : ℝ) * wirthsBound n * r ^ (n - 1) - ε * r ^ (2 * n - 2))

private lemma deriv_examplePoly_of_mem {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (examplePoly n) z = 1 + (n : ℂ) * (wirthsBound n : ℂ) * z ^ (n - 1) := by
  have hev : (examplePoly n : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦ w + (wirthsBound n : ℂ) * w ^ n :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ examplePoly_apply_of_mem n hw⟩
  have hd : HasDerivAt (fun w : ℂ ↦ w + (wirthsBound n : ℂ) * w ^ n)
      (1 + (wirthsBound n : ℂ) * ((n : ℂ) * z ^ (n - 1))) z :=
    (hasDerivAt_id z).add ((hasDerivAt_pow n z).const_mul (wirthsBound n : ℂ))
  rw [hev.deriv_eq, hd.deriv]; ring

private lemma deriv_examplePlus_of_mem {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (examplePlus n ε) z =
      1 + (n : ℂ) * (wirthsBound n : ℂ) * z ^ (n - 1) + (ε : ℂ) * z ^ (2 * n - 2) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_ne : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hcast : ((2 * n - 1 : ℕ) : ℂ) = ((2 * (n : ℝ) - 1 : ℝ) : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hev : (examplePlus n ε : ℂ → ℂ) =ᶠ[𝓝 z] fun w : ℂ ↦
      (w + (wirthsBound n : ℂ) * w ^ n) +
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) * w ^ (2 * n - 1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun _ hw ↦ examplePlus_apply_of_mem n ε hw⟩
  have hd : HasDerivAt
      (fun w : ℂ ↦ (w + (wirthsBound n : ℂ) * w ^ n) +
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) * w ^ (2 * n - 1))
      ((1 + (wirthsBound n : ℂ) * ((n : ℂ) * z ^ (n - 1))) +
        ((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ) *
          (((2 * n - 1 : ℕ) : ℂ) * z ^ ((2 * n - 1) - 1))) z :=
    ((hasDerivAt_id z).add ((hasDerivAt_pow n z).const_mul (wirthsBound n : ℂ))).add
      ((hasDerivAt_pow (2 * n - 1) z).const_mul _)
  rw [hev.deriv_eq, hd.deriv, show (2 * n - 1) - 1 = 2 * n - 2 by omega, hcast,
    ← mul_assoc (((ε / (2 * (n : ℝ) - 1) : ℝ) : ℂ)), ← Complex.ofReal_mul,
    div_mul_cancel₀ ε h2n1_ne]
  ring

private lemma deriv_exampleMinus_of_mem {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (exampleMinus n ε) z =
      1 + (n : ℂ) * (wirthsBound n : ℂ) * z ^ (n - 1) - (ε : ℂ) * z ^ (2 * n - 2) := by
  have heq : exampleMinus n ε = examplePlus n (-ε) := by
    refine DiskBlochSpace.ext_on_ball fun w hw ↦ ?_
    rw [exampleMinus_apply_of_mem n ε hw, examplePlus_apply_of_mem n (-ε) hw, neg_div]
    push_cast; ring
  rw [heq, deriv_examplePlus_of_mem hn (-ε) hz]; push_cast; ring

private lemma polyRadialWeight_le_norm_examplePoly {n : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    polyRadialWeight n r ≤ ‖examplePoly n‖ := by
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have hle := (examplePoly n).one_sub_sq_mul_norm_deriv_le hr_mem
  have hval_nn : 0 ≤ 1 + (n : ℝ) * wirthsBound n * r ^ (n - 1) :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (wirthsBound_nonneg n))
      (pow_nonneg hr0 _))
  rw [deriv_examplePoly_of_mem hr_mem, Complex.norm_of_nonneg hr0,
    show (1 : ℂ) + (n : ℂ) * (wirthsBound n : ℂ) * (r : ℂ) ^ (n - 1) =
      ((1 + (n : ℝ) * wirthsBound n * r ^ (n - 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg hval_nn] at hle
  exact hle

/-- Strict lower bound `1 < ‖examplePoly n‖` for all `2 ≤ n`. -/
theorem one_lt_norm_examplePoly {n : ℕ} (hn : 2 ≤ n) : 1 < ‖examplePoly n‖ := by
  have hr0 : 0 < wirthsRadius n := wirthsRadius_pos hn
  have hr1 : wirthsRadius n < 1 := wirthsRadius_lt_one (by omega)
  have hgt : 1 < polyRadialWeight n (wirthsRadius n) := by
    dsimp [polyRadialWeight]
    nlinarith [one_sub_wirthsRadius_sq_mul_eq_one hn]
  exact hgt.trans_le (polyRadialWeight_le_norm_examplePoly hr0.le hr1)

private lemma exists_radius_norm_examplePoly {n : ℕ} (hn : 2 ≤ n) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ‖examplePoly n‖ = polyRadialWeight n r₀ := by
  have hcont : Continuous (polyRadialWeight n) :=
    (continuous_const.sub (continuous_pow 2)).mul
      (continuous_const.add (continuous_const.mul (continuous_pow (n - 1))))
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  have hnorm_le : ‖examplePoly n‖ ≤ polyRadialWeight n r₀ := by
    rw [(examplePoly n).norm_le_iff, examplePoly_zero_apply (by omega), norm_zero, sub_zero]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [deriv_examplePoly_of_mem hz]
    have htri : ‖(1 : ℂ) + (n : ℂ) * (wirthsBound n : ℂ) * z ^ (n - 1)‖ ≤
        1 + (n : ℝ) * wirthsBound n * ‖z‖ ^ (n - 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_of_nonneg (wirthsBound_nonneg n), norm_pow]
    exact (mul_le_mul_of_nonneg_left htri (by nlinarith [norm_nonneg z])).trans
      (hr₀_max ⟨norm_nonneg z, hz1.le⟩)
  have h1_lt : 1 < polyRadialWeight n r₀ := (one_lt_norm_examplePoly hn).trans_le hnorm_le
  have hr₀_ne0 : r₀ ≠ 0 := by
    rintro rfl
    have h0 : polyRadialWeight n 0 = 1 := by
      dsimp [polyRadialWeight]; rw [zero_pow (by omega), zero_pow (by omega)]; ring
    linarith
  have hr₀_ne1 : r₀ ≠ 1 := by
    rintro rfl
    have h1 : polyRadialWeight n 1 = 0 := by dsimp [polyRadialWeight]; ring
    linarith
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_mem.1 (Ne.symm hr₀_ne0)
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_ne hr₀_mem.2 hr₀_ne1
  exact ⟨r₀, hr₀_pos, hr₀_lt1,
    le_antisymm hnorm_le (polyRadialWeight_le_norm_examplePoly hr₀_pos.le hr₀_lt1)⟩

/-- Strict Bloch-norm inequality `‖examplePoly n‖ < ‖examplePlus n ε‖` for all `2 ≤ n` and
`0 < ε`. -/
theorem norm_examplePoly_lt_norm_examplePlus {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ‖examplePoly n‖ < ‖examplePlus n ε‖ := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt1, hr₀_eq⟩ := exists_radius_norm_examplePoly hn
  have hr₀_mem : (r₀ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt1
  have hle := (examplePlus n ε).one_sub_sq_mul_norm_deriv_le hr₀_mem
  have hval_nn : 0 ≤ 1 + (n : ℝ) * wirthsBound n * r₀ ^ (n - 1) + ε * r₀ ^ (2 * n - 2) :=
    add_nonneg
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (wirthsBound_nonneg n))
        (pow_nonneg hr₀_pos.le _)))
      (mul_nonneg hε.le (pow_nonneg hr₀_pos.le _))
  rw [deriv_examplePlus_of_mem (by omega) ε hr₀_mem, Complex.norm_of_nonneg hr₀_pos.le,
    show (1 : ℂ) + (n : ℂ) * (wirthsBound n : ℂ) * (r₀ : ℂ) ^ (n - 1) +
        (ε : ℂ) * (r₀ : ℂ) ^ (2 * n - 2) =
      ((1 + (n : ℝ) * wirthsBound n * r₀ ^ (n - 1) + ε * r₀ ^ (2 * n - 2) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.norm_of_nonneg hval_nn] at hle
  have hstrict : polyRadialWeight n r₀ < plusRadialWeight n ε r₀ := by
    dsimp [polyRadialWeight, plusRadialWeight]
    linarith [mul_pos (show 0 < 1 - r₀ ^ 2 by nlinarith) (mul_pos hε (pow_pos hr₀_pos (2 * n - 2)))]
  exact hr₀_eq.trans_lt (hstrict.trans_le hle)

private lemma norm_one_add_mul_sub_sq_le {B ε : ℝ} (hB : 1 ≤ B) (hε0 : 0 < ε)
    (hε5 : ε ≤ 1 / 5) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 : ℂ) + (B : ℂ) * w - (ε : ℂ) * w ^ 2‖ ≤ 1 + B * ‖w‖ - ε * ‖w‖ ^ 2 := by
  set R : ℝ := ‖w‖
  set x : ℝ := w.re
  set y : ℝ := w.im
  have hR_nn : 0 ≤ R := norm_nonneg w
  have hx_le : x ≤ R := Complex.re_le_norm w
  have hneg_x_le : -R ≤ x := (abs_le.mp (Complex.abs_re_le_norm w)).1
  have hy_sq : y ^ 2 = R ^ 2 - x ^ 2 := by
    have hsq : x ^ 2 + y ^ 2 = R ^ 2 := by
      dsimp [x, y, R]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have hnorm_sq : ‖(1 : ℂ) + (B : ℂ) * w - (ε : ℂ) * w ^ 2‖ ^ 2 =
      (1 + B * x - ε * (x ^ 2 - y ^ 2)) ^ 2 + y ^ 2 * (B - 2 * ε * x) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.add_im,
      Complex.one_im, Complex.mul_im, add_zero]
    dsimp [x, y]; ring
  have hdiff : (1 + B * R - ε * R ^ 2) ^ 2 -
        ‖(1 : ℂ) + (B : ℂ) * w - (ε : ℂ) * w ^ 2‖ ^ 2 =
      2 * (R - x) * (B * (1 - ε * R ^ 2) - 2 * ε * (R + x)) := by
    rw [hnorm_sq, hy_sq]; ring
  have hR2_le : R ^ 2 ≤ 1 := by nlinarith
  have hfac2 : 0 ≤ B * (1 - ε * R ^ 2) - 2 * ε * (R + x) := by
    have h1 : 1 - ε ≤ 1 - ε * R ^ 2 := by nlinarith
    have h2 : 1 - ε * R ^ 2 ≤ B * (1 - ε * R ^ 2) := by
      nlinarith [show 0 ≤ 1 - ε * R ^ 2 by linarith]
    have h3 : 2 * ε * (R + x) ≤ 4 * ε := by nlinarith
    linarith
  have hsq_le : ‖(1 : ℂ) + (B : ℂ) * w - (ε : ℂ) * w ^ 2‖ ^ 2 ≤
      (1 + B * R - ε * R ^ 2) ^ 2 := by
    linarith [mul_nonneg (mul_nonneg zero_le_two (show 0 ≤ R - x by linarith)) hfac2]
  have hrhs_pos : 0 < 1 + B * R - ε * R ^ 2 := by nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + (B : ℂ) * w - (ε : ℂ) * w ^ 2)]

/-- Strict Bloch-norm inequality `‖exampleMinus n ε‖ < ‖examplePoly n‖` for all `2 ≤ n` and
`0 < ε ≤ 1 / 5`. -/
theorem norm_exampleMinus_lt_norm_examplePoly {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε5 : ε ≤ 1 / 5) :
    ‖exampleMinus n ε‖ < ‖examplePoly n‖ := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB : 1 ≤ (n : ℝ) * wirthsBound n := by
    nlinarith [one_le_wirthsBound (show 1 ≤ n by omega)]
  have hcont : Continuous (minusRadialWeight n ε) :=
    (continuous_const.sub (continuous_pow 2)).mul
      ((continuous_const.add (continuous_const.mul (continuous_pow (n - 1)))).sub
        (continuous_const.mul (continuous_pow (2 * n - 2))))
  obtain ⟨r₁, hr₁_mem, hr₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  have hnorm_le : ‖exampleMinus n ε‖ ≤ minusRadialWeight n ε r₁ := by
    rw [(exampleMinus n ε).norm_le_iff, exampleMinus_zero_apply (by omega) ε, norm_zero, sub_zero]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set w : ℂ := z ^ (n - 1)
    have hw1 : ‖w‖ < 1 := by
      dsimp [w]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    have hw_sq : z ^ (2 * n - 2) = w ^ 2 := by
      dsimp [w]; rw [← pow_mul, show (n - 1) * 2 = 2 * n - 2 by omega]
    have hderiv_eq : deriv (exampleMinus n ε) z =
        (1 : ℂ) + (((n : ℝ) * wirthsBound n : ℝ) : ℂ) * w - (ε : ℂ) * w ^ 2 := by
      rw [deriv_exampleMinus_of_mem (by omega) ε hz, hw_sq]; push_cast; rfl
    have hbd := norm_one_add_mul_sub_sq_le hB hε0 hε5 hw1
    have hpt : (1 - ‖z‖ ^ 2) * ‖deriv (exampleMinus n ε) z‖ ≤ minusRadialWeight n ε ‖z‖ := by
      rw [hderiv_eq]
      refine (mul_le_mul_of_nonneg_left hbd (by nlinarith [norm_nonneg z])).trans_eq ?_
      dsimp [minusRadialWeight, w]; rw [norm_pow, ← pow_mul, show (n - 1) * 2 = 2 * n - 2 by omega]
    exact hpt.trans (hr₁_max ⟨norm_nonneg z, hz1.le⟩)
  refine hnorm_le.trans_lt ?_
  rcases eq_or_lt_of_le hr₁_mem.1 with rfl | hr₁_pos
  · have h0 : minusRadialWeight n ε 0 = 1 := by
      dsimp [minusRadialWeight]
      rw [zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]; ring
    rw [h0]; exact one_lt_norm_examplePoly hn
  · rcases eq_or_lt_of_le hr₁_mem.2 with rfl | hr₁_lt1
    · have h1 : minusRadialWeight n ε 1 = 0 := by dsimp [minusRadialWeight]; ring
      rw [h1]; exact zero_lt_one.trans (one_lt_norm_examplePoly hn)
    · have hlt : minusRadialWeight n ε r₁ < polyRadialWeight n r₁ := by
        dsimp [minusRadialWeight, polyRadialWeight]
        linarith [mul_pos (show 0 < 1 - r₁ ^ 2 by nlinarith)
          (mul_pos hε0 (pow_pos hr₁_pos (2 * n - 2)))]
      exact hlt.trans_le (polyRadialWeight_le_norm_examplePoly hr₁_pos.le hr₁_lt1)

/-- Combined chain of strict Bloch-norm inequalities
`‖exampleMinus n ε‖ < ‖examplePoly n‖ ∧ ‖examplePoly n‖ < ‖examplePlus n ε‖`
for all `2 ≤ n` and `0 < ε ≤ 1 / 5`. -/
theorem norm_exampleMinus_lt_examplePoly_lt_examplePlus {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε5 : ε ≤ 1 / 5) :
    ‖exampleMinus n ε‖ < ‖examplePoly n‖ ∧ ‖examplePoly n‖ < ‖examplePlus n ε‖ :=
  ⟨norm_exampleMinus_lt_norm_examplePoly hn hε0 hε5, norm_examplePoly_lt_norm_examplePlus hn hε0⟩

private lemma one_le_norm_exampleMinus {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    1 ≤ ‖exampleMinus n ε‖ := by
  have hle := (exampleMinus n ε).one_sub_sq_mul_norm_deriv_le (mem_ball_self one_pos)
  rw [deriv_exampleMinus_of_mem (by omega) ε (mem_ball_self one_pos),
    zero_pow (by omega), zero_pow (by omega)] at hle
  simpa using hle

private lemma taylorPoly_smul_eq (n : ℕ) (c : ℂ) (f : DiskBlochSpace) :
    taylorPoly n (c • f) = c • taylorPoly n f := by
  refine DiskBlochSpace.ext_of_taylorCoeffCLM_eq fun k ↦ ?_
  rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul, taylorCoeffCLM_taylorPoly,
    taylorCoeffCLM_taylorPoly, (DiskBlochSpace.taylorCoeffCLM k).map_smul, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

/-- For every `2 ≤ n`, there exists a normalized unit-norm Bloch function `g` (`g 0 = 0`,
`‖g‖ = 1`) whose $n$-th Taylor polynomial has Bloch norm strictly exceeding `1`, so normalizing
`taylorPoly n g` strictly decreases `truncatedArea n`. -/
theorem exists_unit_bloch_one_lt_norm_taylorPoly {n : ℕ} (hn : 2 ≤ n) :
    ∃ g : DiskBlochSpace, g 0 = 0 ∧ ‖g‖ = 1 ∧ 1 < ‖taylorPoly n g‖ ∧
      truncatedArea n ((‖taylorPoly n g‖ : ℂ)⁻¹ • taylorPoly n g) < truncatedArea n g := by
  set f : DiskBlochSpace := exampleMinus n (1 / 5)
  have hf_pos : 0 < ‖f‖ := zero_lt_one.trans_le (one_le_norm_exampleMinus hn (1 / 5))
  set g : DiskBlochSpace := (‖f‖ : ℂ)⁻¹ • f
  have hg0 : g 0 = 0 := by
    rw [DiskBlochSpace.smul_apply, exampleMinus_zero_apply (by omega), mul_zero]
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hf_pos.le, inv_mul_cancel₀ hf_pos.ne']
  have htp_eq : taylorPoly n g = (‖f‖ : ℂ)⁻¹ • examplePoly n := by
    rw [taylorPoly_smul_eq, taylorPoly_exampleMinus hn (1 / 5)]
  have htp_gt1 : 1 < ‖taylorPoly n g‖ := by
    rw [htp_eq, norm_smul, norm_inv, Complex.norm_of_nonneg hf_pos.le,
      inv_mul_eq_div, one_lt_div hf_pos]
    exact norm_exampleMinus_lt_norm_examplePoly hn (by norm_num) le_rfl
  have harea_f_pos : 0 < truncatedArea n f := by
    rw [← truncatedArea_taylorPoly n f, taylorPoly_exampleMinus hn (1 / 5), truncatedArea_def]
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1_coeff : DiskBlochSpace.taylorCoeffCLM 1 (examplePoly n) = 1 := by
      rw [examplePoly_def, map_add, (DiskBlochSpace.taylorCoeffCLM 1).map_smul,
        DiskBlochSpace.taylorCoeffCLM_monomial]
      have h1n : (1 : ℕ) ≠ n := by omega
      simp [h1n]
    have h1_pos : (0 : ℝ) <
        ((1 : ℕ) : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM 1 (examplePoly n)‖ ^ 2 := by
      rw [h1_coeff]; norm_num
    exact h1_pos.trans_le (Finset.single_le_sum
      (f := fun k : ℕ ↦ (k : ℝ) * ‖DiskBlochSpace.taylorCoeffCLM k (examplePoly n)‖ ^ 2)
      (fun _ _ ↦ by positivity) h1_mem)
  have harea_g_pos : 0 < truncatedArea n g := by
    dsimp [g]; rw [truncatedArea_smul, norm_inv, Complex.norm_of_nonneg hf_pos.le]
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hf_pos)) harea_f_pos
  refine ⟨g, hg0, hg_norm, htp_gt1, ?_⟩
  have htp_pos : 0 < ‖taylorPoly n g‖ := zero_lt_one.trans htp_gt1
  rw [truncatedArea_smul, norm_inv, Complex.norm_of_nonneg htp_pos.le, truncatedArea_taylorPoly]
  have hinv_lt1 : ‖taylorPoly n g‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ htp_gt1
  have hsq_lt1 : (‖taylorPoly n g‖⁻¹) ^ 2 < 1 := by nlinarith [inv_pos.mpr htp_pos]
  nlinarith

/-- Non-solidity of the normalized Bloch unit ball: there exist `g, G : DiskBlochSpace` with
`g 0 = 0`, `G 0 = 0`, `‖g‖ = 1`, $b_k(G) = |b_k(g)|$ for all `k ≥ 1`, and `1 < ‖G‖`. -/
theorem exists_unit_bloch_not_solid :
    ∃ g G : DiskBlochSpace, g 0 = 0 ∧ G 0 = 0 ∧ ‖g‖ = 1 ∧
      (∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k G =
        (‖DiskBlochSpace.taylorCoeffCLM k g‖ : ℂ)) ∧
      1 < ‖G‖ := by
  set f : DiskBlochSpace := exampleMinus 2 (1 / 5)
  set F : DiskBlochSpace := examplePlus 2 (1 / 5)
  have hf_pos : 0 < ‖f‖ := zero_lt_one.trans_le (one_le_norm_exampleMinus (le_rfl : 2 ≤ 2) (1 / 5))
  set g : DiskBlochSpace := (‖f‖ : ℂ)⁻¹ • f
  set G : DiskBlochSpace := (‖f‖ : ℂ)⁻¹ • F
  have hg0 : g 0 = 0 := by
    rw [DiskBlochSpace.smul_apply, exampleMinus_zero_apply (by decide), mul_zero]
  have hG0 : G 0 = 0 := by
    rw [DiskBlochSpace.smul_apply, examplePlus_zero_apply (by decide), mul_zero]
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hf_pos.le, inv_mul_cancel₀ hf_pos.ne']
  have hcoeff : ∀ k ≥ 1, DiskBlochSpace.taylorCoeffCLM k G =
      (‖DiskBlochSpace.taylorCoeffCLM k g‖ : ℂ) := by
    intro k hk
    dsimp [g, G]
    rw [(DiskBlochSpace.taylorCoeffCLM k).map_smul, (DiskBlochSpace.taylorCoeffCLM k).map_smul,
      smul_eq_mul, smul_eq_mul, taylorCoeffCLM_examplePlus_eq_norm le_rfl (by norm_num) hk,
      norm_mul, norm_inv, Complex.norm_of_nonneg hf_pos.le]
    push_cast; rfl
  have hG_gt1 : 1 < ‖G‖ := by
    dsimp [G]
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hf_pos.le, inv_mul_eq_div, one_lt_div hf_pos]
    obtain ⟨h1, h2⟩ :=
      norm_exampleMinus_lt_examplePoly_lt_examplePlus (le_rfl : 2 ≤ 2) (by norm_num) le_rfl
    exact h1.trans h2
  exact ⟨g, G, hg0, hG0, hg_norm, hcoeff, hG_gt1⟩

end Papers.arxiv_2208_10626
