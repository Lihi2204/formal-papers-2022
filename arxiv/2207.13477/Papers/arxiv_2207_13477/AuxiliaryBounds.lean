module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hamzehnejad, M. M. Hosseini, A. Salemi,
   "An improved bound on Legendre approximation", arXiv:2207.13477,
   https://arxiv.org/abs/2207.13477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.LegendreDerivBounds
public import PaperLib.NumericalAnalysis.Approximation.HpProjector
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2207_13477.DerivativeExpansion

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerDurand
import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Bounds on $\mathcal{L}_n$ and Bounded-Variation Integration by Parts

Derives the two uniform estimates on $\mathcal{L}_n(x) = \frac{(1 - x^2) L_n'(x)}{n(n + 1)}$
used in the paper:
1. From the Antonov–Kholshevnikov–Shaidulin inequality (`Polynomial.abs_legendre_sub_lt`),
   $|\mathcal{L}_n(x)| < \frac{\mathbf{A}(1 - x^2)^{1/4}}{(n + 1/2)\sqrt{n + 1/3}}$ on $(-1, 1)$
   for $n \ge 2$ (and nonstrictly on $[-1, 1]$, failing at $n = 1$).
2. From the ultraspherical bridge $L_n'(X) = C_{n-1}^{(3/2)}(X)$ and Durand's inequality
   (`Polynomial.durand_gegenbauerPoly_le`),
   $|\mathcal{L}_n(x)| \le \frac{\Gamma(n/2)}{\sqrt{\pi}(n + 1)\Gamma((n + 1)/2)}$ on $[-1, 1]$
   for $n \ge 1$.

Also establishes bounded-variation integration by parts against $C^1$ test functions vanishing at
$\pm 1$ and the $r$-fold integration-by-parts identity reducing `Approximation.legendreCoeffIcc f n`
to `iteratedDeriv r f` paired with `Polynomial.derivative (curlTreePoly n r)`.

## Main declarations

* `Papers.arxiv_2207_13477.legendreCurl_eval_eq_sub`,
  `Papers.arxiv_2207_13477.abs_legendreCurl_lt`,
  `Papers.arxiv_2207_13477.abs_legendreCurl_le`,
  `Papers.arxiv_2207_13477.not_abs_legendreCurl_le_one_at_zero`:
  Antonov-type pointwise bounds on $\mathcal{L}_n(x)$ and $n = 1$ sharpness.
* `Papers.arxiv_2207_13477.gegenbauerPoly_half_eq_legendre`,
  `Papers.arxiv_2207_13477.derivative_legendre_eq_gegenbauerPoly`,
  `Papers.arxiv_2207_13477.abs_legendreCurl_le_gamma`:
  Gegenbauer derivative identity and Durand-type uniform bound on $\mathcal{L}_n(x)$.
* `Papers.arxiv_2207_13477.variationBound`,
  `Papers.arxiv_2207_13477.variationBound_def`,
  `Papers.arxiv_2207_13477.variationBound_nonneg`,
  `Papers.arxiv_2207_13477.variationBound_le_integral_abs_deriv`,
  `Papers.arxiv_2207_13477.abs_integral_mul_deriv_le_variationBound`,
  `Papers.arxiv_2207_13477.legendreCoeffIcc_eq_integral_iteratedDeriv`:
  total-variation bound on $[-1, 1]$ and $r$-fold Legendre coefficient integration by parts.

## Source correspondence

* `Arxive-HS.tex` (`arXiv:2207.13477v1`, Sections 2–3):
  - Eqs. (24), (25): `Papers.arxiv_2207_13477.abs_legendreCurl_lt`,
    `Papers.arxiv_2207_13477.abs_legendreCurl_le`.
  - Eq. (38): `Papers.arxiv_2207_13477.derivative_legendre_eq_gegenbauerPoly`.
  - Eq. (39): `Papers.arxiv_2207_13477.abs_legendreCurl_le_gamma`.
  - Eqs. (27), (28), and `r`-fold integration by parts in Theorem 1:
    `Papers.arxiv_2207_13477.legendreCoeffIcc_eq_integral_iteratedDeriv`.

## Formalization notes

* Equation (25) in `Arxive-HS.tex` states strict inequality on $-1 \le x \le 1$ for
  $n \ge 1$; as verified in `not_abs_legendreCurl_le_one_at_zero` and at $x = \pm 1$, strict
  inequality holds for $n \ge 2$ on $(-1, 1)$ and nonstrict inequality holds for $n \ge 2$ on
  $[-1, 1]$.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology Real

namespace Papers.arxiv_2207_13477

section PointwiseBounds

/-- Pointwise evaluation identity
$\mathcal{L}_n(x) = \frac{1}{2n + 1}(L_{n - 1}(x) - L_{n + 1}(x))$ for $n \ge 1$. -/
theorem legendreCurl_eval_eq_sub {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (legendreCurl n).eval x =
      ((Polynomial.legendre (n - 1)).eval x - (Polynomial.legendre (n + 1)).eval x) /
        (2 * (n : ℝ) + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [legendreCurl_def, Polynomial.eval_mul, Polynomial.eval_C,
    one_sub_sq_mul_derivative_legendre hn, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub]
  field_simp [hn0, hn1]

/-- Strict Antonov-type pointwise bound (Eqs. (24), (25)):
$|\mathcal{L}_n(x)| < \frac{\mathbf{A}(1 - x^2)^{1/4}}{(n + 1/2)\sqrt{n + 1/3}}$ for $n \ge 2$
and $x \in (-1, 1)$. -/
theorem abs_legendreCurl_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |(legendreCurl n).eval x| <
      Polynomial.antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) /
        (((n : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) + 1 / 3)) := by
  have hn1 : 1 ≤ n := by omega
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [legendreCurl_eval_eq_sub hn1 x, abs_div, abs_of_pos h2n1]
  have hsub := Polynomial.abs_legendre_sub_lt hn hx
  have hdiv :
      |(Polynomial.legendre (n - 1)).eval x - (Polynomial.legendre (n + 1)).eval x| /
        (2 * (n : ℝ) + 1) <
      (2 * Polynomial.antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) /
        Real.sqrt ((n : ℝ) + 1 / 3)) / (2 * (n : ℝ) + 1) :=
    div_lt_div_of_pos_right hsub h2n1
  refine hdiv.trans_eq ?_
  have hsqrt : Real.sqrt ((n : ℝ) + 1 / 3) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp [hsqrt, hn2, h2n1.ne']

/-- Nonstrict Antonov-type pointwise bound on the closed interval $[-1, 1]$ for $n \ge 2$. -/
theorem abs_legendreCurl_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendreCurl n).eval x| ≤
      Polynomial.antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) /
        (((n : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) + 1 / 3)) := by
  have hn1 : 1 ≤ n := by omega
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [legendreCurl_eval_eq_sub hn1 x, abs_div, abs_of_pos h2n1]
  have hsub := Polynomial.abs_legendre_sub_le hn hx
  have hdiv :
      |(Polynomial.legendre (n - 1)).eval x - (Polynomial.legendre (n + 1)).eval x| /
        (2 * (n : ℝ) + 1) ≤
      (2 * Polynomial.antonovConst * (1 - x ^ 2) ^ (1 / 4 : ℝ) /
        Real.sqrt ((n : ℝ) + 1 / 3)) / (2 * (n : ℝ) + 1) :=
    div_le_div_of_nonneg_right hsub h2n1.le
  refine hdiv.trans_eq ?_
  have hsqrt : Real.sqrt ((n : ℝ) + 1 / 3) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp [hsqrt, hn2, h2n1.ne']

/-- Sharpness of $n \ge 2$ in `abs_legendreCurl_le`: at $n = 1$ and $x = 0$,
$|\mathcal{L}_1(0)| = 1 / 2$ exceeds the $n = 1$ right-hand side. -/
theorem not_abs_legendreCurl_le_one_at_zero :
    ¬ (|(legendreCurl 1).eval 0| ≤
      Polynomial.antonovConst * (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) /
        (((1 : ℝ) + 1 / 2) * Real.sqrt ((1 : ℝ) + 1 / 3))) := by
  intro h
  have h1 : |(legendreCurl 1).eval 0| = 1 / 2 := by
    rw [legendreCurl_eval_eq_sub le_rfl 0, Nat.sub_self, Polynomial.legendre_zero,
      Polynomial.legendre_two]
    norm_num
  rw [h1, Polynomial.antonovConst_def] at h
  have hsq_pos : 0 < ((1 : ℝ) + 1 / 2) * Real.sqrt ((1 : ℝ) + 1 / 3) := by positivity
  have hcross : (1 / 2 : ℝ) * (((1 : ℝ) + 1 / 2) * Real.sqrt ((1 : ℝ) + 1 / 3)) ≤
      825031 / 1000000 * (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
    (le_div_iff₀ hsq_pos).mp h
  have hrhs : 825031 / 1000000 * (1 - (0 : ℝ) ^ 2) ^ (1 / 4 : ℝ) = 825031 / 1000000 := by
    norm_num
  rw [hrhs] at hcross
  have hsq : ((3 / 4 : ℝ) * Real.sqrt (4 / 3)) ^ 2 ≤ (825031 / 1000000 : ℝ) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (4 / 3 : ℝ)]
  have hsqrt43 : Real.sqrt (4 / 3 : ℝ) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Identification of the real Legendre polynomial $L_n(X)$ with the ultraspherical polynomial
$C_n^{(1/2)}(X)$. -/
theorem gegenbauerPoly_half_eq_legendre (n : ℕ) :
    Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n = Polynomial.legendre n := by
  have hCJ : Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n = Polynomial.jacobiPoly ℝ 0 0 n := by
    rw [Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (by norm_num : (0 : ℝ) < 1 / 2) n]
    have h1 : (n : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (n : ℝ) := by ring
    have h2 : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
    have h3 : (n : ℝ) + 1 / 2 - 1 / 2 = (n : ℝ) := by ring
    have hch : Ring.choose ((n : ℝ)) n = 1 := by
      rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
    rw [h1, h2, h3, hch, div_one, Polynomial.C_1, one_mul]
  have hode :
      (1 - Polynomial.X ^ 2) *
          Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n)) +
        (Polynomial.C ((0 : ℝ) - 0) - Polynomial.C (0 + 0 + 2) * Polynomial.X) *
          Polynomial.derivative (Polynomial.legendre n) +
        Polynomial.C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) *
          Polynomial.legendre n = 0 := by
    have h := Polynomial.legendre_ode n
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
    have hc1 : Polynomial.C ((0 : ℝ) - 0) - Polynomial.C (0 + 0 + 2) * Polynomial.X =
        -(Polynomial.C (2 : ℝ) * Polynomial.X) := by
      simp only [sub_self, map_zero, zero_sub, zero_add, map_ofNat]
    have hc2 : (n : ℝ) * ((n : ℝ) + 0 + 0 + 1) = (n : ℝ) * ((n : ℝ) + 1) := by ring
    rw [hc1, hc2]
    linear_combination h
  have hLJ := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 n
    (fun k _ ↦ by positivity) (Polynomial.natDegree_legendre n).le hode
  have heval := congr_arg (fun p : ℝ[X] ↦ p.eval 1) hLJ
  have hJ1 : (Polynomial.jacobiPoly ℝ 0 0 n).eval 1 = 1 := by
    rw [← hCJ, Polynomial.eval_one_gegenbauerPoly]
    have h1 : (n : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (n : ℝ) := by ring
    rw [h1, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  rw [Polynomial.legendre_eval_one, Polynomial.eval_mul, Polynomial.eval_C, hJ1, mul_one] at heval
  rw [hCJ, hLJ, ← heval, Polynomial.C_1, one_mul]

/-- Derivative identity (Eq. (38)): $L_n'(X) = C_{n - 1}^{(3/2)}(X)$ for $n \ge 1$. -/
theorem derivative_legendre_eq_gegenbauerPoly {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.derivative (Polynomial.legendre n) =
      Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← gegenbauerPoly_half_eq_legendre, Polynomial.derivative_gegenbauerPoly, Nat.add_sub_cancel]
  norm_num

/-- Durand-type uniform bound (Eq. (39)):
$|\mathcal{L}_n(x)| \le \frac{\Gamma(n / 2)}{\sqrt{\pi}(n + 1)\Gamma((n + 1) / 2)}$
for all $n \ge 1$ and $x \in [-1, 1]$. -/
theorem abs_legendreCurl_le_gamma {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendreCurl n).eval x| ≤
      Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * ((n : ℝ) + 1) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1x : 0 ≤ 1 - x ^ 2 := by
    have := hx.1; have := hx.2
    nlinarith
  have hdur := Polynomial.durand_gegenbauerPoly_le (by norm_num : (1 : ℝ) ≤ 3 / 2) (n - 1) hx
  have hexp : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hdur
  have h_eval :
      |(legendreCurl n).eval x| =
        ((1 - x ^ 2) * |(Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) (n - 1)).eval x|) /
          ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [legendreCurl_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      derivative_legendre_eq_gegenbauerPoly hn, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_nonneg h1x]
    ring
  rw [h_eval]
  have hdiv :
      ((1 - x ^ 2) * |(Polynomial.gegenbauerPoly ℝ (3 / 2 : ℝ) (n - 1)).eval x|) /
        ((n : ℝ) * ((n : ℝ) + 1)) ≤
      (Real.Gamma (((n - 1 : ℕ) : ℝ) / 2 + 3 / 2) /
        (Real.Gamma (3 / 2) * Real.Gamma (((n - 1 : ℕ) : ℝ) / 2 + 1))) /
        ((n : ℝ) * ((n : ℝ) + 1)) :=
    div_le_div_of_nonneg_right hdur (by positivity)
  refine hdiv.trans_eq ?_
  have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  have ha1 : ((n - 1 : ℕ) : ℝ) / 2 + 3 / 2 = (n : ℝ) / 2 + 1 := by rw [hn_sub]; ring
  have ha2 : ((n - 1 : ℕ) : ℝ) / 2 + 1 = ((n : ℝ) + 1) / 2 := by rw [hn_sub]; ring
  have hG_half : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hG_num : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  rw [ha1, ha2, hG_half, hG_num]
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hG2 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hn_pos.ne', hn1_pos.ne', hpi, hG2]

end PointwiseBounds

section BoundedVariationIBP

/-- Total variation $V_{[-1, 1]}(g)$ of $g : \mathbb{R} \to \mathbb{R}$ on $[-1, 1]$. -/
def variationBound (g : ℝ → ℝ) : ℝ :=
  (eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal

/-- Definitional unfolding of `Papers.arxiv_2207_13477.variationBound`. -/
lemma variationBound_def (g : ℝ → ℝ) :
    variationBound g = (eVariationOn g (Set.Icc (-1 : ℝ) 1)).toReal := rfl

/-- Nonnegativity of `variationBound`. -/
@[simp]
theorem variationBound_nonneg (g : ℝ → ℝ) : 0 ≤ variationBound g :=
  ENNReal.toReal_nonneg

private lemma edist_le_eVariationOn_of_mem {g : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) :
    edist (g x) (g y) ≤ eVariationOn g s := by
  rcases le_total x y with hxy | hyx
  · rw [edist_comm]
    refine le_trans ?_ (le_iSup (fun p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s} ↦
      ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)))
      ⟨1, ⟨fun i ↦ if i = 0 then x else y,
        fun i j hij ↦ by
          rcases i with _ | i <;> rcases j with _ | j
          · exact le_rfl
          · exact hxy
          · omega
          · exact le_rfl,
        fun i ↦ by dsimp only; split_ifs <;> assumption⟩⟩)
    simp
  · refine le_trans ?_ (le_iSup (fun p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s} ↦
      ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)))
      ⟨1, ⟨fun i ↦ if i = 0 then y else x,
        fun i j hij ↦ by
          rcases i with _ | i <;> rcases j with _ | j
          · exact le_rfl
          · exact hyx
          · omega
          · exact le_rfl,
        fun i ↦ by dsimp only; split_ifs <;> assumption⟩⟩)
    simp

private lemma dist_le_toReal_eVariationOn {g : ℝ → ℝ} {s : Set ℝ}
    (hg : BoundedVariationOn g s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |g x - g y| ≤ (eVariationOn g s).toReal := by
  rw [← Real.dist_eq, ← ENNReal.ofReal_le_iff_le_toReal hg, ← edist_dist]
  exact edist_le_eVariationOn_of_mem hx hy

private lemma eVariationOn_Icc_self (g : ℝ → ℝ) (a : ℝ) :
    eVariationOn g (Set.Icc a a) = 0 := by
  refine le_antisymm (iSup_le fun p ↦ (Finset.sum_eq_zero fun i _ ↦ ?_).le) bot_le
  have h1 : p.2.1 (i + 1) = a := le_antisymm (p.2.2.2 (i + 1)).2 (p.2.2.2 (i + 1)).1
  have h2 : p.2.1 i = a := le_antisymm (p.2.2.2 i).2 (p.2.2.2 i).1
  simp [h1, h2]

private lemma sum_eVariationOn_partition (g : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N,
      eVariationOn g (Set.Icc (-1 + (k : ℝ) * (2 / (N : ℝ)))
        (-1 + ((k + 1 : ℕ) : ℝ) * (2 / (N : ℝ))))) =
    eVariationOn g (Set.Icc (-1 : ℝ) 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℝ := 2 / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hprefix : ∀ m ≤ N,
      (∑ k ∈ Finset.range m,
        eVariationOn g (Set.Icc (-1 + (k : ℝ) * h) (-1 + ((k + 1 : ℕ) : ℝ) * h))) =
      eVariationOn g (Set.Icc (-1 : ℝ) (-1 + (m : ℝ) * h)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
      exact (eVariationOn_Icc_self g (-1)).symm
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : (-1 : ℝ) ≤ -1 + (m : ℝ) * h := by
        have : (0 : ℝ) ≤ (m : ℝ) * h := by positivity
        linarith
      have h2 : -1 + (m : ℝ) * h ≤ -1 + ((m + 1 : ℕ) : ℝ) * h := by
        push_cast; nlinarith
      have hsplit := eVariationOn.Icc_add_Icc g (s := Set.univ) h1 h2 (Set.mem_univ _)
      simpa only [Set.univ_inter] using hsplit
  have hfull := hprefix N le_rfl
  have hend : -1 + (N : ℝ) * h = 1 := by
    dsimp only [h]
    field_simp [hN_pos.ne']
    ring
  rwa [hend] at hfull

private lemma sum_by_parts_zero_ends {N : ℕ} (hN : 1 ≤ N) (a b : ℕ → ℝ)
    (hb0 : b 0 = 0) (hbN : b N = 0) :
    ∑ k ∈ Finset.range N, a k * (b (k + 1) - b k) =
      -∑ k ∈ Finset.range (N - 1), (a (k + 1) - a k) * b (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel]
  have hgen : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), a k * (b (k + 1) - b k) =
        a n * b (n + 1) - a 0 * b 0 -
          ∑ k ∈ Finset.range n, (a (k + 1) - a k) * b (k + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
        Finset.sum_empty, sub_zero]
      ring
    | succ n ihn =>
      rw [Finset.sum_range_succ, ihn, Finset.sum_range_succ]
      ring
  rw [hgen m, hb0, hbN]
  ring

/-- Bounded-variation integration by parts bound on $[-1, 1]$: for any $g$ of bounded variation
on $[-1, 1]$ and any $C^1$ test function $\Phi$ with $\Phi(-1) = \Phi(1) = 0$ and
$\sup_{[-1, 1]} |\Phi| \le M$,
$$\left|\int_{-1}^{1} g(x)\, \Phi'(x)\,dx\right| \le M \cdot V_{[-1, 1]}(g).$$ -/
theorem abs_integral_mul_deriv_le_variationBound {g Φ Φ' : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc (-1 : ℝ) 1))
    (hΦ_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt Φ (Φ' x) x)
    (hΦ'_cont : ContinuousOn Φ' (Set.Icc (-1 : ℝ) 1))
    (hΦ_neg_one : Φ (-1) = 0) (hΦ_one : Φ 1 = 0)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hΦ_bound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Φ x| ≤ M) :
    |(∫ x in (-1 : ℝ)..1, g x * Φ' x)| ≤ M * variationBound g := by
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    hg.intervalIntegrable (by rw [Set.uIcc_of_le (by norm_num)])
  have hΦ'_int : IntervalIntegrable Φ' volume (-1) 1 :=
    hΦ'_cont.intervalIntegrable_of_Icc (by norm_num)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ'_cont
  set C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Φ' x| ≤ C₀ := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left C 0)
  have h_approx : ∀ N : ℕ, 1 ≤ N →
      |(∫ x in (-1 : ℝ)..1, g x * Φ' x)| ≤
        M * variationBound g + variationBound g * C₀ * (2 / (N : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set h : ℝ := 2 / (N : ℝ)
    have hh_pos : 0 < h := by positivity
    set pt : ℕ → ℝ := fun k ↦ -1 + (k : ℝ) * h
    have hpt0 : pt 0 = -1 := by simp [pt]
    have hptN : pt N = 1 := by
      dsimp only [pt, h]
      field_simp [hN_pos.ne']
      ring
    have hpt_mono : Monotone pt := fun i j hij ↦ by
      dsimp only [pt]
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      nlinarith
    have hpt_mem : ∀ k ≤ N, pt k ∈ Set.Icc (-1 : ℝ) 1 := fun k hk ↦
      ⟨by rw [← hpt0]; exact hpt_mono (Nat.zero_le k), by rw [← hptN]; exact hpt_mono hk⟩
    have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = h := fun k ↦ by
      dsimp only [pt]; push_cast; ring
    have hgΦ'_int : IntervalIntegrable (fun x ↦ g x * Φ' x) volume (-1) 1 := by
      have h1 : IntegrableOn g (Set.Ioc (-1 : ℝ) 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hg_int
      have h2 : AEStronglyMeasurable Φ' (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
        (hΦ'_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      have h3 : IntegrableOn (fun x ↦ g x * Φ' x) (Set.Ioc (-1 : ℝ) 1) volume := by
        change Integrable (fun x ↦ g x * Φ' x) (volume.restrict (Set.Ioc (-1 : ℝ) 1))
        simpa only [mul_comm] using
          h1.bdd_mul h2 (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
            (Real.norm_eq_abs _).le.trans (hC₀ x (Set.Ioc_subset_Icc_self hx)))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr h3
    have hsum_int :
        (∫ x in (-1 : ℝ)..1, g x * Φ' x) =
          ∑ k ∈ Finset.range N, ∫ x in (pt k)..(pt (k + 1)), g x * Φ' x := by
      rw [← hpt0, ← hptN]
      symm
      exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        hgΦ'_int.mono_set (by
          rw [Set.uIcc_of_le (hpt_mono (Nat.le_succ k)), Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc (hpt_mem k (by omega)).1 (hpt_mem (k + 1) (by omega)).2)
    have hsplit_term : ∀ k ∈ Finset.range N,
        (∫ x in (pt k)..(pt (k + 1)), g x * Φ' x) =
          g (pt k) * (Φ (pt (k + 1)) - Φ (pt k)) +
            ∫ x in (pt k)..(pt (k + 1)), (g x - g (pt k)) * Φ' x := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hle_k : pt k ≤ pt (k + 1) := hpt_mono (Nat.le_succ k)
      have hsub_uicc : Set.uIcc (pt k) (pt (k + 1)) ⊆ Set.uIcc (-1 : ℝ) 1 := by
        rw [Set.uIcc_of_le hle_k, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (hpt_mem k hkN.le).1 (hpt_mem (k + 1) hkN).2
      have hsub_icc : Set.uIcc (pt k) (pt (k + 1)) ⊆ Set.Icc (-1 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hsub_uicc
      have hftc : (∫ x in (pt k)..(pt (k + 1)), Φ' x) = Φ (pt (k + 1)) - Φ (pt k) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hΦ_deriv x (hsub_icc hx))
          (hΦ'_int.mono_set hsub_uicc)
      have hi1 : IntervalIntegrable (fun x ↦ g x * Φ' x) volume (pt k) (pt (k + 1)) :=
        hgΦ'_int.mono_set hsub_uicc
      have hi2 : IntervalIntegrable (fun x ↦ g (pt k) * Φ' x) volume (pt k) (pt (k + 1)) :=
        (hΦ'_int.mono_set hsub_uicc).const_mul (g (pt k))
      have hdiff :
          (∫ x in (pt k)..(pt (k + 1)), g x * Φ' x) -
            (∫ x in (pt k)..(pt (k + 1)), g (pt k) * Φ' x) =
          ∫ x in (pt k)..(pt (k + 1)), (g x - g (pt k)) * Φ' x := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        ring
      rw [intervalIntegral.integral_const_mul, hftc] at hdiff
      linarith
    rw [hsum_int, Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
    have h_stieltjes :
        |∑ k ∈ Finset.range N, g (pt k) * (Φ (pt (k + 1)) - Φ (pt k))| ≤
          M * variationBound g := by
      rw [sum_by_parts_zero_ends hN (fun k ↦ g (pt k)) (fun k ↦ Φ (pt k))
        (by rw [hpt0, hΦ_neg_one]) (by rw [hptN, hΦ_one]), abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ k ∈ Finset.range (N - 1),
          |(g (pt (k + 1)) - g (pt k)) * Φ (pt (k + 1))| ≤
            M * (eVariationOn g (Set.Icc (pt k) (pt (k + 1)))).toReal := by
        intro k hk
        have hkN : k + 1 ≤ N := by have := Finset.mem_range.mp hk; omega
        rw [abs_mul, mul_comm]
        have hbv_sub : BoundedVariationOn g (Set.Icc (pt k) (pt (k + 1))) :=
          hg.mono (Set.Icc_subset_Icc (hpt_mem k (by omega)).1 (hpt_mem (k + 1) hkN).2)
        have hle1 : |g (pt (k + 1)) - g (pt k)| ≤
            (eVariationOn g (Set.Icc (pt k) (pt (k + 1)))).toReal :=
          dist_le_toReal_eVariationOn hbv_sub
            (Set.right_mem_Icc.mpr (hpt_mono (Nat.le_succ k)))
            (Set.left_mem_Icc.mpr (hpt_mono (Nat.le_succ k)))
        exact mul_le_mul (hΦ_bound (pt (k + 1)) (hpt_mem (k + 1) hkN)) hle1 (abs_nonneg _)
          hM_nonneg
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hM_nonneg
      have hsub_sum :
          (∑ k ∈ Finset.range (N - 1),
            (eVariationOn g (Set.Icc (pt k) (pt (k + 1)))).toReal) ≤
          ∑ k ∈ Finset.range N,
            (eVariationOn g (Set.Icc (pt k) (pt (k + 1)))).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      refine hsub_sum.trans_eq ?_
      rw [← ENNReal.toReal_sum fun k hk ↦ by
        have hkN : k < N := Finset.mem_range.mp hk
        exact hg.mono (Set.Icc_subset_Icc (hpt_mem k hkN.le).1 (hpt_mem (k + 1) hkN).2)]
      rw [variationBound_def]
      exact congrArg ENNReal.toReal (sum_eVariationOn_partition g N hN)
    have h_riemann :
        |∑ k ∈ Finset.range N, ∫ x in (pt k)..(pt (k + 1)), (g x - g (pt k)) * Φ' x| ≤
          variationBound g * C₀ * h := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ k ∈ Finset.range N,
          |∫ x in (pt k)..(pt (k + 1)), (g x - g (pt k)) * Φ' x| ≤
            (eVariationOn g (Set.Icc (pt k) (pt (k + 1)))).toReal * C₀ * h := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hle_ab : pt k ≤ pt (k + 1) := hpt_mono (Nat.le_succ k)
        have hbv_sub : BoundedVariationOn g (Set.Icc (pt k) (pt (k + 1))) :=
          hg.mono (Set.Icc_subset_Icc (hpt_mem k hkN.le).1 (hpt_mem (k + 1) hkN).2)
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (eVariationOn g (Set.Icc (pt k) (pt (k + 1)))).toReal * C₀)
          fun x hx ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le hle_ab] at hx
          have hx_icc : x ∈ Set.Icc (pt k) (pt (k + 1)) := Set.Ioc_subset_Icc_self hx
          have hx_full : x ∈ Set.Icc (-1 : ℝ) 1 :=
            Set.Icc_subset_Icc (hpt_mem k hkN.le).1 (hpt_mem (k + 1) hkN).2 hx_icc
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul
            (dist_le_toReal_eVariationOn hbv_sub hx_icc (Set.left_mem_Icc.mpr hle_ab))
            (hC₀ x hx_full) (abs_nonneg _) ENNReal.toReal_nonneg
        · rw [hpt_step, abs_of_pos hh_pos]
      refine (Finset.sum_le_sum hterm_le).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        ← ENNReal.toReal_sum fun k hk ↦ by
          have hkN : k < N := Finset.mem_range.mp hk
          exact hg.mono (Set.Icc_subset_Icc (hpt_mem k hkN.le).1 (hpt_mem (k + 1) hkN).2)]
      rw [variationBound_def]
      exact congrArg (fun x : ℝ≥0∞ ↦ x.toReal * C₀ * h) (sum_eVariationOn_partition g N hN)
    exact (abs_add_le _ _).trans (add_le_add h_stieltjes h_riemann)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set K : ℝ := variationBound g * C₀ * 2
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (variationBound_nonneg g) hC₀_nonneg) (by norm_num)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (K / ε)
  have hN1 : 1 ≤ N := by
    by_contra hN0
    have h0 : N = 0 := by omega
    subst h0
    simp only [Nat.cast_zero] at hN_gt
    linarith [div_nonneg hK_nn hε.le]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_lt : K / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have h_step := h_approx N hN1
  have h_rw : variationBound g * C₀ * (2 / (N : ℝ)) = K / (N : ℝ) := by
    dsimp only [K]; ring
  linarith

/-- For an absolutely continuous function $g$ on $[-1, 1]$, `variationBound g` is bounded above by
$\int_{-1}^1 |g'(x)|\,dx$. -/
theorem variationBound_le_integral_abs_deriv {g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g (-1) 1) :
    variationBound g ≤ ∫ x in (-1 : ℝ)..1, |deriv g x| := by
  have hint : IntervalIntegrable (fun x ↦ |deriv g x|) volume (-1) 1 :=
    hg.intervalIntegrable_deriv.norm
  rw [variationBound_def]
  refine ENNReal.toReal_le_of_le_ofReal
    (intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ abs_nonneg _) ?_
  refine iSup_le fun p ↦ ?_
  rcases p with ⟨n, u, hu_mono, hu_mem⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ]
    have h_prefix :
        (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) ≤
          ENNReal.ofReal (∫ x in (u 0)..(u n), |deriv g x|) := by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        have h0m : u 0 ≤ u m := hu_mono (Nat.zero_le m)
        have hmm1 : u m ≤ u (m + 1) := hu_mono (Nat.le_succ m)
        have hsub_ac : AbsolutelyContinuousOnInterval g (u m) (u (m + 1)) :=
          hg.mono (by
            rw [Set.uIcc_of_le hmm1, Set.uIcc_of_le (by norm_num)]
            exact Set.Icc_subset_Icc (hu_mem m).1 (hu_mem (m + 1)).2)
        have hftc : g (u (m + 1)) - g (u m) = ∫ x in (u m)..(u (m + 1)), deriv g x :=
          hsub_ac.integral_deriv_eq_sub.symm
        have hedist :
            edist (g (u (m + 1))) (g (u m)) ≤
              ENNReal.ofReal (∫ x in (u m)..(u (m + 1)), |deriv g x|) := by
          rw [edist_dist, Real.dist_eq, hftc]
          refine ENNReal.ofReal_le_ofReal ?_
          exact intervalIntegral.abs_integral_le_integral_abs hmm1
        have hsub1 : Set.uIcc (u 0) (u m) ⊆ Set.uIcc (-1 : ℝ) 1 := by
          rw [Set.uIcc_of_le h0m, Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc (hu_mem 0).1 (hu_mem m).2
        have hsub2 : Set.uIcc (u m) (u (m + 1)) ⊆ Set.uIcc (-1 : ℝ) 1 := by
          rw [Set.uIcc_of_le hmm1, Set.uIcc_of_le (by norm_num)]
          exact Set.Icc_subset_Icc (hu_mem m).1 (hu_mem (m + 1)).2
        refine (add_le_add ihm hedist).trans ?_
        rw [← ENNReal.ofReal_add
          (intervalIntegral.integral_nonneg h0m fun x _ ↦ abs_nonneg _)
          (intervalIntegral.integral_nonneg hmm1 fun x _ ↦ abs_nonneg _),
          intervalIntegral.integral_add_adjacent_intervals
            (hint.mono_set hsub1) (hint.mono_set hsub2)]
    have h0n : u 0 ≤ u n := hu_mono (Nat.zero_le n)
    have hnn1 : u n ≤ u (n + 1) := hu_mono (Nat.le_succ n)
    have hsub_ac : AbsolutelyContinuousOnInterval g (u n) (u (n + 1)) :=
      hg.mono (by
        rw [Set.uIcc_of_le hnn1, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (hu_mem n).1 (hu_mem (n + 1)).2)
    have hedist_last :
        edist (g (u (n + 1))) (g (u n)) ≤
          ENNReal.ofReal (∫ x in (u n)..(u (n + 1)), |deriv g x|) := by
      rw [edist_dist, Real.dist_eq, ← hsub_ac.integral_deriv_eq_sub]
      exact ENNReal.ofReal_le_ofReal (intervalIntegral.abs_integral_le_integral_abs hnn1)
    have hsub1 : Set.uIcc (u 0) (u n) ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le h0n, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (hu_mem 0).1 (hu_mem n).2
    have hsub2 : Set.uIcc (u n) (u (n + 1)) ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le hnn1, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (hu_mem n).1 (hu_mem (n + 1)).2
    refine (add_le_add h_prefix hedist_last).trans ?_
    rw [← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg h0n fun x _ ↦ abs_nonneg _)
      (intervalIntegral.integral_nonneg hnn1 fun x _ ↦ abs_nonneg _),
      intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1) (hint.mono_set hsub2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0_ge : -1 ≤ u 0 := (hu_mem 0).1
    have hn1_le : u (n + 1) ≤ 1 := (hu_mem (n + 1)).2
    have h0n1 : u 0 ≤ u (n + 1) := h0n.trans hnn1
    have hsplit_left :
        (∫ x in (-1 : ℝ)..(u (n + 1)), |deriv g x|) =
          (∫ x in (-1 : ℝ)..(u 0), |deriv g x|) +
            ∫ x in (u 0)..(u (n + 1)), |deriv g x| := by
      symm
      refine intervalIntegral.integral_add_adjacent_intervals (hint.mono_set ?_) (hint.mono_set ?_)
      · rw [Set.uIcc_of_le h0_ge, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl (hn1_le.trans' h0n1)
      · rw [Set.uIcc_of_le h0n1, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc h0_ge hn1_le
    have hsplit_right :
        (∫ x in (-1 : ℝ)..1, |deriv g x|) =
          (∫ x in (-1 : ℝ)..(u (n + 1)), |deriv g x|) +
            ∫ x in (u (n + 1))..1, |deriv g x| := by
      symm
      refine intervalIntegral.integral_add_adjacent_intervals (hint.mono_set ?_) (hint.mono_set ?_)
      · rw [Set.uIcc_of_le (h0_ge.trans h0n1), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc le_rfl hn1_le
      · rw [Set.uIcc_of_le hn1_le, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (h0_ge.trans h0n1) le_rfl
    have hnonneg_l : 0 ≤ ∫ x in (-1 : ℝ)..(u 0), |deriv g x| :=
      intervalIntegral.integral_nonneg h0_ge fun x _ ↦ abs_nonneg _
    have hnonneg_r : 0 ≤ ∫ x in (u (n + 1))..1, |deriv g x| :=
      intervalIntegral.integral_nonneg hn1_le fun x _ ↦ abs_nonneg _
    linarith

/-- Repeated integration by parts for Legendre coefficients (Eq. (28) and Theorem 1):
when $f, f', \dots, f^{(r - 1)}$ are absolutely continuous on $[-1, 1]$ and $n \ge r + 1$,
$$a_n = (-1)^{r + 1}\Bigl(n + \frac{1}{2}\Bigr)
  \int_{-1}^{1} f^{(r)}(x)\, (\mathrm{curlTreePoly}(n, r))'(x)\,dx.$$ -/
theorem legendreCoeffIcc_eq_integral_iteratedDeriv {f : ℝ → ℝ} {r n : ℕ} (hrn : r + 1 ≤ n)
    (hac : ∀ k < r, AbsolutelyContinuousOnInterval (iteratedDeriv k f) (-1) 1) :
    Approximation.legendreCoeffIcc f n =
      (-1 : ℝ) ^ (r + 1) * ((n : ℝ) + 1 / 2) *
        ∫ x in (-1 : ℝ)..1,
          iteratedDeriv r f x * (Polynomial.derivative (curlTreePoly n r)).eval x := by
  induction r with
  | zero =>
    have hn1 : 1 ≤ n := by omega
    rw [Approximation.legendreCoeffIcc_def, curlTreePoly_zero, derivative_legendreCurl hn1]
    have hcoef : ((2 * (n : ℝ) + 1) / 2) = (n : ℝ) + 1 / 2 := by ring
    have hint :
        (∫ x in (-1 : ℝ)..1, f x * (Polynomial.legendre n).eval x) =
          -∫ x in (-1 : ℝ)..1, f x * (-Polynomial.legendre n).eval x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [Polynomial.eval_neg]
    rw [hcoef, hint, iteratedDeriv_zero]
    ring
  | succ r ih =>
    have hprev := ih (by omega) (fun k hk ↦ hac k (by omega))
    have hderiv_step := derivative_curlTreePoly (n := n) (r := r) hrn
    have hpoly_ac :
        AbsolutelyContinuousOnInterval
          (fun x : ℝ ↦ (Polynomial.derivative (curlTreePoly n (r + 1))).eval x) (-1) 1 := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        ((Polynomial.derivative (curlTreePoly n (r + 1))).contDiff_aeval
          (𝕜 := ℝ) 1).contDiffOn.absolutelyContinuousOnInterval
    have hpoly_deriv :
        deriv (fun x : ℝ ↦ (Polynomial.derivative (curlTreePoly n (r + 1))).eval x) =
          fun x : ℝ ↦ (Polynomial.derivative (curlTreePoly n r)).eval x := by
      ext x
      rw [hderiv_step]
      exact (curlTreePoly n r).hasDerivAt x |>.deriv
    have hibp := (hac r (Nat.lt_succ_self r)).integral_mul_deriv_eq_deriv_mul hpoly_ac
    rw [hpoly_deriv] at hibp
    have heval1 : (Polynomial.derivative (curlTreePoly n (r + 1))).eval 1 = 0 := by
      rw [hderiv_step, curlTreePoly_eval_one]
    have heval_neg1 : (Polynomial.derivative (curlTreePoly n (r + 1))).eval (-1) = 0 := by
      rw [hderiv_step, curlTreePoly_eval_neg_one]
    rw [heval1, heval_neg1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    rw [hprev, hibp, iteratedDeriv_succ, pow_succ]
    ring

end BoundedVariationIBP

end Papers.arxiv_2207_13477

end
