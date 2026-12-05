module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Liptaj, "Approximation by Power
   Series of Functions", arXiv:2211.13256 (v1), https://arxiv.org/abs/2211.13256. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13256.Defs
public import Papers.arxiv_2211_13256.FaaDiBruno
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Section 3: Convergence, Exactness, and Polynomial Remarks

This module formalizes Section 3 of Andrej Liptaj, *Approximation by Power Series of Functions*
(`arXiv:2211.13256v1`, `gPowers.tex:307-456`) under standard Lean axioms:

- real and complex pointwise convergence transfer via radius of convergence, formal power-series
  radius, Taylor remainder vanishing, and convergence sets;
- exactness of finite `g`-power-series partial sums (`A₁₃` for `sin`, `A₁` for `ln(x + 1)`,
  `A₅` with `α = 2`, `A₆`, and Taylor polynomials for `x²`), together with divergence of the
  ordinary Taylor series of `ln(x + 1)` for `|x| > 1`;
- pure polynomial structure of `A₅` (`α = 1 / k`) and `A₇`, agreement of low-degree coefficients
  with the Taylor polynomial, concrete non-exactness on linear functions, and fractional-order
  polynomial representations for shifted `A₅` and `A₆` expansions.

All declarations live in `namespace Papers.«arxiv-2211.13256»`.
-/

namespace Papers.arxiv_2211_13256

open scoped Topology
open Polynomial

/-! ### Shared private utilities -/

private lemma summable_ofScalars_of_lt_radius {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a : ℕ → 𝕜) {y : 𝕜}
    (hy : ((‖y‖₊ : NNReal) : ENNReal) < (FormalMultilinearSeries.ofScalars 𝕜 a).radius) :
    Summable (fun n : ℕ ↦ a n * y ^ n) := by
  set p : FormalMultilinearSeries 𝕜 𝕜 𝕜 := FormalMultilinearSeries.ofScalars 𝕜 a
  have hpos : 0 < p.radius := lt_of_le_of_lt bot_le hy
  have hball := p.hasFPowerSeriesOnBall hpos
  have hmem : y ∈ Metric.eball (0 : 𝕜) p.radius := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hy
  have hsum : HasSum (fun n : ℕ ↦ p n fun _ ↦ y) (p.sum y) := by
    simpa using hball.hasSum hmem
  have hfun : (fun n : ℕ ↦ p n fun _ ↦ y) = fun n : ℕ ↦ a n * y ^ n := by
    ext n
    simp [p, mul_comm]
  rw [hfun] at hsum
  exact hsum.summable

private lemma gSeriesPartialSum_eq_eval_of_comp_eventuallyEq_poly {N : ℕ} {f gInv : ℝ → ℝ}
    (g : ℝ → ℝ) {P : Polynomial ℝ} (hdeg : P.natDegree ≤ N) (hf : ContDiffAt ℝ N f 0)
    (hgInv : ContDiffAt ℝ N gInv 0) (hgInv0 : gInv 0 = 0)
    (hcomp : (f ∘ gInv) =ᶠ[𝓝 0] fun y : ℝ ↦ P.eval y) (x : ℝ) :
    gSeriesPartialSum f g gInv N x = P.eval (g x) := by
  rw [gSeriesPartialSum_eq_sum_gSeriesCoeff hf hgInv hgInv0 x]
  have hcoeff : ∀ n : ℕ, gSeriesCoeff f gInv n = P.coeff n := by
    intro n
    rw [gSeriesCoeff_def, hcomp.iteratedDeriv_eq, Polynomial.iteratedDeriv_eval_zero,
      inv_mul_cancel_left₀ (by positivity)]
  simp_rw [hcoeff]
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (g x)).symm

private noncomputable def cLog (n : ℕ) : ℝ :=
  if n = 0 then 0 else (-1 : ℝ) ^ (n - 1) / (n : ℝ)

private lemma radius_cLog_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ cLog).radius := by
  have hle : ((1 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ cLog).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [cLog, NNReal.coe_one, one_pow, mul_one]
    split_ifs with h0
    · simp
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0) (Nat.cast_nonneg n)
  exact lt_of_lt_of_le (by simp) hle

private lemma log_add_one_eventuallyEq_ofScalarsSum :
    (fun t : ℝ ↦ Real.log (t + 1)) =ᶠ[𝓝 0]
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) cLog := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [hball] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  have hlog :
      HasSum (fun n : ℕ ↦ (-t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - (-t))) := by
    simpa [abs_neg] using
      Real.hasSum_pow_div_log_of_abs_lt_one (x := -t) (by simpa [abs_neg] using ht)
  have hneg := hlog.neg
  have hval : -(-Real.log (1 - (-t))) = Real.log (t + 1) := by
    rw [neg_neg, show 1 - (-t) = t + 1 by ring]
  have hterm : (fun n : ℕ ↦ -((-t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ ↦ cLog (n + 1) • t ^ (n + 1) := by
    ext n
    simp only [cLog, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul]
    rw [neg_eq_neg_one_mul t, mul_pow, pow_succ (-1 : ℝ) n]
    ring
  rw [hval, hterm] at hneg
  have hfull : HasSum (fun n : ℕ ↦ cLog n • t ^ n) (Real.log (t + 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [cLog] using hneg
  exact hfull.tsum_eq.symm

private lemma exists_coeff_sum_pow_of_linear_eval (a : ℕ → ℝ) (N : ℕ) (r s : ℝ) :
    ∃ c : ℕ → ℝ, ∀ u : ℝ,
      ∑ n ∈ Finset.range (N + 1), a n * (r * u + s) ^ n =
        ∑ n ∈ Finset.range (N + 1), c n * u ^ n := by
  let L : Polynomial ℝ := Polynomial.C r * Polynomial.X + Polynomial.C s
  let P : Polynomial ℝ := ∑ n ∈ Finset.range (N + 1), Polynomial.C (a n) * L ^ n
  have hLdeg : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_le_of_degree_le (Polynomial.degree_C_mul_X_le r)
  have hdeg : P.natDegree ≤ N := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    calc (Polynomial.C (a n) * L ^ n).natDegree
        ≤ (Polynomial.C (a n)).natDegree + (L ^ n).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + n * L.natDegree := by
          gcongr
          · simp
          · exact Polynomial.natDegree_pow_le
      _ ≤ n * 1 := by rw [zero_add]; gcongr
      _ ≤ N := by omega
  refine ⟨fun n ↦ P.coeff n, fun u ↦ ?_⟩
  have heval : P.eval u = ∑ n ∈ Finset.range (N + 1), a n * (r * u + s) ^ n := by
    change Polynomial.evalRingHom u P = _
    simp [P, L, map_sum]
  rw [← heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) u]

/-! ### 1. Convergence (`gPowers.tex:327-366`) -/

public section

/-- Real radius-of-convergence transfer (`gPowers.tex:337-342`): if `∑ a_n y^n` converges for all
`|y| < R`, then `∑ a_n [g(x)]^n` converges whenever `|g(x)| < R`. -/
theorem summable_gSeries_of_abs_lt_radius {a : ℕ → ℝ} {R : ℝ}
    (hconv : ∀ y : ℝ, |y| < R → Summable (fun n : ℕ ↦ a n * y ^ n))
    (g : ℝ → ℝ) {x : ℝ} (hx : |g x| < R) :
    Summable (fun n : ℕ ↦ a n * (g x) ^ n) :=
  hconv (g x) hx

/-- Real formal-radius convergence transfer (`gPowers.tex:337-342`): if `‖g(x)‖₊` lies strictly
below the radius of convergence of `FormalMultilinearSeries.ofScalars ℝ a`, then
`∑ a_n [g(x)]^n` is summable. -/
theorem summable_gSeries_of_lt_formalRadius {a : ℕ → ℝ} (g : ℝ → ℝ) {x : ℝ}
    (hx : ((‖g x‖₊ : NNReal) : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ a).radius) :
    Summable (fun n : ℕ ↦ a n * (g x) ^ n) :=
  summable_ofScalars_of_lt_radius a hx

/-- Real convergence to `f` via Taylor remainder vanishing (`gPowers.tex:344-358`). -/
theorem hasSum_gSeries_of_remainder_tendsto {I : Set ℝ} {f g gInv : ℝ → ℝ} {a : ℕ → ℝ}
    (hinv : ∀ x ∈ I, gInv (g x) = x) :
    let W : Set ℝ :=
      {y : ℝ | Filter.Tendsto
        (fun M : ℕ ↦ f (gInv y) - ∑ n ∈ Finset.range (M + 1), a n * y ^ n)
        Filter.atTop (𝓝 0)}
    (∀ y ∈ W, Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), a n * y ^ n)
      Filter.atTop (𝓝 (f (gInv y)))) ∧
    (∀ x ∈ I, g x ∈ W →
      Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), a n * (g x) ^ n)
        Filter.atTop (𝓝 (f x))) := by
  intro W
  have hW : ∀ y ∈ W, Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), a n * y ^ n)
      Filter.atTop (𝓝 (f (gInv y))) := by
    intro y hy
    have hsub := tendsto_const_nhds (x := f (gInv y)) |>.sub hy
    simpa [sub_sub_cancel] using hsub
  refine ⟨hW, fun x hx hgx ↦ ?_⟩
  simpa [hinv x hx] using hW (g x) hgx

/-- Real convergence-set transfer (`gPowers.tex:353-358`): if `gInv (g x) = x` on `I` and
`g(x)` lies in the convergence set `W` of `f ∘ gInv`, then `∑' a_n [g(x)]^n = f(x)`. -/
theorem tsum_gSeries_eq_of_mem_convergenceSet {I : Set ℝ} {f g gInv : ℝ → ℝ} {a : ℕ → ℝ}
    (hinv : ∀ x ∈ I, gInv (g x) = x) {x : ℝ} (hx : x ∈ I)
    (hgx : g x ∈ {y : ℝ | HasSum (fun n : ℕ ↦ a n * y ^ n) (f (gInv y))}) :
    HasSum (fun n : ℕ ↦ a n * (g x) ^ n) (f x) ∧ ∑' n : ℕ, a n * (g x) ^ n = f x := by
  have hsum : HasSum (fun n : ℕ ↦ a n * (g x) ^ n) (f x) := by
    simpa [Set.mem_ofPred_eq, hinv x hx] using hgx
  exact ⟨hsum, hsum.tsum_eq⟩

/-- Corollary for `gSeriesInfinite`: if `gInv (g x) = x` on `I` and the Taylor series of
`f ∘ gInv` at `g(x)` sums to `f (gInv (g x))`, then `gSeriesInfinite f g gInv x = f x`. -/
theorem gSeriesInfinite_eq_of_hasSum_comp {I : Set ℝ} {f g gInv : ℝ → ℝ}
    (hinv : ∀ x ∈ I, gInv (g x) = x) {x : ℝ} (hx : x ∈ I)
    (hgx : HasSum (fun n : ℕ ↦ gSeriesCoeff f gInv n * (g x) ^ n) (f (gInv (g x)))) :
    gSeriesInfinite f g gInv x = f x := by
  rw [gSeriesInfinite_def]
  exact (tsum_gSeries_eq_of_mem_convergenceSet hinv hx hgx).2

/-- Complex radius-of-convergence transfer (`gPowers.tex:364-365`). -/
theorem summable_complex_gSeries_of_norm_lt_radius {a : ℕ → ℂ} {R : ℝ}
    (hconv : ∀ y : ℂ, ‖y‖ < R → Summable (fun n : ℕ ↦ a n * y ^ n))
    (g : ℂ → ℂ) {z : ℂ} (hz : ‖g z‖ < R) :
    Summable (fun n : ℕ ↦ a n * (g z) ^ n) :=
  hconv (g z) hz

/-- Complex formal-radius convergence transfer (`gPowers.tex:364-365`). -/
theorem summable_complex_gSeries_of_lt_formalRadius {a : ℕ → ℂ} (g : ℂ → ℂ) {z : ℂ}
    (hz : ((‖g z‖₊ : NNReal) : ENNReal) < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    Summable (fun n : ℕ ↦ a n * (g z) ^ n) :=
  summable_ofScalars_of_lt_radius a hz

/-- Complex convergence-set transfer (`gPowers.tex:364-365`). -/
theorem hasSum_complex_gSeries_of_mem_convergenceSet {I : Set ℂ} {f g gInv : ℂ → ℂ} {a : ℕ → ℂ}
    (hinv : ∀ z ∈ I, gInv (g z) = z) {z : ℂ} (hz : z ∈ I)
    (hgz : g z ∈ {y : ℂ | HasSum (fun n : ℕ ↦ a n * y ^ n) (f (gInv y))}) :
    HasSum (fun n : ℕ ↦ a n * (g z) ^ n) (f z) ∧ ∑' n : ℕ, a n * (g z) ^ n = f z := by
  have hsum : HasSum (fun n : ℕ ↦ a n * (g z) ^ n) (f z) := by
    simpa [Set.mem_ofPred_eq, hinv z hz] using hgz
  exact ⟨hsum, hsum.tsum_eq⟩

/-- Complex convergence to `f` via Taylor remainder vanishing (`gPowers.tex:364-365`). -/
theorem tendsto_complex_gSeries_of_remainder_tendsto {I : Set ℂ} {f g gInv : ℂ → ℂ} {a : ℕ → ℂ}
    (hinv : ∀ z ∈ I, gInv (g z) = z) :
    let W : Set ℂ :=
      {y : ℂ | Filter.Tendsto
        (fun M : ℕ ↦ f (gInv y) - ∑ n ∈ Finset.range (M + 1), a n * y ^ n)
        Filter.atTop (𝓝 0)}
    (∀ y ∈ W, Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), a n * y ^ n)
      Filter.atTop (𝓝 (f (gInv y)))) ∧
    (∀ z ∈ I, g z ∈ W →
      Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), a n * (g z) ^ n)
        Filter.atTop (𝓝 (f z))) := by
  intro W
  have hW : ∀ y ∈ W, Filter.Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), a n * y ^ n)
      Filter.atTop (𝓝 (f (gInv y))) := by
    intro y hy
    have hsub := tendsto_const_nhds (x := f (gInv y)) |>.sub hy
    simpa [sub_sub_cancel] using hsub
  refine ⟨hW, fun z hz hgz ↦ ?_⟩
  simpa [hinv z hz] using hW (g z) hgz

/-! ### 2. Exactness Results (Footnote 3, `gPowers.tex:324-325` & `398-401`) -/

/-- Exactness of `A₁₃` for `sin(x)` for all `N ≥ 1` and all `x : ℝ` (Footnote 3,
`gPowers.tex:324`). -/
theorem exact_A13_sin {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    gSeriesPartialSum Real.sin g13 g13Inv N x = Real.sin x := by
  have hgInv : ContDiffAt ℝ N g13Inv 0 := by
    have heq : g13Inv = Real.arcsin := funext g13Inv_apply
    rw [heq]
    exact (Real.deriv_arcsin_aux (by norm_num) (by norm_num)).2.of_le le_top
  have hcomp : (Real.sin ∘ g13Inv) =ᶠ[𝓝 0] fun y : ℝ ↦ (Polynomial.X : ℝ[X]).eval y := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with y hy
    simp [Real.sin_arcsin hy.1.le hy.2.le]
  have hdeg : (Polynomial.X : ℝ[X]).natDegree ≤ N := by simpa using hN
  simpa [g13_apply] using gSeriesPartialSum_eq_eval_of_comp_eventuallyEq_poly g13 hdeg
    (Real.contDiff_sin.contDiffAt.of_le le_top) hgInv (by simp) hcomp x

/-- Exactness of `A₁` for `ln(x + 1)` for all `N ≥ 1` and all `x : ℝ` (in particular all `x > -1`;
Footnote 3 & Applications, `gPowers.tex:325, 398-401`). -/
theorem exact_A1_log {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    gSeriesPartialSum (fun t : ℝ ↦ Real.log (t + 1)) g1 g1Inv N x = Real.log (x + 1) := by
  have hf : ContDiffAt ℝ N (fun t : ℝ ↦ Real.log (t + 1)) 0 :=
    (Real.contDiffAt_log.mpr (by norm_num : (0 : ℝ) + 1 ≠ 0)).comp 0
      (contDiffAt_id.add contDiffAt_const)
  have hgInv : ContDiffAt ℝ N g1Inv 0 := by
    have heq : g1Inv = fun y : ℝ ↦ Real.exp y - 1 := funext g1Inv_apply
    rw [heq]
    exact (Real.contDiff_exp.contDiffAt.of_le le_top).sub contDiffAt_const
  have hcomp : ((fun t : ℝ ↦ Real.log (t + 1)) ∘ g1Inv) =ᶠ[𝓝 0]
      fun y : ℝ ↦ (Polynomial.X : ℝ[X]).eval y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simp [Real.log_exp]
  have hdeg : (Polynomial.X : ℝ[X]).natDegree ≤ N := by simpa using hN
  simpa [g1_apply] using gSeriesPartialSum_eq_eval_of_comp_eventuallyEq_poly g1 hdeg hf hgInv
    (by simp) hcomp x

/-- Divergence of the ordinary Taylor series of `ln(x + 1)` at `0` for every `|x| > 1`
(contrasting with the global exactness of `A₁` on `(-1, ∞)`, `gPowers.tex:398-401`). -/
theorem log_taylor_diverges_beyond_one {x : ℝ} (hx : 1 < |x|) :
    ¬ Summable (fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t : ℝ ↦ Real.log (t + 1)) 0) * x ^ n) := by
  intro hsumm
  have hcoeff : ∀ n : ℕ,
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t : ℝ ↦ Real.log (t + 1)) 0 = cLog n := by
    intro n
    rw [log_add_one_eventuallyEq_ofScalarsSum.iteratedDeriv_eq,
      FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero cLog radius_cLog_pos n,
      inv_mul_cancel_left₀ (by positivity)]
  simp_rw [hcoeff] at hsumm
  have hzero : Filter.Tendsto (fun n : ℕ ↦ ‖cLog n * x ^ n‖) Filter.atTop (𝓝 0) := by
    simpa using hsumm.tendsto_atTop_zero.norm
  set δ : ℝ := |x| - 1
  have hδ : 0 < δ := sub_pos.mpr hx
  have hev := hzero.eventually (Iio_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hlt : ‖cLog n * x ^ n‖ < δ := hN n (le_max_left N 1)
  have hnorm : ‖cLog n * x ^ n‖ = |x| ^ n / (n : ℝ) := by
    simp only [cLog, show n ≠ 0 by omega, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_div]
    ring
  have hbern : 1 + (n : ℝ) * δ ≤ |x| ^ n := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) n
    simpa [δ] using h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hge : δ ≤ |x| ^ n / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  linarith

/-- Exactness of `A₅` (`α = 2`) for `x²` for all `N ≥ 4` and all `x > -1` (Footnote 3,
`gPowers.tex:324`). -/
theorem exact_A5_sq {N : ℕ} (hN : 4 ≤ N) {x : ℝ} (hx : -1 < x) :
    gSeriesPartialSum (fun t : ℝ ↦ t ^ 2) (g5 2) (g5Inv 2) N x = x ^ 2 := by
  let Q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X
  let P : Polynomial ℝ := Q ^ 2
  have hdeg : P.natDegree ≤ N := by
    have hinner : Q.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_le_of_degree_le (Polynomial.degree_C_mul_X_le 2)).trans
        (by norm_num)
    calc P.natDegree
        ≤ 2 * Q.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 hinner
      _ ≤ N := hN
  have hsq : ContDiffAt ℝ N (fun t : ℝ ↦ t ^ 2) 0 := contDiffAt_id.pow 2
  have hgInv_eq : g5Inv 2 = fun y : ℝ ↦ y ^ 2 + 2 * y := by
    ext y
    rw [g5Inv_apply, Real.rpow_two]
    ring
  have hgInv : ContDiffAt ℝ N (g5Inv 2) 0 := by
    rw [hgInv_eq]
    exact (contDiffAt_id.pow 2).add (contDiffAt_const.mul contDiffAt_id)
  have hcomp : ((fun t : ℝ ↦ t ^ 2) ∘ g5Inv 2) =ᶠ[𝓝 0] fun y : ℝ ↦ P.eval y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simp [P, Q, hgInv_eq]
  rw [gSeriesPartialSum_eq_eval_of_comp_eventuallyEq_poly (g5 2) hdeg hsq hgInv (by simp) hcomp x]
  have hval : P.eval (g5 2 x) = (g5Inv 2 (g5 2 x)) ^ 2 := by rw [hgInv_eq]; simp [P, Q]
  rw [hval, g5Inv_apply, g5_apply]
  have hpos : 0 ≤ x + 1 := by linarith
  have hrpow : ((x + 1) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x + 1 := by
    rw [← Real.rpow_mul hpos]
    norm_num
  have hsimp : 1 + ((x + 1) ^ (1 / 2 : ℝ) - 1) = (x + 1) ^ (1 / 2 : ℝ) := by ring
  rw [hsimp, hrpow]
  ring

/-- Exactness of `A₆` for `x²` for all `w : ℝ`, `N ≥ 4`, and `-(w ^ 2) / 2 ≤ x` (Footnote 3,
`gPowers.tex:324`). -/
theorem exact_A6_sq (w : ℝ) {N : ℕ} (hN : 4 ≤ N) {x : ℝ}
    (hx : -(w ^ 2) / 2 ≤ x) :
    gSeriesPartialSum (fun t : ℝ ↦ t ^ 2) (g6 w) (g6Inv w) N x = x ^ 2 := by
  let Q : Polynomial ℝ :=
    Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.C w * Polynomial.X
  let P : Polynomial ℝ := Q ^ 2
  have hdeg : P.natDegree ≤ N := by
    have hinner : Q.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_le_of_degree_le (Polynomial.degree_C_mul_X_le w)).trans
          (by norm_num)
    calc P.natDegree
        ≤ 2 * Q.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 hinner
      _ ≤ N := hN
  have hsq : ContDiffAt ℝ N (fun t : ℝ ↦ t ^ 2) 0 := contDiffAt_id.pow 2
  have hgInv_eq : g6Inv w = fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 + w * y := funext (g6Inv_apply w)
  have hgInv : ContDiffAt ℝ N (g6Inv w) 0 := by
    rw [hgInv_eq]
    exact (contDiffAt_const.mul (contDiffAt_id.pow 2)).add (contDiffAt_const.mul contDiffAt_id)
  have hcomp : ((fun t : ℝ ↦ t ^ 2) ∘ g6Inv w) =ᶠ[𝓝 0] fun y : ℝ ↦ P.eval y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    simp [P, Q, hgInv_eq]
  rw [gSeriesPartialSum_eq_eval_of_comp_eventuallyEq_poly (g6 w) hdeg hsq hgInv (by simp) hcomp x]
  have hnonneg : 0 ≤ 2 * x + w ^ 2 := by linarith
  have hinv : (1 / 2 : ℝ) * (g6 w x) ^ 2 + w * g6 w x = x := by
    rw [g6_apply]
    have hsq' : (Real.sqrt (2 * x + w ^ 2)) ^ 2 = 2 * x + w ^ 2 := Real.sq_sqrt hnonneg
    nlinarith [hsq']
  simpa [P, Q] using congrArg (fun t : ℝ ↦ t ^ 2) hinv

/-- Exactness of the Taylor polynomial (`g = id`) for `x²` for all `N ≥ 2` and all `x : ℝ`
(Footnote 3, `gPowers.tex:324`). -/
theorem exact_TP_sq {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    gSeriesPartialSum (fun t : ℝ ↦ t ^ 2) id id N x = x ^ 2 := by
  have hdeg : ((Polynomial.X : ℝ[X]) ^ 2).natDegree ≤ N := by simpa using hN
  have hsq : ContDiffAt ℝ N (fun t : ℝ ↦ t ^ 2) 0 := contDiffAt_id.pow 2
  have hcomp : ((fun t : ℝ ↦ t ^ 2) ∘ id) =ᶠ[𝓝 0] fun y : ℝ ↦ ((Polynomial.X : ℝ[X]) ^ 2).eval y :=
    Filter.Eventually.of_forall fun y ↦ by simp
  simpa using gSeriesPartialSum_eq_eval_of_comp_eventuallyEq_poly id hdeg hsq
    contDiffAt_id rfl hcomp x

/-! ### 3. Polynomial & Fractional-Polynomial Remarks (`gPowers.tex:367-391`) -/

/-- For `α = 1 / k` (`k : ℕ`), the `A₅` partial sum is a pure polynomial on `(-1, ∞)`
(`gPowers.tex:369-371`). -/
theorem exists_poly_eq_A5_inv_nat (k : ℕ) (f : ℝ → ℝ) (N : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, -1 < x →
      gSeriesPartialSum f (g5 (1 / (k : ℝ))) (g5Inv (1 / (k : ℝ))) N x = P.eval x := by
  let Q : Polynomial ℝ := (Polynomial.X + 1) ^ k - 1
  let P : Polynomial ℝ :=
    ∑ n ∈ Finset.range (N + 1), Polynomial.C (bellCoeff f (g5Inv (1 / (k : ℝ))) n) * Q ^ n
  refine ⟨P, fun x _ ↦ ?_⟩
  rw [gSeriesPartialSum_eq_sum_bellCoeff]
  have hQ : Q.eval x = g5 (1 / (k : ℝ)) x := by
    simp [Q, g5_apply, Real.rpow_natCast]
  have hP : P.eval x = ∑ n ∈ Finset.range (N + 1),
      bellCoeff f (g5Inv (1 / (k : ℝ))) n * (Q.eval x) ^ n := by
    change Polynomial.evalRingHom x P = _
    simp [P, map_sum]
  rw [hP, hQ]

/-- For all `α, β : ℝ`, the `A₇` partial sum is a pure polynomial on `ℝ`
(`gPowers.tex:369-371`). -/
theorem exists_poly_eq_A7 (α β : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ,
      gSeriesPartialSum f (g7 α β) (g7Inv α β) N x = P.eval x := by
  let Q : Polynomial ℝ :=
    Polynomial.C (β⁻¹) * (Polynomial.X ^ 2 + Polynomial.C (2 * Real.sqrt α) * Polynomial.X)
  let P : Polynomial ℝ :=
    ∑ n ∈ Finset.range (N + 1), Polynomial.C (bellCoeff f (g7Inv α β) n) * Q ^ n
  refine ⟨P, fun x ↦ ?_⟩
  rw [gSeriesPartialSum_eq_sum_bellCoeff]
  have hQ : Q.eval x = g7 α β x := by
    simp [Q, g7_apply, div_eq_inv_mul]
  have hP : P.eval x = ∑ n ∈ Finset.range (N + 1),
      bellCoeff f (g7Inv α β) n * (Q.eval x) ^ n := by
    change Polynomial.evalRingHom x P = _
    simp [P, map_sum]
  rw [hP, hQ]

/-- Any polynomial matching derivatives of `f` up to order `N` at `0` agrees with the Taylor
polynomial of `f` in every coefficient of degree `n ≤ N` (`gPowers.tex:373-376`). -/
theorem poly_coeff_eq_taylor_of_matchesDerivsUpTo {N : ℕ} {P : Polynomial ℝ} {f : ℝ → ℝ}
    (hmatch : MatchesDerivsUpTo N f (fun x : ℝ ↦ P.eval x) 0) {n : ℕ} (hn : n ≤ N) :
    P.coeff n = ((n.factorial : ℝ)⁻¹) * iteratedDeriv n f 0 := by
  rw [matchesDerivsUpTo_iff] at hmatch
  rw [hmatch n hn, Polynomial.iteratedDeriv_eval_zero, inv_mul_cancel_left₀ (by positivity)]

/-- Concrete witness that the polynomial approximation `A₅` (`α = 1 / 2`) with `N = 1` term is
not exact on the degree-1 polynomial `id` (`gPowers.tex:371-378`). -/
theorem A5_not_exact_on_linear :
    gSeriesPartialSum id (g5 (1 / 2)) (g5Inv (1 / 2)) 1 1 = 3 / 2 ∧
      gSeriesPartialSum id (g5 (1 / 2)) (g5Inv (1 / 2)) 1 1 ≠ id 1 := by
  have hderiv : deriv (g5Inv (1 / 2)) 0 = 1 / 2 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hrpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 + 0) ^ ((1 / 2 : ℝ) - 1) * 1) 0 :=
      (Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).comp 0 h1
    have hsub : HasDerivAt (g5Inv (1 / 2)) ((1 / 2 : ℝ) * (1 + 0) ^ ((1 / 2 : ℝ) - 1) * 1) 0 := by
      have heq : g5Inv (1 / 2) = fun x : ℝ ↦ (1 + x) ^ (1 / 2 : ℝ) - 1 :=
        funext (g5Inv_apply (1 / 2))
      rw [heq]
      exact hrpow.sub_const 1
    rw [hsub.deriv]
    norm_num
  have hval : gSeriesPartialSum id (g5 (1 / 2)) (g5Inv (1 / 2)) 1 1 = 3 / 2 := by
    rw [gSeriesPartialSum_def]
    simp only [id_eq, Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one, Nat.cast_one,
      inv_one, one_mul, iteratedDeriv_one, Combinatorics.incompleteBellPoly_self, pow_one, zero_add]
    have hid : deriv (id : ℝ → ℝ) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
    rw [hid, one_mul, hderiv, g5_apply]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Concrete witness that the polynomial approximation `A₇` (`α = 1, β = 1`) with `N = 1` term is
not exact on the degree-1 polynomial `id` (`gPowers.tex:371-378`). -/
theorem A7_not_exact_on_linear :
    gSeriesPartialSum id (g7 1 1) (g7Inv 1 1) 1 1 = 3 / 2 ∧
      gSeriesPartialSum id (g7 1 1) (g7Inv 1 1) 1 1 ≠ id 1 := by
  have hderiv : deriv (g7Inv 1 1) 0 = 1 / 2 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + 1 * x) 1 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (1 : ℝ)).const_add (1 : ℝ)
      simpa using h
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 1 * x))
        (1 / (2 * Real.sqrt (1 + 1 * 0)) * 1) 0 :=
      (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) + 1 * 0 ≠ 0)).comp 0 h1
    have hsub : HasDerivAt (g7Inv 1 1) (1 / (2 * Real.sqrt (1 + 1 * 0)) * 1) 0 := by
      have heq : g7Inv 1 1 = fun x : ℝ ↦ Real.sqrt (1 + 1 * x) - Real.sqrt 1 :=
        funext (g7Inv_apply 1 1)
      rw [heq]
      exact hsqrt.sub_const (Real.sqrt 1)
    rw [hsub.deriv]
    norm_num
  have hval : gSeriesPartialSum id (g7 1 1) (g7Inv 1 1) 1 1 = 3 / 2 := by
    rw [gSeriesPartialSum_def]
    simp only [id_eq, Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one, Nat.cast_one,
      inv_one, one_mul, iteratedDeriv_one, Combinatorics.incompleteBellPoly_self, pow_one, zero_add]
    have hid : deriv (id : ℝ → ℝ) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
    rw [hid, one_mul, hderiv, g7_apply]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Shifted expansion `A₅` (`x ↦ x - 1`) produces a fractional-order polynomial in `x^(1 / α)`
(`eq:partDegPoly`, `gPowers.tex:380-390`). -/
theorem shifted_A5_eq_fractionalPoly (α : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, 0 < x →
      gSeriesPartialSum (fun t : ℝ ↦ f (t + 1)) (g5 α) (g5Inv α) N (x - 1) =
        ∑ n ∈ Finset.range (N + 1), c n * (x ^ (1 / α)) ^ n := by
  obtain ⟨c, hc⟩ := exists_coeff_sum_pow_of_linear_eval
    (fun n ↦ bellCoeff (fun t : ℝ ↦ f (t + 1)) (g5Inv α) n) N 1 (-1)
  refine ⟨c, fun x _ ↦ ?_⟩
  rw [gSeriesPartialSum_eq_sum_bellCoeff]
  have hg : g5 α (x - 1) = 1 * x ^ (1 / α) + (-1) := by
    rw [g5_apply, show (x - 1) + 1 = x by ring]
    ring
  rw [hg]
  exact hc (x ^ (1 / α))

/-- Shifted expansion `A₆` (`x ↦ x - w² / 2`) produces a fractional-order polynomial in `x^(1 / 2)`
(`eq:partDegPoly`, `gPowers.tex:380-390`). -/
theorem shifted_A6_eq_fractionalPoly (w : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, 0 ≤ x →
      gSeriesPartialSum (fun t : ℝ ↦ f (t + w ^ 2 / 2)) (g6 w) (g6Inv w) N (x - w ^ 2 / 2) =
        ∑ n ∈ Finset.range (N + 1), c n * (x ^ (1 / 2 : ℝ)) ^ n := by
  obtain ⟨c, hc⟩ := exists_coeff_sum_pow_of_linear_eval
    (fun n ↦ bellCoeff (fun t : ℝ ↦ f (t + w ^ 2 / 2)) (g6Inv w) n) N (Real.sqrt 2) (-w)
  refine ⟨c, fun x _ ↦ ?_⟩
  rw [gSeriesPartialSum_eq_sum_bellCoeff]
  have hg : g6 w (x - w ^ 2 / 2) = Real.sqrt 2 * x ^ (1 / 2 : ℝ) + (-w) := by
    rw [g6_apply, show 2 * (x - w ^ 2 / 2) + w ^ 2 = 2 * x by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow x]
    ring
  rw [hg]
  exact hc (x ^ (1 / 2 : ℝ))

end

end Papers.arxiv_2211_13256
