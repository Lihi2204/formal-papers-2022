module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Ahmed Roman, Ilya
   Nemenman, "Low probability states, data statistics, and entropy estimation", arXiv:2207.00962
   (v1), https://arxiv.org/abs/2207.00962, DOI: https://doi.org/10.1103/PhysRevE.108.014101.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00962.OccupancyStats
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Pitman–Yor Posterior Entropy Approximation and Affine Decomposition

This module formalizes the coincidence-based expansion of the Maximum Likelihood entropy
estimator $S_0$, the exact and approximate Pitman–Yor posterior mean entropy
$\langle S \mid \mathbf{n}, \alpha, d \rangle$ and
$\langle S \mid \mathcal{K}, \alpha, d \rangle_a$, the non-asymptotic small-$d$ remainder bound,
and the affine decomposition $\hat{S} = \delta S + b S_0$ over posterior hyperparameter mixtures
from Hernández, Roman, and Nemenman (`arXiv:2207.00962v1`, `PRE.tex`).

## Main declarations

- `Papers.«arxiv-2207.00962».abs_mul_log_sub_digamma_le`: quantitative bound
  $|m \log m - (m - 1) \log(m - 1) - 1 - \psi(m)| \le 3 / (2 m^2)$ for $m \ge 3$.
- `Papers.«arxiv-2207.00962».inv_le_polygamma_one_le_inv_sub_one`: trigamma enclosure
  $1/m \le \psi^{(1)}(m) \le 1/(m - 1)$ and remainder bound $1/(m - 1) - \psi^{(1)}(m) \le 3/(2m^2)$
  for $m \ge 2$.
- `Papers.«arxiv-2207.00962».abs_digamma_sub_taylor_le`: first-order Taylor remainder bound
  $|\psi(m - d) - (\psi(m) - d\,\psi^{(1)}(m))| \le 9 d^2 / (4 m^2)$ for $m \ge 3$ and
  $0 \le d \le 1$.
- `Papers.«arxiv-2207.00962».mleEntropy_sub_log_mul_eq_sum`: coincidence expansion of
  $N(S_0 - \log N)$.
- `Papers.«arxiv-2207.00962».mleEntropy_digamma_approx_bound`: digamma approximation of
  $N(S_0 - \log N)$ with error $(3/2) \sum_{m=3}^{m_f} K_m / m^2$.
- `Papers.«arxiv-2207.00962».pypPosteriorMeanEntropy`: exact Pitman–Yor posterior mean entropy
  $\langle S \mid \mathbf{n}, \alpha, d \rangle$.
- `Papers.«arxiv-2207.00962».approxPypPosteriorMeanEntropy`: coincidence-based approximate
  Pitman–Yor posterior mean entropy $\langle S \mid \mathcal{K}, \alpha, d \rangle_a$.
- `Papers.«arxiv-2207.00962».pypPosteriorMeanEntropy_exact_coincidence`: exact coincidence identity
  for $(\alpha + N)[\langle S \mid \mathbf{n}, \alpha, d \rangle - \psi(N + \alpha + 1)]$.
- `Papers.«arxiv-2207.00962».pypPosteriorMeanEntropy_approx_bound`: non-asymptotic small-$d$ error
  bound between exact and approximate Pitman–Yor posterior mean entropy.
- `Papers.«arxiv-2207.00962».pypLinearSlope`, `Papers.«arxiv-2207.00962».pypLinearOffset`,
  `Papers.«arxiv-2207.00962».approxPypPosteriorMeanEntropy_eq_affine`,
  `Papers.«arxiv-2207.00962».integral_approxPypPosteriorMeanEntropy_eq_affine`: affine
  decomposition $\hat{S} = \delta S + b S_0$ with $0 < b \le 1$ and $\alpha \to 0$ limit $b = 1$.

## Source correspondence

- `PRE.tex`, Section 2.3 (Eq. (13)): Pitman–Yor posterior mean entropy.
- `PRE.tex`, Section 3 (Eq. (22)): approximate Pitman–Yor posterior mean entropy
  $\langle S \mid \mathcal{K}, \alpha, d \rangle_a$ and $\alpha \to 0$ limit
  $\hat{S}_{\mathrm{long}}$.
- `PRE.tex`, Section 4 (Eq. (25), lines 314–336): affine decomposition
  $\hat{S} = \delta S + b S_0$ and weight bound $b = \langle N / (\alpha + N) \rangle \le 1$.
- `PRE.tex`, Appendix A.2 (Eqs. (34)–(36)): coincidence expansion of $N(S_0 - \log N)$ via
  $m \log m - (m - 1) \log(m - 1) = 1 + \psi(m) + O(m^{-2})$.
- `PRE.tex`, Appendix A.3 (Eqs. (37)–(41)): exact coincidence reduction and Taylor expansion of
  $\sum_{m=3}^{m_f} K_m \psi(m - d)$.
-/

public section

namespace Papers.arxiv_2207_00962

open scoped BigOperators ContDiff Topology

section SpecialFunctionBounds

private lemma log_one_add_le_sub_div {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / (2 * (1 + t)) - Real.log (1 + t)
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      linarith [ht.1]
    · refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
      simp only [Set.mem_Icc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2t1 : 2 * (1 + t) ≠ 0 := by linarith [ht.1]
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s)) (2 * (0 + 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul 2
    have hd2 := (hasDerivAt_pow 2 t).div hden h2t1
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((0 + 1) / (1 + t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht1
    refine (((hasDerivAt_id t).sub hd2).sub hd3).congr_deriv ?_
    change (1 - (↑2 * t ^ (2 - 1) * (2 * (1 + t)) - t ^ 2 * (2 * (0 + 1))) / (2 * (1 + t)) ^ 2) -
      (0 + 1) / (1 + t) = t ^ 2 / (2 * (1 + t) ^ 2)
    push_cast
    field_simp [ht1, h2t1]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have : 0 < t := ht.1
      positivity
  have h0u := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0u
  dsimp only [g] at h0u
  linarith

private lemma sub_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / (3 * (1 + u)) ≤ Real.log (1 + u) := by
  let q : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / (3 * (1 + t)))
  have hcont : ContinuousOn q (Set.Icc 0 u) := by
    refine ContinuousOn.sub ?_
      (ContinuousOn.add (ContinuousOn.sub continuousOn_id (by fun_prop)) ?_)
    · refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
      simp only [Set.mem_Icc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      linarith [ht.1]
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt q (t ^ 3 / (3 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h3t1 : 3 * (1 + t) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((0 + 1) / (1 + t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log ht1
    have hd2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 + s)) (3 * (0 + 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul 3
    have hd3 := (hasDerivAt_pow 3 t).div hden h3t1
    refine (hd1.sub (((hasDerivAt_id t).sub hd2).add hd3)).congr_deriv ?_
    change (0 + 1) / (1 + t) - (1 - ↑2 * t ^ (2 - 1) / 2 +
      (↑3 * t ^ (3 - 1) * (3 * (1 + t)) - t ^ 3 * (3 * (0 + 1))) / (3 * (1 + t)) ^ 2) =
      t ^ 3 / (3 * (1 + t) ^ 2)
    push_cast
    field_simp [ht1, h3t1]
    ring
  have hmono : MonotoneOn q (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have : 0 < t := ht.1
      positivity
  have h0u := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hq0 : q 0 = 0 := by simp [q]
  rw [hq0] at h0u
  dsimp only [q] at h0u
  linarith

private lemma digamma_le_log_sub_half_inv {x : ℝ} (hx : 0 < x) :
    Real.digamma x ≤ Real.log x - 1 / (2 * x) := by
  let f : ℝ → ℝ := fun y ↦ Real.digamma y - Real.log y + 1 / (2 * y)
  have hstep : ∀ y : ℝ, 0 < y → f y ≤ f (y + 1) := by
    intro y hy
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have hy1 : 0 < y + 1 := by linarith
    have hy1_ne : y + 1 ≠ 0 := ne_of_gt hy1
    have hreg : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m h ↦ by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hdig := Real.digamma_apply_add_one hreg
    have hlog : Real.log (y + 1) - Real.log y = Real.log (1 + 1 / y) := by
      rw [← Real.log_div hy1_ne hy_ne]
      congr 1
      field_simp [hy_ne]
    have hlog_ub := log_one_add_le_sub_div (by positivity : 0 ≤ 1 / y)
    have hrat : 1 / y - (1 / y) ^ 2 / (2 * (1 + 1 / y)) =
        1 / y - (1 / (2 * y) - 1 / (2 * (y + 1))) := by
      field_simp [hy_ne, hy1_ne]
      ring
    dsimp only [f]
    linarith
  have hiter : ∀ k : ℕ, f x ≤ f (x + (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hadd : x + ((k + 1 : ℕ) : ℝ) = x + (k : ℝ) + 1 := by push_cast; ring
      rw [hadd]
      exact ih.trans (hstep _ hxk)
  have htend : Filter.Tendsto (fun k : ℕ ↦ f (x + (k : ℝ))) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxk : 0 < x + (k : ℝ) := by linarith
    have habs1 := Real.abs_digamma_sub_log_le hxk
    have hpos_half : 0 < 1 / (2 * (x + (k : ℝ))) := by positivity
    have habs2 : |f (x + (k : ℝ))| ≤ 1 / (x + (k : ℝ)) + 1 / (2 * (x + (k : ℝ))) := by
      dsimp only [f]
      have htri := abs_add_le
        (Real.digamma (x + (k : ℝ)) - Real.log (x + (k : ℝ)))
        (1 / (2 * (x + (k : ℝ))))
      rw [abs_of_pos hpos_half] at htri
      linarith
    have hbound : 1 / (x + (k : ℝ)) + 1 / (2 * (x + (k : ℝ))) ≤ (2 : ℝ) / (k : ℝ) := by
      have h1 : 1 / (x + (k : ℝ)) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos (by linarith)
      have h2 : 1 / (2 * (x + (k : ℝ))) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hk_pos (by linarith)
      linarith [show (2 : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) by ring]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact habs2.trans hbound
  have hle0 : f x ≤ 0 := ge_of_tendsto' htend hiter
  dsimp only [f] at hle0
  linarith

private lemma log_sub_half_inv_sub_sixth_sq_le_digamma {x : ℝ} (hx : 0 < x) :
    Real.log x - 1 / (2 * x) - 1 / (6 * x ^ 2) ≤ Real.digamma x := by
  let h : ℝ → ℝ := fun y ↦ Real.digamma y - Real.log y + 1 / (2 * y) + 1 / (6 * y ^ 2)
  have hstep : ∀ y : ℝ, 0 < y → h (y + 1) ≤ h y := by
    intro y hy
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have hy1 : 0 < y + 1 := by linarith
    have hy1_ne : y + 1 ≠ 0 := ne_of_gt hy1
    have hreg : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m eq ↦ by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hdig := Real.digamma_apply_add_one hreg
    have hlog : Real.log (y + 1) - Real.log y = Real.log (1 + 1 / y) := by
      rw [← Real.log_div hy1_ne hy_ne]
      congr 1
      field_simp [hy_ne]
    have hlog_lb := sub_add_le_log_one_add (by positivity : 0 ≤ 1 / y)
    have hdiff :
        (1 / (2 * y) + 1 / (6 * y ^ 2)) - (1 / (2 * (y + 1)) + 1 / (6 * (y + 1) ^ 2)) -
          (1 / y - (1 / y - (1 / y) ^ 2 / 2 + (1 / y) ^ 3 / (3 * (1 + 1 / y)))) =
        y / (6 * y ^ 2 * (y + 1) ^ 2) := by
      field_simp [hy_ne, hy1_ne]
      ring
    have hnonneg : 0 ≤ y / (6 * y ^ 2 * (y + 1) ^ 2) := by positivity
    dsimp only [h]
    linarith
  have hiter : ∀ k : ℕ, h (x + (k : ℝ)) ≤ h x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hadd : x + ((k + 1 : ℕ) : ℝ) = x + (k : ℝ) + 1 := by push_cast; ring
      rw [hadd]
      exact (hstep _ hxk).trans ih
  have htend : Filter.Tendsto (fun k : ℕ ↦ h (x + (k : ℝ))) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Filter.Tendsto (fun k : ℕ ↦ (3 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxk : 0 < x + (k : ℝ) := by linarith
    have habs1 := Real.abs_digamma_sub_log_le hxk
    have hpos_half : 0 < 1 / (2 * (x + (k : ℝ))) := by positivity
    have hpos_sixth : 0 < 1 / (6 * (x + (k : ℝ)) ^ 2) := by positivity
    have habs2 :
        |h (x + (k : ℝ))| ≤
          1 / (x + (k : ℝ)) + 1 / (2 * (x + (k : ℝ))) + 1 / (6 * (x + (k : ℝ)) ^ 2) := by
      dsimp only [h]
      have htri1 := abs_add_le
        (Real.digamma (x + (k : ℝ)) - Real.log (x + (k : ℝ)) + 1 / (2 * (x + (k : ℝ))))
        (1 / (6 * (x + (k : ℝ)) ^ 2))
      have htri2 := abs_add_le
        (Real.digamma (x + (k : ℝ)) - Real.log (x + (k : ℝ)))
        (1 / (2 * (x + (k : ℝ))))
      rw [abs_of_pos hpos_sixth] at htri1
      rw [abs_of_pos hpos_half] at htri2
      linarith
    have h1 : 1 / (x + (k : ℝ)) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos (by linarith)
    have h2 : 1 / (2 * (x + (k : ℝ))) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    have h3 : 1 / (6 * (x + (k : ℝ)) ^ 2) ≤ 1 / (k : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      refine one_div_le_one_div_of_le hk_pos ?_
      nlinarith
    have h3sum : (3 : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) + 1 / (k : ℝ) := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    linarith
  have hge0 : 0 ≤ h x := le_of_tendsto' htend hiter
  dsimp only [h] at hge0
  linarith

private lemma mul_log_sub_bounds {x : ℝ} (hx : 3 ≤ x) :
    Real.log x - 1 / (2 * (x - 1)) ≤ x * Real.log x - (x - 1) * Real.log (x - 1) - 1 ∧
      x * Real.log x - (x - 1) * Real.log (x - 1) - 1 ≤ Real.log x - 1 / (2 * x) := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hx1_ne : x - 1 ≠ 0 := ne_of_gt hx1_pos
  have hid : x * Real.log x - (x - 1) * Real.log (x - 1) - 1 =
      Real.log x + (x - 1) * Real.log (1 + 1 / (x - 1)) - 1 := by
    have hdiv : 1 + 1 / (x - 1) = x / (x - 1) := by
      field_simp [hx1_ne]
      ring
    rw [hdiv, Real.log_div hx_ne hx1_ne]
    ring
  have hu_nn : 0 ≤ 1 / (x - 1) := by positivity
  have hlb := sub_add_le_log_one_add hu_nn
  have hub := log_one_add_le_sub_div hu_nn
  have hcub : 0 ≤ (1 / (x - 1)) ^ 3 / (3 * (1 + 1 / (x - 1))) := by positivity
  have hlb' : 1 / (x - 1) - (1 / (x - 1)) ^ 2 / 2 ≤ Real.log (1 + 1 / (x - 1)) := by linarith
  have hmul_lb := mul_le_mul_of_nonneg_left hlb' (le_of_lt hx1_pos)
  have hmul_ub := mul_le_mul_of_nonneg_left hub (le_of_lt hx1_pos)
  have hrat1 : (x - 1) * (1 / (x - 1) - (1 / (x - 1)) ^ 2 / 2) = 1 - 1 / (2 * (x - 1)) := by
    field_simp [hx1_ne]
  have hrat2 : (x - 1) * (1 / (x - 1) - (1 / (x - 1)) ^ 2 / (2 * (1 + 1 / (x - 1)))) =
      1 - 1 / (2 * x) := by
    field_simp [hx1_ne, hx_ne]
    ring
  rw [hid]
  constructor <;> linarith

/-- Quantitative asymptotic comparison between the finite difference
$m \log m - (m - 1) \log(m - 1) - 1$ and the digamma function $\psi(m)$ for $m \ge 3$. -/
theorem abs_mul_log_sub_digamma_le {m : ℕ} (hm : 3 ≤ m) :
    |((m : ℝ) * Real.log m - ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1) - 1) - Real.digamma m| ≤
      3 / (2 * (m : ℝ) ^ 2) := by
  set x : ℝ := (m : ℝ)
  have hx : 3 ≤ x := Nat.cast_le.mpr hm
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  obtain ⟨hA_lb, hA_ub⟩ := mul_log_sub_bounds hx
  have hpsi_ub := digamma_le_log_sub_half_inv hx_pos
  have hpsi_lb := log_sub_half_inv_sub_sixth_sq_le_digamma hx_pos
  have hdiff1 : 1 / (2 * (x - 1)) - 1 / (2 * x) ≤ 3 / (2 * x ^ 2) := by
    rw [sub_le_iff_le_add]
    have hmul : 2 * x ^ 2 * (x - 1) > 0 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hmul]
    have h1 : 2 * x ^ 2 * (x - 1) * (1 / (2 * (x - 1))) = x ^ 2 := by
      field_simp [ne_of_gt hx1_pos]
    have h2 : 2 * x ^ 2 * (x - 1) * (3 / (2 * x ^ 2) + 1 / (2 * x)) =
        3 * (x - 1) + x * (x - 1) := by
      field_simp [ne_of_gt hx_pos]
    rw [h1, h2]
    nlinarith
  have hdiff2 : 1 / (6 * x ^ 2) ≤ 3 / (2 * x ^ 2) := by
    refine div_le_div₀ (by positivity) (by norm_num) (by positivity) ?_
    nlinarith
  rw [abs_le]
  constructor <;> linarith

private lemma hasSum_inv_sub_inv_succ {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ 1 / (a + (k : ℝ)) - 1 / (a + (k : ℝ) + 1)) (1 / a) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) (1 / a) |>.mpr ?_
  · have hak : 0 < a + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hak (by linarith))
  · have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / (a + (k : ℝ)) - 1 / (a + (k : ℝ) + 1)) =
          1 / a - 1 / (a + (N : ℝ)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        ring
    simp_rw [hsum]
    have hzero : Filter.Tendsto (fun N : ℕ ↦ 1 / (a + (N : ℝ))) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hzero

/-- Trigamma enclosure $1/m \le \psi^{(1)}(m) \le 1/(m - 1)$ and remainder bound
$0 \le 1/(m - 1) - \psi^{(1)}(m) \le 3 / (2 m^2)$ for $m \ge 2$. -/
theorem inv_le_polygamma_one_le_inv_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (1 / (m : ℝ) ≤ Real.polygamma 1 m ∧ Real.polygamma 1 m ≤ 1 / ((m : ℝ) - 1)) ∧
      (0 ≤ 1 / ((m : ℝ) - 1) - Real.polygamma 1 m ∧
        1 / ((m : ℝ) - 1) - Real.polygamma 1 m ≤ 3 / (2 * (m : ℝ) ^ 2)) := by
  set x : ℝ := (m : ℝ)
  have hx2 : 2 ≤ x := Nat.cast_le.mpr hm
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hpoly : HasSum (fun k : ℕ ↦ 1 / (x + (k : ℝ)) ^ 2) (Real.polygamma 1 x) := by
    refine (Real.hasSum_polygamma_of_pos (le_refl 1) hx_pos).congr_fun fun k ↦ ?_
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_two]
    ring
  have hlow_sum := hasSum_inv_sub_inv_succ hx_pos
  have hup_sum := hasSum_inv_sub_inv_succ hx1_pos
  have hlow : 1 / x ≤ Real.polygamma 1 x := by
    refine hasSum_le (fun k ↦ ?_) hlow_sum hpoly
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk1 : 0 < x + (k : ℝ) + 1 := by linarith
    rw [div_sub_div _ _ (ne_of_gt hxk) (ne_of_gt hxk1)]
    have hnum : 1 * (x + (k : ℝ) + 1) - (x + (k : ℝ)) * 1 = 1 := by ring
    rw [hnum]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hup : Real.polygamma 1 x ≤ 1 / (x - 1) := by
    refine hasSum_le (fun k ↦ ?_) hpoly hup_sum
    have hxk : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk1 : 0 < x - 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk1' : 0 < x - 1 + (k : ℝ) + 1 := by linarith
    rw [div_sub_div _ _ (ne_of_gt hxk1) (ne_of_gt hxk1')]
    have hnum : 1 * (x - 1 + (k : ℝ) + 1) - (x - 1 + (k : ℝ)) * 1 = 1 := by ring
    rw [hnum]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hrem_ub : 1 / (x - 1) - Real.polygamma 1 x ≤ 3 / (2 * x ^ 2) := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · have h2 : Real.polygamma 1 (2 : ℝ) = Real.pi ^ 2 / 6 - 1 := by
        have hstep := Real.polygamma_add_one_of_pos (le_refl 1) zero_lt_one
        rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.polygamma_one_one] at hstep
        simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_pow, div_one] at hstep
        linarith
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_nn : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
      have hpi_sq : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
      dsimp only [x]
      push_cast
      rw [h2]
      norm_num at hpi_sq ⊢
      linarith
    · have hx3 : 3 ≤ x := Nat.cast_le.mpr hm3
      have hsub_le : 1 / (x - 1) - Real.polygamma 1 x ≤ 1 / (x - 1) - 1 / x := by linarith
      have hrat : 1 / (x - 1) - 1 / x ≤ 3 / (2 * x ^ 2) := by
        rw [div_sub_div _ _ (ne_of_gt hx1_pos) (ne_of_gt hx_pos)]
        have hnum : 1 * x - (x - 1) * 1 = 1 := by ring
        rw [hnum]
        have hmul : (x - 1) * x * (2 * x ^ 2) > 0 := by positivity
        rw [← mul_le_mul_iff_of_pos_left hmul]
        have hL : (x - 1) * x * (2 * x ^ 2) * (1 / ((x - 1) * x)) = 2 * x ^ 2 := by
          field_simp [ne_of_gt hx1_pos, ne_of_gt hx_pos]
        have hR : (x - 1) * x * (2 * x ^ 2) * (3 / (2 * x ^ 2)) = 3 * (x - 1) * x := by
          field_simp [ne_of_gt hx_pos]
        rw [hL, hR]
        nlinarith
      exact hsub_le.trans hrat
  exact ⟨⟨hlow, hup⟩, ⟨by linarith, hrem_ub⟩⟩

private lemma hasSum_inv_sq_sub_inv_sq_succ {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ 1 / (a + (k : ℝ)) ^ 2 - 1 / (a + (k : ℝ) + 1) ^ 2) (1 / a ^ 2) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) (1 / a ^ 2) |>.mpr ?_
  · have hak : 0 < a + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  · have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / (a + (k : ℝ)) ^ 2 - 1 / (a + (k : ℝ) + 1) ^ 2) =
          1 / a ^ 2 - 1 / (a + (N : ℝ)) ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        ring
    simp_rw [hsum]
    have hlin : Filter.Tendsto (fun N : ℕ ↦ a + (N : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hsq : Filter.Tendsto (fun N : ℕ ↦ (a + (N : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hlin
    have hzero : Filter.Tendsto (fun N : ℕ ↦ 1 / (a + (N : ℝ)) ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    simpa using tendsto_const_nhds.sub hzero

private lemma abs_polygamma_two_le {y : ℝ} (hy : 2 ≤ y) :
    |Real.polygamma 2 y| ≤ 2 / y ^ 2 := by
  have hy_pos : 0 < y := by linarith
  have hs := Real.hasSum_polygamma_of_pos (by omega : 1 ≤ 2) hy_pos
  have hs_pos : HasSum (fun k : ℕ ↦ 2 / (y + (k : ℝ)) ^ 3) (-Real.polygamma 2 y) := by
    refine hs.neg.congr_fun fun k ↦ ?_
    have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfact]
    ring
  have hs_shift : HasSum (fun k : ℕ ↦ 2 / (y + ((k + 1 : ℕ) : ℝ)) ^ 3)
      (-Real.polygamma 2 y - 2 / y ^ 3) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ 2 / (y + (k : ℝ)) ^ 3)).mpr hs_pos
    simpa using h1
  have htele := hasSum_inv_sq_sub_inv_sq_succ hy_pos
  have htail_le : -Real.polygamma 2 y - 2 / y ^ 3 ≤ 1 / y ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) hs_shift htele
    set z : ℝ := y + (k : ℝ)
    have hz : 2 ≤ z := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hz_pos : 0 < z := by linarith
    have hz1_pos : 0 < z + 1 := by linarith
    have hcast : y + ((k + 1 : ℕ) : ℝ) = z + 1 := by dsimp only [z]; push_cast; ring
    rw [hcast, div_sub_div _ _ (pow_ne_zero 2 (ne_of_gt hz_pos))
      (pow_ne_zero 2 (ne_of_gt hz1_pos))]
    have hmul : (z + 1) ^ 3 * (z ^ 2 * (z + 1) ^ 2) > 0 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hmul]
    have hL : (z + 1) ^ 3 * (z ^ 2 * (z + 1) ^ 2) * (2 / (z + 1) ^ 3) =
        2 * z ^ 2 * (z + 1) ^ 2 := by
      field_simp [ne_of_gt hz1_pos]
    have hR : (z + 1) ^ 3 * (z ^ 2 * (z + 1) ^ 2) *
        ((1 * (z + 1) ^ 2 - z ^ 2 * 1) / (z ^ 2 * (z + 1) ^ 2)) =
        (z + 1) ^ 3 * (2 * z + 1) := by
      field_simp [ne_of_gt hz_pos, ne_of_gt hz1_pos]
      ring
    rw [hL, hR]
    nlinarith [sq_nonneg z]
  have hnonpos : Real.polygamma 2 y ≤ 0 := by
    have hneg_nn : 0 ≤ -Real.polygamma 2 y := by
      have h0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
      exact hasSum_le (fun k ↦ by
        have : 0 < y + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        positivity) h0 hs_pos
    linarith
  have hcube_le_sq : 2 / y ^ 3 ≤ 1 / y ^ 2 := by
    have hmul : y ^ 3 > 0 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hmul]
    have hL : y ^ 3 * (2 / y ^ 3) = 2 := by field_simp [ne_of_gt hy_pos]
    have hR : y ^ 3 * (1 / y ^ 2) = y := by field_simp [ne_of_gt hy_pos]
    rw [hL, hR]
    exact hy
  rw [abs_of_nonpos hnonpos]
  linarith [show 2 / y ^ 2 = 1 / y ^ 2 + 1 / y ^ 2 by ring]

/-- First-order Taylor remainder bound
$|\psi(m - d) - (\psi(m) - d\,\psi^{(1)}(m))| \le 9 d^2 / (4 m^2)$ for $m \ge 3$ and
$0 \le d \le 1$. -/
theorem abs_digamma_sub_taylor_le {m : ℕ} (hm : 3 ≤ m) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |Real.digamma ((m : ℝ) - d) - (Real.digamma m - d * Real.polygamma 1 m)| ≤
      9 * d ^ 2 / (4 * (m : ℝ) ^ 2) := by
  set x : ℝ := (m : ℝ)
  have hx3 : 3 ≤ x := Nat.cast_le.mpr hm
  have hsmooth : ∀ t ∈ Set.uIcc x (x - d), ContDiffAt ℝ 2 Real.digamma t := by
    intro t ht
    rw [Set.uIcc_of_ge (by linarith)] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hc : ContDiffAt ℝ ∞ Real.digamma t := by
      simpa only [funext Real.polygamma_zero] using
        (Real.contDiffOn_polygamma_Ioi 0).contDiffAt (Ioi_mem_nhds ht_pos)
    exact hc.of_le (by simp)
  have hderiv2 : ∀ t ∈ Set.uIoo x (x - d),
      |iteratedDeriv 2 Real.digamma t| ≤ 9 / (2 * x ^ 2) := by
    intro t ht
    rw [Set.uIoo_of_ge (by linarith)] at ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    rw [← Real.polygamma_def 2 t]
    refine (abs_polygamma_two_le ht2).trans ?_
    have hx1_pos : 0 < x - 1 := by linarith
    have hx_pos : 0 < x := by linarith
    have hsq : 2 / t ^ 2 ≤ 2 / (x - 1) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hx1_pos 2) (by nlinarith [ht.1])
    refine hsq.trans ?_
    have hmul : (x - 1) ^ 2 * (2 * x ^ 2) > 0 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hmul]
    have hL : (x - 1) ^ 2 * (2 * x ^ 2) * (2 / (x - 1) ^ 2) = 4 * x ^ 2 := by
      field_simp [ne_of_gt hx1_pos]
      ring
    have hR : (x - 1) ^ 2 * (2 * x ^ 2) * (9 / (2 * x ^ 2)) = 9 * (x - 1) ^ 2 := by
      field_simp [ne_of_gt hx_pos]
    rw [hL, hR]
    nlinarith
  have htaylor := TauCeti.abs_sub_taylorWithinEval_le hsmooth hderiv2
  have hpoly1 : taylorWithinEval Real.digamma 1 Set.univ x (x - d) =
      Real.digamma x - d * Real.polygamma 1 x := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_zero,
      Nat.cast_one, Nat.cast_zero, zero_add, one_mul, inv_one, pow_one, smul_eq_mul,
      ← Real.polygamma_one]
    ring
  rw [hpoly1] at htaylor
  have habs_d : |(x - d) - x| = d := by
    rw [show (x - d) - x = -d by ring, abs_neg, abs_of_nonneg hd0]
  rw [habs_d] at htaylor
  have hfact2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num
  rw [hfact2] at htaylor
  refine htaylor.trans_eq ?_
  ring

end SpecialFunctionBounds

section MleEntropyCoincidence

variable {ι : Type*} [Fintype ι]

/-- Coincidence expansion of $N(S_0 - \log N)$ in terms of occupancy thresholds $K_m$. -/
theorem mleEntropy_sub_log_mul_eq_sum (n : ι → ℕ) (hN : 0 < ∑ x, n x) :
    (∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) =
      -(occupancyThreshold n 2 : ℝ) * (2 * Real.log 2) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            ((m : ℝ) * Real.log m - ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1)) := by
  have hf0 : (fun m : ℕ ↦ Real.negMulLog (m : ℝ)) 0 = 0 := by simp
  rw [mleEntropy_sub_log_mul n hN,
    sum_real_eq_sum_occupancyThreshold n (fun m : ℕ ↦ Real.negMulLog (m : ℝ)) hf0]
  set mf := maxOccupancy n
  have hmf_pos : 1 ≤ mf := by
    by_contra hlt
    push Not at hlt
    have hmf0 : mf = 0 := by omega
    have hsum0 : ∑ x, n x = 0 := Finset.sum_eq_zero fun x _ ↦ by
      have hx_le := le_maxOccupancy n x
      dsimp only [mf] at hmf0
      omega
    omega
  have hIcc1 : Finset.Icc 1 mf = insert 1 (Finset.Icc 2 mf) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 mf := by simp
  rw [hIcc1, Finset.sum_insert hnot1]
  have hterm1 : (occupancyThreshold n 1 : ℝ) *
      (Real.negMulLog ((1 : ℕ) : ℝ) - Real.negMulLog (((1 - 1 : ℕ) : ℝ))) = 0 := by
    simp
  rw [hterm1, zero_add]
  rcases eq_or_lt_of_le hmf_pos with hmf1 | hmf2
  · have hIcc2 : Finset.Icc 2 mf = ∅ := Finset.Icc_eq_empty (by omega)
    have hIcc3 : Finset.Icc 3 mf = ∅ := Finset.Icc_eq_empty (by omega)
    have hk2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
    rw [hIcc2, hIcc3, hk2]
    simp
  · have hIcc2 : Finset.Icc 2 mf = insert 2 (Finset.Icc 3 mf) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 mf := by simp
    rw [hIcc2, Finset.sum_insert hnot2]
    have hterm2 : (occupancyThreshold n 2 : ℝ) *
        (Real.negMulLog ((2 : ℕ) : ℝ) - Real.negMulLog (((2 - 1 : ℕ) : ℝ))) =
        -(occupancyThreshold n 2 : ℝ) * (2 * Real.log 2) := by
      simp [Real.negMulLog_def]
    rw [hterm2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    have hm_ge1 : 1 ≤ m := by omega
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub hm_ge1
    simp only [Real.negMulLog_def, hm1]
    ring

/-- Digamma approximation of $N(S_0 - \log N)$ with explicit $O(\sum_{m=3}^{m_f} K_m / m^2)$
error bound. -/
theorem mleEntropy_digamma_approx_bound (n : ι → ℕ) (hN : 0 < ∑ x, n x) :
    |(∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
      (-(occupancyThreshold n 2 : ℝ) * Real.log 4 -
        ((∑ x, n x : ℝ) - (occupancyThreshold n 1 : ℝ) - (occupancyThreshold n 2 : ℝ)) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) * Real.digamma m)| ≤
      (3 / 2) * ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
        (occupancyThreshold n m : ℝ) / (m : ℝ) ^ 2 := by
  rw [mleEntropy_sub_log_mul_eq_sum n hN]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hN_split : (∑ x, n x : ℝ) - (occupancyThreshold n 1 : ℝ) - (occupancyThreshold n 2 : ℝ) =
      ∑ m ∈ Finset.Icc 3 (maxOccupancy n), (occupancyThreshold n m : ℝ) := by
    have hsumN_real : (∑ x, n x : ℝ) =
        ∑ m ∈ Finset.Icc 1 (maxOccupancy n), (occupancyThreshold n m : ℝ) := by
      rw [← Nat.cast_sum, sum_counts_eq_sum_occupancyThreshold n, Nat.cast_sum]
    rw [hsumN_real]
    set mf := maxOccupancy n
    rcases lt_or_ge mf 2 with hmf2 | hmf2
    · have hk2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n hmf2
      have hIcc3 : Finset.Icc 3 mf = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hIcc3, hk2]
      rcases eq_or_ne mf 0 with hmf0 | hmf1
      · have hk1 : occupancyThreshold n 1 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
        simp [hmf0, hk1]
      · have hmf_eq1 : mf = 1 := by omega
        simp [hmf_eq1]
    · have hIcc1 : Finset.Icc 1 mf = insert 1 (insert 2 (Finset.Icc 3 mf)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 mf) := by simp
      have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 mf := by simp
      rw [hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      ring
  rw [hlog4, hN_split]
  have hdiff_eq :
      (-(occupancyThreshold n 2 : ℝ) * (2 * Real.log 2) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            ((m : ℝ) * Real.log m - ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1))) -
      (-(occupancyThreshold n 2 : ℝ) * (2 * Real.log 2) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n), (occupancyThreshold n m : ℝ) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) * Real.digamma m) =
      -∑ m ∈ Finset.Icc 3 (maxOccupancy n),
        (occupancyThreshold n m : ℝ) *
          (((m : ℝ) * Real.log m - ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1) - 1) -
            Real.digamma m) := by
    have hcomb :
        (∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            ((m : ℝ) * Real.log m - ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1))) -
        (∑ m ∈ Finset.Icc 3 (maxOccupancy n), (occupancyThreshold n m : ℝ) +
          ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) * Real.digamma m) =
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            (((m : ℝ) * Real.log m - ((m : ℝ) - 1) * Real.log ((m : ℝ) - 1) - 1) -
              Real.digamma m) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    linarith
  rw [hdiff_eq, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  simp only [Finset.mem_Icc] at hm
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hterm := mul_le_mul_of_nonneg_left (abs_mul_log_sub_digamma_le hm.1)
    (Nat.cast_nonneg (occupancyThreshold n m))
  refine hterm.trans_eq ?_
  ring

end MleEntropyCoincidence

section PitmanYorPosteriorEntropy

variable {ι : Type*} [Fintype ι]

/-- Exact Pitman–Yor posterior mean Shannon entropy $\langle S \mid \mathbf{n}, \alpha, d \rangle$.
-/
noncomputable def pypPosteriorMeanEntropy (n : ι → ℕ) (α d : ℝ) : ℝ :=
  Real.digamma (α + (∑ x, n x : ℝ) + 1) -
    (α + (occupancyThreshold n 1 : ℝ) * d) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) -
    (1 / (α + (∑ x, n x : ℝ))) *
      ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
        ((n x : ℝ) - d) * Real.digamma ((n x : ℝ) - d + 1)

/-- Definition of `pypPosteriorMeanEntropy`. -/
lemma pypPosteriorMeanEntropy_def (n : ι → ℕ) (α d : ℝ) :
    pypPosteriorMeanEntropy n α d =
      Real.digamma (α + (∑ x, n x : ℝ) + 1) -
        (α + (occupancyThreshold n 1 : ℝ) * d) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) -
        (1 / (α + (∑ x, n x : ℝ))) *
          ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
            ((n x : ℝ) - d) * Real.digamma ((n x : ℝ) - d + 1) := by
  rfl

/-- Coincidence-based approximate Pitman–Yor posterior mean entropy
$\langle S \mid \mathcal{K}, \alpha, d \rangle_a$. -/
noncomputable def approxPypPosteriorMeanEntropy
    (n : ι → ℕ) (hN : 0 < ∑ x, n x) (α d : ℝ) : ℝ :=
  Real.digamma ((∑ x, n x : ℝ) + α + 1) -
    (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) +
    (1 / (α + (∑ x, n x : ℝ))) *
      ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
        (occupancyThreshold n 1 : ℝ) +
        (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
        dispersionStat n 1 * d)

/-- Definition of `approxPypPosteriorMeanEntropy`. -/
lemma approxPypPosteriorMeanEntropy_def
    (n : ι → ℕ) (hN : 0 < ∑ x, n x) (α d : ℝ) :
    approxPypPosteriorMeanEntropy n hN α d =
      Real.digamma ((∑ x, n x : ℝ) + α + 1) -
        (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) +
        (1 / (α + (∑ x, n x : ℝ))) *
          ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
            (occupancyThreshold n 1 : ℝ) +
            (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
            dispersionStat n 1 * d) := by
  rfl

/-- Exact coincidence identity for the shifted Pitman–Yor posterior mean entropy
$(\alpha + N)[\langle S \mid \mathbf{n}, \alpha, d \rangle - \psi(N + \alpha + 1)]$. -/
theorem pypPosteriorMeanEntropy_exact_coincidence
    (n : ι → ℕ) {α d : ℝ} (hd : d < 1) (hαN : α + (∑ x, n x : ℝ) ≠ 0) :
    (α + (∑ x, n x : ℝ)) *
        (pypPosteriorMeanEntropy n α d - Real.digamma ((∑ x, n x : ℝ) + α + 1)) =
      -α * Real.digamma (1 - d) - (∑ x, n x : ℝ) -
        (occupancyThreshold n 1 : ℝ) * Real.digamma (1 - d) -
        (occupancyThreshold n 2 : ℝ) * Real.digamma (2 - d) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) * Real.digamma ((m : ℝ) - d) := by
  have harg : α + (∑ x, n x : ℝ) + 1 = (∑ x, n x : ℝ) + α + 1 := by ring
  have hmul :
      (α + (∑ x, n x : ℝ)) *
        (pypPosteriorMeanEntropy n α d - Real.digamma ((∑ x, n x : ℝ) + α + 1)) =
      -(α + (occupancyThreshold n 1 : ℝ) * d) * Real.digamma (1 - d) -
        ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
          ((n x : ℝ) - d) * Real.digamma ((n x : ℝ) - d + 1) := by
    rw [pypPosteriorMeanEntropy_def, harg]
    field_simp [hαN]
    ring
  rw [hmul]
  let g : ℕ → ℝ := fun m ↦ if m = 0 then 0 else ((m : ℝ) - d) * Real.digamma ((m : ℝ) - d + 1)
  have hfilter :
      ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
          ((n x : ℝ) - d) * Real.digamma ((n x : ℝ) - d + 1) =
        ∑ x : ι, g (n x) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun x : ι ↦ 1 ≤ n x) Finset.univ)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hnx_ne : n x ≠ 0 := by omega
      simp [g, hnx_ne]
    · intro x _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hnx_eq : n x = 0 := by omega
      simp [g, hnx_eq]
  rw [hfilter, sum_real_eq_sum_occupancyThreshold n g rfl]
  set mf := maxOccupancy n
  rcases eq_or_ne mf 0 with hmf0 | hmf_ne0
  · have hsum0 : (∑ x, (n x : ℝ)) = 0 := Finset.sum_eq_zero fun x _ ↦ by
      have hx_le := le_maxOccupancy n x
      dsimp only [mf] at hmf0
      have hnx0 : n x = 0 := by omega
      simp [hnx0]
    have hk1 : occupancyThreshold n 1 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
    have hk2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
    rw [hsum0, hk1, hk2, hmf0]
    simp
  · have hmf1 : 1 ≤ mf := by omega
    have hIcc1 : Finset.Icc 1 mf = insert 1 (Finset.Icc 2 mf) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 mf := by simp
    rw [hIcc1, Finset.sum_insert hnot1]
    have h1d_pos : 0 < 1 - d := by linarith
    have h1d_reg : ∀ k : ℕ, 1 - d ≠ -(k : ℝ) := fun k eq ↦ by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hdig1 := Real.digamma_apply_add_one h1d_reg
    have hg1 : (occupancyThreshold n 1 : ℝ) * (g 1 - g (1 - 1)) =
        (occupancyThreshold n 1 : ℝ) * (1 + (1 - d) * Real.digamma (1 - d)) := by
      have hg1_val : g 1 = (1 - d) * Real.digamma (1 - d + 1) := by simp [g]
      have hg0_val : g (1 - 1) = 0 := by simp [g]
      rw [hg1_val, hg0_val, sub_zero, hdig1]
      field_simp [ne_of_gt h1d_pos]
      ring
    have hgm : ∀ m ∈ Finset.Icc 2 mf,
        (occupancyThreshold n m : ℝ) * (g m - g (m - 1)) =
          (occupancyThreshold n m : ℝ) * (1 + Real.digamma ((m : ℝ) - d)) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm_ne : m ≠ 0 := by omega
      have hm1_ne : m - 1 ≠ 0 := by omega
      have hm_ge1 : 1 ≤ m := by omega
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using Nat.cast_sub hm_ge1
      have hmd_pos : 0 < (m : ℝ) - d := by
        have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
        linarith
      have hmd_reg : ∀ k : ℕ, (m : ℝ) - d ≠ -(k : ℝ) := fun k eq ↦ by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hdigm := Real.digamma_apply_add_one hmd_reg
      have hgm_val : g m = ((m : ℝ) - d) * Real.digamma ((m : ℝ) - d + 1) := by simp [g, hm_ne]
      have hgm1_val : g (m - 1) = (((m - 1 : ℕ) : ℝ) - d) *
          Real.digamma (((m - 1 : ℕ) : ℝ) - d + 1) := by simp [g, hm1_ne]
      rw [hgm_val, hgm1_val, hm1_cast,
        show (m : ℝ) - 1 - d + 1 = (m : ℝ) - d by ring, hdigm]
      field_simp [ne_of_gt hmd_pos]
      ring
    rw [hg1, Finset.sum_congr rfl hgm]
    have hsumN_real : (∑ x, n x : ℝ) =
        (occupancyThreshold n 1 : ℝ) + ∑ m ∈ Finset.Icc 2 mf, (occupancyThreshold n m : ℝ) := by
      have hsumN : (∑ x, n x : ℝ) = ∑ m ∈ Finset.Icc 1 mf, (occupancyThreshold n m : ℝ) := by
        rw [← Nat.cast_sum, sum_counts_eq_sum_occupancyThreshold n, Nat.cast_sum]
      rw [hsumN, hIcc1, Finset.sum_insert hnot1]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    rcases eq_or_lt_of_le hmf1 with hmf_eq1 | hmf_ge2
    · have hIcc2 : Finset.Icc 2 mf = ∅ := Finset.Icc_eq_empty (by omega)
      have hIcc3 : Finset.Icc 3 mf = ∅ := Finset.Icc_eq_empty (by omega)
      have hk2 : occupancyThreshold n 2 = 0 := occupancyThreshold_eq_zero_of_gt n (by omega)
      rw [hsumN_real, hIcc2, hIcc3, hk2]
      simp only [Finset.sum_empty, Nat.cast_zero, add_zero, zero_mul, sub_zero]
      ring
    · have hIcc2 : Finset.Icc 2 mf = insert 2 (Finset.Icc 3 mf) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 mf := by simp
      rw [hsumN_real, hIcc2, Finset.sum_insert hnot2, Finset.sum_insert hnot2]
      push_cast
      ring

/-- Non-asymptotic small-$d$ approximation bound between the exact and approximate Pitman–Yor
posterior mean entropies. -/
theorem pypPosteriorMeanEntropy_approx_bound
    (n : ι → ℕ) (hN : 0 < ∑ x, n x) {α d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hαN : 0 < α + (∑ x, n x : ℝ)) :
    (α + (∑ x, n x : ℝ)) *
        |pypPosteriorMeanEntropy n α d - approxPypPosteriorMeanEntropy n hN α d| ≤
      (9 * d ^ 2 / 4 + 3 * d / 2 + 3 / 2) *
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) / (m : ℝ) ^ 2 := by
  have hαN_ne : α + (∑ x, n x : ℝ) ≠ 0 := ne_of_gt hαN
  have hexact := pypPosteriorMeanEntropy_exact_coincidence n hd1 hαN_ne
  have happrox :
      (α + (∑ x, n x : ℝ)) *
        (approxPypPosteriorMeanEntropy n hN α d - Real.digamma ((∑ x, n x : ℝ) + α + 1)) =
      -(α + (occupancyThreshold n 1 : ℝ)) * Real.digamma (1 - d) +
        ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
          (occupancyThreshold n 1 : ℝ) +
          (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
          dispersionStat n 1 * d) := by
    rw [approxPypPosteriorMeanEntropy_def]
    field_simp [hαN_ne]
    ring
  have hdiff :
      (α + (∑ x, n x : ℝ)) *
        (pypPosteriorMeanEntropy n α d - approxPypPosteriorMeanEntropy n hN α d) =
      -((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
          (-(occupancyThreshold n 2 : ℝ) * Real.log 4 -
            ((∑ x, n x : ℝ) - (occupancyThreshold n 1 : ℝ) - (occupancyThreshold n 2 : ℝ)) -
            ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
              (occupancyThreshold n m : ℝ) * Real.digamma m)) -
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) *
            (Real.digamma ((m : ℝ) - d) - (Real.digamma m - d * Real.polygamma 1 m)) -
        d * ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) * (1 / ((m : ℝ) - 1) - Real.polygamma 1 m) := by
    have hsub :
        (α + (∑ x, n x : ℝ)) *
          (pypPosteriorMeanEntropy n α d - approxPypPosteriorMeanEntropy n hN α d) =
        (α + (∑ x, n x : ℝ)) *
          (pypPosteriorMeanEntropy n α d - Real.digamma ((∑ x, n x : ℝ) + α + 1)) -
        (α + (∑ x, n x : ℝ)) *
          (approxPypPosteriorMeanEntropy n hN α d - Real.digamma ((∑ x, n x : ℝ) + α + 1)) := by
      ring
    have hsum_ident :
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) * Real.digamma ((m : ℝ) - d) +
          dispersionStat n 1 * d =
        ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) * Real.digamma m +
          ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) *
              (Real.digamma ((m : ℝ) - d) - (Real.digamma m - d * Real.polygamma 1 m)) +
          d * ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
            (occupancyThreshold n m : ℝ) * (1 / ((m : ℝ) - 1) - Real.polygamma 1 m) := by
      rw [dispersionStat_def, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_one]
      ring
    rw [hsub, hexact, happrox]
    linarith
  rw [← abs_of_pos hαN, ← abs_mul, hdiff]
  set E1 := (∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
    (-(occupancyThreshold n 2 : ℝ) * Real.log 4 -
      ((∑ x, n x : ℝ) - (occupancyThreshold n 1 : ℝ) - (occupancyThreshold n 2 : ℝ)) -
      ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
        (occupancyThreshold n m : ℝ) * Real.digamma m)
  set E2 := ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
    (occupancyThreshold n m : ℝ) *
      (Real.digamma ((m : ℝ) - d) - (Real.digamma m - d * Real.polygamma 1 m))
  set E3 := d * ∑ m ∈ Finset.Icc 3 (maxOccupancy n),
    (occupancyThreshold n m : ℝ) * (1 / ((m : ℝ) - 1) - Real.polygamma 1 m)
  set S2 := ∑ m ∈ Finset.Icc 3 (maxOccupancy n), (occupancyThreshold n m : ℝ) / (m : ℝ) ^ 2
  have htri : |-E1 - E2 - E3| ≤ |E1| + |E2| + |E3| := by
    have h1 := abs_sub (-E1 - E2) E3
    have h2 := abs_sub (-E1) E2
    rw [abs_neg] at h2
    linarith
  have hE1 : |E1| ≤ (3 / 2) * S2 := mleEntropy_digamma_approx_bound n hN
  have hE2 : |E2| ≤ (9 * d ^ 2 / 4) * S2 := by
    dsimp only [E2, S2]
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    simp only [Finset.mem_Icc] at hm
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hterm := mul_le_mul_of_nonneg_left
      (abs_digamma_sub_taylor_le hm.1 hd0 (le_of_lt hd1))
      (Nat.cast_nonneg (occupancyThreshold n m))
    refine hterm.trans_eq ?_
    ring
  have hE3 : |E3| ≤ (3 * d / 2) * S2 := by
    have hinner :
        |∑ m ∈ Finset.Icc 3 (maxOccupancy n),
          (occupancyThreshold n m : ℝ) * (1 / ((m : ℝ) - 1) - Real.polygamma 1 m)| ≤
        (3 / 2) * S2 := by
      dsimp only [S2]
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      simp only [Finset.mem_Icc] at hm
      obtain ⟨_, hrem_nn, hrem_ub⟩ := inv_le_polygamma_one_le_inv_sub_one (by omega : 2 ≤ m)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hrem_nn]
      have hterm := mul_le_mul_of_nonneg_left hrem_ub (Nat.cast_nonneg (occupancyThreshold n m))
      refine hterm.trans_eq ?_
      ring
    dsimp only [E3]
    rw [abs_mul, abs_of_nonneg hd0]
    exact (mul_le_mul_of_nonneg_left hinner hd0).trans_eq (by ring)
  have hcomb : (3 / 2) * S2 + (9 * d ^ 2 / 4) * S2 + (3 * d / 2) * S2 =
      (9 * d ^ 2 / 4 + 3 * d / 2 + 3 / 2) * S2 := by ring
  linarith

end PitmanYorPosteriorEntropy

section AffineDecomposition

variable {ι : Type*} [Fintype ι]

/-- Weight $b(\alpha) = N / (\alpha + N)$ multiplying the Maximum Likelihood entropy $S_0$ in
the affine decomposition of `approxPypPosteriorMeanEntropy`. -/
noncomputable def pypLinearSlope (N : ℕ) (α : ℝ) : ℝ :=
  (N : ℝ) / (α + (N : ℝ))

/-- Definition of `pypLinearSlope`. -/
lemma pypLinearSlope_def (N : ℕ) (α : ℝ) :
    pypLinearSlope N α = (N : ℝ) / (α + (N : ℝ)) := by
  rfl

/-- Additive tail offset $\delta S(\alpha, d)$ in the affine decomposition of
`approxPypPosteriorMeanEntropy`. -/
noncomputable def pypLinearOffset (n : ι → ℕ) (α d : ℝ) : ℝ :=
  Real.digamma ((∑ x, n x : ℝ) + α + 1) -
    (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) +
    (1 / (α + (∑ x, n x : ℝ))) *
      (-(∑ x, n x : ℝ) * Real.log (∑ x, n x : ℝ) -
        (occupancyThreshold n 1 : ℝ) +
        (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
        dispersionStat n 1 * d)

/-- Definition of `pypLinearOffset`. -/
lemma pypLinearOffset_def (n : ι → ℕ) (α d : ℝ) :
    pypLinearOffset n α d =
      Real.digamma ((∑ x, n x : ℝ) + α + 1) -
        (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) +
        (1 / (α + (∑ x, n x : ℝ))) *
          (-(∑ x, n x : ℝ) * Real.log (∑ x, n x : ℝ) -
            (occupancyThreshold n 1 : ℝ) +
            (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
            dispersionStat n 1 * d) := by
  rfl

/-- Exact affine decomposition $\langle S \mid \mathcal{K}, \alpha, d \rangle_a =
b(\alpha) S_0 + \delta S(\alpha, d)$ in the Maximum Likelihood entropy $S_0$ whenever
$\alpha + N \ne 0$. -/
theorem approxPypPosteriorMeanEntropy_eq_affine
    (n : ι → ℕ) (hN : 0 < ∑ x, n x) {α : ℝ} (d : ℝ) (hαN : α + (∑ x, n x : ℝ) ≠ 0) :
    approxPypPosteriorMeanEntropy n hN α d =
      pypLinearSlope (∑ x, n x) α * mleEntropy n hN + pypLinearOffset n α d := by
  rw [approxPypPosteriorMeanEntropy_def, pypLinearSlope_def, pypLinearOffset_def, Nat.cast_sum]
  field_simp [hαN]
  ring

/-- Strict positivity of the Maximum Likelihood weight $b(\alpha) = N / (\alpha + N)$ for $N > 0$
and $\alpha \ge 0$. -/
theorem pypLinearSlope_pos {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 ≤ α) :
    0 < pypLinearSlope N α := by
  rw [pypLinearSlope_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Upper bound $b(\alpha) = N / (\alpha + N) \le 1$ for $N > 0$ and $\alpha \ge 0$. -/
theorem pypLinearSlope_le_one {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : 0 ≤ α) :
    pypLinearSlope N α ≤ 1 := by
  rw [pypLinearSlope_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_one (by linarith)]
  linarith

/-- Posterior mixture linearity $\hat{S} = \delta S + b S_0$ upon integrating
$\langle S \mid \mathcal{K}, \alpha, d \rangle_a$ over any probability measure on $(\alpha, d)$,
together with the upper bound $b \le 1$ when $\alpha \ge 0$ almost surely. -/
theorem integral_approxPypPosteriorMeanEntropy_eq_affine
    (n : ι → ℕ) (hN : 0 < ∑ x, n x)
    (μ : MeasureTheory.Measure (ℝ × ℝ)) [MeasureTheory.IsProbabilityMeasure μ]
    (hslope : MeasureTheory.Integrable (fun p ↦ pypLinearSlope (∑ x, n x) p.1) μ)
    (hoffset : MeasureTheory.Integrable (fun p ↦ pypLinearOffset n p.1 p.2) μ) :
    (∫ p, approxPypPosteriorMeanEntropy n hN p.1 p.2 ∂μ) =
      (∫ p, pypLinearOffset n p.1 p.2 ∂μ) +
        (∫ p, pypLinearSlope (∑ x, n x) p.1 ∂μ) * mleEntropy n hN ∧
      ((∀ᵐ p ∂μ, 0 ≤ p.1) → (∫ p, pypLinearSlope (∑ x, n x) p.1 ∂μ) ≤ 1) := by
  have hcongr :
      (fun p : ℝ × ℝ ↦ approxPypPosteriorMeanEntropy n hN p.1 p.2) =
        fun p : ℝ × ℝ ↦ pypLinearSlope (∑ x, n x) p.1 * mleEntropy n hN +
          pypLinearOffset n p.1 p.2 := by
    ext p
    by_cases hαN : p.1 + (∑ x, n x : ℝ) = 0
    · rw [approxPypPosteriorMeanEntropy_def, pypLinearSlope_def, pypLinearOffset_def,
        Nat.cast_sum]
      simp [hαN]
    · exact approxPypPosteriorMeanEntropy_eq_affine n hN p.2 hαN
  refine ⟨?_, fun hα_nonneg ↦ ?_⟩
  · rw [hcongr, MeasureTheory.integral_add (hslope.mul_const _) hoffset,
      MeasureTheory.integral_mul_const, add_comm]
  · have hae : (fun p : ℝ × ℝ ↦ pypLinearSlope (∑ x, n x) p.1) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hα_nonneg.mono fun p hp ↦ pypLinearSlope_le_one hN hp
    refine (MeasureTheory.integral_mono_ae hslope (MeasureTheory.integrable_const 1) hae).trans_eq
      ?_
    simp

/-- At $\alpha = 0$ (the long-tail limit $\hat{S}_{\mathrm{long}}$), the Maximum Likelihood
weight equals $b(0) = 1$ and $\langle S \mid \mathcal{K}, 0, d \rangle_a = S_0 + \delta S(0, d)$.
-/
theorem approxPypPosteriorMeanEntropy_long_tail (n : ι → ℕ) (hN : 0 < ∑ x, n x) (d : ℝ) :
    pypLinearSlope (∑ x, n x) 0 = 1 ∧
      approxPypPosteriorMeanEntropy n hN 0 d = mleEntropy n hN + pypLinearOffset n 0 d := by
  have hN_ne : ((∑ x, n x : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hslope0 : pypLinearSlope (∑ x, n x) 0 = 1 := by
    rw [pypLinearSlope_def, zero_add]
    exact div_self hN_ne
  refine ⟨hslope0, ?_⟩
  have h0N : (0 : ℝ) + (∑ x, n x : ℝ) ≠ 0 := by
    rw [zero_add, ← Nat.cast_sum]
    exact hN_ne
  rw [approxPypPosteriorMeanEntropy_eq_affine n hN d h0N, hslope0, one_mul]

private lemma tendsto_finset_sum_real {α : Type*} {s : Finset α} {f : α → ℝ → ℝ}
    {g : α → ℝ} {l : Filter ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Dirichlet Process ($d \to 0^+$) limit of the exact Pitman–Yor posterior mean entropy
(the countably-infinite NSB limit, Section 2.2). -/
theorem tendsto_pypPosteriorMeanEntropy_zero (n : ι → ℕ)
    {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun d : ℝ ↦ pypPosteriorMeanEntropy n α d)
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (Real.digamma (α + (∑ x, n x : ℝ) + 1) -
        (α / (α + (∑ x, n x : ℝ))) * Real.digamma 1 -
        (1 / (α + (∑ x, n x : ℝ))) *
          ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
            (n x : ℝ) * Real.digamma ((n x : ℝ) + 1))) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  rw [show pypPosteriorMeanEntropy n α =
      fun d ↦ Real.digamma (α + (∑ x, n x : ℝ) + 1) -
        (α + (occupancyThreshold n 1 : ℝ) * d) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) -
        (1 / (α + (∑ x, n x : ℝ))) *
          ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
            ((n x : ℝ) - d) * Real.digamma ((n x : ℝ) - d + 1) by
    ext d; exact pypPosteriorMeanEntropy_def n α d]
  have hid : Filter.Tendsto (fun d : ℝ ↦ d) (𝓝 0) (𝓝 (0 : ℝ)) := Filter.tendsto_id
  have h1 : Filter.Tendsto (fun _ : ℝ ↦ Real.digamma (α + (∑ x, n x : ℝ) + 1))
      (𝓝 0) (𝓝 (Real.digamma (α + (∑ x, n x : ℝ) + 1))) := tendsto_const_nhds
  have hdig1 : ContinuousAt Real.digamma 1 := by
    have hc : ContDiffAt ℝ ∞ Real.digamma 1 := by
      simpa only [funext Real.polygamma_zero] using
        (Real.contDiffOn_polygamma_Ioi 0).contDiffAt (Ioi_mem_nhds zero_lt_one)
    exact hc.continuousAt
  have h2a : Filter.Tendsto
      (fun d : ℝ ↦ (α + (occupancyThreshold n 1 : ℝ) * d) / (α + (∑ x, n x : ℝ)))
      (𝓝 0) (𝓝 (α / (α + (∑ x, n x : ℝ)))) := by
    have hnum : Filter.Tendsto (fun d : ℝ ↦ α + (occupancyThreshold n 1 : ℝ) * d) (𝓝 0) (𝓝 α) := by
      simpa using (tendsto_const_nhds (x := α)).add
        ((tendsto_const_nhds (x := (occupancyThreshold n 1 : ℝ))).mul hid)
    exact hnum.div_const _
  have h2b : Filter.Tendsto (fun d : ℝ ↦ Real.digamma (1 - d)) (𝓝 0) (𝓝 (Real.digamma 1)) := by
    have hlin : Filter.Tendsto (fun d : ℝ ↦ 1 - d) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    exact hdig1.tendsto.comp hlin
  have h2 := h2a.mul h2b
  have hsum : Filter.Tendsto
      (fun d : ℝ ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
        ((n x : ℝ) - d) * Real.digamma ((n x : ℝ) - d + 1))
      (𝓝 0)
      (𝓝 (∑ x ∈ Finset.univ.filter (fun x ↦ 1 ≤ n x),
        (n x : ℝ) * Real.digamma ((n x : ℝ) + 1))) := by
    refine tendsto_finset_sum_real fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hnx1 : (0 : ℝ) < (n x : ℝ) + 1 := by positivity
    have hdigx : ContinuousAt Real.digamma ((n x : ℝ) + 1) := by
      have hc : ContDiffAt ℝ ∞ Real.digamma ((n x : ℝ) + 1) := by
        simpa only [funext Real.polygamma_zero] using
          (Real.contDiffOn_polygamma_Ioi 0).contDiffAt (Ioi_mem_nhds hnx1)
      exact hc.continuousAt
    have hl : Filter.Tendsto (fun d : ℝ ↦ (n x : ℝ) - d) (𝓝 0) (𝓝 (n x : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (n x : ℝ))).sub hid
    have hr : Filter.Tendsto (fun d : ℝ ↦ Real.digamma ((n x : ℝ) - d + 1))
        (𝓝 0) (𝓝 (Real.digamma ((n x : ℝ) + 1))) := by
      have harg : Filter.Tendsto (fun d : ℝ ↦ (n x : ℝ) - d + 1)
          (𝓝 0) (𝓝 ((n x : ℝ) + 1)) := by
        simpa using ((tendsto_const_nhds (x := (n x : ℝ))).sub hid).add tendsto_const_nhds
      exact hdigx.tendsto.comp harg
    exact hl.mul hr
  have h3 := (tendsto_const_nhds (x := 1 / (α + (∑ x, n x : ℝ)))).mul hsum
  have _ : 0 < α + (∑ x, n x : ℝ) := by positivity
  exact (h1.sub h2).sub h3

/-- Dirichlet Process ($d \to 0^+$) limit of `approxPypPosteriorMeanEntropy`
(`\hat{S}_{\mathrm{aNSB}}`, `PRE.tex`, Section 3). -/
theorem tendsto_approxPypPosteriorMeanEntropy_zero (n : ι → ℕ) (hN : 0 < ∑ x, n x)
    (α : ℝ) :
    Filter.Tendsto (fun d : ℝ ↦ approxPypPosteriorMeanEntropy n hN α d)
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (Real.digamma ((∑ x, n x : ℝ) + α + 1) -
        (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma 1 +
        (1 / (α + (∑ x, n x : ℝ))) *
          ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
            (occupancyThreshold n 1 : ℝ) +
            (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma 2)))) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  rw [show approxPypPosteriorMeanEntropy n hN α =
      fun d ↦ Real.digamma ((∑ x, n x : ℝ) + α + 1) -
        (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d) +
        (1 / (α + (∑ x, n x : ℝ))) *
          ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
            (occupancyThreshold n 1 : ℝ) +
            (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
            dispersionStat n 1 * d) by
    ext d; exact approxPypPosteriorMeanEntropy_def n hN α d]
  have hid : Filter.Tendsto (fun d : ℝ ↦ d) (𝓝 0) (𝓝 (0 : ℝ)) := Filter.tendsto_id
  have hdig1 : ContinuousAt Real.digamma 1 := by
    have hc : ContDiffAt ℝ ∞ Real.digamma 1 := by
      simpa only [funext Real.polygamma_zero] using
        (Real.contDiffOn_polygamma_Ioi 0).contDiffAt (Ioi_mem_nhds zero_lt_one)
    exact hc.continuousAt
  have hdig2 : ContinuousAt Real.digamma 2 := by
    have hc : ContDiffAt ℝ ∞ Real.digamma 2 := by
      simpa only [funext Real.polygamma_zero] using
        (Real.contDiffOn_polygamma_Ioi 0).contDiffAt (Ioi_mem_nhds (by norm_num))
    exact hc.continuousAt
  have h1 : Filter.Tendsto (fun _ : ℝ ↦ Real.digamma ((∑ x, n x : ℝ) + α + 1))
      (𝓝 0) (𝓝 (Real.digamma ((∑ x, n x : ℝ) + α + 1))) := tendsto_const_nhds
  have h2 : Filter.Tendsto
      (fun d : ℝ ↦
        (α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma (1 - d))
      (𝓝 0)
      (𝓝 ((α + (occupancyThreshold n 1 : ℝ)) / (α + (∑ x, n x : ℝ)) * Real.digamma 1)) := by
    have hlin : Filter.Tendsto (fun d : ℝ ↦ 1 - d) (𝓝 0) (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    exact tendsto_const_nhds.mul (hdig1.tendsto.comp hlin)
  have h3_inner : Filter.Tendsto
      (fun d : ℝ ↦
        (∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
          (occupancyThreshold n 1 : ℝ) +
          (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)) +
          dispersionStat n 1 * d)
      (𝓝 0)
      (𝓝 ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
          (occupancyThreshold n 1 : ℝ) +
          (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma 2))) := by
    have hlin2 : Filter.Tendsto (fun d : ℝ ↦ 2 - d) (𝓝 0) (𝓝 (2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hid
    have hdig2_lim := hdig2.tendsto.comp hlin2
    have hmid : Filter.Tendsto
        (fun d : ℝ ↦
          (∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
            (occupancyThreshold n 1 : ℝ) +
            (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma (2 - d)))
        (𝓝 0)
        (𝓝 ((∑ x, n x : ℝ) * (mleEntropy n hN - Real.log (∑ x, n x : ℝ)) -
            (occupancyThreshold n 1 : ℝ) +
            (occupancyThreshold n 2 : ℝ) * (Real.log 4 - 1 - Real.digamma 2))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hdig2_lim))
    have hqd : Filter.Tendsto (fun d : ℝ ↦ dispersionStat n 1 * d) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := dispersionStat n 1)).mul hid
    simpa using hmid.add hqd
  exact (h1.sub h2).add (tendsto_const_nhds.mul h3_inner)

end AffineDecomposition

end Papers.arxiv_2207_00962
