module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256 (v1),
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Probability.ExtremeValue.VonMises
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.SudakovMinoration
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2209_01256.HeatKernelSpaceTime
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Gaussian Heat-Equation Smoothing of Coordinate Maxima

This module develops the backward heat-equation smoothing of the coordinatewise maximum function
$f(x) = \max_i x^i$ on $\mathbb{R}^K$ and proves its analytic, convexity, and asymptotic bounds
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.heatMaxPotential`: the backward heat potential
  $\phi_\sigma(t, x) = \int K_{\sigma(1 - t)/2}(y) \max_i (x^i - y^i)\,dy$ for $t < 1$, extended
  to $\max_i x^i$ for $t \ge 1$.
- `Papers.arxiv_2209_01256.heatMaxPotential_add_smul_ones`,
  `Papers.arxiv_2209_01256.abs_heatMaxPotential_sub_le`,
  `Papers.arxiv_2209_01256.exists_abs_heatMaxPotential_le`: shift equivariance, $1$-Lipschitz
  spatial regularity, and linear growth.
- `Papers.arxiv_2209_01256.contDiffOn_heatMaxPotential`,
  `Papers.arxiv_2209_01256.continuousOn_heatMaxPotential`,
  `Papers.arxiv_2209_01256.hasDerivAt_heatMaxPotential`: joint $C^\infty$ smoothness on
  $(-\infty, 1) \times \mathbb{R}^K$, joint continuity up to $t = 1$, and the backward heat PDE
  $\partial_t \phi_\sigma + \frac{\sigma}{2} \Delta \phi_\sigma = 0$.
- `Papers.arxiv_2209_01256.exists_heatMaxPotential_deriv_bounds`: time and spatial derivative
  blowup bounds on $[0, 1) \times \mathbb{R}^K$.
- `Papers.arxiv_2209_01256.heatMaxPotential_fderiv_single_nonneg`,
  `Papers.arxiv_2209_01256.heatMaxPotential_fderiv_single_le_one`,
  `Papers.arxiv_2209_01256.sum_heatMaxPotential_fderiv_single`,
  `Papers.arxiv_2209_01256.heatMaxPotential_hessian_off_diag_neg`,
  `Papers.arxiv_2209_01256.heatMaxPotential_hessian_diag_pos`: simplex bounds on the gradient
  and strict diagonal/off-diagonal Hessian sign structure for $K \ge 2$.
- `Papers.arxiv_2209_01256.heatMaxPotential_zero_zero_eq_sqrt_mul_integral_sup'_pi_gaussianReal`,
  `Papers.arxiv_2209_01256.heatMaxPotential_one_zero_zero_le_sqrt_two_log`,
  `Papers.arxiv_2209_01256.le_heatMaxPotential_quarter_zero_zero`: exact Gaussian bridge at
  $(0, 0)$, Jensen upper bound $\phi_1(0, 0) \le \sqrt{2 \log K}$, and Orabona–Pál lower bound
  $\phi_{1/4}(0, 0) \ge 0.065\sqrt{\log K} - 0.35$.

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  regularity condition, upper-bound heat equation example (Jensen upper bound), and
  lower-bound heat equation example (Orabona–Pál lower bound).

## Formalization notes

None for the heat-equation smoothing bounds themselves; see
`Papers/arxiv_2209_01256/README.md` (`## Formalization Notes`) for statement notes elsewhere in
the paper.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_01256

/-! ### Coordinatewise maximum and basic helpers -/

private def maxCoord {K : ℕ} (hK : 0 < K) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i)

private def onesVec (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  ∑ i : Fin K, EuclideanSpace.single i (1 : ℝ)

private lemma onesVec_apply {K : ℕ} (j : Fin K) : onesVec K j = 1 := by
  simp [onesVec]

private lemma maxCoord_abs_le {K : ℕ} (hK : 0 < K) (x : EuclideanSpace ℝ (Fin K)) :
    |maxCoord hK x| ≤ ‖x‖ := by
  let ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ne (fun j ↦ x j)
  change maxCoord hK x = x i at hi
  rw [hi]
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma maxCoord_sub_abs_le {K : ℕ} (hK : 0 < K)
    (x z : EuclideanSpace ℝ (Fin K)) : |maxCoord hK x - maxCoord hK z| ≤ ‖x - z‖ := by
  let ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hle (u v : EuclideanSpace ℝ (Fin K)) : maxCoord hK u - maxCoord hK v ≤ ‖u - v‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ne (fun j ↦ u j)
    change maxCoord hK u = u i at hi
    have hvi : v i ≤ maxCoord hK v := Finset.le_sup' (fun j ↦ v j) (Finset.mem_univ i)
    have hdiff : |u i - v i| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
    linarith [(abs_le.mp hdiff).2]
  rw [abs_le]
  refine ⟨?_, hle x z⟩
  have h := hle z x
  rw [norm_sub_rev] at h
  linarith

private lemma continuous_maxCoord {K : ℕ} (hK : 0 < K) :
    Continuous (maxCoord hK) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {z} hz ↦ ?_⟩
  rw [dist_eq_norm] at hz
  rw [Real.dist_eq]
  exact (maxCoord_sub_abs_le hK z x).trans_lt hz

private lemma maxCoord_add_smul_onesVec {K : ℕ} (hK : 0 < K)
    (x : EuclideanSpace ℝ (Fin K)) (c : ℝ) :
    maxCoord hK (x + c • onesVec K) = maxCoord hK x + c := by
  let ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le ne _ fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    have hx : x i ≤ maxCoord hK x := Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)
    linarith
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ne (fun j ↦ x j)
    have hi' : maxCoord hK x = x i := hi
    have hle := Finset.le_sup' (fun j ↦ (x + c • onesVec K) j) (Finset.mem_univ i)
    have hle' : x i + c ≤ maxCoord hK (x + c • onesVec K) := by
      simpa only [maxCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
        mul_one] using hle
    linarith

private lemma maxCoord_smul_nonneg {K : ℕ} (hK : 0 < K) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin K)) :
    maxCoord hK (c • x) = c * maxCoord hK x := by
  let ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ne (fun j ↦ x j)
  have hi' : maxCoord hK x = x i := hi
  refine le_antisymm (Finset.sup'_le ne _ fun j _ ↦ ?_) ?_
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ j)) hc
  · have hle := Finset.le_sup' (fun j ↦ (c • x) j) (Finset.mem_univ i)
    have hle' : c * x i ≤ maxCoord hK (c • x) := by
      simpa only [maxCoord, PiLp.smul_apply, smul_eq_mul] using hle
    rw [hi']; exact hle'

private lemma integrable_heatKernel_mul_norm_add {K : ℕ} {s : ℝ} (hs : 0 < s) (C : ℝ) :
    Integrable fun y : EuclideanSpace ℝ (Fin K) ↦
      TauCeti.heatKernel s y * (C + ‖y‖) := by
  have h0 : Integrable fun y : EuclideanSpace ℝ (Fin K) ↦ C * TauCeti.heatKernel s y :=
    (TauCeti.integrable_heatKernel hs).const_mul C
  have h1 : Integrable fun y : EuclideanSpace ℝ (Fin K) ↦ ‖y‖ ^ (1 : ℝ) * TauCeti.heatKernel s y :=
    TauCeti.integrable_norm_rpow_mul_heatKernel hs zero_le_one
  refine (h0.add h1).congr (.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.rpow_one]
  ring

private lemma integrable_heatKernel_mul_maxCoord {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin K)) :
    Integrable fun y : EuclideanSpace ℝ (Fin K) ↦
      TauCeti.heatKernel s y * maxCoord hK (x - y) := by
  refine (integrable_heatKernel_mul_norm_add hs ‖x‖).mono' ?_ (.of_forall fun y ↦ ?_)
  · exact ((TauCeti.contDiff_heatKernel (k := ⊤) s).continuous.mul
      ((continuous_maxCoord hK).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs y)]
    refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hs y).le
    exact (maxCoord_abs_le hK (x - y)).trans (norm_sub_le x y)

/-! ### Backward heat potential of coordinatewise maximum -/

/-- Backward heat-equation smoothing of the coordinatewise maximum `max_i x_i` on
`EuclideanSpace ℝ (Fin K)` with diffusion parameter `σ`. For `0 < K` and `t < 1`, it equals the
heat convolution against `TauCeti.heatKernel (σ * (1 - t) / 2)`; for `1 ≤ t`, it returns
`max_i x_i` (and `0` if `K = 0`). -/
def heatMaxPotential {K : ℕ} (σ t : ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  if hK : 0 < K then
    if t < 1 then
      ∫ y : EuclideanSpace ℝ (Fin K),
        TauCeti.heatKernel (σ * (1 - t) / 2) y *
          Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i - y i)
    else
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i)
  else 0

/-- For `0 < K` and `t < 1`, `heatMaxPotential σ t x` equals the Gaussian heat integral of
`max_i (x_i - y_i)`. -/
theorem heatMaxPotential_lt_one {K : ℕ} (hK : 0 < K) {σ t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t x =
      ∫ y : EuclideanSpace ℝ (Fin K),
        TauCeti.heatKernel (σ * (1 - t) / 2) y *
          Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i - y i) := by
  simp only [heatMaxPotential, hK, ht, ↓reduceDIte, ↓reduceIte]

private lemma heatMaxPotential_lt_one_maxCoord {K : ℕ} (hK : 0 < K) {σ t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t x =
      ∫ y : EuclideanSpace ℝ (Fin K),
        TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (x - y) := by
  rw [heatMaxPotential_lt_one hK ht]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rfl

/-- For `0 < K` and `1 ≤ t`, `heatMaxPotential σ t x` equals the terminal payoff `max_i x_i`. -/
theorem heatMaxPotential_of_one_le {K : ℕ} (hK : 0 < K) {σ t : ℝ} (ht : 1 ≤ t)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t x =
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i) := by
  simp only [heatMaxPotential, hK, not_lt.mpr ht, ↓reduceDIte, ↓reduceIte]

private lemma heatMaxPotential_of_one_le_maxCoord {K : ℕ} (hK : 0 < K) {σ t : ℝ} (ht : 1 ≤ t)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t x = maxCoord hK x :=
  heatMaxPotential_of_one_le hK ht x

/-- At `t = 1`, `heatMaxPotential σ 1 x` equals the terminal payoff `max_i x_i`. -/
@[simp]
theorem heatMaxPotential_one {K : ℕ} (hK : 0 < K) (σ : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ 1 x =
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i) :=
  heatMaxPotential_of_one_le hK le_rfl x

/-- Convolution form of `heatMaxPotential σ t x` for `t < 1` with `z` as integration variable. -/
theorem heatMaxPotential_eq_convolution {K : ℕ} (hK : 0 < K) {σ t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t x =
      ∫ z : EuclideanSpace ℝ (Fin K),
        TauCeti.heatKernel (σ * (1 - t) / 2) (x - z) *
          Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ z i) := by
  rw [heatMaxPotential_lt_one_maxCoord hK ht, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [maxCoord, sub_sub_cancel]

/-- Shift equivariance: adding `c • (1, …, 1)` adds `c` to `heatMaxPotential σ t`. -/
theorem heatMaxPotential_add_smul_ones {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    (t c : ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t (x + c • ∑ i : Fin K, EuclideanSpace.single i (1 : ℝ)) =
      heatMaxPotential σ t x + c := by
  change heatMaxPotential σ t (x + c • onesVec K) = heatMaxPotential σ t x + c
  by_cases ht : t < 1
  · have hs : 0 < σ * (1 - t) / 2 := by nlinarith
    rw [heatMaxPotential_lt_one_maxCoord hK ht, heatMaxPotential_lt_one_maxCoord hK ht]
    have hfun : (fun y : EuclideanSpace ℝ (Fin K) ↦
        TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (x + c • onesVec K - y)) =
        fun y ↦ TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (x - y) +
          c * TauCeti.heatKernel (σ * (1 - t) / 2) y := by
      ext y
      have hsub : x + c • onesVec K - y = (x - y) + c • onesVec K := by abel
      rw [hsub, maxCoord_add_smul_onesVec hK]
      ring
    rw [hfun, integral_add (integrable_heatKernel_mul_maxCoord hK hs x)
      ((TauCeti.integrable_heatKernel hs).const_mul c),
      integral_const_mul, TauCeti.integral_heatKernel hs, mul_one]
  · rw [heatMaxPotential_of_one_le_maxCoord hK (not_lt.mp ht),
      heatMaxPotential_of_one_le_maxCoord hK (not_lt.mp ht)]
    exact maxCoord_add_smul_onesVec hK x c

/-- Global $1$-Lipschitz regularity in the spatial variable for every `t : ℝ`. -/
theorem abs_heatMaxPotential_sub_le {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    (t : ℝ) (x z : EuclideanSpace ℝ (Fin K)) :
    |heatMaxPotential σ t x - heatMaxPotential σ t z| ≤ ‖x - z‖ := by
  by_cases ht : t < 1
  · have hs : 0 < σ * (1 - t) / 2 := by nlinarith
    rw [heatMaxPotential_lt_one_maxCoord hK ht, heatMaxPotential_lt_one_maxCoord hK ht,
      ← integral_sub (integrable_heatKernel_mul_maxCoord hK hs x)
        (integrable_heatKernel_mul_maxCoord hK hs z)]
    calc |∫ y, (TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (x - y) -
            TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (z - y))|
        ≤ ∫ y, ‖TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (x - y) -
            TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK (z - y)‖ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, TauCeti.heatKernel (σ * (1 - t) / 2) y * ‖x - z‖ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((TauCeti.integrable_heatKernel hs).mul_const ‖x - z‖) (.of_forall fun y ↦ ?_)
          dsimp only
          rw [← mul_sub, Real.norm_eq_abs, abs_mul,
            abs_of_pos (TauCeti.heatKernel_pos hs y)]
          refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hs y).le
          simpa only [sub_sub_sub_cancel_right] using maxCoord_sub_abs_le hK (x - y) (z - y)
      _ = ‖x - z‖ := by
          rw [integral_mul_const, TauCeti.integral_heatKernel hs, one_mul]
  · rw [heatMaxPotential_of_one_le_maxCoord hK (not_lt.mp ht),
      heatMaxPotential_of_one_le_maxCoord hK (not_lt.mp ht)]
    exact maxCoord_sub_abs_le hK x z

/-- Uniform spatial convergence rate `O(√(1 - t))` to the terminal datum `max_i x_i` as
`t → 1⁻`. -/
theorem abs_heatMaxPotential_sub_max_le {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ t ≤ 1, ∀ x : EuclideanSpace ℝ (Fin K),
      |heatMaxPotential σ t x -
        Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i ↦ x i)| ≤
        C * Real.sqrt (1 - t) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le
      (E := EuclideanSpace ℝ (Fin K)) 0 (α := 1) zero_le_one
  refine ⟨C₁ * Real.sqrt (σ / 2), mul_pos hC₁0 (Real.sqrt_pos.mpr (div_pos hσ (by norm_num))),
    fun t ht x ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht1
  · rw [heatMaxPotential_one hK, sub_self, abs_zero, sub_self, Real.sqrt_zero, mul_zero]
  · have hs : 0 < σ * (1 - t) / 2 := by nlinarith
    have hconst : maxCoord hK x =
        ∫ y : EuclideanSpace ℝ (Fin K),
          TauCeti.heatKernel (σ * (1 - t) / 2) y * maxCoord hK x := by
      rw [integral_mul_const, TauCeti.integral_heatKernel hs, one_mul]
    change |heatMaxPotential σ t x - maxCoord hK x| ≤ _
    rw [heatMaxPotential_lt_one_maxCoord hK ht1, hconst,
      ← integral_sub (integrable_heatKernel_mul_maxCoord hK hs x)
        ((TauCeti.integrable_heatKernel hs).mul_const (maxCoord hK x))]
    have hK0 : ∫ y : EuclideanSpace ℝ (Fin K),
        TauCeti.heatKernel (σ * (1 - t) / 2) y * ‖y‖ ≤
        C₁ * Real.sqrt (σ / 2) * Real.sqrt (1 - t) := by
      have h := hC₁ (σ * (1 - t) / 2) hs
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.rpow_one, sub_zero,
        Nat.cast_zero] at h
      have hsqrt : (σ * (1 - t) / 2) ^ ((1 : ℝ) / 2) =
          Real.sqrt (σ / 2) * Real.sqrt (1 - t) := by
        rw [← Real.sqrt_eq_rpow, show σ * (1 - t) / 2 = (σ / 2) * (1 - t) by ring,
          Real.sqrt_mul (div_nonneg hσ.le (by norm_num))]
      rw [hsqrt, ← mul_assoc] at h
      refine le_trans (integral_mono_of_nonneg
        (.of_forall fun y ↦ mul_nonneg (TauCeti.heatKernel_pos hs y).le (norm_nonneg y)) ?_
        (.of_forall fun y ↦ ?_)) h
      · exact (TauCeti.integrable_norm_rpow_mul_heatKernel hs zero_le_one).congr
          (.of_forall fun y ↦ by
            simp [abs_of_pos (TauCeti.heatKernel_pos hs y), mul_comm])
      · dsimp only
        rw [abs_of_pos (TauCeti.heatKernel_pos hs y)]
    refine le_trans abs_integral_le_integral_abs (le_trans ?_ hK0)
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      ((TauCeti.integrable_norm_rpow_mul_heatKernel hs zero_le_one).congr
        (.of_forall fun y ↦ by simp [mul_comm])) (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs y)]
    refine mul_le_mul_of_nonneg_left ?_ (TauCeti.heatKernel_pos hs y).le
    simpa only [sub_sub_cancel_left, norm_neg] using maxCoord_sub_abs_le hK (x - y) x

/-- Linear growth of `heatMaxPotential σ t x` uniformly on `t ∈ [0, 1]`. -/
theorem exists_abs_heatMaxPotential_le {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
      |heatMaxPotential σ t x| ≤ ‖x‖ + C := by
  obtain ⟨C₀, hC₀, hrate⟩ := abs_heatMaxPotential_sub_max_le hK hσ
  refine ⟨C₀, hC₀, fun t ht x ↦ ?_⟩
  have h1 := hrate t ht.2 x
  have h2 := maxCoord_abs_le hK x
  have hsq : Real.sqrt (1 - t) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [ht.1])
  have hle : |heatMaxPotential σ t x - maxCoord hK x| ≤ C₀ :=
    h1.trans (mul_le_of_le_one_right hC₀.le hsq)
  have htri : |heatMaxPotential σ t x| ≤
      |heatMaxPotential σ t x - maxCoord hK x| + |maxCoord hK x| := by
    simpa only [sub_add_cancel] using abs_add_le (heatMaxPotential σ t x - maxCoord hK x)
      (maxCoord hK x)
  linarith

/-! ### Space-time smoothness, backward heat PDE, and derivative blowup estimates -/

private lemma heatMaxPotential_eq_heatConv {K : ℕ} (hK : 0 < K) {σ t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    heatMaxPotential σ t x = heatConv (maxCoord hK) (σ * (1 - t) / 2) x := by
  rw [heatMaxPotential_lt_one_maxCoord hK ht, heatConv_apply]

/-- Joint `C^∞` smoothness of `heatMaxPotential σ` on `(-∞, 1) × ℝ^K`. -/
theorem contDiffOn_heatMaxPotential {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ heatMaxPotential σ p.1 p.2)
      (Set.Iio 1 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin K)
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × E ↦ (σ * (1 - p.1) / 2, p.2)) :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).div_const 2).prodMk contDiff_snd
  refine ((contDiffOn_heatConv_prod (maxCoord_sub_abs_le hK)).comp hmap.contDiffOn
    fun p hp ↦ ?_).congr fun p hp ↦ ?_
  · have hp1 : p.1 < 1 := Set.mem_Iio.mp hp.1
    exact ⟨by change 0 < σ * (1 - p.1) / 2; nlinarith, mem_univ _⟩
  · exact heatMaxPotential_eq_heatConv hK (Set.mem_Iio.mp hp.1) p.2

/-- Spatial `C^∞` smoothness of `heatMaxPotential σ t` for every `t < 1`. -/
theorem contDiff_heatMaxPotential {K : ℕ} (hK : 0 < K) {σ t : ℝ} (hσ : 0 < σ) (ht : t < 1) :
    ContDiff ℝ ∞ (heatMaxPotential (K := K) σ t) := by
  have hslice : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin K) ↦ (t, x)) :=
    contDiff_const.prodMk contDiff_id
  rw [← contDiffOn_univ]
  exact (contDiffOn_heatMaxPotential hK hσ).comp hslice.contDiffOn fun x _ ↦ ⟨ht, mem_univ _⟩

/-- Joint continuity of `heatMaxPotential σ` on `(-∞, 1] × ℝ^K` up to the terminal boundary
`t = 1`. -/
theorem continuousOn_heatMaxPotential {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦ heatMaxPotential σ p.1 p.2)
      (Set.Iic 1 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin K)
  obtain ⟨C, hC0, hrate⟩ := abs_heatMaxPotential_sub_max_le hK hσ
  intro p₀ hp₀
  rcases eq_or_lt_of_le hp₀.1 with hp1 | hp1
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hδ : ∃ δ > 0, C * Real.sqrt δ < ε / 2 ∧ δ ≤ ε / 2 := by
      refine ⟨min ((ε / (4 * (C + 1))) ^ 2) (ε / 2), by positivity, ?_, min_le_right _ _⟩
      have hsq : Real.sqrt (min ((ε / (4 * (C + 1))) ^ 2) (ε / 2)) ≤ ε / (4 * (C + 1)) :=
        (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
      calc C * Real.sqrt (min ((ε / (4 * (C + 1))) ^ 2) (ε / 2))
          ≤ C * (ε / (4 * (C + 1))) := mul_le_mul_of_nonneg_left hsq hC0.le
        _ < ε / 2 := by
            have hlt : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            calc C * (ε / (4 * (C + 1))) = (C / (C + 1)) * (ε / 4) := by field_simp
              _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right hlt (by positivity)
              _ < ε / 2 := by linarith
    obtain ⟨δ, hδ0, hδC, hδε⟩ := hδ
    refine ⟨min δ (ε / 2), lt_min hδ0 (by positivity), fun {q} hq hdist ↦ ?_⟩
    have hq1 : |q.1 - p₀.1| < δ :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hdist) (min_le_left _ _)
    have hq2 : ‖q.2 - p₀.2‖ < ε / 2 :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hdist) (min_le_right _ _)
    have h1 : 1 - q.1 ≤ δ := by
      rw [hp1, abs_sub_comm] at hq1
      linarith [(abs_lt.mp hq1).2]
    have hrate_q : |heatMaxPotential σ q.1 q.2 - maxCoord hK q.2| ≤ C * Real.sqrt δ :=
      (hrate q.1 hq.1 q.2).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hC0.le)
    have hmax_q : |maxCoord hK q.2 - maxCoord hK p₀.2| < ε / 2 :=
      (maxCoord_sub_abs_le hK q.2 p₀.2).trans_lt hq2
    have hp₀_val : heatMaxPotential σ p₀.1 p₀.2 = maxCoord hK p₀.2 := by
      rw [hp1, heatMaxPotential_one hK]; rfl
    rw [Real.dist_eq, hp₀_val]
    have htri : |heatMaxPotential σ q.1 q.2 - maxCoord hK p₀.2| ≤
        |heatMaxPotential σ q.1 q.2 - maxCoord hK q.2| +
          |maxCoord hK q.2 - maxCoord hK p₀.2| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (heatMaxPotential σ q.1 q.2 - maxCoord hK q.2)
          (maxCoord hK q.2 - maxCoord hK p₀.2)
    linarith
  · have hopen : IsOpen (Set.Iio (1 : ℝ) ×ˢ (Set.univ : Set E)) :=
      isOpen_Iio.prod isOpen_univ
    exact ((contDiffOn_heatMaxPotential hK hσ).continuousOn.continuousAt
      (hopen.mem_nhds ⟨hp1, mem_univ _⟩)).continuousWithinAt

private lemma hasDerivAt_heatConv_time_arg {σ t : ℝ} :
    HasDerivAt (fun τ : ℝ ↦ σ * (1 - τ) / 2) (-(σ / 2)) t := by
  refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul σ
    |>.div_const 2).congr_deriv ?_
  ring

private lemma norm_integral_maxCoord_sub_smul_le {K : ℕ} (hK : 0 < K) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin K)) (j m : ℕ)
    (G : EuclideanSpace ℝ (Fin K) → F) (hG_cont : Continuous G)
    (hG_norm : ∀ y,
      ‖G y‖ = ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖)
    (hG_int : Integrable G volume) (hG_zero : ∫ y, G y = 0) :
    ‖∫ y : EuclideanSpace ℝ (Fin K), maxCoord hK (x - y) • G y‖ ≤
      ∫ y : EuclideanSpace ℝ (Fin K),
        ‖iteratedDeriv j (fun r ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel r) y) s‖ * ‖y‖ := by
  let E := EuclideanSpace ℝ (Fin K)
  have hint_x : Integrable (fun y : E ↦ maxCoord hK (x - y) • G y) volume := by
    refine (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul j m hs ‖x‖).mono'
      (((continuous_maxCoord hK).comp (continuous_const.sub continuous_id) |>.smul
        hG_cont).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, hG_norm y, mul_comm]
    exact mul_le_mul_of_nonneg_left ((maxCoord_abs_le hK (x - y)).trans (norm_sub_le x y))
      (norm_nonneg _)
  have hconst_int : Integrable (fun y : E ↦ maxCoord hK x • G y) volume :=
    hG_int.smul (maxCoord hK x)
  have hconst_zero : ∫ y : E, maxCoord hK x • G y = 0 := by
    rw [integral_smul, hG_zero, smul_zero]
  have hsub_eq : (∫ y : E, maxCoord hK (x - y) • G y) =
      ∫ y : E, (maxCoord hK (x - y) - maxCoord hK x) • G y := by
    rw [← sub_zero (∫ y : E, maxCoord hK (x - y) • G y), ← hconst_zero,
      ← integral_sub hint_x hconst_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [sub_smul]
  rw [hsub_eq]
  refine le_trans (norm_integral_le_integral_norm _) (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul j m hs 0).congr
      (.of_forall fun y ↦ by simp)) (.of_forall fun y ↦ ?_))
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, hG_norm y, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa only [sub_sub_cancel_left, norm_neg] using maxCoord_sub_abs_le hK (x - y) x

/-- Backward heat PDE for `heatMaxPotential σ` on `(-∞, 1) × ℝ^K`:
`∂_t φ_σ(t, x) = -(σ / 2) Δ φ_σ(t, x)`. -/
theorem hasDerivAt_heatMaxPotential {K : ℕ} (hK : 0 < K) {σ t : ℝ} (hσ : 0 < σ) (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    HasDerivAt (fun τ ↦ heatMaxPotential σ τ x)
      (-(σ / 2) * Laplacian.laplacian (heatMaxPotential σ t) x) t := by
  let E := EuclideanSpace ℝ (Fin K)
  set s := σ * (1 - t) / 2
  have hs : 0 < s := mul_pos (mul_pos hσ (sub_pos.mpr ht)) (by norm_num)
  have ht_conv : (fun τ ↦ heatMaxPotential σ τ x) =ᶠ[𝓝 t]
      fun τ ↦ heatConv (maxCoord hK) (σ * (1 - τ) / 2) x :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht) fun τ hτ ↦
      heatMaxPotential_eq_heatConv hK hτ x
  have hconv_diff : DifferentiableAt ℝ (fun r ↦ heatConv (maxCoord hK) r x) s :=
    (((contDiffOn_heatConv_prod (maxCoord_sub_abs_le hK)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (s := Set.Ioi 0)
      fun r hr ↦ ⟨hr, mem_univ _⟩).contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by simp)
  have hcomp := (hconv_diff.hasDerivAt.comp t hasDerivAt_heatConv_time_arg).congr_of_eventuallyEq
    ht_conv
  let trace2L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  have hlap_eq : ∀ f : E → ℝ, ∀ z : E,
      Laplacian.laplacian f z = trace2L (iteratedFDeriv ℝ 2 f z) := fun f z ↦ by
    have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) z
    simpa [trace2L] using h
  have hderiv_eq : deriv (fun r ↦ heatConv (maxCoord hK) r x) s =
      Laplacian.laplacian (heatConv (maxCoord hK) s) x := by
    rw [← iteratedDeriv_one, iteratedDeriv_heatConv (maxCoord_sub_abs_le hK) 1 hs x]
    have hlap_ker : ∀ y : E, iteratedDeriv 1 (fun r ↦ TauCeti.heatKernel r y) s =
        Laplacian.laplacian (TauCeti.heatKernel (E := E) s) y := fun y ↦ by
      rw [iteratedDeriv_one]; exact (TauCeti.hasDerivAt_heatKernel hs y).deriv
    simp_rw [hlap_ker, hlap_eq, iteratedFDeriv_heatConv (maxCoord_sub_abs_le hK) hs 2 x]
    have hint2 : Integrable (fun y : E ↦
        maxCoord hK (x - y) • iteratedFDeriv ℝ 2 (TauCeti.heatKernel s) y) volume := by
      simpa using integrable_lip_smul_iteratedDeriv_heatKernel (maxCoord_sub_abs_le hK) 0 2 hs x
    have heq_in : (fun y : E ↦ trace2L (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s) y) *
          maxCoord hK (x - y)) =
        fun y ↦ trace2L (maxCoord hK (x - y) • iteratedFDeriv ℝ 2 (TauCeti.heatKernel s) y) :=
      funext fun y ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [heq_in, trace2L.integral_comp_comm hint2]
  have heq_f : heatMaxPotential (K := K) σ t = heatConv (maxCoord hK) s :=
    funext fun z ↦ heatMaxPotential_eq_heatConv hK (σ := σ) ht z
  rw [heq_f, ← hderiv_eq]
  exact hcomp.congr_deriv (by ring)

/-- Spatial Fréchet derivative bound `‖Dₓ φ_σ(t, x)‖ ≤ 1` for `t < 1`. -/
theorem norm_fderiv_heatMaxPotential_le {K : ℕ} (hK : 0 < K) {σ t : ℝ} (hσ : 0 < σ)
    (_ht : t < 1) (x : EuclideanSpace ℝ (Fin K)) :
    ‖fderiv ℝ (heatMaxPotential σ t) x‖ ≤ 1 := by
  refine norm_fderiv_le_of_lip' ℝ zero_le_one ?_
  refine Filter.eventually_of_mem Filter.univ_mem fun y _ ↦ ?_
  rw [Real.norm_eq_abs, one_mul]
  exact abs_heatMaxPotential_sub_le hK hσ t y x

/-- Spatial Hessian blowup bound `‖Dₓ² φ_σ(t, x)‖ ≤ C (1 - t)^(-1/2)` on `[0, 1) × ℝ^K`. -/
theorem exists_heatMaxPotential_snd_fderiv_norm_le {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
      ‖fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x‖ ≤ C * (1 - t) ^ (-(1 : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin K)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_integral_norm_iteratedDeriv_FDeriv_heatKernel_mul_norm_le (K := K) 0 2
  refine ⟨C₂ * (σ / 2) ^ (-(1 : ℝ) / 2), by positivity, fun t ht x ↦ ?_⟩
  set s := σ * (1 - t) / 2
  have hs : 0 < s := mul_pos (mul_pos hσ (sub_pos.mpr ht.2)) (by norm_num)
  rw [show heatMaxPotential σ t = heatConv (maxCoord hK) s from
      funext fun z ↦ heatMaxPotential_eq_heatConv hK ht.2 z,
    ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (heatConv (maxCoord hK) s) x,
    LinearIsometryEquiv.norm_map, iteratedFDeriv_heatConv (maxCoord_sub_abs_le hK) hs 2 x]
  have hnorm_le := norm_integral_maxCoord_sub_smul_le hK hs x 0 2
    (iteratedFDeriv ℝ 2 (TauCeti.heatKernel s))
    ((TauCeti.contDiff_heatKernel s).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    (fun y ↦ by rw [iteratedDeriv_zero])
    (TauCeti.integrable_iteratedFDeriv_heatKernel hs 2)
    (TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hs (by decide))
  refine hnorm_le.trans ((hC₂ s hs).trans_eq ?_)
  have hexp : s ^ ((1 - ((2 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / 2) =
      (σ / 2) ^ (-(1 : ℝ) / 2) * (1 - t) ^ (-(1 : ℝ) / 2) := by
    rw [show (1 - ((2 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / 2 = -(1 : ℝ) / 2 by norm_num,
      show s = (σ / 2) * (1 - t) by ring, Real.mul_rpow (by positivity) (by linarith [ht.2])]
  rw [hexp]; ring

/-- Time and space derivative blowup estimates on `[0, 1) × ℝ^K`:
`|∂ₜ² φ_σ(t, x)| ≤ C (1 - t)^(-3/2)` and `‖Dₓ³ φ_σ(t, x)‖ + ‖∂ₜ Dₓ φ_σ(t, x)‖ ≤ C (1 - t)⁻¹`. -/
theorem exists_heatMaxPotential_deriv_bounds {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
      |iteratedDeriv 2 (fun τ ↦ heatMaxPotential σ τ x) t| ≤ C * (1 - t) ^ (-(3 : ℝ) / 2) ∧
        ‖iteratedFDeriv ℝ 3 (heatMaxPotential σ t) x‖ +
          ‖fderiv ℝ (fun τ ↦ fderiv ℝ (heatMaxPotential σ τ) x) t‖ ≤
            C * (1 - t)⁻¹ := by
  let E := EuclideanSpace ℝ (Fin K)
  obtain ⟨C₂₀, hC₂₀0, hC₂₀⟩ :=
    exists_integral_norm_iteratedDeriv_FDeriv_heatKernel_mul_norm_le (K := K) 2 0
  obtain ⟨C₀₃, hC₀₃0, hC₀₃⟩ :=
    exists_integral_norm_iteratedDeriv_FDeriv_heatKernel_mul_norm_le (K := K) 0 3
  obtain ⟨C₁₁, hC₁₁0, hC₁₁⟩ := exists_deriv_fderiv_heatConv_le (K := K)
  let C := max ((σ / 2) ^ (1 / 2 : ℝ) * C₂₀) (C₀₃ * (σ / 2)⁻¹ + C₁₁)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht x ↦ ⟨?_, ?_⟩⟩
  · set s := σ * (1 - t) / 2
    have hs : 0 < s := mul_pos (mul_pos hσ (sub_pos.mpr ht.2)) (by norm_num)
    have hconv_eq : (fun τ ↦ heatMaxPotential σ τ x) =ᶠ[𝓝 t]
        fun τ ↦ heatConv (maxCoord hK) (σ * (1 - τ) / 2) x :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht.2) fun τ hτ ↦
        heatMaxPotential_eq_heatConv hK hτ x
    have hconv_on : ContDiffOn ℝ ∞ (fun r ↦ heatConv (maxCoord hK) r x) (Set.Ioi 0) :=
      (contDiffOn_heatConv_prod (maxCoord_sub_abs_le hK)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun r hr ↦ ⟨hr, mem_univ _⟩
    have hder1 : (fun τ ↦ deriv (fun u ↦ heatConv (maxCoord hK) (σ * (1 - u) / 2) x) τ) =ᶠ[𝓝 t]
        fun τ ↦ -(σ / 2) * deriv (fun r ↦ heatConv (maxCoord hK) r x) (σ * (1 - τ) / 2) := by
      refine Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht.2) fun τ hτ ↦ ?_
      have hsτ : 0 < σ * (1 - τ) / 2 := mul_pos (mul_pos hσ (sub_pos.mpr hτ)) (by norm_num)
      have hcd : DifferentiableAt ℝ (fun r ↦ heatConv (maxCoord hK) r x) (σ * (1 - τ) / 2) :=
        (hconv_on.contDiffAt (isOpen_Ioi.mem_nhds hsτ)).differentiableAt (by simp)
      have hc : HasDerivAt ((fun r ↦ heatConv (maxCoord hK) r x) ∘ fun u ↦ σ * (1 - u) / 2)
          (deriv (fun r ↦ heatConv (maxCoord hK) r x) (σ * (1 - τ) / 2) * -(σ / 2)) τ :=
        hcd.hasDerivAt.comp τ hasDerivAt_heatConv_time_arg
      change deriv ((fun r ↦ heatConv (maxCoord hK) r x) ∘ fun u ↦ σ * (1 - u) / 2) τ = _
      rw [hc.deriv]; ring
    have hfderiv_diff : DifferentiableAt ℝ
        (fun r ↦ fderiv ℝ (fun u ↦ heatConv (maxCoord hK) u x) r 1) s :=
      (((hconv_on.contDiffAt (isOpen_Ioi.mem_nhds hs)).fderiv_right (m := 1)
        (by simp)).differentiableAt (by simp)).clm_apply (differentiableAt_const 1)
    have hev_deriv : deriv (fun r ↦ heatConv (maxCoord hK) r x) =ᶠ[𝓝 s]
        fun r ↦ fderiv ℝ (fun u ↦ heatConv (maxCoord hK) u x) r 1 := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦ ?_
      have hda : DifferentiableAt ℝ (fun u ↦ heatConv (maxCoord hK) u x) r :=
        (hconv_on.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)
      exact hda.hasFDerivAt.hasDerivAt.deriv
    have hcd2 : DifferentiableAt ℝ (deriv fun r ↦ heatConv (maxCoord hK) r x) s :=
      hfderiv_diff.congr_of_eventuallyEq hev_deriv
    rw [hconv_eq.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one, hder1.deriv_eq]
    have hd2 : HasDerivAt (fun τ ↦ -(σ / 2) * deriv (fun r ↦ heatConv (maxCoord hK) r x)
        (σ * (1 - τ) / 2))
        ((σ / 2) ^ 2 * iteratedDeriv 2 (fun r ↦ heatConv (maxCoord hK) r x) s) t := by
      have hc := (hcd2.hasDerivAt.comp t hasDerivAt_heatConv_time_arg).const_mul (-(σ / 2))
      refine hc.congr_deriv ?_
      rw [iteratedDeriv_succ, iteratedDeriv_one]; ring
    rw [hd2.deriv, abs_mul, abs_of_nonneg (sq_nonneg _),
      iteratedDeriv_heatConv (maxCoord_sub_abs_le hK) 2 hs x]
    have hG_int : Integrable (fun y : E ↦ iteratedDeriv 2 (fun r ↦ TauCeti.heatKernel r y) s)
        volume :=
      (integrable_iteratedDeriv_iteratedFDeriv_heatKernel_mul 2 0 hs 1).mono'
        (continuous_iteratedDeriv_heatKernel 2 hs).aestronglyMeasurable (.of_forall fun y ↦ by
          rw [norm_iteratedDeriv_heatKernel_eq 2 hs y]
          exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg y]))
    have hnorm_le := norm_integral_maxCoord_sub_smul_le hK hs x 2 0
      (fun y : E ↦ iteratedDeriv 2 (fun r ↦ TauCeti.heatKernel r y) s)
      (continuous_iteratedDeriv_heatKernel 2 hs) (fun y ↦ norm_iteratedDeriv_heatKernel_eq 2 hs y)
      hG_int (integral_iteratedDeriv_heatKernel_eq_zero (by decide) hs)
    simp_rw [smul_eq_mul, mul_comm (maxCoord hK _), Real.norm_eq_abs] at hnorm_le
    have hb := hnorm_le.trans (hC₂₀ s hs)
    have hexp : s ^ ((1 - ((0 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ)) / 2) =
        (σ / 2) ^ (-(3 : ℝ) / 2) * (1 - t) ^ (-(3 : ℝ) / 2) := by
      rw [show (1 - ((0 : ℕ) : ℝ) - 2 * ((2 : ℕ) : ℝ)) / 2 = -(3 : ℝ) / 2 by norm_num,
        show s = (σ / 2) * (1 - t) by ring, Real.mul_rpow (by positivity) (by linarith [ht.2])]
    rw [hexp] at hb
    calc (σ / 2) ^ 2 * |∫ y : E, iteratedDeriv 2 (fun r ↦ TauCeti.heatKernel r y) s *
            maxCoord hK (x - y)|
        ≤ (σ / 2) ^ 2 * (C₂₀ * ((σ / 2) ^ (-(3 : ℝ) / 2) * (1 - t) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = ((σ / 2) ^ (1 / 2 : ℝ) * C₂₀) * (1 - t) ^ (-(3 : ℝ) / 2) := by
          have hp : (σ / 2) ^ (2 : ℝ) * (σ / 2) ^ (-(3 : ℝ) / 2) = (σ / 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
          rw [← mul_assoc, ← mul_assoc]; congr 1
          calc (σ / 2) ^ 2 * C₂₀ * (σ / 2) ^ (-(3 : ℝ) / 2) =
                ((σ / 2) ^ (2 : ℝ) * (σ / 2) ^ (-(3 : ℝ) / 2)) * C₂₀ := by
                  rw [Real.rpow_two]; ring
            _ = _ := by rw [hp]
      _ ≤ C * (1 - t) ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  · set s := σ * (1 - t) / 2
    have hs : 0 < s := mul_pos (mul_pos hσ (sub_pos.mpr ht.2)) (by norm_num)
    have h1 : ‖iteratedFDeriv ℝ 3 (heatMaxPotential σ t) x‖ ≤
        C₀₃ * (σ / 2)⁻¹ * (1 - t)⁻¹ := by
      rw [show heatMaxPotential σ t = heatConv (maxCoord hK) s from
        funext fun z ↦ heatMaxPotential_eq_heatConv hK ht.2 z,
        iteratedFDeriv_heatConv (maxCoord_sub_abs_le hK) hs 3 x]
      have hnorm_le := norm_integral_maxCoord_sub_smul_le hK hs x 0 3
        (iteratedFDeriv ℝ 3 (TauCeti.heatKernel s))
        ((TauCeti.contDiff_heatKernel s).continuous_iteratedFDeriv (by exact_mod_cast le_top))
        (fun y ↦ by rw [iteratedDeriv_zero])
        (TauCeti.integrable_iteratedFDeriv_heatKernel hs 3)
        (TauCeti.integral_iteratedFDeriv_heatKernel_eq_zero hs (by decide))
      refine hnorm_le.trans ((hC₀₃ s hs).trans_eq ?_)
      rw [show (1 - ((3 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / 2 = (-1 : ℝ) by norm_num,
        Real.rpow_neg_one, show s = (σ / 2) * (1 - t) by ring, mul_inv]; ring
    have h2 : ‖fderiv ℝ (fun τ ↦ fderiv ℝ (heatMaxPotential σ τ) x) t‖ ≤ C₁₁ * (1 - t)⁻¹ := by
      obtain ⟨hda, hbd⟩ := hC₁₁ (maxCoord_sub_abs_le hK) hs x
      have hpot_eq : (fun τ ↦ fderiv ℝ (heatMaxPotential σ τ) x) =ᶠ[𝓝 t]
          fun τ ↦ fderiv ℝ (heatConv (maxCoord hK) (σ * (1 - τ) / 2)) x :=
        Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht.2) fun τ hτ ↦ by
          rw [show heatMaxPotential σ τ = heatConv (maxCoord hK) (σ * (1 - τ) / 2) from
            funext fun z ↦ heatMaxPotential_eq_heatConv hK hτ z]
      have hd_r : HasDerivAt (fun r ↦ fderiv ℝ (heatConv (maxCoord hK) r) x)
          (deriv (fun r ↦ fderiv ℝ (heatConv (maxCoord hK) r) x) s) (σ * (1 - t) / 2) :=
        hda.hasDerivAt
      have hd_pot := hd_r.scomp t hasDerivAt_heatConv_time_arg
      have hd_pot' : HasDerivAt (fun τ ↦ fderiv ℝ (heatMaxPotential σ τ) x)
          ((-(σ / 2)) • deriv (fun r ↦ fderiv ℝ (heatConv (maxCoord hK) r) x) s) t :=
        hd_pot.congr_of_eventuallyEq hpot_eq
      have hfnorm : ‖fderiv ℝ (fun τ ↦ fderiv ℝ (heatMaxPotential σ τ) x) t‖ =
          (σ / 2) * ‖deriv (fun r ↦ fderiv ℝ (heatConv (maxCoord hK) r) x) s‖ := by
        rw [hd_pot'.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      rw [hfnorm]
      have hbd' : ‖deriv (fun r ↦ fderiv ℝ (heatConv (maxCoord hK) r) x) s‖ ≤
          C₁₁ * ((σ / 2)⁻¹ * (1 - t)⁻¹) :=
        hbd.trans_eq (by rw [show s = (σ / 2) * (1 - t) by ring, mul_inv])
      calc (σ / 2) * ‖deriv (fun r ↦ fderiv ℝ (heatConv (maxCoord hK) r) x) s‖
          ≤ (σ / 2) * (C₁₁ * ((σ / 2)⁻¹ * (1 - t)⁻¹)) :=
            mul_le_mul_of_nonneg_left hbd' (by positivity)
        _ = C₁₁ * (1 - t)⁻¹ := by field_simp
    calc ‖iteratedFDeriv ℝ 3 (heatMaxPotential σ t) x‖ +
          ‖fderiv ℝ (fun τ ↦ fderiv ℝ (heatMaxPotential σ τ) x) t‖
        ≤ (C₀₃ * (σ / 2)⁻¹ + C₁₁) * (1 - t)⁻¹ := by
          have := add_le_add h1 h2; linarith
      _ ≤ C * (1 - t)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by linarith [ht.2]))

/-! ### Simplex gradient bounds and strict Hessian sign structure -/

/-- Every coordinate partial derivative of `heatMaxPotential σ t` (`t < 1`) is nonnegative. -/
theorem heatMaxPotential_fderiv_single_nonneg {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    0 ≤ fderiv ℝ (heatMaxPotential σ t) x (EuclideanSpace.single i (1 : ℝ)) := by
  let e_i := EuclideanSpace.single i (1 : ℝ)
  have hs : 0 < σ * (1 - t) / 2 := by nlinarith
  have hd : HasDerivAt (fun h : ℝ ↦ heatMaxPotential σ t (x + h • e_i))
      (fderiv ℝ (heatMaxPotential σ t) x e_i) 0 := by
    have hfd : HasFDerivAt (heatMaxPotential σ t)
        (fderiv ℝ (heatMaxPotential σ t) x) (x + (0 : ℝ) • e_i) := by
      simpa using ((contDiff_heatMaxPotential (K := K) hK hσ ht).differentiable
        (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun h : ℝ ↦ x + h • e_i) e_i (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_i |>.const_add x
    exact hfd.comp_hasDerivAt (0 : ℝ) hl
  have hslope := hd.tendsto_slope_zero_right
  refine ge_of_tendsto hslope (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul,
    heatMaxPotential_lt_one_maxCoord hK ht, heatMaxPotential_lt_one_maxCoord hK ht,
    ← integral_sub (integrable_heatKernel_mul_maxCoord hK hs (x + h • e_i))
      (integrable_heatKernel_mul_maxCoord hK hs x)]
  refine div_nonneg (integral_nonneg fun y ↦ ?_) hh.le
  rw [← mul_sub]
  refine mul_nonneg (TauCeti.heatKernel_pos hs y).le (sub_nonneg.mpr ?_)
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hj : (x - y) j ≤ (x + h • e_i - y) j := by
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_i,
      PiLp.single_apply]
    split_ifs <;> linarith
  exact hj.trans (Finset.le_sup' (fun k ↦ (x + h • e_i - y) k) (Finset.mem_univ j))

/-- Every coordinate partial derivative of `heatMaxPotential σ t` (`t < 1`) is at most `1`. -/
theorem heatMaxPotential_fderiv_single_le_one {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    fderiv ℝ (heatMaxPotential σ t) x (EuclideanSpace.single i (1 : ℝ)) ≤ 1 := by
  let e_i := EuclideanSpace.single i (1 : ℝ)
  have hd : HasDerivAt (fun h : ℝ ↦ heatMaxPotential σ t (x + h • e_i))
      (fderiv ℝ (heatMaxPotential σ t) x e_i) 0 := by
    have hfd : HasFDerivAt (heatMaxPotential σ t)
        (fderiv ℝ (heatMaxPotential σ t) x) (x + (0 : ℝ) • e_i) := by
      simpa using ((contDiff_heatMaxPotential (K := K) hK hσ ht).differentiable
        (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun h : ℝ ↦ x + h • e_i) e_i (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_i |>.const_add x
    exact hfd.comp_hasDerivAt (0 : ℝ) hl
  refine le_of_tendsto hd.tendsto_slope_zero_right
    (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ?_)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, div_le_one hh]
  have hlip := abs_heatMaxPotential_sub_le hK hσ t (x + h • e_i) x
  have hnorm : ‖(x + h • e_i) - x‖ = h := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
      PiLp.norm_single, norm_one, mul_one]
  linarith [(abs_le.mp (hnorm ▸ hlip)).2]

/-- The coordinate partial derivatives of `heatMaxPotential σ t` (`t < 1`) sum to `1`. -/
theorem sum_heatMaxPotential_fderiv_single {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin K)) :
    ∑ i : Fin K, fderiv ℝ (heatMaxPotential σ t) x (EuclideanSpace.single i (1 : ℝ)) = 1 := by
  have hd : HasDerivAt (fun c : ℝ ↦ heatMaxPotential σ t (x + c • onesVec K))
      (fderiv ℝ (heatMaxPotential σ t) x (onesVec K)) 0 := by
    have hfd : HasFDerivAt (heatMaxPotential σ t)
        (fderiv ℝ (heatMaxPotential σ t) x) (x + (0 : ℝ) • onesVec K) := by
      simpa using ((contDiff_heatMaxPotential (K := K) hK hσ ht).differentiable
        (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun c : ℝ ↦ x + c • onesVec K) (onesVec K) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (onesVec K) |>.const_add x
    exact hfd.comp_hasDerivAt (0 : ℝ) hl
  have hconst : (fun c : ℝ ↦ heatMaxPotential σ t (x + c • onesVec K)) =
      fun c ↦ heatMaxPotential σ t x + c :=
    funext fun c ↦ heatMaxPotential_add_smul_ones hK hσ t c x
  have hd' : HasDerivAt (fun c : ℝ ↦ heatMaxPotential σ t x + c) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (heatMaxPotential σ t x)
  rw [hconst] at hd
  have heq := hd.unique hd'
  nth_rw 2 [← heq]
  dsimp only [onesVec]
  rw [map_sum]

private noncomputable def slabChartEquiv {n : ℕ} (i : Fin (n + 1)) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

private noncomputable def slabChart {n : ℕ} (i : Fin (n + 1)) (z : ℝ × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  slabChartEquiv i z

private lemma continuous_slabChart {n : ℕ} (i : Fin (n + 1)) : Continuous (slabChart i) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp (continuous_pi fun m ↦ ?_)
  rcases eq_or_ne m i with rfl | hm
  · exact continuous_fst.congr fun z ↦ by simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
    exact ((continuous_apply j).comp continuous_snd).congr fun z ↦ by simp

private lemma measurePreserving_slabChart {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (slabChart i) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i).symm
  exact (PiLp.volume_preserving_toLp (Fin (n + 1))).comp h1

private lemma fderiv_heatMaxPotential_single_eq_integral {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : t < 1) (y : EuclideanSpace ℝ (Fin (n + 1))) (l : Fin (n + 1))
    (hne : (Finset.univ.erase l).Nonempty) :
    fderiv ℝ (heatMaxPotential σ t) y (EuclideanSpace.single l (1 : ℝ)) =
      ∫ v : EuclideanSpace ℝ (Fin (n + 1)),
        TauCeti.heatKernel (σ * (1 - t) / 2) v *
          if (Finset.univ.erase l).sup' hne (fun m ↦ y m - v m) < y l - v l then 1 else 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let s := σ * (1 - t) / 2
  have hs : 0 < s := mul_pos (mul_pos hσ (sub_pos.mpr ht)) (by norm_num)
  let e_l := EuclideanSpace.single l (1 : ℝ)
  let M : E → E → ℝ := fun z v ↦ (Finset.univ.erase l).sup' hne (fun m ↦ z m - v m)
  have hM_cont : Continuous (M y) :=
    Continuous.finset_sup'_apply hne fun m _ ↦
      continuous_const.sub (EuclideanSpace.proj m).continuous
  have hnull : volume {v : E | y l - v l = M y v} = 0 := by
    let H : Set E := {v : E | y l - v l = M y v}
    have hH_meas : MeasurableSet H :=
      (isClosed_eq (continuous_const.sub (EuclideanSpace.proj l).continuous) hM_cont).measurableSet
    rw [← (measurePreserving_slabChart l).measure_preimage hH_meas.nullMeasurableSet]
    have hpre_meas : MeasurableSet (slabChart l ⁻¹' H) :=
      hH_meas.preimage (measurePreserving_slabChart l).measurable
    rw [Measure.prod_apply_symm hpre_meas]
    have hsec : ∀ w : Fin n → ℝ, volume ((fun r : ℝ ↦ (r, w)) ⁻¹' (slabChart l ⁻¹' H)) = 0 :=
      fun w ↦ by
        have heq : (fun r : ℝ ↦ (r, w)) ⁻¹' (slabChart l ⁻¹' H) =
            {y l - M y (slabChart l (0, w))} := by
          ext r
          simp only [Set.mem_preimage, H, Set.mem_singleton_iff]
          have hrl : (slabChart l (r, w)) l = r := by
            dsimp only [slabChart, slabChartEquiv]; simp [MeasurableEquiv.toLp_apply]
          have hMw : M y (slabChart l (r, w)) = M y (slabChart l (0, w)) := by
            refine Finset.sup'_congr (H := hne) rfl fun m hm ↦ ?_
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hm)
            dsimp only [slabChart, slabChartEquiv]; simp [MeasurableEquiv.toLp_apply]
          change y l - (slabChart l (r, w)) l = M y (slabChart l (r, w)) ↔ _
          rw [hrl, hMw]; constructor <;> intro h <;> linarith
        rw [heq, Real.volume_singleton]
    simp_rw [hsec]; simp
  have hd : HasDerivAt (fun h : ℝ ↦ heatMaxPotential σ t (y + h • e_l))
      (fderiv ℝ (heatMaxPotential σ t) y e_l) 0 := by
    have hfd : HasFDerivAt (heatMaxPotential σ t)
        (fderiv ℝ (heatMaxPotential σ t) y) (y + (0 : ℝ) • e_l) := by
      simpa using ((contDiff_heatMaxPotential (K := n + 1) (Nat.succ_pos n) hσ ht).differentiable
        (by simp) y).hasFDerivAt
    have hl : HasDerivAt (fun h : ℝ ↦ y + h • e_l) e_l (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_l |>.const_add y
    exact hfd.comp_hasDerivAt (0 : ℝ) hl
  have hslope_eq : ∀ h > 0, slope (fun h ↦ heatMaxPotential σ t (y + h • e_l)) 0 h =
      ∫ v : E, TauCeti.heatKernel s v * ((maxCoord (Nat.succ_pos n) (y + h • e_l - v) -
        maxCoord (Nat.succ_pos n) (y - v)) / h) := by
    intro h _
    rw [slope_def_field, zero_smul, add_zero, sub_zero,
      heatMaxPotential_lt_one_maxCoord (Nat.succ_pos n) ht,
      heatMaxPotential_lt_one_maxCoord (Nat.succ_pos n) ht,
      ← integral_sub (integrable_heatKernel_mul_maxCoord (Nat.succ_pos n) hs (y + h • e_l))
        (integrable_heatKernel_mul_maxCoord (Nat.succ_pos n) hs y),
      ← integral_div]
    exact integral_congr_ae (.of_forall fun v ↦ by ring)
  have h_ae : ∀ᵐ v ∂volume, Tendsto (fun h : ℝ ↦ TauCeti.heatKernel s v *
      ((maxCoord (Nat.succ_pos n) (y + h • e_l - v) - maxCoord (Nat.succ_pos n) (y - v)) / h))
      (𝓝[>] 0) (𝓝 (TauCeti.heatKernel s v * if M y v < y l - v l then 1 else 0)) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with v hv
    have hne_v : y l - v l ≠ M y v := hv
    have hmax_v : ∀ h : ℝ, maxCoord (Nat.succ_pos n) (y + h • e_l - v) =
        max (y l - v l + h) (M y v) := fun h ↦ by
      refine le_antisymm (Finset.sup'_le _ _ fun m _ ↦ ?_)
        (max_le ?_ (Finset.sup'_le hne _ fun m hm ↦ ?_))
      · by_cases hml : m = l
        · subst hml
          simp only [e_l, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, mul_one]
          linarith [le_max_left (y m - v m + h) (M y v)]
        · have hmem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hml, Finset.mem_univ m⟩
          have heq : (y + h • e_l - v) m = y m - v m := by simp [e_l, hml]
          rw [heq]
          exact le_max_of_le_right (Finset.le_sup' (fun k ↦ y k - v k) hmem)
      · have hle := Finset.le_sup' (fun k ↦ (y + h • e_l - v) k) (Finset.mem_univ l)
        change _ ≤ maxCoord (Nat.succ_pos n) (y + h • e_l - v) at hle
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_l,
          PiLp.single_apply, ↓reduceIte, mul_one] at hle
        linarith
      · have hml := Finset.ne_of_mem_erase hm
        have hle := Finset.le_sup' (fun k ↦ (y + h • e_l - v) k) (Finset.mem_univ m)
        change _ ≤ maxCoord (Nat.succ_pos n) (y + h • e_l - v) at hle
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_l,
          PiLp.single_apply] at hle
        have hle' : y m - v m ≤ maxCoord (Nat.succ_pos n) (y + h • e_l - v) := by
          simpa [hml] using hle
        exact hle'
    have hmax_0 : maxCoord (Nat.succ_pos n) (y - v) = max (y l - v l) (M y v) := by
      simpa using hmax_v 0
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · have h0 : (M y v < y l - v l) = False := eq_false hlt.not_gt
      simp only [h0, ↓reduceIte, mul_zero]
      refine tendsto_const_nhds.congr' (Filter.eventually_of_mem
        (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun h hh ↦ ?_)
      dsimp only
      rw [hmax_v h, hmax_0, max_eq_right hlt.le, max_eq_right (by linarith [hh.2]), sub_self,
        zero_div, mul_zero]
    · have h1 : (M y v < y l - v l) = True := eq_true hgt
      simp only [h1, ↓reduceIte, mul_one]
      refine tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun h (hh : 0 < h) ↦ ?_)
      dsimp only
      rw [hmax_v h, hmax_0, max_eq_left hgt.le, max_eq_left (by linarith), add_sub_cancel_left,
        div_self hh.ne', mul_one]
  have hmeas_q : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun v : E ↦
      TauCeti.heatKernel s v * ((maxCoord (Nat.succ_pos n) (y + h • e_l - v) -
        maxCoord (Nat.succ_pos n) (y - v)) / h)) volume :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun h _ ↦
      ((TauCeti.contDiff_heatKernel (k := ⊤) s).continuous.mul
        ((((continuous_maxCoord (Nat.succ_pos n)).comp
          (continuous_const.sub continuous_id)).sub ((continuous_maxCoord (Nat.succ_pos n)).comp
            (continuous_const.sub continuous_id))).div_const h)).aestronglyMeasurable
  have hbound_q : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂volume,
      ‖TauCeti.heatKernel s v * ((maxCoord (Nat.succ_pos n) (y + h • e_l - v) -
        maxCoord (Nat.succ_pos n) (y - v)) / h)‖ ≤ TauCeti.heatKernel s v := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ .of_forall fun v ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs v)]
    refine mul_le_of_le_one_right (TauCeti.heatKernel_pos hs v).le ?_
    rw [abs_div, abs_of_pos hh, div_le_one hh]
    have hlip := maxCoord_sub_abs_le (Nat.succ_pos n) (y + h • e_l - v) (y - v)
    have hnorm : ‖(y + h • e_l - v) - (y - v)‖ = h := by
      rw [show (y + h • e_l - v) - (y - v) = h • e_l by abel, norm_smul,
        Real.norm_of_nonneg hh.le, PiLp.norm_single, norm_one, mul_one]
    exact hlip.trans_eq hnorm
  have htend_int := tendsto_integral_filter_of_dominated_convergence (bound := TauCeti.heatKernel s)
    hmeas_q hbound_q (TauCeti.integrable_heatKernel hs) h_ae
  have htend_slope : Tendsto (fun h ↦ ∫ v : E, TauCeti.heatKernel s v *
      ((maxCoord (Nat.succ_pos n) (y + h • e_l - v) - maxCoord (Nat.succ_pos n) (y - v)) / h))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (heatMaxPotential σ t) y e_l)) := by
    refine hd.tendsto_slope_zero_right.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
      fun h hh ↦ ?_)
    dsimp only
    rw [← hslope_eq h hh, slope_def_field, zero_add, zero_smul, sub_zero, smul_eq_mul,
      div_eq_inv_mul]
  exact tendsto_nhds_unique htend_slope htend_int

/-- Strict off-diagonal negativity of the spatial Hessian: for `K ≥ 2`, `t < 1`, and `l ≠ k`,
`∂²_{lk} φ_σ(t, x) < 0`. -/
theorem heatMaxPotential_hessian_off_diag_neg {K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin K)) {l k : Fin K} (hlk : l ≠ k) :
    fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x
      (EuclideanSpace.single l (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) < 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let s := σ * (1 - t) / 2
  have hs : 0 < s := mul_pos (mul_pos hσ (sub_pos.mpr ht)) (by norm_num)
  have hne : (Finset.univ.erase l).Nonempty :=
    ⟨k, Finset.mem_erase.mpr ⟨hlk.symm, Finset.mem_univ k⟩⟩
  let M : E → E → ℝ := fun z v ↦ (Finset.univ.erase l).sup' hne (fun m ↦ z m - v m)
  let φ_l : E → ℝ := fun z ↦ fderiv ℝ (heatMaxPotential σ t) z (EuclideanSpace.single l (1 : ℝ))
  let e_k := EuclideanSpace.single k (1 : ℝ)
  have hcd2 : ContDiff ℝ ∞ (heatMaxPotential (K := n + 1) σ t) :=
    contDiff_heatMaxPotential (Nat.succ_pos n) hσ ht
  have hsymm : fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x (EuclideanSpace.single l 1) e_k =
      fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x e_k (EuclideanSpace.single l 1) :=
    (hcd2.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hφ_deriv : HasDerivAt (fun h : ℝ ↦ φ_l (x + h • e_k))
      (fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x (EuclideanSpace.single l 1) e_k) 0 := by
    have hfd := ((hcd2.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt
    have hfd_l : HasFDerivAt φ_l ((fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x).flip
        (EuclideanSpace.single l 1)) (x + (0 : ℝ) • e_k) := by
      simpa using hfd.clm_apply (hasFDerivAt_const (EuclideanSpace.single l (1 : ℝ)) x)
    have hl : HasDerivAt (fun h : ℝ ↦ x + h • e_k) e_k (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e_k |>.const_add x
    simpa [φ_l, hsymm, Function.comp_def] using hfd_l.comp_hasDerivAt (0 : ℝ) hl
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hlk.symm
  let w₀ : Fin n → ℝ := fun j ↦ if j = j₀ then x k - 1 else x (l.succAbove j)
  let B : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ Set.Icc (w₀ j - 1 / 4) (w₀ j + 1 / 4)
  let K_box : Set (ℝ × (Fin n → ℝ)) := Set.Icc (x l - 9 / 4) (x l - 3 / 4) ×ˢ B
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_compact : IsCompact K_box := isCompact_Icc.prod hB_compact
  have hK_ne : K_box.Nonempty := ⟨(x l - 1, w₀), ⟨by linarith, by linarith⟩,
    fun j _ ↦ ⟨by linarith, by linarith⟩⟩
  have hkern_cont : Continuous fun p : ℝ × (Fin n → ℝ) ↦ TauCeti.heatKernel s (slabChart l p) :=
    (TauCeti.contDiff_heatKernel (k := ⊤) s).continuous.comp (continuous_slabChart l)
  obtain ⟨p₀, _, hp₀_min⟩ := hK_compact.exists_isMinOn hK_ne hkern_cont.continuousOn
  let c : ℝ := TauCeti.heatKernel s (slabChart l p₀)
  have hc : 0 < c := TauCeti.heatKernel_pos hs _
  have hlower : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      c * (1 / 2 : ℝ) ^ n ≤ -slope (fun r ↦ φ_l (x + r • e_k)) 0 h := by
    intro h hh
    have hh0 : 0 < h := hh.1
    let g_h : E → ℝ := fun v ↦
      TauCeti.heatKernel s v *
        ((if M x v < x l - v l then 1 else 0) -
          (if M (x + h • e_k) v < (x + h • e_k) l - v l then 1 else 0))
    have hM_meas (z : E) : Measurable (fun v : E ↦ if M z v < z l - v l then (1 : ℝ) else 0) :=
      Measurable.ite (isOpen_lt (Continuous.finset_sup'_apply hne fun m _ ↦
        continuous_const.sub (EuclideanSpace.proj m).continuous)
        (continuous_const.sub (EuclideanSpace.proj l).continuous)).measurableSet
        measurable_const measurable_const
    have hint_ind (z : E) : Integrable (fun v : E ↦
        TauCeti.heatKernel s v * if M z v < z l - v l then (1 : ℝ) else 0) volume := by
      refine (TauCeti.integrable_heatKernel hs).mono'
        (((TauCeti.contDiff_heatKernel (k := ⊤) s).continuous.measurable.mul
          (hM_meas z)).aestronglyMeasurable) (.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs v)]
      split_ifs <;> simp [(TauCeti.heatKernel_pos hs v).le]
    have hdiff_int : φ_l x - φ_l (x + h • e_k) = ∫ v : E, g_h v := by
      dsimp only [φ_l]
      rw [fderiv_heatMaxPotential_single_eq_integral hσ ht x l hne,
        fderiv_heatMaxPotential_single_eq_integral hσ ht (x + h • e_k) l hne,
        ← integral_sub (hint_ind x) (hint_ind (x + h • e_k))]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [g_h, mul_sub]
    have hg_nonneg : ∀ v : E, 0 ≤ g_h v := fun v ↦ by
      have hxl : (x + h • e_k) l = x l := by simp [e_k, hlk.symm]
      have hM_le : M x v ≤ M (x + h • e_k) v := by
        refine Finset.sup'_le hne _ fun m hm ↦ ?_
        have hm' : x m - v m ≤ (x + h • e_k) m - v m := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_k, PiLp.single_apply]
          split_ifs <;> linarith
        exact hm'.trans (Finset.le_sup' (fun j ↦ (x + h • e_k) j - v j) hm)
      refine mul_nonneg (TauCeti.heatKernel_pos hs v).le ?_
      rw [hxl]
      split_ifs with h1 h2 h2 <;> linarith
    have hint_g : Integrable g_h volume := by
      have hsub := (hint_ind x).sub (hint_ind (x + h • e_k))
      exact hsub.congr (.of_forall fun v ↦ by simp [g_h, mul_sub])
    have hg_slab : ∫ v : E, g_h v =
        ∫ p : ℝ × (Fin n → ℝ), g_h (slabChart l p) ∂(volume.prod volume) :=
      ((measurePreserving_slabChart l).integral_comp
        (slabChartEquiv l).measurableEmbedding g_h).symm
    let t₀ : (Fin n → ℝ) → ℝ := fun w ↦ x l - (x k - w j₀)
    let S_box : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ∈ B ∧ p.1 ∈ Set.Ico (t₀ p.2 - h) (t₀ p.2)}
    have ht₀_cont : Continuous t₀ :=
      continuous_const.sub (continuous_const.sub (continuous_apply j₀))
    have hS_meas : MeasurableSet S_box := by
      have hB_meas : MeasurableSet B := hB_compact.measurableSet
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ B} := hB_meas.preimage measurable_snd
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | t₀ p.2 - h ≤ p.1} :=
        (isClosed_le (ht₀_cont.comp continuous_snd |>.sub continuous_const)
          continuous_fst).measurableSet
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 < t₀ p.2} :=
        (isOpen_lt continuous_fst (ht₀_cont.comp continuous_snd)).measurableSet
      exact h1.inter (h2.inter h3)
    have hS_sub : S_box ⊆ K_box := by
      rintro ⟨r, w⟩ ⟨hwB, hr1, hr2⟩
      have hwj : w j₀ ∈ Set.Icc (w₀ j₀ - 1 / 4) (w₀ j₀ + 1 / 4) := hwB j₀ (mem_univ _)
      have hw0 : w₀ j₀ = x k - 1 := by simp [w₀]
      rw [hw0] at hwj
      have ht₀_bd : x l - 5 / 4 ≤ t₀ w ∧ t₀ w ≤ x l - 3 / 4 := by
        dsimp only [t₀]; constructor <;> linarith [hwj.1, hwj.2]
      exact ⟨⟨by linarith [hh.2], by linarith⟩, hwB⟩
    have hS_val : ∀ p ∈ S_box, c ≤ g_h (slabChart l p) := by
      rintro ⟨r, w⟩ hpS
      have hmin : c ≤ TauCeti.heatKernel s (slabChart l (r, w)) := hp₀_min (hS_sub hpS)
      rcases hpS with ⟨hwB, hr1, hr2⟩
      have hw0 : w₀ j₀ = x k - 1 := by simp [w₀]
      have hwj : w j₀ ∈ Set.Icc (x k - 1 - 1 / 4) (x k - 1 + 1 / 4) := by
        simpa [hw0] using hwB j₀ (mem_univ _)
      have hvl : (slabChart l (r, w)) l = r := by
        dsimp only [slabChart, slabChartEquiv]; simp [MeasurableEquiv.toLp_apply]
      have hvk : (slabChart l (r, w)) k = w j₀ := by
        rw [← hj₀]; dsimp only [slabChart, slabChartEquiv]; simp [MeasurableEquiv.toLp_apply]
      have hlt_M : M x (slabChart l (r, w)) < x l - (slabChart l (r, w)) l := by
        rw [hvl]
        refine (Finset.sup'_lt_iff hne).mpr fun m hm ↦ ?_
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hm)
        have hvm : slabChart l (r, w) (l.succAbove j) = w j := by
          dsimp only [slabChart, slabChartEquiv]; simp [MeasurableEquiv.toLp_apply]
        rw [hvm]
        by_cases hjj : j = j₀
        · subst hjj; rw [hj₀]; dsimp only [t₀] at hr2; linarith
        · have hwjm := hwB j (mem_univ _)
          dsimp only at hwjm
          have hw0j : w₀ j = x (l.succAbove j) := by simp [w₀, hjj]
          rw [hw0j] at hwjm
          dsimp only [t₀] at hr2
          linarith [hwjm.1, hwjm.2, hwj.1, hwj.2]
      have hge_M : (x + h • e_k) l - (slabChart l (r, w)) l ≤
          M (x + h • e_k) (slabChart l (r, w)) := by
        have hxl : (x + h • e_k) l = x l := by simp [e_k, hlk.symm]
        have hxk : (x + h • e_k) k = x k + h := by simp [e_k]
        have hk_mem : k ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlk.symm, Finset.mem_univ k⟩
        have hle_k := Finset.le_sup' (fun m ↦ (x + h • e_k) m - slabChart l (r, w) m) hk_mem
        rw [hxl, hvl]; dsimp only [t₀] at hr1; linarith [hxk, hvk]
      have h1 : M x (slabChart l (r, w)) < x l - (slabChart l (r, w)) l := hlt_M
      have h2 : ¬ (M (x + h • e_k) (slabChart l (r, w)) <
          (x + h • e_k) l - (slabChart l (r, w)) l) := not_lt.mpr hge_M
      simpa only [g_h, h1, h2, ↓reduceIte, sub_zero, mul_one] using hmin
    have hS_vol : (volume.prod volume) S_box = ENNReal.ofReal h * (ENNReal.ofReal (1 / 2)) ^ n := by
      rw [Measure.prod_apply_symm hS_meas]
      have hsec : ∀ w : Fin n → ℝ, volume ((fun r : ℝ ↦ (r, w)) ⁻¹' S_box) =
          B.indicator (fun _ ↦ ENNReal.ofReal h) w := fun w ↦ by
        by_cases hw : w ∈ B
        · have heq : (fun r : ℝ ↦ (r, w)) ⁻¹' S_box = Set.Ico (t₀ w - h) (t₀ w) := by
            ext r; simp [S_box, hw]
          rw [heq, Real.volume_Ico, Set.indicator_of_mem hw, sub_sub_cancel]
        · have heq : (fun r : ℝ ↦ (r, w)) ⁻¹' S_box = ∅ := by
            ext r; simp [S_box, hw]
          rw [heq, measure_empty, Set.indicator_of_notMem hw]
      simp_rw [hsec]
      rw [lintegral_indicator hB_compact.measurableSet, setLIntegral_const]
      have hB_vol : (volume : Measure (Fin n → ℝ)) B = (ENNReal.ofReal (1 / 2)) ^ n := by
        rw [volume_pi, Measure.pi_pi]
        have hterm : ∀ j : Fin n, (volume : Measure ℝ)
            (Set.Icc (w₀ j - 1 / 4) (w₀ j + 1 / 4)) = ENNReal.ofReal (1 / 2) := fun j ↦ by
          rw [Real.volume_Icc]; ring_nf
        simp_rw [hterm]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hB_vol, mul_comm]
    have hS_lt : (volume.prod volume) S_box < ⊤ := by
      rw [hS_vol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    have hS_real : (volume.prod volume).real S_box = h * (1 / 2 : ℝ) ^ n := by
      rw [Measure.real, hS_vol, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hh0.le, ENNReal.toReal_ofReal (by norm_num)]
    have hint_g_slab : Integrable (fun p ↦ g_h (slabChart l p)) (volume.prod volume) :=
      ((measurePreserving_slabChart l).integrable_comp_emb
        (slabChartEquiv l).measurableEmbedding).mpr hint_g
    have hint_on_c : IntegrableOn (fun _ : ℝ × (Fin n → ℝ) ↦ c) S_box (volume.prod volume) :=
      integrableOn_const hS_lt.ne
    have hmono1 : (volume.prod volume).real S_box * c ≤
        ∫ p in S_box, g_h (slabChart l p) ∂(volume.prod volume) := by
      have hs' := setIntegral_mono_on hint_on_c hint_g_slab.integrableOn hS_meas hS_val
      simpa [setIntegral_const, smul_eq_mul] using hs'
    have hmono2 : ∫ p in S_box, g_h (slabChart l p) ∂(volume.prod volume) ≤
        ∫ p, g_h (slabChart l p) ∂(volume.prod volume) :=
      setIntegral_le_integral hint_g_slab (.of_forall fun p ↦ hg_nonneg _)
    have hslope_neg : -slope (fun r ↦ φ_l (x + r • e_k)) 0 h = (φ_l x - φ_l (x + h • e_k)) / h := by
      rw [slope_def_field, zero_smul, add_zero, sub_zero]; ring
    rw [hslope_neg, hdiff_int, hg_slab, le_div_iff₀ hh0]
    have htot := hmono1.trans hmono2
    rw [hS_real] at htot
    linarith
  have htend_neg : Tendsto (fun h : ℝ ↦ -slope (fun r ↦ φ_l (x + r • e_k)) 0 h) (𝓝[>] (0 : ℝ))
      (𝓝 (-fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x (EuclideanSpace.single l 1) e_k)) := by
    refine hφ_deriv.tendsto_slope_zero_right.neg.congr' (Filter.eventually_of_mem
      self_mem_nhdsWithin fun h (_ : 0 < h) ↦ ?_)
    dsimp only
    rw [slope_def_field, zero_add, zero_smul, add_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
  have hge := ge_of_tendsto htend_neg (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hlower)
  have hpos : 0 < c * (1 / 2 : ℝ) ^ n := mul_pos hc (pow_pos (by norm_num) n)
  linarith

/-- Strict diagonal positivity of the spatial Hessian: for `K ≥ 2` and `t < 1`,
`0 < ∂²_{ll} φ_σ(t, x)`. -/
theorem heatMaxPotential_hessian_diag_pos {K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : t < 1) (x : EuclideanSpace ℝ (Fin K)) (l : Fin K) :
    0 < fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x
      (EuclideanSpace.single l (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  have hcd2 : ContDiff ℝ ∞ (heatMaxPotential (K := K) σ t) :=
    contDiff_heatMaxPotential (by omega) hσ ht
  have hsum_const : (fun y : EuclideanSpace ℝ (Fin K) ↦
      ∑ i : Fin K, fderiv ℝ (heatMaxPotential σ t) y (EuclideanSpace.single i (1 : ℝ))) =
      fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ sum_heatMaxPotential_fderiv_single (by omega) hσ ht y
  have hfd_sum : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin K) ↦
      ∑ i : Fin K, fderiv ℝ (heatMaxPotential σ t) y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single l (1 : ℝ)) = 0 := by
    rw [hsum_const]; simp
  have hfd_lin : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin K) ↦
      ∑ i : Fin K, fderiv ℝ (heatMaxPotential σ t) y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single l (1 : ℝ)) =
      ∑ i : Fin K, fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x
        (EuclideanSpace.single l (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
    have hdiff : ∀ i : Fin K, DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (heatMaxPotential σ t) y (EuclideanSpace.single i (1 : ℝ))) x :=
      fun i ↦ ((hcd2.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).clm_apply
        (differentiableAt_const _)
    rw [fderiv_fun_sum fun i _ ↦ hdiff i, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd_i := ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      ((hcd2.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
    have hfd_eq : (fun y : EuclideanSpace ℝ (Fin K) ↦
          fderiv ℝ (heatMaxPotential σ t) y (EuclideanSpace.single i (1 : ℝ))) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
          fderiv ℝ (heatMaxPotential σ t) := rfl
    rw [hfd_eq, hfd_i]
    rfl
  rw [hfd_lin, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hfd_sum
  have hother : ∃ k : Fin K, k ≠ l := by
    rcases eq_or_ne l ⟨0, by omega⟩ with rfl | hl
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, hl.symm⟩
  obtain ⟨k, hkl⟩ := hother
  have hsum_neg : ∑ i ∈ Finset.univ.erase l,
      fderiv ℝ (fderiv ℝ (heatMaxPotential σ t)) x
        (EuclideanSpace.single l (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) < 0 :=
    Finset.sum_neg (fun i hi ↦ heatMaxPotential_hessian_off_diag_neg hK hσ ht x
      (Finset.ne_of_mem_erase hi).symm) ⟨k, Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩⟩
  linarith

/-! ### Sharp values at `(0, 0)`: Gaussian bridge, Jensen upper bound, Orabona–Pál lower bound -/

/-- Exact value at `(0, 0)`: `heatMaxPotential σ 0 0` equals `√σ` times the expected maximum of
`K` i.i.d. standard Gaussian random variables. -/
theorem heatMaxPotential_zero_zero_eq_sqrt_mul_integral_sup'_pi_gaussianReal
    {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    heatMaxPotential σ 0 (0 : EuclideanSpace ℝ (Fin K)) =
      Real.sqrt σ * ∫ g : Fin K → ℝ, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ g
        ∂(Measure.pi fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1) := by
  let E := EuclideanSpace ℝ (Fin K)
  have hs : 0 < σ / 2 := by positivity
  rw [heatMaxPotential_lt_one_maxCoord hK zero_lt_one 0, show σ * (1 - 0) / 2 = σ / 2 by ring]
  have hneg : (∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK (0 - y)) =
      ∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK y := by
    simp_rw [zero_sub]
    rw [← MeasureTheory.integral_neg_eq_self
      (fun y : E ↦ TauCeti.heatKernel (σ / 2) y * maxCoord hK (-y)) volume]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [TauCeti.heatKernel_neg]
  rw [hneg]
  have hscale : (∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK y) =
      Real.sqrt σ * ∫ z : E,
        ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) * maxCoord hK z := by
    have hch := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure E))
      (fun z : E ↦ ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) *
        maxCoord hK z) (Real.sqrt_nonneg σ)
    have hrhs : (Real.sqrt σ)⁻¹ ^ Module.finrank ℝ E •
        ∫ y : E, ((2 * Real.pi) ^ (-(K : ℝ) / 2) *
          Real.exp (-‖(Real.sqrt σ)⁻¹ • y‖ ^ 2 / 2)) * maxCoord hK ((Real.sqrt σ)⁻¹ • y) =
        (Real.sqrt σ)⁻¹ * ∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK y := by
      rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hrank : Module.finrank ℝ E = K := finrank_euclideanSpace_fin
      have hnorm : ‖(Real.sqrt σ)⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / σ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg σ), mul_pow, inv_pow,
          Real.sq_sqrt hσ.le]
        ring
      have hconst : (Real.sqrt σ)⁻¹ ^ K * (2 * Real.pi) ^ (-(K : ℝ) / 2) =
          (4 * Real.pi * (σ / 2)) ^ (-(K : ℝ) / 2) := by
        rw [← Real.rpow_natCast, Real.inv_rpow (Real.sqrt_nonneg σ), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hσ.le, ← Real.rpow_neg hσ.le,
          show -((1 / 2 : ℝ) * K) = -(K : ℝ) / 2 by ring,
          ← Real.mul_rpow hσ.le (by positivity)]
        congr 1; ring
      dsimp only
      rw [hrank, hnorm, maxCoord_smul_nonneg hK (inv_nonneg.mpr (Real.sqrt_nonneg σ)),
        TauCeti.heatKernel_apply, hrank]
      calc (Real.sqrt σ)⁻¹ ^ K *
            ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 / σ) / 2) *
              ((Real.sqrt σ)⁻¹ * maxCoord hK y))
          = (Real.sqrt σ)⁻¹ * ((Real.sqrt σ)⁻¹ ^ K * (2 * Real.pi) ^ (-(K : ℝ) / 2) *
              Real.exp (-‖y‖ ^ 2 / (4 * (σ / 2))) * maxCoord hK y) := by
              rw [show -(‖y‖ ^ 2 / σ) / 2 = -‖y‖ ^ 2 / (4 * (σ / 2)) by ring]; ring
        _ = _ := by rw [hconst]
    have hsqrt_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    have hcancel : (Real.sqrt σ)⁻¹ ^ Module.finrank ℝ E • (Real.sqrt σ) ^ Module.finrank ℝ E •
        ∫ z : E, ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) * maxCoord hK z =
        ∫ z : E, ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) * maxCoord hK z := by
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hsqrt_ne, one_pow, one_smul]
    have hmain : ∫ z : E, ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) *
          maxCoord hK z =
        (Real.sqrt σ)⁻¹ * ∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK y := by
      rw [← hcancel, ← hch]; exact hrhs
    calc ∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK y
        = Real.sqrt σ * ((Real.sqrt σ)⁻¹ *
            ∫ y : E, TauCeti.heatKernel (σ / 2) y * maxCoord hK y) := by field_simp
      _ = _ := by rw [← hmain]
  have hstd : (∫ z : E, ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) *
        maxCoord hK z) =
      ∫ g : Fin K → ℝ, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ g
        ∂(Measure.pi fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1) := by
    have hdens := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin K)
    have hcont : Continuous fun z : E ↦
        (2 * Real.pi) ^ (-(Fintype.card (Fin K) : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
      fun_prop
    have hmeas_dens : Measurable fun x : E ↦ ENNReal.ofReal
        ((2 * Real.pi) ^ (-(Fintype.card (Fin K) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) :=
      ENNReal.measurable_ofReal.comp hcont.measurable
    have hstd_eq : (∫ z : E, maxCoord hK z ∂(ProbabilityTheory.stdGaussian E)) =
        ∫ z : E, ((2 * Real.pi) ^ (-(K : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) *
          maxCoord hK z := by
      rw [hdens, integral_withDensity_eq_integral_toReal_smul hmeas_dens
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Fintype.card_fin]
    rw [← hstd_eq]
    have hmeas : Measurable (WithLp.toLp 2 : (Fin K → ℝ) → E) := by fun_prop
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin K),
      integral_map hmeas.aemeasurable (continuous_maxCoord hK).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun g ↦ rfl)
  rw [hscale, hstd]

/-- Jensen's inequality upper bound: `heatMaxPotential 1 0 0 ≤ √(2 log K)` for `0 < K`. -/
theorem heatMaxPotential_one_zero_zero_le_sqrt_two_log {K : ℕ} (hK : 0 < K) :
    heatMaxPotential 1 0 (0 : EuclideanSpace ℝ (Fin K)) ≤ Real.sqrt (2 * Real.log K) := by
  rw [heatMaxPotential_zero_zero_eq_sqrt_mul_integral_sup'_pi_gaussianReal hK one_pos,
    Real.sqrt_one, one_mul]
  let μ : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1
  let Z : (Fin K → ℝ) → ℝ := fun g ↦ Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ g
  have hZ_int : Integrable Z μ := by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact ProbabilityTheory.integrable_sup'_pi_gaussianReal
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
  · subst hK1
    rw [ProbabilityTheory.integral_sup'_pi_gaussianReal_eq_zero_of_subsingleton]
    positivity
  · set t := Real.sqrt (2 * Real.log K)
    have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hcomp_int (i : Fin K) : Integrable (fun g : Fin K → ℝ ↦ Real.exp (t * g i)) μ :=
      MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1)
        (f := fun r : ℝ ↦ Real.exp (t * r))
        (ProbabilityTheory.integrable_exp_mul_gaussianReal t)
    have hexp_int : Integrable (fun g : Fin K → ℝ ↦ Real.exp (t * Z g)) μ := by
      refine (integrable_finsetSum Finset.univ fun i _ ↦ hcomp_int i).mono'
        (by fun_prop) (.of_forall fun g ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ g
      change Z g = g i₀ at hi₀
      rw [hi₀]
      exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * g i))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have hjensen : Real.exp (t * ∫ g, Z g ∂μ) ≤ ∫ g, Real.exp (t * Z g) ∂μ := by
      have hconv := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (by simp) (hZ_int.const_mul t) hexp_int
      simpa [integral_const_mul] using hconv
    have hsum_le : ∫ g, Real.exp (t * Z g) ∂μ ≤ (K : ℝ) * Real.exp (t ^ 2 / 2) := by
      calc ∫ g, Real.exp (t * Z g) ∂μ
          ≤ ∫ g, ∑ i : Fin K, Real.exp (t * g i) ∂μ := by
            refine integral_mono hexp_int (integrable_finsetSum Finset.univ fun i _ ↦ hcomp_int i)
              fun g ↦ ?_
            obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ g
            change Z g = g i₀ at hi₀
            rw [hi₀]
            exact Finset.single_le_sum (f := fun i ↦ Real.exp (t * g i))
              (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
        _ = ∑ i : Fin K, ∫ g, Real.exp (t * g i) ∂μ :=
            integral_finsetSum Finset.univ fun i _ ↦ hcomp_int i
        _ = ∑ _ : Fin K, Real.exp (t ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [MeasureTheory.integral_comp_eval
              (μ := fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1)
              (f := fun r : ℝ ↦ Real.exp (t * r)) (by fun_prop)]
            simpa [ProbabilityTheory.mgf] using
              congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
        _ = (K : ℝ) * Real.exp (t ^ 2 / 2) := by simp
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hlog_bound : t * ∫ g, Z g ∂μ ≤ Real.log K + t ^ 2 / 2 := by
      rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hK_pos]
      exact hjensen.trans hsum_le
    have hsq : t ^ 2 / 2 = Real.log K := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hfinal : t * ∫ g, Z g ∂μ ≤ t ^ 2 := by linarith
    exact le_of_mul_le_mul_left (by simpa [sq] using hfinal) ht

/-- Orabona–Pál lower bound: `0.065 * √(log K) - 0.35 ≤ heatMaxPotential (1 / 4) 0 0` for
`0 < K`. -/
theorem le_heatMaxPotential_quarter_zero_zero {K : ℕ} (hK : 0 < K) :
    0.065 * Real.sqrt (Real.log K) - 0.35 ≤
      heatMaxPotential (1 / 4) 0 (0 : EuclideanSpace ℝ (Fin K)) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [heatMaxPotential_zero_zero_eq_sqrt_mul_integral_sup'_pi_gaussianReal hK (by positivity),
    show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring_nf]
  let E_Z : ℝ := ∫ g : Fin K → ℝ, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ g
    ∂(Measure.pi fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1)
  change 0.065 * Real.sqrt (Real.log K) - 0.35 ≤ (1 / 2) * E_Z
  suffices h : 0.13 * Real.sqrt (Real.log K) - 0.7 ≤ E_Z by linarith
  by_cases hL : Real.log K ≤ 28
  · have hnonneg : 0 ≤ E_Z := ProbabilityTheory.integral_sup'_pi_gaussianReal_nonneg
    have hsq : (0.13 * Real.sqrt (Real.log K)) ^ 2 < (0.7 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hK))]
      nlinarith
    have hlt : 0.13 * Real.sqrt (Real.log K) < 0.7 := by
      nlinarith [Real.sqrt_nonneg (Real.log K)]
    linarith
  · rw [not_le] at hL
    set L := Real.log K
    set t := 0.5 * Real.sqrt L
    have ht_pos : 0 < t := by positivity
    have hK2 : 2 ≤ K := by
      by_contra hlt
      have h1 : K = 1 := by omega
      subst h1; simp [L] at hL; linarith
    have hmarkov := ProbabilityTheory.half_mul_one_sub_exp_le_integral_sup'_pi_gaussianReal
      (I := Fin K) ht_pos.le
    rw [Fintype.card_fin] at hmarkov
    have ht2 : t ^ 2 = L / 4 := by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hQ_ge : (12 / (7 * Real.sqrt L)) * (0.3989422804 : ℝ) * Real.exp (-L / 8) ≤
        ProbabilityTheory.gaussianQ t := by
      rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
      have hmills := ProbabilityTheory.sub_inv_cube_mul_gaussianPDFReal_le_one_sub_cdf ht_pos
      have hinv : 12 / (7 * Real.sqrt L) ≤ t⁻¹ - (t ^ 3)⁻¹ := by
        have h7 : 7 < t ^ 2 := by linarith
        have h1 : t⁻¹ - (t ^ 3)⁻¹ = t⁻¹ * (1 - (t ^ 2)⁻¹) := by field_simp
        have h2 : 6 / 7 ≤ 1 - (t ^ 2)⁻¹ := by
          have : (t ^ 2)⁻¹ ≤ 1 / 7 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) h7.le
          linarith
        rw [h1]
        calc 12 / (7 * Real.sqrt L) = t⁻¹ * (6 / 7) := by
              dsimp only [t]; field_simp; ring
          _ ≤ t⁻¹ * (1 - (t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht_pos.le)
      have hpdf : (0.3989422804 : ℝ) * Real.exp (-L / 8) ≤
          ProbabilityTheory.gaussianPDFReal 0 1 t := by
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, show -(t ^ 2) / 2 = -L / 8 by rw [ht2]; ring]
        gcongr
        exact Real.inv_sqrt_two_pi_gt.le
      have hnn1 : 0 ≤ (0.3989422804 : ℝ) * Real.exp (-L / 8) := by positivity
      have hnn2 : 0 ≤ t⁻¹ - (t ^ 3)⁻¹ := by
        have : 1 ≤ t ^ 2 := by linarith
        have : (t ^ 3)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos (by nlinarith)
        linarith
      rw [mul_assoc]
      exact (mul_le_mul hinv hpdf hnn1 hnn2).trans hmills
    have hKm1 : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
      have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      linarith
    have hX : 2 ≤ ((K - 1 : ℕ) : ℝ) * ProbabilityTheory.gaussianQ t := by
      have hexp_L : (K : ℝ) * Real.exp (-L / 8) = Real.exp (7 * L / 8) := by
        have hk0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        rw [show (K : ℝ) = Real.exp L from (Real.exp_log hk0).symm, ← Real.exp_add]
        congr 1; ring
      have hpoly : (7 * L / 8) ^ 2 / 2 ≤ Real.exp (7 * L / 8) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 7 * L / 8 by linarith) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      have hsqrt5 : 5 < Real.sqrt L := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      have hs0 : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith : 0 ≤ L)
      calc (2 : ℝ) ≤ (6 / 7) * 0.3989422804 * (49 / 128) * 28 * 5 := by norm_num
        _ ≤ (6 / 7) * 0.3989422804 * (49 / 128) * L * Real.sqrt L := by gcongr
        _ = (6 / 7) * 0.3989422804 * (49 / 128) * Real.sqrt L ^ 2 * Real.sqrt L := by
            rw [hsq]
        _ = (6 / (7 * Real.sqrt L)) * 0.3989422804 * ((7 * Real.sqrt L ^ 2 / 8) ^ 2 / 2) := by
            field_simp [hs0]; ring
        _ = (6 / (7 * Real.sqrt L)) * 0.3989422804 * ((7 * L / 8) ^ 2 / 2) := by
            rw [hsq]
        _ ≤ (6 / (7 * Real.sqrt L)) * 0.3989422804 * Real.exp (7 * L / 8) := by gcongr
        _ = ((K : ℝ) / 2) * ((12 / (7 * Real.sqrt L)) * 0.3989422804 * Real.exp (-L / 8)) := by
            rw [← hexp_L]; ring
        _ ≤ ((K - 1 : ℕ) : ℝ) * ProbabilityTheory.gaussianQ t :=
            mul_le_mul hKm1 hQ_ge (by positivity) (by positivity)
    have hexp_X : Real.exp (-((K - 1 : ℕ) : ℝ) * ProbabilityTheory.gaussianQ t) ≤ 1 / 5 := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ ((K - 1 : ℕ) : ℝ) *
        ProbabilityTheory.gaussianQ t) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have h5 : (5 : ℝ) ≤ Real.exp (((K - 1 : ℕ) : ℝ) * ProbabilityTheory.gaussianQ t) := by
        nlinarith
      rw [show -((K - 1 : ℕ) : ℝ) * ProbabilityTheory.gaussianQ t =
        -(((K - 1 : ℕ) : ℝ) * ProbabilityTheory.gaussianQ t) by ring, Real.exp_neg, one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h5
    have hE : (t / 2) * (4 / 5) ≤ E_Z :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hmarkov
    have h02 : 0.13 * Real.sqrt L - 0.7 ≤ (t / 2) * (4 / 5) := by
      dsimp only [t]
      nlinarith [Real.sqrt_nonneg L]
    exact h02.trans hE

end Papers.arxiv_2209_01256
