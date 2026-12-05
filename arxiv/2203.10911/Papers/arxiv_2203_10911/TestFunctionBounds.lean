module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Space-Time Cutoff Test Functions and Nonlinear Capacity Estimates

This module constructs the scaled space-time radial cutoff test functions $\varphi = \varphi_{R}$
on $\mathbb{R}^N \times \mathbb{R}$ used in the nonlinear capacity method for higher-order
evolution inequalities, establishes their support and derivative-vanishing properties on
$\mathbb{R}^N \times \mathbb{R}_+$, and proves the uniform $R$-scaling $L^\varsigma$ capacity
estimates for both time derivatives $\partial_t^i \varphi$ and iterated spatial Laplacians
$\Delta^m \varphi$.

## Main declarations

* `Papers.«arxiv-2203.10911».IsStandardRadialCutoff`,
  `Papers.«arxiv-2203.10911».isStandardRadialCutoff_def`,
  `Papers.«arxiv-2203.10911».isStandardRadialCutoff_iff`,
  `Papers.«arxiv-2203.10911».exists_isStandardRadialCutoff`:
  predicate characterizing standard smooth cutoffs $\varrho \in C^\infty_c(\mathbb{R})$ taking
  values in $[0, 1]$, equal to $1$ on $(-1, 1)$, and supported in $[-2, 2]$, together with an
  existence witness via `ContDiffBump (0 : ℝ)`.
* `Papers.«arxiv-2203.10911».scaledSpaceTimeTest`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest_apply`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest_nonneg`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest_le_one`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest_eq_one_of_mem`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest_eq_zero_of_norm_gt`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest_eq_zero_of_abs_gt`,
  `Papers.«arxiv-2203.10911».tsupport_scaledSpaceTimeTest_subset`: bundled test function
  $\varphi(x, t) = \varrho(\|x\| / R)^\kappa \varrho(t / R^\gamma)^\kappa$ in
  `𝓓(⊤, ℝ)` for $\kappa \ge 1$ and $R > 0$, with basic bounds and support inclusions.
* `Papers.«arxiv-2203.10911».iteratedDeriv_scaledSpaceTimeTest_zero`,
  `Papers.«arxiv-2203.10911».iteratedDeriv_scaledSpaceTimeTest_eq_zero_of_not_mem`,
  `Papers.«arxiv-2203.10911».iteratedLaplacian_scaledSpaceTimeTest_eq_zero_of_not_mem`: vanishing
  of $\partial_t^i \varphi(x, 0)$ for $i \ge 1$ and localization of the supports of
  $\partial_t^i \varphi$ ($t \ge 0$) and $\Delta^m \varphi$.
* `Papers.«arxiv-2203.10911».integrableOn_rpow_mul_iteratedDeriv`,
  `Papers.«arxiv-2203.10911».exists_integral_rpow_mul_iteratedDeriv_le`,
  `Papers.«arxiv-2203.10911».integrableOn_rpow_mul_iteratedLaplacian`,
  `Papers.«arxiv-2203.10911».exists_integral_rpow_mul_iteratedLaplacian_le`,
  `Papers.«arxiv-2203.10911».erratum_prop1_test_counterexample`: integrability and uniform capacity
  estimates on $\mathbb{R}^N \times (0, \infty)$ for
  $\varphi^{1 - \varsigma} |\partial_t^i \varphi|^\varsigma$ and
  $\varphi^{1 - \varsigma} |\Delta^m \varphi|^\varsigma$, together with the counterexample showing
  $\kappa \ge 2 m \varsigma$ fails for $i > 2 m$.

## Source correspondence

`Hyperbolic_inequalities.tex` (Section 2, lines 429–461):
* Cutoff profile $\varrho$ and `\eqref{test_function}` (lines 429–440):
  `Papers.«arxiv-2203.10911».IsStandardRadialCutoff`,
  `Papers.«arxiv-2203.10911».exists_isStandardRadialCutoff`,
  `Papers.«arxiv-2203.10911».scaledSpaceTimeTest`.
* `\eqref{supp_rho}`, `\eqref{supp_der_varphi}`, `\eqref{sup1}`, `\eqref{sup2}`, and
  $\partial_t^i \varphi(x, 0) = 0$ (lines 441–447, 461):
  `Papers.«arxiv-2203.10911».tsupport_scaledSpaceTimeTest_subset`,
  `Papers.«arxiv-2203.10911».iteratedDeriv_scaledSpaceTimeTest_zero`,
  `Papers.«arxiv-2203.10911».iteratedDeriv_scaledSpaceTimeTest_eq_zero_of_not_mem`,
  `Papers.«arxiv-2203.10911».iteratedLaplacian_scaledSpaceTimeTest_eq_zero_of_not_mem`.
* Proposition 2.1, `\eqref{prop1_test}`, and `\eqref{prop2_test}` (lines 449–458):
  `Papers.«arxiv-2203.10911».exists_integral_rpow_mul_iteratedDeriv_le`,
  `Papers.«arxiv-2203.10911».exists_integral_rpow_mul_iteratedLaplacian_le`,
  `Papers.«arxiv-2203.10911».erratum_prop1_test_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10911

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Pointwise Topology

/-! ### 1. Standard Radial Cutoffs -/

section Cutoff

/-- A smooth, compactly supported cutoff function on `ℝ` taking values in `[0, 1]`, equal to
`1` on `(-1, 1)`, and with topological support contained in `[-2, 2]`. -/
def IsStandardRadialCutoff (ϱ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ϱ ∧ HasCompactSupport ϱ ∧ (∀ s, 0 ≤ ϱ s ∧ ϱ s ≤ 1) ∧
    (∀ s ∈ Set.Ioo (-1 : ℝ) 1, ϱ s = 1) ∧ tsupport ϱ ⊆ Set.Icc (-2 : ℝ) 2

/-- Definitional unfolding of `IsStandardRadialCutoff`. -/
theorem isStandardRadialCutoff_def (ϱ : ℝ → ℝ) :
    IsStandardRadialCutoff ϱ ↔
      ContDiff ℝ ∞ ϱ ∧ HasCompactSupport ϱ ∧ (∀ s, 0 ≤ ϱ s ∧ ϱ s ≤ 1) ∧
        (∀ s ∈ Set.Ioo (-1 : ℝ) 1, ϱ s = 1) ∧ tsupport ϱ ⊆ Set.Icc (-2 : ℝ) 2 :=
  Iff.rfl

/-- Characterization of `IsStandardRadialCutoff`. -/
@[simp, grind =]
theorem isStandardRadialCutoff_iff (ϱ : ℝ → ℝ) :
    IsStandardRadialCutoff ϱ ↔
      ContDiff ℝ ∞ ϱ ∧ HasCompactSupport ϱ ∧ (∀ s, 0 ≤ ϱ s ∧ ϱ s ≤ 1) ∧
        (∀ s ∈ Set.Ioo (-1 : ℝ) 1, ϱ s = 1) ∧ tsupport ϱ ⊆ Set.Icc (-2 : ℝ) 2 :=
  Iff.rfl

/-- A standard radial cutoff exists, constructed from `ContDiffBump (0 : ℝ)`. -/
theorem exists_isStandardRadialCutoff : ∃ ϱ : ℝ → ℝ, IsStandardRadialCutoff ϱ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun s ↦ ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · intro s hs
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨hs.1.le, hs.2.le⟩
  · intro s hs
    rw [b.tsupport_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hs
    exact hs

private lemma isStandardRadialCutoff_eq_zero_of_two_lt_abs {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) {s : ℝ} (hs : 2 < |s|) : ϱ s = 0 := by
  by_contra hne
  have hmem : s ∈ tsupport ϱ := subset_tsupport ϱ (Function.mem_support.mpr hne)
  have hIcc := hϱ.2.2.2.2 hmem
  rw [mem_Icc] at hIcc
  linarith [abs_le.mpr hIcc]

private lemma isStandardRadialCutoff_eq_one_of_abs_lt_one {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) {s : ℝ} (hs : |s| < 1) : ϱ s = 1 :=
  hϱ.2.2.2.1 s (abs_lt.mp hs)

end Cutoff

/-! ### 2. Scaled Space-Time Test Functions and Support Bounds -/

section TestFunction

private lemma contDiff_comp_norm_div {N : ℕ} {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ ϱ (‖x‖ / R)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ R with hx | hx
  · have h_ev : (fun y : EuclideanSpace ℝ (Fin N) ↦ ϱ (‖y‖ / R)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      refine hϱ.2.2.2.1 (‖y‖ / R) ⟨?_, ?_⟩
      · have h0 : 0 ≤ ‖y‖ / R := div_nonneg (norm_nonneg y) hR.le
        linarith
      · exact (div_lt_one hR).mpr (mem_ball_zero_iff.mp hy)
    exact contDiffAt_const.congr_of_eventuallyEq h_ev
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (hR.trans_le hx)
    have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) x :=
      contDiffAt_norm ℝ hx0
    exact hϱ.1.contDiffAt.comp x (hnorm.div_const R)

/-- The scaled space-time test function
`φ(x, t) = ϱ(‖x‖ / R) ^ κ * ϱ(t / R ^ γ) ^ κ` in `𝓓(⊤, ℝ)`. -/
noncomputable def scaledSpaceTimeTest {N : ℕ} (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ) where
  toFun pt := (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (pt.2 / R ^ γ)) ^ κ
  contDiff' := by
    have h1 : ContDiff ℝ ∞ (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (‖pt.1‖ / R)) ^ κ) :=
      ((contDiff_comp_norm_div hϱ hR).comp contDiff_fst).pow κ
    have h2 : ContDiff ℝ ∞ (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (pt.2 / R ^ γ)) ^ κ) :=
      ((hϱ.1.comp (contDiff_snd.div_const (R ^ γ))).pow κ)
    exact h1.mul h2
  hasCompactSupport' := by
    have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
    have hκ0 : κ ≠ 0 := by omega
    let K : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
      closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ×ˢ Icc (-2 * R ^ γ) (2 * R ^ γ)
    have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
    refine HasCompactSupport.of_support_subset_isCompact hK fun pt hpt ↦ ?_
    rw [Function.mem_support] at hpt
    have h1 : ϱ (‖pt.1‖ / R) ≠ 0 := fun h ↦ hpt (by simp [h, zero_pow hκ0])
    have h2 : ϱ (pt.2 / R ^ γ) ≠ 0 := fun h ↦ hpt (by simp [h, zero_pow hκ0])
    have hmem1 := hϱ.2.2.2.2 (subset_tsupport ϱ (Function.mem_support.mpr h1))
    have hmem2 := hϱ.2.2.2.2 (subset_tsupport ϱ (Function.mem_support.mpr h2))
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (div_le_iff₀ hR).mp hmem1.2
    · rw [mem_Icc] at hmem2 ⊢
      constructor
      · have := (le_div_iff₀ hRγ).mp hmem2.1
        linarith
      · exact (div_le_iff₀ hRγ).mp hmem2.2
  tsupport_subset' := Set.subset_univ _

/-- Pointwise evaluation of `scaledSpaceTimeTest`. -/
@[simp, grind =]
theorem scaledSpaceTimeTest_apply {N : ℕ} (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R) (pt : EuclideanSpace ℝ (Fin N) × ℝ) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt =
      (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (pt.2 / R ^ γ)) ^ κ :=
  rfl

/-- `scaledSpaceTimeTest` is everywhere nonnegative. -/
theorem scaledSpaceTimeTest_nonneg {N : ℕ} (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R) (pt : EuclideanSpace ℝ (Fin N) × ℝ) :
    0 ≤ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt := by
  rw [scaledSpaceTimeTest_apply]
  exact mul_nonneg (pow_nonneg (hϱ.2.2.1 _).1 κ) (pow_nonneg (hϱ.2.2.1 _).1 κ)

/-- `scaledSpaceTimeTest` is everywhere bounded above by `1`. -/
theorem scaledSpaceTimeTest_le_one {N : ℕ} (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R) (pt : EuclideanSpace ℝ (Fin N) × ℝ) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt ≤ 1 := by
  rw [scaledSpaceTimeTest_apply]
  have h1 : (ϱ (‖pt.1‖ / R)) ^ κ ≤ 1 :=
    pow_le_one₀ (hϱ.2.2.1 _).1 (hϱ.2.2.1 _).2
  have h2 : (ϱ (pt.2 / R ^ γ)) ^ κ ≤ 1 :=
    pow_le_one₀ (hϱ.2.2.1 _).1 (hϱ.2.2.1 _).2
  have h20 : 0 ≤ (ϱ (pt.2 / R ^ γ)) ^ κ := pow_nonneg (hϱ.2.2.1 _).1 κ
  calc
    (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (pt.2 / R ^ γ)) ^ κ
      ≤ 1 * 1 := mul_le_mul h1 h2 h20 zero_le_one
    _ = 1 := one_mul 1

/-- `scaledSpaceTimeTest` equals `1` on `ball 0 R ×ˢ Ioo (-R ^ γ) (R ^ γ)`. -/
theorem scaledSpaceTimeTest_eq_one_of_mem {N : ℕ} (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ)
    (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R) {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : ‖x‖ < R) (ht : |t| < R ^ γ) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t) = 1 := by
  have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
  have hx' : ‖x‖ / R ∈ Ioo (-1 : ℝ) 1 := by
    have h0 : 0 ≤ ‖x‖ / R := div_nonneg (norm_nonneg x) hR.le
    exact ⟨by linarith, (div_lt_one hR).mpr hx⟩
  have ht' : |t / R ^ γ| < 1 := by
    rw [abs_div, abs_of_pos hRγ, div_lt_one hRγ]
    exact ht
  rw [scaledSpaceTimeTest_apply, hϱ.2.2.2.1 _ hx',
    isStandardRadialCutoff_eq_one_of_abs_lt_one hϱ ht', one_pow, mul_one]

/-- `scaledSpaceTimeTest` vanishes whenever `2 * R < ‖x‖`. -/
theorem scaledSpaceTimeTest_eq_zero_of_norm_gt {N : ℕ} (ϱ : ℝ → ℝ)
    (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 2 * R < ‖x‖) (t : ℝ) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t) = 0 := by
  have hκ0 : κ ≠ 0 := by omega
  have hx' : 2 < |‖x‖ / R| := by
    rw [abs_of_nonneg (div_nonneg (norm_nonneg x) hR.le), lt_div_iff₀ hR]
    exact hx
  rw [scaledSpaceTimeTest_apply, isStandardRadialCutoff_eq_zero_of_two_lt_abs hϱ hx',
    zero_pow hκ0, zero_mul]

/-- `scaledSpaceTimeTest` vanishes whenever `2 * R ^ γ < |t|`. -/
theorem scaledSpaceTimeTest_eq_zero_of_abs_gt {N : ℕ} (ϱ : ℝ → ℝ)
    (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin N)) {t : ℝ} (ht : 2 * R ^ γ < |t|) :
    scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t) = 0 := by
  have hκ0 : κ ≠ 0 := by omega
  have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
  have ht' : 2 < |t / R ^ γ| := by
    rw [abs_div, abs_of_pos hRγ, lt_div_iff₀ hRγ]
    exact ht
  rw [scaledSpaceTimeTest_apply, isStandardRadialCutoff_eq_zero_of_two_lt_abs hϱ ht',
    zero_pow hκ0, mul_zero]

/-- The topological support of `scaledSpaceTimeTest` is contained in
`closedBall 0 (2 * R) ×ˢ [-2 * R ^ γ, 2 * R ^ γ]`. -/
theorem tsupport_scaledSpaceTimeTest_subset {N : ℕ} (ϱ : ℝ → ℝ)
    (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R) :
    tsupport (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ×ˢ Icc (-2 * R ^ γ) (2 * R ^ γ) := by
  refine closure_minimal (fun pt hpt ↦ ?_) (isClosed_closedBall.prod isClosed_Icc)
  rw [Function.mem_support] at hpt
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    by_contra hx
    push Not at hx
    exact hpt (scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hx pt.2)
  · rw [mem_Icc]
    have hle : |pt.2| ≤ 2 * R ^ γ := by
      by_contra ht
      push Not at ht
      exact hpt (scaledSpaceTimeTest_eq_zero_of_abs_gt ϱ hϱ κ hκ R γ hR pt.1 ht)
    have hab := abs_le.mp hle
    exact ⟨by linarith, hab.2⟩

/-- All positive-order time derivatives of `scaledSpaceTimeTest` vanish at `t = 0`. -/
theorem iteratedDeriv_scaledSpaceTimeTest_zero {N i : ℕ} (hi : 1 ≤ i) (ϱ : ℝ → ℝ)
    (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin N)) :
    iteratedDeriv i (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, s)) 0 = 0 := by
  have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
  have h_ev : (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, s)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (ϱ (‖x‖ / R)) ^ κ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hRγ)] with s hs
    have hs' : |s / R ^ γ| < 1 := by
      rw [abs_div, abs_of_pos hRγ, div_lt_one hRγ]
      simpa [Real.dist_eq] using hs
    rw [scaledSpaceTimeTest_apply, isStandardRadialCutoff_eq_one_of_abs_lt_one hϱ hs',
      one_pow, mul_one]
  rw [h_ev.iteratedDeriv_eq i, iteratedDeriv_const, ite_eq_right (by omega)]

/-- On `ℝ^N × [0, ∞)`, the `i`-th time derivative of `scaledSpaceTimeTest` (`i ≥ 1`) vanishes
outside `closedBall 0 (2 * R) ×ˢ [R ^ γ, 2 * R ^ γ]`. -/
theorem iteratedDeriv_scaledSpaceTimeTest_eq_zero_of_not_mem {N i : ℕ} (hi : 1 ≤ i)
    (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht0 : 0 ≤ t)
    (hnot : ¬ (‖x‖ ≤ 2 * R ∧ R ^ γ ≤ t ∧ t ≤ 2 * R ^ γ)) :
    iteratedDeriv i (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, s)) t = 0 := by
  have hRγ : 0 < R ^ γ := Real.rpow_pos_of_pos hR γ
  by_cases hx : 2 * R < ‖x‖
  · have h_ev : (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, s)) =ᶠ[𝓝 t] 0 :=
      Eventually.of_forall fun s ↦ scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hx s
    rw [h_ev.iteratedDeriv_eq i]
    change iteratedDeriv i (fun _ ↦ (0 : ℝ)) t = 0
    rw [iteratedDeriv_const, ite_eq_right (by omega)]
  have hx' : ‖x‖ ≤ 2 * R := not_lt.mp hx
  have hnot_t : t < R ^ γ ∨ 2 * R ^ γ < t := by
    by_contra h
    push Not at h
    exact hnot ⟨hx', h.1, h.2⟩
  rcases hnot_t with ht_lo | ht_hi
  · have h_ev : (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, s)) =ᶠ[𝓝 t]
        fun _ ↦ (ϱ (‖x‖ / R)) ^ κ := by
      have ht_abs : |t| < R ^ γ := abs_lt.mpr ⟨by linarith, ht_lo⟩
      filter_upwards [isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])] with s hs
      have hs' : |s / R ^ γ| < 1 := by
        rw [abs_div, abs_of_pos hRγ, div_lt_one hRγ]
        rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      rw [scaledSpaceTimeTest_apply, isStandardRadialCutoff_eq_one_of_abs_lt_one hϱ hs',
        one_pow, mul_one]
    rw [h_ev.iteratedDeriv_eq i, iteratedDeriv_const, ite_eq_right (by omega)]
  · have h_ev : (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, s)) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_hi] with s hs
      have hs' : 2 * R ^ γ < |s| := lt_of_lt_of_le hs (le_abs_self s)
      exact scaledSpaceTimeTest_eq_zero_of_abs_gt ϱ hϱ κ hκ R γ hR x hs'
    rw [h_ev.iteratedDeriv_eq i]
    change iteratedDeriv i (fun _ ↦ (0 : ℝ)) t = 0
    rw [iteratedDeriv_const, ite_eq_right (by omega)]

/-- The `m`-fold iterated spatial Laplacian (`m ≥ 1`) of `scaledSpaceTimeTest` vanishes outside
`(closedBall 0 (2 * R) \ ball 0 R) ×ˢ [-2 * R ^ γ, 2 * R ^ γ]`. -/
theorem iteratedLaplacian_scaledSpaceTimeTest_eq_zero_of_not_mem {N m : ℕ} (hm : 1 ≤ m)
    (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ) (κ : ℕ) (hκ : 1 ≤ κ) (R γ : ℝ) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hnot : ¬ (R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R ∧ |t| ≤ 2 * R ^ γ)) :
    InnerProductSpace.iteratedLaplacian m
      (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, t)) x = 0 := by
  by_cases ht : 2 * R ^ γ < |t|
  · have h0 : (fun y : EuclideanSpace ℝ (Fin N) ↦
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, t)) = (0 : EuclideanSpace ℝ (Fin N) → ℝ) := by
      funext y
      exact scaledSpaceTimeTest_eq_zero_of_abs_gt ϱ hϱ κ hκ R γ hR y ht
    rw [h0, InnerProductSpace.iteratedLaplacian_zero_fun, Pi.zero_apply]
  have ht' : |t| ≤ 2 * R ^ γ := not_lt.mp ht
  have hnot_x : ‖x‖ < R ∨ 2 * R < ‖x‖ := by
    by_contra h
    push Not at h
    exact hnot ⟨h.1, h.2, ht'⟩
  rcases hnot_x with hx_lo | hx_hi
  · have h_ev : (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, t)) =ᶠ[𝓝 x]
        fun _ ↦ (ϱ (t / R ^ γ)) ^ κ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_lo)] with y hy
      have hy' : ‖y‖ / R ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_nonneg (norm_nonneg y) hR.le],
          (div_lt_one hR).mpr (mem_ball_zero_iff.mp hy)⟩
      rw [scaledSpaceTimeTest_apply, hϱ.2.2.2.1 _ hy', one_pow, one_mul]
    rw [(InnerProductSpace.iteratedLaplacian_congr_nhds m h_ev).eq_of_nhds,
      InnerProductSpace.iteratedLaplacian_const hm, Pi.zero_apply]
  · have h_ev : (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (y, t)) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin N) | 2 * R < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx_hi] with y hy
      exact scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hy t
    rw [(InnerProductSpace.iteratedLaplacian_congr_nhds m h_ev).eq_of_nhds,
      InnerProductSpace.iteratedLaplacian_zero_fun, Pi.zero_apply]

end TestFunction

/-! ### 3. Power-Derivative Factorization and Capacity Estimates -/

section CapacityHelpers

/-- Measurability of `x ↦ x ^ q` on `ℝ` for every real exponent `q`. -/
private lemma measurable_rpow_const (q : ℝ) : Measurable (fun x : ℝ ↦ x ^ q) := by
  refine measurable_of_measurable_on_compl_singleton 0 ?_
  refine Continuous.measurable (continuousOn_iff_continuous_domRestrict.mp ?_)
  intro x hx
  exact (Real.continuousAt_rpow_const x q (Or.inl hx)).continuousWithinAt

/-- Factoring out `a ≥ 0` from `(a * b) ^ (1 - ς) * |a * c| ^ ς` for `1 < ς`. -/
private lemma mul_rpow_sub_mul_abs_rpow {a b c ς : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hς : 1 < ς) :
    (a * b) ^ (1 - ς) * |a * c| ^ ς = a * (b ^ (1 - ς) * |c| ^ ς) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h1 : (1 - ς) ≠ 0 := by linarith
    have h2 : ς ≠ 0 := by linarith
    simp [Real.zero_rpow h1, Real.zero_rpow h2]
  · rw [abs_mul, abs_of_pos ha_pos, Real.mul_rpow ha_pos.le hb,
      Real.mul_rpow ha_pos.le (abs_nonneg c)]
    calc
      (a ^ (1 - ς) * b ^ (1 - ς)) * (a ^ ς * |c| ^ ς)
        = (a ^ (1 - ς) * a ^ ς) * (b ^ (1 - ς) * |c| ^ ς) := by ring
      _ = a ^ ((1 - ς) + ς) * (b ^ (1 - ς) * |c| ^ ς) := by rw [← Real.rpow_add ha_pos]
      _ = a * (b ^ (1 - ς) * |c| ^ ς) := by simp

/-- Factoring out `k ^ ς` (`0 ≤ k`) from `|k * c| ^ ς`. -/
private lemma abs_mul_rpow_of_nonneg {k c ς : ℝ} (hk : 0 ≤ k) :
    |k * c| ^ ς = k ^ ς * |c| ^ ς := by
  rw [abs_mul, abs_of_nonneg hk, Real.mul_rpow hk (abs_nonneg c)]

/-- Every derivative of order `j ≤ κ` of `s ↦ τ s ^ κ` factors as `τ s ^ (κ - j) * g s` for
a smooth function `g : ℝ → ℝ`. -/
private lemma exists_contDiff_iteratedDeriv_pow {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (κ : ℕ) :
    ∀ j ≤ κ, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ s, iteratedDeriv j (fun y ↦ (τ y) ^ κ) s = (τ s) ^ (κ - j) * g s := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ ↦ 1, contDiff_const, fun s ↦ by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨g, hg, h_eq⟩ := ih (Nat.le_of_succ_le hj)
    let g' : ℝ → ℝ := fun s ↦ ((κ - j : ℕ) : ℝ) * deriv τ s * g s + τ s * deriv g s
    have hτ1 : ContDiff ℝ ∞ (deriv τ) := hτ.deriv'
    have hg1 : ContDiff ℝ ∞ (deriv g) := hg.deriv'
    have hg' : ContDiff ℝ ∞ g' :=
      ((contDiff_const.mul hτ1).mul hg).add (hτ.mul hg1)
    refine ⟨g', hg', fun s ↦ ?_⟩
    have heq_fun : iteratedDeriv j (fun y ↦ (τ y) ^ κ) = fun y ↦ (τ y) ^ (κ - j) * g y :=
      funext h_eq
    rw [iteratedDeriv_succ, heq_fun]
    have hτd : HasDerivAt τ (deriv τ s) s := (hτ.differentiable (by simp) s).hasDerivAt
    have hgd : HasDerivAt g (deriv g s) s := (hg.differentiable (by simp) s).hasDerivAt
    have hpow : HasDerivAt (fun y ↦ (τ y) ^ (κ - j))
        (((κ - j : ℕ) : ℝ) * (τ s) ^ (κ - j - 1) * deriv τ s) s :=
      hτd.pow (κ - j)
    have hmul : HasDerivAt (fun y ↦ (τ y) ^ (κ - j) * g y)
        ((((κ - j : ℕ) : ℝ) * (τ s) ^ (κ - j - 1) * deriv τ s) * g s +
          (τ s) ^ (κ - j) * deriv g s) s :=
      hpow.mul hgd
    rw [hmul.deriv]
    have hsub : κ - j = (κ - (j + 1)) + 1 := by omega
    have hsub1 : κ - j - 1 = κ - (j + 1) := by omega
    rw [hsub1]
    conv_lhs => rhs; rw [hsub, pow_succ]
    simp only [g']
    ring

/-- The `1`-D integrand `τ s ^ κ ^ (1 - ς) * |iteratedDeriv i (τ ^ κ) s| ^ ς` is integrable on
`ℝ` when `i ≥ 1`, `ς > 1`, `(i : ℝ) * ς ≤ κ`, and `τ` is a standard radial cutoff. -/
private lemma integrable_rpow_mul_iteratedDeriv_oneD {i κ : ℕ} (hi : 1 ≤ i) {ς : ℝ}
    (hς : 1 < ς) (hκ : (i : ℝ) * ς ≤ κ) {τ : ℝ → ℝ} (hτ : IsStandardRadialCutoff τ) :
    Integrable (fun s : ℝ ↦ ((τ s) ^ κ) ^ (1 - ς) *
      |iteratedDeriv i (fun y ↦ (τ y) ^ κ) s| ^ ς) := by
  have hi_le_κ : i ≤ κ := by
    have h1 : (i : ℝ) < (κ : ℝ) := lt_of_lt_of_le (lt_mul_of_one_lt_right
      (by exact_mod_cast hi) hς) hκ
    exact_mod_cast h1.le
  have hlt_κ : i < κ := by
    have h1 : (i : ℝ) < (κ : ℝ) := lt_of_lt_of_le (lt_mul_of_one_lt_right
      (by exact_mod_cast hi) hς) hκ
    exact_mod_cast h1
  obtain ⟨g, hg, h_eq⟩ := exists_contDiff_iteratedDeriv_pow hτ.1 κ i hi_le_κ
  let F : ℝ → ℝ := fun s ↦ ((τ s) ^ κ) ^ (1 - ς) * |iteratedDeriv i (fun y ↦ (τ y) ^ κ) s| ^ ς
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun s ↦ ((τ s) ^ κ) ^ (1 - ς)) :=
      (measurable_rpow_const (1 - ς)).comp (hτ.1.continuous.pow κ).measurable
    have h2 : Continuous (fun s ↦ |iteratedDeriv i (fun y ↦ (τ y) ^ κ) s| ^ ς) :=
      (((hτ.1.pow κ).continuous_iteratedDeriv i (by exact_mod_cast le_top)).abs).rpow_const
        fun _ ↦ Or.inr (by linarith)
    exact h1.mul h2.measurable
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (((hg.continuous.abs).rpow_const (p := ς) fun _ ↦ Or.inr (by linarith)).continuousOn :
      ContinuousOn (fun s ↦ |g s| ^ ς) (Icc (-2 : ℝ) 2))
  let B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hbound : ∀ s, ‖F s‖ ≤ (Icc (-2 : ℝ) 2).indicator (fun _ ↦ B) s := by
    intro s
    have hF_nonneg : 0 ≤ F s :=
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (hτ.2.2.1 s).1 κ) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg hF_nonneg]
    by_cases hs : s ∈ Icc (-2 : ℝ) 2
    · rw [indicator_of_mem hs]
      have hMg : |g s| ^ ς ≤ B := (hM ⟨s, hs, rfl⟩).trans (le_max_left M 0)
      rcases eq_or_lt_of_le (hτ.2.2.1 s).1 with hτ0 | hτ_pos
      · have hκ0 : κ ≠ 0 := by omega
        have hsub0 : κ - i ≠ 0 := by omega
        have hF0 : F s = 0 := by
          simp [F, h_eq s, ← hτ0, zero_pow hκ0, zero_pow hsub0,
            Real.zero_rpow (by linarith : ς ≠ 0)]
        rw [hF0]
        exact hB0
      · have hτ1 : τ s ≤ 1 := (hτ.2.2.1 s).2
        have h_eq' : F s = (τ s) ^ ((κ : ℝ) - (i : ℝ) * ς) * |g s| ^ ς := by
          simp only [F, h_eq s]
          rw [abs_mul, abs_of_nonneg (pow_nonneg hτ_pos.le _),
            Real.mul_rpow (pow_nonneg hτ_pos.le _) (abs_nonneg _), ← mul_assoc]
          congr 1
          rw [← Real.rpow_natCast (τ s) κ, ← Real.rpow_natCast (τ s) (κ - i),
            ← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
          congr 1
          have hcast : ((κ - i : ℕ) : ℝ) = (κ : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub hi_le_κ]
          rw [hcast]
          ring
        rw [h_eq']
        have hrpow_le : (τ s) ^ ((κ : ℝ) - (i : ℝ) * ς) ≤ 1 :=
          Real.rpow_le_one hτ_pos.le hτ1 (sub_nonneg.mpr hκ)
        calc
          (τ s) ^ ((κ : ℝ) - (i : ℝ) * ς) * |g s| ^ ς
            ≤ 1 * |g s| ^ ς :=
              mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg (abs_nonneg _) _)
          _ = |g s| ^ ς := one_mul _
          _ ≤ B := hMg
    · rw [indicator_of_notMem hs]
      have h2 : 2 < |s| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs1 | hs2
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs s)
        · exact lt_of_lt_of_le hs2 (le_abs_self s)
      have hτ0 : τ s = 0 := isStandardRadialCutoff_eq_zero_of_two_lt_abs hτ h2
      have hκ0 : κ ≠ 0 := by omega
      have hsub0 : κ - i ≠ 0 := by omega
      simp [F, h_eq s, hτ0, zero_pow hκ0, zero_pow hsub0,
        Real.zero_rpow (by linarith : ς ≠ 0)]
  have hint : Integrable ((Icc (-2 : ℝ) 2).indicator (fun _ ↦ B)) :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  exact hint.mono' hF_meas.aestronglyMeasurable (.of_forall hbound)

section SpatialCLM

/-- Single-step second-derivative trace CLM sending `iteratedFDeriv ℝ (k + 2) f x` to
`Δ (iteratedFDeriv ℝ k f) x`. -/
private noncomputable def stepLaplacianCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) :
    (E [×(k + 2)]→L[ℝ] ℝ) →L[ℝ] (E [×k]→L[ℝ] ℝ) :=
  let b := stdOrthonormalBasis ℝ E
  let C₁ : (E [×(k + 2)]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] (E [×(k + 1)]→L[ℝ] ℝ)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) ↦ E) ℝ
      ).toLinearIsometry.toContinuousLinearMap
  let C₀ : (E [×(k + 1)]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] (E [×k]→L[ℝ] ℝ)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ
      ).toLinearIsometry.toContinuousLinearMap
  ∑ i, (ContinuousLinearMap.apply ℝ (E [×k]→L[ℝ] ℝ) (b i)).comp
    (C₀.comp ((ContinuousLinearMap.apply ℝ (E [×(k + 1)]→L[ℝ] ℝ) (b i)).comp C₁))

private lemma laplacian_iteratedFDeriv_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : E) :
    Laplacian.laplacian (iteratedFDeriv ℝ k f) x =
      stepLaplacianCLM E k (iteratedFDeriv ℝ (k + 2) f x) := by
  let C₀ : (E [×(k + 1)]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] (E [×k]→L[ℝ] ℝ)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ
      ).toLinearIsometry.toContinuousLinearMap
  have hk1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top)).differentiable one_ne_zero x
  have hder : fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) x =
      C₀.comp (fderiv ℝ (iteratedFDeriv ℝ (k + 1) f) x) := by
    have hfun : fderiv ℝ (iteratedFDeriv ℝ k f) =
        C₀ ∘ iteratedFDeriv ℝ (k + 1) f := by
      ext y v m
      rw [fderiv_iteratedFDeriv]
      rfl
    rw [hfun]
    exact (C₀.hasFDerivAt.comp x hk1.hasFDerivAt).fderiv
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply, hder]
  simp only [stepLaplacianCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- Iterated Laplacian as a fixed continuous linear functional on `iteratedFDeriv ℝ (2 * m) f`. -/
private noncomputable def iteratedLaplacianCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (m : ℕ) → (E [×(2 * m)]→L[ℝ] ℝ) →L[ℝ] ℝ
  | 0 => (continuousMultilinearCurryFin0 ℝ E ℝ).toLinearIsometry.toContinuousLinearMap
  | m + 1 => (iteratedLaplacianCLM E m).comp (stepLaplacianCLM E (2 * m))

private lemma iteratedLaplacian_eq_clm_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : E) :
    InnerProductSpace.iteratedLaplacian m f x =
      iteratedLaplacianCLM E m (iteratedFDeriv ℝ (2 * m) f x) := by
  induction m generalizing x with
  | zero =>
    simp [iteratedLaplacianCLM]
  | succ m ih =>
    have hfun : InnerProductSpace.iteratedLaplacian m f =
        iteratedLaplacianCLM E m ∘ iteratedFDeriv ℝ (2 * m) f := funext ih
    have hf2m : ContDiffAt ℝ 2 (iteratedFDeriv ℝ (2 * m) f) x := by
      have hle : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) ≤ ∞ := by
        have hsum : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) =
            (((2 + 2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
        rw [hsum]
        exact WithTop.coe_le_coe.mpr le_top
      exact (hf.iteratedFDeriv_right hle).contDiffAt
    rw [InnerProductSpace.iteratedLaplacian_succ, hfun,
      hf2m.laplacian_CLM_comp_left (l := iteratedLaplacianCLM E m),
      Function.comp_apply, laplacian_iteratedFDeriv_eq (2 * m) hf x]
    rfl

/-- Every `iteratedFDeriv ℝ k (fun z ↦ f z ^ κ)` (`k ≤ κ`) factors as `f y ^ (κ - k) • M y` for
a smooth `M : E → (E [×k]→L[ℝ] ℝ)`. -/
private lemma exists_contDiff_iteratedFDeriv_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (κ : ℕ) :
    ∀ k ≤ κ, ∃ M : E → (E [×k]→L[ℝ] ℝ), ContDiff ℝ ∞ M ∧
      ∀ y, iteratedFDeriv ℝ k (fun z ↦ (f z) ^ κ) y = (f y) ^ (κ - k) • M y := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ ↦ (continuousMultilinearCurryFin0 ℝ E ℝ).symm 1, contDiff_const, fun y ↦ ?_⟩
    ext m
    simp
  | succ k ih =>
    intro hk
    obtain ⟨M, hM, h_eq⟩ := ih (Nat.le_of_succ_le hk)
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ).symm
    let N : E → (E →L[ℝ] (E [×k]→L[ℝ] ℝ)) :=
      fun y ↦ (f y) • fderiv ℝ M y + ((κ - k : ℕ) : ℝ) • (fderiv ℝ f y).smulRight (M y)
    have hN_cd : ContDiff ℝ ∞ N := by
      have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      have hM' : ContDiff ℝ ∞ (fderiv ℝ M) := hM.fderiv_right (by simp)
      have h1 : ContDiff ℝ ∞ (fun y ↦ (f y) • fderiv ℝ M y) := hf.smul hM'
      have h2 : ContDiff ℝ ∞ (fun y ↦ (fderiv ℝ f y).smulRight (M y)) :=
        (ContinuousLinearMap.smulRightL ℝ E (E [×k]→L[ℝ] ℝ)).isBoundedBilinearMap.contDiff.comp
          (hf'.prodMk hM)
      exact h1.add (h2.const_smul ((κ - k : ℕ) : ℝ))
    refine ⟨fun y ↦ C (N y), C.contDiff.comp hN_cd, fun y ↦ ?_⟩
    have heq_fun : iteratedFDeriv ℝ k (fun z ↦ (f z) ^ κ) = fun y ↦ (f y) ^ (κ - k) • M y :=
      funext h_eq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq_fun]
    have hfd : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
    have hMd : HasFDerivAt M (fderiv ℝ M y) y := (hM.differentiable (by simp) y).hasFDerivAt
    have hpow : HasFDerivAt (fun z ↦ (f z) ^ (κ - k))
        ((((κ - k : ℕ) : ℝ) * (f y) ^ (κ - k - 1)) • fderiv ℝ f y) y := by
      simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul] using hfd.pow (κ - k)
    have hsmul : HasFDerivAt (fun z ↦ (f z) ^ (κ - k) • M z)
        ((f y) ^ (κ - k) • fderiv ℝ M y +
          ((((κ - k : ℕ) : ℝ) * (f y) ^ (κ - k - 1)) • fderiv ℝ f y).smulRight (M y)) y :=
      hpow.smul hMd
    rw [hsmul.fderiv]
    have hsub : κ - k = (κ - (k + 1)) + 1 := by omega
    have hsub1 : κ - k - 1 = κ - (k + 1) := by omega
    have h_lin : (f y) ^ (κ - k) • fderiv ℝ M y +
          ((((κ - k : ℕ) : ℝ) * (f y) ^ (κ - k - 1)) • fderiv ℝ f y).smulRight (M y) =
        (f y) ^ (κ - (k + 1)) • N y := by
      ext v
      simp only [N, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
      rw [hsub1]
      conv_lhs => lhs; rw [hsub, pow_succ]
      simp only [mul_comm (f y ^ (κ - (k + 1))) (f y)]
      module
    rw [h_lin, C.map_smul]

/-- Every iterated Laplacian of order `m` with `2 * m ≤ κ` of `y ↦ f y ^ κ` factors as
`f y ^ (κ - 2 * m) * H y` for a smooth function `H : E → ℝ`. -/
private lemma exists_contDiff_iteratedLaplacian_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {m κ : ℕ} (hmκ : 2 * m ≤ κ) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧
      ∀ y, InnerProductSpace.iteratedLaplacian m (fun z ↦ (f z) ^ κ) y =
        (f y) ^ (κ - 2 * m) * H y := by
  obtain ⟨M, hM, h_eq⟩ := exists_contDiff_iteratedFDeriv_pow hf κ (2 * m) hmκ
  refine ⟨fun y ↦ iteratedLaplacianCLM E m (M y), (iteratedLaplacianCLM E m).contDiff.comp hM,
    fun y ↦ ?_⟩
  rw [iteratedLaplacian_eq_clm_iteratedFDeriv m (hf.pow κ) y, h_eq y, map_smul, smul_eq_mul]

end SpatialCLM

/-- Spatial `1`-scale integrand `((ϱ ‖x‖) ^ κ) ^ (1 - ς) * |Δ^m ((ϱ ‖·‖) ^ κ) x| ^ ς` is
integrable on `EuclideanSpace ℝ (Fin N)`. -/
private lemma integrable_rpow_mul_iteratedLaplacian_spatial {N m κ : ℕ} (hm : 1 ≤ m)
    {ς : ℝ} (hς : 1 < ς) (hκ : (2 * m : ℝ) * ς ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((ϱ ‖x‖) ^ κ) ^ (1 - ς) *
        |InnerProductSpace.iteratedLaplacian m (fun y ↦ (ϱ ‖y‖) ^ κ) x| ^ ς) := by
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ϱ ‖y‖
  have hf_cd : ContDiff ℝ ∞ f := by
    simpa [f] using contDiff_comp_norm_div (N := N) hϱ one_pos
  have h2m_le : 2 * m ≤ κ := by
    have h1 : (2 * m : ℝ) < (κ : ℝ) := lt_of_lt_of_le (lt_mul_of_one_lt_right
      (by exact_mod_cast (show 0 < 2 * m by omega)) hς) hκ
    exact_mod_cast h1.le
  have h2m_lt : 2 * m < κ := by
    have h1 : (2 * m : ℝ) < (κ : ℝ) := lt_of_lt_of_le (lt_mul_of_one_lt_right
      (by exact_mod_cast (show 0 < 2 * m by omega)) hς) hκ
    exact_mod_cast h1
  obtain ⟨H, hH, h_eq⟩ := exists_contDiff_iteratedLaplacian_pow hf_cd h2m_le
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ((f x) ^ κ) ^ (1 - ς) * |InnerProductSpace.iteratedLaplacian m (fun y ↦ (f y) ^ κ) x| ^ ς
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun x ↦ ((f x) ^ κ) ^ (1 - ς)) :=
      (measurable_rpow_const (1 - ς)).comp (hf_cd.continuous.pow κ).measurable
    have h2 : Continuous (fun x ↦
        |InnerProductSpace.iteratedLaplacian m (fun y ↦ (f y) ^ κ) x| ^ ς) := by
      have hle : (0 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) ≤ ∞ := by
        rw [zero_add, ← WithTop.coe_natCast]
        exact WithTop.coe_le_coe.mpr le_top
      have hcd : ContDiff ℝ (0 : ℕ∞)
          (InnerProductSpace.iteratedLaplacian m (fun y ↦ (f y) ^ κ)) :=
        (hf_cd.pow κ).iteratedLaplacian hle
      exact (hcd.continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)
    exact h1.mul h2.measurable
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).bddAbove_image
    (((hH.continuous.abs).rpow_const (p := ς) fun _ ↦ Or.inr (by linarith)).continuousOn :
      ContinuousOn (fun x ↦ |H x| ^ ς) (closedBall 0 2))
  let B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hbound : ∀ x,
      ‖G x‖ ≤ (closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator (fun _ ↦ B) x := by
    intro x
    have hG_nonneg : 0 ≤ G x :=
      mul_nonneg (Real.rpow_nonneg (pow_nonneg (hϱ.2.2.1 _).1 κ) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg hG_nonneg]
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) 2
    · rw [indicator_of_mem hx]
      have hMH : |H x| ^ ς ≤ B := (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)
      rcases eq_or_lt_of_le (hϱ.2.2.1 ‖x‖).1 with hf0 | hf_pos
      · have hκ0 : κ ≠ 0 := by omega
        have hsub0 : κ - 2 * m ≠ 0 := by omega
        have hG0 : G x = 0 := by
          simp [G, h_eq x, f, ← hf0, zero_pow hκ0, zero_pow hsub0,
            Real.zero_rpow (by linarith : ς ≠ 0)]
        rw [hG0]
        exact hB0
      · have hf1 : f x ≤ 1 := (hϱ.2.2.1 ‖x‖).2
        have h_eq' : G x = (f x) ^ ((κ : ℝ) - (2 * m : ℝ) * ς) * |H x| ^ ς := by
          simp only [G, h_eq x]
          rw [abs_mul, abs_of_nonneg (pow_nonneg hf_pos.le _),
            Real.mul_rpow (pow_nonneg hf_pos.le _) (abs_nonneg _), ← mul_assoc]
          congr 1
          rw [← Real.rpow_natCast (f x) κ, ← Real.rpow_natCast (f x) (κ - 2 * m),
            ← Real.rpow_mul hf_pos.le, ← Real.rpow_mul hf_pos.le, ← Real.rpow_add hf_pos]
          congr 1
          have hcast : ((κ - 2 * m : ℕ) : ℝ) = (κ : ℝ) - (2 * m : ℝ) := by
            rw [Nat.cast_sub h2m_le]
            push_cast
            ring
          rw [hcast]
          ring
        rw [h_eq']
        have hrpow_le : (f x) ^ ((κ : ℝ) - (2 * m : ℝ) * ς) ≤ 1 :=
          Real.rpow_le_one hf_pos.le hf1 (sub_nonneg.mpr hκ)
        calc
          (f x) ^ ((κ : ℝ) - (2 * m : ℝ) * ς) * |H x| ^ ς
            ≤ 1 * |H x| ^ ς :=
              mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg (abs_nonneg _) _)
          _ = |H x| ^ ς := one_mul _
          _ ≤ B := hMH
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      have hf0 : f x = 0 := by
        refine isStandardRadialCutoff_eq_zero_of_two_lt_abs hϱ ?_
        rwa [abs_of_nonneg (norm_nonneg x)]
      have hκ0 : κ ≠ 0 := by omega
      have hsub0 : κ - 2 * m ≠ 0 := by omega
      simp [G, h_eq x, hf0, zero_pow hκ0, zero_pow hsub0,
        Real.zero_rpow (by linarith : ς ≠ 0)]
  have hint : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).indicator (fun _ ↦ B)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  exact hint.mono' hG_meas.aestronglyMeasurable (.of_forall hbound)

private lemma smul_Ioi_eq_Ioi {a : ℝ} (ha : 0 < a) : a • Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne', smul_eq_mul, mem_Ioi, mem_Ioi]
  exact ⟨fun h ↦ (mul_pos_iff_of_pos_left (inv_pos.mpr ha)).mp h,
    fun h ↦ mul_pos (inv_pos.mpr ha) h⟩

private lemma scaledSpaceTimeTest_integrand_iteratedDeriv_eq {N i κ : ℕ} (hκ1 : 1 ≤ κ)
    {ς R γ : ℝ} (hς : 1 < ς) (hR : 0 < R) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    (pt : EuclideanSpace ℝ (Fin N) × ℝ) :
    (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt) ^ (1 - ς) *
        |iteratedDeriv i
          (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2| ^ ς =
      R ^ (-(i : ℝ) * γ * ς) *
        ((ϱ ‖R⁻¹ • pt.1‖) ^ κ *
          (((ϱ (R ^ (-γ) * pt.2)) ^ κ) ^ (1 - ς) *
            |iteratedDeriv i (fun s ↦ (ϱ s) ^ κ) (R ^ (-γ) * pt.2)| ^ ς)) := by
  have h_test : ∀ (x : EuclideanSpace ℝ (Fin N)) (s : ℝ),
      scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, s) =
        (ϱ ‖R⁻¹ • x‖) ^ κ * (ϱ (R ^ (-γ) * s)) ^ κ := by
    intro x s
    rw [scaledSpaceTimeTest_apply]
    have hx : ‖R⁻¹ • x‖ = ‖x‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    have hs : R ^ (-γ) * s = s / R ^ γ := by
      rw [Real.rpow_neg hR.le, inv_mul_eq_div]
    rw [hx, hs]
  have h_der : iteratedDeriv i
      (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2 =
      (ϱ ‖R⁻¹ • pt.1‖) ^ κ *
        ((R ^ (-γ)) ^ i * iteratedDeriv i (fun s ↦ (ϱ s) ^ κ) (R ^ (-γ) * pt.2)) := by
    have hfun : (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) =
        fun s ↦ (ϱ ‖R⁻¹ • pt.1‖) ^ κ * (ϱ (R ^ (-γ) * s)) ^ κ := funext fun s ↦ h_test pt.1 s
    rw [hfun, iteratedDeriv_const_mul_field]
    congr 1
    exact congrFun (iteratedDeriv_comp_const_mul (hϱ.1.pow κ |>.of_le (by simp)) (R ^ (-γ))) pt.2
  rw [h_test pt.1 pt.2, h_der]
  have ha : 0 ≤ (ϱ ‖R⁻¹ • pt.1‖) ^ κ := pow_nonneg (hϱ.2.2.1 _).1 κ
  have hb : 0 ≤ (ϱ (R ^ (-γ) * pt.2)) ^ κ := pow_nonneg (hϱ.2.2.1 _).1 κ
  rw [mul_rpow_sub_mul_abs_rpow ha hb hς,
    abs_mul_rpow_of_nonneg (pow_nonneg (Real.rpow_pos_of_pos hR (-γ)).le i)]
  have hpow : ((R ^ (-γ)) ^ i) ^ ς = R ^ (-(i : ℝ) * γ * ς) := by
    rw [← Real.rpow_natCast (R ^ (-γ)) i, ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [hpow]
  ring

private lemma scaledSpaceTimeTest_integrand_iteratedLaplacian_eq {N m κ : ℕ} (hκ1 : 1 ≤ κ)
    {ς R γ : ℝ} (hς : 1 < ς) (hR : 0 < R) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    (pt : EuclideanSpace ℝ (Fin N) × ℝ) :
    (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt) ^ (1 - ς) *
        |InnerProductSpace.iteratedLaplacian m
          (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1| ^ ς =
      R ^ (-(2 * m : ℝ) * ς) *
        ((((ϱ ‖R⁻¹ • pt.1‖) ^ κ) ^ (1 - ς) *
            |InnerProductSpace.iteratedLaplacian m (fun y ↦ (ϱ ‖y‖) ^ κ) (R⁻¹ • pt.1)| ^ ς) *
          (ϱ (R ^ (-γ) * pt.2)) ^ κ) := by
  have hη₁_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ (ϱ ‖x‖) ^ κ) := by
    simpa using (contDiff_comp_norm_div hϱ one_pos).pow κ
  have h_test : ∀ (x : EuclideanSpace ℝ (Fin N)) (s : ℝ),
      scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, s) =
        (ϱ (R ^ (-γ) * s)) ^ κ * (ϱ ‖R⁻¹ • x‖) ^ κ := by
    intro x s
    rw [scaledSpaceTimeTest_apply, mul_comm]
    have hx : ‖R⁻¹ • x‖ = ‖x‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    have hs : R ^ (-γ) * s = s / R ^ γ := by
      rw [Real.rpow_neg hR.le, inv_mul_eq_div]
    rw [hx, hs]
  have h_lap : InnerProductSpace.iteratedLaplacian m
      (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1 =
      (ϱ (R ^ (-γ) * pt.2)) ^ κ * ((R⁻¹) ^ (2 * m) *
        InnerProductSpace.iteratedLaplacian m (fun y ↦ (ϱ ‖y‖) ^ κ) (R⁻¹ • pt.1)) := by
    have hfun : (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) =
        (ϱ (R ^ (-γ) * pt.2)) ^ κ • fun y : EuclideanSpace ℝ (Fin N) ↦ (ϱ ‖R⁻¹ • y‖) ^ κ := by
      funext y
      exact h_test y pt.2
    have hcd : ContDiffAt ℝ (2 * m : ℕ)
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (ϱ ‖R⁻¹ • y‖) ^ κ) pt.1 := by
      refine (hη₁_cd.comp (contDiff_id.const_smul R⁻¹)).contDiffAt.of_le ?_
      rw [← WithTop.coe_natCast]
      exact WithTop.coe_le_coe.mpr le_top
    rw [hfun,
      (InnerProductSpace.iteratedLaplacian_smul_nhds ((ϱ (R ^ (-γ) * pt.2)) ^ κ) hcd).eq_of_nhds,
      Pi.smul_apply,
      congrFun (InnerProductSpace.iteratedLaplacian_comp_smul_right m R⁻¹
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (ϱ ‖y‖) ^ κ)) pt.1]
    simp [smul_eq_mul]
  rw [h_test pt.1 pt.2, h_lap]
  have ha : 0 ≤ (ϱ (R ^ (-γ) * pt.2)) ^ κ := pow_nonneg (hϱ.2.2.1 _).1 κ
  have hb : 0 ≤ (ϱ ‖R⁻¹ • pt.1‖) ^ κ := pow_nonneg (hϱ.2.2.1 _).1 κ
  rw [mul_rpow_sub_mul_abs_rpow ha hb hς,
    abs_mul_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) (2 * m))]
  have hpow : ((R⁻¹) ^ (2 * m)) ^ ς = R ^ (-(2 * m : ℝ) * ς) := by
    rw [← Real.rpow_natCast (R⁻¹) (2 * m), Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
      ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  rw [hpow]
  ring

private lemma integral_scaled_prod_eq {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : ℝ → ℝ) {R γ : ℝ} (hR : 0 < R) :
    ∫ pt : EuclideanSpace ℝ (Fin N) × ℝ in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
      f (R⁻¹ • pt.1) * g (R ^ (-γ) * pt.2) =
      R ^ ((N : ℝ) + γ) *
        ((∫ x : EuclideanSpace ℝ (Fin N), f x) * (∫ t in Set.Ioi (0 : ℝ), g t)) := by
  rw [show (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul (fun x ↦ f (R⁻¹ • x)) (fun t ↦ g (R ^ (-γ) * t))
      Set.univ (Set.Ioi (0 : ℝ)),
    setIntegral_univ]
  have h_scale_x : ∫ x : EuclideanSpace ℝ (Fin N), f (R⁻¹ • x) =
      R ^ (N : ℝ) * ∫ x : EuclideanSpace ℝ (Fin N), f x := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume f hR.le, finrank_euclideanSpace_fin,
      smul_eq_mul, Real.rpow_natCast]
  have h_scale_t : ∫ t in Set.Ioi (0 : ℝ), g (R ^ (-γ) * t) =
      R ^ γ * ∫ t in Set.Ioi (0 : ℝ), g t := by
    have ha : 0 < R ^ (-γ) := Real.rpow_pos_of_pos hR (-γ)
    change ∫ t in Set.Ioi (0 : ℝ), g (R ^ (-γ) • t) = R ^ γ * ∫ t in Set.Ioi (0 : ℝ), g t
    rw [Measure.setIntegral_comp_smul_of_pos volume g (Set.Ioi (0 : ℝ)) ha,
      Module.finrank_self, pow_one, smul_Ioi_eq_Ioi ha, smul_eq_mul,
      ← Real.rpow_neg hR.le, neg_neg]
  rw [h_scale_x, h_scale_t, ← mul_assoc, Real.rpow_add hR]
  ring

end CapacityHelpers

/-! ### 4. Proposition 2.1: Capacity Estimates -/

section Proposition21

/-- Integrability of `(φ pt) ^ (1 - ς) * |∂_t^i φ pt| ^ ς` on `ℝ^N × (0, ∞)`. -/
theorem integrableOn_rpow_mul_iteratedDeriv {N i κ : ℕ} (hi : 1 ≤ i) {ς R γ : ℝ}
    (hς : 1 < ς) (hR : 0 < R) (hκ : (i : ℝ) * ς ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) :
    IntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (scaledSpaceTimeTest ϱ hϱ κ
          (by exact_mod_cast
            (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ)
          R γ hR pt) ^ (1 - ς) *
          |iteratedDeriv i
            (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ
              (by exact_mod_cast
                (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ)
              R γ hR (pt.1, s))
            pt.2| ^ ς)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hκ1 : 1 ≤ κ :=
    by exact_mod_cast (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ
  let η₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ϱ ‖x‖) ^ κ
  let τ₁ : ℝ → ℝ := fun s ↦ (ϱ s) ^ κ
  let F₁ : ℝ → ℝ := fun s ↦ (τ₁ s) ^ (1 - ς) * |iteratedDeriv i τ₁ s| ^ ς
  have hη₁_cd : ContDiff ℝ ∞ η₁ := by
    simpa [η₁] using (contDiff_comp_norm_div hϱ one_pos).pow κ
  have hη₁_supp : HasCompactSupport η₁ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    by_contra h2
    push Not at h2
    have h0 : ϱ ‖x‖ = 0 :=
      isStandardRadialCutoff_eq_zero_of_two_lt_abs hϱ (by rwa [abs_of_nonneg (norm_nonneg x)])
    exact hx (by simp [η₁, h0, zero_pow (by omega : κ ≠ 0)])
  have hη₁_int : Integrable η₁ := hη₁_cd.continuous.integrable_of_hasCompactSupport hη₁_supp
  have hF₁_int : Integrable F₁ := integrable_rpow_mul_iteratedDeriv_oneD hi hς hκ hϱ
  have hη_scaled : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ η₁ (R⁻¹ • x)) Set.univ :=
    (hη₁_int.comp_smul (inv_ne_zero hR.ne')).integrableOn
  have hF_scaled : IntegrableOn (fun t : ℝ ↦ F₁ (R ^ (-γ) * t)) (Set.Ioi (0 : ℝ)) :=
    (hF₁_int.comp_mul_left' (Real.rpow_pos_of_pos hR (-γ)).ne').integrableOn
  have hprod : IntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (R ^ (-(i : ℝ) * γ * ς)) * (η₁ (R⁻¹ • pt.1) * F₁ (R ^ (-γ) * pt.2)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    have h2 : Integrable (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        η₁ (R⁻¹ • pt.1) * F₁ (R ^ (-γ) * pt.2))
        ((volume.restrict Set.univ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hη_scaled.mul_prod hF_scaled
    rw [Measure.prod_restrict] at h2
    exact h2.const_mul (R ^ (-(i : ℝ) * γ * ς))
  refine hprod.congr_fun (fun pt _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioi)
  exact (scaledSpaceTimeTest_integrand_iteratedDeriv_eq hκ1 hς hR hϱ pt).symm

/-- First capacity estimate: for `N ≥ 1`, `i ≥ 1`, `ς > 1`, `γ > 0`, and `κ : ℕ` with
`(i : ℝ) * ς ≤ κ`, there exists `C > 0` independent of `R > 0` such that
`∫ pt in Set.univ ×ˢ Set.Ioi 0, φ pt ^ (1 - ς) * |∂_t^i φ pt| ^ ς ≤ C * R ^ (N + γ - i * γ * ς)`.
-/
theorem exists_integral_rpow_mul_iteratedDeriv_le {N i κ : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i)
    {ς γ : ℝ} (hς : 1 < ς) (hγ : 0 < γ) (hκ : (i : ℝ) * ς ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) :
    ∃ C > 0, ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn
        (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
          (scaledSpaceTimeTest ϱ hϱ κ
            (by exact_mod_cast
              (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ)
            R γ hR pt) ^ (1 - ς) *
            |iteratedDeriv i
              (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ
                (by exact_mod_cast
                  (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ)
                R γ hR (pt.1, s))
              pt.2| ^ ς)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
      ∫ pt : EuclideanSpace ℝ (Fin N) × ℝ in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
        (scaledSpaceTimeTest ϱ hϱ κ
          (by exact_mod_cast
            (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ)
          R γ hR pt) ^ (1 - ς) *
          |iteratedDeriv i
            (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ
              (by exact_mod_cast
                (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ)
              R γ hR (pt.1, s))
            pt.2| ^ ς ≤ C * R ^ ((N : ℝ) + γ - (i : ℝ) * γ * ς) := by
  have hκ1 : 1 ≤ κ :=
    by exact_mod_cast (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hi) hς.le).trans hκ
  let η₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ϱ ‖x‖) ^ κ
  let τ₁ : ℝ → ℝ := fun s ↦ (ϱ s) ^ κ
  let F₁ : ℝ → ℝ := fun s ↦ (τ₁ s) ^ (1 - ς) * |iteratedDeriv i τ₁ s| ^ ς
  let Ix : ℝ := ∫ x : EuclideanSpace ℝ (Fin N), η₁ x
  let It : ℝ := ∫ t in Set.Ioi (0 : ℝ), F₁ t
  have hIx0 : 0 ≤ Ix := integral_nonneg fun x ↦ pow_nonneg (hϱ.2.2.1 _).1 κ
  have hIt0 : 0 ≤ It := setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.rpow_nonneg (pow_nonneg (hϱ.2.2.1 _).1 κ) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hNγ : 0 < (N : ℝ) * γ := mul_pos hN0 hγ
  refine ⟨Ix * It + (N : ℝ) * γ, by linarith [mul_nonneg hIx0 hIt0], fun R hR ↦ ?_⟩
  refine ⟨integrableOn_rpow_mul_iteratedDeriv hi hς hR hκ hϱ, ?_⟩
  have hint_eq : ∫ pt in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
      (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt) ^ (1 - ς) *
        |iteratedDeriv i
          (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2| ^ ς =
      ∫ pt in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
        (R ^ (-(i : ℝ) * γ * ς)) * (η₁ (R⁻¹ • pt.1) * F₁ (R ^ (-γ) * pt.2)) :=
    setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦
      scaledSpaceTimeTest_integrand_iteratedDeriv_eq hκ1 hς hR hϱ pt
  rw [hint_eq, integral_const_mul, integral_scaled_prod_eq η₁ F₁ hR]
  have hrpow : R ^ (-(i : ℝ) * γ * ς) * (R ^ ((N : ℝ) + γ) * (Ix * It)) =
      (Ix * It) * R ^ ((N : ℝ) + γ - (i : ℝ) * γ * ς) := by
    rw [← mul_assoc, mul_comm (R ^ (-(i : ℝ) * γ * ς)) (R ^ ((N : ℝ) + γ)), ← Real.rpow_add hR]
    ring_nf
  rw [hrpow]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hR _).le

/-- Integrability of `(φ pt) ^ (1 - ς) * |Δ^m φ pt| ^ ς` on `ℝ^N × (0, ∞)`. -/
theorem integrableOn_rpow_mul_iteratedLaplacian {N m κ : ℕ} (hm : 1 ≤ m) {ς R γ : ℝ}
    (hς : 1 < ς) (hR : 0 < R) (hκ : (2 * m : ℝ) * ς ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) :
    IntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (scaledSpaceTimeTest ϱ hϱ κ
          (by exact_mod_cast
            (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm]))
          R γ hR pt) ^ (1 - ς) *
          |InnerProductSpace.iteratedLaplacian m
            (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
              (by exact_mod_cast
                (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm]))
              R γ hR (y, pt.2))
            pt.1| ^ ς)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hκ1 : 1 ≤ κ := by
    exact_mod_cast (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm])
  let η₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ϱ ‖x‖) ^ κ
  let τ₁ : ℝ → ℝ := fun s ↦ (ϱ s) ^ κ
  let G₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (η₁ x) ^ (1 - ς) * |InnerProductSpace.iteratedLaplacian m η₁ x| ^ ς
  have hG₁_int : Integrable G₁ := integrable_rpow_mul_iteratedLaplacian_spatial hm hς hκ hϱ
  have hτ₁_int : Integrable τ₁ :=
    (hϱ.1.pow κ).continuous.integrable_of_hasCompactSupport
      (hϱ.2.1.comp_left (zero_pow (by omega : κ ≠ 0)))
  have hG_scaled : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ G₁ (R⁻¹ • x)) Set.univ :=
    (hG₁_int.comp_smul (inv_ne_zero hR.ne')).integrableOn
  have hτ_scaled : IntegrableOn (fun t : ℝ ↦ τ₁ (R ^ (-γ) * t)) (Set.Ioi (0 : ℝ)) :=
    (hτ₁_int.comp_mul_left' (Real.rpow_pos_of_pos hR (-γ)).ne').integrableOn
  have hprod : IntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (R ^ (-(2 * m : ℝ) * ς)) * (G₁ (R⁻¹ • pt.1) * τ₁ (R ^ (-γ) * pt.2)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    have h2 : Integrable (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        G₁ (R⁻¹ • pt.1) * τ₁ (R ^ (-γ) * pt.2))
        ((volume.restrict Set.univ).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hG_scaled.mul_prod hτ_scaled
    rw [Measure.prod_restrict] at h2
    exact h2.const_mul (R ^ (-(2 * m : ℝ) * ς))
  refine hprod.congr_fun (fun pt _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioi)
  exact (scaledSpaceTimeTest_integrand_iteratedLaplacian_eq hκ1 hς hR hϱ pt).symm

/-- Second capacity estimate: for `N ≥ 1`, `m ≥ 1`, `ς > 1`, `γ > 0`, and `κ : ℕ` with
`(2 * m : ℝ) * ς ≤ κ`, there exists `C > 0` independent of `R > 0` such that
`∫ pt in Set.univ ×ˢ Set.Ioi 0, φ pt ^ (1 - ς) * |Δ^m φ pt| ^ ς ≤ C * R ^ (N + γ - 2 * m * ς)`.
-/
theorem exists_integral_rpow_mul_iteratedLaplacian_le {N m κ : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {ς γ : ℝ} (hς : 1 < ς) (hγ : 0 < γ) (hκ : (2 * m : ℝ) * ς ≤ κ) {ϱ : ℝ → ℝ}
    (hϱ : IsStandardRadialCutoff ϱ) :
    ∃ C > 0, ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn
        (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
          (scaledSpaceTimeTest ϱ hϱ κ
            (by exact_mod_cast
              (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm]))
            R γ hR pt) ^ (1 - ς) *
            |InnerProductSpace.iteratedLaplacian m
              (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
                (by exact_mod_cast
                  (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm]))
                R γ hR (y, pt.2))
              pt.1| ^ ς)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
      ∫ pt : EuclideanSpace ℝ (Fin N) × ℝ in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
        (scaledSpaceTimeTest ϱ hϱ κ
          (by exact_mod_cast
            (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm]))
          R γ hR pt) ^ (1 - ς) *
          |InnerProductSpace.iteratedLaplacian m
            (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
              (by exact_mod_cast
                (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm]))
              R γ hR (y, pt.2))
            pt.1| ^ ς ≤ C * R ^ ((N : ℝ) + γ - (2 * m : ℝ) * ς) := by
  have hκ1 : 1 ≤ κ := by
    exact_mod_cast (show (1 : ℝ) ≤ κ by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hm])
  let η₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ϱ ‖x‖) ^ κ
  let τ₁ : ℝ → ℝ := fun s ↦ (ϱ s) ^ κ
  let G₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (η₁ x) ^ (1 - ς) * |InnerProductSpace.iteratedLaplacian m η₁ x| ^ ς
  let Ix : ℝ := ∫ x : EuclideanSpace ℝ (Fin N), G₁ x
  let It : ℝ := ∫ t in Set.Ioi (0 : ℝ), τ₁ t
  have hIx0 : 0 ≤ Ix := integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (pow_nonneg (hϱ.2.2.1 _).1 κ) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hIt0 : 0 ≤ It := setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    pow_nonneg (hϱ.2.2.1 _).1 κ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hNγ : 0 < (N : ℝ) * γ := mul_pos hN0 hγ
  refine ⟨Ix * It + (N : ℝ) * γ, by linarith [mul_nonneg hIx0 hIt0], fun R hR ↦ ?_⟩
  refine ⟨integrableOn_rpow_mul_iteratedLaplacian hm hς hR hκ hϱ, ?_⟩
  have hint_eq : ∫ pt in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
      (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt) ^ (1 - ς) *
        |InnerProductSpace.iteratedLaplacian m
          (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1| ^ ς =
      ∫ pt in (Set.univ ×ˢ Set.Ioi (0 : ℝ)),
        (R ^ (-(2 * m : ℝ) * ς)) * (G₁ (R⁻¹ • pt.1) * τ₁ (R ^ (-γ) * pt.2)) :=
    setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦
      scaledSpaceTimeTest_integrand_iteratedLaplacian_eq hκ1 hς hR hϱ pt
  rw [hint_eq, integral_const_mul, integral_scaled_prod_eq G₁ τ₁ hR]
  have hrpow : R ^ (-(2 * m : ℝ) * ς) * (R ^ ((N : ℝ) + γ) * (Ix * It)) =
      (Ix * It) * R ^ ((N : ℝ) + γ - (2 * m : ℝ) * ς) := by
    rw [← mul_assoc, mul_comm (R ^ (-(2 * m : ℝ) * ς)) (R ^ ((N : ℝ) + γ)), ← Real.rpow_add hR]
    ring_nf
  rw [hrpow]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hR _).le

private lemma iteratedDeriv_five_sub_pow_eight (t : ℝ) :
    iteratedDeriv 5 (fun s : ℝ ↦ (s - 3 / 2) ^ 8) t = 6720 * (t - 3 / 2) ^ 3 := by
  have hd0 : deriv (fun s : ℝ ↦ (s - 3 / 2) ^ 8) = fun s ↦ 8 * (s - 3 / 2) ^ 7 := by
    ext s
    have h := ((hasDerivAt_id' s).sub_const (3 / 2 : ℝ)).pow 8
    convert h.deriv using 1; ring
  have hd1 : deriv (fun s : ℝ ↦ 8 * (s - 3 / 2) ^ 7) = fun s ↦ 56 * (s - 3 / 2) ^ 6 := by
    ext s
    have h := (((hasDerivAt_id' s).sub_const (3 / 2 : ℝ)).pow 7).const_mul (8 : ℝ)
    convert h.deriv using 1; ring
  have hd2 : deriv (fun s : ℝ ↦ 56 * (s - 3 / 2) ^ 6) = fun s ↦ 336 * (s - 3 / 2) ^ 5 := by
    ext s
    have h := (((hasDerivAt_id' s).sub_const (3 / 2 : ℝ)).pow 6).const_mul (56 : ℝ)
    convert h.deriv using 1; ring
  have hd3 : deriv (fun s : ℝ ↦ 336 * (s - 3 / 2) ^ 5) = fun s ↦ 1680 * (s - 3 / 2) ^ 4 := by
    ext s
    have h := (((hasDerivAt_id' s).sub_const (3 / 2 : ℝ)).pow 5).const_mul (336 : ℝ)
    convert h.deriv using 1; ring
  have hd4 : deriv (fun s : ℝ ↦ 1680 * (s - 3 / 2) ^ 4) = fun s ↦ 6720 * (s - 3 / 2) ^ 3 := by
    ext s
    have h := (((hasDerivAt_id' s).sub_const (3 / 2 : ℝ)).pow 4).const_mul (1680 : ℝ)
    convert h.deriv using 1; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, hd0, hd1, hd2, hd3, hd4]

/-- Counterexample refuting Proposition 2.1 (`\eqref{prop1_test}`, line 450) when `i > 2 * m` and
only `(2 * m : ℝ) * ς ≤ κ`: at `N = 1`, `m = 1`, `i = 5`, `κ = 4`, `ς = 2`, `γ = 1`, and `R = 1`,
there exists a standard cutoff `ϱ` satisfying `(2 * m : ℝ) * ς ≤ κ` for which
`φ ^ (1 - ς) * |∂_t^5 φ| ^ ς` fails to be integrable on `supp φ ∩ (ℝ × (0, ∞))` and on
`ℝ × (0, ∞)`. -/
theorem erratum_prop1_test_counterexample :
    ∃ (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ),
      let m : ℕ := 1
      let i : ℕ := 5
      let κ : ℕ := 4
      let ς : ℝ := 2
      let γ : ℝ := 1
      let R : ℝ := 1
      (1 ≤ κ) ∧ (1 < ς) ∧ (0 < γ) ∧ (0 < R) ∧ ((2 * m : ℝ) * ς ≤ κ) ∧ (2 * m < i) ∧
        ¬ IntegrableOn
          (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
            (scaledSpaceTimeTest ϱ hϱ κ (by norm_num) R γ one_pos pt) ^ (1 - ς) *
              |iteratedDeriv i
                (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ (by norm_num) R γ one_pos (pt.1, s))
                pt.2| ^ ς)
          (Function.support
            (scaledSpaceTimeTest ϱ hϱ κ (by norm_num) R γ one_pos) ∩
              (Set.univ ×ˢ Set.Ioi (0 : ℝ))) ∧
        ¬ IntegrableOn
          (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
            (scaledSpaceTimeTest ϱ hϱ κ (by norm_num) R γ one_pos pt) ^ (1 - ς) *
              |iteratedDeriv i
                (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ (by norm_num) R γ one_pos (pt.1, s))
                pt.2| ^ ς)
          (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let b₀ : ContDiffBump (0 : ℝ) := ⟨7 / 4, 2, by norm_num, by norm_num⟩
  let b₁ : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩
  let ϱ : ℝ → ℝ := fun s ↦ b₀ s * (1 - b₁ s + b₁ s * (s - 3 / 2) ^ 2)
  have hϱ_cd : ContDiff ℝ ∞ ϱ :=
    b₀.contDiff.mul ((contDiff_const.sub b₁.contDiff).add
      (b₁.contDiff.mul ((contDiff_id.sub contDiff_const).pow 2)))
  have hϱ_cs : HasCompactSupport ϱ := b₀.hasCompactSupport.mul_right
  have hϱ_range : ∀ s, 0 ≤ ϱ s ∧ ϱ s ≤ 1 := fun s ↦ by
    have hb₀_nn : 0 ≤ b₀ s := b₀.nonneg
    have hb₀_le : b₀ s ≤ 1 := b₀.le_one
    have hb₁_nn : 0 ≤ b₁ s := b₁.nonneg
    have hb₁_le : b₁ s ≤ 1 := b₁.le_one
    have hinner : 0 ≤ 1 - b₁ s + b₁ s * (s - 3 / 2) ^ 2 ∧
        1 - b₁ s + b₁ s * (s - 3 / 2) ^ 2 ≤ 1 := by
      by_cases hs : s ∈ Metric.ball (3 / 2 : ℝ) (1 / 5)
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hsq_nn : 0 ≤ (s - 3 / 2) ^ 2 := sq_nonneg _
        have hsq_le : (s - 3 / 2) ^ 2 ≤ 1 := by nlinarith
        constructor <;> nlinarith
      · have hb₁0 : b₁ s = 0 := Function.notMem_support.mp (by rwa [b₁.support_eq])
        simp [hb₁0]
    refine ⟨mul_nonneg hb₀_nn hinner.1, ?_⟩
    simpa only [mul_one] using mul_le_mul hb₀_le hinner.2 hinner.1 zero_le_one
  have hϱ_one : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ϱ s = 1 := fun s hs ↦ by
    have hb₀1 : b₀ s = 1 := b₀.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      dsimp [b₀]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hnot : s ∉ Metric.ball (3 / 2 : ℝ) (1 / 5) := by
      rw [Metric.mem_ball, Real.dist_eq, not_lt]
      exact (by linarith [hs.2] : (1 / 5 : ℝ) ≤ -(s - 3 / 2)).trans (neg_le_abs _)
    have hb₁0 : b₁ s = 0 := Function.notMem_support.mp (by
      rw [b₁.support_eq]
      simpa [b₁] using hnot)
    simp [ϱ, hb₀1, hb₁0]
  have hϱ_supp : tsupport ϱ ⊆ Set.Icc (-2 : ℝ) 2 := by
    refine (tsupport_mul_subset_left (f := fun s ↦ (b₀ s : ℝ))
      (g := fun s ↦ 1 - b₁ s + b₁ s * (s - 3 / 2) ^ 2)).trans ?_
    intro s hs
    rw [b₀.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hs
    exact hs
  have hϱ : IsStandardRadialCutoff ϱ := ⟨hϱ_cd, hϱ_cs, hϱ_range, hϱ_one, hϱ_supp⟩
  let φ := scaledSpaceTimeTest (N := 1) ϱ hϱ 4 (by norm_num) 1 1 one_pos
  let S : Set (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ×ˢ Set.Ioo (3 / 2 : ℝ) (8 / 5)
  have hϱ_quad : ∀ s ∈ Set.Ioo (7 / 5 : ℝ) (8 / 5), ϱ s = (s - 3 / 2) ^ 2 := fun s hs ↦ by
    have hb₀1 : b₀ s = 1 := b₀.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      dsimp [b₀]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hb₁1 : b₁ s = 1 := b₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [b₁]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    simp [ϱ, hb₀1, hb₁1]
  have hS_sub : S ⊆ Function.support (φ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) ∩
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    dsimp only at hx ht
    have hx1 : ϱ (‖x‖ / 1) = 1 := hϱ_one (‖x‖ / 1) (by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact ⟨by linarith [norm_nonneg x], by linarith⟩)
    have ht_quad : ϱ t = (t - 3 / 2) ^ 2 := hϱ_quad t ⟨by linarith [ht.1], ht.2⟩
    have hφ_pos : 0 < φ (x, t) := by
      dsimp only [φ]
      rw [scaledSpaceTimeTest_apply, hx1, Real.rpow_one, div_one, ht_quad]
      have hpos : 0 < t - 3 / 2 := sub_pos.mpr ht.1
      positivity
    exact ⟨Function.mem_support.mpr hφ_pos.ne',
      ⟨Set.mem_univ _, show (0 : ℝ) < t by linarith [ht.1]⟩⟩
  have hnotS : ¬ IntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        (φ pt) ^ (1 - (2 : ℝ)) *
          |iteratedDeriv 5 (fun s ↦ φ (pt.1, s)) pt.2| ^ (2 : ℝ)) S := by
    intro hintS
    have h_eq : Set.EqOn
        (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (φ pt) ^ (1 - (2 : ℝ)) *
            |iteratedDeriv 5 (fun s ↦ φ (pt.1, s)) pt.2| ^ (2 : ℝ))
        (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (6720 : ℝ) ^ 2 * (pt.2 - 3 / 2) ^ (-2 : ℝ)) S := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      dsimp only at hx ht
      have hx1 : ϱ (‖x‖ / 1) = 1 := hϱ_one (‖x‖ / 1) (by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact ⟨by linarith [norm_nonneg x], by linarith⟩)
      have ht_sub : t ∈ Set.Ioo (7 / 5 : ℝ) (8 / 5) := ⟨by linarith [ht.1], ht.2⟩
      have h_ev : (fun s ↦ φ (x, s)) =ᶠ[𝓝 t] fun s : ℝ ↦ (s - 3 / 2) ^ 8 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_sub] with s hs
        dsimp only [φ]
        rw [scaledSpaceTimeTest_apply, hx1, Real.rpow_one, div_one, hϱ_quad s hs]
        ring
      have hval : φ (x, t) = (t - 3 / 2) ^ 8 := h_ev.self_of_nhds
      have hd5 : iteratedDeriv 5 (fun s ↦ φ (x, s)) t = 6720 * (t - 3 / 2) ^ 3 := by
        rw [h_ev.iteratedDeriv_eq 5, iteratedDeriv_five_sub_pow_eight]
      have htp : 0 < t - 3 / 2 := sub_pos.mpr ht.1
      dsimp only
      rw [hval, hd5, show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
        abs_of_nonneg (by positivity), Real.rpow_two,
        show (6720 * (t - 3 / 2) ^ 3) ^ 2 = (6720 : ℝ) ^ 2 * (t - 3 / 2) ^ 6 by ring]
      rw [show ((t - 3 / 2) ^ 8)⁻¹ * ((6720 : ℝ) ^ 2 * (t - 3 / 2) ^ 6) =
          (6720 : ℝ) ^ 2 * ((t - 3 / 2) ^ 2)⁻¹ by field_simp [htp.ne']]
      rw [← Real.rpow_two (t - 3 / 2), ← Real.rpow_neg htp.le]
    have hint_const : IntegrableOn
        (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (6720 : ℝ) ^ 2 * (pt.2 - 3 / 2) ^ (-2 : ℝ)) S :=
      hintS.congr_fun h_eq (measurableSet_ball.prod measurableSet_Ioo)
    have hint_prod : Integrable (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          (6720 : ℝ) ^ 2 * (pt.2 - 3 / 2) ^ (-2 : ℝ))
        ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))).prod
          (volume.restrict (Set.Ioo (3 / 2 : ℝ) (8 / 5)))) := by
      simpa [IntegrableOn, S, Measure.volume_eq_prod, Measure.prod_restrict] using hint_const
    have hpos_m : (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume
        ⟨0, Metric.mem_ball_self (by norm_num)⟩).ne'
    have : NeZero (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) :=
      ⟨by rw [ne_eq, Measure.restrict_eq_zero]; exact hpos_m⟩
    obtain ⟨_, hint_t⟩ := hint_prod.prod_right_ae.exists
    have hint_rpow : IntegrableOn (fun t : ℝ ↦ (t - 3 / 2) ^ (-2 : ℝ))
        (Set.Ioo (3 / 2 : ℝ) (8 / 5)) volume :=
      (hint_t.const_mul ((6720 : ℝ) ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun t ↦ by
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul])
    have hint_zero : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ))
        (Set.Ioo (0 : ℝ) (1 / 10)) volume := by
      have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (3 / 2 : ℝ)
      have himg : ((3 / 2 : ℝ) + ·) ⁻¹' Set.Ioo (3 / 2 : ℝ) (8 / 5) =
          Set.Ioo (0 : ℝ) (1 / 10) := by
        ext r
        simp only [Set.mem_preimage, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
          fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
      have hcomp := (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.addLeft (3 / 2 : ℝ)).measurableEmbedding).mpr hint_rpow
      rw [himg] at hcomp
      simpa [Function.comp_def, add_sub_cancel_left] using hcomp
    have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 10)).mp
      hint_zero
    norm_num at hbad
  have hnot_supp : ¬ IntegrableOn
      (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        (φ pt) ^ (1 - (2 : ℝ)) *
          |iteratedDeriv 5 (fun s ↦ φ (pt.1, s)) pt.2| ^ (2 : ℝ))
      (Function.support (φ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) ∩
        (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    fun h ↦ hnotS (h.mono_set hS_sub)
  refine ⟨ϱ, hϱ, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hnot_supp, fun h ↦ hnot_supp (h.mono_set Set.inter_subset_right)⟩

end Proposition21

end Papers.arxiv_2203_10911
