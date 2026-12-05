module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Thompson, Davin Hemmila, "Collapsing
   Maps and Quasi-Isometries", arXiv:2202.05915, https://arxiv.org/abs/2202.05915. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05915.QuasiIsometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Sharpness Counterexamples for Sections 1.2 and 2 (`arXiv:2202.05915`)

This module collects constructive counterexamples in `EuclideanSpace ℝ (Fin 2)` and on genuine
metric spaces witnessing the exact necessity of hypotheses and corrected constants in
Thompson and Hemmila, *Collapsing Maps and Quasi-Isometries* (`arXiv:2202.05915`):

1. **Hypotheses of Section 1.2 & Example 2.1 (`SectionOnePointTwoCounterexamples`)**:
   - `tendsto_dyadic_sqDist_sum_zero`: on $(\mathbb{R}, \mathrm{sqDist})$ ($b = 2$), dyadic path
     sums converge to $0$, showing why path-length infima degenerate for $b > 1$.
   - `open_sineStrip_boundary_infDist_zero`: on the open sine strip of Example 2.1, $(0, 1) \notin
     S$ has `Metric.infDist y₀ S = 0`, showing why $S$ must be closed.
   - `symmetric_cosineStrip_equidistant`, `not_unique_closest_fiber_cosineWavyStrip`, and
     `not_unique_closest_fiber_sineStrip`: even for closed wavy strips ($\cos(2x) - 1 \le y \le
     \cos(2x) + 1$ and $\sin x - 1 \le y \le \sin x + 1$), points outside $S$ can attain their exact
     `Metric.infDist y₀ S` at two distinct vertical fibers, showing why unique closest-fiber
     invariance is required.
2. **Sharpness of Lemma 2.2 on a `MetricCollapsingSpace` (`SlantedVExample`)**:
   - `slantedVSet`, `slantedVCollapsingSpace`, and `not_slantedV_paper_lemma_fiber_bound`:
     constructs a compact path-connected polygonal subspace of $\mathbb{R}^2$ ($S = X$, $f = 5/2$)
     where $b^2 \mathrm{dist}(q_1, q_2) + (b^2 f + b c + c) = 7/2 < 5 = \mathrm{dist}(q_1', q_2')$.

## Main declarations

- `tendsto_dyadic_sqDist_sum_zero`, `open_sineStrip_boundary_infDist_zero`,
  `symmetric_cosineStrip_equidistant`, `not_unique_closest_fiber_cosineWavyStrip`,
  `not_unique_closest_fiber_sineStrip`.
- `slantedVSet`, `mem_slantedVSet_iff`, `slantedVCollapsingSpace`,
  `not_slantedV_paper_lemma_fiber_bound`.
-/

public section

open Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_05915

/-! ### Sharpness Counterexamples for Section 1.2 Hypotheses and Example 2.1 -/

section SectionOnePointTwoCounterexamples

/-- **Counterexample to unguarded $b$-metric path lengths**: on $(\mathbb{R}, \mathrm{sqDist})$
(a $2$-metric space with $\mathrm{sqDist}(x, y) = (x - y)^2$), the dyadic partition sum along the
straight line from $x$ to $y$ equals $(y - x)^2 / 2^n$ and tends to $0$ as $n \to \infty$, so any
path-length infimum degenerates identically to $0$. -/
theorem tendsto_dyadic_sqDist_sum_zero (x y : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 ^ n),
        BMetric.sqDist
          (x + (k : ℝ) / (2 : ℝ) ^ n * (y - x))
          (x + ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * (y - x)))
      atTop (nhds 0) := by
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 ^ n),
        BMetric.sqDist
          (x + (k : ℝ) / (2 : ℝ) ^ n * (y - x))
          (x + ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * (y - x))) =
        (y - x) ^ 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        BMetric.sqDist
          (x + (k : ℝ) / (2 : ℝ) ^ n * (y - x))
          (x + ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n * (y - x)) =
          (y - x) ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
      intro k _
      simp only [BMetric.sqDist_apply, Nat.cast_add, Nat.cast_one]
      field_simp [h2n_ne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    calc
      (2 : ℝ) ^ n * ((y - x) ^ 2 / ((2 : ℝ) ^ n) ^ 2)
        = (y - x) ^ 2 / (2 : ℝ) ^ n := by field_simp [h2n_ne]
      _ = (y - x) ^ 2 * (1 / 2 : ℝ) ^ n := by rw [div_eq_mul_inv, one_div, inv_pow]
  simp_rw [hsum]
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hlim.const_mul ((y - x) ^ 2)

/-- **Counterexample to unclosed collapsing sets (Example 2.1)**: for the open sine strip
$S = \{(x, y) \in \mathbb{R}^2 : \sin x - 1 < y < \sin x + 1\}$, the boundary point
$y_0 = (0, 1) \notin S$ satisfies `Metric.infDist y₀ S = 0`, so points outside $S$ can lie at
infimal distance $0$ from $S$ when $S$ is not closed. -/
theorem open_sineStrip_boundary_infDist_zero :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | Real.sin (p.ofLp 0) - 1 < p.ofLp 1 ∧ p.ofLp 1 < Real.sin (p.ofLp 0) + 1}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    y₀ ∉ S ∧ Metric.infDist y₀ S = 0 := by
  intro S y₀
  refine ⟨?_, ?_⟩
  · change ¬ (Real.sin 0 - 1 < 1 ∧ 1 < Real.sin 0 + 1)
    simp
  · refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 - 1 / ((n : ℝ) + 1)]
    have hs_mem : s ∈ S := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      change Real.sin 0 - 1 < 1 - 1 / ((n : ℝ) + 1) ∧ 1 - 1 / ((n : ℝ) + 1) < Real.sin 0 + 1
      rw [Real.sin_zero]
      constructor <;> linarith
    have hdist : dist y₀ s < ε := by
      have hsq : dist y₀ s ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        change dist (0 : ℝ) 0 ^ 2 + dist (1 : ℝ) (1 - 1 / ((n : ℝ) + 1)) ^ 2 = _
        simp
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have habs : dist y₀ s = 1 / ((n : ℝ) + 1) := by
        have h1 := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hpos.le] at h1
      linarith
    exact (Metric.infDist_le_dist_of_mem hs_mem).trans (by linarith)

/-- **Symmetry of equidistant fibers on a closed cosine strip**: for the closed cosine strip
$S = \{(x, y) \in \mathbb{R}^2 : \cos(2x) - 1 \le y \le \cos(2x) + 1\}$, the point
$y_0 = (\pi / 2, 1) \notin S$ has two distinct symmetric points in $S$ on different vertical
fibers at the exact same distance from $y_0$. -/
theorem symmetric_cosineStrip_equidistant :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | Real.cos (2 * p.ofLp 0) - 1 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ Real.cos (2 * p.ofLp 0) + 1}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 1]
    let s₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.pi / 2 - 1 / 2, Real.cos (2 * (Real.pi / 2 - 1 / 2)) + 1]
    let s₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.pi / 2 + 1 / 2, Real.cos (2 * (Real.pi / 2 + 1 / 2)) + 1]
    y₀ ∉ S ∧ s₁ ∈ S ∧ s₂ ∈ S ∧ s₁.ofLp 0 ≠ s₂.ofLp 0 ∧ dist y₀ s₁ = dist y₀ s₂ := by
  intro S y₀ s₁ s₂
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ¬ (Real.cos (2 * (Real.pi / 2)) - 1 ≤ 1 ∧ 1 ≤ Real.cos (2 * (Real.pi / 2)) + 1)
    rw [hpi, Real.cos_pi]
    norm_num
  · change Real.cos (2 * (Real.pi / 2 - 1 / 2)) - 1 ≤ Real.cos (2 * (Real.pi / 2 - 1 / 2)) + 1 ∧
      Real.cos (2 * (Real.pi / 2 - 1 / 2)) + 1 ≤ Real.cos (2 * (Real.pi / 2 - 1 / 2)) + 1
    constructor <;> linarith
  · change Real.cos (2 * (Real.pi / 2 + 1 / 2)) - 1 ≤ Real.cos (2 * (Real.pi / 2 + 1 / 2)) + 1 ∧
      Real.cos (2 * (Real.pi / 2 + 1 / 2)) + 1 ≤ Real.cos (2 * (Real.pi / 2 + 1 / 2)) + 1
    constructor <;> linarith
  · change Real.pi / 2 - 1 / 2 ≠ Real.pi / 2 + 1 / 2
    linarith
  · have hcos_eq :
        Real.cos (2 * (Real.pi / 2 - 1 / 2)) = Real.cos (2 * (Real.pi / 2 + 1 / 2)) := by
      have h1 : 2 * (Real.pi / 2 - 1 / 2) = Real.pi - 1 := by ring
      have h2 : 2 * (Real.pi / 2 + 1 / 2) = 1 + Real.pi := by ring
      rw [h1, h2, Real.cos_pi_sub, Real.cos_add_pi]
    have hsq : dist y₀ s₁ ^ 2 = dist y₀ s₂ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change dist (Real.pi / 2) (Real.pi / 2 - 1 / 2) ^ 2 +
          dist (1 : ℝ) (Real.cos (2 * (Real.pi / 2 - 1 / 2)) + 1) ^ 2 =
        dist (Real.pi / 2) (Real.pi / 2 + 1 / 2) ^ 2 +
          dist (1 : ℝ) (Real.cos (2 * (Real.pi / 2 + 1 / 2)) + 1) ^ 2
      have hx1 : Real.pi / 2 - (Real.pi / 2 - 1 / 2) = 1 / 2 := by ring
      have hx2 : Real.pi / 2 - (Real.pi / 2 + 1 / 2) = -(1 / 2) := by ring
      rw [hcos_eq]
      simp only [Real.dist_eq, hx1, hx2, abs_neg]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h1

private lemma exists_mem_dist_eq_infDist
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsClosed S)
    (y₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S) (hR : dist y₀ p < R) :
    ∃ s ∈ S, dist y₀ s = Metric.infDist y₀ S ∧ dist y₀ s < R := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ Metric.closedBall y₀ R
  have hK_cpt : IsCompact K := (isCompact_closedBall y₀ R).inter_left hS
  have hpK : p ∈ K := ⟨hp, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hR.le)⟩
  have hcont : ContinuousOn (fun s : EuclideanSpace ℝ (Fin 2) ↦ dist y₀ s) K :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨s, hsK, hsMin⟩ := hK_cpt.exists_isMinOn ⟨p, hpK⟩ hcont
  have hs_lt : dist y₀ s < R := lt_of_le_of_lt (hsMin hpK) hR
  have hmin_all : ∀ t ∈ S, dist y₀ s ≤ dist y₀ t := fun t htS ↦ by
    by_cases htB : t ∈ Metric.closedBall y₀ R
    · exact hsMin ⟨htS, htB⟩
    · rw [Metric.mem_closedBall, not_le, dist_comm] at htB
      exact hs_lt.le.trans htB.le
  have hinf : dist y₀ s = Metric.infDist y₀ S :=
    le_antisymm ((Metric.le_infDist ⟨p, hp⟩).mpr hmin_all) (Metric.infDist_le_dist_of_mem hsK.1)
  exact ⟨s, hsK.1, hinf, hs_lt⟩

/-- **Non-uniqueness of closest vertical fiber on the closed cosine wavy strip**: for
$S = \{(x, y) \in \mathbb{R}^2 : \cos(2x) - 1 \le y \le \cos(2x) + 1\}$, the exterior point
$y_0 = (\pi / 2, 1) \notin S$ attains its exact `Metric.infDist y₀ S` at two points
$s_1, s_2 \in S$ lying on distinct vertical fibers
($s_1.\mathrm{ofLp}\,0 \neq s_2.\mathrm{ofLp}\,0$). -/
theorem not_unique_closest_fiber_cosineWavyStrip :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | Real.cos (2 * p.ofLp 0) - 1 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ Real.cos (2 * p.ofLp 0) + 1}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 1]
    y₀ ∉ S ∧ ∃ s₁ ∈ S, ∃ s₂ ∈ S,
      s₁.ofLp 0 ≠ s₂.ofLp 0 ∧
      dist y₀ s₁ = Metric.infDist y₀ S ∧ dist y₀ s₂ = Metric.infDist y₀ S := by
  intro S y₀
  have hcoord0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hcoord1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hcos_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * p.ofLp 0)) :=
    Real.continuous_cos.comp (continuous_const.mul hcoord0)
  have hS_closed : IsClosed S :=
    (isClosed_le (hcos_cont.sub continuous_const) hcoord1).inter
      (isClosed_le hcoord1 (hcos_cont.add continuous_const))
  let p_test : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 4, 1]
  have hp_mem : p_test ∈ S := by
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    change Real.cos (2 * (Real.pi / 4)) - 1 ≤ 1 ∧ 1 ≤ Real.cos (2 * (Real.pi / 4)) + 1
    rw [h2, Real.cos_pi_div_two]
    norm_num
  have hp_lt : dist y₀ p_test < 1 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hsq : dist y₀ p_test ^ 2 = (Real.pi / 4) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (Real.pi / 2) (Real.pi / 4) ^ 2 + dist (1 : ℝ) 1 ^ 2 = _
      have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      rw [dist_self, zero_pow two_ne_zero, add_zero, Real.dist_eq, hsub,
        abs_of_pos (by positivity)]
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h1
    linarith
  obtain ⟨s₁, hs₁_mem, hs₁_inf, hs₁_lt⟩ :=
    exists_mem_dist_eq_infDist hS_closed y₀ hp_mem hp_lt
  have hs₁_ne_mid : s₁.ofLp 0 ≠ Real.pi / 2 := by
    intro hxeq
    have hcos_mid : Real.cos (2 * s₁.ofLp 0) = -1 := by
      rw [hxeq]
      have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h2, Real.cos_pi]
    have hy1 : s₁.ofLp 1 ≤ 0 := by
      have h := hs₁_mem.2
      change s₁.ofLp 1 ≤ Real.cos (2 * s₁.ofLp 0) + 1 at h
      linarith
    have h1_le_sq : 1 ≤ dist y₀ s₁ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (Real.pi / 2) (s₁.ofLp 0) ^ 2 + dist (1 : ℝ) (s₁.ofLp 1) ^ 2 ≥ 1
      rw [Real.dist_eq, Real.dist_eq]
      have hge : 1 ≤ 1 - s₁.ofLp 1 := by linarith
      have hsq1 : 1 ≤ |1 - s₁.ofLp 1| ^ 2 := by
        rw [sq_abs]
        nlinarith
      nlinarith [sq_nonneg |Real.pi / 2 - s₁.ofLp 0|]
    have hsq_lt : dist y₀ s₁ ^ 2 < 1 := by nlinarith [dist_nonneg (x := y₀) (y := s₁)]
    linarith
  let s₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi - s₁.ofLp 0, s₁.ofLp 1]
  have hcos_symm : Real.cos (2 * (Real.pi - s₁.ofLp 0)) = Real.cos (2 * s₁.ofLp 0) := by
    have h2 : 2 * (Real.pi - s₁.ofLp 0) = 2 * Real.pi - 2 * s₁.ofLp 0 := by ring
    rw [h2, Real.cos_two_pi_sub]
  have hs₂_mem : s₂ ∈ S := by
    have h := hs₁_mem
    change Real.cos (2 * s₁.ofLp 0) - 1 ≤ s₁.ofLp 1 ∧
      s₁.ofLp 1 ≤ Real.cos (2 * s₁.ofLp 0) + 1 at h
    change Real.cos (2 * (Real.pi - s₁.ofLp 0)) - 1 ≤ s₁.ofLp 1 ∧
      s₁.ofLp 1 ≤ Real.cos (2 * (Real.pi - s₁.ofLp 0)) + 1
    rwa [hcos_symm]
  have hs₁₂_ne : s₁.ofLp 0 ≠ s₂.ofLp 0 := by
    change s₁.ofLp 0 ≠ Real.pi - s₁.ofLp 0
    intro heq
    apply hs₁_ne_mid
    linarith
  have hs₂_dist : dist y₀ s₂ = dist y₀ s₁ := by
    have hsq : dist y₀ s₂ ^ 2 = dist y₀ s₁ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change dist (Real.pi / 2) (Real.pi - s₁.ofLp 0) ^ 2 + dist (1 : ℝ) (s₁.ofLp 1) ^ 2 =
        dist (Real.pi / 2) (s₁.ofLp 0) ^ 2 + dist (1 : ℝ) (s₁.ofLp 1) ^ 2
      have hsub : Real.pi / 2 - (Real.pi - s₁.ofLp 0) = -(Real.pi / 2 - s₁.ofLp 0) := by ring
      simp only [Real.dist_eq, hsub, abs_neg]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h1
  refine ⟨?_, s₁, hs₁_mem, s₂, hs₂_mem, hs₁₂_ne, hs₁_inf, hs₂_dist.trans hs₁_inf⟩
  change ¬ (Real.cos (2 * (Real.pi / 2)) - 1 ≤ 1 ∧ 1 ≤ Real.cos (2 * (Real.pi / 2)) + 1)
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [h2, Real.cos_pi]
  norm_num

/-- **Non-uniqueness of closest vertical fiber on the closed sine wavy strip (Example 2.1)**:
even after closing the strip of Example 2.1 to
$S = \{(x, y) \in \mathbb{R}^2 : \sin x - 1 \le y \le \sin x + 1\}$, the exterior point
$y_0 = (-\pi / 2, 3) \notin S$ attains its exact `Metric.infDist y₀ S` at two points
$s_1, s_2 \in S$ lying on distinct vertical fibers
($s_1.\mathrm{ofLp}\,0 \neq s_2.\mathrm{ofLp}\,0$). -/
theorem not_unique_closest_fiber_sineStrip :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | Real.sin (p.ofLp 0) - 1 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ Real.sin (p.ofLp 0) + 1}
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.pi / 2), 3]
    y₀ ∉ S ∧ ∃ s₁ ∈ S, ∃ s₂ ∈ S,
      s₁.ofLp 0 ≠ s₂.ofLp 0 ∧
      dist y₀ s₁ = Metric.infDist y₀ S ∧ dist y₀ s₂ = Metric.infDist y₀ S := by
  intro S y₀
  have hcoord0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hcoord1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hsin_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p.ofLp 0)) :=
    Real.continuous_sin.comp hcoord0
  have hS_closed : IsClosed S :=
    (isClosed_le (hsin_cont.sub continuous_const) hcoord1).inter
      (isClosed_le hcoord1 (hsin_cont.add continuous_const))
  let p_test : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp_mem : p_test ∈ S := by
    change Real.sin 0 - 1 ≤ 1 ∧ 1 ≤ Real.sin 0 + 1
    rw [Real.sin_zero]
    norm_num
  have hp_lt : dist y₀ p_test < 3 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hsq_lt : dist y₀ p_test ^ 2 < 3 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (-(Real.pi / 2)) (0 : ℝ) ^ 2 + dist (3 : ℝ) 1 ^ 2 < 3 ^ 2
      rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      nlinarith
    nlinarith [dist_nonneg (x := y₀) (y := p_test)]
  obtain ⟨s₁, hs₁_mem, hs₁_inf, hs₁_lt⟩ :=
    exists_mem_dist_eq_infDist hS_closed y₀ hp_mem hp_lt
  have hs₁_ne_mid : s₁.ofLp 0 ≠ -(Real.pi / 2) := by
    intro hxeq
    have hsin_mid : Real.sin (s₁.ofLp 0) = -1 := by
      rw [hxeq, Real.sin_neg, Real.sin_pi_div_two]
    have hy1 : s₁.ofLp 1 ≤ 0 := by
      have h := hs₁_mem.2
      change s₁.ofLp 1 ≤ Real.sin (s₁.ofLp 0) + 1 at h
      linarith
    have h9_le_sq : 3 ^ 2 ≤ dist y₀ s₁ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change 3 ^ 2 ≤ dist (-(Real.pi / 2)) (s₁.ofLp 0) ^ 2 + dist (3 : ℝ) (s₁.ofLp 1) ^ 2
      rw [Real.dist_eq, Real.dist_eq]
      have hge : 3 ≤ 3 - s₁.ofLp 1 := by linarith
      have hsq3 : 3 ^ 2 ≤ |3 - s₁.ofLp 1| ^ 2 := by
        rw [sq_abs]
        nlinarith
      nlinarith [sq_nonneg |-(Real.pi / 2) - s₁.ofLp 0|]
    have hsq_lt : dist y₀ s₁ ^ 2 < 3 ^ 2 := by nlinarith [dist_nonneg (x := y₀) (y := s₁)]
    linarith
  let s₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.pi - s₁.ofLp 0, s₁.ofLp 1]
  have hsin_symm : Real.sin (-Real.pi - s₁.ofLp 0) = Real.sin (s₁.ofLp 0) := by
    have h : -Real.pi - s₁.ofLp 0 = -(s₁.ofLp 0 + Real.pi) := by ring
    rw [h, Real.sin_neg, Real.sin_add_pi, neg_neg]
  have hs₂_mem : s₂ ∈ S := by
    have h := hs₁_mem
    change Real.sin (s₁.ofLp 0) - 1 ≤ s₁.ofLp 1 ∧
      s₁.ofLp 1 ≤ Real.sin (s₁.ofLp 0) + 1 at h
    change Real.sin (-Real.pi - s₁.ofLp 0) - 1 ≤ s₁.ofLp 1 ∧
      s₁.ofLp 1 ≤ Real.sin (-Real.pi - s₁.ofLp 0) + 1
    rwa [hsin_symm]
  have hs₁₂_ne : s₁.ofLp 0 ≠ s₂.ofLp 0 := by
    change s₁.ofLp 0 ≠ -Real.pi - s₁.ofLp 0
    intro heq
    apply hs₁_ne_mid
    linarith
  have hs₂_dist : dist y₀ s₂ = dist y₀ s₁ := by
    have hsq : dist y₀ s₂ ^ 2 = dist y₀ s₁ ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change dist (-(Real.pi / 2)) (-Real.pi - s₁.ofLp 0) ^ 2 +
          dist (3 : ℝ) (s₁.ofLp 1) ^ 2 =
        dist (-(Real.pi / 2)) (s₁.ofLp 0) ^ 2 + dist (3 : ℝ) (s₁.ofLp 1) ^ 2
      have hsub : -(Real.pi / 2) - (-Real.pi - s₁.ofLp 0) = -(-(Real.pi / 2) - s₁.ofLp 0) := by
        ring
      simp only [Real.dist_eq, hsub, abs_neg]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h1
  refine ⟨?_, s₁, hs₁_mem, s₂, hs₂_mem, hs₁₂_ne, hs₁_inf, hs₂_dist.trans hs₁_inf⟩
  change ¬ (Real.sin (-(Real.pi / 2)) - 1 ≤ 3 ∧ 3 ≤ Real.sin (-(Real.pi / 2)) + 1)
  rw [Real.sin_neg, Real.sin_pi_div_two]
  norm_num

end SectionOnePointTwoCounterexamples

/-! ### Slanted Polygonal $V$-Strip: `MetricCollapsingSpace` Counterexample to Lemma 2.2 -/

section SlantedVExample

/-- The compact polygonal subset $X \subset \mathbb{R}^2$ consisting of the horizontal segment
$[-1, 4] \times \{0\}$ and the two slanted segments from $(-1, 0)$ to $(1, 1)$ and from $(4, 0)$
to $(2, 1)$. -/
def slantedVSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p.ofLp 1 = 0 ∧ -1 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 4) ∨
    (0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 ∧ p.ofLp 0 = -1 + 2 * p.ofLp 1) ∨
    (0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 ∧ p.ofLp 0 = 4 - 2 * p.ofLp 1)}

/-- Membership characterization for `slantedVSet`. -/
lemma mem_slantedVSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ slantedVSet ↔
      (p.ofLp 1 = 0 ∧ -1 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 4) ∨
        (0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 ∧ p.ofLp 0 = -1 + 2 * p.ofLp 1) ∨
        (0 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 1 ∧ p.ofLp 0 = 4 - 2 * p.ofLp 1) := by
  exact Iff.rfl

private def slantedVRetractSet : Set slantedVSet :=
  {p | p.1.ofLp 1 = 0}

private noncomputable def slantedVRetract (s : slantedVSet) : slantedVRetractSet :=
  if hy : s.1.ofLp 1 = 0 then
    ⟨s, hy⟩
  else if s.1.ofLp 0 ≤ 3 / 2 then
    ⟨⟨WithLp.toLp 2 ![-1, 0], mem_slantedVSet_iff.mpr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)⟩,
      rfl⟩
  else
    ⟨⟨WithLp.toLp 2 ![4, 0], mem_slantedVSet_iff.mpr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)⟩,
      rfl⟩

private lemma abs_clamp01_sub_le (s t : ℝ) :
    |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |s - t| := by
  have hmin_lip : |min 1 s - min 1 t| ≤ |s - t| := by
    rcases le_total 1 s with hs | hs <;> rcases le_total 1 t with ht | ht
    · rw [min_eq_left hs, min_eq_left ht, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hs, min_eq_right ht, abs_of_nonneg (by linarith)]
      exact (by linarith : 1 - t ≤ s - t).trans (le_abs_self _)
    · rw [min_eq_right hs, min_eq_left ht, abs_of_nonpos (by linarith), neg_sub, abs_sub_comm]
      exact (by linarith : 1 - s ≤ t - s).trans (le_abs_self _)
    · rw [min_eq_right hs, min_eq_right ht]
  have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact (by linarith : a ≤ a - b).trans (le_abs_self _)
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_sub_comm]
      exact (by linarith : b ≤ b - a).trans (le_abs_self _)
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  exact (hmax_lip _ _).trans hmin_lip

private lemma intrinsicEDist_slantedVRetract_le (u v : slantedVRetractSet) :
    TauCeti.intrinsicEDist u v ≤ ENNReal.ofReal (1 * dist u.1 v.1) := by
  let x₀ : ℝ := u.1.1.ofLp 0
  let x₁ : ℝ := v.1.1.ofLp 0
  have hx₀ : -1 ≤ x₀ ∧ x₀ ≤ 4 := by
    have hy : u.1.1.ofLp 1 = 0 := u.2
    dsimp only [x₀]
    rcases mem_slantedVSet_iff.mp u.1.2 with ⟨_, h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact ⟨h1, h2⟩
    · constructor <;> linarith
    · constructor <;> linarith
  have hx₁ : -1 ≤ x₁ ∧ x₁ ≤ 4 := by
    have hy : v.1.1.ofLp 1 = 0 := v.2
    dsimp only [x₁]
    rcases mem_slantedVSet_iff.mp v.1.2 with ⟨_, h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact ⟨h1, h2⟩
    · constructor <;> linarith
    · constructor <;> linarith
  let τ : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hτ_mem : ∀ t : ℝ, 0 ≤ τ t ∧ τ t ≤ 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let γVec : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![(1 - τ t) * x₀ + τ t * x₁, 0]
  have hγ_mem : ∀ t : ℝ, γVec t ∈ slantedVSet := fun t ↦ by
    obtain ⟨h0, h1⟩ := hτ_mem t
    refine mem_slantedVSet_iff.mpr (Or.inl ⟨rfl, ?_, ?_⟩)
    · change -1 ≤ (1 - τ t) * x₀ + τ t * x₁
      nlinarith
    · change (1 - τ t) * x₀ + τ t * x₁ ≤ 4
      nlinarith
  let γFun : ℝ → slantedVRetractSet := fun t ↦ ⟨⟨γVec t, hγ_mem t⟩, rfl⟩
  let K : ℝ≥0 := ⟨|x₁ - x₀|, abs_nonneg _⟩
  have hLip : LipschitzWith K γFun := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have hsq : dist (γFun s) (γFun t) ^ 2 ≤ (|x₁ - x₀| * dist s t) ^ 2 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist ((1 - τ s) * x₀ + τ s * x₁) ((1 - τ t) * x₀ + τ t * x₁) ^ 2 +
        dist (0 : ℝ) 0 ^ 2 ≤ _
      have hξ : ((1 - τ s) * x₀ + τ s * x₁) - ((1 - τ t) * x₀ + τ t * x₁) =
          (τ s - τ t) * (x₁ - x₀) := by ring
      have hclamp := abs_clamp01_sub_le s t
      have hmul : |τ s - τ t| * |x₁ - x₀| ≤ |s - t| * |x₁ - x₀| :=
        mul_le_mul_of_nonneg_right hclamp (abs_nonneg _)
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.dist_eq, hξ, abs_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact le_of_sq_le_sq hsq (by positivity)
  have hu0 : γFun 0 = u := by
    apply Subtype.ext
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · change (1 - max 0 (min 1 (0 : ℝ))) * x₀ + max 0 (min 1 (0 : ℝ)) * x₁ = u.1.1.ofLp 0
      norm_num [x₀]
    · exact u.2.symm
  have hv1 : γFun 1 = v := by
    apply Subtype.ext
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · change (1 - max 0 (min 1 (1 : ℝ))) * x₀ + max 0 (min 1 (1 : ℝ)) * x₁ = v.1.1.ofLp 0
      norm_num [x₁]
    · exact v.2.symm
  let γ : Path u v :=
    { toFun := fun t ↦ γFun t.1
      continuous_toFun := hLip.continuous.comp continuous_subtype_val
      source' := hu0
      target' := hv1 }
  have heq_ext : EqOn γ.extend γFun (Icc (0 : ℝ) 1) := fun t ht ↦ γ.extend_apply ht
  have hK_eq : (K : ℝ≥0∞) * ENNReal.ofReal (1 - 0) = ENNReal.ofReal |x₁ - x₀| := by
    rw [sub_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hvar : eVariationOn γ univ ≤ ENNReal.ofReal |x₁ - x₀| := by
    calc
      eVariationOn γ univ = eVariationOn γ.extend (Icc (0 : ℝ) 1) := γ.eVariationOn_extend.symm
      _ = eVariationOn γFun (Icc (0 : ℝ) 1) := eVariationOn.eq_of_eqOn heq_ext
      _ = eVariationOn (γFun ∘ id) (Icc (0 : ℝ) 1) := rfl
      _ ≤ (K : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
          hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (1 - 0) := by rw [eVariationOn_id_Icc]
      _ = ENNReal.ofReal |x₁ - x₀| := hK_eq
  have hx_le : |x₁ - x₀| ≤ 1 * dist u.1 v.1 := by
    rw [one_mul]
    have hsq : |x₁ - x₀| ^ 2 ≤ dist u.1 v.1 ^ 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
        abs_sub_comm]
      nlinarith [sq_nonneg |u.1.1.ofLp 1 - v.1.1.ofLp 1|]
    exact le_of_sq_le_sq hsq dist_nonneg
  calc
    TauCeti.intrinsicEDist u v ≤ eVariationOn γ univ := γ.intrinsicEDist_le_eVariationOn
    _ ≤ ENNReal.ofReal |x₁ - x₀| := hvar
    _ ≤ ENNReal.ofReal (1 * dist u.1 v.1) := ENNReal.ofReal_le_ofReal hx_le

/-- A compact path-connected polygonal subspace $X \subset \mathbb{R}^2$ consisting of a
horizontal base $T = [-1, 4] \times \{0\}$ and two slanted segments from $(-1, 0)$ to $(1, 1)$
and from $(4, 0)$ to $(2, 1)$, equipped with a canonical `MetricCollapsingSpace` structure
($S = X$, fiber bound $f = 5 / 2$, path Lipschitz constant $L = 1$). -/
noncomputable def slantedVCollapsingSpace : MetricCollapsingSpace slantedVSet where
  collapseSet := univ
  collapseSet_nonempty :=
    ⟨⟨WithLp.toLp 2 ![0, 0], mem_slantedVSet_iff.mpr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)⟩,
      mem_univ _⟩
  collapseSet_isClosed := isClosed_univ
  retractSet := slantedVRetractSet
  retractSet_subset := subset_univ _
  retract := fun s ↦ slantedVRetract s.1
  retract_self := fun t ↦ by
    dsimp only [slantedVRetract]
    split_ifs with h
    · rfl
    · exact absurd t.2 h
    · exact absurd t.2 h
  projS := fun z ↦ ⟨z, mem_univ z⟩
  dist_projS := fun z ↦ by rw [dist_self, Metric.infDist_zero_of_mem (mem_univ z)]
  unique_closest_fiber := fun z s hs ↦ by
    have h0 : dist z s.1 = 0 := hs.trans (Metric.infDist_zero_of_mem (mem_univ z))
    exact congrArg slantedVRetract (dist_eq_zero.mp h0).symm
  fiberBound := 5 / 2
  fiberBound_nonneg := by norm_num
  dist_retract_le := fun s ↦ by
    dsimp only [slantedVRetract]
    split_ifs with hy hx
    · simp
      norm_num
    · rcases mem_slantedVSet_iff.mp s.1.2 with ⟨hy0, _, _⟩ | ⟨hy0, hy1, hx_eq⟩ |
          ⟨hy0, hy1, hx_eq⟩
      · exact absurd hy0 hy
      · have hsq : dist s.1.1 (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤
            (5 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
          change dist (s.1.1.ofLp 0) (-1 : ℝ) ^ 2 + dist (s.1.1.ofLp 1) 0 ^ 2 ≤ (5 / 2) ^ 2
          rw [Real.dist_eq, Real.dist_eq, hx_eq, sq_abs, sq_abs]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
      · exfalso
        linarith
    · rcases mem_slantedVSet_iff.mp s.1.2 with ⟨hy0, _, _⟩ | ⟨hy0, hy1, hx_eq⟩ |
          ⟨hy0, hy1, hx_eq⟩
      · exact absurd hy0 hy
      · exfalso
        linarith
      · have hsq : dist s.1.1 (WithLp.toLp 2 ![4, 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 ≤
            (5 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
          change dist (s.1.1.ofLp 0) (4 : ℝ) ^ 2 + dist (s.1.1.ofLp 1) 0 ^ 2 ≤ (5 / 2) ^ 2
          rw [Real.dist_eq, Real.dist_eq, hx_eq, sq_abs, sq_abs]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  pathLipschitz := 1
  pathLipschitz_nonneg := zero_le_one
  intrinsicEDist_le := intrinsicEDist_slantedVRetract_le

private lemma slantedVCollapsingSpace_collapseSet :
    slantedVCollapsingSpace.collapseSet = univ :=
  rfl

private lemma slantedVCollapsingSpace_retract (s : slantedVCollapsingSpace.collapseSet) :
    slantedVCollapsingSpace.retract s = slantedVRetract s.1 :=
  rfl

private lemma slantedVCollapsingSpace_fiberBound :
    slantedVCollapsingSpace.fiberBound = 5 / 2 :=
  rfl

/-- **`MetricCollapsingSpace` counterexample to the unadjusted Lemma 2.2 constant**: on the
genuine `MetricCollapsingSpace` `slantedVCollapsingSpace` ($b = 1$, $c = 0$, $f = 5 / 2$), the
points $q_1 = (1, 1)$ and $q_2 = (2, 1)$ lie at distance $1$ while their fiber representatives
$q_1' = (-1, 0)$ and $q_2' = (4, 0)$ lie at distance $5 > 7 / 2 = b^2 \mathrm{dist}(q_1, q_2) +
(b^2 f + b c + c)$. -/
theorem not_slantedV_paper_lemma_fiber_bound :
    let M := slantedVCollapsingSpace
    let q₁ : slantedVSet :=
      ⟨WithLp.toLp 2 ![1, 1],
        mem_slantedVSet_iff.mpr (Or.inr (Or.inl ⟨zero_le_one, le_rfl, by norm_num⟩))⟩
    let q₂ : slantedVSet :=
      ⟨WithLp.toLp 2 ![2, 1],
        mem_slantedVSet_iff.mpr (Or.inr (Or.inr ⟨zero_le_one, le_rfl, by norm_num⟩))⟩
    let hq₁ : q₁ ∈ M.collapseSet := by
      rw [slantedVCollapsingSpace_collapseSet]
      exact mem_univ q₁
    let hq₂ : q₂ ∈ M.collapseSet := by
      rw [slantedVCollapsingSpace_collapseSet]
      exact mem_univ q₂
    let b : ℝ := 1
    let c : ℝ := 0
    b ^ 2 * dist q₁ q₂ + (b ^ 2 * M.fiberBound + b * c + c) <
      dist (M.retract ⟨q₁, hq₁⟩).1 (M.retract ⟨q₂, hq₂⟩).1 := by
  intro M q₁ q₂ hq₁ hq₂ b c
  have hq₁₂ : dist q₁ q₂ = 1 := by
    have hsq : dist q₁ q₂ ^ 2 = 1 ^ 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (1 : ℝ) 2 ^ 2 + dist (1 : ℝ) 1 ^ 2 = 1 ^ 2
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.dist_eq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq zero_le_one] at h1
  have hr₁ : (M.retract ⟨q₁, hq₁⟩).1.1 = WithLp.toLp 2 ![-1, 0] := by
    rw [slantedVCollapsingSpace_retract]
    dsimp only [slantedVRetract]
    split_ifs with h1 h2
    · exfalso
      change (1 : ℝ) = 0 at h1
      norm_num at h1
    · rfl
    · exfalso
      change ¬ (1 : ℝ) ≤ 3 / 2 at h2
      norm_num at h2
  have hr₂ : (M.retract ⟨q₂, hq₂⟩).1.1 = WithLp.toLp 2 ![4, 0] := by
    rw [slantedVCollapsingSpace_retract]
    dsimp only [slantedVRetract]
    split_ifs with h1 h2
    · exfalso
      change (1 : ℝ) = 0 at h1
      norm_num at h1
    · exfalso
      change (2 : ℝ) ≤ 3 / 2 at h2
      norm_num at h2
    · rfl
  have hr_dist :
      dist (M.retract ⟨q₁, hq₁⟩).1 (M.retract ⟨q₂, hq₂⟩).1 = 5 := by
    have hsq :
        dist (M.retract ⟨q₁, hq₁⟩).1 (M.retract ⟨q₂, hq₂⟩).1 ^ 2 = 5 ^ 2 := by
      rw [Subtype.dist_eq, hr₁, hr₂, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (-1 : ℝ) 4 ^ 2 + dist (0 : ℝ) 0 ^ 2 = 5 ^ 2
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.dist_eq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
  have hf : M.fiberBound = 5 / 2 := slantedVCollapsingSpace_fiberBound
  rw [hq₁₂, hr_dist, hf]
  dsimp only [b, c]
  norm_num

end SlantedVExample

end Papers.arxiv_2202_05915
