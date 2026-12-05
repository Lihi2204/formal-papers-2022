module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Gamal, Fu-Gui Shi, "Existence and
   uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_\mathcal{M}-$metric
   space", arXiv:2206.06345 (v1), https://arxiv.org/abs/2206.06345. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06345.ContractionResults

import Mathlib.Tactic

/-!
# Counterexamples on $(\mathbb{R}, \le)$ for Additive Ball Bounds and Global Uniqueness

This module formalizes concrete counterexamples on $(\mathbb{R}, \le)$ under standard Lean axioms
for the statement discrepancies in Section 3 of Mohamed Gamal and Fu-Gui Shi, *"Existence and
uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_{\mathcal{M}}$-metric
space"*, `arXiv:2206.06345v1`. Examples 3.3 and 3.7 live in `Examples.lean`, and the
non-totally-ordered poset non-vacuity witness lives in `OrderedPosetWitness.lean`.

## Main declarations

- **Order-limit and closed-ball lower-bound lemmas on $(\mathbb{R}, \le)$**:
  - `Papers.arxiv_2206_06345.antitone_lower_bound_real_gMetric`,
    `Papers.arxiv_2206_06345.antitone_lower_bound_real_mulMetric`: every antitone sequence in
    $\mathbb{R}$ that converges to $s$ under `mulGMetricOfMetric` or `mulMetricOfMetric` satisfies
    $s \le x_n$ for all $n$.
  - `Papers.arxiv_2206_06345.exists_lower_bound_closedGBall_real`,
    `Papers.arxiv_2206_06345.exists_lower_bound_closedMulBall_real`: every pair of points in a
    closed ball on $\mathbb{R}$ admits `min ν ϖ` as a common lower bound inside the closed ball.
- **Counterexamples for literal additive center-displacement bounds**:
  - `Papers.arxiv_2206_06345.additiveBallCounterexampleGMap`,
    `Papers.arxiv_2206_06345.counterexample_no_fixedPt_under_additive_gBall_bound`: a globally
    monotone fixed-point-free self-map on $\mathbb{R}$ satisfying all structural, order-limit,
    common-lower-bound, closed-$G_{\mathcal{M}}$-ball contraction (for every $m > 0$), and literal
    additive bound $G(\nu_0, F\nu_0, F\nu_0) = (1 - \eta)\gamma$ hypotheses at $\nu_0 = 0$,
    $\gamma = 10$, $\eta = 1/2$.
  - `Papers.arxiv_2206_06345.additiveBallCounterexampleMulMap`,
    `Papers.arxiv_2206_06345.counterexample_no_fixedPt_under_additive_mulBall_bound`: the
    analogous fixed-point-free counterexample for multiplicative metric closed-ball contractions
    under $d(\nu_0, F\nu_0) = (1 - \eta)\gamma$.
- **Counterexample for global uniqueness outside the closed ball**:
  - `Papers.arxiv_2206_06345.outsideBallFixedPtMap`,
    `Papers.arxiv_2206_06345.counterexample_nonunique_global_fixedPt_outside_ball`: a globally
    monotone step self-map on $\mathbb{R}$ satisfying both the literal additive and multiplicative
    ball bounds as well as all closed-ball contractive inequalities for every $m > 0$ at
    $\nu_0 = 0$, $\gamma = 4$, $\eta = 1/2$, with $0$ as the unique fixed point inside the closed
    ball and a second fixed point $3 \ne 0$ outside the ball.

## Formalization notes

1. **Additive vs. multiplicative center-displacement condition**: In Theorem 3.1, Corollary 3.2,
   Corollary 3.4, Corollary 3.5, and Theorem 3.6 of `arXiv:2206.06345v1`, the center-displacement
   condition is written additively as $G(\nu_0, F\nu_0, F\nu_0) \le (1 - \eta)\gamma$ (or
   $d(\nu_0, F\nu_0) \le (1 - \eta)\gamma$). The declarations
   `counterexample_no_fixedPt_under_additive_gBall_bound` and
   `counterexample_no_fixedPt_under_additive_mulBall_bound` show that under the literal additive
   inequality a map satisfying all remaining hypotheses on $(\mathbb{R}, \le)$ can be fixed-point
   free on the entire space.
2. **Closed-ball vs. global uniqueness**: When contractiveness is assumed only on the closed ball
   $\overline{\mathcal{B}_{\gamma}(\nu_0, \gamma)}$, fixed points outside the ball are unconstrained
   by the hypothesis; `counterexample_nonunique_global_fixedPt_outside_ball` exhibits a monotone
   self-map on $(\mathbb{R}, \le)$ satisfying both the additive and multiplicative ball bounds and
   all contractive inequalities on the closed ball, with a unique fixed point $0$ in the closed ball
   and a second fixed point $3$ outside the ball.
See `## Formalization Notes` in `Papers/arxiv_2206_06345/README.md` for complete details.
-/

public section

namespace Papers.arxiv_2206_06345

open Filter Set Metric GMetric
open scoped Topology

/-! ### Auxiliary Real Exponential, Perimeter, and Antitone Limit Lemmas -/

section AuxHelpers

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2)]
  have hpow : ((3 / 2 : ℝ) ^ 4) ≤ (Real.exp (1 / 2)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hhalf 4
  have hexp : (Real.exp (1 / 2)) ^ 4 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [(by norm_num : (4 : ℝ) < (3 / 2 : ℝ) ^ 4)]

private lemma perimeter_div_const (x y z c : ℝ) (hc : 0 < c) :
    |x / c - y / c| + |y / c - z / c| + |z / c - x / c| =
      (|x - y| + |y - z| + |z - x|) / c := by
  have hsub : ∀ a b : ℝ, |a / c - b / c| = |a - b| / c := fun a b ↦ by
    rw [← sub_div, abs_div, abs_of_pos hc]
  rw [hsub, hsub, hsub]; ring

private lemma perimeter_sub_const (x y z c : ℝ) :
    |(x - c) - (y - c)| + |(y - c) - (z - c)| + |(z - c) - (x - c)| =
      |x - y| + |y - z| + |z - x| := by
  have hsub : ∀ a b : ℝ, (a - c) - (b - c) = a - b := fun a b ↦ by ring
  rw [hsub, hsub, hsub]

private lemma antitone_lower_bound_of_tendsto_real {u : ℕ → ℝ} {s : ℝ}
    (hanti : Antitone u) (htend : Tendsto u atTop (𝓝 s)) (n : ℕ) : s ≤ u n :=
  le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun _ hk ↦ hanti hk⟩)

end AuxHelpers

/-! ### Counterexamples on $(\mathbb{R}, \le)$ for Additive Ball Bounds and Global Uniqueness -/

section Counterexamples

/-- Every antitone sequence in $\mathbb{R}$ that $G_{\mathcal{M}}$-converges to $s$ under
`mulGMetricOfMetric` satisfies $s \le x_n$ for all $n$. -/
theorem antitone_lower_bound_real_gMetric {xseq : ℕ → ℝ} {s : ℝ}
    (hanti : Antitone xseq) (hconv : GConvergesTo mulGMetricOfMetric xseq s) (n : ℕ) :
    s ≤ xseq n :=
  antitone_lower_bound_of_tendsto_real hanti
    (GMetric.mulGMetricOfMetric_mulGConvergesTo_iff_tendsto.mp hconv) n

/-- Every antitone sequence in $\mathbb{R}$ that converges to $s$ under `mulMetricOfMetric`
satisfies $s \le x_n$ for all $n$. -/
theorem antitone_lower_bound_real_mulMetric {xseq : ℕ → ℝ} {s : ℝ}
    (hanti : Antitone xseq) (hconv : MulConvergesTo mulMetricOfMetric xseq s) (n : ℕ) :
    s ≤ xseq n :=
  antitone_lower_bound_of_tendsto_real hanti
    (Metric.mulConvergesTo_mulMetricOfMetric_iff_tendsto.mp hconv) n

/-- Every pair of points in `closedGBall mulGMetricOfMetric ν₀ γ` on $\mathbb{R}$ admits `min ν ϖ`
as a common lower bound inside the closed ball. -/
theorem exists_lower_bound_closedGBall_real (ν₀ γ : ℝ) :
    ∀ ν ∈ closedGBall mulGMetricOfMetric ν₀ γ, ∀ ϖ ∈ closedGBall mulGMetricOfMetric ν₀ γ,
      ∃ t ∈ closedGBall mulGMetricOfMetric ν₀ γ, t ≤ ν ∧ t ≤ ϖ := by
  intro ν hν ϖ hϖ
  refine ⟨min ν ϖ, ?_, min_le_left ν ϖ, min_le_right ν ϖ⟩
  rcases min_choice ν ϖ with h | h <;> rwa [h]

/-- Every pair of points in `closedMulBall mulMetricOfMetric ν₀ γ` on $\mathbb{R}$ admits `min ν ϖ`
as a common lower bound inside the closed ball. -/
theorem exists_lower_bound_closedMulBall_real (ν₀ γ : ℝ) :
    ∀ ν ∈ closedMulBall mulMetricOfMetric ν₀ γ, ∀ ϖ ∈ closedMulBall mulMetricOfMetric ν₀ γ,
      ∃ t ∈ closedMulBall mulMetricOfMetric ν₀ γ, t ≤ ν ∧ t ≤ ϖ := by
  intro ν hν ϖ hϖ
  refine ⟨min ν ϖ, ?_, min_le_left ν ϖ, min_le_right ν ϖ⟩
  rcases min_choice ν ϖ with h | h <;> rwa [h]

/-- Piecewise-affine monotone fixed-point-free map on $\mathbb{R}$ showing that the literal
additive ball bound $G(\nu_0, F\nu_0, F\nu_0) \le (1 - \eta)\gamma$ does not keep the Picard orbit
inside the closed $G_{\mathcal{M}}$-ball and fails to guarantee a fixed point. -/
noncomputable def additiveBallCounterexampleGMap (x : ℝ) : ℝ :=
  if -Real.log 4 ≤ x then x / 2 - Real.log 5 / 2 else x + Real.log 2 - Real.log 5 / 2

/-- Definitional unfolding of `additiveBallCounterexampleGMap`. -/
lemma additiveBallCounterexampleGMap_def (x : ℝ) :
    additiveBallCounterexampleGMap x =
      if -Real.log 4 ≤ x then x / 2 - Real.log 5 / 2 else x + Real.log 2 - Real.log 5 / 2 := by
  rfl

/-- Evaluation of `additiveBallCounterexampleGMap` for $-\ln 4 \le x$. -/
lemma additiveBallCounterexampleGMap_apply_ge {x : ℝ} (hx : -Real.log 4 ≤ x) :
    additiveBallCounterexampleGMap x = x / 2 - Real.log 5 / 2 := by
  rw [additiveBallCounterexampleGMap_def]; split_ifs; rfl

/-- Evaluation of `additiveBallCounterexampleGMap` for $x < -\ln 4$. -/
lemma additiveBallCounterexampleGMap_apply_lt {x : ℝ} (hx : x < -Real.log 4) :
    additiveBallCounterexampleGMap x = x + Real.log 2 - Real.log 5 / 2 := by
  rw [additiveBallCounterexampleGMap_def]; split_ifs with h
  · linarith
  · rfl

private lemma log_four_eq_two_mul_log_two : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [(by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)), Real.log_pow]; norm_num

/-- `additiveBallCounterexampleGMap` is globally monotone on $\mathbb{R}$. -/
theorem monotone_additiveBallCounterexampleGMap : Monotone additiveBallCounterexampleGMap := by
  intro x y hxy
  rw [additiveBallCounterexampleGMap_def, additiveBallCounterexampleGMap_def]
  have hlog := log_four_eq_two_mul_log_two
  split_ifs with hx hy hy <;> linarith

/-- Every real number satisfies `additiveBallCounterexampleGMap x < x`, so the map is strictly
decreasing along orbits and has no fixed points anywhere in $\mathbb{R}$. -/
theorem additiveBallCounterexampleGMap_lt_self (x : ℝ) :
    additiveBallCounterexampleGMap x < x := by
  have hlog45 : Real.log (4 : ℝ) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog := log_four_eq_two_mul_log_two
  rw [additiveBallCounterexampleGMap_def]; split_ifs with hx <;> linarith

/-- Counterexample on $(\mathbb{R}, \le, \mathrm{mulGMetricOfMetric})$ with $\nu_0 = 0$,
$\gamma = 10$, and $\eta = 1/2$: all structural, monotonicity, closed-ball contraction (including
$m$-th root and $\Delta$-implicit contractions for every $m > 0$), order-limit, common-lower-bound,
and literal additive center-displacement hypotheses hold simultaneously, yet
`additiveBallCounterexampleGMap` has no fixed point in $\mathbb{R}$. -/
theorem counterexample_no_fixedPt_under_additive_gBall_bound :
    IsMultiplicativeGMetric (mulGMetricOfMetric (X := ℝ)) ∧
      IsGComplete (mulGMetricOfMetric (X := ℝ)) ∧
      Monotone additiveBallCounterexampleGMap ∧ additiveBallCounterexampleGMap 0 ≤ 0 ∧
      (∀ m > 0, ∀ ν ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10,
        ∀ ϖ ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10,
        ∀ ϑ ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10,
        mthRoot m (mulGMetricOfMetric (additiveBallCounterexampleGMap ν)
          (additiveBallCounterexampleGMap ϖ) (additiveBallCounterexampleGMap ϑ)) ≤
            (mthRoot m (mulGMetricOfMetric ν ϖ ϑ)) ^ (1 / 2 : ℝ) ∧
        mthRoot m (mulGMetricOfMetric (additiveBallCounterexampleGMap ν)
          (additiveBallCounterexampleGMap ϖ) (additiveBallCounterexampleGMap ϑ)) ≤
            deltaImplicitBound mulGMetricOfMetric additiveBallCounterexampleGMap m (1 / 2) ν ϖ ϑ) ∧
      mulGMetricOfMetric (0 : ℝ) (additiveBallCounterexampleGMap 0)
        (additiveBallCounterexampleGMap 0) = (1 - 1 / 2) * 10 ∧
      (∀ (xseq : ℕ → ℝ) (s : ℝ), Antitone xseq →
        GConvergesTo mulGMetricOfMetric xseq s → ∀ n, s ≤ xseq n) ∧
      (∀ ν ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10,
        ∀ ϖ ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10,
        ∃ t ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10, t ≤ ν ∧ t ≤ ϖ) ∧
      (∀ x : ℝ, ¬ Function.IsFixedPt additiveBallCounterexampleGMap x) := by
  have hmem_ge : ∀ x ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 10, -Real.log 4 ≤ x := by
    intro x hx
    simp only [GMetric.mem_closedMulGBall_iff, mulGMetricOfMetric,
      GMetric.mulGMetricOfMetric_pair_right, Real.dist_eq, zero_sub, abs_neg] at hx
    have hexp16 : Real.exp (2 * Real.log 4) = 16 := by
      have h2log : 2 * Real.log (4 : ℝ) = Real.log 16 := by
        rw [(by norm_num : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ)), Real.log_pow]; norm_num
      rw [h2log, Real.exp_log (by norm_num)]
    have habs : |x| < Real.log 4 := by
      linarith [Real.exp_lt_exp.mp (by linarith : Real.exp (2 * |x|) < Real.exp (2 * Real.log 4))]
    linarith [(abs_lt.mp habs).1]
  have hcenter : mulGMetricOfMetric (0 : ℝ) (additiveBallCounterexampleGMap 0)
      (additiveBallCounterexampleGMap 0) = (1 - 1 / 2) * 10 := by
    have h0ge : -Real.log (4 : ℝ) ≤ 0 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hF0 : additiveBallCounterexampleGMap 0 = -Real.log 5 / 2 := by
      rw [additiveBallCounterexampleGMap_apply_ge h0ge]; ring
    have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
    simp only [mulGMetricOfMetric, GMetric.mulGMetricOfMetric_pair_right, hF0, Real.dist_eq]
    have habs : |(0 : ℝ) - -Real.log 5 / 2| = Real.log 5 / 2 := by
      rw [(by ring : (0 : ℝ) - -Real.log 5 / 2 = Real.log 5 / 2), abs_of_pos (by linarith)]
    rw [habs, (by ring : (2 : ℝ) * (Real.log 5 / 2) = Real.log 5), Real.exp_log (by norm_num)]
    norm_num
  refine ⟨isMultiplicativeGMetric_mulGMetricOfMetric, GMetric.isMulGComplete_mulGMetricOfMetric,
    monotone_additiveBallCounterexampleGMap, (additiveBallCounterexampleGMap_lt_self 0).le,
    ?_, hcenter, fun _ _ hanti hconv n ↦ antitone_lower_bound_real_gMetric hanti hconv n,
    exists_lower_bound_closedGBall_real 0 10,
    fun x hfix ↦ (additiveBallCounterexampleGMap_lt_self x).ne hfix⟩
  intro m hm ν hν ϖ hϖ ϑ hϑ
  have hpow : mulGMetricOfMetric (additiveBallCounterexampleGMap ν)
      (additiveBallCounterexampleGMap ϖ) (additiveBallCounterexampleGMap ϑ) ≤
        (mulGMetricOfMetric ν ϖ ϑ) ^ (1 / 2 : ℝ) := by
    simp only [mulGMetricOfMetric, GMetric.mulGMetricOfMetric_apply,
      additiveBallCounterexampleGMap_apply_ge (hmem_ge ν hν),
      additiveBallCounterexampleGMap_apply_ge (hmem_ge ϖ hϖ),
      additiveBallCounterexampleGMap_apply_ge (hmem_ge ϑ hϑ), ← Real.exp_mul,
      Real.dist_eq, perimeter_sub_const _ _ _ (Real.log 5 / 2),
      perimeter_div_const _ _ _ 2 (by norm_num)]
    exact Real.exp_le_exp.mpr (by ring_nf; rfl)
  have hroot : mthRoot m (mulGMetricOfMetric (additiveBallCounterexampleGMap ν)
      (additiveBallCounterexampleGMap ϖ) (additiveBallCounterexampleGMap ϑ)) ≤
        (mthRoot m (mulGMetricOfMetric ν ϖ ϑ)) ^ (1 / 2 : ℝ) :=
    (mthRoot_le_rpow_iff hm (isMultiplicativeGMetric_mulGMetricOfMetric.nonneg _ _ _)
      (isMultiplicativeGMetric_mulGMetricOfMetric.nonneg _ _ _)).mpr hpow
  exact ⟨hroot, hroot.trans (rpow_mthRoot_le_deltaImplicitBound
    isMultiplicativeGMetric_mulGMetricOfMetric additiveBallCounterexampleGMap m
    (by norm_num) ν ϖ ϑ)⟩

/-- Piecewise-affine monotone fixed-point-free map on $\mathbb{R}$ showing that the literal
additive ball bound $d(\nu_0, F\nu_0) \le (1 - \eta)\gamma$ fails to guarantee a fixed point for
multiplicative metric contractions. -/
noncomputable def additiveBallCounterexampleMulMap (x : ℝ) : ℝ :=
  if -Real.log 16 ≤ x then x / 2 - Real.log 5 else x + Real.log 4 - Real.log 5

/-- Definitional unfolding of `additiveBallCounterexampleMulMap`. -/
lemma additiveBallCounterexampleMulMap_def (x : ℝ) :
    additiveBallCounterexampleMulMap x =
      if -Real.log 16 ≤ x then x / 2 - Real.log 5 else x + Real.log 4 - Real.log 5 := by
  rfl

/-- Evaluation of `additiveBallCounterexampleMulMap` for $-\ln 16 \le x$. -/
lemma additiveBallCounterexampleMulMap_apply_ge {x : ℝ} (hx : -Real.log 16 ≤ x) :
    additiveBallCounterexampleMulMap x = x / 2 - Real.log 5 := by
  rw [additiveBallCounterexampleMulMap_def]; split_ifs; rfl

/-- Evaluation of `additiveBallCounterexampleMulMap` for $x < -\ln 16$. -/
lemma additiveBallCounterexampleMulMap_apply_lt {x : ℝ} (hx : x < -Real.log 16) :
    additiveBallCounterexampleMulMap x = x + Real.log 4 - Real.log 5 := by
  rw [additiveBallCounterexampleMulMap_def]; split_ifs with h
  · linarith
  · rfl

private lemma log_sixteen_eq_two_mul_log_four : Real.log (16 : ℝ) = 2 * Real.log 4 := by
  rw [(by norm_num : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ)), Real.log_pow]; norm_num

/-- `additiveBallCounterexampleMulMap` is globally monotone on $\mathbb{R}$. -/
theorem monotone_additiveBallCounterexampleMulMap : Monotone additiveBallCounterexampleMulMap := by
  intro x y hxy
  rw [additiveBallCounterexampleMulMap_def, additiveBallCounterexampleMulMap_def]
  have hlog := log_sixteen_eq_two_mul_log_four
  split_ifs with hx hy hy <;> linarith

/-- Every real number satisfies `additiveBallCounterexampleMulMap x < x`. -/
theorem additiveBallCounterexampleMulMap_lt_self (x : ℝ) :
    additiveBallCounterexampleMulMap x < x := by
  have hlog45 : Real.log (4 : ℝ) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog16_25 : Real.log (16 : ℝ) < 2 * Real.log 5 := by
    have h2log5 : 2 * Real.log (5 : ℝ) = Real.log 25 := by
      rw [(by norm_num : (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ)), Real.log_pow]; norm_num
    rw [h2log5]; exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [additiveBallCounterexampleMulMap_def]; split_ifs with hx <;> linarith

/-- Counterexample on $(\mathbb{R}, \le, \mathrm{mulMetricOfMetric})$ with $\nu_0 = 0$,
$\gamma = 10$, and $\eta = 1/2$: all multiplicative-metric closed-ball contraction hypotheses (for
every $m > 0$) and the literal additive ball bound $d(0, F(0)) = (1 - 1/2) \cdot 10$ hold, yet
`additiveBallCounterexampleMulMap` has no fixed point in $\mathbb{R}$. -/
theorem counterexample_no_fixedPt_under_additive_mulBall_bound :
    IsMultiplicativeMetric (mulMetricOfMetric (X := ℝ)) ∧
      IsMulComplete (mulMetricOfMetric (X := ℝ)) ∧
      Monotone additiveBallCounterexampleMulMap ∧ additiveBallCounterexampleMulMap 0 ≤ 0 ∧
      (∀ m > 0, ∀ ν ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 10,
        ∀ ϖ ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 10,
        mthRoot m (mulMetricOfMetric (additiveBallCounterexampleMulMap ν)
          (additiveBallCounterexampleMulMap ϖ)) ≤
            (mthRoot m (mulMetricOfMetric ν ϖ)) ^ (1 / 2 : ℝ)) ∧
      mulMetricOfMetric (0 : ℝ) (additiveBallCounterexampleMulMap 0) = (1 - 1 / 2) * 10 ∧
      (∀ (xseq : ℕ → ℝ) (s : ℝ), Antitone xseq →
        MulConvergesTo mulMetricOfMetric xseq s → ∀ n, s ≤ xseq n) ∧
      (∀ ν ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 10,
        ∀ ϖ ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 10,
        ∃ t ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 10, t ≤ ν ∧ t ≤ ϖ) ∧
      (∀ x : ℝ, ¬ Function.IsFixedPt additiveBallCounterexampleMulMap x) := by
  have hmem_ge : ∀ x ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 10, -Real.log 16 ≤ x := by
    intro x hx
    simp only [closedMulBall, Metric.mem_closedMulBall_iff, mulMetricOfMetric,
      Metric.mulMetricOfMetric_apply, Real.dist_eq, zero_sub, abs_neg] at hx
    have hexp16 : Real.exp (Real.log 16) = 16 := Real.exp_log (by norm_num)
    have habs : |x| < Real.log 16 :=
      Real.exp_lt_exp.mp (by linarith : Real.exp |x| < Real.exp (Real.log 16))
    linarith [(abs_lt.mp habs).1]
  have hcenter : mulMetricOfMetric (0 : ℝ) (additiveBallCounterexampleMulMap 0) =
      (1 - 1 / 2) * 10 := by
    have h0ge : -Real.log (16 : ℝ) ≤ 0 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
    have hF0 : additiveBallCounterexampleMulMap 0 = -Real.log 5 := by
      rw [additiveBallCounterexampleMulMap_apply_ge h0ge]; ring
    simp only [mulMetricOfMetric, Metric.mulMetricOfMetric_apply, hF0, Real.dist_eq,
      sub_neg_eq_add, zero_add]
    rw [abs_of_pos (Real.log_pos (by norm_num)), Real.exp_log (by norm_num)]; norm_num
  refine ⟨Metric.isMultiplicativeMetric_mulMetricOfMetric,
    Metric.isMulComplete_mulMetricOfMetric,
    monotone_additiveBallCounterexampleMulMap,
    (additiveBallCounterexampleMulMap_lt_self 0).le, ?_, hcenter,
    fun _ _ hanti hconv n ↦ antitone_lower_bound_real_mulMetric hanti hconv n,
    exists_lower_bound_closedMulBall_real 0 10,
    fun x hfix ↦ (additiveBallCounterexampleMulMap_lt_self x).ne hfix⟩
  intro m hm ν hν ϖ hϖ
  refine (mthRoot_le_rpow_iff hm (Metric.isMultiplicativeMetric_mulMetricOfMetric.nonneg _ _)
    (Metric.isMultiplicativeMetric_mulMetricOfMetric.nonneg _ _)).mpr ?_
  simp only [Metric.mulMetricOfMetric_apply,
    additiveBallCounterexampleMulMap_apply_ge (hmem_ge ν hν),
    additiveBallCounterexampleMulMap_apply_ge (hmem_ge ϖ hϖ), ← Real.exp_mul,
    Real.dist_eq]
  have hsub : |(ν / 2 - Real.log 5) - (ϖ / 2 - Real.log 5)| = |ν - ϖ| * (1 / 2) := by
    rw [(by ring : (ν / 2 - Real.log 5) - (ϖ / 2 - Real.log 5) = (ν - ϖ) / 2),
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [hsub]

/-- Step self-map on $\mathbb{R}$ sending $(-\infty, 2]$ to $0$ and $(2, \infty)$ to $3$,
demonstrating that closed-ball contractiveness guarantees uniqueness only within the closed ball. -/
noncomputable def outsideBallFixedPtMap (x : ℝ) : ℝ := if x ≤ 2 then 0 else 3

/-- Definitional unfolding of `outsideBallFixedPtMap`. -/
lemma outsideBallFixedPtMap_def (x : ℝ) :
    outsideBallFixedPtMap x = if x ≤ 2 then 0 else 3 := by
  rfl

/-- Evaluation of `outsideBallFixedPtMap` for $x \le 2$. -/
lemma outsideBallFixedPtMap_apply_le {x : ℝ} (hx : x ≤ 2) :
    outsideBallFixedPtMap x = 0 := by rw [outsideBallFixedPtMap_def]; split_ifs; rfl

/-- Evaluation of `outsideBallFixedPtMap` for $2 < x$. -/
lemma outsideBallFixedPtMap_apply_gt {x : ℝ} (hx : 2 < x) :
    outsideBallFixedPtMap x = 3 := by
  rw [outsideBallFixedPtMap_def]; split_ifs with h
  · linarith
  · rfl

/-- `outsideBallFixedPtMap` is globally monotone on $\mathbb{R}$. -/
theorem monotone_outsideBallFixedPtMap : Monotone outsideBallFixedPtMap := by
  intro x y hxy
  rw [outsideBallFixedPtMap_def, outsideBallFixedPtMap_def]
  split_ifs with hx hy hy <;> linarith

/-- Counterexample on $(\mathbb{R}, \le)$ with $\nu_0 = 0$, $\gamma = 4$, and $\eta = 1/2$:
`outsideBallFixedPtMap` is monotone, satisfies BOTH the literal additive ball bound and the
multiplicative ball bound, and satisfies all closed-ball contractive inequalities for every
$m > 0$ (for both `mulGMetricOfMetric` and `mulMetricOfMetric`), with $0$ as the unique fixed point
inside each closed ball, yet admits a second fixed point $3 \ne 0$ in $\mathbb{R}$. -/
theorem counterexample_nonunique_global_fixedPt_outside_ball :
    Monotone outsideBallFixedPtMap ∧ outsideBallFixedPtMap 0 ≤ 0 ∧
      (∀ m > 0, ∀ ν ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 4,
        ∀ ϖ ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 4,
        ∀ ϑ ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 4,
        mthRoot m (mulGMetricOfMetric (outsideBallFixedPtMap ν)
          (outsideBallFixedPtMap ϖ) (outsideBallFixedPtMap ϑ)) ≤
            (mthRoot m (mulGMetricOfMetric ν ϖ ϑ)) ^ (1 / 2 : ℝ) ∧
        mthRoot m (mulGMetricOfMetric (outsideBallFixedPtMap ν)
          (outsideBallFixedPtMap ϖ) (outsideBallFixedPtMap ϑ)) ≤
            deltaImplicitBound mulGMetricOfMetric outsideBallFixedPtMap m (1 / 2) ν ϖ ϑ) ∧
      (∀ m > 0, ∀ ν ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 4,
        ∀ ϖ ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 4,
        mthRoot m (mulMetricOfMetric (outsideBallFixedPtMap ν) (outsideBallFixedPtMap ϖ)) ≤
          (mthRoot m (mulMetricOfMetric ν ϖ)) ^ (1 / 2 : ℝ)) ∧
      mulGMetricOfMetric (0 : ℝ) (outsideBallFixedPtMap 0) (outsideBallFixedPtMap 0) ≤
        (1 - 1 / 2) * 4 ∧
      mulGMetricOfMetric (0 : ℝ) (outsideBallFixedPtMap 0) (outsideBallFixedPtMap 0) ≤
        (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) ∧
      mulMetricOfMetric (0 : ℝ) (outsideBallFixedPtMap 0) ≤ (1 - 1 / 2) * 4 ∧
      mulMetricOfMetric (0 : ℝ) (outsideBallFixedPtMap 0) ≤ (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) ∧
      (0 : ℝ) ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 4 ∧
      (∀ ϖ ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 4,
        Function.IsFixedPt outsideBallFixedPtMap ϖ → ϖ = 0) ∧
      (∀ ϖ ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 4,
        Function.IsFixedPt outsideBallFixedPtMap ϖ → ϖ = 0) ∧
      Function.IsFixedPt outsideBallFixedPtMap 0 ∧
      Function.IsFixedPt outsideBallFixedPtMap 3 ∧ (0 : ℝ) ≠ 3 := by
  have hmul_le_two : ∀ x ∈ closedMulBall mulMetricOfMetric (0 : ℝ) 4, x ≤ 2 := by
    intro x hx
    simp only [closedMulBall, Metric.mem_closedMulBall_iff, mulMetricOfMetric,
      Metric.mulMetricOfMetric_apply, Real.dist_eq, zero_sub, abs_neg] at hx
    exact (le_abs_self x).trans (Real.exp_lt_exp.mp (hx.trans_lt four_lt_exp_two)).le
  have hg_le_two : ∀ x ∈ closedGBall mulGMetricOfMetric (0 : ℝ) 4, x ≤ 2 := by
    intro x hx
    simp only [GMetric.mem_closedMulGBall_iff, mulGMetricOfMetric,
      GMetric.mulGMetricOfMetric_pair_right, Real.dist_eq, zero_sub, abs_neg] at hx
    have habs : 2 * |x| < 2 := Real.exp_lt_exp.mp (hx.trans_lt four_lt_exp_two)
    linarith [le_abs_self x]
  have hF0 : outsideBallFixedPtMap 0 = 0 := outsideBallFixedPtMap_apply_le (by norm_num)
  have hF3 : outsideBallFixedPtMap 3 = 3 := outsideBallFixedPtMap_apply_gt (by norm_num)
  have hG0 :
      mulGMetricOfMetric (0 : ℝ) (outsideBallFixedPtMap 0) (outsideBallFixedPtMap 0) = 1 := by
    rw [hF0]; exact isMultiplicativeGMetric_mulGMetricOfMetric.self 0
  have hd0 : mulMetricOfMetric (0 : ℝ) (outsideBallFixedPtMap 0) = 1 := by
    rw [hF0]; exact Metric.isMultiplicativeMetric_mulMetricOfMetric.self 0
  have hrpow4 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  refine ⟨monotone_outsideBallFixedPtMap, by linarith [hF0], ?_, ?_,
    by rw [hG0]; norm_num, by rw [hG0]; exact hrpow4,
    by rw [hd0]; norm_num, by rw [hd0]; exact hrpow4,
    GMetric.center_mem_closedMulGBall isMultiplicativeGMetric_mulGMetricOfMetric (by norm_num),
    fun ϖ hϖ hfix ↦ by rw [← hfix.eq, outsideBallFixedPtMap_apply_le (hg_le_two ϖ hϖ)],
    fun ϖ hϖ hfix ↦ by rw [← hfix.eq, outsideBallFixedPtMap_apply_le (hmul_le_two ϖ hϖ)],
    hF0, hF3, by norm_num⟩
  · intro m hm ν hν ϖ hϖ ϑ hϑ
    have hpow : mulGMetricOfMetric (outsideBallFixedPtMap ν)
        (outsideBallFixedPtMap ϖ) (outsideBallFixedPtMap ϑ) ≤
          (mulGMetricOfMetric ν ϖ ϑ) ^ (1 / 2 : ℝ) := by
      rw [outsideBallFixedPtMap_apply_le (hg_le_two ν hν),
        outsideBallFixedPtMap_apply_le (hg_le_two ϖ hϖ),
        outsideBallFixedPtMap_apply_le (hg_le_two ϑ hϑ)]
      rw [show mulGMetricOfMetric (0 : ℝ) 0 0 = 1 from
        isMultiplicativeGMetric_mulGMetricOfMetric.self 0]
      exact Real.one_le_rpow (isMultiplicativeGMetric_mulGMetricOfMetric.one_le ν ϖ ϑ) (by norm_num)
    have hroot := (mthRoot_le_rpow_iff hm (isMultiplicativeGMetric_mulGMetricOfMetric.nonneg _ _ _)
      (isMultiplicativeGMetric_mulGMetricOfMetric.nonneg _ _ _)).mpr hpow
    exact ⟨hroot, hroot.trans (rpow_mthRoot_le_deltaImplicitBound
      isMultiplicativeGMetric_mulGMetricOfMetric outsideBallFixedPtMap m (by norm_num) ν ϖ ϑ)⟩
  · intro m hm ν hν ϖ hϖ
    refine (mthRoot_le_rpow_iff hm (Metric.isMultiplicativeMetric_mulMetricOfMetric.nonneg _ _)
      (Metric.isMultiplicativeMetric_mulMetricOfMetric.nonneg _ _)).mpr ?_
    rw [outsideBallFixedPtMap_apply_le (hmul_le_two ν hν),
      outsideBallFixedPtMap_apply_le (hmul_le_two ϖ hϖ),
      Metric.isMultiplicativeMetric_mulMetricOfMetric.self]
    exact Real.one_le_rpow (Metric.isMultiplicativeMetric_mulMetricOfMetric.one_le ν ϖ)
      (by norm_num)

end Counterexamples

end Papers.arxiv_2206_06345
