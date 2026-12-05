module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck and Carl Wagner,
   "A Further Look at the Bayes Blind Spot", arXiv:2206.02068 (v1),
   https://arxiv.org/abs/2206.02068. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2206_02068.JeffreyConditioning

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Topological Analysis of the Bayes Blind Spot (`arXiv:2206.02068v1`, Section 4)

This module formalizes Section 4 ("A topological analysis of $BS(p)$", lines 121–168) of
Mark Shattuck and Carl Wagner, *A Further Look at the Bayes Blind Spot* (`arXiv:2206.02068v1`).

Working on the $\ell^1$ probability simplex `l1ProbSimplex X` ($S \subset \ell^1(X)$):

1. For distinct states `x ≠ y`, the equal-ratio hyperplane `ratioEqSet p x y` is closed and nowhere
   dense in `l1ProbSimplex X`. On any countable `X`, `simplexBlindSpot p` and the joint blind spot
   `simplexBlindSpotFamily P` of any countable family `P` of strictly positive priors are dense
   $G_\delta$ (hence residual) subsets, and on nonempty `X` they are of second Baire category.
2. Finitely supported distributions are dense in `l1ProbSimplex X`. Using the unordered equal-ratio
   pair set `equalRatioPairSet p q : Set (Sym2 X)` (and its order bijection with
   `{nm : X × X | nm.1 < nm.2 ∧ ...}` on linearly ordered spaces such as `ℕ`), we prove that
   `multiRatioCollisionSet p ℓ` ($S_\ell$) is dense in `l1ProbSimplex X` for every `ℓ : ℕ` when `X`
   is infinite. The case `ℓ = 1` gives density of `(simplexBlindSpot p)ᶜ` and empty interior of
   `simplexBlindSpot p` and `simplexBlindSpotFamily P`, contrasting with finite `X` where
   `simplexBlindSpot p` is open and dense.
3. For every `1 ≤ r ≤ ∞`, we define the $\ell^r$ inclusion `simplexToLp r`, the induced metric
   `simplexLpMetric X r`, and the bounded metric `simplexBoundedLpMetric X r` given by
   $d(u, v) = \frac{\|u - v\|_{\ell^r}}{1 + \|u - v\|_{\ell^r}}$. A finite-subset Scheffé bound
   shows that all of these metrics induce the exact same topology on `l1ProbSimplex X` as $\ell^1$,
   transferring the Baire-category, density, and empty-interior theorems to all `1 ≤ r ≤ ∞`.
4. We establish bi-Lipschitz, uniform, and topological equivalence between
   `simplexBoundedLpMetric X r` and `simplexLpMetric X r` on `l1ProbSimplex X`, and prove that on
   any infinite `X` both metric spaces are complete if and only if `r = 1`.

## Main declarations

- **Equal-ratio hyperplanes and Baire category**: `ratioEqSet`,
  `ratioEqSet_def`, `mem_ratioEqSet_iff`,
  `ratioEqSet_symm`, `isClosed_ratioEqSet`,
  `dense_compl_ratioEqSet`, `interior_ratioEqSet_eq_empty`,
  `isNowhereDense_ratioEqSet`,
  `compl_simplexBlindSpot_eq_iUnion_ratioEqSet`,
  `isGδ_simplexBlindSpot`, `isGδ_simplexBlindSpotFamily`,
  `isMeagre_compl_simplexBlindSpot`,
  `isMeagre_compl_simplexBlindSpotFamily`,
  `mem_residual_simplexBlindSpot`,
  `mem_residual_simplexBlindSpotFamily`,
  `not_isMeagre_simplexBlindSpot`,
  `not_isMeagre_simplexBlindSpotFamily`,
  `dense_simplexBlindSpot`, `dense_simplexBlindSpotFamily`.
- **Collision sets $S_\ell$ and empty interior**:
  `dense_finitelySupported_l1ProbSimplex`,
  `equalRatioPairSet`, `equalRatioPairSet_def`,
  `mk_mem_equalRatioPairSet_iff`, `equalRatioPairSetEquivLt`,
  `equalRatioPairSetEquivLt_apply`,
  `equalRatioPairSetEquivLt_symm_apply`,
  `encard_equalRatioPairSet_eq_orderedPairs`,
  `encard_equalRatioPairSet_nat_eq`,
  `multiRatioCollisionSet`, `multiRatioCollisionSet_def`,
  `mem_multiRatioCollisionSet_iff`,
  `multiRatioCollisionSet_antitone`,
  `multiRatioCollisionSet_one_eq_compl`,
  `infinite_equalRatioPairSet_of_finite_support`,
  `dense_multiRatioCollisionSet`,
  `dense_compl_simplexBlindSpot`,
  `interior_simplexBlindSpot_eq_empty`,
  `dense_compl_simplexBlindSpotFamily`,
  `interior_simplexBlindSpotFamily_eq_empty`,
  `baire_dense_emptyInterior_simplexBlindSpot`,
  `baire_dense_emptyInterior_simplexBlindSpotFamily`.
- **Finite-state contrast and neither-open-nor-closed properties**:
  `isOpen_simplexBlindSpot_of_finite`,
  `dense_simplexBlindSpot_of_finite`,
  `interior_compl_simplexBlindSpot_eq_empty`,
  `not_isOpen_simplexBlindSpot`,
  `not_isClosed_simplexBlindSpot`,
  `interior_compl_simplexBlindSpotFamily_eq_empty`,
  `not_isOpen_simplexBlindSpotFamily`,
  `not_isClosed_simplexBlindSpotFamily`.
- **$\ell^r$-metrics (`1 ≤ r ≤ ∞`), bounded metric $d / (1 + d)$, Scheffé identity, and
  completeness**: `simplexToLp`, `simplexToLp_def`,
  `simplexToLp_apply`, `simplexToLp_injective`,
  `norm_simplexToLp_sub_le_dist`,
  `norm_simplexToLp_sub_le_two`, `continuous_simplexToLp`,
  `simplexLpMetric`, `dist_simplexLpMetric`,
  `simplexLpMetric_one`, `simplexBoundedLpMetric`,
  `dist_simplexBoundedLpMetric`,
  `dist_simplexBoundedLpMetric_le`,
  `one_third_mul_dist_simplexLpMetric_le`,
  `dist_simplexBoundedLpMetric_le_two_thirds`,
  `uniformSpace_simplexBoundedLpMetric_eq`,
  `topologicalSpace_simplexBoundedLpMetric_eq`,
  `topologicalSpace_simplexLpMetric_eq`,
  `topologicalSpace_simplexBoundedLpMetric_eq_subtype`,
  `baire_dense_emptyInterior_simplexBlindSpot_lpMetric`,
  `baire_dense_emptyInterior_simplexBlindSpotFamily_lpMetric`,
  `baire_dense_emptyInterior_simplexBlindSpot_boundedLpMetric`,
  `baire_dense_emptyInterior_simplexBlindSpotFamily_boundedLpMetric`,
  `completeSpace_simplexLpMetric_one`,
  `completeSpace_simplexBoundedLpMetric_one`,
  `not_completeSpace_simplexLpMetric`,
  `not_completeSpace_simplexBoundedLpMetric`,
  `completeSpace_simplexLpMetric_iff`,
  `completeSpace_simplexBoundedLpMetric_iff`.
- **Concrete benchmarks**: `isOpen_simplexBlindSpot_uniformFinTwoSimplex`,
  `dyadicNatSimplex`, `dyadicNatSimplex_def`,
  `dyadicNatSimplex_apply`, `dyadicNatSimplex_pos`,
  `baire_dense_emptyInterior_simplexBlindSpot_dyadicNatSimplex`,
  `not_completeSpace_simplexLpMetric_nat_two`,
  `not_completeSpace_simplexLpMetric_nat_top`.

## Source correspondence

- **Equal-ratio hyperplanes $S_{i,j}$ and Baire decomposition** (`main.tex`, lines 133–135):
  `ratioEqSet`, `isClosed_ratioEqSet`, `interior_ratioEqSet_eq_empty`,
  `isNowhereDense_ratioEqSet`, `compl_simplexBlindSpot_eq_iUnion_ratioEqSet`.
- **Theorem 4.1** (, `main.tex`, lines 129–149):
  `not_isMeagre_simplexBlindSpot`, `dense_simplexBlindSpot`,
  `interior_simplexBlindSpot_eq_empty`, `baire_dense_emptyInterior_simplexBlindSpot`.
- **Theorem 4.2** (, `main.tex`, lines 153–158):
  `not_isMeagre_simplexBlindSpotFamily`, `dense_simplexBlindSpotFamily`,
  `interior_simplexBlindSpotFamily_eq_empty`,
  `baire_dense_emptyInterior_simplexBlindSpotFamily`.
- **Section 4 Discussion, Paragraph 1** (`main.tex`, lines 161–162):
  `isOpen_simplexBlindSpot_of_finite`, `dense_simplexBlindSpot_of_finite`,
  `interior_compl_simplexBlindSpot_eq_empty`, `not_isOpen_simplexBlindSpot`,
  `not_isClosed_simplexBlindSpot`, `interior_compl_simplexBlindSpotFamily_eq_empty`,
  `not_isOpen_simplexBlindSpotFamily`, `not_isClosed_simplexBlindSpotFamily`.
- **Section 4 Discussion, Paragraph 2** (`main.tex`, line 163):
  `simplexToLp`, `simplexLpMetric`, `simplexBoundedLpMetric`,
  `topologicalSpace_simplexLpMetric_eq`, `topologicalSpace_simplexBoundedLpMetric_eq_subtype`,
  `baire_dense_emptyInterior_simplexBlindSpot_lpMetric`,
  `baire_dense_emptyInterior_simplexBlindSpotFamily_lpMetric`,
  `baire_dense_emptyInterior_simplexBlindSpot_boundedLpMetric`,
  `baire_dense_emptyInterior_simplexBlindSpotFamily_boundedLpMetric`,
  `uniformSpace_simplexBoundedLpMetric_eq`, `completeSpace_simplexLpMetric_iff`,
  `completeSpace_simplexBoundedLpMetric_iff`.
- **Section 4 Discussion, Paragraph 3** (`main.tex`, line 165):
  `equalRatioPairSet`, `encard_equalRatioPairSet_nat_eq`, `multiRatioCollisionSet`,
  `multiRatioCollisionSet_one_eq_compl`, `dense_multiRatioCollisionSet`.

## Formalization Notes

Two auxiliary metric-space remarks in the second paragraph of the Section 4 Discussion (`main.tex`,
line 163) exhibit statement discrepancies when restricted from the ambient sequence spaces
$\ell^r(X)$ to the probability simplex $S = \mathrm{l1ProbSimplex}(X)$ on an infinite set $X$
(while the paragraph's main topological transfer claim for Theorems 4.1 and 4.2 remains true):

1. **Topological equivalence of $d(u, v) = \frac{|u - v|}{1 + |u - v|}$**: Line 163 states that
   because $d$ is bounded on $S$, its induced topology is not equivalent to that of any
   $\ell^p$-norm. Metric boundedness is not a topological invariant, and on $S$ one already has
   $\|u - v\|_{\ell^r} \le \|u - v\|_{\ell^1} \le 2$; hence
   $\frac{1}{3} \|u - v\|_{\ell^r} \le d(u, v) \le \|u - v\|_{\ell^r}$, so $d$ is bi-Lipschitz
   equivalent to the $\ell^r$-metric on $S$ and induces the same uniformity and topology
   (`uniformSpace_simplexBoundedLpMetric_eq`, `topologicalSpace_simplexBoundedLpMetric_eq`).
   Moreover, by Scheffé's lemma on nonnegative unit-sum sequences, all $\ell^r$-metrics
   ($1 \le r \le \infty$) induce the exact same topology on $S$ as $\ell^1$
   (`topologicalSpace_simplexLpMetric_eq`), rather than strictly refining one another on $S$.
2. **Metric completeness for $1 < r \le \infty$**: Line 163 describes the $\ell^r$-metric and
   $d = \frac{|\cdot|}{1 + |\cdot|}$ as complete metrics on $S$ for every $r \ge 1$. Although
   $\ell^r(X)$ is complete for $1 \le r \le \infty$, $S$ is not closed in $\ell^r(X)$ when $X$ is
   infinite and $1 < r \le \infty$: uniform distributions $s_n$ on $n + 1$ states satisfy
   $\|s_n\|_{\ell^r} \to 0$, yielding a Cauchy sequence in $(S, d_{\ell^r})$ and in
   $(S, \frac{d_{\ell^r}}{1 + d_{\ell^r}})$ with no limit in $S$. Both metric spaces are complete
   on infinite $X$ if and only if $r = 1$ (`completeSpace_simplexLpMetric_iff`,
   `completeSpace_simplexBoundedLpMetric_iff`). Since their common topology on $S$ agrees with the
   complete $\ell^1$ metric ($r = 1$), $S$ is completely metrizable and hence Baire, so Theorems
   4.1 and 4.2 hold for all $1 \le r \le \infty$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2206_02068

open ProbabilityTheory

private lemma dist_val_eq {X : Type*} (u v : l1ProbSimplex X) :
    dist u v = ‖(u : lp (fun _ : X ↦ ℝ) 1) - (v : lp (fun _ : X ↦ ℝ) 1)‖ :=
  (Subtype.dist_eq u v).trans (dist_eq_norm _ _)

private lemma abs_sub_add_two_mul_min (a b : ℝ) : |a - b| + 2 * min a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma sub_abs_sub_le_min (a b : ℝ) : b - |a - b| ≤ min a b := by
  linarith [abs_sub_add_two_mul_min a b, min_le_left a b]

private lemma dist_le_two_mul_tail_add_finset_sum {X : Type*} (u v : l1ProbSimplex X)
    (F : Finset X) :
    dist v u ≤
      2 * (1 - ∑ x ∈ F, (u : lp (fun _ : X ↦ ℝ) 1) x) +
        2 * ∑ x ∈ F, |(v : lp (fun _ : X ↦ ℝ) 1) x - (u : lp (fun _ : X ↦ ℝ) 1) x| := by
  let m : X → ℝ := fun x ↦
    min ((v : lp (fun _ : X ↦ ℝ) 1) x) ((u : lp (fun _ : X ↦ ℝ) 1) x)
  have hm_nn : ∀ x, 0 ≤ m x := fun x ↦
    le_min (l1ProbSimplex.apply_nonneg v x) (l1ProbSimplex.apply_nonneg u x)
  have hm_sum : Summable m :=
    (l1ProbSimplex.summable u).of_nonneg_of_le hm_nn fun x ↦ min_le_right _ _
  have hident : dist v u + 2 * ∑' x, m x = 2 := by
    rw [l1ProbSimplex.dist_eq_tsum, ← tsum_mul_left,
      ← Summable.tsum_add (l1ProbSimplex.summable_abs_sub v u) (hm_sum.mul_left 2)]
    have hcongr : (fun x ↦ |(v : lp (fun _ : X ↦ ℝ) 1) x - (u : lp (fun _ : X ↦ ℝ) 1) x| +
        2 * m x) = fun x ↦ (v : lp (fun _ : X ↦ ℝ) 1) x + (u : lp (fun _ : X ↦ ℝ) 1) x :=
      funext fun x ↦ abs_sub_add_two_mul_min _ _
    rw [hcongr, Summable.tsum_add (l1ProbSimplex.summable v) (l1ProbSimplex.summable u),
      l1ProbSimplex.tsum_eq_one, l1ProbSimplex.tsum_eq_one]
    norm_num
  have hF_le : (∑ x ∈ F, (u : lp (fun _ : X ↦ ℝ) 1) x) -
      (∑ x ∈ F, |(v : lp (fun _ : X ↦ ℝ) 1) x - (u : lp (fun _ : X ↦ ℝ) 1) x|) ≤ ∑' x, m x := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun x _ ↦ sub_abs_sub_le_min _ _).trans
      (hm_sum.sum_le_tsum F fun x _ ↦ hm_nn x)
  linarith

/-! ### 1. Pairwise Equal-Ratio Hyperplanes and Baire Category on Countable Spaces -/

section RatioEqHyperplanes

/-- For a prior `p : l1ProbSimplex X` and states `x y : X`, `ratioEqSet p x y` is the subset of
distributions `q : l1ProbSimplex X` satisfying `q x / p x = q y / p y`. -/
def ratioEqSet {X : Type*} (p : l1ProbSimplex X) (x y : X) : Set (l1ProbSimplex X) :=
  {q : l1ProbSimplex X | (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
    (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y}

/-- Unfolding equation for `ratioEqSet`. -/
theorem ratioEqSet_def {X : Type*} (p : l1ProbSimplex X) (x y : X) :
    ratioEqSet p x y =
      {q : l1ProbSimplex X | (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
        (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y} :=
  rfl

@[simp, grind =]
theorem mem_ratioEqSet_iff {X : Type*} {p : l1ProbSimplex X} {x y : X} {q : l1ProbSimplex X} :
    q ∈ ratioEqSet p x y ↔
      (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
        (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y :=
  Iff.rfl

/-- Symmetry of `ratioEqSet p x y` in `x` and `y`. -/
theorem ratioEqSet_symm {X : Type*} (p : l1ProbSimplex X) (x y : X) :
    ratioEqSet p x y = ratioEqSet p y x := by
  ext q; simp [eq_comm]

/-- For every `p : l1ProbSimplex X` and `x y : X`, `ratioEqSet p x y` is closed in
`l1ProbSimplex X`. -/
theorem isClosed_ratioEqSet {X : Type*} (p : l1ProbSimplex X) (x y : X) :
    IsClosed (ratioEqSet p x y) :=
  isClosed_eq ((l1ProbSimplex.continuous_apply x).div_const _)
    ((l1ProbSimplex.continuous_apply y).div_const _)

/-- For distinct coordinates `x ≠ y` with `0 < p x` and `0 < p y`, the complement
`(ratioEqSet p x y)ᶜ` is dense in `l1ProbSimplex X`. -/
theorem dense_compl_ratioEqSet {X : Type*} {p : l1ProbSimplex X} {x y : X} (hxy : x ≠ y)
    (hpx : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) (hpy : 0 < (p : lp (fun _ : X ↦ ℝ) 1) y) :
    Dense (ratioEqSet p x y)ᶜ := by
  rw [Metric.dense_iff]
  intro q ε hε
  by_cases hq : q ∈ ratioEqSet p x y
  · let t : ℝ := min (1 / 2) (ε / 3)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by norm_num))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_eps : t ≤ ε / 3 := min_le_right _ _
    let d : l1ProbSimplex X := l1ProbSimplex.dirac x
    let f : X → ℝ := fun z ↦
      (1 - t) * (q : lp (fun _ : X ↦ ℝ) 1) z + t * (d : lp (fun _ : X ↦ ℝ) 1) z
    have hf_nn : ∀ z, 0 ≤ f z := fun z ↦
      add_nonneg (mul_nonneg (by linarith) (l1ProbSimplex.apply_nonneg q z))
        (mul_nonneg ht_pos.le (l1ProbSimplex.apply_nonneg d z))
    have hf_sum : HasSum f 1 := by
      simpa [f] using ((l1ProbSimplex.hasSum q).mul_left (1 - t)).add
        ((l1ProbSimplex.hasSum d).mul_left t)
    let v : l1ProbSimplex X := l1ProbSimplex.mkOfHasSum f hf_nn hf_sum
    refine ⟨v, Metric.mem_ball.mpr ?_, ?_⟩
    · have hdist_dq : dist d q ≤ 2 := by
        calc
          dist d q = ‖(d : lp (fun _ : X ↦ ℝ) 1) - (q : lp (fun _ : X ↦ ℝ) 1)‖ := dist_val_eq d q
          _ ≤ ‖(d : lp (fun _ : X ↦ ℝ) 1)‖ + ‖(q : lp (fun _ : X ↦ ℝ) 1)‖ := norm_sub_le _ _
          _ = 2 := by rw [l1ProbSimplex.norm_val, l1ProbSimplex.norm_val]; norm_num
      have hdist_vq : dist v q = t * dist d q := by
        rw [l1ProbSimplex.dist_eq_tsum, l1ProbSimplex.dist_eq_tsum, ← tsum_mul_left]
        refine tsum_congr fun z ↦ ?_
        simp only [v, l1ProbSimplex.mkOfHasSum_apply, f]
        have hsub : (1 - t) * (q : lp (fun _ : X ↦ ℝ) 1) z +
            t * (d : lp (fun _ : X ↦ ℝ) 1) z - (q : lp (fun _ : X ↦ ℝ) 1) z =
            t * ((d : lp (fun _ : X ↦ ℝ) 1) z - (q : lp (fun _ : X ↦ ℝ) 1) z) := by ring
        rw [hsub, abs_mul, abs_of_pos ht_pos]
      calc
        dist v q = t * dist d q := hdist_vq
        _ ≤ (ε / 3) * 2 := mul_le_mul ht_le_eps hdist_dq dist_nonneg (by linarith)
        _ < ε := by linarith
    · rw [Set.mem_compl_iff, mem_ratioEqSet_iff]
      rw [mem_ratioEqSet_iff] at hq
      have hdx : (d : lp (fun _ : X ↦ ℝ) 1) x = 1 := l1ProbSimplex.dirac_apply_self x
      have hdy : (d : lp (fun _ : X ↦ ℝ) 1) y = 0 := l1ProbSimplex.dirac_apply_of_ne hxy.symm
      simp only [v, l1ProbSimplex.mkOfHasSum_apply, f, hdx, hdy, mul_one, mul_zero, add_zero]
      intro hEq
      have hEq' : (1 - t) * ((q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x) +
          t / (p : lp (fun _ : X ↦ ℝ) 1) x =
          (1 - t) * ((q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y) := by
        have hpx0 : (p : lp (fun _ : X ↦ ℝ) 1) x ≠ 0 := hpx.ne'
        have hpy0 : (p : lp (fun _ : X ↦ ℝ) 1) y ≠ 0 := hpy.ne'
        calc
          (1 - t) * ((q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x) +
              t / (p : lp (fun _ : X ↦ ℝ) 1) x =
              ((1 - t) * (q : lp (fun _ : X ↦ ℝ) 1) x + t) / (p : lp (fun _ : X ↦ ℝ) 1) x := by
            field_simp [hpx0]
          _ = (1 - t) * (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y := hEq
          _ = (1 - t) * ((q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y) := by
            field_simp [hpy0]
      rw [hq] at hEq'
      linarith [div_pos ht_pos hpx]
  · exact ⟨q, Metric.mem_ball_self hε, hq⟩

/-- For distinct coordinates `x ≠ y` with `0 < p x` and `0 < p y`, the hyperplane
`ratioEqSet p x y` has empty interior in `l1ProbSimplex X`. -/
theorem interior_ratioEqSet_eq_empty {X : Type*} {p : l1ProbSimplex X} {x y : X} (hxy : x ≠ y)
    (hpx : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) (hpy : 0 < (p : lp (fun _ : X ↦ ℝ) 1) y) :
    interior (ratioEqSet p x y) = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr (dense_compl_ratioEqSet hxy hpx hpy)

/-- For distinct coordinates `x ≠ y` with `0 < p x` and `0 < p y`, the hyperplane
`ratioEqSet p x y` is nowhere dense in `l1ProbSimplex X`. -/
theorem isNowhereDense_ratioEqSet {X : Type*} {p : l1ProbSimplex X} {x y : X} (hxy : x ≠ y)
    (hpx : 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) (hpy : 0 < (p : lp (fun _ : X ↦ ℝ) 1) y) :
    IsNowhereDense (ratioEqSet p x y) :=
  (isClosed_ratioEqSet p x y).isNowhereDense_iff.mpr (interior_ratioEqSet_eq_empty hxy hpx hpy)

/-- On a countable type `X`, for a strictly positive prior `p`, the complement of
`simplexBlindSpot p` is the union of `ratioEqSet p x y` over all distinct pairs `x ≠ y`. -/
theorem compl_simplexBlindSpot_eq_iUnion_ratioEqSet {X : Type*} [Countable X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    (simplexBlindSpot p)ᶜ = ⋃ x : X, ⋃ y : {y : X // x ≠ y}, ratioEqSet p x y.1 := by
  ext q
  simp only [Set.mem_compl_iff, mem_simplexBlindSpot_iff_injective hp, Function.Injective,
    Set.mem_iUnion, mem_ratioEqSet_iff, Subtype.exists]
  push Not
  exact ⟨fun ⟨x, y, hEq, hne⟩ ↦ ⟨x, y, hne, hEq⟩, fun ⟨x, y, hne, hEq⟩ ↦ ⟨x, y, hEq, hne⟩⟩

end RatioEqHyperplanes

section CountableBaireAndDensity

/-- On any countable type `X`, for a strictly positive prior `p`, `simplexBlindSpot p` is a
$G_\delta$ subset of `l1ProbSimplex X`. -/
theorem isGδ_simplexBlindSpot {X : Type*} [Countable X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    IsGδ (simplexBlindSpot p) := by
  have hEq : simplexBlindSpot p = ⋂ x : X, ⋂ y : {y : X // x ≠ y}, (ratioEqSet p x y.1)ᶜ := by
    rw [← compl_compl (simplexBlindSpot p), compl_simplexBlindSpot_eq_iUnion_ratioEqSet hp]
    simp [Set.compl_iUnion]
  rw [hEq]
  exact IsGδ.iInter fun x ↦
    IsGδ.iInter_of_isOpen fun y ↦ (isClosed_ratioEqSet p x y.1).isOpen_compl

/-- On any countable type `X`, for a countable family `P` of strictly positive priors,
`simplexBlindSpotFamily P` is a $G_\delta$ subset of `l1ProbSimplex X`. -/
theorem isGδ_simplexBlindSpotFamily {X : Type*} [Countable X] {P : Set (l1ProbSimplex X)}
    (hPct : P.Countable) (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    IsGδ (simplexBlindSpotFamily P) := by
  rw [simplexBlindSpotFamily_def]
  exact IsGδ.biInter hPct fun p hpP ↦ isGδ_simplexBlindSpot (hpos p hpP)

/-- On any countable type `X`, for a strictly positive prior `p`, `(simplexBlindSpot p)ᶜ` is
meagre (of first Baire category) in `l1ProbSimplex X`. -/
theorem isMeagre_compl_simplexBlindSpot {X : Type*} [Countable X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    IsMeagre (simplexBlindSpot p)ᶜ := by
  rw [compl_simplexBlindSpot_eq_iUnion_ratioEqSet hp]
  exact isMeagre_iUnion fun x ↦ isMeagre_iUnion fun y ↦
    (isNowhereDense_ratioEqSet y.2 (hp x) (hp y.1)).isMeagre

/-- On any countable type `X`, for a countable family `P` of strictly positive priors,
`(simplexBlindSpotFamily P)ᶜ` is meagre in `l1ProbSimplex X`. -/
theorem isMeagre_compl_simplexBlindSpotFamily {X : Type*} [Countable X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    IsMeagre (simplexBlindSpotFamily P)ᶜ := by
  rw [simplexBlindSpotFamily_def, Set.compl_iInter₂]
  exact isMeagre_biUnion hPct fun p hpP ↦ isMeagre_compl_simplexBlindSpot (hpos p hpP)

/-- On any countable type `X`, for a strictly positive prior `p`, `simplexBlindSpot p` is residual
(comeagre) in `l1ProbSimplex X`. -/
theorem mem_residual_simplexBlindSpot {X : Type*} [Countable X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    simplexBlindSpot p ∈ residual (l1ProbSimplex X) := by
  have h := isMeagre_compl_simplexBlindSpot hp
  rwa [IsMeagre, compl_compl] at h

/-- On any countable type `X`, for a countable family `P` of strictly positive priors,
`simplexBlindSpotFamily P` is residual (comeagre) in `l1ProbSimplex X`. -/
theorem mem_residual_simplexBlindSpotFamily {X : Type*} [Countable X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    simplexBlindSpotFamily P ∈ residual (l1ProbSimplex X) := by
  have h := isMeagre_compl_simplexBlindSpotFamily hPct hpos
  rwa [IsMeagre, compl_compl] at h

/-- On any countable type `X`, for a strictly positive prior `p`, `simplexBlindSpot p` is of second
Baire category (`¬ IsMeagre`) in `l1ProbSimplex X`. -/
theorem not_isMeagre_simplexBlindSpot {X : Type*} [Countable X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsMeagre (simplexBlindSpot p) := by
  have : Nonempty (l1ProbSimplex X) := ⟨p⟩
  exact not_isMeagre_of_mem_residual (mem_residual_simplexBlindSpot hp)

/-- On any nonempty countable type `X`, for a countable family `P` of strictly positive priors,
`simplexBlindSpotFamily P` is of second Baire category (`¬ IsMeagre`) in `l1ProbSimplex X`. -/
theorem not_isMeagre_simplexBlindSpotFamily {X : Type*} [Countable X] [Nonempty X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsMeagre (simplexBlindSpotFamily P) :=
  not_isMeagre_of_mem_residual (mem_residual_simplexBlindSpotFamily hPct hpos)

/-- On any countable type `X`, for a strictly positive prior `p`, `simplexBlindSpot p` is dense in
`l1ProbSimplex X`. -/
theorem dense_simplexBlindSpot {X : Type*} [Countable X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Dense (simplexBlindSpot p) :=
  dense_of_mem_residual (mem_residual_simplexBlindSpot hp)

/-- On any countable type `X`, for a countable family `P` of strictly positive priors,
`simplexBlindSpotFamily P` is dense in `l1ProbSimplex X`. -/
theorem dense_simplexBlindSpotFamily {X : Type*} [Countable X] {P : Set (l1ProbSimplex X)}
    (hPct : P.Countable) (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Dense (simplexBlindSpotFamily P) :=
  dense_of_mem_residual (mem_residual_simplexBlindSpotFamily hPct hpos)

end CountableBaireAndDensity

/-! ### 2. Finitely Supported Distributions, $S_\ell$ Collision Sets, and Empty Interior -/

section CollisionSetsAndEmptyInterior

/-- Finitely supported probability distributions are dense in `l1ProbSimplex X` for every `X`. -/
theorem dense_finitelySupported_l1ProbSimplex {X : Type*} :
    Dense {q : l1ProbSimplex X |
      (Function.support fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x).Finite} := by
  classical
  rw [Metric.dense_iff]
  intro q ε hε
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsum := l1ProbSimplex.tsum_eq_one q
    simp at hsum
  obtain ⟨x₀⟩ := hne
  have hlim : Tendsto (fun F : Finset X ↦ ∑ x ∈ F, (q : lp (fun _ : X ↦ ℝ) 1) x)
      atTop (𝓝 1) := l1ProbSimplex.hasSum q
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hlim (ε / 5) (by linarith)
  specialize hF F le_rfl
  rw [Real.dist_eq] at hF
  let sF : ℝ := ∑ x ∈ F, (q : lp (fun _ : X ↦ ℝ) 1) x
  have hsF_le : sF ≤ 1 :=
    ((l1ProbSimplex.summable q).sum_le_tsum F fun x _ ↦ l1ProbSimplex.apply_nonneg q x).trans_eq
      (l1ProbSimplex.tsum_eq_one q)
  have hsF_tail : 1 - sF < ε / 5 :=
    (le_abs_self _).trans_lt (by rwa [abs_sub_comm] at hF)
  let f : X → ℝ := fun z ↦
    (if z ∈ F then (q : lp (fun _ : X ↦ ℝ) 1) z else 0) + (if z = x₀ then 1 - sF else 0)
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ by
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact l1ProbSimplex.apply_nonneg q z
      · exact le_rfl
    · split_ifs
      · linarith
      · exact le_rfl
  have hf_sum : HasSum f 1 := by
    have h1 : HasSum (fun z ↦ if z ∈ F then (q : lp (fun _ : X ↦ ℝ) 1) z else 0) sF := by
      rw [show sF = ∑ z ∈ F, if z ∈ F then (q : lp (fun _ : X ↦ ℝ) 1) z else 0 from
        (Finset.sum_congr rfl fun z hz ↦ ite_eq_left hz).symm]
      exact hasSum_sum_of_ne_finset_zero fun z hz ↦ ite_eq_right hz
    have h2 : HasSum (fun z ↦ if z = x₀ then 1 - sF else 0) (1 - sF) :=
      hasSum_ite_eq x₀ (1 - sF)
    simpa [f] using h1.add h2
  let v : l1ProbSimplex X := l1ProbSimplex.mkOfHasSum f hf_nn hf_sum
  refine ⟨v, Metric.mem_ball.mpr ?_, ?_⟩
  · have hsum_diff : ∑ z ∈ F,
        |(v : lp (fun _ : X ↦ ℝ) 1) z - (q : lp (fun _ : X ↦ ℝ) 1) z| ≤ 1 - sF := by
      have hcongr : ∑ z ∈ F, |(v : lp (fun _ : X ↦ ℝ) 1) z - (q : lp (fun _ : X ↦ ℝ) 1) z| =
          ∑ z ∈ F, (if z = x₀ then 1 - sF else 0) := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        simp only [v, l1ProbSimplex.mkOfHasSum_apply, f, ite_eq_left hz, add_sub_cancel_left]
        split_ifs
        · exact abs_of_nonneg (by linarith)
        · exact abs_zero
      rw [hcongr, Finset.sum_ite_eq']
      split_ifs <;> linarith
    linarith [dist_le_two_mul_tail_add_finset_sum q v F]
  · refine (Finset.finite_toSet (insert x₀ F)).subset fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    by_contra hnot
    rw [Finset.mem_coe, Finset.mem_insert, not_or] at hnot
    exact hz (by simp [v, f, hnot.1, hnot.2])

/-- For distributions `p, q : l1ProbSimplex X`, `equalRatioPairSet p q` is the set of unordered
non-diagonal pairs `s(x, y) : Sym2 X` (`x ≠ y`) satisfying `q x / p x = q y / p y`. -/
def equalRatioPairSet {X : Type*} (p q : l1ProbSimplex X) : Set (Sym2 X) :=
  {z : Sym2 X | ¬ z.IsDiag ∧
    Sym2.lift ⟨fun x y ↦
      (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
        (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y,
      fun _ _ ↦ propext eq_comm⟩ z}

/-- Unfolding equation for `equalRatioPairSet`. -/
theorem equalRatioPairSet_def {X : Type*} (p q : l1ProbSimplex X) :
    equalRatioPairSet p q =
      {z : Sym2 X | ¬ z.IsDiag ∧
        Sym2.lift ⟨fun x y ↦
          (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
            (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y,
          fun _ _ ↦ propext eq_comm⟩ z} :=
  rfl

@[simp, grind =]
theorem mk_mem_equalRatioPairSet_iff {X : Type*} {p q : l1ProbSimplex X} {x y : X} :
    s(x, y) ∈ equalRatioPairSet p q ↔
      x ≠ y ∧
        (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
          (q : lp (fun _ : X ↦ ℝ) 1) y / (p : lp (fun _ : X ↦ ℝ) 1) y := by
  simp [equalRatioPairSet]

/-- On any linearly ordered state space `X`, canonical equivalence between strictly ordered pairs
`(x, y)` with `x < y` and `q x / p x = q y / p y` and unordered pairs in `equalRatioPairSet p q`. -/
def equalRatioPairSetEquivLt {X : Type*} [LinearOrder X] (p q : l1ProbSimplex X) :
    {nm : X × X // nm.1 < nm.2 ∧
      (q : lp (fun _ : X ↦ ℝ) 1) nm.1 / (p : lp (fun _ : X ↦ ℝ) 1) nm.1 =
        (q : lp (fun _ : X ↦ ℝ) 1) nm.2 / (p : lp (fun _ : X ↦ ℝ) 1) nm.2} ≃
      equalRatioPairSet p q where
  toFun nm := ⟨s(nm.1.1, nm.1.2), mk_mem_equalRatioPairSet_iff.mpr ⟨nm.2.1.ne, nm.2.2⟩⟩
  invFun z :=
    ⟨Sym2.lift ⟨fun x y ↦ (min x y, max x y),
        fun x y ↦ Prod.ext (min_comm x y) (max_comm x y)⟩ z.1, by
      rcases z with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ x y =>
        rw [mk_mem_equalRatioPairSet_iff] at hz
        rcases lt_or_gt_of_ne hz.1 with hlt | hgt
        · simp [min_eq_left hlt.le, max_eq_right hlt.le, hlt, hz.2]
        · simp [min_eq_right hgt.le, max_eq_left hgt.le, hgt, hz.2.symm]⟩
  left_inv nm := by
    rcases nm with ⟨⟨x, y⟩, hlt, _⟩
    ext <;> simp [min_eq_left hlt.le, max_eq_right hlt.le]
  right_inv z := by
    rcases z with ⟨z, hz⟩
    ext
    induction z using Sym2.ind with
    | _ x y =>
      rw [mk_mem_equalRatioPairSet_iff] at hz
      rcases lt_or_gt_of_ne hz.1 with hlt | hgt
      · simp [min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [min_eq_right hgt.le, max_eq_left hgt.le, Sym2.eq_swap]

@[simp]
theorem equalRatioPairSetEquivLt_apply {X : Type*} [LinearOrder X] (p q : l1ProbSimplex X)
    (nm : {nm : X × X // nm.1 < nm.2 ∧
      (q : lp (fun _ : X ↦ ℝ) 1) nm.1 / (p : lp (fun _ : X ↦ ℝ) 1) nm.1 =
        (q : lp (fun _ : X ↦ ℝ) 1) nm.2 / (p : lp (fun _ : X ↦ ℝ) 1) nm.2}) :
    (equalRatioPairSetEquivLt p q nm).1 = s(nm.1.1, nm.1.2) :=
  rfl

@[simp]
theorem equalRatioPairSetEquivLt_symm_apply {X : Type*} [LinearOrder X] (p q : l1ProbSimplex X)
    (x y : X) (h : s(x, y) ∈ equalRatioPairSet p q) :
    ((equalRatioPairSetEquivLt p q).symm ⟨s(x, y), h⟩).1 = (min x y, max x y) :=
  rfl

/-- On any linearly ordered state space `X`, the extended cardinality of `equalRatioPairSet p q`
equals the extended cardinality of `{nm : X × X | nm.1 < nm.2 ∧ q nm.1 / p nm.1 = q nm.2 / p nm.2}`.
-/
theorem encard_equalRatioPairSet_eq_orderedPairs {X : Type*} [LinearOrder X]
    (p q : l1ProbSimplex X) :
    (equalRatioPairSet p q).encard =
      {nm : X × X | nm.1 < nm.2 ∧
        (q : lp (fun _ : X ↦ ℝ) 1) nm.1 / (p : lp (fun _ : X ↦ ℝ) 1) nm.1 =
          (q : lp (fun _ : X ↦ ℝ) 1) nm.2 / (p : lp (fun _ : X ↦ ℝ) 1) nm.2}.encard :=
  (ENat.card_congr (equalRatioPairSetEquivLt p q)).symm

/-- On `ℕ`, the extended cardinality of `equalRatioPairSet p q` coincides with the number of pairs
`(n, m) : ℕ × ℕ` with `n < m` and `q n / p n = q m / p m`. -/
theorem encard_equalRatioPairSet_nat_eq (p q : l1ProbSimplex ℕ) :
    (equalRatioPairSet p q).encard =
      {nm : ℕ × ℕ | nm.1 < nm.2 ∧
        (q : lp (fun _ : ℕ ↦ ℝ) 1) nm.1 / (p : lp (fun _ : ℕ ↦ ℝ) 1) nm.1 =
          (q : lp (fun _ : ℕ ↦ ℝ) 1) nm.2 / (p : lp (fun _ : ℕ ↦ ℝ) 1) nm.2}.encard :=
  encard_equalRatioPairSet_eq_orderedPairs p q

/-- The multi-collision set `multiRatioCollisionSet p ℓ` ($S_\ell$): the set of distributions
`q : l1ProbSimplex X` admitting at least `ℓ` distinct unordered pairs of states with equal
probability ratios relative to `p`. -/
def multiRatioCollisionSet {X : Type*} (p : l1ProbSimplex X) (ℓ : ℕ) : Set (l1ProbSimplex X) :=
  {q : l1ProbSimplex X | (ℓ : ℕ∞) ≤ (equalRatioPairSet p q).encard}

/-- Unfolding equation for `multiRatioCollisionSet`. -/
theorem multiRatioCollisionSet_def {X : Type*} (p : l1ProbSimplex X) (ℓ : ℕ) :
    multiRatioCollisionSet p ℓ =
      {q : l1ProbSimplex X | (ℓ : ℕ∞) ≤ (equalRatioPairSet p q).encard} :=
  rfl

@[simp, grind =]
theorem mem_multiRatioCollisionSet_iff {X : Type*} {p : l1ProbSimplex X} {ℓ : ℕ}
    {q : l1ProbSimplex X} :
    q ∈ multiRatioCollisionSet p ℓ ↔ (ℓ : ℕ∞) ≤ (equalRatioPairSet p q).encard :=
  Iff.rfl

/-- The family `multiRatioCollisionSet p` is antitone in the collision threshold `ℓ`. -/
theorem multiRatioCollisionSet_antitone {X : Type*} (p : l1ProbSimplex X) :
    Antitone (multiRatioCollisionSet p) :=
  fun _ _ h _ hq ↦ mem_multiRatioCollisionSet_iff.mpr
    ((Nat.cast_le.mpr h).trans (mem_multiRatioCollisionSet_iff.mp hq))

/-- On a countable type `X`, for any strictly positive prior `p`, the `ℓ = 1` collision set
`multiRatioCollisionSet p 1` equals `(simplexBlindSpot p)ᶜ`. -/
theorem multiRatioCollisionSet_one_eq_compl {X : Type*} [Countable X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    multiRatioCollisionSet p 1 = (simplexBlindSpot p)ᶜ := by
  ext q
  rw [mem_multiRatioCollisionSet_iff, Nat.cast_one, Set.one_le_encard_iff_nonempty,
    Set.Nonempty, Sym2.exists, Set.mem_compl_iff, mem_simplexBlindSpot_iff_injective hp,
    Function.Injective]
  simp only [mk_mem_equalRatioPairSet_iff]
  push Not
  exact ⟨fun ⟨x, y, hne, hEq⟩ ↦ ⟨x, y, hEq, hne⟩, fun ⟨x, y, hEq, hne⟩ ↦ ⟨x, y, hne, hEq⟩⟩

/-- On an infinite state space `X`, every finitely supported distribution `q : l1ProbSimplex X`
produces infinitely many equal-ratio pairs in `equalRatioPairSet p q` (all zero-mass coordinates
outside `support q` share ratio `0`). -/
theorem infinite_equalRatioPairSet_of_finite_support {X : Type*} [Infinite X]
    (p : l1ProbSimplex X) {q : l1ProbSimplex X}
    (hq : (Function.support fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x).Finite) :
    (equalRatioPairSet p q).Infinite := by
  let supp : Set X := Function.support fun x ↦ (q : lp (fun _ : X ↦ ℝ) 1) x
  have hcompl_inf : suppᶜ.Infinite := Set.compl_eq_univ_sdiff supp ▸ Set.infinite_univ.sdiff hq
  obtain ⟨x₀, hx₀⟩ := hcompl_inf.nonempty
  have hrest_inf : (suppᶜ \ {x₀}).Infinite := hcompl_inf.sdiff (Set.finite_singleton x₀)
  have : Infinite (suppᶜ \ {x₀} : Set X) := hrest_inf.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun y : (suppᶜ \ {x₀} : Set X) ↦ s(x₀, y.1))
    (fun y₁ y₂ hEq ↦ Subtype.ext (Sym2.congr_right.mp hEq)) fun y ↦ ?_
  rw [mk_mem_equalRatioPairSet_iff]
  have hy_ne : x₀ ≠ y.1 := fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr h.symm)
  have hqx₀ : (q : lp (fun _ : X ↦ ℝ) 1) x₀ = 0 := Function.notMem_support.mp hx₀
  have hqy : (q : lp (fun _ : X ↦ ℝ) 1) y.1 = 0 := Function.notMem_support.mp y.2.1
  simp [hy_ne, hqx₀, hqy]

/-- On an infinite state space `X`, the $\ell$-collision set `multiRatioCollisionSet p ℓ` ($S_\ell$)
is dense in `l1ProbSimplex X` for every `p` and every `ℓ : ℕ`. -/
theorem dense_multiRatioCollisionSet {X : Type*} [Infinite X] (p : l1ProbSimplex X) (ℓ : ℕ) :
    Dense (multiRatioCollisionSet p ℓ) := by
  refine dense_finitelySupported_l1ProbSimplex.mono fun q hq ↦ ?_
  rw [mem_multiRatioCollisionSet_iff,
    (infinite_equalRatioPairSet_of_finite_support p hq).encard_eq]
  exact le_top

/-- On a countably infinite type `X`, for any strictly positive prior `p`, `(simplexBlindSpot p)ᶜ`
is dense in `l1ProbSimplex X`. -/
theorem dense_compl_simplexBlindSpot {X : Type*} [Countable X] [Infinite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Dense (simplexBlindSpot p)ᶜ :=
  multiRatioCollisionSet_one_eq_compl hp ▸ dense_multiRatioCollisionSet p 1

/-- On a countably infinite type `X`, for any strictly positive prior `p`, `simplexBlindSpot p` has
empty interior in `l1ProbSimplex X`. -/
theorem interior_simplexBlindSpot_eq_empty {X : Type*} [Countable X] [Infinite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    interior (simplexBlindSpot p) = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr (dense_compl_simplexBlindSpot hp)

/-- On a countably infinite type `X`, for any nonempty family `P` of strictly positive priors,
`(simplexBlindSpotFamily P)ᶜ` is dense in `l1ProbSimplex X`. -/
theorem dense_compl_simplexBlindSpotFamily {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPne : P.Nonempty)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Dense (simplexBlindSpotFamily P)ᶜ := by
  obtain ⟨p₀, hp₀⟩ := hPne
  exact (dense_compl_simplexBlindSpot (hpos p₀ hp₀)).mono
    (Set.compl_subset_compl.mpr fun q hq ↦ mem_simplexBlindSpotFamily_iff.mp hq p₀ hp₀)

/-- On a countably infinite type `X`, for any nonempty family `P` of strictly positive priors,
`simplexBlindSpotFamily P` has empty interior in `l1ProbSimplex X`. -/
theorem interior_simplexBlindSpotFamily_eq_empty {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPne : P.Nonempty)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    interior (simplexBlindSpotFamily P) = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr (dense_compl_simplexBlindSpotFamily hPne hpos)

/-- On a countably infinite state space `X`, for any strictly positive prior `p : l1ProbSimplex X`,
`simplexBlindSpot p` is (i) of second Baire category, (ii) dense in `l1ProbSimplex X`, and
(iii) of empty interior in the $\ell^1$ topology. -/
theorem baire_dense_emptyInterior_simplexBlindSpot {X : Type*} [Countable X] [Infinite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsMeagre (simplexBlindSpot p) ∧
      Dense (simplexBlindSpot p) ∧
      interior (simplexBlindSpot p) = ∅ :=
  ⟨not_isMeagre_simplexBlindSpot hp, dense_simplexBlindSpot hp,
    interior_simplexBlindSpot_eq_empty hp⟩

/-- On a countably infinite state space `X`, for any nonempty countable family `P` of strictly
positive priors in `l1ProbSimplex X`, the joint blind spot `simplexBlindSpotFamily P` is
(i) of second Baire category, (ii) dense in `l1ProbSimplex X`, and (iii) of empty interior in the
$\ell^1$ topology. -/
theorem baire_dense_emptyInterior_simplexBlindSpotFamily {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPne : P.Nonempty) (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsMeagre (simplexBlindSpotFamily P) ∧
      Dense (simplexBlindSpotFamily P) ∧
      interior (simplexBlindSpotFamily P) = ∅ :=
  ⟨not_isMeagre_simplexBlindSpotFamily hPct hpos,
    dense_simplexBlindSpotFamily hPct hpos,
    interior_simplexBlindSpotFamily_eq_empty hPne hpos⟩

end CollisionSetsAndEmptyInterior

/-! ### 3. Finite-State Contrast and Infinite-State Neither-Open-Nor-Closed Properties -/

section FiniteContrastAndOpenClosed

/-- On a finite state space `X`, for any strictly positive prior `p`, `simplexBlindSpot p` is an
open subset of `l1ProbSimplex X` (contrasting with the empty interior in the infinite case). -/
theorem isOpen_simplexBlindSpot_of_finite {X : Type*} [Finite X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    IsOpen (simplexBlindSpot p) := by
  rw [← isClosed_compl_iff, compl_simplexBlindSpot_eq_iUnion_ratioEqSet hp]
  exact isClosed_iUnion_of_finite fun x ↦
    isClosed_iUnion_of_finite fun y ↦ isClosed_ratioEqSet p x y.1

/-- On a finite state space `X`, for any strictly positive prior `p`, `simplexBlindSpot p` is dense
in `l1ProbSimplex X`. -/
theorem dense_simplexBlindSpot_of_finite {X : Type*} [Finite X] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    Dense (simplexBlindSpot p) :=
  dense_simplexBlindSpot hp

/-- On any countable state space `X`, for any strictly positive prior `p`, `(simplexBlindSpot p)ᶜ`
has empty interior in `l1ProbSimplex X`. -/
theorem interior_compl_simplexBlindSpot_eq_empty {X : Type*} [Countable X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    interior (simplexBlindSpot p)ᶜ = ∅ :=
  interior_compl_eq_empty_iff_dense.mpr (dense_simplexBlindSpot hp)

/-- On a countably infinite state space `X`, for any strictly positive prior `p`,
`simplexBlindSpot p` is not open in `l1ProbSimplex X`. -/
theorem not_isOpen_simplexBlindSpot {X : Type*} [Countable X] [Infinite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsOpen (simplexBlindSpot p) := by
  intro ho
  have hempty : simplexBlindSpot p = ∅ :=
    ho.interior_eq.symm.trans (interior_simplexBlindSpot_eq_empty hp)
  exact not_isMeagre_simplexBlindSpot hp (hempty ▸ IsMeagre.empty)

/-- On a countably infinite state space `X`, for any strictly positive prior `p`,
`simplexBlindSpot p` is not closed in `l1ProbSimplex X`. -/
theorem not_isClosed_simplexBlindSpot {X : Type*} [Countable X] [Infinite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsClosed (simplexBlindSpot p) := by
  intro hc
  have huniv : simplexBlindSpot p = Set.univ :=
    hc.closure_eq.symm.trans (dense_simplexBlindSpot hp).closure_eq
  have hne : (simplexBlindSpot p)ᶜ.Nonempty := (dense_compl_simplexBlindSpot hp).nonempty
  simp [huniv] at hne

/-- On any countable state space `X`, for any countable family `P` of strictly positive priors,
`(simplexBlindSpotFamily P)ᶜ` has empty interior in `l1ProbSimplex X`. -/
theorem interior_compl_simplexBlindSpotFamily_eq_empty {X : Type*} [Countable X]
    {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    interior (simplexBlindSpotFamily P)ᶜ = ∅ :=
  interior_compl_eq_empty_iff_dense.mpr (dense_simplexBlindSpotFamily hPct hpos)

/-- On a countably infinite state space `X`, for any nonempty countable family `P` of strictly
positive priors, `simplexBlindSpotFamily P` is not open in `l1ProbSimplex X`. -/
theorem not_isOpen_simplexBlindSpotFamily {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPne : P.Nonempty) (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsOpen (simplexBlindSpotFamily P) := by
  intro ho
  have hempty : simplexBlindSpotFamily P = ∅ :=
    ho.interior_eq.symm.trans (interior_simplexBlindSpotFamily_eq_empty hPne hpos)
  exact not_isMeagre_simplexBlindSpotFamily hPct hpos (hempty ▸ IsMeagre.empty)

/-- On a countably infinite state space `X`, for any nonempty countable family `P` of strictly
positive priors, `simplexBlindSpotFamily P` is not closed in `l1ProbSimplex X`. -/
theorem not_isClosed_simplexBlindSpotFamily {X : Type*} [Countable X] [Infinite X]
    {P : Set (l1ProbSimplex X)} (hPne : P.Nonempty) (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    ¬ IsClosed (simplexBlindSpotFamily P) := by
  intro hc
  have huniv : simplexBlindSpotFamily P = Set.univ :=
    hc.closure_eq.symm.trans (dense_simplexBlindSpotFamily hPct hpos).closure_eq
  have hne : (simplexBlindSpotFamily P)ᶜ.Nonempty :=
    (dense_compl_simplexBlindSpotFamily hPne hpos).nonempty
  simp [huniv] at hne

end FiniteContrastAndOpenClosed

/-! ### 4. $\ell^r$-Norms (`1 ≤ r ≤ ∞`), Bounded Metrics, Scheffé Identity, and Completeness -/

section LpAndBoundedMetrics

/-- Canonical inclusion of `l1ProbSimplex X` into `lp (fun _ : X ↦ ℝ) r` for any exponent
`1 ≤ r ≤ ∞`. -/
def simplexToLp {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] (s : l1ProbSimplex X) :
    lp (fun _ : X ↦ ℝ) r :=
  ⟨(s : lp (fun _ : X ↦ ℝ) 1), (lp.memℓp (s : lp (fun _ : X ↦ ℝ) 1)).of_exponent_ge Fact.out⟩

/-- Unfolding equation for `simplexToLp`. -/
theorem simplexToLp_def {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] (s : l1ProbSimplex X) :
    simplexToLp r s =
      ⟨(s : lp (fun _ : X ↦ ℝ) 1),
        (lp.memℓp (s : lp (fun _ : X ↦ ℝ) 1)).of_exponent_ge Fact.out⟩ :=
  rfl

@[simp, grind =]
theorem simplexToLp_apply {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] (s : l1ProbSimplex X) (x : X) :
    simplexToLp r s x = (s : lp (fun _ : X ↦ ℝ) 1) x :=
  rfl

/-- The canonical inclusion `simplexToLp r` is injective for every `1 ≤ r ≤ ∞`. -/
theorem simplexToLp_injective {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Function.Injective (simplexToLp (X := X) r) := by
  intro u v h
  ext x
  exact congr_arg (fun f : lp (fun _ : X ↦ ℝ) r ↦ f x) h

/-- For every `1 ≤ r ≤ ∞` and `u, v : l1ProbSimplex X`, the $\ell^r$-distance between `u` and `v`
is bounded above by their $\ell^1$-distance `dist u v`. -/
theorem norm_simplexToLp_sub_le_dist {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u v : l1ProbSimplex X) :
    ‖simplexToLp r u - simplexToLp r v‖ ≤ dist u v := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · refine lp.norm_le_of_forall_le dist_nonneg fun x ↦ ?_
    rw [dist_val_eq]
    simpa using lp.norm_apply_le_norm one_ne_zero
      ((u : lp (fun _ : X ↦ ℝ) 1) - (v : lp (fun _ : X ↦ ℝ) 1)) x
  · have hr_one : (1 : ℝ) ≤ r.toReal := by
      simpa using ENNReal.toReal_mono hr_top (Fact.out : (1 : ℝ≥0∞) ≤ r)
    have hr_pos : 0 < r.toReal := zero_lt_one.trans_le hr_one
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist u v) with hd0 | hd_pos
    · simp [dist_eq_zero.mp hd0.symm]
    · refine lp.norm_le_of_tsum_le hr_pos dist_nonneg ?_
      let D : ℝ := dist u v
      let a : X → ℝ := fun x ↦
        |(u : lp (fun _ : X ↦ ℝ) 1) x - (v : lp (fun _ : X ↦ ℝ) 1) x| / D
      have ha_nn : ∀ x, 0 ≤ a x := fun x ↦ div_nonneg (abs_nonneg _) hd_pos.le
      have ha_le_one : ∀ x, a x ≤ 1 := fun x ↦ by
        rw [div_le_one hd_pos]
        simpa [D, dist_val_eq u v, Real.norm_eq_abs] using
          lp.norm_apply_le_norm one_ne_zero
            ((u : lp (fun _ : X ↦ ℝ) 1) - (v : lp (fun _ : X ↦ ℝ) 1)) x
      have ha_sum : Summable a := (l1ProbSimplex.summable_abs_sub u v).div_const D
      have ha_tsum : ∑' x, a x = 1 := by
        dsimp [a]
        rw [tsum_div_const, ← l1ProbSimplex.dist_eq_tsum u v, div_self hd_pos.ne']
      have hrpow_le : ∀ x, a x ^ r.toReal ≤ a x := fun x ↦ by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (ha_nn x) (ha_le_one x) zero_le_one hr_one
      have hrpow_sum : Summable (fun x ↦ a x ^ r.toReal) :=
        ha_sum.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg (ha_nn x) _) hrpow_le
      have htsum_rpow_le : ∑' x, a x ^ r.toReal ≤ 1 :=
        (hrpow_sum.tsum_le_tsum hrpow_le ha_sum).trans_eq ha_tsum
      have hrewrite : (fun x : X ↦ ‖(simplexToLp r u - simplexToLp r v) x‖ ^ r.toReal) =
          fun x : X ↦ a x ^ r.toReal * D ^ r.toReal := by
        ext x
        simp only [lp.coeFn_sub, Pi.sub_apply, simplexToLp_apply, Real.norm_eq_abs]
        rw [← Real.mul_rpow (ha_nn x) hd_pos.le, div_mul_cancel₀ _ hd_pos.ne']
      rw [hrewrite, tsum_mul_right]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) htsum_rpow_le

/-- For every `1 ≤ r ≤ ∞` and `u, v : l1ProbSimplex X`, `‖simplexToLp r u - simplexToLp r v‖ ≤ 2`.
-/
theorem norm_simplexToLp_sub_le_two {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u v : l1ProbSimplex X) :
    ‖simplexToLp r u - simplexToLp r v‖ ≤ 2 := by
  calc
    ‖simplexToLp r u - simplexToLp r v‖ ≤ dist u v := norm_simplexToLp_sub_le_dist r u v
    _ = ‖(u : lp (fun _ : X ↦ ℝ) 1) - (v : lp (fun _ : X ↦ ℝ) 1)‖ := dist_val_eq u v
    _ ≤ ‖(u : lp (fun _ : X ↦ ℝ) 1)‖ + ‖(v : lp (fun _ : X ↦ ℝ) 1)‖ := norm_sub_le _ _
    _ = 2 := by rw [l1ProbSimplex.norm_val, l1ProbSimplex.norm_val]; norm_num

/-- The inclusion `simplexToLp r : l1ProbSimplex X → lp (fun _ : X ↦ ℝ) r` is continuous with
respect to the $\ell^1$ topology on `l1ProbSimplex X`. -/
theorem continuous_simplexToLp {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Continuous (simplexToLp (X := X) r) := by
  refine (LipschitzWith.mk_one fun u v ↦ ?_).continuous
  simpa [dist_eq_norm] using norm_simplexToLp_sub_le_dist r u v

/-- The metric space structure on `l1ProbSimplex X` induced by the $\ell^r$-norm (`1 ≤ r ≤ ∞`) via
`simplexToLp r`. -/
@[instance_reducible]
def simplexLpMetric (X : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] : MetricSpace (l1ProbSimplex X) :=
  MetricSpace.induced (simplexToLp r) (simplexToLp_injective r) inferInstance

/-- Distance formula for `simplexLpMetric X r`. -/
theorem dist_simplexLpMetric {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)] (u v : l1ProbSimplex X) :
    @dist (l1ProbSimplex X) (simplexLpMetric X r).toDist u v =
      ‖simplexToLp r u - simplexToLp r v‖ :=
  dist_eq_norm (simplexToLp r u) (simplexToLp r v)

/-- At `r = 1`, `simplexLpMetric X 1` coincides with the standard $\ell^1$ subtype `MetricSpace` on
`l1ProbSimplex X`. -/
theorem simplexLpMetric_one (X : Type*) :
    simplexLpMetric X 1 = (inferInstance : MetricSpace (l1ProbSimplex X)) := by
  ext u v
  rw [dist_simplexLpMetric 1 u v, dist_val_eq]
  rfl

private lemma div_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The bounded metric $d(u, v) = \frac{\|u - v\|_{\ell^r}}{1 + \|u - v\|_{\ell^r}}$ on
`l1ProbSimplex X` associated to the $\ell^r$-norm (`1 ≤ r ≤ ∞`). -/
@[instance_reducible]
def simplexBoundedLpMetric (X : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    MetricSpace (l1ProbSimplex X) :=
  let d : l1ProbSimplex X → l1ProbSimplex X → ℝ := fun u v ↦
    ‖simplexToLp r u - simplexToLp r v‖ / (1 + ‖simplexToLp r u - simplexToLp r v‖)
  have hd_self : ∀ u, d u u = 0 := fun u ↦ by simp [d]
  have hd_comm : ∀ u v, d u v = d v u := fun u v ↦ by simp only [d, norm_sub_rev]
  have hd_tri : ∀ u v w, d u w ≤ d u v + d v w := fun u v w ↦ by
    let a := ‖simplexToLp r u - simplexToLp r v‖
    let b := ‖simplexToLp r v - simplexToLp r w‖
    let c := ‖simplexToLp r u - simplexToLp r w‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have hsub : c ≤ a + b := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hmono : c / (1 + c) ≤ (a + b) / (1 + (a + b)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h1 : a / (1 + (a + b)) ≤ a / (1 + a) :=
      div_le_div_of_nonneg_left ha (by linarith) (by linarith)
    have h2 : b / (1 + (a + b)) ≤ b / (1 + b) :=
      div_le_div_of_nonneg_left hb (by linarith) (by linarith)
    change c / (1 + c) ≤ a / (1 + a) + b / (1 + b)
    linarith [add_div a b (1 + (a + b))]
  { dist := d
    dist_self := hd_self
    dist_comm := hd_comm
    dist_triangle := hd_tri
    edist := fun u v ↦ ENNReal.ofReal (d u v)
    edist_dist := fun _ _ ↦ rfl
    toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri
    uniformity_dist := rfl
    toBornology := Bornology.ofDist d hd_comm hd_tri
    cobounded_sets := rfl
    eq_of_dist_eq_zero := fun {u v} h0 ↦ by
      have hpos : 0 < 1 + ‖simplexToLp r u - simplexToLp r v‖ :=
        add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
      have hnorm : ‖simplexToLp r u - simplexToLp r v‖ = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hpos.ne'
      exact simplexToLp_injective r (sub_eq_zero.mp (norm_eq_zero.mp hnorm)) }

/-- Distance formula for `simplexBoundedLpMetric X r`. -/
theorem dist_simplexBoundedLpMetric {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u v : l1ProbSimplex X) :
    @dist (l1ProbSimplex X) (simplexBoundedLpMetric X r).toDist u v =
      ‖simplexToLp r u - simplexToLp r v‖ / (1 + ‖simplexToLp r u - simplexToLp r v‖) :=
  rfl

/-- Upper bi-Lipschitz bound on `l1ProbSimplex X`:
`d_{\mathrm{bdd}, r}(u, v) ≤ d_{\ell^r}(u, v)`. -/
theorem dist_simplexBoundedLpMetric_le {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u v : l1ProbSimplex X) :
    @dist (l1ProbSimplex X) (simplexBoundedLpMetric X r).toDist u v ≤
      @dist (l1ProbSimplex X) (simplexLpMetric X r).toDist u v := by
  rw [dist_simplexBoundedLpMetric, dist_simplexLpMetric]
  exact div_le_self (norm_nonneg _) (by linarith [norm_nonneg (simplexToLp r u - simplexToLp r v)])

/-- Lower bi-Lipschitz bound on `l1ProbSimplex X`: since `‖u - v‖_{\ell^r} ≤ 2`, one has
`(1 / 3) * d_{\ell^r}(u, v) ≤ d_{\mathrm{bdd}, r}(u, v)`. -/
theorem one_third_mul_dist_simplexLpMetric_le {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u v : l1ProbSimplex X) :
    (1 / 3 : ℝ) * @dist (l1ProbSimplex X) (simplexLpMetric X r).toDist u v ≤
      @dist (l1ProbSimplex X) (simplexBoundedLpMetric X r).toDist u v := by
  rw [dist_simplexBoundedLpMetric, dist_simplexLpMetric, one_div_mul_eq_div]
  have hle2 : ‖simplexToLp r u - simplexToLp r v‖ ≤ 2 := norm_simplexToLp_sub_le_two r u v
  have hnn : 0 ≤ ‖simplexToLp r u - simplexToLp r v‖ := norm_nonneg _
  exact div_le_div_of_nonneg_left hnn (by linarith) (by linarith)

/-- Sharp diameter bound for `simplexBoundedLpMetric X r` on `l1ProbSimplex X`: every pairwise
distance is at most `2 / 3`. -/
theorem dist_simplexBoundedLpMetric_le_two_thirds {X : Type*} (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u v : l1ProbSimplex X) :
    @dist (l1ProbSimplex X) (simplexBoundedLpMetric X r).toDist u v ≤ 2 / 3 := by
  rw [dist_simplexBoundedLpMetric]
  have h := div_one_add_mono (norm_nonneg _) (norm_simplexToLp_sub_le_two r u v)
  norm_num at h
  exact h

/-- On `l1ProbSimplex X`, the bounded metric `simplexBoundedLpMetric X r` induces the exact same
`UniformSpace` structure as `simplexLpMetric X r` for every `1 ≤ r ≤ ∞`. -/
theorem uniformSpace_simplexBoundedLpMetric_eq (X : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (simplexBoundedLpMetric X r).toUniformSpace = (simplexLpMetric X r).toUniformSpace := by
  refine UniformSpace.ext ?_
  rw [(simplexBoundedLpMetric X r).uniformity_dist, (simplexLpMetric X r).uniformity_dist]
  apply le_antisymm
  · refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le (ε / 3) (by linarith) (Filter.principal_mono.mpr ?_)
    rintro ⟨u, v⟩ (huv : @dist _ (simplexBoundedLpMetric X r).toDist u v < ε / 3)
    have hlow := one_third_mul_dist_simplexLpMetric_le r u v
    change @dist _ (simplexLpMetric X r).toDist u v < ε
    linarith
  · refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le ε hε (Filter.principal_mono.mpr ?_)
    rintro ⟨u, v⟩ (huv : @dist _ (simplexLpMetric X r).toDist u v < ε)
    exact (dist_simplexBoundedLpMetric_le r u v).trans_lt huv

/-- On `l1ProbSimplex X`, the bounded metric `simplexBoundedLpMetric X r` induces the exact same
topology as `simplexLpMetric X r` for every `1 ≤ r ≤ ∞` (refuting the claim in `main.tex`,
line 163 that boundedness of $d$ makes its topology inequivalent to the $\ell^r$-norm topology). -/
theorem topologicalSpace_simplexBoundedLpMetric_eq (X : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (simplexBoundedLpMetric X r).toUniformSpace.toTopologicalSpace =
      (simplexLpMetric X r).toUniformSpace.toTopologicalSpace :=
  congrArg (fun u : UniformSpace (l1ProbSimplex X) ↦ u.toTopologicalSpace)
    (uniformSpace_simplexBoundedLpMetric_eq X r)

/-- Scheffé topological identity on `l1ProbSimplex X`: for every exponent `1 ≤ r ≤ ∞`, the topology
induced by `simplexLpMetric X r` coincides with the standard $\ell^1$ subtype topology on
`l1ProbSimplex X`. -/
theorem topologicalSpace_simplexLpMetric_eq (X : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (simplexLpMetric X r).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (l1ProbSimplex X)) := by
  classical
  refine TopologicalSpace.ext_nhds fun u ↦ Filter.ext fun s ↦ ?_
  have hb_r := @Metric.nhds_basis_ball (l1ProbSimplex X) (simplexLpMetric X r).toPseudoMetricSpace u
  have hb_1 := Metric.nhds_basis_ball (x := u)
  rw [hb_r.mem_iff, hb_1.mem_iff]
  refine ⟨fun ⟨ε, hε, hball⟩ ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
  · refine ⟨ε, hε, fun v hv ↦ hball ?_⟩
    rw [@Metric.mem_ball _ (simplexLpMetric X r).toPseudoMetricSpace, dist_simplexLpMetric]
    exact (norm_simplexToLp_sub_le_dist r v u).trans_lt (Metric.mem_ball.mp hv)
  · have hlim : Tendsto (fun F : Finset X ↦ ∑ x ∈ F, (u : lp (fun _ : X ↦ ℝ) 1) x)
        atTop (𝓝 1) := l1ProbSimplex.hasSum u
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by linarith)
    specialize hF F le_rfl
    rw [Real.dist_eq] at hF
    have htail : 1 - ∑ x ∈ F, (u : lp (fun _ : X ↦ ℝ) 1) x < ε / 4 :=
      (le_abs_self _).trans_lt (by rwa [abs_sub_comm] at hF)
    let δ : ℝ := (ε / 4) / (F.card + 1 : ℝ)
    have hcard_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos (by linarith) hcard_pos
    refine ⟨δ, hδ, fun v hv ↦ hball ?_⟩
    rw [@Metric.mem_ball _ (simplexLpMetric X r).toPseudoMetricSpace, dist_simplexLpMetric] at hv
    rw [Metric.mem_ball]
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ r)).ne'
    have hcoord : ∀ x ∈ F,
        |(v : lp (fun _ : X ↦ ℝ) 1) x - (u : lp (fun _ : X ↦ ℝ) 1) x| ≤ δ := fun x _ ↦ by
      simpa [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm hr0 (simplexToLp r v - simplexToLp r u) x).trans hv.le
    have hsum_F : ∑ x ∈ F,
        |(v : lp (fun _ : X ↦ ℝ) 1) x - (u : lp (fun _ : X ↦ ℝ) 1) x| < ε / 4 := by
      calc
        ∑ x ∈ F, |(v : lp (fun _ : X ↦ ℝ) 1) x - (u : lp (fun _ : X ↦ ℝ) 1) x|
          ≤ ∑ _x ∈ F, δ := Finset.sum_le_sum hcoord
        _ = (F.card : ℝ) * δ := by simp
        _ < ((F.card : ℝ) + 1) * δ := by nlinarith
        _ = ε / 4 := mul_div_cancel₀ _ hcard_pos.ne'
    linarith [dist_le_two_mul_tail_add_finset_sum u v F]

/-- For every exponent `1 ≤ r ≤ ∞`, the bounded metric `simplexBoundedLpMetric X r` induces the
standard $\ell^1$ subtype topology on `l1ProbSimplex X`. -/
theorem topologicalSpace_simplexBoundedLpMetric_eq_subtype (X : Type*) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (simplexBoundedLpMetric X r).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (l1ProbSimplex X)) :=
  (topologicalSpace_simplexBoundedLpMetric_eq X r).trans (topologicalSpace_simplexLpMetric_eq X r)

/-- Positive transfer of the single-prior topological properties to the $\ell^r$-norm topology
(`1 ≤ r ≤ ∞`) on `l1ProbSimplex X` for any countably infinite `X`. -/
theorem baire_dense_emptyInterior_simplexBlindSpot_lpMetric {X : Type*} [Countable X] [Infinite X]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    let τ := (simplexLpMetric X r).toUniformSpace.toTopologicalSpace
    ¬ @IsMeagre (l1ProbSimplex X) τ (simplexBlindSpot p) ∧
      @Dense (l1ProbSimplex X) τ (simplexBlindSpot p) ∧
      @interior (l1ProbSimplex X) τ (simplexBlindSpot p) = ∅ := by
  dsimp only
  rw [topologicalSpace_simplexLpMetric_eq X r]
  exact baire_dense_emptyInterior_simplexBlindSpot hp

/-- Positive transfer of the countable-family topological properties to the $\ell^r$-norm topology
(`1 ≤ r ≤ ∞`) on `l1ProbSimplex X` for any countably infinite `X`. -/
theorem baire_dense_emptyInterior_simplexBlindSpotFamily_lpMetric {X : Type*} [Countable X]
    [Infinite X] (r : ℝ≥0∞) [Fact (1 ≤ r)] {P : Set (l1ProbSimplex X)}
    (hPne : P.Nonempty) (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    let τ := (simplexLpMetric X r).toUniformSpace.toTopologicalSpace
    ¬ @IsMeagre (l1ProbSimplex X) τ (simplexBlindSpotFamily P) ∧
      @Dense (l1ProbSimplex X) τ (simplexBlindSpotFamily P) ∧
      @interior (l1ProbSimplex X) τ (simplexBlindSpotFamily P) = ∅ := by
  dsimp only
  rw [topologicalSpace_simplexLpMetric_eq X r]
  exact baire_dense_emptyInterior_simplexBlindSpotFamily hPne hPct hpos

/-- Positive transfer of the single-prior topological properties to the bounded metric topology
`simplexBoundedLpMetric X r` (`1 ≤ r ≤ ∞`) on `l1ProbSimplex X` for any countably infinite `X`. -/
theorem baire_dense_emptyInterior_simplexBlindSpot_boundedLpMetric {X : Type*} [Countable X]
    [Infinite X] (r : ℝ≥0∞) [Fact (1 ≤ r)] {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    let τ := (simplexBoundedLpMetric X r).toUniformSpace.toTopologicalSpace
    ¬ @IsMeagre (l1ProbSimplex X) τ (simplexBlindSpot p) ∧
      @Dense (l1ProbSimplex X) τ (simplexBlindSpot p) ∧
      @interior (l1ProbSimplex X) τ (simplexBlindSpot p) = ∅ := by
  dsimp only
  rw [topologicalSpace_simplexBoundedLpMetric_eq_subtype X r]
  exact baire_dense_emptyInterior_simplexBlindSpot hp

/-- Positive transfer of the countable-family topological properties to the bounded metric topology
`simplexBoundedLpMetric X r` (`1 ≤ r ≤ ∞`) on `l1ProbSimplex X` for any countably infinite `X`. -/
theorem baire_dense_emptyInterior_simplexBlindSpotFamily_boundedLpMetric {X : Type*} [Countable X]
    [Infinite X] (r : ℝ≥0∞) [Fact (1 ≤ r)] {P : Set (l1ProbSimplex X)}
    (hPne : P.Nonempty) (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    let τ := (simplexBoundedLpMetric X r).toUniformSpace.toTopologicalSpace
    ¬ @IsMeagre (l1ProbSimplex X) τ (simplexBlindSpotFamily P) ∧
      @Dense (l1ProbSimplex X) τ (simplexBlindSpotFamily P) ∧
      @interior (l1ProbSimplex X) τ (simplexBlindSpotFamily P) = ∅ := by
  dsimp only
  rw [topologicalSpace_simplexBoundedLpMetric_eq_subtype X r]
  exact baire_dense_emptyInterior_simplexBlindSpotFamily hPne hPct hpos

/-! ### 5. Metric Completeness Characterization (`r = 1` vs. `1 < r ≤ ∞`) -/

/-- At `r = 1`, `(l1ProbSimplex X, simplexLpMetric X 1)` is a complete metric space for every `X`.
-/
theorem completeSpace_simplexLpMetric_one (X : Type*) :
    @CompleteSpace (l1ProbSimplex X) (simplexLpMetric X 1).toUniformSpace := by
  rw [simplexLpMetric_one X]; infer_instance

/-- At `r = 1`, `(l1ProbSimplex X, simplexBoundedLpMetric X 1)` is a complete metric space for every
`X`. -/
theorem completeSpace_simplexBoundedLpMetric_one (X : Type*) :
    @CompleteSpace (l1ProbSimplex X) (simplexBoundedLpMetric X 1).toUniformSpace := by
  rw [uniformSpace_simplexBoundedLpMetric_eq X 1]
  exact completeSpace_simplexLpMetric_one X

/-- On any infinite state space `X`, for every exponent `1 < r ≤ ∞`, the metric space
`(l1ProbSimplex X, simplexLpMetric X r)` is **not** complete (refuting the completeness remark in
`main.tex`, line 163 for $1 < r \le \infty$). -/
theorem not_completeSpace_simplexLpMetric {X : Type*} [Infinite X] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 1 < r) :
    ¬ @CompleteSpace (l1ProbSimplex X) (simplexLpMetric X r).toUniformSpace := by
  classical
  intro hcomp
  let e : ℕ ↪ X := Infinite.natEmbedding X
  let F : ℕ → Finset X := fun n ↦ (Finset.range (n + 1)).map e
  have hF_card : ∀ n, (F n).card = n + 1 := fun n ↦ by simp [F]
  let f : ℕ → X → ℝ := fun n x ↦ if x ∈ F n then 1 / ((n : ℝ) + 1) else 0
  have hf_nn : ∀ n x, 0 ≤ f n x := fun n x ↦ by
    dsimp [f]
    split_ifs
    · positivity
    · exact le_rfl
  have hf_sum : ∀ n, HasSum (f n) 1 := fun n ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfin : HasSum (f n) (∑ x ∈ F n, f n x) :=
      hasSum_sum_of_ne_finset_zero fun x hx ↦ by simp [f, hx]
    have hval : ∑ x ∈ F n, f n x = 1 := by
      have hcongr : ∑ x ∈ F n, f n x = ∑ _x ∈ F n, (1 / ((n : ℝ) + 1)) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [f, hx]
      rw [hcongr, Finset.sum_const, hF_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_one_div_cancel hnpos.ne']
    exact hval ▸ hfin
  let s : ℕ → l1ProbSimplex X := fun n ↦ l1ProbSimplex.mkOfHasSum (f n) (hf_nn n) (hf_sum n)
  have htendsto_zero : Tendsto (fun n ↦ simplexToLp r (s n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    rcases eq_or_ne r ∞ with rfl | hr_top
    · refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
      rw [simplexToLp_apply, Real.norm_of_nonneg (l1ProbSimplex.apply_nonneg (s n) x)]
      simp only [s, l1ProbSimplex.mkOfHasSum_apply, f]
      split_ifs
      · exact le_rfl
      · positivity
    · have hp_gt : 1 < r.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).mpr hr
      have hp_pos : 0 < r.toReal := zero_lt_one.trans hp_gt
      have hnorm_eq : ∀ n : ℕ,
          ‖simplexToLp r (s n)‖ = ((1 / ((n : ℝ) + 1)) ^ (r.toReal - 1)) ^ (1 / r.toReal) := by
        intro n
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hu_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hnpos
        rw [lp.norm_eq_tsum_rpow hp_pos]
        congr 1
        rw [tsum_eq_sum (s := F n)]
        · have hcongr : ∑ x ∈ F n, ‖simplexToLp r (s n) x‖ ^ r.toReal =
              ∑ _x ∈ F n, (1 / ((n : ℝ) + 1)) ^ r.toReal := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [simplexToLp_apply, Real.norm_of_nonneg (l1ProbSimplex.apply_nonneg (s n) x)]
            simp [s, f, hx]
          rw [hcongr, Finset.sum_const, hF_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hsplit : (1 / ((n : ℝ) + 1)) ^ r.toReal =
              (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) ^ (r.toReal - 1) := by
            conv_lhs => rw [show r.toReal = 1 + (r.toReal - 1) by ring]
            rw [Real.rpow_add hu_pos, Real.rpow_one]
          rw [hsplit, ← mul_assoc, mul_one_div_cancel hnpos.ne', one_mul]
        · exact fun x hx ↦ by simp [s, f, hx, Real.zero_rpow hp_pos.ne']
      simp_rw [hnorm_eq]
      have hexp1 : 0 < r.toReal - 1 := sub_pos.mpr hp_gt
      have hexp2 : 0 < 1 / r.toReal := one_div_pos.mpr hp_pos
      have ht1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (r.toReal - 1)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (r.toReal - 1) = 0 := Real.zero_rpow hexp1.ne'
        rw [← h0]
        exact (Real.continuousAt_rpow_const 0 (r.toReal - 1) (Or.inr hexp1.le)).tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : (0 : ℝ) ^ (1 / r.toReal) = 0 := Real.zero_rpow hexp2.ne'
      rw [← h0]
      exact (Real.continuousAt_rpow_const 0 (1 / r.toReal) (Or.inr hexp2.le)).tendsto.comp ht1
  have hcauchy_r : @Cauchy (l1ProbSimplex X) (simplexLpMetric X r).toUniformSpace
      (Filter.map s atTop) := by
    change @Cauchy (l1ProbSimplex X)
      (UniformSpace.comap (simplexToLp r) inferInstance) (Filter.map s atTop)
    rw [cauchy_comap_uniformSpace, Filter.map_map]
    exact htendsto_zero.cauchySeq
  obtain ⟨q, hq_lim⟩ :=
    @CompleteSpace.complete _ (simplexLpMetric X r).toUniformSpace hcomp _ hcauchy_r
  have hq_tendsto_l1 : Tendsto s atTop (𝓝 q) := by
    rwa [topologicalSpace_simplexLpMetric_eq X r] at hq_lim
  have hq_tendsto_lp : Tendsto (fun n ↦ simplexToLp r (s n)) atTop (𝓝 (simplexToLp r q)) :=
    (continuous_simplexToLp r).continuousAt.tendsto.comp hq_tendsto_l1
  have hq_zero : simplexToLp r q = 0 := tendsto_nhds_unique hq_tendsto_lp htendsto_zero
  have hq_coord : ∀ x : X, (q : lp (fun _ : X ↦ ℝ) 1) x = 0 := fun x ↦ by
    simpa using congr_arg (fun g : lp (fun _ : X ↦ ℝ) r ↦ g x) hq_zero
  have hsum := l1ProbSimplex.tsum_eq_one q
  simp [hq_coord] at hsum

/-- On any infinite state space `X`, for every exponent `1 < r ≤ ∞`, the bounded metric space
`(l1ProbSimplex X, simplexBoundedLpMetric X r)` is **not** complete. -/
theorem not_completeSpace_simplexBoundedLpMetric {X : Type*} [Infinite X] {r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hr : 1 < r) :
    ¬ @CompleteSpace (l1ProbSimplex X) (simplexBoundedLpMetric X r).toUniformSpace := by
  rw [uniformSpace_simplexBoundedLpMetric_eq X r]
  exact not_completeSpace_simplexLpMetric hr

/-- Sharp metric completeness characterization for `simplexLpMetric` on an infinite state space `X`:
for `1 ≤ r ≤ ∞`, `(l1ProbSimplex X, simplexLpMetric X r)` is complete if and only if `r = 1`. -/
theorem completeSpace_simplexLpMetric_iff {X : Type*} [Infinite X] (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    @CompleteSpace (l1ProbSimplex X) (simplexLpMetric X r).toUniformSpace ↔ r = 1 := by
  refine ⟨fun hc ↦ ?_, fun hr1 ↦ hr1 ▸ completeSpace_simplexLpMetric_one X⟩
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ r) with hr1 | hgt
  · exact hr1.symm
  · exact False.elim (not_completeSpace_simplexLpMetric hgt hc)

/-- Sharp metric completeness characterization for `simplexBoundedLpMetric` on an infinite state
space `X`: for `1 ≤ r ≤ ∞`, `(l1ProbSimplex X, simplexBoundedLpMetric X r)` is complete if and only
if `r = 1`. -/
theorem completeSpace_simplexBoundedLpMetric_iff {X : Type*} [Infinite X] (r : ℝ≥0∞)
    [Fact (1 ≤ r)] :
    @CompleteSpace (l1ProbSimplex X) (simplexBoundedLpMetric X r).toUniformSpace ↔ r = 1 := by
  rw [uniformSpace_simplexBoundedLpMetric_eq X r]
  exact completeSpace_simplexLpMetric_iff r

end LpAndBoundedMetrics

/-! ### 6. Concrete Finite (`Fin 2`) and Countably Infinite (`ℕ`) Benchmarks -/

section ConcreteBenchmarks

/-- On `Fin 2`, the Bayes blind spot of the uniform prior `(1 / 2, 1 / 2)` is open in
`l1ProbSimplex (Fin 2)`. -/
theorem isOpen_simplexBlindSpot_uniformFinTwoSimplex :
    IsOpen (simplexBlindSpot uniformFinTwoSimplex) := by
  have hnot : uniformFinTwoSimplex ∉ simplexBlindSpot uniformFinTwoSimplex := by
    let mX : MeasurableSpace (Fin 2) := ⊤
    have : @MeasurableSingletonClass (Fin 2) mX := ⟨fun _ ↦ trivial⟩
    rw [@mem_simplexBlindSpot_iff_mem_bayesBlindSpot (Fin 2) _ mX _, mem_bayesBlindSpot_iff]
    rintro ⟨hprob, hno⟩
    apply hno
    let μ := (@l1ProbSimplexEquivMeasure (Fin 2) _ mX _ uniformFinTwoSimplex).1
    have : @IsProbabilityMeasure (Fin 2) mX μ := hprob
    have hpart : Setoid.IsPartition ({Set.univ} : Set (Set (Fin 2))) :=
      ⟨fun h ↦ by simpa using congrArg (fun s : Set (Fin 2) ↦ (0 : Fin 2) ∈ s) h,
        fun x ↦ ⟨Set.univ, ⟨rfl, trivial⟩, fun B hB ↦ hB.1⟩⟩
    refine ⟨{Set.univ},
      (@isCountableMeasurablePartition_iff_isPartition (Fin 2) _ mX _ _).mpr hpart,
      (ne_trivialPartition_iff hpart).mpr ⟨Set.univ, rfl, 0, trivial, 1, trivial, by decide⟩, ?_⟩
    intro A _
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    change μ A = μ Set.univ * @cond (Fin 2) mX μ Set.univ A
    rw [measure_univ, one_mul, cond_univ]
  have h0 : (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 = 1 / 2 :=
    not_not.mp ((mem_simplexBlindSpot_uniformFinTwoSimplex_iff uniformFinTwoSimplex).not.mp hnot)
  have hsum : (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 +
      (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 1 = 1 := by
    have htsum := l1ProbSimplex.tsum_eq_one uniformFinTwoSimplex
    rwa [tsum_fintype, Fin.sum_univ_two] at htsum
  refine isOpen_simplexBlindSpot_of_finite fun i ↦ ?_
  match i with
  | 0 => linarith
  | 1 => linarith

/-- The dyadic distribution `n ↦ (1 / 2) ^ (n + 1)` on `ℕ` as an element of `l1ProbSimplex ℕ`. -/
def dyadicNatSimplex : l1ProbSimplex ℕ :=
  l1ProbSimplex.mkOfHasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) (fun n ↦ by positivity) (by
    simpa [pow_succ'] using hasSum_geometric_two.mul_left (1 / 2 : ℝ))

/-- Unfolding equation for `dyadicNatSimplex`. -/
theorem dyadicNatSimplex_def :
    dyadicNatSimplex =
      l1ProbSimplex.mkOfHasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) (fun n ↦ by positivity) (by
        simpa [pow_succ'] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)) :=
  rfl

@[simp]
theorem dyadicNatSimplex_apply (n : ℕ) :
    (dyadicNatSimplex : lp (fun _ : ℕ ↦ ℝ) 1) n = (1 / 2 : ℝ) ^ (n + 1) :=
  rfl

/-- Every coordinate of `dyadicNatSimplex` is strictly positive. -/
theorem dyadicNatSimplex_pos (n : ℕ) : 0 < (dyadicNatSimplex : lp (fun _ : ℕ ↦ ℝ) 1) n := by
  rw [dyadicNatSimplex_apply]; positivity

/-- Concrete instantiation of the Baire-category, density, and empty-interior theorem on `ℕ` for
the dyadic prior `dyadicNatSimplex`. -/
theorem baire_dense_emptyInterior_simplexBlindSpot_dyadicNatSimplex :
    ¬ IsMeagre (simplexBlindSpot dyadicNatSimplex) ∧
      Dense (simplexBlindSpot dyadicNatSimplex) ∧
      interior (simplexBlindSpot dyadicNatSimplex) = ∅ :=
  baire_dense_emptyInterior_simplexBlindSpot dyadicNatSimplex_pos

/-- Concrete instantiation on `ℕ` showing that `(l1ProbSimplex ℕ, simplexLpMetric ℕ 2)` is not
complete. -/
theorem not_completeSpace_simplexLpMetric_nat_two :
    ¬ @CompleteSpace (l1ProbSimplex ℕ) (simplexLpMetric ℕ 2).toUniformSpace :=
  not_completeSpace_simplexLpMetric (by norm_num : (1 : ℝ≥0∞) < 2)

/-- Concrete instantiation on `ℕ` showing that `(l1ProbSimplex ℕ, simplexLpMetric ℕ ∞)` is not
complete. -/
theorem not_completeSpace_simplexLpMetric_nat_top :
    ¬ @CompleteSpace (l1ProbSimplex ℕ) (simplexLpMetric ℕ ∞).toUniformSpace :=
  not_completeSpace_simplexLpMetric ENNReal.one_lt_top

end ConcreteBenchmarks

end Papers.arxiv_2206_02068

end
