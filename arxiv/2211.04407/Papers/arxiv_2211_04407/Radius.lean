module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Alternative Representations of Chebyshev Radius and Average Squared Radius

This module formalizes Section 7.2, the geometric remark on
smallest enclosing balls vs. circumscribed spheres (`multipack-ppp-journal-mod2.tex:809–814`), and
Remark  of Yihan Zhang and Shashank Vatedka, *Multiple Packing:
Lower Bounds via Infinite Constellations* (`arXiv:2211.04407`,
`multipack-ppp-journal-mod2.tex`).

## Mathematical overview

1. **Centroid variational characterization (,
   `\eqref{eqn:before-interchange}`–`\eqref{eqn:relax-formula}`)**:
   - Exact bias-variance identity
     $\frac{1}{L}\sum_{i=1}^L \|x_i - y\|^2 = \overline{\mathrm{rad}}^2(x) + \|y - \bar{x}\|^2$,
     showing that the centroid $\bar{x}$ is the unique global minimizer of average squared distance.
2. **Chebyshev radius representations (, first list) and circumsphere
   remark**:
   - **Part (1) — Minimax simplex representation (`\eqref{eqn:cheb-rad-interchange}`)**:
     $$\mathrm{rad}^2(x_1, \dots, x_L) =
       \max_{z \in \Delta_L} \sum_{i=1}^L z_i \|x_i - y_z\|^2
       = \max_{z \in \Delta_L} \left(\sum_{i=1}^L z_i \|x_i\|^2 - \|y_z\|^2\right),$$
     where $y_z = \sum_{i=1}^L z_i x_i$ and
     $\Delta_L = \mathrm{Convexity.StdSimplex}\,\mathbb{R}\,(\mathrm{Fin}\,L)$. Proved via
     `Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet` from
     `PaperLib.Geometry.Convex.Jung`.
   - **Smallest enclosing ball vs. circumscribed sphere (`lines 809–814`)**:
     proves that a circumscribed sphere need not exist (`exists_no_circumsphere`), that even when
     it exists it may have strictly larger radius
     (`exists_circumsphere_strictly_larger_than_chebyshevRadSq`), and that the smallest enclosing
     ball is always the circumscribed ball of a nonempty subset
     (`exists_subset_circumsphere_eq_chebyshevBall`).
   - **Part (2) — Higher-order $p$-norm relaxation (`\eqref{eqn:rad-p}`)**:
     $$\mathrm{rad}^{(p)}(x_1, \dots, x_L) =
       \left(\inf_{y \in \mathbb{R}^n} \frac{1}{L}\sum_{i=1}^L \|x_i - y\|^{2p}\right)^{1/p},$$
     satisfying $\mathrm{rad}^{(1)}(x) = \overline{\mathrm{rad}}^2(x)$, monotonicity in $p \ge 1$,
     and $\lim_{p \to \infty} \mathrm{rad}^{(p)}(x) = \mathrm{rad}^2(x)$.
   - **Part (3) — Centroid $q$-moment representation (Erratum 2)**:
     - **Unconditional existence**: for every $L \ge 1$ and $x : \mathrm{Fin}\,L \to \mathbb{R}^n$,
       defining `centroidMomentRadSq q x` on $q \in [1, \infty]$ (`q : ℝ≥0∞` with `1 ≤ q`), there
       exists $q \in [1, \infty]$ such that
       $\mathrm{rad}^2(x) = \mathrm{centroidMomentRadSq}(q, x)$.
     - **Counterexample to literal uniqueness**: for the non-degenerate $2$-point list
       $x = (-e_0, e_0)$ in $\mathbb{R}^n$ ($n \ge 1$, $L = 2$, $x_0 \ne x_1$), every point has
       squared distance $1$ to $\bar{x} = 0$, so
       `centroidMomentRadSq q x = 1 = listChebyshevRadSq x` for **every** $q \in [1, \infty]$,
       refuting literal uniqueness (`not_unique_centroidMomentRadSq_fin2`).
     - **Sharp repaired uniqueness**: unique $q \in [1, \infty]$ holds under the sharp condition
       that $\|x_i - \bar{x}\|$ is not constant in $i$
       (`existsUnique_centroidMomentRadSq_eq_of_nonconstant_dist`).
3. **Average squared radius representations (, second list)**:
   - **Part (1) (`\eqref{eqn:avg-rad-alternative}`)**:
     $\overline{\mathrm{rad}}^2(x) = \frac{1}{L}\sum_{i=1}^L \|x_i\|^2 - \|\bar{x}\|^2$.
   - **Part (2) (`\eqref{eqn:avg-rad-formula-pw-corr}`)**:
     $\overline{\mathrm{rad}}^2(x) = \frac{L-1}{L^2}\sum_{i=1}^L \|x_i\|^2 -
       \frac{1}{L^2}\sum_{i \ne j} \langle x_i, x_j \rangle$.
   - **Part (3) (`\eqref{eqn:avg-rad-pw-dist}`)**:
     $\overline{\mathrm{rad}}^2(x) = \frac{1}{2L^2}\sum_{i \ne j} \|x_i - x_j\|^2$.
   - **Spherical specializations (`\eqref{eqn:avg-rad-spherical-formula}`,
     `\eqref{eqn:avg-rad-spherical-formula-pw-corr}`)**: closed forms when $\|x_i\| = \sqrt{nP}$.

## Main declarations

- `Papers.arxiv_2211_04407.avgSqDist_eq_listAvgRadSq_add_norm_sq`,
  `Papers.arxiv_2211_04407.listAvgRadSq_eq_iInf_avgSqDist`
- `Papers.arxiv_2211_04407.simplexBarycenter`,
  `Papers.arxiv_2211_04407.simplexVarObjective`,
  `Papers.arxiv_2211_04407.listChebyshevRadSq_eq_iSup_stdSimplex`,
  `Papers.arxiv_2211_04407.exists_stdSimplex_eq_listChebyshevRadSq`
- `Papers.arxiv_2211_04407.exists_no_circumsphere`,
  `Papers.arxiv_2211_04407.exists_circumsphere_strictly_larger_than_chebyshevRadSq`,
  `Papers.arxiv_2211_04407.exists_subset_circumsphere_eq_chebyshevBall`
- `Papers.arxiv_2211_04407.listRadP`, `Papers.arxiv_2211_04407.listRadP_one`,
  `Papers.arxiv_2211_04407.listRadP_mono`,
  `Papers.arxiv_2211_04407.tendsto_listRadP_atTop`
- `Papers.arxiv_2211_04407.listMaxCentroidRadSq`,
  `Papers.arxiv_2211_04407.centroidMomentRadSq`,
  `Papers.arxiv_2211_04407.exists_centroidMomentRadSq_eq_listChebyshevRadSq`,
  `Papers.arxiv_2211_04407.not_unique_centroidMomentRadSq_fin2`,
  `Papers.arxiv_2211_04407.existsUnique_centroidMomentRadSq_eq_of_nonconstant_dist`
- `Papers.arxiv_2211_04407.listAvgRadSq_eq_mean_norm_sq_sub_centroid_norm_sq`,
  `Papers.arxiv_2211_04407.listAvgRadSq_eq_pairwise_inner`,
  `Papers.arxiv_2211_04407.listAvgRadSq_eq_pairwise_dist_sq`,
  `Papers.arxiv_2211_04407.listAvgRadSq_of_norm_eq_sqrt`,
  `Papers.arxiv_2211_04407.listAvgRadSq_eq_pairwise_inner_of_norm_eq_sqrt`

## Source correspondence

-  (`\eqref{eqn:before-interchange}`–`\eqref{eqn:relax-formula}`):
  `avgSqDist_eq_listAvgRadSq_add_norm_sq`, `listAvgRadSq_eq_iInf_avgSqDist`
- Remark (`multipack-ppp-journal-mod2.tex:809–814`):
  `exists_no_circumsphere`, `exists_circumsphere_strictly_larger_than_chebyshevRadSq`,
  `exists_subset_circumsphere_eq_chebyshevBall`
-  Chebyshev (1) (`\eqref{eqn:cheb-rad-interchange}`):
  `listChebyshevRadSq_eq_iSup_stdSimplex`, `exists_stdSimplex_eq_listChebyshevRadSq`
-  Chebyshev (2) (`\eqref{eqn:rad-p}`):
  `listRadP`, `listRadP_one`, `listRadP_mono`, `tendsto_listRadP_atTop`
-  Chebyshev (3) (`\eqref{eqn:cheb-rad-lb}`, `\eqref{eqn:cheb-rad-ub}`):
  `exists_centroidMomentRadSq_eq_listChebyshevRadSq`, `not_unique_centroidMomentRadSq_fin2`,
  `existsUnique_centroidMomentRadSq_eq_of_nonconstant_dist`
-  Average (1)–(3) (`\eqref{eqn:avg-rad-alternative}`,
  `\eqref{eqn:avg-rad-formula-pw-corr}`, `\eqref{eqn:avg-rad-pw-dist}`):
  `listAvgRadSq_eq_mean_norm_sq_sub_centroid_norm_sq`, `listAvgRadSq_eq_pairwise_inner`,
  `listAvgRadSq_eq_pairwise_dist_sq`
- `\eqref{eqn:avg-rad-spherical-formula}`, `\eqref{eqn:avg-rad-spherical-formula-pw-corr}`:
  `listAvgRadSq_of_norm_eq_sqrt`, `listAvgRadSq_eq_pairwise_inner_of_norm_eq_sqrt`

## Formalization Notes

- Theorem  Chebyshev item (3) (lines 1009–1013) asserts uniqueness of
  $1 \le q \le \infty$ for arbitrary $x_1, \dots, x_L \in \mathbb{R}^n$ ($L \ge 2$). Whenever all
  points have equal distance to their centroid $\bar{x}$ (for instance any distinct $2$-point list
  $x_1 \ne x_2$, where $\|x_1 - \bar{x}\| = \|x_2 - \bar{x}\| = \frac{1}{2}\|x_1 - x_2\|$), the
  expression $\left(\frac{1}{L}\sum_{i=1}^L \|x_i - \bar{x}\|^{2q}\right)^{1/q}$ is constant across
  all $q \in [1, \infty]$. Existence holds unconditionally
  (`exists_centroidMomentRadSq_eq_listChebyshevRadSq`), literal uniqueness is disproved on
  non-degenerate $L = 2$ lists (`not_unique_centroidMomentRadSq_fin2`), and uniqueness is proved
  under the sharp condition that $\|x_i - \bar{x}\|$ is not constant in $i$
  (`existsUnique_centroidMomentRadSq_eq_of_nonconstant_dist`). Documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Convexity Filter Metric Real Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Variational Characterization of the Centroid and Average Squared Radius -/

section AverageRadiusRepresentations

/-- Weighted variance decomposition: for weights $z : \mathrm{Fin}\,L \to \mathbb{R}$ with
$\sum_{i=1}^L z_i = 1$, setting $y_z = \sum_{i=1}^L z_i x_i$, every $y \in \mathbb{R}^n$ satisfies
$$\sum_{i=1}^L z_i \|x_i - y\|^2 = \sum_{i=1}^L z_i \|x_i - y_z\|^2 + \|y - y_z\|^2.$$ -/
theorem sum_mul_norm_sub_sq_eq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n))
    {z : Fin L → ℝ} (hz : ∑ i : Fin L, z i = 1) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin L, z i * ‖x i - y‖ ^ 2 =
      (∑ i : Fin L, z i * ‖x i - ∑ j : Fin L, z j • x j‖ ^ 2) +
        ‖y - ∑ j : Fin L, z j • x j‖ ^ 2 := by
  let yz : EuclideanSpace ℝ (Fin n) := ∑ j : Fin L, z j • x j
  have hsum_zero : ∑ i : Fin L, z i • (x i - yz) = 0 := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hz, one_smul]
    exact sub_self yz
  have hterm : ∀ i : Fin L, z i * ‖x i - y‖ ^ 2 =
      z i * ‖x i - yz‖ ^ 2 - 2 * inner ℝ (z i • (x i - yz)) (y - yz) +
        z i * ‖y - yz‖ ^ 2 := fun i ↦ by
    rw [show x i - y = (x i - yz) - (y - yz) by abel, norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, one_mul,
    ← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero, sub_zero]

/-- Specializing `sum_mul_norm_sub_sq_eq` to $y = 0$: for $\sum_i z_i = 1$,
$$\sum_{i=1}^L z_i \left\|x_i - \sum_{j=1}^L z_j x_j\right\|^2 =
  \sum_{i=1}^L z_i \|x_i\|^2 - \left\|\sum_{j=1}^L z_j x_j\right\|^2.$$ -/
theorem sum_mul_norm_sub_barycenter_sq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n))
    {z : Fin L → ℝ} (hz : ∑ i : Fin L, z i = 1) :
    ∑ i : Fin L, z i * ‖x i - ∑ j : Fin L, z j • x j‖ ^ 2 =
      (∑ i : Fin L, z i * ‖x i‖ ^ 2) - ‖∑ j : Fin L, z j • x j‖ ^ 2 := by
  have h := sum_mul_norm_sub_sq_eq x hz 0
  simp only [sub_zero, zero_sub, norm_neg] at h
  linarith

/-- **Remark
(`\eqref{eqn:before-interchange}`–`\eqref{eqn:relax-formula}`):**
For $L > 0$,
$\frac{1}{L}\sum_{i=1}^L \|x_i - y\|^2 = \overline{\mathrm{rad}}^2(x) + \|y - \bar{x}\|^2$. -/
theorem avgSqDist_eq_listAvgRadSq_add_norm_sq {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    (L : ℝ)⁻¹ * (∑ i : Fin L, ‖x i - y‖ ^ 2) =
      listAvgRadSq x + ‖y - listCentroid x‖ ^ 2 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let z : Fin L → ℝ := fun _ ↦ (L : ℝ)⁻¹
  have hz : ∑ i : Fin L, z i = 1 := by
    simp [z, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hL_pos.ne']
  have hyz : (∑ j : Fin L, z j • x j) = listCentroid x := by
    simp [z, listCentroid_def, Finset.smul_sum]
  have h := sum_mul_norm_sub_sq_eq x hz y
  rw [hyz] at h
  simpa [z, listAvgRadSq_def, Finset.mul_sum] using h

/-- **Variational characterization of `listAvgRadSq`:**
for $L > 0$,
$\overline{\mathrm{rad}}^2(x) = \inf_{y \in \mathbb{R}^n} \frac{1}{L}\sum_{i=1}^L \|x_i - y\|^2$,
uniquely minimized at $y = \bar{x}$. -/
theorem listAvgRadSq_eq_iInf_avgSqDist {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x =
      ⨅ y : EuclideanSpace ℝ (Fin n), (L : ℝ)⁻¹ * ∑ i : Fin L, ‖x i - y‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun y ↦ ?_
    rw [avgSqDist_eq_listAvgRadSq_add_norm_sq hL x y]
    linarith [sq_nonneg ‖y - listCentroid x‖]
  · refine (ciInf_le ⟨0, ?_⟩ (listCentroid x)).trans_eq ?_
    · rintro _ ⟨y, rfl⟩
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [avgSqDist_eq_listAvgRadSq_add_norm_sq hL x (listCentroid x), sub_self, norm_zero]
      ring

/-- **Theorem , Average Radius Part (1) (`\eqref{eqn:avg-rad-alternative}`):**
$$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) =
  \frac{1}{L}\sum_{i=1}^L \|x_i\|^2 - \|\bar{x}\|^2$$
for $L > 0$. -/
theorem listAvgRadSq_eq_mean_norm_sq_sub_centroid_norm_sq {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x = ((L : ℝ)⁻¹ * ∑ i : Fin L, ‖x i‖ ^ 2) - ‖listCentroid x‖ ^ 2 := by
  have h := avgSqDist_eq_listAvgRadSq_add_norm_sq hL x 0
  simp only [sub_zero, zero_sub, norm_neg] at h
  linarith

/-- **Theorem , Average Radius Part (2)
(`\eqref{eqn:avg-rad-formula-pw-corr}`):**
$$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) =
  \frac{L - 1}{L^2}\sum_{i=1}^L \|x_i\|^2 -
  \frac{1}{L^2}\sum_{i \in [L]} \sum_{j \in [L] \setminus \{i\}} \langle x_i, x_j \rangle.$$ -/
theorem listAvgRadSq_eq_pairwise_inner {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x =
      (((L : ℝ) - 1) / (L : ℝ) ^ 2) * (∑ i : Fin L, ‖x i‖ ^ 2) -
        ((L : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (x j) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [listAvgRadSq_eq_mean_norm_sq_sub_centroid_norm_sq hL]
  have hcent_sq : ‖listCentroid x‖ ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ i : Fin L, ∑ j : Fin L, inner ℝ (x i) (x j) := by
    rw [listCentroid_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL_pos, mul_pow,
      inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact inner_sum (𝕜 := ℝ) Finset.univ x (x i)
  have hsplit : (∑ i : Fin L, ∑ j : Fin L, inner ℝ (x i) (x j)) =
      (∑ i : Fin L, ‖x i‖ ^ 2) +
        ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
  rw [hcent_sq, hsplit]
  field_simp [hL_pos.ne']
  ring

/-- **Theorem , Average Radius Part (3) (`\eqref{eqn:avg-rad-pw-dist}`):**
$$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) =
  \frac{1}{2 L^2} \sum_{i \in [L]} \sum_{j \in [L] \setminus \{i\}} \|x_i - x_j\|^2.$$ -/
theorem listAvgRadSq_eq_pairwise_dist_sq {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x =
      (2 * (L : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
  by_cases hL : 0 < L
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    rw [listAvgRadSq_eq_pairwise_inner hL]
    have hexpand : (∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2) =
        2 * ((L : ℝ) - 1) * (∑ i : Fin L, ‖x i‖ ^ 2) -
          2 * ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (x j) := by
      have hfull : (∑ i : Fin L, ∑ j : Fin L, ‖x i - x j‖ ^ 2) =
          ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, ‖x i - x j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, sq, zero_mul,
          zero_add]
      have hfull_inner : (∑ i : Fin L, ∑ j : Fin L, inner ℝ (x i) (x j)) =
          (∑ i : Fin L, ‖x i‖ ^ 2) +
            ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (x j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
      have hfull_expand : (∑ i : Fin L, ∑ j : Fin L, ‖x i - x j‖ ^ 2) =
          2 * (L : ℝ) * (∑ i : Fin L, ‖x i‖ ^ 2) -
            2 * ∑ i : Fin L, ∑ j : Fin L, inner ℝ (x i) (x j) := by
        simp_rw [norm_sub_sq_real]
        have hs1 : (∑ i : Fin L, ∑ j : Fin L,
            (‖x i‖ ^ 2 - 2 * inner ℝ (x i) (x j) + ‖x j‖ ^ 2)) =
            (∑ i : Fin L, ∑ _ : Fin L, ‖x i‖ ^ 2) -
              2 * (∑ i : Fin L, ∑ j : Fin L, inner ℝ (x i) (x j)) +
              (∑ _ : Fin L, ∑ j : Fin L, ‖x j‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hs1]
        have hc1 : (∑ i : Fin L, ∑ _ : Fin L, ‖x i‖ ^ 2) = (L : ℝ) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        have hc2 : (∑ _ : Fin L, ∑ j : Fin L, ‖x j‖ ^ 2) = (L : ℝ) * ∑ i : Fin L, ‖x i‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      linarith
    rw [hexpand]
    field_simp [hL_pos.ne']
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0
    rw [listAvgRadSq_def]
    simp

/-- Equivalent double-sum form over all pairs $(i, j) \in [L]^2$ (since diagonal terms vanish). -/
theorem listAvgRadSq_eq_full_pairwise_dist_sq {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listAvgRadSq x =
      (2 * (L : ℝ) ^ 2)⁻¹ * ∑ i : Fin L, ∑ j : Fin L, ‖x i - x j‖ ^ 2 := by
  rw [listAvgRadSq_eq_pairwise_dist_sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, sq, zero_mul, zero_add]

/-- **Spherical specialization (`\eqref{eqn:avg-rad-spherical-formula}`):**
if $\|x_i\| = \sqrt{nP}$ for all $i \in [L]$ ($L > 0$, $P \ge 0$), then
$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) = nP - \|\bar{x}\|^2$. -/
theorem listAvgRadSq_of_norm_eq_sqrt {n L : ℕ} (hL : 0 < L) {P : ℝ} (hP : 0 ≤ P)
    {x : Fin L → EuclideanSpace ℝ (Fin n)}
    (hnorm : ∀ i : Fin L, ‖x i‖ = Real.sqrt (n * P)) :
    listAvgRadSq x = n * P - ‖listCentroid x‖ ^ 2 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnP : 0 ≤ (n : ℝ) * P := mul_nonneg (Nat.cast_nonneg n) hP
  rw [listAvgRadSq_eq_mean_norm_sq_sub_centroid_norm_sq hL]
  have hsq : ∀ i : Fin L, ‖x i‖ ^ 2 = n * P := fun i ↦ by
    rw [hnorm i, Real.sq_sqrt hnP]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]

/-- **Spherical pairwise-correlation specialization
(`\eqref{eqn:avg-rad-spherical-formula-pw-corr}`):**
if $\|x_i\| = \sqrt{nP}$ for all $i \in [L]$ ($L > 0$, $P \ge 0$), then
$\overline{\mathrm{rad}}^2(x_1, \dots, x_L) = \frac{L - 1}{L} nP -
  \frac{1}{L^2} \sum_{i \ne j} \langle x_i, x_j \rangle$. -/
theorem listAvgRadSq_eq_pairwise_inner_of_norm_eq_sqrt {n L : ℕ} (hL : 0 < L)
    {P : ℝ} (hP : 0 ≤ P) {x : Fin L → EuclideanSpace ℝ (Fin n)}
    (hnorm : ∀ i : Fin L, ‖x i‖ = Real.sqrt (n * P)) :
    listAvgRadSq x =
      (((L : ℝ) - 1) / (L : ℝ)) * (n * P) -
        ((L : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin L, ∑ j ∈ Finset.univ.erase i, inner ℝ (x i) (x j) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnP : 0 ≤ (n : ℝ) * P := mul_nonneg (Nat.cast_nonneg n) hP
  rw [listAvgRadSq_eq_pairwise_inner hL]
  have hsq : ∀ i : Fin L, ‖x i‖ ^ 2 = n * P := fun i ↦ by
    rw [hnorm i, Real.sq_sqrt hnP]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  field_simp [hL_pos.ne']

end AverageRadiusRepresentations

/-! ### 2. Chebyshev Radius Part (1): Simplex Minimax Representation -/

section ChebyshevSimplex

/-- Simplex-weighted barycenter $y_z = \sum_{i=1}^L z_i x_i$ (`\eqref{eqn:cheb-rad-interchange}`)
for $z \in \Delta_L = \mathrm{StdSimplex}\,\mathbb{R}\,(\mathrm{Fin}\,L)$. -/
def simplexBarycenter {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n))
    (z : StdSimplex ℝ (Fin L)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin L, z.weights i • x i

/-- Simplex-weighted variance objective
$\Phi_x(z) = \sum_{i=1}^L z_i \|x_i - y_z\|^2$ (`\eqref{eqn:cheb-rad-interchange}`). -/
def simplexVarObjective {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n))
    (z : StdSimplex ℝ (Fin L)) : ℝ :=
  ∑ i : Fin L, z.weights i * ‖x i - simplexBarycenter x z‖ ^ 2

/-- Second-moment identity for `simplexVarObjective`:
$\Phi_x(z) = \sum_{i=1}^L z_i \|x_i\|^2 - \|y_z\|^2$. -/
theorem simplexVarObjective_eq_sub_norm_sq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n))
    (z : StdSimplex ℝ (Fin L)) :
    simplexVarObjective x z =
      (∑ i : Fin L, z.weights i * ‖x i‖ ^ 2) - ‖simplexBarycenter x z‖ ^ 2 :=
  sum_mul_norm_sub_barycenter_sq x z.total_of_fintype

/-- Every $z \in \Delta_L$ gives a lower bound $\Phi_x(z) \le \mathrm{rad}^2(x_1, \dots, x_L)$
whenever $L > 0$. -/
theorem simplexVarObjective_le_listChebyshevRadSq {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (z : StdSimplex ℝ (Fin L)) :
    simplexVarObjective x z ≤ listChebyshevRadSq x := by
  obtain ⟨y, hy, _⟩ := exists_chebyshevCenter hL x
  have hdecomp := sum_mul_norm_sub_sq_eq x z.total_of_fintype y
  have hle : simplexVarObjective x z ≤ ∑ i : Fin L, z.weights i * ‖x i - y‖ ^ 2 := by
    dsimp only [simplexVarObjective, simplexBarycenter]
    linarith [sq_nonneg ‖y - ∑ j : Fin L, z.weights j • x j‖]
  refine hle.trans ?_
  calc ∑ i : Fin L, z.weights i * ‖x i - y‖ ^ 2
    _ ≤ ∑ i : Fin L, z.weights i * listChebyshevRadSq x :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i) (z.weights_nonneg i)
    _ = (∑ i : Fin L, z.weights i) * listChebyshevRadSq x := (Finset.sum_mul _ _ _).symm
    _ = listChebyshevRadSq x := by rw [z.total_of_fintype, one_mul]

/-- KKT / Hilbert-projection optimality of a Chebyshev center via
`Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet`: for $L > 0$, if $y^*$ attains
`listChebyshevRadSq x`, then $y^*$ is a convex combination of active points
$\{x_i \mid \|x_i - y^*\|^2 = \mathrm{rad}^2(x)\}$. -/
private lemma chebyshevCenter_mem_convexHull_active {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy_le : ∀ i : Fin L, ‖x i - y‖ ^ 2 ≤ listChebyshevRadSq x) :
    ∃ z : StdSimplex ℝ (Fin L),
      simplexBarycenter x z = y ∧
        ∀ i : Fin L, z.weights i ≠ 0 → ‖x i - y‖ ^ 2 = listChebyshevRadSq x := by
  classical
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let R := listChebyshevRadSq x
  let r := Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (Set.range x)
  have hr_nn : 0 ≤ r := Metric.seminormChebyshevRadius_nonneg _ _
  have hR_eq : R = r ^ 2 := listChebyshevRadSq_eq_seminormChebyshevRadius_sq x
  have hy_rad : Metric.circumradius (Set.range x) y = r := by
    refine le_antisymm ?_ ?_
    · refine Metric.circumradius_le (Set.range_nonempty x) ?_
      rintro _ ⟨i, rfl⟩
      rw [dist_comm, dist_eq_norm]
      have h1 : ‖x i - y‖ ^ 2 ≤ r ^ 2 := hR_eq ▸ hy_le i
      exact le_of_sq_le_sq h1 hr_nn
    · rw [← Metric.seminormEccentricity_normSeminorm (Set.range x) y]
      exact Metric.seminormChebyshevRadius_le_seminormEccentricity _ _ _
  have hy_circ : Metric.IsCircumcenter (Set.range x) y := by
    rw [← Metric.mem_chebyshevCenters_normSeminorm_iff_isCircumcenter
        (Set.finite_range x).isBounded,
      Metric.mem_chebyshevCenters_iff_seminormEccentricity_eq _ (Set.finite_range x).isCompact,
      Metric.seminormEccentricity_normSeminorm, hy_rad]
  have hy_mem : y ∈ convexHull ℝ (Metric.circumcenterContactSet (Set.range x) y) :=
    (Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet (Set.range_nonempty x)
      (Set.finite_range x).isCompact).mp hy_circ
  let A : Finset (Fin L) := Finset.univ.filter fun i ↦ ‖x i - y‖ ^ 2 = R
  let T : Finset (EuclideanSpace ℝ (Fin n)) := A.image x
  have hcontact : Metric.circumcenterContactSet (Set.range x) y = (T : Set _) := by
    ext a
    simp only [Metric.mem_circumcenterContactSet, Set.mem_range, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, A]
    constructor
    · rintro ⟨⟨i, rfl⟩, hd⟩
      refine ⟨i, ?_, rfl⟩
      rw [dist_comm, dist_eq_norm, hy_rad] at hd
      rw [hR_eq, hd]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_norm, hy_rad]
      have hsq : ‖x i - y‖ ^ 2 = r ^ 2 := hR_eq ▸ hi
      exact (sq_eq_sq₀ (norm_nonneg _) hr_nn).mp hsq
  rw [hcontact, Finset.mem_convexHull'] at hy_mem
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hy_mem
  have hpre : ∀ u : T, ∃ i ∈ A, x i = u.1 := fun u ↦ Finset.mem_image.mp u.2
  let pick : T → Fin L := fun u ↦ Classical.choose (hpre u)
  have hpick_mem : ∀ u : T, pick u ∈ A := fun u ↦ (Classical.choose_spec (hpre u)).1
  have hpick_eq : ∀ u : T, x (pick u) = u.1 := fun u ↦ (Classical.choose_spec (hpre u)).2
  let zfun : Fin L → ℝ := ∑ u : T, Pi.single (pick u) (w u.1)
  have hz_apply : ∀ i : Fin L, zfun i = ∑ u : T, (Pi.single (pick u) (w u.1) : Fin L → ℝ) i :=
    fun i ↦ Finset.sum_apply i Finset.univ _
  have hz_nn : ∀ i : Fin L, 0 ≤ zfun i := fun i ↦ by
    rw [hz_apply]
    refine Finset.sum_nonneg fun u _ ↦ ?_
    by_cases hi : i = pick u
    · subst hi
      simpa using hw_nn u.1 u.2
    · simp [Pi.single_eq_of_ne hi]
  have hz_sum : ∑ i : Fin L, zfun i = 1 := by
    simp_rw [hz_apply]
    rw [Finset.sum_comm]
    have hsingle_sum : ∀ u : T,
        (∑ i : Fin L, (Pi.single (pick u) (w u.1) : Fin L → ℝ) i) = w u.1 := fun u ↦ by
      simp
    simp_rw [hsingle_sum]
    rw [← Finset.sum_attach T w] at hw_sum
    simpa using hw_sum
  let z : StdSimplex ℝ (Fin L) :=
    { weights := Finsupp.equivFunOnFinite.symm zfun
      nonneg := fun i ↦ by simpa using hz_nn i
      total := by simpa [Finsupp.sum_fintype] using hz_sum }
  have hz_w : ∀ i : Fin L, z.weights i = zfun i := fun _ ↦ rfl
  have hz_bary : simplexBarycenter x z = y := by
    dsimp only [simplexBarycenter]
    simp_rw [hz_w, hz_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    have hterm : ∀ u : T,
        (∑ i : Fin L, (Pi.single (pick u) (w u.1) : Fin L → ℝ) i • x i) = w u.1 • u.1 :=
      fun u ↦ by
        rw [Fintype.sum_eq_single (pick u) fun i hi ↦ by simp [Pi.single_eq_of_ne hi]]
        simp [hpick_eq u]
    simp_rw [hterm]
    rw [← Finset.sum_attach T (fun u ↦ w u • u)] at hw_eq
    simpa using hw_eq
  have hz_supp : ∀ i : Fin L, z.weights i ≠ 0 → ‖x i - y‖ ^ 2 = R := fun i hzi ↦ by
    rw [hz_w, hz_apply] at hzi
    obtain ⟨u, _, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzi
    have hip : i = pick u := by
      by_contra hne
      exact hu_ne (by simp [Pi.single_eq_of_ne hne])
    subst hip
    exact (Finset.mem_filter.mp (hpick_mem u)).2
  exact ⟨z, hz_bary, hz_supp⟩

/-- Attainment of `simplexVarObjective` on `StdSimplex ℝ (Fin L)` at `listChebyshevRadSq x`
(`L > 0`). -/
theorem exists_stdSimplex_eq_listChebyshevRadSq {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∃ z : StdSimplex ℝ (Fin L), simplexVarObjective x z = listChebyshevRadSq x := by
  obtain ⟨y, hy_le, _⟩ := exists_chebyshevCenter hL x
  obtain ⟨z, hz_bary, hz_active⟩ := chebyshevCenter_mem_convexHull_active hL x hy_le
  refine ⟨z, ?_⟩
  dsimp only [simplexVarObjective]
  rw [hz_bary]
  have hterm : ∀ i : Fin L, z.weights i * ‖x i - y‖ ^ 2 =
      z.weights i * listChebyshevRadSq x := fun i ↦ by
    by_cases hzi : z.weights i = 0
    · simp [hzi]
    · rw [hz_active i hzi]
  simp_rw [hterm, ← Finset.sum_mul, z.total_of_fintype, one_mul]

/-- **Theorem , Chebyshev Radius Part (1)
(`\eqref{eqn:cheb-rad-interchange}`):**
For $L > 0$ (including every $L \ge 2$),
$$\mathrm{rad}^2(x_1, \dots, x_L) =
  \sup_{z \in \Delta_L} \sum_{i=1}^L z_i \left\|x_i - \sum_{j=1}^L z_j x_j\right\|^2,$$
where $\Delta_L = \mathrm{StdSimplex}\,\mathbb{R}\,(\mathrm{Fin}\,L)$. -/
theorem listChebyshevRadSq_eq_iSup_stdSimplex {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq x = ⨆ z : StdSimplex ℝ (Fin L), simplexVarObjective x z := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  obtain ⟨z₀, hz₀_eq⟩ := exists_stdSimplex_eq_listChebyshevRadSq hL x
  have hbdd : BddAbove (range (simplexVarObjective x)) :=
    ⟨listChebyshevRadSq x, by
      rintro _ ⟨z, rfl⟩
      exact simplexVarObjective_le_listChebyshevRadSq hL x z⟩
  refine le_antisymm ?_ ?_
  · rw [← hz₀_eq]
    exact le_ciSup hbdd z₀
  · exact ciSup_le (simplexVarObjective_le_listChebyshevRadSq hL x)

/-- **Remark (`multipack-ppp-journal-mod2.tex:809–814`), Part (1)**:
A circumscribed sphere passing through every point of an $L$-list need not exist. For every
$n \ge 1$, the three distinct collinear points $x = (0, e_0, 2e_0)$ in $\mathbb{R}^n$ admit no
sphere centered at any $y \in \mathbb{R}^n$ passing through all three points. -/
theorem exists_no_circumsphere {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin n), Function.Injective x ∧
      ¬ ∃ (y : EuclideanSpace ℝ (Fin n)) (r : ℝ), ∀ i : Fin 3, dist (x i) y = r := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x : Fin 3 → EuclideanSpace ℝ (Fin n) := ![0, e₀, (2 : ℝ) • e₀]
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    have h0 : x i ⟨0, hn⟩ = x j ⟨0, hn⟩ := congrArg (fun v ↦ v ⟨0, hn⟩) hij
    fin_cases i <;> fin_cases j <;> simp [x, e₀] at h0 ⊢
  · rintro ⟨y, r, hr⟩
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ = r := by
      simpa [x, dist_eq_norm] using hr 0
    have h1 : ‖e₀ - y‖ = r := by
      simpa [x, dist_eq_norm] using hr 1
    have h2 : ‖(2 : ℝ) • e₀ - y‖ = r := by
      simpa [x, dist_eq_norm] using hr 2
    have hid : ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2 + ‖(2 : ℝ) • e₀ - y‖ ^ 2 =
        2 * ‖e₀ - y‖ ^ 2 + 2 * ‖e₀‖ ^ 2 := by
      rw [zero_sub, norm_neg, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left,
        norm_smul, Real.norm_of_nonneg zero_le_two]
      ring
    rw [h0, h1, h2, he₀_norm] at hid
    linarith

/-- **Remark (`multipack-ppp-journal-mod2.tex:809–814`), Part (2)**:
Even when a circumscribed sphere of an $L$-list exists, it need not be the smallest enclosing
ball. For every $n \ge 2$, the three distinct points
$x = (-4 e_0 + 3 e_1,\, 4 e_0 + 3 e_1,\, 5 e_1)$ in $\mathbb{R}^n$ admit a circumscribed sphere
(centered at $0$ of radius $5$), yet every circumscribed sphere satisfies
`listChebyshevRadSq x ≤ 16 < 25 ≤ r_c ^ 2`. -/
theorem exists_circumsphere_strictly_larger_than_chebyshevRadSq {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin n), Function.Injective x ∧
      (∃ (y_c : EuclideanSpace ℝ (Fin n)) (r_c : ℝ),
        ∀ i : Fin 3, dist (x i) y_c = r_c) ∧
      (∀ (y_c : EuclideanSpace ℝ (Fin n)) (r_c : ℝ),
        (∀ i : Fin 3, dist (x i) y_c = r_c) → listChebyshevRadSq x < r_c ^ 2) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ (1 : ℝ)
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he_orth : inner ℝ e₀ e₁ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁, hi_ne]
  let x : Fin 3 → EuclideanSpace ℝ (Fin n) := fun k ↦
    if k = 0 then (-4 : ℝ) • e₀ + (3 : ℝ) • e₁
    else if k = 1 then (4 : ℝ) • e₀ + (3 : ℝ) • e₁
    else (5 : ℝ) • e₁
  have hx0_def : x 0 = (-4 : ℝ) • e₀ + (3 : ℝ) • e₁ := by simp [x]
  have hx1_def : x 1 = (4 : ℝ) • e₀ + (3 : ℝ) • e₁ := by simp [x]
  have hx2_def : x 2 = (5 : ℝ) • e₁ := by simp [x]
  have hinj : Function.Injective x := by
    intro i j hij
    have h0 : x i i₀ = x j i₀ := congrArg (fun v ↦ v i₀) hij
    fin_cases i <;> fin_cases j <;> simp [x, e₀, e₁, hi_ne] at h0 ⊢
    all_goals linarith
  have hnorm_ab : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₀_norm, he₁_norm, real_inner_smul_left, real_inner_smul_right, he_orth]
    simp [sq_abs]
  have hex : ∃ (y_c : EuclideanSpace ℝ (Fin n)) (r_c : ℝ),
      ∀ i : Fin 3, dist (x i) y_c = r_c := by
    refine ⟨0, 5, fun i ↦ ?_⟩
    rw [dist_zero_right]
    have hsq : ‖x i‖ ^ 2 = (5 : ℝ) ^ 2 := by
      fin_cases i
      · change ‖x 0‖ ^ 2 = _; rw [hx0_def, hnorm_ab]; norm_num
      · change ‖x 1‖ ^ 2 = _; rw [hx1_def, hnorm_ab]; norm_num
      · change ‖x 2‖ ^ 2 = _; rw [hx2_def, norm_smul, Real.norm_eq_abs, he₁_norm]; norm_num
    nlinarith [norm_nonneg (x i)]
  have hcheb_le : listChebyshevRadSq x ≤ 16 := by
    refine listChebyshevRadSq_le_of_forall_le (by norm_num) ((3 : ℝ) • e₁) fun i ↦ ?_
    fin_cases i
    · change ‖x 0 - (3 : ℝ) • e₁‖ ^ 2 ≤ 16
      rw [hx0_def, show (-4 : ℝ) • e₀ + (3 : ℝ) • e₁ - (3 : ℝ) • e₁ = (-4 : ℝ) • e₀ by module,
        norm_smul, Real.norm_eq_abs, he₀_norm]; norm_num
    · change ‖x 1 - (3 : ℝ) • e₁‖ ^ 2 ≤ 16
      rw [hx1_def, show (4 : ℝ) • e₀ + (3 : ℝ) • e₁ - (3 : ℝ) • e₁ = (4 : ℝ) • e₀ by module,
        norm_smul, Real.norm_eq_abs, he₀_norm]; norm_num
    · change ‖x 2 - (3 : ℝ) • e₁‖ ^ 2 ≤ 16
      rw [hx2_def, show (5 : ℝ) • e₁ - (3 : ℝ) • e₁ = (2 : ℝ) • e₁ by module,
        norm_smul, Real.norm_eq_abs, he₁_norm]; norm_num
  refine ⟨x, hinj, hex, fun y_c r_c hr ↦ ?_⟩
  have hsq : ∀ i : Fin 3, ‖x i - y_c‖ ^ 2 = r_c ^ 2 := fun i ↦ by
    rw [← dist_eq_norm, hr i]
  have h01 := (hsq 0).trans (hsq 1).symm
  have h12 := (hsq 1).trans (hsq 2).symm
  have hx0 : ‖x 0 - y_c‖ ^ 2 =
      25 - 2 * ((-4 : ℝ) * inner ℝ e₀ y_c + (3 : ℝ) * inner ℝ e₁ y_c) + ‖y_c‖ ^ 2 := by
    rw [hx0_def, norm_sub_sq_real, hnorm_ab (-4) 3, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]; ring
  have hx1 : ‖x 1 - y_c‖ ^ 2 =
      25 - 2 * ((4 : ℝ) * inner ℝ e₀ y_c + (3 : ℝ) * inner ℝ e₁ y_c) + ‖y_c‖ ^ 2 := by
    rw [hx1_def, norm_sub_sq_real, hnorm_ab 4 3, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]; ring
  have hx2 : ‖x 2 - y_c‖ ^ 2 = 25 - 2 * ((5 : ℝ) * inner ℝ e₁ y_c) + ‖y_c‖ ^ 2 := by
    rw [hx2_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he₁_norm,
      real_inner_smul_left]; ring
  have h_e0_y : inner ℝ e₀ y_c = 0 := by linarith
  have h_e1_y : inner ℝ e₁ y_c = 0 := by linarith
  have hx2_val : r_c ^ 2 = 25 + ‖y_c‖ ^ 2 := by linarith [hsq 2]
  linarith [sq_nonneg ‖y_c‖]

/-- **Remark (`multipack-ppp-journal-mod2.tex:809–814`), Part (3)**:
For every $L > 0$ and $x : \mathrm{Fin}\,L \to \mathbb{R}^n$, the smallest enclosing ball of $x$
is always the circumscribed ball (in fact, minimal enclosing ball with every subset point on its
boundary) of a nonempty subset $S \subseteq \mathrm{Fin}\,L$, with center $y$ lying in
$\mathrm{conv}(x(S))$. -/
theorem exists_subset_circumsphere_eq_chebyshevBall {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin L)),
      S.Nonempty ∧
      (∀ i : Fin L, dist (x i) y ≤ Real.sqrt (listChebyshevRadSq x)) ∧
      (∀ i ∈ S, dist (x i) y = Real.sqrt (listChebyshevRadSq x)) ∧
      y ∈ convexHull ℝ (x '' (S : Set (Fin L))) ∧
      finsetChebyshevRadSq (S.image x) = listChebyshevRadSq x := by
  classical
  obtain ⟨y, hy_le, _⟩ := exists_chebyshevCenter hL x
  obtain ⟨z, hz_bary, hz_active⟩ := chebyshevCenter_mem_convexHull_active hL x hy_le
  let S : Finset (Fin L) := Finset.univ.filter fun i ↦ z.weights i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hz0 : ∀ i : Fin L, z.weights i = 0 := fun i ↦ by
      by_contra hne
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [h_empty] at hi
      exact Finset.notMem_empty i hi
    have hsum : ∑ i : Fin L, z.weights i = 0 := Finset.sum_eq_zero fun i _ ↦ hz0 i
    linarith [z.total_of_fintype]
  have hrad_nn : 0 ≤ listChebyshevRadSq x := listChebyshevRadSq_nonneg x
  have hle_dist : ∀ i : Fin L, dist (x i) y ≤ Real.sqrt (listChebyshevRadSq x) := fun i ↦ by
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hy_le i)
  have heq_dist : ∀ i ∈ S, dist (x i) y = Real.sqrt (listChebyshevRadSq x) := fun i hi ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x i - y)),
      hz_active i (Finset.mem_filter.mp hi).2]
  let T : Finset (EuclideanSpace ℝ (Fin n)) := S.image x
  have himg : x '' (S : Set (Fin L)) = (T : Set (EuclideanSpace ℝ (Fin n))) := by simp [T]
  have hy_conv : y ∈ convexHull ℝ (x '' (S : Set (Fin L))) := by
    rw [himg, Finset.mem_convexHull']
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ∑ i ∈ S with x i = u, z.weights i
    refine ⟨w, fun u _ ↦ Finset.sum_nonneg fun i _ ↦ z.weights_nonneg i, ?_, ?_⟩
    · have hpart : ∑ u ∈ T, w u = ∑ i ∈ S, z.weights i := by
        simp only [w, T]
        exact Finset.sum_fiberwise_of_maps_to
          (fun i hi ↦ Finset.mem_image_of_mem x hi) z.weights
      have hS_sum : ∑ i ∈ S, z.weights i = ∑ i : Fin L, z.weights i := by
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
        by_contra hne
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hpart, hS_sum, z.total_of_fintype]
    · have hpart_v : ∑ u ∈ T, w u • u = ∑ i ∈ S, z.weights i • x i := by
        simp only [w, T]
        have hterm : ∀ u ∈ T,
            (∑ i ∈ S with x i = u, z.weights i) • u =
              ∑ i ∈ S with x i = u, z.weights i • x i := fun u _ ↦ by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hterm]
        exact Finset.sum_fiberwise_of_maps_to
          (fun i hi ↦ Finset.mem_image_of_mem x hi) (fun i ↦ z.weights i • x i)
      have hS_sum_v : ∑ i ∈ S, z.weights i • x i = ∑ i : Fin L, z.weights i • x i := by
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
        have hz0 : z.weights i = 0 := by
          by_contra hne
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [hz0, zero_smul]
      rw [hpart_v, hS_sum_v]
      exact hz_bary
  have hfin_eq : finsetChebyshevRadSq (S.image x) = listChebyshevRadSq x := by
    let eT : Fin T.card ≃ T := T.equivFin.symm
    let xT : Fin T.card → EuclideanSpace ℝ (Fin n) := fun i ↦ (eT i : EuclideanSpace ℝ (Fin n))
    have hxT_range : Set.range xT = x '' (S : Set (Fin L)) := by
      ext u
      simp only [Set.mem_range, xT, eT, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.mem_image.mp (T.equivFin.symm i).2
      · rintro ⟨j, hjS, rfl⟩
        exact ⟨T.equivFin ⟨x j, Finset.mem_image_of_mem x hjS⟩, by simp⟩
    let A : Set (EuclideanSpace ℝ (Fin n)) := x '' (S : Set (Fin L))
    have hA_ne : A.Nonempty := hS_ne.to_set.image x
    have hA_comp : IsCompact A := (S.finite_toSet.image x).isCompact
    have hy_cr : Metric.circumradius A y = Real.sqrt (listChebyshevRadSq x) := by
      obtain ⟨i₀, hi₀S⟩ := hS_ne
      refine le_antisymm ?_ ?_
      · refine Metric.circumradius_le hA_ne ?_
        rintro _ ⟨i, hiS, rfl⟩
        rw [dist_comm, heq_dist i hiS]
      · rw [← heq_dist i₀ hi₀S, dist_comm]
        exact Metric.dist_le_circumradius hA_comp.isBounded ⟨i₀, hi₀S, rfl⟩ y
    have hA_contact : Metric.circumcenterContactSet A y = A := by
      ext a
      simp only [Metric.mem_circumcenterContactSet]
      refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
      rcases ha with ⟨i, hiS, rfl⟩
      rw [dist_comm, heq_dist i hiS, hy_cr]
    have hy_cheb : y ∈ Metric.chebyshevCenters (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) A := by
      rw [Metric.mem_chebyshevCenters_normSeminorm_iff_mem_convexHull_circumcenterContactSet
        hA_ne hA_comp, hA_contact]
      exact hy_conv
    have hsem_eq : Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) A =
        Real.sqrt (listChebyshevRadSq x) := by
      rw [← hy_cr, ← Metric.seminormEccentricity_normSeminorm A y]
      exact ((Metric.mem_chebyshevCenters_iff_seminormEccentricity_eq
        (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) hA_comp).1 hy_cheb).symm
    rw [finsetChebyshevRadSq_eq_of_equiv (S.image x) eT,
      listChebyshevRadSq_eq_seminormChebyshevRadius_sq]
    change Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n)))
        (Set.range xT) ^ 2 = _
    rw [hxT_range]
    change Metric.seminormChebyshevRadius (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) A ^ 2 = _
    rw [hsem_eq, Real.sq_sqrt hrad_nn]
  exact ⟨y, S, hS_ne, hle_dist, heq_dist, hy_conv, hfin_eq⟩

end ChebyshevSimplex

/-! ### 3. Chebyshev Radius Part (2): Higher-Order $p$-Relaxations (`\eqref{eqn:rad-p}`) -/

section ChebyshevRadP

/-- The **$p$-th order relaxation** ( Chebyshev part 2, `\eqref{eqn:rad-p}`)
$$\mathrm{rad}^{(p)}(x_1, \dots, x_L) =
  \left(\inf_{y \in \mathbb{R}^n} \frac{1}{L}\sum_{i=1}^L \|x_i - y\|^{2p}\right)^{1/p}.$$ -/
def listRadP (p : ℝ) {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⨅ y : EuclideanSpace ℝ (Fin n), (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p) ^ p⁻¹

/-- Definitional unfolding of `listRadP`. -/
theorem listRadP_def (p : ℝ) {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listRadP p x =
      (⨅ y : EuclideanSpace ℝ (Fin n),
        (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p) ^ p⁻¹ := by rfl

/-- At $p = 1$, $\mathrm{rad}^{(1)}(x) = \overline{\mathrm{rad}}^2(x)$ ($L > 0$, line 1078). -/
@[simp]
theorem listRadP_one {n L : ℕ} (hL : 0 < L) (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listRadP 1 x = listAvgRadSq x := by
  rw [listRadP_def, inv_one, Real.rpow_one, listAvgRadSq_eq_iInf_avgSqDist hL]
  simp_rw [Real.rpow_one]

/-- Attainment of the inner minimization in `listRadP p x` for $L > 0$ and $p \ge 1$. -/
private lemma exists_listRadP_center {n L : ℕ} (hL : 0 < L) {p : ℝ} (hp : 1 ≤ p)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∃ y₀ : EuclideanSpace ℝ (Fin n),
      (L : ℝ)⁻¹ * (∑ i : Fin L, (‖x i - y₀‖ ^ 2) ^ p) =
        ⨅ y : EuclideanSpace ℝ (Fin n), (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let i₀ : Fin L := ⟨0, hL⟩
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p
  have hΦ_cont : Continuous Φ := by
    refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
    exact ((continuous_const.sub continuous_id).norm.pow 2).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hΦ_nn : ∀ y, 0 ≤ Φ y := fun y ↦
    mul_nonneg (inv_nonneg.mpr hL_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
  have hΦ_bdd : BddBelow (range Φ) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hΦ_nn y⟩
  let R₀ : ℝ := Real.sqrt (((L : ℝ) * Φ 0) ^ p⁻¹) + ‖x i₀‖
  have hR₀_nn : 0 ≤ R₀ := by positivity
  let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R₀
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := mem_closedBall_self hR₀_nn
  obtain ⟨y₀, _, hy₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).exists_isMinOn
    ⟨0, h0K⟩ hΦ_cont.continuousOn
  refine ⟨y₀, le_antisymm (le_ciInf fun y ↦ ?_) (ciInf_le hΦ_bdd y₀)⟩
  by_cases hyK : y ∈ K
  · exact hy₀_min hyK
  · rw [mem_closedBall_zero_iff, not_le] at hyK
    have htri : ‖y‖ - ‖x i₀‖ ≤ ‖x i₀ - y‖ := by
      have h := norm_le_insert' y (x i₀)
      rw [norm_sub_rev] at h
      linarith
    have hgt : Real.sqrt (((L : ℝ) * Φ 0) ^ p⁻¹) < ‖x i₀ - y‖ := by dsimp [R₀] at hyK; linarith
    have hsq : ((L : ℝ) * Φ 0) ^ p⁻¹ < ‖x i₀ - y‖ ^ 2 := by
      have h1 : Real.sqrt (((L : ℝ) * Φ 0) ^ p⁻¹) ^ 2 < ‖x i₀ - y‖ ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (((L : ℝ) * Φ 0) ^ p⁻¹)]) hgt
      rwa [Real.sq_sqrt (Real.rpow_nonneg (mul_nonneg hL_pos.le (hΦ_nn 0)) _)] at h1
    have hrpow : (L : ℝ) * Φ 0 < (‖x i₀ - y‖ ^ 2) ^ p := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (mul_nonneg hL_pos.le (hΦ_nn 0)) _) hsq hp_pos
      rwa [← Real.rpow_mul (mul_nonneg hL_pos.le (hΦ_nn 0)), inv_mul_cancel₀ hp_pos.ne',
        Real.rpow_one] at h1
    have hi₀_le : (‖x i₀ - y‖ ^ 2) ^ p ≤ ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p :=
      Finset.single_le_sum (f := fun i : Fin L ↦ (‖x i - y‖ ^ 2) ^ p)
        (fun i _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (Finset.mem_univ i₀)
    have hΦ_lt : Φ 0 < Φ y := by
      dsimp only [Φ]
      have hmul := mul_lt_mul_of_pos_left (hrpow.trans_le hi₀_le) (inv_pos.mpr hL_pos)
      rwa [inv_mul_cancel_left₀ hL_pos.ne'] at hmul
    exact (hy₀_min h0K).trans hΦ_lt.le

/-- Power-mean monotonicity of `(L⁻¹ * ∑ d_i^p)^{1/p}` in $p \ge 1$ for nonnegative $d_i$. -/
private lemma powerMean_mono {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} (hd : ∀ i, 0 ≤ d i)
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    ((L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₁) ^ p₁⁻¹ ≤
      ((L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₂) ^ p₂⁻¹ := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hp₂_pos : 0 < p₂ := hp₁_pos.trans_le hp
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let r : ℝ := p₂ / p₁
  have hr : 1 ≤ r := (one_le_div hp₁_pos).mpr hp
  let w : Fin L → ℝ := fun _ ↦ (L : ℝ)⁻¹
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hL_pos.le
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hL_pos.ne']
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun i ↦ d i ^ p₁)
    hw hw_sum (fun i _ ↦ Real.rpow_nonneg (hd i) _) hr
  have hrew_rhs : (∑ i : Fin L, w i * (d i ^ p₁) ^ r) = (L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₂ := by
    dsimp only [w, r]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hd i), mul_div_cancel₀ _ hp₁_pos.ne']
  have hrew_lhs : (∑ i : Fin L, w i * d i ^ p₁) = (L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₁ := by
    dsimp only [w]
    rw [← Finset.mul_sum]
  rw [hrew_lhs, hrew_rhs] at hjensen
  have hnn1 : 0 ≤ (L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₁ :=
    mul_nonneg (inv_nonneg.mpr hL_pos.le)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 _) hjensen (inv_pos.mpr hp₂_pos).le
  rwa [← Real.rpow_mul hnn1, show r * p₂⁻¹ = p₁⁻¹ by
    dsimp [r]; field_simp [hp₁_pos.ne', hp₂_pos.ne']] at hpow

/-- Monotonicity of `listRadP p x` in $p \ge 1$ ($L > 0$, line 1079). -/
theorem listRadP_mono {n L : ℕ} (hL : 0 < L) (x : Fin L → EuclideanSpace ℝ (Fin n))
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂) :
    listRadP p₁ x ≤ listRadP p₂ x := by
  obtain ⟨y₂, hy₂⟩ := exists_listRadP_center hL (hp₁.trans hp) x
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hbdd : BddBelow (range fun y ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p₁) :=
    ⟨0, by
      rintro _ ⟨y, rfl⟩
      exact mul_nonneg (inv_nonneg.mpr hL_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)⟩
  have hinf_nn : 0 ≤ ⨅ y : EuclideanSpace ℝ (Fin n),
      (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p₁ :=
    Real.iInf_nonneg fun y ↦ mul_nonneg (inv_nonneg.mpr hL_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
  rw [listRadP_def, listRadP_def, ← hy₂]
  calc (⨅ y : EuclideanSpace ℝ (Fin n), (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p₁) ^ p₁⁻¹
    _ ≤ ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y₂‖ ^ 2) ^ p₁) ^ p₁⁻¹ :=
        Real.rpow_le_rpow hinf_nn (ciInf_le hbdd y₂) (inv_pos.mpr hp₁_pos).le
    _ ≤ ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y₂‖ ^ 2) ^ p₂) ^ p₂⁻¹ :=
        powerMean_mono hL (fun i ↦ sq_nonneg _) hp₁ hp

/-- Sandwich bounds `(L⁻¹)^p⁻¹ * listChebyshevRadSq x ≤ listRadP p x ≤ listChebyshevRadSq x`
for $L > 0$ and $p \ge 1$. -/
theorem listRadP_bounds {n L : ℕ} (hL : 0 < L) {p : ℝ} (hp : 1 ≤ p)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ((L : ℝ)⁻¹) ^ p⁻¹ * listChebyshevRadSq x ≤ listRadP p x ∧
      listRadP p x ≤ listChebyshevRadSq x := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let R := listChebyshevRadSq x
  have hR_nn : 0 ≤ R := listChebyshevRadSq_nonneg x
  constructor
  · obtain ⟨y_p, hy_p⟩ := exists_listRadP_center hL hp x
    obtain ⟨i_m, _, hi_m⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin L ↦ ‖x i - y_p‖ ^ 2) Finset.univ_nonempty
    have hR_le : R ≤ ‖x i_m - y_p‖ ^ 2 :=
      listChebyshevRadSq_le_of_forall_le hL y_p fun i ↦ hi_m i (Finset.mem_univ i)
    have hsum_ge : R ^ p ≤ ∑ i : Fin L, (‖x i - y_p‖ ^ 2) ^ p := by
      calc R ^ p
        _ ≤ (‖x i_m - y_p‖ ^ 2) ^ p := Real.rpow_le_rpow hR_nn hR_le hp_pos.le
        _ ≤ ∑ i : Fin L, (‖x i - y_p‖ ^ 2) ^ p :=
            Finset.single_le_sum (f := fun i : Fin L ↦ (‖x i - y_p‖ ^ 2) ^ p)
              (fun i _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (Finset.mem_univ i_m)
    rw [listRadP_def, ← hy_p]
    calc ((L : ℝ)⁻¹) ^ p⁻¹ * R
      _ = ((L : ℝ)⁻¹ * R ^ p) ^ p⁻¹ := by
          rw [Real.mul_rpow (inv_nonneg.mpr hL_pos.le) (Real.rpow_nonneg hR_nn _),
            ← Real.rpow_mul hR_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y_p‖ ^ 2) ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hL_pos.le) (Real.rpow_nonneg hR_nn _))
            (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hL_pos.le)) (inv_pos.mpr hp_pos).le
  · obtain ⟨y_c, hy_c, _⟩ := exists_chebyshevCenter hL x
    have hbdd : BddBelow (range fun y ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p) :=
      ⟨0, by
        rintro _ ⟨y, rfl⟩
        exact mul_nonneg (inv_nonneg.mpr hL_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)⟩
    have hinf_nn : 0 ≤ ⨅ y : EuclideanSpace ℝ (Fin n),
        (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p :=
      Real.iInf_nonneg fun y ↦ mul_nonneg (inv_nonneg.mpr hL_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
    have hsum_le : (L : ℝ)⁻¹ * (∑ i : Fin L, (‖x i - y_c‖ ^ 2) ^ p) ≤ R ^ p := by
      calc (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y_c‖ ^ 2) ^ p
        _ ≤ (L : ℝ)⁻¹ * ∑ _ : Fin L, R ^ p :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (sq_nonneg _) (hy_c i) hp_pos.le)
              (inv_nonneg.mpr hL_pos.le)
        _ = R ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hL_pos.ne']
    rw [listRadP_def]
    calc (⨅ y : EuclideanSpace ℝ (Fin n), (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - y‖ ^ 2) ^ p) ^ p⁻¹
      _ ≤ (R ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow hinf_nn ((ciInf_le hbdd y_c).trans hsum_le) (inv_pos.mpr hp_pos).le
      _ = R := by rw [← Real.rpow_mul hR_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- **Theorem , Chebyshev Radius Part (2) (`\eqref{eqn:rad-p}`):**
For $L > 0$ (including every $L \ge 2$),
$$\lim_{p \to \infty} \mathrm{rad}^{(p)}(x_1, \dots, x_L) = \mathrm{rad}^2(x_1, \dots, x_L).$$ -/
theorem tendsto_listRadP_atTop {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun p : ℝ ↦ listRadP p x) atTop (𝓝 (listChebyshevRadSq x)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hlower : Tendsto (fun p : ℝ ↦ ((L : ℝ)⁻¹) ^ p⁻¹ * listChebyshevRadSq x)
      atTop (𝓝 (listChebyshevRadSq x)) := by
    have ht0 : Tendsto (fun p : ℝ ↦ p⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hpow : Tendsto (fun p : ℝ ↦ ((L : ℝ)⁻¹) ^ p⁻¹) atTop (𝓝 1) := by
      have hc := ((Real.continuous_const_rpow (inv_pos.mpr hL_pos).ne').tendsto 0).comp ht0
      simpa only [Real.rpow_zero, Function.comp_def] using hc
    simpa only [one_mul] using hpow.mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ (listRadP_bounds hL hp x).1)
    ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ (listRadP_bounds hL hp x).2)

end ChebyshevRadP

/-! ### 4. Chebyshev Radius Part (3): Centroid $q$-Moment Representation & Erratum 2 -/

section CentroidMomentRepresentation

/-- Maximum squared distance to the centroid
$\mathrm{rad}_{\max}^2(x) = \max_{i \in [L]} \|x_i - \bar{x}\|^2$
(`\eqref{eqn:cheb-rad-ub}`, returning $0$ when $L = 0$). -/
def listMaxCentroidRadSq {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hL : 0 < L then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hL))
      fun i : Fin L ↦ ‖x i - listCentroid x‖ ^ 2
  else 0

/-- Upper bound `\eqref{eqn:cheb-rad-ub}`:
$\mathrm{rad}^2(x_1, \dots, x_L) \le \mathrm{rad}_{\max}^2(x_1, \dots, x_L)$. -/
theorem listChebyshevRadSq_le_listMaxCentroidRadSq {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    listChebyshevRadSq x ≤ listMaxCentroidRadSq x := by
  by_cases hL : 0 < L
  · have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    simp only [listMaxCentroidRadSq, hL, ↓reduceDIte]
    exact listChebyshevRadSq_le_of_forall_le hL (listCentroid x) fun i ↦
      Finset.le_sup' (fun j : Fin L ↦ ‖x j - listCentroid x‖ ^ 2) (Finset.mem_univ i)
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0
    simp [listMaxCentroidRadSq]

/-- Extended $q$-moment of squared distances to the centroid for $q \in \mathbb{R}_{\ge 0}^\infty$
( Chebyshev part 3):
- For finite $q \in \mathbb{R}_{\ge 0}$,
  $\left(\frac{1}{L}\sum_{i=1}^L \|x_i - \bar{x}\|^{2q}\right)^{1/q}$.
- For $q = \infty$ (`⊤`), $\mathrm{rad}_{\max}^2(x) = \max_{i \in [L]} \|x_i - \bar{x}\|^2$. -/
def centroidMomentRadSq (q : ℝ≥0∞) {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if q = ⊤ then listMaxCentroidRadSq x
  else ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ q.toReal) ^ (q.toReal)⁻¹

/-- Evaluation of `centroidMomentRadSq` at $q = \infty$ (`⊤`). -/
@[simp]
theorem centroidMomentRadSq_top {n L : ℕ} (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    centroidMomentRadSq ⊤ x = listMaxCentroidRadSq x := by
  simp [centroidMomentRadSq]

/-- Evaluation of `centroidMomentRadSq` at a finite positive $q = \mathrm{ENNReal.ofReal}\,p$
($p > 0$). -/
theorem centroidMomentRadSq_ofReal {p : ℝ} (hp : 0 < p) {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    centroidMomentRadSq (ENNReal.ofReal p) x =
      ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p) ^ p⁻¹ := by
  simp [centroidMomentRadSq, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

/-- At $q = 1$, `centroidMomentRadSq 1 x = listAvgRadSq x`. -/
@[simp]
theorem centroidMomentRadSq_one {n L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    centroidMomentRadSq 1 x = listAvgRadSq x := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [h1, centroidMomentRadSq_ofReal zero_lt_one, inv_one, Real.rpow_one, listAvgRadSq_def]
  simp_rw [Real.rpow_one]

/-- Limit of `centroidMomentRadSq (ENNReal.ofReal p) x` as $p \to \infty$ equals
`listMaxCentroidRadSq x` ($L > 0$). -/
theorem tendsto_centroidMomentRadSq_atTop {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun p : ℝ ↦ centroidMomentRadSq (ENNReal.ofReal p) x)
      atTop (𝓝 (listMaxCentroidRadSq x)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hL)
  let M := listMaxCentroidRadSq x
  have hM_def : M = Finset.univ.sup' hne (fun i : Fin L ↦ ‖x i - listCentroid x‖ ^ 2) := by
    simp [M, listMaxCentroidRadSq, hL]
  obtain ⟨i_m, _, hi_m_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun i : Fin L ↦ ‖x i - listCentroid x‖ ^ 2)
  have hM_eq : M = ‖x i_m - listCentroid x‖ ^ 2 := hM_def.trans hi_m_eq
  have hM_nn : 0 ≤ M := hM_eq ▸ sq_nonneg _
  have hlower : Tendsto (fun p : ℝ ↦ ((L : ℝ)⁻¹) ^ p⁻¹ * M) atTop (𝓝 M) := by
    have ht0 : Tendsto (fun p : ℝ ↦ p⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hpow : Tendsto (fun p : ℝ ↦ ((L : ℝ)⁻¹) ^ p⁻¹) atTop (𝓝 1) := by
      have hc := ((Real.continuous_const_rpow (inv_pos.mpr hL_pos).ne').tendsto 0).comp ht0
      simpa only [Real.rpow_zero, Function.comp_def] using hc
    simpa only [one_mul] using hpow.mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    rw [centroidMomentRadSq_ofReal hp_pos]
    have hsingle : M ^ p ≤ ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p := by
      rw [hM_eq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ (‖x i - listCentroid x‖ ^ 2) ^ p)
        (fun i _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (Finset.mem_univ i_m)
    calc ((L : ℝ)⁻¹) ^ p⁻¹ * M
      _ = ((L : ℝ)⁻¹ * M ^ p) ^ p⁻¹ := by
          rw [Real.mul_rpow (inv_nonneg.mpr hL_pos.le) (Real.rpow_nonneg hM_nn _),
            ← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      _ ≤ ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hL_pos.le) (Real.rpow_nonneg hM_nn _))
            (mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hL_pos.le)) (inv_pos.mpr hp_pos).le
  · have hp_pos : 0 < p := zero_lt_one.trans_le hp
    rw [centroidMomentRadSq_ofReal hp_pos]
    have hle_all : ∀ i : Fin L, ‖x i - listCentroid x‖ ^ 2 ≤ M := fun i ↦ by
      rw [hM_def]
      exact Finset.le_sup' (fun j : Fin L ↦ ‖x j - listCentroid x‖ ^ 2) (Finset.mem_univ i)
    have hsum_le : (L : ℝ)⁻¹ * (∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p) ≤ M ^ p := by
      calc (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p
        _ ≤ (L : ℝ)⁻¹ * ∑ _ : Fin L, M ^ p :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (sq_nonneg _) (hle_all i) hp_pos.le)
              (inv_nonneg.mpr hL_pos.le)
        _ = M ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hL_pos.ne']
    calc ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p) ^ p⁻¹
      _ ≤ (M ^ p) ^ p⁻¹ := Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr hL_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _))
          hsum_le (inv_pos.mpr hp_pos).le
      _ = M := by rw [← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- **Theorem , Chebyshev Radius Part (3) — Unconditional Existence:**
For every $L > 0$ (including all $L \ge 2$) and $x : \mathrm{Fin}\,L \to \mathbb{R}^n$, there exists
$q \in [1, \infty]$ (`1 ≤ q` in `ℝ≥0∞`) such that
$\mathrm{rad}^2(x_1, \dots, x_L) = \mathrm{centroidMomentRadSq}\,q\,x$. -/
theorem exists_centroidMomentRadSq_eq_listChebyshevRadSq {n L : ℕ} (hL : 0 < L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ centroidMomentRadSq q x = listChebyshevRadSq x := by
  have hlb := listAvgRadSq_le_listChebyshevRadSq x
  have hub := listChebyshevRadSq_le_listMaxCentroidRadSq x
  rcases eq_or_lt_of_le hub with htop | hlt_top
  · exact ⟨⊤, le_top, by simp [htop]⟩
  · let g : ℝ → ℝ := fun p ↦ centroidMomentRadSq (ENNReal.ofReal p) x
    have hg1 : g 1 = listAvgRadSq x := by
      simp [g]
    have hgtend : Tendsto g atTop (𝓝 (listMaxCentroidRadSq x)) :=
      tendsto_centroidMomentRadSq_atTop hL x
    obtain ⟨P, hP_ge1, hP_gt⟩ : ∃ P : ℝ, 1 ≤ P ∧ listChebyshevRadSq x ≤ g P := by
      have hev := (tendsto_order.mp hgtend).1 (listChebyshevRadSq x) hlt_top
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
      exact ⟨max 1 M₀, le_max_left 1 M₀, (hM₀ (max 1 M₀) (le_max_right 1 M₀)).le⟩
    have hg_cont : ContinuousOn g (Icc 1 P) := by
      have heq_on : EqOn g
          (fun p : ℝ ↦ ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p) ^ p⁻¹)
          (Icc 1 P) := fun p hp ↦ centroidMomentRadSq_ofReal (zero_lt_one.trans_le hp.1) x
      refine ContinuousOn.congr ?_ heq_on
      have hbase_cont : ContinuousOn
          (fun p : ℝ ↦ (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ p) (Icc 1 P) := by
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_)
        by_cases h0 : ‖x i - listCentroid x‖ ^ 2 = 0
        · simp only [h0]
          have hzero_on : EqOn (fun p : ℝ ↦ (0 : ℝ) ^ p) (fun _ ↦ 0) (Icc 1 P) :=
            fun p hp ↦ Real.zero_rpow (zero_lt_one.trans_le hp.1).ne'
          exact continuousOn_const.congr hzero_on
        · have hpos : 0 < ‖x i - listCentroid x‖ ^ 2 :=
            lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
          exact (Real.continuous_const_rpow hpos.ne').continuousOn
      refine ContinuousOn.rpow hbase_cont (continuousOn_id.inv₀ fun p hp ↦
        (zero_lt_one.trans_le hp.1).ne') fun p hp ↦ Or.inr (inv_pos.mpr (zero_lt_one.trans_le hp.1))
    have hmem_iv : listChebyshevRadSq x ∈ Icc (g 1) (g P) := ⟨hg1 ▸ hlb, hP_gt⟩
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := intermediate_value_Icc hP_ge1 hg_cont hmem_iv
    refine ⟨ENNReal.ofReal p₀, ?_, hp₀_eq⟩
    exact ENNReal.one_le_ofReal.mpr hp₀_mem.1

/-- **Erratum 2 Disproof (Counterexample to literal uniqueness in  Chebyshev
part 3):**
In $\mathbb{R}^n$ ($n \ge 1$) with $L = 2$ and the non-degenerate antipodal pair
$x = (-e_0, e_0)$ ($x_0 \ne x_1$), every $q \in [1, \infty]$ satisfies
`centroidMomentRadSq q x = listChebyshevRadSq x = 1`; hence $q$ is **not** unique. -/
theorem not_unique_centroidMomentRadSq_fin2 {n : ℕ} (hn : 0 < n) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin n) := ![-e₀, e₀]
    x 0 ≠ x 1 ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → centroidMomentRadSq q x = listChebyshevRadSq x) ∧
      ¬ ∃! q : ℝ≥0∞, 1 ≤ q ∧ centroidMomentRadSq q x = listChebyshevRadSq x := by
  intro e₀ x
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx_ne : x 0 ≠ x 1 := by
    intro h
    have h0 : (-e₀) ⟨0, hn⟩ = e₀ ⟨0, hn⟩ := congrArg (fun v ↦ v ⟨0, hn⟩) h
    simp [e₀] at h0
    linarith
  have hcent : listCentroid x = 0 := by
    ext j
    simp [x, listCentroid_apply, Fin.sum_univ_two]
  have hdist_sq : ∀ i : Fin 2, ‖x i - listCentroid x‖ ^ 2 = 1 := fun i ↦ by
    rw [hcent, sub_zero]
    fin_cases i <;> simp [x, he₀_norm]
  have hrad : listChebyshevRadSq x = 1 := by
    refine le_antisymm ?_ ?_
    · refine listChebyshevRadSq_le_of_forall_le zero_lt_two 0 fun i ↦ ?_
      simpa [hcent] using (hdist_sq i).le
    · obtain ⟨y, hy, _⟩ := exists_chebyshevCenter zero_lt_two x
      have h0 : ‖-e₀ - y‖ ^ 2 ≤ listChebyshevRadSq x := hy 0
      have h1 : ‖e₀ - y‖ ^ 2 ≤ listChebyshevRadSq x := hy 1
      have hpar : ‖e₀ + y‖ ^ 2 + ‖e₀ - y‖ ^ 2 = 2 * (‖e₀‖ ^ 2 + ‖y‖ ^ 2) := by
        have hp := parallelogram_law_with_norm ℝ e₀ y
        nlinarith
      have hneg : ‖-e₀ - y‖ ^ 2 = ‖e₀ + y‖ ^ 2 := by
        rw [show -e₀ - y = -(e₀ + y) by abel, norm_neg]
      rw [he₀_norm] at hpar
      linarith [sq_nonneg ‖y‖]
  have hall : ∀ q : ℝ≥0∞, 1 ≤ q → centroidMomentRadSq q x = listChebyshevRadSq x := by
    intro q hq
    rw [hrad]
    by_cases htop : q = ⊤
    · subst htop
      simp only [centroidMomentRadSq_top, listMaxCentroidRadSq, zero_lt_two, ↓reduceDIte]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hdist_sq i).le) ?_
      exact (hdist_sq 0).symm.trans_le
        (Finset.le_sup' (fun i : Fin 2 ↦ ‖x i - listCentroid x‖ ^ 2) (Finset.mem_univ (0 : Fin 2)))
    · simp only [centroidMomentRadSq, htop, ↓reduceIte, hdist_sq, Real.one_rpow,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
  refine ⟨hx_ne, hall, ?_⟩
  rintro ⟨q₀, _, huniq⟩
  have h1 : (1 : ℝ≥0∞) = q₀ := huniq 1 ⟨le_rfl, hall 1 le_rfl⟩
  have h2 : (2 : ℝ≥0∞) = q₀ := huniq 2 ⟨by norm_num, hall 2 (by norm_num)⟩
  have h12 : (1 : ℝ≥0∞) = 2 := h1.trans h2.symm
  norm_num at h12

/-- Strict monotonicity of the finite power mean `(L⁻¹ * ∑ d_i^p)^{1/p}` in $p \ge 1$ when
$d_i \ge 0$ is **not** constant across $i \in \mathrm{Fin}\,L$. -/
private lemma powerMean_strictMono_of_nonconstant {L : ℕ} (hL : 0 < L)
    {d : Fin L → ℝ} (hd : ∀ i, 0 ≤ d i) (hnc : ∃ i j : Fin L, d i ≠ d j)
    {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp : p₁ < p₂) :
    ((L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₁) ^ p₁⁻¹ <
      ((L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₂) ^ p₂⁻¹ := by
  have hp₁_pos : 0 < p₁ := zero_lt_one.trans_le hp₁
  have hp₂_pos : 0 < p₂ := hp₁_pos.trans hp
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let r : ℝ := p₂ / p₁
  have hr : 1 < r := (one_lt_div hp₁_pos).mpr hp
  obtain ⟨i₀, j₀, hij_ne⟩ := hnc
  have hij_pow_ne : d i₀ ^ p₁ ≠ d j₀ ^ p₁ := by
    intro heq
    apply hij_ne
    have h1 : (d i₀ ^ p₁) ^ p₁⁻¹ = (d j₀ ^ p₁) ^ p₁⁻¹ := congrArg (fun u : ℝ ↦ u ^ p₁⁻¹) heq
    rwa [← Real.rpow_mul (hd i₀), ← Real.rpow_mul (hd j₀),
      mul_inv_cancel₀ hp₁_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  let w : Fin L → ℝ := fun _ ↦ (L : ℝ)⁻¹
  have hw_pos : ∀ i ∈ Finset.univ, 0 < w i := fun _ _ ↦ inv_pos.mpr hL_pos
  have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hL_pos.ne']
  have hjensen := (strictConvexOn_rpow hr).map_sum_lt hw_pos hw_sum
    (fun i _ ↦ (Real.rpow_nonneg (hd i) _ : d i ^ p₁ ∈ Ici (0 : ℝ)))
    ⟨i₀, Finset.mem_univ i₀, j₀, Finset.mem_univ j₀, hij_pow_ne⟩
  simp only [smul_eq_mul] at hjensen
  have hrew_rhs : (∑ i : Fin L, w i * (d i ^ p₁) ^ r) = (L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₂ := by
    dsimp only [w, r]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hd i), mul_div_cancel₀ _ hp₁_pos.ne']
  have hrew_lhs : (∑ i : Fin L, w i * d i ^ p₁) = (L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₁ := by
    dsimp only [w]
    rw [← Finset.mul_sum]
  rw [hrew_lhs, hrew_rhs] at hjensen
  have hnn1 : 0 ≤ (L : ℝ)⁻¹ * ∑ i : Fin L, d i ^ p₁ :=
    mul_nonneg (inv_nonneg.mpr hL_pos.le)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) _)
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hnn1 _) hjensen (inv_pos.mpr hp₂_pos)
  rwa [← Real.rpow_mul hnn1, show r * p₂⁻¹ = p₁⁻¹ by
    dsimp [r]; field_simp [hp₁_pos.ne', hp₂_pos.ne']] at hpow

/-- When distances to the centroid are non-constant, every finite $q \ge 1$ satisfies the strict
inequality `centroidMomentRadSq q x < listMaxCentroidRadSq x`. -/
private lemma centroidMomentRadSq_lt_top_of_nonconstant {n L : ℕ} (hL : 0 < L)
    {x : Fin L → EuclideanSpace ℝ (Fin n)}
    (hnc : ∃ i j : Fin L, ‖x i - listCentroid x‖ ≠ ‖x j - listCentroid x‖)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) :
    centroidMomentRadSq q x < listMaxCentroidRadSq x := by
  have hp1 : 1 ≤ q.toReal := by
    have h := ENNReal.toReal_mono hq_top hq1
    simpa using h
  have hnc_sq : ∃ i j : Fin L, ‖x i - listCentroid x‖ ^ 2 ≠ ‖x j - listCentroid x‖ ^ 2 := by
    obtain ⟨i, j, hij⟩ := hnc
    refine ⟨i, j, fun hsq ↦ hij ?_⟩
    nlinarith [norm_nonneg (x i - listCentroid x), norm_nonneg (x j - listCentroid x)]
  have hlt : centroidMomentRadSq (ENNReal.ofReal q.toReal) x <
      centroidMomentRadSq (ENNReal.ofReal (q.toReal + 1)) x := by
    rw [centroidMomentRadSq_ofReal (zero_lt_one.trans_le hp1),
      centroidMomentRadSq_ofReal (by linarith)]
    exact powerMean_strictMono_of_nonconstant hL (fun _ ↦ sq_nonneg _) hnc_sq hp1 (lt_add_one _)
  have hle_max :
      centroidMomentRadSq (ENNReal.ofReal (q.toReal + 1)) x ≤ listMaxCentroidRadSq x := by
    have hp2_pos : 0 < q.toReal + 1 := by linarith
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hL)
    let M := listMaxCentroidRadSq x
    have hM_def : M = Finset.univ.sup' hne (fun i : Fin L ↦ ‖x i - listCentroid x‖ ^ 2) := by
      simp [M, listMaxCentroidRadSq, hL]
    obtain ⟨i_m, _, hi_m_eq⟩ := Finset.exists_mem_eq_sup' hne
      (fun i : Fin L ↦ ‖x i - listCentroid x‖ ^ 2)
    have hM_nn : 0 ≤ M := (hM_def.trans hi_m_eq) ▸ sq_nonneg _
    rw [centroidMomentRadSq_ofReal hp2_pos]
    have hsum_le : (L : ℝ)⁻¹ * (∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ (q.toReal + 1)) ≤
        M ^ (q.toReal + 1) := by
      calc (L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ (q.toReal + 1)
        _ ≤ (L : ℝ)⁻¹ * ∑ _ : Fin L, M ^ (q.toReal + 1) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (sq_nonneg _)
                (hM_def ▸ Finset.le_sup' (fun j : Fin L ↦ ‖x j - listCentroid x‖ ^ 2)
                  (Finset.mem_univ i)) hp2_pos.le)
              (inv_nonneg.mpr hL_pos.le)
        _ = M ^ (q.toReal + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hL_pos.ne']
    calc ((L : ℝ)⁻¹ * ∑ i : Fin L, (‖x i - listCentroid x‖ ^ 2) ^ (q.toReal + 1)) ^ (q.toReal + 1)⁻¹
      _ ≤ (M ^ (q.toReal + 1)) ^ (q.toReal + 1)⁻¹ :=
          Real.rpow_le_rpow
            (mul_nonneg (inv_nonneg.mpr hL_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _))
            hsum_le (inv_pos.mpr hp2_pos).le
      _ = M := by rw [← Real.rpow_mul hM_nn, mul_inv_cancel₀ hp2_pos.ne', Real.rpow_one]
  rw [ENNReal.ofReal_toReal hq_top] at hlt
  exact hlt.trans_le hle_max

/-- **Theorem , Chebyshev Radius Part (3) — Sharp Repaired Uniqueness:**
For $L > 0$ (including every $L \ge 2$), whenever $\|x_i - \bar{x}\|$ is not constant across
$i \in \mathrm{Fin}\,L$, there exists a **unique** $q \in [1, \infty]$ (`1 ≤ q` in `ℝ≥0∞`) such
that $\mathrm{rad}^2(x_1, \dots, x_L) = \mathrm{centroidMomentRadSq}\,q\,x$. -/
theorem existsUnique_centroidMomentRadSq_eq_of_nonconstant_dist {n L : ℕ} (hL : 0 < L)
    {x : Fin L → EuclideanSpace ℝ (Fin n)}
    (hnc : ∃ i j : Fin L, ‖x i - listCentroid x‖ ≠ ‖x j - listCentroid x‖) :
    ∃! q : ℝ≥0∞, 1 ≤ q ∧ centroidMomentRadSq q x = listChebyshevRadSq x := by
  obtain ⟨q₀, hq₀_ge1, hq₀_eq⟩ := exists_centroidMomentRadSq_eq_listChebyshevRadSq hL x
  refine ⟨q₀, ⟨hq₀_ge1, hq₀_eq⟩, ?_⟩
  rintro q ⟨hq_ge1, hq_eq⟩
  have heq : centroidMomentRadSq q x = centroidMomentRadSq q₀ x := hq_eq.trans hq₀_eq.symm
  by_cases hq_top : q = ⊤
  · subst hq_top
    by_contra hq₀_ne
    have hlt := centroidMomentRadSq_lt_top_of_nonconstant hL hnc hq₀_ge1 (Ne.symm hq₀_ne)
    rw [centroidMomentRadSq_top] at heq
    exact hlt.ne heq.symm
  · by_cases hq₀_top : q₀ = ⊤
    · subst hq₀_top
      have hlt := centroidMomentRadSq_lt_top_of_nonconstant hL hnc hq_ge1 hq_top
      rw [centroidMomentRadSq_top] at heq
      exact False.elim (hlt.ne heq)
    · have hp1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq_ge1
      have hp0 : 1 ≤ q₀.toReal := by simpa using ENNReal.toReal_mono hq₀_top hq₀_ge1
      have hnc_sq : ∃ i j : Fin L, ‖x i - listCentroid x‖ ^ 2 ≠ ‖x j - listCentroid x‖ ^ 2 := by
        obtain ⟨i, j, hij⟩ := hnc
        refine ⟨i, j, fun hsq ↦ hij ?_⟩
        nlinarith [norm_nonneg (x i - listCentroid x), norm_nonneg (x j - listCentroid x)]
      have htr_eq : q.toReal = q₀.toReal := by
        rcases lt_trichotomy q.toReal q₀.toReal with hlt | heq_tr | hgt
        · have hstrict := powerMean_strictMono_of_nonconstant hL (fun _ ↦ sq_nonneg _)
            hnc_sq hp1 hlt
          rw [← centroidMomentRadSq_ofReal (zero_lt_one.trans_le hp1),
            ← centroidMomentRadSq_ofReal (zero_lt_one.trans_le hp0),
            ENNReal.ofReal_toReal hq_top, ENNReal.ofReal_toReal hq₀_top] at hstrict
          exact False.elim (hstrict.ne heq)
        · exact heq_tr
        · have hstrict := powerMean_strictMono_of_nonconstant hL (fun _ ↦ sq_nonneg _)
            hnc_sq hp0 hgt
          rw [← centroidMomentRadSq_ofReal (zero_lt_one.trans_le hp0),
            ← centroidMomentRadSq_ofReal (zero_lt_one.trans_le hp1),
            ENNReal.ofReal_toReal hq₀_top, ENNReal.ofReal_toReal hq_top] at hstrict
          exact False.elim (hstrict.ne heq.symm)
      rw [← ENNReal.ofReal_toReal hq_top, ← ENNReal.ofReal_toReal hq₀_top, htr_eq]

end CentroidMomentRepresentation

end Papers.arxiv_2211_04407
