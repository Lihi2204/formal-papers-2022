module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity

/-!
# Metric Distortion for Graphs and Hard Annulus Random Geometric Graphs

Formalization of the embedding-ratio metric distortion framework (Section 2.2, Eqs. (13)–(15))
and hard annulus random geometric graphs (Section 2.4 & Section 6.2) from
`main.tex` (J.F. Du Plessis and Xerxes D. Arsiwalla, *A Cosine
Rule-Based Discrete Sectional Curvature for Graphs*).

We formalize:
1. Embedding ratios $\rho_f(u, v)$ (Eq. (13)) and the paper's literal all-pairs geometric mean
   and distortion formulas (Eqs. (14)–(15)), together with explicit counterexamples proving
   Erratum 2 (the literal all-pairs formulas include the fixed diagonal terms $\rho_f(v, v) = 1$,
   breaking scale invariance and the claimed reduction from Eq. (14) to Eq. (15)).
2. The repaired off-diagonal metric distortion theory over `Finset.univ.offDiag`, establishing
   positivity of the geometric mean, logarithmic-mean identity, nonnegativity, exact rescaling
   invariance, exact inverse-ratio symmetry, exact Eq. (15) reduction, zero-distortion
   characterization (iff similarity), and graph effective edge length / combinatorial metric
   distortion with concrete Euclidean witnesses ($K_3$ equilateral triangle and $P_3$ right angle).
3. Hard annulus random geometric graphs `Papers.arxiv_2212_04406.hardAnnulusGraph`, proving
equivalence with
   `SimpleGraph.geometricGraph Ψ (2 * l)` at tolerance `p = 1`, tolerance monotonicity, edge-count
   monotonicity, walk and graph-distance upper bounds, adjacency distance bounds, and a concrete
   unit-square witness comparing $p = 1/4$ ($C_4$, 4 edges) against $p = 1$ ($K_4$, 6 edges).

## Main declarations

- **Embedding ratios and literal all-pairs distortion (Eqs. (13)–(15))**:
  - `Papers.arxiv_2212_04406.rawEmbeddingRatio`,
    `Papers.arxiv_2212_04406.embeddingRatio`,
    `Papers.arxiv_2212_04406.allPairsGeomMean`,
    `Papers.arxiv_2212_04406.allPairsDistortion`,
    `Papers.arxiv_2212_04406.allPairsRescaledDistortion`,
    `Papers.arxiv_2212_04406.erratum_allPairsDistortion_not_scale_invariant`,
    `Papers.arxiv_2212_04406.erratum_allPairsDistortion_ne_rescaled`.
- **Repaired off-diagonal metric distortion and graph effective edge length**:
  - `Papers.arxiv_2212_04406.rawGeomMeanRatio`,
    `Papers.arxiv_2212_04406.rawMetricDistortion`,
    `Papers.arxiv_2212_04406.geomMeanEmbeddingRatio`,
    `Papers.arxiv_2212_04406.metricDistortion`,
    `Papers.arxiv_2212_04406.rawGeomMeanRatio_pos`,
    `Papers.arxiv_2212_04406.log_rawGeomMeanRatio_eq_mean`,
    `Papers.arxiv_2212_04406.rawMetricDistortion_nonneg`,
    `Papers.arxiv_2212_04406.metricDistortion_nonneg`,
    `Papers.arxiv_2212_04406.rawGeomMeanRatio_smul`,
    `Papers.arxiv_2212_04406.rawMetricDistortion_smul`,
    `Papers.arxiv_2212_04406.rawMetricDistortion_swap`,
    `Papers.arxiv_2212_04406.metricDistortion_symm`,
    `Papers.arxiv_2212_04406.rawMetricDistortion_eq_rescaled`,
    `Papers.arxiv_2212_04406.metricDistortion_eq_rescaled`,
    `Papers.arxiv_2212_04406.metricDistortion_eq_zero_iff_similarity`,
    `Papers.arxiv_2212_04406.graphEffectiveEdgeLength`,
    `Papers.arxiv_2212_04406.graphMetricDistortion`,
    `Papers.arxiv_2212_04406.graphMetricDistortion_eq_zero_iff`,
    `Papers.arxiv_2212_04406.equilateralEmbedding`,
    `Papers.arxiv_2212_04406.graphEffectiveEdgeLength_top_equilateral`,
    `Papers.arxiv_2212_04406.graphMetricDistortion_top_equilateral`,
    `Papers.arxiv_2212_04406.rightAnglePathEmbedding`,
    `Papers.arxiv_2212_04406.graphMetricDistortion_pathThree_rightAngle`,
    `Papers.arxiv_2212_04406.graphMetricDistortion_pathThree_rightAngle_pos`.
- **Hard annulus random geometric graphs (Section 2.4 & Section 6.2)**:
  - `Papers.arxiv_2212_04406.hardAnnulusGraph`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_adj_iff`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_adj_iff_mem_Icc`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_tolerance_one_eq_geometricGraph`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_mono_tolerance`,
    `Papers.arxiv_2212_04406.card_edgeFinset_hardAnnulusGraph_mono`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_adj_dist_bounds`,
    `Papers.arxiv_2212_04406.dist_le_walk_length_mul_of_hardAnnulusGraph`,
    `Papers.arxiv_2212_04406.dist_le_graphDist_mul_of_hardAnnulusGraph`,
    `Papers.arxiv_2212_04406.unitSquareVertices`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_unitSquare_quarter_eq_cycleGraph`,
    `Papers.arxiv_2212_04406.connected_hardAnnulusGraph_unitSquare_quarter`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_unitSquare_one_eq_top`,
    `Papers.arxiv_2212_04406.card_edgeFinset_hardAnnulusGraph_unitSquare_quarter`,
    `Papers.arxiv_2212_04406.card_edgeFinset_hardAnnulusGraph_unitSquare_one`.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`\label{sec:distortion}`, lines 222–235, Eqs. (13)–(15)):
    `Papers.arxiv_2212_04406.rawEmbeddingRatio`,
    `Papers.arxiv_2212_04406.embeddingRatio`,
    `Papers.arxiv_2212_04406.allPairsGeomMean`,
    `Papers.arxiv_2212_04406.allPairsDistortion`,
    `Papers.arxiv_2212_04406.allPairsRescaledDistortion`,
    `Papers.arxiv_2212_04406.rawGeomMeanRatio`,
    `Papers.arxiv_2212_04406.rawMetricDistortion`,
    `Papers.arxiv_2212_04406.geomMeanEmbeddingRatio`,
    `Papers.arxiv_2212_04406.metricDistortion`,
    `Papers.arxiv_2212_04406.rawMetricDistortion_smul`,
    `Papers.arxiv_2212_04406.rawMetricDistortion_swap`,
    `Papers.arxiv_2212_04406.metricDistortion_symm`,
    `Papers.arxiv_2212_04406.metricDistortion_eq_rescaled`,
    `Papers.arxiv_2212_04406.metricDistortion_eq_zero_iff_similarity`,
    `Papers.arxiv_2212_04406.graphEffectiveEdgeLength`,
    `Papers.arxiv_2212_04406.graphMetricDistortion`.
  - Section 2.4 (lines 255–263) & Section 6.2 (line 422):
    `Papers.arxiv_2212_04406.hardAnnulusGraph`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_tolerance_one_eq_geometricGraph`,
    `Papers.arxiv_2212_04406.hardAnnulusGraph_mono_tolerance`,
    `Papers.arxiv_2212_04406.card_edgeFinset_hardAnnulusGraph_mono`,
    `Papers.arxiv_2212_04406.dist_le_graphDist_mul_of_hardAnnulusGraph`.

## Formalization Notes

- **Erratum 2** (`main.tex`, Section 2.2, lines 227–234,
  Eqs. (14)–(15)): Defining $\rho_f(v, v) = 1$ and taking the geometric mean and mean absolute
  log-deviation over all $|G|^2$ ordered pairs $(u, v) \in G \times G$ (including the diagonal
  $u = v$) violates both claimed properties:
  1. Scale invariance fails: on $G = \{0, 1\} \subset \mathbb{R}$, the identity embedding has
     all-pairs distortion $0$, while the $2$-scaled similarity $x \mapsto 2x$ has all-pairs
     distortion $\log 2 / 2 \ne 0$
     (`Papers.arxiv_2212_04406.erratum_allPairsDistortion_not_scale_invariant`).
  2. The reduction from Eq. (14) to Eq. (15) under rescaling
     $d_G' = \overline{\rho_f}_{\mathrm{geom}} d_G$ fails because the diagonal terms remain
     $\rho_f'(v, v) = 1$ rather than $1 / \overline{\rho_f}_{\mathrm{geom}}$: for the $2$-scaled
     similarity on $\{0, 1\}$, Eq. (14) equals $\log 2 / 2$ whereas Eq. (15) equals $\log 2 / 4$
     (`Papers.arxiv_2212_04406.erratum_allPairsDistortion_ne_rescaled`).
  Repair: restrict the product and sum to distinct ordered pairs `Finset.univ.offDiag`
  (cardinality $|G|(|G| - 1)$), where all claimed properties hold unconditionally.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2212_04406

/-! ### 1. Embedding Ratios and Literal All-Pairs Metric Distortion (Eqs. (13)–(15)) -/

section EmbeddingRatio

/-- The raw embedding ratio $\rho(u, v)$ between two distance functions `dG, dX : G → G → ℝ`,
set to `1` on the diagonal `u = v` and `dX u v / dG u v` for `u ≠ v`. -/
def rawEmbeddingRatio {G : Type*} (dG dX : G → G → ℝ) (u v : G) : ℝ := by
  classical
  exact if u = v then 1 else dX u v / dG u v

/-- Definitional unfolding of `Papers.arxiv_2212_04406.rawEmbeddingRatio`. -/
theorem rawEmbeddingRatio_def {G : Type*} (dG dX : G → G → ℝ) (u v : G) :
    rawEmbeddingRatio dG dX u v =
      @ite _ (u = v) (Classical.propDecidable _) 1 (dX u v / dG u v) := by
  rfl

@[simp, grind =]
theorem rawEmbeddingRatio_self {G : Type*} (dG dX : G → G → ℝ) (u : G) :
    rawEmbeddingRatio dG dX u u = 1 := by
  classical
  simp [rawEmbeddingRatio]

theorem rawEmbeddingRatio_of_ne {G : Type*} (dG dX : G → G → ℝ) {u v : G} (h : u ≠ v) :
    rawEmbeddingRatio dG dX u v = dX u v / dG u v := by
  classical
  simp [rawEmbeddingRatio, h]

/-- The embedding ratio $\rho_f(u, v)$ of a map `f : G → X` between metric spaces, defined to be
`1` when `u = v` and `dist (f u) (f v) / dist u v` when `u ≠ v`. -/
def embeddingRatio {G X : Type*} [MetricSpace G] [MetricSpace X] (f : G → X) (u v : G) : ℝ :=
  rawEmbeddingRatio dist (fun x y ↦ dist (f x) (f y)) u v

/-- Definitional unfolding of `Papers.arxiv_2212_04406.embeddingRatio`. -/
theorem embeddingRatio_def {G X : Type*} [MetricSpace G] [MetricSpace X] (f : G → X) (u v : G) :
    embeddingRatio f u v = rawEmbeddingRatio dist (fun x y ↦ dist (f x) (f y)) u v := by
  rfl

@[simp, grind =]
theorem embeddingRatio_self {G X : Type*} [MetricSpace G] [MetricSpace X] (f : G → X) (u : G) :
    embeddingRatio f u u = 1 :=
  rawEmbeddingRatio_self dist (fun x y ↦ dist (f x) (f y)) u

theorem embeddingRatio_of_ne {G X : Type*} [MetricSpace G] [MetricSpace X] (f : G → X) {u v : G}
    (h : u ≠ v) : embeddingRatio f u v = dist (f u) (f v) / dist u v :=
  rawEmbeddingRatio_of_ne dist (fun x y ↦ dist (f x) (f y)) h

theorem embeddingRatio_comm {G X : Type*} [MetricSpace G] [MetricSpace X] (f : G → X) (u v : G) :
    embeddingRatio f u v = embeddingRatio f v u := by
  by_cases h : u = v
  · subst h; rfl
  · rw [embeddingRatio_of_ne f h, embeddingRatio_of_ne f (Ne.symm h), dist_comm (f u), dist_comm u]

theorem embeddingRatio_pos {G X : Type*} [MetricSpace G] [MetricSpace X] {f : G → X}
    (hf : Function.Injective f) (u v : G) : 0 < embeddingRatio f u v := by
  by_cases h : u = v
  · subst h; simp
  · rw [embeddingRatio_of_ne f h]
    exact div_pos (dist_pos.mpr fun heq ↦ h (hf heq)) (dist_pos.mpr h)

end EmbeddingRatio

section LiteralAllPairsDistortion

variable {G X : Type*} [Fintype G] [MetricSpace G] [MetricSpace X]

/-- The paper's literal all-pairs geometric mean $\overline{\rho_f}_{\mathrm{geom}}$ taken over
all $|G|^2$ ordered pairs $(u, v) \in G \times G$, including diagonal pairs where
$\rho_f(v, v) = 1$. -/
def allPairsGeomMean (f : G → X) : ℝ :=
  (∏ u : G, ∏ v : G, embeddingRatio f u v) ^ (((Fintype.card G : ℝ) ^ 2)⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2212_04406.allPairsGeomMean`. -/
theorem allPairsGeomMean_def (f : G → X) :
    allPairsGeomMean f =
      (∏ u : G, ∏ v : G, embeddingRatio f u v) ^ (((Fintype.card G : ℝ) ^ 2)⁻¹) := by
  rfl

/-- The all-pairs metric distortion, averaging
$|\log \rho_f(u, v) - \log \overline{\rho_f}_{\mathrm{geom}}|$ over all $|G|^2$ ordered pairs. -/
def allPairsDistortion (f : G → X) : ℝ :=
  (1 / (Fintype.card G : ℝ) ^ 2) *
    ∑ u : G, ∑ v : G, |Real.log (embeddingRatio f u v) - Real.log (allPairsGeomMean f)|

/-- Definitional unfolding of `Papers.arxiv_2212_04406.allPairsDistortion`. -/
theorem allPairsDistortion_def (f : G → X) :
    allPairsDistortion f =
      (1 / (Fintype.card G : ℝ) ^ 2) *
        ∑ u : G, ∑ v : G, |Real.log (embeddingRatio f u v) - Real.log (allPairsGeomMean f)| := by
  rfl

/-- The rescaled all-pairs distortion obtained by rescaling $d_G$ by
$\overline{\rho_f}_{\mathrm{geom}}$, leaving diagonal ratios equal to $1$ and dividing
off-diagonal ratios by $\overline{\rho_f}_{\mathrm{geom}}$. -/
def allPairsRescaledDistortion (f : G → X) : ℝ := by
  classical
  exact (1 / (Fintype.card G : ℝ) ^ 2) *
    ∑ u : G, ∑ v : G,
      |Real.log (if u = v then 1 else embeddingRatio f u v / allPairsGeomMean f)|

/-- Definitional unfolding of `Papers.arxiv_2212_04406.allPairsRescaledDistortion`. -/
theorem allPairsRescaledDistortion_def (f : G → X) :
    allPairsRescaledDistortion f =
      (1 / (Fintype.card G : ℝ) ^ 2) *
        ∑ u : G, ∑ v : G,
          |Real.log (@ite _ (u = v) (Classical.propDecidable _) 1
            (embeddingRatio f u v / allPairsGeomMean f))| := by
  rfl

end LiteralAllPairsDistortion

section ErratumTwo

/-- The two-point metric subspace $\{0, 1\} \subset \mathbb{R}$ used to witness Erratum 2. -/
abbrev TwoPointSpace : Type := ({(0 : ℝ), 1} : Set ℝ)

private def erratumZero : TwoPointSpace := ⟨0, Set.mem_insert 0 {1}⟩
private def erratumOne : TwoPointSpace := ⟨1, Set.mem_insert_of_mem 0 rfl⟩

private lemma erratumZero_ne_one : erratumZero ≠ erratumOne := by
  intro h
  have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hval

private lemma twoPoint_univ :
    (Finset.univ : Finset TwoPointSpace) = {erratumZero, erratumOne} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  simpa [erratumZero, erratumOne] using hx

private lemma card_twoPoint : Fintype.card TwoPointSpace = 2 := by
  change (Finset.univ : Finset TwoPointSpace).card = 2
  rw [twoPoint_univ, Finset.card_pair erratumZero_ne_one]

private lemma sum_twoPoint (φ : TwoPointSpace → ℝ) :
    ∑ x : TwoPointSpace, φ x = φ erratumZero + φ erratumOne := by
  rw [twoPoint_univ, Finset.sum_pair erratumZero_ne_one]

private lemma prod_twoPoint (φ : TwoPointSpace → ℝ) :
    ∏ x : TwoPointSpace, φ x = φ erratumZero * φ erratumOne := by
  rw [twoPoint_univ, Finset.prod_pair erratumZero_ne_one]

private lemma dist_erratumZero_erratumOne : dist erratumZero erratumOne = 1 := by
  change dist (0 : ℝ) 1 = 1
  simp

private lemma embeddingRatio_id_twoPoint (u v : TwoPointSpace) :
    embeddingRatio (fun x : TwoPointSpace ↦ (x : ℝ)) u v = 1 := by
  by_cases h : u = v
  · subst h; simp
  · rw [embeddingRatio_of_ne _ h]
    have hpos : (0 : ℝ) < dist u v := dist_pos.mpr h
    change dist (u : ℝ) (v : ℝ) / dist (u : ℝ) (v : ℝ) = 1
    exact div_self hpos.ne'

private lemma allPairsDistortion_id_twoPoint :
    allPairsDistortion (fun x : TwoPointSpace ↦ (x : ℝ)) = 0 := by
  have hgm : allPairsGeomMean (fun x : TwoPointSpace ↦ (x : ℝ)) = 1 := by
    rw [allPairsGeomMean_def]
    simp [embeddingRatio_id_twoPoint]
  rw [allPairsDistortion_def, hgm]
  simp [embeddingRatio_id_twoPoint]

private lemma embeddingRatio_twoMul_offDiag :
    embeddingRatio (fun x : TwoPointSpace ↦ 2 * (x : ℝ)) erratumZero erratumOne = 2 ∧
    embeddingRatio (fun x : TwoPointSpace ↦ 2 * (x : ℝ)) erratumOne erratumZero = 2 := by
  constructor
  · rw [embeddingRatio_of_ne _ erratumZero_ne_one, dist_erratumZero_erratumOne]
    change dist (2 * (0 : ℝ)) (2 * 1) / 1 = 2
    norm_num [Real.dist_eq]
  · rw [embeddingRatio_comm, embeddingRatio_of_ne _ erratumZero_ne_one, dist_erratumZero_erratumOne]
    change dist (2 * (0 : ℝ)) (2 * 1) / 1 = 2
    norm_num [Real.dist_eq]

private lemma allPairsGeomMean_twoMul :
    allPairsGeomMean (fun x : TwoPointSpace ↦ 2 * (x : ℝ)) = Real.sqrt 2 := by
  rw [allPairsGeomMean_def, card_twoPoint]
  simp_rw [prod_twoPoint, embeddingRatio_self, embeddingRatio_twoMul_offDiag.1,
    embeddingRatio_twoMul_offDiag.2]
  have hprod : (1 : ℝ) * 2 * (2 * 1) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [hprod, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
  norm_num

private lemma log_allPairsGeomMean_twoMul :
    Real.log (allPairsGeomMean (fun x : TwoPointSpace ↦ 2 * (x : ℝ))) = Real.log 2 / 2 := by
  rw [allPairsGeomMean_twoMul, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma allPairsDistortion_twoMul :
    allPairsDistortion (fun x : TwoPointSpace ↦ 2 * (x : ℝ)) = Real.log 2 / 2 := by
  rw [allPairsDistortion_def, card_twoPoint, log_allPairsGeomMean_twoMul]
  simp_rw [sum_twoPoint, embeddingRatio_self, embeddingRatio_twoMul_offDiag.1,
    embeddingRatio_twoMul_offDiag.2, Real.log_one]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : |(0 : ℝ) - Real.log 2 / 2| = Real.log 2 / 2 := by
    rw [zero_sub, abs_neg, abs_of_pos (half_pos hlog_pos)]
  have h2 : |Real.log 2 - Real.log 2 / 2| = Real.log 2 / 2 := by
    have : Real.log 2 - Real.log 2 / 2 = Real.log 2 / 2 := by ring
    rw [this, abs_of_pos (half_pos hlog_pos)]
  rw [h1, h2]
  ring

private lemma allPairsRescaledDistortion_twoMul :
    allPairsRescaledDistortion (fun x : TwoPointSpace ↦ 2 * (x : ℝ)) = Real.log 2 / 4 := by
  rw [allPairsRescaledDistortion_def, card_twoPoint, allPairsGeomMean_twoMul]
  simp_rw [sum_twoPoint]
  simp only [↓reduceIte, erratumZero_ne_one, erratumZero_ne_one.symm,
    embeddingRatio_twoMul_offDiag.1, embeddingRatio_twoMul_offDiag.2, Real.log_one, abs_zero]
  have hdiv : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hdiv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abs_of_pos (half_pos hlog_pos)]
  ring

/-- The all-pairs metric distortion is not invariant under constant rescaling of the metric: on
the two-point metric space $\{0, 1\} \subset \mathbb{R}$, the isometric inclusion $f_1(x) = x$
has all-pairs distortion `0`, whereas the $2$-scaled similarity $f_2(x) = 2 x$ has all-pairs
distortion $\log 2 / 2 \ne 0$. -/
theorem erratum_allPairsDistortion_not_scale_invariant :
    let f₁ : TwoPointSpace → ℝ := fun x ↦ (x : ℝ)
    let f₂ : TwoPointSpace → ℝ := fun x ↦ 2 * (x : ℝ)
    (∀ u v, dist (f₂ u) (f₂ v) = 2 * dist (f₁ u) (f₁ v)) ∧
    allPairsDistortion f₁ = 0 ∧
    allPairsDistortion f₂ = Real.log 2 / 2 ∧
    allPairsDistortion f₁ ≠ allPairsDistortion f₂ := by
  refine ⟨fun u v ↦ ?_, allPairsDistortion_id_twoPoint, allPairsDistortion_twoMul, ?_⟩
  · simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [allPairsDistortion_id_twoPoint, allPairsDistortion_twoMul]
    exact ne_of_lt (half_pos (Real.log_pos (by norm_num)))

/-- The unrescaled and rescaled all-pairs distortions do not agree in general because rescaling
$d_G$ preserves the diagonal convention $\rho_f'(v, v) = 1$: for the $2$-scaled similarity
$f_2(x) = 2 x$ on $\{0, 1\} \subset \mathbb{R}$, `allPairsDistortion f₂ = log 2 / 2` while
`allPairsRescaledDistortion f₂ = log 2 / 4`. -/
theorem erratum_allPairsDistortion_ne_rescaled :
    let f₂ : TwoPointSpace → ℝ := fun x ↦ 2 * (x : ℝ)
    allPairsDistortion f₂ = Real.log 2 / 2 ∧
    allPairsRescaledDistortion f₂ = Real.log 2 / 4 ∧
    allPairsDistortion f₂ ≠ allPairsRescaledDistortion f₂ := by
  refine ⟨allPairsDistortion_twoMul, allPairsRescaledDistortion_twoMul, ?_⟩
  rw [allPairsDistortion_twoMul, allPairsRescaledDistortion_twoMul]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end ErratumTwo

/-! ### 2. Repaired Off-Diagonal Metric Distortion Theory -/

section OffDiagonalGeneral

variable {G : Type*} [Fintype G]

/-- Repaired off-diagonal geometric mean of the distance ratios $d_X(u, v) / d_G(u, v)$ over all
distinct ordered pairs $(u, v) \in \mathrm{offDiag}(G)$. -/
def rawGeomMeanRatio (dG dX : G → G → ℝ) : ℝ :=
  (∏ p ∈ (Finset.univ : Finset G).offDiag, dX p.1 p.2 / dG p.1 p.2) ^
    (((Finset.univ : Finset G).offDiag.card : ℝ)⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2212_04406.rawGeomMeanRatio`. -/
theorem rawGeomMeanRatio_def (dG dX : G → G → ℝ) :
    rawGeomMeanRatio dG dX =
      (∏ p ∈ (Finset.univ : Finset G).offDiag, dX p.1 p.2 / dG p.1 p.2) ^
        (((Finset.univ : Finset G).offDiag.card : ℝ)⁻¹) := by
  rfl

/-- Repaired off-diagonal metric distortion: the mean absolute deviation of
$\log(d_X(u, v) / d_G(u, v))$ from $\log(\mathrm{rawGeomMeanRatio}\ d_G\ d_X)$ over all distinct
ordered pairs $(u, v) \in \mathrm{offDiag}(G)$. -/
def rawMetricDistortion (dG dX : G → G → ℝ) : ℝ :=
  (1 / ((Finset.univ : Finset G).offDiag.card : ℝ)) *
    ∑ p ∈ (Finset.univ : Finset G).offDiag,
      |Real.log (dX p.1 p.2 / dG p.1 p.2) - Real.log (rawGeomMeanRatio dG dX)|

/-- Definitional unfolding of `Papers.arxiv_2212_04406.rawMetricDistortion`. -/
theorem rawMetricDistortion_def (dG dX : G → G → ℝ) :
    rawMetricDistortion dG dX =
      (1 / ((Finset.univ : Finset G).offDiag.card : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset G).offDiag,
          |Real.log (dX p.1 p.2 / dG p.1 p.2) - Real.log (rawGeomMeanRatio dG dX)| := by
  rfl

private lemma card_univ_offDiag_eq :
    ((Finset.univ : Finset G).offDiag.card : ℕ) = Fintype.card G * (Fintype.card G - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, mul_one]

private lemma card_univ_offDiag_pos (hcard : 2 ≤ Fintype.card G) :
    0 < (Finset.univ : Finset G).offDiag.card := by
  rw [card_univ_offDiag_eq]
  exact Nat.mul_pos (by omega) (by omega)

private lemma card_univ_offDiag_cast_pos (hcard : 2 ≤ Fintype.card G) :
    (0 : ℝ) < ((Finset.univ : Finset G).offDiag.card : ℝ) :=
  Nat.cast_pos.mpr (card_univ_offDiag_pos hcard)

/-- Positivity of the off-diagonal geometric mean ratio when all off-diagonal distances are
positive. -/
theorem rawGeomMeanRatio_pos {dG dX : G → G → ℝ}
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) :
    0 < rawGeomMeanRatio dG dX := by
  rw [rawGeomMeanRatio_def]
  apply Real.rpow_pos_of_pos
  apply Finset.prod_pos
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  exact div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1

/-- The logarithm of the off-diagonal geometric mean equals the arithmetic mean of the logarithms
of the off-diagonal distance ratios. -/
theorem log_rawGeomMeanRatio_eq_mean {dG dX : G → G → ℝ}
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) :
    Real.log (rawGeomMeanRatio dG dX) =
      (((Finset.univ : Finset G).offDiag.card : ℝ)⁻¹) *
        ∑ p ∈ (Finset.univ : Finset G).offDiag, Real.log (dX p.1 p.2 / dG p.1 p.2) := by
  rw [rawGeomMeanRatio_def]
  have hprod_pos :
      0 < ∏ p ∈ (Finset.univ : Finset G).offDiag, dX p.1 p.2 / dG p.1 p.2 := by
    apply Finset.prod_pos
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1
  rw [Real.log_rpow hprod_pos, Real.log_prod]
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  exact (div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1).ne'

/-- The repaired off-diagonal metric distortion is always nonnegative. -/
theorem rawMetricDistortion_nonneg (dG dX : G → G → ℝ) :
    0 ≤ rawMetricDistortion dG dX := by
  rw [rawMetricDistortion_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Positive rescaling of `dG` by `β` and `dX` by `α` multiplies the off-diagonal geometric mean
ratio by `α / β` when `2 ≤ Fintype.card G`. -/
theorem rawGeomMeanRatio_smul {dG dX : G → G → ℝ} (hcard : 2 ≤ Fintype.card G)
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    rawGeomMeanRatio (fun u v ↦ β * dG u v) (fun u v ↦ α * dX u v) =
      (α / β) * rawGeomMeanRatio dG dX := by
  rw [rawGeomMeanRatio_def, rawGeomMeanRatio_def]
  have hfactor : ∀ p ∈ (Finset.univ : Finset G).offDiag,
      (α * dX p.1 p.2) / (β * dG p.1 p.2) = (α / β) * (dX p.1 p.2 / dG p.1 p.2) := by
    intro _ _
    ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_nonneg :
      0 ≤ ∏ p ∈ (Finset.univ : Finset G).offDiag, dX p.1 p.2 / dG p.1 p.2 := by
    apply Finset.prod_nonneg
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact (div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1).le
  have hαβ_pos : 0 < α / β := div_pos hα hβ
  have hN_ne : ((Finset.univ : Finset G).offDiag.card : ℝ) ≠ 0 :=
    (card_univ_offDiag_cast_pos hcard).ne'
  rw [Real.mul_rpow (pow_nonneg hαβ_pos.le _) hprod_nonneg,
    ← Real.rpow_natCast (α / β), ← Real.rpow_mul hαβ_pos.le,
    mul_inv_cancel₀ hN_ne, Real.rpow_one]

/-- **Exact rescaling invariance**: rescaling `dG` by `β > 0` and `dX` by `α > 0` leaves the
repaired off-diagonal metric distortion unchanged. -/
theorem rawMetricDistortion_smul {dG dX : G → G → ℝ} (hcard : 2 ≤ Fintype.card G)
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    rawMetricDistortion (fun u v ↦ β * dG u v) (fun u v ↦ α * dX u v) =
      rawMetricDistortion dG dX := by
  rw [rawMetricDistortion_def, rawMetricDistortion_def,
    rawGeomMeanRatio_smul hcard hpos hα hβ]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hratio_pos : 0 < dX p.1 p.2 / dG p.1 p.2 :=
    div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1
  have hαβ_pos : 0 < α / β := div_pos hα hβ
  have hgm_pos : 0 < rawGeomMeanRatio dG dX := rawGeomMeanRatio_pos hpos
  have heq : (α * dX p.1 p.2) / (β * dG p.1 p.2) = (α / β) * (dX p.1 p.2 / dG p.1 p.2) := by ring
  rw [heq, Real.log_mul hαβ_pos.ne' hratio_pos.ne', Real.log_mul hαβ_pos.ne' hgm_pos.ne']
  ring_nf

/-- Inverting the distance functions inverts the off-diagonal geometric mean ratio. -/
theorem rawGeomMeanRatio_swap {dG dX : G → G → ℝ}
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) :
    rawGeomMeanRatio dX dG = (rawGeomMeanRatio dG dX)⁻¹ := by
  rw [rawGeomMeanRatio_def, rawGeomMeanRatio_def]
  have hinv : ∀ p ∈ (Finset.univ : Finset G).offDiag,
      dG p.1 p.2 / dX p.1 p.2 = (dX p.1 p.2 / dG p.1 p.2)⁻¹ := by
    intro _ _
    rw [inv_div]
  rw [Finset.prod_congr rfl hinv, Finset.prod_inv_distrib, Real.inv_rpow]
  apply Finset.prod_nonneg
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  exact (div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1).le

/-- **Exact inverse-ratio symmetry**: swapping `dG` and `dX` (replacing every embedding ratio by
its reciprocal) leaves the repaired off-diagonal metric distortion unchanged. -/
theorem rawMetricDistortion_swap {dG dX : G → G → ℝ}
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) :
    rawMetricDistortion dX dG = rawMetricDistortion dG dX := by
  rw [rawMetricDistortion_def, rawMetricDistortion_def, rawGeomMeanRatio_swap hpos]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [← inv_div (dX p.1 p.2) (dG p.1 p.2), Real.log_inv, Real.log_inv]
  have : -Real.log (dX p.1 p.2 / dG p.1 p.2) - -Real.log (rawGeomMeanRatio dG dX) =
      -(Real.log (dX p.1 p.2 / dG p.1 p.2) - Real.log (rawGeomMeanRatio dG dX)) := by ring
  rw [this, abs_neg]

/-- Dividing every off-diagonal ratio by `rawGeomMeanRatio dG dX` reduces the off-diagonal
distortion to the mean of $|\log(\rho / \overline{\rho}_{\mathrm{geom}})|$. -/
theorem rawMetricDistortion_eq_rescaled {dG dX : G → G → ℝ}
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) :
    rawMetricDistortion dG dX =
      (1 / ((Finset.univ : Finset G).offDiag.card : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset G).offDiag,
          |Real.log ((dX p.1 p.2 / dG p.1 p.2) / rawGeomMeanRatio dG dX)| := by
  rw [rawMetricDistortion_def]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hratio_pos : 0 < dX p.1 p.2 / dG p.1 p.2 :=
    div_pos (hpos p.1 p.2 hne).2 (hpos p.1 p.2 hne).1
  have hgm_pos : 0 < rawGeomMeanRatio dG dX := rawGeomMeanRatio_pos hpos
  rw [Real.log_div hratio_pos.ne' hgm_pos.ne']

/-- Off-diagonal distortion vanishes if and only if all off-diagonal ratios are equal to a common
positive constant (namely `rawGeomMeanRatio dG dX`). -/
theorem rawMetricDistortion_eq_zero_iff {dG dX : G → G → ℝ} (hcard : 2 ≤ Fintype.card G)
    (hpos : ∀ u v : G, u ≠ v → 0 < dG u v ∧ 0 < dX u v) :
    rawMetricDistortion dG dX = 0 ↔
      ∃ c > 0, ∀ u v : G, u ≠ v → dX u v = c * dG u v := by
  have hN_pos : (0 : ℝ) < ((Finset.univ : Finset G).offDiag.card : ℝ) :=
    card_univ_offDiag_cast_pos hcard
  have hgm_pos : 0 < rawGeomMeanRatio dG dX := rawGeomMeanRatio_pos hpos
  constructor
  · intro hzero
    rw [rawMetricDistortion_def, mul_eq_zero] at hzero
    have hsum_zero :
        ∑ p ∈ (Finset.univ : Finset G).offDiag,
          |Real.log (dX p.1 p.2 / dG p.1 p.2) - Real.log (rawGeomMeanRatio dG dX)| = 0 :=
      hzero.resolve_left (div_pos one_pos hN_pos).ne'
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum_zero
    refine ⟨rawGeomMeanRatio dG dX, hgm_pos, fun u v hne ↦ ?_⟩
    have hmem : (u, v) ∈ (Finset.univ : Finset G).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, hne⟩
    have habs : |Real.log (dX u v / dG u v) - Real.log (rawGeomMeanRatio dG dX)| = 0 :=
      hterm (u, v) hmem
    have hlog : Real.log (dX u v / dG u v) = Real.log (rawGeomMeanRatio dG dX) :=
      sub_eq_zero.mp (abs_eq_zero.mp habs)
    have hdiv : dX u v / dG u v = rawGeomMeanRatio dG dX :=
      Real.log_injOn_pos (div_pos (hpos u v hne).2 (hpos u v hne).1) hgm_pos hlog
    exact (div_eq_iff (hpos u v hne).1.ne').mp hdiv
  · rintro ⟨c, hc, hconst⟩
    have hratio : ∀ p ∈ (Finset.univ : Finset G).offDiag, dX p.1 p.2 / dG p.1 p.2 = c := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [hconst p.1 p.2 hne, mul_div_cancel_right₀ c (hpos p.1 p.2 hne).1.ne']
    have hgm : rawGeomMeanRatio dG dX = c := by
      rw [rawGeomMeanRatio_def, Finset.prod_congr rfl hratio, Finset.prod_const,
        ← Real.rpow_natCast, ← Real.rpow_mul hc.le, mul_inv_cancel₀ hN_pos.ne', Real.rpow_one]
    rw [rawMetricDistortion_def, hgm]
    have hsum :
        ∑ p ∈ (Finset.univ : Finset G).offDiag,
          |Real.log (dX p.1 p.2 / dG p.1 p.2) - Real.log c| = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [hratio p hp, sub_self, abs_zero]
    rw [hsum, mul_zero]

end OffDiagonalGeneral

section MetricSpaceDistortion

variable {G X : Type*} [Fintype G] [MetricSpace G] [MetricSpace X]

/-- Repaired off-diagonal geometric mean embedding ratio of `f : G → X` between metric spaces. -/
def geomMeanEmbeddingRatio (f : G → X) : ℝ :=
  rawGeomMeanRatio dist (fun u v ↦ dist (f u) (f v))

/-- Definitional unfolding of `Papers.arxiv_2212_04406.geomMeanEmbeddingRatio`. -/
theorem geomMeanEmbeddingRatio_def (f : G → X) :
    geomMeanEmbeddingRatio f = rawGeomMeanRatio dist (fun u v ↦ dist (f u) (f v)) := by
  rfl

/-- Repaired off-diagonal metric distortion of `f : G → X` between metric spaces. -/
def metricDistortion (f : G → X) : ℝ :=
  rawMetricDistortion dist (fun u v ↦ dist (f u) (f v))

/-- Definitional unfolding of `Papers.arxiv_2212_04406.metricDistortion`. -/
theorem metricDistortion_def (f : G → X) :
    metricDistortion f = rawMetricDistortion dist (fun u v ↦ dist (f u) (f v)) := by
  rfl

omit [Fintype G] in
private lemma metric_offDiag_pos {f : G → X} (hf : Function.Injective f) (u v : G) (hne : u ≠ v) :
    0 < dist u v ∧ 0 < dist (f u) (f v) :=
  ⟨dist_pos.mpr hne, dist_pos.mpr fun h ↦ hne (hf h)⟩

/-- Positivity of the off-diagonal geometric mean embedding ratio for any injective map between
finite metric spaces. -/
theorem geomMeanEmbeddingRatio_pos {f : G → X} (hf : Function.Injective f) :
    0 < geomMeanEmbeddingRatio f :=
  rawGeomMeanRatio_pos (metric_offDiag_pos hf)

/-- The repaired metric distortion of any map between finite metric spaces is nonnegative. -/
theorem metricDistortion_nonneg (f : G → X) : 0 ≤ metricDistortion f :=
  rawMetricDistortion_nonneg dist (fun u v ↦ dist (f u) (f v))

/-- Rescaled form of the off-diagonal metric distortion for an injective map `f : G → X` between
finite metric spaces. -/
theorem metricDistortion_eq_rescaled {f : G → X} (hf : Function.Injective f) :
    metricDistortion f =
      (1 / ((Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset G).offDiag,
          |Real.log (embeddingRatio f p.1 p.2 / geomMeanEmbeddingRatio f)| := by
  rw [metricDistortion_def, rawMetricDistortion_eq_rescaled (metric_offDiag_pos hf),
    geomMeanEmbeddingRatio_def]
  have hcard_cast :
      ((Finset.univ : Finset G).offDiag.card : ℝ) =
        (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    have hle : Fintype.card G ≤ Fintype.card G * Fintype.card G := Nat.le_mul_self _
    rw [Nat.cast_sub hle, Nat.cast_mul]
    ring
  rw [hcard_cast]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  rw [embeddingRatio_of_ne f hne]

private lemma offDiag_bij_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (∀ p ∈ (Finset.univ : Finset β).offDiag,
        (e.symm p.1, e.symm p.2) ∈ (Finset.univ : Finset α).offDiag) ∧
    (∀ p₁ ∈ (Finset.univ : Finset β).offDiag, ∀ p₂ ∈ (Finset.univ : Finset β).offDiag,
        (e.symm p₁.1, e.symm p₁.2) = (e.symm p₂.1, e.symm p₂.2) → p₁ = p₂) ∧
    (∀ q ∈ (Finset.univ : Finset α).offDiag, ∃ p, ∃ _ : p ∈ (Finset.univ : Finset β).offDiag,
        (e.symm p.1, e.symm p.2) = q) := by
  refine ⟨fun p hp ↦ ?_, fun p₁ _ p₂ _ h ↦ ?_, fun q hq ↦ ?_⟩
  · have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      fun h ↦ hne (e.symm.injective h)⟩
  · exact Prod.ext (e.symm.injective (congrArg Prod.fst h))
      (e.symm.injective (congrArg Prod.snd h))
  · have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
    refine ⟨(e q.1, e q.2), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      fun h ↦ hne (e.injective h)⟩, ?_⟩
    ext <;> simp

/-- **Bijection symmetry**: for any bijection `e : G ≃ X` of finite metric spaces, the inverse
embedding has the same repaired metric distortion as `e`. -/
theorem metricDistortion_symm [Fintype X] (e : G ≃ X) :
    metricDistortion e.symm = metricDistortion e := by
  have hswap := rawMetricDistortion_swap (metric_offDiag_pos e.injective)
  rw [metricDistortion_def, metricDistortion_def, ← hswap]
  have hcard_eq :
      (Finset.univ : Finset X).offDiag.card = (Finset.univ : Finset G).offDiag.card := by
    rw [Finset.offDiag_card, Finset.offDiag_card, Finset.card_univ, Finset.card_univ,
      Fintype.card_congr e]
  obtain ⟨hmem, hinj, hsurj⟩ := offDiag_bij_equiv e
  have hgm_eq :
      rawGeomMeanRatio (dist : X → X → ℝ) (fun x y ↦ dist (e.symm x) (e.symm y)) =
        rawGeomMeanRatio (fun u v ↦ dist (e u) (e v)) dist := by
    rw [rawGeomMeanRatio_def, rawGeomMeanRatio_def, hcard_eq]
    congr 1
    exact Finset.prod_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) hmem hinj hsurj (by simp)
  rw [rawMetricDistortion_def, rawMetricDistortion_def, hcard_eq, hgm_eq]
  congr 1
  exact Finset.sum_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) hmem hinj hsurj (by simp)

/-- **Zero distortion iff similarity**: for an injective map `f : G → X` on a finite metric space
with at least two points, the repaired metric distortion vanishes if and only if `f` is a
similarity (`∃ c > 0, ∀ u v, dist (f u) (f v) = c * dist u v`). -/
theorem metricDistortion_eq_zero_iff_similarity (hcard : 2 ≤ Fintype.card G) {f : G → X}
    (hf : Function.Injective f) :
    metricDistortion f = 0 ↔ ∃ c > 0, ∀ u v : G, dist (f u) (f v) = c * dist u v := by
  rw [metricDistortion_def, rawMetricDistortion_eq_zero_iff hcard (metric_offDiag_pos hf)]
  constructor
  · rintro ⟨c, hc, hconst⟩
    refine ⟨c, hc, fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; simp
    · exact hconst u v h
  · rintro ⟨c, hc, hconst⟩
    exact ⟨c, hc, fun u v _ ↦ hconst u v⟩

end MetricSpaceDistortion

/-! ### 3. Graph Effective Edge Length and Combinatorial Metric Distortion -/

section GraphMetricDistortion

variable {V X : Type*} [Fintype V] [MetricSpace X]

/-- The **effective edge length** $l_e$ of a graph `H` embedded via `f : V → X`, defined as the
off-diagonal geometric mean of the ratios `dist (f u) (f v) / (H.dist u v : ℝ)`. -/
def graphEffectiveEdgeLength (H : SimpleGraph V) (f : V → X) : ℝ :=
  rawGeomMeanRatio (fun u v ↦ (H.dist u v : ℝ)) (fun u v ↦ dist (f u) (f v))

/-- Definitional unfolding of `Papers.arxiv_2212_04406.graphEffectiveEdgeLength`. -/
theorem graphEffectiveEdgeLength_def (H : SimpleGraph V) (f : V → X) :
    graphEffectiveEdgeLength H f =
      rawGeomMeanRatio (fun u v ↦ (H.dist u v : ℝ)) (fun u v ↦ dist (f u) (f v)) := by
  rfl

/-- The repaired off-diagonal metric distortion of a graph `H` with its combinatorial metric
embedded into a metric space `X` via `f : V → X`. -/
def graphMetricDistortion (H : SimpleGraph V) (f : V → X) : ℝ :=
  rawMetricDistortion (fun u v ↦ (H.dist u v : ℝ)) (fun u v ↦ dist (f u) (f v))

/-- Definitional unfolding of `Papers.arxiv_2212_04406.graphMetricDistortion`. -/
theorem graphMetricDistortion_def (H : SimpleGraph V) (f : V → X) :
    graphMetricDistortion H f =
      rawMetricDistortion (fun u v ↦ (H.dist u v : ℝ)) (fun u v ↦ dist (f u) (f v)) := by
  rfl

omit [Fintype V] in
private lemma graph_offDiag_pos {H : SimpleGraph V} (hconn : H.Connected) {f : V → X}
    (hf : Function.Injective f) (u v : V) (hne : u ≠ v) :
    0 < (H.dist u v : ℝ) ∧ 0 < dist (f u) (f v) :=
  ⟨Nat.cast_pos.mpr (hconn.pos_dist_of_ne hne), dist_pos.mpr fun h ↦ hne (hf h)⟩

/-- Positivity of the effective edge length for an injective embedding of a connected finite
graph. -/
theorem graphEffectiveEdgeLength_pos {H : SimpleGraph V} (hconn : H.Connected) {f : V → X}
    (hf : Function.Injective f) : 0 < graphEffectiveEdgeLength H f :=
  rawGeomMeanRatio_pos (graph_offDiag_pos hconn hf)

/-- The graph metric distortion of any embedding of a finite graph is nonnegative. -/
theorem graphMetricDistortion_nonneg (H : SimpleGraph V) (f : V → X) :
    0 ≤ graphMetricDistortion H f :=
  rawMetricDistortion_nonneg _ _

/-- A connected finite graph on at least two vertices has zero graph metric distortion under an
injective embedding `f : V → X` if and only if `dist (f u) (f v)` is a positive constant multiple
of the combinatorial graph distance `H.dist u v`. -/
theorem graphMetricDistortion_eq_zero_iff {H : SimpleGraph V} (hconn : H.Connected)
    (hcard : 2 ≤ Fintype.card V) {f : V → X} (hf : Function.Injective f) :
    graphMetricDistortion H f = 0 ↔
      ∃ c > 0, ∀ u v : V, dist (f u) (f v) = c * (H.dist u v : ℝ) := by
  rw [graphMetricDistortion_def,
    rawMetricDistortion_eq_zero_iff hcard (graph_offDiag_pos hconn hf)]
  constructor
  · rintro ⟨c, hc, hconst⟩
    refine ⟨c, hc, fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; simp
    · exact hconst u v h
  · rintro ⟨c, hc, hconst⟩
    exact ⟨c, hc, fun u v _ ↦ hconst u v⟩

end GraphMetricDistortion

section GraphWitnesses

/-- Helper constructing a point in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
private def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma dist_euclid2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (euclid2 x₁ y₁) (euclid2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [euclid2, Real.dist_eq, sq_abs]

/-- Equilateral triangle embedding of `Fin 3` into $\mathbb{R}^2$ with unit side length:
$(0, 0)$, $(1, 0)$, and $(1/2, \sqrt{3}/2)$. -/
def equilateralEmbedding : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => euclid2 0 0
  | 1 => euclid2 1 0
  | 2 => euclid2 (1 / 2) (Real.sqrt 3 / 2)

private lemma dist_equilateralEmbedding_of_ne {u v : Fin 3} (h : u ≠ v) :
    dist (equilateralEmbedding u) (equilateralEmbedding v) = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases u <;> fin_cases v
  · exact absurd rfl h
  · simp [equilateralEmbedding, dist_euclid2]
  · simp only [equilateralEmbedding, dist_euclid2]
    rw [show ((0 : ℝ) - 1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 by ring_nf; linarith,
      Real.sqrt_one]
  · simp [equilateralEmbedding, dist_euclid2]
  · exact absurd rfl h
  · simp only [equilateralEmbedding, dist_euclid2]
    rw [show ((1 : ℝ) - 1 / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 by ring_nf; linarith,
      Real.sqrt_one]
  · simp only [equilateralEmbedding, dist_euclid2]
    rw [show ((1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 = 1 by ring_nf; linarith,
      Real.sqrt_one]
  · simp only [equilateralEmbedding, dist_euclid2]
    rw [show ((1 / 2 : ℝ) - 1) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 = 1 by ring_nf; linarith,
      Real.sqrt_one]
  · exact absurd rfl h

private lemma equilateralEmbedding_injective : Function.Injective equilateralEmbedding := by
  intro u v h
  by_contra hne
  have hd := dist_equilateralEmbedding_of_ne hne
  rw [h, dist_self] at hd
  norm_num at hd

/-- The unit equilateral triangle embedding of the complete graph $K_3$ in $\mathbb{R}^2$ has
effective edge length `1`. -/
theorem graphEffectiveEdgeLength_top_equilateral :
    graphEffectiveEdgeLength (⊤ : SimpleGraph (Fin 3)) equilateralEmbedding = 1 := by
  rw [graphEffectiveEdgeLength_def, rawGeomMeanRatio_def]
  have hones : ∀ p ∈ (Finset.univ : Finset (Fin 3)).offDiag,
      dist (equilateralEmbedding p.1) (equilateralEmbedding p.2) /
        (((⊤ : SimpleGraph (Fin 3)).dist p.1 p.2 : ℕ) : ℝ) = 1 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    rw [dist_equilateralEmbedding_of_ne hne, SimpleGraph.dist_top_of_ne hne]
    norm_num
  rw [Finset.prod_congr rfl hones, Finset.prod_const_one, Real.one_rpow]

/-- The unit equilateral triangle embedding of the complete graph $K_3$ in $\mathbb{R}^2$ has
zero graph metric distortion. -/
theorem graphMetricDistortion_top_equilateral :
    graphMetricDistortion (⊤ : SimpleGraph (Fin 3)) equilateralEmbedding = 0 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  rw [graphMetricDistortion_eq_zero_iff hconn (by simp) equilateralEmbedding_injective]
  refine ⟨1, one_pos, fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; simp
  · rw [dist_equilateralEmbedding_of_ne h, SimpleGraph.dist_top_of_ne h]
    norm_num

/-- Right-angle embedding of the 3-vertex path graph $P_3$ into $\mathbb{R}^2$:
$0 \mapsto (0, 0)$, $1 \mapsto (1, 0)$, $2 \mapsto (1, 1)$. -/
def rightAnglePathEmbedding : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => euclid2 0 0
  | 1 => euclid2 1 0
  | 2 => euclid2 1 1

private lemma pathThree_dist_01 : (SimpleGraph.pathGraph 3).dist 0 1 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))

private lemma pathThree_dist_12 : (SimpleGraph.pathGraph 3).dist 1 2 = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))

private lemma pathThree_dist_02 : (SimpleGraph.pathGraph 3).dist 0 2 = 2 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hnadj : ¬(SimpleGraph.pathGraph 3).Adj 0 2 := by
    rw [SimpleGraph.pathGraph_adj]
    decide
  have hgt : 1 < (SimpleGraph.pathGraph 3).dist 0 2 :=
    hconn.one_lt_dist_of_ne_of_not_adj (by decide) hnadj
  have hle : (SimpleGraph.pathGraph 3).dist 0 2 ≤ 2 := by
    have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil))
  omega

private lemma offDiag_fin3 :
    (Finset.univ : Finset (Fin 3)).offDiag =
      {(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)} := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma rightAngle_ratios :
    dist (rightAnglePathEmbedding 0) (rightAnglePathEmbedding 1) /
      (((SimpleGraph.pathGraph 3).dist 0 1 : ℕ) : ℝ) = 1 ∧
    dist (rightAnglePathEmbedding 1) (rightAnglePathEmbedding 0) /
      (((SimpleGraph.pathGraph 3).dist 1 0 : ℕ) : ℝ) = 1 ∧
    dist (rightAnglePathEmbedding 1) (rightAnglePathEmbedding 2) /
      (((SimpleGraph.pathGraph 3).dist 1 2 : ℕ) : ℝ) = 1 ∧
    dist (rightAnglePathEmbedding 2) (rightAnglePathEmbedding 1) /
      (((SimpleGraph.pathGraph 3).dist 2 1 : ℕ) : ℝ) = 1 ∧
    dist (rightAnglePathEmbedding 0) (rightAnglePathEmbedding 2) /
      (((SimpleGraph.pathGraph 3).dist 0 2 : ℕ) : ℝ) = Real.sqrt 2 / 2 ∧
    dist (rightAnglePathEmbedding 2) (rightAnglePathEmbedding 0) /
      (((SimpleGraph.pathGraph 3).dist 2 0 : ℕ) : ℝ) = Real.sqrt 2 / 2 := by
  have h01 : dist (rightAnglePathEmbedding 0) (rightAnglePathEmbedding 1) /
      (((SimpleGraph.pathGraph 3).dist 0 1 : ℕ) : ℝ) = 1 := by
    rw [pathThree_dist_01]; simp [rightAnglePathEmbedding, dist_euclid2]
  have h12 : dist (rightAnglePathEmbedding 1) (rightAnglePathEmbedding 2) /
      (((SimpleGraph.pathGraph 3).dist 1 2 : ℕ) : ℝ) = 1 := by
    rw [pathThree_dist_12]; simp [rightAnglePathEmbedding, dist_euclid2]
  have h02 : dist (rightAnglePathEmbedding 0) (rightAnglePathEmbedding 2) /
      (((SimpleGraph.pathGraph 3).dist 0 2 : ℕ) : ℝ) = Real.sqrt 2 / 2 := by
    rw [pathThree_dist_02]; simp only [rightAnglePathEmbedding, dist_euclid2, Nat.cast_ofNat]
    norm_num
  refine ⟨h01, ?_, h12, ?_, h02, ?_⟩ <;>
    rw [dist_comm, SimpleGraph.dist_comm] <;> assumption

private lemma log_sqrt_two_div_two : Real.log (Real.sqrt 2 / 2) = -(Real.log 2 / 2) := by
  rw [Real.log_div (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (by norm_num),
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma rightAnglePathEmbedding_injective : Function.Injective rightAnglePathEmbedding := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)
      (by simp [rightAnglePathEmbedding, euclid2])
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)
      (by simp [rightAnglePathEmbedding, euclid2])
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)
      (by simp [rightAnglePathEmbedding, euclid2])
  · rfl
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h)
      (by simp [rightAnglePathEmbedding, euclid2])
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h)
      (by simp [rightAnglePathEmbedding, euclid2])
  · exact absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h)
      (by simp [rightAnglePathEmbedding, euclid2])
  · rfl

/-- Exact distortion of the right-angle embedding of the 3-vertex path $P_3$ into $\mathbb{R}^2$:
the six off-diagonal log-ratios are $(0, 0, 0, 0, -\frac{1}{2}\log 2, -\frac{1}{2}\log 2)$ with
mean $-\frac{1}{6}\log 2$, giving mean absolute deviation $\frac{2}{9}\log 2$. -/
theorem graphMetricDistortion_pathThree_rightAngle :
    graphMetricDistortion (SimpleGraph.pathGraph 3) rightAnglePathEmbedding =
      (2 / 9 : ℝ) * Real.log 2 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hpos := graph_offDiag_pos hconn rightAnglePathEmbedding_injective
  have hcard6 : ((Finset.univ : Finset (Fin 3)).offDiag.card : ℝ) = 6 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]; norm_num
  obtain ⟨r01, r10, r12, r21, r02, r20⟩ := rightAngle_ratios
  have hlog_gm :
      Real.log (rawGeomMeanRatio (fun u v ↦ ((SimpleGraph.pathGraph 3).dist u v : ℝ))
        (fun u v ↦ dist (rightAnglePathEmbedding u) (rightAnglePathEmbedding v))) =
        -(Real.log 2 / 6) := by
    rw [log_rawGeomMeanRatio_eq_mean hpos, hcard6, offDiag_fin3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton, and_false,
      false_and]
    rw [r01, r10, r12, r21, r02, r20, Real.log_one, log_sqrt_two_div_two]
    ring
  rw [graphMetricDistortion_def, rawMetricDistortion_def, hcard6, hlog_gm, offDiag_fin3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton, and_false,
    false_and]
  rw [r01, r10, r12, r21, r02, r20, Real.log_one, log_sqrt_two_div_two]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : |(0 : ℝ) - -(Real.log 2 / 6)| = Real.log 2 / 6 := by
    rw [sub_neg_eq_add, zero_add, abs_of_pos (by positivity)]
  have h2 : |-(Real.log 2 / 2) - -(Real.log 2 / 6)| = Real.log 2 / 3 := by
    rw [show -(Real.log 2 / 2) - -(Real.log 2 / 6) = -(Real.log 2 / 3) by ring, abs_neg,
      abs_of_pos (by positivity)]
  rw [h1, h2]
  ring

/-- The right-angle embedding of $P_3$ into $\mathbb{R}^2$ has strictly positive graph metric
distortion. -/
theorem graphMetricDistortion_pathThree_rightAngle_pos :
    0 < graphMetricDistortion (SimpleGraph.pathGraph 3) rightAnglePathEmbedding := by
  rw [graphMetricDistortion_pathThree_rightAngle]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end GraphWitnesses


/-! ### 4. Hard Annulus Random Geometric Graphs (Section 2.4 & Section 6.2) -/


section HardAnnulusGraph

open SimpleGraph

variable {V X : Type*} [PseudoMetricSpace X]

/-- The **hard annulus random geometric graph** of an embedding `Ψ : V → X` with connection
length `l` and tolerance `p`: distinct vertices `u` and `v` are adjacent iff
$|d(\Psi(u), \Psi(v)) - l| \le l p$. -/
def hardAnnulusGraph (Ψ : V → X) (l p : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ |Dist.dist (Ψ u) (Ψ v) - l| ≤ l * p
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Papers.arxiv_2212_04406.hardAnnulusGraph`. -/
theorem hardAnnulusGraph_def (Ψ : V → X) (l p : ℝ) :
    hardAnnulusGraph Ψ l p =
      { Adj := fun u v ↦ u ≠ v ∧ |Dist.dist (Ψ u) (Ψ v) - l| ≤ l * p
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem hardAnnulusGraph_adj_iff (Ψ : V → X) (l p : ℝ) (u v : V) :
    (hardAnnulusGraph Ψ l p).Adj u v ↔ u ≠ v ∧ |Dist.dist (Ψ u) (Ψ v) - l| ≤ l * p := by
  rfl

/-- Classical decidability of adjacency in `Papers.arxiv_2212_04406.hardAnnulusGraph`. -/
instance instDecidableRelHardAnnulusGraphAdj (Ψ : V → X) (l p : ℝ) :
    DecidableRel (hardAnnulusGraph Ψ l p).Adj :=
  Classical.decRel _

/-- Adjacency in `hardAnnulusGraph Ψ l p` is equivalent to `u ≠ v` and distance lying in the
closed annulus interval $[l(1 - p), l(1 + p)]$. -/
theorem hardAnnulusGraph_adj_iff_mem_Icc (Ψ : V → X) {l p : ℝ} (u v : V) :
    (hardAnnulusGraph Ψ l p).Adj u v ↔
      u ≠ v ∧ Dist.dist (Ψ u) (Ψ v) ∈ Set.Icc (l * (1 - p)) (l * (1 + p)) := by
  rw [hardAnnulusGraph_adj_iff, Set.mem_Icc, abs_sub_le_iff]
  constructor
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, by linarith, by linarith⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, by linarith, by linarith⟩

/-- At tolerance `p = 1`, the hard annulus graph `hardAnnulusGraph Ψ l 1` coincides with the
classic random geometric graph `SimpleGraph.geometricGraph Ψ (2 * l)` of connection radius
$\epsilon = 2l$ (for any `l : ℝ`). -/
theorem hardAnnulusGraph_tolerance_one_eq_geometricGraph (Ψ : V → X) (l : ℝ) :
    hardAnnulusGraph Ψ l 1 = geometricGraph Ψ (2 * l) := by
  ext u v
  rw [hardAnnulusGraph_adj_iff_mem_Icc, geometricGraph_adj, Set.mem_Icc]
  have h1 : l * (1 - 1) = 0 := by ring
  have h2 : l * (1 + 1) = 2 * l := by ring
  rw [h1, h2]
  exact ⟨fun ⟨hne, _, hle⟩ ↦ ⟨hne, hle⟩, fun ⟨hne, hle⟩ ↦ ⟨hne, dist_nonneg, hle⟩⟩

/-- Increasing the tolerance `p` (for `l ≥ 0`) only adds edges to `hardAnnulusGraph`. -/
theorem hardAnnulusGraph_mono_tolerance (Ψ : V → X) {l p₁ p₂ : ℝ} (hl : 0 ≤ l) (hp : p₁ ≤ p₂) :
    hardAnnulusGraph Ψ l p₁ ≤ hardAnnulusGraph Ψ l p₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hp hl)⟩

/-- Edge-count monotonicity in the tolerance `p` (explaining why smaller tolerance values such as
$p = 0.25$ yield sparser graphs than $p = 1$). -/
theorem card_edgeFinset_hardAnnulusGraph_mono [Fintype V] (Ψ : V → X) {l p₁ p₂ : ℝ} (hl : 0 ≤ l)
    (hp : p₁ ≤ p₂) :
    (hardAnnulusGraph Ψ l p₁).edgeFinset.card ≤ (hardAnnulusGraph Ψ l p₂).edgeFinset.card := by
  classical
  exact Finset.card_le_card (edgeFinset_mono (hardAnnulusGraph_mono_tolerance Ψ hl hp))

/-- Every edge in `hardAnnulusGraph Ψ l p` has length in $[l(1 - p), l(1 + p)]$. -/
theorem hardAnnulusGraph_adj_dist_bounds {Ψ : V → X} {l p : ℝ} {u v : V}
    (h : (hardAnnulusGraph Ψ l p).Adj u v) :
    l * (1 - p) ≤ Dist.dist (Ψ u) (Ψ v) ∧ Dist.dist (Ψ u) (Ψ v) ≤ l * (1 + p) :=
  ((hardAnnulusGraph_adj_iff_mem_Icc Ψ u v).mp h).2

/-- Every walk of length `k` in `hardAnnulusGraph Ψ l p` connects endpoints at ambient distance
at most $k \cdot l (1 + p)$. -/
theorem dist_le_walk_length_mul_of_hardAnnulusGraph (Ψ : V → X) {l p : ℝ} {u v : V}
    (w : (hardAnnulusGraph Ψ l p).Walk u v) :
    Dist.dist (Ψ u) (Ψ v) ≤ (w.length : ℝ) * (l * (1 + p)) := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    calc Dist.dist (Ψ a) (Ψ c)
        ≤ Dist.dist (Ψ a) (Ψ b) + Dist.dist (Ψ b) (Ψ c) := dist_triangle _ _ _
      _ ≤ l * (1 + p) + (w.length : ℝ) * (l * (1 + p)) :=
          add_le_add (hardAnnulusGraph_adj_dist_bounds hab).2 ih
      _ = ((w.length + 1 : ℕ) : ℝ) * (l * (1 + p)) := by push_cast; ring

/-- Metric upper bound via combinatorial graph distance for reachable pairs in
`hardAnnulusGraph Ψ l p`: $d(\Psi(u), \Psi(v)) \le d_G(u, v) \cdot l (1 + p)$. -/
theorem dist_le_graphDist_mul_of_hardAnnulusGraph (Ψ : V → X) {l p : ℝ} {u v : V}
    (hreach : (hardAnnulusGraph Ψ l p).Reachable u v) :
    Dist.dist (Ψ u) (Ψ v) ≤ ((hardAnnulusGraph Ψ l p).dist u v : ℝ) * (l * (1 + p)) := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  exact hw ▸ dist_le_walk_length_mul_of_hardAnnulusGraph Ψ w

end HardAnnulusGraph

section UnitSquareWitness

open SimpleGraph

private def squarePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma dist_squarePoint (x₁ y₁ x₂ y₂ : ℝ) :
    Dist.dist (squarePoint x₁ y₁) (squarePoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [squarePoint, Real.dist_eq, sq_abs]

/-- Vertices of the unit square in $\mathbb{R}^2$ ordered cyclically:
$(0, 0), (1, 0), (1, 1), (0, 1)$. -/
def unitSquareVertices : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => squarePoint 0 0
  | 1 => squarePoint 1 0
  | 2 => squarePoint 1 1
  | 3 => squarePoint 0 1

private lemma dist_unitSquare_cases :
    ∀ u v : Fin 4,
      (u = v → Dist.dist (unitSquareVertices u) (unitSquareVertices v) = 0) ∧
      ((cycleGraph 4).Adj u v → Dist.dist (unitSquareVertices u) (unitSquareVertices v) = 1) ∧
      (u ≠ v → ¬(cycleGraph 4).Adj u v →
        Dist.dist (unitSquareVertices u) (unitSquareVertices v) = Real.sqrt 2) := by
  intro u v
  fin_cases u <;> fin_cases v <;>
    refine ⟨fun heq ↦ ?_, fun h ↦ ?_, fun hne hnadj ↦ ?_⟩ <;>
    first
    | exact absurd heq (by decide)
    | exact absurd (by decide : (cycleGraph 4).Adj _ _) hnadj
    | exact absurd h (by decide)
    | exact absurd rfl hne
    | norm_num [unitSquareVertices, dist_squarePoint]

private lemma sqrt_two_gt_five_quarters : (5 / 4 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- On the unit square vertices with $l = 1$ and $p = 1/4$, the hard annulus graph equals the
4-cycle $C_4$ (excluding the two diagonals of length $\sqrt{2} > 5/4$). -/
theorem hardAnnulusGraph_unitSquare_quarter_eq_cycleGraph :
    hardAnnulusGraph unitSquareVertices 1 (1 / 4) = cycleGraph 4 := by
  ext u v
  rw [hardAnnulusGraph_adj_iff_mem_Icc, Set.mem_Icc]
  have hlo : (1 : ℝ) * (1 - 1 / 4) = 3 / 4 := by norm_num
  have hhi : (1 : ℝ) * (1 + 1 / 4) = 5 / 4 := by norm_num
  rw [hlo, hhi]
  have hcases := dist_unitSquare_cases u v
  constructor
  · rintro ⟨hne, _, hle⟩
    by_contra hnadj
    have hdiag := hcases.2.2 hne hnadj
    linarith [sqrt_two_gt_five_quarters]
  · intro hadj
    have hne : u ≠ v := (cycleGraph 4).ne_of_adj hadj
    have hd : Dist.dist (unitSquareVertices u) (unitSquareVertices v) = 1 := hcases.2.1 hadj
    exact ⟨hne, by linarith, by linarith⟩

/-- At tolerance $p = 1/4$, the hard annulus graph on the unit square is connected. -/
theorem connected_hardAnnulusGraph_unitSquare_quarter :
    (hardAnnulusGraph unitSquareVertices 1 (1 / 4)).Connected := by
  rw [hardAnnulusGraph_unitSquare_quarter_eq_cycleGraph]
  exact connected_cycleGraph_add_one

/-- On the unit square vertices with $l = 1$ and $p = 1$ (equivalently `geometricGraph _ 2`), the
hard annulus graph equals the complete graph $K_4$. -/
theorem hardAnnulusGraph_unitSquare_one_eq_top :
    hardAnnulusGraph unitSquareVertices 1 1 = (⊤ : SimpleGraph (Fin 4)) := by
  rw [hardAnnulusGraph_tolerance_one_eq_geometricGraph]
  ext u v
  rw [geometricGraph_adj, top_adj]
  have hcases := dist_unitSquare_cases u v
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  by_cases hadj : (cycleGraph 4).Adj u v
  · rw [hcases.2.1 hadj]; norm_num
  · rw [hcases.2.2 hne hadj]; linarith [sqrt_two_le_two]

/-- At tolerance $p = 1/4$, the hard annulus graph on the unit square has `4` edges. -/
theorem card_edgeFinset_hardAnnulusGraph_unitSquare_quarter :
    (hardAnnulusGraph unitSquareVertices 1 (1 / 4)).edgeFinset.card = 4 := by
  have hedge :
      (hardAnnulusGraph unitSquareVertices 1 (1 / 4)).edgeFinset = (cycleGraph 4).edgeFinset := by
    ext e
    rw [mem_edgeFinset, mem_edgeFinset, hardAnnulusGraph_unitSquare_quarter_eq_cycleGraph]
  rw [hedge]
  have hsum : ∑ v : Fin 4, (cycleGraph 4).degree v = 2 * (cycleGraph 4).edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges _
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 :=
    fun _ ↦ cycleGraph_degree_three_le (n := 1)
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- At tolerance $p = 1$, the hard annulus graph on the unit square has `6` edges (strictly denser
than at $p = 1/4$). -/
theorem card_edgeFinset_hardAnnulusGraph_unitSquare_one :
    (hardAnnulusGraph unitSquareVertices 1 1).edgeFinset.card = 6 := by
  have hedge :
      (hardAnnulusGraph unitSquareVertices 1 1).edgeFinset =
        (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
    ext e
    rw [mem_edgeFinset, mem_edgeFinset, hardAnnulusGraph_unitSquare_one_eq_top]
  rw [hedge, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

end UnitSquareWitness

end Papers.arxiv_2212_04406

end

