module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Bate and Ana Lucía García Pulido,
"Bi-Lipschitz embeddings of the space of unordered m-tuples with a partial transportation metric",
arXiv:2212.01280, https://arxiv.org/abs/2212.01280 (DOI: 10.1007/s00208-024-02831-x,
Mathematische Annalen, 2024). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.WhitneyDecomposition
public import PaperLib.Topology.MetricSpace.ShortcutMetric
public import PaperLib.MeasureTheory.OptimalTransport.AlmgrenEmbedding

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Coordinate Projections and Upper Lipschitz Bound on Unordered Tuples

This module formalizes the local coordinate system and upper Lipschitz bound for the global
coordinate embedding of unordered `m`-tuples $\mathcal{A}_m(\Omega^*)$ into the $\ell_2$-sum
$\mathcal{T} = \sum_{Q \in \mathcal{C}} \mathcal{A}_m(\mathbb{R}^{n+1})$ from Section 4
(`\label{lsum-def}` through `\label{vectorbetterLip}`) of David Bate and Ana Lucía García Pulido,
*Bi-Lipschitz embeddings of the space of unordered $m$-tuples with a partial transportation metric*
(`arXiv:2212.01280`).

1. **$\ell_2$-sum of unordered-tuple spaces (`Papers.«arxiv-2212.01280».TupleL2Sum`)**:
   square-summable families `(i : ι) → UnorderedTuple m X` endowed with the $\ell_2$-metric
   $\sqrt{\sum_i W_2^2(a_i, b_i)}$, with the triangle inequality established via `lp _ 2`.
2. **Whitney shortcut distance estimates**: frontier and complement distance bounds
   $\sqrt{n}\,\ell(Q) \le \mathrm{dist}(x, \Omega^c) \le 5\sqrt{n}\,\ell(Q)$, equality with
   Euclidean distance on neighboring Whitney cubes, and two-sided bounds
   $(\ell(Q) + \ell(Q'))/8 \le \delta(x, y) \le 5\sqrt{n}\,(\ell(Q) + \ell(Q'))$ for
   non-neighboring cubes.
3. **Local coordinate maps (`Papers.«arxiv-2212.01280».localCutoff`,
   `Papers.«arxiv-2212.01280».localAffine`, `Papers.«arxiv-2212.01280».localCoordMap`)**:
   Lipschitz cutoff and affine lift maps $\phi_Q : \Omega^* \to \mathbb{R}^{n+1}$ satisfying
   all six Euclidean, support, norm, local-isometry, shortcut-Lipschitz, and lower-bound
   properties.
4. **Pushforward coordinate projections (`Papers.«arxiv-2212.01280».coordProj`,
   `Papers.«arxiv-2212.01280».coordEmbedding`)**: finite-support pushforwards $\phi_Q^*$
   assembling into the global map $\phi^* : \mathcal{A}_m(\Omega^*) \to \mathcal{T}$ with
   explicit upper Lipschitz bound
   $\sum_{Q} W_2(\phi_Q^*(p), \phi_Q^*(q))^2 \le 2 \cdot 9^2 \cdot 12^n (n + 1) W_2^2(p, q)$.

## Main declarations

- `Papers.«arxiv-2212.01280».TupleL2Sum`, `Papers.«arxiv-2212.01280».TupleL2Sum.ext`,
  `Papers.«arxiv-2212.01280».TupleL2Sum.instZero`,
  `Papers.«arxiv-2212.01280».TupleL2Sum.summable_dist_sq`,
  `Papers.«arxiv-2212.01280».TupleL2Sum.instMetricSpace`,
  `Papers.«arxiv-2212.01280».TupleL2Sum.dist_eq_sqrt_tsum`,
  `Papers.«arxiv-2212.01280».TupleL2Sum.dist_sq_eq_tsum`.
- `Papers.«arxiv-2212.01280».whitney_infDist_frontier_bounds`,
  `Papers.«arxiv-2212.01280».whitney_infDist_compl_bounds`,
  `Papers.«arxiv-2212.01280».whitney_shortcutDist_of_areNeighbors`,
  `Papers.«arxiv-2212.01280».whitney_shortcutDist_of_not_areNeighbors`.
- `Papers.«arxiv-2212.01280».localCutoff`, `Papers.«arxiv-2212.01280».localAffine`,
  `Papers.«arxiv-2212.01280».localCoordMap` and the six coordinate-map properties
  (`localCoordMap_lipschitz_euclidean`, `localCoordMap_eq_zero_of_notMem_thickening`,
  `localCoordMap_eq_zero_of_notMem_cthickening`, `exists_neighbor_mem_of_localCoordMap_ne_zero`,
  `norm_localCoordMap_le`, `norm_localCoordMap_sub_eq_of_mem`,
  `norm_localCoordMap_le_eight_mul_dist_boundary`, `localCoordMap_lipschitz_shortcut`,
  `localCoordMap_ge_sideLength_of_notMem`, `localCoordMap_lower_bound_euclidean`,
  `localCoordMap_lower_bound_shortcut`).
- `Papers.«arxiv-2212.01280».coordProj`, `Papers.«arxiv-2212.01280».finite_support_coordProj`,
  `Papers.«arxiv-2212.01280».coordEmbedding`,
  `Papers.«arxiv-2212.01280».coordEmbedding_lipschitz_sq`,
  `Papers.«arxiv-2212.01280».coordEmbedding_dist_sq_le`,
  `Papers.«arxiv-2212.01280».coordEmbedding_dist_le`.

## Source correspondence

- `shortcut-almgren.tex`, Section 4 (`\label{coord-proj}`),
  lines 462–718:
  - Definition `\label{lsum-def}`: `Papers.«arxiv-2212.01280».TupleL2Sum`,
    `Papers.«arxiv-2212.01280».TupleL2Sum.instMetricSpace`.
  - Lemma `\label{whitney-delta}` (equations `\eqref{length-dist-boundary}`–`\eqref{not-nbour}`):
    `Papers.«arxiv-2212.01280».whitney_infDist_frontier_bounds`,
    `Papers.«arxiv-2212.01280».whitney_infDist_compl_bounds`,
    `Papers.«arxiv-2212.01280».whitney_shortcutDist_of_areNeighbors`,
    `Papers.«arxiv-2212.01280».whitney_shortcutDist_of_not_areNeighbors`.
  - Lemma `\label{deltaembedding}`: `Papers.«arxiv-2212.01280».localCutoff`,
    `Papers.«arxiv-2212.01280».localAffine`, `Papers.«arxiv-2212.01280».localCoordMap` and items
    (1)–(6) above.
  - Definition `\label{vectembed}`: `Papers.«arxiv-2212.01280».coordProj`.
  - Definition `\label{sum-of-wass}`: `Papers.«arxiv-2212.01280».finite_support_coordProj`,
    `Papers.«arxiv-2212.01280».coordEmbedding`.
  - Lemma `\label{vectorbetterLip}`: `Papers.«arxiv-2212.01280».coordEmbedding_lipschitz_sq`,
    `Papers.«arxiv-2212.01280».coordEmbedding_dist_sq_le`,
    `Papers.«arxiv-2212.01280».coordEmbedding_dist_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_01280

open Set Metric EuclideanGeometry MeasureTheory

/-! ### 1. The `ℓ₂`-Sum of Unordered-Tuple Spaces -/

/-- The $\ell_2$-sum $\sum_{i \in \iota} \mathcal{A}_m(X)$ of unordered `m`-tuples in `X`,
consisting of families `i ↦ a_i` with `∑' i, dist (a i) 0 ^ 2 < ∞`. -/
structure TupleL2Sum (ι : Type*) (m : ℕ) (X : Type*) [MetricSpace X] [Zero X] where
  /-- Coordinate family `i ↦ a_i` of unordered `m`-tuples in `X`. -/
  toFun : ι → UnorderedTuple m X
  /-- Square-summability of distances to the zero unordered tuple: `∑' i, dist (toFun i) 0 ^ 2`. -/
  summable_sq : Summable (fun i ↦ dist (toFun i) 0 ^ 2)

namespace TupleL2Sum

section

variable {ι : Type*} {m : ℕ} {X : Type*} [MetricSpace X] [Zero X]

instance instCoeFun : CoeFun (TupleL2Sum ι m X) (fun _ ↦ ι → UnorderedTuple m X) :=
  ⟨TupleL2Sum.toFun⟩

@[simp]
theorem coe_mk (f : ι → UnorderedTuple m X) (hf : Summable (fun i ↦ dist (f i) 0 ^ 2)) :
    ⇑(mk f hf) = f :=
  rfl

/-- Extensionality for `TupleL2Sum` in terms of coordinate evaluations. -/
@[ext]
theorem ext {a b : TupleL2Sum ι m X} (h : ∀ i, a i = b i) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

/-- Canonical zero element of `TupleL2Sum ι m X`, identically equal to `0` at every index. -/
instance instZero : Zero (TupleL2Sum ι m X) :=
  ⟨⟨fun _ ↦ 0, by simp⟩⟩

/-- Definitional characterization of `0 : TupleL2Sum ι m X`. -/
theorem zero_def : (0 : TupleL2Sum ι m X) = ⟨fun _ ↦ 0, by simp⟩ :=
  rfl

@[simp, grind =]
theorem zero_apply (i : ι) : (0 : TupleL2Sum ι m X) i = 0 :=
  rfl

/-- For any `a b : TupleL2Sum ι m X`, the family `i ↦ dist (a i) (b i) ^ 2` is summable. -/
theorem summable_dist_sq (a b : TupleL2Sum ι m X) :
    Summable (fun i ↦ dist (a i) (b i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    ((a.summable_sq.mul_left 2).add (b.summable_sq.mul_left 2))
  have htri : dist (a i) (b i) ≤ dist (a i) 0 + dist (b i) 0 := by
    simpa [dist_comm (b i) 0] using dist_triangle (a i) 0 (b i)
  have hnn : 0 ≤ dist (a i) (b i) := dist_nonneg
  nlinarith [sq_nonneg (dist (a i) 0 - dist (b i) 0)]

private noncomputable def toLpDist (a b : TupleL2Sum ι m X) : lp (fun _ : ι ↦ ℝ) 2 :=
  ⟨fun i ↦ dist (a i) (b i), (memℓp_gen_iff (by norm_num)).2 <| by
    simpa [ENNReal.toReal_ofNat] using summable_dist_sq a b⟩

private lemma norm_toLpDist (a b : TupleL2Sum ι m X) :
    ‖toLpDist a b‖ = Real.sqrt (∑' i, dist (a i) (b i) ^ 2) := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, Real.sqrt_eq_rpow]
  simp [toLpDist, ENNReal.toReal_ofNat]

/-- Canonical $\ell_2$-metric on `TupleL2Sum ι m X` given by
`dist a b = Real.sqrt (∑' i, dist (a i) (b i) ^ 2)`. -/
noncomputable instance instMetricSpace : MetricSpace (TupleL2Sum ι m X) where
  dist a b := Real.sqrt (∑' i, dist (a i) (b i) ^ 2)
  dist_self a := by simp
  dist_comm a b := by
    congr 1
    exact tsum_congr fun i ↦ by rw [dist_comm]
  dist_triangle a b c := by
    have hsum_le : ∑' i, dist (a i) (c i) ^ 2 ≤ ‖toLpDist a b + toLpDist b c‖ ^ 2 := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hsq_eq : ‖toLpDist a b + toLpDist b c‖ ^ 2 =
          ∑' i, ‖(toLpDist a b + toLpDist b c) i‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum hp (toLpDist a b + toLpDist b c)
      rw [hsq_eq]
      refine (summable_dist_sq a c).tsum_le_tsum (fun i ↦ ?_) ?_
      · have htri : dist (a i) (c i) ≤ (toLpDist a b + toLpDist b c) i := by
          rw [lp.coeFn_add, Pi.add_apply]
          exact dist_triangle (a i) (b i) (c i)
        have hnn : 0 ≤ dist (a i) (c i) := dist_nonneg
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [htri, hnn]
      · simpa [ENNReal.toReal_ofNat] using (lp.memℓp (toLpDist a b + toLpDist b c)).summable hp
    calc
      Real.sqrt (∑' i, dist (a i) (c i) ^ 2)
          ≤ Real.sqrt (‖toLpDist a b + toLpDist b c‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = ‖toLpDist a b + toLpDist b c‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ ‖toLpDist a b‖ + ‖toLpDist b c‖ := norm_add_le _ _
      _ = Real.sqrt (∑' i, dist (a i) (b i) ^ 2) +
            Real.sqrt (∑' i, dist (b i) (c i) ^ 2) := by
          rw [norm_toLpDist, norm_toLpDist]
  eq_of_dist_eq_zero {a b} h := by
    have hsum : ∑' i, dist (a i) (b i) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (tsum_nonneg fun _ ↦ sq_nonneg _)).1 h
    have hterm : ∀ i, dist (a i) (b i) ^ 2 = 0 := fun i ↦
      le_antisymm
        ((Summable.le_tsum (summable_dist_sq a b) i fun j _ ↦ sq_nonneg _).trans_eq hsum)
        (sq_nonneg _)
    exact TupleL2Sum.ext fun i ↦ dist_eq_zero.1 (sq_eq_zero_iff.1 (hterm i))

/-- Definitional formula `dist a b = Real.sqrt (∑' i, dist (a i) (b i) ^ 2)` on `TupleL2Sum`. -/
theorem dist_eq_sqrt_tsum (a b : TupleL2Sum ι m X) :
    dist a b = Real.sqrt (∑' i, dist (a i) (b i) ^ 2) :=
  rfl

/-- Squared distance formula `dist a b ^ 2 = ∑' i, dist (a i) (b i) ^ 2` on `TupleL2Sum`. -/
@[simp, grind =]
theorem dist_sq_eq_tsum (a b : TupleL2Sum ι m X) :
    dist a b ^ 2 = ∑' i, dist (a i) (b i) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

end

end TupleL2Sum

/-! ### 2. Whitney Shortcut Distance Estimates -/

section WhitneyShortcut

/-- Pointwise frontier distance bounds $\sqrt{n}\,\ell(Q) \le \mathrm{dist}(x, \partial\Omega) \le
5\sqrt{n}\,\ell(Q)$ for `Q ∈ W.cubes` and `x ∈ Q.toSet`. -/
theorem whitney_infDist_frontier_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q : WhitneyCube n} (hQ : Q ∈ W.cubes)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) :
    Real.sqrt n * Q.sideLength ≤ Metric.infDist x (frontier Ω) ∧
      Metric.infDist x (frontier Ω) ≤ 5 * Real.sqrt n * Q.sideLength :=
  W.infDist_frontier_bounds hQ hx

/-- Pointwise complement distance bounds $\sqrt{n}\,\ell(Q) \le \mathrm{dist}(x, \Omega^c) \le
5\sqrt{n}\,\ell(Q)$ for `Q ∈ W.cubes` and `x ∈ Q.toSet`. -/
theorem whitney_infDist_compl_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q : WhitneyCube n} (hQ : Q ∈ W.cubes)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) :
    Real.sqrt n * Q.sideLength ≤ Metric.infDist x Ωᶜ ∧
      Metric.infDist x Ωᶜ ≤ 5 * Real.sqrt n * Q.sideLength := by
  rw [← EuclideanGeometry.infDist_frontier_eq_infDist_compl (W.subset_domain hQ hx)]
  exact W.infDist_frontier_bounds hQ hx

/-- On neighboring Whitney cubes `Q, Q' ∈ W.cubes`, the shortcut distance agrees with the
ambient Euclidean distance. -/
theorem whitney_shortcutDist_of_areNeighbors {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q Q' : WhitneyCube n}
    (hQ : Q ∈ W.cubes) (hQ' : Q' ∈ W.cubes) (hnb : Q.AreNeighbors Q')
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) (hy : y ∈ Q'.toSet) :
    dist (ShortcutSpace.ofMem ⟨x, W.subset_domain hQ hx⟩)
      (ShortcutSpace.ofMem ⟨y, W.subset_domain hQ' hy⟩) = dist x y := by
  rw [ShortcutSpace.dist_ofMem_ofMem]
  refine min_eq_left ?_
  rw [← EuclideanGeometry.infDist_frontier_eq_infDist_compl (W.subset_domain hQ hx),
    ← EuclideanGeometry.infDist_frontier_eq_infDist_compl (W.subset_domain hQ' hy)]
  exact W.dist_le_add_infDist_frontier_of_areNeighbors hQ hQ' hnb hx hy

/-- On non-neighboring Whitney cubes `Q, Q' ∈ W.cubes` in positive dimension `[NeZero n]`, the
shortcut distance satisfies $(\ell(Q) + \ell(Q'))/8 \le \delta(x, y) \le
5\sqrt{n}\,(\ell(Q) + \ell(Q'))$. -/
theorem whitney_shortcutDist_of_not_areNeighbors {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q Q' : WhitneyCube n}
    (hQ : Q ∈ W.cubes) (hQ' : Q' ∈ W.cubes) (hnot : ¬ Q.AreNeighbors Q')
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q.toSet) (hy : y ∈ Q'.toSet) :
    (Q.sideLength + Q'.sideLength) / 8 ≤
        dist (ShortcutSpace.ofMem ⟨x, W.subset_domain hQ hx⟩)
          (ShortcutSpace.ofMem ⟨y, W.subset_domain hQ' hy⟩) ∧
      dist (ShortcutSpace.ofMem ⟨x, W.subset_domain hQ hx⟩)
          (ShortcutSpace.ofMem ⟨y, W.subset_domain hQ' hy⟩) ≤
        5 * Real.sqrt n * (Q.sideLength + Q'.sideLength) := by
  have hx_bd := whitney_infDist_compl_bounds W hQ hx
  have hy_bd := whitney_infDist_compl_bounds W hQ' hy
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt n :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
  rw [ShortcutSpace.dist_ofMem_ofMem]
  refine ⟨le_min (W.dist_ge_of_not_neighbors hQ hQ' hnot hx hy).2 ?_, min_le_of_right_le ?_⟩
  · have hx_lo : Q.sideLength ≤ Metric.infDist x Ωᶜ :=
      (le_mul_of_one_le_left Q.sideLength_nonneg hsqrt_ge_one).trans hx_bd.1
    have hy_lo : Q'.sideLength ≤ Metric.infDist y Ωᶜ :=
      (le_mul_of_one_le_left Q'.sideLength_nonneg hsqrt_ge_one).trans hy_bd.1
    linarith
  · linarith [hx_bd.2, hy_bd.2]

end WhitneyShortcut

/-! ### 3. Local Coordinate Maps `φ_Q : Ω* → ℝ^{n+1}` -/

section LocalCoordMap

/-- Smoothly decaying piecewise-linear cutoff
$\eta_Q(x) = \max(1 - \mathrm{dist}(x, B(Q, \ell(Q)/8)) \cdot (8/\ell(Q)), 0)$ associated with a
Whitney cube `Q`. -/
def localCutoff {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (1 - Metric.infDist x (Metric.cthickening (Q.sideLength / 8) Q.toSet) *
    (8 / Q.sideLength)) 0

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».localCutoff`. -/
theorem localCutoff_def {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    localCutoff Q x =
      max (1 - Metric.infDist x (Metric.cthickening (Q.sideLength / 8) Q.toSet) *
        (8 / Q.sideLength)) 0 :=
  rfl

/-- `localCutoff Q x` is always nonnegative. -/
theorem localCutoff_nonneg {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ localCutoff Q x :=
  le_max_right _ _

/-- `localCutoff Q x` is at most `1`. -/
theorem localCutoff_le_one {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    localCutoff Q x ≤ 1 := by
  rw [localCutoff_def]
  have hprod : 0 ≤ Metric.infDist x (Metric.cthickening (Q.sideLength / 8) Q.toSet) *
      (8 / Q.sideLength) :=
    mul_nonneg Metric.infDist_nonneg (by positivity [Q.sideLength_nonneg])
  exact max_le (by linarith) zero_le_one

/-- `localCutoff Q` equals `1` on the closed `(Q.sideLength / 8)`-thickening of `Q`. -/
theorem localCutoff_eq_one_of_mem {n : ℕ} {Q : WhitneyCube n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet) :
    localCutoff Q x = 1 := by
  rw [localCutoff_def, Metric.infDist_zero_of_mem hx]
  norm_num

/-- `localCutoff Q` vanishes outside the open `(Q.sideLength / 4)`-thickening of `Q`. -/
theorem localCutoff_eq_zero_of_notMem_thickening {n : ℕ} {Q : WhitneyCube n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Metric.thickening (Q.sideLength / 4) Q.toSet) :
    localCutoff Q x = 0 := by
  have hx_dist : Q.sideLength / 4 ≤ Metric.infDist x Q.toSet := by
    rwa [Metric.mem_thickening_iff_infDist_lt Q.nonempty_toSet, not_lt] at hx
  have hS_ne : (Metric.cthickening (Q.sideLength / 8) Q.toSet).Nonempty :=
    ⟨Q.center, Metric.self_subset_cthickening Q.toSet Q.center_mem_toSet⟩
  have hinf_S : Q.sideLength / 8 ≤
      Metric.infDist x (Metric.cthickening (Q.sideLength / 8) Q.toSet) := by
    refine (Metric.le_infDist hS_ne).mpr fun z hz ↦ ?_
    rw [Q.isCompact_toSet.cthickening_eq_biUnion_closedBall
      (by positivity [Q.sideLength_nonneg] : 0 ≤ Q.sideLength / 8), Set.mem_iUnion₂] at hz
    obtain ⟨w, hwQ, hzw⟩ := hz
    rw [Metric.mem_closedBall] at hzw
    have hxw : Q.sideLength / 4 ≤ dist x w := hx_dist.trans (Metric.infDist_le_dist_of_mem hwQ)
    linarith [dist_triangle x z w]
  have hmul : 1 ≤ Metric.infDist x (Metric.cthickening (Q.sideLength / 8) Q.toSet) *
      (8 / Q.sideLength) := by
    have hlpos : 0 < Q.sideLength := Q.sideLength_pos
    calc
      (1 : ℝ) = (Q.sideLength / 8) * (8 / Q.sideLength) := by field_simp [hlpos.ne']
      _ ≤ Metric.infDist x (Metric.cthickening (Q.sideLength / 8) Q.toSet) *
          (8 / Q.sideLength) := mul_le_mul_of_nonneg_right hinf_S (by positivity)
  rw [localCutoff_def]
  exact max_eq_right (by linarith)

/-- `localCutoff Q` vanishes outside the closed `(Q.sideLength / 4)`-thickening of `Q`. -/
theorem localCutoff_eq_zero_of_notMem_cthickening {n : ℕ} {Q : WhitneyCube n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Metric.cthickening (Q.sideLength / 4) Q.toSet) :
    localCutoff Q x = 0 :=
  localCutoff_eq_zero_of_notMem_thickening
    fun h ↦ hx (Metric.thickening_subset_cthickening _ _ h)

/-- Any point with `localCutoff Q x ≠ 0` lies in the open `(Q.sideLength / 4)`-thickening of
`Q`. -/
theorem mem_thickening_of_localCutoff_ne_zero {n : ℕ} {Q : WhitneyCube n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : localCutoff Q x ≠ 0) :
    x ∈ Metric.thickening (Q.sideLength / 4) Q.toSet := by
  by_contra hnot
  exact hx (localCutoff_eq_zero_of_notMem_thickening hnot)

/-- `localCutoff Q` is `(8 / Q.sideLength)`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem abs_localCutoff_sub_le {n : ℕ} (Q : WhitneyCube n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |localCutoff Q x - localCutoff Q y| ≤ (8 / Q.sideLength) * dist x y := by
  let S := Metric.cthickening (Q.sideLength / 8) Q.toSet
  let fx : ℝ := 1 - Metric.infDist x S * (8 / Q.sideLength)
  let fy : ℝ := 1 - Metric.infDist y S * (8 / Q.sideLength)
  have hmax_le : |max fx 0 - max fy 0| ≤ |fx - fy| := by
    rcases le_total fx 0 with hx0 | hx0 <;> rcases le_total fy 0 with hy0 | hy0
    · simp [hx0, hy0]
    · rw [max_eq_right hx0, max_eq_left hy0, zero_sub, abs_neg, abs_of_nonneg hy0]
      exact (by linarith : fy ≤ -(fx - fy)).trans (neg_le_abs (fx - fy))
    · rw [max_eq_left hx0, max_eq_right hy0, sub_zero, abs_of_nonneg hx0]
      exact (by linarith : fx ≤ fx - fy).trans (le_abs_self (fx - fy))
    · rw [max_eq_left hx0, max_eq_left hy0]
  have hdiff_eq : fx - fy = (Metric.infDist y S - Metric.infDist x S) * (8 / Q.sideLength) := by
    dsimp [fx, fy]; ring
  have hinf_le : |Metric.infDist y S - Metric.infDist x S| ≤ dist x y := by
    have h := (Metric.lipschitz_infDist_pt S).dist_le_mul y x
    simpa [Real.dist_eq, dist_comm y x] using h
  have h8_nn : 0 ≤ 8 / Q.sideLength := div_nonneg (by norm_num) Q.sideLength_nonneg
  calc
    |localCutoff Q x - localCutoff Q y|
        = |max fx 0 - max fy 0| := rfl
    _ ≤ |fx - fy| := hmax_le
    _ = |Metric.infDist y S - Metric.infDist x S| * (8 / Q.sideLength) := by
        rw [hdiff_eq, abs_mul, abs_of_nonneg h8_nn]
    _ ≤ dist x y * (8 / Q.sideLength) := mul_le_mul_of_nonneg_right hinf_le h8_nn
    _ = (8 / Q.sideLength) * dist x y := mul_comm _ _

/-- Affine lift $\varphi_Q(x) = (x - c(Q), \ell(Q)) \in \mathbb{R}^{n+1}$ centered at
`Q.center` with last coordinate `Q.sideLength`. -/
def localAffine {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (x - Q.center)) Q.sideLength)

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».localAffine`. -/
theorem localAffine_def {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    localAffine Q x = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (x - Q.center)) Q.sideLength) :=
  rfl

@[simp, grind =]
theorem localAffine_castSucc {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    localAffine Q x (Fin.castSucc i) = x i - Q.center i := by
  rw [localAffine_def, PiLp.toLp_apply, Fin.snoc_castSucc, PiLp.sub_apply]

@[simp, grind =]
theorem localAffine_last {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    localAffine Q x (Fin.last n) = Q.sideLength := by
  rw [localAffine_def, PiLp.toLp_apply, Fin.snoc_last]

/-- Exact squared norm formula `‖localAffine Q x‖ ^ 2 = ‖x - Q.center‖ ^ 2 + Q.sideLength ^ 2`. -/
theorem norm_localAffine_sq {n : ℕ} (Q : WhitneyCube n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖localAffine Q x‖ ^ 2 = ‖x - Q.center‖ ^ 2 + Q.sideLength ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, localAffine_last,
    EuclideanSpace.real_norm_sq_eq]
  simp

/-- `localAffine Q` is an exact Euclidean isometry `EuclideanSpace ℝ (Fin n) → ℝ^{n+1}`. -/
theorem dist_localAffine {n : ℕ} (Q : WhitneyCube n) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (localAffine Q x) (localAffine Q y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc, localAffine_last, localAffine_last,
    dist_self, zero_pow two_ne_zero, add_zero, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localAffine_castSucc, localAffine_castSucc, Real.dist_eq, Real.dist_eq,
    show (x i - Q.center i) - (y i - Q.center i) = x i - y i by ring]

/-- Norm of the difference `localAffine Q x - localAffine Q y` equals `dist x y`. -/
theorem norm_localAffine_sub {n : ℕ} (Q : WhitneyCube n) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖localAffine Q x - localAffine Q y‖ = dist x y := by
  rw [← dist_eq_norm, dist_localAffine]

/-- Every value of `localAffine Q` has norm at least `Q.sideLength`. -/
theorem sideLength_le_norm_localAffine {n : ℕ} (Q : WhitneyCube n)
    (x : EuclideanSpace ℝ (Fin n)) :
    Q.sideLength ≤ ‖localAffine Q x‖ := by
  have hsq : Q.sideLength ^ 2 ≤ ‖localAffine Q x‖ ^ 2 := by
    rw [norm_localAffine_sq]
    linarith [sq_nonneg ‖x - Q.center‖]
  exact (sq_le_sq₀ Q.sideLength_nonneg (norm_nonneg _)).1 hsq

private lemma dist_center_le_sqrt_mul_of_mem_cthickening {n : ℕ} {Q : WhitneyCube n}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet) :
    ‖x - Q.center‖ ≤ Real.sqrt n * Q.sideLength := by
  by_cases hn : n = 0
  · subst hn
    have heq : x = Q.center := Subsingleton.elim x Q.center
    simp [heq]
  · have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pos_of_ne_zero hn)
    rw [Q.isCompact_toSet.cthickening_eq_biUnion_closedBall
      (by positivity [Q.sideLength_nonneg] : 0 ≤ Q.sideLength / 4), Set.mem_iUnion₂] at hx
    obtain ⟨z, hzQ, hxz⟩ := hx
    rw [Metric.mem_closedBall] at hxz
    have hzc := Q.dist_center_le hzQ
    have htri : dist x Q.center ≤ dist x z + dist z Q.center := dist_triangle x z Q.center
    have hq4 : Q.sideLength / 4 ≤ Real.sqrt n * Q.sideLength / 4 := by
      have h := mul_le_mul_of_nonneg_right hsqrt_ge_one Q.sideLength_nonneg
      linarith
    have hnn : 0 ≤ Real.sqrt n * Q.sideLength :=
      mul_nonneg (Real.sqrt_nonneg n) Q.sideLength_nonneg
    rw [← dist_eq_norm]
    linarith

/-- On the closed `(Q.sideLength / 4)`-thickening of `Q`, `‖localAffine Q x‖ ≤ √(n+1) * l(Q)`. -/
theorem norm_localAffine_le {n : ℕ} {Q : WhitneyCube n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet) :
    ‖localAffine Q x‖ ≤ Real.sqrt (n + 1 : ℝ) * Q.sideLength := by
  have hd := dist_center_le_sqrt_mul_of_mem_cthickening hx
  have hsq : ‖localAffine Q x‖ ^ 2 ≤ (Real.sqrt (n + 1 : ℝ) * Q.sideLength) ^ 2 := by
    rw [norm_localAffine_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : ‖x - Q.center‖ ^ 2 ≤ (Real.sqrt n * Q.sideLength) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity [Q.sideLength_nonneg])).1 hsq

/-- Local coordinate map $\phi_Q : \Omega^* \to \mathbb{R}^{n+1}$ mapping `ofMem x` to
`localCutoff Q x.1 • localAffine Q x.1` and `boundary` to `0`. -/
def localCoordMap {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n)
    (z : ShortcutSpace Ω) : EuclideanSpace ℝ (Fin (n + 1)) :=
  z.elim 0 fun x ↦ localCutoff Q x.1 • localAffine Q x.1

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».localCoordMap`. -/
theorem localCoordMap_def {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n)
    (z : ShortcutSpace Ω) :
    localCoordMap Q z = z.elim 0 fun x ↦ localCutoff Q x.1 • localAffine Q x.1 :=
  rfl

@[simp, grind =]
theorem localCoordMap_ofMem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n)
    (x : Ω) :
    localCoordMap Q (ShortcutSpace.ofMem x) = localCutoff Q x.1 • localAffine Q x.1 :=
  rfl

@[simp, grind =]
theorem localCoordMap_boundary {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n) :
    localCoordMap Q (ShortcutSpace.boundary : ShortcutSpace Ω) = 0 :=
  rfl

private lemma norm_cutoff_smul_sub_le {n : ℕ} (Q : WhitneyCube n)
    (x y : EuclideanSpace ℝ (Fin n)) (hy : localCutoff Q y ≠ 0) :
    ‖localCutoff Q x • localAffine Q x - localCutoff Q y • localAffine Q y‖ ≤
      9 * Real.sqrt (n + 1 : ℝ) * dist x y := by
  have hy_th : y ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet :=
    Metric.thickening_subset_cthickening _ _ (mem_thickening_of_localCutoff_ne_zero hy)
  have hsplit : localCutoff Q x • localAffine Q x - localCutoff Q y • localAffine Q y =
      localCutoff Q x • (localAffine Q x - localAffine Q y) +
        (localCutoff Q x - localCutoff Q y) • localAffine Q y := by
    rw [smul_sub, sub_smul]; abel
  have htri : ‖localCutoff Q x • localAffine Q x - localCutoff Q y • localAffine Q y‖ ≤
      |localCutoff Q x| * ‖localAffine Q x - localAffine Q y‖ +
        |localCutoff Q x - localCutoff Q y| * ‖localAffine Q y‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
  have hx_le : |localCutoff Q x| ≤ 1 := by
    rw [abs_of_nonneg (localCutoff_nonneg Q x)]
    exact localCutoff_le_one Q x
  have h1 : |localCutoff Q x| * ‖localAffine Q x - localAffine Q y‖ ≤ dist x y := by
    rw [norm_localAffine_sub]
    exact mul_le_of_le_one_left dist_nonneg hx_le
  have h2 : |localCutoff Q x - localCutoff Q y| * ‖localAffine Q y‖ ≤
      8 * Real.sqrt (n + 1 : ℝ) * dist x y := by
    have hlpos : 0 < Q.sideLength := Q.sideLength_pos
    calc
      |localCutoff Q x - localCutoff Q y| * ‖localAffine Q y‖
          ≤ ((8 / Q.sideLength) * dist x y) * (Real.sqrt (n + 1 : ℝ) * Q.sideLength) :=
        mul_le_mul (abs_localCutoff_sub_le Q x y) (norm_localAffine_le hy_th)
          (norm_nonneg _) (by positivity)
      _ = 8 * Real.sqrt (n + 1 : ℝ) * dist x y := by
          field_simp [hlpos.ne']
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hd_le : dist x y ≤ Real.sqrt (n + 1 : ℝ) * dist x y :=
    le_mul_of_one_le_left dist_nonneg hsqrt_ge_one
  linarith

/-- Euclidean Lipschitz bound for `localCoordMap Q` on `Ω`:
`‖localCoordMap Q (ofMem x) - localCoordMap Q (ofMem y)‖ ≤ 9 * √(n + 1) * dist x.1 y.1`. -/
theorem localCoordMap_lipschitz_euclidean {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : WhitneyCube n) (x y : Ω) :
    ‖localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q (ShortcutSpace.ofMem y)‖ ≤
      9 * Real.sqrt (n + 1 : ℝ) * dist x.1 y.1 := by
  rw [localCoordMap_ofMem, localCoordMap_ofMem]
  by_cases hy : localCutoff Q y.1 = 0
  · by_cases hx : localCutoff Q x.1 = 0
    · rw [hx, hy, zero_smul, zero_smul, sub_self, norm_zero]
      positivity
    · rw [norm_sub_rev, dist_comm x.1 y.1]
      exact norm_cutoff_smul_sub_le Q y.1 x.1 hx
  · exact norm_cutoff_smul_sub_le Q x.1 y.1 hy

/-- `localCoordMap Q (ofMem x)` vanishes when `x.1 ∉ Metric.thickening (Q.sideLength / 4) Q.toSet`.
-/
theorem localCoordMap_eq_zero_of_notMem_thickening {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Q : WhitneyCube n} {x : Ω} (hx : x.1 ∉ Metric.thickening (Q.sideLength / 4) Q.toSet) :
    localCoordMap Q (ShortcutSpace.ofMem x) = 0 := by
  rw [localCoordMap_ofMem, localCutoff_eq_zero_of_notMem_thickening hx, zero_smul]

/-- `localCoordMap Q (ofMem x)` vanishes when `x.1 ∉ Metric.cthickening (Q.sideLength / 4) Q.toSet`.
-/
theorem localCoordMap_eq_zero_of_notMem_cthickening {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Q : WhitneyCube n} {x : Ω} (hx : x.1 ∉ Metric.cthickening (Q.sideLength / 4) Q.toSet) :
    localCoordMap Q (ShortcutSpace.ofMem x) = 0 :=
  localCoordMap_eq_zero_of_notMem_thickening
    fun h ↦ hx (Metric.thickening_subset_cthickening _ _ h)

/-- Any point `x : Ω` where `localCoordMap Q (ofMem x) ≠ 0` lies in a neighbor `Q' ∈ W.cubes`
of `Q`. -/
theorem exists_neighbor_mem_of_localCoordMap_ne_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω)
    {Q : WhitneyCube n} (hQ : Q ∈ W.cubes) {x : Ω}
    (hx : localCoordMap Q (ShortcutSpace.ofMem x) ≠ 0) :
    ∃ Q' ∈ W.cubes, Q.AreNeighbors Q' ∧ x.1 ∈ Q'.toSet := by
  have hx_th : x.1 ∈ Metric.thickening (Q.sideLength / 4) Q.toSet := by
    by_contra hnot
    exact hx (localCoordMap_eq_zero_of_notMem_thickening hnot)
  obtain ⟨Q', hQ', hxQ'⟩ := W.exists_mem_cubes x.2
  exact ⟨Q', hQ', W.areNeighbors_of_mem_thickening Q hQ Q' hQ' x.1 hxQ' hx_th, hxQ'⟩

/-- Uniform norm bound `‖localCoordMap Q z‖ ≤ √(n + 1) * Q.sideLength` on `ShortcutSpace Ω`. -/
theorem norm_localCoordMap_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : WhitneyCube n) (z : ShortcutSpace Ω) :
    ‖localCoordMap Q z‖ ≤ Real.sqrt (n + 1 : ℝ) * Q.sideLength := by
  cases z with
  | boundary =>
    rw [localCoordMap_boundary, norm_zero]
    positivity [Q.sideLength_nonneg]
  | ofMem x =>
    by_cases hx : localCutoff Q x.1 = 0
    · rw [localCoordMap_ofMem, hx, zero_smul, norm_zero]
      positivity [Q.sideLength_nonneg]
    · have hx_th : x.1 ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet :=
        Metric.thickening_subset_cthickening _ _ (mem_thickening_of_localCutoff_ne_zero hx)
      rw [localCoordMap_ofMem, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (localCutoff_nonneg Q x.1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (localCutoff_le_one Q x.1)).trans
        (norm_localAffine_le hx_th)

/-- `localCoordMap Q` is an exact Euclidean isometry on `Metric.cthickening (Q.sideLength / 8)
Q.toSet`. -/
theorem norm_localCoordMap_sub_eq_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Q : WhitneyCube n} {x y : Ω}
    (hx : x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet)
    (hy : y.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet) :
    ‖localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q (ShortcutSpace.ofMem y)‖ =
      dist x.1 y.1 := by
  rw [localCoordMap_ofMem, localCoordMap_ofMem, localCutoff_eq_one_of_mem hx,
    localCutoff_eq_one_of_mem hy, one_smul, one_smul, norm_localAffine_sub]

/-- Boundary-distance control `‖localCoordMap Q z‖ ≤ 8 * dist z ShortcutSpace.boundary`. -/
theorem norm_localCoordMap_le_eight_mul_dist_boundary {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q : WhitneyCube n} (hQ : Q ∈ W.cubes)
    (z : ShortcutSpace Ω) :
    ‖localCoordMap Q z‖ ≤ 8 * dist z ShortcutSpace.boundary := by
  cases z with
  | boundary => simp
  | ofMem x =>
    by_cases hx : localCoordMap Q (ShortcutSpace.ofMem x) = 0
    · rw [hx, norm_zero, ShortcutSpace.dist_ofMem_boundary]
      exact mul_nonneg (by norm_num) Metric.infDist_nonneg
    · obtain ⟨Q', hQ', hnb, hxQ'⟩ :=
        exists_neighbor_mem_of_localCoordMap_ne_zero W hQ hx
      have hside : Q.sideLength ≤ 4 * Q'.sideLength := W.neighbor_sideLength_le Q hQ Q' hQ' hnb
      have hnorm : ‖localCoordMap Q (ShortcutSpace.ofMem x)‖ ≤
          Real.sqrt (n + 1 : ℝ) * Q.sideLength := norm_localCoordMap_le Q (ShortcutSpace.ofMem x)
      have hsqrt_le : Real.sqrt (n + 1 : ℝ) ≤ 2 * Real.sqrt n := by
        have hn1 : 1 ≤ n := NeZero.pos n
        have hsq : Real.sqrt (n + 1 : ℝ) ≤ Real.sqrt (4 * n) := by
          apply Real.sqrt_le_sqrt
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
        have h4 : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt n := by
          rw [show (4 : ℝ) * n = (2 : ℝ) ^ 2 * n by ring,
            Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
        linarith
      have hbd := (whitney_infDist_compl_bounds W hQ' hxQ').1
      rw [ShortcutSpace.dist_ofMem_boundary]
      have hstep : Real.sqrt (n + 1 : ℝ) * Q.sideLength ≤ 8 * (Real.sqrt n * Q'.sideLength) := by
        calc
          Real.sqrt (n + 1 : ℝ) * Q.sideLength
              ≤ (2 * Real.sqrt n) * (4 * Q'.sideLength) :=
            mul_le_mul hsqrt_le hside Q.sideLength_nonneg (by positivity)
          _ = 8 * (Real.sqrt n * Q'.sideLength) := by ring
      linarith

/-- Global shortcut-metric Lipschitz bound on `Metric.ShortcutSpace Ω`:
`‖localCoordMap Q z - localCoordMap Q w‖ ≤ 9 * √(n + 1) * dist z w`. -/
theorem localCoordMap_lipschitz_shortcut {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q : WhitneyCube n} (hQ : Q ∈ W.cubes)
    (z w : ShortcutSpace Ω) :
    ‖localCoordMap Q z - localCoordMap Q w‖ ≤ 9 * Real.sqrt (n + 1 : ℝ) * dist z w := by
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h8_le : (8 : ℝ) ≤ 9 * Real.sqrt (n + 1 : ℝ) := by linarith
  cases z with
  | boundary =>
    cases w with
    | boundary => simp
    | ofMem y =>
      rw [localCoordMap_boundary, zero_sub, norm_neg, dist_comm]
      exact (norm_localCoordMap_le_eight_mul_dist_boundary W hQ _).trans
        (mul_le_mul_of_nonneg_right h8_le dist_nonneg)
  | ofMem x =>
    cases w with
    | boundary =>
      rw [localCoordMap_boundary, sub_zero]
      exact (norm_localCoordMap_le_eight_mul_dist_boundary W hQ _).trans
        (mul_le_mul_of_nonneg_right h8_le dist_nonneg)
    | ofMem y =>
      rw [ShortcutSpace.dist_ofMem_ofMem]
      rcases le_total (dist x.1 y.1) (Metric.infDist x.1 Ωᶜ + Metric.infDist y.1 Ωᶜ) with
        hle | hle
      · rw [min_eq_left hle]
        exact localCoordMap_lipschitz_euclidean Q x y
      · rw [min_eq_right hle]
        have hx := norm_localCoordMap_le_eight_mul_dist_boundary W hQ
          (ShortcutSpace.ofMem x)
        have hy := norm_localCoordMap_le_eight_mul_dist_boundary W hQ
          (ShortcutSpace.ofMem y)
        rw [ShortcutSpace.dist_ofMem_boundary] at hx hy
        have htri : ‖localCoordMap Q (ShortcutSpace.ofMem x) -
              localCoordMap Q (ShortcutSpace.ofMem y)‖ ≤
            8 * (Metric.infDist x.1 Ωᶜ + Metric.infDist y.1 Ωᶜ) :=
          (norm_sub_le _ _).trans (by linarith)
        have hnn : 0 ≤ Metric.infDist x.1 Ωᶜ + Metric.infDist y.1 Ωᶜ :=
          add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg
        exact htri.trans (mul_le_mul_of_nonneg_right h8_le hnn)

/-- Bundled `LipschitzWith` statement for `localCoordMap Q` on `ShortcutSpace Ω`. -/
theorem lipschitzWith_localCoordMap {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) {Q : WhitneyCube n} (hQ : Q ∈ W.cubes) :
    LipschitzWith ⟨9 * Real.sqrt (n + 1 : ℝ), by positivity⟩ (localCoordMap (Ω := Ω) Q) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [dist_eq_norm]
    exact localCoordMap_lipschitz_shortcut W hQ z w

/-- Separation lower bound `Q.sideLength ≤ ‖localCoordMap Q (ofMem x) - localCoordMap Q y‖`
when `x.1 ∈ cthickening (Q.sideLength / 8) Q.toSet` and `y` is either `boundary` or `ofMem y'`
outside `cthickening (Q.sideLength / 4) Q.toSet`. -/
theorem localCoordMap_ge_sideLength_of_notMem {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n) {x : Ω}
    (hx : x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet) {y : ShortcutSpace Ω}
    (hy : y = ShortcutSpace.boundary ∨
      ∃ y' : Ω, y = ShortcutSpace.ofMem y' ∧
        y'.1 ∉ Metric.cthickening (Q.sideLength / 4) Q.toSet) :
    Q.sideLength ≤ ‖localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q y‖ := by
  have hy0 : localCoordMap Q y = 0 := by
    rcases hy with rfl | ⟨y', rfl, hy'⟩
    · exact localCoordMap_boundary Q
    · exact localCoordMap_eq_zero_of_notMem_cthickening hy'
  rw [hy0, sub_zero, localCoordMap_ofMem, localCutoff_eq_one_of_mem hx, one_smul]
  exact sideLength_le_norm_localAffine Q x.1

/-- Euclidean lower bound for `localCoordMap Q` when
`x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet` and `y : Ω`:
`min (dist x.1 y.1 / (2 * √n)) Q.sideLength ≤ ‖localCoordMap Q (ofMem x) - localCoordMap Q
(ofMem y)‖`. -/
theorem localCoordMap_lower_bound_euclidean {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n) {x y : Ω}
    (hx : x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet) :
    min (dist x.1 y.1 / (2 * Real.sqrt n)) Q.sideLength ≤
      ‖localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q (ShortcutSpace.ofMem y)‖ := by
  by_cases hy : y.1 ∈ Metric.cthickening (Q.sideLength / 4) Q.toSet
  · refine (min_le_left _ _).trans ?_
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
    have hx_cut : localCutoff Q x.1 = 1 := localCutoff_eq_one_of_mem hx
    set η : ℝ := localCutoff Q y.1
    have hη_le : η ≤ 1 := localCutoff_le_one Q y.1
    let d : EuclideanSpace ℝ (Fin (n + 1)) :=
      localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q (ShortcutSpace.ofMem y)
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ d (Fin.castSucc i)
    have hu_le : ‖u‖ ≤ ‖d‖ := by
      have hsq : ‖u‖ ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
        have hnonneg : 0 ≤ d (Fin.last n) ^ 2 := sq_nonneg _
        have hsum : ∑ i : Fin n, (u i) ^ 2 = ∑ i : Fin n, (d (Fin.castSucc i)) ^ 2 := rfl
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hu_eq : u = (x.1 - y.1) + (1 - η) • (y.1 - Q.center) := by
      ext i
      simp only [u, d, localCoordMap_ofMem, hx_cut, one_smul, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, localAffine_castSucc]
      dsimp [η]
      ring
    have hyc : ‖y.1 - Q.center‖ ≤ Real.sqrt n * Q.sideLength :=
      dist_center_le_sqrt_mul_of_mem_cthickening hy
    have hu_ge : dist x.1 y.1 - Real.sqrt n * (1 - η) * Q.sideLength ≤ ‖u‖ := by
      have htri : ‖x.1 - y.1‖ ≤ ‖u‖ + ‖(1 - η) • (y.1 - Q.center)‖ := by
        have hsub : x.1 - y.1 = u - (1 - η) • (y.1 - Q.center) := by
          rw [hu_eq]; abel
        rw [hsub]
        exact norm_sub_le _ _
      have hsmul : ‖(1 - η) • (y.1 - Q.center)‖ ≤ Real.sqrt n * (1 - η) * Q.sideLength := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hη_le)]
        calc
          (1 - η) * ‖y.1 - Q.center‖ ≤ (1 - η) * (Real.sqrt n * Q.sideLength) :=
            mul_le_mul_of_nonneg_left hyc (sub_nonneg.mpr hη_le)
          _ = Real.sqrt n * (1 - η) * Q.sideLength := by ring
      rw [dist_eq_norm]
      linarith
    have hlast_ge : (1 - η) * Q.sideLength ≤ ‖d‖ := by
      have hlast_eq : d (Fin.last n) = (1 - η) * Q.sideLength := by
        simp only [d, localCoordMap_ofMem, hx_cut, one_smul, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, localAffine_last]
        dsimp [η]
        ring
      have hle_norm : |d (Fin.last n)| ≤ ‖d‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d (Fin.last n)
      rwa [hlast_eq, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hη_le) Q.sideLength_nonneg)] at
        hle_norm
    by_cases hcase : Real.sqrt n * (1 - η) * Q.sideLength ≤ dist x.1 y.1 / 2
    · have hd_half : dist x.1 y.1 / 2 ≤ ‖d‖ := by linarith
      have hdiv_le : dist x.1 y.1 / (2 * Real.sqrt n) ≤ dist x.1 y.1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [dist_nonneg (x := x.1) (y := y.1)]
      exact hdiv_le.trans hd_half
    · push Not at hcase
      have hdiv_lt : dist x.1 y.1 / (2 * Real.sqrt n) < (1 - η) * Q.sideLength := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      exact hdiv_lt.le.trans hlast_ge
  · refine (min_le_right _ _).trans ?_
    exact localCoordMap_ge_sideLength_of_notMem Q hx (Or.inr ⟨y, rfl, hy⟩)

/-- Shortcut-metric lower bound for `localCoordMap Q` when
`x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet` and `y : ShortcutSpace Ω`:
`min (dist (ofMem x) y / (2 * √n)) Q.sideLength ≤ ‖localCoordMap Q (ofMem x) - localCoordMap Q y‖`.
-/
theorem localCoordMap_lower_bound_shortcut {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n) {x : Ω}
    (hx : x.1 ∈ Metric.cthickening (Q.sideLength / 8) Q.toSet) (y : ShortcutSpace Ω) :
    min (dist (ShortcutSpace.ofMem x) y / (2 * Real.sqrt n)) Q.sideLength ≤
      ‖localCoordMap Q (ShortcutSpace.ofMem x) - localCoordMap Q y‖ := by
  cases y with
  | boundary =>
    exact (min_le_right _ _).trans (localCoordMap_ge_sideLength_of_notMem Q hx (Or.inl rfl))
  | ofMem y' =>
    have hsqrt_pos : 0 < 2 * Real.sqrt n := by
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
      positivity
    have hle_div : dist (ShortcutSpace.ofMem x) (ShortcutSpace.ofMem y') / (2 * Real.sqrt n) ≤
        dist x.1 y'.1 / (2 * Real.sqrt n) :=
      div_le_div_of_nonneg_right (ShortcutSpace.dist_ofMem_le x y') hsqrt_pos.le
    exact (min_le_min hle_div le_rfl).trans (localCoordMap_lower_bound_euclidean Q hx)

end LocalCoordMap

/-! ### 4. Coordinate Projections `φ_Q^*`, Global Map `φ^*`, and Upper Lipschitz Bound -/

section GlobalEmbedding

/-- Pushforward coordinate projection $\phi_Q^* : \mathcal{A}_m(\Omega^*) \to
\mathcal{A}_m(\mathbb{R}^{n+1})$ induced by `localCoordMap Q`. -/
def coordProj {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n) :
    UnorderedTuple m (ShortcutSpace Ω) → UnorderedTuple m (EuclideanSpace ℝ (Fin (n + 1))) :=
  UnorderedTuple.map (localCoordMap Q)

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».coordProj`. -/
theorem coordProj_def {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n)
    (p : UnorderedTuple m (ShortcutSpace Ω)) :
    coordProj Q p = p.map (localCoordMap Q) :=
  rfl

@[simp, grind =]
theorem coordProj_ofTuple {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (Q : WhitneyCube n)
    (p : Fin m → ShortcutSpace Ω) :
    coordProj Q (UnorderedTuple.ofTuple p) = UnorderedTuple.ofTuple (localCoordMap Q ∘ p) :=
  UnorderedTuple.map_ofTuple (localCoordMap Q) p

/-- The constant tuple at `ShortcutSpace.boundary` maps to `0` under `coordProj Q`. -/
theorem coordProj_const_boundary {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : WhitneyCube n) :
    coordProj Q (UnorderedTuple.ofTuple
      (fun _ : Fin m ↦ (ShortcutSpace.boundary : ShortcutSpace Ω))) = 0 := by
  simp [Function.comp_def]

/-- For every `p : UnorderedTuple m (ShortcutSpace Ω)`, only finitely many cubes `Q ∈ W.cubes`
have `coordProj Q.1 p ≠ 0`. -/
theorem finite_support_coordProj {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p : UnorderedTuple m (ShortcutSpace Ω)) :
    {Q : W.cubes | coordProj Q.1 p ≠ 0}.Finite := by
  induction p using UnorderedTuple.ind with
  | h pt =>
    let S : Fin m → Set W.cubes := fun k ↦
      {Q : W.cubes | ∃ x : Ω, pt k = ShortcutSpace.ofMem x ∧
        x.1 ∈ Metric.thickening (Q.1.sideLength / 4) Q.1.toSet}
    have hS_fin : ∀ k : Fin m, (S k).Finite := fun k ↦ by
      cases hpk : pt k with
      | boundary =>
        have hemp : S k = ∅ := Set.eq_empty_of_forall_notMem fun Q hQ ↦ by
          rcases hQ with ⟨x, hx, _⟩
          exact ShortcutSpace.boundary_ne_ofMem x (hpk.symm.trans hx)
        rw [hemp]
        exact Set.finite_empty
      | ofMem x =>
        have hsub : S k ⊆ Subtype.val ⁻¹'
            {Q : WhitneyCube n | Q ∈ W.cubes ∧
              x.1 ∈ Metric.thickening (Q.sideLength / 4) Q.toSet} := by
          intro Q hQ
          rcases hQ with ⟨x', hx', hth⟩
          have hx_eq : x' = x := ShortcutSpace.ofMem_injective (hx'.symm.trans hpk)
          exact ⟨Q.2, hx_eq ▸ hth⟩
        exact ((W.finite_mem_thickening x.1).preimage Subtype.coe_injective.injOn).subset hsub
    have hsub_union : {Q : W.cubes | coordProj Q.1 (UnorderedTuple.ofTuple pt) ≠ 0} ⊆
        ⋃ k : Fin m, S k := by
      intro Q hQ
      change coordProj Q.1 (UnorderedTuple.ofTuple pt) ≠ 0 at hQ
      have hex : ∃ k : Fin m, localCoordMap Q.1 (pt k) ≠ 0 := by
        by_contra hnot
        push Not at hnot
        apply hQ
        rw [coordProj_ofTuple]
        have hfun : localCoordMap Q.1 ∘ pt = fun _ ↦ 0 := funext hnot
        rw [hfun, UnorderedTuple.ofTuple_const_zero]
      obtain ⟨k, hk⟩ := hex
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      cases hpk : pt k with
      | boundary =>
        exfalso
        apply hk
        rw [hpk, localCoordMap_boundary]
      | ofMem x =>
        have hx_th : x.1 ∈ Metric.thickening (Q.1.sideLength / 4) Q.1.toSet := by
          by_contra hnot
          exact hk (hpk ▸ localCoordMap_eq_zero_of_notMem_thickening hnot)
        exact ⟨x, hpk, hx_th⟩
    exact (Set.finite_iUnion hS_fin).subset hsub_union

/-- Global coordinate embedding $\phi^* : \mathcal{A}_m(\Omega^*) \to
\sum_{Q \in \mathcal{C}} \mathcal{A}_m(\mathbb{R}^{n+1})$ sending `p` to `fun Q ↦ coordProj Q.1 p`.
-/
def coordEmbedding {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p : UnorderedTuple m (ShortcutSpace Ω)) :
    TupleL2Sum W.cubes m (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun Q := coordProj Q.1 p
  summable_sq := by
    refine summable_of_ne_finset_zero (s := (finite_support_coordProj W p).toFinset) fun Q hQ ↦ ?_
    have hzero : coordProj Q.1 p = 0 := by
      by_contra hne
      exact hQ ((finite_support_coordProj W p).mem_toFinset.mpr hne)
    simp [hzero]

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».coordEmbedding`. -/
theorem coordEmbedding_def {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p : UnorderedTuple m (ShortcutSpace Ω)) :
    (coordEmbedding W p).toFun = fun Q ↦ coordProj Q.1 p :=
  rfl

@[simp, grind =]
theorem coordEmbedding_apply {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (p : UnorderedTuple m (ShortcutSpace Ω)) (Q : W.cubes) :
    coordEmbedding W p Q = coordProj Q.1 p :=
  rfl

private lemma card_subset_mem_thickening_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : WhitneyDecomposition Ω) (S : Finset W.cubes) (z : ShortcutSpace Ω)
    (hS : ∀ Q ∈ S, ∃ x : Ω, z = ShortcutSpace.ofMem x ∧
      x.1 ∈ Metric.thickening (Q.1.sideLength / 4) Q.1.toSet) :
    S.card ≤ 12 ^ n := by
  classical
  cases z with
  | boundary =>
    have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      obtain ⟨x, hx, _⟩ := hS Q hQ
      exact ShortcutSpace.boundary_ne_ofMem x hx
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  | ofMem x =>
    have himg : Subtype.val '' (S : Set W.cubes) ⊆
        {Q ∈ W.cubes | x.1 ∈ Metric.thickening (Q.sideLength / 4) Q.toSet} := by
      rintro _ ⟨Q, hQ, rfl⟩
      rw [Finset.mem_coe] at hQ
      obtain ⟨x', hx', hth⟩ := hS Q hQ
      have hx_eq : x = x' := ShortcutSpace.ofMem_injective hx'
      exact ⟨Q.2, hx_eq ▸ hth⟩
    have hcard_eq : S.card = (Subtype.val '' (S : Set W.cubes)).ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset]
    rw [hcard_eq]
    exact (Set.ncard_le_ncard himg (W.finite_mem_thickening x.1)).trans
      (W.ncard_mem_thickening_le x.1)

/-- **Upper Lipschitz bound for the coordinate embedding**: for any domain
$\Omega \subseteq \mathbb{R}^n$ (`[NeZero n]`) with Whitney decomposition `W`, and any
`p, q : UnorderedTuple m (ShortcutSpace Ω)`,
$\sum_{Q \in \mathcal{C}} W_2(\phi_Q^*(p), \phi_Q^*(q))^2 \le 2 \cdot 9^2 \cdot 12^n (n + 1)
W_2^2(p, q)$. -/
theorem coordEmbedding_lipschitz_sq {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω) (m : ℕ)
    (p q : UnorderedTuple m (Metric.ShortcutSpace Ω)) :
    ∑' Q : W.cubes, dist (coordProj Q.1 p) (coordProj Q.1 q) ^ 2 ≤
      (2 * 9 ^ 2 * 12 ^ n * (n + 1) : ℝ) * dist p q ^ 2 := by
  classical
  induction p using UnorderedTuple.ind with
  | h pt =>
    induction q using UnorderedTuple.ind with
    | h qt =>
      let F : Finset W.cubes :=
        (finite_support_coordProj W (UnorderedTuple.ofTuple pt)).toFinset ∪
          (finite_support_coordProj W (UnorderedTuple.ofTuple qt)).toFinset
      have htsum_eq :
          (∑' Q : W.cubes,
              dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
                (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2) =
            ∑ Q ∈ F,
              dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
                (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2 := by
        refine tsum_eq_sum fun Q hQ ↦ ?_
        have hp0 : coordProj Q.1 (UnorderedTuple.ofTuple pt) = 0 := by
          by_contra hpne
          exact hQ (Finset.mem_union_left _
            ((finite_support_coordProj W (UnorderedTuple.ofTuple pt)).mem_toFinset.mpr hpne))
        have hq0 : coordProj Q.1 (UnorderedTuple.ofTuple qt) = 0 := by
          by_contra hqne
          exact hQ (Finset.mem_union_right _
            ((finite_support_coordProj W (UnorderedTuple.ofTuple qt)).mem_toFinset.mpr hqne))
        simp [hp0, hq0]
      obtain ⟨σ, hσ⟩ := UnorderedTuple.exists_perm_dist_ofTuple_sq pt qt
      let inThick : WhitneyCube n → ShortcutSpace Ω → Prop := fun Q z ↦
        ∃ x : Ω, z = ShortcutSpace.ofMem x ∧ x.1 ∈ Metric.thickening (Q.sideLength / 4) Q.toSet
      have hnot_thick_zero : ∀ (Q : WhitneyCube n) (z : ShortcutSpace Ω),
          ¬ inThick Q z → localCoordMap Q z = 0 := by
        intro Q z hnot
        cases z with
        | boundary => exact localCoordMap_boundary Q
        | ofMem x =>
          refine localCoordMap_eq_zero_of_notMem_thickening fun hth ↦ ?_
          exact hnot ⟨x, rfl, hth⟩
      have hcube_bound : ∀ Q : W.cubes,
          dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
            (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2 ≤
          (9 ^ 2 * (n + 1 : ℝ)) * ∑ k : Fin m,
            if inThick Q.1 (pt k) ∨ inThick Q.1 (qt (σ k)) then
              dist (pt k) (qt (σ k)) ^ 2
            else 0 := by
        intro Q
        rw [coordProj_ofTuple, coordProj_ofTuple]
        have hperm := UnorderedTuple.dist_ofTuple_sq_le_sum
          (localCoordMap Q.1 ∘ pt) (localCoordMap Q.1 ∘ qt) σ
        refine hperm.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        dsimp only [Function.comp_apply]
        by_cases hk : inThick Q.1 (pt k) ∨ inThick Q.1 (qt (σ k))
        · simp only [hk, ↓reduceIte]
          have hlip : dist (localCoordMap Q.1 (pt k)) (localCoordMap Q.1 (qt (σ k))) ≤
              9 * Real.sqrt (n + 1 : ℝ) * dist (pt k) (qt (σ k)) := by
            rw [dist_eq_norm]
            exact localCoordMap_lipschitz_shortcut W Q.2 (pt k) (qt (σ k))
          have hsq := pow_le_pow_left₀ dist_nonneg hlip 2
          have hcoeff : (9 * Real.sqrt (n + 1 : ℝ) * dist (pt k) (qt (σ k))) ^ 2 =
              9 ^ 2 * (n + 1 : ℝ) * dist (pt k) (qt (σ k)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          exact hsq.trans_eq hcoeff
        · simp only [hk, ↓reduceIte]
          have hnot : ¬ inThick Q.1 (pt k) ∧ ¬ inThick Q.1 (qt (σ k)) := not_or.mp hk
          rw [hnot_thick_zero Q.1 (pt k) hnot.1,
            hnot_thick_zero Q.1 (qt (σ k)) hnot.2, dist_self, zero_pow two_ne_zero, mul_zero]
      have hsum_cubes :
          ∑ Q ∈ F,
              dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
                (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2 ≤
            (9 ^ 2 * (n + 1 : ℝ)) * ∑ Q ∈ F, ∑ k : Fin m,
              if inThick Q.1 (pt k) ∨ inThick Q.1 (qt (σ k)) then
                dist (pt k) (qt (σ k)) ^ 2
              else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun Q _ ↦ hcube_bound Q
      have hsum_split :
          (∑ Q ∈ F, ∑ k : Fin m,
              if inThick Q.1 (pt k) ∨ inThick Q.1 (qt (σ k)) then
                dist (pt k) (qt (σ k)) ^ 2
              else 0) ≤
            (∑ k : Fin m, ∑ Q ∈ F,
              if inThick Q.1 (pt k) then dist (pt k) (qt (σ k)) ^ 2 else 0) +
            (∑ k : Fin m, ∑ Q ∈ F,
              if inThick Q.1 (qt (σ k)) then dist (pt k) (qt (σ k)) ^ 2 else 0) := by
        rw [Finset.sum_comm (s := F), ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun Q _ ↦ ?_
        have hd_nn : 0 ≤ dist (pt k) (qt (σ k)) ^ 2 := sq_nonneg _
        by_cases h1 : inThick Q.1 (pt k) <;> by_cases h2 : inThick Q.1 (qt (σ k)) <;>
          simp [h1, h2, hd_nn]
      have hcount_bound : ∀ (f : Fin m → ShortcutSpace Ω),
          (∑ k : Fin m, ∑ Q ∈ F,
              if inThick Q.1 (f k) then dist (pt k) (qt (σ k)) ^ 2 else 0) ≤
            (12 ^ n : ℝ) * ∑ k : Fin m, dist (pt k) (qt (σ k)) ^ 2 := by
        intro f
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((F.filter fun Q ↦ inThick Q.1 (f k)).card : ℝ) ≤ (12 ^ n : ℝ) := by
          exact_mod_cast card_subset_mem_thickening_le W (F.filter fun Q ↦ inThick Q.1 (f k))
            (f k) (fun _ hQ ↦ (Finset.mem_filter.mp hQ).2)
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      have htotal_inner :
          (∑ Q ∈ F, ∑ k : Fin m,
              if inThick Q.1 (pt k) ∨ inThick Q.1 (qt (σ k)) then
                dist (pt k) (qt (σ k)) ^ 2
              else 0) ≤
            (2 * 12 ^ n : ℝ) * dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) ^ 2 :=
        by
        have h1 := hcount_bound pt
        have h2 := hcount_bound (fun k ↦ qt (σ k))
        rw [hσ]
        linarith
      rw [htsum_eq]
      calc
        ∑ Q ∈ F,
            dist (coordProj Q.1 (UnorderedTuple.ofTuple pt))
              (coordProj Q.1 (UnorderedTuple.ofTuple qt)) ^ 2
            ≤ (9 ^ 2 * (n + 1 : ℝ)) *
                ((2 * 12 ^ n : ℝ) *
                  dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) ^ 2) :=
          hsum_cubes.trans (mul_le_mul_of_nonneg_left htotal_inner (by positivity))
        _ = (2 * 9 ^ 2 * 12 ^ n * (n + 1) : ℝ) *
              dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) ^ 2 := by ring

/-- Upper Lipschitz bound for `coordEmbedding` in `TupleL2Sum`:
`dist (coordEmbedding W p) (coordEmbedding W q) ^ 2 ≤
(2 * 9 ^ 2 * 12 ^ n * (n + 1) : ℝ) * dist p q ^ 2`. -/
theorem coordEmbedding_dist_sq_le {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω) {m : ℕ}
    (p q : UnorderedTuple m (Metric.ShortcutSpace Ω)) :
    dist (coordEmbedding W p) (coordEmbedding W q) ^ 2 ≤
      (2 * 9 ^ 2 * 12 ^ n * (n + 1) : ℝ) * dist p q ^ 2 := by
  rw [TupleL2Sum.dist_sq_eq_tsum]
  simpa [coordEmbedding_apply] using coordEmbedding_lipschitz_sq W m p q

/-- Non-squared Lipschitz bound for `coordEmbedding` in `TupleL2Sum`. -/
theorem coordEmbedding_dist_le {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω) {m : ℕ}
    (p q : UnorderedTuple m (Metric.ShortcutSpace Ω)) :
    dist (coordEmbedding W p) (coordEmbedding W q) ≤
      Real.sqrt (2 * 9 ^ 2 * 12 ^ n * (n + 1) : ℝ) * dist p q := by
  have hsq := coordEmbedding_dist_sq_le W p q
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity),
    Real.sqrt_sq dist_nonneg] at hsqrt
  exact hsqrt

end GlobalEmbedding

end Papers.arxiv_2212_01280
