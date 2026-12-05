module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "Neural network-based, structure-preserving entropy closures for the
   Boltzmann moment system", arXiv:2201.10364, https://arxiv.org/abs/2201.10364. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10364.EntropyClosure
public import Papers.arxiv_2201_10364.NeuralArchitectures
public import Papers.arxiv_2201_10364.VertexDistanceBound

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sobolev Generalization Gap, Boundary Blowup, Refinement, and Structure Preservation

This module completes Section 4.3 (`main.tex`, lines 692–749) and
links the neural network closures to the structure-preserving moment properties of Section 2.2
and Section 3.2. All results are proved under standard Lean axioms.

## Main declarations

* **Diameter and Sobolev generalization gap bounds**: `diam_convexHull_range_eq_sup`,
  `exists_dist_eq_diam_convexHull_range`, `exists_diam_feasibleGradientSetAt_le`,
  `diam_feasibleGradientSetAt_le`, `norm_gradient_sub_le_diam_feasibleGradientSetAt`,
  `sobolev_generalization_gap_bound`, `icnn_sobolev_generalization_gap_bound`.
* **Boundary blowup and refinement monotonicity**: `opNorm_symm_ge_of_near_linear_dep`,
  `opNorm_symm_ge_of_near_parallel`, `opNorm_symm_ge_of_near_antiparallel`,
  `diam_feasibleGradientSetAt_ge_of_slack`, `feasibleGradientSetOf`,
  `mem_feasibleGradientSetOf_iff`, `feasibleGradientSetOf_anti`,
  `diam_feasibleGradientSetOf_mono`.
* **Closure structure preservation**: `momentVec_collisionInvariant_eq_zero`,
  `entropyDissipation_entropyReconstruction`, `hTheorem_entropyReconstruction_tfae`.

## Source correspondence

Read against `main.tex` (arXiv:2201.10364):
* Section 4.3, lines 692–695 and 741–746: diameter characterization of `A_{x*}` and the local
  Sobolev gradient generalization gap bound for convex neural networks and softplus ICNNs.
* Section 4.3, lines 747–749: operator-norm and diameter blowup near `∂C(X_d)`, and shrinkage of
  the feasible gradient polyhedron under additional training points.
* Sections 2.2 and 3.2: conservation of collision invariants, entropy dissipation, and H-theorem for
  exponential entropy reconstructions.

## Formalization Notes

* Lines 744–745 state `diam(A_{x*}) ≤ (‖X_i⁻¹‖ + ‖X_j⁻¹‖) C_{x*}` without specifying that `(i, j)`
  attains the diameter (or taking the maximum over pairs); we prove both the existential
  diameter-attaining bound and the universal `max_{i,j}` / `2 max_k` upper bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2201_10364

/-! ### 1. Polyhedron Diameter and Local Sobolev Generalization Gap Bounds -/

section GeneralizationGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric diameter of the convex hull of a nonempty finite family `v` equals the maximum
pairwise distance between its generators. -/
theorem diam_convexHull_range_eq_sup {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → E) :
    Metric.diam (convexHull ℝ (Set.range v)) =
      Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ dist (v p.1) (v p.2) := by
  set M := Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ dist (v p.1) (v p.2)
  have hM_nn : 0 ≤ M :=
    dist_nonneg.trans (Finset.le_sup' (fun p : ι × ι ↦ dist (v p.1) (v p.2))
      (Finset.mem_univ (Classical.arbitrary ι, Classical.arbitrary ι)))
  have hle : Metric.diam (convexHull ℝ (Set.range v)) ≤ M := by
    refine Metric.diam_le_of_forall_dist_le hM_nn fun x hx y hy ↦ ?_
    have hball_y : convexHull ℝ (Set.range v) ⊆ Metric.closedBall y M := by
      refine convexHull_min ?_ (convex_closedBall y M)
      rintro _ ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      have hball_i : convexHull ℝ (Set.range v) ⊆ Metric.closedBall (v i) M := by
        refine convexHull_min ?_ (convex_closedBall (v i) M)
        rintro _ ⟨j, rfl⟩
        rw [Metric.mem_closedBall, dist_comm]
        exact Finset.le_sup' (fun p : ι × ι ↦ dist (v p.1) (v p.2)) (Finset.mem_univ (i, j))
      exact Metric.mem_closedBall.mp (hball_i hy)
    exact Metric.mem_closedBall.mp (hball_y hx)
  have hge : M ≤ Metric.diam (convexHull ℝ (Set.range v)) := by
    obtain ⟨⟨i₀, j₀⟩, _, hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun p : ι × ι ↦ dist (v p.1) (v p.2)
    dsimp only [M]
    rw [hEq]
    have hbd : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
      (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ) |>.isBounded
    exact Metric.dist_le_diam_of_mem hbd
      (subset_convexHull ℝ _ (Set.mem_range_self i₀))
      (subset_convexHull ℝ _ (Set.mem_range_self j₀))
  exact le_antisymm hle hge

/-- The metric diameter of the convex hull of a nonempty finite family `v` is attained at some pair
of generators `v i, v j`. -/
theorem exists_dist_eq_diam_convexHull_range {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → E) :
    ∃ i j : ι, Metric.diam (convexHull ℝ (Set.range v)) = dist (v i) (v j) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [diam_convexHull_range_eq_sup]
  obtain ⟨⟨i, j⟩, _, hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun p : ι × ι ↦ dist (v p.1) (v p.2)
  exact ⟨i, j, hEq⟩

variable {d : ℕ}

/-- Every diameter of a nonempty `feasibleGradientSetAt` is attained at two polyhedron vertices and
bounded by `(‖X_i⁻¹‖ + ‖X_j⁻¹‖) * gradSpread g` for that pair `(i, j)`. -/
theorem exists_diam_feasibleGradientSetAt_le (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (hA : (feasibleGradientSetAt xStar x g).Nonempty) :
    ∃ i j : Fin (d + 1),
      Metric.diam (feasibleGradientSetAt xStar x g) =
        ‖polyhedronVertexAt xStar x hxStar g i - polyhedronVertexAt xStar x hxStar g j‖ ∧
      Metric.diam (feasibleGradientSetAt xStar x g) ≤
        (‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
          ‖((faceNormalizedEquivAt xStar x hxStar hd j).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g := by
  have h0' := zero_mem_interior_convexHull_sub hxStar
  have hV : feasibleGradientSetAt xStar x g =
      convexHull ℝ (Set.range (polyhedronVertexAt xStar x hxStar g)) :=
    feasibleGradientSet_eq_convexHull_vertices h0' hA
  have hV_diam : Metric.diam (feasibleGradientSetAt xStar x g) =
      Metric.diam (convexHull ℝ (Set.range (polyhedronVertexAt xStar x hxStar g))) := by
    rw [hV]
  obtain ⟨i, j, hEq⟩ := exists_dist_eq_diam_convexHull_range (polyhedronVertexAt xStar x hxStar g)
  rw [← hV_diam, dist_eq_norm] at hEq
  refine ⟨i, j, hEq, ?_⟩
  rw [hEq]
  exact (theorem_vertexDistanceBoundAt hd hxStar g).2 i j

/-- Universal upper bound on `Metric.diam (feasibleGradientSetAt xStar x g)` over all vertex pairs
`(i, j)` and via twice the worst-case inverse face operator norm. -/
theorem diam_feasibleGradientSetAt_le (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (hA : (feasibleGradientSetAt xStar x g).Nonempty) :
    Metric.diam (feasibleGradientSetAt xStar x g) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (d + 1) × Fin (d + 1) ↦
        ‖((faceNormalizedEquivAt xStar x hxStar hd p.1).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
          ‖((faceNormalizedEquivAt xStar x hxStar hd p.2).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g ∧
    Metric.diam (feasibleGradientSetAt xStar x g) ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (d + 1) ↦
        ‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g := by
  obtain ⟨i, j, _, hle⟩ := exists_diam_feasibleGradientSetAt_le hd hxStar hA
  have hgs : 0 ≤ gradSpread g := (norm_nonneg _).trans (norm_sub_le_gradSpread g 0 0)
  have hsup1 : ‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
      (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
      ‖((faceNormalizedEquivAt xStar x hxStar hd j).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
      Finset.univ.sup' Finset.univ_nonempty fun p : Fin (d + 1) × Fin (d + 1) ↦
        ‖((faceNormalizedEquivAt xStar x hxStar hd p.1).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
          ‖((faceNormalizedEquivAt xStar x hxStar hd p.2).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ :=
    Finset.le_sup' (fun p : Fin (d + 1) × Fin (d + 1) ↦
      ‖((faceNormalizedEquivAt xStar x hxStar hd p.1).symm :
          (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
        ‖((faceNormalizedEquivAt xStar x hxStar hd p.2).symm :
          (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) (Finset.mem_univ (i, j))
  have hsup2 : ‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
      (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
      ‖((faceNormalizedEquivAt xStar x hxStar hd j).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
      2 * Finset.univ.sup' Finset.univ_nonempty fun k : Fin (d + 1) ↦
        ‖((faceNormalizedEquivAt xStar x hxStar hd k).symm :
          (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
    have hi := Finset.le_sup' (fun k : Fin (d + 1) ↦
      ‖((faceNormalizedEquivAt xStar x hxStar hd k).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) (Finset.mem_univ i)
    have hj := Finset.le_sup' (fun k : Fin (d + 1) ↦
      ‖((faceNormalizedEquivAt xStar x hxStar hd k).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) (Finset.mem_univ j)
    linarith
  exact ⟨hle.trans (mul_le_mul_of_nonneg_right hsup1 hgs),
    hle.trans (mul_le_mul_of_nonneg_right hsup2 hgs)⟩

/-- Local gradient error bound: for convex `fStar` and `net` whose gradients agree at all
training points `x i`, the gradient error at an interior point `xStar` is bounded by
`Metric.diam (feasibleGradientSetAt xStar x (fun i ↦ gradient fStar (x i)))`. -/
theorem norm_gradient_sub_le_diam_feasibleGradientSetAt
    {xStar : EuclideanSpace ℝ (Fin d)} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {fStar net : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hnet : ConvexOn ℝ (convexHull ℝ (Set.range x)) net)
    (hdfStar : DifferentiableAt ℝ fStar xStar) (hdnet : DifferentiableAt ℝ net xStar)
    (hdfx : ∀ i, DifferentiableAt ℝ fStar (x i)) (hdnx : ∀ i, DifferentiableAt ℝ net (x i))
    (hgrad_eq : ∀ i, gradient fStar (x i) = gradient net (x i)) :
    ‖gradient fStar xStar - gradient net xStar‖ ≤
      Metric.diam (feasibleGradientSetAt xStar x (fun i ↦ gradient fStar (x i))) := by
  have hf_mem := gradient_mem_feasibleGradientSetAt hf (interior_subset hxStar) hdfStar hdfx
  have hn_mem : gradient net xStar ∈
      feasibleGradientSetAt xStar x (fun i ↦ gradient fStar (x i)) := by
    have h := gradient_mem_feasibleGradientSetAt hnet (interior_subset hxStar) hdnet hdnx
    simpa only [hgrad_eq] using h
  have hbd : Bornology.IsBounded
      (feasibleGradientSetAt xStar x (fun i ↦ gradient fStar (x i))) :=
    isBounded_feasibleGradientSet (zero_mem_interior_convexHull_sub hxStar) ⟨_, hf_mem⟩
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hbd hf_mem hn_mem

/-- **Local Sobolev generalization gap bound**: when `sobolevLoss Finset.univ x fStar net = 0` for
convex `fStar` and `net` differentiable at `xStar` and the training points `x i`, the gradient error
at `xStar ∈ interior (convexHull ℝ (Set.range x))` is bounded by the feasible gradient polyhedron
diameter and hence by the inverse face-operator norms and `gradSpread`. -/
theorem sobolev_generalization_gap_bound (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {fStar net : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hnet : ConvexOn ℝ (convexHull ℝ (Set.range x)) net)
    (hdfStar : DifferentiableAt ℝ fStar xStar) (hdnet : DifferentiableAt ℝ net xStar)
    (hdfx : ∀ i, DifferentiableAt ℝ fStar (x i)) (hdnx : ∀ i, DifferentiableAt ℝ net (x i))
    (hloss : sobolevLoss Finset.univ x fStar net = 0) :
    let g := fun i ↦ gradient fStar (x i)
    let A := feasibleGradientSetAt xStar x g
    ‖gradient fStar xStar - gradient net xStar‖ ≤ Metric.diam A ∧
      (∃ i j : Fin (d + 1),
        Metric.diam A ≤
          (‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
              (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ +
            ‖((faceNormalizedEquivAt xStar x hxStar hd j).symm :
              (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g) ∧
      ‖gradient fStar xStar - gradient net xStar‖ ≤
        2 * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (d + 1) ↦
          ‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
            (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g := by
  intro g A
  have hgrad_eq : ∀ i, gradient fStar (x i) = gradient net (x i) := fun i ↦
    (eq_and_gradient_eq_of_sobolevLoss_eq_zero hloss (Finset.mem_univ i)).2
  have hgap := norm_gradient_sub_le_diam_feasibleGradientSetAt hxStar hf hnet hdfStar hdnet
    hdfx hdnx hgrad_eq
  have hA : A.Nonempty := ⟨gradient fStar xStar,
    gradient_mem_feasibleGradientSetAt hf (interior_subset hxStar) hdfStar hdfx⟩
  obtain ⟨i, j, _, hij⟩ := exists_diam_feasibleGradientSetAt_le hd hxStar hA
  have hdiam := (diam_feasibleGradientSetAt_le hd hxStar hA).2
  exact ⟨hgap, ⟨i, j, hij⟩, hgap.trans hdiam⟩

/-- **End-to-end Softplus ICNN generalization gap corollary**: for any nonnegative-weight softplus
ICNN `net = icnnEntropyClosure nn mean decorr hMin hMax` (`hMin ≤ hMax`) trained to zero Sobolev
loss on `x`, the gradient generalization gap at any interior point `xStar` satisfies the feasible
gradient polyhedron bound automatically. -/
theorem icnn_sobolev_generalization_gap_bound (hd : 1 ≤ d) {k : ℕ} {width : Fin (k + 1) → ℕ}
    {nn : Optimization.Ficnn d 1 width} (hW : nn.IsNonnegWeights)
    (mean : EuclideanSpace ℝ (Fin d)) (decorr : Matrix (Fin d) (Fin d) ℝ)
    {hMin hMax : ℝ} (hle : hMin ≤ hMax) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hdfStar : DifferentiableAt ℝ fStar xStar) (hdfx : ∀ i, DifferentiableAt ℝ fStar (x i))
    (hloss : sobolevLoss Finset.univ x fStar
      (icnnEntropyClosure nn mean decorr hMin hMax) = 0) :
    let net := icnnEntropyClosure nn mean decorr hMin hMax
    let g := fun i ↦ gradient fStar (x i)
    ‖gradient fStar xStar - gradient net xStar‖ ≤
      Metric.diam (feasibleGradientSetAt xStar x g) ∧
    ‖gradient fStar xStar - gradient net xStar‖ ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (d + 1) ↦
        ‖((faceNormalizedEquivAt xStar x hxStar hd i).symm :
          (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖) * gradSpread g := by
  intro net g
  have hnet_conv : ConvexOn ℝ (convexHull ℝ (Set.range x)) net :=
    (convexOn_icnnEntropyClosure hW mean decorr hle).subset (Set.subset_univ _)
      (convex_convexHull ℝ _)
  have hnet_diff : Differentiable ℝ net :=
    differentiable_icnnEntropyClosure nn mean decorr hMin hMax
  have hbound := sobolev_generalization_gap_bound hd hxStar hf hnet_conv hdfStar (hnet_diff xStar)
    hdfx (fun i ↦ hnet_diff (x i)) hloss
  exact ⟨hbound.1, hbound.2.2⟩

end GeneralizationGap

/-! ### 2. Boundary Blowup Lower Bounds and Refinement Monotonicity -/

section BlowupAndRefinement

variable {d : ℕ}

/-- **Inverse face-operator blowup**: if a linear combination `∑ m, c m • x_n(k.succAbove m)` of
the `d` normalized rows of `X_k` has norm at most `δ > 0`, then
`(∑ m, |c m|) / δ ≤ ‖(X_k)⁻¹‖_{\infty → 2}`. -/
theorem opNorm_symm_ge_of_near_linear_dep (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) (k : Fin (d + 1))
    (c : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsum : ‖∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m)‖ ≤ δ) :
    (∑ m : Fin d, |c m|) / δ ≤
      ‖((faceNormalizedEquivAt xStar x hxStar hd k).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
  set Xk := faceNormalizedEquivAt xStar x hxStar hd k
  let y : Fin d → ℝ := fun m ↦ if 0 ≤ c m then 1 else -1
  have hy_norm : ‖y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro m
    by_cases hcm : 0 ≤ c m <;> simp [y, hcm]
  have hy_dot : ∑ m : Fin d, c m * y m = ∑ m : Fin d, |c m| := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hcm : 0 ≤ c m
    · simp [y, hcm, abs_of_nonneg hcm]
    · simp [y, hcm, abs_of_neg (not_le.mp hcm)]
  have hinner : ∑ m : Fin d, |c m| =
      ⟪Xk.symm y, ∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m)⟫_ℝ := by
    rw [← hy_dot, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right]
    have happly : ⟪Xk.symm y, unitRelVec xStar x (k.succAbove m)⟫_ℝ = y m := by
      simpa [Xk, faceNormalizedEquivAt_apply] using congrFun (Xk.apply_symm_apply y) m
    rw [happly]
  have hle : ∑ m : Fin d, |c m| ≤
      ‖(Xk.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * δ := by
    calc ∑ m : Fin d, |c m|
        = ⟪Xk.symm y, ∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m)⟫_ℝ := hinner
      _ ≤ abs ⟪Xk.symm y, ∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m)⟫_ℝ :=
          le_abs_self _
      _ ≤ ‖Xk.symm y‖ * ‖∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖(Xk.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖y‖) * δ :=
          mul_le_mul (ContinuousLinearMap.le_opNorm
              (Xk.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) hsum (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖(Xk.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * 1) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ.le
          exact mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = ‖(Xk.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * δ := by rw [mul_one]
  exact (div_le_iff₀ hδ).mpr hle

/-- Specialization of `opNorm_symm_ge_of_near_linear_dep` to two nearly parallel unit normals
`‖xₙ i - xₙ j‖ ≤ δ` (`i ≠ j`, `i ≠ k`, `j ≠ k`), yielding `2 / δ ≤ ‖X_k⁻¹‖`. -/
theorem opNorm_symm_ge_of_near_parallel (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) {i j k : Fin (d + 1)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {δ : ℝ} (hδ : 0 < δ)
    (hpar : ‖unitRelVec xStar x i - unitRelVec xStar x j‖ ≤ δ) :
    2 / δ ≤
      ‖((faceNormalizedEquivAt xStar x hxStar hd k).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
  obtain ⟨mi, hmi⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨mj, hmj⟩ := Fin.exists_succAbove_eq hjk
  have hmne : mi ≠ mj := fun h ↦ hij (by rw [← hmi, ← hmj, h])
  let c : Fin d → ℝ := fun m ↦ if m = mi then 1 else if m = mj then -1 else 0
  have hsum_c : ∑ m : Fin d, |c m| = 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun m ↦ |c m|) (Finset.mem_univ mi),
      ← Finset.add_sum_erase (Finset.univ.erase mi) (fun m ↦ |c m|)
        (Finset.mem_erase.mpr ⟨hmne.symm, Finset.mem_univ mj⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase mi).erase mj, |c m| = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hm1 : m ≠ mi := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hm2 : m ≠ mj := (Finset.mem_erase.mp hm).1
        simp [c, hm1, hm2]
    simp only [c, ↓reduceIte, hmne.symm, abs_one, abs_neg, hrest, add_zero]
    norm_num
  have hvec : ∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m) =
      unitRelVec xStar x i - unitRelVec xStar x j := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun m ↦ c m • unitRelVec xStar x (k.succAbove m)) (Finset.mem_univ mi),
      ← Finset.add_sum_erase (Finset.univ.erase mi)
        (fun m ↦ c m • unitRelVec xStar x (k.succAbove m))
        (Finset.mem_erase.mpr ⟨hmne.symm, Finset.mem_univ mj⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase mi).erase mj,
        c m • unitRelVec xStar x (k.succAbove m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hm1 : m ≠ mi := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hm2 : m ≠ mj := (Finset.mem_erase.mp hm).1
        simp [c, hm1, hm2]
    simp only [c, ↓reduceIte, hmne.symm, one_smul, neg_one_smul, hrest, add_zero, hmi, hmj,
      ← sub_eq_add_neg]
  have h := opNorm_symm_ge_of_near_linear_dep hd hxStar k c hδ (by rwa [hvec])
  rwa [hsum_c] at h

/-- Specialization of `opNorm_symm_ge_of_near_linear_dep` to two nearly antiparallel unit normals
`‖xₙ i + xₙ j‖ ≤ δ` (`i ≠ j`, `i ≠ k`, `j ≠ k`), yielding `2 / δ ≤ ‖X_k⁻¹‖`. -/
theorem opNorm_symm_ge_of_near_antiparallel (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) {i j k : Fin (d + 1)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {δ : ℝ} (hδ : 0 < δ)
    (hantipar : ‖unitRelVec xStar x i + unitRelVec xStar x j‖ ≤ δ) :
    2 / δ ≤
      ‖((faceNormalizedEquivAt xStar x hxStar hd k).symm :
        (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
  obtain ⟨mi, hmi⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨mj, hmj⟩ := Fin.exists_succAbove_eq hjk
  have hmne : mi ≠ mj := fun h ↦ hij (by rw [← hmi, ← hmj, h])
  let c : Fin d → ℝ := fun m ↦ if m = mi then 1 else if m = mj then 1 else 0
  have hsum_c : ∑ m : Fin d, |c m| = 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun m ↦ |c m|) (Finset.mem_univ mi),
      ← Finset.add_sum_erase (Finset.univ.erase mi) (fun m ↦ |c m|)
        (Finset.mem_erase.mpr ⟨hmne.symm, Finset.mem_univ mj⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase mi).erase mj, |c m| = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hm1 : m ≠ mi := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hm2 : m ≠ mj := (Finset.mem_erase.mp hm).1
        simp [c, hm1, hm2]
    simp only [c, ↓reduceIte, hmne.symm, abs_one, hrest, add_zero]
    norm_num
  have hvec : ∑ m : Fin d, c m • unitRelVec xStar x (k.succAbove m) =
      unitRelVec xStar x i + unitRelVec xStar x j := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun m ↦ c m • unitRelVec xStar x (k.succAbove m)) (Finset.mem_univ mi),
      ← Finset.add_sum_erase (Finset.univ.erase mi)
        (fun m ↦ c m • unitRelVec xStar x (k.succAbove m))
        (Finset.mem_erase.mpr ⟨hmne.symm, Finset.mem_univ mj⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase mi).erase mj,
        c m • unitRelVec xStar x (k.succAbove m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hm1 : m ≠ mi := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hm2 : m ≠ mj := (Finset.mem_erase.mp hm).1
        simp [c, hm1, hm2]
    simp only [c, ↓reduceIte, hmne.symm, one_smul, hrest, add_zero, hmi, hmj]
  have h := opNorm_symm_ge_of_near_linear_dep hd hxStar k c hδ (by rwa [hvec])
  rwa [hsum_c] at h

/-- **Exact diameter lower bound near a facet**: whenever `xStar` has barycentric weights `a` with
`0 < a m`, `1 ≤ d`, and `(feasibleGradientSetAt xStar x g).Nonempty`,
`feasibleSlack a (fun m ↦ x m - xStar) g / (a i * ‖x i - xStar‖) ≤ diam A_{x*}`.
Thus `diam(A_{x*}) → ∞` whenever `a i → 0⁺` while `feasibleSlack` stays bounded away from `0`. -/
theorem diam_feasibleGradientSetAt_ge_of_slack (hd : 1 ≤ d) {xStar : EuclideanSpace ℝ (Fin d)}
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    {a : Fin (d + 1) → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_sum : ∑ m, a m • x m = xStar)
    (hA : (feasibleGradientSetAt xStar x g).Nonempty) {i j : Fin (d + 1)} (hij : i ≠ j)
    (ha_one : ∑ m, a m = 1) :
    feasibleSlack a (fun m ↦ x m - xStar) g / (a i * ‖x i - xStar‖) ≤
      Metric.diam (feasibleGradientSetAt xStar x g) := by
  have h0' := zero_mem_interior_convexHull_sub hxStar
  have ha_zero : ∑ m, a m • (x m - xStar) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ha_sum, ← Finset.sum_smul, ha_one, one_smul,
      sub_self]
  have hinner := inner_vertex_sub_eq_slack_div (g := g) h0' ha_pos ha_zero hij
  have hbd : Bornology.IsBounded (feasibleGradientSetAt xStar x g) :=
    isBounded_feasibleGradientSet h0' hA
  have hvi : polyhedronVertexAt xStar x hxStar g i ∈ feasibleGradientSetAt xStar x g :=
    polyhedronVertex_mem_feasibleGradientSet h0' hA i
  have hvj : polyhedronVertexAt xStar x hxStar g j ∈ feasibleGradientSetAt xStar x g :=
    polyhedronVertex_mem_feasibleGradientSet h0' hA j
  have hdist : ‖polyhedronVertexAt xStar x hxStar g j - polyhedronVertexAt xStar x hxStar g i‖ ≤
      Metric.diam (feasibleGradientSetAt xStar x g) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbd hvj hvi
  have hnx : 0 < ‖x i - xStar‖ :=
    norm_pos_iff.mpr (sub_ne_zero_of_mem_interior_convexHull hd hxStar i)
  have hcs : abs ⟪polyhedronVertexAt xStar x hxStar g j - polyhedronVertexAt xStar x hxStar g i,
      x i - xStar⟫_ℝ ≤
      ‖polyhedronVertexAt xStar x hxStar g j - polyhedronVertexAt xStar x hxStar g i‖ *
        ‖x i - xStar‖ :=
    abs_real_inner_le_norm _ _
  have hdiv : feasibleSlack a (fun m ↦ x m - xStar) g / a i ≤
      ‖polyhedronVertexAt xStar x hxStar g j - polyhedronVertexAt xStar x hxStar g i‖ *
        ‖x i - xStar‖ := by
    rw [← hinner]
    exact (le_abs_self _).trans hcs
  have hdiv2 : (feasibleSlack a (fun m ↦ x m - xStar) g / a i) / ‖x i - xStar‖ ≤
      ‖polyhedronVertexAt xStar x hxStar g j - polyhedronVertexAt xStar x hxStar g i‖ :=
    (div_le_iff₀ hnx).mpr hdiv
  rw [div_div] at hdiv2
  exact hdiv2.trans hdist

/-- Feasible gradient set over an arbitrary training sample set `T ⊆ ℝ^d`. -/
def feasibleGradientSetOf (xStar : EuclideanSpace ℝ (Fin d))
    (T : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ y ∈ T, ⟪v, y - xStar⟫_ℝ ≤ ⟪g y, y - xStar⟫_ℝ}

theorem feasibleGradientSetOf_def (xStar : EuclideanSpace ℝ (Fin d))
    (T : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    feasibleGradientSetOf xStar T g =
      {v | ∀ y ∈ T, ⟪v, y - xStar⟫_ℝ ≤ ⟪g y, y - xStar⟫_ℝ} := by rfl

@[simp]
theorem mem_feasibleGradientSetOf_iff (xStar : EuclideanSpace ℝ (Fin d))
    (T : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ feasibleGradientSetOf xStar T g ↔
      ∀ y ∈ T, ⟪v, y - xStar⟫_ℝ ≤ ⟪g y, y - xStar⟫_ℝ := by rfl

/-- Adding training points shrinks the feasible gradient set: `T₁ ⊆ T₂ → A(T₂) ⊆ A(T₁)`. -/
theorem feasibleGradientSetOf_anti (xStar : EuclideanSpace ℝ (Fin d))
    {T₁ T₂ : Set (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : T₁ ⊆ T₂) :
    feasibleGradientSetOf xStar T₂ g ⊆ feasibleGradientSetOf xStar T₁ g := fun _ hv y hy ↦
  hv y (hT hy)

/-- Adding training points does not increase the diameter of the feasible gradient set whenever the
coarser feasible gradient set is bounded. -/
theorem diam_feasibleGradientSetOf_mono (xStar : EuclideanSpace ℝ (Fin d))
    {T₁ T₂ : Set (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hT : T₁ ⊆ T₂)
    (hbd : Bornology.IsBounded (feasibleGradientSetOf xStar T₁ g)) :
    Metric.diam (feasibleGradientSetOf xStar T₂ g) ≤
      Metric.diam (feasibleGradientSetOf xStar T₁ g) :=
  Metric.diam_mono (feasibleGradientSetOf_anti xStar g hT) hbd

end BlowupAndRefinement

/-! ### 3. Structure Preservation for Exponential and Neural Closures -/

section StructurePreservation

variable {V : Type*} [MeasurableSpace V] {d : ℕ}

/-- **Conservation of collision invariants**: if a moment basis component `m · i` is a collision
invariant for `Q` (`∀ g ∈ Dom(Q), ∫ v in M, m v i * Q g v ∂μ = 0`), then the collision moment
source of any density `g` in `Dom(Q)` vanishes in the `i`-th component. -/
theorem momentVec_collisionInvariant_eq_zero {μ : Measure V} {M : Set V}
    {m : V → EuclideanSpace ℝ (Fin d)} (Q : (V → ℝ) → (V → ℝ)) (i : Fin d)
    (hinv : ∀ g : V → ℝ, IntegrableOn g M μ → IntegrableOn (fun v ↦ m v i * Q g v) M μ →
      ∫ v in M, m v i * Q g v ∂μ = 0)
    (g : V → ℝ) (hg_int : IntegrableOn g M μ)
    (hInt : IntegrableOn (fun v ↦ Q g v • m v) M μ) :
    momentVec μ M m (Q g) i = 0 := by
  have hcoord : IntegrableOn (fun v ↦ m v i * Q g v) M μ := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hInt
    simpa only [IntegrableOn, Function.comp_def, PiLp.proj_apply, PiLp.smul_apply,
      smul_eq_mul, mul_comm] using hproj
  rw [momentVec_apply hInt i]
  have hswap : ∫ v in M, Q g v * m v i ∂μ = ∫ v in M, m v i * Q g v ∂μ := by
    simp_rw [mul_comm (Q g _) (m _ i)]
  rw [hswap]
  exact hinv g hg_int hcoord

/-- **Entropy dissipation for exponential closures**: since `log (entropyReconstruction m α v) =
⟪α, m v⟫_ℝ`, kinetic entropy dissipation `∫ log g · Q(g) ∂μ ≤ 0` of `Q` yields moment entropy
dissipation `⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ ≤ 0` for any multiplier `α`
(including `α = gradient (icnnEntropyClosure ...) u`). -/
theorem entropyDissipation_entropyReconstruction {μ : Measure V} {M : Set V} (hM : MeasurableSet M)
    {m : V → EuclideanSpace ℝ (Fin d)} (Q : (V → ℝ) → (V → ℝ))
    (hdiss : ∀ g : V → ℝ, (∀ v ∈ M, 0 < g v) → IntegrableOn g M μ →
      IntegrableOn (fun v ↦ Real.log (g v) * Q g v) M μ →
      ∫ v in M, Real.log (g v) * Q g v ∂μ ≤ 0)
    (α : EuclideanSpace ℝ (Fin d))
    (hf_int : IntegrableOn (entropyReconstruction m α) M μ)
    (hInt : IntegrableOn (fun v ↦ Q (entropyReconstruction m α) v • m v) M μ) :
    ⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ ≤ 0 := by
  have hlog : ∀ v ∈ M, Real.log (entropyReconstruction m α v) = ⟪α, m v⟫_ℝ := fun v _ ↦ by
    rw [entropyReconstruction_def, Real.log_exp]
  have hinner : ⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ =
      ∫ v in M, Real.log (entropyReconstruction m α v) * Q (entropyReconstruction m α) v ∂μ := by
    rw [inner_momentVec hInt α]
    refine setIntegral_congr_fun hM fun v hv ↦ ?_
    rw [hlog v hv, mul_comm]
  have hlog_int : IntegrableOn (fun v ↦
      Real.log (entropyReconstruction m α v) * Q (entropyReconstruction m α) v) M μ := by
    have hinner_int : IntegrableOn (fun v ↦ Q (entropyReconstruction m α) v * ⟪α, m v⟫_ℝ) M μ := by
      have h := (innerSL ℝ α).integrable_comp hInt
      simpa only [IntegrableOn, Function.comp_def, innerSL_apply_apply,
        real_inner_smul_right] using h
    exact hinner_int.congr_fun (fun v hv ↦ by dsimp only; rw [hlog v hv, mul_comm]) hM
  rw [hinner]
  exact hdiss (entropyReconstruction m α) (fun v _ ↦ entropyReconstruction_pos m α v)
    hf_int hlog_int

/-- **Moment H-theorem equivalence**: under the three-way kinetic H-theorem characterization for
`Q` relative to the collision-invariant subspace `E`, the following four statements are equivalent
for any exponential closure `f_α = entropyReconstruction m α`:
1. zero moment entropy dissipation `⟪α, momentVec μ M m (Q f_α)⟫_ℝ = 0`,
2. zero moment collision term `momentVec μ M m (Q f_α) = 0`,
3. `v ↦ ⟪α, m v⟫_ℝ` belongs to the collision-invariant span `E`, and
4. kinetic equilibrium `Q f_α = 0` `μ`-a.e. on `M`. -/
theorem hTheorem_entropyReconstruction_tfae {μ : Measure V} {M : Set V} (hM : MeasurableSet M)
    {m : V → EuclideanSpace ℝ (Fin d)} (Q : (V → ℝ) → (V → ℝ))
    (E : Submodule ℝ (V → ℝ))
    (hHT : ∀ g : V → ℝ, (∀ v ∈ M, 0 < g v) → IntegrableOn g M μ →
      IntegrableOn (fun v ↦ Real.log (g v) * Q g v) M μ →
      [∫ v in M, Real.log (g v) * Q g v ∂μ = 0,
       ∀ᵐ v ∂μ.restrict M, Q g v = 0,
       (fun v ↦ Real.log (g v)) ∈ E].TFAE)
    (α : EuclideanSpace ℝ (Fin d))
    (hf_int : IntegrableOn (entropyReconstruction m α) M μ)
    (hInt : IntegrableOn (fun v ↦ Q (entropyReconstruction m α) v • m v) M μ) :
    [⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ = 0,
     momentVec μ M m (Q (entropyReconstruction m α)) = 0,
     (fun v ↦ ⟪α, m v⟫_ℝ) ∈ E,
     ∀ᵐ v ∂μ.restrict M, Q (entropyReconstruction m α) v = 0].TFAE := by
  have hlog : ∀ v, Real.log (entropyReconstruction m α v) = ⟪α, m v⟫_ℝ := fun v ↦ by
    rw [entropyReconstruction_def, Real.log_exp]
  have hlog_fun : (fun v ↦ Real.log (entropyReconstruction m α v)) = fun v ↦ ⟪α, m v⟫_ℝ :=
    funext hlog
  have hinner : ⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ =
      ∫ v in M, Real.log (entropyReconstruction m α v) * Q (entropyReconstruction m α) v ∂μ := by
    rw [inner_momentVec hInt α]
    refine setIntegral_congr_fun hM fun v _ ↦ ?_
    rw [hlog v, mul_comm]
  have hlog_int : IntegrableOn (fun v ↦
      Real.log (entropyReconstruction m α v) * Q (entropyReconstruction m α) v) M μ := by
    have hinner_int : IntegrableOn (fun v ↦ Q (entropyReconstruction m α) v * ⟪α, m v⟫_ℝ) M μ := by
      have h := (innerSL ℝ α).integrable_comp hInt
      simpa only [IntegrableOn, Function.comp_def, innerSL_apply_apply,
        real_inner_smul_right] using h
    exact hinner_int.congr_fun (fun v _ ↦ by dsimp only; rw [hlog v, mul_comm]) hM
  have htfae := hHT (entropyReconstruction m α) (fun v _ ↦ entropyReconstruction_pos m α v)
    hf_int hlog_int
  have h01 : ⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ = 0 →
      momentVec μ M m (Q (entropyReconstruction m α)) = 0 := by
    intro hzero
    rw [hinner] at hzero
    have hae : ∀ᵐ v ∂μ.restrict M, Q (entropyReconstruction m α) v = 0 :=
      (htfae.out 1 2).mp hzero
    rw [momentVec_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with v hv
    simp [hv]
  have h12 : momentVec μ M m (Q (entropyReconstruction m α)) = 0 →
      (fun v ↦ ⟪α, m v⟫_ℝ) ∈ E := by
    intro hmom
    have hzero : ∫ v in M, Real.log (entropyReconstruction m α v) *
        Q (entropyReconstruction m α) v ∂μ = 0 := by
      rw [← hinner, hmom, inner_zero_right]
    rw [← hlog_fun]
    exact (htfae.out 1 3).mp hzero
  have h23 : (fun v ↦ ⟪α, m v⟫_ℝ) ∈ E →
      ∀ᵐ v ∂μ.restrict M, Q (entropyReconstruction m α) v = 0 := by
    intro hmem
    rw [← hlog_fun] at hmem
    exact (htfae.out 3 2).mp hmem
  have h30 : (∀ᵐ v ∂μ.restrict M, Q (entropyReconstruction m α) v = 0) →
      ⟪α, momentVec μ M m (Q (entropyReconstruction m α))⟫_ℝ = 0 := by
    intro hae
    rw [hinner]
    exact (htfae.out 2 1).mp hae
  tfae_have 1 → 2 := h01
  tfae_have 2 → 3 := h12
  tfae_have 3 → 4 := h23
  tfae_have 4 → 1 := h30
  tfae_finish

end StructurePreservation

end Papers.arxiv_2201_10364

end
