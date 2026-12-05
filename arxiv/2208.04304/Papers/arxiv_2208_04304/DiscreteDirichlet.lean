module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.VertexScaling
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Discrete Laplacian, Maximum Principle, and Smooth Dirichlet Solver on Weighted Graphs

This module formalizes, in Lean with standard axioms, the weighted discrete Laplacian operator
$\Delta_\mu$, discrete harmonic functions and neighbor-averaging equivalences, finite-subset
maximum and minimum principles, unique solvability and $C^\infty$ smoothness of the finite
discrete Dirichlet linear system, and the discrete Gaussian curvature first-variation and
cotangent-weight positivity and smoothness bridges for Song Dai, *A Remark on the Rigidity of
Delaunay Triangulated Plane* (`Delaunay.tex`, `arXiv:2208.04304v1`).

## Main declarations

- Weighted discrete Laplacian and harmonic functions (in `namespace Papers.«arxiv-2208.04304»`):
  `weightedLaplacian`, `weightedLaplacian_def`, `weightedLaplacian_apply`,
  `weightedLaplacian_eq_sum_of_finite`, `weightedLaplacian_eq_sum_neighborFinset`,
  `weightedLaplacian_eq_sum_finset`, `weightedLaplacian_eq_discreteLaplacian`,
  `IsWeightedHarmonicAt`, `isWeightedHarmonicAt_def`, `isWeightedHarmonicAt_iff`,
  `isDiscreteHarmonic_iff_forall_isWeightedHarmonicAt`,
  `isWeightedHarmonicAt_iff_eq_average`, `isWeightedHarmonicAt_iff_eq_average_neighborFinset`,
  `IsWeightedHarmonicAt.eq_of_neighbors_le`, `IsWeightedHarmonicAt.eq_of_le_neighbors`,
  `isWeightedHarmonicAt_top_fin2_const`, `isWeightedHarmonicAt_path_fin3_linear`,
  `not_isWeightedHarmonicAt_top_fin2_indicator`.
- Finite-subset discrete harmonic maximum and minimum principles:
  `discreteLaplacian_max_principle_boundary`, `discreteLaplacian_min_principle_boundary`,
  `discreteLaplacian_max_principle`, `discreteLaplacian_max_principle_of_connected`,
  `discreteLaplacian_max_principle_finset`, `discreteLaplacian_abs_le_boundary_finset`,
  `discreteLaplacian_abs_le_sup'_boundary_finset`, `eq_of_isWeightedHarmonicAt_of_eq_outside`.
- Finite discrete Dirichlet linear system and $C^\infty$ smoothness:
  `dirichletMatrix`, `dirichletMatrix_def`, `dirichletMatrix_apply_diag`,
  `dirichletMatrix_apply_of_adj`, `dirichletMatrix_apply_of_ne_of_not_adj`,
  `dirichletRHS`, `dirichletRHS_def`, `dirichletRHS_apply`,
  `dirichletMatrix_mulVec_sub_dirichletRHS`, `isUnit_dirichletMatrix`,
  `dirichletMatrix_det_ne_zero`, `dirichletSolution`, `dirichletSolution_def`,
  `dirichletSolution_of_notMem`, `dirichletSolution_of_mem`,
  `isWeightedHarmonicAt_dirichletSolution`, `dirichletSolution_eq_of_isWeightedHarmonicAt`,
  `existsUnique_dirichletSolution`, `existsUnique_dirichletSolution_of_connected`,
  `existsUnique_dirichletSolution_finset`, `contDiffAt_dirichletSolution_of_mem`,
  `contDiffAt_dirichletSolution_finset`, `contDiffOn_dirichletSolution_finset`,
  `contDiffOn_dirichletSolution_pair`, `contDiffOn_dirichletSolution_edgeBoundary`.
- Curvature first variation and cotangent-weight bounds and smoothness:
  `hasDerivAt_discreteCurvature_eq_neg_weightedLaplacian`,
  `cotanWeight_ge_tan_of_isUniformlyDelaunay`, `cotanWeight_pos_of_isUniformlyDelaunay`,
  `contDiffAt_cotanWeight`, `contDiffAt_dirichletSolution_cotanWeight`,
  `contDiffOn_dirichletSolution_cotanWeight`.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 1, lines 91--95: discrete Gaussian curvature variation
  $dK_i = -\sum_{j : ij \in E} \eta_{ij}(du_j - du_i)$
  (`hasDerivAt_discreteCurvature_eq_neg_weightedLaplacian`) and uniform Delaunay cotangent weight
  positivity $\eta_{ij} \ge \tan(\epsilon / 2) > 0$ and smoothness
  (`cotanWeight_ge_tan_of_isUniformlyDelaunay`, `cotanWeight_pos_of_isUniformlyDelaunay`,
  `contDiffAt_cotanWeight`, `contDiffAt_dirichletSolution_cotanWeight`,
  `contDiffOn_dirichletSolution_cotanWeight`).
- Section 4, lines 235--240: discrete harmonic functions, maximum and minimum principles, and
  smooth finite Dirichlet solver prerequisite for `\label{bounded to rigid}`
  (`weightedLaplacian`, `IsWeightedHarmonicAt`, `discreteLaplacian_max_principle_boundary`,
  `discreteLaplacian_min_principle_boundary`, `discreteLaplacian_max_principle_finset`,
  `discreteLaplacian_abs_le_boundary_finset`, `discreteLaplacian_abs_le_sup'_boundary_finset`,
  `eq_of_isWeightedHarmonicAt_of_eq_outside`, `dirichletMatrix`, `dirichletRHS`,
  `isUnit_dirichletMatrix`, `dirichletSolution`, `isWeightedHarmonicAt_dirichletSolution`,
  `existsUnique_dirichletSolution_finset`, `contDiffAt_dirichletSolution_finset`,
  `contDiffOn_dirichletSolution_finset`, `contDiffOn_dirichletSolution_edgeBoundary`).
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex ProbabilityTheory
open scoped ContDiff Real NNReal

/-! ### 1. Weighted Discrete Laplacian, Harmonicity, and Neighbor-Average Property -/

section WeightedLaplacian
variable {V : Type*}

/-- The weighted discrete Laplacian operator
$(\Delta_\mu u)_i = \sum_{j : ij \in E} \mu_{ij}(u_j - u_i)$ on a simple graph `G` with edge
weights `μ : V → V → ℝ`. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) (i : V) : ℝ :=
  ∑ᶠ j : {j : V // G.Adj i j}, μ i j.1 * (u j.1 - u i)

/-- Function-level definitional expansion of `weightedLaplacian`. -/
theorem weightedLaplacian_def (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) :
    weightedLaplacian G μ u = fun i ↦ ∑ᶠ j : {j : V // G.Adj i j}, μ i j.1 * (u j.1 - u i) := rfl

/-- Pointwise evaluation of `weightedLaplacian G μ u` at a vertex `i : V`. -/
@[simp, grind =]
theorem weightedLaplacian_apply (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) (i : V) :
    weightedLaplacian G μ u i = ∑ᶠ j : {j : V // G.Adj i j}, μ i j.1 * (u j.1 - u i) := rfl

private lemma finsum_subtype_eq_sum_toFinset {p : V → Prop} (hfin : {j : V | p j}.Finite)
    (g : V → ℝ) : (∑ᶠ j : {j : V // p j}, g j.1) = ∑ j ∈ hfin.toFinset, g j := by
  classical
  let _ : Fintype {j : V // p j} := hfin.fintype
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_nbij (fun j : {j : V // p j} ↦ j.1) (fun j _ ↦ hfin.mem_toFinset.mpr j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, hfin.mem_toFinset.mp hj⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finsum_neighborSet_eq_sum_toFinset {G : SimpleGraph V} {i : V}
    (hfin : (G.neighborSet i).Finite) (g : V → ℝ) :
    (∑ᶠ j : {j : V // G.Adj i j}, g j.1) = ∑ j ∈ hfin.toFinset, g j :=
  finsum_subtype_eq_sum_toFinset (p := G.Adj i) hfin g

/-- Finite-sum formula for `weightedLaplacian` at a vertex `i` with finite neighborhood. -/
theorem weightedLaplacian_eq_sum_of_finite {G : SimpleGraph V} {i : V}
    (hfin : (G.neighborSet i).Finite) (μ : V → V → ℝ) (u : V → ℝ) :
    weightedLaplacian G μ u i = ∑ j ∈ hfin.toFinset, μ i j * (u j - u i) :=
  finsum_neighborSet_eq_sum_toFinset hfin (fun j ↦ μ i j * (u j - u i))

/-- Finite-sum formula for `weightedLaplacian` on a locally finite graph over
`G.neighborFinset i`. -/
theorem weightedLaplacian_eq_sum_neighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    (μ : V → V → ℝ) (u : V → ℝ) (i : V) :
    weightedLaplacian G μ u i = ∑ j ∈ G.neighborFinset i, μ i j * (u j - u i) := by
  have hfin : (G.neighborSet i).Finite := (G.neighborFinset i).finite_toSet.subset
    fun j hj ↦ (G.mem_neighborFinset i j).mpr hj
  rw [weightedLaplacian_eq_sum_of_finite hfin]
  exact Finset.sum_congr (by ext j; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl

/-- Finite-sum formula for `weightedLaplacian` over any finset `S` containing all neighbors of
`i`. -/
theorem weightedLaplacian_eq_sum_finset {G : SimpleGraph V} {i : V} [DecidablePred (G.Adj i)]
    {S : Finset V} (hS : ∀ j : V, G.Adj i j → j ∈ S) (μ : V → V → ℝ) (u : V → ℝ) :
    weightedLaplacian G μ u i = ∑ j ∈ S with G.Adj i j, μ i j * (u j - u i) := by
  have hfin : (G.neighborSet i).Finite := S.finite_toSet.subset hS
  rw [weightedLaplacian_eq_sum_of_finite hfin]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨hS j h, h⟩, fun h ↦ h.2⟩

/-- Bridge between `weightedLaplacian` and `ProbabilityTheory.discreteLaplacian` for a nonnegative
conductance kernel `c : V → V → ℝ≥0` supported on edges incident to `i` in `G`. -/
theorem weightedLaplacian_eq_discreteLaplacian {G : SimpleGraph V} {μ : V → V → ℝ}
    {c : V → V → ℝ≥0} {i : V} (hpos : ∀ j : V, G.Adj i j → μ i j = (c i j : ℝ))
    (hzero : ∀ j : V, ¬ G.Adj i j → c i j = 0) (u : V → ℝ) :
    weightedLaplacian G μ u i = ProbabilityTheory.discreteLaplacian c u i := by
  classical
  rw [weightedLaplacian_apply, ProbabilityTheory.discreteLaplacian_def]
  rw [finsum_congr fun j : {j : V // G.Adj i j} ↦ by rw [hpos j.1 j.2]]
  let f : V → ℝ := fun j ↦ (c i j : ℝ) * (u j - u i)
  change (∑ᶠ j : {j : V // G.Adj i j}, f j.1) = ∑ᶠ j : V, f j
  by_cases hfin : (Function.support f).Finite
  · have hfin' : (Function.support fun j : {j : V // G.Adj i j} ↦ f j.1).Finite :=
      hfin.preimage Subtype.val_injective.injOn
    rw [finsum_eq_sum _ hfin, finsum_eq_sum _ hfin']
    refine Finset.sum_nbij (fun j : {j : V // G.Adj i j} ↦ j.1)
      (fun j hj ↦ hfin.mem_toFinset.mpr (hfin'.mem_toFinset.mp hj))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_) fun _ _ ↦ rfl
    have hne : f j ≠ 0 := hfin.mem_toFinset.mp hj
    have hadj : G.Adj i j := by_contra fun hna ↦ hne (by simp [f, hzero j hna])
    exact ⟨⟨j, hadj⟩, hfin'.mem_toFinset.mpr hne, rfl⟩
  · have hinf' : (Function.support fun j : {j : V // G.Adj i j} ↦ f j.1).Infinite := fun hfin' ↦
      hfin <| (hfin'.image Subtype.val).subset fun j hj ↦
        ⟨⟨j, by_contra fun hna ↦ hj (by simp [f, hzero j hna])⟩, hj, rfl⟩
    rw [finsum_of_infinite_support hinf', finsum_of_infinite_support hfin]

/-- The weighted discrete Laplacian of a constant function vanishes at every vertex. -/
theorem weightedLaplacian_const (G : SimpleGraph V) (μ : V → V → ℝ) (c : ℝ) (i : V) :
    weightedLaplacian G μ (fun _ ↦ c) i = 0 := by simp [weightedLaplacian_apply]

/-- Adding a constant to `u` leaves `weightedLaplacian G μ u i` unchanged. -/
theorem weightedLaplacian_add_const (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) (c : ℝ)
    (i : V) : weightedLaplacian G μ (fun j ↦ u j + c) i = weightedLaplacian G μ u i := by
  simp [weightedLaplacian_apply]

/-- Scalar homogeneity of `weightedLaplacian` in `u`. -/
theorem weightedLaplacian_smul (G : SimpleGraph V) (μ : V → V → ℝ) (r : ℝ) (u : V → ℝ) (i : V) :
    weightedLaplacian G μ (r • u) i = r * weightedLaplacian G μ u i := by
  rw [weightedLaplacian_apply, weightedLaplacian_apply, ← smul_eq_mul, smul_finsum]
  exact finsum_congr fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation linearity of `weightedLaplacian` in `u`. -/
theorem weightedLaplacian_neg (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) (i : V) :
    weightedLaplacian G μ (-u) i = -weightedLaplacian G μ u i := by
  rw [show (-u : V → ℝ) = (-1 : ℝ) • u from funext fun _ ↦ by simp, weightedLaplacian_smul]; ring

/-- Additivity of `weightedLaplacian` in `u` at a vertex `i` with finite neighborhood. -/
theorem weightedLaplacian_add {G : SimpleGraph V} {i : V} (hfin : (G.neighborSet i).Finite)
    (μ : V → V → ℝ) (u v : V → ℝ) :
    weightedLaplacian G μ (u + v) i = weightedLaplacian G μ u i + weightedLaplacian G μ v i := by
  rw [weightedLaplacian_eq_sum_of_finite hfin, weightedLaplacian_eq_sum_of_finite hfin,
    weightedLaplacian_eq_sum_of_finite hfin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- Subtraction linearity of `weightedLaplacian` in `u` at a vertex `i` with finite neighborhood. -/
theorem weightedLaplacian_sub {G : SimpleGraph V} {i : V} (hfin : (G.neighborSet i).Finite)
    (μ : V → V → ℝ) (u v : V → ℝ) :
    weightedLaplacian G μ (u - v) i = weightedLaplacian G μ u i - weightedLaplacian G μ v i := by
  rw [sub_eq_add_neg, weightedLaplacian_add hfin, weightedLaplacian_neg, sub_eq_add_neg]

/-- Local congruence for `weightedLaplacian`: at vertex `i`, it depends only on `u i` and on
`μ i j` and `u j` along neighbors `j` of `i`. -/
theorem weightedLaplacian_congr {G : SimpleGraph V} {μ₁ μ₂ : V → V → ℝ} {u₁ u₂ : V → ℝ} {i : V}
    (hi : u₁ i = u₂ i) (hμ : ∀ j : V, G.Adj i j → μ₁ i j = μ₂ i j)
    (hu : ∀ j : V, G.Adj i j → u₁ j = u₂ j) :
    weightedLaplacian G μ₁ u₁ i = weightedLaplacian G μ₂ u₂ i := by
  rw [weightedLaplacian_apply, weightedLaplacian_apply]
  exact finsum_congr fun j ↦ by rw [hμ j.1 j.2, hu j.1 j.2, hi]

/-- A function `u : V → ℝ` is discrete harmonic at vertex `i : V` for the weighted graph `(G, μ)`
if `weightedLaplacian G μ u i = 0`. -/
def IsWeightedHarmonicAt (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) (i : V) : Prop :=
  weightedLaplacian G μ u i = 0

/-- Definitional expansion of `IsWeightedHarmonicAt`. -/
theorem isWeightedHarmonicAt_def (G : SimpleGraph V) (μ : V → V → ℝ) (u : V → ℝ) (i : V) :
    IsWeightedHarmonicAt G μ u i ↔ weightedLaplacian G μ u i = 0 := Iff.rfl

/-- Characterization of `IsWeightedHarmonicAt G μ u i` as `weightedLaplacian G μ u i = 0`. -/
@[simp, grind =]
theorem isWeightedHarmonicAt_iff {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ} {i : V} :
    IsWeightedHarmonicAt G μ u i ↔ weightedLaplacian G μ u i = 0 := Iff.rfl

/-- Every constant function is discrete harmonic at every vertex. -/
theorem isWeightedHarmonicAt_const (G : SimpleGraph V) (μ : V → V → ℝ) (c : ℝ) (i : V) :
    IsWeightedHarmonicAt G μ (fun _ ↦ c) i := weightedLaplacian_const G μ c i

/-- Adding a constant preserves discrete harmonicity at a vertex. -/
theorem IsWeightedHarmonicAt.add_const {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ} {i : V}
    (hu : IsWeightedHarmonicAt G μ u i) (c : ℝ) : IsWeightedHarmonicAt G μ (fun j ↦ u j + c) i := by
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_add_const]; exact hu

/-- Scalar multiplication preserves discrete harmonicity at a vertex. -/
theorem IsWeightedHarmonicAt.smul {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ} {i : V}
    (hu : IsWeightedHarmonicAt G μ u i) (r : ℝ) : IsWeightedHarmonicAt G μ (r • u) i := by
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_smul, hu, mul_zero]

/-- Negation preserves discrete harmonicity at a vertex. -/
theorem IsWeightedHarmonicAt.neg {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ} {i : V}
    (hu : IsWeightedHarmonicAt G μ u i) : IsWeightedHarmonicAt G μ (-u) i := by
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_neg, hu, neg_zero]

/-- Sums of functions discrete harmonic at a vertex `i` with finite neighborhood are harmonic at
`i`. -/
theorem IsWeightedHarmonicAt.add {G : SimpleGraph V} {μ : V → V → ℝ} {u v : V → ℝ} {i : V}
    (hfin : (G.neighborSet i).Finite) (hu : IsWeightedHarmonicAt G μ u i)
    (hv : IsWeightedHarmonicAt G μ v i) : IsWeightedHarmonicAt G μ (u + v) i := by
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_add hfin, hu, hv, add_zero]

/-- Differences of functions discrete harmonic at a vertex `i` with finite neighborhood are
harmonic at `i`. -/
theorem IsWeightedHarmonicAt.sub {G : SimpleGraph V} {μ : V → V → ℝ} {u v : V → ℝ} {i : V}
    (hfin : (G.neighborSet i).Finite) (hu : IsWeightedHarmonicAt G μ u i)
    (hv : IsWeightedHarmonicAt G μ v i) : IsWeightedHarmonicAt G μ (u - v) i := by
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_sub hfin, hu, hv, sub_zero]

/-- Equivalence between global `ProbabilityTheory.IsDiscreteHarmonic` and pointwise
`IsWeightedHarmonicAt` when `μ` agrees with a conductance kernel `c : V → V → ℝ≥0` supported on
`G`. -/
theorem isDiscreteHarmonic_iff_forall_isWeightedHarmonicAt {G : SimpleGraph V} {μ : V → V → ℝ}
    {c : V → V → ℝ≥0} (hpos : ∀ i j : V, G.Adj i j → μ i j = (c i j : ℝ))
    (hzero : ∀ i j : V, ¬ G.Adj i j → c i j = 0) (u : V → ℝ) :
    ProbabilityTheory.IsDiscreteHarmonic c u ↔ ∀ i : V, IsWeightedHarmonicAt G μ u i := by
  rw [ProbabilityTheory.isDiscreteHarmonic_iff]
  exact forall_congr' fun i ↦ by
    rw [isWeightedHarmonicAt_iff, weightedLaplacian_eq_discreteLaplacian (hpos i) (hzero i)]

/-- Neighbor-average characterization of discrete harmonicity: at a vertex `i` with finite nonempty
neighborhood and strictly positive incident weights, `u` is discrete harmonic at `i` if and only if
`u i` equals the `μ`-weighted average of `u` over the neighbors of `i`. -/
theorem isWeightedHarmonicAt_iff_eq_average {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ}
    {i : V} (hfin : (G.neighborSet i).Finite) (hne : (G.neighborSet i).Nonempty)
    (hμ : ∀ j : V, G.Adj i j → 0 < μ i j) :
    IsWeightedHarmonicAt G μ u i ↔
      u i = ∑ᶠ j : {j : V // G.Adj i j},
        (μ i j.1 / ∑ᶠ k : {k : V // G.Adj i k}, μ i k.1) * u j.1 := by
  have hW_eq : (∑ᶠ k : {k : V // G.Adj i k}, μ i k.1) = ∑ k ∈ hfin.toFinset, μ i k :=
    finsum_neighborSet_eq_sum_toFinset hfin (fun k ↦ μ i k)
  have hW_pos : 0 < ∑ k ∈ hfin.toFinset, μ i k := by
    obtain ⟨j₀, hj₀⟩ := hne
    exact Finset.sum_pos' (fun k hk ↦ (hμ k (hfin.mem_toFinset.mp hk)).le)
      ⟨j₀, hfin.mem_toFinset.mpr hj₀, hμ j₀ hj₀⟩
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_eq_sum_of_finite hfin, hW_eq,
    finsum_neighborSet_eq_sum_toFinset hfin (fun j ↦ (μ i j / ∑ k ∈ hfin.toFinset, μ i k) * u j)]
  have hsplit : (∑ j ∈ hfin.toFinset, μ i j * (u j - u i)) =
      (∑ j ∈ hfin.toFinset, μ i j * u j) - (∑ k ∈ hfin.toFinset, μ i k) * u i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiv : (∑ j ∈ hfin.toFinset, (μ i j / ∑ k ∈ hfin.toFinset, μ i k) * u j) =
      (∑ j ∈ hfin.toFinset, μ i j * u j) / ∑ k ∈ hfin.toFinset, μ i k := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hdiv, sub_eq_zero, eq_div_iff hW_pos.ne']
  constructor <;> intro h <;> linarith

/-- Neighbor-average characterization of discrete harmonicity over `G.neighborFinset i` on a
locally finite graph with positive incident weights. -/
theorem isWeightedHarmonicAt_iff_eq_average_neighborFinset (G : SimpleGraph V) [G.LocallyFinite]
    {μ : V → V → ℝ} {u : V → ℝ} {i : V} (hne : (G.neighborFinset i).Nonempty)
    (hμ : ∀ j : V, G.Adj i j → 0 < μ i j) :
    IsWeightedHarmonicAt G μ u i ↔
      u i = ∑ j ∈ G.neighborFinset i, (μ i j / ∑ k ∈ G.neighborFinset i, μ i k) * u j := by
  have hfin : (G.neighborSet i).Finite := (G.neighborFinset i).finite_toSet.subset
    fun j hj ↦ (G.mem_neighborFinset i j).mpr hj
  have hset_eq : hfin.toFinset = G.neighborFinset i := by ext j; simp [G.mem_neighborFinset]
  obtain ⟨j₀, hj₀⟩ := hne
  rw [isWeightedHarmonicAt_iff_eq_average hfin ⟨j₀, (G.mem_neighborFinset i j₀).mp hj₀⟩ hμ,
    finsum_neighborSet_eq_sum_toFinset hfin (fun k ↦ μ i k),
    finsum_neighborSet_eq_sum_toFinset hfin (fun j ↦ (μ i j / ∑ k ∈ hfin.toFinset, μ i k) * u j),
    hset_eq]

/-- Local strong maximum principle at a single vertex: if `u` is discrete harmonic at `i` with
finite neighborhood and strictly positive incident weights, and `u j ≤ u i` for every neighbor `j`
of `i`, then `u j = u i` for every neighbor `j` of `i`. -/
theorem IsWeightedHarmonicAt.eq_of_neighbors_le {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ}
    {i : V} (hfin : (G.neighborSet i).Finite) (hμ : ∀ j : V, G.Adj i j → 0 < μ i j)
    (hharm : IsWeightedHarmonicAt G μ u i) (hle : ∀ j : V, G.Adj i j → u j ≤ u i) :
    ∀ j : V, G.Adj i j → u j = u i := by
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_eq_sum_of_finite hfin] at hharm
  have hnonneg : ∀ j ∈ hfin.toFinset, 0 ≤ μ i j * (u i - u j) := fun j hj ↦
    mul_nonneg (hμ j (hfin.mem_toFinset.mp hj)).le
      (sub_nonneg.mpr (hle j (hfin.mem_toFinset.mp hj)))
  have hsum0 : ∑ j ∈ hfin.toFinset, μ i j * (u i - u j) = 0 := by
    have : (∑ j ∈ hfin.toFinset, μ i j * (u i - u j)) =
        -(∑ j ∈ hfin.toFinset, μ i j * (u j - u i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, hharm, neg_zero]
  intro j hij
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j
    (hfin.mem_toFinset.mpr hij)) with h0 | h0
  · exact absurd h0 (hμ j hij).ne'
  · linarith

/-- Local strong minimum principle at a single vertex: if `u` is discrete harmonic at `i` with
finite neighborhood and strictly positive incident weights, and `u i ≤ u j` for every neighbor `j`
of `i`, then `u j = u i` for every neighbor `j` of `i`. -/
theorem IsWeightedHarmonicAt.eq_of_le_neighbors {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ}
    {i : V} (hfin : (G.neighborSet i).Finite) (hμ : ∀ j : V, G.Adj i j → 0 < μ i j)
    (hharm : IsWeightedHarmonicAt G μ u i) (hle : ∀ j : V, G.Adj i j → u i ≤ u j) :
    ∀ j : V, G.Adj i j → u j = u i := fun j hij ↦ by
  have hneg := hharm.neg.eq_of_neighbors_le hfin hμ (fun k hik ↦ by
    simp only [Pi.neg_apply, neg_le_neg_iff]; exact hle k hik) j hij
  simpa only [Pi.neg_apply, neg_inj] using hneg

/-- Positive witness on `⊤ : SimpleGraph (Fin 2)`: the constant function `1` is discrete harmonic
at vertex `0` with unit edge weights. -/
theorem isWeightedHarmonicAt_top_fin2_const :
    IsWeightedHarmonicAt (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) (fun _ ↦ 1) 0 :=
  isWeightedHarmonicAt_const _ _ 1 0

/-- Non-constant positive witness on the $3$-vertex path graph `0 - 1 - 2` (`Fin 3`): the linear
profile `![0, 1, 2]` is discrete harmonic at the interior vertex `1` under unit edge weights. -/
theorem isWeightedHarmonicAt_path_fin3_linear :
    IsWeightedHarmonicAt
      (SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
      (fun _ _ ↦ 1) ![0, 1, 2] 1 := by
  classical
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  change IsWeightedHarmonicAt G (fun _ _ ↦ 1) ![0, 1, 2] 1
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_eq_sum_neighborFinset]
  have hnb : G.neighborFinset 1 = {0, 2} := by
    ext j; fin_cases j <;> simp [G, SimpleGraph.mem_neighborFinset]
  rw [hnb]; norm_num

/-- Negative witness on `⊤ : SimpleGraph (Fin 2)`: the non-constant vector `![0, 1]` is not
discrete harmonic at vertex `0` under unit edge weights. -/
theorem not_isWeightedHarmonicAt_top_fin2_indicator :
    ¬ IsWeightedHarmonicAt (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) ![0, 1] 0 := by
  classical
  rw [isWeightedHarmonicAt_iff, weightedLaplacian_eq_sum_neighborFinset]
  have hnb : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by ext j; fin_cases j <;> simp
  rw [hnb, Finset.sum_singleton]; norm_num

end WeightedLaplacian

/-! ### 2. Finite-Subset Maximum and Minimum Principles for Discrete Harmonic Functions -/

section MaximumPrinciple
variable {V : Type*}

private lemma exists_notMem_reachable_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {V₀ : Finset V} (hproper : ((V₀ : Set V)ᶜ).Nonempty) :
    ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j :=
  let ⟨j₀, hj₀⟩ := hproper; fun i _ ↦ ⟨j₀, hj₀, hconn i j₀⟩

private lemma walk_exists_outer_boundary_eq {G : SimpleGraph V} {V₀ : Finset V} {u : V → ℝ}
    {M : ℝ} (hprop : ∀ v ∈ V₀, ∀ w : V, G.Adj v w → u v = M → u w = M)
    {x y : V} (p : G.Walk x y) (hx : x ∈ V₀) (hy : y ∉ V₀) (hu : u x = M) :
    ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, G.Adj k j) ∧ u j = M := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b _ hab _ ih =>
    have hub : u b = M := hprop a hx b hab hu
    by_cases hb : b ∈ V₀
    · exact ih hb hy hub
    · exact ⟨b, hb, ⟨a, hx, hab⟩, hub⟩

/-- Boundary maximum principle for discrete harmonic functions: on a finite subset `V₀` whose
vertices have finite neighborhoods, positive incident weights, and can reach `V₀ᶜ`, every interior
value `u i` (`i ∈ V₀`) is bounded above by `u j` at some outer boundary vertex `j ∉ V₀` adjacent
to `V₀`. -/
theorem discreteLaplacian_max_principle_boundary {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ}
    {V₀ : Finset V} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i ∈ V₀, ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, G.Adj k j) ∧ u i ≤ u j := by
  classical
  intro i₀ hi₀
  let B : Finset V := (V₀.attach.biUnion fun i ↦ (hfin i.1 i.2).toFinset) \ V₀
  let S : Finset V := V₀ ∪ B
  obtain ⟨x, hxS, hx_max⟩ := Finset.exists_max_image S u ⟨i₀, Finset.mem_union_left B hi₀⟩
  have hnb_mem : ∀ v ∈ V₀, ∀ w : V, G.Adj v w → w ∈ S := fun v hv w hvw ↦ by
    by_cases hw : w ∈ V₀
    · exact Finset.mem_union_left B hw
    · exact Finset.mem_union_right V₀ <| Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨⟨v, hv⟩, Finset.mem_attach V₀ ⟨v, hv⟩, (hfin v hv).mem_toFinset.mpr hvw⟩, hw⟩
  have hi₀_le : u i₀ ≤ u x := hx_max i₀ (Finset.mem_union_left B hi₀)
  by_cases hxV₀ : x ∈ V₀
  · obtain ⟨y, hy, ⟨p⟩⟩ := hreach x hxV₀
    have hprop : ∀ v ∈ V₀, ∀ w : V, G.Adj v w → u v = u x → u w = u x :=
      fun v hv w hvw huv ↦
        ((hharm v hv).eq_of_neighbors_le (hfin v hv) (hμ v hv)
          (fun z hvz ↦ huv.symm ▸ hx_max z (hnb_mem v hv z hvz)) w hvw).trans huv
    obtain ⟨j, hj, hadj, huj⟩ := walk_exists_outer_boundary_eq hprop p hxV₀ hy rfl
    exact ⟨j, hj, hadj, huj ▸ hi₀_le⟩
  · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp
      (Finset.mem_sdiff.mp ((Finset.mem_union.mp hxS).resolve_left hxV₀)).1
    exact ⟨x, hxV₀, ⟨k.1, k.2, (hfin k.1 k.2).mem_toFinset.mp hxk⟩, hi₀_le⟩

/-- Boundary minimum principle for discrete harmonic functions: on a finite subset `V₀` whose
vertices have finite neighborhoods, positive incident weights, and can reach `V₀ᶜ`, every interior
value `u i` (`i ∈ V₀`) is bounded below by `u j` at some outer boundary vertex `j ∉ V₀` adjacent
to `V₀`. -/
theorem discreteLaplacian_min_principle_boundary {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ}
    {V₀ : Finset V} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i ∈ V₀, ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, G.Adj k j) ∧ u j ≤ u i := fun i hi ↦ by
  obtain ⟨j, hj, hadj, hle⟩ := discreteLaplacian_max_principle_boundary hfin hμ hreach
    (fun k hk ↦ (hharm k hk).neg) i hi
  exact ⟨j, hj, hadj, by simpa only [Pi.neg_apply, neg_le_neg_iff] using hle⟩

/-- Global maximum and minimum principle for discrete harmonic functions on `V₀`: every vertex
value `u i` (`i : V`) is bracketed between values attained outside `V₀`. -/
theorem discreteLaplacian_max_principle {G : SimpleGraph V} {μ : V → V → ℝ} {u : V → ℝ}
    {V₀ : Finset V} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i : V, (∃ j ∉ V₀, u i ≤ u j) ∧ (∃ j ∉ V₀, u j ≤ u i) := fun i ↦ by
  by_cases hi : i ∈ V₀
  · obtain ⟨j₁, hj₁, _, hle₁⟩ := discreteLaplacian_max_principle_boundary hfin hμ hreach hharm i hi
    obtain ⟨j₂, hj₂, _, hle₂⟩ := discreteLaplacian_min_principle_boundary hfin hμ hreach hharm i hi
    exact ⟨⟨j₁, hj₁, hle₁⟩, ⟨j₂, hj₂, hle₂⟩⟩
  · exact ⟨⟨i, hi, le_rfl⟩, ⟨i, hi, le_rfl⟩⟩

/-- Maximum and minimum principle for discrete harmonic functions on a connected locally finite
weighted graph with positive edge weights and a finite proper subset `V₀`. -/
theorem discreteLaplacian_max_principle_of_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {μ : V → V → ℝ} {u : V → ℝ} {V₀ : Finset V}
    (hproper : ((V₀ : Set V)ᶜ).Nonempty) (hμ : ∀ i j : V, G.Adj i j → 0 < μ i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i : V, (∃ j ∉ V₀, u i ≤ u j) ∧ (∃ j ∉ V₀, u j ≤ u i) :=
  discreteLaplacian_max_principle
    (fun i _ ↦ (G.neighborFinset i).finite_toSet.subset fun j hj ↦
      (G.mem_neighborFinset i j).mpr hj)
    (fun i _ j hij ↦ hμ i j hij) (exists_notMem_reachable_of_connected hconn hproper) hharm

/-- Finite-domain maximum and minimum principle: if all neighbors of `V₀` lie in `V_n` and every
vertex in `V₀` reaches `V₀ᶜ`, then every value on `V_n` is bracketed by values on `V_n \ V₀`. -/
theorem discreteLaplacian_max_principle_finset {G : SimpleGraph V} [DecidableEq V]
    {μ : V → V → ℝ} {u : V → ℝ} {V₀ V_n : Finset V}
    (hnb : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → j ∈ V_n)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i ∈ V_n, (∃ j ∈ V_n \ V₀, u i ≤ u j) ∧ (∃ j ∈ V_n \ V₀, u j ≤ u i) := by
  have hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite := fun i hi ↦ V_n.finite_toSet.subset (hnb i hi)
  intro i hi
  by_cases hi₀ : i ∈ V₀
  · obtain ⟨j₁, hj₁, ⟨k₁, hk₁, hadj₁⟩, hle₁⟩ :=
      discreteLaplacian_max_principle_boundary hfin hμ hreach hharm i hi₀
    obtain ⟨j₂, hj₂, ⟨k₂, hk₂, hadj₂⟩, hle₂⟩ :=
      discreteLaplacian_min_principle_boundary hfin hμ hreach hharm i hi₀
    exact ⟨⟨j₁, Finset.mem_sdiff.mpr ⟨hnb k₁ hk₁ j₁ hadj₁, hj₁⟩, hle₁⟩,
      ⟨j₂, Finset.mem_sdiff.mpr ⟨hnb k₂ hk₂ j₂ hadj₂, hj₂⟩, hle₂⟩⟩
  · exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨hi, hi₀⟩, le_rfl⟩,
      ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi₀⟩, le_rfl⟩⟩

/-- Pointwise absolute-value maximum principle on a finite domain `V_n`: every `|u i|` (`i ∈ V_n`)
is bounded above by `|u j|` for some boundary vertex `j ∈ V_n \ V₀`. -/
theorem discreteLaplacian_abs_le_boundary_finset {G : SimpleGraph V} [DecidableEq V]
    {μ : V → V → ℝ} {u : V → ℝ} {V₀ V_n : Finset V}
    (hnb : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → j ∈ V_n)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i ∈ V_n, ∃ j ∈ V_n \ V₀, |u i| ≤ |u j| := fun i hi ↦ by
  obtain ⟨⟨j₁, hj₁, hle₁⟩, ⟨j₂, hj₂, hle₂⟩⟩ :=
    discreteLaplacian_max_principle_finset hnb hμ hreach hharm i hi
  rcases le_total 0 (u i) with hpos | hneg
  · exact ⟨j₁, hj₁, by rw [abs_of_nonneg hpos]; exact hle₁.trans (le_abs_self _)⟩
  · exact ⟨j₂, hj₂, by rw [abs_of_nonpos hneg]; exact (neg_le_neg hle₂).trans (neg_le_abs _)⟩

/-- Supremum-norm maximum principle on a finite domain `V_n`: for every `i ∈ V_n`,
`|u i| ≤ (V_n \ V₀).sup' hbdy (fun j ↦ |u j|)`. -/
theorem discreteLaplacian_abs_le_sup'_boundary_finset {G : SimpleGraph V} [DecidableEq V]
    {μ : V → V → ℝ} {u : V → ℝ} {V₀ V_n : Finset V} (hbdy : (V_n \ V₀).Nonempty)
    (hnb : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → j ∈ V_n)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) :
    ∀ i ∈ V_n, |u i| ≤ (V_n \ V₀).sup' hbdy (fun j ↦ |u j|) := fun i hi ↦
  let ⟨_, hj, hle⟩ := discreteLaplacian_abs_le_boundary_finset hnb hμ hreach hharm i hi
  hle.trans (Finset.le_sup' (fun k ↦ |u k|) hj)

/-- Uniqueness for the discrete Dirichlet problem: two functions discrete harmonic on `V₀` that
agree outside `V₀` are everywhere equal. -/
theorem eq_of_isWeightedHarmonicAt_of_eq_outside {G : SimpleGraph V} {μ : V → V → ℝ}
    {u₁ u₂ : V → ℝ} {V₀ : Finset V} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (h₁ : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u₁ i)
    (h₂ : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u₂ i) (hbdy : ∀ j ∉ V₀, u₁ j = u₂ j) : u₁ = u₂ := by
  funext i
  obtain ⟨⟨j₁, hj₁, hle₁⟩, ⟨j₂, hj₂, hle₂⟩⟩ := discreteLaplacian_max_principle hfin hμ hreach
    (fun k hk ↦ (h₁ k hk).sub (hfin k hk) (h₂ k hk)) i
  simp only [Pi.sub_apply, hbdy j₁ hj₁, hbdy j₂ hj₂, sub_self] at hle₁ hle₂
  linarith

end MaximumPrinciple

/-! ### 3. Discrete Dirichlet Linear System, Well-Posedness, and $C^\infty$ Smoothness -/

section DirichletProblem
variable {V : Type*}

/-- The interior Dirichlet Laplacian matrix `L(μ)` on `V₀ × V₀`:
`L(μ)_{i, i} = ∑_{j : G.Adj i j} μ i j`, `L(μ)_{i, k} = -μ i k` for `G.Adj i k`, and `0`
otherwise. -/
noncomputable def dirichletMatrix (G : SimpleGraph V) (V₀ : Finset V) (μ : V → V → ℝ) :
    Matrix V₀ V₀ ℝ := by
  classical
  exact Matrix.of fun i k ↦
    if i = k then ∑ᶠ j : {j : V // G.Adj i.1 j}, μ i.1 j.1
    else if G.Adj i.1 k.1 then -μ i.1 k.1 else 0

/-- Explicit matrix formula for `dirichletMatrix G V₀ μ` given decidable vertex equality and edge
adjacency. -/
theorem dirichletMatrix_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (V₀ : Finset V) (μ : V → V → ℝ) :
    dirichletMatrix G V₀ μ = Matrix.of fun i k ↦
      if i = k then ∑ᶠ j : {j : V // G.Adj i.1 j}, μ i.1 j.1
      else if G.Adj i.1 k.1 then -μ i.1 k.1 else 0 := by
  ext i k; dsimp [dirichletMatrix]; split_ifs <;> rfl

/-- Diagonal entry of `dirichletMatrix G V₀ μ` at `i : V₀`. -/
@[simp, grind =]
theorem dirichletMatrix_apply_diag (G : SimpleGraph V) (V₀ : Finset V) (μ : V → V → ℝ) (i : V₀) :
    dirichletMatrix G V₀ μ i i = ∑ᶠ j : {j : V // G.Adj i.1 j}, μ i.1 j.1 := by
  classical
  rw [dirichletMatrix_def]; simp

/-- Off-diagonal entry of `dirichletMatrix` along an edge `G.Adj i.1 k.1`. -/
theorem dirichletMatrix_apply_of_adj {G : SimpleGraph V} {V₀ : Finset V} (μ : V → V → ℝ)
    {i k : V₀} (hadj : G.Adj i.1 k.1) : dirichletMatrix G V₀ μ i k = -μ i.1 k.1 := by
  classical
  have hne : i ≠ k := fun h ↦ G.loopless.irrefl i.1 (h ▸ hadj)
  rw [dirichletMatrix_def]; simp [hne, hadj]

/-- Off-diagonal entry of `dirichletMatrix` between distinct non-adjacent vertices in `V₀`. -/
theorem dirichletMatrix_apply_of_ne_of_not_adj {G : SimpleGraph V} {V₀ : Finset V}
    (μ : V → V → ℝ) {i k : V₀} (hne : i ≠ k) (hnadj : ¬ G.Adj i.1 k.1) :
    dirichletMatrix G V₀ μ i k = 0 := by
  classical
  rw [dirichletMatrix_def]; simp [hne, hnadj]

/-- The right-hand side vector of the interior Dirichlet linear system, collecting weighted
contributions from neighbors of `i ∈ V₀` lying outside `V₀`. -/
noncomputable def dirichletRHS (G : SimpleGraph V) (V₀ : Finset V) (μ : V → V → ℝ)
    (f : V → ℝ) (i : V₀) : ℝ :=
  ∑ᶠ j : {j : V // G.Adj i.1 j ∧ j ∉ V₀}, μ i.1 j.1 * f j.1

/-- Function-level definitional expansion of `dirichletRHS`. -/
theorem dirichletRHS_def (G : SimpleGraph V) (V₀ : Finset V) (μ : V → V → ℝ) (f : V → ℝ) :
    dirichletRHS G V₀ μ f =
      fun i ↦ ∑ᶠ j : {j : V // G.Adj i.1 j ∧ j ∉ V₀}, μ i.1 j.1 * f j.1 := rfl

/-- Pointwise evaluation of `dirichletRHS G V₀ μ f` at `i : V₀`. -/
@[simp, grind =]
theorem dirichletRHS_apply (G : SimpleGraph V) (V₀ : Finset V) (μ : V → V → ℝ) (f : V → ℝ)
    (i : V₀) :
    dirichletRHS G V₀ μ f i = ∑ᶠ j : {j : V // G.Adj i.1 j ∧ j ∉ V₀}, μ i.1 j.1 * f j.1 := rfl

/-- Algebraic identity relating the interior matrix residual `L(μ) u|_{V₀} - rhs(μ, f)` at `i : V₀`
to `-weightedLaplacian G μ u i.1` whenever `u` agrees with `f` outside `V₀`. -/
theorem dirichletMatrix_mulVec_sub_dirichletRHS {G : SimpleGraph V} {V₀ : Finset V}
    (μ : V → V → ℝ) {f u : V → ℝ} {i : V₀}
    (hfin : (G.neighborSet i.1).Finite) (hbdy : ∀ j ∉ V₀, u j = f j) :
    (dirichletMatrix G V₀ μ).mulVec (fun k : V₀ ↦ u k.1) i - dirichletRHS G V₀ μ f i =
      -weightedLaplacian G μ u i.1 := by
  classical
  let N : Finset V := hfin.toFinset
  have hL_mul : (dirichletMatrix G V₀ μ).mulVec (fun k : V₀ ↦ u k.1) i =
      (∑ j ∈ N, μ i.1 j) * u i.1 - ∑ j ∈ N with j ∈ V₀, μ i.1 j * u j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      dirichletMatrix_apply_diag, finsum_neighborSet_eq_sum_toFinset hfin (fun j ↦ μ i.1 j),
      sub_eq_add_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    have h1 : (∑ k ∈ Finset.univ.erase i, dirichletMatrix G V₀ μ i k * u k.1) =
        ∑ k ∈ (Finset.univ.erase i).filter (fun k : V₀ ↦ G.Adj i.1 k.1),
          -(μ i.1 k.1 * u k.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
        (fun k : V₀ ↦ G.Adj i.1 k.1)]
      have h0 : (∑ k ∈ (Finset.univ.erase i).filter (fun k : V₀ ↦ ¬ G.Adj i.1 k.1),
          dirichletMatrix G V₀ μ i k * u k.1) = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [dirichletMatrix_apply_of_ne_of_not_adj μ
          (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1.symm (Finset.mem_filter.mp hk).2,
          zero_mul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [dirichletMatrix_apply_of_adj μ (Finset.mem_filter.mp hk).2, neg_mul]
    rw [h1]
    refine Finset.sum_nbij (fun k : V₀ ↦ k.1)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Finset.mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_) fun _ _ ↦ rfl
    have hadj : G.Adj i.1 j := hfin.mem_toFinset.mp (Finset.mem_filter.mp hj).1
    have hjV₀ := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j, hjV₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ G.loopless.irrefl i.1 (h ▸ hadj), Finset.mem_univ _⟩, hadj⟩, rfl⟩
  have hfin_out : {j : V | G.Adj i.1 j ∧ j ∉ V₀}.Finite := hfin.subset fun _ h ↦ h.1
  have hRHS : dirichletRHS G V₀ μ f i = ∑ j ∈ N with j ∉ V₀, μ i.1 j * u j := by
    rw [dirichletRHS_apply, finsum_subtype_eq_sum_toFinset hfin_out (fun j ↦ μ i.1 j * f j),
      show hfin_out.toFinset = N.filter (fun j ↦ j ∉ V₀) by
        ext j; simp [N, SimpleGraph.mem_neighborSet]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hbdy j (Finset.mem_filter.mp hj).2]
  rw [hL_mul, hRHS, weightedLaplacian_eq_sum_of_finite hfin]
  have hpart := Finset.sum_filter_add_sum_filter_not N (fun j ↦ j ∈ V₀) (fun j ↦ μ i.1 j * u j)
  have hlap : (∑ j ∈ N, μ i.1 j * (u j - u i.1)) =
      (∑ j ∈ N, μ i.1 j * u j) - (∑ j ∈ N, μ i.1 j) * u i.1 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Nonsingularity of `dirichletMatrix`: under finite neighborhoods, positive weights, and
reachability to `V₀ᶜ`, `dirichletMatrix G V₀ μ` is a unit in `Matrix V₀ V₀ ℝ`. -/
theorem isUnit_dirichletMatrix {G : SimpleGraph V} [DecidableEq V] {V₀ : Finset V} {μ : V → V → ℝ}
    (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j) :
    IsUnit (dirichletMatrix G V₀ μ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hmul
  let u₁ : V → ℝ := fun x ↦ if hx : x ∈ V₀ then v₁ ⟨x, hx⟩ else 0
  let u₂ : V → ℝ := fun x ↦ if hx : x ∈ V₀ then v₂ ⟨x, hx⟩ else 0
  have hsub_harm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ (u₁ - u₂) i := fun i hi ↦ by
    have hmat := dirichletMatrix_mulVec_sub_dirichletRHS μ (f := (0 : V → ℝ)) (u := u₁ - u₂)
      (i := ⟨i, hi⟩) (hfin i hi) (fun j hj ↦ by simp [u₁, u₂, hj])
    have hrhs0 : dirichletRHS G V₀ μ 0 ⟨i, hi⟩ = 0 := by simp [dirichletRHS_apply]
    have hvec : (fun k : V₀ ↦ (u₁ - u₂) k.1) = v₁ - v₂ := funext fun k ↦ by simp [u₁, u₂, k.2]
    rw [hrhs0, sub_zero, hvec, Matrix.mulVec_sub, hmul, sub_self, Pi.zero_apply] at hmat
    rw [isWeightedHarmonicAt_iff]; linarith
  have heq : u₁ - u₂ = 0 := eq_of_isWeightedHarmonicAt_of_eq_outside hfin hμ hreach hsub_harm
    (fun i _ ↦ isWeightedHarmonicAt_const G μ 0 i) (fun j hj ↦ by simp [u₁, u₂, hj])
  funext k
  have hk := congrFun heq k.1
  simp only [Pi.sub_apply, Pi.zero_apply, u₁, u₂, k.2, ↓reduceDIte] at hk
  linarith

/-- Nonvanishing determinant of `dirichletMatrix` under finite neighborhoods, positive weights,
and reachability to `V₀ᶜ`. -/
theorem dirichletMatrix_det_ne_zero {G : SimpleGraph V} [DecidableEq V] {V₀ : Finset V}
    {μ : V → V → ℝ} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j) :
    (dirichletMatrix G V₀ μ).det ≠ 0 :=
  isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dirichletMatrix hfin hμ hreach))

/-- Explicit closed-form solution to the discrete Dirichlet problem on `(G, μ)` with interior
`V₀` and boundary data `f` outside `V₀`. -/
noncomputable def dirichletSolution (G : SimpleGraph V) (V₀ : Finset V) (μ : V → V → ℝ)
    (f : V → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ V₀ then
    ((dirichletMatrix G V₀ μ)⁻¹.mulVec (dirichletRHS G V₀ μ f)) ⟨x, hx⟩
  else f x

/-- Piecewise formula for `dirichletSolution G V₀ μ f` given `[DecidableEq V]`. -/
theorem dirichletSolution_def (G : SimpleGraph V) [DecidableEq V] (V₀ : Finset V)
    (μ : V → V → ℝ) (f : V → ℝ) :
    dirichletSolution G V₀ μ f = fun x ↦
      if hx : x ∈ V₀ then
        ((dirichletMatrix G V₀ μ)⁻¹.mulVec (dirichletRHS G V₀ μ f)) ⟨x, hx⟩
      else f x := by
  funext x; dsimp [dirichletSolution]
  split_ifs with hx
  · convert rfl
  · rfl

/-- Outside `V₀`, `dirichletSolution G V₀ μ f` agrees with the prescribed boundary function `f`. -/
@[simp, grind =]
theorem dirichletSolution_of_notMem (G : SimpleGraph V) {V₀ : Finset V} (μ : V → V → ℝ)
    (f : V → ℝ) {x : V} (hx : x ∉ V₀) : dirichletSolution G V₀ μ f x = f x := by
  classical
  rw [dirichletSolution_def]; simp only [hx, ↓reduceDIte]

/-- Inside `V₀`, `dirichletSolution G V₀ μ f` is given by `L(μ)⁻¹ *ᵥ rhs(μ, f)`. -/
theorem dirichletSolution_of_mem (G : SimpleGraph V) [DecidableEq V] {V₀ : Finset V}
    (μ : V → V → ℝ) (f : V → ℝ) {x : V} (hx : x ∈ V₀) :
    dirichletSolution G V₀ μ f x =
      ((dirichletMatrix G V₀ μ)⁻¹.mulVec (dirichletRHS G V₀ μ f)) ⟨x, hx⟩ := by
  rw [dirichletSolution_def]; simp only [hx, ↓reduceDIte]

/-- `dirichletSolution G V₀ μ f` is discrete harmonic at every vertex of `V₀`. -/
theorem isWeightedHarmonicAt_dirichletSolution {G : SimpleGraph V} {V₀ : Finset V}
    {μ : V → V → ℝ} (f : V → ℝ) (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j) :
    ∀ i ∈ V₀, IsWeightedHarmonicAt G μ (dirichletSolution G V₀ μ f) i := by
  classical
  intro i hi
  have hdet : IsUnit (dirichletMatrix G V₀ μ).det :=
    isUnit_iff_ne_zero.mpr (dirichletMatrix_det_ne_zero hfin hμ hreach)
  have hmat := dirichletMatrix_mulVec_sub_dirichletRHS μ (i := ⟨i, hi⟩) (hfin i hi)
    (fun j hj ↦ dirichletSolution_of_notMem G μ f hj)
  have hvec : (fun k : V₀ ↦ dirichletSolution G V₀ μ f k.1) =
      (dirichletMatrix G V₀ μ)⁻¹.mulVec (dirichletRHS G V₀ μ f) :=
    funext fun k ↦ dirichletSolution_of_mem G μ f k.2
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    sub_self] at hmat
  rw [isWeightedHarmonicAt_iff]; linarith

/-- Any function discrete harmonic on `V₀` and agreeing with `f` outside `V₀` equals
`dirichletSolution G V₀ μ f`. -/
theorem dirichletSolution_eq_of_isWeightedHarmonicAt {G : SimpleGraph V} {V₀ : Finset V}
    {μ : V → V → ℝ} {f u : V → ℝ} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hharm : ∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) (hbdy : ∀ j ∉ V₀, u j = f j) :
    u = dirichletSolution G V₀ μ f :=
  eq_of_isWeightedHarmonicAt_of_eq_outside hfin hμ hreach hharm
    (isWeightedHarmonicAt_dirichletSolution f hfin hμ hreach)
    (fun j hj ↦ by rw [hbdy j hj, dirichletSolution_of_notMem G μ f hj])

/-- Existence and uniqueness for the discrete Dirichlet problem on `(G, μ)` with finite interior
`V₀`. -/
theorem existsUnique_dirichletSolution {G : SimpleGraph V} {V₀ : Finset V} {μ : V → V → ℝ}
    (f : V → ℝ) (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j) :
    ∃! u : V → ℝ, (∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) ∧ (∀ j ∉ V₀, u j = f j) :=
  ⟨dirichletSolution G V₀ μ f,
    ⟨isWeightedHarmonicAt_dirichletSolution f hfin hμ hreach,
      fun _ hj ↦ dirichletSolution_of_notMem G μ f hj⟩,
    fun _ ⟨hharm, hbdy⟩ ↦ dirichletSolution_eq_of_isWeightedHarmonicAt hfin hμ hreach hharm hbdy⟩

/-- Existence and uniqueness for the discrete Dirichlet problem on a connected locally finite graph
with positive edge weights and a finite proper subset `V₀`. -/
theorem existsUnique_dirichletSolution_of_connected {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {V₀ : Finset V} (hproper : ((V₀ : Set V)ᶜ).Nonempty)
    {μ : V → V → ℝ} (hμ : ∀ i j : V, G.Adj i j → 0 < μ i j) (f : V → ℝ) :
    ∃! u : V → ℝ, (∀ i ∈ V₀, IsWeightedHarmonicAt G μ u i) ∧ (∀ j ∉ V₀, u j = f j) :=
  existsUnique_dirichletSolution f
    (fun i _ ↦ (G.neighborFinset i).finite_toSet.subset fun j hj ↦
      (G.mem_neighborFinset i j).mpr hj)
    (fun i _ j hij ↦ hμ i j hij) (exists_notMem_reachable_of_connected hconn hproper)

/-- Finite-domain existence and uniqueness for the discrete Dirichlet problem on `V_n : Finset V`
when `V₀ ⊆ V_n`, all neighbors of `V₀` lie in `V_n`, and every vertex of `V₀` reaches `V₀ᶜ`. -/
theorem existsUnique_dirichletSolution_finset {G : SimpleGraph V} {V₀ V_n : Finset V}
    {μ : V → V → ℝ} (f : V_n → ℝ) (hsub : V₀ ⊆ V_n)
    (hnb : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → j ∈ V_n)
    (hμ : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j) :
    ∃! u : V_n → ℝ,
      (∀ i ∈ V₀, IsWeightedHarmonicAt G μ (Function.extend Subtype.val u 0) i) ∧
      (∀ j : V_n, j.1 ∉ V₀ → u j = f j) := by
  have hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite := fun i hi ↦ V_n.finite_toSet.subset (hnb i hi)
  have hext (g : V_n → ℝ) (x : V) (hx : x ∈ V_n) :
      Function.extend Subtype.val g 0 x = g ⟨x, hx⟩ :=
    Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩
  let fExt : V → ℝ := Function.extend Subtype.val f 0
  let uSol : V_n → ℝ := fun x ↦ dirichletSolution G V₀ μ fExt x.1
  refine ⟨uSol, ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun u ⟨hharm, hbdy⟩ ↦ ?_⟩
  · rw [isWeightedHarmonicAt_iff,
      weightedLaplacian_congr (u₂ := dirichletSolution G V₀ μ fExt) (μ₂ := μ)
        (hext uSol i (hsub hi)) (fun _ _ ↦ rfl) (fun j hij ↦ hext uSol j (hnb i hi j hij))]
    exact isWeightedHarmonicAt_dirichletSolution fExt hfin hμ hreach i hi
  · simp only [uSol, dirichletSolution_of_notMem G μ fExt hj, fExt, hext f j.1 j.2]
  · classical
    let uExt : V → ℝ := fun x ↦ if hx : x ∈ V_n then u ⟨x, hx⟩ else fExt x
    have hu_eq : uExt = dirichletSolution G V₀ μ fExt := by
      refine dirichletSolution_eq_of_isWeightedHarmonicAt hfin hμ hreach (fun i hi ↦ ?_)
        (fun j hj ↦ ?_)
      · rw [isWeightedHarmonicAt_iff,
          weightedLaplacian_congr (u₂ := Function.extend Subtype.val u 0) (μ₂ := μ)
            (by simp only [uExt, hsub hi, ↓reduceDIte, hext u i (hsub hi)]) (fun _ _ ↦ rfl)
            (fun j hij ↦ by
              simp only [uExt, hnb i hi j hij, ↓reduceDIte, hext u j (hnb i hi j hij)])]
        exact hharm i hi
      · by_cases hjV : j ∈ V_n
        · simp only [uExt, hjV, ↓reduceDIte, fExt, hext f j hjV]; exact hbdy ⟨j, hjV⟩ hj
        · simp only [uExt, hjV, ↓reduceDIte]
    funext x
    simpa only [uExt, x.2, ↓reduceDIte, uSol] using congrFun hu_eq x.1

/-! #### Smoothness of Matrix Inversion and the Discrete Dirichlet Solver -/

private lemma contDiffAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ∞ω} {p₀ : E} {A : E → Matrix m m ℝ}
    (hA : ∀ i j : m, ContDiffAt ℝ n (fun p ↦ A p i j) p₀) :
    ContDiffAt ℝ n (fun p ↦ (A p).det) p₀ := by
  rw [show (fun p ↦ (A p).det) =
      fun p ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℝ) * ∏ i : m, A p (σ i) i from
    funext fun p ↦ Matrix.det_apply' (A p)]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hA (σ i) i)

private lemma contDiffAt_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ∞ω} {p₀ : E} {A : E → Matrix m m ℝ}
    (hA : ∀ i j : m, ContDiffAt ℝ n (fun p ↦ A p i j) p₀) (i j : m) :
    ContDiffAt ℝ n (fun p ↦ (A p).adjugate i j) p₀ := by
  rw [show (fun p ↦ (A p).adjugate i j) = fun p ↦ ((A p).updateRow j (Pi.single i 1)).det from
    funext fun p ↦ Matrix.adjugate_apply (A p) i j]
  refine contDiffAt_matrix_det fun r c ↦ ?_
  by_cases hrc : r = j
  · subst hrc
    simpa only [Matrix.updateRow_self] using
      (contDiffAt_const : ContDiffAt ℝ n (fun _ : E ↦ (Pi.single i (1 : ℝ) : m → ℝ) c) p₀)
  · simpa only [Matrix.updateRow_ne hrc] using hA r c

private lemma contDiffAt_matrix_inv_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] [DecidableEq m] {n : ℕ∞ω} {p₀ : E} {A : E → Matrix m m ℝ}
    (hA : ∀ i j : m, ContDiffAt ℝ n (fun p ↦ A p i j) p₀) (hdet : (A p₀).det ≠ 0) (i j : m) :
    ContDiffAt ℝ n (fun p ↦ (A p)⁻¹ i j) p₀ := by
  have hdet_cd : ContDiffAt ℝ n (fun p ↦ (A p).det) p₀ := contDiffAt_matrix_det hA
  have hev : (fun p ↦ (A p)⁻¹ i j) =ᶠ[nhds p₀] fun p ↦ ((A p).det)⁻¹ * (A p).adjugate i j := by
    filter_upwards [hdet_cd.continuousAt.eventually_ne hdet] with p _
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((hdet_cd.inv hdet).mul (contDiffAt_matrix_adjugate hA i j)).congr_of_eventuallyEq hev

/-- Parametric `ContDiffAt` smoothness of the interior Dirichlet solution at any vertex `x ∈ V₀`:
if the edge weights `μ p i j` (`i ∈ V₀`, `G.Adj i j`) and outer boundary values `f p j`
(`j ∉ V₀`, `∃ i ∈ V₀, G.Adj i j`) are `ContDiffAt ℝ n` at `p₀ : E`, and `μ p₀` is strictly
positive on edges incident to `V₀`, then `p ↦ dirichletSolution G V₀ (μ p) (f p) x` is
`ContDiffAt ℝ n` at `p₀`. -/
theorem contDiffAt_dirichletSolution_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : SimpleGraph V} {V₀ : Finset V} {μ : E → V → V → ℝ} {f : E → V → ℝ} {p₀ : E} {n : ℕ∞ω}
    (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ_pos : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ p₀ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hμ_cd : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → ContDiffAt ℝ n (fun p ↦ μ p i j) p₀)
    (hf_cd : ∀ j : V, j ∉ V₀ → (∃ i ∈ V₀, G.Adj i j) → ContDiffAt ℝ n (fun p ↦ f p j) p₀)
    {x : V} (hx : x ∈ V₀) :
    ContDiffAt ℝ n (fun p ↦ dirichletSolution G V₀ (μ p) (f p) x) p₀ := by
  classical
  rw [show (fun p ↦ dirichletSolution G V₀ (μ p) (f p) x) =
      fun p ↦ ∑ k : V₀, (dirichletMatrix G V₀ (μ p))⁻¹ ⟨x, hx⟩ k *
        dirichletRHS G V₀ (μ p) (f p) k from
    funext fun p ↦ by rw [dirichletSolution_of_mem G (μ p) (f p) hx, Matrix.mulVec, dotProduct]]
  have hL_cd : ∀ i k : V₀, ContDiffAt ℝ n (fun p ↦ dirichletMatrix G V₀ (μ p) i k) p₀ := by
    intro i k
    by_cases hik : i = k
    · subst hik
      rw [show (fun p ↦ dirichletMatrix G V₀ (μ p) i i) =
          fun p ↦ ∑ j ∈ (hfin i.1 i.2).toFinset, μ p i.1 j from funext fun p ↦ by
        rw [dirichletMatrix_apply_diag,
          finsum_neighborSet_eq_sum_toFinset (hfin i.1 i.2) (fun j ↦ μ p i.1 j)]]
      exact ContDiffAt.sum fun j hj ↦ hμ_cd i.1 i.2 j ((hfin i.1 i.2).mem_toFinset.mp hj)
    · by_cases hadj : G.Adj i.1 k.1
      · rw [show (fun p ↦ dirichletMatrix G V₀ (μ p) i k) = fun p ↦ -μ p i.1 k.1 from
          funext fun p ↦ dirichletMatrix_apply_of_adj (μ p) hadj]
        exact (hμ_cd i.1 i.2 k.1 hadj).neg
      · rw [show (fun p ↦ dirichletMatrix G V₀ (μ p) i k) = fun _ ↦ 0 from
          funext fun p ↦ dirichletMatrix_apply_of_ne_of_not_adj (μ p) hik hadj]
        exact contDiffAt_const
  have hdet : (dirichletMatrix G V₀ (μ p₀)).det ≠ 0 :=
    dirichletMatrix_det_ne_zero hfin hμ_pos hreach
  have hRHS_cd : ∀ k : V₀, ContDiffAt ℝ n (fun p ↦ dirichletRHS G V₀ (μ p) (f p) k) p₀ := fun k ↦ by
    have hfin_out : {j : V | G.Adj k.1 j ∧ j ∉ V₀}.Finite := (hfin k.1 k.2).subset fun _ h ↦ h.1
    rw [show (fun p ↦ dirichletRHS G V₀ (μ p) (f p) k) =
        fun p ↦ ∑ j ∈ hfin_out.toFinset, μ p k.1 j * f p j from funext fun p ↦ by
      rw [dirichletRHS_apply, finsum_subtype_eq_sum_toFinset hfin_out (fun j ↦ μ p k.1 j * f p j)]]
    exact ContDiffAt.sum fun j hj ↦
      let ⟨hadj, hj_out⟩ := hfin_out.mem_toFinset.mp hj
      (hμ_cd k.1 k.2 j hadj).mul (hf_cd j hj_out ⟨k.1, k.2, hadj⟩)
  exact ContDiffAt.sum fun k _ ↦ (contDiffAt_matrix_inv_entry hL_cd hdet ⟨x, hx⟩ k).mul (hRHS_cd k)

/-- Parametric `ContDiffAt` smoothness of the discrete Dirichlet solution restricted to any finite
vertex subset `S : Finset V`. -/
theorem contDiffAt_dirichletSolution_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : SimpleGraph V} {V₀ S : Finset V} {μ : E → V → V → ℝ} {f : E → V → ℝ} {p₀ : E} {n : ℕ∞ω}
    (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ_pos : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ p₀ i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hμ_cd : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → ContDiffAt ℝ n (fun p ↦ μ p i j) p₀)
    (hf_bdy_cd : ∀ j : V, j ∉ V₀ → (∃ i ∈ V₀, G.Adj i j) → ContDiffAt ℝ n (fun p ↦ f p j) p₀)
    (hf_S_cd : ∀ x ∈ S, x ∉ V₀ → ContDiffAt ℝ n (fun p ↦ f p x) p₀) :
    ContDiffAt ℝ n (fun p : E ↦ fun x : S ↦ dirichletSolution G V₀ (μ p) (f p) x.1) p₀ := by
  refine contDiffAt_pi.mpr fun x ↦ ?_
  by_cases hx : x.1 ∈ V₀
  · exact contDiffAt_dirichletSolution_of_mem hfin hμ_pos hreach hμ_cd hf_bdy_cd hx
  · rw [show (fun p ↦ dirichletSolution G V₀ (μ p) (f p) x.1) = fun p ↦ f p x.1 from
      funext fun p ↦ dirichletSolution_of_notMem G (μ p) (f p) hx]
    exact hf_S_cd x.1 x.2 hx

/-- Parametric `ContDiffOn` smoothness of the discrete Dirichlet solution restricted to a finite
vertex subset `S : Finset V` over a parameter set `U : Set E`. -/
theorem contDiffOn_dirichletSolution_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : SimpleGraph V} {V₀ S : Finset V} {μ : E → V → V → ℝ} {f : E → V → ℝ} {U : Set E}
    {n : ℕ∞ω} (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hμ_pos : ∀ p ∈ U, ∀ i ∈ V₀, ∀ j : V, G.Adj i j → 0 < μ p i j)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    (hμ_cd : ∀ p ∈ U, ∀ i ∈ V₀, ∀ j : V, G.Adj i j → ContDiffAt ℝ n (fun q ↦ μ q i j) p)
    (hf_bdy_cd : ∀ p ∈ U, ∀ j : V, j ∉ V₀ → (∃ i ∈ V₀, G.Adj i j) →
      ContDiffAt ℝ n (fun q ↦ f q j) p)
    (hf_S_cd : ∀ p ∈ U, ∀ x ∈ S, x ∉ V₀ → ContDiffAt ℝ n (fun q ↦ f q x) p) :
    ContDiffOn ℝ n (fun p : E ↦ fun x : S ↦ dirichletSolution G V₀ (μ p) (f p) x.1) U :=
  fun p hp ↦ (contDiffAt_dirichletSolution_finset hfin (hμ_pos p hp) hreach
    (hμ_cd p hp) (hf_bdy_cd p hp) (hf_S_cd p hp)).contDiffWithinAt

/-- Smoothness (`ContDiffOn ℝ n` for all `n : ℕ∞ω`) of the joint Dirichlet solution map
`(μ, f) ↦ u` on a finite domain `S : Finset V` containing `V₀` and all neighbors of `V₀`. -/
theorem contDiffOn_dirichletSolution_pair {G : SimpleGraph V} {V₀ S : Finset V} {n : ℕ∞ω}
    (hsub : V₀ ⊆ S) (hnb : ∀ i ∈ V₀, ∀ j : V, G.Adj i j → j ∈ S)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j) :
    ContDiffOn ℝ n
      (fun p : (S → S → ℝ) × (S → ℝ) ↦ fun x : S ↦
        dirichletSolution G V₀
          (fun i j ↦ Function.extend Subtype.val
            (fun a : S ↦ Function.extend Subtype.val (p.1 a) (0 : V → ℝ) j) (0 : V → ℝ) i)
          (Function.extend Subtype.val p.2 (0 : V → ℝ)) x.1)
      {p : (S → S → ℝ) × (S → ℝ) | ∀ i : S, i.1 ∈ V₀ → ∀ j : S, G.Adj i.1 j.1 → 0 < p.1 i j} := by
  have hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite := fun i hi ↦ S.finite_toSet.subset (hnb i hi)
  have hext_μ (p : (S → S → ℝ) × (S → ℝ)) (i : V) (hi : i ∈ V₀) (j : V) (hij : G.Adj i j) :
      Function.extend Subtype.val
        (fun a : S ↦ Function.extend Subtype.val (p.1 a) (0 : V → ℝ) j) (0 : V → ℝ) i =
        p.1 ⟨i, hsub hi⟩ ⟨j, hnb i hi j hij⟩ := by
    rw [Subtype.val_injective.extend_apply _ (0 : V → ℝ) ⟨i, hsub hi⟩,
      Subtype.val_injective.extend_apply _ (0 : V → ℝ) ⟨j, hnb i hi j hij⟩]
  have hext_f (p : (S → S → ℝ) × (S → ℝ)) (x : V) (hx : x ∈ S) :
      Function.extend Subtype.val p.2 (0 : V → ℝ) x = p.2 ⟨x, hx⟩ :=
    Subtype.val_injective.extend_apply p.2 (0 : V → ℝ) ⟨x, hx⟩
  refine contDiffOn_dirichletSolution_finset hfin
    (fun p hp i hi j hij ↦ by
      rw [hext_μ p i hi j hij]; exact hp ⟨i, hsub hi⟩ hi ⟨j, hnb i hi j hij⟩ hij)
    hreach
    (fun p _ i hi j hij ↦ by
      rw [show (fun q : (S → S → ℝ) × (S → ℝ) ↦ Function.extend Subtype.val
          (fun a : S ↦ Function.extend Subtype.val (q.1 a) (0 : V → ℝ) j) (0 : V → ℝ) i) =
          fun q ↦ q.1 ⟨i, hsub hi⟩ ⟨j, hnb i hi j hij⟩ from funext fun q ↦ hext_μ q i hi j hij]
      exact ((contDiff_apply ℝ (fun _ : S ↦ ℝ) ⟨j, hnb i hi j hij⟩).comp
        ((contDiff_apply ℝ (fun _ : S ↦ S → ℝ) ⟨i, hsub hi⟩).comp contDiff_fst)).contDiffAt)
    (fun p _ j _ ⟨i, hi, hij⟩ ↦ by
      rw [show (fun q : (S → S → ℝ) × (S → ℝ) ↦ Function.extend Subtype.val q.2 (0 : V → ℝ) j) =
          fun q ↦ q.2 ⟨j, hnb i hi j hij⟩ from funext fun q ↦ hext_f q j (hnb i hi j hij)]
      exact ((contDiff_apply ℝ (fun _ : S ↦ ℝ) ⟨j, hnb i hi j hij⟩).comp contDiff_snd).contDiffAt)
    (fun p _ x hx _ ↦ by
      rw [show (fun q : (S → S → ℝ) × (S → ℝ) ↦ Function.extend Subtype.val q.2 (0 : V → ℝ) x) =
          fun q ↦ q.2 ⟨x, hx⟩ from funext fun q ↦ hext_f q x hx]
      exact ((contDiff_apply ℝ (fun _ : S ↦ ℝ) ⟨x, hx⟩).comp contDiff_snd).contDiffAt)

/-- Smoothness (`ContDiffOn ℝ n` for all `n : ℕ∞ω`) of the interior Dirichlet solution map
`(μ, f) ↦ u|_{V₀}` directly in terms of the finite set of edges incident to `V₀` and the finite
outer vertex boundary `{j : V // j ∉ V₀ ∧ ∃ i ∈ V₀, G.Adj i j}`. -/
theorem contDiffOn_dirichletSolution_edgeBoundary {G : SimpleGraph V} {V₀ : Finset V} {n : ℕ∞ω}
    (hfin : ∀ i ∈ V₀, (G.neighborSet i).Finite)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, G.Reachable i j)
    [Fintype {e : V × V // e.1 ∈ V₀ ∧ G.Adj e.1 e.2}]
    [Fintype {j : V // j ∉ V₀ ∧ ∃ i ∈ V₀, G.Adj i j}] :
    ContDiffOn ℝ n
      (fun p : ({e : V × V // e.1 ∈ V₀ ∧ G.Adj e.1 e.2} → ℝ) ×
          ({j : V // j ∉ V₀ ∧ ∃ i ∈ V₀, G.Adj i j} → ℝ) ↦
        fun x : V₀ ↦
          dirichletSolution G V₀
            (fun i j ↦ Function.extend Subtype.val p.1 0 (i, j))
            (Function.extend Subtype.val p.2 0) x.1)
      {p | ∀ e : {e : V × V // e.1 ∈ V₀ ∧ G.Adj e.1 e.2}, 0 < p.1 e} := by
  let Edge := {e : V × V // e.1 ∈ V₀ ∧ G.Adj e.1 e.2}
  let Bdy := {j : V // j ∉ V₀ ∧ ∃ i ∈ V₀, G.Adj i j}
  have hext_μ (p : (Edge → ℝ) × (Bdy → ℝ)) (i : V) (hi : i ∈ V₀) (j : V) (hij : G.Adj i j) :
      Function.extend Subtype.val p.1 0 (i, j) = p.1 ⟨(i, j), hi, hij⟩ :=
    Subtype.val_injective.extend_apply p.1 0 ⟨(i, j), hi, hij⟩
  have hext_f (p : (Edge → ℝ) × (Bdy → ℝ)) (j : V) (hj : j ∉ V₀) (hadj : ∃ i ∈ V₀, G.Adj i j) :
      Function.extend Subtype.val p.2 0 j = p.2 ⟨j, hj, hadj⟩ :=
    Subtype.val_injective.extend_apply p.2 0 ⟨j, hj, hadj⟩
  intro p hp
  refine (contDiffAt_pi.mpr fun x ↦ contDiffAt_dirichletSolution_of_mem hfin
    (fun i hi j hij ↦ by rw [hext_μ p i hi j hij]; exact hp ⟨(i, j), hi, hij⟩)
    hreach
    (fun i hi j hij ↦ by
      rw [show (fun q : (Edge → ℝ) × (Bdy → ℝ) ↦ Function.extend Subtype.val q.1 0 (i, j)) =
          fun q ↦ q.1 ⟨(i, j), hi, hij⟩ from funext fun q ↦ hext_μ q i hi j hij]
      exact ((contDiff_apply ℝ (fun _ : Edge ↦ ℝ) ⟨(i, j), hi, hij⟩).comp contDiff_fst).contDiffAt)
    (fun j hj hadj ↦ by
      rw [show (fun q : (Edge → ℝ) × (Bdy → ℝ) ↦ Function.extend Subtype.val q.2 0 j) =
          fun q ↦ q.2 ⟨j, hj, hadj⟩ from funext fun q ↦ hext_f q j hj hadj]
      exact ((contDiff_apply ℝ (fun _ : Bdy ↦ ℝ) ⟨j, hj, hadj⟩).comp contDiff_snd).contDiffAt)
    x.2).contDiffWithinAt

end DirichletProblem

/-! ### 4. Curvature First Variation and Cotangent-Weight Positivity and Smoothness -/

section CotangentWeights
variable {V : Type*}

/-- First variation of discrete Gaussian curvature along a $1$-parameter conformal deformation
`t ↦ conformalScale (u t) l` at an interior vertex `i` (`IsLinkCycle`), expressed as the negative
`weightedLaplacian` on `T.oneSkeleton` with edge weights `cotanWeight T (conformalScale (u t₀) l)`.
-/
theorem hasDerivAt_discreteCurvature_eq_neg_weightedLaplacian {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl_symm : ∀ a b : V, l a b = l b a) {i : V}
    (hlink : (T.vertexLink i).IsLinkCycle) {u : ℝ → V → ℝ} {u' : V → ℝ} {t₀ : ℝ}
    (hadm : IsStarAdmissible T l i (u t₀))
    (hdi : HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hdj : ∀ j : V, T.oneSkeleton.Adj i j → HasDerivAt (fun t ↦ u t j) (u' j) t₀) :
    HasDerivAt (fun t ↦ discreteCurvature T (conformalScale (u t) l) i)
      (-weightedLaplacian T.oneSkeleton (cotanWeight T (conformalScale (u t₀) l)) u' i) t₀ :=
  hasDerivAt_discreteCurvature hl_symm hlink hadm hdi hdj

/-- Uniform lower bound `tan (ε / 2) ≤ cotanWeight T L i j` on every edge `{i, j}` incident to an
interior vertex `i` (`IsLinkCycle`) under an `ε`-uniformly Delaunay PL metric `L`. -/
theorem cotanWeight_ge_tan_of_isUniformlyDelaunay {T : AbstractSimplicialComplex V}
    {L : V → V → ℝ} {ε : ℝ} (hL : IsPLMetric T L) (hdel : IsUniformlyDelaunay T L ε)
    {i j : V} (hlink : (T.vertexLink i).IsLinkCycle) (hij : T.oneSkeleton.Adj i j) :
    Real.tan (ε / 2) ≤ cotanWeight T L i j := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, _, htri_c⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  obtain ⟨r, rfl⟩ := Set.mem_range.mp (hverts ▸ T.mem_vertices_vertexLink_iff.mpr hij)
  rw [cotanWeight_eq_half_add_cyclic L hm c hc_inj hverts hadj_cyc r]
  have htri_p : IsTriangle T i (c r) (c (cycPrev hm0 r)) := by
    have h := htri_c (cycPrev hm0 r); rw [cycNext_cycPrev] at h; exact h.swap_23
  have htri_n : IsTriangle T i (c r) (c (cycNext hm0 r)) := htri_c r
  have hge := cotanSum_ge_of_add_le_pi_sub (triAngle_pos hL htri_p.rot')
    (triAngle_lt_pi hL htri_p.rot') (triAngle_pos hL htri_n.rot') (triAngle_lt_pi hL htri_n.rot')
    hdel.1 (hdel.2 i (c r) _ _ (hc_inj.ne (cycPrev_ne_cycNext hm r)) htri_p htri_n)
  linarith

/-- Strict positivity `0 < cotanWeight T L i j` on every edge `{i, j}` incident to an interior
vertex `i` (`IsLinkCycle`) under an `ε`-uniformly Delaunay PL metric `L`. -/
theorem cotanWeight_pos_of_isUniformlyDelaunay {T : AbstractSimplicialComplex V}
    {L : V → V → ℝ} {ε : ℝ} (hL : IsPLMetric T L) (hdel : IsUniformlyDelaunay T L ε)
    {i j : V} (hlink : (T.vertexLink i).IsLinkCycle) (hij : T.oneSkeleton.Adj i j) :
    0 < cotanWeight T L i j := by
  obtain ⟨m, hm, c, hc_inj, hverts, _, _, htri_c⟩ := exists_cyclic_enum_triangles hlink
  have hm0 : 0 < m := by omega
  obtain ⟨r, rfl⟩ := Set.mem_range.mp (hverts ▸ T.mem_vertices_vertexLink_iff.mpr hij)
  have htri_p : IsTriangle T i (c r) (c (cycPrev hm0 r)) := by
    have h := htri_c (cycPrev hm0 r); rw [cycNext_cycPrev] at h; exact h.swap_23
  have htri_n : IsTriangle T i (c r) (c (cycNext hm0 r)) := htri_c r
  have hα0 := triAngle_pos hL htri_p.rot'
  have hβ0 := triAngle_pos hL htri_n.rot'
  have hsum := hdel.2 i (c r) _ _ (hc_inj.ne (cycPrev_ne_cycNext hm r)) htri_p htri_n
  exact lt_of_lt_of_le (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hdel.1) (by linarith))
    (cotanWeight_ge_tan_of_isUniformlyDelaunay hL hdel hlink hij)

private lemma isEuclidTriAdmissible_rot_kij {l : V → V → ℝ} (hl_symm : ∀ a b : V, l a b = l b a)
    {i j k : V} (hij : 0 < l i j) (hik : 0 < l i k) (hjk : 0 < l j k) {u : V → ℝ}
    (hadm : IsEuclidTriAdmissible (fun _ ↦ 0) ![l j k ^ 2 / 2, l i k ^ 2 / 2, l i j ^ 2 / 2]
      ![u i, u j, u k]) :
    IsEuclidTriAdmissible (fun _ ↦ 0) ![l i j ^ 2 / 2, l k j ^ 2 / 2, l k i ^ 2 / 2]
      ![u k, u i, u j] := by
  rw [isEuclidTriAdmissible_vertexScaling_iff hij hik hjk] at hadm
  rw [isEuclidTriAdmissible_vertexScaling_iff (hl_symm i k ▸ hik) (hl_symm j k ▸ hjk) hij]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [conformalScale_symm hl_symm u k i, conformalScale_symm hl_symm u k j,
      add_comm (conformalScale u l j k)] using hadm.2.2
  · simpa only [conformalScale_symm hl_symm u k i, conformalScale_symm hl_symm u k j,
      add_comm (conformalScale u l i j)] using hadm.1
  · simpa only [conformalScale_symm hl_symm u k i, conformalScale_symm hl_symm u k j,
      add_comm (conformalScale u l i j)] using hadm.2.1

/-- Smoothness (`ContDiffAt ℝ n` for all `n : ℕ∞ω`) of the cotangent weight
`w ↦ cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l) i j` on `S → ℝ` whenever
`(T.vertexLink i).IsFinite`, `i` and all its neighbors belong to `S`, and `w₀` is star-admissible
at `i`. -/
theorem contDiffAt_cotanWeight {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl_symm : ∀ a b : V, l a b = l b a) {i j : V} (hfin : (T.vertexLink i).IsFinite)
    {S : Finset V} (hi : i ∈ S) (hS : ∀ v : V, T.oneSkeleton.Adj i v → v ∈ S)
    {w₀ : S → ℝ} (hadm : IsStarAdmissible T l i (Function.extend Subtype.val w₀ 0)) {n : ℕ∞ω} :
    ContDiffAt ℝ n
      (fun w : S → ℝ ↦ cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l) i j)
      w₀ := by
  by_cases hij : T.oneSkeleton.Adj i j
  · have hj : j ∈ S := hS j hij
    have hKfin : {k : V | IsTriangle T i j k}.Finite := hfin.subset fun k hk ↦
      T.mem_vertices_vertexLink_iff.mpr hk.adj_13
    rw [show (fun w : S → ℝ ↦
        cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l) i j) =
        fun w : S → ℝ ↦ (1 / 2 : ℝ) * ∑ k ∈ hKfin.toFinset,
          Real.cot (triAngle (conformalScale (Function.extend Subtype.val w 0) l) k i j) from
      funext fun w ↦ by
        rw [cotanWeight_def, finsum_subtype_eq_sum_toFinset hKfin
          (fun k ↦ Real.cot (triAngle (conformalScale (Function.extend Subtype.val w 0) l) k i j))]]
    refine contDiffAt_const.mul (ContDiffAt.sum fun k hk ↦ ?_)
    have htri : IsTriangle T i j k := hKfin.mem_toFinset.mp hk
    have hkS : k ∈ S := hS k htri.adj_13
    obtain ⟨hlij, hlik, hljk, hadm_ijk⟩ := hadm j k htri
    let η : Fin 3 → ℝ := ![l i j ^ 2 / 2, l k j ^ 2 / 2, l k i ^ 2 / 2]
    let proj : (S → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![w ⟨k, hkS⟩, w ⟨i, hi⟩, w ⟨j, hj⟩]
    have hproj_cd {m : ℕ∞ω} : ContDiff ℝ m proj :=
      contDiff_pi.mpr fun a ↦ by fin_cases a <;> exact contDiff_apply ℝ (fun _ : S ↦ ℝ) _
    have hext (w : S → ℝ) (v : V) (hv : v ∈ S) :
        Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
      Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
    have hadm_proj : IsEuclidTriAdmissible (fun _ ↦ 0) η (proj w₀) := by
      simpa only [proj, η, hext w₀ k hkS, hext w₀ i hi, hext w₀ j hj] using
        isEuclidTriAdmissible_rot_kij hl_symm hlij hlik hljk hadm_ijk
    have hev : (fun w : S → ℝ ↦
          Real.cot (triAngle (conformalScale (Function.extend Subtype.val w 0) l) k i j))
        =ᶠ[nhds w₀] fun w : S → ℝ ↦ Real.cot (euclidAngle (fun _ ↦ 0) η (proj w) 0) := by
      filter_upwards [(hproj_cd (m := 0)).continuous.continuousAt.preimage_mem_nhds
        ((isOpen_euclidTriAdmissible (fun _ ↦ 0) η).mem_nhds hadm_proj)] with w hw
      have hwa : IsEuclidTriAdmissible (fun _ ↦ 0) η
          ![Function.extend Subtype.val w 0 k, Function.extend Subtype.val w 0 i,
            Function.extend Subtype.val w 0 j] := by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, proj, hext w k hkS, hext w i hi,
          hext w j hj] using hw
      rw [triAngle_conformalScale_eq_euclidAngle (hl_symm i k ▸ hlik).le
        (hl_symm j k ▸ hljk).le hlij.le hwa]
      simp only [proj, η, hext w k hkS, hext w i hi, hext w j hj]
    have hang_cd : ContDiffAt ℝ n (fun w : S → ℝ ↦ euclidAngle (fun _ ↦ 0) η (proj w) 0) w₀ :=
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt.comp (proj w₀)
        ((contDiffOn_euclidAngle (fun _ ↦ 0) η).contDiffAt
          ((isOpen_euclidTriAdmissible (fun _ ↦ 0) η).mem_nhds hadm_proj))).comp w₀
        hproj_cd.contDiffAt
    have hcot_cd : ContDiffAt ℝ n
        (fun w : S → ℝ ↦ Real.cot (euclidAngle (fun _ ↦ 0) η (proj w) 0)) w₀ := by
      rw [show (fun w : S → ℝ ↦ Real.cot (euclidAngle (fun _ ↦ 0) η (proj w) 0)) =
          fun w : S → ℝ ↦ Real.cos (euclidAngle (fun _ ↦ 0) η (proj w) 0) /
            Real.sin (euclidAngle (fun _ ↦ 0) η (proj w) 0) from
        funext fun _ ↦ Real.cot_eq_cos_div_sin _]
      exact (Real.contDiff_cos.contDiffAt.comp w₀ hang_cd).div
        (Real.contDiff_sin.contDiffAt.comp w₀ hang_cd)
        (Real.sin_pos_of_pos_of_lt_pi (euclidAngle_pos hadm_proj 0)
          (euclidAngle_lt_pi hadm_proj 0)).ne'
    exact hcot_cd.congr_of_eventuallyEq hev
  · rw [show (fun w : S → ℝ ↦
        cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l) i j) = fun _ ↦ 0 from
      funext fun _ ↦ cotanWeight_eq_zero_of_not_adj _ hij]
    exact contDiffAt_const

/-- `ContDiffAt` smoothness of the cotangent-weight discrete Dirichlet operator on a finite vertex
subset `V_n : Finset V` with interior `V₀ ⊆ V_n` and fixed boundary values `g`. -/
theorem contDiffAt_dirichletSolution_cotanWeight {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl_symm : ∀ a b : V, l a b = l b a) {V₀ V_n : Finset V} (g : V → ℝ)
    (hsub : V₀ ⊆ V_n) (hnb : ∀ i ∈ V₀, ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V_n)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j)
    {w₀ : V_n → ℝ} {n : ℕ∞ω}
    (hadm : ∀ i ∈ V₀, IsStarAdmissible T l i (Function.extend Subtype.val w₀ 0))
    (hpos : ∀ i ∈ V₀, ∀ j : V, T.oneSkeleton.Adj i j →
      0 < cotanWeight T (conformalScale (Function.extend Subtype.val w₀ 0) l) i j) :
    ContDiffAt ℝ n
      (fun w : V_n → ℝ ↦ fun x : V_n ↦
        dirichletSolution T.oneSkeleton V₀
          (cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l)) g x.1)
      w₀ := by
  have hfin : ∀ i ∈ V₀, (T.oneSkeleton.neighborSet i).Finite := fun i hi ↦
    V_n.finite_toSet.subset (hnb i hi)
  have hlink_fin : ∀ i ∈ V₀, (T.vertexLink i).IsFinite := fun i hi ↦
    (hfin i hi).subset fun j hj ↦ T.mem_vertices_vertexLink_iff.mp hj
  exact contDiffAt_dirichletSolution_finset hfin hpos hreach
    (fun i hi j _ ↦ contDiffAt_cotanWeight hl_symm (hlink_fin i hi) (hsub hi) (hnb i hi)
      (hadm i hi))
    (fun _ _ _ ↦ contDiffAt_const) (fun _ _ _ ↦ contDiffAt_const)

/-- `ContDiffOn` smoothness of the cotangent-weight discrete Dirichlet operator over any parameter
domain `U ⊆ (V_n → ℝ)` on which every interior star is admissible with positive cotangent
weights. -/
theorem contDiffOn_dirichletSolution_cotanWeight {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl_symm : ∀ a b : V, l a b = l b a) {V₀ V_n : Finset V} (g : V → ℝ)
    {U : Set (V_n → ℝ)} {n : ℕ∞ω}
    (hsub : V₀ ⊆ V_n) (hnb : ∀ i ∈ V₀, ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V_n)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j)
    (hadm : ∀ w ∈ U, ∀ i ∈ V₀, IsStarAdmissible T l i (Function.extend Subtype.val w 0))
    (hpos : ∀ w ∈ U, ∀ i ∈ V₀, ∀ j : V, T.oneSkeleton.Adj i j →
      0 < cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l) i j) :
    ContDiffOn ℝ n
      (fun w : V_n → ℝ ↦ fun x : V_n ↦
        dirichletSolution T.oneSkeleton V₀
          (cotanWeight T (conformalScale (Function.extend Subtype.val w 0) l)) g x.1)
      U :=
  fun w hw ↦ (contDiffAt_dirichletSolution_cotanWeight hl_symm g hsub hnb hreach
    (hadm w hw) (hpos w hw)).contDiffWithinAt

end CotangentWeights

end Papers.arxiv_2208_04304
