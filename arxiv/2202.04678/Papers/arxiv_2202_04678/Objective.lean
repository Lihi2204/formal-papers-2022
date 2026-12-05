module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Firas Laakom, Jenni Raitoharju, Nikolaos
   Passalis, Alexandros Iosifidis, Moncef Gabbouj, "Non-Linear Spectral Dimensionality Reduction
   Under Uncertainty", arXiv:2202.04678 (v1), https://arxiv.org/abs/2202.04678. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2202_04678.KernelMean
public import Papers.arxiv_2202_04678.Spectral

import PaperLib.Analysis.PositiveDefinite.StableKernel.Representer
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# NGEU Objective, Representer Property, Matrix Reduction, and Linear-Case Rank Theorem

Formalizes the NGEU optimization criterion, Representer theorems (Theorem 1), matrix reduction
equivalence (Theorem 2), and linear-case rank comparison (Theorem 3) from `arXiv:2202.04678v1`
(Section III.B and Appendix A), building on `RKHS.starProjection_isMinOn_on` and
`RKHS.mem_span_of_isMinOn_on_strictMono` from `Representer`, `Matrix.gram`, and the weighted graph
Laplacians, graph embedding quadratic criteria, and generalized eigenvalue stationarity in
`Spectral.lean`.

## Main declarations

- `ngeuObjective`, `ngeuConstraint`, `ngeuSpanSubmodule`, `ngeuProj`: the NGEU criterion
  `\eqref{equ:NGEU2}` (in both expectation and RKHS inner-product form
  `ngeuObjective_eq_inner_rkhsMeanEmbedding`) and orthogonal projection onto `span {μ(P_k)}`.
- `exists_span_minimizer_of_isMinOn_ngeuObjective`, `exists_span_rep_of_isMinOn_ngeuObjective`,
  `mem_ngeuSpanSubmodule_of_isMinNorm_ngeuObjective`,
  `mem_ngeuSpanSubmodule_of_isMinOn_regNgeuObjective`: projection-based, minimal-norm, and
  regularized Representer theorems (Theorem 1), delegated to `Representer`.
- `ngeuSpanMap`, `ngeu_criterion_equiv_matrix_opti`, `ngeu_feasible_isMinOn_equiv_matrix_opti`,
  `ngeu_criterion_equiv_penaltyLap_opti`, `ngeu_criterion_equiv_identity_opti`,
  `ngeu_criterion_equiv_rkhsNorm_span_opti`,
  `ngeu_feasible_isMinOn_equiv_rkhsNorm_span_opti`,
  `exists_isMinOn_ngeuObjective_iff_exists_isMinOn_matrix_opti`,
  `exists_isMinOn_ngeuObjective_iff_exists_isMinOn_rkhsNorm_span_opti`,
  `ngeu_criterion_dirac_eq_kernelGE`,
  `ngeu_feasible_isMinOn_iff_isGenEigenvec_posSemidef`,
  `ngeu_rkhsNorm_span_feasible_isMinOn_iff_isGenEigenvec_posSemidef`,
  `isMinOn_trace_ngeu_of_isGenEigenBasis`,
  `isMinOn_trace_ngeu_rkhsNorm_span_of_isGenEigenBasis`,
  `exists_isMinOn_ngeuObjective_of_posDef`,
  `exists_isMinOn_ngeuObjective_rkhsNorm_span_of_posDef`,
  `exists_isMinOn_trace_ngeu_of_posDef`,
  `exists_isMinOn_trace_ngeu_rkhsNorm_span_of_posDef`: equivalence between `\eqref{equ:NGEU2}`,
  the matrix optimization problem `\eqref{Eq:finalopti}`, the generalized eigenvalue problem
  `\eqref{Eq:EigGEkernel}`, Dirac kernel GE reduction, $d \ge 1$ NGEU trace minimization, and
  global 1-D / $d$-D optimum existence under positive definiteness (Theorem 2 & line 741).
- `linearGEKernelMatrix`, `linearAugKernelMatrix`, `linearAugKernelMatrix_dirac`,
  `posDef_linearAugKernelMatrix`, `rank_linearGE_mul_le_rank_linearAug_mul_of_points`,
  `theorem3_linearAug_rank_le_pair_of_points`, `rank_linearGE_mul_le_rank_linearAug_mul`,
  `theorem3_linearAug_rank_le_pair`, `rank_linearKME_eq_rank_linearGE`: `Matrix.gram`-backed
  Dirac extreme-case reduction, positive definiteness of the variance-augmented linear kernel, and
  rank bounds for arbitrary GE sample points and distribution means (Theorem 3).

## Source correspondence

`my_bib.tex` (`arXiv:2202.04678v1`):
- Section III.B (`\eqref{equ:NGEU2}`, Theorem 1 ): `ngeuObjective`,
  `ngeuObjective_eq_inner_rkhsMeanEmbedding`, `ngeuConstraint`,
  `exists_span_minimizer_of_isMinOn_ngeuObjective`,
  `mem_ngeuSpanSubmodule_of_isMinNorm_ngeuObjective`,
  `mem_ngeuSpanSubmodule_of_isMinOn_regNgeuObjective`.
- Section III.B (Theorem 2 , `\eqref{Eq:EigGEkernel}`, line 741):
  `ngeu_criterion_equiv_matrix_opti`, `ngeu_feasible_isMinOn_equiv_matrix_opti`,
  `ngeu_criterion_equiv_penaltyLap_opti`, `ngeu_criterion_equiv_identity_opti`,
  `ngeu_criterion_equiv_rkhsNorm_span_opti`, `ngeu_feasible_isMinOn_equiv_rkhsNorm_span_opti`,
  `exists_isMinOn_ngeuObjective_iff_exists_isMinOn_matrix_opti`,
  `exists_isMinOn_ngeuObjective_iff_exists_isMinOn_rkhsNorm_span_opti`,
  `ngeu_criterion_dirac_eq_kernelGE`, `ngeu_feasible_isMinOn_iff_isGenEigenvec_posSemidef`,
  `ngeu_rkhsNorm_span_feasible_isMinOn_iff_isGenEigenvec_posSemidef`,
  `isMinOn_trace_ngeu_of_isGenEigenBasis`,
  `isMinOn_trace_ngeu_rkhsNorm_span_of_isGenEigenBasis`,
  `exists_isMinOn_ngeuObjective_of_posDef`,
  `exists_isMinOn_ngeuObjective_rkhsNorm_span_of_posDef`,
  `exists_isMinOn_trace_ngeu_of_posDef`,
  `exists_isMinOn_trace_ngeu_rkhsNorm_span_of_posDef`.
- Section III.B (`line 743`) & Appendix A (Theorem 3 ): `linearGEKernelMatrix`,
  `linearAugKernelMatrix`, `linearAugKernelMatrix_dirac`,
  `rank_linearGE_mul_le_rank_linearAug_mul_of_points`,
  `theorem3_linearAug_rank_le_pair_of_points`,
  `rank_linearGE_mul_le_rank_linearAug_mul`, `theorem3_linearAug_rank_le_pair`.

## Formalization notes

See `Papers/arxiv_2202_04678/README.md` (`## Formalization Notes`) for Theorem 1's unregularized
universal quantifier, Theorem 2's identity vs RKHS-norm constraint distinction, and Theorem 3's
linear kernel variance-augmentation distinction.
-/

public section

namespace Papers.arxiv_2202_04678

open MeasureTheory InnerProductSpace Matrix Real
open scoped BigOperators InnerProductSpace

section NGEUObjectiveDef

variable {χ : Type*} [MeasurableSpace χ]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H χ ℝ]

/-- The NGEU objective `\eqref{equ:NGEU2}`:
$J_{\mathrm{NGEU}}(f) = \sum_{i \ne j} (\mathbb{E}_{\mathbb{P}_i}[f] -
\mathbb{E}_{\mathbb{P}_j}[f])^2 \mathbf{W}_{ij}$. -/
noncomputable def ngeuObjective {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (P : Fin N → ProbabilityMeasure χ) (f : H) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
    ((∫ x, f x ∂(P i : Measure χ)) - (∫ x, f x ∂(P j : Measure χ))) ^ 2 * W i j

/-- Unfolding lemma for `ngeuObjective`. -/
lemma ngeuObjective_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (P : Fin N → ProbabilityMeasure χ) (f : H) :
    ngeuObjective H W P f = ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
      ((∫ x, f x ∂(P i : Measure χ)) - (∫ x, f x ∂(P j : Measure χ))) ^ 2 * W i j := by
  rfl

variable {H}

/-- The NGEU constraint quadratic form $U(f) = \mathbb{E}_{\mathbb{P}}[f]^T \mathbf{B}
\mathbb{E}_{\mathbb{P}}[f]$. -/
noncomputable def ngeuConstraint {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (P : Fin N → ProbabilityMeasure χ) (f : H) : ℝ :=
  let y : Fin N → ℝ := fun i ↦ ∫ x, f x ∂(P i : Measure χ)
  dotProduct y (B.mulVec y)

/-- Unfolding lemma for `ngeuConstraint`. -/
lemma ngeuConstraint_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (P : Fin N → ProbabilityMeasure χ) (f : H) :
    ngeuConstraint B P f =
      dotProduct (fun i ↦ ∫ x, f x ∂(P i : Measure χ))
        (B.mulVec fun i ↦ ∫ x, f x ∂(P i : Measure χ)) := by
  rfl

end NGEUObjectiveDef

section NGEUCriterionAndRepresenter

variable {χ : Type*} [MeasurableSpace χ]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H χ ℝ]

/-- The finite-dimensional subspace $\mathrm{span}\{\mu(\mathbb{P}_1), \dots, \mu(\mathbb{P}_N)\}
\subseteq \mathcal{H}$. -/
noncomputable def ngeuSpanSubmodule {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i : Fin N ↦ rkhsMeanEmbedding H (P i : Measure χ))

/-- Unfolding lemma for `ngeuSpanSubmodule`. -/
lemma ngeuSpanSubmodule_def {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    ngeuSpanSubmodule H P =
      Submodule.span ℝ (Set.range fun i : Fin N ↦ rkhsMeanEmbedding H (P i : Measure χ)) := by
  rfl

/-- Each kernel mean embedding $\mu(\mathbb{P}_i)$ belongs to `ngeuSpanSubmodule H P`. -/
lemma rkhsMeanEmbedding_mem_ngeuSpanSubmodule {N : ℕ} (P : Fin N → ProbabilityMeasure χ)
    (i : Fin N) :
    rkhsMeanEmbedding H (P i : Measure χ) ∈ ngeuSpanSubmodule H P :=
  Submodule.subset_span ⟨i, rfl⟩

-- Finite-dimensionality of `ngeuSpanSubmodule H P`.
private instance instFiniteDimensionalNgeuSpanSubmodule {N : ℕ}
    (P : Fin N → ProbabilityMeasure χ) :
    FiniteDimensional ℝ (ngeuSpanSubmodule H P) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

-- Closedness of `ngeuSpanSubmodule H P` in the Hilbert space `H`.
private instance instIsClosedNgeuSpanSubmodule {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    IsClosed (ngeuSpanSubmodule H P : Set H) :=
  Submodule.isClosed_of_finiteDimensional _

-- Completeness of `ngeuSpanSubmodule H P`.
private instance instCompleteSpaceNgeuSpanSubmodule {N : ℕ} (P : Fin N → ProbabilityMeasure χ) :
    CompleteSpace (ngeuSpanSubmodule H P) :=
  (instIsClosedNgeuSpanSubmodule H P).completeSpace_coe

/-- Linear combination $f_{\boldsymbol{\alpha}} = \sum_{k=1}^N \alpha_k \mu(\mathbb{P}_k)$
in `ngeuSpanSubmodule H P`. -/
noncomputable def ngeuSpanMap {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (α : Fin N → ℝ) : H :=
  ∑ k : Fin N, α k • rkhsMeanEmbedding H (P k : Measure χ)

/-- Unfolding lemma for `ngeuSpanMap`. -/
lemma ngeuSpanMap_def {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (α : Fin N → ℝ) :
    ngeuSpanMap H P α = ∑ k : Fin N, α k • rkhsMeanEmbedding H (P k : Measure χ) := by
  rfl

/-- Every element of `ngeuSpanSubmodule H P` has the form `ngeuSpanMap H P α` for some
$\boldsymbol{\alpha} \in \mathbb{R}^N$. -/
lemma mem_ngeuSpanSubmodule_iff {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (f : H) :
    f ∈ ngeuSpanSubmodule H P ↔ ∃ α : Fin N → ℝ, f = ngeuSpanMap H P α := by
  constructor
  · intro hf
    rw [ngeuSpanSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hf
    obtain ⟨α, rfl⟩ := hf
    exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩
    exact Submodule.sum_mem _ fun k _ ↦
      (ngeuSpanSubmodule H P).smul_mem (α k) (rkhsMeanEmbedding_mem_ngeuSpanSubmodule H P k)

/-- Orthogonal projection onto `ngeuSpanSubmodule H P`. -/
noncomputable def ngeuProj {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (f : H) : H :=
  (ngeuSpanSubmodule H P).starProjection f

/-- `ngeuProj H P f` belongs to `ngeuSpanSubmodule H P`. -/
lemma ngeuProj_mem {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (f : H) :
    ngeuProj H P f ∈ ngeuSpanSubmodule H P :=
  Submodule.coe_mem _

variable {H}

/-- Inner-product form of the NGEU objective (second line of `\eqref{equ:NGEU2}`):
$J_{\mathrm{NGEU}}(f) = \sum_{i \ne j} (\langle \mu(\mathbb{P}_i), f \rangle_{\mathcal{H}} -
\langle \mu(\mathbb{P}_j), f \rangle_{\mathcal{H}})^2 \mathbf{W}_{ij}$. -/
lemma ngeuObjective_eq_inner_rkhsMeanEmbedding {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (f : H) :
    ngeuObjective H W P f = ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
      (⟪rkhsMeanEmbedding H (P i : Measure χ), f⟫_ℝ -
        ⟪rkhsMeanEmbedding H (P j : Measure χ), f⟫_ℝ) ^ 2 * W i j := by
  rw [ngeuObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_rkhsMeanEmbedding_eq_integral (hInt i), inner_rkhsMeanEmbedding_eq_integral (hInt j)]

/-- Projection onto `ngeuSpanSubmodule H P` preserves every expectation
$\mathbb{E}_{\mathbb{P}_i}[f]$. -/
lemma integral_ngeuProj_eq {N : ℕ} {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (f : H) (i : Fin N) :
    (∫ x, (ngeuProj H P f) x ∂(P i : Measure χ)) = ∫ x, f x ∂(P i : Measure χ) := by
  rw [← inner_rkhsMeanEmbedding_eq_integral (hInt i),
    ← inner_rkhsMeanEmbedding_eq_integral (hInt i)]
  have horth : f - ngeuProj H P f ∈ (ngeuSpanSubmodule H P)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal f
  have hzero : ⟪rkhsMeanEmbedding H (P i : Measure χ), f - ngeuProj H P f⟫_ℝ = 0 :=
    horth _ (rkhsMeanEmbedding_mem_ngeuSpanSubmodule H P i)
  rw [inner_sub_right] at hzero
  linarith

/-- Orthogonal projection onto `ngeuSpanSubmodule H P` preserves `ngeuObjective`. -/
lemma ngeuObjective_ngeuProj_eq {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (f : H) :
    ngeuObjective H W P (ngeuProj H P f) = ngeuObjective H W P f := by
  simp only [ngeuObjective_def, integral_ngeuProj_eq hInt]

/-- Orthogonal projection onto `ngeuSpanSubmodule H P` preserves `ngeuConstraint`. -/
lemma ngeuConstraint_ngeuProj_eq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (f : H) :
    ngeuConstraint B P (ngeuProj H P f) = ngeuConstraint B P f := by
  simp only [ngeuConstraint_def, integral_ngeuProj_eq hInt]

private lemma norm_sq_eq_ngeuProj_sq_add {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (f : H) :
    ‖f‖ ^ 2 = ‖ngeuProj H P f‖ ^ 2 + ‖f - ngeuProj H P f‖ ^ 2 := by
  have horth : ⟪ngeuProj H P f, f - ngeuProj H P f⟫_ℝ = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal f) _ (ngeuProj_mem H P f)
  calc ‖f‖ ^ 2 = ‖ngeuProj H P f + (f - ngeuProj H P f)‖ ^ 2 := by rw [add_sub_cancel]
    _ = ‖ngeuProj H P f‖ ^ 2 + 2 * ⟪ngeuProj H P f, f - ngeuProj H P f⟫_ℝ +
          ‖f - ngeuProj H P f‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖ngeuProj H P f‖ ^ 2 + ‖f - ngeuProj H P f‖ ^ 2 := by
        rw [horth]; ring

/-- Orthogonal projection does not increase RKHS norm. -/
lemma norm_ngeuProj_le {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (f : H) :
    ‖ngeuProj H P f‖ ≤ ‖f‖ := by
  have hpyth := norm_sq_eq_ngeuProj_sq_add P f
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖f - ngeuProj H P f‖])

/-- Orthogonal projection strictly decreases RKHS norm outside `ngeuSpanSubmodule H P`. -/
lemma norm_ngeuProj_lt_of_notMem {N : ℕ} {P : Fin N → ProbabilityMeasure χ} {f : H}
    (hf : f ∉ ngeuSpanSubmodule H P) :
    ‖ngeuProj H P f‖ < ‖f‖ := by
  have hpyth := norm_sq_eq_ngeuProj_sq_add P f
  have hne : f - ngeuProj H P f ≠ 0 := by
    intro h0
    have heq : f = ngeuProj H P f := sub_eq_zero.mp h0
    exact hf (heq ▸ ngeuProj_mem H P f)
  have hpos : 0 < ‖f - ngeuProj H P f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

private lemma ngeuObjective_eq_eval_inner {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ)) (g : H) :
    ngeuObjective H W P g =
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
        (⟪g, rkhsMeanEmbedding H (P i : Measure χ)⟫_ℝ -
          ⟪g, rkhsMeanEmbedding H (P j : Measure χ)⟫_ℝ) ^ 2 * W i j := by
  simp only [ngeuObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_right_rkhsMeanEmbedding_eq_integral (hInt i),
    inner_right_rkhsMeanEmbedding_eq_integral (hInt j)]

private lemma mem_ngeuConstraint_iff_eval_inner {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ)) (m : ℝ) :
    {g : H | ngeuConstraint B P g = m} =
      {g : H | (fun i ↦ ⟪g, rkhsMeanEmbedding H (P i : Measure χ)⟫_ℝ) ∈
        {y : Fin N → ℝ | dotProduct y (B.mulVec y) = m}} := by
  ext g
  simp only [Set.mem_ofPred_eq, ngeuConstraint_def]
  have hy : (fun i ↦ ∫ x, g x ∂(P i : Measure χ)) =
      fun i ↦ ⟪g, rkhsMeanEmbedding H (P i : Measure χ)⟫_ℝ :=
    funext fun i ↦ (inner_right_rkhsMeanEmbedding_eq_integral (hInt i) g).symm
  rw [hy]

/-- **Theorem 1 (Projection Representer Repair, )**: any feasible constrained
minimizer `f` of the NGEU objective projects onto a minimizer
`f_star ∈ ngeuSpanSubmodule H P` with the same constraint value, the same objective value, and
norm at most `‖f‖`. -/
theorem exists_span_minimizer_of_isMinOn_ngeuObjective {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) {f : H} (hf_feas : ngeuConstraint B P f = m)
    (hmin : IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} f) :
    ∃ f_star ∈ ngeuSpanSubmodule H P,
      ngeuConstraint B P f_star = m ∧
      ngeuObjective H W P f_star = ngeuObjective H W P f ∧
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} f_star ∧
      ‖f_star‖ ≤ ‖f‖ := by
  let w : Fin N → H := fun i ↦ rkhsMeanEmbedding H (P i : Measure χ)
  let e : (Fin N → ℝ) → ℝ := fun y ↦
    ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else (y i - y j) ^ 2 * W i j
  let C : Set (Fin N → ℝ) := {y : Fin N → ℝ | dotProduct y (B.mulVec y) = m}
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
  have : CompleteSpace (Submodule.span ℝ (Set.range w)) := FiniteDimensional.completeSpace ℝ _
  have hC : {g : H | ngeuConstraint B P g = m} = {g : H | (fun i ↦ ⟪g, w i⟫_ℝ) ∈ C} :=
    mem_ngeuConstraint_iff_eval_inner B hInt m
  have hf_mem' : f ∈ {g : H | (fun i ↦ ⟪g, w i⟫_ℝ) ∈ C} := hC ▸ hf_feas
  have he_eq : ∀ g : H, e (fun i ↦ ⟪g, w i⟫_ℝ) = ngeuObjective H W P g := fun g ↦
    (ngeuObjective_eq_eval_inner W hInt g).symm
  have hmin' : IsMinOn (fun g : H ↦ e (fun i ↦ ⟪g, w i⟫_ℝ) + (fun _ : ℝ ↦ (0 : ℝ)) ‖g‖)
      {g : H | (fun i ↦ ⟪g, w i⟫_ℝ) ∈ C} f := by
    intro g hg
    change e (fun i ↦ ⟪f, w i⟫_ℝ) + 0 ≤ e (fun i ↦ ⟪g, w i⟫_ℝ) + 0
    rw [add_zero, add_zero, he_eq f, he_eq g]
    exact hmin (hC.symm ▸ hg)
  obtain ⟨hmem, _, hmin_star⟩ :=
    RKHS.starProjection_isMinOn_on w e C (fun _ ↦ 0) monotoneOn_const hf_mem' hmin'
  have hproj_mem : ngeuProj H P f ∈ ngeuSpanSubmodule H P := hmem
  have hproj_feas : ngeuConstraint B P (ngeuProj H P f) = m :=
    (ngeuConstraint_ngeuProj_eq B hInt f).trans hf_feas
  refine ⟨ngeuProj H P f, hproj_mem, hproj_feas, ngeuObjective_ngeuProj_eq W hInt f, ?_,
    norm_ngeuProj_le P f⟩
  intro g hg
  change ngeuObjective H W P (ngeuProj H P f) ≤ ngeuObjective H W P g
  have hle : e (fun i ↦ ⟪ngeuProj H P f, w i⟫_ℝ) + 0 ≤ e (fun i ↦ ⟪g, w i⟫_ℝ) + 0 :=
    hmin_star (hC ▸ hg)
  rwa [add_zero, add_zero, he_eq (ngeuProj H P f), he_eq g] at hle

/-- **Theorem 1 (Explicit coefficient representation)**: any feasible constrained minimizer
yields a minimizer of the form $\sum_{k=1}^N \alpha_k \mu(\mathbb{P}_k)$. -/
theorem exists_span_rep_of_isMinOn_ngeuObjective {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) {f : H} (hf_feas : ngeuConstraint B P f = m)
    (hmin : IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} f) :
    ∃ α : Fin N → ℝ,
      ngeuConstraint B P (ngeuSpanMap H P α) = m ∧
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} (ngeuSpanMap H P α) := by
  obtain ⟨f_star, hf_mem, hfeas, _, hmin_star, _⟩ :=
    exists_span_minimizer_of_isMinOn_ngeuObjective W B hInt m hf_feas hmin
  obtain ⟨α, rfl⟩ := (mem_ngeuSpanSubmodule_iff H P f_star).mp hf_mem
  exact ⟨α, hfeas, hmin_star⟩

/-- **Theorem 1 (Regularized Representer Theorem, cf. Muandet et al. 2012)**: when a strictly
increasing norm regularizer $\Omega(\|f\|_{\mathcal{H}})$ is added to the NGEU objective, every
constrained minimizer lies in `ngeuSpanSubmodule H P`. -/
theorem mem_ngeuSpanSubmodule_of_isMinOn_regNgeuObjective {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {Ω : ℝ → ℝ} (hΩ : StrictMonoOn Ω (Set.Ici 0)) (m : ℝ) {f : H}
    (hf_feas : ngeuConstraint B P f = m)
    (hmin : IsMinOn (fun g : H ↦ ngeuObjective H W P g + Ω ‖g‖)
      {g : H | ngeuConstraint B P g = m} f) :
    f ∈ ngeuSpanSubmodule H P := by
  let w : Fin N → H := fun i ↦ rkhsMeanEmbedding H (P i : Measure χ)
  let e : (Fin N → ℝ) → ℝ := fun y ↦
    ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else (y i - y j) ^ 2 * W i j
  let C : Set (Fin N → ℝ) := {y : Fin N → ℝ | dotProduct y (B.mulVec y) = m}
  have hC : {g : H | ngeuConstraint B P g = m} = {g : H | (fun i ↦ ⟪g, w i⟫_ℝ) ∈ C} :=
    mem_ngeuConstraint_iff_eval_inner B hInt m
  have hf_mem' : f ∈ {g : H | (fun i ↦ ⟪g, w i⟫_ℝ) ∈ C} := hC ▸ hf_feas
  have he_eq : ∀ g : H, e (fun i ↦ ⟪g, w i⟫_ℝ) = ngeuObjective H W P g := fun g ↦
    (ngeuObjective_eq_eval_inner W hInt g).symm
  have hmin' : IsMinOn (fun g : H ↦ e (fun i ↦ ⟪g, w i⟫_ℝ) + Ω ‖g‖)
      {g : H | (fun i ↦ ⟪g, w i⟫_ℝ) ∈ C} f := by
    intro g hg
    change e (fun i ↦ ⟪f, w i⟫_ℝ) + Ω ‖f‖ ≤ e (fun i ↦ ⟪g, w i⟫_ℝ) + Ω ‖g‖
    rw [he_eq f, he_eq g]
    exact hmin (hC.symm ▸ hg)
  exact RKHS.mem_span_of_isMinOn_on_strictMono w e C Ω hΩ hf_mem' hmin'

end NGEUCriterionAndRepresenter

section MatrixReduction

variable {χ : Type*} [MeasurableSpace χ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H χ ℝ]

/-- Expectational evaluation of $f_{\boldsymbol{\alpha}} = \sum_k \alpha_k \mu(\mathbb{P}_k)$
equals $(\mathbf{K}\boldsymbol{\alpha})_i = (\mathbf{K}^T\boldsymbol{\alpha})_i$ (Eq. (12)). -/
lemma integral_ngeuSpanMap_eq {N : ℕ} {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (α : Fin N → ℝ) (i : Fin N) :
    (∫ x, (ngeuSpanMap H P α) x ∂(P i : Measure χ)) =
      ((secondLevelKernelMatrix H P)ᵀ.mulVec α) i := by
  rw [← inner_rkhsMeanEmbedding_eq_integral (hInt i), ngeuSpanMap_def, inner_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, secondLevelKernelMatrix_apply,
    secondLevelKernel_def, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- NGEU objective evaluated on $f_{\boldsymbol{\alpha}}$ equals $2\,\boldsymbol{\alpha}^T
\mathbf{K} \mathbf{L} \mathbf{K}^T \boldsymbol{\alpha}$. -/
lemma ngeuObjective_ngeuSpanMap_eq {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (α : Fin N → ℝ) :
    ngeuObjective H W P (ngeuSpanMap H P α) =
      2 * kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) α := by
  rw [ngeuObjective_def]
  simp_rw [integral_ngeuSpanMap_eq hInt α]
  rw [sum_ne_sq_mul_eq_two_mul_dotProduct_lapMatrix hW, dotProduct_mulVec_sandwich,
    kernelQuadObjective_def]

/-- NGEU constraint evaluated on $f_{\boldsymbol{\alpha}}$ equals $\boldsymbol{\alpha}^T
\mathbf{K} \mathbf{B} \mathbf{K}^T \boldsymbol{\alpha}$. -/
lemma ngeuConstraint_ngeuSpanMap_eq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (α : Fin N → ℝ) :
    ngeuConstraint B P (ngeuSpanMap H P α) =
      kernelQuadObjective (secondLevelKernelMatrix H P) B α := by
  rw [ngeuConstraint_def]
  simp_rw [integral_ngeuSpanMap_eq hInt α]
  rw [dotProduct_mulVec_sandwich, kernelQuadObjective_def]

/-- Squared RKHS norm of $f_{\boldsymbol{\alpha}}$ equals $\boldsymbol{\alpha}^T \mathbf{K}
\boldsymbol{\alpha}$. -/
lemma norm_sq_ngeuSpanMap_eq {N : ℕ} (P : Fin N → ProbabilityMeasure χ) (α : Fin N → ℝ) :
    ‖ngeuSpanMap H P α‖ ^ 2 = kernelNormQuad (secondLevelKernelMatrix H P) α := by
  rw [← real_inner_self_eq_norm_sq, ngeuSpanMap_def, sum_inner]
  simp only [kernelNormQuad_def, dotProduct, Matrix.mulVec, secondLevelKernelMatrix_apply,
    secondLevelKernel_def, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Theorem 1 (Minimal-norm Representer Theorem, )**: if `f` is a feasible
minimizer of `ngeuObjective H W P` and has minimal RKHS norm among all feasible minimizers,
then `f ∈ ngeuSpanSubmodule H P`. -/
theorem mem_ngeuSpanSubmodule_of_isMinNorm_ngeuObjective {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) {f : H} (hf_feas : ngeuConstraint B P f = m)
    (hmin : IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} f)
    (hminNorm : ∀ g : H, ngeuConstraint B P g = m →
      IsMinOn (ngeuObjective H W P) {h : H | ngeuConstraint B P h = m} g → ‖f‖ ≤ ‖g‖) :
    f ∈ ngeuSpanSubmodule H P := by
  by_contra hnot
  have hproj_feas : ngeuConstraint B P (ngeuProj H P f) = m := by
    rw [ngeuConstraint_ngeuProj_eq B hInt f, hf_feas]
  have hproj_min :
      IsMinOn (ngeuObjective H W P) {h : H | ngeuConstraint B P h = m} (ngeuProj H P f) := by
    intro g hg
    change ngeuObjective H W P (ngeuProj H P f) ≤ ngeuObjective H W P g
    rw [ngeuObjective_ngeuProj_eq W hInt f]
    exact hmin hg
  have hle : ‖f‖ ≤ ‖ngeuProj H P f‖ := hminNorm (ngeuProj H P f) hproj_feas hproj_min
  have hlt : ‖ngeuProj H P f‖ < ‖f‖ := norm_ngeuProj_lt_of_notMem hnot
  linarith

/-- **Theorem 2**: for any constraint matrix `B` (in particular
`B = weightedLapMatrix Wp` or `B = 1`), $\boldsymbol{\alpha}$ minimizes
$\boldsymbol{\alpha}^T \mathbf{K} \mathbf{L} \mathbf{K}^T \boldsymbol{\alpha}$ subject to
$\boldsymbol{\alpha}^T \mathbf{K} \mathbf{B} \mathbf{K}^T \boldsymbol{\alpha} = m$ if and only
if $f_{\boldsymbol{\alpha}} = \sum_k \alpha_k \mu(\mathbb{P}_k)$ minimizes `ngeuObjective H W P`
subject to `ngeuConstraint B P f = m`. -/
theorem ngeu_criterion_equiv_matrix_opti {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    (B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) (α : Fin N → ℝ) :
    IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelQuadObjective (secondLevelKernelMatrix H P) B β = m} α ↔
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} (ngeuSpanMap H P α) := by
  constructor
  · intro hα g hg
    change ngeuObjective H W P (ngeuSpanMap H P α) ≤ ngeuObjective H W P g
    obtain ⟨β, hβ_eq⟩ := (mem_ngeuSpanSubmodule_iff H P (ngeuProj H P g)).mp (ngeuProj_mem H P g)
    have hβ_feas : kernelQuadObjective (secondLevelKernelMatrix H P) B β = m := by
      rw [← ngeuConstraint_ngeuSpanMap_eq B hInt β, ← hβ_eq,
        ngeuConstraint_ngeuProj_eq B hInt g]
      exact hg
    have hle : kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) α ≤
        kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) β :=
      hα hβ_feas
    rw [← ngeuObjective_ngeuProj_eq W hInt g, hβ_eq, ngeuObjective_ngeuSpanMap_eq hW hInt α,
      ngeuObjective_ngeuSpanMap_eq hW hInt β]
    linarith
  · intro hf β hβ_feas
    change kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) α ≤
      kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) β
    have hfeas : ngeuConstraint B P (ngeuSpanMap H P β) = m := by
      rw [ngeuConstraint_ngeuSpanMap_eq B hInt β]
      exact hβ_feas
    have hle : ngeuObjective H W P (ngeuSpanMap H P α) ≤
        ngeuObjective H W P (ngeuSpanMap H P β) := hf hfeas
    rw [ngeuObjective_ngeuSpanMap_eq hW hInt α, ngeuObjective_ngeuSpanMap_eq hW hInt β] at hle
    linarith

/-- **Theorem 2 (Feasible-minimizer form, )**: joint equivalence of
feasibility and minimality between `\eqref{Eq:finalopti}` and `\eqref{equ:NGEU2}` for any
constraint matrix `B`. -/
theorem ngeu_feasible_isMinOn_equiv_matrix_opti {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) (B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) (α : Fin N → ℝ) :
    (kernelQuadObjective (secondLevelKernelMatrix H P) B α = m ∧
      IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelQuadObjective (secondLevelKernelMatrix H P) B β = m} α) ↔
    (ngeuConstraint B P (ngeuSpanMap H P α) = m ∧
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m}
        (ngeuSpanMap H P α)) := by
  rw [ngeuConstraint_ngeuSpanMap_eq B hInt α, ngeu_criterion_equiv_matrix_opti hW B hInt m α]

/-- **Theorem 2 (Penalty-Laplacian branch, )**: specialization of
`ngeu_criterion_equiv_matrix_opti` to the penalty graph Laplacian $\mathbf{L}^p =
\mathrm{weightedLapMatrix}(\mathbf{W}^p)$. -/
theorem ngeu_criterion_equiv_penaltyLap_opti {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) (Wp : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) (α : Fin N → ℝ) :
    IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ |
          kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix Wp) β = m} α ↔
      IsMinOn (ngeuObjective H W P)
        {g : H | ngeuConstraint (weightedLapMatrix Wp) P g = m} (ngeuSpanMap H P α) :=
  ngeu_criterion_equiv_matrix_opti hW (weightedLapMatrix Wp) hInt m α

/-- **Theorem 2 (Identity-constraint branch, )**: specialization of
`ngeu_criterion_equiv_matrix_opti` to $\mathbf{B} = \mathbf{I}$, where `ngeuConstraint 1 P g`
corresponds to $\boldsymbol{\alpha}^T \mathbf{K}\mathbf{K}^T \boldsymbol{\alpha} = m$. -/
theorem ngeu_criterion_equiv_identity_opti {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) (α : Fin N → ℝ) :
    IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelQuadObjective (secondLevelKernelMatrix H P) 1 β = m} α ↔
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint 1 P g = m} (ngeuSpanMap H P α) :=
  ngeu_criterion_equiv_matrix_opti hW 1 hInt m α

/-- **Theorem 2 (RKHS-norm branch on $\mathrm{span}\{\mu(\mathbb{P}_k)\}$)**: minimizing
`ngeuObjective H W P` over `{f ∈ ngeuSpanSubmodule H P | ‖f‖ ^ 2 = m}` is equivalent to
minimizing $\boldsymbol{\alpha}^T \mathbf{K} \mathbf{L} \mathbf{K}^T \boldsymbol{\alpha}$ subject
to $\boldsymbol{\alpha}^T \mathbf{K} \boldsymbol{\alpha} = m$. -/
theorem ngeu_criterion_equiv_rkhsNorm_span_opti {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) (α : Fin N → ℝ) :
    IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelNormQuad (secondLevelKernelMatrix H P) β = m} α ↔
      IsMinOn (ngeuObjective H W P)
        {g : H | g ∈ ngeuSpanSubmodule H P ∧ ‖g‖ ^ 2 = m} (ngeuSpanMap H P α) := by
  constructor
  · intro hα g ⟨hg_mem, hg_norm⟩
    change ngeuObjective H W P (ngeuSpanMap H P α) ≤ ngeuObjective H W P g
    obtain ⟨β, rfl⟩ := (mem_ngeuSpanSubmodule_iff H P g).mp hg_mem
    have hβ_feas : kernelNormQuad (secondLevelKernelMatrix H P) β = m := by
      rw [← norm_sq_ngeuSpanMap_eq P β]
      exact hg_norm
    have hle : kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) α ≤
        kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) β :=
      hα hβ_feas
    rw [ngeuObjective_ngeuSpanMap_eq hW hInt α, ngeuObjective_ngeuSpanMap_eq hW hInt β]
    linarith
  · intro hf β hβ_feas
    change kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) α ≤
      kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W) β
    have hfeas : ngeuSpanMap H P β ∈ ngeuSpanSubmodule H P ∧ ‖ngeuSpanMap H P β‖ ^ 2 = m := by
      refine ⟨(mem_ngeuSpanSubmodule_iff H P _).mpr ⟨β, rfl⟩, ?_⟩
      rw [norm_sq_ngeuSpanMap_eq P β]
      exact hβ_feas
    have hle : ngeuObjective H W P (ngeuSpanMap H P α) ≤
        ngeuObjective H W P (ngeuSpanMap H P β) := hf hfeas
    rw [ngeuObjective_ngeuSpanMap_eq hW hInt α, ngeuObjective_ngeuSpanMap_eq hW hInt β] at hle
    linarith

/-- **Theorem 2 (Feasible-minimizer RKHS-norm branch on $\mathrm{span}\{\mu(\mathbb{P}_k)\}$)**:
joint equivalence of feasibility and minimality between the $\boldsymbol{\alpha}^T \mathbf{K}
\boldsymbol{\alpha} = m$ matrix problem and `ngeuObjective H W P` over
`{g ∈ ngeuSpanSubmodule H P | ‖g‖ ^ 2 = m}`. -/
theorem ngeu_feasible_isMinOn_equiv_rkhsNorm_span_opti {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W.IsSymm) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) (α : Fin N → ℝ) :
    (kernelNormQuad (secondLevelKernelMatrix H P) α = m ∧
      IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelNormQuad (secondLevelKernelMatrix H P) β = m} α) ↔
    ((ngeuSpanMap H P α ∈ ngeuSpanSubmodule H P ∧ ‖ngeuSpanMap H P α‖ ^ 2 = m) ∧
      IsMinOn (ngeuObjective H W P) {g : H | g ∈ ngeuSpanSubmodule H P ∧ ‖g‖ ^ 2 = m}
        (ngeuSpanMap H P α)) := by
  have hmem : ngeuSpanMap H P α ∈ ngeuSpanSubmodule H P :=
    (mem_ngeuSpanSubmodule_iff H P _).mpr ⟨α, rfl⟩
  rw [norm_sq_ngeuSpanMap_eq P α, ngeu_criterion_equiv_rkhsNorm_span_opti hW hInt m α]
  simp [hmem]

/-- **Theorem 2 (Existential equivalence, )**: the matrix problem
`\eqref{Eq:finalopti}` admits a feasible minimizer $\boldsymbol{\alpha} \in \mathbb{R}^N$ if and
only if the functional NGEU problem `\eqref{equ:NGEU2}` admits a feasible minimizer $f \in
\mathcal{H}$. -/
theorem exists_isMinOn_ngeuObjective_iff_exists_isMinOn_matrix_opti
    {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    (B : Matrix (Fin N) (Fin N) ℝ) {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) :
    (∃ α : Fin N → ℝ,
      kernelQuadObjective (secondLevelKernelMatrix H P) B α = m ∧
      IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelQuadObjective (secondLevelKernelMatrix H P) B β = m} α) ↔
    (∃ f : H, ngeuConstraint B P f = m ∧
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} f) := by
  constructor
  · rintro ⟨α, hfeas, hmin⟩
    exact ⟨ngeuSpanMap H P α,
      (ngeu_feasible_isMinOn_equiv_matrix_opti hW B hInt m α).mp ⟨hfeas, hmin⟩⟩
  · rintro ⟨f, hfeas, hmin⟩
    obtain ⟨α, hα_feas, hα_min⟩ :=
      exists_span_rep_of_isMinOn_ngeuObjective W B hInt m hfeas hmin
    exact ⟨α, (ngeu_feasible_isMinOn_equiv_matrix_opti hW B hInt m α).mpr ⟨hα_feas, hα_min⟩⟩

/-- **Theorem 2 (Existential RKHS-norm equivalence on $\mathrm{span}\{\mu(\mathbb{P}_k)\}$)**:
the RKHS-norm matrix problem admits a feasible minimizer $\boldsymbol{\alpha} \in \mathbb{R}^N$ if
and only if `ngeuObjective H W P` admits a feasible minimizer on
`{g ∈ ngeuSpanSubmodule H P | ‖g‖ ^ 2 = m}`. -/
theorem exists_isMinOn_ngeuObjective_iff_exists_isMinOn_rkhsNorm_span_opti
    {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (m : ℝ) :
    (∃ α : Fin N → ℝ,
      kernelNormQuad (secondLevelKernelMatrix H P) α = m ∧
      IsMinOn (kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W))
        {β : Fin N → ℝ | kernelNormQuad (secondLevelKernelMatrix H P) β = m} α) ↔
    (∃ f : H, (f ∈ ngeuSpanSubmodule H P ∧ ‖f‖ ^ 2 = m) ∧
      IsMinOn (ngeuObjective H W P)
        {g : H | g ∈ ngeuSpanSubmodule H P ∧ ‖g‖ ^ 2 = m} f) := by
  constructor
  · rintro ⟨α, hfeas, hmin⟩
    exact ⟨ngeuSpanMap H P α,
      (ngeu_feasible_isMinOn_equiv_rkhsNorm_span_opti hW hInt m α).mp ⟨hfeas, hmin⟩⟩
  · rintro ⟨f, ⟨hf_mem, hf_norm⟩, hmin⟩
    obtain ⟨α, rfl⟩ := (mem_ngeuSpanSubmodule_iff H P f).mp hf_mem
    exact ⟨α, (ngeu_feasible_isMinOn_equiv_rkhsNorm_span_opti hW hInt m α).mpr
      ⟨⟨hf_mem, hf_norm⟩, hmin⟩⟩

/-- **Theorem 2 (Dirac extreme-case reduction to Kernel GE, line 743)**: when
$\mathbb{P}_i = \delta_{\mathbf{x}_i}$, the second-level kernel matrix reduces to
$(\mathbf{K}^{GE})_{ij} = k(\mathbf{x}_i, \mathbf{x}_j)$, the NGEU objective and constraint on
$f_{\boldsymbol{\alpha}}$ match the Kernel GE quadratic forms, $\|f_{\boldsymbol{\alpha}}\|^2 =
\boldsymbol{\alpha}^T \mathbf{K}^{GE} \boldsymbol{\alpha}$, and constrained NGEU minimization
is equivalent to constrained Kernel GE minimization. -/
theorem ngeu_criterion_dirac_eq_kernelGE {N : ℕ} [MeasurableSingletonClass χ]
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) (B : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → χ) (m : ℝ) (α : Fin N → ℝ) :
    let P : Fin N → ProbabilityMeasure χ := fun i ↦ ⟨Measure.dirac (x i), inferInstance⟩
    let K_GE : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1
    ngeuObjective H W P (ngeuSpanMap H P α) =
        2 * kernelQuadObjective K_GE (weightedLapMatrix W) α ∧
      ngeuConstraint B P (ngeuSpanMap H P α) = kernelQuadObjective K_GE B α ∧
      ‖ngeuSpanMap H P α‖ ^ 2 = kernelNormQuad K_GE α ∧
      (IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} (ngeuSpanMap H P α) ↔
        IsMinOn (kernelQuadObjective K_GE (weightedLapMatrix W))
          {β : Fin N → ℝ | kernelQuadObjective K_GE B β = m} α) := by
  intro P K_GE
  have hInt : ∀ i, Integrable (fun z ↦ RKHS.kerFun H z 1) (P i : Measure χ) :=
    fun i ↦ integrable_dirac eNorm_lt_top
  have hK : secondLevelKernelMatrix H P = K_GE := secondLevelKernelMatrix_dirac H x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ngeuObjective_ngeuSpanMap_eq hW hInt α, hK]
  · rw [ngeuConstraint_ngeuSpanMap_eq B hInt α, hK]
  · rw [norm_sq_ngeuSpanMap_eq P α, hK]
  · rw [← ngeu_criterion_equiv_matrix_opti hW B hInt m α, hK]

/-- **Theorem 2 (Generalized eigenvalue characterization, `\eqref{Eq:EigGEkernel}`, line 741)**:
for symmetric `W`, positive semidefinite `B`, and `0 < m`, a feasible span vector
$f_{\boldsymbol{\alpha}} = \sum_k \alpha_k \mu(\mathbb{P}_k)$ minimizes `ngeuObjective H W P` on
`{g | ngeuConstraint B P g = m}` if and only if $\boldsymbol{\alpha}$ is a generalized eigenvector
of $(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K}\mathbf{B}\mathbf{K}^T)$ with eigenvalue
$\rho$ such that $\mathbf{K}\mathbf{L}\mathbf{K}^T - \rho\,\mathbf{K}\mathbf{B}\mathbf{K}^T$ is
positive semidefinite. -/
theorem ngeu_feasible_isMinOn_iff_isGenEigenvec_posSemidef
    {N : ℕ} {W B : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) (hB : B.PosSemidef)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {m : ℝ} (hm : 0 < m) {α : Fin N → ℝ}
    (hfeas : ngeuConstraint B P (ngeuSpanMap H P α) = m) :
    let K := secondLevelKernelMatrix H P
    IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} (ngeuSpanMap H P α) ↔
      ∃ ρ : ℝ,
        IsGenEigenvec (K * weightedLapMatrix W * Kᵀ) (K * B * Kᵀ) ρ α ∧
          ((K * weightedLapMatrix W * Kᵀ) - ρ • (K * B * Kᵀ)).PosSemidef := by
  intro K
  have hα : kernelQuadObjective K B α = m := by
    rw [← ngeuConstraint_ngeuSpanMap_eq B hInt α]
    exact hfeas
  rw [← ngeu_criterion_equiv_matrix_opti hW B hInt m α]
  exact isMinOn_kernelQuadObjective_iff_isGenEigenvec_posSemidef
    (weightedLapMatrix_isSymm hW) hB K hm hα

/-- **Theorem 2 (RKHS-norm generalized eigenvalue characterization, `\eqref{Eq:EigGEkernel}`)**:
for symmetric `W`, `0 < m`, and feasible `‖f_α‖ ^ 2 = m`, $f_{\boldsymbol{\alpha}}$ minimizes
`ngeuObjective H W P` over `{g ∈ ngeuSpanSubmodule H P | ‖g‖ ^ 2 = m}` if and only if
$\boldsymbol{\alpha}$ is a generalized eigenvector of $(\mathbf{K}\mathbf{L}\mathbf{K}^T,
\mathbf{K})$ with eigenvalue $\rho$ such that $\mathbf{K}\mathbf{L}\mathbf{K}^T -
\rho\,\mathbf{K}$ is positive semidefinite. -/
theorem ngeu_rkhsNorm_span_feasible_isMinOn_iff_isGenEigenvec_posSemidef
    {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {m : ℝ} (hm : 0 < m) {α : Fin N → ℝ}
    (hfeas : ‖ngeuSpanMap H P α‖ ^ 2 = m) :
    let K := secondLevelKernelMatrix H P
    IsMinOn (ngeuObjective H W P) {g : H | g ∈ ngeuSpanSubmodule H P ∧ ‖g‖ ^ 2 = m}
        (ngeuSpanMap H P α) ↔
      ∃ ρ : ℝ,
        IsGenEigenvec (K * weightedLapMatrix W * Kᵀ) K ρ α ∧
          ((K * weightedLapMatrix W * Kᵀ) - ρ • K).PosSemidef := by
  intro K
  have hα : kernelNormQuad K α = m := by
    rw [← norm_sq_ngeuSpanMap_eq P α]
    exact hfeas
  rw [← ngeu_criterion_equiv_rkhsNorm_span_opti hW hInt m α]
  exact isMinOn_kernelNorm_iff_isGenEigenvec_posSemidef
    (weightedLapMatrix_isSymm hW) (posSemidef_secondLevelKernelMatrix H P) hm hα

private lemma gram_ngeuSpanMap_cols_eq {N d : ℕ} (P : Fin N → ProbabilityMeasure χ)
    (V : Matrix (Fin N) (Fin d) ℝ) :
    Matrix.gram ℝ (fun k : Fin d ↦ ngeuSpanMap H P (V.col k)) =
      Vᵀ * secondLevelKernelMatrix H P * V := by
  ext k l
  rw [Matrix.gram_apply, ngeuSpanMap_def, ngeuSpanMap_def, sum_inner]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply,
    secondLevelKernelMatrix_apply, secondLevelKernel_def, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma orthonormal_ngeuSpanMap_cols_iff {N d : ℕ} (P : Fin N → ProbabilityMeasure χ)
    (V : Matrix (Fin N) (Fin d) ℝ) :
    Orthonormal ℝ (fun k : Fin d ↦ ngeuSpanMap H P (V.col k)) ↔
      Vᵀ * secondLevelKernelMatrix H P * V = 1 := by
  rw [← Matrix.gram_eq_one_iff_orthonormal, gram_ngeuSpanMap_cols_eq]

private lemma sum_ngeuObjective_ngeuSpanMap_cols_eq {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (V : Matrix (Fin N) (Fin d) ℝ) :
    (∑ k : Fin d, ngeuObjective H W P (ngeuSpanMap H P (V.col k))) =
      2 * ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
        (V.col k) := by
  simp only [ngeuObjective_ngeuSpanMap_eq hW hInt, Finset.mul_sum]

private lemma trace_ngeu_feasible_span_eq {N d : ℕ}
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (B : Matrix (Fin N) (Fin N) ℝ) (V : Matrix (Fin N) (Fin d) ℝ) :
    (Matrix.of fun i (k : Fin d) ↦
        ∫ x, (ngeuSpanMap H P (V.col k)) x ∂(P i : Measure χ))ᵀ * B *
      (Matrix.of fun i (k : Fin d) ↦
        ∫ x, (ngeuSpanMap H P (V.col k)) x ∂(P i : Measure χ)) =
      Vᵀ * (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ) * V := by
  have hY : (Matrix.of fun i (k : Fin d) ↦
      ∫ x, (ngeuSpanMap H P (V.col k)) x ∂(P i : Measure χ)) =
      (secondLevelKernelMatrix H P)ᵀ * V := by
    ext i k
    simp only [Matrix.of_apply, integral_ngeuSpanMap_eq hInt (V.col k) i, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Matrix.col_apply]
  rw [hY]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma trace_ngeu_le_of_isMinOn_matrix {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) (B : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {V₀ : Matrix (Fin N) (Fin d) ℝ}
    (hV₀_min : IsMinOn
      (fun V : Matrix (Fin N) (Fin d) ℝ ↦
        ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
          (V.col k))
      {V | Vᵀ * (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ) * V = 1}
      V₀) :
    IsMinOn (fun f : Fin d → H ↦ ∑ k : Fin d, ngeuObjective H W P (f k))
      {f : Fin d → H |
        (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ))ᵀ * B *
          (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ)) = 1}
      (fun k ↦ ngeuSpanMap H P (V₀.col k)) := by
  intro f hf
  change (∑ k : Fin d, ngeuObjective H W P (ngeuSpanMap H P (V₀.col k))) ≤
    ∑ k : Fin d, ngeuObjective H W P (f k)
  choose β hβ using fun k : Fin d ↦
    (mem_ngeuSpanSubmodule_iff H P (ngeuProj H P (f k))).mp (ngeuProj_mem H P (f k))
  let V : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ β k i
  have hcol : ∀ k : Fin d, ngeuProj H P (f k) = ngeuSpanMap H P (V.col k) := fun k ↦ by
    have hVc : V.col k = β k := rfl
    rw [hVc, hβ k]
  have hY_eq : (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ)) =
      Matrix.of fun i (k : Fin d) ↦
        ∫ x, (ngeuSpanMap H P (V.col k)) x ∂(P i : Measure χ) := by
    ext i k
    simp only [Matrix.of_apply, ← hcol k, integral_ngeuProj_eq hInt (f k) i]
  have hV_feas :
      V ∈ {M : Matrix (Fin N) (Fin d) ℝ |
        Mᵀ * (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ) * M = 1} := by
    change Vᵀ * (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ) * V = 1
    rw [← trace_ngeu_feasible_span_eq hInt B V, ← hY_eq]
    exact hf
  have hle :
      ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
        (V₀.col k) ≤
      ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
        (V.col k) := hV₀_min hV_feas
  have hf_obj : (∑ k : Fin d, ngeuObjective H W P (f k)) =
      2 * ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
        (V.col k) := by
    calc (∑ k : Fin d, ngeuObjective H W P (f k))
        = ∑ k : Fin d, ngeuObjective H W P (ngeuProj H P (f k)) :=
            Finset.sum_congr rfl fun k _ ↦ (ngeuObjective_ngeuProj_eq W hInt (f k)).symm
      _ = ∑ k : Fin d, ngeuObjective H W P (ngeuSpanMap H P (V.col k)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]
      _ = _ := sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V
  rw [sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V₀, hf_obj]
  linarith

private lemma trace_ngeu_rkhsNorm_le_of_isMinOn_matrix {N d : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {V₀ : Matrix (Fin N) (Fin d) ℝ}
    (hV₀_min : IsMinOn
      (fun V : Matrix (Fin N) (Fin d) ℝ ↦
        ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
          (V.col k))
      {V | Vᵀ * secondLevelKernelMatrix H P * V = 1} V₀) :
    IsMinOn (fun f : Fin d → H ↦ ∑ k : Fin d, ngeuObjective H W P (f k))
      {f : Fin d → H | (∀ k : Fin d, f k ∈ ngeuSpanSubmodule H P) ∧ Orthonormal ℝ f}
      (fun k ↦ ngeuSpanMap H P (V₀.col k)) := by
  rintro f ⟨hf_mem, hf_orth⟩
  change (∑ k : Fin d, ngeuObjective H W P (ngeuSpanMap H P (V₀.col k))) ≤
    ∑ k : Fin d, ngeuObjective H W P (f k)
  choose β hβ using fun k : Fin d ↦ (mem_ngeuSpanSubmodule_iff H P (f k)).mp (hf_mem k)
  let V : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ β k i
  have hf_eq : f = fun k : Fin d ↦ ngeuSpanMap H P (V.col k) := funext fun k ↦ by
    have hVc : V.col k = β k := rfl
    rw [hVc, hβ k]
  have hV_feas : V ∈ {M : Matrix (Fin N) (Fin d) ℝ | Mᵀ * secondLevelKernelMatrix H P * M = 1} :=
    (orthonormal_ngeuSpanMap_cols_iff P V).mp (hf_eq ▸ hf_orth)
  have hle :
      ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
        (V₀.col k) ≤
      ∑ k : Fin d, kernelQuadObjective (secondLevelKernelMatrix H P) (weightedLapMatrix W)
        (V.col k) := hV₀_min hV_feas
  rw [sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V₀, hf_eq,
    sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V]
  linarith

/-- **Multi-dimensional ($d \ge 1$) NGEU trace minimization** (Theorem 2 ,
line 667 & line 741): given a $(\mathbf{K}\mathbf{B}\mathbf{K}^T)$-orthonormal generalized
eigenbasis `U` of $(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K}\mathbf{B}\mathbf{K}^T)$ with
monotone eigenvalues `eig`, the span functions $f_{0,k} = \sum_i (\mathbf{V}_0)_{ik}
\mu(\mathbb{P}_i)$ formed from the top-$d$ columns satisfy the matrix constraint
$\mathbf{Y}^T \mathbf{B} \mathbf{Y} = \mathbf{I}_d$, attain total NGEU objective
$2 \sum_{k=1}^d \rho_{0,k}$, and globally minimize $\sum_{k=1}^d J_{\mathrm{NGEU}}(f_k)$ over all
$f : \mathrm{Fin}\, d \to \mathcal{H}$ satisfying $\mathbf{Y}^T \mathbf{B} \mathbf{Y} =
\mathbf{I}_d$. -/
theorem isMinOn_trace_ngeu_of_isGenEigenBasis {N d : ℕ} (hd : d ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm) (B : Matrix (Fin N) (Fin N) ℝ)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {U : Matrix (Fin N) (Fin N) ℝ} {eig : Fin N → ℝ}
    (hU : IsGenEigenMatrix
      (secondLevelKernelMatrix H P * weightedLapMatrix W * (secondLevelKernelMatrix H P)ᵀ)
      (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ) eig U)
    (hU_orth : Uᵀ * (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ) * U = 1)
    (heig : Monotone eig) :
    let K := secondLevelKernelMatrix H P
    let L := weightedLapMatrix W
    let V₀ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ U i (Fin.castLE hd k)
    let ρ₀ : Fin d → ℝ := fun k ↦ eig (Fin.castLE hd k)
    let f₀ : Fin d → H := fun k ↦ ngeuSpanMap H P (V₀.col k)
    IsGenEigenMatrix (K * L * Kᵀ) (K * B * Kᵀ) ρ₀ V₀ ∧
      (Matrix.of fun i (k : Fin d) ↦ ∫ x, f₀ k x ∂(P i : Measure χ))ᵀ * B *
        (Matrix.of fun i (k : Fin d) ↦ ∫ x, f₀ k x ∂(P i : Measure χ)) = 1 ∧
      (∑ k : Fin d, ngeuObjective H W P (f₀ k)) = 2 * ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun f : Fin d → H ↦ ∑ k : Fin d, ngeuObjective H W P (f k))
        {f : Fin d → H |
          (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ))ᵀ * B *
            (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ)) = 1}
        f₀ := by
  intro K L V₀ ρ₀ f₀
  obtain ⟨hV₀, hV₀_orth, hV₀_sum, hV₀_min⟩ :=
    isMinOn_trace_kernelQuad_of_isGenEigenBasis hd K hU hU_orth heig
  refine ⟨hV₀, ?_, ?_, trace_ngeu_le_of_isMinOn_matrix hW B hInt hV₀_min⟩
  · change (Matrix.of fun i (k : Fin d) ↦
        ∫ x, (ngeuSpanMap H P (V₀.col k)) x ∂(P i : Measure χ))ᵀ * B *
        (Matrix.of fun i (k : Fin d) ↦
          ∫ x, (ngeuSpanMap H P (V₀.col k)) x ∂(P i : Measure χ)) = 1
    rw [trace_ngeu_feasible_span_eq hInt B V₀, hV₀_orth]
  · rw [sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V₀, hV₀_sum]

/-- **Multi-dimensional ($d \ge 1$) NGEU RKHS-norm trace minimization** (Theorem 2
, RKHS-orthonormal branch): given a $\mathbf{K}$-orthonormal generalized
eigenbasis `U` of $(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K})$ with monotone eigenvalues
`eig`, the top-$d$ span functions $f_{0,k} = \sum_i (\mathbf{V}_0)_{ik} \mu(\mathbb{P}_i)$ form an
orthonormal family in $\mathcal{H}$, attain total NGEU objective $2 \sum_{k=1}^d \rho_{0,k}$, and
globally minimize $\sum_{k=1}^d J_{\mathrm{NGEU}}(f_k)$ over all orthonormal families
$f : \mathrm{Fin}\, d \to \mathrm{span}\{\mu(\mathbb{P}_i)\}$. -/
theorem isMinOn_trace_ngeu_rkhsNorm_span_of_isGenEigenBasis {N d : ℕ} (hd : d ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    {U : Matrix (Fin N) (Fin N) ℝ} {eig : Fin N → ℝ}
    (hU : IsGenEigenMatrix
      (secondLevelKernelMatrix H P * weightedLapMatrix W * (secondLevelKernelMatrix H P)ᵀ)
      (secondLevelKernelMatrix H P) eig U)
    (hU_orth : Uᵀ * secondLevelKernelMatrix H P * U = 1)
    (heig : Monotone eig) :
    let K := secondLevelKernelMatrix H P
    let L := weightedLapMatrix W
    let V₀ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun i (k : Fin d) ↦ U i (Fin.castLE hd k)
    let ρ₀ : Fin d → ℝ := fun k ↦ eig (Fin.castLE hd k)
    let f₀ : Fin d → H := fun k ↦ ngeuSpanMap H P (V₀.col k)
    IsGenEigenMatrix (K * L * Kᵀ) K ρ₀ V₀ ∧
      Orthonormal ℝ f₀ ∧
      (∑ k : Fin d, ngeuObjective H W P (f₀ k)) = 2 * ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun f : Fin d → H ↦ ∑ k : Fin d, ngeuObjective H W P (f k))
        {f : Fin d → H | (∀ k : Fin d, f k ∈ ngeuSpanSubmodule H P) ∧ Orthonormal ℝ f}
        f₀ := by
  intro K L V₀ ρ₀ f₀
  obtain ⟨hV₀, hV₀_orth, hV₀_sum, hV₀_min⟩ :=
    isMinOn_trace_kernelNorm_of_isGenEigenBasis hd hU hU_orth heig
  refine ⟨hV₀, (orthonormal_ngeuSpanMap_cols_iff P V₀).mpr hV₀_orth, ?_,
    trace_ngeu_rkhsNorm_le_of_isMinOn_matrix hW hInt hV₀_min⟩
  rw [sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V₀, hV₀_sum]

/-- **Existence of a global 1-D NGEU minimizer** (Theorem 2 , line 741):
when `0 < N`, `W` is symmetric, `(K * B * Kᵀ).PosDef`, and `0 < m`, there exists a generalized
eigenpair `(α, ρ)` of $(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K}\mathbf{B}\mathbf{K}^T)$
such that $f_{\boldsymbol{\alpha}} = \sum_k \alpha_k \mu(\mathbb{P}_k)$ satisfies
`ngeuConstraint B P f_α = m`, $(\mathbf{K}\mathbf{L}\mathbf{K}^T -
\rho\,\mathbf{K}\mathbf{B}\mathbf{K}^T) \succeq 0$, and $f_{\boldsymbol{\alpha}}$ globally
minimizes `ngeuObjective H W P` over `{g : H | ngeuConstraint B P g = m}`. -/
theorem exists_isMinOn_ngeuObjective_of_posDef {N : ℕ} (hN : 0 < N)
    {W B : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (hKBK : (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ).PosDef)
    {m : ℝ} (hm : 0 < m) :
    let K := secondLevelKernelMatrix H P
    let L := weightedLapMatrix W
    ∃ (α : Fin N → ℝ) (ρ : ℝ),
      ngeuConstraint B P (ngeuSpanMap H P α) = m ∧
      IsGenEigenvec (K * L * Kᵀ) (K * B * Kᵀ) ρ α ∧
      ((K * L * Kᵀ) - ρ • (K * B * Kᵀ)).PosSemidef ∧
      IsMinOn (ngeuObjective H W P) {g : H | ngeuConstraint B P g = m} (ngeuSpanMap H P α) := by
  intro K L
  obtain ⟨α, ρ, hfeas, heig, hpsd, hmin⟩ :=
    exists_isMinOn_kernelQuadObjective_of_posDef hN (weightedLapMatrix_isSymm hW) K hKBK hm
  have hcompat := (ngeu_feasible_isMinOn_equiv_matrix_opti hW B hInt m α).mp ⟨hfeas, hmin⟩
  exact ⟨α, ρ, hcompat.1, heig, hpsd, hcompat.2⟩

/-- **Existence of a global 1-D NGEU RKHS-norm minimizer** (Theorem 2 ,
line 741): when `0 < N`, `W` is symmetric, `K.PosDef`, and `0 < m`, there exists a generalized
eigenpair `(α, ρ)` of $(\mathbf{K}\mathbf{L}\mathbf{K}^T, \mathbf{K})$ such that
$\|f_{\boldsymbol{\alpha}}\|^2 = m$, $(\mathbf{K}\mathbf{L}\mathbf{K}^T - \rho\,\mathbf{K})
\succeq 0$, and $f_{\boldsymbol{\alpha}}$ globally minimizes `ngeuObjective H W P` over
`{g ∈ ngeuSpanSubmodule H P | ‖g‖ ^ 2 = m}`. -/
theorem exists_isMinOn_ngeuObjective_rkhsNorm_span_of_posDef {N : ℕ} (hN : 0 < N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (hK : (secondLevelKernelMatrix H P).PosDef)
    {m : ℝ} (hm : 0 < m) :
    let K := secondLevelKernelMatrix H P
    let L := weightedLapMatrix W
    ∃ (α : Fin N → ℝ) (ρ : ℝ),
      ‖ngeuSpanMap H P α‖ ^ 2 = m ∧
      IsGenEigenvec (K * L * Kᵀ) K ρ α ∧
      ((K * L * Kᵀ) - ρ • K).PosSemidef ∧
      IsMinOn (ngeuObjective H W P)
        {g : H | g ∈ ngeuSpanSubmodule H P ∧ ‖g‖ ^ 2 = m} (ngeuSpanMap H P α) := by
  intro K L
  obtain ⟨α, ρ, hfeas, heig, hpsd, hmin⟩ :=
    exists_isMinOn_kernelNorm_of_posDef hN (weightedLapMatrix_isSymm hW) hK hm
  have hcompat := (ngeu_feasible_isMinOn_equiv_rkhsNorm_span_opti hW hInt m α).mp ⟨hfeas, hmin⟩
  exact ⟨α, ρ, hcompat.1.2, heig, hpsd, hcompat.2⟩

/-- **Existence of a global $d$-dimensional NGEU trace minimizer** (Theorem 2
, line 741): when `d ≤ N`, `W` is symmetric, and `(K * B * Kᵀ).PosDef`,
there exists a $(\mathbf{K}\mathbf{B}\mathbf{K}^T)$-orthonormal generalized eigenmatrix `V₀` with
monotone eigenvalues `ρ₀` whose span functions $f_{0,k} = \sum_i (\mathbf{V}_0)_{ik}
\mu(\mathbb{P}_i)$ globally minimize $\sum_{k=1}^d J_{\mathrm{NGEU}}(f_k)$ over all
$f : \mathrm{Fin}\, d \to \mathcal{H}$ satisfying $\mathbf{Y}^T \mathbf{B} \mathbf{Y} =
\mathbf{I}_d$. -/
theorem exists_isMinOn_trace_ngeu_of_posDef {N d : ℕ} (hd : d ≤ N)
    {W B : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (hKBK : (secondLevelKernelMatrix H P * B * (secondLevelKernelMatrix H P)ᵀ).PosDef) :
    let K := secondLevelKernelMatrix H P
    let L := weightedLapMatrix W
    ∃ (V₀ : Matrix (Fin N) (Fin d) ℝ) (ρ₀ : Fin d → ℝ),
      let f₀ : Fin d → H := fun k ↦ ngeuSpanMap H P (V₀.col k)
      Monotone ρ₀ ∧
      IsGenEigenMatrix (K * L * Kᵀ) (K * B * Kᵀ) ρ₀ V₀ ∧
      (Matrix.of fun i (k : Fin d) ↦ ∫ x, f₀ k x ∂(P i : Measure χ))ᵀ * B *
        (Matrix.of fun i (k : Fin d) ↦ ∫ x, f₀ k x ∂(P i : Measure χ)) = 1 ∧
      (∑ k : Fin d, ngeuObjective H W P (f₀ k)) = 2 * ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun f : Fin d → H ↦ ∑ k : Fin d, ngeuObjective H W P (f k))
        {f : Fin d → H |
          (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ))ᵀ * B *
            (Matrix.of fun i (k : Fin d) ↦ ∫ x, f k x ∂(P i : Measure χ)) = 1}
        f₀ := by
  intro K L
  obtain ⟨V₀, ρ₀, hρ₀, hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    exists_isMinOn_trace_kernelQuad_of_posDef hd (weightedLapMatrix_isSymm hW) K hKBK
  refine ⟨V₀, ρ₀, hρ₀, hV₀, ?_, ?_, trace_ngeu_le_of_isMinOn_matrix hW B hInt hV₀_min⟩
  · change (Matrix.of fun i (k : Fin d) ↦
        ∫ x, (ngeuSpanMap H P (V₀.col k)) x ∂(P i : Measure χ))ᵀ * B *
        (Matrix.of fun i (k : Fin d) ↦
          ∫ x, (ngeuSpanMap H P (V₀.col k)) x ∂(P i : Measure χ)) = 1
    rw [trace_ngeu_feasible_span_eq hInt B V₀, hV₀_orth]
  · rw [sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V₀, hV₀_trace]

/-- **Existence of a global $d$-dimensional NGEU RKHS-norm trace minimizer** (Theorem 2
, line 741): when `d ≤ N`, `W` is symmetric, and `K.PosDef`, there exists
a $\mathbf{K}$-orthonormal generalized eigenmatrix `V₀` with monotone eigenvalues `ρ₀` whose span
functions $f_{0,k} = \sum_i (\mathbf{V}_0)_{ik} \mu(\mathbb{P}_i)$ form an orthonormal family
and globally minimize $\sum_{k=1}^d J_{\mathrm{NGEU}}(f_k)$ over all orthonormal families
$f : \mathrm{Fin}\, d \to \mathrm{span}\{\mu(\mathbb{P}_i)\}$. -/
theorem exists_isMinOn_trace_ngeu_rkhsNorm_span_of_posDef {N d : ℕ} (hd : d ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsSymm)
    {P : Fin N → ProbabilityMeasure χ}
    (hInt : ∀ i, Integrable (fun x ↦ RKHS.kerFun H x 1) (P i : Measure χ))
    (hK : (secondLevelKernelMatrix H P).PosDef) :
    let K := secondLevelKernelMatrix H P
    let L := weightedLapMatrix W
    ∃ (V₀ : Matrix (Fin N) (Fin d) ℝ) (ρ₀ : Fin d → ℝ),
      let f₀ : Fin d → H := fun k ↦ ngeuSpanMap H P (V₀.col k)
      Monotone ρ₀ ∧
      IsGenEigenMatrix (K * L * Kᵀ) K ρ₀ V₀ ∧
      Orthonormal ℝ f₀ ∧
      (∑ k : Fin d, ngeuObjective H W P (f₀ k)) = 2 * ∑ k : Fin d, ρ₀ k ∧
      IsMinOn (fun f : Fin d → H ↦ ∑ k : Fin d, ngeuObjective H W P (f k))
        {f : Fin d → H | (∀ k : Fin d, f k ∈ ngeuSpanSubmodule H P) ∧ Orthonormal ℝ f}
        f₀ := by
  intro K L
  obtain ⟨V₀, ρ₀, hρ₀, hV₀, hV₀_orth, hV₀_trace, hV₀_min⟩ :=
    exists_isMinOn_trace_kernelNorm_of_posDef hd (weightedLapMatrix_isSymm hW) hK
  refine ⟨V₀, ρ₀, hρ₀, hV₀, (orthonormal_ngeuSpanMap_cols_iff P V₀).mpr hV₀_orth, ?_,
    trace_ngeu_rkhsNorm_le_of_isMinOn_matrix hW hInt hV₀_min⟩
  rw [sum_ngeuObjective_ngeuSpanMap_cols_eq hW hInt V₀, hV₀_trace]

end MatrixReduction

section LinearRankTheorem

variable {D N : ℕ}

/-- The Gram kernel matrix $\mathbf{K}^{GE}_{ij} = \langle \mathbf{x}_i, \mathbf{x}_j \rangle$
for vectors $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{R}^D$, backed by `Matrix.gram ℝ`. -/
noncomputable abbrev linearGEKernelMatrix (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gram ℝ x

/-- Definitional unfolding lemma for `linearGEKernelMatrix`. -/
lemma linearGEKernelMatrix_def (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    linearGEKernelMatrix x = Matrix.gram ℝ x := by
  rfl

/-- Unfolding lemma for `linearGEKernelMatrix`. -/
lemma linearGEKernelMatrix_apply (x : Fin N → EuclideanSpace ℝ (Fin D)) (i j : Fin N) :
    linearGEKernelMatrix x i j = ⟪x i, x j⟫_ℝ := by
  rfl

/-- Symmetry of `linearGEKernelMatrix`. -/
lemma linearGEKernelMatrix_isSymm (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    (linearGEKernelMatrix x).IsSymm := by
  rw [linearGEKernelMatrix_def]
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_gram ℝ x)

/-- Positive semidefiniteness of `linearGEKernelMatrix`. -/
lemma posSemidef_linearGEKernelMatrix (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    (linearGEKernelMatrix x).PosSemidef := by
  rw [linearGEKernelMatrix_def]
  exact Matrix.posSemidef_gram ℝ x

/-- Under `linearRKHS`, the second-level kernel matrix of distributions `P` equals
`linearGEKernelMatrix` evaluated at the distribution means $\boldsymbol{\mu}_i = \int x\,dP_i$. -/
lemma secondLevelKernelMatrix_linearRKHS_eq
    (P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))) :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin D))
    secondLevelKernelMatrix (EuclideanSpace ℝ (Fin D)) P =
      linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D))) := by
  intro
  ext i j
  rw [secondLevelKernelMatrix_apply, linearRKHS_secondLevelKernel_eq, linearGEKernelMatrix_apply]

/-- The variance-augmented linear kernel matrix
$\mathbf{K}^{\mathrm{aug}}_{ij} = \boldsymbol{\mu}_i^T \boldsymbol{\mu}_j +
\delta_{ij} \mathrm{Tr}(\Sigma_i)$. -/
noncomputable def linearAugKernelMatrix
    (P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))) :
    Matrix (Fin N) (Fin N) ℝ :=
  linearGEKernelMatrix (fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))) +
    Matrix.diagonal fun i ↦ traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D)))

/-- Unfolding lemma for `linearAugKernelMatrix`. -/
@[simp]
lemma linearAugKernelMatrix_apply
    (P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))) (i j : Fin N) :
    linearAugKernelMatrix P i j =
      ⟪∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D))),
        ∫ x, x ∂(P j : Measure (EuclideanSpace ℝ (Fin D)))⟫_ℝ +
        if i = j then traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D))) else 0 := by
  simp [linearAugKernelMatrix, Matrix.diagonal_apply]

/-- In the Dirac extreme case $\mathbb{P}_i = \delta_{\mathbf{x}_i}$, the variance-augmented
linear kernel matrix reduces to the classical linear GE kernel matrix (`line 743`). -/
lemma linearAugKernelMatrix_dirac (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    linearAugKernelMatrix
        (fun i ↦ (⟨Measure.dirac (x i), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin D)))) =
      linearGEKernelMatrix x := by
  ext i j
  simp only [linearAugKernelMatrix, linearGEKernelMatrix, Matrix.add_apply, Matrix.gram_apply,
    Matrix.diagonal_apply, ProbabilityMeasure.coe_mk, integral_dirac, traceVariance_dirac, ite_self,
    add_zero]

/-- Symmetry of `linearAugKernelMatrix`. -/
lemma linearAugKernelMatrix_isSymm
    (P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))) :
    (linearAugKernelMatrix P).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, linearAugKernelMatrix_apply, real_inner_comm]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Positive semidefiniteness of `linearAugKernelMatrix`. -/
lemma posSemidef_linearAugKernelMatrix
    (P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))) :
    (linearAugKernelMatrix P).PosSemidef := by
  refine (posSemidef_linearGEKernelMatrix _).add ?_
  exact Matrix.PosSemidef.diagonal fun i ↦ traceVariance_nonneg _

/-- Positive definiteness of `linearAugKernelMatrix` when each `P i` is a non-Dirac probability
measure with finite second moment. -/
lemma posDef_linearAugKernelMatrix
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z) :
    (linearAugKernelMatrix P).PosDef := by
  have hD : (Matrix.diagonal fun i ↦
      traceVariance (P i : Measure (EuclideanSpace ℝ (Fin D)))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ traceVariance_pos_of_ne_dirac (hMem i) (hNeDirac i)
  have hK : (linearGEKernelMatrix fun i ↦
      ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))).PosSemidef :=
    posSemidef_linearGEKernelMatrix _
  rw [linearAugKernelMatrix, add_comm]
  exact hD.add_posSemidef hK

/-- For any matrix `M`, sandwiching by the invertible variance-augmented matrix `K_aug` preserves
rank: $\mathrm{rank}(\mathbf{K}^{\mathrm{aug}} \mathbf{M} (\mathbf{K}^{\mathrm{aug}})^T) =
\mathrm{rank}(\mathbf{M})$. -/
lemma rank_linearAugKernelMatrix_mul_eq_rank
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    (linearAugKernelMatrix P * M * (linearAugKernelMatrix P)ᵀ).rank = M.rank := by
  have hPos : (linearAugKernelMatrix P).PosDef := posDef_linearAugKernelMatrix hMem hNeDirac
  have hdet : (linearAugKernelMatrix P).det ≠ 0 := hPos.det_pos.ne'
  have hdetT : (linearAugKernelMatrix P)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdet
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdetT,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet]

/-- **Theorem 3 (, Arbitrary GE Sample Points)**: for any sample vectors
`x : Fin N → EuclideanSpace ℝ (Fin D)` and non-Dirac distributions `P` with finite second moments,
the variance-augmented linear kernel matrix $\mathbf{K}^{\mathrm{aug}}$ satisfies
$\mathrm{rank}(\mathbf{K}^{GE}(\mathbf{x})\,\mathbf{M}\,\mathbf{K}^{GE}(\mathbf{x})^T) \le
\mathrm{rank}(\mathbf{K}^{\mathrm{aug}}\,\mathbf{M}\,(\mathbf{K}^{\mathrm{aug}})^T)$ for every
matrix $\mathbf{M}$ (in particular `M = weightedLapMatrix W` and `M = weightedLapMatrix Wp`). -/
theorem rank_linearGE_mul_le_rank_linearAug_mul_of_points
    (x : Fin N → EuclideanSpace ℝ (Fin D))
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    let K_GE := linearGEKernelMatrix x
    (K_GE * M * K_GEᵀ).rank ≤
      (linearAugKernelMatrix P * M * (linearAugKernelMatrix P)ᵀ).rank := by
  intro K_GE
  rw [rank_linearAugKernelMatrix_mul_eq_rank hMem hNeDirac M]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Theorem 3 (, Intrinsic & Penalty Laplacian Pair for Arbitrary GE Points)**:
for any sample vectors `x` and non-Dirac distributions `P` with finite second moments, both
$\mathbf{K}^{\mathrm{aug}} \mathbf{L} (\mathbf{K}^{\mathrm{aug}})^T$ and
$\mathbf{K}^{\mathrm{aug}} \mathbf{L}^p (\mathbf{K}^{\mathrm{aug}})^T$ have rank at least that of
their classical linear GE counterparts formed from `x`. -/
theorem theorem3_linearAug_rank_le_pair_of_points
    (x : Fin N → EuclideanSpace ℝ (Fin D))
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z)
    (W Wp : Matrix (Fin N) (Fin N) ℝ) :
    let K_GE := linearGEKernelMatrix x
    let K_aug := linearAugKernelMatrix P
    (K_GE * weightedLapMatrix W * K_GEᵀ).rank ≤
        (K_aug * weightedLapMatrix W * K_augᵀ).rank ∧
      (K_GE * weightedLapMatrix Wp * K_GEᵀ).rank ≤
        (K_aug * weightedLapMatrix Wp * K_augᵀ).rank :=
  ⟨rank_linearGE_mul_le_rank_linearAug_mul_of_points x hMem hNeDirac (weightedLapMatrix W),
   rank_linearGE_mul_le_rank_linearAug_mul_of_points x hMem hNeDirac (weightedLapMatrix Wp)⟩

/-- **Theorem 3 (, Variance-Augmented Linear Kernel)**: for non-Dirac
distributions with finite second moments, the matrix $\mathbf{K}^{\mathrm{aug}} \mathbf{M}
(\mathbf{K}^{\mathrm{aug}})^T$ has rank equal to or higher than $\mathbf{K}^{GE} \mathbf{M}
(\mathbf{K}^{GE})^T$ for every matrix $\mathbf{M}$ (in particular `M = weightedLapMatrix W` and
`M = weightedLapMatrix Wp`). -/
theorem rank_linearGE_mul_le_rank_linearAug_mul
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    let K_GE := linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))
    (K_GE * M * K_GEᵀ).rank ≤
      (linearAugKernelMatrix P * M * (linearAugKernelMatrix P)ᵀ).rank :=
  rank_linearGE_mul_le_rank_linearAug_mul_of_points
    (fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))) hMem hNeDirac M

/-- **Theorem 3 (, Intrinsic & Penalty Laplacian Pair)**: for non-Dirac
distributions with finite second moments, both $\mathbf{K}^{\mathrm{aug}} \mathbf{L}
(\mathbf{K}^{\mathrm{aug}})^T$ and $\mathbf{K}^{\mathrm{aug}} \mathbf{L}^p
(\mathbf{K}^{\mathrm{aug}})^T$ have rank at least that of their classical linear GE
counterparts $\mathbf{K}^{GE} \mathbf{L} (\mathbf{K}^{GE})^T$ and
$\mathbf{K}^{GE} \mathbf{L}^p (\mathbf{K}^{GE})^T$. -/
theorem theorem3_linearAug_rank_le_pair
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z)
    (W Wp : Matrix (Fin N) (Fin N) ℝ) :
    let K_GE := linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))
    let K_aug := linearAugKernelMatrix P
    (K_GE * weightedLapMatrix W * K_GEᵀ).rank ≤
        (K_aug * weightedLapMatrix W * K_augᵀ).rank ∧
      (K_GE * weightedLapMatrix Wp * K_GEᵀ).rank ≤
        (K_aug * weightedLapMatrix Wp * K_augᵀ).rank :=
  theorem3_linearAug_rank_le_pair_of_points
    (fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))) hMem hNeDirac W Wp

/-- **Theorem 3 (Strict rank increase)**: whenever $\mathrm{rank}(\mathbf{K}^{GE} \mathbf{M}
(\mathbf{K}^{GE})^T) < \mathrm{rank}(\mathbf{M})$, the variance-augmented kernel strictly
increases the rank. -/
theorem rank_linearGE_mul_lt_rank_linearAug_mul
    {P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D))}
    (hMem : ∀ i, MemLp id 2 (P i : Measure (EuclideanSpace ℝ (Fin D))))
    (hNeDirac : ∀ i (z : EuclideanSpace ℝ (Fin D)),
      (P i : Measure (EuclideanSpace ℝ (Fin D))) ≠ Measure.dirac z)
    {M : Matrix (Fin N) (Fin N) ℝ}
    (hlt : (linearGEKernelMatrix (fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))) *
        M * (linearGEKernelMatrix
          (fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))))ᵀ).rank < M.rank) :
    let K_GE := linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))
    (K_GE * M * K_GEᵀ).rank <
      (linearAugKernelMatrix P * M * (linearAugKernelMatrix P)ᵀ).rank := by
  intro K_GE
  rw [rank_linearAugKernelMatrix_mul_eq_rank hMem hNeDirac M]
  exact hlt

/-- **Theorem 3 (Pure linear KME rank equality when GE samples are the means)**: under the exact
linear KME `secondLevelKernelMatrix (EuclideanSpace ℝ (Fin D)) P`, the matrix coincides with
`linearGEKernelMatrix` of the means, so the ranks are equal. -/
lemma rank_linearKME_eq_rank_linearGE
    (P : Fin N → ProbabilityMeasure (EuclideanSpace ℝ (Fin D)))
    (M : Matrix (Fin N) (Fin N) ℝ) :
    let : RKHS ℝ (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D)) ℝ :=
      linearRKHS (EuclideanSpace ℝ (Fin D))
    let K_KME := secondLevelKernelMatrix (EuclideanSpace ℝ (Fin D)) P
    let K_GE := linearGEKernelMatrix fun i ↦ ∫ x, x ∂(P i : Measure (EuclideanSpace ℝ (Fin D)))
    (K_KME * M * K_KMEᵀ).rank = (K_GE * M * K_GEᵀ).rank := by
  intro _ K_KME K_GE
  have hK : K_KME = K_GE := secondLevelKernelMatrix_linearRKHS_eq P
  rw [hK]

end LinearRankTheorem

end Papers.arxiv_2202_04678
