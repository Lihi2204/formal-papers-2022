module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v1), https://arxiv.org/abs/2211.03765v1.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.StanleyReisner.EVector
public import Papers.arxiv_2211_03765.AnalyticExpHilbertSeries
public import Papers.arxiv_2211_03765.HierarchicalModels

/-!
# Exponential Hilbert Series Formulas for Hierarchical Log-Linear Model Rank

This module establishes the main results of Section 4 of `arXiv:2211.03765v1`, connecting the
design-matrix rank, embedded submanifold dimension, and degrees of freedom of a hierarchical
log-linear model $\mathcal{M}_\Gamma$ to the coarse and fine exponential Hilbert series,
$e$-vector, double-sum face-vector expansion, and Dehn–Sommerville symmetry of $\Gamma$,
all proved under standard Lean axioms.

## Main declarations

- `IsDSHierarchical`, `isDSHierarchical_def`, `isDSHierarchical_iff`,
  `isDSHierarchical_iff_hVector_eq`, `isDSHierarchical_iff_eCoeff_eq`,
  `isDSHierarchical_of_isEulerianSphere`.
- `one_le_rank_hierarchicalMatrix`, `rank_hierarchicalMatrix_le_prod_card`,
  `finrank_realRowSpan_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries`,
  `rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries`,
  `rank_hierarchicalMatrix_fin_eq_evalCoarseExpHilbertSeries`,
  `finrank_tangent_hierarchicalModel_eq_evalCoarseExpHilbertSeries`,
  `codim_tangent_hierarchicalModel_eq_evalCoarseExpHilbertSeries`.
- `rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries`,
  `rank_hierarchicalMatrix_fin_const_eq_evalFineExpHilbertSeries`,
  `rank_hierarchicalMatrix_const_eq_sum_eCoeff`,
  `rank_hierarchicalMatrix_const_eq_eval_ePolynomial`,
  `rank_hierarchicalMatrix_const_eq_sum_eCoeff_of_dimension_eq`,
  `rank_hierarchicalMatrix_fin_const_eq_sum_eCoeff`,
  `sum_eCoeff_range_dim_lt_rank_hierarchicalMatrix`,
  `erratum_thm2_truncation_at_dim_ne_rank`.
- `rank_hierarchicalMatrix_const_eq_double_sum`,
  `rank_hierarchicalMatrix_const_eq_double_sum_factored`,
  `rank_hierarchicalMatrix_const_eq_double_sum_of_dimension_eq`,
  `rank_hierarchicalMatrix_fin_const_eq_double_sum`.
- `IsDSHierarchicalModel`, `isDSHierarchicalModel_def`, `isDSHierarchicalModel_iff`,
  `isDSHierarchicalModel_self`, `rank_hierarchicalMatrix_of_isDSHierarchical`,
  `rank_hierarchicalMatrix_of_isDSHierarchical_of_dimension_eq`,
  `rank_hierarchicalMatrix_fin_of_isDSHierarchical`,
  `IsDSHierarchicalModel.rank_hierarchicalMatrix`,
  `finrank_tangent_of_isDSHierarchical`, `codim_tangent_of_isDSHierarchical`.

## Source correspondence

- `arXiv:2211.03765v1`, Section 4, Theorem 1 ($\mathrm{rank}(A_\Gamma) =
  E(\Gamma; \log r_1, \dots, \log r_m)$ and model dimension / degrees of freedom):
  `finrank_realRowSpan_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries`,
  `rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries`,
  `rank_hierarchicalMatrix_fin_eq_evalCoarseExpHilbertSeries`,
  `finrank_tangent_hierarchicalModel_eq_evalCoarseExpHilbertSeries`,
  `codim_tangent_hierarchicalModel_eq_evalCoarseExpHilbertSeries`.
- `arXiv:2211.03765v1`, Section 4, Theorem 2 ($\mathrm{rank}(A_\Gamma) = E(\Gamma; \log r) =
  \sum_{k=0}^d E_k r^k$ with $d = \dim(\Gamma) + 1$):
  `rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries`,
  `rank_hierarchicalMatrix_fin_const_eq_evalFineExpHilbertSeries`,
  `rank_hierarchicalMatrix_const_eq_sum_eCoeff`,
  `rank_hierarchicalMatrix_const_eq_eval_ePolynomial`,
  `rank_hierarchicalMatrix_const_eq_sum_eCoeff_of_dimension_eq`,
  `rank_hierarchicalMatrix_fin_const_eq_sum_eCoeff`.
- `arXiv:2211.03765v1`, Section 4, Corollary 1 (double-sum face-vector formula for
  $\mathrm{rank}(A_\Gamma)$):
  `rank_hierarchicalMatrix_const_eq_double_sum`,
  `rank_hierarchicalMatrix_const_eq_double_sum_factored`,
  `rank_hierarchicalMatrix_const_eq_double_sum_of_dimension_eq`,
  `rank_hierarchicalMatrix_fin_const_eq_double_sum`.
- `arXiv:2211.03765v1`, Section 4, Definition of DS-hierarchical log-linear models and Corollary 2
  (alternating face-vector formula $\mathrm{rank}(A_\Gamma) = \sum_{i=0}^d (-1)^{d-i} f_{i-1} r^i$
  and model dimension / degrees of freedom):
  `IsDSHierarchical`, `isDSHierarchical_iff_hVector_eq`, `isDSHierarchical_iff_eCoeff_eq`,
  `isDSHierarchical_of_isEulerianSphere`, `IsDSHierarchicalModel`, `isDSHierarchicalModel_self`,
  `rank_hierarchicalMatrix_of_isDSHierarchical`,
  `rank_hierarchicalMatrix_of_isDSHierarchical_of_dimension_eq`,
  `rank_hierarchicalMatrix_fin_of_isDSHierarchical`,
  `IsDSHierarchicalModel.rank_hierarchicalMatrix`,
  `finrank_tangent_of_isDSHierarchical`, `codim_tangent_of_isDSHierarchical`.

## Formalization notes

- **Upper summation index in Section 4, Theorem 2 (`main.tex` line 216, `arXiv:2211.03765v1`)**:
  Theorem 2 writes $E(\Gamma; \log r) = E_0 + E_1 r + \dots + E_d r^d$ "where $d = \dim(\Gamma)$",
  whereas both Section 3 (`main.tex` line 179, defining $E_0, \dots, E_d$ with
  $d = \dim(\Gamma) + 1$) and Corollary 1 (`main.tex` line 235, setting $d = \dim(\Gamma) + 1$)
  index the polynomial up to $d = \dim(\Gamma) + 1$ (`Γ.maxFaceCard`). Because the leading
  coefficient at $d = \dim(\Gamma) + 1$ equals the top face count $f_{\dim(\Gamma)} > 0$
  (`AbstractSimplicialComplex.eCoeff_maxFaceCard`,
  `AbstractSimplicialComplex.eCoeff_maxFaceCard_pos`), truncating the sum at $\dim(\Gamma)$ omits
  the strictly positive term $E_{\dim(\Gamma)+1} r^{\dim(\Gamma)+1}$ and is strictly smaller than
  $\mathrm{rank}(A_\Gamma)$ for every finite simplicial complex on a nonempty vertex set and every
  $r \ge 1$ (`sum_eCoeff_range_dim_lt_rank_hierarchicalMatrix`). Concretely, for the full
  $1$-simplex $\Gamma = [12]$ (`⊤` on `Fin 2`, $\dim(\Gamma) = 1$) with binary variables $r = 2$,
  $\mathrm{rank}(A_\Gamma) = 4$ while $\sum_{k=0}^1 E_k 2^k = 0$
  (`erratum_thm2_truncation_at_dim_ne_rank`). Theorem 2 is therefore formalized with the intended
  upper index $d = \dim(\Gamma) + 1$ (`Γ.maxFaceCard`) in
  `rank_hierarchicalMatrix_const_eq_sum_eCoeff` and
  `rank_hierarchicalMatrix_const_eq_sum_eCoeff_of_dimension_eq`.
-/

public section

namespace Papers.arxiv_2211_03765

open AbstractSimplicialComplex Manifold
open scoped Manifold

/-! ### Dehn–Sommerville hierarchical simplicial complexes -/

section DSHierarchicalComplex

variable {ι : Type*} [Fintype ι]

/-- An abstract simplicial complex `Γ` on a finite vertex type is **Dehn–Sommerville hierarchical**
(`IsDSHierarchical`) if it satisfies the Dehn–Sommerville equations `Γ.IsDehnSommerville` at rank
`Γ.maxFaceCard`. -/
def IsDSHierarchical (Γ : AbstractSimplicialComplex ι) : Prop :=
  Γ.IsDehnSommerville

/-- Definitional formula for `IsDSHierarchical`. -/
theorem isDSHierarchical_def (Γ : AbstractSimplicialComplex ι) :
    IsDSHierarchical Γ = Γ.IsDehnSommerville := by
  rfl

/-- Unfolding characterization of `IsDSHierarchical`. -/
@[simp, grind =]
theorem isDSHierarchical_iff {Γ : AbstractSimplicialComplex ι} :
    IsDSHierarchical Γ ↔ Γ.IsDehnSommerville :=
  Iff.rfl

/-- Palindromic `h`-vector characterization of `IsDSHierarchical`. -/
theorem isDSHierarchical_iff_hVector_eq {Γ : AbstractSimplicialComplex ι} :
    IsDSHierarchical Γ ↔
      ∀ j ≤ Γ.maxFaceCard, Γ.faceIdeal.ofSetLowerSet.hVector Γ.maxFaceCard j =
        Γ.faceIdeal.ofSetLowerSet.hVector Γ.maxFaceCard (Γ.maxFaceCard - j) :=
  AbstractSimplicialComplex.isDehnSommerville_iff_hVector_eq

/-- Alternating `f`-vector characterization of `IsDSHierarchical Γ` via the `e`-vector:
`IsDSHierarchical Γ` holds if and only if
`Γ.eCoeff k = (-1) ^ (Γ.maxFaceCard - k) * faceCount k` for every `k ≤ Γ.maxFaceCard`. -/
theorem isDSHierarchical_iff_eCoeff_eq (Γ : AbstractSimplicialComplex ι) :
    IsDSHierarchical Γ ↔
      ∀ k ≤ Γ.maxFaceCard, Γ.eCoeff k =
        (-1 : ℤ) ^ (Γ.maxFaceCard - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount k : ℤ) :=
  Γ.isDehnSommerville_iff_eCoeff_eq

/-- Every finite abstract simplicial complex `Γ` whose underlying precomplex is an Eulerian sphere
complex of rank `Γ.maxFaceCard` satisfies `IsDSHierarchical Γ` via Klee's Dehn–Sommerville
reciprocity theorem. -/
theorem isDSHierarchical_of_isEulerianSphere [DecidableEq ι] {Γ : AbstractSimplicialComplex ι}
    (h : Γ.toPreAbstractSimplicialComplex.IsEulerianSphere Γ.maxFaceCard) :
    IsDSHierarchical Γ :=
  AbstractSimplicialComplex.isDehnSommerville_of_isEulerianSphere h

end DSHierarchicalComplex

/-! ### Coarse exponential Hilbert series formula for hierarchical model rank -/

section CoarseHilbertSeriesRank

variable {ι : Type*} [Fintype ι]

/-- On nonempty finite coordinate state spaces `Ω`, `hierarchicalMatrix Γ Ω` has rank at least `1`
(witnessed by the empty augmented face `∅ ∈ Γ.augFacesFinset`). -/
theorem one_le_rank_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Finite (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] :
    1 ≤ (hierarchicalMatrix Γ Ω).rank := by
  have := fun v ↦ Fintype.ofFinite (Ω v)
  rw [rank_hierarchicalMatrix]
  simpa using Finset.single_le_sum (f := fun F : Finset ι ↦ ∏ f ∈ F, (Fintype.card (Ω f) - 1))
    (fun _ _ ↦ Nat.zero_le _) Γ.empty_mem_augFacesFinset

/-- On nonempty finite coordinate state spaces `Ω`, the rank of `hierarchicalMatrix Γ Ω` is bounded
above by the joint state-space cardinality `∏ v, Fintype.card (Ω v)`. -/
theorem rank_hierarchicalMatrix_le_prod_card (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] :
    (hierarchicalMatrix Γ Ω).rank ≤ ∏ v, Fintype.card (Ω v) := by
  classical
  rw [rank_hierarchicalMatrix, ← rank_hierarchicalMatrix_top Ω, rank_hierarchicalMatrix,
    AbstractSimplicialComplex.augFacesFinset_top]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Logarithmic coarse exponential Hilbert series formula for the real row-span dimension.** On
nonempty finite coordinate state spaces `Ω`, the real dimension of
`(hierarchicalMatrix Γ Ω).realRowSpan` equals `evalCoarseExpHilbertSeries Γ` evaluated at the
logarithmic outcome-count vector `fun v ↦ Real.log (Fintype.card (Ω v))`. -/
theorem finrank_realRowSpan_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries
    (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] :
    (Module.finrank ℝ (hierarchicalMatrix Γ Ω).realRowSpan : ℝ) =
      evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (Fintype.card (Ω v))) := by
  rw [finrank_realRowSpan_hierarchicalMatrix, evalCoarseExpHilbertSeries_eq_sum_faces,
    Γ.augFacesFinset_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hpos : 0 < Fintype.card (Ω v) := Fintype.card_pos
  rw [Real.exp_log (Nat.cast_pos.mpr hpos), Nat.cast_sub hpos, Nat.cast_one]

/-- **Logarithmic coarse exponential Hilbert series formula for hierarchical design-matrix rank.**
On nonempty finite coordinate state spaces `Ω` (with `[Fintype (∀ v, Ω v)]`), the rank of the
sufficient-statistic matrix `hierarchicalMatrix Γ Ω` equals
`evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (Fintype.card (Ω v)))`. -/
theorem rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries (Γ : AbstractSimplicialComplex ι)
    (Ω : ι → Type*) [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] :
    ((hierarchicalMatrix Γ Ω).rank : ℝ) =
      evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (Fintype.card (Ω v))) := by
  rw [← Matrix.finrank_realRowSpan,
    finrank_realRowSpan_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries]

/-- Specialization of `rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries` to `Fin m` variables
with state spaces `Fin (r i)` for positive outcome counts `hr : ∀ i, 0 < r i`. -/
theorem rank_hierarchicalMatrix_fin_eq_evalCoarseExpHilbertSeries {m : ℕ}
    (Γ : AbstractSimplicialComplex (Fin m)) {r : Fin m → ℕ} (hr : ∀ i, 0 < r i) :
    ((hierarchicalMatrix Γ (fun i ↦ Fin (r i))).rank : ℝ) =
      evalCoarseExpHilbertSeries Γ (fun i ↦ Real.log (r i)) := by
  have : ∀ i, Nonempty (Fin (r i)) := fun i ↦ Fin.pos_iff_nonempty.mp (hr i)
  simpa only [Fintype.card_fin] using
    rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries Γ (fun i ↦ Fin (r i))

/-- At every distribution `p ∈ hierarchicalModel Γ Ω`, the real dimension of the submanifold
tangent space equals `evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (Fintype.card (Ω v))) - 1`. -/
theorem finrank_tangent_hierarchicalModel_eq_evalCoarseExpHilbertSeries
    (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)]
    {p : (∀ v, Ω v) → ℝ} (hp : p ∈ hierarchicalModel Γ Ω) :
    (Module.finrank ℝ
        (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (hierarchicalModel Γ Ω) p) : ℝ) =
      evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (Fintype.card (Ω v))) - 1 := by
  rw [finrank_tangent_hierarchicalModel Γ Ω hp,
    Nat.cast_sub (one_le_rank_hierarchicalMatrix Γ Ω), Nat.cast_one,
    rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries]

/-- **Degrees-of-freedom formula via the coarse exponential Hilbert series.** At every distribution
`p ∈ hierarchicalModel Γ Ω`, the tangent codimension inside `probSimplexInterior (∀ v, Ω v)` equals
`(∏ v, Fintype.card (Ω v)) - evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (card (Ω v)))`. -/
theorem codim_tangent_hierarchicalModel_eq_evalCoarseExpHilbertSeries
    (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)]
    {p : (∀ v, Ω v) → ℝ} (hp : p ∈ hierarchicalModel Γ Ω) :
    ((Module.finrank ℝ
        (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (probSimplexInterior (∀ v, Ω v)) p) -
      Module.finrank ℝ
        (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (hierarchicalModel Γ Ω) p) : ℕ) : ℝ) =
      (∏ v, (Fintype.card (Ω v) : ℝ)) -
        evalCoarseExpHilbertSeries Γ (fun v ↦ Real.log (Fintype.card (Ω v))) := by
  rw [codim_tangent_hierarchicalModel Γ Ω hp,
    Nat.cast_sub (rank_hierarchicalMatrix_le_prod_card Γ Ω), Nat.cast_prod,
    rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries]

end CoarseHilbertSeriesRank

/-! ### Equal-outcome fine exponential Hilbert series, `e`-vector formula, and sharpness -/

section EqualOutcomeAndErratum

variable {ι : Type*} [Fintype ι]

/-- **Equal-outcome fine exponential Hilbert series rank formula.** When every coordinate state
space `Ω v` has cardinality `r > 0`, the rank of `hierarchicalMatrix Γ Ω` equals
`evalFineExpHilbertSeries Γ (Real.log r)`. -/
theorem rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℝ) = evalFineExpHilbertSeries Γ (Real.log r) := by
  have : ∀ v, Nonempty (Ω v) := fun v ↦ Fintype.card_pos_iff.mp (hcard v ▸ hr_pos)
  rw [rank_hierarchicalMatrix_eq_evalCoarseExpHilbertSeries,
    evalFineExpHilbertSeries_eq_evalCoarse_const]
  exact congrArg (evalCoarseExpHilbertSeries Γ) (funext fun v ↦ by rw [hcard v])

/-- Specialization of `rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries` to `Fin m`
variables with uniform state space `Fin r` (`0 < r`). -/
theorem rank_hierarchicalMatrix_fin_const_eq_evalFineExpHilbertSeries {m : ℕ}
    (Γ : AbstractSimplicialComplex (Fin m)) {r : ℕ} (hr_pos : 0 < r) :
    ((hierarchicalMatrix Γ (fun _ ↦ Fin r)).rank : ℝ) =
      evalFineExpHilbertSeries Γ (Real.log r) :=
  rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries Γ hr_pos fun _ ↦ Fintype.card_fin r

/-- **Equal-outcome `e`-vector polynomial rank formula.** When every coordinate state space `Ω v`
has cardinality `r > 0`, the rank of `hierarchicalMatrix Γ Ω` in `ℤ` equals
`∑ k ∈ Finset.range (Γ.maxFaceCard + 1), Γ.eCoeff k * r ^ k`. -/
theorem rank_hierarchicalMatrix_const_eq_sum_eCoeff (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), Γ.eCoeff k * (r : ℤ) ^ k := by
  have hreal : (((hierarchicalMatrix Γ Ω).rank : ℤ) : ℝ) =
      ((∑ k ∈ Finset.range (Γ.maxFaceCard + 1), Γ.eCoeff k * (r : ℤ) ^ k : ℤ) : ℝ) := by
    push_cast
    rw [rank_hierarchicalMatrix_const_eq_evalFineExpHilbertSeries Γ hr_pos hcard,
      evalFineExpHilbertSeries_log_eq_sum_eCoeff Γ hr_pos]
  exact Int.cast_injective hreal

/-- When every coordinate state space `Ω v` has cardinality `r > 0`, the integer rank of
`hierarchicalMatrix Γ Ω` equals `Γ.ePolynomial.eval (r : ℤ)`. -/
theorem rank_hierarchicalMatrix_const_eq_eval_ePolynomial (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) = Γ.ePolynomial.eval (r : ℤ) := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff Γ hr_pos hcard, Γ.ePolynomial_eq_sum_eCoeff,
    Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Simplicial-dimension form of `rank_hierarchicalMatrix_const_eq_sum_eCoeff`: if
`Γ.dimension = (dimΓ : WithBot ℕ∞)`, the `e`-vector polynomial sum runs up to `d = dimΓ + 1`
(over `Finset.range ((dimΓ + 1) + 1)`). -/
theorem rank_hierarchicalMatrix_const_eq_sum_eCoeff_of_dimension_eq
    {Γ : AbstractSimplicialComplex ι} {dimΓ : ℕ} (hd : Γ.dimension = (dimΓ : WithBot ℕ∞))
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ k ∈ Finset.range ((dimΓ + 1) + 1), Γ.eCoeff k * (r : ℤ) ^ k := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff Γ hr_pos hcard,
    Γ.maxFaceCard_eq_add_one_of_dimension_eq hd]

/-- Specialization of `rank_hierarchicalMatrix_const_eq_sum_eCoeff` to `Fin m` variables with
uniform state space `Fin r` (`0 < r`). -/
theorem rank_hierarchicalMatrix_fin_const_eq_sum_eCoeff {m : ℕ}
    (Γ : AbstractSimplicialComplex (Fin m)) {r : ℕ} (hr_pos : 0 < r) :
    ((hierarchicalMatrix Γ (fun _ ↦ Fin r)).rank : ℤ) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), Γ.eCoeff k * (r : ℤ) ^ k :=
  rank_hierarchicalMatrix_const_eq_sum_eCoeff Γ hr_pos fun _ ↦ Fintype.card_fin r

/-- **Strict sharpness of the upper summation index `d = dim(Γ) + 1`.** For every finite abstract
simplicial complex `Γ` of dimension `dimΓ : ℕ` and every uniform outcome count `r > 0`, truncating
the `e`-vector polynomial at `dimΓ` (`Finset.range (dimΓ + 1)`) yields a value strictly smaller
than `(hierarchicalMatrix Γ Ω).rank`, missing the positive top term
`Γ.eCoeff (dimΓ + 1) * r ^ (dimΓ + 1) > 0`. -/
theorem sum_eCoeff_range_dim_lt_rank_hierarchicalMatrix {Γ : AbstractSimplicialComplex ι}
    {dimΓ : ℕ} (hd : Γ.dimension = (dimΓ : WithBot ℕ∞)) {Ω : ι → Type*} [∀ v, Fintype (Ω v)]
    [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r) (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ∑ k ∈ Finset.range (dimΓ + 1), Γ.eCoeff k * (r : ℤ) ^ k <
      ((hierarchicalMatrix Γ Ω).rank : ℤ) := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff_of_dimension_eq hd hr_pos hcard,
    Finset.sum_range_succ (n := dimΓ + 1), lt_add_iff_pos_right,
    ← Γ.maxFaceCard_eq_add_one_of_dimension_eq hd]
  exact mul_pos Γ.eCoeff_maxFaceCard_pos (pow_pos (Nat.cast_pos.mpr hr_pos) _)

/-- Concrete witness on the full `1`-simplex `(⊤ : AbstractSimplicialComplex (Fin 2))` with binary
variables `Fin 2` (`dim = 1`, `r = 2`): `hierarchicalMatrix` has rank `4`, whereas the sum of
`E_k * 2 ^ k` truncated at `dim = 1` (`Finset.range (1 + 1)`) equals `0 ≠ 4`. -/
theorem erratum_thm2_truncation_at_dim_ne_rank :
    (⊤ : AbstractSimplicialComplex (Fin 2)).dimension = (1 : WithBot ℕ∞) ∧
      (hierarchicalMatrix (⊤ : AbstractSimplicialComplex (Fin 2)) (fun _ ↦ Fin 2)).rank = 4 ∧
      (∑ k ∈ Finset.range (1 + 1),
        (⊤ : AbstractSimplicialComplex (Fin 2)).eCoeff k * (2 : ℤ) ^ k) = 0 ∧
      (∑ k ∈ Finset.range (1 + 1),
        (⊤ : AbstractSimplicialComplex (Fin 2)).eCoeff k * (2 : ℤ) ^ k) ≠
        ((hierarchicalMatrix (⊤ : AbstractSimplicialComplex (Fin 2))
          (fun _ ↦ Fin 2)).rank : ℤ) := by
  have hdim : (⊤ : AbstractSimplicialComplex (Fin 2)).dimension = (1 : WithBot ℕ∞) := by
    rw [AbstractSimplicialComplex.dimension_top_of_nonempty]
    simp
  have hrank :
      (hierarchicalMatrix (⊤ : AbstractSimplicialComplex (Fin 2)) (fun _ ↦ Fin 2)).rank = 4 := by
    rw [rank_hierarchicalMatrix_top]
    simp
  have he0 : (⊤ : AbstractSimplicialComplex (Fin 2)).eCoeff 0 = 0 :=
    AbstractSimplicialComplex.eCoeff_top_of_lt (by decide : 0 < Fintype.card (Fin 2))
  have he1 : (⊤ : AbstractSimplicialComplex (Fin 2)).eCoeff 1 = 0 :=
    AbstractSimplicialComplex.eCoeff_top_of_lt (by decide : 1 < Fintype.card (Fin 2))
  have hsum : (∑ k ∈ Finset.range (1 + 1),
      (⊤ : AbstractSimplicialComplex (Fin 2)).eCoeff k * (2 : ℤ) ^ k) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, he0, he1]
    simp
  refine ⟨hdim, hrank, hsum, ?_⟩
  rw [hsum, hrank]
  decide

end EqualOutcomeAndErratum

/-! ### Double-sum face-vector rank formula -/

section DoubleSumFaceVectorRank

variable {ι : Type*} [Fintype ι]

/-- **Double-sum face-vector rank formula.** When every coordinate state space `Ω v` has
cardinality `r > 0`, the integer rank of `hierarchicalMatrix Γ Ω` equals
`∑_{k=0}^d ∑_{i=k}^d (-1)^{i-k} f_{i-1} (i.choose k) r^k` where `d = Γ.maxFaceCard`. -/
theorem rank_hierarchicalMatrix_const_eq_double_sum (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1),
        ∑ i ∈ Finset.Icc k Γ.maxFaceCard,
          (-1 : ℤ) ^ (i - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) *
            (i.choose k : ℤ) * (r : ℤ) ^ k := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff Γ hr_pos hcard]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Γ.eCoeff_eq_sum_faceCount (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.sum_mul]

/-- Factored form of `rank_hierarchicalMatrix_const_eq_double_sum` with `(r : ℤ) ^ k` outside the
inner binomial face-count sum. -/
theorem rank_hierarchicalMatrix_const_eq_double_sum_factored (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1),
        (∑ i ∈ Finset.Icc k Γ.maxFaceCard,
          (-1 : ℤ) ^ (i - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) *
            (i.choose k : ℤ)) * (r : ℤ) ^ k := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff Γ hr_pos hcard]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Γ.eCoeff_eq_sum_faceCount (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Simplicial-dimension form of `rank_hierarchicalMatrix_const_eq_double_sum` with upper index
`d = dimΓ + 1` given `hd : Γ.dimension = (dimΓ : WithBot ℕ∞)`. -/
theorem rank_hierarchicalMatrix_const_eq_double_sum_of_dimension_eq
    {Γ : AbstractSimplicialComplex ι} {dimΓ : ℕ} (hd : Γ.dimension = (dimΓ : WithBot ℕ∞))
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ k ∈ Finset.range ((dimΓ + 1) + 1),
        ∑ i ∈ Finset.Icc k (dimΓ + 1),
          (-1 : ℤ) ^ (i - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) *
            (i.choose k : ℤ) * (r : ℤ) ^ k := by
  rw [rank_hierarchicalMatrix_const_eq_double_sum Γ hr_pos hcard,
    Γ.maxFaceCard_eq_add_one_of_dimension_eq hd]

/-- Specialization of `rank_hierarchicalMatrix_const_eq_double_sum` to `Fin m` variables with
uniform state space `Fin r` (`0 < r`). -/
theorem rank_hierarchicalMatrix_fin_const_eq_double_sum {m : ℕ}
    (Γ : AbstractSimplicialComplex (Fin m)) {r : ℕ} (hr_pos : 0 < r) :
    ((hierarchicalMatrix Γ (fun _ ↦ Fin r)).rank : ℤ) =
      ∑ k ∈ Finset.range (Γ.maxFaceCard + 1),
        ∑ i ∈ Finset.Icc k Γ.maxFaceCard,
          (-1 : ℤ) ^ (i - k) * (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) *
            (i.choose k : ℤ) * (r : ℤ) ^ k :=
  rank_hierarchicalMatrix_const_eq_double_sum Γ hr_pos fun _ ↦ Fintype.card_fin r

end DoubleSumFaceVectorRank

/-! ### DS-hierarchical log-linear models and alternating face-vector rank formula -/

section DSHierarchicalModels

variable {ι : Type*} [Fintype ι]

/-- A probability model `M : Set ((∀ v, Ω v) → ℝ)` is a **Dehn–Sommerville hierarchical log-linear
model** (`IsDSHierarchicalModel Γ Ω M`) if `Γ` satisfies `IsDSHierarchical` and
`M = hierarchicalModel Γ Ω`. -/
def IsDSHierarchicalModel (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (M : Set ((∀ v, Ω v) → ℝ)) : Prop :=
  IsDSHierarchical Γ ∧ M = hierarchicalModel Γ Ω

/-- Definitional formula for `IsDSHierarchicalModel`. -/
theorem isDSHierarchicalModel_def (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (M : Set ((∀ v, Ω v) → ℝ)) :
    IsDSHierarchicalModel Γ Ω M = (IsDSHierarchical Γ ∧ M = hierarchicalModel Γ Ω) := by
  rfl

/-- Unfolding characterization of `IsDSHierarchicalModel`. -/
@[simp, grind =]
theorem isDSHierarchicalModel_iff {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    [∀ v, Fintype (Ω v)] {M : Set ((∀ v, Ω v) → ℝ)} :
    IsDSHierarchicalModel Γ Ω M ↔ IsDSHierarchical Γ ∧ M = hierarchicalModel Γ Ω :=
  Iff.rfl

/-- `hierarchicalModel Γ Ω` is a Dehn–Sommerville hierarchical log-linear model on `(Γ, Ω)` if and
only if `IsDSHierarchical Γ` holds. -/
theorem isDSHierarchicalModel_self (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] :
    IsDSHierarchical Γ ↔ IsDSHierarchicalModel Γ Ω (hierarchicalModel Γ Ω) := by
  rw [isDSHierarchicalModel_iff, and_iff_left rfl]

/-- **Alternating face-vector rank formula for DS-hierarchical models.** If `IsDSHierarchical Γ`
holds and every coordinate state space `Ω v` has cardinality `r > 0`, then the integer rank of
`hierarchicalMatrix Γ Ω` equals `∑_{i=0}^d (-1)^{d - i} f_{i - 1} r^i` where `d = Γ.maxFaceCard`. -/
theorem rank_hierarchicalMatrix_of_isDSHierarchical {Γ : AbstractSimplicialComplex ι}
    (hDS : IsDSHierarchical Γ) {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)]
    {r : ℕ} (hr_pos : 0 < r) (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ i ∈ Finset.range (Γ.maxFaceCard + 1),
        (-1 : ℤ) ^ (Γ.maxFaceCard - i) *
          (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (r : ℤ) ^ i := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff Γ hr_pos hcard]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(isDSHierarchical_iff_eCoeff_eq Γ).mp hDS i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Simplicial-dimension form of `rank_hierarchicalMatrix_of_isDSHierarchical` with upper index
`d = dimΓ + 1` given `hd : Γ.dimension = (dimΓ : WithBot ℕ∞)`. -/
theorem rank_hierarchicalMatrix_of_isDSHierarchical_of_dimension_eq
    {Γ : AbstractSimplicialComplex ι} {dimΓ : ℕ} (hDS : IsDSHierarchical Γ)
    (hd : Γ.dimension = (dimΓ : WithBot ℕ∞)) {Ω : ι → Type*} [∀ v, Fintype (Ω v)]
    [Fintype (∀ v, Ω v)] {r : ℕ} (hr_pos : 0 < r) (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ i ∈ Finset.range ((dimΓ + 1) + 1),
        (-1 : ℤ) ^ ((dimΓ + 1) - i) *
          (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (r : ℤ) ^ i := by
  rw [rank_hierarchicalMatrix_of_isDSHierarchical hDS hr_pos hcard,
    Γ.maxFaceCard_eq_add_one_of_dimension_eq hd]

/-- Specialization of `rank_hierarchicalMatrix_of_isDSHierarchical` to `Fin m` variables with
uniform state space `Fin r` (`0 < r`). -/
theorem rank_hierarchicalMatrix_fin_of_isDSHierarchical {m : ℕ}
    {Γ : AbstractSimplicialComplex (Fin m)} (hDS : IsDSHierarchical Γ) {r : ℕ}
    (hr_pos : 0 < r) :
    ((hierarchicalMatrix Γ (fun _ ↦ Fin r)).rank : ℤ) =
      ∑ i ∈ Finset.range (Γ.maxFaceCard + 1),
        (-1 : ℤ) ^ (Γ.maxFaceCard - i) *
          (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (r : ℤ) ^ i :=
  rank_hierarchicalMatrix_of_isDSHierarchical hDS hr_pos fun _ ↦ Fintype.card_fin r

/-- Model-predicate formulation of `rank_hierarchicalMatrix_of_isDSHierarchical`: if `M` is a
Dehn–Sommerville hierarchical log-linear model on `(Γ, Ω)` and every coordinate state space `Ω v`
has cardinality `r > 0`, then `((hierarchicalMatrix Γ Ω).rank : ℤ)` equals the alternating
face-vector sum `∑_{i=0}^d (-1)^{d - i} f_{i - 1} r^i` where `d = Γ.maxFaceCard`. -/
theorem IsDSHierarchicalModel.rank_hierarchicalMatrix {Γ : AbstractSimplicialComplex ι}
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] {M : Set ((∀ v, Ω v) → ℝ)}
    (hM : IsDSHierarchicalModel Γ Ω M) {r : ℕ} (hr_pos : 0 < r)
    (hcard : ∀ v, Fintype.card (Ω v) = r) :
    ((hierarchicalMatrix Γ Ω).rank : ℤ) =
      ∑ i ∈ Finset.range (Γ.maxFaceCard + 1),
        (-1 : ℤ) ^ (Γ.maxFaceCard - i) *
          (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (r : ℤ) ^ i :=
  rank_hierarchicalMatrix_of_isDSHierarchical hM.1 hr_pos hcard

/-- Embedded submanifold tangent dimension formula for a DS-hierarchical model with uniform outcome
count `r > 0`: at `p ∈ hierarchicalModel Γ Ω`, the integer tangent dimension equals
`(∑_{i=0}^d (-1)^{d - i} f_{i - 1} r^i) - 1`. -/
theorem finrank_tangent_of_isDSHierarchical {Γ : AbstractSimplicialComplex ι}
    (hDS : IsDSHierarchical Γ) {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)]
    {r : ℕ} (hr_pos : 0 < r) (hcard : ∀ v, Fintype.card (Ω v) = r)
    {p : (∀ v, Ω v) → ℝ} (hp : p ∈ hierarchicalModel Γ Ω) :
    (Module.finrank ℝ
        (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (hierarchicalModel Γ Ω) p) : ℤ) =
      (∑ i ∈ Finset.range (Γ.maxFaceCard + 1),
        (-1 : ℤ) ^ (Γ.maxFaceCard - i) *
          (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (r : ℤ) ^ i) - 1 := by
  have : ∀ v, Nonempty (Ω v) := fun v ↦ Fintype.card_pos_iff.mp (hcard v ▸ hr_pos)
  rw [finrank_tangent_hierarchicalModel Γ Ω hp,
    Nat.cast_sub (one_le_rank_hierarchicalMatrix Γ Ω), Nat.cast_one,
    rank_hierarchicalMatrix_of_isDSHierarchical hDS hr_pos hcard]

/-- Degrees-of-freedom (tangent codimension) formula for a DS-hierarchical model with uniform
outcome count `r > 0`: at `p ∈ hierarchicalModel Γ Ω`, the integer tangent codimension inside
`probSimplexInterior (∀ v, Ω v)` equals
`r ^ Fintype.card ι - ∑_{i=0}^d (-1)^{d - i} f_{i - 1} r^i`. -/
theorem codim_tangent_of_isDSHierarchical {Γ : AbstractSimplicialComplex ι}
    (hDS : IsDSHierarchical Γ) {Ω : ι → Type*} [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)]
    {r : ℕ} (hr_pos : 0 < r) (hcard : ∀ v, Fintype.card (Ω v) = r)
    {p : (∀ v, Ω v) → ℝ} (hp : p ∈ hierarchicalModel Γ Ω) :
    ((Module.finrank ℝ
        (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (probSimplexInterior (∀ v, Ω v)) p) -
      Module.finrank ℝ
        (submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (hierarchicalModel Γ Ω) p) : ℕ) : ℤ) =
      (r : ℤ) ^ Fintype.card ι -
        ∑ i ∈ Finset.range (Γ.maxFaceCard + 1),
          (-1 : ℤ) ^ (Γ.maxFaceCard - i) *
            (Γ.faceIdeal.ofSetLowerSet.faceCount i : ℤ) * (r : ℤ) ^ i := by
  have : ∀ v, Nonempty (Ω v) := fun v ↦ Fintype.card_pos_iff.mp (hcard v ▸ hr_pos)
  have hprod : (∏ v : ι, Fintype.card (Ω v)) = r ^ Fintype.card ι := by
    simp [hcard]
  rw [codim_tangent_hierarchicalModel Γ Ω hp,
    Nat.cast_sub (rank_hierarchicalMatrix_le_prod_card Γ Ω), hprod, Nat.cast_pow,
    rank_hierarchicalMatrix_of_isDSHierarchical hDS hr_pos hcard]

end DSHierarchicalModels

end Papers.arxiv_2211_03765
