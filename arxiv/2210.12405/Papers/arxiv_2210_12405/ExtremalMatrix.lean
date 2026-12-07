module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anna A. Taranenko, "Multidimensional threshold matrices and extremal matrices of order 2",
arXiv:2210.12405 (v1), https://arxiv.org/abs/2210.12405. Original paper copyright (c) 2022 Anna A.
Taranenko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Multidimensional Threshold and Extremal Matrices: Definitions and Duality

This module formalizes the foundational definitions, linear-programming duality theorems,
threshold characterizations, equivalence invariance, and motivating conjectures for
$d$-dimensional $(0,1)$-matrices of order $n$ (`(Fin d → Fin n) → Bool`) from the Introduction and
Section 1 of Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of
order $2$* (`arXiv:2210.12405v3`):

1. **Support, hyperplanes, and matrix equivalence**: support `multiSupport`, hyperplanes
   `multiHyperplane` of cardinality $n^{d - 1}$ (`card_multiHyperplane`), multi-index
   and matrix reindexing (`reindexMultiIndexEquiv`, `reindexMultiMatrix`), and
   equivalence up to direction and parallel-hyperplane permutations (`IsMultiMatrixEquiv`,
   `multiMatrixEquivSetoid`).
2. **Polyplexes, polydiagonals, deficiency, and extremal matrices**: polyplexes `IsPolyplex`,
   weights `polyplexWeight`, polydiagonals `IsPolydiagonal` and their weight-$n$
   characterization `isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq`, optimal polyplexes
   `IsOptimalPolyplex`, supremal weight `maxPolyplexWeight`, deficiency
   `deficiency`, and extremal matrices `IsExtremalMultiMatrix` with non-degeneracy
   bounds `IsExtremalMultiMatrix.one_le_dim` and `IsExtremalMultiMatrix.one_le_order`.
3. **Hyperplane covers, rational LP strong duality, complementary slackness, and order-$2$ zero
   weights**: entry coverage `coverEntryWeight`, hyperplane covers
   `IsHyperplaneCover`, cover weights `coverWeight`, optimal covers
   `IsOptimalHyperplaneCover`, infimal weight `minCoverWeight`, weak and strong LP
   duality with rational attainment (`polyplexWeight_le_coverWeight`,
   `exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover`,
   `polyplexWeight_eq_coverWeight_of_optimal`,
   `maxPolyplexWeight_eq_minCoverWeight`), deficiency bounds and rationality
   (`IsExtremalMultiMatrix.deficiency_pos`,
   `IsExtremalMultiMatrix.deficiency_le_one`,
   `IsExtremalMultiMatrix.exists_rat_deficiency`), complementary slackness, and parallel
   zero-weight hyperplanes at order $2$
   (`eq_zero_or_eq_zero_of_isOptimalHyperplaneCover_order_two`).
4. **Threshold matrices, indicator tables, and extremal-to-threshold realization**: threshold
   weight realization `multiMatrixOfWeights`, threshold predicate
   `IsThresholdMultiMatrix`, indicator table `indexTable` and separating-hyperplane
   characterization `isThresholdMultiMatrix_iff_exists_separating_table`, optimal-cover
   realization `IsExtremalMultiMatrix.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover`,
   and equivalence invariance of thresholdness, extremality, and deficiency.
5. **Conjectures on extremal matrices and concrete $2 \times 2$ witness**: per-matrix properties
   `HasUniqueOptimalCover`, `OptimalCoversAreDeficiencyMultiples`, and
   `HasUnitFractionDeficiency`, global conjecture statements
   `UniqueOptimalCoverConjecture`, `DeficiencyMultiplesConjecture`, and
   `UnitFractionDeficiencyConjecture`, and verification of all predicates on the concrete
   $2 \times 2$ matrix with one row of ones and one row of zeros.

## Main declarations

- `multiSupport`, `multiHyperplane`, `card_multiHyperplane`,
  `reindexMultiIndexEquiv`, `reindexMultiMatrix`, `IsMultiMatrixEquiv`,
  `multiMatrixEquivSetoid`.
- `IsPolyplex`, `polyplexWeight`, `IsPolydiagonal`,
  `IsPolyplex.polyplexWeight_le_natCast`,
  `isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq`,
  `IsOptimalPolyplex`, `maxPolyplexWeight`,
  `IsOptimalPolyplex.polyplexWeight_eq_maxPolyplexWeight`,
  `deficiency`, `IsOptimalPolyplex.deficiency_eq`,
  `IsExtremalMultiMatrix`, `IsExtremalMultiMatrix.one_le_dim`,
  `IsExtremalMultiMatrix.one_le_order`.
- `coverEntryWeight`, `coverEntryWeight_eq_sum_multiHyperplane`,
  `IsHyperplaneCover`, `coverWeight`, `IsOptimalHyperplaneCover`,
  `minCoverWeight`, `IsOptimalHyperplaneCover.coverWeight_eq_minCoverWeight`,
  `exists_isHyperplaneCover_coverWeight_eq_natCast`,
  `coverWeight_sub_polyplexWeight_eq`, `polyplexWeight_le_coverWeight`,
  `exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover`,
  `exists_isOptimalPolyplex`, `exists_isOptimalHyperplaneCover`,
  `maxPolyplexWeight_eq_minCoverWeight`, `polyplexWeight_eq_coverWeight_of_optimal`.
- `IsExtremalMultiMatrix.deficiency_pos`,
  `IsExtremalMultiMatrix.deficiency_le_one`,
  `IsExtremalMultiMatrix.exists_rat_deficiency`,
  `coverEntryWeight_eq_one_of_isOptimal_of_pos`,
  `eq_zero_of_isOptimalPolyplex_of_coverEntryWeight_ne_one`,
  `sum_multiHyperplane_eq_one_of_isOptimal_of_pos`,
  `eq_zero_of_isOptimalHyperplaneCover_of_sum_multiHyperplane_ne_one`,
  `duality_complementary_slackness`,
  `eq_zero_or_eq_zero_of_isOptimalHyperplaneCover_order_two`.
- `multiMatrixOfWeights`, `IsThresholdMultiMatrix`, `indexTable`,
  `isThresholdMultiMatrix_iff_exists_separating_table`,
  `IsExtremalMultiMatrix.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover`,
  `IsExtremalMultiMatrix.isThresholdMultiMatrix`,
  `IsExtremalMultiMatrix.exists_isMultiMatrixEquiv_isThresholdMultiMatrix`,
  `IsMultiMatrixEquiv.isThresholdMultiMatrix_iff`,
  `IsMultiMatrixEquiv.isExtremalMultiMatrix_iff`,
  `IsMultiMatrixEquiv.deficiency_eq`.
- `HasUniqueOptimalCover`, `OptimalCoversAreDeficiencyMultiples`,
  `HasUnitFractionDeficiency`, `UniqueOptimalCoverConjecture`,
  `DeficiencyMultiplesConjecture`, `UnitFractionDeficiencyConjecture`,
  `isExtremalMultiMatrix_rowZero_two`, `deficiency_rowZero_two`,
  `hasUniqueOptimalCover_rowZero_two`,
  `optimalCoversAreDeficiencyMultiples_rowZero_two`,
  `hasUnitFractionDeficiency_rowZero_two`.

## Source correspondence

Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
`arXiv:2210.12405v3`, Introduction and Section 1:
- Introduction (lines 47–55) and Section 1 (`\label{sec-prelim}`, lines 74–90):
  `multiSupport`, `multiHyperplane`, `card_multiHyperplane`,
  `reindexMultiIndexEquiv`, `reindexMultiMatrix`, `IsMultiMatrixEquiv`,
  `multiMatrixEquivSetoid`, `IsPolyplex`, `polyplexWeight`,
  `IsPolydiagonal`, `isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq`,
  `IsOptimalPolyplex`, `maxPolyplexWeight`, `deficiency`,
  `IsExtremalMultiMatrix`, `IsExtremalMultiMatrix.deficiency_pos`,
  `IsExtremalMultiMatrix.deficiency_le_one`,
  `IsExtremalMultiMatrix.exists_rat_deficiency`,
  `IsHyperplaneCover`, `IsOptimalHyperplaneCover`,
  `exists_isHyperplaneCover_coverWeight_eq_natCast`,
  `exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover`,
  `polyplexWeight_eq_coverWeight_of_optimal`.
- `\label{dualityutv}` (and order-$2$ consequence on line 102):
  `coverEntryWeight_eq_one_of_isOptimal_of_pos`,
  `eq_zero_of_isOptimalPolyplex_of_coverEntryWeight_ne_one`,
  `sum_multiHyperplane_eq_one_of_isOptimal_of_pos`,
  `eq_zero_of_isOptimalHyperplaneCover_of_sum_multiHyperplane_ne_one`,
  `duality_complementary_slackness`,
  `eq_zero_or_eq_zero_of_isOptimalHyperplaneCover_order_two`.
- Threshold definitions and indicator-table characterization (lines 106–110):
  `multiMatrixOfWeights`, `IsThresholdMultiMatrix`, `indexTable`,
  `isThresholdMultiMatrix_iff_exists_separating_table`.
- `\label{coverextr}`:
  `IsExtremalMultiMatrix.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover`,
  `IsExtremalMultiMatrix.isThresholdMultiMatrix`,
  `IsExtremalMultiMatrix.exists_isMultiMatrixEquiv_isThresholdMultiMatrix`.
- `\label{uniquecon}`: `HasUniqueOptimalCover`, `UniqueOptimalCoverConjecture`.
- `\label{defmulti}`: `OptimalCoversAreDeficiencyMultiples`,
  `DeficiencyMultiplesConjecture`.
- `\label{defcon}`: `HasUnitFractionDeficiency`, `UnitFractionDeficiencyConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12405

open scoped Matrix

/-! ### 1. Support, hyperplanes, and matrix equivalence -/

/-- The support of a $d$-dimensional $(0,1)$-matrix $A$ of order $n$: the finite set of
multi-indices $\alpha : \mathrm{Fin}\, d \to \mathrm{Fin}\, n$ with $A(\alpha) = \mathrm{true}$. -/
def multiSupport {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun α ↦ A α

lemma multiSupport_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    multiSupport A = Finset.univ.filter fun α ↦ A α := rfl

@[simp, grind =] lemma mem_multiSupport_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {α : Fin d → Fin n} : α ∈ multiSupport A ↔ A α = true := by
  simp [multiSupport]

/-- The $j$-th hyperplane $\Gamma_{i,j} = \{\alpha \mid \alpha_i = j\}$ of direction $i$ in the
multi-index space $\mathrm{Fin}\, d \to \mathrm{Fin}\, n$. -/
def multiHyperplane (d n : ℕ) (i : Fin d) (j : Fin n) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun α ↦ α i = j

lemma multiHyperplane_def (d n : ℕ) (i : Fin d) (j : Fin n) :
    multiHyperplane d n i j = Finset.univ.filter fun α ↦ α i = j := rfl

@[simp, grind =] lemma mem_multiHyperplane_iff {d n : ℕ} {i : Fin d} {j : Fin n}
    {α : Fin d → Fin n} : α ∈ multiHyperplane d n i j ↔ α i = j := by
  simp [multiHyperplane]

/-- Fiberwise decomposition of a sum over all multi-indices along the parallel hyperplanes of a
given direction `i`. -/
theorem sum_multiHyperplane {M : Type*} [AddCommMonoid M] {d n : ℕ} (i : Fin d)
    (f : (Fin d → Fin n) → M) :
    (∑ j : Fin n, ∑ α ∈ multiHyperplane d n i j, f α) = ∑ α : Fin d → Fin n, f α := by
  simpa [multiHyperplane] using
    (Finset.sum_fiberwise (s := Finset.univ) (g := fun α : Fin d → Fin n ↦ α i) (f := f))

/-- Every hyperplane $\Gamma_{i,j}$ in $\mathrm{Fin}\, d \to \mathrm{Fin}\, n$ has cardinality
$n^{d - 1}$. -/
theorem card_multiHyperplane (d n : ℕ) (i : Fin d) (j : Fin n) :
    (multiHyperplane d n i j).card = n ^ (d - 1) := by
  let e : {α : Fin d → Fin n // α ∈ multiHyperplane d n i j} ≃ ({k : Fin d // k ≠ i} → Fin n) :=
    { toFun := fun α k ↦ α.1 k.1
      invFun := fun β ↦ ⟨fun k ↦ if hk : k = i then j else β ⟨k, hk⟩, by simp⟩
      left_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <| funext fun k ↦ by
        rw [mem_multiHyperplane_iff] at hα
        by_cases hk : k = i
        · subst hk; simp [hα]
        · simp [hk]
      right_inv := fun β ↦ funext fun ⟨k, hk⟩ ↦ by simp [hk] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
  have hsub : Fintype.card {k : Fin d // k ≠ i} = d - 1 := by
    simp
  rwa [hsub] at hcard

/-- Bijection on multi-indices $\mathrm{Fin}\, d \to \mathrm{Fin}\, n$ induced by a direction
permutation $\pi \in S_d$ and hyperplane permutations $\sigma_i \in S_n$:
$\alpha \mapsto (i \mapsto \sigma_i(\alpha(\pi(i))))$. -/
def reindexMultiIndexEquiv {d n : ℕ} (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n)) :
    (Fin d → Fin n) ≃ (Fin d → Fin n) where
  toFun α i := σ i (α (π i))
  invFun β i := (σ (π.symm i)).symm (β (π.symm i))
  left_inv α := by ext i; simp
  right_inv β := by ext i; simp

@[simp, grind =] lemma reindexMultiIndexEquiv_apply {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (α : Fin d → Fin n) (i : Fin d) :
    reindexMultiIndexEquiv π σ α i = σ i (α (π i)) := rfl

@[simp, grind =] lemma reindexMultiIndexEquiv_symm_apply {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (β : Fin d → Fin n) (i : Fin d) :
    (reindexMultiIndexEquiv π σ).symm β i = (σ (π.symm i)).symm (β (π.symm i)) := rfl

/-- Reindexing of a $d$-dimensional $(0,1)$-matrix $B$ of order $n$ by a direction permutation
$\pi \in S_d$ and parallel-hyperplane permutations $\sigma_i \in S_n$. -/
def reindexMultiMatrix {d n : ℕ} (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n))
    (B : (Fin d → Fin n) → Bool) : (Fin d → Fin n) → Bool :=
  fun α ↦ B (fun i ↦ σ i (α (π i)))

lemma reindexMultiMatrix_def {d n : ℕ} (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n))
    (B : (Fin d → Fin n) → Bool) :
    reindexMultiMatrix π σ B = fun α ↦ B (fun i ↦ σ i (α (π i))) := rfl

@[simp, grind =] lemma reindexMultiMatrix_apply {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (B : (Fin d → Fin n) → Bool) (α : Fin d → Fin n) :
    reindexMultiMatrix π σ B α = B (fun i ↦ σ i (α (π i))) := rfl

lemma reindexMultiMatrix_eq_comp {d n : ℕ} (π : Equiv.Perm (Fin d))
    (σ : Fin d → Equiv.Perm (Fin n)) (B : (Fin d → Fin n) → Bool) :
    reindexMultiMatrix π σ B = B ∘ reindexMultiIndexEquiv π σ := rfl

@[simp] lemma reindexMultiMatrix_refl {d n : ℕ} (B : (Fin d → Fin n) → Bool) :
    reindexMultiMatrix (Equiv.refl (Fin d)) (fun _ ↦ Equiv.refl (Fin n)) B = B := by
  ext α; simp

lemma reindexMultiMatrix_reindexMultiMatrix {d n : ℕ} (π₁ π₂ : Equiv.Perm (Fin d))
    (σ₁ σ₂ : Fin d → Equiv.Perm (Fin n)) (C : (Fin d → Fin n) → Bool) :
    reindexMultiMatrix π₁ σ₁ (reindexMultiMatrix π₂ σ₂ C) =
      reindexMultiMatrix (π₂.trans π₁) (fun k ↦ (σ₁ (π₂ k)).trans (σ₂ k)) C := by
  ext α; simp

/-- Equivalence of $d$-dimensional $(0,1)$-matrices of order $n$ up to permutations of directions
and permutations of parallel hyperplanes. -/
def IsMultiMatrixEquiv {d n : ℕ} (A B : (Fin d → Fin n) → Bool) : Prop :=
  ∃ (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n)), A = reindexMultiMatrix π σ B

lemma isMultiMatrixEquiv_def {d n : ℕ} (A B : (Fin d → Fin n) → Bool) :
    IsMultiMatrixEquiv A B =
      (∃ (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n)),
        A = reindexMultiMatrix π σ B) := rfl

lemma isMultiMatrixEquiv_iff {d n : ℕ} {A B : (Fin d → Fin n) → Bool} :
    IsMultiMatrixEquiv A B ↔
      ∃ (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n)),
        A = reindexMultiMatrix π σ B := .rfl

/-- Matrix equivalence is reflexive. -/
@[refl] theorem IsMultiMatrixEquiv.refl {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    IsMultiMatrixEquiv A A :=
  ⟨Equiv.refl (Fin d), fun _ ↦ Equiv.refl (Fin n), (reindexMultiMatrix_refl A).symm⟩

/-- Matrix equivalence is symmetric. -/
@[symm] theorem IsMultiMatrixEquiv.symm {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : IsMultiMatrixEquiv B A := by
  rcases h with ⟨π, σ, rfl⟩
  refine ⟨π.symm, fun k ↦ (σ (π.symm k)).symm, ?_⟩
  ext β
  simp

/-- Matrix equivalence is transitive. -/
theorem IsMultiMatrixEquiv.trans {d n : ℕ} {A B C : (Fin d → Fin n) → Bool}
    (hAB : IsMultiMatrixEquiv A B) (hBC : IsMultiMatrixEquiv B C) : IsMultiMatrixEquiv A C := by
  rcases hAB with ⟨π₁, σ₁, rfl⟩
  rcases hBC with ⟨π₂, σ₂, rfl⟩
  exact ⟨π₂.trans π₁, fun k ↦ (σ₁ (π₂ k)).trans (σ₂ k),
    reindexMultiMatrix_reindexMultiMatrix π₁ π₂ σ₁ σ₂ C⟩

/-- The `Setoid` of $d$-dimensional $(0,1)$-matrices of order $n$ under `IsMultiMatrixEquiv`. -/
def multiMatrixEquivSetoid (d n : ℕ) : Setoid ((Fin d → Fin n) → Bool) where
  r := IsMultiMatrixEquiv
  iseqv := ⟨IsMultiMatrixEquiv.refl, IsMultiMatrixEquiv.symm, IsMultiMatrixEquiv.trans⟩

@[simp, grind =] lemma multiMatrixEquivSetoid_r {d n : ℕ} (A B : (Fin d → Fin n) → Bool) :
    (multiMatrixEquivSetoid d n).r A B ↔ IsMultiMatrixEquiv A B := .rfl

/-! ### 2. Polyplexes, polydiagonals, extremal matrices, and deficiency -/

/-- A polyplex in a $d$-dimensional $(0,1)$-matrix $A$ of order $n$: a nonnegative real weight
assignment $K$ supported on $A$ whose sum on every hyperplane $\Gamma_{i,j}$ is at most $1$. -/
def IsPolyplex {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) : Prop :=
  (∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
    (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α ≤ 1)

lemma isPolyplex_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) :
    IsPolyplex A K = ((∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
      (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α ≤ 1)) := rfl

@[simp, grind =] lemma isPolyplex_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} :
    IsPolyplex A K ↔ (∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
      (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α ≤ 1) := .rfl

/-- Every entry of a polyplex is nonnegative. -/
theorem IsPolyplex.nonneg {d n : ℕ} {A : (Fin d → Fin n) → Bool} {K : (Fin d → Fin n) → ℝ}
    (hK : IsPolyplex A K) (α : Fin d → Fin n) : 0 ≤ K α := hK.1 α

/-- A polyplex vanishes outside the support of $A$. -/
theorem IsPolyplex.eq_zero_of_eq_false {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K) {α : Fin d → Fin n} (hα : A α = false) :
    K α = 0 := hK.2.1 α hα

/-- The sum of a polyplex over any hyperplane $\Gamma_{i,j}$ is at most $1$. -/
theorem IsPolyplex.sum_multiHyperplane_le_one {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K) (i : Fin d) (j : Fin n) :
    ∑ α ∈ multiHyperplane d n i j, K α ≤ 1 := hK.2.2 i j

/-- The zero weight function is a polyplex in every matrix $A$. -/
theorem isPolyplex_zero {d n : ℕ} (A : (Fin d → Fin n) → Bool) : IsPolyplex A 0 :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩

/-- Total weight $\sum_\alpha K(\alpha)$ of a weight assignment $K$ on $\mathrm{Fin}\, d \to
\mathrm{Fin}\, n$. -/
def polyplexWeight {d n : ℕ} (K : (Fin d → Fin n) → ℝ) : ℝ := ∑ α, K α

lemma polyplexWeight_def {d n : ℕ} (K : (Fin d → Fin n) → ℝ) :
    polyplexWeight K = ∑ α, K α := rfl

@[simp, grind =] lemma polyplexWeight_zero (d n : ℕ) :
    polyplexWeight (0 : (Fin d → Fin n) → ℝ) = 0 := by
  simp [polyplexWeight]

/-- Every polyplex has nonnegative total weight. -/
theorem IsPolyplex.polyplexWeight_nonneg {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K) : 0 ≤ polyplexWeight K :=
  Finset.sum_nonneg fun α _ ↦ hK.nonneg α

/-- A polydiagonal (fractional diagonal) in a $d$-dimensional $(0,1)$-matrix $A$ of order $n$: a
nonnegative weight assignment $K$ supported on $A$ whose sum on every hyperplane $\Gamma_{i,j}$
equals $1$. -/
def IsPolydiagonal {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) : Prop :=
  (∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
    (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α = 1)

lemma isPolydiagonal_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) :
    IsPolydiagonal A K = ((∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
      (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α = 1)) := rfl

@[simp, grind =] lemma isPolydiagonal_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} :
    IsPolydiagonal A K ↔ (∀ α, 0 ≤ K α) ∧ (∀ α, A α = false → K α = 0) ∧
      (∀ (i : Fin d) (j : Fin n), ∑ α ∈ multiHyperplane d n i j, K α = 1) := .rfl

/-- Every polydiagonal is a polyplex. -/
theorem IsPolydiagonal.isPolyplex {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsPolydiagonal A K) : IsPolyplex A K :=
  ⟨hK.1, hK.2.1, fun i j ↦ (hK.2.2 i j).le⟩

/-- In positive dimension $d \ge 1$, the weight of any polyplex in a matrix of order $n$ is at
most $n$. -/
theorem IsPolyplex.polyplexWeight_le_natCast {d n : ℕ} (hd : 1 ≤ d) {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsPolyplex A K) : polyplexWeight K ≤ n := by
  let i₀ : Fin d := ⟨0, by omega⟩
  rw [polyplexWeight_def, ← sum_multiHyperplane i₀]
  calc
    (∑ j : Fin n, ∑ α ∈ multiHyperplane d n i₀ j, K α) ≤ ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hK.sum_multiHyperplane_le_one i₀ j
    _ = n := by simp

/-- In positive dimension $d \ge 1$, polydiagonals in $A$ are precisely polyplexes in $A$ of total
weight $n$. -/
theorem isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq {d n : ℕ} (hd : 1 ≤ d)
    {A : (Fin d → Fin n) → Bool} {K : (Fin d → Fin n) → ℝ} :
    IsPolydiagonal A K ↔ IsPolyplex A K ∧ polyplexWeight K = n := by
  refine ⟨fun hK ↦ ⟨hK.isPolyplex, ?_⟩, fun ⟨hK, hw⟩ ↦ ⟨hK.1, hK.2.1, fun i j ↦ ?_⟩⟩
  · let i₀ : Fin d := ⟨0, by omega⟩
    rw [polyplexWeight_def, ← sum_multiHyperplane i₀]
    simp [hK.2.2 i₀]
  · have hsum : ∑ j' : Fin n, (1 - ∑ α ∈ multiHyperplane d n i j', K α) = 0 := by
      rw [Finset.sum_sub_distrib, sum_multiHyperplane i]
      simp [← polyplexWeight_def, hw]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      sub_nonneg.mpr (hK.sum_multiHyperplane_le_one i j')).mp hsum j (Finset.mem_univ j)
    linarith

/-- An optimal polyplex in $A$: a polyplex in $A$ maximizing `polyplexWeight` among all polyplexes
in $A$. -/
def IsOptimalPolyplex {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) : Prop :=
  IsPolyplex A K ∧ ∀ K', IsPolyplex A K' → polyplexWeight K' ≤ polyplexWeight K

lemma isOptimalPolyplex_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) :
    IsOptimalPolyplex A K =
      (IsPolyplex A K ∧ ∀ K', IsPolyplex A K' → polyplexWeight K' ≤ polyplexWeight K) := rfl

@[simp, grind =] lemma isOptimalPolyplex_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} :
    IsOptimalPolyplex A K ↔
      IsPolyplex A K ∧ ∀ K', IsPolyplex A K' → polyplexWeight K' ≤ polyplexWeight K := .rfl

/-- An optimal polyplex is a polyplex. -/
theorem IsOptimalPolyplex.isPolyplex {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsOptimalPolyplex A K) : IsPolyplex A K := hK.1

/-- Supremal polyplex weight $\sup \{W \mid \exists K,\; \mathrm{IsPolyplex}(A, K) \land W =
\mathrm{polyplexWeight}(K)\}$ of a matrix $A$. -/
noncomputable def maxPolyplexWeight {d n : ℕ} (A : (Fin d → Fin n) → Bool) : ℝ :=
  sSup {w : ℝ | ∃ K, IsPolyplex A K ∧ polyplexWeight K = w}

lemma maxPolyplexWeight_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    maxPolyplexWeight A = sSup {w : ℝ | ∃ K, IsPolyplex A K ∧ polyplexWeight K = w} := rfl

/-- The weight of any optimal polyplex in $A$ equals `maxPolyplexWeight A`. -/
theorem IsOptimalPolyplex.polyplexWeight_eq_maxPolyplexWeight {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} {K : (Fin d → Fin n) → ℝ} (hK : IsOptimalPolyplex A K) :
    polyplexWeight K = maxPolyplexWeight A :=
  (show IsGreatest {w : ℝ | ∃ K', IsPolyplex A K' ∧ polyplexWeight K' = w} (polyplexWeight K) from
    ⟨⟨K, hK.1, rfl⟩, by rintro _ ⟨K', hK', rfl⟩; exact hK.2 K' hK'⟩).csSup_eq.symm

/-- The deficiency $\delta(A) = n - \mathrm{maxPolyplexWeight}(A)$ of a $d$-dimensional
$(0,1)$-matrix $A$ of order $n$. -/
noncomputable def deficiency {d n : ℕ} (A : (Fin d → Fin n) → Bool) : ℝ :=
  (n : ℝ) - maxPolyplexWeight A

lemma deficiency_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    deficiency A = (n : ℝ) - maxPolyplexWeight A := rfl

/-- For any optimal polyplex $K$ in $A$, the deficiency of $A$ equals
$n - \mathrm{polyplexWeight}(K)$. -/
theorem IsOptimalPolyplex.deficiency_eq {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} (hK : IsOptimalPolyplex A K) :
    deficiency A = (n : ℝ) - polyplexWeight K := by
  rw [deficiency_def, hK.polyplexWeight_eq_maxPolyplexWeight]

/-- A $d$-dimensional $(0,1)$-matrix $A$ of order $n$ is extremal (with respect to polydiagonals)
if $A$ admits no polydiagonal, whereas flipping any zero entry $\beta$ of $A$ to $\mathrm{true}$
produces a matrix admitting a polydiagonal. -/
def IsExtremalMultiMatrix {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  (¬ ∃ K, IsPolydiagonal A K) ∧
    ∀ β, A β = false → ∃ K, IsPolydiagonal (Function.update A β true) K

lemma isExtremalMultiMatrix_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    IsExtremalMultiMatrix A = ((¬ ∃ K, IsPolydiagonal A K) ∧
      ∀ β, A β = false → ∃ K, IsPolydiagonal (Function.update A β true) K) := rfl

@[simp, grind =] lemma isExtremalMultiMatrix_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool} :
    IsExtremalMultiMatrix A ↔ (¬ ∃ K, IsPolydiagonal A K) ∧
      ∀ β, A β = false → ∃ K, IsPolydiagonal (Function.update A β true) K := .rfl

/-- Every extremal multidimensional matrix has positive dimension $d \ge 1$ (since at $d = 0$ the
zero weight assignment vacuously forms a polydiagonal). -/
theorem IsExtremalMultiMatrix.one_le_dim {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  exact hA.1 ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun i ↦ i.elim0⟩

/-- Every extremal multidimensional matrix has positive order $n \ge 1$ (since at $n = 0$ the zero
weight assignment vacuously forms a polydiagonal). -/
theorem IsExtremalMultiMatrix.one_le_order {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  exact hA.1 ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ j ↦ j.elim0⟩

/-- Every extremal multidimensional matrix has at least one zero entry (otherwise the main
diagonal carries a polydiagonal). -/
theorem IsExtremalMultiMatrix.exists_eq_false {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : ∃ β, A β = false := by
  by_contra h
  push Not at h
  have hd : 1 ≤ d := hA.one_le_dim
  let i₀ : Fin d := ⟨0, by omega⟩
  classical
  let K : (Fin d → Fin n) → ℝ := fun α ↦ if α = fun _ ↦ α i₀ then 1 else 0
  refine hA.1 ⟨K, fun α ↦ by positivity, fun α hα ↦ absurd hα (h α), fun i j ↦ ?_⟩
  have hmem : (fun _ : Fin d ↦ j) ∈ multiHyperplane d n i j := by simp
  rw [Finset.sum_eq_single (fun _ : Fin d ↦ j)]
  · simp [K]
  · intro α hα hne
    rw [mem_multiHyperplane_iff] at hα
    have hnot : ¬ (α = fun _ : Fin d ↦ α i₀) := by
      intro hconst
      have hi : α i = α i₀ := congrFun hconst i
      exact hne (hconst.trans (funext fun _ ↦ (hi.symm.trans hα)))
    simp [K, hnot]
  · intro habs; exact absurd hmem habs

/-! ### 3. Hyperplane covers, LP strong duality, rationality, and complementary slackness -/

/-- Total hyperplane weight $\sum_{i=1}^d \Lambda_{i, \alpha_i}$ covering a multi-index $\alpha$
under a weight table $\Lambda : \mathrm{Fin}\, d \to \mathrm{Fin}\, n \to \mathbb{R}$. -/
def coverEntryWeight {d n : ℕ} (Λ : Fin d → Fin n → ℝ) (α : Fin d → Fin n) : ℝ :=
  ∑ i : Fin d, Λ i (α i)

lemma coverEntryWeight_def {d n : ℕ} (Λ : Fin d → Fin n → ℝ) (α : Fin d → Fin n) :
    coverEntryWeight Λ α = ∑ i : Fin d, Λ i (α i) := rfl

/-- Expression of `coverEntryWeight Λ α` as the sum of $\Lambda_{i,j}$ over all hyperplanes
$\Gamma_{i,j}$ containing $\alpha$. -/
theorem coverEntryWeight_eq_sum_multiHyperplane {d n : ℕ} (Λ : Fin d → Fin n → ℝ)
    (α : Fin d → Fin n) :
    coverEntryWeight Λ α =
      ∑ i : Fin d, ∑ j : Fin n, if α ∈ multiHyperplane d n i j then Λ i j else 0 := by
  simp [coverEntryWeight]

/-- A hyperplane cover of a $d$-dimensional $(0,1)$-matrix $A$ of order $n$: a nonnegative
$(d \times n)$-table $\Lambda$ covering every support entry of $A$ with total weight at least
$1$. -/
def IsHyperplaneCover {d n : ℕ} (A : (Fin d → Fin n) → Bool) (Λ : Fin d → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ Λ i j) ∧ (∀ α, A α = true → 1 ≤ coverEntryWeight Λ α)

lemma isHyperplaneCover_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) (Λ : Fin d → Fin n → ℝ) :
    IsHyperplaneCover A Λ =
      ((∀ i j, 0 ≤ Λ i j) ∧ (∀ α, A α = true → 1 ≤ coverEntryWeight Λ α)) := rfl

@[simp, grind =] lemma isHyperplaneCover_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} :
    IsHyperplaneCover A Λ ↔
      (∀ i j, 0 ≤ Λ i j) ∧ (∀ α, A α = true → 1 ≤ coverEntryWeight Λ α) := .rfl

/-- Every entry of a hyperplane cover is nonnegative. -/
theorem IsHyperplaneCover.nonneg {d n : ℕ} {A : (Fin d → Fin n) → Bool} {Λ : Fin d → Fin n → ℝ}
    (hΛ : IsHyperplaneCover A Λ) (i : Fin d) (j : Fin n) : 0 ≤ Λ i j := hΛ.1 i j

/-- Every support entry of $A$ has coverage weight at least $1$ under a hyperplane cover. -/
theorem IsHyperplaneCover.one_le_coverEntryWeight {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} (hΛ : IsHyperplaneCover A Λ) {α : Fin d → Fin n}
    (hα : A α = true) : 1 ≤ coverEntryWeight Λ α := hΛ.2 α hα

/-- Total weight $\sum_{i, j} \Lambda_{i, j}$ of a hyperplane weight table $\Lambda$. -/
def coverWeight {d n : ℕ} (Λ : Fin d → Fin n → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin n, Λ i j

lemma coverWeight_def {d n : ℕ} (Λ : Fin d → Fin n → ℝ) :
    coverWeight Λ = ∑ i : Fin d, ∑ j : Fin n, Λ i j := rfl

/-- An optimal hyperplane cover of $A$: a hyperplane cover minimizing `coverWeight` among all
hyperplane covers of $A$. -/
def IsOptimalHyperplaneCover {d n : ℕ} (A : (Fin d → Fin n) → Bool)
    (Λ : Fin d → Fin n → ℝ) : Prop :=
  IsHyperplaneCover A Λ ∧ ∀ Λ', IsHyperplaneCover A Λ' → coverWeight Λ ≤ coverWeight Λ'

lemma isOptimalHyperplaneCover_def {d n : ℕ} (A : (Fin d → Fin n) → Bool)
    (Λ : Fin d → Fin n → ℝ) :
    IsOptimalHyperplaneCover A Λ =
      (IsHyperplaneCover A Λ ∧
        ∀ Λ', IsHyperplaneCover A Λ' → coverWeight Λ ≤ coverWeight Λ') := rfl

@[simp, grind =] lemma isOptimalHyperplaneCover_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} :
    IsOptimalHyperplaneCover A Λ ↔
      IsHyperplaneCover A Λ ∧
        ∀ Λ', IsHyperplaneCover A Λ' → coverWeight Λ ≤ coverWeight Λ' := .rfl

/-- An optimal hyperplane cover is a hyperplane cover. -/
theorem IsOptimalHyperplaneCover.isHyperplaneCover {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} (hΛ : IsOptimalHyperplaneCover A Λ) : IsHyperplaneCover A Λ := hΛ.1

/-- Infimal hyperplane-cover weight $\inf \{W \mid \exists \Lambda,\;
\mathrm{IsHyperplaneCover}(A, \Lambda) \land W = \mathrm{coverWeight}(\Lambda)\}$ of a matrix
$A$. -/
noncomputable def minCoverWeight {d n : ℕ} (A : (Fin d → Fin n) → Bool) : ℝ :=
  sInf {w : ℝ | ∃ Λ, IsHyperplaneCover A Λ ∧ coverWeight Λ = w}

lemma minCoverWeight_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    minCoverWeight A = sInf {w : ℝ | ∃ Λ, IsHyperplaneCover A Λ ∧ coverWeight Λ = w} := rfl

/-- The weight of any optimal hyperplane cover of $A$ equals `minCoverWeight A`. -/
theorem IsOptimalHyperplaneCover.coverWeight_eq_minCoverWeight {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} {Λ : Fin d → Fin n → ℝ} (hΛ : IsOptimalHyperplaneCover A Λ) :
    coverWeight Λ = minCoverWeight A :=
  (show IsLeast {w : ℝ | ∃ Λ', IsHyperplaneCover A Λ' ∧ coverWeight Λ' = w} (coverWeight Λ) from
    ⟨⟨Λ, hΛ.1, rfl⟩, by rintro _ ⟨Λ', hΛ', rfl⟩; exact hΛ.2 Λ' hΛ'⟩).csInf_eq.symm

/-- In positive dimension $d \ge 1$, every $d$-dimensional $(0,1)$-matrix $A$ of order $n$ admits a
hyperplane cover of weight $n$ (assigning weight $1$ to all $n$ parallel hyperplanes of a single
direction). -/
theorem exists_isHyperplaneCover_coverWeight_eq_natCast {d n : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → Fin n) → Bool) :
    ∃ Λ : Fin d → Fin n → ℝ, IsHyperplaneCover A Λ ∧ coverWeight Λ = n := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨fun i _ ↦ if i = i₀ then 1 else 0, ⟨fun i _ ↦ by positivity, fun α _ ↦ ?_⟩, ?_⟩
  · simp [coverEntryWeight]
  · simp [coverWeight]

/-- Exact primal-dual slack identity between any hyperplane table $\Lambda$ and any entry weight
assignment $K$. -/
theorem coverWeight_sub_polyplexWeight_eq {d n : ℕ} (Λ : Fin d → Fin n → ℝ)
    (K : (Fin d → Fin n) → ℝ) :
    coverWeight Λ - polyplexWeight K =
      (∑ i : Fin d, ∑ j : Fin n, Λ i j * (1 - ∑ α ∈ multiHyperplane d n i j, K α)) +
        ∑ α : Fin d → Fin n, K α * (coverEntryWeight Λ α - 1) := by
  have hcross :
      (∑ i : Fin d, ∑ j : Fin n, Λ i j * ∑ α ∈ multiHyperplane d n i j, K α) =
        ∑ α : Fin d → Fin n, K α * coverEntryWeight Λ α := by
    calc
      (∑ i : Fin d, ∑ j : Fin n, Λ i j * ∑ α ∈ multiHyperplane d n i j, K α)
          = ∑ i : Fin d, ∑ j : Fin n, ∑ α ∈ multiHyperplane d n i j, Λ i (α i) * K α := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            rw [mem_multiHyperplane_iff.mp hα]
      _ = ∑ i : Fin d, ∑ α : Fin d → Fin n, Λ i (α i) * K α := by
            refine Finset.sum_congr rfl fun i _ ↦ sum_multiHyperplane i _
      _ = ∑ α : Fin d → Fin n, ∑ i : Fin d, Λ i (α i) * K α := Finset.sum_comm
      _ = ∑ α : Fin d → Fin n, K α * coverEntryWeight Λ α := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [coverEntryWeight_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h1 :
      (∑ i : Fin d, ∑ j : Fin n, Λ i j * (1 - ∑ α ∈ multiHyperplane d n i j, K α)) =
        coverWeight Λ - ∑ α : Fin d → Fin n, K α * coverEntryWeight Λ α := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← coverWeight_def, hcross]
  have h2 :
      (∑ α : Fin d → Fin n, K α * (coverEntryWeight Λ α - 1)) =
        (∑ α : Fin d → Fin n, K α * coverEntryWeight Λ α) - polyplexWeight K := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← polyplexWeight_def]
  linarith

private lemma entry_slack_nonneg {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} {Λ : Fin d → Fin n → ℝ}
    (hK : IsPolyplex A K) (hΛ : IsHyperplaneCover A Λ) (α : Fin d → Fin n) :
    0 ≤ K α * (coverEntryWeight Λ α - 1) := by
  cases hA : A α
  · rw [hK.eq_zero_of_eq_false hA, zero_mul]
  · exact mul_nonneg (hK.nonneg α) (sub_nonneg.mpr (hΛ.one_le_coverEntryWeight hA))

private lemma hyperplane_slack_nonneg {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} {Λ : Fin d → Fin n → ℝ}
    (hK : IsPolyplex A K) (hΛ : IsHyperplaneCover A Λ) (i : Fin d) (j : Fin n) :
    0 ≤ Λ i j * (1 - ∑ α ∈ multiHyperplane d n i j, K α) :=
  mul_nonneg (hΛ.nonneg i j) (sub_nonneg.mpr (hK.sum_multiHyperplane_le_one i j))

/-- **Weak LP duality for polyplexes and hyperplane covers**: for every polyplex $K$ and every
hyperplane cover $\Lambda$ of $A$, `polyplexWeight K ≤ coverWeight Λ`. -/
theorem polyplexWeight_le_coverWeight {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {K : (Fin d → Fin n) → ℝ} {Λ : Fin d → Fin n → ℝ}
    (hK : IsPolyplex A K) (hΛ : IsHyperplaneCover A Λ) :
    polyplexWeight K ≤ coverWeight Λ := by
  have hsub := coverWeight_sub_polyplexWeight_eq Λ K
  have h1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin n, Λ i j * (1 - ∑ α ∈ multiHyperplane d n i j, K α) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hyperplane_slack_nonneg hK hΛ i j
  have h2 : 0 ≤ ∑ α : Fin d → Fin n, K α * (coverEntryWeight Λ α - 1) :=
    Finset.sum_nonneg fun α _ ↦ entry_slack_nonneg hK hΛ α
  linarith

/-- **Strong LP duality and rational attainment**: in positive dimension $d \ge 1$, every
$d$-dimensional $(0,1)$-matrix $A$ of order $n$ admits a rational-valued optimal polyplex and a
rational-valued optimal hyperplane cover (optimal over all real polyplexes and real hyperplane
covers) of equal total weight. -/
theorem exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover {d n : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → Fin n) → Bool) :
    ∃ (K : (Fin d → Fin n) → ℚ) (Λ : Fin d → Fin n → ℚ),
      IsOptimalPolyplex A (fun α ↦ (K α : ℝ)) ∧
        IsOptimalHyperplaneCover A (fun i j ↦ (Λ i j : ℝ)) ∧
        polyplexWeight (fun α ↦ (K α : ℝ)) = coverWeight (fun i j ↦ (Λ i j : ℝ)) := by
  classical
  let M : Matrix {α : Fin d → Fin n // A α = true} (Fin d × Fin n) ℚ :=
    Matrix.of fun α p ↦ if α.1 p.1 = p.2 then 1 else 0
  let b : {α : Fin d → Fin n // A α = true} → ℚ := fun _ ↦ 1
  let c : Fin d × Fin n → ℚ := fun _ ↦ 1
  let i₀ : Fin d := ⟨0, by omega⟩
  have hmulVec : ∀ (x : Fin d × Fin n → ℚ) (α : {α : Fin d → Fin n // A α = true}),
      (M *ᵥ x) α = ∑ i : Fin d, x (i, α.1 i) := fun x α ↦ by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hP : ∃ x, LinearProgramming.IsIneqPrimalFeasible M b x := by
    refine ⟨fun p ↦ if p.1 = i₀ then 1 else 0, ?_⟩
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    exact ⟨fun α ↦ by simp [hmulVec, b], fun p ↦ by positivity⟩
  have hD : ∃ y, LinearProgramming.IsIneqDualFeasible M c y := by
    refine ⟨(0 : {α : Fin d → Fin n // A α = true} → ℚ), ?_⟩
    rw [LinearProgramming.isIneqDualFeasible_iff]
    exact ⟨fun _ ↦ by simp [c], fun _ ↦ le_refl (0 : ℚ)⟩
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hxF := (LinearProgramming.isIneqPrimalOptimal_iff.mp hx).1
  have hyF := (LinearProgramming.isIneqDualOptimal_iff.mp hy).1
  rw [LinearProgramming.isIneqPrimalFeasible_iff] at hxF
  rw [LinearProgramming.isIneqDualFeasible_iff] at hyF
  let K : (Fin d → Fin n) → ℚ := fun α ↦ if h : A α = true then y ⟨α, h⟩ else 0
  let Λ : Fin d → Fin n → ℚ := fun i j ↦ x (i, j)
  have hK_poly : IsPolyplex A (fun α ↦ (K α : ℝ)) := by
    refine ⟨fun α ↦ ?_, fun α hα ↦ ?_, fun i j ↦ ?_⟩
    · dsimp [K]
      split_ifs with h
      · exact Rat.cast_nonneg.mpr (hyF.2 ⟨α, h⟩)
      · simp
    · simp [K, hα]
    · have hij := hyF.1 (i, j)
      have hsum_q : (Mᵀ *ᵥ y) (i, j) = ∑ α ∈ multiHyperplane d n i j, K α := by
        calc
          (Mᵀ *ᵥ y) (i, j) = ∑ α : {α : Fin d → Fin n // A α = true},
              (if α.1 i = j then 1 else 0) * y α := by
            simp [M, Matrix.mulVec, dotProduct]
          _ = ∑ α ∈ Finset.univ.filter (fun α : Fin d → Fin n ↦ A α = true),
              (if α i = j then 1 else 0) * K α := by
            rw [← Finset.sum_attach (Finset.univ.filter fun α : Fin d → Fin n ↦ A α = true)]
            refine Fintype.sum_equiv
              (Equiv.subtypeEquivRight fun α ↦ by simp) _ _ fun α ↦ ?_
            simp [K, α.2]
          _ = ∑ α : Fin d → Fin n, (if α i = j then 1 else 0) * K α := by
            refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            simp [K, hnot]
          _ = ∑ α ∈ multiHyperplane d n i j, K α := by
            simp [multiHyperplane, Finset.sum_filter, ite_mul]
      rw [hsum_q] at hij
      dsimp [c] at hij
      have hcast : ((∑ α ∈ multiHyperplane d n i j, K α : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hij
      simpa using hcast
  have hΛ_cov : IsHyperplaneCover A (fun i j ↦ (Λ i j : ℝ)) := by
    refine ⟨fun i j ↦ Rat.cast_nonneg.mpr (hxF.2 (i, j)), fun α hα ↦ ?_⟩
    have hα_le := hxF.1 ⟨α, hα⟩
    rw [hmulVec] at hα_le
    have hcast : (1 : ℝ) ≤ ∑ i : Fin d, (Λ i (α i) : ℝ) := by exact_mod_cast hα_le
    simpa [coverEntryWeight] using hcast
  have hEq_real :
      polyplexWeight (fun α ↦ (K α : ℝ)) = coverWeight (fun i j ↦ (Λ i j : ℝ)) := by
    have hcx : c ⬝ᵥ x = ∑ i : Fin d, ∑ j : Fin n, Λ i j := by
      simp [c, Λ, dotProduct, Fintype.sum_prod_type]
    have hby : b ⬝ᵥ y = ∑ α : Fin d → Fin n, K α := by
      calc
        b ⬝ᵥ y = ∑ α : {α : Fin d → Fin n // A α = true}, y α := by simp [b, dotProduct]
        _ = ∑ α ∈ Finset.univ.filter (fun α : Fin d → Fin n ↦ A α = true), K α := by
          rw [← Finset.sum_attach (Finset.univ.filter fun α : Fin d → Fin n ↦ A α = true)]
          refine Fintype.sum_equiv
            (Equiv.subtypeEquivRight fun α ↦ by simp) _ _ fun α ↦ ?_
          simp [K, α.2]
        _ = ∑ α : Fin d → Fin n, K α := by
          refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp [K, hnot]
    have hEq_q : (∑ α : Fin d → Fin n, K α) = ∑ i : Fin d, ∑ j : Fin n, Λ i j := by
      linarith
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hEq_q
    simpa [polyplexWeight, coverWeight] using hcast
  refine ⟨K, Λ, ⟨hK_poly, fun K' hK' ↦ ?_⟩, ⟨hΛ_cov, fun Λ' hΛ' ↦ ?_⟩, hEq_real⟩
  · exact (polyplexWeight_le_coverWeight hK' hΛ_cov).trans_eq hEq_real.symm
  · exact hEq_real.symm.trans_le (polyplexWeight_le_coverWeight hK_poly hΛ')

/-- In positive dimension $d \ge 1$, every matrix $A$ admits an optimal polyplex. -/
theorem exists_isOptimalPolyplex {d n : ℕ} (hd : 1 ≤ d) (A : (Fin d → Fin n) → Bool) :
    ∃ K : (Fin d → Fin n) → ℝ, IsOptimalPolyplex A K := by
  obtain ⟨K, _, hK, _, _⟩ := exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover hd A
  exact ⟨fun α ↦ (K α : ℝ), hK⟩

/-- In positive dimension $d \ge 1$, every matrix $A$ admits an optimal hyperplane cover. -/
theorem exists_isOptimalHyperplaneCover {d n : ℕ} (hd : 1 ≤ d) (A : (Fin d → Fin n) → Bool) :
    ∃ Λ : Fin d → Fin n → ℝ, IsOptimalHyperplaneCover A Λ := by
  obtain ⟨_, Λ, _, hΛ, _⟩ := exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover hd A
  exact ⟨fun i j ↦ (Λ i j : ℝ), hΛ⟩

/-- In positive dimension $d \ge 1$, the supremal polyplex weight equals the infimal
hyperplane-cover weight. -/
theorem maxPolyplexWeight_eq_minCoverWeight {d n : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → Fin n) → Bool) : maxPolyplexWeight A = minCoverWeight A := by
  obtain ⟨K, Λ, hK, hΛ, hEq⟩ := exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover hd A
  rw [← hK.polyplexWeight_eq_maxPolyplexWeight, ← hΛ.coverWeight_eq_minCoverWeight, hEq]

/-- For every matrix $A$ (in all dimensions $d$ and orders $n$), any optimal hyperplane cover
$\Lambda$ and any optimal polyplex $K$ have equal total weight. -/
theorem polyplexWeight_eq_coverWeight_of_optimal {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} {K : (Fin d → Fin n) → ℝ}
    (hΛ : IsOptimalHyperplaneCover A Λ) (hK : IsOptimalPolyplex A K) :
    polyplexWeight K = coverWeight Λ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let α₀ : Fin 0 → Fin n := Fin.elim0
    cases hA : A α₀
    · have hK0 : ∀ α : Fin 0 → Fin n, K α = 0 := fun α ↦ by
        have hα : α = α₀ := funext fun i ↦ i.elim0
        subst hα
        exact hK.isPolyplex.eq_zero_of_eq_false hA
      simp [polyplexWeight, coverWeight, hK0]
    · have hcov := hΛ.isHyperplaneCover.one_le_coverEntryWeight hA
      simp [coverEntryWeight] at hcov
      linarith
  · obtain ⟨K₀, Λ₀, hK₀, hΛ₀, hEq⟩ :=
      exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover hd A
    have h1 : polyplexWeight K = polyplexWeight (fun α ↦ (K₀ α : ℝ)) :=
      le_antisymm (hK₀.2 K hK.1) (hK.2 _ hK₀.1)
    have h2 : coverWeight Λ = coverWeight (fun i j ↦ (Λ₀ i j : ℝ)) :=
      le_antisymm (hΛ.2 _ hΛ₀.1) (hΛ₀.2 Λ hΛ.1)
    linarith

/-- Every extremal multidimensional matrix has strictly positive deficiency $\delta(A) > 0$. -/
theorem IsExtremalMultiMatrix.deficiency_pos {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : 0 < deficiency A := by
  have hd : 1 ≤ d := hA.one_le_dim
  obtain ⟨K, hK⟩ := exists_isOptimalPolyplex hd A
  rw [hK.deficiency_eq, sub_pos]
  have hle : polyplexWeight K ≤ n := hK.isPolyplex.polyplexWeight_le_natCast hd
  refine lt_of_le_of_ne hle fun hEq ↦ hA.1 ⟨K, ?_⟩
  exact (isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq hd).mpr ⟨hK.isPolyplex, hEq⟩

/-- Every extremal multidimensional matrix has deficiency at most $1$ ($\delta(A) \le 1$). -/
theorem IsExtremalMultiMatrix.deficiency_le_one {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : deficiency A ≤ 1 := by
  classical
  have hd : 1 ≤ d := hA.one_le_dim
  obtain ⟨β, hβ⟩ := hA.exists_eq_false
  obtain ⟨K, hK⟩ := hA.2 β hβ
  obtain ⟨K_opt, hK_opt⟩ := exists_isOptimalPolyplex hd A
  have hKw : polyplexWeight K = n :=
    ((isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq hd).mp hK).2
  let i₀ : Fin d := ⟨0, by omega⟩
  have hKβ_le : K β ≤ 1 := by
    calc
      K β ≤ ∑ α ∈ multiHyperplane d n i₀ (β i₀), K α :=
        Finset.single_le_sum (fun α _ ↦ hK.1 α) (by simp)
      _ = 1 := hK.2.2 i₀ (β i₀)
  let K' : (Fin d → Fin n) → ℝ := Function.update K β 0
  have hK'_poly : IsPolyplex A K' := by
    refine ⟨fun α ↦ ?_, fun α hα ↦ ?_, fun i j ↦ ?_⟩
    · dsimp [K']
      rcases eq_or_ne α β with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]; exact hK.1 α
    · dsimp [K']
      rcases eq_or_ne α β with rfl | hne
      · simp
      · rw [Function.update_of_ne hne]
        exact hK.2.1 α (by simpa [Function.update_of_ne hne] using hα)
    · calc
        (∑ α ∈ multiHyperplane d n i j, K' α) ≤ ∑ α ∈ multiHyperplane d n i j, K α := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          dsimp [K']
          rcases eq_or_ne α β with rfl | hne
          · simpa using hK.1 α
          · rw [Function.update_of_ne hne]
        _ = 1 := hK.2.2 i j
  have hK'_sum : polyplexWeight K' + K β = polyplexWeight K := by
    simp [polyplexWeight, K', Finset.sum_update_of_mem (Finset.mem_univ β)]
  have hle_opt : polyplexWeight K' ≤ polyplexWeight K_opt := hK_opt.2 K' hK'_poly
  rw [hK_opt.deficiency_eq]
  linarith

/-- The deficiency of every extremal multidimensional matrix is a rational number. -/
theorem IsExtremalMultiMatrix.exists_rat_deficiency {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : ∃ q : ℚ, (q : ℝ) = deficiency A := by
  obtain ⟨K, _, hK, _, _⟩ :=
    exists_rat_isOptimalPolyplex_and_isOptimalHyperplaneCover hA.one_le_dim A
  refine ⟨(n : ℚ) - ∑ α, K α, ?_⟩
  rw [hK.deficiency_eq, polyplexWeight_def]
  push_cast
  rfl

/-- **Complementary slackness for optimal hyperplane covers and optimal polyplexes**: every
entrywise coverage slack and hyperplane capacity slack vanishes simultaneously. -/
theorem duality_complementary_slackness {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} {K : (Fin d → Fin n) → ℝ}
    (hΛ : IsOptimalHyperplaneCover A Λ) (hK : IsOptimalPolyplex A K) :
    (∀ α, K α * (coverEntryWeight Λ α - 1) = 0) ∧
      ∀ (i : Fin d) (j : Fin n), Λ i j * (1 - ∑ α ∈ multiHyperplane d n i j, K α) = 0 := by
  have hEq := polyplexWeight_eq_coverWeight_of_optimal hΛ hK
  have hsub := coverWeight_sub_polyplexWeight_eq Λ K
  rw [hEq, sub_self] at hsub
  have h1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin n, Λ i j * (1 - ∑ α ∈ multiHyperplane d n i j, K α) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      hyperplane_slack_nonneg hK.isPolyplex hΛ.isHyperplaneCover i j
  have h2 : 0 ≤ ∑ α : Fin d → Fin n, K α * (coverEntryWeight Λ α - 1) :=
    Finset.sum_nonneg fun α _ ↦ entry_slack_nonneg hK.isPolyplex hΛ.isHyperplaneCover α
  have hboth := (add_eq_zero_iff_of_nonneg h1 h2).mp hsub.symm
  refine ⟨fun α ↦ ?_, fun i j ↦ ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun α' _ ↦
      entry_slack_nonneg hK.isPolyplex hΛ.isHyperplaneCover α').mp hboth.2 α (Finset.mem_univ α)
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦
        hyperplane_slack_nonneg hK.isPolyplex hΛ.isHyperplaneCover i' j').mp hboth.1 i
      (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      hyperplane_slack_nonneg hK.isPolyplex hΛ.isHyperplaneCover i j').mp hi j (Finset.mem_univ j)

/-- If $\Lambda$ is an optimal hyperplane cover of $A$, $K$ is an optimal polyplex in $A$, and
$K(\alpha) > 0$, then $\alpha$ is covered with exact weight $1$ by $\Lambda$. -/
theorem coverEntryWeight_eq_one_of_isOptimal_of_pos {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} {K : (Fin d → Fin n) → ℝ} {α : Fin d → Fin n}
    (hΛ : IsOptimalHyperplaneCover A Λ) (hK : IsOptimalPolyplex A K) (hpos : 0 < K α) :
    coverEntryWeight Λ α = 1 := by
  have hmul := (duality_complementary_slackness hΛ hK).1 α
  rcases mul_eq_zero.mp hmul with h0 | h1
  · linarith
  · linarith

/-- If $\Lambda$ is an optimal hyperplane cover of $A$ and an index $\alpha$ is covered by
$\Lambda$ with weight different from $1$, then $K'(\alpha) = 0$ for every optimal polyplex $K'$ in
$A$. -/
theorem eq_zero_of_isOptimalPolyplex_of_coverEntryWeight_ne_one {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} {Λ : Fin d → Fin n → ℝ} {α : Fin d → Fin n}
    (hΛ : IsOptimalHyperplaneCover A Λ) (hα : coverEntryWeight Λ α ≠ 1)
    {K' : (Fin d → Fin n) → ℝ} (hK' : IsOptimalPolyplex A K') : K' α = 0 := by
  have hmul := (duality_complementary_slackness hΛ hK').1 α
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact h0
  · exact absurd (sub_eq_zero.mp h1) hα

/-- If $\Lambda$ is an optimal hyperplane cover of $A$, $K$ is an optimal polyplex in $A$, and
$\Lambda_{i, j} > 0$, then the sum of $K$ over the hyperplane $\Gamma_{i,j}$ equals $1$. -/
theorem sum_multiHyperplane_eq_one_of_isOptimal_of_pos {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    {Λ : Fin d → Fin n → ℝ} {K : (Fin d → Fin n) → ℝ} {i : Fin d} {j : Fin n}
    (hΛ : IsOptimalHyperplaneCover A Λ) (hK : IsOptimalPolyplex A K) (hpos : 0 < Λ i j) :
    ∑ α ∈ multiHyperplane d n i j, K α = 1 := by
  have hmul := (duality_complementary_slackness hΛ hK).2 i j
  rcases mul_eq_zero.mp hmul with h0 | h1
  · linarith
  · linarith

/-- If $K$ is an optimal polyplex in $A$ and the sum of $K$ over a hyperplane $\Gamma_{i,j}$ is
not equal to $1$, then $\Lambda'_{i, j} = 0$ for every optimal hyperplane cover $\Lambda'$ of
$A$. -/
theorem eq_zero_of_isOptimalHyperplaneCover_of_sum_multiHyperplane_ne_one {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} {K : (Fin d → Fin n) → ℝ} {i : Fin d} {j : Fin n}
    (hK : IsOptimalPolyplex A K) (hij : ∑ α ∈ multiHyperplane d n i j, K α ≠ 1)
    {Λ' : Fin d → Fin n → ℝ} (hΛ' : IsOptimalHyperplaneCover A Λ') : Λ' i j = 0 := by
  have hmul := (duality_complementary_slackness hΛ' hK).2 i j
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact h0
  · exact absurd (sub_eq_zero.mp h1).symm hij

/-- In any optimal hyperplane cover $\Lambda$ of an extremal matrix $A$ of order $2$, at least one
of the two parallel hyperplanes $\Gamma_{i,0}$ and $\Gamma_{i,1}$ in each direction $i$ has zero
weight. -/
theorem eq_zero_or_eq_zero_of_isOptimalHyperplaneCover_order_two {d : ℕ}
    {A : (Fin d → Fin 2) → Bool} {Λ : Fin d → Fin 2 → ℝ}
    (hA : IsExtremalMultiMatrix A) (hΛ : IsOptimalHyperplaneCover A Λ) (i : Fin d) :
    Λ i 0 = 0 ∨ Λ i 1 = 0 := by
  by_contra h
  push Not at h
  have h0 : 0 < Λ i 0 := lt_of_le_of_ne (hΛ.isHyperplaneCover.nonneg i 0) h.1.symm
  have h1 : 0 < Λ i 1 := lt_of_le_of_ne (hΛ.isHyperplaneCover.nonneg i 1) h.2.symm
  obtain ⟨K, hK⟩ := exists_isOptimalPolyplex hA.one_le_dim A
  have hs0 := sum_multiHyperplane_eq_one_of_isOptimal_of_pos hΛ hK h0
  have hs1 := sum_multiHyperplane_eq_one_of_isOptimal_of_pos hΛ hK h1
  have hw : polyplexWeight K = 2 := by
    rw [polyplexWeight_def, ← sum_multiHyperplane i, Fin.sum_univ_two, hs0, hs1]
    norm_num
  have hdef := hA.deficiency_pos
  rw [hK.deficiency_eq, hw] at hdef
  norm_num at hdef

/-! ### 4. Threshold matrices, indicator tables, extremal realization, and equivalence -/

/-- The $(0,1)$-matrix $A(\Lambda)$ defined by a hyperplane weight table $\Lambda$: entry $\alpha$
equals $\mathrm{true}$ if and only if `1 ≤ coverEntryWeight Λ α`. -/
noncomputable def multiMatrixOfWeights {d n : ℕ} (Λ : Fin d → Fin n → ℝ) :
    (Fin d → Fin n) → Bool :=
  fun α ↦ @decide (1 ≤ coverEntryWeight Λ α) (Classical.propDecidable _)

lemma multiMatrixOfWeights_def {d n : ℕ} (Λ : Fin d → Fin n → ℝ) :
    multiMatrixOfWeights Λ =
      fun α ↦ @decide (1 ≤ coverEntryWeight Λ α) (Classical.propDecidable _) := rfl

@[simp, grind =] lemma multiMatrixOfWeights_apply_eq_true_iff {d n : ℕ} (Λ : Fin d → Fin n → ℝ)
    (α : Fin d → Fin n) :
    multiMatrixOfWeights Λ α = true ↔ 1 ≤ coverEntryWeight Λ α := decide_eq_true_iff

@[simp, grind =] lemma multiMatrixOfWeights_apply_eq_false_iff {d n : ℕ} (Λ : Fin d → Fin n → ℝ)
    (α : Fin d → Fin n) :
    multiMatrixOfWeights Λ α = false ↔ coverEntryWeight Λ α < 1 := by
  simp [multiMatrixOfWeights, decide_eq_false_iff_not]

/-- A $d$-dimensional $(0,1)$-matrix $A$ of order $n$ is a threshold matrix if $A = A(\Lambda)$
for some nonnegative $(d \times n)$-table $\Lambda$. -/
def IsThresholdMultiMatrix {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  ∃ Λ : Fin d → Fin n → ℝ, (∀ i j, 0 ≤ Λ i j) ∧ A = multiMatrixOfWeights Λ

lemma isThresholdMultiMatrix_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    IsThresholdMultiMatrix A =
      (∃ Λ : Fin d → Fin n → ℝ, (∀ i j, 0 ≤ Λ i j) ∧ A = multiMatrixOfWeights Λ) := rfl

lemma isThresholdMultiMatrix_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool} :
    IsThresholdMultiMatrix A ↔
      ∃ Λ : Fin d → Fin n → ℝ, (∀ i j, 0 ≤ Λ i j) ∧ A = multiMatrixOfWeights Λ := .rfl

/-- Indicator $(0,1)$-table $V^\alpha$ of size $d \times n$ associated to a multi-index $\alpha$:
$V^\alpha_{i,j} = 1$ if $\alpha_i = j$ and $0$ otherwise. -/
def indexTable {d n : ℕ} (α : Fin d → Fin n) (i : Fin d) (j : Fin n) : ℝ :=
  if α i = j then 1 else 0

lemma indexTable_def {d n : ℕ} (α : Fin d → Fin n) (i : Fin d) (j : Fin n) :
    indexTable α i j = if α i = j then 1 else 0 := rfl

@[simp] lemma sum_mul_indexTable {d n : ℕ} (L : Fin d → Fin n → ℝ)
    (α : Fin d → Fin n) (i : Fin d) :
    ∑ j : Fin n, L i j * indexTable α i j = L i (α i) := by
  simp [indexTable, mul_ite]

/-- Separating-hyperplane characterization of threshold matrices via the indicator tables
$V^\alpha$: $A$ is a threshold matrix (with nonnegative weights) if and only if there exists an
arbitrary real $(d \times n)$-table $L$ separating $\{V^\alpha \mid A(\alpha) = \mathrm{true}\}$
from $\{V^\beta \mid A(\beta) = \mathrm{false}\}$ at threshold $1$. -/
theorem isThresholdMultiMatrix_iff_exists_separating_table {d n : ℕ}
    (A : (Fin d → Fin n) → Bool) :
    IsThresholdMultiMatrix A ↔
      ∃ L : Fin d → Fin n → ℝ,
        ∀ α, (A α = true ↔ 1 ≤ ∑ i : Fin d, ∑ j : Fin n, L i j * indexTable α i j) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Λ, _, rfl⟩
    refine ⟨Λ, fun α ↦ ?_⟩
    simp [coverEntryWeight]
  · rintro ⟨L, hL⟩
    let c : Fin d → ℝ := fun i ↦ ∑ j' : Fin n, |L i j'|
    let C : ℝ := ∑ i : Fin d, c i
    have hC_nonneg : 0 ≤ C :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (L i j')
    have hC_pos : 0 < 1 + C := by linarith
    let Λ : Fin d → Fin n → ℝ := fun i j ↦ (L i j + c i) / (1 + C)
    refine ⟨Λ, fun i j ↦ ?_, funext fun α ↦ Bool.eq_iff_iff.mpr ?_⟩
    · refine div_nonneg ?_ hC_pos.le
      have hj : |L i j| ≤ c i :=
        Finset.single_le_sum (fun j' _ ↦ abs_nonneg (L i j')) (Finset.mem_univ j)
      have hneg : -|L i j| ≤ L i j := neg_abs_le (L i j)
      linarith
    · rw [multiMatrixOfWeights_apply_eq_true_iff, hL α]
      simp only [sum_mul_indexTable, coverEntryWeight_def, Λ, ← Finset.sum_div,
        Finset.sum_add_distrib]
      rw [le_div_iff₀ hC_pos]
      constructor <;> intro h <;> linarith

/-- Every optimal hyperplane cover $\Lambda$ of an extremal matrix $A$ realizes $A$ as the
threshold matrix $A = A(\Lambda)$. -/
theorem IsExtremalMultiMatrix.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} {Λ : Fin d → Fin n → ℝ}
    (hA : IsExtremalMultiMatrix A) (hΛ : IsOptimalHyperplaneCover A Λ) :
    A = multiMatrixOfWeights Λ := by
  classical
  ext β
  rw [Bool.eq_iff_iff, multiMatrixOfWeights_apply_eq_true_iff]
  refine ⟨fun hβ ↦ hΛ.isHyperplaneCover.one_le_coverEntryWeight hβ, fun hcov ↦ ?_⟩
  by_contra hnot
  have hβ : A β = false := Bool.eq_false_iff.mpr hnot
  have hΛ_upd : IsHyperplaneCover (Function.update A β true) Λ := by
    refine ⟨hΛ.isHyperplaneCover.nonneg, fun α hα ↦ ?_⟩
    rcases eq_or_ne α β with rfl | hne
    · exact hcov
    · rw [Function.update_of_ne hne] at hα
      exact hΛ.isHyperplaneCover.one_le_coverEntryWeight hα
  have hd : 1 ≤ d := hA.one_le_dim
  obtain ⟨K, hK⟩ := hA.2 β hβ
  obtain ⟨hK_poly, hKw⟩ := (isPolydiagonal_iff_isPolyplex_and_polyplexWeight_eq hd).mp hK
  have hn_le : (n : ℝ) ≤ coverWeight Λ := by
    rw [← hKw]
    exact polyplexWeight_le_coverWeight hK_poly hΛ_upd
  obtain ⟨K_opt, hK_opt⟩ := exists_isOptimalPolyplex hd A
  have hopt_eq := polyplexWeight_eq_coverWeight_of_optimal hΛ hK_opt
  have hdef := hA.deficiency_pos
  rw [hK_opt.deficiency_eq, hopt_eq] at hdef
  linarith

/-- Every extremal multidimensional matrix is a threshold matrix. -/
theorem IsExtremalMultiMatrix.isThresholdMultiMatrix {d n : ℕ} {A : (Fin d → Fin n) → Bool}
    (hA : IsExtremalMultiMatrix A) : IsThresholdMultiMatrix A := by
  obtain ⟨Λ, hΛ⟩ := exists_isOptimalHyperplaneCover hA.one_le_dim A
  exact ⟨Λ, hΛ.isHyperplaneCover.nonneg, hA.eq_multiMatrixOfWeights_of_isOptimalHyperplaneCover hΛ⟩

/-- Every extremal multidimensional matrix is equivalent to a threshold matrix. -/
theorem IsExtremalMultiMatrix.exists_isMultiMatrixEquiv_isThresholdMultiMatrix {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} (hA : IsExtremalMultiMatrix A) :
    ∃ B, IsMultiMatrixEquiv A B ∧ IsThresholdMultiMatrix B :=
  ⟨A, IsMultiMatrixEquiv.refl A, hA.isThresholdMultiMatrix⟩

private lemma sum_multiHyperplane_reindexMultiIndexEquiv {d n : ℕ}
    (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n))
    (K : (Fin d → Fin n) → ℝ) (i : Fin d) (j : Fin n) :
    ∑ α ∈ multiHyperplane d n i j, K (reindexMultiIndexEquiv π σ α) =
      ∑ β ∈ multiHyperplane d n (π.symm i) (σ (π.symm i) j), K β := by
  refine Finset.sum_bij (fun α _ ↦ reindexMultiIndexEquiv π σ α) (fun α hα ↦ ?_)
    (fun _ _ _ _ h ↦ (reindexMultiIndexEquiv π σ).injective h) (fun β hβ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_multiHyperplane_iff] at hα ⊢
    simp [hα]
  · refine ⟨(reindexMultiIndexEquiv π σ).symm β, ?_,
      (reindexMultiIndexEquiv π σ).apply_symm_apply β⟩
    rw [mem_multiHyperplane_iff] at hβ ⊢
    simpa [Equiv.symm_apply_eq] using hβ

private lemma isPolyplex_reindexMultiMatrix_comp_iff {d n : ℕ}
    (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n))
    (B : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) :
    IsPolyplex (reindexMultiMatrix π σ B) (K ∘ reindexMultiIndexEquiv π σ) ↔ IsPolyplex B K := by
  let e := reindexMultiIndexEquiv π σ
  refine ⟨fun hK ↦ ⟨fun β ↦ ?_, fun β hβ ↦ ?_, fun i' j' ↦ ?_⟩,
    fun hK ↦ ⟨fun α ↦ hK.1 (e α), fun α hα ↦ hK.2.1 (e α) hα, fun i j ↦ ?_⟩⟩
  · simpa [e] using hK.1 (e.symm β)
  · have hα : reindexMultiMatrix π σ B (e.symm β) = false := by
      simpa [reindexMultiMatrix_eq_comp, e] using hβ
    simpa [e] using hK.2.1 (e.symm β) hα
  · have hij := hK.2.2 (π i') ((σ i').symm j')
    dsimp only [Function.comp_apply] at hij
    rw [sum_multiHyperplane_reindexMultiIndexEquiv] at hij
    simpa using hij
  · rw [Function.comp_def, sum_multiHyperplane_reindexMultiIndexEquiv]
    exact hK.2.2 _ _

private lemma isPolydiagonal_reindexMultiMatrix_comp_iff {d n : ℕ}
    (π : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n))
    (B : (Fin d → Fin n) → Bool) (K : (Fin d → Fin n) → ℝ) :
    IsPolydiagonal (reindexMultiMatrix π σ B) (K ∘ reindexMultiIndexEquiv π σ) ↔
      IsPolydiagonal B K := by
  let e := reindexMultiIndexEquiv π σ
  refine ⟨fun hK ↦ ⟨fun β ↦ ?_, fun β hβ ↦ ?_, fun i' j' ↦ ?_⟩,
    fun hK ↦ ⟨fun α ↦ hK.1 (e α), fun α hα ↦ hK.2.1 (e α) hα, fun i j ↦ ?_⟩⟩
  · simpa [e] using hK.1 (e.symm β)
  · have hα : reindexMultiMatrix π σ B (e.symm β) = false := by
      simpa [reindexMultiMatrix_eq_comp, e] using hβ
    simpa [e] using hK.2.1 (e.symm β) hα
  · have hij := hK.2.2 (π i') ((σ i').symm j')
    dsimp only [Function.comp_apply] at hij
    rw [sum_multiHyperplane_reindexMultiIndexEquiv] at hij
    simpa using hij
  · rw [Function.comp_def, sum_multiHyperplane_reindexMultiIndexEquiv]
    exact hK.2.2 _ _

/-- Thresholdness of multidimensional $(0,1)$-matrices is invariant under matrix equivalence. -/
theorem IsMultiMatrixEquiv.isThresholdMultiMatrix_iff {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : IsThresholdMultiMatrix A ↔ IsThresholdMultiMatrix B := by
  suffices ∀ {X Y : (Fin d → Fin n) → Bool}, IsMultiMatrixEquiv X Y →
      IsThresholdMultiMatrix Y → IsThresholdMultiMatrix X from ⟨this h.symm, this h⟩
  rintro _ Y ⟨π, σ, rfl⟩ ⟨Λ, hΛ0, rfl⟩
  refine ⟨fun i j ↦ Λ (π.symm i) (σ (π.symm i) j), fun i j ↦ hΛ0 _ _, ?_⟩
  ext α
  rw [Bool.eq_iff_iff, reindexMultiMatrix_apply, multiMatrixOfWeights_apply_eq_true_iff,
    multiMatrixOfWeights_apply_eq_true_iff, coverEntryWeight_def, coverEntryWeight_def]
  have hsum : (∑ i : Fin d, Λ (π.symm i) (σ (π.symm i) (α i))) =
      ∑ k : Fin d, Λ k (σ k (α (π k))) := by
    rw [← Equiv.sum_comp π.symm (fun k ↦ Λ k (σ k (α (π k))))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum]

/-- Extremality of multidimensional $(0,1)$-matrices is invariant under matrix equivalence. -/
theorem IsMultiMatrixEquiv.isExtremalMultiMatrix_iff {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : IsExtremalMultiMatrix A ↔ IsExtremalMultiMatrix B := by
  suffices ∀ {X Y : (Fin d → Fin n) → Bool}, IsMultiMatrixEquiv X Y →
      IsExtremalMultiMatrix Y → IsExtremalMultiMatrix X from ⟨this h.symm, this h⟩
  rintro _ B ⟨π, σ, rfl⟩ hB
  classical
  let e := reindexMultiIndexEquiv π σ
  refine ⟨?_, fun β hβ ↦ ?_⟩
  · rintro ⟨K, hK⟩
    have hK' : IsPolydiagonal (reindexMultiMatrix π σ B) ((K ∘ e.symm) ∘ e) := by
      simpa [Function.comp_def] using hK
    exact hB.1 ⟨K ∘ e.symm, (isPolydiagonal_reindexMultiMatrix_comp_iff π σ B (K ∘ e.symm)).mp hK'⟩
  · have hBe : B (e β) = false := hβ
    obtain ⟨K, hK⟩ := hB.2 (e β) hBe
    have hupd : Function.update (reindexMultiMatrix π σ B) β true =
        reindexMultiMatrix π σ (Function.update B (e β) true) := by
      ext α
      change Function.update (reindexMultiMatrix π σ B) β true α =
        Function.update B (e β) true (e α)
      rcases eq_or_ne α β with rfl | hne
      · simp
      · have he : e α ≠ e β := fun hEq ↦ hne (e.injective hEq)
        rw [Function.update_of_ne hne, Function.update_of_ne he]
        rfl
    rw [hupd]
    exact ⟨K ∘ e, (isPolydiagonal_reindexMultiMatrix_comp_iff π σ _ K).mpr hK⟩

/-- Equivalent multidimensional $(0,1)$-matrices have equal deficiency. -/
theorem IsMultiMatrixEquiv.deficiency_eq {d n : ℕ} {A B : (Fin d → Fin n) → Bool}
    (h : IsMultiMatrixEquiv A B) : deficiency A = deficiency B := by
  rcases h with ⟨π, σ, rfl⟩
  let e := reindexMultiIndexEquiv π σ
  rw [deficiency_def, deficiency_def, maxPolyplexWeight_def, maxPolyplexWeight_def]
  congr 2
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK, rfl⟩
    have hK' : IsPolyplex (reindexMultiMatrix π σ B) ((K ∘ e.symm) ∘ e) := by
      simpa [Function.comp_def] using hK
    refine ⟨K ∘ e.symm, (isPolyplex_reindexMultiMatrix_comp_iff π σ B (K ∘ e.symm)).mp hK', ?_⟩
    simpa [polyplexWeight, Function.comp_def] using Equiv.sum_comp e.symm K
  · rintro ⟨K, hK, rfl⟩
    refine ⟨K ∘ e, (isPolyplex_reindexMultiMatrix_comp_iff π σ B K).mpr hK, ?_⟩
    simpa [polyplexWeight, Function.comp_def] using Equiv.sum_comp e K

/-! ### 5. Conjectures on extremal matrices and concrete $2 \times 2$ witness -/

/-- Property that a matrix $A$ admits a unique optimal hyperplane cover. -/
def HasUniqueOptimalCover {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  ∃! Λ, IsOptimalHyperplaneCover A Λ

lemma hasUniqueOptimalCover_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    HasUniqueOptimalCover A = (∃! Λ, IsOptimalHyperplaneCover A Λ) := rfl

@[simp, grind =] lemma hasUniqueOptimalCover_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool} :
    HasUniqueOptimalCover A ↔ ∃! Λ, IsOptimalHyperplaneCover A Λ := .rfl

/-- Property that every optimal hyperplane cover $\Lambda$ of $A$ has entries that are integer
multiples of `deficiency A`. -/
def OptimalCoversAreDeficiencyMultiples {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  ∀ Λ, IsOptimalHyperplaneCover A Λ → ∀ i j, ∃ k : ℤ, Λ i j = (k : ℝ) * deficiency A

lemma optimalCoversAreDeficiencyMultiples_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    OptimalCoversAreDeficiencyMultiples A =
      (∀ Λ, IsOptimalHyperplaneCover A Λ → ∀ i j, ∃ k : ℤ, Λ i j = (k : ℝ) * deficiency A) := rfl

@[simp, grind =] lemma optimalCoversAreDeficiencyMultiples_iff {d n : ℕ}
    {A : (Fin d → Fin n) → Bool} :
    OptimalCoversAreDeficiencyMultiples A ↔
      ∀ Λ, IsOptimalHyperplaneCover A Λ → ∀ i j, ∃ k : ℤ, Λ i j = (k : ℝ) * deficiency A := .rfl

/-- Property that `deficiency A` equals a unit fraction $1 / m$ for some positive integer
$m \ge 1$. -/
def HasUnitFractionDeficiency {d n : ℕ} (A : (Fin d → Fin n) → Bool) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ deficiency A = 1 / (m : ℝ)

lemma hasUnitFractionDeficiency_def {d n : ℕ} (A : (Fin d → Fin n) → Bool) :
    HasUnitFractionDeficiency A = (∃ m : ℕ, 1 ≤ m ∧ deficiency A = 1 / (m : ℝ)) := rfl

@[simp, grind =] lemma hasUnitFractionDeficiency_iff {d n : ℕ} {A : (Fin d → Fin n) → Bool} :
    HasUnitFractionDeficiency A ↔ ∃ m : ℕ, 1 ≤ m ∧ deficiency A = 1 / (m : ℝ) := .rfl

/-- **Unique Optimal Cover Conjecture** (Taranenko, *Discrete Math.* 344 (2021), Paper No. 112447;
refuted at $n = 2, d = 9$ in `arXiv:2210.12405v3`): every extremal multidimensional matrix has a
unique optimal hyperplane cover. -/
def UniqueOptimalCoverConjecture : Prop :=
  ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool), IsExtremalMultiMatrix A → HasUniqueOptimalCover A

lemma uniqueOptimalCoverConjecture_def :
    UniqueOptimalCoverConjecture =
      (∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
        IsExtremalMultiMatrix A → HasUniqueOptimalCover A) := rfl

lemma uniqueOptimalCoverConjecture_iff :
    UniqueOptimalCoverConjecture ↔
      ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
        IsExtremalMultiMatrix A → HasUniqueOptimalCover A := .rfl

/-- **Deficiency Multiples Conjecture** (Taranenko, *Discrete Math.* 344 (2021), Paper No. 112447;
refuted at $n = 2, d = 9$ in `arXiv:2210.12405v3`): in every optimal hyperplane cover of an
extremal multidimensional matrix, all weights are integer multiples of the deficiency. -/
def DeficiencyMultiplesConjecture : Prop :=
  ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
    IsExtremalMultiMatrix A → OptimalCoversAreDeficiencyMultiples A

lemma deficiencyMultiplesConjecture_def :
    DeficiencyMultiplesConjecture =
      (∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
        IsExtremalMultiMatrix A → OptimalCoversAreDeficiencyMultiples A) := rfl

lemma deficiencyMultiplesConjecture_iff :
    DeficiencyMultiplesConjecture ↔
      ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
        IsExtremalMultiMatrix A → OptimalCoversAreDeficiencyMultiples A := .rfl

/-- **Unit-Fraction Deficiency Conjecture** (Taranenko, *Discrete Math.* 344 (2021),
Paper No. 112447): the deficiency of every extremal multidimensional matrix equals $1 / m$ for
some positive integer $m$. -/
def UnitFractionDeficiencyConjecture : Prop :=
  ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool), IsExtremalMultiMatrix A → HasUnitFractionDeficiency A

lemma unitFractionDeficiencyConjecture_def :
    UnitFractionDeficiencyConjecture =
      (∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
        IsExtremalMultiMatrix A → HasUnitFractionDeficiency A) := rfl

lemma unitFractionDeficiencyConjecture_iff :
    UnitFractionDeficiencyConjecture ↔
      ∀ (d n : ℕ) (A : (Fin d → Fin n) → Bool),
        IsExtremalMultiMatrix A → HasUnitFractionDeficiency A := .rfl

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | m, hm⟩
  · exact .inl rfl
  · exact .inr rfl
  · omega

/-- The $2 \times 2$ $(0,1)$-matrix with one row of ones (`α 0 == 0`) and one row of zeros is
extremal. -/
theorem isExtremalMultiMatrix_rowZero_two :
    IsExtremalMultiMatrix (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) := by
  classical
  refine ⟨?_, fun β hβ ↦ ?_⟩
  · rintro ⟨K, _, hK0, hKhyp⟩
    have hrow1 := hKhyp 0 1
    have hzero : ∑ α ∈ multiHyperplane 2 2 0 1, K α = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ hK0 α ?_
      rw [mem_multiHyperplane_iff] at hα
      simp [hα]
    linarith
  · have hβ0 : β 0 = 1 := by
      rcases fin2_eq_zero_or_one (β 0) with hz | ho
      · simp [hz] at hβ
      · exact ho
    let j' : Fin 2 := if β 1 = 0 then 1 else 0
    let β' : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else j'
    have hβ'1_ne : β' 1 ≠ β 1 := by
      rcases fin2_eq_zero_or_one (β 1) with h1 | h1 <;> simp [β', j', h1]
    refine ⟨fun α ↦ if α = β ∨ α = β' then 1 else 0, fun α ↦ by positivity, fun α hα ↦ ?_,
      fun i j ↦ ?_⟩
    · have hneβ : α ≠ β := by rintro rfl; simp at hα
      have hneβ' : α ≠ β' := by
        rintro rfl
        have hβ'0 : β' 0 = 0 := rfl
        simp [Function.update_of_ne hneβ, hβ'0] at hα
      simp [hneβ, hneβ']
    · fin_cases i
      · fin_cases j
        · rw [Finset.sum_eq_single β']
          · simp
          · intro α hα hne'
            rw [mem_multiHyperplane_iff] at hα
            have hne : α ≠ β := fun h ↦ by subst h; simp [hβ0] at hα
            simp [hne, hne']
          · intro habs; exact absurd (mem_multiHyperplane_iff.mpr (rfl : β' 0 = 0)) habs
        · rw [Finset.sum_eq_single β]
          · simp
          · intro α hα hne
            rw [mem_multiHyperplane_iff] at hα
            have hne' : α ≠ β' := fun h ↦ by subst h; simp [β'] at hα
            simp [hne, hne']
          · intro habs; exact absurd (mem_multiHyperplane_iff.mpr hβ0) habs
      · rcases eq_or_ne j (β 1) with rfl | hne_j
        · rw [Finset.sum_eq_single β]
          · simp
          · intro α hα hne
            rw [mem_multiHyperplane_iff] at hα
            have hne' : α ≠ β' := fun h ↦ by subst h; exact hβ'1_ne hα
            simp [hne, hne']
          · intro habs; exact absurd (mem_multiHyperplane_iff.mpr rfl) habs
        · have hj_eq : β' 1 = j := by
            rcases fin2_eq_zero_or_one (β 1) with h1 | h1 <;>
              rcases fin2_eq_zero_or_one j with rfl | rfl <;>
              simp [β', j', h1] at hne_j ⊢
          rw [Finset.sum_eq_single β']
          · simp
          · intro α hα hne'
            rw [mem_multiHyperplane_iff] at hα
            have hne : α ≠ β := fun h ↦ by subst h; exact hne_j hα.symm
            simp [hne, hne']
          · intro habs; exact absurd (mem_multiHyperplane_iff.mpr hj_eq) habs

private lemma isOptimalHyperplaneCover_rowZero_two_iff (Λ : Fin 2 → Fin 2 → ℝ) :
    IsOptimalHyperplaneCover (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) Λ ↔
      Λ = fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
  let Λ₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hΛ₀_cov : IsHyperplaneCover (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) Λ₀ := by
    refine ⟨fun i j ↦ by dsimp [Λ₀]; split_ifs <;> norm_num, fun α hα ↦ ?_⟩
    have hα0 : α 0 = 0 := by simpa using hα
    rw [coverEntryWeight_def, Fin.sum_univ_two, hα0]
    simp [Λ₀]
  have hΛ₀_wt : coverWeight Λ₀ = 1 := by
    simp only [coverWeight_def, Fin.sum_univ_two, Λ₀]
    norm_num
  have hΛ₀_opt : IsOptimalHyperplaneCover (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) Λ₀ := by
    refine ⟨hΛ₀_cov, fun Λ' hΛ' ↦ ?_⟩
    have h00 := hΛ'.one_le_coverEntryWeight (α := fun _ ↦ 0) rfl
    rw [coverEntryWeight_def, Fin.sum_univ_two] at h00
    have h01 := hΛ'.nonneg 0 1
    have h11 := hΛ'.nonneg 1 1
    rw [hΛ₀_wt, coverWeight_def]
    simp only [Fin.sum_univ_two]
    linarith
  refine ⟨fun hΛ ↦ ?_, fun hEq ↦ hEq ▸ hΛ₀_opt⟩
  have hw_le : coverWeight Λ ≤ 1 := hΛ₀_wt ▸ hΛ.2 Λ₀ hΛ₀_cov
  rw [coverWeight_def] at hw_le
  simp only [Fin.sum_univ_two] at hw_le
  have hc0 : 1 ≤ Λ 0 0 + Λ 1 0 := by
    simpa [coverEntryWeight_def, Fin.sum_univ_two] using
      hΛ.isHyperplaneCover.one_le_coverEntryWeight (α := fun _ ↦ 0) rfl
  have hc1 : 1 ≤ Λ 0 0 + Λ 1 1 := by
    simpa [coverEntryWeight_def, Fin.sum_univ_two] using
      hΛ.isHyperplaneCover.one_le_coverEntryWeight
        (α := fun i ↦ if i = 0 then 0 else 1) rfl
  have hn00 := hΛ.isHyperplaneCover.nonneg 0 0
  have hn01 := hΛ.isHyperplaneCover.nonneg 0 1
  have hn10 := hΛ.isHyperplaneCover.nonneg 1 0
  have hn11 := hΛ.isHyperplaneCover.nonneg 1 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The $2 \times 2$ matrix with one row of ones and one row of zeros has unique optimal hyperplane
cover. -/
theorem hasUniqueOptimalCover_rowZero_two :
    HasUniqueOptimalCover (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) :=
  ⟨fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0,
    (isOptimalHyperplaneCover_rowZero_two_iff _).mpr rfl,
    fun _ hΛ ↦ (isOptimalHyperplaneCover_rowZero_two_iff _).mp hΛ⟩

/-- The $2 \times 2$ matrix with one row of ones and one row of zeros has deficiency $1$. -/
theorem deficiency_rowZero_two :
    deficiency (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) = 1 := by
  let Λ₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hΛ₀ : IsOptimalHyperplaneCover (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) Λ₀ :=
    (isOptimalHyperplaneCover_rowZero_two_iff Λ₀).mpr rfl
  have hmin : minCoverWeight (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) = 1 := by
    rw [← hΛ₀.coverWeight_eq_minCoverWeight]
    simp only [coverWeight_def, Fin.sum_univ_two, Λ₀]
    norm_num
  rw [deficiency_def, maxPolyplexWeight_eq_minCoverWeight (by decide), hmin]
  norm_num

/-- Every optimal hyperplane cover of `fun α : Fin 2 → Fin 2 ↦ α 0 == 0` consists of integer
multiples of its deficiency. -/
theorem optimalCoversAreDeficiencyMultiples_rowZero_two :
    OptimalCoversAreDeficiencyMultiples (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) := by
  intro Λ hΛ i j
  rw [(isOptimalHyperplaneCover_rowZero_two_iff Λ).mp hΛ, deficiency_rowZero_two]
  dsimp only
  split_ifs
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

/-- The $2 \times 2$ matrix `fun α : Fin 2 → Fin 2 ↦ α 0 == 0` has unit-fraction deficiency
$1 / 1$. -/
theorem hasUnitFractionDeficiency_rowZero_two :
    HasUnitFractionDeficiency (fun α : Fin 2 → Fin 2 ↦ α 0 == 0) :=
  ⟨1, le_rfl, by rw [deficiency_rowZero_two]; norm_num⟩

end Papers.arxiv_2210_12405
