module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v1), https://arxiv.org/abs/2211.03765v1.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2211_03765.MainTheorems
public import Papers.arxiv_2211_03765.SimplicialExamples

/-!
# Section 4 Hierarchical Log-Linear Model Examples and Joint Non-Vacuity Benchmark

This module applies the exponential Hilbert series, $e$-vector, and Dehn–Sommerville rank formulas
from `MainTheorems` to the Section 4 model families of `arXiv:2211.03765v1`, together with a joint
intended-domain non-vacuity benchmark (Section 5 examples live in `FurtherExamples`):

1. **Cyclic hierarchical log-linear models (`cyclicComplex m`)**: for $m \ge 3$, `cyclicComplex m`
   is Dehn–Sommerville hierarchical with equal-outcome rank $1 - mr + mr^2 = 1 + mr(r - 1)$,
   submanifold dimension $mr(r - 1)$, and $r^m - 1 - mr(r - 1)$ degrees of freedom, plus an
   intended-domain witness on `cyclicComplex 3` at $r = 2$ with $\sum_{k=0}^1 E_k 2^k = -5 \ne 7$.
2. **Three-edge path model (`threeEdgePathComplex`)**: on `Fin 4`, $[12][14][23]$ fails
   Dehn–Sommerville symmetry, satisfies the double-sum rank identity at $d = 2$ and closed form
   $-2r + 3r^2$, and at $r = 2$ has rank $8$, dimension $7$, and $8$ degrees of freedom.
3. **Tetrahedron boundary model (`simplexBoundaryUniv (Fin 4)`)**: Dehn–Sommerville hierarchical
   model on `Fin 4` with rank $-1 + 4r - 6r^2 + 4r^3$, specializing at $r = 2$ to rank $15$,
   dimension $14$, and $1$ degree of freedom.
4. **Joint intended-domain benchmark (`cyclicComplex 4` with ternary variables `Fin 3`)**:
   simultaneous verification of `IsDSHierarchicalModel`, non-degeneracy (`Γ ≠ ⊥`, `Γ ≠ ⊤`,
   `Γ ≠ simplexBoundaryUniv (Fin 4)`), rank $25$, `evalFineExpHilbertSeries (Real.log 3) = 25`,
   smooth $24$-dimensional submanifold structure, and $56$ degrees of freedom.

## Main declarations

- **Cyclic models**: `isDSHierarchical_cyclicComplex`, `isDSHierarchicalModel_cyclicComplex`,
  `rank_hierarchicalMatrix_cyclicComplex`, `rank_hierarchicalMatrix_cyclicComplex_nat`,
  `rank_hierarchicalMatrix_fin_cyclicComplex`, `rank_hierarchicalMatrix_fin_cyclicComplex_nat`,
  `isEmbeddedSubmanifold_hierarchicalModel_cyclicComplex`,
  `finrank_tangent_hierarchicalModel_cyclicComplex`,
  `codim_tangent_hierarchicalModel_cyclicComplex`, `erratum_thm2_cyclicComplex_three`.
- **Three-edge path model (`[12][14][23]`)**: `not_isDSHierarchical_threeEdgePathComplex`,
  `not_isDSHierarchicalModel_threeEdgePathComplex`,
  `rank_hierarchicalMatrix_threeEdgePathComplex_double_sum`,
  `rank_hierarchicalMatrix_threeEdgePathComplex`,
  `rank_hierarchicalMatrix_threeEdgePathComplex_two`,
  `isEmbeddedSubmanifold_hierarchicalModel_threeEdgePathComplex_two`,
  `finrank_tangent_hierarchicalModel_threeEdgePathComplex_two`,
  `codim_tangent_hierarchicalModel_threeEdgePathComplex_two`.
- **Tetrahedron boundary model**: `isDSHierarchical_tetrahedronBoundary`,
  `isDSHierarchicalModel_tetrahedronBoundary`, `rank_hierarchicalMatrix_tetrahedronBoundary`,
  `rank_hierarchicalMatrix_tetrahedronBoundary_two`,
  `isEmbeddedSubmanifold_hierarchicalModel_tetrahedronBoundary_two`,
  `finrank_tangent_hierarchicalModel_tetrahedronBoundary_two`,
  `codim_tangent_hierarchicalModel_tetrahedronBoundary_two`.
- **Joint benchmark**: `joint_nonvacuity_cyclicComplex_four_ternary`.

## Source correspondence

- `arXiv:2211.03765v1`, Section 4, Proposition on cyclic models and DS remark (`main.tex`
  lines 244–251, 287): `isDSHierarchical_cyclicComplex`, `isDSHierarchicalModel_cyclicComplex`,
  `rank_hierarchicalMatrix_cyclicComplex`, `rank_hierarchicalMatrix_cyclicComplex_nat`,
  `rank_hierarchicalMatrix_fin_cyclicComplex`, `rank_hierarchicalMatrix_fin_cyclicComplex_nat`,
  `isEmbeddedSubmanifold_hierarchicalModel_cyclicComplex`,
  `finrank_tangent_hierarchicalModel_cyclicComplex`,
  `codim_tangent_hierarchicalModel_cyclicComplex`, `erratum_thm2_cyclicComplex_three`.
- `arXiv:2211.03765v1`, Section 4, $\Gamma = [12][14][23]$, Equation `(4.3)`, and non-DS remark
  (`main.tex` lines 253–260, 267): `not_isDSHierarchical_threeEdgePathComplex`,
  `not_isDSHierarchicalModel_threeEdgePathComplex`,
  `rank_hierarchicalMatrix_threeEdgePathComplex_double_sum`,
  `rank_hierarchicalMatrix_threeEdgePathComplex`,
  `rank_hierarchicalMatrix_threeEdgePathComplex_two`,
  `isEmbeddedSubmanifold_hierarchicalModel_threeEdgePathComplex_two`,
  `finrank_tangent_hierarchicalModel_threeEdgePathComplex_two`,
  `codim_tangent_hierarchicalModel_threeEdgePathComplex_two`.
- `arXiv:2211.03765v1`, Section 4, boundary of the tetrahedron (`main.tex` lines 261–266):
  `isDSHierarchical_tetrahedronBoundary`, `isDSHierarchicalModel_tetrahedronBoundary`,
  `rank_hierarchicalMatrix_tetrahedronBoundary`,
  `rank_hierarchicalMatrix_tetrahedronBoundary_two`,
  `isEmbeddedSubmanifold_hierarchicalModel_tetrahedronBoundary_two`,
  `finrank_tangent_hierarchicalModel_tetrahedronBoundary_two`,
  `codim_tangent_hierarchicalModel_tetrahedronBoundary_two`.

## Formalization notes

- **Upper summation index in Section 4, Theorem 2 on cyclic graphical models (`main.tex` line 216,
  `arXiv:2211.03765v1`)**: Theorem 2 states $\mathrm{rank}(A_\Gamma) = \sum_{k=0}^d E_k r^k$
  writing $d = \dim(\Gamma)$, whereas Section 3 (`main.tex` line 179) and Corollary 1 (`main.tex`
  line 235) index the $e$-polynomial up to $d = \dim(\Gamma) + 1$ (`Γ.maxFaceCard`). On
  `cyclicComplex 3` ($\dim = 1$) with binary outcomes $r = 2$, `hierarchicalMatrix` has rank $7$,
  whereas the sum $\sum_{k=0}^1 E_k 2^k = -5$ truncated at $\dim(\Gamma) = 1$ is negative
  (`erratum_thm2_cyclicComplex_three`). All rank formulas here therefore use the intended upper
  limit $d = \dim(\Gamma) + 1$ (`Γ.maxFaceCard = 2` for `cyclicComplex m`).
-/

public section

namespace Papers.arxiv_2211_03765

open AbstractSimplicialComplex Manifold
open scoped Manifold

/-! ### 1. Cyclic Hierarchical Log-Linear Models -/

section CyclicModelExamples

/-- For `3 ≤ m`, the `m`-cycle complex `cyclicComplex m` is Dehn–Sommerville hierarchical. -/
theorem isDSHierarchical_cyclicComplex {m : ℕ} (hm : 3 ≤ m) :
    IsDSHierarchical (cyclicComplex m) :=
  isDSHierarchical_iff.mpr (isDehnSommerville_cyclicComplex hm)

/-- For `3 ≤ m`, `hierarchicalModel (cyclicComplex m) Ω` is a Dehn–Sommerville hierarchical
model. -/
theorem isDSHierarchicalModel_cyclicComplex {m : ℕ} (hm : 3 ≤ m) (Ω : Fin m → Type*)
    [∀ i, Fintype (Ω i)] :
    IsDSHierarchicalModel (cyclicComplex m) Ω (hierarchicalModel (cyclicComplex m) Ω) :=
  (isDSHierarchicalModel_self _ Ω).mp (isDSHierarchical_cyclicComplex hm)

/-- **Rank formula for cyclic hierarchical log-linear models.** For `3 ≤ m` and uniform outcome
count `r > 0`, `((hierarchicalMatrix (cyclicComplex m) Ω).rank : ℤ) = 1 - m * r + m * r ^ 2`. -/
theorem rank_hierarchicalMatrix_cyclicComplex {m : ℕ} (hm : 3 ≤ m) {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix (cyclicComplex m) Ω).rank : ℤ) =
      1 - (m : ℤ) * r + (m : ℤ) * (r : ℤ) ^ 2 := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff _ hr hcard, maxFaceCard_cyclicComplex hm,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    eCoeff_cyclicComplex_zero hm, eCoeff_cyclicComplex_one hm, eCoeff_cyclicComplex_two hm]
  ring

/-- Natural-number rank formula for cyclic models (`3 ≤ m`, `r > 0`):
`(hierarchicalMatrix (cyclicComplex m) Ω).rank = 1 + m * r * (r - 1)`. -/
theorem rank_hierarchicalMatrix_cyclicComplex_nat {m : ℕ} (hm : 3 ≤ m) {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    (hierarchicalMatrix (cyclicComplex m) Ω).rank = 1 + m * r * (r - 1) := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [rank_hierarchicalMatrix_cyclicComplex hm hr hcard]
  push_cast [Nat.cast_sub hr]
  ring

/-- Specialization of `rank_hierarchicalMatrix_cyclicComplex` in `ℤ` to `fun _ : Fin m ↦ Fin r`. -/
theorem rank_hierarchicalMatrix_fin_cyclicComplex {m : ℕ} (hm : 3 ≤ m) {r : ℕ} (hr : 0 < r) :
    ((hierarchicalMatrix (cyclicComplex m) (fun _ ↦ Fin r)).rank : ℤ) =
      1 - (m : ℤ) * r + (m : ℤ) * (r : ℤ) ^ 2 :=
  rank_hierarchicalMatrix_cyclicComplex hm hr fun _ ↦ Fintype.card_fin r

/-- Specialization of `rank_hierarchicalMatrix_cyclicComplex_nat` to `fun _ : Fin m ↦ Fin r`. -/
theorem rank_hierarchicalMatrix_fin_cyclicComplex_nat {m : ℕ} (hm : 3 ≤ m) {r : ℕ} (hr : 0 < r) :
    (hierarchicalMatrix (cyclicComplex m) (fun _ ↦ Fin r)).rank = 1 + m * r * (r - 1) :=
  rank_hierarchicalMatrix_cyclicComplex_nat hm hr fun _ ↦ Fintype.card_fin r

/-- For `3 ≤ m` and uniform outcome count `r > 0`, `hierarchicalModel (cyclicComplex m) Ω` is a
smooth embedded submanifold of dimension `m * r * (r - 1)`. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_cyclicComplex {m : ℕ} (hm : 3 ≤ m)
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) :
    IsEmbeddedSubmanifold 𝓘(ℝ, (∀ i, Ω i) → ℝ) ⊤ (m * r * (r - 1))
      (hierarchicalModel (cyclicComplex m) Ω) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have h := isEmbeddedSubmanifold_hierarchicalModel (cyclicComplex m) Ω
  rwa [rank_hierarchicalMatrix_cyclicComplex_nat hm hr hcard, Nat.add_sub_cancel_left] at h

/-- At every `p ∈ hierarchicalModel (cyclicComplex m) Ω` (`3 ≤ m`, `r > 0`), the model tangent
subspace has real dimension `m * r * (r - 1)`. -/
theorem finrank_tangent_hierarchicalModel_cyclicComplex {m : ℕ} (hm : 3 ≤ m)
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) {p : (∀ i, Ω i) → ℝ}
    (hp : p ∈ hierarchicalModel (cyclicComplex m) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
      (hierarchicalModel (cyclicComplex m) Ω) p) = m * r * (r - 1) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  rw [finrank_tangent_hierarchicalModel _ Ω hp,
    rank_hierarchicalMatrix_cyclicComplex_nat hm hr hcard, Nat.add_sub_cancel_left]

/-- At every `p ∈ hierarchicalModel (cyclicComplex m) Ω` (`3 ≤ m`, `r > 0`), the degrees of freedom
inside `probSimplexInterior` equals `r ^ m - 1 - m * r * (r - 1)`. -/
theorem codim_tangent_hierarchicalModel_cyclicComplex {m : ℕ} (hm : 3 ≤ m)
    {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r)
    (hcard : ∀ i : Fin m, Fintype.card (Ω i) = r) {p : (∀ i, Ω i) → ℝ}
    (hp : p ∈ hierarchicalModel (cyclicComplex m) Ω) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
        (probSimplexInterior (∀ i, Ω i)) p) -
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (∀ i, Ω i) → ℝ)
        (hierarchicalModel (cyclicComplex m) Ω) p) =
      r ^ m - 1 - m * r * (r - 1) := by
  have : ∀ i, Nonempty (Ω i) := fun i ↦ Fintype.card_pos_iff.mp (hcard i ▸ hr)
  have hprod : (∏ i : Fin m, Fintype.card (Ω i)) = r ^ m := by simp [hcard]
  rw [codim_tangent_hierarchicalModel _ Ω hp, hprod,
    rank_hierarchicalMatrix_cyclicComplex_nat hm hr hcard]
  omega

/-- Intended-domain witness on `cyclicComplex 3` with binary variables `Fin 2`:
`(cyclicComplex 3).dimension = 1` and `hierarchicalMatrix` has rank `7`, whereas the `e`-polynomial
sum truncated at `dim = 1` (`Finset.range (1 + 1)`) equals `-5 ≠ 7`. -/
theorem erratum_thm2_cyclicComplex_three :
    (cyclicComplex 3).dimension = (1 : WithBot ℕ∞) ∧
      (hierarchicalMatrix (cyclicComplex 3) (fun _ ↦ Fin 2)).rank = 7 ∧
      (∑ k ∈ Finset.range (1 + 1), (cyclicComplex 3).eCoeff k * (2 : ℤ) ^ k) = -5 ∧
      (∑ k ∈ Finset.range (1 + 1), (cyclicComplex 3).eCoeff k * (2 : ℤ) ^ k) ≠
        ((hierarchicalMatrix (cyclicComplex 3) (fun _ ↦ Fin 2)).rank : ℤ) := by
  have hm : 3 ≤ 3 := le_rfl
  have hrank : (hierarchicalMatrix (cyclicComplex 3) (fun _ ↦ Fin 2)).rank = 7 := by
    rw [rank_hierarchicalMatrix_fin_cyclicComplex_nat hm (by decide)]
  have hsum : (∑ k ∈ Finset.range (1 + 1), (cyclicComplex 3).eCoeff k * (2 : ℤ) ^ k) = -5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, eCoeff_cyclicComplex_zero hm,
      eCoeff_cyclicComplex_one hm]
    norm_num
  refine ⟨dimension_cyclicComplex hm, hrank, hsum, ?_⟩
  rw [hsum, hrank]
  norm_num

end CyclicModelExamples

/-! ### 2. Three-Edge Path Model on `Fin 4` -/

section ThreeEdgePathExamples

/-- `threeEdgePathComplex` on `Fin 4` is not Dehn–Sommerville hierarchical. -/
theorem not_isDSHierarchical_threeEdgePathComplex :
    ¬ IsDSHierarchical threeEdgePathComplex := by
  rw [isDSHierarchical_iff]
  exact not_isDehnSommerville_threeEdgePathComplex

/-- No probability model on `(threeEdgePathComplex, Ω)` satisfies `IsDSHierarchicalModel`. -/
theorem not_isDSHierarchicalModel_threeEdgePathComplex {Ω : Fin 4 → Type*} [∀ i, Fintype (Ω i)]
    (M : Set ((∀ i, Ω i) → ℝ)) :
    ¬ IsDSHierarchicalModel threeEdgePathComplex Ω M :=
  fun h ↦ not_isDSHierarchical_threeEdgePathComplex (isDSHierarchicalModel_iff.mp h).1

/-- Double-sum face-vector rank identity at `d = 2` for `threeEdgePathComplex` (`r > 0`). -/
theorem rank_hierarchicalMatrix_threeEdgePathComplex_double_sum {Ω : Fin 4 → Type*}
    [∀ i, Fintype (Ω i)] {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin 4, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix threeEdgePathComplex Ω).rank : ℤ) =
      ∑ k ∈ Finset.range (2 + 1), ∑ i ∈ Finset.Icc k 2, (-1 : ℤ) ^ (i - k) *
        (threeEdgePathComplex.faceIdeal.ofSetLowerSet.faceCount i : ℤ) *
        (i.choose k : ℤ) * (r : ℤ) ^ k := by
  rw [rank_hierarchicalMatrix_const_eq_double_sum _ hr hcard, maxFaceCard_threeEdgePathComplex]

/-- Polynomial rank formula for `threeEdgePathComplex` (`r > 0`):
`((hierarchicalMatrix threeEdgePathComplex Ω).rank : ℤ) = -2 * r + 3 * r ^ 2`. -/
theorem rank_hierarchicalMatrix_threeEdgePathComplex {Ω : Fin 4 → Type*} [∀ i, Fintype (Ω i)]
    {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin 4, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix threeEdgePathComplex Ω).rank : ℤ) =
      -2 * (r : ℤ) + 3 * (r : ℤ) ^ 2 := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff _ hr hcard, maxFaceCard_threeEdgePathComplex,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    eCoeff_threeEdgePathComplex_zero, eCoeff_threeEdgePathComplex_one,
    eCoeff_threeEdgePathComplex_two]
  ring

/-- For four binary variables `Fin 2`, `hierarchicalMatrix threeEdgePathComplex` has rank `8`. -/
theorem rank_hierarchicalMatrix_threeEdgePathComplex_two :
    (hierarchicalMatrix threeEdgePathComplex (fun _ ↦ Fin 2)).rank = 8 := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [rank_hierarchicalMatrix_threeEdgePathComplex (r := 2) (by decide)
    (fun _ ↦ Fintype.card_fin 2)]
  norm_num

/-- For four binary variables `Fin 2`, `hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)` is
a smooth `7`-dimensional embedded submanifold of `(Fin 4 → Fin 2) → ℝ`. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_threeEdgePathComplex_two :
    IsEmbeddedSubmanifold 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ) ⊤ 7
      (hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)) := by
  have hsub := isEmbeddedSubmanifold_hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)
  rwa [rank_hierarchicalMatrix_threeEdgePathComplex_two] at hsub

/-- At every `p` in the binary three-edge path model on `Fin 4`, the tangent dimension is `7`. -/
theorem finrank_tangent_hierarchicalModel_threeEdgePathComplex_two {p : (Fin 4 → Fin 2) → ℝ}
    (hp : p ∈ hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ)
      (hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)) p) = 7 := by
  rw [finrank_tangent_hierarchicalModel _ _ hp, rank_hierarchicalMatrix_threeEdgePathComplex_two]

/-- At every `p` in the binary three-edge path model on `Fin 4`, the degrees of freedom inside
`probSimplexInterior (Fin 4 → Fin 2)` equals `8`. -/
theorem codim_tangent_hierarchicalModel_threeEdgePathComplex_two {p : (Fin 4 → Fin 2) → ℝ}
    (hp : p ∈ hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ)
        (probSimplexInterior (Fin 4 → Fin 2)) p) -
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ)
        (hierarchicalModel threeEdgePathComplex (fun _ ↦ Fin 2)) p) = 8 := by
  rw [codim_tangent_hierarchicalModel _ _ hp, rank_hierarchicalMatrix_threeEdgePathComplex_two]
  simp

end ThreeEdgePathExamples

/-! ### 3. Tetrahedron Boundary Model on `Fin 4` -/

section TetrahedronBoundaryExamples

/-- The tetrahedron boundary `simplexBoundaryUniv (Fin 4)` is Dehn–Sommerville hierarchical. -/
theorem isDSHierarchical_tetrahedronBoundary :
    IsDSHierarchical (simplexBoundaryUniv (Fin 4)) :=
  isDSHierarchical_iff.mpr isDehnSommerville_tetrahedronBoundary

/-- `hierarchicalModel (simplexBoundaryUniv (Fin 4)) Ω` is a Dehn–Sommerville hierarchical model. -/
theorem isDSHierarchicalModel_tetrahedronBoundary (Ω : Fin 4 → Type*) [∀ i, Fintype (Ω i)] :
    IsDSHierarchicalModel (simplexBoundaryUniv (Fin 4)) Ω
      (hierarchicalModel (simplexBoundaryUniv (Fin 4)) Ω) :=
  (isDSHierarchicalModel_self _ Ω).mp isDSHierarchical_tetrahedronBoundary

/-- Polynomial rank formula for `simplexBoundaryUniv (Fin 4)` (`r > 0`):
`((hierarchicalMatrix (simplexBoundaryUniv (Fin 4)) Ω).rank : ℤ) = -1 + 4*r - 6*r^2 + 4*r^3`. -/
theorem rank_hierarchicalMatrix_tetrahedronBoundary {Ω : Fin 4 → Type*} [∀ i, Fintype (Ω i)]
    {r : ℕ} (hr : 0 < r) (hcard : ∀ i : Fin 4, Fintype.card (Ω i) = r) :
    ((hierarchicalMatrix (simplexBoundaryUniv (Fin 4)) Ω).rank : ℤ) =
      -1 + 4 * (r : ℤ) - 6 * (r : ℤ) ^ 2 + 4 * (r : ℤ) ^ 3 := by
  rw [rank_hierarchicalMatrix_const_eq_sum_eCoeff _ hr hcard, maxFaceCard_tetrahedronBoundary,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    eCoeff_tetrahedronBoundary_zero, eCoeff_tetrahedronBoundary_one,
    eCoeff_tetrahedronBoundary_two, eCoeff_tetrahedronBoundary_three]
  ring

/-- For four binary variables `Fin 2`, `hierarchicalMatrix (simplexBoundaryUniv (Fin 4))` has rank
`15`. -/
theorem rank_hierarchicalMatrix_tetrahedronBoundary_two :
    (hierarchicalMatrix (simplexBoundaryUniv (Fin 4)) (fun _ ↦ Fin 2)).rank = 15 := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [rank_hierarchicalMatrix_tetrahedronBoundary (r := 2) (by decide)
    (fun _ ↦ Fintype.card_fin 2)]
  norm_num

/-- For four binary variables `Fin 2`, `hierarchicalModel (simplexBoundaryUniv (Fin 4))` is a
smooth `14`-dimensional embedded submanifold of `(Fin 4 → Fin 2) → ℝ`. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_tetrahedronBoundary_two :
    IsEmbeddedSubmanifold 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ) ⊤ 14
      (hierarchicalModel (simplexBoundaryUniv (Fin 4)) (fun _ ↦ Fin 2)) := by
  have hsub := isEmbeddedSubmanifold_hierarchicalModel (simplexBoundaryUniv (Fin 4))
    (fun _ ↦ Fin 2)
  rwa [rank_hierarchicalMatrix_tetrahedronBoundary_two] at hsub

/-- At every `p` in the binary tetrahedron boundary model on `Fin 4`, the tangent dimension is
`14`. -/
theorem finrank_tangent_hierarchicalModel_tetrahedronBoundary_two {p : (Fin 4 → Fin 2) → ℝ}
    (hp : p ∈ hierarchicalModel (simplexBoundaryUniv (Fin 4)) (fun _ ↦ Fin 2)) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ)
      (hierarchicalModel (simplexBoundaryUniv (Fin 4)) (fun _ ↦ Fin 2)) p) = 14 := by
  rw [finrank_tangent_hierarchicalModel _ _ hp, rank_hierarchicalMatrix_tetrahedronBoundary_two]

/-- At every `p` in the binary tetrahedron boundary model on `Fin 4`, the degrees of freedom inside
`probSimplexInterior (Fin 4 → Fin 2)` equals `1`. -/
theorem codim_tangent_hierarchicalModel_tetrahedronBoundary_two {p : (Fin 4 → Fin 2) → ℝ}
    (hp : p ∈ hierarchicalModel (simplexBoundaryUniv (Fin 4)) (fun _ ↦ Fin 2)) :
    Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ)
        (probSimplexInterior (Fin 4 → Fin 2)) p) -
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 2) → ℝ)
        (hierarchicalModel (simplexBoundaryUniv (Fin 4)) (fun _ ↦ Fin 2)) p) = 1 := by
  rw [codim_tangent_hierarchicalModel _ _ hp, rank_hierarchicalMatrix_tetrahedronBoundary_two]
  simp

end TetrahedronBoundaryExamples

/-! ### 4. Joint Intended-Domain Non-Vacuity Benchmark -/

section JointBenchmark

/-- **Joint intended-domain benchmark on the `4`-cycle ternary hierarchical log-linear model.**
For `Γ := cyclicComplex 4` and `Ω := fun _ : Fin 4 ↦ Fin 3`, the uniform facet-parameter
distribution `p := hierarchicalParamDist Γ Ω (fun _ ↦ 1)` belongs to `hierarchicalModel Γ Ω` and
simultaneously witnesses that `Γ` is genuinely intermediate (`Γ ≠ ⊥`, `Γ ≠ ⊤`,
`Γ ≠ simplexBoundaryUniv (Fin 4)`), `IsDSHierarchicalModel Γ Ω` holds,
`(hierarchicalMatrix Γ Ω).rank = 25`, `evalFineExpHilbertSeries Γ (Real.log 3) = 25`,
`hierarchicalModel Γ Ω` is a smooth `24`-dimensional embedded submanifold, and at `p` the tangent
dimension is `24` with `56` degrees of freedom inside `probSimplexInterior (Fin 4 → Fin 3)`. -/
theorem joint_nonvacuity_cyclicComplex_four_ternary :
    let Γ := cyclicComplex 4
    let Ω : Fin 4 → Type := fun _ ↦ Fin 3
    let p : (Fin 4 → Fin 3) → ℝ := hierarchicalParamDist Γ Ω (fun _ ↦ 1)
    p ∈ hierarchicalModel Γ Ω ∧ Γ ≠ ⊥ ∧ Γ ≠ ⊤ ∧ Γ ≠ simplexBoundaryUniv (Fin 4) ∧
      IsDSHierarchicalModel Γ Ω (hierarchicalModel Γ Ω) ∧
      (hierarchicalMatrix Γ Ω).rank = 25 ∧
      evalFineExpHilbertSeries Γ (Real.log 3) = 25 ∧
      IsEmbeddedSubmanifold 𝓘(ℝ, (Fin 4 → Fin 3) → ℝ) ⊤ 24 (hierarchicalModel Γ Ω) ∧
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 3) → ℝ)
        (hierarchicalModel Γ Ω) p) = 24 ∧
      Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 3) → ℝ)
          (probSimplexInterior (Fin 4 → Fin 3)) p) -
        Module.finrank ℝ (submanifoldTangentSubspace 𝓘(ℝ, (Fin 4 → Fin 3) → ℝ)
          (hierarchicalModel Γ Ω) p) = 56 := by
  dsimp only
  have hm : 3 ≤ 4 := by decide
  have hr : 0 < 3 := by decide
  have hcard : ∀ _ : Fin 4, Fintype.card (Fin 3) = 3 := fun _ ↦ Fintype.card_fin 3
  have hp : hierarchicalParamDist (cyclicComplex 4) (fun _ ↦ Fin 3) (fun _ ↦ 1) ∈
      hierarchicalModel (cyclicComplex 4) (fun _ ↦ Fin 3) := by
    rw [mem_hierarchicalModel_iff]
    refine ⟨probSimplexInterior_subset_probSimplex _
      (hierarchicalParamDist_mem_probSimplexInterior _ _ fun _ ↦ zero_lt_one),
      fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩
  have hmax := maxFaceCard_cyclicComplex hm
  have hne_bot : cyclicComplex 4 ≠ ⊥ := fun h ↦ by
    have h1 := congrArg AbstractSimplicialComplex.maxFaceCard h
    rw [hmax, maxFaceCard_bot] at h1
    omega
  have hne_top : cyclicComplex 4 ≠ ⊤ := fun h ↦ by
    have h1 := congrArg AbstractSimplicialComplex.maxFaceCard h
    rw [hmax, maxFaceCard_top, Fintype.card_fin] at h1
    omega
  have hne_bdry : cyclicComplex 4 ≠ simplexBoundaryUniv (Fin 4) := fun h ↦ by
    have h1 := congrArg AbstractSimplicialComplex.maxFaceCard h
    rw [hmax, maxFaceCard_tetrahedronBoundary] at h1
    omega
  have hrank : (hierarchicalMatrix (cyclicComplex 4) (fun _ ↦ Fin 3)).rank = 25 := by
    rw [rank_hierarchicalMatrix_fin_cyclicComplex_nat hm hr]
  have heval : evalFineExpHilbertSeries (cyclicComplex 4) (Real.log 3) = 25 := by
    have h := rank_hierarchicalMatrix_fin_const_eq_evalFineExpHilbertSeries (cyclicComplex 4) hr
    rw [hrank] at h
    simpa using h.symm
  refine ⟨hp, hne_bot, hne_top, hne_bdry,
    isDSHierarchicalModel_cyclicComplex hm (fun _ ↦ Fin 3), hrank, heval,
    isEmbeddedSubmanifold_hierarchicalModel_cyclicComplex hm hr hcard,
    finrank_tangent_hierarchicalModel_cyclicComplex hm hr hcard hp,
    by simpa using codim_tangent_hierarchicalModel_cyclicComplex hm hr hcard hp⟩

end JointBenchmark

end Papers.arxiv_2211_03765
end
