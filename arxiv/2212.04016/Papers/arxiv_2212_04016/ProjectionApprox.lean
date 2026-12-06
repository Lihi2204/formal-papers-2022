module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Andrew Lanham, "Quantum-Inspired
   Approximations to Constraint Satisfaction Problems", arXiv:2212.04016,
   https://arxiv.org/abs/2212.04016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_04016.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04016.FourierIndicators

/-!
# Orthogonal Projection Approximation and Convergence (`arXiv:2212.04016`, Section 3)

This module formalizes Section 3 (`sec:algo`) of S. Andrew Lanham, *Quantum-Inspired
Approximations to Constraint Satisfaction Problems* (`arXiv:2212.04016`): the `ℓ₂`-optimal
orthogonal projection `ω̃ = A (Aᵀ A)⁻¹ Aᵀ ω` onto column spaces spanned by the constant function
and clause complement indicators (and their higher-order Hadamard products).

## Main definitions

- `colMatrix`: design matrix `A` whose columns are a family `cols : J → (ι → Bool) → ℝ`.
- `colSubspace`: column subspace `span ℝ {cols j}` inside `EuclideanSpace ℝ (ι → Bool)`.
- `colProj`: orthogonal projection of a target pseudo-Boolean function onto `colSubspace cols`.
- `matrixApprox`: explicit normal-equation projection `A (Aᵀ A)⁻¹ Aᵀ target` (`main.tex:137`).
- `plancherelGram`: normalized Fourier Gram matrix `G_{ij} = ∑_S f̂_i(S) f̂_j(S)` (`main.tex:154`).
- `unitRHSWeights`, `unitRHSApprox`, `plancherelUnitRHSApprox`: approximations formed from the
  precomputed right-hand side `e₀ = [1, 0, …, 0]ᵀ` (`main.tex:150-159`).

## Main results

- `transpose_mul_self_eq_gram`, `gram_eq_pow_mul_plancherelGram`, `plancherelGram_eq_sum_inter`:
  Plancherel Gram matrix representation and sparse-support evaluation (`main.tex:154`).
- `posDef_transpose_mul_self_iff_linearIndependent`,
  `isUnit_det_transpose_mul_self_of_linearIndependent`, `matrixApprox_eq_colProj`:
  equivalence of `A (Aᵀ A)⁻¹ Aᵀ ω` with `Submodule.starProjection` (`main.tex:137`).
- `colProj_pythagorean`, `colProj_best_l2_approx`, `matrixApprox_best_l2_approx`,
  `colProj_max_overlap`: least-squares `ℓ₂`-optimality and maximal inner-product overlap
  (amplitude amplification characterization, `main.tex:134-138, 164`).
- `firstOrderMatrix_transpose_mulVec_oracleFn`, `firstOrderMatrix_transpose_mulVec_oraclePMF`,
  `pairOrderMatrix_transpose_mulVec_oraclePMF`: exact precomputation `Aᵀ ω_pmf = [1, 0, …, 0]ᵀ`
  (`main.tex:149-152, 162`).
- `firstOrder_matrixApprox_eq_sum`, `fourierCoeff_firstOrder_matrixApprox`,
  `bias1_firstOrder_matrixApprox`, `card_fourierSupport_firstOrder_matrixApprox_le`:
  explicit expansion `ω̂ = a₀ 1 + ∑ a_j k_{j-1}` (`main.tex:157`), its Fourier spectrum,
  degree-1 bit bias, and sparsity bound `≤ 1 + M 2^k`.
- `firstOrder_unitRHSApprox_eq_smul`, `pairOrder_unitRHSApprox_eq_smul`,
  `unitRHSApprox_eq_colProj_of_basis`, `plancherelUnitRHSApprox_eq_pow_smul`: positive-scale
  proportionality justifying the heuristic `1ᵀ ω = 1`, Plancherel normalization, and
  rank-independent basis equivalence (`main.tex:141, 162, 186`).
- `colSubspace_pairOrderCols_mono`, `colProj_error_antitone`: monotonic `ℓ₂`-error reduction and
  overlap increase under column refinement (`main.tex:162, 186`).
- `oracleFn_eq_alternating_sum_clauseProd`, `fullOrder_colProj_eq_oracleFn`: exact convergence
  to `ω` at full order `M` (`main.tex:164`).
- `nonvacuity_threeSAT_firstOrder`: unconditional non-degenerate 3-SAT joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2212_04016

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators Matrix RealInnerProductSpace

section MatrixDefs

variable {ι J : Type*}

/-- Design matrix `A` with rows indexed by spin configurations `ι → Bool` and columns given
by `cols : J → (ι → Bool) → ℝ` (`main.tex:134-141`). -/
@[nolint defsWithUnderscore]
def colMatrix (cols : J → (ι → Bool) → ℝ) : Matrix (ι → Bool) J ℝ :=
  Matrix.of fun s j ↦ cols j s

/-- Entry evaluation of `colMatrix`. -/
theorem colMatrix_apply (cols : J → (ι → Bool) → ℝ) (s : ι → Bool) (j : J) :
    colMatrix cols s j = cols j s := by
  rfl

/-- Column subspace `col(A) ⊆ EuclideanSpace ℝ (ι → Bool)` spanned by `cols`. -/
@[nolint defsWithUnderscore]
def colSubspace (cols : J → (ι → Bool) → ℝ) : Submodule ℝ (EuclideanSpace ℝ (ι → Bool)) :=
  Submodule.span ℝ (Set.range fun j : J ↦ WithLp.toLp 2 (cols j))

/-- `colMatrix cols *ᵥ a` evaluates to the linear combination `∑ j, cols j s * a j`. -/
theorem colMatrix_mulVec_apply [Fintype J] (cols : J → (ι → Bool) → ℝ) (a : J → ℝ)
    (s : ι → Bool) :
    (colMatrix cols *ᵥ a) s = ∑ j : J, cols j s * a j := by
  simp [Matrix.mulVec, dotProduct, colMatrix_apply]

/-- Every matrix-vector product `A *ᵥ a` lies in `colSubspace cols`. -/
theorem toLp_colMatrix_mulVec_mem [Fintype J] (cols : J → (ι → Bool) → ℝ) (a : J → ℝ) :
    WithLp.toLp 2 (colMatrix cols *ᵥ a) ∈ colSubspace cols := by
  have hsum : WithLp.toLp 2 (colMatrix cols *ᵥ a) =
      ∑ j : J, a j • WithLp.toLp 2 (cols j) := by
    ext s
    change (colMatrix cols *ᵥ a) s = WithLp.ofLp (∑ j : J, a j • WithLp.toLp 2 (cols j)) s
    rw [colMatrix_mulVec_apply, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end MatrixDefs

section EuclideanProj

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

/-- The inner product in `EuclideanSpace ℝ (ι → Bool)` is the standard Euclidean sum. -/
theorem inner_toLp_eq_sum (f g : (ι → Bool) → ℝ) :
    ⟪WithLp.toLp 2 f, WithLp.toLp 2 g⟫ = ∑ s : ι → Bool, f s * g s := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Orthogonal projection of `target` onto `colSubspace cols` in `EuclideanSpace ℝ (ι → Bool)`.
This agrees with `matrixApprox cols target` whenever `cols` is linearly independent and remains
well-defined even when columns are linearly dependent. -/
@[nolint defsWithUnderscore]
noncomputable def colProj (cols : J → (ι → Bool) → ℝ) (target : (ι → Bool) → ℝ) :
    (ι → Bool) → ℝ :=
  WithLp.ofLp ((colSubspace cols).starProjection (WithLp.toLp 2 target))

/-- `WithLp.toLp 2 (colProj cols target)` equals `(colSubspace cols).starProjection`. -/
theorem toLp_colProj (cols : J → (ι → Bool) → ℝ) (target : (ι → Bool) → ℝ) :
    WithLp.toLp 2 (colProj cols target) =
      (colSubspace cols).starProjection (WithLp.toLp 2 target) := by
  rfl

/-- `colProj` is linear in scalar multiplication of the target. -/
theorem colProj_smul (cols : J → (ι → Bool) → ℝ) (c : ℝ) (target : (ι → Bool) → ℝ) :
    colProj cols (c • target) = c • colProj cols target := by
  have hto : WithLp.toLp 2 (c • target) = c • WithLp.toLp 2 target := rfl
  funext s
  change WithLp.ofLp ((colSubspace cols).starProjection (WithLp.toLp 2 (c • target))) s =
    c * WithLp.ofLp ((colSubspace cols).starProjection (WithLp.toLp 2 target)) s
  rw [hto, map_smul]
  rfl

/-- `(colMatrix cols)ᵀ *ᵥ f` computes the Euclidean inner products `⟨cols j, f⟩`. -/
theorem colMatrix_transpose_mulVec_apply (cols : J → (ι → Bool) → ℝ)
    (f : (ι → Bool) → ℝ) (j : J) :
    ((colMatrix cols)ᵀ *ᵥ f) j = ∑ s : ι → Bool, cols j s * f s := by
  simp [Matrix.mulVec, dotProduct, colMatrix_apply]

/-- Normalized Fourier (Plancherel) Gram matrix `G_{ij} = ∑_S (cols i)̂(S) (cols j)̂(S)`
from `main.tex:154`. -/
@[nolint defsWithUnderscore]
noncomputable def plancherelGram (cols : J → (ι → Bool) → ℝ) : Matrix J J ℝ :=
  Matrix.of fun i j ↦ ∑ S : Finset ι, fourierCoeff (cols i) S * fourierCoeff (cols j) S

/-- Entry evaluation of `plancherelGram`. -/
theorem plancherelGram_apply (cols : J → (ι → Bool) → ℝ) (i j : J) :
    plancherelGram cols i j =
      ∑ S : Finset ι, fourierCoeff (cols i) S * fourierCoeff (cols j) S := by
  rfl

/-- `Aᵀ A` coincides with Mathlib's `Matrix.gram ℝ` of the column vectors. -/
theorem transpose_mul_self_eq_gram (cols : J → (ι → Bool) → ℝ) :
    (colMatrix cols)ᵀ * colMatrix cols = Matrix.gram ℝ (fun j ↦ WithLp.toLp 2 (cols j)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.gram_apply, inner_toLp_eq_sum]
  simp [colMatrix_apply]

/-- **Plancherel Gram matrix identity** (`main.tex:154`):
`(Aᵀ A)_{ij} = 2^n ∑_S (cols i)̂(S) (cols j)̂(S) = 2^n * plancherelGram cols i j`. -/
theorem gram_eq_pow_mul_plancherelGram (cols : J → (ι → Bool) → ℝ) :
    (colMatrix cols)ᵀ * colMatrix cols =
      ((2 : ℝ) ^ Fintype.card ι) • plancherelGram cols := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, plancherelGram_apply]
  have hp := plancherel_sum (cols i) (cols j)
  have h2 : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  rw [← hp, ← mul_assoc, mul_one_div_cancel h2, one_mul]
  simp [colMatrix_apply]

/-- **Sparse support evaluation of `plancherelGram`** (`main.tex:154`):
each Gram entry sums strictly over the intersection of the two columns' Fourier supports. -/
theorem plancherelGram_eq_sum_inter (cols : J → (ι → Bool) → ℝ) (i j : J) :
    plancherelGram cols i j =
      ∑ S ∈ fourierSupport (cols i) ∩ fourierSupport (cols j),
        fourierCoeff (cols i) S * fourierCoeff (cols j) S := by
  rw [plancherelGram_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
  rw [Finset.mem_inter, mem_fourierSupport_iff, mem_fourierSupport_iff] at hS
  by_cases hi : fourierCoeff (cols i) S = 0
  · rw [hi, zero_mul]
  · have hj : fourierCoeff (cols j) S = 0 := by
      by_contra hne
      exact hS ⟨hi, hne⟩
    rw [hj, mul_zero]

/-- `Aᵀ A` is positive definite if and only if the column family `cols` is linearly independent. -/
theorem posDef_transpose_mul_self_iff_linearIndependent (cols : J → (ι → Bool) → ℝ) :
    ((colMatrix cols)ᵀ * colMatrix cols).PosDef ↔ LinearIndependent ℝ cols := by
  rw [transpose_mul_self_eq_gram, Matrix.posDef_gram_iff_linearIndependent]
  let e : ((ι → Bool) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (ι → Bool) :=
    (WithLp.linearEquiv 2 ℝ ((ι → Bool) → ℝ)).symm
  have hcomp : (fun j ↦ WithLp.toLp 2 (cols j)) = e ∘ cols := rfl
  rw [hcomp]
  exact e.toLinearMap.linearIndependent_iff (LinearEquiv.ker e)

/-- **Pythagorean identity for column-space projection**: for every coefficient vector `a`,
`‖target - A a‖² = ‖target - colProj cols target‖² + ‖colProj cols target - A a‖²`. -/
theorem colProj_pythagorean [Fintype J] (cols : J → (ι → Bool) → ℝ)
    (target : (ι → Bool) → ℝ) (a : J → ℝ) :
    ‖WithLp.toLp 2 target - WithLp.toLp 2 (colMatrix cols *ᵥ a)‖ ^ 2 =
      ‖WithLp.toLp 2 target - WithLp.toLp 2 (colProj cols target)‖ ^ 2 +
        ‖WithLp.toLp 2 (colProj cols target) - WithLp.toLp 2 (colMatrix cols *ᵥ a)‖ ^ 2 := by
  let y := WithLp.toLp 2 target
  let p := (colSubspace cols).starProjection y
  let w := WithLp.toLp 2 (colMatrix cols *ᵥ a)
  have hp_mem : p ∈ colSubspace cols := Submodule.starProjection_apply_mem _ _
  have hw_mem : w ∈ colSubspace cols := toLp_colMatrix_mulVec_mem cols a
  have hsub_mem : p - w ∈ colSubspace cols := Submodule.sub_mem _ hp_mem hw_mem
  have hortho : ⟪y - p, p - w⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero y (p - w) hsub_mem
  have hdecomp : y - w = (y - p) + (p - w) := by abel
  change ‖y - w‖ ^ 2 = ‖y - p‖ ^ 2 + ‖p - w‖ ^ 2
  rw [hdecomp, norm_add_sq_real, hortho, mul_zero, add_zero]

/-- **Least-squares `ℓ₂`-optimality** (`main.tex:134-138`): `colProj cols target` minimizes
the Euclidean distance `‖target - A a‖` over all coefficient vectors `a : J → ℝ`. -/
theorem colProj_best_l2_approx [Fintype J] (cols : J → (ι → Bool) → ℝ)
    (target : (ι → Bool) → ℝ) (a : J → ℝ) :
    ‖WithLp.toLp 2 target - WithLp.toLp 2 (colProj cols target)‖ ≤
      ‖WithLp.toLp 2 target - WithLp.toLp 2 (colMatrix cols *ᵥ a)‖ := by
  have hpyth := colProj_pythagorean cols target a
  have hsq : ‖WithLp.toLp 2 target - WithLp.toLp 2 (colProj cols target)‖ ^ 2 ≤
      ‖WithLp.toLp 2 target - WithLp.toLp 2 (colMatrix cols *ᵥ a)‖ ^ 2 := by
    have hnn : 0 ≤ ‖WithLp.toLp 2 (colProj cols target) -
        WithLp.toLp 2 (colMatrix cols *ᵥ a)‖ ^ 2 := sq_nonneg _
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Maximal overlap (amplitude amplification optimality, `main.tex:164`)**: among all unit
vectors `v ∈ colSubspace cols`, the normalized projection `p / ‖p‖` maximizes the inner product
`⟪v, target⟫`, achieving value `‖p‖`. -/
theorem colProj_max_overlap (cols : J → (ι → Bool) → ℝ) (target : (ι → Bool) → ℝ)
    (hpne : WithLp.toLp 2 (colProj cols target) ≠ 0)
    {v : EuclideanSpace ℝ (ι → Bool)} (hv : v ∈ colSubspace cols) (hunit : ‖v‖ = 1) :
    ⟪v, WithLp.toLp 2 target⟫ ≤
        ⟪‖WithLp.toLp 2 (colProj cols target)‖⁻¹ • WithLp.toLp 2 (colProj cols target),
          WithLp.toLp 2 target⟫ ∧
      ⟪‖WithLp.toLp 2 (colProj cols target)‖⁻¹ • WithLp.toLp 2 (colProj cols target),
        WithLp.toLp 2 target⟫ = ‖WithLp.toLp 2 (colProj cols target)‖ := by
  let y := WithLp.toLp 2 target
  let p := (colSubspace cols).starProjection y
  have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hpne
  have hinner_p : ⟪p, y⟫ = ‖p‖ ^ 2 := by
    have hortho := Submodule.starProjection_inner_eq_zero (K := colSubspace cols) y p
      (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hortho
    linarith
  have hunit_inner : ⟪‖p‖⁻¹ • p, y⟫ = ‖p‖ := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hinner_p]
    have hne : ‖p‖ ≠ 0 := hp_norm_pos.ne'
    field_simp [hne]
  have hinner_v : ⟪v, y⟫ = ⟪v, p⟫ := by
    have hortho : ⟪y - p, v⟫ = 0 := Submodule.starProjection_inner_eq_zero y v hv
    rw [inner_sub_left, real_inner_comm v y, real_inner_comm v p] at hortho
    linarith
  have hcs : ⟪v, p⟫ ≤ ‖p‖ := by
    calc
      ⟪v, p⟫ ≤ |⟪v, p⟫| := le_abs_self _
      _ ≤ ‖v‖ * ‖p‖ := abs_real_inner_le_norm v p
      _ = ‖p‖ := by rw [hunit, one_mul]
  change ⟪v, y⟫ ≤ ⟪‖p‖⁻¹ • p, y⟫ ∧ ⟪‖p‖⁻¹ • p, y⟫ = ‖p‖
  exact ⟨by rw [hinner_v, hunit_inner]; exact hcs, hunit_inner⟩

/-- **Monotonic error non-increase and overlap non-decrease under subspace enlargement**
(`main.tex:162, 186-188`): adding columns never increases the `ℓ₂` approximation error and never
decreases the overlap `⟪colProj, target⟫`. -/
theorem colProj_error_antitone {J₁ J₂ : Type*}
    {cols₁ : J₁ → (ι → Bool) → ℝ} {cols₂ : J₂ → (ι → Bool) → ℝ}
    (hsub : colSubspace cols₁ ≤ colSubspace cols₂) (target : (ι → Bool) → ℝ) :
    ‖WithLp.toLp 2 target - WithLp.toLp 2 (colProj cols₂ target)‖ ≤
        ‖WithLp.toLp 2 target - WithLp.toLp 2 (colProj cols₁ target)‖ ∧
      ⟪WithLp.toLp 2 (colProj cols₁ target), WithLp.toLp 2 target⟫ ≤
        ⟪WithLp.toLp 2 (colProj cols₂ target), WithLp.toLp 2 target⟫ := by
  let y := WithLp.toLp 2 target
  let U₁ := colSubspace cols₁
  let U₂ := colSubspace cols₂
  have hcomp : U₁.starProjection (U₂.starProjection y) = U₁.starProjection y := by
    have hc := Submodule.starProjection_comp_starProjection_of_le hsub
    exact DFunLike.congr_fun hc y
  have hnorm_le : ‖U₁.starProjection y‖ ≤ ‖U₂.starProjection y‖ := by
    rw [← hcomp]
    exact Submodule.norm_starProjection_apply_le (K := U₁) (U₂.starProjection y)
  have hsq_le : ‖U₁.starProjection y‖ ^ 2 ≤ ‖U₂.starProjection y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hpyth₁ : ‖y‖ ^ 2 = ‖U₁.starProjection y‖ ^ 2 + ‖y - U₁.starProjection y‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection y U₁
    rwa [Submodule.starProjection_orthogonal_val] at h
  have hpyth₂ : ‖y‖ ^ 2 = ‖U₂.starProjection y‖ ^ 2 + ‖y - U₂.starProjection y‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection y U₂
    rwa [Submodule.starProjection_orthogonal_val] at h
  have herr_sq : ‖y - U₂.starProjection y‖ ^ 2 ≤ ‖y - U₁.starProjection y‖ ^ 2 := by linarith
  have herr : ‖y - U₂.starProjection y‖ ≤ ‖y - U₁.starProjection y‖ :=
    le_of_sq_le_sq herr_sq (norm_nonneg _)
  have hinner₁ : ⟪U₁.starProjection y, y⟫ = ‖U₁.starProjection y‖ ^ 2 := by
    have hortho := Submodule.starProjection_inner_eq_zero (K := U₁) y (U₁.starProjection y)
      (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hortho
    linarith
  have hinner₂ : ⟪U₂.starProjection y, y⟫ = ‖U₂.starProjection y‖ ^ 2 := by
    have hortho := Submodule.starProjection_inner_eq_zero (K := U₂) y (U₂.starProjection y)
      (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hortho
    linarith
  exact ⟨herr, by rw [toLp_colProj, toLp_colProj, hinner₁, hinner₂]; exact hsq_le⟩

end EuclideanProj

section NormalEquations

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

/-- Explicit normal-equation matrix approximation `A (Aᵀ A)⁻¹ Aᵀ target` from
`main.tex:137` (`eq:approximation`). -/
@[nolint defsWithUnderscore]
noncomputable def matrixApprox (cols : J → (ι → Bool) → ℝ) (target : (ι → Bool) → ℝ) :
    (ι → Bool) → ℝ :=
  colMatrix cols *ᵥ (((colMatrix cols)ᵀ * colMatrix cols)⁻¹ *ᵥ ((colMatrix cols)ᵀ *ᵥ target))

/-- Normal-equation weights `(Aᵀ A)⁻¹ e_{j₀}` for the precomputed unit RHS `[1, 0, …, 0]ᵀ`
(`main.tex:150, 159`). -/
@[nolint defsWithUnderscore]
noncomputable def unitRHSWeights (cols : J → (ι → Bool) → ℝ) (j₀ : J) : J → ℝ :=
  ((colMatrix cols)ᵀ * colMatrix cols)⁻¹ *ᵥ Pi.single j₀ 1

/-- Approximation `A (Aᵀ A)⁻¹ e_{j₀}` computed from the unit RHS `[1, 0, …, 0]ᵀ`
(`main.tex:150-159`). -/
@[nolint defsWithUnderscore]
noncomputable def unitRHSApprox (cols : J → (ι → Bool) → ℝ) (j₀ : J) : (ι → Bool) → ℝ :=
  colMatrix cols *ᵥ unitRHSWeights cols j₀

/-- Approximation `A G⁻¹ e_{j₀}` computed using the normalized Plancherel Gram matrix `G`
(`main.tex:154-159`). -/
@[nolint defsWithUnderscore]
noncomputable def plancherelUnitRHSApprox (cols : J → (ι → Bool) → ℝ) (j₀ : J) :
    (ι → Bool) → ℝ :=
  colMatrix cols *ᵥ ((plancherelGram cols)⁻¹ *ᵥ Pi.single j₀ 1)

/-- When `cols` is linearly independent, `Aᵀ A` has unit determinant (is invertible). -/
theorem isUnit_det_transpose_mul_self_of_linearIndependent {cols : J → (ι → Bool) → ℝ}
    (hli : LinearIndependent ℝ cols) :
    IsUnit ((colMatrix cols)ᵀ * colMatrix cols).det := by
  have hpd : ((colMatrix cols)ᵀ * colMatrix cols).PosDef :=
    (posDef_transpose_mul_self_iff_linearIndependent cols).mpr hli
  exact isUnit_iff_ne_zero.mpr hpd.det_pos.ne'

/-- **Equivalence of normal-equation projection and orthogonal projection**
(`main.tex:134-138`, Eq. `eq:approximation`):
when `cols` is linearly independent, `A (Aᵀ A)⁻¹ Aᵀ target = (colSpace A).starProjection target`. -/
theorem matrixApprox_eq_colProj {cols : J → (ι → Bool) → ℝ}
    (hli : LinearIndependent ℝ cols) (target : (ι → Bool) → ℝ) :
    matrixApprox cols target = colProj cols target := by
  have hdet : IsUnit ((colMatrix cols)ᵀ * colMatrix cols).det :=
    isUnit_det_transpose_mul_self_of_linearIndependent hli
  have hmem : WithLp.toLp 2 (matrixApprox cols target) ∈ colSubspace cols :=
    toLp_colMatrix_mulVec_mem cols _
  have hortho_col : ∀ j : J,
      ⟪WithLp.toLp 2 target - WithLp.toLp 2 (matrixApprox cols target),
        WithLp.toLp 2 (cols j)⟫ = 0 := by
    intro j
    have hsub : WithLp.toLp 2 target - WithLp.toLp 2 (matrixApprox cols target) =
        WithLp.toLp 2 (target - matrixApprox cols target) := rfl
    rw [hsub, inner_toLp_eq_sum]
    have hcomm : ∑ s : ι → Bool, (target - matrixApprox cols target) s * cols j s =
        ((colMatrix cols)ᵀ *ᵥ (target - matrixApprox cols target)) j := by
      rw [colMatrix_transpose_mulVec_apply]
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    rw [hcomm, Matrix.mulVec_sub]
    have hcancel : (colMatrix cols)ᵀ *ᵥ matrixApprox cols target = (colMatrix cols)ᵀ *ᵥ target := by
      unfold matrixApprox
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hcancel, sub_self, Pi.zero_apply]
  have hortho : ∀ w ∈ colSubspace cols,
      ⟪WithLp.toLp 2 target - WithLp.toLp 2 (matrixApprox cols target), w⟫ = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      exact hortho_col j
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro r x _ hx
      rw [inner_smul_right, hx, mul_zero]
  have hproj := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem hortho
  funext s
  exact (congrArg (fun v : EuclideanSpace ℝ (ι → Bool) ↦ WithLp.ofLp v s) hproj).symm

/-- **Least-squares optimality of `matrixApprox`** (`main.tex:137`): when `cols` is linearly
independent, `A (Aᵀ A)⁻¹ Aᵀ target` is the best `ℓ₂`-approximation in `col(A)`. -/
theorem matrixApprox_best_l2_approx {cols : J → (ι → Bool) → ℝ}
    (hli : LinearIndependent ℝ cols) (target : (ι → Bool) → ℝ) (a : J → ℝ) :
    ‖WithLp.toLp 2 target - WithLp.toLp 2 (matrixApprox cols target)‖ ≤
      ‖WithLp.toLp 2 target - WithLp.toLp 2 (colMatrix cols *ᵥ a)‖ := by
  rw [matrixApprox_eq_colProj hli]
  exact colProj_best_l2_approx cols target a

/-- **Scale invariance of Plancherel Gram normalization** (`main.tex:154`):
for linearly independent columns, computing `A G⁻¹ e_{j₀}` with the normalized Plancherel Gram
matrix `G = 2⁻ⁿ Aᵀ A` yields `2^n` times `A (Aᵀ A)⁻¹ e_{j₀}` (a positive constant rescaling). -/
theorem plancherelUnitRHSApprox_eq_pow_smul {cols : J → (ι → Bool) → ℝ}
    (hli : LinearIndependent ℝ cols) (j₀ : J) :
    plancherelUnitRHSApprox cols j₀ =
      ((2 : ℝ) ^ Fintype.card ι) • unitRHSApprox cols j₀ := by
  have hdet : IsUnit ((colMatrix cols)ᵀ * colMatrix cols).det :=
    isUnit_det_transpose_mul_self_of_linearIndependent hli
  have hinv : (plancherelGram cols)⁻¹ =
      ((2 : ℝ) ^ Fintype.card ι) • ((colMatrix cols)ᵀ * colMatrix cols)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← gram_eq_pow_mul_plancherelGram,
      Matrix.mul_nonsing_inv _ hdet]
  unfold plancherelUnitRHSApprox unitRHSApprox unitRHSWeights
  rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul]

end NormalEquations

section FormulaApproximation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Precomputation of `Aᵀ ω` for the first-order matrix** (`main.tex:141-151`):
`(Aᵀ ω)_0 = #(solutionSet φ)` and `(Aᵀ ω)_{m+1} = 0` for all `m`. -/
theorem firstOrderMatrix_transpose_mulVec_oracleFn {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) :
    (colMatrix (firstOrderCols k φ))ᵀ *ᵥ oracleFn k φ =
      ((solutionSet φ).card : ℝ) • Pi.single 0 1 := by
  ext j
  rw [colMatrix_transpose_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ ?_ j
  · simp [firstOrderCols_zero, sum_oracleFn_eq_card_solutionSet hφ]
  · intro m
    simp only [firstOrderCols_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero m), mul_zero]
    exact sum_clauseIndicator_mul_oracleFn hφ m

/-- **Exact precomputation `Aᵀ ω_pmf = [1, 0, …, 0]ᵀ`** (`main.tex:150`, Eq. (10)):
for the normalized uniform oracle distribution of a satisfiable proper `k`-CNF formula,
`Aᵀ ω_pmf` equals the first standard basis vector `e₀`. -/
theorem firstOrderMatrix_transpose_mulVec_oraclePMF {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (hsat : φ.Satisfiable) :
    (colMatrix (firstOrderCols k φ))ᵀ *ᵥ oraclePMF k φ = Pi.single 0 1 := by
  have hpos : (0 : ℝ) < ((solutionSet φ).card : ℝ) := by
    rw [← sum_oracleFn_eq_card_solutionSet hφ]
    exact (sum_oracleFn_pos_iff_satisfiable hφ).mpr hsat
  have hne : ((solutionSet φ).card : ℝ) ≠ 0 := hpos.ne'
  have hpmf : oraclePMF k φ = (((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ := by
    funext s
    rw [oraclePMF_apply, sum_oracleFn_eq_card_solutionSet hφ, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  rw [hpmf, Matrix.mulVec_smul, firstOrderMatrix_transpose_mulVec_oracleFn hφ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- **Exact precomputation `A_pairsᵀ ω_pmf = [1, 0, …, 0]ᵀ` for second-order refinements**
(`main.tex:162, 186`): every added pair column `k_i ⊙ k_j` is also orthogonal to `ω`. -/
theorem pairOrderMatrix_transpose_mulVec_oraclePMF {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (hsat : φ.Satisfiable)
    (pairs : Finset (Fin φ.length × Fin φ.length)) :
    (colMatrix (pairOrderCols k φ pairs))ᵀ *ᵥ oraclePMF k φ = Pi.single (Sum.inl 0) 1 := by
  have hpmf : oraclePMF k φ = (((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ := by
    funext s
    rw [oraclePMF_apply, sum_oracleFn_eq_card_solutionSet hφ, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  ext idx
  rcases idx with j | p
  · rw [colMatrix_transpose_mulVec_apply]
    have h0 := congrFun (firstOrderMatrix_transpose_mulVec_oraclePMF hφ hsat) j
    rw [colMatrix_transpose_mulVec_apply] at h0
    simp only [pairOrderCols_inl]
    rw [h0]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  · rw [colMatrix_transpose_mulVec_apply]
    simp only [pairOrderCols_inr, Pi.single_eq_of_ne (Sum.inr_ne_inl)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hadamardProd_apply, hpmf, Pi.smul_apply, smul_eq_mul]
    have h0 : clauseIndicator k (φ.get p.1.2) s * oracleFn k φ s = 0 :=
      clauseIndicator_mul_oracleFn_eq_zero hφ p.1.2 s
    calc
      clauseIndicator k (φ.get p.1.1) s * clauseIndicator k (φ.get p.1.2) s *
          (((solutionSet φ).card : ℝ)⁻¹ * oracleFn k φ s)
        = clauseIndicator k (φ.get p.1.1) s * ((solutionSet φ).card : ℝ)⁻¹ *
            (clauseIndicator k (φ.get p.1.2) s * oracleFn k φ s) := by ring
      _ = 0 := by rw [h0, mul_zero]

/-- **Explicit weighted expansion of the first-order approximation**
(`main.tex:157`, Eq. `eq:best_approx`):
`ω̂(s) = a₀ + ∑_{j=0}^{M-1} a_{j+1} k_j(s)`. -/
theorem firstOrder_matrixApprox_eq_sum (k : ℕ) (φ : CNF ι) (target : (ι → Bool) → ℝ)
    (s : ι → Bool) :
    let a := ((colMatrix (firstOrderCols k φ))ᵀ * colMatrix (firstOrderCols k φ))⁻¹ *ᵥ
      ((colMatrix (firstOrderCols k φ))ᵀ *ᵥ target)
    matrixApprox (firstOrderCols k φ) target s =
      a 0 + ∑ m : Fin φ.length, a m.succ * clauseIndicator k (φ.get m) s := by
  intro a
  change (colMatrix (firstOrderCols k φ) *ᵥ a) s = _
  rw [colMatrix_mulVec_apply, Fin.sum_univ_succ]
  simp only [firstOrderCols_zero, one_mul, firstOrderCols_succ]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Fourier coefficients of the first-order approximation `ω̂ = a₀ 1 + ∑_m a_{m+1} k_m`. -/
theorem fourierCoeff_firstOrder_matrixApprox (k : ℕ) (φ : CNF ι) (target : (ι → Bool) → ℝ)
    (S : Finset ι) :
    let a := ((colMatrix (firstOrderCols k φ))ᵀ * colMatrix (firstOrderCols k φ))⁻¹ *ᵥ
      ((colMatrix (firstOrderCols k φ))ᵀ *ᵥ target)
    fourierCoeff (matrixApprox (firstOrderCols k φ) target) S =
      (if S = ∅ then a 0 else 0) +
        ∑ m : Fin φ.length, a m.succ * fourierCoeff (clauseIndicator k (φ.get m)) S := by
  intro a
  have hfun : matrixApprox (firstOrderCols k φ) target =
      fun s ↦ a 0 + ∑ m : Fin φ.length, a m.succ * clauseIndicator k (φ.get m) s :=
    funext (firstOrder_matrixApprox_eq_sum k φ target)
  rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum_mul]

/-- Exact first-order bit bias `β_i(ω̂)` of the first-order approximation in terms of the
weights `a_{m+1}` and clause signs `c_{m,i}` (`main.tex:116, 157`). -/
theorem bias1_firstOrder_matrixApprox (k : ℕ) (φ : CNF ι) (target : (ι → Bool) → ℝ) (i : ι) :
    let a := ((colMatrix (firstOrderCols k φ))ᵀ * colMatrix (firstOrderCols k φ))⁻¹ *ᵥ
      ((colMatrix (firstOrderCols k φ))ᵀ *ᵥ target)
    bias1 (matrixApprox (firstOrderCols k φ) target) i =
      -((2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ k) *
        ∑ m : Fin φ.length, a m.succ * clauseSign (φ.get m) i := by
  intro a
  rw [bias1_eq_pow_mul_fourierCoeff, fourierCoeff_firstOrder_matrixApprox]
  have hne : ({i} : Finset ι) ≠ ∅ := Finset.singleton_ne_empty i
  simp only [hne, ite_false, zero_add]
  simp_rw [fourierCoeff_clauseIndicator_singleton]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- **Fourier sparsity bound for the first-order approximation** (`main.tex:154-159`):
`ω̂` has at most `1 + M * 2^k` nonzero Fourier coefficients. -/
theorem card_fourierSupport_firstOrder_matrixApprox_le {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (target : (ι → Bool) → ℝ) :
    (fourierSupport (matrixApprox (firstOrderCols k φ) target)).card ≤ 1 + φ.length * 2 ^ k := by
  have hsub : fourierSupport (matrixApprox (firstOrderCols k φ) target) ⊆
      ({∅} : Finset (Finset ι)) ∪
        Finset.univ.biUnion
          (fun m : Fin φ.length ↦ fourierSupport (clauseIndicator k (φ.get m))) := by
    intro S hS
    have hnz : fourierCoeff (matrixApprox (firstOrderCols k φ) target) S ≠ 0 :=
      mem_fourierSupport_iff.mp hS
    rw [fourierCoeff_firstOrder_matrixApprox] at hnz
    by_cases h0 : S = ∅
    · subst h0
      exact Finset.mem_union_left _ (Finset.mem_singleton_self ∅)
    · simp only [h0, ite_false, zero_add] at hnz
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, ?_⟩)
      exact mem_fourierSupport_iff.mpr (right_ne_zero_of_mul hm)
  calc
    (fourierSupport (matrixApprox (firstOrderCols k φ) target)).card
      ≤ (({∅} : Finset (Finset ι)) ∪
          Finset.univ.biUnion
            (fun m : Fin φ.length ↦ fourierSupport (clauseIndicator k (φ.get m)))).card :=
        Finset.card_le_card hsub
    _ ≤ ({∅} : Finset (Finset ι)).card +
          (Finset.univ.biUnion
            (fun m : Fin φ.length ↦ fourierSupport (clauseIndicator k (φ.get m)))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ m : Fin φ.length, (fourierSupport (clauseIndicator k (φ.get m))).card := by
        rw [Finset.card_singleton]
        exact Nat.add_le_add_left Finset.card_biUnion_le 1
    _ = 1 + φ.length * 2 ^ k := by
        simp_rw [fun m ↦ card_fourierSupport_clauseIndicator (hφ.get m)]
        simp

/-- **Heuristic unit-RHS proportionality** (`main.tex:141, 150-159`):
for a satisfiable proper `k`-CNF formula with linearly independent first-order columns,
the approximation computed from the precomputed RHS `[1, 0, …, 0]ᵀ` equals `N_sat⁻¹ • ω̃`
and coincides with the orthogonal projection of the uniform oracle distribution `oraclePMF`. -/
theorem firstOrder_unitRHSApprox_eq_smul {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (hsat : φ.Satisfiable)
    (hli : LinearIndependent ℝ (firstOrderCols k φ)) :
    unitRHSApprox (firstOrderCols k φ) 0 =
        (((solutionSet φ).card : ℝ)⁻¹) • matrixApprox (firstOrderCols k φ) (oracleFn k φ) ∧
      unitRHSApprox (firstOrderCols k φ) 0 = colProj (firstOrderCols k φ) (oraclePMF k φ) := by
  have hpmf : unitRHSApprox (firstOrderCols k φ) 0 =
      matrixApprox (firstOrderCols k φ) (oraclePMF k φ) := by
    unfold unitRHSApprox unitRHSWeights matrixApprox
    rw [firstOrderMatrix_transpose_mulVec_oraclePMF hφ hsat]
  have hproj : unitRHSApprox (firstOrderCols k φ) 0 =
      colProj (firstOrderCols k φ) (oraclePMF k φ) := by
    rw [hpmf, matrixApprox_eq_colProj hli]
  have hsmul : oraclePMF k φ = (((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ := by
    funext s
    rw [oraclePMF_apply, sum_oracleFn_eq_card_solutionSet hφ, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  refine ⟨?_, hproj⟩
  rw [hproj, hsmul, colProj_smul, matrixApprox_eq_colProj hli]

/-- **Second-order unit-RHS proportionality** (`main.tex:141, 162, 186-187`):
for a satisfiable proper `k`-CNF formula and pair set `pairs` with linearly independent
`pairOrderCols k φ pairs`, the unit-RHS normal-equation approximation equals
`N_sat⁻¹ • ω̃` and coincides with `colProj (pairOrderCols k φ pairs) (oraclePMF k φ)`. -/
theorem pairOrder_unitRHSApprox_eq_smul {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (hsat : φ.Satisfiable)
    (pairs : Finset (Fin φ.length × Fin φ.length))
    (hli : LinearIndependent ℝ (pairOrderCols k φ pairs)) :
    unitRHSApprox (pairOrderCols k φ pairs) (Sum.inl 0) =
        (((solutionSet φ).card : ℝ)⁻¹) •
          matrixApprox (pairOrderCols k φ pairs) (oracleFn k φ) ∧
      unitRHSApprox (pairOrderCols k φ pairs) (Sum.inl 0) =
        colProj (pairOrderCols k φ pairs) (oraclePMF k φ) := by
  have hpmf : unitRHSApprox (pairOrderCols k φ pairs) (Sum.inl 0) =
      matrixApprox (pairOrderCols k φ pairs) (oraclePMF k φ) := by
    unfold unitRHSApprox unitRHSWeights matrixApprox
    rw [pairOrderMatrix_transpose_mulVec_oraclePMF hφ hsat pairs]
  have hproj : unitRHSApprox (pairOrderCols k φ pairs) (Sum.inl 0) =
      colProj (pairOrderCols k φ pairs) (oraclePMF k φ) := by
    rw [hpmf, matrixApprox_eq_colProj hli]
  have hsmul : oraclePMF k φ = (((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ := by
    funext s
    rw [oraclePMF_apply, sum_oracleFn_eq_card_solutionSet hφ, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  refine ⟨?_, hproj⟩
  rw [hproj, hsmul, colProj_smul, matrixApprox_eq_colProj hli]

/-- **Rank-independent basis equivalence** (`main.tex:137, 150, 186`):
whenever duplicate or conflicting pairs in `pairOrderCols k φ pairs` make `Aᵀ A` singular,
`colProj (pairOrderCols k φ pairs) (oraclePMF k φ)` still agrees identically with
`unitRHSApprox cols' j₀` for any linearly independent basis `cols'` spanning the same column
subspace whose `j₀`-th column is `1` and whose remaining columns are orthogonal to `oracleFn`. -/
theorem unitRHSApprox_eq_colProj_of_basis {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (hsat : φ.Satisfiable)
    (pairs : Finset (Fin φ.length × Fin φ.length))
    {J' : Type*} [Fintype J'] [DecidableEq J']
    (cols' : J' → (ι → Bool) → ℝ) (j₀ : J')
    (hli : LinearIndependent ℝ cols')
    (hspan : colSubspace cols' = colSubspace (pairOrderCols k φ pairs))
    (hj₀ : cols' j₀ = fun _ ↦ 1)
    (horth : ∀ j ≠ j₀, ∑ s : ι → Bool, cols' j s * oracleFn k φ s = 0) :
    unitRHSApprox cols' j₀ = colProj (pairOrderCols k φ pairs) (oraclePMF k φ) := by
  have hpmf : oraclePMF k φ = (((solutionSet φ).card : ℝ)⁻¹) • oracleFn k φ := by
    funext s
    rw [oraclePMF_apply, sum_oracleFn_eq_card_solutionSet hφ, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  have hrhs : (colMatrix cols')ᵀ *ᵥ oraclePMF k φ = Pi.single j₀ 1 := by
    ext j
    rw [colMatrix_transpose_mulVec_apply]
    by_cases hj : j = j₀
    · subst hj
      simp only [hj₀, one_mul, Pi.single_eq_same]
      exact sum_oraclePMF_eq_one hφ hsat
    · simp only [Pi.single_eq_of_ne hj, hpmf, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ s : ι → Bool, cols' j s * (((solutionSet φ).card : ℝ)⁻¹ * oracleFn k φ s)
          = ((solutionSet φ).card : ℝ)⁻¹ * ∑ s : ι → Bool, cols' j s * oracleFn k φ s := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = 0 := by rw [horth j hj, mul_zero]
  have hunit : unitRHSApprox cols' j₀ = colProj cols' (oraclePMF k φ) := by
    have hma : unitRHSApprox cols' j₀ = matrixApprox cols' (oraclePMF k φ) := by
      unfold unitRHSApprox unitRHSWeights matrixApprox
      rw [hrhs]
    rw [hma, matrixApprox_eq_colProj hli]
  rw [hunit]
  funext s
  simp only [colProj, hspan]

/-- Adding second-order pairs monotonically enlarges the approximation column subspace
(`main.tex:186-188`). -/
theorem colSubspace_pairOrderCols_mono (k : ℕ) (φ : CNF ι)
    {pairs₁ pairs₂ : Finset (Fin φ.length × Fin φ.length)} (hsub : pairs₁ ⊆ pairs₂) :
    colSubspace (pairOrderCols k φ pairs₁) ≤ colSubspace (pairOrderCols k φ pairs₂) := by
  unfold colSubspace
  refine Submodule.span_mono ?_
  rintro _ ⟨idx, rfl⟩
  rcases idx with j | ⟨p, hp⟩
  · exact ⟨Sum.inl j, by simp⟩
  · exact ⟨Sum.inr ⟨p, hsub hp⟩, by simp⟩

/-- **Inclusion-exclusion expansion of the oracle function**:
`ω(s) = ∑_{I ⊆ [M]} (-1)^|I| ∏_{m ∈ I} k_m(s)`. -/
theorem oracleFn_eq_alternating_sum_clauseProd (k : ℕ) (φ : CNF ι) (s : ι → Bool) :
    oracleFn k φ s =
      ∑ I : Finset (Fin φ.length), (-1 : ℝ) ^ I.card * clauseProd k φ I s := by
  rw [oracleFn_apply]
  have hrew :
      ∏ m : Fin φ.length, (1 - clauseIndicator k (φ.get m) s) =
        ∏ m : Fin φ.length, (1 + (-clauseIndicator k (φ.get m) s)) :=
    Finset.prod_congr rfl fun m _ ↦ by ring
  rw [hrew, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [clauseProd_apply, Finset.prod_neg]

/-- The oracle function `ω` lies in the full-order span of all clause products `∏_{m ∈ I} k_m`. -/
theorem oracleFn_mem_fullOrderSubspace (k : ℕ) (φ : CNF ι) :
    WithLp.toLp 2 (oracleFn k φ) ∈ colSubspace (clauseProd k φ) := by
  have hsum : WithLp.toLp 2 (oracleFn k φ) =
      ∑ I : Finset (Fin φ.length), (-1 : ℝ) ^ I.card • WithLp.toLp 2 (clauseProd k φ I) := by
    ext s
    change oracleFn k φ s =
      WithLp.ofLp (∑ I : Finset (Fin φ.length),
        (-1 : ℝ) ^ I.card • WithLp.toLp 2 (clauseProd k φ I)) s
    rw [oracleFn_eq_alternating_sum_clauseProd, WithLp.ofLp_sum]
    simp [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  exact Submodule.sum_mem _ fun I _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

/-- **Exact convergence at full order `M`** (`main.tex:164`): projecting `ω` onto the full-order
clause-product space recovers `ω` with zero `ℓ₂` error. -/
theorem fullOrder_colProj_eq_oracleFn (k : ℕ) (φ : CNF ι) :
    colProj (clauseProd k φ) (oracleFn k φ) = oracleFn k φ := by
  have hmem := oracleFn_mem_fullOrderSubspace k φ
  have hproj : (colSubspace (clauseProd k φ)).starProjection (WithLp.toLp 2 (oracleFn k φ)) =
      WithLp.toLp 2 (oracleFn k φ) :=
    (Submodule.starProjection_eq_self_iff (K := colSubspace (clauseProd k φ))).mpr hmem
  funext s
  exact congrArg (fun v : EuclideanSpace ℝ (ι → Bool) ↦ WithLp.ofLp v s) hproj

/-- **Unconditional non-degenerate 3-SAT joint-hypothesis witness**:
a 4-variable, 2-clause proper 3-CNF formula `(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₀ ∨ x₁ ∨ x₃)` that is
satisfiable and has linearly independent first-order columns, positive-definite invertible Gram
matrix `Aᵀ A`, and nonzero orthogonal projection. -/
theorem nonvacuity_threeSAT_firstOrder :
    let φ : CNF (Fin 4) :=
      [[(0, true), (1, true), (2, true)], [(0, false), (1, true), (3, true)]]
    IsProperKCNF 3 φ ∧ φ.Satisfiable ∧
      LinearIndependent ℝ (firstOrderCols 3 φ) ∧
      ((colMatrix (firstOrderCols 3 φ))ᵀ * colMatrix (firstOrderCols 3 φ)).PosDef ∧
      IsUnit ((colMatrix (firstOrderCols 3 φ))ᵀ * colMatrix (firstOrderCols 3 φ)).det := by
  intro φ
  let c₀ : Clause (Fin 4) := [(0, true), (1, true), (2, true)]
  let c₁ : Clause (Fin 4) := [(0, false), (1, true), (3, true)]
  have hc0 : IsProperKClause 3 c₀ :=
    isProperKClause_iff.mpr ⟨isSimpleClause_iff.mpr (by decide), rfl⟩
  have hc1 : IsProperKClause 3 c₁ :=
    isProperKClause_iff.mpr ⟨isSimpleClause_iff.mpr (by decide), rfl⟩
  have hφ : IsProperKCNF 3 φ := by
    rw [isProperKCNF_iff]
    intro c hc
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hc0
    · exact hc1
  have hsat : φ.Satisfiable := ⟨fun _ ↦ true, by decide⟩
  have hli : LinearIndependent ℝ (firstOrderCols 3 φ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have heval : ∀ s : Fin 4 → Bool,
        g 0 + g 1 * clauseIndicator 3 c₀ s + g 2 * clauseIndicator 3 c₁ s = 0 := by
      intro s
      have hs := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      change ∑ x : Fin 3, g x * firstOrderCols 3 φ x s = 0 at hs
      rw [Fin.sum_univ_three] at hs
      have h0 : firstOrderCols 3 φ 0 s = 1 := firstOrderCols_zero 3 φ s
      have h1 : firstOrderCols 3 φ 1 s = clauseIndicator 3 c₀ s :=
        firstOrderCols_succ 3 φ ⟨0, by decide⟩ s
      have h2 : firstOrderCols 3 φ 2 s = clauseIndicator 3 c₁ s :=
        firstOrderCols_succ 3 φ ⟨1, by decide⟩ s
      rw [h0, h1, h2, mul_one] at hs
      exact hs
    let sSat : Fin 4 → Bool := fun _ ↦ false
    let sV0 : Fin 4 → Bool := ![true, true, true, false]
    let sV1 : Fin 4 → Bool := ![false, true, false, true]
    have hSat0 : clauseIndicator 3 c₀ sSat = 0 :=
      (clauseIndicator_eq_zero_iff hc0 sSat).mpr
        (by simp [c₀, sSat, Clause.eval, Literal.eval, truthOfSpin_apply])
    have hSat1 : clauseIndicator 3 c₁ sSat = 0 :=
      (clauseIndicator_eq_zero_iff hc1 sSat).mpr
        (by simp [c₁, sSat, Clause.eval, Literal.eval, truthOfSpin_apply])
    have hV00 : clauseIndicator 3 c₀ sV0 = 1 :=
      (clauseIndicator_eq_one_iff hc0 sV0).mpr
        (by simp [c₀, sV0, Clause.eval, Literal.eval, truthOfSpin_apply])
    have hV01 : clauseIndicator 3 c₁ sV0 = 0 :=
      (clauseIndicator_eq_zero_iff hc1 sV0).mpr
        (by simp [c₁, sV0, Clause.eval, Literal.eval, truthOfSpin_apply])
    have hV10 : clauseIndicator 3 c₀ sV1 = 0 :=
      (clauseIndicator_eq_zero_iff hc0 sV1).mpr
        (by simp [c₀, sV1, Clause.eval, Literal.eval, truthOfSpin_apply])
    have hV11 : clauseIndicator 3 c₁ sV1 = 1 :=
      (clauseIndicator_eq_one_iff hc1 sV1).mpr
        (by simp [c₁, sV1, Clause.eval, Literal.eval, truthOfSpin_apply])
    have hg0 : g 0 = 0 := by
      have h := heval sSat
      rw [hSat0, hSat1] at h
      linarith
    have hg1 : g 1 = 0 := by
      have h := heval sV0
      rw [hV00, hV01, hg0] at h
      linarith
    have hg2 : g 2 = 0 := by
      have h := heval sV1
      rw [hV10, hV11, hg0] at h
      linarith
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  exact ⟨hφ, hsat, hli, (posDef_transpose_mul_self_iff_linearIndependent _).mpr hli,
    isUnit_det_transpose_mul_self_of_linearIndependent hli⟩

end FormulaApproximation

end Papers.arxiv_2212_04016
