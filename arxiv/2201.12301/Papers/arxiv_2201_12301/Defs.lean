module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Definitions and Basic Existence for Matrix Chebyshev Approximation

Core definitions for best uniform (Chebyshev) approximation of vectors and matrices by columns of a
matrix and by low-rank matrices (`arXiv:2201.12301`, Sections 1, 3, and 4).

## Main declarations

* `Papers.arxiv_2201_12301.approxSubspace`, `Papers.arxiv_2201_12301.chebApproxError`,
  `Papers.arxiv_2201_12301.IsBestCoeff`, `Papers.arxiv_2201_12301.exists_isBestCoeff`.
* `Papers.arxiv_2201_12301.matrixApproxSubspace`, `Papers.arxiv_2201_12301.matrixApproxError`,
  `Papers.arxiv_2201_12301.lowRankChebError`,
  `Papers.arxiv_2201_12301.lowRankChebError_eq_sInf_mul`.
* `Papers.arxiv_2201_12301.IsChebyshevSystem`,
  `Papers.arxiv_2201_12301.isChebyshevSystem_iff_det_ne_zero`.
* `Papers.arxiv_2201_12301.subMatrix`, `Papers.arxiv_2201_12301.subVec`,
  `Papers.arxiv_2201_12301.subsetChebError`, `Papers.arxiv_2201_12301.kSubsetChebError`,
  `Papers.arxiv_2201_12301.IsCharacteristicSet`.
* `Papers.arxiv_2201_12301.sublevelAt`, `Papers.arxiv_2201_12301.sublevelSet`,
  `Papers.arxiv_2201_12301.extremalResidualSet`.

## Source correspondence

Formalizes the definitions in `main.tex` (`arXiv:2201.12301`):
- Eq. (1): `lowRankChebError`
- Eq. (3): `matrixApproxError`
- Eq. (4): `chebApproxError`, `IsBestCoeff`
- Definition 1: `IsChebyshevSystem`
- Section 3.2 Definition 2 & sublevel sets: `subsetChebError`, `IsCharacteristicSet`,
  `sublevelAt`, `sublevelSet`, `kSubsetChebError`
- Section 3.4 extremal set: `extremalResidualSet`

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2201_12301

section VectorApprox

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Column space `LinearMap.range V.mulVecLin` of `V : Matrix m n 𝕜` inside `m → 𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def approxSubspace [Fintype n] (V : Matrix m n 𝕜) : Submodule 𝕜 (m → 𝕜) :=
  LinearMap.range V.mulVecLin

/-- Definitional expansion of `approxSubspace`. -/
theorem approxSubspace_def [Fintype n] (V : Matrix m n 𝕜) :
    approxSubspace V = LinearMap.range V.mulVecLin := by rfl

@[simp, grind =]
theorem mem_approxSubspace_iff [Fintype n] {V : Matrix m n 𝕜} {y : m → 𝕜} :
    y ∈ approxSubspace V ↔ ∃ u : n → 𝕜, V *ᵥ u = y := Iff.rfl

/-- Best uniform ($\ell^\infty$) approximation error
`\mu = \inf_{u \in \mathbb{K}^r} \|a - V u\|_\infty`. -/
@[nolint defsWithUnderscore]
noncomputable def chebApproxError [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) : ℝ :=
  Metric.infDist a (approxSubspace V : Set (m → 𝕜))

/-- Definitional expansion of `chebApproxError`. -/
theorem chebApproxError_def [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    chebApproxError V a = Metric.infDist a (approxSubspace V : Set (m → 𝕜)) := by rfl

theorem chebApproxError_nonneg [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    0 ≤ chebApproxError V a :=
  Metric.infDist_nonneg

theorem chebApproxError_le_norm_sub [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜)
    (u : n → 𝕜) : chebApproxError V a ≤ ‖a - V *ᵥ u‖ := by
  rw [chebApproxError_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨u, rfl⟩

theorem chebApproxError_eq_sInf [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    chebApproxError V a = sInf {‖a - V *ᵥ u‖ | u : n → 𝕜} := by
  have hne : {‖a - V *ᵥ u‖ | u : n → 𝕜}.Nonempty := ⟨‖a - V *ᵥ 0‖, 0, rfl⟩
  have hbdd : BddBelow {‖a - V *ᵥ u‖ | u : n → 𝕜} := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm (le_csInf hne fun _ ⟨u, hu⟩ ↦ hu ▸ chebApproxError_le_norm_sub V a u) ?_
  rw [chebApproxError_def, Metric.le_infDist ⟨0, (approxSubspace V).zero_mem⟩]
  rintro y ⟨u, rfl⟩
  rw [dist_eq_norm]
  exact csInf_le hbdd ⟨u, rfl⟩

/-- `IsBestCoeff V a u` asserts that `u : n → 𝕜` minimizes `‖a - V *ᵥ u‖` in the $\ell^\infty$
norm over `n → 𝕜`. -/
@[nolint defsWithUnderscore]
def IsBestCoeff [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (u : n → 𝕜) : Prop :=
  V *ᵥ u ∈ NormedSpace.metricProjSet (approxSubspace V : Set (m → 𝕜)) a

/-- Definitional characterization of `IsBestCoeff`. -/
theorem isBestCoeff_def [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (u : n → 𝕜) :
    IsBestCoeff V a u ↔ V *ᵥ u ∈ NormedSpace.metricProjSet (approxSubspace V : Set (m → 𝕜)) a :=
  Iff.rfl

@[simp, grind =]
theorem isBestCoeff_iff [Fintype m] [Fintype n] {V : Matrix m n 𝕜} {a : m → 𝕜} {u : n → 𝕜} :
    IsBestCoeff V a u ↔ ∀ w : n → 𝕜, ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ w‖ := by
  rw [isBestCoeff_def,
    NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, (approxSubspace V).zero_mem⟩]
  exact ⟨fun ⟨_, h⟩ w ↦ h (V *ᵥ w) ⟨w, rfl⟩, fun h ↦ ⟨⟨u, rfl⟩, by rintro _ ⟨w, rfl⟩; exact h w⟩⟩

theorem IsBestCoeff.norm_sub_mulVec_eq [Fintype m] [Fintype n] {V : Matrix m n 𝕜} {a : m → 𝕜}
    {u : n → 𝕜} (hu : IsBestCoeff V a u) : ‖a - V *ᵥ u‖ = chebApproxError V a :=
  (NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp hu).2

theorem isBestCoeff_iff_norm_eq [Fintype m] [Fintype n] {V : Matrix m n 𝕜} {a : m → 𝕜}
    {u : n → 𝕜} : IsBestCoeff V a u ↔ ‖a - V *ᵥ u‖ = chebApproxError V a := by
  rw [isBestCoeff_def, NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist, chebApproxError_def]
  exact and_iff_right ⟨u, rfl⟩

theorem chebApproxError_eq_zero_iff [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    chebApproxError V a = 0 ↔ a ∈ approxSubspace V := by
  have hclosed : IsClosed (approxSubspace V : Set (m → 𝕜)) :=
    (approxSubspace V).isClosed_of_finiteDimensional
  rw [chebApproxError_def, ← hclosed.mem_iff_infDist_zero ⟨0, (approxSubspace V).zero_mem⟩]
  rfl

/-- Existence of a best uniform approximation coefficient vector (`arXiv:2201.12301`, Sec. 3.1). -/
theorem exists_isBestCoeff [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    ∃ u : n → 𝕜, IsBestCoeff V a u := by
  obtain ⟨y, ⟨u, rfl⟩, hy⟩ := (approxSubspace V).isProximinal_of_finiteDimensional a
  exact ⟨u, isBestCoeff_iff_norm_eq.mpr (by
    change ‖a - V.mulVecLin u‖ = chebApproxError V a
    rw [← dist_eq_norm, hy, chebApproxError_def])⟩

end VectorApprox

section MatrixApprox

open scoped Matrix.Norms.Elementwise

variable {𝕜 l m n : Type*} [RCLike 𝕜]

/-- Subspace of factorizations `{U * Vᵀ | U : Matrix m r 𝕜}` inside `Matrix m n 𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixApproxSubspace [Fintype l] (V : Matrix n l 𝕜) :
    Submodule 𝕜 (Matrix m n 𝕜) where
  carrier := {Y | ∃ U : Matrix m l 𝕜, Y = U * Vᵀ}
  add_mem' := by rintro _ _ ⟨U₁, rfl⟩ ⟨U₂, rfl⟩; exact ⟨U₁ + U₂, (Matrix.add_mul U₁ U₂ Vᵀ).symm⟩
  zero_mem' := ⟨0, (Matrix.zero_mul Vᵀ).symm⟩
  smul_mem' := by rintro c _ ⟨U, rfl⟩; exact ⟨c • U, (Matrix.smul_mul c U Vᵀ).symm⟩

@[simp, grind =]
theorem mem_matrixApproxSubspace_iff [Fintype l] {V : Matrix n l 𝕜} {Y : Matrix m n 𝕜} :
    Y ∈ matrixApproxSubspace (m := m) V ↔ ∃ U : Matrix m l 𝕜, Y = U * Vᵀ := Iff.rfl

/-- Best Chebyshev approximation error `\inf_{U \in \mathbb{K}^{m \times r}} \|A - U V^T\|_C`
for a fixed right factor `V`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixApproxError [Fintype l] [Fintype m] [Fintype n]
    (V : Matrix n l 𝕜) (A : Matrix m n 𝕜) : ℝ :=
  Metric.infDist A (matrixApproxSubspace (m := m) V : Set (Matrix m n 𝕜))

/-- Definitional expansion of `matrixApproxError`. -/
theorem matrixApproxError_def [Fintype l] [Fintype m] [Fintype n]
    (V : Matrix n l 𝕜) (A : Matrix m n 𝕜) :
    matrixApproxError V A =
      Metric.infDist A (matrixApproxSubspace (m := m) V : Set (Matrix m n 𝕜)) := by rfl

theorem matrixApproxError_nonneg [Fintype l] [Fintype m] [Fintype n]
    (V : Matrix n l 𝕜) (A : Matrix m n 𝕜) :
    0 ≤ matrixApproxError V A :=
  Metric.infDist_nonneg

theorem matrixApproxError_le_norm_sub [Fintype l] [Fintype m] [Fintype n]
    (V : Matrix n l 𝕜) (A : Matrix m n 𝕜) (U : Matrix m l 𝕜) :
    matrixApproxError V A ≤ ‖A - U * Vᵀ‖ := by
  rw [matrixApproxError_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨U, rfl⟩

/-- `exists_bestMatrixApprox`: existence of a best factor `U : Matrix m l 𝕜` minimizing
`‖A - U * Vᵀ‖` in the Chebyshev norm (`arXiv:2201.12301`, Sec. 3, 5.2). -/
theorem exists_bestMatrixApprox [Fintype l] [Fintype m] [Fintype n]
    (V : Matrix n l 𝕜) (A : Matrix m n 𝕜) :
    ∃ U : Matrix m l 𝕜, ‖A - U * Vᵀ‖ = matrixApproxError V A := by
  have hprox : NormedSpace.IsProximinal
      (matrixApproxSubspace (m := m) V : Set (Matrix m n 𝕜)) :=
    (matrixApproxSubspace (m := m) V).isProximinal_of_finiteDimensional
  obtain ⟨Y, ⟨U, rfl⟩, hY⟩ := hprox A
  exact ⟨U, by rw [← dist_eq_norm, hY, matrixApproxError_def]⟩

/-- Row-wise decomposition: minimizing `‖A - U * Vᵀ‖` over `U` reduces to minimizing
`‖A i - V *ᵥ U i‖` independently for each row `i` (`arXiv:2201.12301`, Sec. 3). -/
theorem matrixApproxError_eq_sup [Fintype l] [Fintype m] [Fintype n]
    (V : Matrix n l 𝕜) (A : Matrix m n 𝕜) :
    matrixApproxError V A =
      (((Finset.univ : Finset m).sup fun i ↦ Real.toNNReal (chebApproxError V (A i)) : NNReal) :
        ℝ) := by
  choose u hu using fun i ↦ exists_isBestCoeff V (A i)
  let U : Matrix m l 𝕜 := Matrix.of fun i j ↦ u i j
  have hrow (i : m) : (A - U * Vᵀ) i = A i - V *ᵥ u i := by
    ext j
    simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hsup_le (i : m) : chebApproxError V (A i) ≤ matrixApproxError V A := by
    obtain ⟨U₀, hU₀⟩ := exists_bestMatrixApprox V A
    have hi : ‖A i - V *ᵥ U₀ i‖ ≤ ‖A - U₀ * Vᵀ‖ := by
      have hsub : A i - V *ᵥ U₀ i = (A - U₀ * Vᵀ) i := by
        ext j
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hsub]
      exact norm_le_pi_norm (A - U₀ * Vᵀ) i
    exact (chebApproxError_le_norm_sub V (A i) (U₀ i)).trans (hi.trans_eq hU₀)
  refine le_antisymm ?_ ?_
  · refine (matrixApproxError_le_norm_sub V A U).trans ?_
    rw [Matrix.norm_le_iff (NNReal.coe_nonneg _)]
    intro i j
    have hnorm_i : ‖(A - U * Vᵀ) i j‖ ≤ ‖(A - U * Vᵀ) i‖ := norm_le_pi_norm ((A - U * Vᵀ) i) j
    have hnorm_i' : ‖(A - U * Vᵀ) i j‖ ≤ chebApproxError V (A i) := by
      simpa only [hrow i, (hu i).norm_sub_mulVec_eq] using hnorm_i
    refine hnorm_i'.trans ?_
    exact_mod_cast (Real.le_coe_toNNReal (chebApproxError V (A i))).trans
      (Finset.le_sup (f := fun k : m ↦ Real.toNNReal (chebApproxError V (A k))) (Finset.mem_univ i))
  · rw [← Real.coe_toNNReal (matrixApproxError V A) (matrixApproxError_nonneg V A)]
    exact_mod_cast Finset.sup_le fun i _ ↦
      Real.toNNReal_mono (hsup_le i)

/-- Best rank-`≤ r` approximation error in the Chebyshev (elementwise max) norm:
`\inf_{\mathrm{rank} Y \le r} \|A - Y\|_C`. -/
@[nolint defsWithUnderscore]
noncomputable def lowRankChebError [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (r : ℕ) : ℝ :=
  sInf {‖A - Y‖ | (Y : Matrix m n 𝕜) (_ : Y.rank ≤ r)}

/-- Definitional expansion of `lowRankChebError`. -/
theorem lowRankChebError_def [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (r : ℕ) :
    lowRankChebError A r = sInf {‖A - Y‖ | (Y : Matrix m n 𝕜) (_ : Y.rank ≤ r)} := by rfl

theorem lowRankChebError_nonneg [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (r : ℕ) :
    0 ≤ lowRankChebError A r := by
  rw [lowRankChebError_def]
  exact Real.sInf_nonneg (by rintro _ ⟨Y, _, rfl⟩; exact norm_nonneg _)

theorem lowRankChebError_le_norm_sub [Fintype m] [Fintype n] (A : Matrix m n 𝕜) {r : ℕ}
    {Y : Matrix m n 𝕜} (hY : Y.rank ≤ r) : lowRankChebError A r ≤ ‖A - Y‖ := by
  rw [lowRankChebError_def]
  exact csInf_le ⟨0, by rintro _ ⟨Z, _, rfl⟩; exact norm_nonneg _⟩ ⟨Y, hY, rfl⟩

/-- Equivalence between rank-`≤ r` Chebyshev error and factored `‖A - U * Vᵀ‖` infimum
(`arXiv:2201.12301`, Eq. (1) and Section 5). -/
theorem lowRankChebError_eq_sInf_mul [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (r : ℕ) :
    lowRankChebError A r =
      sInf {‖A - U * Vᵀ‖ | (U : Matrix m (Fin r) 𝕜) (V : Matrix n (Fin r) 𝕜)} := by
  have heq : {‖A - Y‖ | (Y : Matrix m n 𝕜) (_ : Y.rank ≤ r)} =
      {‖A - U * Vᵀ‖ | (U : Matrix m (Fin r) 𝕜) (V : Matrix n (Fin r) 𝕜)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨U, R, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul Y r).mp hY
      exact ⟨U, Rᵀ, by rw [Matrix.transpose_transpose]⟩
    · rintro ⟨U, V, rfl⟩
      exact ⟨U * Vᵀ, (Matrix.rank_le_iff_exists_eq_mul (U * Vᵀ) r).mpr ⟨U, Vᵀ, rfl⟩, rfl⟩
  rw [lowRankChebError_def, heq]

end MatrixApprox

section ChebyshevAndSubsets

variable {𝕜 m n : Type*}

/-- The columns of `V : Matrix m n 𝕜` form a **Chebyshev system of vectors** if every family of
`n` distinct rows of `V` is linearly independent over `𝕜` (`arXiv:2201.12301`, Definition 1). -/
@[nolint defsWithUnderscore]
def IsChebyshevSystem [RCLike 𝕜] (V : Matrix m n 𝕜) : Prop :=
  ∀ row : n ↪ m, LinearIndependent 𝕜 (V.submatrix row id).row

/-- Definitional characterization of `IsChebyshevSystem`. -/
theorem isChebyshevSystem_def [RCLike 𝕜] (V : Matrix m n 𝕜) :
    IsChebyshevSystem V ↔ ∀ row : n ↪ m, LinearIndependent 𝕜 (V.submatrix row id).row := Iff.rfl

@[simp, grind =]
theorem isChebyshevSystem_iff [RCLike 𝕜] {V : Matrix m n 𝕜} :
    IsChebyshevSystem V ↔ ∀ row : n ↪ m, LinearIndependent 𝕜 (V.submatrix row id).row := Iff.rfl

/-- Determinantal characterization of a Chebyshev system (`det ≠ 0` for every `n × n` row
submatrix). -/
theorem isChebyshevSystem_iff_det_ne_zero [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (V : Matrix m n 𝕜) :
    IsChebyshevSystem V ↔ ∀ row : n ↪ m, (V.submatrix row id).det ≠ 0 := by
  refine forall_congr' fun row ↦ ?_
  rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem IsChebyshevSystem.linearIndependent_col [RCLike 𝕜] [Finite m] [Fintype n]
    {V : Matrix m n 𝕜} (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Nat.card m) :
    LinearIndependent 𝕜 V.col := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have hle' : Fintype.card n ≤ Fintype.card m := by simpa only [Nat.card_eq_fintype_card] using hle
  obtain ⟨row⟩ := Function.Embedding.nonempty_of_card_le hle'
  have hdet : (V.submatrix row id).det ≠ 0 := (isChebyshevSystem_iff_det_ne_zero V).mp hV row
  have hsub_col : LinearIndependent 𝕜 (V.submatrix row id).col := by
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hdet
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  refine Fintype.linearIndependent_iff.mp hsub_col c ?_
  ext k
  have hrow := congrFun hc (row k)
  simpa [Matrix.submatrix_apply] using hrow

/-- Row submatrix `V(J')` indexed by subtype `J' : Finset m`. -/
@[nolint defsWithUnderscore]
def subMatrix (V : Matrix m n 𝕜) (J' : Finset m) : Matrix J' n 𝕜 :=
  V.submatrix Subtype.val id

/-- Definitional expansion of `subMatrix`. -/
theorem subMatrix_def (V : Matrix m n 𝕜) (J' : Finset m) :
    subMatrix V J' = V.submatrix Subtype.val id := by rfl

/-- Subvector `a(J')` indexed by subtype `J' : Finset m`. -/
@[nolint defsWithUnderscore]
def subVec (a : m → 𝕜) (J' : Finset m) : J' → 𝕜 :=
  a ∘ Subtype.val

/-- Definitional expansion of `subVec`. -/
theorem subVec_def (a : m → 𝕜) (J' : Finset m) :
    subVec a J' = a ∘ Subtype.val := by rfl

@[simp, grind =]
theorem subMatrix_apply (V : Matrix m n 𝕜) (J' : Finset m) (i : J') (j : n) :
    subMatrix V J' i j = V i.1 j := by rfl

@[simp, grind =]
theorem subVec_apply (a : m → 𝕜) (J' : Finset m) (i : J') :
    subVec a J' i = a i.1 := by rfl

@[simp, grind =]
theorem subMatrix_mulVec [Semiring 𝕜] [Fintype n] (V : Matrix m n 𝕜) (J' : Finset m) (u : n → 𝕜)
    (i : J') : (subMatrix V J' *ᵥ u) i = (V *ᵥ u) i.1 := by rfl

section Subsets

variable [RCLike 𝕜] [Fintype n]

/-- Restricted Chebyshev approximation error `\mu(J')` on row subset `J' : Finset m`. -/
@[nolint defsWithUnderscore]
noncomputable def subsetChebError (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) : ℝ :=
  chebApproxError (subMatrix V J') (subVec a J')

/-- Definitional expansion of `subsetChebError`. -/
theorem subsetChebError_def (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) :
    subsetChebError V a J' = chebApproxError (subMatrix V J') (subVec a J') := by rfl

theorem subsetChebError_nonneg (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) :
    0 ≤ subsetChebError V a J' :=
  chebApproxError_nonneg _ _

theorem subsetChebError_empty (V : Matrix m n 𝕜) (a : m → 𝕜) :
    subsetChebError V a ∅ = 0 := by
  rw [subsetChebError_def, chebApproxError_eq_sInf]
  have heq : ∀ u : n → 𝕜, ‖subVec a ∅ - subMatrix V ∅ *ᵥ u‖ = 0 := fun u ↦ by
    rw [norm_eq_zero]; ext ⟨i, hi⟩; exact absurd hi (Finset.notMem_empty i)
  simp [heq]

theorem subsetChebError_mono (V : Matrix m n 𝕜) (a : m → 𝕜) {J' J'' : Finset m}
    (hsub : J' ⊆ J'') : subsetChebError V a J' ≤ subsetChebError V a J'' := by
  obtain ⟨u'', hu''⟩ := exists_isBestCoeff (subMatrix V J'') (subVec a J'')
  have hle : ‖subVec a J' - subMatrix V J' *ᵥ u''‖ ≤ ‖subVec a J'' - subMatrix V J'' *ᵥ u''‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    rintro ⟨i, hi⟩
    exact norm_le_pi_norm (subVec a J'' - subMatrix V J'' *ᵥ u'') ⟨i, hsub hi⟩
  exact (chebApproxError_le_norm_sub (subMatrix V J') (subVec a J') u'').trans
    (hle.trans_eq hu''.norm_sub_mulVec_eq)

theorem subsetChebError_le_chebApproxError [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜)
    (J' : Finset m) : subsetChebError V a J' ≤ chebApproxError V a := by
  have heq : chebApproxError V a = subsetChebError V a Finset.univ := by
    rw [subsetChebError_def, chebApproxError_eq_sInf, chebApproxError_eq_sInf]
    congr 1; ext x; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun u ↦ ?_
    have hnorm : ‖subVec a Finset.univ - subMatrix V Finset.univ *ᵥ u‖ = ‖a - V *ᵥ u‖ := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; exact norm_le_pi_norm (a - V *ᵥ u) i.1
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; exact norm_le_pi_norm (subVec a Finset.univ - subMatrix V Finset.univ *ᵥ u)
          ⟨i, Finset.mem_univ i⟩
    rw [hnorm]
  rw [heq]
  exact subsetChebError_mono V a (Finset.subset_univ J')

/-- Maximum Chebyshev error `\mu_k(J)` over all subsets `J' : Finset m` of cardinality at most `k`
(coinciding with `card = k` whenever `k ≤ Fintype.card m`). -/
@[nolint defsWithUnderscore]
noncomputable def kSubsetChebError (V : Matrix m n 𝕜) (a : m → 𝕜) (k : ℕ) : ℝ :=
  sSup {subsetChebError V a J' | (J' : Finset m) (_ : J'.card ≤ k)}

/-- Definitional expansion of `kSubsetChebError`. -/
theorem kSubsetChebError_def (V : Matrix m n 𝕜) (a : m → 𝕜) (k : ℕ) :
    kSubsetChebError V a k =
      sSup {subsetChebError V a J' | (J' : Finset m) (_ : J'.card ≤ k)} := by rfl

theorem kSubsetChebError_le_chebApproxError [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜) (k : ℕ) :
    kSubsetChebError V a k ≤ chebApproxError V a := by
  rw [kSubsetChebError_def]
  exact csSup_le ⟨subsetChebError V a ∅, ∅, Nat.zero_le k, rfl⟩
    (by rintro _ ⟨J', _, rfl⟩; exact subsetChebError_le_chebApproxError V a J')

theorem kSubsetChebError_mono [Finite m] (V : Matrix m n 𝕜) (a : m → 𝕜) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : kSubsetChebError V a k₁ ≤ kSubsetChebError V a k₂ := by
  have : Fintype m := Fintype.ofFinite m
  rw [kSubsetChebError_def, kSubsetChebError_def]
  refine csSup_le_csSup ?_ ⟨subsetChebError V a ∅, ∅, Nat.zero_le k₁, rfl⟩ ?_
  · exact ⟨chebApproxError V a, by
      rintro _ ⟨J', _, rfl⟩; exact subsetChebError_le_chebApproxError V a J'⟩
  · rintro _ ⟨J', hJ', rfl⟩; exact ⟨J', hJ'.trans hk, rfl⟩

theorem kSubsetChebError_eq_sSup_card_eq [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜) {k : ℕ}
    (hk : k ≤ Fintype.card m) :
    kSubsetChebError V a k = sSup {subsetChebError V a J' | (J' : Finset m) (_ : J'.card = k)} := by
  obtain ⟨J₀, _, hJ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset m))
    (by simpa only [Finset.card_univ] using hk)
  refine le_antisymm ?_ ?_
  · rw [kSubsetChebError_def]
    refine csSup_le ⟨subsetChebError V a ∅, ∅, Nat.zero_le k, rfl⟩ ?_
    rintro _ ⟨J', hJ', rfl⟩
    obtain ⟨J'', hJ'J'', _, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ J')
      hJ' (by simpa only [Finset.card_univ] using hk)
    exact (subsetChebError_mono V a hJ'J'').trans (le_csSup
      ⟨chebApproxError V a, by rintro _ ⟨K, _, rfl⟩; exact subsetChebError_le_chebApproxError V a K⟩
      ⟨J'', hcard, rfl⟩)
  · refine csSup_le ⟨subsetChebError V a J₀, J₀, hJ₀, rfl⟩ ?_
    rintro _ ⟨J', hJ', rfl⟩
    rw [kSubsetChebError_def]
    exact le_csSup ⟨chebApproxError V a, by
      rintro _ ⟨K, _, rfl⟩; exact subsetChebError_le_chebApproxError V a K⟩
      ⟨J', hJ'.le, rfl⟩

theorem exists_subset_card_le_eq_kSubsetChebError [Finite m] (V : Matrix m n 𝕜) (a : m → 𝕜)
    (k : ℕ) :
    ∃ J' : Finset m, J'.card ≤ k ∧ subsetChebError V a J' = kSubsetChebError V a k := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let S : Finset (Finset m) := Finset.univ.filter fun J' ↦ J'.card ≤ k
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le k⟩⟩
  obtain ⟨J', hJ', hmax⟩ := S.exists_max_image (subsetChebError V a) hSne
  refine ⟨J', (Finset.mem_filter.mp hJ').2, le_antisymm ?_ ?_⟩
  · rw [kSubsetChebError_def]
    exact le_csSup ⟨chebApproxError V a, by
      rintro _ ⟨K, _, rfl⟩; exact subsetChebError_le_chebApproxError V a K⟩
      ⟨J', (Finset.mem_filter.mp hJ').2, rfl⟩
  · rw [kSubsetChebError_def]
    refine csSup_le ⟨subsetChebError V a ∅, ∅, Nat.zero_le k, rfl⟩ ?_
    rintro _ ⟨K, hK, rfl⟩
    exact hmax K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)

/-- A subset `J' : Finset m` is a **characteristic set** for `(V, a)` if `\mu(J') = \mu(J)` and
`\mu(J'') < \mu(J)` for every proper subset `J'' \subsetneq J'` (`arXiv:2201.12301`, Def. 2). -/
@[nolint defsWithUnderscore]
def IsCharacteristicSet [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) : Prop :=
  subsetChebError V a J' = chebApproxError V a ∧
    ∀ J'' : Finset m, J'' ⊂ J' → subsetChebError V a J'' < chebApproxError V a

theorem isCharacteristicSet_def [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) :
    IsCharacteristicSet V a J' ↔ subsetChebError V a J' = chebApproxError V a ∧
      ∀ J'' : Finset m, J'' ⊂ J' → subsetChebError V a J'' < chebApproxError V a := Iff.rfl

@[simp, grind =]
theorem isCharacteristicSet_iff [Fintype m] {V : Matrix m n 𝕜} {a : m → 𝕜} {J' : Finset m} :
    IsCharacteristicSet V a J' ↔ subsetChebError V a J' = chebApproxError V a ∧
      ∀ J'' : Finset m, J'' ⊂ J' → subsetChebError V a J'' < chebApproxError V a := Iff.rfl

/-- Sublevel set `K(j, \lambda) = \{u \in \mathbb{K}^r \mid |a_j - u^T v^j| \le \lambda\}`. -/
@[nolint defsWithUnderscore]
def sublevelAt (V : Matrix m n 𝕜) (a : m → 𝕜) (j : m) (lam : ℝ) : Set (n → 𝕜) :=
  {u | ‖a j - (V *ᵥ u) j‖ ≤ lam}

/-- Definitional expansion of `sublevelAt`. -/
theorem sublevelAt_def (V : Matrix m n 𝕜) (a : m → 𝕜) (j : m) (lam : ℝ) :
    sublevelAt V a j lam = {u | ‖a j - (V *ᵥ u) j‖ ≤ lam} := by rfl

@[simp, grind =]
theorem mem_sublevelAt_iff {V : Matrix m n 𝕜} {a : m → 𝕜} {j : m} {lam : ℝ} {u : n → 𝕜} :
    u ∈ sublevelAt V a j lam ↔ ‖a j - (V *ᵥ u) j‖ ≤ lam := Iff.rfl

/-- Joint sublevel set `K(J', \lambda) = \bigcap_{j \in J'} K(j, \lambda)`. -/
@[nolint defsWithUnderscore]
def sublevelSet (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) (lam : ℝ) : Set (n → 𝕜) :=
  ⋂ j ∈ J', sublevelAt V a j lam

/-- Definitional expansion of `sublevelSet`. -/
theorem sublevelSet_def (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) (lam : ℝ) :
    sublevelSet V a J' lam = ⋂ j ∈ J', sublevelAt V a j lam := by rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {V : Matrix m n 𝕜} {a : m → 𝕜} {J' : Finset m} {lam : ℝ} {u : n → 𝕜} :
    u ∈ sublevelSet V a J' lam ↔ ∀ j ∈ J', ‖a j - (V *ᵥ u) j‖ ≤ lam := by
  simp [sublevelSet]

theorem sublevelAt_mono_lam (V : Matrix m n 𝕜) (a : m → 𝕜) (j : m) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) : sublevelAt V a j lam₁ ⊆ sublevelAt V a j lam₂ :=
  fun _ hu ↦ le_trans hu h

theorem sublevelSet_mono_lam (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) : sublevelSet V a J' lam₁ ⊆ sublevelSet V a J' lam₂ :=
  fun _ hu ↦ mem_sublevelSet_iff.mpr fun j hj ↦ le_trans (mem_sublevelSet_iff.mp hu j hj) h

theorem sublevelSet_anti_subset (V : Matrix m n 𝕜) (a : m → 𝕜) {J' J'' : Finset m}
    (h : J' ⊆ J'') (lam : ℝ) : sublevelSet V a J'' lam ⊆ sublevelSet V a J' lam :=
  fun _ hu ↦ mem_sublevelSet_iff.mpr fun j hj ↦ mem_sublevelSet_iff.mp hu j (h hj)

/-- Set `E(Vu)` of positions at which `‖a - V *ᵥ u‖` attains its maximum (`arXiv:2201.12301`,
Sec. 3.4). -/
@[nolint defsWithUnderscore]
noncomputable def extremalResidualSet [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜)
    (u : n → 𝕜) : Finset m :=
  Finset.univ.filter fun j ↦ ‖a j - (V *ᵥ u) j‖ = ‖a - V *ᵥ u‖

/-- Definitional expansion of `extremalResidualSet`. -/
theorem extremalResidualSet_def [Fintype m] (V : Matrix m n 𝕜) (a : m → 𝕜) (u : n → 𝕜) :
    extremalResidualSet V a u =
      Finset.univ.filter fun j ↦ ‖a j - (V *ᵥ u) j‖ = ‖a - V *ᵥ u‖ := by rfl

@[simp, grind =]
theorem mem_extremalResidualSet_iff [Fintype m] {V : Matrix m n 𝕜} {a : m → 𝕜} {u : n → 𝕜}
    {j : m} : j ∈ extremalResidualSet V a u ↔ ‖a j - (V *ᵥ u) j‖ = ‖a - V *ᵥ u‖ := by
  simp [extremalResidualSet]

theorem extremalResidualSet_nonempty [Fintype m] [Nonempty m] (V : Matrix m n 𝕜) (a : m → 𝕜)
    (u : n → 𝕜) : (extremalResidualSet V a u).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i : m ↦ ‖a i - (V *ᵥ u) i‖)
    Finset.univ_nonempty
  refine ⟨j, mem_extremalResidualSet_iff.mpr (le_antisymm ?_ ?_)⟩
  · exact norm_le_pi_norm (a - V *ᵥ u) j
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i ↦ hj i (Finset.mem_univ i)

end Subsets

end ChebyshevAndSubsets

end Papers.arxiv_2201_12301
