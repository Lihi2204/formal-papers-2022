module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.SoftThresholding

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complementary-Sketching Regression Changepoint Model and Sketch Operators

This module defines the `ℓ_0`-sparsity and thresholding primitives, the piecewise-constant
high-dimensional linear regression changepoint model, complementary sketching operators, the
measurable canonical complementary sketch, sketched design and response arrays, and partial Gram
matrices from Sections 1–2 and Section 6 of Gao and Wang (`arXiv:2208.06326v1`).

## Main declarations

* `Papers.arxiv_2208_06326.l0Support`, `Papers.arxiv_2208_06326.l0Norm`,
  `Papers.arxiv_2208_06326.sparseUnitBall`, `Papers.arxiv_2208_06326.restrictVec`,
  `Papers.arxiv_2208_06326.hardThresholdVec`, `Papers.arxiv_2208_06326.softThresholdMatrix`:
  `ℓ_0` support, cardinality, `k`-sparse unit ball `B_0(k)`, coordinate restriction, and entrywise
  hard/soft thresholding.
* `Papers.arxiv_2208_06326.IsChangepointGrid`, `Papers.arxiv_2208_06326.segmentCoeff`,
  `Papers.arxiv_2208_06326.regressionResponse`,
  `Papers.arxiv_2208_06326.singleRegressionResponse`,
  `Papers.arxiv_2208_06326.singleChangeDiff`, `Papers.arxiv_2208_06326.singleChangeMean`,
  `Papers.arxiv_2208_06326.multiChangeDiff`: piecewise-constant regression model (`eqn:y-x-z`).
* `Papers.arxiv_2208_06326.IsComplementarySketch`,
  `Papers.arxiv_2208_06326.exists_isComplementarySketch`,
  `Papers.arxiv_2208_06326.IsComplementarySketch.mul_transpose_eq_one_sub`,
  `Papers.arxiv_2208_06326.signFlipDiag`, `Papers.arxiv_2208_06326.sketchedDesign`,
  `Papers.arxiv_2208_06326.sketchedResponse`, `Papers.arxiv_2208_06326.partialGram`,
  `Papers.arxiv_2208_06326.sketchedResponse_singleRegressionResponse`: complementary sketching
  construction, iterative update, nuisance elimination (`Eqn:Z-Wz`), and partial Gram matrices.

## Source correspondence

* `cpreg.tex`:
  * Lines 112–129: `IsChangepointGrid`, `segmentCoeff`,
    `regressionResponse`, `singleRegressionResponse`, `multiChangeDiff`.
  * Lines 205–216: `l0Support`, `l0Norm`, `sparseUnitBall`.
  * Lines 224–253: `IsComplementarySketch`, `sketchedDesign`,
    `sketchedResponse`, `sketchedResponse_singleRegressionResponse`, `hardThresholdVec`,
    `softThresholdMatrix`.
  * Lines 1288–1291: `partialGram`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Sparsity, Coordinate Restriction, and Thresholding -/

/-- Support `{j : Fin p | v j ≠ 0}` of a Euclidean vector `v ∈ ℝ^p`. -/
def l0Support {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : Finset (Fin p) :=
  Matrix.sparseSupport v.ofLp

theorem l0Support_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    l0Support v = Matrix.sparseSupport v.ofLp := by rfl

@[simp]
theorem mem_l0Support_iff {p : ℕ} {v : EuclideanSpace ℝ (Fin p)} {j : Fin p} :
    j ∈ l0Support v ↔ v j ≠ 0 := by
  exact Matrix.mem_sparseSupport_iff

@[simp]
theorem l0Support_zero (p : ℕ) : l0Support (0 : EuclideanSpace ℝ (Fin p)) = ∅ := by
  exact Matrix.sparseSupport_zero

@[simp]
theorem l0Support_neg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    l0Support (-v) = l0Support v := by
  exact Matrix.sparseSupport_neg v.ofLp

/-- Number of nonzero coordinates `‖v‖_0` of `v ∈ ℝ^p`. -/
def l0Norm {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : ℕ :=
  (l0Support v).card

theorem l0Norm_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    l0Norm v = (l0Support v).card := by rfl

@[simp]
theorem l0Norm_zero (p : ℕ) : l0Norm (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp [l0Norm]

@[simp]
theorem l0Norm_neg {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : l0Norm (-v) = l0Norm v := by
  simp [l0Norm]

theorem l0Norm_smul_le {p : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    l0Norm (c • v) ≤ l0Norm v := by
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [mem_l0Support_iff] at hj ⊢
  intro hvj
  exact hj (by simp [hvj])

theorem l0Norm_smul_of_ne_zero {p : ℕ} {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin p)) :
    l0Norm (c • v) = l0Norm v := by
  unfold l0Norm
  congr 1
  ext j
  simp [hc]

theorem l0Norm_le_iff_isSparseVec {p k : ℕ} {v : EuclideanSpace ℝ (Fin p)} :
    l0Norm v ≤ k ↔ Matrix.IsSparseVec k v.ofLp := by
  exact Matrix.isSparseVec_iff_card_sparseSupport_le.symm

/-- The `k`-sparse Euclidean unit ball `B_0(k) = {v ∈ ℝ^p : ‖v‖_2 ≤ 1, ‖v‖_0 ≤ k}`. -/
def sparseUnitBall (p k : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {v | ‖v‖ ≤ 1 ∧ l0Norm v ≤ k}

theorem sparseUnitBall_def (p k : ℕ) :
    sparseUnitBall p k = {v | ‖v‖ ≤ 1 ∧ l0Norm v ≤ k} := by rfl

@[simp]
theorem mem_sparseUnitBall_iff {p k : ℕ} {v : EuclideanSpace ℝ (Fin p)} :
    v ∈ sparseUnitBall p k ↔ ‖v‖ ≤ 1 ∧ l0Norm v ≤ k := by rfl

theorem zero_mem_sparseUnitBall (p k : ℕ) : (0 : EuclideanSpace ℝ (Fin p)) ∈ sparseUnitBall p k :=
  ⟨by simp, by simp⟩

theorem neg_mem_sparseUnitBall {p k : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    (hv : v ∈ sparseUnitBall p k) : -v ∈ sparseUnitBall p k :=
  ⟨by simpa using hv.1, by simpa using hv.2⟩

theorem sparseUnitBall_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sparseUnitBall p k₁ ⊆ sparseUnitBall p k₂ :=
  fun _ hv ↦ ⟨hv.1, hv.2.trans hk⟩

/-- Coordinate restriction `v_S ∈ ℝ^p` zeroing entries outside `S : Finset (Fin p)`. -/
def restrictVec {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (Matrix.vecRestrict S v.ofLp)

theorem restrictVec_def {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) :
    restrictVec S v = WithLp.toLp 2 (Matrix.vecRestrict S v.ofLp) := by rfl

@[simp]
theorem restrictVec_apply {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    restrictVec S v j = if j ∈ S then v j else 0 := by
  exact Matrix.vecRestrict_apply S v.ofLp j

theorem norm_sq_restrictVec {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) :
    ‖restrictVec S v‖ ^ 2 = ∑ j ∈ S, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [restrictVec_apply, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ S), (if x ∈ S then v x else 0) ^ 2 =
      ∑ j ∈ S, (v j) ^ 2 := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ S), (if x ∈ S then v x else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      simp [hj.2]
  linarith

theorem norm_restrictVec_le {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) :
    ‖restrictVec S v‖ ≤ ‖v‖ := by
  have hle : ‖restrictVec S v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_restrictVec, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (v j)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hle)

theorem restrictVec_add_compl {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) :
    restrictVec S v + restrictVec Sᶜ v = v := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

theorem l0Norm_restrictVec_le {p : ℕ} (S : Finset (Fin p)) (v : EuclideanSpace ℝ (Fin p)) :
    l0Norm (restrictVec S v) ≤ S.card :=
  l0Norm_le_iff_isSparseVec.mpr (Matrix.isSparseVec_vecRestrict S v.ofLp)

/-- Entrywise hard-thresholding `hard(v, λ)_j = v_j 1_{|v_j| ≥ λ}`. -/
def hardThresholdVec {p : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ if lam ≤ |v j| then v j else 0

theorem hardThresholdVec_def {p : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    hardThresholdVec lam v = WithLp.toLp 2 fun j ↦ if lam ≤ |v j| then v j else 0 := by rfl

@[simp]
theorem hardThresholdVec_apply {p : ℕ} (lam : ℝ) (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    hardThresholdVec lam v j = if lam ≤ |v j| then v j else 0 := by rfl

/-- Entrywise soft-thresholding `soft(Q, λ)` of a matrix `Q : Matrix (Fin p) ι ℝ`. -/
def softThresholdMatrix {p : ℕ} {ι : Type*} (lam : ℝ) (Q : Matrix (Fin p) ι ℝ) :
    Matrix (Fin p) ι ℝ :=
  Matrix.of fun j t ↦ Real.softThreshold lam (Q j t)

theorem softThresholdMatrix_def {p : ℕ} {ι : Type*} (lam : ℝ) (Q : Matrix (Fin p) ι ℝ) :
    softThresholdMatrix lam Q = Matrix.of fun j t ↦ Real.softThreshold lam (Q j t) := by rfl

@[simp]
theorem softThresholdMatrix_apply {p : ℕ} {ι : Type*} (lam : ℝ) (Q : Matrix (Fin p) ι ℝ)
    (j : Fin p) (t : ι) :
    softThresholdMatrix lam Q j t = Real.softThreshold lam (Q j t) := by rfl

/-! ### 2. Piecewise-Constant High-Dimensional Linear Regression Model -/

/-- Valid changepoint sequence `0 = z_0 < z_1 < ⋯ < z_ν < z_{ν+1} = n`. -/
def IsChangepointGrid {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) : Prop :=
  z 0 = 0 ∧ z (Fin.last (ν + 1)) = n ∧ StrictMono z

theorem isChangepointGrid_def {ν : ℕ} (n : ℕ) (z : Fin (ν + 2) → ℕ) :
    IsChangepointGrid n z = (z 0 = 0 ∧ z (Fin.last (ν + 1)) = n ∧ StrictMono z) := by rfl

theorem isChangepointGrid_iff {ν : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ} :
    IsChangepointGrid n z ↔ z 0 = 0 ∧ z (Fin.last (ν + 1)) = n ∧ StrictMono z := by rfl

/-- Active regression coefficient vector `β_t = β^{(r)}` at `0`-indexed row `i` (corresponding to
`1`-indexed time `t = i + 1 ∈ (z_{r-1}, z_r]`, i.e., `z_{r-1} ≤ i < z_r`). -/
def segmentCoeff {ν p : ℕ} (z : Fin (ν + 2) → ℕ)
    (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)) (i : ℕ) : EuclideanSpace ℝ (Fin p) :=
  if h : ∃ r : Fin (ν + 1), z r.castSucc ≤ i ∧ i < z r.succ then β h.choose else 0

theorem segmentCoeff_eq_of_mem {ν p : ℕ} {n : ℕ} {z : Fin (ν + 2) → ℕ}
    (hz : IsChangepointGrid n z) (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p))
    {i : ℕ} {r : Fin (ν + 1)} (hr : z r.castSucc ≤ i ∧ i < z r.succ) :
    segmentCoeff z β i = β r := by
  have hex : ∃ s : Fin (ν + 1), z s.castSucc ≤ i ∧ i < z s.succ := ⟨r, hr⟩
  simp only [segmentCoeff, hex, ↓reduceDIte]
  have hs := hex.choose_spec
  congr 1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : hex.choose.succ ≤ r.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact absurd (hs.2.trans_le (hz.2.2.monotone hle)) (not_lt.mpr hr.1)
  · have hle : r.succ ≤ hex.choose.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact absurd (hr.2.trans_le (hz.2.2.monotone hle)) (not_lt.mpr hs.1)

/-- Piecewise-constant linear regression response `Y_t = x_t^\top β_t + ε_t` (`eqn:y-x-z`). -/
def regressionResponse {n p ν : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (z : Fin (ν + 2) → ℕ)
    (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ⟪WithLp.toLp 2 (X i), segmentCoeff z β i.val⟫_ℝ + ε i

theorem regressionResponse_def {n p ν : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (z : Fin (ν + 2) → ℕ) (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    regressionResponse X z β ε =
      WithLp.toLp 2 fun i : Fin n ↦ ⟪WithLp.toLp 2 (X i), segmentCoeff z β i.val⟫_ℝ + ε i := by
  rfl

@[simp]
theorem regressionResponse_apply {n p ν : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (z : Fin (ν + 2) → ℕ) (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    regressionResponse X z β ε i = ⟪WithLp.toLp 2 (X i), segmentCoeff z β i.val⟫_ℝ + ε i := by rfl

/-- Three-point grid `![0, z, n]` for a single changepoint `z`. -/
def singleChangepointGrid (n z : ℕ) : Fin 3 → ℕ := ![0, z, n]

@[simp]
theorem isChangepointGrid_singleChangepointGrid_iff {n z : ℕ} :
    IsChangepointGrid n (singleChangepointGrid n z) ↔ 0 < z ∧ z < n := by
  constructor
  · rintro ⟨_, _, hmono⟩
    exact ⟨hmono (by decide : (0 : Fin 3) < 1), hmono (by decide : (1 : Fin 3) < 2)⟩
  · rintro ⟨hz0, hzn⟩
    refine ⟨rfl, rfl, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [singleChangepointGrid]
    omega

/-- Single-changepoint linear regression response `Y` with pre-change coefficient `β₁` on the first
`z` observations (`i < z`) and post-change coefficient `β₂` on the remaining `n - z` observations
(`z ≤ i < n`). -/
def singleRegressionResponse {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (z : ℕ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    ⟪WithLp.toLp 2 (X i), if i.val < z then β₁ else β₂⟫_ℝ + ε i

@[simp]
theorem singleRegressionResponse_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (z : ℕ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    singleRegressionResponse X z β₁ β₂ ε i =
      ⟪WithLp.toLp 2 (X i), if i.val < z then β₁ else β₂⟫_ℝ + ε i := by rfl

theorem singleRegressionResponse_eq_regressionResponse {n p z : ℕ} (hz0 : 0 < z) (hzn : z < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) :
    singleRegressionResponse X z β₁ β₂ ε =
      regressionResponse X (singleChangepointGrid n z) ![β₁, β₂] ε := by
  have hgrid : IsChangepointGrid n (singleChangepointGrid n z) :=
    isChangepointGrid_singleChangepointGrid_iff.mpr ⟨hz0, hzn⟩
  ext i
  simp only [singleRegressionResponse_apply, regressionResponse_apply]
  by_cases hi : i.val < z
  · have hseg := segmentCoeff_eq_of_mem hgrid ![β₁, β₂] (i := i.val) (r := 0)
      ⟨Nat.zero_le _, hi⟩
    simp [hi, hseg]
  · have hseg := segmentCoeff_eq_of_mem hgrid ![β₁, β₂] (i := i.val) (r := 1)
      ⟨Nat.not_lt.mp hi, i.isLt⟩
    simp [hi, hseg]

/-- Half-difference vector `θ = (β^{(1)} - β^{(2)}) / 2` in Section 2.1 (`cpreg.tex:229`). -/
def singleChangeDiff {p : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (1 / 2 : ℝ) • (β₁ - β₂)

theorem singleChangeDiff_def {p : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin p)) :
    singleChangeDiff β₁ β₂ = (1 / 2 : ℝ) • (β₁ - β₂) := by rfl

/-- Half-sum nuisance vector `ζ = (β^{(1)} + β^{(2)}) / 2` in Section 2.1 (`cpreg.tex:229`). -/
def singleChangeMean {p : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (1 / 2 : ℝ) • (β₁ + β₂)

theorem singleChangeMean_def {p : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin p)) :
    singleChangeMean β₁ β₂ = (1 / 2 : ℝ) • (β₁ + β₂) := by rfl

/-- Half-difference vector `θ^{(r)} = (β^{(r+1)} - β^{(r)}) / 2` in the multiple-changepoint model
(`cpreg.tex:129`). -/
def multiChangeDiff {ν p : ℕ} (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)) (r : Fin ν) :
    EuclideanSpace ℝ (Fin p) :=
  (1 / 2 : ℝ) • (β r.succ - β r.castSucc)

theorem multiChangeDiff_def {ν p : ℕ} (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)) (r : Fin ν) :
    multiChangeDiff β r = (1 / 2 : ℝ) • (β r.succ - β r.castSucc) := by rfl

/-! ### 3. Complementary Sketching, Sketched Design, and Partial Gram Matrices -/

/-- A matrix `A ∈ ℝ^{n × m}` is a complementary sketch for `X ∈ ℝ^{n × p}` when `A` has
orthonormal columns (`A^\top A = I_m`) orthogonal to the column space of `X` (`A^\top X = 0`). -/
def IsComplementarySketch {n p m : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  A.IsOrthonormalCols ∧ Aᵀ * X = 0

theorem isComplementarySketch_def {n p m : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    IsComplementarySketch X A = (A.IsOrthonormalCols ∧ Aᵀ * X = 0) := by rfl

@[simp]
theorem isComplementarySketch_iff {n p m : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} :
    IsComplementarySketch X A ↔ A.IsOrthonormalCols ∧ Aᵀ * X = 0 := by rfl

/-- Every design matrix `X ∈ ℝ^{n × p}` admits a complementary sketch `A ∈ ℝ^{n × (n - p)}`
obtained from the trailing `n - p` left singular vectors of `Matrix.canonicalFullSVD X`. -/
theorem exists_isComplementarySketch {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    ∃ A : Matrix (Fin n) (Fin (n - p)) ℝ, IsComplementarySketch X A := by
  by_cases hpn : p ≤ n
  · let D := Matrix.canonicalFullSVD X
    have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
    obtain ⟨hU, _, _, _, hXeq⟩ := (Matrix.FullSVD.isFullSVD_iff D X).mp hD
    have hUU : D.Uᵀ * D.U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
    let emb : Fin (n - p) → Fin n := fun k ↦ ⟨p + k.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ by
      ext
      have hv := congrArg Fin.val h
      dsimp [emb] at hv
      omega
    let A : Matrix (Fin n) (Fin (n - p)) ℝ := D.U.submatrix id emb
    refine ⟨A, ?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]
      ext k₁ k₂
      have h := congr_fun (congr_fun hUU (emb k₁)) (emb k₂)
      simpa [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        hemb_inj.eq_iff] using h
    · have hAU : Aᵀ * D.U * D.sigmaMatrix = 0 := by
        ext k j
        have hk_row : ∀ i : Fin n, (Aᵀ * D.U) k i = if emb k = i then 1 else 0 := fun i ↦ by
          have h := congr_fun (congr_fun hUU (emb k)) i
          simpa [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
        simp only [Matrix.mul_apply, hk_row, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Matrix.FullSVD.sigmaMatrix_apply, Matrix.zero_apply]
        have hneq : (emb k).val ≠ j.val := by dsimp [emb]; omega
        simp [hneq]
      rw [hXeq, Matrix.FullSVD.eval_def]
      calc Aᵀ * (D.U * D.sigmaMatrix * D.Vᵀ)
          = (Aᵀ * D.U * D.sigmaMatrix) * D.Vᵀ := by simp [Matrix.mul_assoc]
        _ = 0 := by simp [hAU]
  · have hsub : n - p = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hpn)
    refine ⟨0, ?_, by simp⟩
    rw [Matrix.isOrthonormalCols_iff]
    ext k₁ k₂
    exact Fin.elim0 (Fin.cast hsub k₁)

/-- When `X^\top X` is positive definite and `A ∈ ℝ^{n × (n - p)}` is a complementary sketch for
`X`, the projection matrix `A A^\top` equals `I_n - X (X^\top X)⁻¹ X^\top`. -/
theorem IsComplementarySketch.mul_transpose_eq_one_sub {n p : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {A : Matrix (Fin n) (Fin (n - p)) ℝ}
    (hA : IsComplementarySketch X A) (hX : (Xᵀ * X).PosDef) :
    A * Aᵀ = 1 - X * (Xᵀ * X)⁻¹ * Xᵀ := by
  have hdet : IsUnit (Xᵀ * X).det := Ne.isUnit hX.det_pos.ne'
  have hS_inv : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_S : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hS_sym : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
    simpa [Matrix.IsHermitian] using hX.inv.isHermitian
  have hpn : p ≤ n := by
    have hinj : Function.Injective X.mulVecLin := fun u v huv ↦ by
      by_contra hne
      have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
      have hzero : X *ᵥ (u - v) = 0 := by
        rw [Matrix.mulVec_sub, sub_eq_zero]
        exact huv
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hsub_ne
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hzero,
        dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  let P : Matrix (Fin n) (Fin n) ℝ := X * (Xᵀ * X)⁻¹ * Xᵀ
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P - A * Aᵀ
  have hP_sym : Pᵀ = P := by
    simp [P, Matrix.mul_assoc, hS_sym]
  have hQ_sym : Qᵀ = Q := by
    simp [Q, hP_sym]
  have hPP : P * P = P := by
    calc P * P = X * (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * X)⁻¹ * Xᵀ := by simp [P, Matrix.mul_assoc]
      _ = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * (Xᵀ * X)⁻¹ * Xᵀ := by simp [Matrix.mul_assoc]
      _ = P := by simp [P, hinv_S]
  have hAA : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := by
    calc (A * Aᵀ) * (A * Aᵀ) = A * (Aᵀ * A) * Aᵀ := by simp [Matrix.mul_assoc]
      _ = A * Aᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hA.1, Matrix.mul_one]
  have hPA : P * (A * Aᵀ) = 0 := by
    have hXA : Xᵀ * A = 0 := by simpa using congrArg Matrix.transpose hA.2
    calc P * (A * Aᵀ) = X * (Xᵀ * X)⁻¹ * (Xᵀ * A) * Aᵀ := by simp [P, Matrix.mul_assoc]
      _ = 0 := by simp [hXA]
  have hAP : (A * Aᵀ) * P = 0 := by
    calc (A * Aᵀ) * P = A * (Aᵀ * X) * (Xᵀ * X)⁻¹ * Xᵀ := by simp [P, Matrix.mul_assoc]
      _ = 0 := by simp [hA.2]
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    noncomm_ring [hPP, hAA, hPA, hAP]
  have htrP : P.trace = (p : ℝ) := by
    calc P.trace = (X * ((Xᵀ * X)⁻¹ * Xᵀ)).trace := by simp [P, Matrix.mul_assoc]
      _ = (((Xᵀ * X)⁻¹ * Xᵀ) * X).trace := Matrix.trace_mul_comm _ _
      _ = ((Xᵀ * X)⁻¹ * (Xᵀ * X)).trace := by simp [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ).trace := by rw [hinv_S]
      _ = (p : ℝ) := by simp
  have htrA : (A * Aᵀ).trace = ((n - p : ℕ) : ℝ) := by
    rw [Matrix.trace_mul_comm A Aᵀ, Matrix.isOrthonormalCols_iff.mp hA.1]
    simp
  have htrQ : Q.trace = 0 := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htrP, htrA,
      Nat.cast_sub hpn]
    ring
  have hsum_sq : ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 = 0 := by
    have htrQQ : (Qᵀ * Q).trace = Q.trace := by rw [hQ_sym, hQQ]
    rw [htrQ] at htrQQ
    rw [← htrQQ, Matrix.trace]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hQ0 : Q = 0 := by
    ext i j
    have hi : ∑ k : Fin n, (Q i k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _).mp
        hsum_sq i (Finset.mem_univ i)
    have hij : (Q i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  ext i j
  have hij := congr_fun (congr_fun hQ0 i) j
  simp only [Q, P, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
  linarith

/-- Diagonal sign-flip matrix `J_t = diag(1, …, 1, -1, …, -1)` keeping the first `t` coordinates
positive and negating the remaining `n - t` coordinates. -/
def signFlipDiag (n t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val < t then 1 else -1

theorem signFlipDiag_def (n t : ℕ) :
    signFlipDiag n t = Matrix.diagonal fun i : Fin n ↦ if i.val < t then 1 else -1 := by rfl

@[simp]
theorem signFlipDiag_transpose (n t : ℕ) : (signFlipDiag n t)ᵀ = signFlipDiag n t :=
  Matrix.diagonal_transpose _

@[simp]
theorem signFlipDiag_mul_self (n t : ℕ) : signFlipDiag n t * signFlipDiag n t = 1 := by
  rw [signFlipDiag, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 1
  congr 1
  ext i
  by_cases h : i.val < t <;> simp [h]

/-- Sketched design matrix `W_t = A_{(0,t]}^\top X_{(0,t]} - A_{(t,n]}^\top X_{(t,n]}`
(`cpreg.tex:226`). -/
def sketchedDesign {n p m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (t : ℕ) : Matrix (Fin m) (Fin p) ℝ :=
  Aᵀ * signFlipDiag n t * X

theorem sketchedDesign_def {n p m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (t : ℕ) :
    sketchedDesign A X t = Aᵀ * signFlipDiag n t * X := by rfl

theorem sketchedDesign_eq_two_sum {n p m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hAX : Aᵀ * X = 0) (t : ℕ) :
    sketchedDesign A X t =
      (2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t),
        Matrix.vecMulVec (A i) (X i) := by
  ext k j
  have h0 : ∑ i : Fin n, A i k * X i j = 0 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hAX k) j
  have hentry : sketchedDesign A X t k j =
      ∑ i : Fin n, (if i.val < t then (1 : ℝ) else -1) * (A i k * X i j) := by
    rw [sketchedDesign, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, signFlipDiag, Matrix.diagonal_mul]
    ring
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < t)] at h0 ⊢
  have hpos : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t),
      (if x.val < t then (1 : ℝ) else -1) * (A x k * X x j) =
      ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), A x k * X x j :=
    Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  have hneg : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < t),
      (if x.val < t then (1 : ℝ) else -1) * (A x k * X x j) =
      -(∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < t), A x k * X x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
  rw [hpos, hneg]
  linarith

@[simp]
theorem sketchedDesign_zero_of_ortho {n p m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hAX : Aᵀ * X = 0) :
    sketchedDesign A X 0 = 0 := by
  rw [sketchedDesign_eq_two_sum hAX 0]
  simp

/-- Iterative computation `W_{t+1} = W_t + 2 a_t x_t^\top` of Line 6 in Algorithm 1
(`cpreg.tex:270, 287`). -/
theorem sketchedDesign_succ_of_ortho {n p m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} (hAX : Aᵀ * X = 0) (t : Fin n) :
    sketchedDesign A X (t.val + 1) =
      sketchedDesign A X t.val + (2 : ℝ) • Matrix.vecMulVec (A t) (X t) := by
  rw [sketchedDesign_eq_two_sum hAX (t.val + 1), sketchedDesign_eq_two_sum hAX t.val]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < t.val + 1) =
      insert t (Finset.univ.filter fun i : Fin n ↦ i.val < t.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : t ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < t.val) := by simp
  rw [hfilt, Finset.sum_insert hnotmem, smul_add, add_comm]

/-- Deterministic norm contraction `‖W_t v‖_2 ≤ ‖X v‖_2` whenever `A` has orthonormal columns. -/
theorem norm_sketchedDesign_toEuclideanLin_le {n p m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.IsOrthonormalCols) (X : Matrix (Fin n) (Fin p) ℝ) (t : ℕ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ‖(sketchedDesign A X t).toEuclideanLin v‖ ≤ ‖X.toEuclideanLin v‖ := by
  let y : EuclideanSpace ℝ (Fin n) := (signFlipDiag n t * X).toEuclideanLin v
  have hy_norm : ‖y‖ = ‖X.toEuclideanLin v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hyi : y i = (if i.val < t then (1 : ℝ) else -1) * (X *ᵥ v.ofLp) i := by
      change ((signFlipDiag n t * X) *ᵥ v.ofLp) i = _
      rw [← Matrix.mulVec_mulVec, signFlipDiag, Matrix.mulVec_diagonal]
    have hxi : (X.toEuclideanLin v) i = (X *ᵥ v.ofLp) i := rfl
    rw [hyi, hxi]
    by_cases hlt : i.val < t <;> simp [hlt]
  have hle : ‖Aᵀ.toEuclideanLin y‖ ≤ ‖y‖ := by
    rw [← Matrix.vecL2Norm_eq_norm_toLp, ← Matrix.vecL2Norm_eq_norm_toLp]
    exact hA.vecL2Norm_transpose_mulVec_le y.ofLp
  have heq : (sketchedDesign A X t).toEuclideanLin v = Aᵀ.toEuclideanLin y := by
    ext k
    change ((Aᵀ * signFlipDiag n t * X) *ᵥ v.ofLp) k = (Aᵀ *ᵥ ((signFlipDiag n t * X) *ᵥ v.ofLp)) k
    rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [heq, ← hy_norm]
  exact hle

/-- Sketched response vector `Z = A^\top Y ∈ ℝ^m` (`cpreg.tex:227`). -/
def sketchedResponse {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Aᵀ.toEuclideanLin Y

theorem sketchedResponse_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) :
    sketchedResponse A Y = Aᵀ.toEuclideanLin Y := by rfl

/-- **Nuisance parameter elimination (`\label{Eqn:Z-Wz}`, `cpreg.tex:231-238`)**: for any
complementary sketch `A` of `X`, the sketched single-changepoint response equals
`Z = W_z θ + A^\top ε`, eliminating the possibly dense mean parameter `ζ = (β₁ + β₂) / 2`. -/
theorem sketchedResponse_singleRegressionResponse {n p m : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : IsComplementarySketch X A) (z : ℕ)
    (β₁ β₂ : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n)) :
    sketchedResponse A (singleRegressionResponse X z β₁ β₂ ε) =
      (sketchedDesign A X z).toEuclideanLin (singleChangeDiff β₁ β₂) + Aᵀ.toEuclideanLin ε := by
  let θ := singleChangeDiff β₁ β₂
  let ζ := singleChangeMean β₁ β₂
  have hβ1 : β₁ = ζ + θ := by
    ext j; simp [θ, ζ, singleChangeDiff, singleChangeMean]; ring
  have hβ2 : β₂ = ζ - θ := by
    ext j; simp [θ, ζ, singleChangeDiff, singleChangeMean]; ring
  have hY : singleRegressionResponse X z β₁ β₂ ε =
      X.toEuclideanLin ζ + (signFlipDiag n z * X).toEuclideanLin θ + ε := by
    ext i
    simp only [singleRegressionResponse_apply, PiLp.add_apply]
    have hinner : ∀ b : EuclideanSpace ℝ (Fin p),
        ⟪WithLp.toLp 2 (X i), b⟫_ℝ = (X *ᵥ b.ofLp) i := fun b ↦ by
      simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hinner]
    change (X *ᵥ (if i.val < z then β₁ else β₂).ofLp) i + ε i =
      (X *ᵥ ζ.ofLp) i + ((signFlipDiag n z * X) *ᵥ θ.ofLp) i + ε i
    rw [← Matrix.mulVec_mulVec, signFlipDiag, Matrix.mulVec_diagonal]
    by_cases hi : i.val < z
    · simp [hi, hβ1, Matrix.mulVec_add]
    · simp [hi, hβ2, Matrix.mulVec_sub]; ring
  rw [sketchedResponse, hY, map_add, map_add]
  have hkill : Aᵀ.toEuclideanLin (X.toEuclideanLin ζ) = 0 := by
    ext k
    change (Aᵀ *ᵥ (X *ᵥ ζ.ofLp)) k = 0
    rw [Matrix.mulVec_mulVec, hA.2, Matrix.zero_mulVec, Pi.zero_apply]
  have hW : Aᵀ.toEuclideanLin ((signFlipDiag n z * X).toEuclideanLin θ) =
      (sketchedDesign A X z).toEuclideanLin θ := by
    ext k
    change (Aᵀ *ᵥ ((signFlipDiag n z * X) *ᵥ θ.ofLp)) k =
      ((Aᵀ * signFlipDiag n z * X) *ᵥ θ.ofLp) k
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hkill, zero_add, hW]

/-- Partial Gram matrix `S_{a,b} = ∑_{a < t ≤ b} x_t x_t^\top` (`cpreg.tex:1290`, indexed on
`0`-based rows `a ≤ i < b`). -/
def partialGram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < b), Matrix.vecMulVec (X i) (X i)

theorem partialGram_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) :
    partialGram X a b =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < b),
        Matrix.vecMulVec (X i) (X i) := by rfl

@[simp]
theorem partialGram_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) :
    (partialGram X a b)ᵀ = partialGram X a b := by
  ext j₁ j₂
  simp [partialGram, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

theorem partialGram_zero_full {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    partialGram X 0 n = Xᵀ * X := by
  ext j₁ j₂
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < n) = Finset.univ := by
    ext i
    simp
  rw [partialGram, hfilt]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]

theorem partialGram_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    partialGram X a b + partialGram X b c = partialGram X a c := by
  unfold partialGram
  rw [← Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega

end Papers.arxiv_2208_06326

end
