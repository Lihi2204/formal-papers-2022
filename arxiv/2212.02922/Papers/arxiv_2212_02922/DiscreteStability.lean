module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.SubordinateNorm
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Stability of Time-Varying Discrete Linear Systems and Singular Value Bounds

This module formalizes the discrete-time stability theory and singular-value matrix estimates from
Subsections 2.2 and 2.4 of Ufuk Sevim and Leyla Goren-Sumer, *Consensus of Double Integrator
Multiagent Systems under Nonuniform Sampling and Changing Topology* (`arXiv:2212.02922v1`).

## Main declarations

- **Discrete trajectories and global asymptotic stability**:
  `discreteTrajectory`, `IsGloballyAsymptoticallyStableDiscrete`,
  `isGloballyAsymptoticallyStableDiscrete_iff_tendsto_norm`,
  `isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm`,
  `isGloballyAsymptoticallyStableDiscrete_iff_exists_vectorNorm`.
- **Similarity-transformed vector norms and subordinate matrix norms**:
  `similarityVectorNorm`, `isVectorNorm_similarityVectorNorm`,
  `inducedVecOpNorm_similarity`, `isSubordinateMatrixNorm_similarity`,
  `tendsto_zero_iff_vectorNorm_tendsto_zero`.
- **Contraction stability criteria and pointwise-contraction counterexamples**:
  `thm_stability_norm_counterexample`,
  `isGloballyAsymptoticallyStableDiscrete_of_uniform_opNorm_le`,
  `cor_stability_sv_counterexample`,
  `isGloballyAsymptoticallyStableDiscrete_of_uniform_l2_opNorm_conj_le`,
  `isGloballyAsymptoticallyStableDiscrete_of_uniform_singularValues_conj_le`,
  `isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le`.
- **Gershgorin-type and block singular-value estimates**:
  `l2_opNorm_eq_singularValues_zero`, `l2_opNorm_le_max_rowL1_colL1`,
  `singularValues_zero_le_max_rowL1_colL1`, `blockEntry`,
  `lem_gershgorin_block_literal_index_counterexample`, `l2_opNorm_block_le`,
  `singularValues_zero_block_le`, `l2_opNorm_map_ofReal_le`,
  `l2_opNorm_fromBlocks_skew_eq`, `singularValues_set_fromBlocks_skew`.

## Source correspondence

- `preliminaries.tex` (`arXiv:2212.02922v1`), Subsection 2.2:
  - Open-loop discrete system and stability definition (lines 18–29): `discreteTrajectory`,
    `IsGloballyAsymptoticallyStableDiscrete`,
    `isGloballyAsymptoticallyStableDiscrete_iff_tendsto_norm`,
    `isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm`,
    `isGloballyAsymptoticallyStableDiscrete_iff_exists_vectorNorm`.
  - Theorem 2 (lines 31–40): `thm_stability_norm_counterexample` and repaired
    criterion `isGloballyAsymptoticallyStableDiscrete_of_uniform_opNorm_le`.
  - Lemma 1 (lines 42–60): `similarityVectorNorm`,
    `isVectorNorm_similarityVectorNorm`, `inducedVecOpNorm_similarity`,
    `isSubordinateMatrixNorm_similarity`.
  - Corollary 1 (lines 62–74): `cor_stability_sv_counterexample` and repaired
    criteria `isGloballyAsymptoticallyStableDiscrete_of_uniform_l2_opNorm_conj_le`,
    `isGloballyAsymptoticallyStableDiscrete_of_uniform_singularValues_conj_le`, and
    `isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le`.
- `preliminaries.tex` (`arXiv:2212.02922v1`), Subsection 2.4:
  - Corollary 3 (lines 160–166): `l2_opNorm_le_max_rowL1_colL1`,
    `singularValues_zero_le_max_rowL1_colL1`.
  - Lemma 3 (lines 184–201):
    `lem_gershgorin_block_literal_index_counterexample`, `l2_opNorm_block_le`,
    `singularValues_zero_block_le`.
  - Lemma 4 (lines 203–221): `l2_opNorm_fromBlocks_skew_eq`,
    `singularValues_set_fromBlocks_skew`.

## Formalization Notes

- In `preliminaries.tex` (`arXiv:2212.02922v1`), Theorem 2 (lines 31–40) and
  Corollary 1 (lines 62–74) state pointwise strict contraction `‖F_k‖ < 1` (and
  `\bar{\sigma}(T⁻¹ F_k T) < 1`) for every `k ∈ ℕ` without bounding the contraction factors away
  from `1`. For `n = 1` and `F_k = (1 - (k + 2)⁻²) I₁`, every `F_k` satisfies `‖F_k‖ < 1`, yet the
  trajectory from `x₀ = 1` equals `(k + 2) / (2 (k + 1))` and converges to `1 / 2 ≠ 0`
  (`thm_stability_norm_counterexample`, `cor_stability_sv_counterexample`). Strengthening the
  pointwise strict inequality to a uniform bound `ρ < 1`
  (`isGloballyAsymptoticallyStableDiscrete_of_uniform_opNorm_le`,
  `isGloballyAsymptoticallyStableDiscrete_of_uniform_l2_opNorm_conj_le`,
  `isGloballyAsymptoticallyStableDiscrete_of_uniform_singularValues_conj_le`) or a linear step
  bound `1 - c h_k` with divergent step sum `∑_{j < k} h_j → ∞`
  (`isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le`) restores global asymptotic
  stability.
- In `preliminaries.tex` (`arXiv:2212.02922v1`), Lemma 3 (lines 184–201)
  writes the upper summation limit of `r_i` and `c_i` as `n` (the block size) instead of `N` (the
  number of block rows and columns), whereas the proof sums over `j = 1, ..., N` before writing
  `n` in the final inequality (`preliminaries.tex`, lines 197 and 199). When `n = 1` and `N = 2`,
  placing `1` in block `(1, 1)` and `0` elsewhere yields `‖A‖ = 1` while the literal `j < n` bound
  evaluates to `0` (`lem_gershgorin_block_literal_index_counterexample`); summing over all `N`
  blocks gives the valid estimate (`l2_opNorm_block_le`).
-/

namespace Papers.arxiv_2212_02922

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

@[expose] public section

/-! ### Time-varying discrete trajectories and global asymptotic stability -/

section DiscreteTrajectory

/-- Trajectory `k ↦ x_k` of the time-varying discrete linear system `x_{k + 1} = F k *ᵥ x_k` on
`Fin n → ℝ` starting from initial state `x₀`. -/
def discreteTrajectory {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ :=
  fun k ↦ Nat.recOn k x₀ fun j x ↦ F j *ᵥ x

/-- Definitional expansion of `discreteTrajectory`. -/
theorem discreteTrajectory_def {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    discreteTrajectory F x₀ = fun k ↦ Nat.recOn k x₀ fun j x ↦ F j *ᵥ x := rfl

@[simp, grind =]
theorem discreteTrajectory_zero {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    discreteTrajectory F x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem discreteTrajectory_succ {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) : discreteTrajectory F x₀ (k + 1) = F k *ᵥ discreteTrajectory F x₀ k := rfl

/-- Similarity transformation of a discrete trajectory: if `T` is invertible (`IsUnit T.det`), then
`T⁻¹ *ᵥ x_k` is the trajectory of `k ↦ T⁻¹ * F k * T` starting from `T⁻¹ *ᵥ x₀`. -/
theorem mulVec_nonsing_inv_discreteTrajectory {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (x₀ : Fin n → ℝ) (k : ℕ) :
    T⁻¹ *ᵥ discreteTrajectory F x₀ k =
      discreteTrajectory (fun j ↦ T⁻¹ * F j * T) (T⁻¹ *ᵥ x₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [discreteTrajectory_succ, discreteTrajectory_succ, ← ih, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv T hT, Matrix.mul_one, ← mulVec_mulVec]

/-- Global asymptotic stability of the time-varying discrete linear system `x_{k + 1} = F k *ᵥ x_k`:
for every initial state `x₀ : Fin n → ℝ`, the trajectory converges to `0` as `k → ∞`. -/
def IsGloballyAsymptoticallyStableDiscrete {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x₀, Tendsto (discreteTrajectory F x₀) atTop (𝓝 0)

/-- Definitional expansion of `IsGloballyAsymptoticallyStableDiscrete`. -/
theorem isGloballyAsymptoticallyStableDiscrete_def {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsGloballyAsymptoticallyStableDiscrete F =
      ∀ x₀, Tendsto (discreteTrajectory F x₀) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem isGloballyAsymptoticallyStableDiscrete_iff {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsGloballyAsymptoticallyStableDiscrete F ↔
      ∀ x₀, Tendsto (discreteTrajectory F x₀) atTop (𝓝 0) := Iff.rfl

/-- Characterization of global asymptotic stability via convergence of `‖x_k‖` to `0`. -/
theorem isGloballyAsymptoticallyStableDiscrete_iff_tendsto_norm {n : ℕ}
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsGloballyAsymptoticallyStableDiscrete F ↔
      ∀ x₀, Tendsto (fun k ↦ ‖discreteTrajectory F x₀ k‖) atTop (𝓝 0) :=
  forall_congr' fun _ ↦ tendsto_zero_iff_norm_tendsto_zero

end DiscreteTrajectory

/-! ### Similarity-transformed vector norms and subordinate matrix norms -/

section VectorNorms

/-- Similarity-transformed vector norm `x ↦ v (T⁻¹ *ᵥ x)` associated to
`T : Matrix (Fin n) (Fin n) ℝ` and `v : (Fin n → ℝ) → ℝ`. -/
noncomputable def similarityVectorNorm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  v (T⁻¹ *ᵥ x)

/-- Definitional expansion of `similarityVectorNorm`. -/
theorem similarityVectorNorm_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin n → ℝ) → ℝ) :
    similarityVectorNorm T v = fun x ↦ v (T⁻¹ *ᵥ x) := rfl

@[simp, grind =]
theorem similarityVectorNorm_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    similarityVectorNorm T v x = v (T⁻¹ *ᵥ x) := rfl

/-- If `T` is invertible (`IsUnit T.det`) and `v` is a vector norm, then
`similarityVectorNorm T v` is a vector norm. -/
theorem isVectorNorm_similarityVectorNorm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T.det) {v : (Fin n → ℝ) → ℝ} (hv : Matrix.IsVectorNorm ℝ v) :
    Matrix.IsVectorNorm ℝ (similarityVectorNorm T v) := by
  rw [Matrix.isVectorNorm_iff]
  refine ⟨fun x ↦ hv.nonneg (T⁻¹ *ᵥ x), fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
    fun c x ↦ ?_, fun x y ↦ ?_⟩
  · have hTx : T⁻¹ *ᵥ x = 0 := hv.eq_zero_of_apply_eq_zero hx
    calc x = (T * T⁻¹) *ᵥ x := by rw [Matrix.mul_nonsing_inv T hT, one_mulVec]
      _ = T *ᵥ (T⁻¹ *ᵥ x) := (mulVec_mulVec x T T⁻¹).symm
      _ = 0 := by rw [hTx, mulVec_zero]
  · rw [hx, similarityVectorNorm_apply, mulVec_zero, hv.zero]
  · simp only [similarityVectorNorm_apply, mulVec_smul, hv.smul]
  · simp only [similarityVectorNorm_apply, mulVec_add]
    exact hv.add_le _ _

/-- Similarity transformation identity for induced matrix norms: if `IsUnit T.det`, the matrix
operator norm induced by `similarityVectorNorm T v` sends `A` to
`Matrix.inducedVecOpNorm v v (T⁻¹ * A * T)`. -/
theorem inducedVecOpNorm_similarity {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {v : (Fin n → ℝ) → ℝ} (hv : Matrix.IsVectorNorm ℝ v) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.inducedVecOpNorm (similarityVectorNorm T v) (similarityVectorNorm T v) A =
      Matrix.inducedVecOpNorm v v (T⁻¹ * A * T) := by
  have hTv : Matrix.IsVectorNorm ℝ (similarityVectorNorm T v) :=
    isVectorNorm_similarityVectorNorm hT hv
  refine le_antisymm ?_ ?_
  · refine (Matrix.inducedVecOpNorm_le_iff hTv hTv A
      (Matrix.inducedVecOpNorm_nonneg hv hv (T⁻¹ * A * T))).mpr fun x ↦ ?_
    have hconj : T⁻¹ *ᵥ (A *ᵥ x) = (T⁻¹ * A * T) *ᵥ (T⁻¹ *ᵥ x) := by
      symm
      rw [mulVec_mulVec, Matrix.mul_assoc (T⁻¹ * A) T T⁻¹, Matrix.mul_nonsing_inv T hT,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [similarityVectorNorm_apply, similarityVectorNorm_apply, hconj]
    exact Matrix.apply_le_inducedVecOpNorm_mul hv hv (T⁻¹ * A * T) (T⁻¹ *ᵥ x)
  · refine (Matrix.inducedVecOpNorm_le_iff hv hv (T⁻¹ * A * T)
      (Matrix.inducedVecOpNorm_nonneg hTv hTv A)).mpr fun y ↦ ?_
    have hy1 : T⁻¹ *ᵥ (A *ᵥ (T *ᵥ y)) = (T⁻¹ * A * T) *ᵥ y := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hy2 : T⁻¹ *ᵥ (T *ᵥ y) = y := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul T hT, one_mulVec]
    have hle := Matrix.apply_le_inducedVecOpNorm_mul hTv hTv A (T *ᵥ y)
    rwa [similarityVectorNorm_apply, similarityVectorNorm_apply, hy1, hy2] at hle

/-- If `N` is a subordinate matrix norm for `v` and `IsUnit T.det`, then `A ↦ N (T⁻¹ * A * T)` is
a subordinate matrix norm for `similarityVectorNorm T v`. -/
theorem isSubordinateMatrixNorm_similarity {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T.det) {v : (Fin n → ℝ) → ℝ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hN : Matrix.IsSubordinateMatrixNorm ℝ v N) :
    Matrix.IsSubordinateMatrixNorm ℝ (similarityVectorNorm T v) (fun A ↦ N (T⁻¹ * A * T)) := by
  have hv : Matrix.IsVectorNorm ℝ v := hN.isVectorNorm
  have hTv : Matrix.IsVectorNorm ℝ (similarityVectorNorm T v) :=
    isVectorNorm_similarityVectorNorm hT hv
  rw [Matrix.isSubordinateMatrixNorm_iff, Matrix.isInducedMatrixNorm_iff]
  refine ⟨hTv, hTv, fun A ↦ ?_⟩
  rw [hN.eq_inducedVecOpNorm (T⁻¹ * A * T), inducedVecOpNorm_similarity hT hv A]

/-- Equivalence of vector norms on `ℝ^n`: a sequence in `Fin n → ℝ` converges to `0` if and only
if its norm under any `Matrix.IsVectorNorm ℝ` converges to `0`. -/
theorem tendsto_zero_iff_vectorNorm_tendsto_zero {n : ℕ} {α : Type*} {l : Filter α}
    {u : α → Fin n → ℝ} {v : (Fin n → ℝ) → ℝ} (hv : Matrix.IsVectorNorm ℝ v) :
    Tendsto u l (𝓝 0) ↔ Tendsto (fun k ↦ v (u k)) l (𝓝 0) := by
  have hnorm : Matrix.IsVectorNorm ℝ (fun x : Fin n → ℝ ↦ ‖x‖) := Matrix.isVectorNorm_norm ℝ
  have h2 : Matrix.IsVectorNorm ℝ (fun x : Fin n → ℝ ↦ ‖WithLp.toLp 2 x‖) :=
    Matrix.isVectorNorm_lp ℝ 2
  obtain ⟨a₁, a₂, ha₁, _, ha⟩ := hv.norm_equiv h2
  obtain ⟨b₁, b₂, hb₁, _, hb⟩ := hnorm.norm_equiv h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro hu
    have hc : Tendsto (fun k ↦ (b₂ / a₁) * ‖u k‖) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun k ↦ hv.nonneg (u k)) (fun k ↦ ?_)
    have h1 := (ha (u k)).1
    have h2' := (hb (u k)).2
    calc v (u k) = a₁⁻¹ * (a₁ * v (u k)) := by field_simp [ha₁.ne']
      _ ≤ a₁⁻¹ * ‖WithLp.toLp 2 (u k)‖ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha₁.le)
      _ ≤ a₁⁻¹ * (b₂ * ‖u k‖) := mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr ha₁.le)
      _ = (b₂ / a₁) * ‖u k‖ := by ring
  · intro hv_lim
    have hc : Tendsto (fun k ↦ (a₂ / b₁) * v (u k)) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hv_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun k ↦ norm_nonneg (u k)) (fun k ↦ ?_)
    have h1 := (hb (u k)).1
    have h2' := (ha (u k)).2
    calc ‖u k‖ = b₁⁻¹ * (b₁ * ‖u k‖) := by field_simp [hb₁.ne']
      _ ≤ b₁⁻¹ * ‖WithLp.toLp 2 (u k)‖ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb₁.le)
      _ ≤ b₁⁻¹ * (a₂ * v (u k)) := mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr hb₁.le)
      _ = (a₂ / b₁) * v (u k) := by ring

/-- Global asymptotic stability holds if and only if `v (x_k) → 0` for any given vector norm
`v`. -/
theorem isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm {n : ℕ}
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) {v : (Fin n → ℝ) → ℝ} (hv : Matrix.IsVectorNorm ℝ v) :
    IsGloballyAsymptoticallyStableDiscrete F ↔
      ∀ x₀, Tendsto (fun k ↦ v (discreteTrajectory F x₀ k)) atTop (𝓝 0) :=
  forall_congr' fun _ ↦ tendsto_zero_iff_vectorNorm_tendsto_zero hv

/-- Global asymptotic stability holds if and only if there exists some vector norm `v` on `ℝ^n`
along which every trajectory converges to `0`. -/
theorem isGloballyAsymptoticallyStableDiscrete_iff_exists_vectorNorm {n : ℕ}
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsGloballyAsymptoticallyStableDiscrete F ↔
      ∃ v : (Fin n → ℝ) → ℝ, Matrix.IsVectorNorm ℝ v ∧
        ∀ x₀, Tendsto (fun k ↦ v (discreteTrajectory F x₀ k)) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨_, Matrix.isVectorNorm_lp ℝ 2,
    (isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm F
      (Matrix.isVectorNorm_lp ℝ 2)).mp h⟩,
   fun ⟨_, hv, h⟩ ↦ (isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm F hv).mpr h⟩

end VectorNorms

/-! ### Contraction stability theorems and pointwise-contraction counterexamples -/

section ContractionStability

/-- The Euclidean operator norm of a matrix over `[RCLike 𝕜]` equals its zeroth singular value
`(Matrix.toEuclideanLin A).singularValues 0`. -/
theorem l2_opNorm_eq_singularValues_zero {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq κ] [Fintype κ]
    [RCLike 𝕜] (A : Matrix ι κ 𝕜) :
    ‖A‖ = (Matrix.toEuclideanLin A).singularValues 0 := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- Counterexample showing that pointwise strict contraction `‖F k‖ < 1` for all `k ∈ ℕ` in an
induced matrix norm does not imply global asymptotic stability: for `n = 1` and
`F k = (1 - ((k + 2 : ℝ) ^ 2)⁻¹) • 1`, every `F k` has spectral and Euclidean induced norm strictly
below `1`, yet the trajectory from `x₀ = 1` satisfies
`discreteTrajectory F (fun _ ↦ 1) k 0 = (k + 2) / (2 * (k + 1))` and does not converge to `0`. -/
theorem thm_stability_norm_counterexample :
    let F : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ (1 - ((k + 2 : ℝ) ^ 2)⁻¹) • 1
    let v : (Fin 1 → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp 2 x‖
    let N : Matrix (Fin 1) (Fin 1) ℝ → ℝ := Matrix.inducedVecOpNorm v v
    Matrix.IsSubordinateMatrixNorm ℝ v N ∧
    (∀ k, ‖F k‖ < 1) ∧
    (∀ k, N (F k) < 1) ∧
    (∀ k, discreteTrajectory F (fun _ ↦ 1) k 0 = (k + 2 : ℝ) / (2 * (k + 1 : ℝ))) ∧
    ¬ IsGloballyAsymptoticallyStableDiscrete F := by
  intro F v N
  have hsub : Matrix.IsSubordinateMatrixNorm ℝ v N :=
    Matrix.isSubordinateMatrixNorm_inducedVecOpNorm (Matrix.isVectorNorm_lp ℝ 2)
  have hf_bounds : ∀ k : ℕ, 0 < 1 - ((k + 2 : ℝ) ^ 2)⁻¹ ∧ 1 - ((k + 2 : ℝ) ^ 2)⁻¹ < 1 := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq : (1 : ℝ) < (k + 2 : ℝ) ^ 2 := by nlinarith
    have hinv_pos : (0 : ℝ) < ((k + 2 : ℝ) ^ 2)⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : ((k + 2 : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
    exact ⟨by linarith, by linarith⟩
  have hnorm : ∀ k, ‖F k‖ < 1 := fun k ↦ by
    obtain ⟨hpos, _⟩ := hf_bounds k
    calc ‖F k‖ = ‖(1 - ((k + 2 : ℝ) ^ 2)⁻¹)‖ * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ :=
          norm_smul _ _
      _ ≤ (1 - ((k + 2 : ℝ) ^ 2)⁻¹) * 1 := by
          rw [Real.norm_of_nonneg hpos.le]
          exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hpos.le
      _ < 1 := by linarith
  have hind : ∀ k, N (F k) < 1 := fun k ↦ by
    change Matrix.inducedVecOpNorm v v (F k) < 1
    rw [Matrix.inducedVecOpNorm_l2_eq_l2_opNorm]
    exact hnorm k
  have htraj : ∀ k, discreteTrajectory F (fun _ ↦ 1) k 0 = (k + 2 : ℝ) / (2 * (k + 1 : ℝ)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [discreteTrajectory_succ]
      simp only [F, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, ih]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      push_cast
      ring
  refine ⟨hsub, hnorm, hind, htraj, fun hstab ↦ ?_⟩
  have h0 : Tendsto (fun k ↦ discreteTrajectory F (fun _ ↦ 1) k 0) atTop (𝓝 (0 : ℝ)) :=
    ((continuous_apply (0 : Fin 1)).tendsto 0).comp (hstab (fun _ ↦ 1))
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) ≤ discreteTrajectory F (fun _ ↦ 1) k 0 := fun k ↦ by
    rw [htraj k, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' h0 hge
  linarith

/-- Uniform subordinate-norm contraction criterion: if there exist a subordinate matrix norm `N`
for a vector norm `v` on `ℝ^n` and a uniform constant `ρ < 1` such that `N (F k) ≤ ρ` for every
`k ∈ ℕ`, then `F` is globally asymptotically stable. -/
theorem isGloballyAsymptoticallyStableDiscrete_of_uniform_opNorm_le {n : ℕ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {v : (Fin n → ℝ) → ℝ}
    {N : Matrix (Fin n) (Fin n) ℝ → ℝ} (hN : Matrix.IsSubordinateMatrixNorm ℝ v N)
    (hF : ∃ ρ < 1, ∀ k, N (F k) ≤ ρ) :
    IsGloballyAsymptoticallyStableDiscrete F := by
  obtain ⟨ρ, hρ, hFρ⟩ := hF
  let r : ℝ := max ρ 0
  have hr0 : 0 ≤ r := le_max_right ρ 0
  have hr1 : r < 1 := max_lt hρ zero_lt_one
  have hv : Matrix.IsVectorNorm ℝ v := hN.isVectorNorm
  rw [isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm F hv]
  intro x₀
  have hpow : ∀ k, v (discreteTrajectory F x₀ k) ≤ r ^ k * v x₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [discreteTrajectory_succ, pow_succ', mul_assoc]
      exact (hN.mulVec_le (F k) _).trans <|
        (mul_le_mul_of_nonneg_right ((hFρ k).trans (le_max_left ρ 0))
          (hv.nonneg _)).trans (mul_le_mul_of_nonneg_left ih hr0)
  have htend : Tendsto (fun k ↦ r ^ k * v x₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (v x₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun k ↦ hv.nonneg _) hpow

/-- Counterexample showing that pointwise strict singular-value contraction
`‖T⁻¹ * F k * T‖ < 1` for all `k ∈ ℕ` (with invertible `T = 1`) does not imply global asymptotic
stability without a uniform margin below `1`. -/
theorem cor_stability_sv_counterexample :
    let F : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ (1 - ((k + 2 : ℝ) ^ 2)⁻¹) • 1
    let T : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsUnit T.det ∧
    (∀ k, ‖T⁻¹ * F k * T‖ < 1) ∧
    (∀ k, (Matrix.toEuclideanLin (T⁻¹ * F k * T)).singularValues 0 < 1) ∧
    ¬ IsGloballyAsymptoticallyStableDiscrete F := by
  obtain ⟨_, hnorm, _, _, hnot⟩ := thm_stability_norm_counterexample
  refine ⟨by simp, fun k ↦ by simpa using hnorm k, fun k ↦ ?_, hnot⟩
  rw [← l2_opNorm_eq_singularValues_zero]
  simpa using hnorm k

/-- Uniform similarity-conjugated spectral-norm stability criterion: if `IsUnit T.det` and there
exists `ρ < 1` with `‖T⁻¹ * F k * T‖ ≤ ρ` for all `k ∈ ℕ`, then `F` is globally asymptotically
stable. -/
theorem isGloballyAsymptoticallyStableDiscrete_of_uniform_l2_opNorm_conj_le {n : ℕ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hF : ∃ ρ < 1, ∀ k, ‖T⁻¹ * F k * T‖ ≤ ρ) :
    IsGloballyAsymptoticallyStableDiscrete F := by
  obtain ⟨ρ, hρ, hFρ⟩ := hF
  let v₂ : (Fin n → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp 2 x‖
  have hv₂ : Matrix.IsVectorNorm ℝ v₂ := Matrix.isVectorNorm_lp ℝ 2
  have hsub : Matrix.IsSubordinateMatrixNorm ℝ (similarityVectorNorm T v₂)
      (fun A ↦ Matrix.inducedVecOpNorm v₂ v₂ (T⁻¹ * A * T)) :=
    isSubordinateMatrixNorm_similarity hT (Matrix.isSubordinateMatrixNorm_inducedVecOpNorm hv₂)
  refine isGloballyAsymptoticallyStableDiscrete_of_uniform_opNorm_le hsub ⟨ρ, hρ, fun k ↦ ?_⟩
  rw [Matrix.inducedVecOpNorm_l2_eq_l2_opNorm]
  exact hFρ k

/-- Uniform similarity-conjugated singular-value stability criterion (repaired Corollary 1): if
`IsUnit T.det` and there exists `ρ < 1` with
`(Matrix.toEuclideanLin (T⁻¹ * F k * T)).singularValues 0 ≤ ρ` for all `k ∈ ℕ`, then `F` is
globally asymptotically stable. -/
theorem isGloballyAsymptoticallyStableDiscrete_of_uniform_singularValues_conj_le {n : ℕ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (hF : ∃ ρ < 1, ∀ k, (Matrix.toEuclideanLin (T⁻¹ * F k * T)).singularValues 0 ≤ ρ) :
    IsGloballyAsymptoticallyStableDiscrete F := by
  obtain ⟨ρ, hρ, hFρ⟩ := hF
  refine isGloballyAsymptoticallyStableDiscrete_of_uniform_l2_opNorm_conj_le hT ⟨ρ, hρ, fun k ↦ ?_⟩
  rw [l2_opNorm_eq_singularValues_zero]
  exact hFρ k

/-- Nonuniform step-dependent similarity contraction criterion: if `IsUnit T.det`, `0 < c`,
`0 ≤ h k`, `‖T⁻¹ * F k * T‖ ≤ 1 - c * h k` for all `k ∈ ℕ`, and the cumulative step sum
`∑ j ∈ Finset.range k, h j` diverges to `+∞`, then `F` is globally asymptotically stable. -/
theorem isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le {n : ℕ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {c : ℝ} (hc : 0 < c) {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k)
    (hF : ∀ k, ‖T⁻¹ * F k * T‖ ≤ 1 - c * h k)
    (hsum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, h j) atTop atTop) :
    IsGloballyAsymptoticallyStableDiscrete F := by
  let v₂ : (Fin n → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp 2 x‖
  have hv₂ : Matrix.IsVectorNorm ℝ v₂ := Matrix.isVectorNorm_lp ℝ 2
  let ν : (Fin n → ℝ) → ℝ := similarityVectorNorm T v₂
  have hν : Matrix.IsVectorNorm ℝ ν := isVectorNorm_similarityVectorNorm hT hv₂
  have hsub : Matrix.IsSubordinateMatrixNorm ℝ ν
      (fun A ↦ Matrix.inducedVecOpNorm v₂ v₂ (T⁻¹ * A * T)) :=
    isSubordinateMatrixNorm_similarity hT (Matrix.isSubordinateMatrixNorm_inducedVecOpNorm hv₂)
  rw [isGloballyAsymptoticallyStableDiscrete_iff_tendsto_vectorNorm F hν]
  intro x₀
  let u : ℕ → ℝ := fun k ↦ ν (discreteTrajectory F x₀ k)
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ hν.nonneg _
  have hu_step : ∀ k, u (k + 1) + c * h k * u k ≤ u k := fun k ↦ by
    have hop : Matrix.inducedVecOpNorm v₂ v₂ (T⁻¹ * F k * T) ≤ 1 - c * h k := by
      rw [Matrix.inducedVecOpNorm_l2_eq_l2_opNorm]
      exact hF k
    have hmul : u (k + 1) ≤ (1 - c * h k) * u k :=
      (hsub.mulVec_le (F k) _).trans (mul_le_mul_of_nonneg_right hop (hu_nonneg k))
    linarith
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun k ↦ by
    have hnn : 0 ≤ c * h k * u k := mul_nonneg (mul_nonneg hc.le (hh k)) (hu_nonneg k)
    linarith [hu_step k]
  have htele : ∀ k, c * (∑ j ∈ Finset.range k, h j) * u k ≤ u 0 := fun k ↦ by
    have hsum_step : ∑ j ∈ Finset.range k, c * h j * u j ≤ u 0 - u k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hu_step k]
    have hmono : c * (∑ j ∈ Finset.range k, h j) * u k ≤
        ∑ j ∈ Finset.range k, c * h j * u j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hu_anti (Finset.mem_range.mp hj).le) (hh j)) hc.le
    linarith [hu_nonneg k]
  have hcsum : Tendsto (fun k ↦ c * ∑ j ∈ Finset.range k, h j) atTop atTop :=
    Tendsto.const_mul_atTop hc hsum
  have hinv : Tendsto (fun k ↦ u 0 * (c * ∑ j ∈ Finset.range k, h j)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcsum)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall hu_nonneg) ?_
  filter_upwards [hcsum.eventually_gt_atTop 0] with k hk
  rw [mul_comm (u 0), ← div_eq_inv_mul, le_div_iff₀' hk]
  exact htele k

end ContractionStability

/-! ### Gershgorin-type and block singular-value bounds -/

section SingularValueBounds

/-- Gershgorin-type maximum row/column `ℓ¹` bound on the Euclidean operator norm: for a nonempty
finite index type `ι` and `A : Matrix ι ι 𝕜`, `‖A‖ ≤ max_i max(rowL1Norm A i, colL1Norm A i)`. -/
theorem l2_opNorm_le_max_rowL1_colL1 {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [RCLike 𝕜] (A : Matrix ι ι 𝕜) :
    ‖A‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      max (Matrix.rowL1Norm A i) (Matrix.colL1Norm A i) := by
  let S := Finset.univ.sup' Finset.univ_nonempty fun i ↦
    max (Matrix.rowL1Norm A i) (Matrix.colL1Norm A i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS : 0 ≤ S := (Matrix.rowL1Norm_nonneg A i₀).trans <|
    (le_max_left _ _).trans (Finset.le_sup' (fun i ↦ max (Matrix.rowL1Norm A i)
      (Matrix.colL1Norm A i)) (Finset.mem_univ i₀))
  refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 A hS (fun i ↦ ?_) (fun j ↦ ?_)
  · exact (le_max_left _ _).trans (Finset.le_sup'
      (fun k ↦ max (Matrix.rowL1Norm A k) (Matrix.colL1Norm A k)) (Finset.mem_univ i))
  · exact (le_max_right _ _).trans (Finset.le_sup'
      (fun k ↦ max (Matrix.rowL1Norm A k) (Matrix.colL1Norm A k)) (Finset.mem_univ j))

/-- Maximum singular value form of the Gershgorin-type row/column `ℓ¹` bound:
`(Matrix.toEuclideanLin A).singularValues 0 ≤ max_i max(rowL1Norm A i, colL1Norm A i)`. -/
theorem singularValues_zero_le_max_rowL1_colL1 {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [RCLike 𝕜] (A : Matrix ι ι 𝕜) :
    (Matrix.toEuclideanLin A).singularValues 0 ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        max (Matrix.rowL1Norm A i) (Matrix.colL1Norm A i) := by
  rw [← l2_opNorm_eq_singularValues_zero]
  exact l2_opNorm_le_max_rowL1_colL1 A

/-- The `(i, k)` block `Matrix.of fun j l ↦ A (i, j) (k, l)` extracted from a product-indexed
matrix `A : Matrix (I × J) (K × L) α`. -/
def blockEntry {I J K L α : Type*} (A : Matrix (I × J) (K × L) α) (i : I) (k : K) :
    Matrix J L α :=
  Matrix.of fun j l ↦ A (i, j) (k, l)

/-- Definitional expansion of `blockEntry`. -/
theorem blockEntry_def {I J K L α : Type*} (A : Matrix (I × J) (K × L) α) (i : I) (k : K) :
    blockEntry A i k = Matrix.of fun j l ↦ A (i, j) (k, l) := rfl

@[simp, grind =]
theorem blockEntry_apply {I J K L α : Type*} (A : Matrix (I × J) (K × L) α) (i : I) (k : K)
    (j : J) (l : L) : blockEntry A i k j l = A (i, j) (k, l) := rfl

/-- Counterexample to the literal `j < n` summation index in the block Gershgorin singular-value
bound: for `n = 1` and `N = 2`, the block matrix `A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ`
with `A (1, 0) (1, 0) = 1` and `0` elsewhere has `‖A‖ = 1`, whereas summing `‖blockEntry A i j‖`
and `‖blockEntry A j i‖` only over `j : Fin 2` with `j.1 < 1` yields `0` for every `i : Fin 2`. -/
theorem lem_gershgorin_block_literal_index_counterexample :
    let A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
      Matrix.of fun p q ↦ if p = (1, 0) ∧ q = (1, 0) then 1 else 0
    let litBound : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
        max (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), ‖blockEntry A i j‖)
            (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1), ‖blockEntry A j i‖)
    ‖A‖ = 1 ∧ litBound = 0 ∧ ¬ (‖A‖ ≤ litBound) := by
  intro A litBound
  have hA_le : ‖A‖ ≤ 1 := by
    refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 A zero_le_one (fun p ↦ ?_) (fun q ↦ ?_)
    · rw [Matrix.rowL1Norm_def]
      calc ∑ q : Fin 2 × Fin 1, ‖A p q‖
          ≤ ∑ q : Fin 2 × Fin 1, if q = (1, 0) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            simp only [A, of_apply]
            split_ifs with h1 h2 <;> simp_all
        _ = 1 := by simp
    · rw [Matrix.colL1Norm_def]
      calc ∑ p : Fin 2 × Fin 1, ‖A p q‖
          ≤ ∑ p : Fin 2 × Fin 1, if p = (1, 0) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            simp only [A, of_apply]
            split_ifs with h1 h2 <;> simp_all
        _ = 1 := by simp
  have hA_ge : 1 ≤ ‖A‖ := by
    have h1 := Matrix.norm_apply_le_l2_opNorm A (1, 0) (1, 0)
    simpa [A] using h1
  have hA_eq : ‖A‖ = 1 := le_antisymm hA_le hA_ge
  have hblk0_right : ∀ i : Fin 2, blockEntry A i 0 = 0 := fun i ↦ by
    ext a b
    fin_cases a; fin_cases b
    simp [A]
  have hblk0_left : ∀ i : Fin 2, blockEntry A 0 i = 0 := fun i ↦ by
    ext a b
    fin_cases a; fin_cases b
    simp [A]
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1) = {0} := by
    ext j
    fin_cases j <;> simp
  have hlit : litBound = 0 := by
    simp only [litBound, hfilt, Finset.sum_singleton, hblk0_right, hblk0_left, norm_zero,
      max_self]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 2 ↦ (0 : ℝ)) (Finset.mem_univ 0))
  exact ⟨hA_eq, hlit, by linarith⟩

/-- Comparison between the Euclidean operator norm of a block matrix `A` and the Euclidean operator
norm of the nonnegative scalar matrix of block spectral norms `B i j = ‖blockEntry A i j‖`. -/
private lemma l2_opNorm_le_of_blockEntry_opNorm {I J K L 𝕜 : Type*} [Fintype I] [Fintype J]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [RCLike 𝕜]
    (A : Matrix (I × J) (K × L) 𝕜) :
    ‖A‖ ≤ ‖Matrix.of fun (i : I) (k : K) ↦ ‖blockEntry A i k‖‖ := by
  let B : Matrix I K ℝ := Matrix.of fun i k ↦ ‖blockEntry A i k‖
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  let xBlk : K → EuclideanSpace 𝕜 L := fun k ↦ WithLp.toLp 2 fun l ↦ x.ofLp (k, l)
  let u : EuclideanSpace ℝ K := WithLp.toLp 2 fun k ↦ ‖xBlk k‖
  have hu_sq : ‖u‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg (xBlk k)), EuclideanSpace.norm_sq_eq]
  have hu : ‖u‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg x)).mp hu_sq
  let y := Matrix.toEuclideanLin A x
  let yBlk : I → EuclideanSpace 𝕜 J := fun i ↦ WithLp.toLp 2 fun j ↦ y.ofLp (i, j)
  have hy_eq : ∀ i : I, yBlk i = ∑ k : K, Matrix.toEuclideanLin (blockEntry A i k) (xBlk k) := by
    intro i
    ext j
    simp only [yBlk, y, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, xBlk,
      WithLp.ofLp_sum, Finset.sum_apply, blockEntry_apply]
  have hy_le : ∀ i : I, ‖yBlk i‖ ≤ (Matrix.toEuclideanLin B u).ofLp i := fun i ↦ by
    rw [hy_eq i]
    calc ‖∑ k : K, Matrix.toEuclideanLin (blockEntry A i k) (xBlk k)‖
        ≤ ∑ k : K, ‖Matrix.toEuclideanLin (blockEntry A i k) (xBlk k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : K, ‖blockEntry A i k‖ * ‖xBlk k‖ :=
          Finset.sum_le_sum fun k _ ↦ (blockEntry A i k).l2_opNorm_mulVec (xBlk k)
      _ = (Matrix.toEuclideanLin B u).ofLp i := by
          simp [B, toLpLin_apply, mulVec, dotProduct, u]
  have hsq : ‖y‖ ^ 2 ≤ ‖Matrix.toEuclideanLin B u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ∑ j : J, ‖y.ofLp (i, j)‖ ^ 2 = ‖yBlk i‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq (yBlk i)).symm
    rw [hi, Real.norm_of_nonneg ((norm_nonneg (yBlk i)).trans (hy_le i))]
    exact pow_le_pow_left₀ (norm_nonneg (yBlk i)) (hy_le i) 2
  have hle : ‖y‖ ≤ ‖Matrix.toEuclideanLin B u‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  exact hle.trans ((B.l2_opNorm_mulVec u).trans_eq (by rw [hu]))

/-- Block Gershgorin singular-value bound: for `[NeZero N]` and a block matrix
`A : Matrix (Fin N × Fin n) (Fin N × Fin n) 𝕜` partitioned into `N × N` blocks of size `n × n`,
`‖A‖` is bounded by the maximum over `i : Fin N` of the block row sum
`∑ j : Fin N, ‖blockEntry A i j‖` and block column sum `∑ j : Fin N, ‖blockEntry A j i‖`. -/
theorem l2_opNorm_block_le {N n : ℕ} [NeZero N] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N × Fin n) (Fin N × Fin n) 𝕜) :
    ‖A‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
      max (∑ j : Fin N, ‖blockEntry A i j‖) (∑ j : Fin N, ‖blockEntry A j i‖) := by
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ‖blockEntry A i j‖
  have hAB : ‖A‖ ≤ ‖B‖ := l2_opNorm_le_of_blockEntry_opNorm A
  refine hAB.trans ((l2_opNorm_le_max_rowL1_colL1 B).trans_eq ?_)
  congr 1; funext i
  have hrow : Matrix.rowL1Norm B i = ∑ j : Fin N, ‖blockEntry A i j‖ := by
    rw [Matrix.rowL1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [B, of_apply]
    exact Real.norm_of_nonneg (norm_nonneg _)
  have hcol : Matrix.colL1Norm B i = ∑ j : Fin N, ‖blockEntry A j i‖ := by
    rw [Matrix.colL1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [B, of_apply]
    exact Real.norm_of_nonneg (norm_nonneg _)
  rw [hrow, hcol]

/-- Maximum singular value form of the block Gershgorin bound. -/
theorem singularValues_zero_block_le {N n : ℕ} [NeZero N] {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N × Fin n) (Fin N × Fin n) 𝕜) :
    (Matrix.toEuclideanLin A).singularValues 0 ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
        max (∑ j : Fin N, ‖blockEntry A i j‖) (∑ j : Fin N, ‖blockEntry A j i‖) := by
  rw [← l2_opNorm_eq_singularValues_zero]
  exact l2_opNorm_block_le A

/-- Mapping a real matrix to `ℂ` via `Complex.ofReal` does not increase its Euclidean operator
norm. -/
theorem l2_opNorm_map_ofReal_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ‖M.map Complex.ofReal‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let xr : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ (x.ofLp j).re
  let xi : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ (x.ofLp j).im
  have hx_sq : ‖xr‖ ^ 2 + ‖xi‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [xr, xi, Real.norm_eq_abs, sq_abs, Complex.normSq_apply, Complex.sq_norm]
    ring
  have hy_sq : ‖Matrix.toEuclideanLin (M.map Complex.ofReal) x‖ ^ 2 =
      ‖Matrix.toEuclideanLin M xr‖ ^ 2 + ‖Matrix.toEuclideanLin M xi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toLpLin_apply, mulVec, dotProduct, map_apply, xr, xi, PiLp.toLp_apply,
      Real.norm_eq_abs, sq_abs]
    have hre : (∑ j : κ, (M i j : ℂ) * x.ofLp j).re = ∑ j : κ, M i j * (x.ofLp j).re := by
      simp [Complex.re_sum]
    have him : (∑ j : κ, (M i j : ℂ) * x.ofLp j).im = ∑ j : κ, M i j * (x.ofLp j).im := by
      simp [Complex.im_sum]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
  have hle_sq : ‖Matrix.toEuclideanLin (M.map Complex.ofReal) x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    rw [hy_sq]
    have hr := M.l2_opNorm_mulVec xr
    have hi := M.l2_opNorm_mulVec xi
    have hr2 : ‖Matrix.toEuclideanLin M xr‖ ^ 2 ≤ (‖M‖ * ‖xr‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hr 2
    have hi2 : ‖Matrix.toEuclideanLin M xi‖ ^ 2 ≤ (‖M‖ * ‖xi‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hi 2
    calc ‖Matrix.toEuclideanLin M xr‖ ^ 2 + ‖Matrix.toEuclideanLin M xi‖ ^ 2
        ≤ (‖M‖ * ‖xr‖) ^ 2 + (‖M‖ * ‖xi‖) ^ 2 := add_le_add hr2 hi2
      _ = ‖M‖ ^ 2 * (‖xr‖ ^ 2 + ‖xi‖ ^ 2) := by ring
      _ = (‖M‖ * ‖x‖) ^ 2 := by rw [hx_sq]; ring
  exact le_of_sq_le_sq hle_sq (mul_nonneg (norm_nonneg M) (norm_nonneg x))

/-! ### Singular values and spectral norm of real `2 × 2` skew-block matrices -/

/-- Coordinate permutation equivalence `Fin (2 * m) ≃ Fin m ⊕ Fin m` pairing `2 * i` and
`2 * i + 1` with `Sum.inl i` and `Sum.inr i`. -/
private def finTwoMulEquivSum (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m where
  toFun k := if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  invFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  left_inv k := by
    dsimp only
    split_ifs with hk
    · ext; dsimp; omega
    · ext; dsimp; omega
  right_inv x := by
    rcases x with i | i
    · simp only [show (2 * i.1) % 2 = 0 by omega, ↓reduceIte]
      congr 1; ext; dsimp; omega
    · simp only [show ¬ ((2 * i.1 + 1) % 2 = 0) by omega, ↓reduceIte]
      congr 1; ext; dsimp; omega

private lemma sum_elim_finTwoMulEquivSum {m : ℕ} {α : Type*} (f : Fin m → α) (k : Fin (2 * m)) :
    Sum.elim f f (finTwoMulEquivSum m k) = f ⟨k.1 / 2, by omega⟩ := by
  simp only [finTwoMulEquivSum, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Reindexing both rows and columns of a matrix along an equivalence preserves all singular
values. -/
private lemma singularValues_submatrix_equiv {ι₁ ι₂ 𝕜 : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [RCLike 𝕜] (e : ι₁ ≃ ι₂) (Z : Matrix ι₂ ι₂ 𝕜) :
    (Matrix.toEuclideanLin (Z.submatrix e e)).singularValues =
      (Matrix.toEuclideanLin Z).singularValues := by
  let U : EuclideanSpace 𝕜 ι₁ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e
  have hcomp : Matrix.toEuclideanLin (Z.submatrix e e) =
      (U.symm : EuclideanSpace 𝕜 ι₂ →ₗ[𝕜] EuclideanSpace 𝕜 ι₁) ∘ₗ
        Matrix.toEuclideanLin Z ∘ₗ (U : EuclideanSpace 𝕜 ι₁ →ₗ[𝕜] EuclideanSpace 𝕜 ι₂) := by
    ext x j
    simp only [U, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm, toLpLin_apply, mulVec, dotProduct,
      submatrix_apply]
    exact ((e.sum_comp fun k ↦ Z (e j) k * x.ofLp (e.symm k)).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [e.symm_apply_apply])).symm
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- Each singular value of `Z.realify` at index `k < 2 * card ι` equals the `(k / 2)`-th singular
value of `Z : Matrix ι ι ℂ`. -/
private lemma singularValues_realify_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℂ) (k : Fin (2 * Fintype.card ι)) :
    (Matrix.toEuclideanLin Z.realify).singularValues k =
      (Matrix.toEuclideanLin Z).singularValues (k.1 / 2) := by
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let Z₀ : Matrix (Fin m) (Fin m) ℂ := Z.submatrix e e
  have hsub : Z₀.realify = Z.realify.submatrix (e.sumCongr e) (e.sumCongr e) := by
    ext p q
    rcases p with i | i <;> rcases q with j | j <;> simp [Z₀]
  rw [← singularValues_submatrix_equiv (e.sumCongr e) Z.realify, ← hsub,
    ← singularValues_submatrix_equiv e Z]
  obtain ⟨U, V, hZ₀⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Z₀
  let σ : Fin m → ℝ := fun i ↦ (Matrix.toEuclideanLin Z₀).singularValues i
  have hU : (U : Matrix (Fin m) (Fin m) ℂ).realify ∈ unitaryGroup (Fin m ⊕ Fin m) ℝ :=
    Matrix.realify_mem_orthogonalGroup_iff.mpr U.2
  have hV : (V : Matrix (Fin m) (Fin m) ℂ).realify ∈ unitaryGroup (Fin m ⊕ Fin m) ℝ :=
    Matrix.realify_mem_orthogonalGroup_iff.mpr V.2
  let Uᵣ : unitaryGroup (Fin m ⊕ Fin m) ℝ := ⟨_, hU⟩
  let Vᵣ : unitaryGroup (Fin m ⊕ Fin m) ℝ := ⟨_, hV⟩
  have hD : (Matrix.diagonal fun i : Fin m ↦ (σ i : ℂ)).realify =
      Matrix.diagonal (Sum.elim σ σ) := by
    have hmap : (Matrix.diagonal fun i : Fin m ↦ (σ i : ℂ)) =
        (Matrix.diagonal σ).map (algebraMap ℝ ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmap, Matrix.realify_map_ofReal]
    ext p q
    rcases p with i | i <;> rcases q with j | j <;> by_cases hij : i = j <;> simp [hij]
  have hreal : Z₀.realify =
      (Uᵣ : Matrix _ _ ℝ) * Matrix.diagonal (Sum.elim σ σ) * (Vᵣ : Matrix _ _ ℝ) := by
    calc Z₀.realify
        = ((U : Matrix _ _ ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (V : Matrix _ _ ℂ)).realify :=
          congrArg Matrix.realify hZ₀
      _ = (Uᵣ : Matrix _ _ ℝ) * Matrix.diagonal (Sum.elim σ σ) * (Vᵣ : Matrix _ _ ℝ) := by
          rw [Matrix.realify_mul, Matrix.realify_mul, hD]
  rw [hreal, Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hσ_nonneg : ∀ i : Fin m, 0 ≤ σ i := fun i ↦
    (Matrix.toEuclideanLin Z₀).singularValues_nonneg i
  have hnorm_π : ∀ j : Fin (2 * m),
      ‖Sum.elim σ σ (finTwoMulEquivSum m j)‖ = σ ⟨j.1 / 2, by omega⟩ := fun j ↦ by
    rw [sum_elim_finTwoMulEquivSum, Real.norm_of_nonneg (hσ_nonneg _)]
  have hanti : Antitone fun j : Fin (2 * m) ↦ ‖Sum.elim σ σ (finTwoMulEquivSum m j)‖ := by
    intro j₁ j₂ hj
    dsimp only
    rw [hnorm_π j₁, hnorm_π j₂]
    exact (Matrix.toEuclideanLin Z₀).singularValues_antitone (Nat.div_le_div_right hj)
  rw [Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin m ⊕ Fin m) ℝ)
    (Sum.elim σ σ) (finTwoMulEquivSum m) hanti k, hnorm_π k]

/-- Realification preserves the Euclidean operator norm of any square complex matrix. -/
private lemma l2_opNorm_realify {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ) :
    ‖Z.realify‖ = ‖Z‖ := by
  by_cases hι : Nonempty ι
  · have hpos : 0 < 2 * Fintype.card ι := by
      have hc : 0 < Fintype.card ι := Fintype.card_pos
      omega
    rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero]
    simpa using singularValues_realify_apply Z ⟨0, hpos⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero,
      (Matrix.toEuclideanLin Z.realify).singularValues_of_finrank_le (by simp),
      (Matrix.toEuclideanLin Z).singularValues_of_finrank_le (by simp)]

/-- Entrywise complex conjugation preserves all singular values of a square complex matrix. -/
private lemma singularValues_map_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℂ) :
    (Matrix.toEuclideanLin (Z.map (starRingEnd ℂ))).singularValues =
      (Matrix.toEuclideanLin Z).singularValues := by
  have hR_star : star (TauCeti.realifyReflection ι) = TauCeti.realifyReflection ι := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      TauCeti.realifyReflection_transpose]
  have hR_mem : TauCeti.realifyReflection ι ∈ unitaryGroup (ι ⊕ ι) ℝ := by
    rw [mem_unitaryGroup_iff, hR_star, TauCeti.realifyReflection_mul_self]
  let R : unitaryGroup (ι ⊕ ι) ℝ := ⟨TauCeti.realifyReflection ι, hR_mem⟩
  have hconj_realify :
      (Matrix.toEuclideanLin (Z.map (starRingEnd ℂ)).realify).singularValues =
        (Matrix.toEuclideanLin Z.realify).singularValues := by
    rw [Matrix.realify_map_starRingEnd, TauCeti.realifyReflection_transpose]
    change (Matrix.toEuclideanLin
        ((R : Matrix _ _ ℝ) * Z.realify * (R : Matrix _ _ ℝ))).singularValues =
      (Matrix.toEuclideanLin Z.realify).singularValues
    rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  ext i
  rcases lt_or_ge i (Fintype.card ι) with hi | hi
  · have hk : 2 * i < 2 * Fintype.card ι := by omega
    have h1 := singularValues_realify_apply (Z.map (starRingEnd ℂ)) ⟨2 * i, hk⟩
    have h2 := singularValues_realify_apply Z ⟨2 * i, hk⟩
    have hdiv : (2 * i) / 2 = i := by omega
    rw [hdiv] at h1 h2
    exact h1.symm.trans ((congrArg (fun f ↦ f (2 * i)) hconj_realify).trans h2)
  · have hrank : Module.finrank ℂ (EuclideanSpace ℂ ι) ≤ i := by simpa using hi
    rw [(Matrix.toEuclideanLin (Z.map (starRingEnd ℂ))).singularValues_of_finrank_le hrank,
      (Matrix.toEuclideanLin Z).singularValues_of_finrank_le hrank]

private lemma realify_add_I_smul {ι : Type*} (A B : Matrix ι ι ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).realify =
      Matrix.fromBlocks A (-B) B A := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp

private lemma sub_I_smul_eq_map_conj {ι : Type*} (A B : Matrix ι ι ℝ) :
    A.map Complex.ofReal - Complex.I • B.map Complex.ofReal =
      (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).map (starRingEnd ℂ) := by
  ext i j
  simp [sub_eq_add_neg]

/-- Spectral operator norm identity for real `2 × 2` skew-symmetric block matrices: for
`A B : Matrix ι ι ℝ` and `C = Matrix.fromBlocks A (-B) B A`, the Euclidean operator norm of `C`
equals both `‖A - I • B‖` and `‖A + I • B‖` over `ℂ`. -/
theorem l2_opNorm_fromBlocks_skew_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    ‖Matrix.fromBlocks A (-B) B A‖ =
      ‖A.map Complex.ofReal - Complex.I • B.map Complex.ofReal‖ ∧
    ‖Matrix.fromBlocks A (-B) B A‖ =
      ‖A.map Complex.ofReal + Complex.I • B.map Complex.ofReal‖ := by
  let M_minus : Matrix ι ι ℂ := A.map Complex.ofReal - Complex.I • B.map Complex.ofReal
  let M_plus : Matrix ι ι ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
  have hplus : ‖Matrix.fromBlocks A (-B) B A‖ = ‖M_plus‖ := by
    rw [← realify_add_I_smul A B, l2_opNorm_realify]
  have hconj : (Matrix.toEuclideanLin M_minus).singularValues =
      (Matrix.toEuclideanLin M_plus).singularValues := by
    rw [show M_minus = M_plus.map (starRingEnd ℂ) from sub_I_smul_eq_map_conj A B,
      singularValues_map_conj]
  have hminus : ‖M_minus‖ = ‖M_plus‖ := by
    rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero, hconj]
  exact ⟨hplus.trans hminus.symm, hplus⟩

/-- Singular-value set identity for real `2 × 2` skew-symmetric block matrices: for
`A B : Matrix ι ι ℝ`, the set of singular values of `C = Matrix.fromBlocks A (-B) B A` equals the
union of the singular-value sets of `A - I • B` and `A + I • B`. -/
theorem singularValues_set_fromBlocks_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    {σ : ℝ | ∃ k : Fin (2 * Fintype.card ι),
        (Matrix.toEuclideanLin (Matrix.fromBlocks A (-B) B A)).singularValues k = σ} =
      {σ : ℝ | ∃ k : Fin (Fintype.card ι),
          (Matrix.toEuclideanLin
            (A.map Complex.ofReal - Complex.I • B.map Complex.ofReal)).singularValues k = σ} ∪
      {σ : ℝ | ∃ k : Fin (Fintype.card ι),
          (Matrix.toEuclideanLin
            (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)).singularValues k = σ} := by
  let M_minus : Matrix ι ι ℂ := A.map Complex.ofReal - Complex.I • B.map Complex.ofReal
  let M_plus : Matrix ι ι ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
  have hC : Matrix.fromBlocks A (-B) B A = M_plus.realify := (realify_add_I_smul A B).symm
  have hconj : (Matrix.toEuclideanLin M_minus).singularValues =
      (Matrix.toEuclideanLin M_plus).singularValues := by
    rw [show M_minus = M_plus.map (starRingEnd ℂ) from sub_I_smul_eq_map_conj A B,
      singularValues_map_conj]
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    right
    refine ⟨⟨k.1 / 2, by omega⟩, ?_⟩
    rw [hC, singularValues_realify_apply M_plus k]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨2 * i.1, by omega⟩, ?_⟩
      have h := singularValues_realify_apply M_plus ⟨2 * i.1, by omega⟩
      have hdiv : (2 * i.1) / 2 = i.1 := by omega
      rw [hC, h, hdiv, hconj]
    · refine ⟨⟨2 * i.1, by omega⟩, ?_⟩
      have h := singularValues_realify_apply M_plus ⟨2 * i.1, by omega⟩
      have hdiv : (2 * i.1) / 2 = i.1 := by omega
      rw [hC, h, hdiv]

end SingularValueBounds

end

end Papers.arxiv_2212_02922
