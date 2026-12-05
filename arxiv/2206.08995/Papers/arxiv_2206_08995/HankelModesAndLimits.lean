module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frame, Aaron Towne, "Space-time POD
   and the Hankel matrix", arXiv:2206.08995 (arXiv:2206.08995v1),
   https://arxiv.org/abs/2206.08995. Original paper copyright (c) 2022 Peter Frame, Aaron Towne,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2206_08995.DiscreteSVDAndOptimality

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hankel and Spaced-Column Singular Modes and Discrete Short/Long-Time Limits

Equivalence between singular value decompositions of block Hankel (and spaced-column) data
matrices and discrete space-time proper orthogonal decomposition (POD), minimum `ℓ²` projection
reconstruction error of leading Hankel left singular vectors, temporal window-lag truncation,
the discrete short-time constant-correlation limit, and the discrete periodic/block-circulant
discrete Fourier transform (DFT) reduction to spectral POD, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08995.scalarHankel_skew_diag_const`, `blockHankel_skew_diag_const`,
  `spacedDataMatrix_eq_submatrix_blockHankel`: skew-diagonal constancy and column-submatrix
  embedding of spaced data matrices into block Hankel matrices.
* `Papers.arxiv_2206_08995.blockHankel_mul_conjTranspose_apply`,
  `sampleCorrelation_blockHankel_apply`, `errata_hankel_mul_conjTranspose_counterexample`:
  entrywise Hankel sample correlation formula and square real block-Hankel counterexample to the
  untransposed matrix-square index order.
* `Papers.arxiv_2206_08995.hankel_svd_eq_spaceTimePOD`,
  `hankel_uniformWeight_svd_eq_spaceTimePOD`,
  `hankel_leading_lsv_minimize_reconstructionError`, `spacedDataMatrix_svd_eq_spaceTimePOD`:
  equivalence of weighted and uniform-weight Hankel/spaced SVDs with discrete space-time POD and
  minimum `ℓ²` projection reconstruction error of leading Hankel modes.
* `Papers.arxiv_2206_08995.hankelWindowDuration`, `blockHankel_eq_of_eq_on_window`,
  `sampleCorrelation_blockHankel_lag_bound`, `sampleCorrelation_blockHankel_eq_of_eq_within_lag`:
  window duration `T = (d - 1) Δt` and truncation of correlations beyond lag `d - 1`.
* `Papers.arxiv_2206_08995.constTimeBlockMatrix_shift_invariant`,
  `constTimeBlockMatrix_weighted_eigenvector`, `constTime_of_constTimeBlockMatrix_mulVec_eq_smul`,
  `rank_constTimeBlockMatrix`, `card_eigenvalues_constTimeBlockMatrix_eq`: discrete short-time
  shift invariance, eigenvector lifting, converse time-constancy, rank preservation, and exact
  nonzero eigenvalue multiplicity correspondence.
* `Papers.arxiv_2206_08995.discreteFourierMode`,
  `blockCirculant_weighted_mulVec_discreteFourierMode`, `discreteFourierMode_eigenvector_iff`:
  harmonic DFT mode action of weighted block-circulant space-time correlations and equivalence
  with the discrete SPOD eigenvalue problem.

## Source correspondence

Formalizes Section 2 and Sections 6.0–6.2 of Peter Frame and Aaron Towne
(`arXiv:2206.08995v1`).

## Formalization Notes

* In `blockHankel_mul_conjTranspose_apply` and `sampleCorrelation_blockHankel_apply`, the `(i, j)`
  entry sums `H_{i, k} * star (H_{j, k})` rather than `H_{i, k} * H_{k, j}`; see
  `errata_hankel_mul_conjTranspose_counterexample` and `README.md#formalization-notes`,
  Item 2.
-/

public section
noncomputable section
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2206_08995

section HankelAndSpaced

section PureMatrixStructure
variable {𝕜 ι : Type*}

/-- Entries on the same skew diagonal of `scalarHankel g d m` are equal. -/
theorem scalarHankel_skew_diag_const (g : ℕ → 𝕜) (d m : ℕ) {i₁ i₂ : Fin d} {j₁ j₂ : Fin m}
    (h : i₁.val + j₁.val = i₂.val + j₂.val) :
    scalarHankel g d m i₁ j₁ = scalarHankel g d m i₂ j₂ := by simp [h]

/-- Spatial slices on the same skew diagonal of `blockHankel q d m` are equal. -/
theorem blockHankel_skew_diag_const (q : ℕ → ι → 𝕜) (d m : ℕ) {t₁ t₂ : Fin d} {j₁ j₂ : Fin m}
    (x : ι) (h : t₁.val + j₁.val = t₂.val + j₂.val) :
    blockHankel q d m (t₁, x) j₁ = blockHankel q d m (t₂, x) j₂ := by simp [h]

/-- `spacedDataMatrix q d m s` is a column submatrix of the block Hankel matrix of width
`(m - 1) * s + 1`. -/
theorem spacedDataMatrix_eq_submatrix_blockHankel (q : ℕ → ι → 𝕜) (d m s : ℕ) :
    spacedDataMatrix q d m s =
      (blockHankel q d ((m - 1) * s + 1)).submatrix id (fun j : Fin m ↦ ⟨s * j.val, by
        have hj : j.val ≤ m - 1 := Nat.le_sub_one_of_lt j.isLt
        exact Nat.lt_succ_of_le (Nat.mul_comm (m - 1) s ▸ Nat.mul_le_mul_left s hj)⟩) := by
  ext p j; simp

end PureMatrixStructure

section HankelSVDAndOptimality
variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- Entrywise expansion of `H * Hᴴ` for a block Hankel matrix `H`. -/
theorem blockHankel_mul_conjTranspose_apply (q : ℕ → ι → 𝕜) (d m : ℕ)
    (t₁ t₂ : Fin d) (x₁ x₂ : ι) :
    (blockHankel q d m * (blockHankel q d m)ᴴ) (t₁, x₁) (t₂, x₂) =
      ∑ k : Fin m, q (t₁.val + k.val) x₁ * star (q (t₂.val + k.val) x₂) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Entrywise expansion of the sample correlation matrix of a block Hankel matrix. -/
theorem sampleCorrelation_blockHankel_apply (q : ℕ → ι → 𝕜) (d m : ℕ)
    (t₁ t₂ : Fin d) (x₁ x₂ : ι) :
    sampleCorrelation (blockHankel q d m) (t₁, x₁) (t₂, x₂) =
      (m : 𝕜)⁻¹ * ∑ k : Fin m, q (t₁.val + k.val) x₁ * star (q (t₂.val + k.val) x₂) := by simp

/-- Genuine-carrier counterexample showing that even for a nonzero square (`4 × 4`) real block
Hankel matrix `H` (`d = 2` time steps, `N = 2` spatial gridpoints, `m = 4` columns, so
`∑ k, H i k * H k j` is well-typed and conjugation is trivial), `(H * Hᴴ) i j` need not equal
the matrix-square sum `∑ k, H i k * H k j`. -/
theorem errata_hankel_mul_conjTranspose_counterexample :
    ∃ q : ℕ → Fin 2 → ℝ,
      let H : Matrix (Fin 4) (Fin 4) ℝ :=
        (blockHankel q 2 4).submatrix (finProdFinEquiv (m := 2) (n := 2)).symm id
      H ≠ 0 ∧ ∃ i j : Fin 4, (H * Hᴴ) i j ≠ ∑ k : Fin 4, H i k * H k j := by
  refine ⟨fun n x ↦ (n : ℝ) + 2 * (x.val : ℝ) + 1, ?_⟩
  dsimp only
  let eqv := (finProdFinEquiv (m := 2) (n := 2)).symm
  set H : Matrix (Fin 4) (Fin 4) ℝ :=
    (blockHankel (fun n (x : Fin 2) ↦ (n : ℝ) + 2 * (x.val : ℝ) + 1) 2 4).submatrix eqv id
  have h00 : eqv (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) := by decide
  have h10 : eqv (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) := by decide
  have h20 : eqv (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) := by decide
  have h30 : eqv (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) := by decide
  refine ⟨fun hzero ↦ ?_, 0, 0, ?_⟩
  · have hval : H 0 0 = 0 := by simp [hzero]
    simp only [H, Matrix.submatrix_apply, id_eq, h00, blockHankel_apply] at hval; norm_num at hval
  · rw [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [H, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, star_trivial,
      h00, h10, h20, h30, blockHankel_apply]
    norm_num

/-- Weighted Hankel SVD yields discrete space-time POD modes: given an SVD
`weightedDataMatrix W (blockHankel q d m) = U * diag(σ) * Vᴴ` with `Uᴴ * U = 1` and `Vᴴ * V = 1`,
`Φ := (CFC.sqrt W)⁻¹ * U` satisfies `sampleCorrelation (blockHankel q d m) * W * Φ = Φ * diag(σ²)`
and `Φᴴ * W * Φ = 1`. -/
theorem hankel_svd_eq_spaceTimePOD [Fintype ι] [DecidableEq ι]
    {r : Type*} [Fintype r] [DecidableEq r]
    (q : ℕ → ι → 𝕜) (d m : ℕ) {W : Matrix (Fin d × ι) (Fin d × ι) 𝕜} (hW : W.PosDef)
    (hm : 0 < m) (U : Matrix (Fin d × ι) r 𝕜) (V : Matrix (Fin m) r 𝕜) (σ : r → ℝ)
    (hSVD : weightedDataMatrix W (blockHankel q d m) =
      U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    let Φ := (CFC.sqrt W)⁻¹ * U
    let Λ := Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜))
    sampleCorrelation (blockHankel q d m) * W * Φ = Φ * Λ ∧ Φᴴ * W * Φ = 1 :=
  weightedPOD_eigenequation_of_svd hW hm (blockHankel q d m) U V σ hSVD hU hV

/-- Uniform-weight Hankel SVD yields space-time POD modes directly: when `W = 1`, unitary left
singular vectors of the flattened block Hankel matrix `H` diagonalize `sampleCorrelation H` with
POD eigenvalues `λᵢ` satisfying `σᵢ(H)² = m * λᵢ`. -/
theorem hankel_uniformWeight_svd_eq_spaceTimePOD {N d m : ℕ}
    (q : ℕ → Fin N → 𝕜) (hm : 0 < m) :
    ∃ U : Matrix.unitaryGroup (Fin (d * N)) 𝕜,
      let H := (blockHankel q d m).submatrix finProdFinEquiv.symm id
      sampleCorrelation H * (U : Matrix (Fin (d * N)) (Fin (d * N)) 𝕜) =
        (U : Matrix (Fin (d * N)) (Fin (d * N)) 𝕜) * Matrix.diagonal (fun i : Fin (d * N) ↦
          (((Matrix.toEuclideanLin
            (weightedDataMatrix (1 : Matrix (Fin (d * N)) (Fin (d * N)) 𝕜) H)).singularValues
              i : ℝ) ^ 2 : 𝕜)) ∧
      ∀ i : ℕ, ((Matrix.toEuclideanLin H).singularValues i) ^ 2 =
        (m : ℝ) * ((Matrix.toEuclideanLin
          (weightedDataMatrix (1 : Matrix (Fin (d * N)) (Fin (d * N)) 𝕜) H)).singularValues
            i) ^ 2 :=
  uniformWeight_weightedPOD_eq_lsv ((blockHankel q d m).submatrix finProdFinEquiv.symm id) hm

/-- Leading uniform-weight space-time POD / Hankel left-singular modes minimize the sample-mean
squared `ℓ²` (`W = 1`) projection reconstruction error over all `ℓ²`-orthonormal `k`-tuples of
space-time modes. -/
theorem hankel_leading_lsv_minimize_reconstructionError [Fintype ι] [DecidableEq ι]
    (q : ℕ → ι → 𝕜) {d m k : ℕ} (hk : k ≤ d * Fintype.card ι) :
    let W : Matrix (Fin d × ι) (Fin d × ι) 𝕜 := 1
    ∃ (ψ_opt : Fin k → Fin d × ι → 𝕜) (ev : Fin k → ℝ),
      (∀ i j : Fin k, weightedInner W (ψ_opt j) (ψ_opt i) = if i = j then 1 else 0) ∧
      Antitone ev ∧
      (∀ i : Fin k, sampleCorrelation (blockHankel q d m) *ᵥ ψ_opt i = (ev i : 𝕜) • ψ_opt i) ∧
      discretePODEnergySum W (blockHankel q d m) ψ_opt = (∑ i : Fin k, ev i) ∧
      ∀ ψ : Fin k → Fin d × ι → 𝕜,
        (∀ i j : Fin k, weightedInner W (ψ j) (ψ i) = if i = j then 1 else 0) →
        meanSqReconstructionError W (blockHankel q d m) ψ_opt ≤
          meanSqReconstructionError W (blockHankel q d m) ψ := by
  intro W
  have hk_card : k ≤ Fintype.card (Fin d × ι) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hk
  obtain ⟨ψ_opt, ev, horth, hanti, heig, hsum, hmin⟩ :=
    meanSqReconstructionError_ge_leading_modes (Matrix.PosDef.one : W.PosDef)
      (blockHankel q d m) hk_card
  exact ⟨ψ_opt, ev, horth, hanti, fun i ↦ by simpa [W] using heig i, hsum, hmin⟩

/-- Entrywise formula for the sample correlation matrix of `spacedDataMatrix`. -/
theorem spacedDataMatrix_sampleCorrelation_apply (q : ℕ → ι → 𝕜) (d m s : ℕ)
    (t₁ t₂ : Fin d) (x₁ x₂ : ι) :
    sampleCorrelation (spacedDataMatrix q d m s) (t₁, x₁) (t₂, x₂) =
      (m : 𝕜)⁻¹ * ∑ k : Fin m, q (t₁.val + s * k.val) x₁ * star (q (t₂.val + s * k.val) x₂) := by
  simp

/-- Weighted spaced-column SVD yields discrete space-time POD modes for the spaced sample
correlation matrix `sampleCorrelation (spacedDataMatrix q d m s)`. -/
theorem spacedDataMatrix_svd_eq_spaceTimePOD [Fintype ι] [DecidableEq ι]
    {r : Type*} [Fintype r] [DecidableEq r]
    (q : ℕ → ι → 𝕜) (d m s : ℕ) {W : Matrix (Fin d × ι) (Fin d × ι) 𝕜} (hW : W.PosDef)
    (hm : 0 < m) (U : Matrix (Fin d × ι) r 𝕜) (V : Matrix (Fin m) r 𝕜) (σ : r → ℝ)
    (hSVD : weightedDataMatrix W (spacedDataMatrix q d m s) =
      U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Vᴴ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    let Φ := (CFC.sqrt W)⁻¹ * U
    let Λ := Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜))
    sampleCorrelation (spacedDataMatrix q d m s) * W * Φ = Φ * Λ ∧ Φᴴ * W * Φ = 1 :=
  weightedPOD_eigenequation_of_svd hW hm (spacedDataMatrix q d m s) U V σ hSVD hU hV

end HankelSVDAndOptimality

section WindowLagTruncation

/-- Physical time-window duration `T = (d - 1) Δt` spanned by a block Hankel matrix of height `d`
with inter-row time step `Δt`. -/
def hankelWindowDuration (d : ℕ) (Δt : ℝ) : ℝ := ((d - 1 : ℕ) : ℝ) * Δt

theorem hankelWindowDuration_def (d : ℕ) (Δt : ℝ) :
    hankelWindowDuration d Δt = ((d - 1 : ℕ) : ℝ) * Δt := by rfl

/-- Window truncation on `[0, m + d - 1)` and lag bound `≤ d - 1`: if `q₁` and `q₂` agree on
indices `k < m + d - 1`, then their block Hankel matrices and Hankel sample correlations coincide;
moreover, every snapshot pair `(t₁ + k, t₂ + k)` contributing to row `(t₁, x₁)` and column
`(t₂, x₂)` has temporal lag `|(t₁ : ℤ) - (t₂ : ℤ)| ≤ d - 1`. -/
theorem blockHankel_eq_of_eq_on_window {𝕜 ι : Type*} [RCLike 𝕜] {q₁ q₂ : ℕ → ι → 𝕜} {d m : ℕ}
    (hq : ∀ k < m + d - 1, q₁ k = q₂ k) :
    blockHankel q₁ d m = blockHankel q₂ d m ∧
      sampleCorrelation (blockHankel q₁ d m) = sampleCorrelation (blockHankel q₂ d m) ∧
      ∀ (t₁ t₂ : Fin d) (k : Fin m),
        t₁.val + k.val < m + d - 1 ∧ t₂.val + k.val < m + d - 1 ∧
        |((t₁.val + k.val : ℕ) : ℤ) - ((t₂.val + k.val : ℕ) : ℤ)| =
          |(t₁.val : ℤ) - (t₂.val : ℤ)| ∧
        |(t₁.val : ℤ) - (t₂.val : ℤ)| ≤ ((d - 1 : ℕ) : ℤ) := by
  have hH : blockHankel q₁ d m = blockHankel q₂ d m := by
    ext ⟨t, x⟩ j; simp only [blockHankel_apply]; rw [hq (t.val + j.val) (by omega)]
  refine ⟨hH, by rw [hH], fun t₁ t₂ k ↦ ⟨by omega, by omega, congrArg abs (by omega), ?_⟩⟩
  rw [abs_le]; constructor <;> omega

/-- Physical lag bound in terms of `hankelWindowDuration`: for `0 ≤ Δt`, any two row blocks
`t₁, t₂ : Fin d` of `blockHankel` are separated in physical time by at most
`hankelWindowDuration d Δt = (d - 1) Δt`. -/
theorem sampleCorrelation_blockHankel_lag_bound {d : ℕ} (t₁ t₂ : Fin d) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    |((t₁.val : ℝ) - (t₂.val : ℝ)) * Δt| ≤ hankelWindowDuration d Δt := by
  rw [hankelWindowDuration_def, abs_mul, abs_of_nonneg hΔt]
  refine mul_le_mul_of_nonneg_right ?_ hΔt
  have hle : |(t₁.val : ℤ) - (t₂.val : ℤ)| ≤ ((d - 1 : ℕ) : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hcast : (|(t₁.val : ℤ) - (t₂.val : ℤ)| : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  simpa [Int.cast_abs] using hcast

/-- Correlation lag truncation: `sampleCorrelation (blockHankel q d m)` depends exclusively on
pairwise snapshot products within `[0, m + d - 1)` separated by temporal lag at most `d - 1`; all
correlations at lags `≥ d` are discarded. -/
theorem sampleCorrelation_blockHankel_eq_of_eq_within_lag {𝕜 ι : Type*} [RCLike 𝕜]
    {q₁ q₂ : ℕ → ι → 𝕜} {d m : ℕ}
    (hlag : ∀ n₁ < m + d - 1, ∀ n₂ < m + d - 1,
      |(n₁ : ℤ) - (n₂ : ℤ)| ≤ ((d - 1 : ℕ) : ℤ) →
      ∀ x₁ x₂ : ι, q₁ n₁ x₁ * star (q₁ n₂ x₂) = q₂ n₁ x₁ * star (q₂ n₂ x₂)) :
    sampleCorrelation (blockHankel q₁ d m) = sampleCorrelation (blockHankel q₂ d m) := by
  ext ⟨t₁, x₁⟩ ⟨t₂, x₂⟩; simp only [sampleCorrelation_blockHankel_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ hlag (t₁.val + k.val) (by omega)
    (t₂.val + k.val) (by omega) ?_ x₁ x₂
  rw [abs_le]; constructor <;> omega

end WindowLagTruncation

end HankelAndSpaced

section ShortTimeLimit

section AlgebraicShortTime

/-- Block-level temporal shift invariance of `constTimeBlockMatrix Cx d`. -/
theorem constTimeBlockMatrix_block_shift_invariant {𝕜 ι : Type*} (Cx : Matrix ι ι 𝕜) (d : ℕ)
    (t₁ t₁' t₂ t₂' : Fin d) (x₁ x₂ : ι) :
    constTimeBlockMatrix Cx d (t₁, x₁) (t₂, x₂) =
      constTimeBlockMatrix Cx d (t₁', x₁) (t₂', x₂) := by simp

/-- Flattened shift invariance `C_{i, j} = C_{i + a N, j + b N}`: incrementing either flattened
row or column index by an integer multiple of the spatial dimension `N` (preserving the spatial
gridpoint while shifting the time step) leaves the flattened constant-time correlation matrix
unchanged whenever the shifted indices lie in `Fin (d * N)`. -/
theorem constTimeBlockMatrix_shift_invariant {𝕜 : Type*} {N d : ℕ} (Cx : Matrix (Fin N) (Fin N) 𝕜)
    {i i' j j' : Fin (d * N)} {a b : ℤ}
    (hi : (i'.val : ℤ) = (i.val : ℤ) + a * (N : ℤ))
    (hj : (j'.val : ℤ) = (j.val : ℤ) + b * (N : ℤ)) :
    let C := (constTimeBlockMatrix Cx d).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
    C i j = C i' j' := by
  intro C
  have hmod : ∀ {u v : Fin (d * N)} {c : ℤ}, (v.val : ℤ) = (u.val : ℤ) + c * (N : ℤ) →
      (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 := fun {u v c} huv ↦ by
    apply Fin.ext
    have h1 : ((finProdFinEquiv.symm v).2.val : ℤ) = ((finProdFinEquiv.symm u).2.val : ℤ) := by
      change ((v.val % N : ℕ) : ℤ) = ((u.val % N : ℕ) : ℤ)
      rw [Int.natCast_emod, Int.natCast_emod, huv, Int.add_mul_emod_self_right]
    exact_mod_cast h1.symm
  simp only [C, Matrix.submatrix_apply, constTimeBlockMatrix_apply, hmod hi, hmod hj]

/-- The constant-in-time block matrix equals the Kronecker product of the `d × d` all-ones matrix
with `Cx`. -/
theorem constTimeBlockMatrix_eq_kronecker {𝕜 ι : Type*} [MulOneClass 𝕜]
    (Cx : Matrix ι ι 𝕜) (d : ℕ) :
    constTimeBlockMatrix Cx d = (Matrix.of fun (_ _ : Fin d) ↦ (1 : 𝕜)) ⊗ₖ Cx := by
  ext ⟨t₁, x₁⟩ ⟨t₂, x₂⟩; simp [Matrix.kroneckerMap_apply]

/-- The constant-in-time block matrix of a Hermitian matrix is Hermitian. -/
theorem isHermitian_constTimeBlockMatrix {𝕜 ι : Type*} [Star 𝕜] {Cx : Matrix ι ι 𝕜}
    (hCx : Cx.IsHermitian) (d : ℕ) :
    (constTimeBlockMatrix Cx d).IsHermitian := by ext ⟨t₁, x₁⟩ ⟨t₂, x₂⟩; simp [hCx.apply]

end AlgebraicShortTime

section ShortTimeSpectrum
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

omit [Fintype ι] in
private lemma constTimeEmbed_smul (d : ℕ) (c : 𝕜) (φ : ι → 𝕜) :
    constTimeEmbed d (c • φ) = c • constTimeEmbed d φ := by ext p; simp

/-- Applying `constTimeBlockMatrix Cx d` to `constTimeEmbed d φ` produces
`constTimeEmbed d ((d : 𝕜) • (Cx *ᵥ φ))`. -/
theorem constTimeBlockMatrix_mulVec_constTimeEmbed (Cx : Matrix ι ι 𝕜) (d : ℕ) (φ : ι → 𝕜) :
    (constTimeBlockMatrix Cx d) *ᵥ (constTimeEmbed d φ) =
      constTimeEmbed d ((d : 𝕜) • (Cx *ᵥ φ)) := by
  ext ⟨t, x⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Weighted eigenvector lift in the short-time limit: if `Cx *ᵥ (Wx *ᵥ φ) = ev • φ`, then
`constTimeEmbed d φ` is an eigenvector of `(constTimeBlockMatrix Cx d) * (1 ⊗ₖ Wx)` with
eigenvalue `(d : 𝕜) * ev`. -/
theorem constTimeBlockMatrix_weighted_eigenvector (Cx Wx : Matrix ι ι 𝕜) (d : ℕ)
    (φ : ι → 𝕜) (ev : 𝕜) (hφ : Cx *ᵥ (Wx *ᵥ φ) = ev • φ) :
    (constTimeBlockMatrix Cx d) *ᵥ
      (((1 : Matrix (Fin d) (Fin d) 𝕜) ⊗ₖ Wx) *ᵥ (constTimeEmbed d φ)) =
      ((d : 𝕜) * ev) • (constTimeEmbed d φ) := by
  have hWmul : ((1 : Matrix (Fin d) (Fin d) 𝕜) ⊗ₖ Wx) *ᵥ (constTimeEmbed d φ) =
      constTimeEmbed d (Wx *ᵥ φ) := by
    ext ⟨t, x⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      constTimeEmbed_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'; simp [ht'.symm]
    · simp
  rw [hWmul, constTimeBlockMatrix_mulVec_constTimeEmbed, hφ, smul_smul, constTimeEmbed_smul]

/-- Unweighted eigenvector lift in the short-time limit: if `Cx *ᵥ φ = ev • φ`, then
`constTimeEmbed d φ` is an eigenvector of `constTimeBlockMatrix Cx d` with eigenvalue
`(d : 𝕜) * ev`. -/
theorem constTimeBlockMatrix_eigenvector (Cx : Matrix ι ι 𝕜) (d : ℕ) (φ : ι → 𝕜) (ev : 𝕜)
    (hφ : Cx *ᵥ φ = ev • φ) :
    (constTimeBlockMatrix Cx d) *ᵥ (constTimeEmbed d φ) =
      ((d : 𝕜) * ev) • (constTimeEmbed d φ) := by
  rw [constTimeBlockMatrix_mulVec_constTimeEmbed, hφ, smul_smul, constTimeEmbed_smul]

/-- Any space-time vector whose temporal sum vanishes at every spatial gridpoint lies in the
kernel of `constTimeBlockMatrix Cx d`. -/
theorem constTimeBlockMatrix_mulVec_eq_zero_of_sum_eq_zero (Cx : Matrix ι ι 𝕜) (d : ℕ)
    (ψ : Fin d × ι → 𝕜) (hψ : ∀ x : ι, ∑ t : Fin d, ψ (t, x) = 0) :
    (constTimeBlockMatrix Cx d) *ᵥ ψ = 0 := by
  ext ⟨t₁, x₁⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, constTimeBlockMatrix_apply,
    Pi.zero_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun x₂ _ ↦ by rw [← Finset.mul_sum, hψ x₂, mul_zero]

/-- Converse time-constancy in the short-time limit: when `0 < d`, every eigenvector `ψ` of
`constTimeBlockMatrix Cx d` with nonzero eigenvalue `μ ≠ 0` is constant in time, and its spatial
slice is an eigenvector of `Cx` with eigenvalue `μ / d`. -/
theorem constTime_of_constTimeBlockMatrix_mulVec_eq_smul (Cx : Matrix ι ι 𝕜) {d : ℕ} (hd : 0 < d)
    {μ : 𝕜} (hμ : μ ≠ 0) (ψ : Fin d × ι → 𝕜)
    (hψ : (constTimeBlockMatrix Cx d) *ᵥ ψ = μ • ψ) :
    (∀ t₁ t₂ : Fin d, ∀ x : ι, ψ (t₁, x) = ψ (t₂, x)) ∧
      Cx *ᵥ (fun x ↦ ψ (⟨0, hd⟩, x)) = (μ / (d : 𝕜)) • (fun x ↦ ψ (⟨0, hd⟩, x)) := by
  have hconst : ∀ t₁ t₂ : Fin d, ∀ x : ι, ψ (t₁, x) = ψ (t₂, x) := fun t₁ t₂ x ↦ by
    have h1 := congr_fun hψ (t₁, x)
    have h2 := congr_fun hψ (t₂, x)
    have hindep : ((constTimeBlockMatrix Cx d) *ᵥ ψ) (t₁, x) =
        ((constTimeBlockMatrix Cx d) *ᵥ ψ) (t₂, x) := by simp [Matrix.mulVec, dotProduct]
    rw [hindep] at h1
    exact mul_left_cancel₀ hμ (by simpa [Pi.smul_apply, smul_eq_mul] using h1.symm.trans h2)
  refine ⟨hconst, ?_⟩
  let φ₀ : ι → 𝕜 := fun x ↦ ψ (⟨0, hd⟩, x)
  have hψ_embed : ψ = constTimeEmbed d φ₀ := by
    ext ⟨t, x⟩; rw [constTimeEmbed_apply]; exact hconst t ⟨0, hd⟩ x
  have hmul : constTimeEmbed d ((d : 𝕜) • (Cx *ᵥ φ₀)) = μ • constTimeEmbed d φ₀ := by
    rw [← constTimeBlockMatrix_mulVec_constTimeEmbed, ← hψ_embed, hψ]
  have hd_ne : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext x; have hx := congr_fun hmul (⟨0, hd⟩, x)
  simp only [constTimeEmbed_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
  change (Cx *ᵥ φ₀) x = μ / (d : 𝕜) * φ₀ x
  rw [div_mul_eq_mul_div, eq_div_iff hd_ne, mul_comm]; exact hx

/-- Exact rank preservation: when `0 < d`, `constTimeBlockMatrix Cx d` has rank `Cx.rank`. -/
theorem rank_constTimeBlockMatrix (Cx : Matrix ι ι 𝕜) {d : ℕ} (hd : 0 < d) :
    (constTimeBlockMatrix Cx d).rank = Cx.rank := by
  have h1 : constTimeBlockMatrix Cx d = Cx.submatrix Prod.snd Prod.snd := by
    ext ⟨t, x⟩ ⟨s, y⟩; simp
  have h2 : Cx = (constTimeBlockMatrix Cx d).submatrix
      (fun x ↦ (⟨0, hd⟩, x)) (fun x ↦ (⟨0, hd⟩, x)) := by ext x y; simp
  refine le_antisymm (h1 ▸ Matrix.rank_submatrix_le Cx Prod.snd Prod.snd) ?_
  rw [congrArg Matrix.rank h2]; exact Matrix.rank_submatrix_le (constTimeBlockMatrix Cx d) _ _

/-- For Hermitian `Cx` and `0 < d`, at most `Fintype.card ι` eigenvalues of
`constTimeBlockMatrix Cx d` are nonzero. -/
theorem card_nonzero_eigenvalues_constTimeBlockMatrix_le [DecidableEq ι]
    {Cx : Matrix ι ι 𝕜} (hCx : Cx.IsHermitian) {d : ℕ} (hd : 0 < d) :
    Fintype.card {p : Fin d × ι // (isHermitian_constTimeBlockMatrix hCx d).eigenvalues p ≠ 0} ≤
      Fintype.card ι := by
  rw [← Matrix.IsHermitian.rank_eq_card_non_zero_eigs (isHermitian_constTimeBlockMatrix hCx d),
    rank_constTimeBlockMatrix Cx hd]
  exact Matrix.rank_le_card_width Cx

omit [Fintype ι] in
private lemma card_hermitian_eigenvalues_eq_finrank_eigenspace {α : Type*} [Fintype α]
    [DecidableEq α] {M : Matrix α α 𝕜} (hM : M.IsHermitian) (μ : ℝ) :
    Fintype.card {a : α // hM.eigenvalues a = μ} =
      Module.finrank 𝕜 (Module.End.eigenspace (Matrix.toEuclideanLin M) (μ : 𝕜)) := by
  let hsym : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have h1 := hsym.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := 𝕜) (ι := α)) (μ : 𝕜)
  have hset : (Finset.univ.filter fun i : Fin (Fintype.card α) ↦
      (hsym.eigenvalues (finrank_euclideanSpace (𝕜 := 𝕜) (ι := α)) i : 𝕜) = (μ : 𝕜)).card =
      Fintype.card {a : α // hM.eigenvalues a = μ} := by
    rw [← Fintype.card_coe]
    let eqv := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))).symm
    refine Fintype.card_congr
      { toFun := fun i ↦ ⟨eqv.symm i.1, by
          have hi := (Finset.mem_filter.mp i.2).2
          simpa [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀, eqv] using
            RCLike.ofReal_inj.mp hi⟩
        invFun := fun a ↦ ⟨eqv a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀] using
            congrArg (RCLike.ofReal (K := 𝕜)) a.2⟩⟩
        left_inv := fun i ↦ Subtype.ext (eqv.apply_symm_apply i.1)
        right_inv := fun a ↦ Subtype.ext (eqv.symm_apply_apply a.1) }
  rw [← hset, h1]

/-- Nonzero eigenvalue correspondence with multiplicities: for Hermitian `Cx` and `0 < d`, every
nonzero real number `r ≠ 0` occurs among the eigenvalues of `constTimeBlockMatrix Cx d` with the
exact same multiplicity as `r / d` occurs among the eigenvalues of `Cx`. -/
theorem card_eigenvalues_constTimeBlockMatrix_eq [DecidableEq ι]
    {Cx : Matrix ι ι 𝕜} (hCx : Cx.IsHermitian) {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : r ≠ 0) :
    Fintype.card {p : Fin d × ι // (isHermitian_constTimeBlockMatrix hCx d).eigenvalues p = r} =
      Fintype.card {x : ι // hCx.eigenvalues x = r / d} := by
  let TB := Matrix.toEuclideanLin (constTimeBlockMatrix Cx d)
  let TC := Matrix.toEuclideanLin Cx
  have hd_ne : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hr_ne : (r : 𝕜) ≠ 0 := by simpa using hr
  rw [card_hermitian_eigenvalues_eq_finrank_eigenspace (isHermitian_constTimeBlockMatrix hCx d) r,
    card_hermitian_eigenvalues_eq_finrank_eigenspace hCx (r / d)]
  have hcast : ((r / d : ℝ) : 𝕜) = (r : 𝕜) / (d : 𝕜) := by push_cast; rfl
  rw [hcast]
  let liftMap : Module.End.eigenspace TC ((r : 𝕜) / (d : 𝕜)) →ₗ[𝕜]
      Module.End.eigenspace TB (r : 𝕜) :=
    { toFun := fun φ ↦ ⟨WithLp.toLp 2 (constTimeEmbed d φ.1.ofLp), by
        rw [Module.End.mem_eigenspace_iff]
        have hφ : Cx *ᵥ φ.1.ofLp = ((r : 𝕜) / (d : 𝕜)) • φ.1.ofLp := by
          simpa [TC, Matrix.toLpLin_apply] using
            congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp φ.2)
        have hmul := constTimeBlockMatrix_eigenvector Cx d φ.1.ofLp ((r : 𝕜) / (d : 𝕜)) hφ
        rw [mul_div_cancel₀ _ hd_ne] at hmul; ext p; exact congr_fun hmul p⟩
      map_add' := fun φ₁ φ₂ ↦ by ext p; simp [constTimeEmbed_apply]
      map_smul' := fun c φ ↦ by ext p; simp [constTimeEmbed_apply] }
  refine (LinearEquiv.ofBijective liftMap ⟨?_, ?_⟩).symm.finrank_eq
  · intro φ₁ φ₂ h; ext x
    have h0 := congr_fun (congrArg (fun v ↦ v.1.ofLp) h) (⟨0, hd⟩, x)
    simpa [liftMap, constTimeEmbed_apply] using h0
  · intro ψ
    have hψ : (constTimeBlockMatrix Cx d) *ᵥ ψ.1.ofLp = (r : 𝕜) • ψ.1.ofLp := by
      simpa [TB, Matrix.toLpLin_apply] using
        congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp ψ.2)
    obtain ⟨hconst, hCx_eig⟩ :=
      constTime_of_constTimeBlockMatrix_mulVec_eq_smul Cx hd hr_ne ψ.1.ofLp hψ
    refine ⟨⟨WithLp.toLp 2 (fun x ↦ ψ.1.ofLp (⟨0, hd⟩, x)), ?_⟩, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]; ext x; exact congr_fun hCx_eig x
    · ext ⟨t, x⟩; simpa [liftMap, constTimeEmbed_apply] using (hconst t ⟨0, hd⟩ x).symm

/-- Norm scaling under constant-in-time embedding: the squared `ℓ²`-norm scales by `d`. -/
theorem sum_norm_sq_constTimeEmbed (d : ℕ) (φ : ι → 𝕜) :
    ∑ p : Fin d × ι, ‖constTimeEmbed d φ p‖ ^ 2 = (d : ℝ) * ∑ x : ι, ‖φ x‖ ^ 2 := by
  rw [Fintype.sum_prod_type]; simp [Finset.sum_const, nsmul_eq_mul]

end ShortTimeSpectrum

end ShortTimeLimit

section LongTimeCirculantDFT

/-- Harmonic space-time mode at discrete Fourier frequency index `ℓ : ℤ` on `Fin d × ι`, with
entry `(t, x) ↦ exp(2π i ℓ t / d) • ψ x`. -/
def discreteFourierMode {ι : Type*} (d : ℕ) (ℓ : ℤ) (ψ : ι → ℂ) : Fin d × ι → ℂ :=
  fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.1.val : ℂ) / (d : ℂ)) • ψ p.2

theorem discreteFourierMode_def {ι : Type*} (d : ℕ) (ℓ : ℤ) (ψ : ι → ℂ) :
    discreteFourierMode d ℓ ψ =
      fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.1.val : ℂ) / (d : ℂ)) •
        ψ p.2 := by rfl

@[simp]
theorem discreteFourierMode_apply {ι : Type*} (d : ℕ) (ℓ : ℤ) (ψ : ι → ℂ) (p : Fin d × ι) :
    discreteFourierMode d ℓ ψ p =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (p.1.val : ℂ) / (d : ℂ)) * ψ p.2 := by
  simp [discreteFourierMode_def]

private lemma exp_fin_sub_eq_mul {d : ℕ} (hd : 0 < d) (ℓ : ℤ) (t τ : Fin d) :
    Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * ((t - τ : Fin d).val : ℂ) / (d : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (t.val : ℂ) / (d : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Complex.exp_add]
  rcases le_or_gt τ.val t.val with hle | hlt
  · have hsub : (t - τ : Fin d).val = t.val - τ.val := by
      rw [Fin.sub_def]; dsimp only
      rw [show d - τ.val + t.val = d + (t.val - τ.val) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, Nat.cast_sub hle]; congr 1; field_simp [hd_ne]; ring
  · have hsub : (t - τ : Fin d).val = d - τ.val + t.val := by
      rw [Fin.sub_def]; exact Nat.mod_eq_of_lt (by omega)
    have hcast : ((t - τ : Fin d).val : ℂ) = (d : ℂ) - (τ.val : ℂ) + (t.val : ℂ) := by
      rw [hsub, Nat.cast_add, Nat.cast_sub (le_of_lt τ.isLt)]
    have harg : 2 * Real.pi * Complex.I * (ℓ : ℂ) * ((t - τ : Fin d).val : ℂ) / (d : ℂ) =
        (2 * Real.pi * Complex.I * (ℓ : ℂ) * (t.val : ℂ) / (d : ℂ) +
          -2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) +
          (ℓ : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hcast]; field_simp [hd_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Unweighted block-circulant action on a discrete Fourier mode reduces to spatial multiplication
by the discrete cross-spectral density `∑ τ, exp(-2π i ℓ τ / d) • B τ`. -/
theorem blockCirculant_mulVec_discreteFourierMode {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d)
    (B : Fin d → Matrix ι ι ℂ) (ℓ : ℤ) (φ : ι → ℂ) :
    Matrix.blockCirculant B *ᵥ discreteFourierMode d ℓ φ =
      discreteFourierMode d ℓ
        ((∑ τ : Fin d,
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) • B τ) *ᵥ
            φ) := by
  have : NeZero d := ⟨hd.ne'⟩
  ext ⟨t, x₁⟩
  let S : Matrix ι ι ℂ := ∑ τ : Fin d,
    Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) • B τ
  change (Matrix.blockCirculant B *ᵥ discreteFourierMode d ℓ φ) (t, x₁) =
    discreteFourierMode d ℓ (S *ᵥ φ) (t, x₁)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, discreteFourierMode_apply]
  have hreindex : (∑ j : Fin d, ∑ x₂ : ι,
      Matrix.blockCirculant B (t, x₁) (j, x₂) * discreteFourierMode d ℓ φ (j, x₂)) =
      ∑ τ : Fin d, ∑ x₂ : ι,
        Matrix.blockCirculant B (t, x₁) (t - τ, x₂) * discreteFourierMode d ℓ φ (t - τ, x₂) :=
    (Fintype.sum_equiv (Equiv.subLeft t) _ _ fun _ ↦ rfl).symm
  have hS : (S *ᵥ φ) x₁ = ∑ τ : Fin d, ∑ x₂ : ι,
      Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) *
        B τ x₁ x₂ * φ x₂ := by
    simp only [S, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_comm
  rw [hreindex, hS, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  simp only [Matrix.blockCirculant_apply, sub_sub_cancel, discreteFourierMode_apply,
    exp_fin_sub_eq_mul hd ℓ t]
  ring

/-- Weighted block-circulant space-time correlation action on a discrete Fourier mode reduces to
spatial action of the discrete Fourier transform `∑ τ, exp(-2π i ℓ τ / d) • B τ` composed with
the spatial weight `Wx`. -/
theorem blockCirculant_weighted_mulVec_discreteFourierMode {ι : Type*} [Fintype ι] {d : ℕ}
    (hd : 0 < d) (B : Fin d → Matrix ι ι ℂ) (Wx : Matrix ι ι ℂ) (ℓ : ℤ) (ψ : ι → ℂ) :
    (Matrix.blockCirculant B * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Wx)) *ᵥ
        discreteFourierMode d ℓ ψ =
      discreteFourierMode d ℓ
        ((∑ τ : Fin d,
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) • B τ) *ᵥ
            (Wx *ᵥ ψ)) := by
  have hW : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Wx) *ᵥ discreteFourierMode d ℓ ψ =
      discreteFourierMode d ℓ (Wx *ᵥ ψ) := by
    ext ⟨j, x₁⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      discreteFourierMode_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ by ring
    · intro k _ hk; simp [hk.symm]
    · simp
  rw [← Matrix.mulVec_mulVec, hW, blockCirculant_mulVec_discreteFourierMode hd B ℓ (Wx *ᵥ ψ)]

/-- Injectivity of `discreteFourierMode d ℓ` when `0 < d`. -/
theorem discreteFourierMode_injective {ι : Type*} {d : ℕ} (hd : 0 < d) (ℓ : ℤ) :
    Function.Injective (discreteFourierMode d ℓ : (ι → ℂ) → Fin d × ι → ℂ) := by
  intro u v huv; ext x; simpa [discreteFourierMode_apply] using congr_fun huv (⟨0, hd⟩, x)

/-- Discrete periodic/long-time SPOD reduction: for `0 < d`, `discreteFourierMode d ℓ ψ` is an
eigenvector of `(Matrix.blockCirculant B) * (1 ⊗ₖ Wx)` with eigenvalue `ev` if and only if `ψ`
solves the discrete SPOD spatial eigenvalue problem at DFT frequency index `ℓ`. -/
theorem discreteFourierMode_eigenvector_iff {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d)
    (B : Fin d → Matrix ι ι ℂ) (Wx : Matrix ι ι ℂ) (ℓ : ℤ) (ψ : ι → ℂ) (ev : ℂ) :
    (Matrix.blockCirculant B * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Wx)) *ᵥ
        discreteFourierMode d ℓ ψ = ev • discreteFourierMode d ℓ ψ ↔
      (∑ τ : Fin d,
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ : ℂ) * (τ.val : ℂ) / (d : ℂ)) • B τ) *ᵥ
          (Wx *ᵥ ψ) = ev • ψ := by
  have hsmul : ev • discreteFourierMode d ℓ ψ = discreteFourierMode d ℓ (ev • ψ) := by
    ext ⟨t, x⟩; simp only [Pi.smul_apply, discreteFourierMode_apply, smul_eq_mul]; ring
  rw [blockCirculant_weighted_mulVec_discreteFourierMode hd B Wx ℓ ψ, hsmul]
  exact (discreteFourierMode_injective hd ℓ).eq_iff

/-- Norm scaling of `discreteFourierMode`: the squared `ℓ²`-norm over `Fin d × ι` equals `d` times
the spatial squared `ℓ²`-norm. -/
theorem sum_norm_sq_discreteFourierMode {ι : Type*} [Fintype ι] (d : ℕ) (ℓ : ℤ) (ψ : ι → ℂ) :
    ∑ p : Fin d × ι, ‖discreteFourierMode d ℓ ψ p‖ ^ 2 = (d : ℝ) * ∑ x : ι, ‖ψ x‖ ^ 2 := by
  have hexp : ∀ t : Fin d,
      ‖Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (t.val : ℂ) / (d : ℂ))‖ = 1 := fun t ↦ by
    have harg : 2 * Real.pi * Complex.I * (ℓ : ℂ) * (t.val : ℂ) / (d : ℂ) =
        (((2 * Real.pi * (ℓ : ℝ) * (t.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [Fintype.sum_prod_type]
  simp [discreteFourierMode_apply, hexp, Finset.sum_const, nsmul_eq_mul]

end LongTimeCirculantDFT

end Papers.arxiv_2206_08995

end
