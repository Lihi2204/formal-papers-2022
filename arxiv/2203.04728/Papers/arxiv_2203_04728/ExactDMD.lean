module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Martin Horvat, Gregor Kosec,
   "Dynamic mode decomposition as an analysis tool for time-dependent partial differential
   equations", arXiv:2203.04728 (v1), https://arxiv.org/abs/2203.04728 (DOI:
   10.23919/SpliTech55088.2022.9854243). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Exact Dynamic Mode Decomposition, Hankel Delay Stacking, and Mode Power Ordering

This module formalizes under standard Lean axioms the algebraic, spectral, and dynamical-systems
foundations of Exact Dynamic Mode Decomposition (DMD) from Sections I and II of M. Rot, M. Horvat,
and G. Kosec, *Dynamic mode decomposition as an analysis tool for time-dependent partial
differential equations* (`arXiv:2203.04728v1`):

1. **Snapshot matrices, spatial POD permutation invariance, and DMD temporal sensitivity**:
   `snapshotWindow`, `permuteSnapshots`, spatial POD Gram invariance `V * Vᴴ` / `V * Vᵀ` under
   arbitrary snapshot reorderings, and an explicit 3-snapshot real sequence where permuting
   snapshots preserves `V * Vᵀ` while changing `V₁ * V₀.pinv`.
2. **Discrete Koopman linearity and linear state evolution**:
   `discreteKoopmanOp`, iterate compatibility, reduction of finite Koopman-invariant observable
   dictionaries to `IsLinearTrajectory`, matrix-power evolution, shifted snapshot factorization
   `V₁ = A * V₀`, and modal superposition evolution.
3. **DMD eigenvalue frequency, growth/decay, conjugate symmetry, and background modes**:
   `dmdFrequency`, `dmdAngularFrequency`, Nyquist-bounded sampling-interval invariance, Euclidean
   norm characterizations and limits of amplifying, decaying, and neutral modes, conjugate-pair
   symmetry for real matrices, zero-frequency characterization, counterexamples to the unqualified
   background-mode claim, and the periodic / stationary telescoping repair via `snapshotMean`.
4. **Hankel time-delay snapshot stacking**:
   `stackedSnapshotMatrix`, `firstBlockProj`, first-block eigenvector recovery, universal
   standing-wave rank cap `≤ 2`, and Vandermonde rank recovery `= d` for `d` distinct nonzero
   exponential modes sharing a single nonzero spatial profile.
5. **Truncated/compact SVD, Exact DMD, mode power, and Tu amplitudes**:
   `IsTruncatedSVDFactorization`, `IsCompactSVD`, POD Gram eigenmatrix and Moore–Penrose
   pseudoinverse formulas, `reducedDMDMatrix`, `exactDMDOperator`, `exactDMDMode`,
   `exactDMDModeMatrix`, spectral equivalence of nonzero eigenvalues, exact eigenvectors of `A`
   under `(U * Uᴴ) * V₁ = V₁`, `dmdModePower`, `tuAmplitudeMatrix`, projected vs. full snapshot
   reconstruction, and a tall `3 × 2` counterexample when column-space consistency is omitted.

## Main declarations

- Snapshot windows & POD vs. DMD ordering: `snapshotWindow`, `permuteSnapshots`,
  `permuteSnapshots_mul_conjTranspose`, `permuteSnapshots_mul_transpose`,
  `exists_three_snapshots_pod_invariant_dmd_sensitive`.
- Koopman & linear evolution: `discreteKoopmanOp`, `discreteKoopmanOp_iterate_apply`,
  `IsLinearTrajectory`, `isLinearTrajectory_of_koopman_invariant`,
  `IsLinearTrajectory.eq_pow_mulVec`, `IsLinearTrajectory.snapshotWindow_succ`,
  `IsLinearTrajectory.eq_sum_pow_smul_of_eigenvector`.
- Frequency, growth/decay & background modes: `dmdFrequency`, `dmdAngularFrequency`,
  `dmdFrequency_exp_of_nyquist`, `norm_pow_smul_lt_succ_iff`, `norm_pow_succ_smul_lt_iff`,
  `norm_pow_succ_smul_eq_iff`, `dmdFrequency_eq_zero_iff`, `snapshotMean`,
  `IsLinearTrajectory.mulVec_snapshotMean_sub`,
  `IsLinearTrajectory.reducedDMDMatrix_mulVec_snapshotMean_of_periodic`,
  `exists_orthogonal_rotation_nonzero_mean_no_zero_freq`,
  `exists_positive_decaying_nonzero_mean_all_norm_lt_one`.
- Hankel delay stacking: `stackedSnapshotMatrix`, `firstBlockProj`,
  `mulVec_shift_eigenvector_eq_pow_smul`, `ne_zero_iff_firstBlockProj_ne_zero`,
  `rank_stackedSnapshotMatrix_cos_le_two`, `rank_stackedSnapshotMatrix_cos_eq_two`,
  `rank_stackedSnapshotMatrix_sum_pow_eq`.
- SVD, Exact DMD, mode power & Tu amplitudes: `IsTruncatedSVDFactorization`, `IsCompactSVD`,
  `IsCompactSVD.pinv_eq`, `reducedDMDMatrix`, `exactDMDOperator`, `exactDMDMode`,
  `exactDMDModeMatrix`, `exactDMDOperator_eq_mul_pinv`,
  `reducedDMDMatrix_eq_conjTranspose_mul_of_linear`, `exactDMDOperator_mulVec_exactDMDMode`,
  `exists_mulVec_reducedDMDMatrix_iff_exists_mulVec_exactDMDOperator`,
  `mulVec_exactDMDMode_of_consistent`, `dmdModePower`, `tuAmplitudeMatrix`,
  `mul_tuAmplitudeMatrix_eq`,
  `conjTranspose_mul_exactDMDModeMatrix_mul_tuAmplitudeMatrix`,
  `exactDMDModeMatrix_mul_tuAmplitudeMatrix_of_consistent`,
  `exists_tall_compactSVD_inconsistent_not_eigenpair_and_ne`.

## Source correspondence

- Section I (POD permutation invariance vs. DMD temporal ordering):
  `permuteSnapshots`, `permuteSnapshots_mul_conjTranspose`, `permuteSnapshots_mul_transpose`,
  `mulVec_mul_conjTranspose_permuteSnapshots_iff`,
  `exists_three_snapshots_pod_invariant_dmd_sensitive`.
- Section II.A (Eqs. `(1)`, `(2)`, and Section III.C
  background-mode note): `discreteKoopmanOp`, `IsLinearTrajectory`, `dmdFrequency`,
  `dmdAngularFrequency`, `dmdFrequency_exp_of_nyquist`, `norm_pow_smul_lt_succ_iff`,
  `tendsto_norm_pow_smul_atTop`, `norm_pow_succ_smul_lt_iff`, `tendsto_norm_pow_smul_zero`,
  `norm_pow_succ_smul_eq_iff`, `map_ofReal_mulVec_star`, `im_conj_pair_mode_eq_zero`,
  `re_conj_pair_mode_eq`, `dmdFrequency_eq_zero_iff`, `dmdFrequency_neg_one`, `snapshotMean`,
  `IsLinearTrajectory.mulVec_snapshotMean_sub`,
  `IsLinearTrajectory.reducedDMDMatrix_mulVec_snapshotMean_of_periodic`.
- Section II.B (Eqs. `(3)`–`(9)`, SVD, and Exact DMD): `snapshotWindow`,
  `IsLinearTrajectory.snapshotWindow_succ`, `stackedSnapshotMatrix`, `firstBlockProj`,
  `mulVec_shift_eigenvector_eq_pow_smul`, `rank_stackedSnapshotMatrix_cos_le_two`,
  `rank_stackedSnapshotMatrix_sum_pow_eq`, `IsTruncatedSVDFactorization`, `IsCompactSVD`,
  `reducedDMDMatrix`, `exactDMDOperator`, `exactDMDMode`, `exactDMDModeMatrix`,
  `reducedDMDMatrix_eq_conjTranspose_mul_of_linear`, `exactDMDOperator_mulVec_exactDMDMode`,
  `mulVec_exactDMDMode_of_consistent`.
- Section II.C (Eqs. `(10)`–`(13)`, mode power, and Tu amplitudes): `dmdModePower`,
  `dmdModePower_pow_of_norm_eq_one`, `dmdModePower_pow_of_norm_ne_one`, `tuAmplitudeMatrix`,
  `mul_tuAmplitudeMatrix_eq`, `conjTranspose_mul_exactDMDModeMatrix_mul_tuAmplitudeMatrix`,
  `exactDMDModeMatrix_mul_tuAmplitudeMatrix_of_consistent`.

## Formalization Notes

1. **Real eigenvalues and non-zero sample average (Section II.A and Section III.C)**:
   For `\Delta t > 0` and `\lambda \ne 0`, `dmdFrequency lam dt = 0` holds iff `\lambda` is a
   *strictly positive* real (`dmdFrequency_eq_zero_iff`), whereas `\lambda = -1` has Nyquist
   frequency `1 / (2 \Delta t) \ne 0` (`dmdFrequency_neg_one`). Orthogonal `90^\circ` rotation
   windows (`exists_orthogonal_rotation_nonzero_mean_no_zero_freq`) and positive decaying diagonal
   systems (`exists_positive_decaying_nonzero_mean_all_norm_lt_one`) have non-zero sample averages
   without any `\lambda = 1` or unit-modulus zero-frequency mode; the telescoping law
   `A \bar{v} - \bar{v} = N^{-1}(v_N - v_0)` (`IsLinearTrajectory.mulVec_snapshotMean_sub`) yields
   an exact `\lambda = 1` mode when `v_N = v_0` and `\bar{v} \ne 0`.
2. **Delay-stacking rank bound on standing waves (Section II.B)**:
   A single standing wave `v_k(x) = \cos(k \theta) u(x)` has stacked rank `≤ 2` for every `m`
   (`rank_stackedSnapshotMatrix_cos_le_two`) and exact rank `2 < m` for `m \ge 3`, `numCols \ge 2`,
   `\theta = \pi / 2`, and `u \ne 0` (`rank_stackedSnapshotMatrix_cos_eq_two`). Superpositions of
   `d` distinct nonzero exponential modes sharing `u_0 \ne 0` recover full rank `d` when
   `d \le m + 1` and `d \le numCols` (`rank_stackedSnapshotMatrix_sum_pow_eq`).
3. **Exact DMD eigenvectors of `A` and Tu amplitude reconstruction (Sections II.B and II.C)**:
   While nonzero eigenpairs match unconditionally between `\widetilde{A}` and `A_{\mathrm{DMD}}`
   (`exists_mulVec_reducedDMDMatrix_iff_exists_mulVec_exactDMDOperator`), `(U W_{\mathrm{eig}}) B =
   V_0` holds unconditionally (`mul_tuAmplitudeMatrix_eq`), and `U^\dagger (\Phi B) = U^\dagger V_0`
   holds unconditionally (`conjTranspose_mul_exactDMDModeMatrix_mul_tuAmplitudeMatrix`), exact
   eigenvector recovery for `A` (`mulVec_exactDMDMode_of_consistent`) and `\Phi B = V_0`
   (`exactDMDModeMatrix_mul_tuAmplitudeMatrix_of_consistent`) require `(U U^\dagger) V_1 = V_1`
   (`exists_tall_compactSVD_inconsistent_not_eigenpair_and_ne`).
-/

public section

open Filter
open scoped Matrix ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2203_04728

/-! ### 1. Snapshot Matrices, POD Permutation Invariance, and DMD Temporal Sensitivity -/

section SnapshotsAndPermutations

/-- Contiguous `M × n` snapshot window matrix extracted from `v : ℕ → M → 𝕜` starting at index `i`,
with `j`-th column `v (i + j.val)`. -/
@[expose, nolint defsWithUnderscore]
def snapshotWindow {M 𝕜 : Type*} (v : ℕ → M → 𝕜) (i n : ℕ) : Matrix M (Fin n) 𝕜 :=
  Matrix.of fun x j ↦ v (i + j.val) x
theorem snapshotWindow_def {M 𝕜 : Type*} (v : ℕ → M → 𝕜) (i n : ℕ) :
    snapshotWindow v i n = Matrix.of fun x j ↦ v (i + j.val) x := rfl
@[simp, grind =] theorem snapshotWindow_apply {M 𝕜 : Type*} (v : ℕ → M → 𝕜) (i n : ℕ) (x : M)
    (j : Fin n) : snapshotWindow v i n x j = v (i + j.val) x := rfl

/-- Column-reordered snapshot matrix obtained by permuting `J` along `σ : Equiv.Perm J`. -/
@[expose, nolint defsWithUnderscore]
def permuteSnapshots {M J 𝕜 : Type*} (V : Matrix M J 𝕜) (σ : Equiv.Perm J) : Matrix M J 𝕜 :=
  Matrix.of fun x j ↦ V x (σ j)
theorem permuteSnapshots_def {M J 𝕜 : Type*} (V : Matrix M J 𝕜) (σ : Equiv.Perm J) :
    permuteSnapshots V σ = Matrix.of fun x j ↦ V x (σ j) := rfl
@[simp, grind =] theorem permuteSnapshots_apply {M J 𝕜 : Type*} (V : Matrix M J 𝕜)
    (σ : Equiv.Perm J) (x : M) (j : J) : permuteSnapshots V σ x j = V x (σ j) := rfl
@[simp, grind =] theorem permuteSnapshots_refl {M J 𝕜 : Type*} (V : Matrix M J 𝕜) :
    permuteSnapshots V (Equiv.refl J) = V := by ext; rfl
/-- Composing two snapshot permutations reorders columns by `τ.trans σ`. -/
theorem permuteSnapshots_trans {M J 𝕜 : Type*} (V : Matrix M J 𝕜) (σ τ : Equiv.Perm J) :
    permuteSnapshots (permuteSnapshots V σ) τ = permuteSnapshots V (τ.trans σ) := by ext; rfl

/-- **Spatial POD Gram invariance (Hermitian form)**: permuting snapshot columns in any order leaves
the spatial correlation matrix `V * Vᴴ` strictly unchanged. -/
@[simp, grind =] theorem permuteSnapshots_mul_conjTranspose {M J 𝕜 : Type*} [Fintype J] [Semiring 𝕜]
    [StarRing 𝕜] (V : Matrix M J 𝕜) (σ : Equiv.Perm J) :
    permuteSnapshots V σ * (permuteSnapshots V σ)ᴴ = V * Vᴴ := by
  ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permuteSnapshots_apply]
  exact Equiv.sum_comp σ (fun j ↦ V x j * star (V y j))

/-- **Spatial POD Gram invariance (transpose form)**: permuting snapshot columns in any order leaves
`V * Vᵀ` strictly unchanged. -/
@[simp, grind =] theorem permuteSnapshots_mul_transpose {M J 𝕜 : Type*} [Fintype J] [Semiring 𝕜]
    (V : Matrix M J 𝕜) (σ : Equiv.Perm J) :
    permuteSnapshots V σ * (permuteSnapshots V σ)ᵀ = V * Vᵀ := by
  ext x y; simp only [Matrix.mul_apply, Matrix.transpose_apply, permuteSnapshots_apply]
  exact Equiv.sum_comp σ (fun j ↦ V x j * V y j)

/-- Spatial POD eigenpairs `(μ, u)` of `V * Vᴴ` are invariant under arbitrary snapshot
permutations `σ : Equiv.Perm J`. -/
theorem mulVec_mul_conjTranspose_permuteSnapshots_iff {M J 𝕜 : Type*} [Fintype M] [Fintype J]
    [Semiring 𝕜] [StarRing 𝕜] (V : Matrix M J 𝕜) (σ : Equiv.Perm J) (u : M → 𝕜) (μ : 𝕜) :
    (permuteSnapshots V σ * (permuteSnapshots V σ)ᴴ) *ᵥ u = μ • u ↔ (V * Vᴴ) *ᵥ u = μ • u := by
  rw [permuteSnapshots_mul_conjTranspose]

private lemma swapMatrix_pinv :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).pinv = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hSS : S * S = 1 := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [S, Fin.sum_univ_two]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, hSS, Matrix.one_mul]
  exact ⟨rfl, rfl, Matrix.isHermitian_one, Matrix.isHermitian_one⟩

/-- **Temporal sensitivity of DMD vs. permutation invariance of POD**: there exist a concrete
3-snapshot real sequence `v : ℕ → Fin 2 → ℝ`, a snapshot permutation `σ : Equiv.Perm (Fin 3)`, and
the reordered sequence `v'` (`snapshotWindow v' 0 3 = permuteSnapshots (snapshotWindow v 0 3) σ`)
such that the full 3-snapshot spatial POD correlation matrix `V * Vᵀ` is preserved while the exact
least-squares transition operator `V₁ * V₀.pinv` changes. -/
theorem exists_three_snapshots_pod_invariant_dmd_sensitive :
    ∃ (v v' : ℕ → Fin 2 → ℝ) (σ : Equiv.Perm (Fin 3)),
      snapshotWindow v' 0 3 = permuteSnapshots (snapshotWindow v 0 3) σ ∧
      snapshotWindow v' 0 3 * (snapshotWindow v' 0 3)ᵀ =
        snapshotWindow v 0 3 * (snapshotWindow v 0 3)ᵀ ∧
      snapshotWindow v' 1 2 * (snapshotWindow v' 0 2).pinv ≠
        snapshotWindow v 1 2 * (snapshotWindow v 0 2).pinv := by
  let v : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1, 0] else if k = 1 then ![0, 1] else ![-1, 0]
  let v' : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![0, 1] else if k = 1 then ![1, 0] else ![-1, 0]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hperm : snapshotWindow v' 0 3 = permuteSnapshots (snapshotWindow v 0 3) σ := by
    ext x j; fin_cases x <;> fin_cases j <;>
      simp [snapshotWindow_apply, permuteSnapshots_apply, hσ0, hσ1, hσ2, v, v']
  refine ⟨v, v', σ, hperm, by rw [hperm, permuteSnapshots_mul_transpose], ?_⟩
  have hV₀ : snapshotWindow v 0 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext x j; fin_cases x <;> fin_cases j <;> simp [snapshotWindow_apply, v]
  have hV'₀ : snapshotWindow v' 0 2 = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
    ext x j; fin_cases x <;> fin_cases j <;> simp [snapshotWindow_apply, v']
  rw [hV₀, Matrix.pinv_one, Matrix.mul_one, hV'₀, swapMatrix_pinv]
  intro heq
  have h10 := congr_fun (congr_fun heq 1) 0
  rw [Matrix.mul_apply] at h10
  simp [snapshotWindow_apply, Fin.sum_univ_two, v, v'] at h10

end SnapshotsAndPermutations

/-! ### 2. Discrete Koopman Linearity and Linear State Evolution -/

section KoopmanAndLinearTrajectory

/-- Discrete-time Koopman composition operator `(discreteKoopmanOp F g) x = g (F x)` induced by a
state-space map `F : X → X`, bundled as a `𝕜`-linear endomorphism on observables `X → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def discreteKoopmanOp {X 𝕜 : Type*} [Semiring 𝕜] (F : X → X) : (X → 𝕜) →ₗ[𝕜] (X → 𝕜) where
  toFun g x := g (F x); map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem discreteKoopmanOp_def {X 𝕜 : Type*} [Semiring 𝕜] (F : X → X) (g : X → 𝕜) :
    discreteKoopmanOp F g = fun x ↦ g (F x) := rfl
@[simp, grind =] theorem discreteKoopmanOp_apply {X 𝕜 : Type*} [Semiring 𝕜] (F : X → X)
    (g : X → 𝕜) (x : X) : discreteKoopmanOp F g x = g (F x) := rfl

/-- Iterating the linear Koopman operator `k` times evaluates observables along the `k`-th iterate
of the underlying nonlinear state map `F`. -/
@[simp, grind =] theorem discreteKoopmanOp_iterate_apply {X 𝕜 : Type*} [Semiring 𝕜] (F : X → X)
    (k : ℕ) (g : X → 𝕜) (x : X) : (discreteKoopmanOp F)^[k] g x = g (F^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', discreteKoopmanOp_apply, ih, ← Function.iterate_succ_apply]

/-- Predicate asserting that a discrete-time vector sequence `v : ℕ → M → 𝕜` evolves by fixed
matrix multiplication `v (i + 1) = A *ᵥ v i` for every `i : ℕ`. -/
@[nolint defsWithUnderscore]
def IsLinearTrajectory {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜]
    (A : Matrix M M 𝕜) (v : ℕ → M → 𝕜) : Prop := ∀ i : ℕ, v (i + 1) = A *ᵥ v i
theorem isLinearTrajectory_def {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜]
    (A : Matrix M M 𝕜) (v : ℕ → M → 𝕜) :
    IsLinearTrajectory A v ↔ ∀ i : ℕ, v (i + 1) = A *ᵥ v i := Iff.rfl
@[simp, grind =] theorem isLinearTrajectory_iff {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜]
    {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} :
    IsLinearTrajectory A v ↔ ∀ i : ℕ, v (i + 1) = A *ᵥ v i := Iff.rfl

/-- **Finite Koopman-invariant dictionary reduction**: if a finite observable dictionary
`ψ : M → X → 𝕜` spans a `discreteKoopmanOp F`-invariant subspace with representation matrix `A`,
then evaluating `ψ` along any orbit `k ↦ F^[k] x₀` yields a linear trajectory `v_{k+1} = A v_k`. -/
theorem isLinearTrajectory_of_koopman_invariant {X M 𝕜 : Type*} [Fintype M] [Semiring 𝕜]
    (F : X → X) (ψ : M → X → 𝕜) (A : Matrix M M 𝕜)
    (hinv : ∀ (x : X) (i : M), discreteKoopmanOp F (ψ i) x = ∑ j : M, A i j * ψ j x) (x₀ : X) :
    IsLinearTrajectory A (fun k i ↦ ψ i (F^[k] x₀)) := by
  intro k; ext i
  have hi := hinv (F^[k] x₀) i
  rw [discreteKoopmanOp_apply] at hi
  dsimp only
  rw [Function.iterate_succ_apply', hi, Matrix.mulVec, dotProduct]

/-- Closed-form matrix-power formula `v k = (A ^ k) *ᵥ v 0` for any linear trajectory. -/
theorem IsLinearTrajectory.eq_pow_mulVec {M 𝕜 : Type*} [Fintype M] [DecidableEq M] [Semiring 𝕜]
    {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} (h : IsLinearTrajectory A v) (k : ℕ) :
    v k = (A ^ k) *ᵥ v 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [h k, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Time-shifted snapshot factorization `snapshotWindow v (i + 1) n = A * snapshotWindow v i n`
for a linear trajectory `v`. -/
theorem IsLinearTrajectory.snapshotWindow_succ {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜]
    {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} (h : IsLinearTrajectory A v) (i n : ℕ) :
    snapshotWindow v (i + 1) n = A * snapshotWindow v i n := by
  ext x j
  have hstep := congr_fun (h (i + j.val)) x
  rw [snapshotWindow_apply, show i + 1 + j.val = i + j.val + 1 by omega, hstep,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rfl

/-- Base-window snapshot factorization `snapshotWindow v 1 n = A * snapshotWindow v 0 n`. -/
theorem IsLinearTrajectory.snapshotWindow_one {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜]
    {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} (h : IsLinearTrajectory A v) (n : ℕ) :
    snapshotWindow v 1 n = A * snapshotWindow v 0 n :=
  h.snapshotWindow_succ 0 n

/-- **Modal superposition evolution**: if `v` is a linear trajectory for `A` whose initial state
`v 0` expands in eigenvectors `φ r` (`A *ᵥ φ r = lam r • φ r`) with amplitudes `b r`, then
`v k = ∑ r, (b r * lam r ^ k) • φ r` for all `k : ℕ`. -/
theorem IsLinearTrajectory.eq_sum_pow_smul_of_eigenvector {M R 𝕜 : Type*} [Fintype M] [Fintype R]
    [CommSemiring 𝕜] {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} (h : IsLinearTrajectory A v)
    {φ : R → M → 𝕜} {lam b : R → 𝕜} (hv₀ : v 0 = ∑ r : R, b r • φ r)
    (heig : ∀ r : R, A *ᵥ φ r = lam r • φ r) (k : ℕ) :
    v k = ∑ r : R, (b r * lam r ^ k) • φ r := by
  induction k with
  | zero => simpa only [pow_zero, mul_one] using hv₀
  | succ k ih =>
    rw [h k, ih]
    change A.mulVecLin (∑ r : R, (b r * lam r ^ k) • φ r) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [LinearMap.map_smul, Matrix.mulVecLin_apply, heig r, smul_smul, pow_succ, mul_assoc]

end KoopmanAndLinearTrajectory

/-! ### 3. DMD Eigenvalue Frequency, Growth/Decay, Conjugate Pairs, and Background Modes -/

section FrequencyAndModes

/-- Cyclic oscillation frequency `\nu = \arg(\lambda) / (2 \pi \Delta t)` associated with a complex
DMD eigenvalue `lam : ℂ` at uniform sampling interval `dt : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdFrequency (lam : ℂ) (dt : ℝ) : ℝ := Complex.arg lam / (2 * Real.pi * dt)
theorem dmdFrequency_def (lam : ℂ) (dt : ℝ) :
    dmdFrequency lam dt = Complex.arg lam / (2 * Real.pi * dt) := rfl
@[simp, grind =] theorem dmdFrequency_one_left (dt : ℝ) : dmdFrequency 1 dt = 0 := by
  simp [dmdFrequency_def]

/-- Angular frequency `\omega = \arg(\lambda) / \Delta t` associated with a complex DMD eigenvalue
`lam : ℂ` at uniform sampling interval `dt : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdAngularFrequency (lam : ℂ) (dt : ℝ) : ℝ := Complex.arg lam / dt
theorem dmdAngularFrequency_def (lam : ℂ) (dt : ℝ) :
    dmdAngularFrequency lam dt = Complex.arg lam / dt := rfl
@[simp, grind =] theorem dmdAngularFrequency_one_left (dt : ℝ) : dmdAngularFrequency 1 dt = 0 := by
  simp [dmdAngularFrequency_def]

/-- Angular frequency equals `2π` times cyclic frequency (`ω = 2π ν`). -/
theorem dmdAngularFrequency_eq_two_pi_mul_dmdFrequency (lam : ℂ) (dt : ℝ) :
    dmdAngularFrequency lam dt = 2 * Real.pi * dmdFrequency lam dt := by
  rw [dmdAngularFrequency_def, dmdFrequency_def, ← mul_div_assoc]
  exact (mul_div_mul_left (Complex.arg lam) dt Real.two_pi_pos.ne').symm

/-- **Sampling-interval invariance below the Nyquist limit**: for a continuous-time eigenvalue
`\mu + i (2 \pi \nu)` sampled at interval `dt > 0` with `-1 < 2 * ν * dt` and `2 * ν * dt ≤ 1`,
`dmdFrequency` recovers `ν` independently of `dt` and the growth rate `μ`. -/
theorem dmdFrequency_exp_of_nyquist {μ ν dt : ℝ} (hdt : 0 < dt)
    (hlow : -1 < 2 * ν * dt) (hhigh : 2 * ν * dt ≤ 1) :
    dmdFrequency (Complex.exp (((μ : ℂ) + Complex.I * (2 * Real.pi * ν)) * (dt : ℂ))) dt = ν := by
  set z : ℂ := ((μ : ℂ) + Complex.I * (2 * Real.pi * ν)) * (dt : ℂ)
  have hzim : z.im = 2 * Real.pi * ν * dt := by simp [z, Complex.mul_im, Complex.add_im]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -Real.pi < z.im := by rw [hzim]; nlinarith
  have h2 : z.im ≤ Real.pi := by rw [hzim]; nlinarith
  have harg : Complex.arg (Complex.exp z) = 2 * Real.pi * ν * dt := by
    rw [← Complex.log_im, Complex.log_exp h1 h2, hzim]
  have h2pi_dt : 2 * Real.pi * dt ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hdt.ne'
  rw [dmdFrequency_def, harg]
  calc 2 * Real.pi * ν * dt / (2 * Real.pi * dt)
      = ν * (2 * Real.pi * dt) / (2 * Real.pi * dt) := by ring
    _ = ν := mul_div_cancel_right₀ ν h2pi_dt

/-- **Amplifying mode norm characterization**: for any nonzero spatial mode `φ` and step `k : ℕ`,
`‖(lam ^ k) • φ‖ < ‖(lam ^ (k + 1)) • φ‖` if and only if `1 < ‖lam‖`. -/
theorem norm_pow_smul_lt_succ_iff {M : Type*} [Fintype M] {φ : EuclideanSpace ℂ M} (hφ : φ ≠ 0)
    (lam : ℂ) (k : ℕ) :
    ‖(lam ^ k) • φ‖ < ‖(lam ^ (k + 1)) • φ‖ ↔ 1 < ‖lam‖ := by
  have hφpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  rw [norm_smul, norm_smul, norm_pow, norm_pow, pow_succ, mul_lt_mul_iff_left₀ hφpos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle; push Not at hle
    linarith [mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg lam) k)]
  · simpa only [mul_one] using mul_lt_mul_of_pos_left h (pow_pos (lt_trans zero_lt_one h) k)

/-- When `1 < ‖lam‖` and `φ ≠ 0`, the modal norm `‖(lam ^ k) • φ‖` diverges to `+∞` as `k → ∞`. -/
theorem tendsto_norm_pow_smul_atTop {M : Type*} [Fintype M] {φ : EuclideanSpace ℂ M} (hφ : φ ≠ 0)
    {lam : ℂ} (hlam : 1 < ‖lam‖) :
    Tendsto (fun k : ℕ ↦ ‖(lam ^ k) • φ‖) atTop atTop := by
  have heq : (fun k : ℕ ↦ ‖(lam ^ k) • φ‖) = fun k : ℕ ↦ ‖lam‖ ^ k * ‖φ‖ := by
    ext k; rw [norm_smul, norm_pow]
  rw [heq]; exact (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const (norm_pos_iff.mpr hφ)

/-- **Decaying mode norm characterization**: for any nonzero spatial mode `φ`, nonzero eigenvalue
`lam ≠ 0`, and step `k : ℕ`, `‖(lam ^ (k + 1)) • φ‖ < ‖(lam ^ k) • φ‖` if and only if
`‖lam‖ < 1`. -/
theorem norm_pow_succ_smul_lt_iff {M : Type*} [Fintype M] {φ : EuclideanSpace ℂ M} (hφ : φ ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 0) (k : ℕ) :
    ‖(lam ^ (k + 1)) • φ‖ < ‖(lam ^ k) • φ‖ ↔ ‖lam‖ < 1 := by
  have hφpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hkpos : 0 < ‖lam‖ ^ k := pow_pos (norm_pos_iff.mpr hlam) k
  rw [norm_smul, norm_smul, norm_pow, norm_pow, pow_succ, mul_lt_mul_iff_left₀ hφpos,
    ← mul_one (‖lam‖ ^ k), mul_assoc, one_mul, mul_lt_mul_iff_right₀ hkpos]

/-- When `‖lam‖ < 1`, the modal norm `‖(lam ^ k) • φ‖` converges to `0` as `k → ∞`. -/
theorem tendsto_norm_pow_smul_zero {M : Type*} [Fintype M] (φ : EuclideanSpace ℂ M)
    {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Tendsto (fun k : ℕ ↦ ‖(lam ^ k) • φ‖) atTop (nhds 0) := by
  have heq : (fun k : ℕ ↦ ‖(lam ^ k) • φ‖) = fun k : ℕ ↦ ‖lam‖ ^ k * ‖φ‖ := by
    ext k; rw [norm_smul, norm_pow]
  rw [heq, ← zero_mul ‖φ‖]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam).mul_const ‖φ‖

/-- **Neutral mode norm characterization**: for any nonzero spatial mode `φ`, nonzero eigenvalue
`lam ≠ 0`, and step `k : ℕ`, `‖(lam ^ (k + 1)) • φ‖ = ‖(lam ^ k) • φ‖` if and only if
`‖lam‖ = 1`. -/
theorem norm_pow_succ_smul_eq_iff {M : Type*} [Fintype M] {φ : EuclideanSpace ℂ M} (hφ : φ ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 0) (k : ℕ) :
    ‖(lam ^ (k + 1)) • φ‖ = ‖(lam ^ k) • φ‖ ↔ ‖lam‖ = 1 := by
  have hφne : ‖φ‖ ≠ 0 := norm_ne_zero_iff.mpr hφ
  have hkne : ‖lam‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hlam)
  rw [norm_smul, norm_smul, norm_pow, norm_pow, pow_succ, mul_left_inj' hφne, mul_eq_left₀ hkne]

/-- **Conjugate eigenpair symmetry for real state matrices**: if `(lam, φ)` is a complex eigenpair
of a real matrix `A : Matrix M M ℝ` lifted to `ℂ`, then `(star lam, star φ)` is also an eigenpair
of `A.map Complex.ofReal`. -/
theorem map_ofReal_mulVec_star {M : Type*} [Fintype M] {A : Matrix M M ℝ} {φ : M → ℂ} {lam : ℂ}
    (heig : (A.map Complex.ofReal) *ᵥ φ = lam • φ) :
    (A.map Complex.ofReal) *ᵥ star φ = star lam • star φ := by
  ext x; have hx := congrArg (starRingEnd ℂ) (congr_fun heig x)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, RCLike.star_def] using hx

/-- Superposing a complex mode `(b, lam, φ)` with its complex conjugate `(star b, star lam, star φ)`
produces a point-wise real-valued signal (imaginary part identically zero). -/
@[grind =] theorem im_conj_pair_mode_eq_zero {M : Type*} (b lam : ℂ) (φ : M → ℂ) (k : ℕ)
    (x : M) : (((b * lam ^ k) • φ + (star b * (star lam) ^ k) • star φ) x).im = 0 := by
  set z : ℂ := b * lam ^ k * φ x
  have hz : ((b * lam ^ k) • φ + (star b * (star lam) ^ k) • star φ) x =
      z + (starRingEnd ℂ) z := by
    simp [z, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, RCLike.star_def]
  rw [hz, Complex.add_im, Complex.conj_im, add_neg_cancel]

/-- Closed-form real part of a complex-conjugate mode pair:
`(((b * lam ^ k) • φ + (star b * (star lam) ^ k) • star φ) x).re = 2 * ((b * lam ^ k) * φ x).re`.
-/
@[grind =] theorem re_conj_pair_mode_eq {M : Type*} (b lam : ℂ) (φ : M → ℂ) (k : ℕ) (x : M) :
    (((b * lam ^ k) • φ + (star b * (star lam) ^ k) • star φ) x).re =
      2 * ((b * lam ^ k) * φ x).re := by
  set z : ℂ := b * lam ^ k * φ x
  have hz : ((b * lam ^ k) • φ + (star b * (star lam) ^ k) • star φ) x =
      z + (starRingEnd ℂ) z := by
    simp [z, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, RCLike.star_def]
  rw [hz, Complex.add_re, Complex.conj_re, two_mul]

/-- **Sharp zero-frequency characterization**: for `0 < dt` and `lam ≠ 0`, `dmdFrequency lam dt = 0`
if and only if `lam` is a *strictly positive* real number (`lam.im = 0 ∧ 0 < lam.re`). -/
theorem dmdFrequency_eq_zero_iff {lam : ℂ} {dt : ℝ} (hdt : 0 < dt) (hlam : lam ≠ 0) :
    dmdFrequency lam dt = 0 ↔ lam.im = 0 ∧ 0 < lam.re := by
  have h2pi_dt : 2 * Real.pi * dt ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hdt.ne'
  rw [dmdFrequency_def, div_eq_zero_iff, or_iff_left h2pi_dt, Complex.arg_eq_zero_iff]
  refine ⟨fun ⟨hre, him⟩ ↦ ⟨him, lt_of_le_of_ne hre fun hre0 ↦ hlam ?_⟩,
    fun ⟨him, hre⟩ ↦ ⟨hre.le, him⟩⟩
  exact Complex.ext hre0.symm him

/-- **Negative real Nyquist mode**: `lam = -1` is real (`(-1 : ℂ).im = 0`) yet has nonzero Nyquist
frequency `dmdFrequency (-1) dt = 1 / (2 * dt) ≠ 0` for every `0 < dt`. -/
theorem dmdFrequency_neg_one {dt : ℝ} (hdt : 0 < dt) :
    (-1 : ℂ).im = 0 ∧ dmdFrequency (-1 : ℂ) dt = 1 / (2 * dt) ∧ dmdFrequency (-1 : ℂ) dt ≠ 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [dmdFrequency_def, Complex.arg_neg_one]
    calc Real.pi / (2 * Real.pi * dt) = Real.pi / (Real.pi * (2 * dt)) := by ring
      _ = 1 / (2 * dt) := by rw [div_mul_eq_div_mul_one_div, div_self Real.pi_pos.ne', one_mul]
  · rw [dmdFrequency_def, Complex.arg_neg_one]
    exact div_ne_zero Real.pi_pos.ne' (mul_ne_zero Real.two_pi_pos.ne' hdt.ne')

/-- Temporal sample mean `N⁻¹ • ∑ j ∈ Finset.range N, v j` of the first `N` snapshots of a
trajectory `v : ℕ → M → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def snapshotMean {M 𝕜 : Type*} [DivisionSemiring 𝕜] (v : ℕ → M → 𝕜) (N : ℕ) :
    M → 𝕜 := (N : 𝕜)⁻¹ • ∑ j ∈ Finset.range N, v j
theorem snapshotMean_def {M 𝕜 : Type*} [DivisionSemiring 𝕜] (v : ℕ → M → 𝕜) (N : ℕ) :
    snapshotMean v N = (N : 𝕜)⁻¹ • ∑ j ∈ Finset.range N, v j := rfl
@[simp, grind =] theorem snapshotMean_apply {M 𝕜 : Type*} [DivisionSemiring 𝕜] (v : ℕ → M → 𝕜)
    (N : ℕ) (x : M) : snapshotMean v N x = (N : 𝕜)⁻¹ * ∑ j ∈ Finset.range N, v j x := by
  simp [snapshotMean_def]
@[simp, grind =] theorem snapshotMean_zero {M 𝕜 : Type*} [DivisionSemiring 𝕜] (v : ℕ → M → 𝕜) :
    snapshotMean v 0 = 0 := by simp [snapshotMean_def]

/-- Matrix-vector representation `snapshotMean v N = snapshotWindow v 0 N *ᵥ (fun _ ↦ (N : 𝕜)⁻¹)`.
-/
theorem snapshotWindow_mulVec_const_eq_snapshotMean {M 𝕜 : Type*} [Field 𝕜]
    (v : ℕ → M → 𝕜) (N : ℕ) :
    snapshotWindow v 0 N *ᵥ (fun _ : Fin N ↦ (N : 𝕜)⁻¹) = snapshotMean v N := by
  ext x; simp only [Matrix.mulVec, dotProduct, snapshotWindow_apply, zero_add, snapshotMean_apply]
  rw [← Finset.sum_mul, mul_comm, Fin.sum_univ_eq_sum_range (fun j ↦ v j x) N]

/-- **Telescoping residual identity for the snapshot mean**: along any linear trajectory
`v_{j+1} = A v_j`, one has `A *ᵥ snapshotMean v N - snapshotMean v N = (N : 𝕜)⁻¹ • (v N - v 0)`. -/
theorem IsLinearTrajectory.mulVec_snapshotMean_sub {M 𝕜 : Type*} [Fintype M] [Field 𝕜]
    {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} (h : IsLinearTrajectory A v) (N : ℕ) :
    A *ᵥ snapshotMean v N - snapshotMean v N = (N : 𝕜)⁻¹ • (v N - v 0) := by
  have hsum : A *ᵥ (∑ j ∈ Finset.range N, v j) - ∑ j ∈ Finset.range N, v j = v N - v 0 := by
    change A.mulVecLin (∑ j ∈ Finset.range N, v j) - ∑ j ∈ Finset.range N, v j = v N - v 0
    rw [map_sum, ← Finset.sum_sub_distrib]
    have hcongr : ∑ j ∈ Finset.range N, (A.mulVecLin (v j) - v j) =
        ∑ j ∈ Finset.range N, (v (j + 1) - v j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVecLin_apply, h j]
    rw [hcongr, Finset.sum_range_sub]
  rw [snapshotMean_def, Matrix.mulVec_smul, ← smul_sub, hsum]

/-- **Periodic / stationary background-mode theorem**: if `v` is a linear trajectory with
`v N = v 0`, then `snapshotMean v N` satisfies `A *ᵥ snapshotMean v N = snapshotMean v N` (and so
is a nonzero `lam = 1` eigenvector whenever `snapshotMean v N ≠ 0`). -/
theorem IsLinearTrajectory.mulVec_snapshotMean_of_periodic {M 𝕜 : Type*} [Fintype M] [Field 𝕜]
    {A : Matrix M M 𝕜} {v : ℕ → M → 𝕜} (h : IsLinearTrajectory A v) {N : ℕ} (hper : v N = v 0) :
    A *ᵥ snapshotMean v N = snapshotMean v N := by
  have hsub := h.mulVec_snapshotMean_sub N
  rwa [hper, sub_self, smul_zero, sub_eq_zero] at hsub

end FrequencyAndModes

/-! ### 4. Hankel Time-Delay Snapshot Stacking and Rank Bounds -/

section HankelDelayStacking

/-- Hankel time-delay stacked snapshot matrix of depth `m + 1` and `numCols` columns starting at
snapshot index `i : ℕ`, indexed by `(r, x) : Fin (m + 1) × M` and `j : Fin numCols`. -/
@[expose, nolint defsWithUnderscore]
def stackedSnapshotMatrix {M 𝕜 : Type*} (v : ℕ → M → 𝕜) (i m numCols : ℕ) :
    Matrix (Fin (m + 1) × M) (Fin numCols) 𝕜 := Matrix.of fun p j ↦ v (i + p.1.val + j.val) p.2
theorem stackedSnapshotMatrix_def {M 𝕜 : Type*} (v : ℕ → M → 𝕜) (i m numCols : ℕ) :
    stackedSnapshotMatrix v i m numCols = Matrix.of fun p j ↦ v (i + p.1.val + j.val) p.2 := rfl
@[simp, grind =] theorem stackedSnapshotMatrix_apply {M 𝕜 : Type*} (v : ℕ → M → 𝕜)
    (i m numCols : ℕ) (p : Fin (m + 1) × M) (j : Fin numCols) :
    stackedSnapshotMatrix v i m numCols p j = v (i + p.1.val + j.val) p.2 := rfl

/-- Linear projection extracting the leading spatial block `(0, ·) : M → 𝕜` from a delay-stacked
vector `Fin (m + 1) × M → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def firstBlockProj {M 𝕜 : Type*} [Semiring 𝕜] {m : ℕ} :
    (Fin (m + 1) × M → 𝕜) →ₗ[𝕜] (M → 𝕜) where
  toFun w x := w (0, x); map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem firstBlockProj_def {M 𝕜 : Type*} [Semiring 𝕜] {m : ℕ} (w : Fin (m + 1) × M → 𝕜) :
    firstBlockProj w = fun x ↦ w (0, x) := rfl
@[simp, grind =] theorem firstBlockProj_apply {M 𝕜 : Type*} [Semiring 𝕜] {m : ℕ}
    (w : Fin (m + 1) × M → 𝕜) (x : M) : firstBlockProj w x = w (0, x) := rfl

/-- **First-`M`-entries eigenvector recovery**: for any delay-coordinate transition matrix `Â`
satisfying `(Â *ᵥ w) (r.castSucc, x) = w (r.succ, x)` on the first `m` blocks, every eigenvector
`Â *ᵥ φ = lam • φ` has `r`-th block `φ (r, x) = lam ^ r.val * firstBlockProj φ x`. -/
theorem mulVec_shift_eigenvector_eq_pow_smul {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜] {m : ℕ}
    {Â : Matrix (Fin (m + 1) × M) (Fin (m + 1) × M) 𝕜} {φ : Fin (m + 1) × M → 𝕜} {lam : 𝕜}
    (hshift : ∀ (r : Fin m) (x : M) (w : Fin (m + 1) × M → 𝕜),
      (Â *ᵥ w) (r.castSucc, x) = w (r.succ, x))
    (heig : Â *ᵥ φ = lam • φ) (r : Fin (m + 1)) (x : M) :
    φ (r, x) = lam ^ r.val * firstBlockProj φ x := by
  induction r using Fin.induction with
  | zero => simp [firstBlockProj_apply]
  | succ s ih =>
    have hs := (hshift s x φ).symm
    rw [heig, Pi.smul_apply, smul_eq_mul, ih, Fin.val_castSucc] at hs
    rw [hs, Fin.val_succ, pow_succ', mul_assoc]

/-- A delay-stacked eigenvector `φ` of a block-shift transition matrix `Â` is nonzero if and only
if its leading `M`-entry projection `firstBlockProj φ` is nonzero. -/
theorem ne_zero_iff_firstBlockProj_ne_zero {M 𝕜 : Type*} [Fintype M] [Semiring 𝕜] {m : ℕ}
    {Â : Matrix (Fin (m + 1) × M) (Fin (m + 1) × M) 𝕜} {φ : Fin (m + 1) × M → 𝕜} {lam : 𝕜}
    (hshift : ∀ (r : Fin m) (x : M) (w : Fin (m + 1) × M → 𝕜),
      (Â *ᵥ w) (r.castSucc, x) = w (r.succ, x))
    (heig : Â *ᵥ φ = lam • φ) :
    φ ≠ 0 ↔ firstBlockProj φ ≠ 0 := by
  refine ⟨fun hne h0 ↦ hne ?_, fun hne h0 ↦ hne (by rw [h0, map_zero])⟩
  ext ⟨r, x⟩
  rw [mulVec_shift_eigenvector_eq_pow_smul hshift heig r x, h0, Pi.zero_apply, mul_zero,
    Pi.zero_apply]

/-- Unstacked snapshots of a single standing wave `v_k(x) = \cos(k \theta) u(x)` have rank `≤ 1`.
-/
theorem rank_snapshotWindow_cos_le_one {M : Type*} (u : M → ℝ) (θ : ℝ) (i numCols : ℕ) :
    (snapshotWindow (fun k x ↦ Real.cos ((k : ℝ) * θ) * u x) i numCols).rank ≤ 1 := by
  let L₀ : Matrix M (Fin 1) ℝ := Matrix.of fun x _ ↦ u x
  let R₀ : Matrix (Fin 1) (Fin numCols) ℝ :=
    Matrix.of fun _ j ↦ Real.cos (((i + j.val : ℕ) : ℝ) * θ)
  have hfac : snapshotWindow (fun k x ↦ Real.cos ((k : ℝ) * θ) * u x) i numCols = L₀ * R₀ := by
    ext x j
    rw [snapshotWindow_apply, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [L₀, R₀, Matrix.of_apply, mul_comm]
  rw [hfac]
  exact (Matrix.rank_mul_le_left L₀ R₀).trans (L₀.rank_le_card_width.trans (by simp))

/-- **Standing-wave delay-stacking rank bound**: for a single standing wave
`v_k(x) = \cos(k \theta) u(x)`, Hankel time-delay stacking starting at index `i` has rank `≤ 2`
for *every* stacking depth `m` and column count `numCols`. -/
theorem rank_stackedSnapshotMatrix_cos_le_two {M : Type*} (u : M → ℝ) (θ : ℝ)
    (i m numCols : ℕ) :
    (stackedSnapshotMatrix (fun k x ↦ Real.cos ((k : ℝ) * θ) * u x) i m numCols).rank ≤ 2 := by
  let L : Matrix (Fin (m + 1) × M) (Fin 2) ℝ := Matrix.of fun p c ↦
    if c = 0 then Real.cos ((p.1.val : ℝ) * θ) * u p.2
    else -Real.sin ((p.1.val : ℝ) * θ) * u p.2
  let R : Matrix (Fin 2) (Fin numCols) ℝ := Matrix.of fun c j ↦
    if c = 0 then Real.cos (((i + j.val : ℕ) : ℝ) * θ)
    else Real.sin (((i + j.val : ℕ) : ℝ) * θ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfac : stackedSnapshotMatrix (fun k x ↦ Real.cos ((k : ℝ) * θ) * u x) i m numCols =
      L * R := by
    ext p j
    rw [stackedSnapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [L, R, Matrix.of_apply, Fin.isValue, h10, ↓reduceIte]
    have hang : ((i + p.1.val + j.val : ℕ) : ℝ) * θ =
        (p.1.val : ℝ) * θ + ((i + j.val : ℕ) : ℝ) * θ := by push_cast; ring
    rw [hang, Real.cos_add]; ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans (by simp))

/-- **Exact standing-wave delay-stacking rank two**: for any nonzero spatial profile `u ≠ 0`,
frequency `θ = π / 2`, stacking depth `m ≥ 3`, and `numCols ≥ 2`, the unstacked snapshot window has
rank `≤ 1` while `stackedSnapshotMatrix` has exact rank `2 < m`. -/
theorem rank_stackedSnapshotMatrix_cos_eq_two {M : Type*} {u : M → ℝ} (hu : u ≠ 0)
    {m numCols : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ numCols) :
    (snapshotWindow (fun k x ↦ Real.cos ((k : ℝ) * (Real.pi / 2)) * u x) 0 numCols).rank ≤ 1 ∧
      (stackedSnapshotMatrix
        (fun k x ↦ Real.cos ((k : ℝ) * (Real.pi / 2)) * u x) 0 m numCols).rank = 2 ∧
      (stackedSnapshotMatrix
        (fun k x ↦ Real.cos ((k : ℝ) * (Real.pi / 2)) * u x) 0 m numCols).rank < m := by
  have hle1 := rank_snapshotWindow_cos_le_one u (Real.pi / 2) 0 numCols
  set S := stackedSnapshotMatrix (fun k x ↦ Real.cos ((k : ℝ) * (Real.pi / 2)) * u x) 0 m numCols
  have hle2 : S.rank ≤ 2 := rank_stackedSnapshotMatrix_cos_le_two u (Real.pi / 2) 0 m numCols
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
  let r₀ : Fin (m + 1) := ⟨0, by omega⟩
  let r₁ : Fin (m + 1) := ⟨1, by omega⟩
  let j₀ : Fin numCols := ⟨0, by omega⟩
  let j₁ : Fin numCols := ⟨1, by omega⟩
  let P_col : Matrix (Fin numCols) (Fin 2) ℝ := Matrix.of fun j b ↦
    if b = 0 then (if j = j₀ then 1 else 0) else (if j = j₁ then 1 else 0)
  have hinj : Function.Injective (S * P_col).mulVec := by
    intro y z hyz
    have hsub : (S * P_col) *ᵥ (y - z) = 0 := by rw [Matrix.mulVec_sub, hyz, sub_self]
    have hcol : ∀ p, (S * P_col) p 0 = S p j₀ ∧ (S * P_col) p 1 = S p j₁ := fun p ↦ by
      refine ⟨?_, ?_⟩ <;> simp [P_col, Matrix.mul_apply]
    have hr0 := congr_fun hsub (r₀, x₀)
    have hr1 := congr_fun hsub (r₁, x₀)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, (hcol _).1, (hcol _).2,
      S, stackedSnapshotMatrix_apply, r₀, r₁, j₀, j₁, Pi.sub_apply, Pi.zero_apply] at hr0 hr1
    have htwo : (((0 + 1 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = Real.pi := by push_cast; ring
    simp only [Nat.add_zero, Nat.zero_add, Nat.cast_zero, zero_mul, Real.cos_zero, one_mul,
      Nat.cast_one, Real.cos_pi_div_two, htwo, Real.cos_pi] at hr0 hr1
    have hd0 : y 0 - z 0 = 0 := by
      rw [add_zero] at hr0
      exact (mul_eq_zero.mp hr0).resolve_left hx₀
    have hd1 : y 1 - z 1 = 0 := by
      rw [zero_add, neg_one_mul, neg_mul] at hr1
      exact (mul_eq_zero.mp (neg_eq_zero.mp hr1)).resolve_left hx₀
    ext b; fin_cases b <;> exact sub_eq_zero.mp ‹_›
  have hrank_sub : (S * P_col).rank = 2 := by
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective (S * P_col)).mpr hinj
  have heq2 : S.rank = 2 := le_antisymm hle2 (hrank_sub ▸ Matrix.rank_mul_le_left S P_col)
  exact ⟨hle1, heq2, by omega⟩

/-- **Sharp Vandermonde rank recovery theorem**: for a superposition of `d` exponential modes
`v_k(x) = \sum_{q=0}^{d-1} c_q \lambda_q^k u_0(x)` over `ℂ` sharing a *single* nonzero spatial
profile `u₀ ≠ 0` (where unstacked snapshots collapse to rank `≤ 1`), if all amplitudes `c q ≠ 0`
are nonzero, the eigenvalues `lam` are pairwise distinct (`Function.Injective lam`), `d ≤ m + 1`,
and `d ≤ numCols`, then `stackedSnapshotMatrix v 0 m numCols` has exact rank `d`. -/
theorem rank_stackedSnapshotMatrix_sum_pow_eq {M : Type*} {d m numCols : ℕ}
    {u₀ : M → ℂ} (hu₀ : u₀ ≠ 0) {c lam : Fin d → ℂ} (hc : ∀ q : Fin d, c q ≠ 0)
    (hlam : Function.Injective lam) (hm : d ≤ m + 1) (hn : d ≤ numCols) :
    (stackedSnapshotMatrix
      (fun k x ↦ ∑ q : Fin d, c q * (lam q) ^ k * u₀ x) 0 m numCols).rank = d := by
  set S := stackedSnapshotMatrix (fun k x ↦ ∑ q : Fin d, c q * (lam q) ^ k * u₀ x) 0 m numCols
  have hle : S.rank ≤ d := by
    let L : Matrix (Fin (m + 1) × M) (Fin d) ℂ :=
      Matrix.of fun p q ↦ c q * (lam q) ^ p.1.val * u₀ p.2
    let R : Matrix (Fin d) (Fin numCols) ℂ := Matrix.of fun q j ↦ (lam q) ^ j.val
    have hfac : S = L * R := by
      ext p j
      simp only [S, stackedSnapshotMatrix_apply, zero_add, Matrix.mul_apply, L, R, Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pow_add]; ring
    rw [hfac]
    exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans (by simp))
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu₀
  let P_col : Matrix (Fin numCols) (Fin d) ℂ :=
    Matrix.of fun j b ↦ if j = Fin.castLE hn b then 1 else 0
  set M₀ : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.vandermonde lam)ᵀ * Matrix.diagonal c * Matrix.vandermonde lam
  have hVdet : (Matrix.vandermonde lam).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hlam
  have hCdet : (Matrix.diagonal c).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]; exact fun q _ ↦ hc q
  have hM₀_unit : IsUnit M₀ := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ ?_)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hVdet hCdet) hVdet
  have hM₀_inj : Function.Injective M₀.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hM₀_unit
  have hM₀_apply : ∀ a b : Fin d,
      M₀ a b = ∑ q : Fin d, (lam q ^ (a : ℕ) * c q) * lam q ^ (b : ℕ) := fun a b ↦ by
    dsimp only [M₀]; rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal]
  have hinj : Function.Injective (S * P_col).mulVec := by
    intro y z hyz
    apply hM₀_inj
    ext a
    have ha := congrArg (fun u ↦ (u₀ x₀)⁻¹ * u (Fin.castLE hm a, x₀)) hyz
    have heval : ∀ w : Fin d → ℂ,
        (u₀ x₀)⁻¹ * ((S * P_col) *ᵥ w) (Fin.castLE hm a, x₀) = (M₀ *ᵥ w) a := fun w ↦ by
      have hcol : ∀ b : Fin d, (S * P_col) (Fin.castLE hm a, x₀) b =
          S (Fin.castLE hm a, x₀) (Fin.castLE hn b) := fun b ↦ by simp [P_col, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, hcol, hM₀_apply, S, stackedSnapshotMatrix_apply,
        zero_add, Fin.val_castLE, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pow_add]
      calc (u₀ x₀)⁻¹ * (c q * (lam q ^ (a : ℕ) * lam q ^ (b : ℕ)) * u₀ x₀ * w b)
          = ((u₀ x₀)⁻¹ * u₀ x₀) * ((lam q ^ (a : ℕ) * c q) * lam q ^ (b : ℕ) * w b) := by ring
        _ = (lam q ^ (a : ℕ) * c q) * lam q ^ (b : ℕ) * w b := by rw [inv_mul_cancel₀ hx₀, one_mul]
    simpa only [heval] using ha
  have hrank_sub : (S * P_col).rank = d := by
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective (S * P_col)).mpr hinj
  exact le_antisymm hle (hrank_sub ▸ Matrix.rank_mul_le_left S P_col)

end HankelDelayStacking

/-! ### 5. Compact/Truncated SVD, Exact DMD, Mode Power, and Tu Amplitudes -/

private lemma diagonal_ofReal_conjTranspose {R 𝕜 : Type*} [DecidableEq R] [RCLike 𝕜]
    (σ : R → ℝ) :
    (Matrix.diagonal (fun k ↦ (σ k : 𝕜)))ᴴ = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [RCLike.star_def]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

section SVDAndExactDMDDefs

variable {M J R 𝕜 : Type*} [Fintype M] [Fintype J] [Fintype R] [DecidableEq R] [RCLike 𝕜]

/-- Rank-`R` truncated singular value factorization of `V : Matrix M J 𝕜` over `[RCLike 𝕜]`:
orthonormal left singular columns `Uᴴ * U = 1`, orthonormal right singular columns `Wᴴ * W = 1`,
strictly positive singular values `0 < σ k`, and partial action `V * W = U * diag(σ)`. -/
@[nolint defsWithUnderscore]
def IsTruncatedSVDFactorization (V : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) : Prop :=
  Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ (∀ k : R, 0 < σ k) ∧ V * W = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜))
theorem isTruncatedSVDFactorization_def (V : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) :
    IsTruncatedSVDFactorization V U σ W ↔
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ (∀ k : R, 0 < σ k) ∧
        V * W = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) := Iff.rfl
@[simp, grind =] theorem isTruncatedSVDFactorization_iff {V : Matrix M J 𝕜} {U : Matrix M R 𝕜}
    {σ : R → ℝ} {W : Matrix J R 𝕜} :
    IsTruncatedSVDFactorization V U σ W ↔
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ (∀ k : R, 0 < σ k) ∧
        V * W = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) := Iff.rfl

/-- Exact compact singular value decomposition `V = U * diag(σ) * Wᴴ` of `V : Matrix M J 𝕜` with
orthonormal columns `Uᴴ * U = 1` and `Wᴴ * W = 1` and strictly positive singular values `0 < σ k`.
-/
@[nolint defsWithUnderscore]
def IsCompactSVD (V : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ) (W : Matrix J R 𝕜) : Prop :=
  Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ (∀ k : R, 0 < σ k) ∧
    V = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ
theorem isCompactSVD_def (V : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ) (W : Matrix J R 𝕜) :
    IsCompactSVD V U σ W ↔
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ (∀ k : R, 0 < σ k) ∧
        V = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := Iff.rfl
@[simp, grind =] theorem isCompactSVD_iff {V : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ}
    {W : Matrix J R 𝕜} :
    IsCompactSVD V U σ W ↔
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧ (∀ k : R, 0 < σ k) ∧
        V = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := Iff.rfl

/-- Every exact compact SVD satisfies `IsTruncatedSVDFactorization`. -/
theorem IsCompactSVD.isTruncatedSVDFactorization {V : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ}
    {W : Matrix J R 𝕜} (h : IsCompactSVD V U σ W) :
    IsTruncatedSVDFactorization V U σ W := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  calc V * W = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * (Wᴴ * W) := by
        rw [h.2.2.2, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) := by rw [h.2.1, Matrix.mul_one]

private lemma diagonal_ofReal_mul_inv {σ : R → ℝ} (hσ : ∀ k, 0 < σ k) :
    Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one (n := R) (α := 𝕜) with k
  exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ k).ne')

private lemma diagonal_inv_mul_ofReal {σ : R → ℝ} (hσ : ∀ k, 0 < σ k) :
    Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one (n := R) (α := 𝕜) with k
  exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ k).ne')

/-- **Spatial POD eigenmatrix identity**: in a compact SVD `V = U S Wᴴ`, the columns of `U` are
eigenvectors of `V * Vᴴ` with eigenvalues `σ_k^2`. -/
theorem IsCompactSVD.mul_conjTranspose_mul {V : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ}
    {W : Matrix J R 𝕜} (h : IsCompactSVD V U σ W) :
    (V * Vᴴ) * U = U * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜)) := by
  set S : Matrix R R 𝕜 := Matrix.diagonal (fun k ↦ (σ k : 𝕜))
  have hVH : Vᴴ = W * S * Uᴴ := by
    rw [h.2.2.2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, diagonal_ofReal_conjTranspose, Matrix.mul_assoc]
  have hVVH : V * Vᴴ = (U * S * Wᴴ) * (W * S * Uᴴ) := congrArg₂ (· * ·) h.2.2.2 hVH
  have hSS : S * S = Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; simp [sq]
  calc (V * Vᴴ) * U = (U * S * Wᴴ) * (W * S * Uᴴ) * U := by rw [hVVH]
    _ = U * S * (Wᴴ * W) * S * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = U * (S * S) := by rw [h.2.1, h.1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜)) := by rw [hSS]

/-- **Temporal Sirovich Gram eigenmatrix identity**: in a compact SVD `V = U S Wᴴ`, the columns of
`W` are eigenvectors of `Vᴴ * V` with eigenvalues `σ_k^2`. -/
theorem IsCompactSVD.conjTranspose_mul_self_mul {V : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ}
    {W : Matrix J R 𝕜} (h : IsCompactSVD V U σ W) :
    (Vᴴ * V) * W = W * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜)) := by
  set S : Matrix R R 𝕜 := Matrix.diagonal (fun k ↦ (σ k : 𝕜))
  have hVH : Vᴴ = W * S * Uᴴ := by
    rw [h.2.2.2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, diagonal_ofReal_conjTranspose, Matrix.mul_assoc]
  have hVHV : Vᴴ * V = (W * S * Uᴴ) * (U * S * Wᴴ) := congrArg₂ (· * ·) hVH h.2.2.2
  have hSS : S * S = Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; simp [sq]
  calc (Vᴴ * V) * W = (W * S * Uᴴ) * (U * S * Wᴴ) * W := by rw [hVHV]
    _ = W * S * (Uᴴ * U) * S * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = W * (S * S) := by rw [h.1, h.2.1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : 𝕜)) := by rw [hSS]

/-- Left orthogonal range projection identity `(U * Uᴴ) * V = V` for a compact SVD. -/
theorem IsCompactSVD.proj_mul_self {V : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ}
    {W : Matrix J R 𝕜} (h : IsCompactSVD V U σ W) : (U * Uᴴ) * V = V := by
  calc (U * Uᴴ) * V = U * (Uᴴ * U) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := by
        rw [h.2.2.2]; simp only [Matrix.mul_assoc]
    _ = V := by rw [h.1, Matrix.mul_one, ← h.2.2.2]

/-- **Moore–Penrose pseudoinverse from compact SVD**: if `IsCompactSVD V U σ W`, then
`V.pinv = W * diag(σ⁻¹) * Uᴴ`. -/
theorem IsCompactSVD.pinv_eq {V : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ} {W : Matrix J R 𝕜}
    (h : IsCompactSVD V U σ W) :
    V.pinv = W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Uᴴ := by
  set S : Matrix R R 𝕜 := Matrix.diagonal (fun k ↦ (σ k : 𝕜))
  set Sinv : Matrix R R 𝕜 := Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)
  set G : Matrix J M 𝕜 := W * Sinv * Uᴴ
  have hVG : V * G = U * Uᴴ := by
    calc V * G = (U * S * Wᴴ) * (W * Sinv * Uᴴ) := by rw [h.2.2.2]
      _ = U * S * (Wᴴ * W) * Sinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (S * Sinv) * Uᴴ := by rw [h.2.1, Matrix.mul_one, Matrix.mul_assoc U S Sinv]
      _ = U * Uᴴ := by rw [diagonal_ofReal_mul_inv h.2.2.1, Matrix.mul_one]
  have hGV : G * V = W * Wᴴ := by
    calc G * V = (W * Sinv * Uᴴ) * (U * S * Wᴴ) := by rw [h.2.2.2]
      _ = W * Sinv * (Uᴴ * U) * S * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (Sinv * S) * Wᴴ := by rw [h.1, Matrix.mul_one, Matrix.mul_assoc W Sinv S]
      _ = W * Wᴴ := by rw [diagonal_inv_mul_ofReal h.2.2.1, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨by rw [hVG]; exact h.proj_mul_self, ?_,
    by rw [hVG]; exact Matrix.isHermitian_mul_conjTranspose_self U,
    by rw [hGV]; exact Matrix.isHermitian_mul_conjTranspose_self W⟩
  calc G * V * G = (W * Wᴴ) * (W * Sinv * Uᴴ) := by rw [hGV]
    _ = W * (Wᴴ * W) * Sinv * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = G := by rw [h.2.1, Matrix.mul_one]

/-- Reduced `R × R` DMD matrix `\widetilde{A} = U^\dagger V_1 W S^{-1}` projected onto the POD modes
`U`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def reducedDMDMatrix (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) : Matrix R R 𝕜 := Uᴴ * V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)
theorem reducedDMDMatrix_def (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) :
    reducedDMDMatrix V₁ U σ W = Uᴴ * V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) := rfl
@[simp, grind =] theorem reducedDMDMatrix_zero_left (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) : reducedDMDMatrix (0 : Matrix M J 𝕜) U σ W = 0 := by
  simp [reducedDMDMatrix_def]

end SVDAndExactDMDDefs

section ExactDMDOperatorsNoFintypeM

variable {M J R 𝕜 : Type*} [Fintype J] [Fintype R] [DecidableEq R] [RCLike 𝕜]

/-- Full-state `M × M` Exact DMD operator `A_{\mathrm{DMD}} = V_1 W S^{-1} U^\dagger`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactDMDOperator (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) : Matrix M M 𝕜 := V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Uᴴ
theorem exactDMDOperator_def (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) :
    exactDMDOperator V₁ U σ W = V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Uᴴ := rfl
@[simp, grind =] theorem exactDMDOperator_zero_left (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) : exactDMDOperator (0 : Matrix M J 𝕜) U σ W = 0 := by
  simp [exactDMDOperator_def]

/-- Exact DMD spatial mode `\varphi = \lambda^{-1} V_1 W S^{-1} w` lifted from a reduced
eigenvector `w : R → 𝕜` and eigenvalue `lam : 𝕜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactDMDMode (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜) (σ : R → ℝ) (lam : 𝕜)
    (w : R → 𝕜) : M → 𝕜 := lam⁻¹ • ((V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)) *ᵥ w)
theorem exactDMDMode_def (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜) (σ : R → ℝ) (lam : 𝕜)
    (w : R → 𝕜) :
    exactDMDMode V₁ W σ lam w =
      lam⁻¹ • ((V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)) *ᵥ w) := rfl
@[simp, grind =] theorem exactDMDMode_zero_right (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜)
    (σ : R → ℝ) (lam : 𝕜) : exactDMDMode V₁ W σ lam 0 = 0 := by simp [exactDMDMode_def]

/-- Exact DMD mode matrix `\Phi = V_1 W S^{-1} W_{\mathrm{eig}} \Lambda^{-1}` assembling the Exact
DMD modes associated with columns of `Weig : Matrix R R 𝕜` and eigenvalues `lam : R → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactDMDModeMatrix (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜) (σ : R → ℝ)
    (Weig : Matrix R R 𝕜) (lam : R → 𝕜) : Matrix M R 𝕜 :=
  V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Weig * Matrix.diagonal (fun k ↦ (lam k)⁻¹)
theorem exactDMDModeMatrix_def (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜) (σ : R → ℝ)
    (Weig : Matrix R R 𝕜) (lam : R → 𝕜) :
    exactDMDModeMatrix V₁ W σ Weig lam =
      V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Weig *
        Matrix.diagonal (fun k ↦ (lam k)⁻¹) := rfl
@[simp, grind =] theorem exactDMDModeMatrix_apply (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜)
    (σ : R → ℝ) (Weig : Matrix R R 𝕜) (lam : R → 𝕜) (x : M) (r : R) :
    exactDMDModeMatrix V₁ W σ Weig lam x r =
      exactDMDMode V₁ W σ (lam r) (fun i ↦ Weig i r) x := by
  rw [exactDMDModeMatrix_def, Matrix.mul_diagonal, exactDMDMode_def, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]

/-- Column `r` of `exactDMDModeMatrix` equals `exactDMDMode` evaluated on `(lam r, col r Weig)`. -/
theorem exactDMDModeMatrix_col (V₁ : Matrix M J 𝕜) (W : Matrix J R 𝕜) (σ : R → ℝ)
    (Weig : Matrix R R 𝕜) (lam : R → 𝕜) (r : R) :
    (fun x ↦ exactDMDModeMatrix V₁ W σ Weig lam x r) =
      exactDMDMode V₁ W σ (lam r) (fun i ↦ Weig i r) :=
  funext fun x ↦ exactDMDModeMatrix_apply V₁ W σ Weig lam x r

end ExactDMDOperatorsNoFintypeM

section TuAmplitudeDefs

variable {R J 𝕜 : Type*} [Fintype R] [DecidableEq R] [RCLike 𝕜]

/-- Tu left-eigenvector amplitude matrix `B = Z^\dagger S W^\dagger` associated with left
eigenvectors `Z : Matrix R R 𝕜`, singular values `σ : R → ℝ`, and right singular vectors
`W : Matrix J R 𝕜`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tuAmplitudeMatrix (Z : Matrix R R 𝕜) (σ : R → ℝ) (W : Matrix J R 𝕜) :
    Matrix R J 𝕜 := Zᴴ * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ
theorem tuAmplitudeMatrix_def (Z : Matrix R R 𝕜) (σ : R → ℝ) (W : Matrix J R 𝕜) :
    tuAmplitudeMatrix Z σ W = Zᴴ * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := rfl
@[simp, grind =] theorem tuAmplitudeMatrix_zero_left (σ : R → ℝ) (W : Matrix J R 𝕜) :
    tuAmplitudeMatrix (0 : Matrix R R 𝕜) σ W = 0 := by simp [tuAmplitudeMatrix_def]

end TuAmplitudeDefs

section ExactDMDTheorems

variable {M J R 𝕜 : Type*} [Fintype M] [Fintype J] [Fintype R] [DecidableEq R] [RCLike 𝕜]

/-- **Least-squares identification**: for any compact SVD `IsCompactSVD V₀ U σ W`, the Exact DMD
operator `exactDMDOperator V₁ U σ W` coincides with the minimum-norm least-squares operator
`V₁ * V₀.pinv`. -/
theorem exactDMDOperator_eq_mul_pinv (V₁ : Matrix M J 𝕜) {V₀ : Matrix M J 𝕜} {U : Matrix M R 𝕜}
    {σ : R → ℝ} {W : Matrix J R 𝕜} (h : IsCompactSVD V₀ U σ W) :
    exactDMDOperator V₁ U σ W = V₁ * V₀.pinv := by
  rw [h.pinv_eq, exactDMDOperator_def]; simp only [Matrix.mul_assoc]

/-- **Galerkin POD compression identity**: for any linear snapshot pair `V₁ = A * V₀` and any
(even strictly truncated!) singular value factorization `IsTruncatedSVDFactorization V₀ U σ W`,
the reduced DMD matrix satisfies `reducedDMDMatrix V₁ U σ W = Uᴴ * A * U`. -/
theorem reducedDMDMatrix_eq_conjTranspose_mul_of_linear {A : Matrix M M 𝕜} {V₀ V₁ : Matrix M J 𝕜}
    {U : Matrix M R 𝕜} {σ : R → ℝ} {W : Matrix J R 𝕜} (hV₁ : V₁ = A * V₀)
    (h : IsTruncatedSVDFactorization V₀ U σ W) :
    reducedDMDMatrix V₁ U σ W = Uᴴ * A * U := by
  calc reducedDMDMatrix V₁ U σ W
      = Uᴴ * A * (V₀ * W) * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) := by
          rw [reducedDMDMatrix_def, hV₁]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * A * U *
          (Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)) := by
          rw [h.2.2.2]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * A * U := by rw [diagonal_ofReal_mul_inv h.2.2.1, Matrix.mul_one]

/-- Under `Uᴴ * U = 1`, `reducedDMDMatrix` is the `U`-compression of `exactDMDOperator`. -/
theorem conjTranspose_mul_exactDMDOperator_mul (V₁ : Matrix M J 𝕜) {U : Matrix M R 𝕜} (σ : R → ℝ)
    (W : Matrix J R 𝕜) (hU : Uᴴ * U = 1) :
    Uᴴ * exactDMDOperator V₁ U σ W * U = reducedDMDMatrix V₁ U σ W := by
  calc Uᴴ * exactDMDOperator V₁ U σ W * U
      = reducedDMDMatrix V₁ U σ W * (Uᴴ * U) := by
          rw [exactDMDOperator_def, reducedDMDMatrix_def]; simp only [Matrix.mul_assoc]
    _ = reducedDMDMatrix V₁ U σ W := by rw [hU, Matrix.mul_one]

/-- **Exact DMD forward spectral theorem (projection, non-vanishing, and eigenpair)**: for any
nonzero eigenvalue `lam ≠ 0` and nonzero reduced eigenvector `w ≠ 0` of `reducedDMDMatrix V₁ U σ W`,
the lifted Exact DMD mode satisfies `Uᴴ *ᵥ exactDMDMode = w`, `exactDMDMode ≠ 0`, and is an exact
`lam`-eigenvector of `exactDMDOperator V₁ U σ W`. -/
theorem exactDMDOperator_mulVec_exactDMDMode (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) {lam : 𝕜} (hlam : lam ≠ 0) {w : R → 𝕜} (hw : w ≠ 0)
    (heig : reducedDMDMatrix V₁ U σ W *ᵥ w = lam • w) :
    Uᴴ *ᵥ exactDMDMode V₁ W σ lam w = w ∧
      exactDMDMode V₁ W σ lam w ≠ 0 ∧
      exactDMDOperator V₁ U σ W *ᵥ exactDMDMode V₁ W σ lam w =
        lam • exactDMDMode V₁ W σ lam w := by
  set K : Matrix M R 𝕜 := V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)
  have hproj : Uᴴ *ᵥ exactDMDMode V₁ W σ lam w = w := by
    calc Uᴴ *ᵥ (lam⁻¹ • (K *ᵥ w))
        = lam⁻¹ • ((Uᴴ * K) *ᵥ w) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = lam⁻¹ • (reducedDMDMatrix V₁ U σ W *ᵥ w) := by
          rw [reducedDMDMatrix_def]; simp only [K, Matrix.mul_assoc]
      _ = (lam⁻¹ * lam) • w := by rw [heig, smul_smul]
      _ = w := by rw [inv_mul_cancel₀ hlam, one_smul]
  have hne : exactDMDMode V₁ W σ lam w ≠ 0 := fun h0 ↦
    hw (by simpa only [h0, Matrix.mulVec_zero] using hproj.symm)
  refine ⟨hproj, hne, ?_⟩
  calc exactDMDOperator V₁ U σ W *ᵥ exactDMDMode V₁ W σ lam w
      = K *ᵥ (Uᴴ *ᵥ exactDMDMode V₁ W σ lam w) := by
          rw [exactDMDOperator_def, ← Matrix.mulVec_mulVec]
    _ = K *ᵥ w := by rw [hproj]
    _ = (lam * lam⁻¹) • (K *ᵥ w) := by rw [mul_inv_cancel₀ hlam, one_smul]
    _ = lam • exactDMDMode V₁ W σ lam w := by rw [exactDMDMode_def, smul_smul]

/-- **Exact DMD converse spectral theorem**: every nonzero `lam`-eigenvector `φ ≠ 0` (`lam ≠ 0`)
of `exactDMDOperator V₁ U σ W` projects to a nonzero `lam`-eigenvector `Uᴴ *ᵥ φ ≠ 0` of
`reducedDMDMatrix V₁ U σ W` and is recovered as `φ = exactDMDMode V₁ W σ lam (Uᴴ *ᵥ φ)`. -/
theorem reducedDMDMatrix_mulVec_of_exactDMDOperator (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜)
    (σ : R → ℝ) (W : Matrix J R 𝕜) {lam : 𝕜} (hlam : lam ≠ 0) {φ : M → 𝕜} (hφ : φ ≠ 0)
    (heig : exactDMDOperator V₁ U σ W *ᵥ φ = lam • φ) :
    Uᴴ *ᵥ φ ≠ 0 ∧
      reducedDMDMatrix V₁ U σ W *ᵥ (Uᴴ *ᵥ φ) = lam • (Uᴴ *ᵥ φ) ∧
      exactDMDMode V₁ W σ lam (Uᴴ *ᵥ φ) = φ := by
  set K : Matrix M R 𝕜 := V₁ * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)
  have hKφ : K *ᵥ (Uᴴ *ᵥ φ) = lam • φ := by
    rw [Matrix.mulVec_mulVec, ← exactDMDOperator_def, heig]
  have hne : Uᴴ *ᵥ φ ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.mulVec_zero] at hKφ
    exact hφ ((smul_eq_zero.mp hKφ.symm).resolve_left hlam)
  refine ⟨hne, ?_, by rw [exactDMDMode_def, hKφ, smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩
  calc reducedDMDMatrix V₁ U σ W *ᵥ (Uᴴ *ᵥ φ)
      = (Uᴴ * K) *ᵥ (Uᴴ *ᵥ φ) := by rw [reducedDMDMatrix_def]; simp only [K, Matrix.mul_assoc]
    _ = Uᴴ *ᵥ (K *ᵥ (Uᴴ *ᵥ φ)) := by rw [← Matrix.mulVec_mulVec]
    _ = lam • (Uᴴ *ᵥ φ) := by rw [hKφ, Matrix.mulVec_smul]

/-- **Spectral equivalence of nonzero eigenvalues**: `lam ≠ 0` is an eigenvalue of
`reducedDMDMatrix V₁ U σ W` if and only if `lam` is an eigenvalue of `exactDMDOperator V₁ U σ W`. -/
theorem exists_mulVec_reducedDMDMatrix_iff_exists_mulVec_exactDMDOperator (V₁ : Matrix M J 𝕜)
    (U : Matrix M R 𝕜) (σ : R → ℝ) (W : Matrix J R 𝕜) {lam : 𝕜} (hlam : lam ≠ 0) :
    (∃ w : R → 𝕜, w ≠ 0 ∧ reducedDMDMatrix V₁ U σ W *ᵥ w = lam • w) ↔
      ∃ φ : M → 𝕜, φ ≠ 0 ∧ exactDMDOperator V₁ U σ W *ᵥ φ = lam • φ := by
  refine ⟨fun ⟨w, hw, heig⟩ ↦ ?_, fun ⟨φ, hφ, heig⟩ ↦ ?_⟩
  · obtain ⟨_, hne, heig'⟩ := exactDMDOperator_mulVec_exactDMDMode V₁ U σ W hlam hw heig
    exact ⟨exactDMDMode V₁ W σ lam w, hne, heig'⟩
  · obtain ⟨hne, heig', _⟩ := reducedDMDMatrix_mulVec_of_exactDMDOperator V₁ U σ W hlam hφ heig
    exact ⟨Uᴴ *ᵥ φ, hne, heig'⟩

/-- **Exact eigenvectors of `A` under column-space consistency**: if `V₁ = A * V₀`,
`IsTruncatedSVDFactorization V₀ U σ W`, and `(U * Uᴴ) * V₁ = V₁` (`col(V₁) ⊆ col(U)`), then for any
`lam ≠ 0` and `reducedDMDMatrix V₁ U σ W *ᵥ w = lam • w`, `exactDMDMode V₁ W σ lam w = U *ᵥ w` and
`exactDMDMode` is an exact `lam`-eigenvector of `A`. -/
theorem mulVec_exactDMDMode_of_consistent {A : Matrix M M 𝕜} {V₀ V₁ : Matrix M J 𝕜}
    {U : Matrix M R 𝕜} {σ : R → ℝ} {W : Matrix J R 𝕜} (hV₁ : V₁ = A * V₀)
    (h : IsTruncatedSVDFactorization V₀ U σ W) (hcons : (U * Uᴴ) * V₁ = V₁)
    {lam : 𝕜} (hlam : lam ≠ 0) {w : R → 𝕜}
    (heig : reducedDMDMatrix V₁ U σ W *ᵥ w = lam • w) :
    exactDMDMode V₁ W σ lam w = U *ᵥ w ∧
      A *ᵥ exactDMDMode V₁ W σ lam w = lam • exactDMDMode V₁ W σ lam w := by
  set Sinv : Matrix R R 𝕜 := Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹)
  have hK : V₁ * W * Sinv = U * reducedDMDMatrix V₁ U σ W := by
    calc V₁ * W * Sinv = ((U * Uᴴ) * V₁) * W * Sinv := by rw [hcons]
      _ = U * reducedDMDMatrix V₁ U σ W := by
          rw [reducedDMDMatrix_def]; simp only [Sinv, Matrix.mul_assoc]
  have hAU : V₁ * W * Sinv = A * U := by
    calc V₁ * W * Sinv = A * (V₀ * W) * Sinv := by rw [hV₁, Matrix.mul_assoc A V₀ W]
      _ = A * U * (Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Sinv) := by
          rw [h.2.2.2]; simp only [Matrix.mul_assoc]
      _ = A * U := by rw [diagonal_ofReal_mul_inv h.2.2.1, Matrix.mul_one]
  have hmode : exactDMDMode V₁ W σ lam w = U *ᵥ w := by
    calc exactDMDMode V₁ W σ lam w
        = lam⁻¹ • ((U * reducedDMDMatrix V₁ U σ W) *ᵥ w) := by rw [exactDMDMode_def, hK]
      _ = lam⁻¹ • (U *ᵥ (reducedDMDMatrix V₁ U σ W *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
      _ = (lam⁻¹ * lam) • (U *ᵥ w) := by rw [heig, Matrix.mulVec_smul, smul_smul]
      _ = U *ᵥ w := by rw [inv_mul_cancel₀ hlam, one_smul]
  refine ⟨hmode, ?_⟩
  calc A *ᵥ exactDMDMode V₁ W σ lam w
      = (A * U) *ᵥ w := by rw [hmode, Matrix.mulVec_mulVec]
    _ = (V₁ * W * Sinv) *ᵥ w := by rw [← hAU]
    _ = (lam * lam⁻¹) • ((V₁ * W * Sinv) *ᵥ w) := by rw [mul_inv_cancel₀ hlam, one_smul]
    _ = lam • exactDMDMode V₁ W σ lam w := by rw [exactDMDMode_def, smul_smul]

private lemma mul_eq_one_comm_square {A B : Matrix R R 𝕜} (h : A * B = 1) : B * A = 1 := by
  have hdetB : IsUnit B.det := isUnit_iff_exists_inv.mpr
    ⟨A.det, by rw [mul_comm, ← Matrix.det_mul, h, Matrix.det_one]⟩
  have hA : A = B⁻¹ := by
    calc A = A * (B * B⁻¹) := by rw [B.mul_nonsing_inv hdetB, Matrix.mul_one]
      _ = (A * B) * B⁻¹ := (Matrix.mul_assoc A B B⁻¹).symm
      _ = B⁻¹ := by rw [h, Matrix.one_mul]
  rw [hA, B.mul_nonsing_inv hdetB]

/-- **Tu amplitude reconstruction for projected DMD modes**: for any compact SVD
`IsCompactSVD V₀ U σ W` and biorthogonal eigenvector pair `Matrix.IsBiorthogonalPair Z Weig`
(`Zᴴ * Weig = 1`), the projected modes `U * Weig` reconstruct `V₀` identically:
`(U * Weig) * tuAmplitudeMatrix Z σ W = V₀`. -/
theorem mul_tuAmplitudeMatrix_eq {V₀ : Matrix M J 𝕜} {U : Matrix M R 𝕜} {σ : R → ℝ}
    {W : Matrix J R 𝕜} (hsvd : IsCompactSVD V₀ U σ W) {Z Weig : Matrix R R 𝕜}
    (hbio : Matrix.IsBiorthogonalPair Z Weig) :
    (U * Weig) * tuAmplitudeMatrix Z σ W = V₀ := by
  have hWZ : Weig * Zᴴ = 1 := mul_eq_one_comm_square
    (Matrix.isBiorthogonalPair_iff.mp (Matrix.isBiorthogonalPair_comm.mp hbio))
  calc (U * Weig) * tuAmplitudeMatrix Z σ W
      = U * (Weig * Zᴴ) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := by
          rw [tuAmplitudeMatrix_def]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := by rw [hWZ, Matrix.mul_one]
    _ = V₀ := hsvd.2.2.2.symm

/-- **Unconditional POD-projection of Exact DMD mode matrix**: if
`reducedDMDMatrix V₁ U σ W * Weig = Weig * diag(lam)` with `∀ k, lam k ≠ 0`, then
`Uᴴ * exactDMDModeMatrix V₁ W σ Weig lam = Weig`. -/
theorem conjTranspose_mul_exactDMDModeMatrix (V₁ : Matrix M J 𝕜) (U : Matrix M R 𝕜) (σ : R → ℝ)
    (W : Matrix J R 𝕜) {Weig : Matrix R R 𝕜} {lam : R → 𝕜}
    (heig : reducedDMDMatrix V₁ U σ W * Weig = Weig * Matrix.diagonal lam)
    (hlam : ∀ k : R, lam k ≠ 0) :
    Uᴴ * exactDMDModeMatrix V₁ W σ Weig lam = Weig := by
  have hL : Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (lam k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := R) (α := 𝕜) with k
    exact mul_inv_cancel₀ (hlam k)
  calc Uᴴ * exactDMDModeMatrix V₁ W σ Weig lam
      = (reducedDMDMatrix V₁ U σ W * Weig) * Matrix.diagonal (fun k ↦ (lam k)⁻¹) := by
          rw [exactDMDModeMatrix_def, reducedDMDMatrix_def]; simp only [Matrix.mul_assoc]
    _ = Weig * (Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (lam k)⁻¹)) := by
          rw [heig, Matrix.mul_assoc]
    _ = Weig := by rw [hL, Matrix.mul_one]

/-- **Unconditional POD-subspace Tu amplitude reconstruction for Exact DMD modes**: under
`IsCompactSVD V₀ U σ W`, `Matrix.IsBiorthogonalPair Z Weig`,
`reducedDMDMatrix V₁ U σ W * Weig = Weig * diag(lam)`, and `∀ k, lam k ≠ 0`, the Exact DMD
reconstruction matches `V₀` identically on `col(U)` (`Uᴴ * (Φ * B) = Uᴴ * V₀`). -/
theorem conjTranspose_mul_exactDMDModeMatrix_mul_tuAmplitudeMatrix {V₀ : Matrix M J 𝕜}
    (V₁ : Matrix M J 𝕜) {U : Matrix M R 𝕜} {σ : R → ℝ} {W : Matrix J R 𝕜}
    (hsvd : IsCompactSVD V₀ U σ W) {Z Weig : Matrix R R 𝕜}
    (hbio : Matrix.IsBiorthogonalPair Z Weig) {lam : R → 𝕜}
    (heig : reducedDMDMatrix V₁ U σ W * Weig = Weig * Matrix.diagonal lam)
    (hlam : ∀ k : R, lam k ≠ 0) :
    Uᴴ * (exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W) = Uᴴ * V₀ := by
  have hWZ : Weig * Zᴴ = 1 := mul_eq_one_comm_square
    (Matrix.isBiorthogonalPair_iff.mp (Matrix.isBiorthogonalPair_comm.mp hbio))
  have hUΦ := conjTranspose_mul_exactDMDModeMatrix V₁ U σ W heig hlam
  calc Uᴴ * (exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W)
      = (Uᴴ * exactDMDModeMatrix V₁ W σ Weig lam) * tuAmplitudeMatrix Z σ W :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (Weig * Zᴴ) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := by
          rw [hUΦ, tuAmplitudeMatrix_def]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := by rw [hWZ, Matrix.one_mul]
    _ = (Uᴴ * U) * Matrix.diagonal (fun k ↦ (σ k : 𝕜)) * Wᴴ := by rw [hsvd.1, Matrix.one_mul]
    _ = Uᴴ * V₀ := by rw [hsvd.2.2.2]; simp only [Matrix.mul_assoc]

/-- **Exact full-space Tu amplitude reconstruction under column-space consistency**: if in addition
`(U * Uᴴ) * V₁ = V₁`, then `exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W = V₀`. -/
theorem exactDMDModeMatrix_mul_tuAmplitudeMatrix_of_consistent {V₀ V₁ : Matrix M J 𝕜}
    {U : Matrix M R 𝕜} {σ : R → ℝ} {W : Matrix J R 𝕜} (hsvd : IsCompactSVD V₀ U σ W)
    (hcons : (U * Uᴴ) * V₁ = V₁) {Z Weig : Matrix R R 𝕜}
    (hbio : Matrix.IsBiorthogonalPair Z Weig) {lam : R → 𝕜}
    (heig : reducedDMDMatrix V₁ U σ W * Weig = Weig * Matrix.diagonal lam)
    (hlam : ∀ k : R, lam k ≠ 0) :
    exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W = V₀ := by
  have hΦ : exactDMDModeMatrix V₁ W σ Weig lam = U * Weig := by
    calc exactDMDModeMatrix V₁ W σ Weig lam
        = ((U * Uᴴ) * V₁) * W * Matrix.diagonal (fun k ↦ ((σ k : 𝕜))⁻¹) * Weig *
            Matrix.diagonal (fun k ↦ (lam k)⁻¹) := by rw [exactDMDModeMatrix_def, hcons]
      _ = U * (Uᴴ * exactDMDModeMatrix V₁ W σ Weig lam) := by
            rw [exactDMDModeMatrix_def]; simp only [Matrix.mul_assoc]
      _ = U * Weig := by rw [conjTranspose_mul_exactDMDModeMatrix V₁ U σ W heig hlam]
  rw [hΦ]; exact mul_tuAmplitudeMatrix_eq hsvd hbio

end ExactDMDTheorems

section ModePowerAndWitnesses

/-- Average mode power `P_i = N⁻¹ \sum_{j=0}^{N-1} |B_{ij}|` used to rank DMD modes from the
time-evolution coefficient matrix `B : Matrix R (Fin N) ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdModePower {R : Type*} {N : ℕ} (B : Matrix R (Fin N) ℂ) (i : R) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ‖B i j‖

theorem dmdModePower_def {R : Type*} {N : ℕ} (B : Matrix R (Fin N) ℂ) (i : R) :
    dmdModePower B i = (N : ℝ)⁻¹ * ∑ j : Fin N, ‖B i j‖ := rfl

@[simp, grind =] theorem dmdModePower_zero_cols {R : Type*} (B : Matrix R (Fin 0) ℂ) (i : R) :
    dmdModePower B i = 0 := by simp [dmdModePower_def]

@[simp, grind =] theorem dmdModePower_zero_matrix {R : Type*} {N : ℕ} (i : R) :
    dmdModePower (0 : Matrix R (Fin N) ℂ) i = 0 := by simp [dmdModePower_def]

/-- Mode power is unconditionally nonnegative (`0 ≤ dmdModePower B i`). -/
theorem dmdModePower_nonneg {R : Type*} {N : ℕ} (B : Matrix R (Fin N) ℂ) (i : R) :
    0 ≤ dmdModePower B i :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- For `0 < N`, `dmdModePower B i = 0` if and only if row `i` of `B` vanishes identically. -/
theorem dmdModePower_eq_zero_iff {R : Type*} {N : ℕ} (hN : 0 < N) (B : Matrix R (Fin N) ℂ)
    (i : R) :
    dmdModePower B i = 0 ↔ ∀ j : Fin N, B i j = 0 := by
  have hNne : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [dmdModePower_def, mul_eq_zero, or_iff_right hNne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp

/-- **Unit-modulus mode-power identity**: for an undamped mode (`‖lam‖ = 1`) over `N > 0`
snapshots, `dmdModePower (Matrix.of fun i j ↦ b i * lam ^ j.val) i = ‖b i‖`. -/
theorem dmdModePower_pow_of_norm_eq_one {R : Type*} {N : ℕ} (hN : 0 < N) (b : R → ℂ)
    {lam : ℂ} (hlam : ‖lam‖ = 1) (i : R) :
    dmdModePower (Matrix.of fun i (j : Fin N) ↦ b i * lam ^ j.val) i = ‖b i‖ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [dmdModePower_def, Matrix.of_apply, norm_mul, norm_pow, hlam, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hNne ‖b i‖

/-- **Geometric-sum closed form for growing/decaying mode power**: when `‖lam‖ ≠ 1`,
`dmdModePower (Matrix.of fun i j ↦ b i * lam ^ j.val) i` equals
`N⁻¹ * ‖b i‖ * ((‖lam‖ ^ N - 1) / (‖lam‖ - 1))`. -/
theorem dmdModePower_pow_of_norm_ne_one {R : Type*} {N : ℕ} (b : R → ℂ) {lam : ℂ}
    (hlam : ‖lam‖ ≠ 1) (i : R) :
    dmdModePower (Matrix.of fun i (j : Fin N) ↦ b i * lam ^ j.val) i =
      (N : ℝ)⁻¹ * ‖b i‖ * ((‖lam‖ ^ N - 1) / (‖lam‖ - 1)) := by
  rw [dmdModePower_def]
  have hsum : ∑ j : Fin N, ‖(Matrix.of fun i (j : Fin N) ↦ b i * lam ^ j.val) i j‖ =
      ‖b i‖ * ((‖lam‖ ^ N - 1) / (‖lam‖ - 1)) := by
    simp only [Matrix.of_apply, norm_mul, norm_pow]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ‖lam‖ ^ j) N, geom_sum_eq hlam]
  rw [hsum, mul_assoc]

/-- Concrete non-trivial instantiation of `IsCompactSVD` and strict rank-1 truncation
`IsTruncatedSVDFactorization` on a `3 × 2` real matrix with distinct singular values `3` and `2`. -/
theorem exists_isCompactSVD_and_isTruncatedSVDFactorization_fin_three_two :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) (σ : Fin 2 → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (U₁ : Matrix (Fin 3) (Fin 1) ℝ) (σ₁ : Fin 1 → ℝ)
      (W₁ : Matrix (Fin 2) (Fin 1) ℝ),
      IsCompactSVD V U σ W ∧ IsTruncatedSVDFactorization V U₁ σ₁ W₁ := by
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 2], ![0, 0]]
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let σ : Fin 2 → ℝ := ![3, 2]; let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let σ₁ : Fin 1 → ℝ := ![3]; let W₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  refine ⟨V, U, σ, W, U₁, σ₁, W₁, ⟨?_, by simp [W], ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [U, Fin.sum_univ_three]
  · intro k; fin_cases k <;> simp [σ]
  · dsimp only [W]; rw [Matrix.conjTranspose_one, Matrix.mul_one]
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [V, U, σ, Fin.sum_univ_two]
  · ext i j; rw [Matrix.mul_apply]; fin_cases i; fin_cases j; simp [U₁, Fin.sum_univ_three]
  · ext i j; rw [Matrix.mul_apply]; fin_cases i; fin_cases j; simp [W₁, Fin.sum_univ_two]
  · intro k; fin_cases k; simp [σ₁]
  · ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> (fin_cases j; simp [V, U₁, σ₁, W₁, Fin.sum_univ_two])

/-- **Periodic sample-mean background mode**: for a complex linear trajectory `v` with `v N = v 0`,
`snapshotMean v N ≠ 0`, and compact SVD `IsCompactSVD (snapshotWindow v 0 N) U σ W`, the projected
mean `Uᴴ *ᵥ snapshotMean v N` is nonzero and is an exact `(1 : ℂ)`-eigenvector of
`reducedDMDMatrix (snapshotWindow v 1 N) U σ W`. -/
theorem IsLinearTrajectory.reducedDMDMatrix_mulVec_snapshotMean_of_periodic {M R : Type*}
    [Fintype M] [Fintype R] [DecidableEq R] {A : Matrix M M ℂ} {v : ℕ → M → ℂ}
    (h : IsLinearTrajectory A v) {N : ℕ} (hper : v N = v 0) (hmean : snapshotMean v N ≠ 0)
    {U : Matrix M R ℂ} {σ : R → ℝ} {W : Matrix (Fin N) R ℂ}
    (hsvd : IsCompactSVD (snapshotWindow v 0 N) U σ W) :
    Uᴴ *ᵥ snapshotMean v N ≠ 0 ∧
      reducedDMDMatrix (snapshotWindow v 1 N) U σ W *ᵥ (Uᴴ *ᵥ snapshotMean v N) =
        (1 : ℂ) • (Uᴴ *ᵥ snapshotMean v N) := by
  have hproj_mean : U *ᵥ (Uᴴ *ᵥ snapshotMean v N) = snapshotMean v N := by
    calc U *ᵥ (Uᴴ *ᵥ snapshotMean v N)
        = (U * Uᴴ) *ᵥ (snapshotWindow v 0 N *ᵥ (fun _ : Fin N ↦ (N : ℂ)⁻¹)) := by
            rw [Matrix.mulVec_mulVec, snapshotWindow_mulVec_const_eq_snapshotMean]
      _ = ((U * Uᴴ) * snapshotWindow v 0 N) *ᵥ (fun _ : Fin N ↦ (N : ℂ)⁻¹) := by
            rw [Matrix.mulVec_mulVec]
      _ = snapshotMean v N := by
            rw [hsvd.proj_mul_self, snapshotWindow_mulVec_const_eq_snapshotMean]
  have hne : Uᴴ *ᵥ snapshotMean v N ≠ 0 := fun h0 ↦
    hmean (by simpa only [h0, Matrix.mulVec_zero] using hproj_mean.symm)
  have hred : reducedDMDMatrix (snapshotWindow v 1 N) U σ W = Uᴴ * A * U :=
    reducedDMDMatrix_eq_conjTranspose_mul_of_linear (h.snapshotWindow_one N)
      hsvd.isTruncatedSVDFactorization
  refine ⟨hne, ?_⟩
  rw [hred, one_smul]
  calc (Uᴴ * A * U) *ᵥ (Uᴴ *ᵥ snapshotMean v N)
      = Uᴴ *ᵥ (A *ᵥ (U *ᵥ (Uᴴ *ᵥ snapshotMean v N))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Uᴴ *ᵥ (A *ᵥ snapshotMean v N) := by rw [hproj_mean]
    _ = Uᴴ *ᵥ snapshotMean v N := by rw [h.mulVec_snapshotMean_of_periodic hper]

/-- **Orthogonal rotation with non-zero sample mean and no zero-frequency mode**: the orthogonal
`90°` rotation `A = ![![0, -1], ![1, 0]]` with `v k = (A ^ k) *ᵥ ![1, 0]` satisfies
`IsLinearTrajectory A v`, has identity snapshot window `snapshotWindow v 0 2 = 1` (admitting the
compact SVD `U = 1, σ = 1, W = 1`), and has non-zero 2-snapshot and 3-snapshot sample means and
coordinate sums, while `reducedDMDMatrix = A.map Complex.ofReal` has *only* eigenvalues `±i` —
hence no eigenvalue `1` and no eigenvalue with `dmdFrequency lam 1 = 0`. -/
theorem exists_orthogonal_rotation_nonzero_mean_no_zero_freq :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let v : ℕ → Fin 2 → ℝ := fun k ↦ (A ^ k) *ᵥ ![1, 0]
    let vc : ℕ → Fin 2 → ℂ := fun k x ↦ (v k x : ℂ)
    Aᵀ * A = 1 ∧
      IsLinearTrajectory A v ∧
      snapshotWindow v 0 2 = 1 ∧
      IsCompactSVD (snapshotWindow vc 0 2)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 2 ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      snapshotMean v 2 ≠ 0 ∧ (∑ x : Fin 2, snapshotMean v 2 x) ≠ 0 ∧
      snapshotMean v 3 ≠ 0 ∧ (∑ x : Fin 2, snapshotMean v 3 x) ≠ 0 ∧
      reducedDMDMatrix (snapshotWindow vc 1 2)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 2 ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        A.map Complex.ofReal ∧
      (∀ lam : ℂ,
        (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ w = lam • w) →
          (lam = Complex.I ∨ lam = -Complex.I) ∧ lam ≠ 1 ∧ dmdFrequency lam 1 ≠ 0) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let v : ℕ → Fin 2 → ℝ := fun k ↦ (A ^ k) *ᵥ ![1, 0]
  let vc : ℕ → Fin 2 → ℂ := fun k x ↦ (v k x : ℂ)
  have hATA : Aᵀ * A = 1 := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [A, Fin.sum_univ_two]
  have htraj : IsLinearTrajectory A v := fun k ↦ by simp only [v, pow_succ', Matrix.mulVec_mulVec]
  have hv0 : v 0 = ![1, 0] := by simp [v]
  have hv1 : v 1 = ![0, 1] := by
    ext x; fin_cases x <;> simp [v, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv2 : v 2 = ![-1, 0] := by
    have h2 : v 2 = A *ᵥ v 1 := htraj 1
    rw [hv1] at h2
    have h20 := congr_fun h2 0
    have h21 := congr_fun h2 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h20 h21
    ext x; fin_cases x <;> assumption
  have hV0 : snapshotWindow v 0 2 = 1 := by
    ext x j; fin_cases x <;> fin_cases j <;> simp [snapshotWindow_apply, hv0, hv1]
  have hVc0 : snapshotWindow vc 0 2 = 1 := by
    ext x j; fin_cases x <;> fin_cases j <;> simp [snapshotWindow_apply, vc, hv0, hv1]
  have hVc1 : snapshotWindow vc 1 2 = A.map Complex.ofReal := by
    have hV1 : snapshotWindow v 1 2 = A := by
      rw [htraj.snapshotWindow_one 2, hV0, Matrix.mul_one]
    ext x j
    simpa [snapshotWindow_apply, vc] using congrArg Complex.ofReal (congr_fun (congr_fun hV1 x) j)
  have hsvd : IsCompactSVD (snapshotWindow vc 0 2)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 2 ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isCompactSVD_iff, hVc0]; simp
  have hm2_sum : ∑ x : Fin 2, snapshotMean v 2 x = 1 := by
    simp [snapshotMean_apply, Finset.sum_range_succ, hv0, hv1, Fin.sum_univ_two]; norm_num
  have hm2 : snapshotMean v 2 ≠ 0 := fun h0 ↦ by rw [h0] at hm2_sum; simp at hm2_sum
  have hm3_sum : ∑ x : Fin 2, snapshotMean v 3 x = 1 / 3 := by
    simp [snapshotMean_apply, Finset.sum_range_succ, hv0, hv1, hv2, Fin.sum_univ_two]
  have hm3 : snapshotMean v 3 ≠ 0 := fun h0 ↦ by rw [h0] at hm3_sum; norm_num at hm3_sum
  have hred : reducedDMDMatrix (snapshotWindow vc 1 2)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ : Fin 2 ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      A.map Complex.ofReal := by
    rw [reducedDMDMatrix_def, hVc1]; simp
  refine ⟨hATA, htraj, hV0, hsvd, hm2, by linarith, hm3, by linarith, hred, ?_⟩
  rintro lam ⟨w, hw, heig⟩
  have he0 : -w 1 = lam * w 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heig 0
  have he1 : w 0 = lam * w 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heig 1
  have hw1 : w 1 ≠ 0 := fun h10 ↦ hw <| by
    ext i; fin_cases i
    · simp [he1, h10]
    · exact h10
  have hsq : (lam - Complex.I) * (lam + Complex.I) = 0 := by
    have hpoly : (lam ^ 2 + 1) * w 1 = 0 := by
      calc (lam ^ 2 + 1) * w 1 = lam * (lam * w 1) + w 1 := by ring
        _ = lam * w 0 + w 1 := by rw [← he1]
        _ = 0 := by rw [← he0, neg_add_cancel]
    calc (lam - Complex.I) * (lam + Complex.I) = lam ^ 2 - Complex.I ^ 2 := by ring
      _ = lam ^ 2 + 1 := by rw [Complex.I_sq]; ring
      _ = 0 := (mul_eq_zero.mp hpoly).resolve_right hw1
  have hor : lam = Complex.I ∨ lam = -Complex.I := by
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  refine ⟨hor, ?_, ?_⟩
  · rcases hor with rfl | rfl <;> intro h1 <;> simpa using congrArg Complex.im h1
  · rcases hor with rfl | rfl
    · rw [dmdFrequency_def, Complex.arg_I]
      exact div_ne_zero (half_pos Real.pi_pos).ne' (by positivity)
    · rw [dmdFrequency_def, Complex.arg_neg_I]
      exact div_ne_zero (neg_ne_zero.mpr (half_pos Real.pi_pos).ne') (by positivity)

/-- **Positive decaying system with strictly positive sample mean and contractive spectrum**: for
`A = diag(1/2, 1/3)` and `v k = (A ^ k) *ᵥ ![1, 1]`, `IsLinearTrajectory A v` holds and the sample
mean `snapshotMean v 2` is coordinatewise strictly positive (`≠ 0`), while every eigenvalue `lam`
of `A.map Complex.ofReal` satisfies `‖lam‖ < 1`. -/
theorem exists_positive_decaying_nonzero_mean_all_norm_lt_one :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    let v : ℕ → Fin 2 → ℝ := fun k ↦ (A ^ k) *ᵥ ![1, 1]
    IsLinearTrajectory A v ∧
      snapshotMean v 2 ≠ 0 ∧
      (∀ x : Fin 2, 0 < snapshotMean v 2 x) ∧
      ∀ lam : ℂ, (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ w = lam • w) → ‖lam‖ < 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
  let v : ℕ → Fin 2 → ℝ := fun k ↦ (A ^ k) *ᵥ ![1, 1]
  have htraj : IsLinearTrajectory A v := fun k ↦ by simp only [v, pow_succ', Matrix.mulVec_mulVec]
  have hpos : ∀ x : Fin 2, 0 < snapshotMean v 2 x := fun x ↦ by
    fin_cases x <;>
      simp [snapshotMean_apply, Finset.sum_range_succ, v, A, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      norm_num
  have hmean : snapshotMean v 2 ≠ 0 := fun h0 ↦ by have h00 := hpos 0; rw [h0] at h00; simp at h00
  refine ⟨htraj, hmean, hpos, ?_⟩
  rintro lam ⟨w, hw, heig⟩
  have he0 := congr_fun heig 0
  have he1 := congr_fun heig 1
  simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, Pi.smul_apply, smul_eq_mul] at he0 he1
  have h01 : Matrix.diagonal ![(2 : ℝ)⁻¹, 3⁻¹] 0 1 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  have h10 : Matrix.diagonal ![(2 : ℝ)⁻¹, 3⁻¹] 1 0 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  rw [h01, Complex.ofReal_zero, zero_mul, add_zero] at he0
  rw [h10, Complex.ofReal_zero, zero_mul, zero_add] at he1
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := fun hw1 ↦ hw <| by ext i; fin_cases i <;> assumption
    rw [mul_right_cancel₀ hw1 he1.symm, norm_inv, Complex.norm_ofNat]; norm_num
  · rw [mul_right_cancel₀ hw0 he0.symm, norm_inv, Complex.norm_ofNat]; norm_num

/-- **Tall-matrix Exact DMD without column-space consistency**: there exist explicit real matrices
`A : Matrix (Fin 3) (Fin 3) ℝ`, `V₀ V₁ U : Matrix (Fin 3) (Fin 2) ℝ`, `σ : Fin 2 → ℝ`,
`W Weig Z : Matrix (Fin 2) (Fin 2) ℝ`, and `lam : Fin 2 → ℝ` satisfying `V₁ = A * V₀`,
`IsCompactSVD V₀ U σ W`, `∀ k, lam k ≠ 0`, `Matrix.IsBiorthogonalPair Z Weig`, and
`reducedDMDMatrix V₁ U σ W * Weig = Weig * diag(lam)`, for which `(U * Uᴴ) * V₁ ≠ V₁`, `lam 0` is
*not* an eigenvalue of `A` (over `ℝ` or `ℂ`), the lifted Exact DMD mode is *not* an eigenvector of
`A`, and `exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W ≠ V₀`. -/
theorem exists_tall_compactSVD_inconsistent_not_eigenpair_and_ne :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (V₀ V₁ U : Matrix (Fin 3) (Fin 2) ℝ) (σ : Fin 2 → ℝ)
      (W Weig Z : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      V₁ = A * V₀ ∧
      IsCompactSVD V₀ U σ W ∧
      (U * Uᴴ) * V₁ ≠ V₁ ∧
      (∀ k : Fin 2, lam k ≠ 0) ∧
      Matrix.IsBiorthogonalPair Z Weig ∧
      reducedDMDMatrix V₁ U σ W * Weig = Weig * Matrix.diagonal lam ∧
      (¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ A *ᵥ x = lam 0 • x) ∧
      (¬ ∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ x = (lam 0 : ℂ) • x) ∧
      A *ᵥ exactDMDMode V₁ W σ (lam 0) (fun i ↦ Weig i 0) ≠
        lam 0 • exactDMDMode V₁ W σ (lam 0) (fun i ↦ Weig i 0) ∧
      exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W ≠ V₀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 2, 0], ![1, 0, 1]]
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let V₀ : Matrix (Fin 3) (Fin 2) ℝ := U; let V₁ : Matrix (Fin 3) (Fin 2) ℝ := A * V₀
  let σ : Fin 2 → ℝ := ![1, 1]; let lam : Fin 2 → ℝ := ![1, 2]
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Weig : Matrix (Fin 2) (Fin 2) ℝ := 1; let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hV₁_eq : V₁ = Matrix.of ![![1, 0], ![0, 2], ![1, 0]] := by
    dsimp only [V₁]; ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [V₀, U, A, Fin.sum_univ_three]
  have hsvd : IsCompactSVD V₀ U σ W := by
    refine ⟨?_, by simp [W], fun k ↦ by fin_cases k <;> simp [σ], ?_⟩
    · ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [U, Fin.sum_univ_three]
    · dsimp only [W]; rw [Matrix.conjTranspose_one, Matrix.mul_one]; ext i j; rw [Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> simp [V₀, U, σ, Fin.sum_univ_two]
  have hincons : (U * Uᴴ) * V₁ ≠ V₁ := fun h ↦ by
    have h20 := congr_fun (congr_fun h 2) 0
    rw [hV₁_eq, Matrix.mul_apply] at h20
    simp [U, Matrix.mul_apply, Fin.sum_univ_two] at h20
  have hlam : ∀ k : Fin 2, lam k ≠ 0 := fun k ↦ by fin_cases k <;> simp [lam]
  have hbio : Matrix.IsBiorthogonalPair Z Weig := by simp [Z, Weig]
  have hSinv : Matrix.diagonal (fun k : Fin 2 ↦ ((σ k : ℝ))⁻¹) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [σ]
  have hred : reducedDMDMatrix V₁ U σ W * Weig = Weig * Matrix.diagonal lam := by
    rw [reducedDMDMatrix_def, hV₁_eq]
    dsimp only [W, Weig]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hSinv, Matrix.mul_one, Matrix.one_mul]
    ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [U, lam, Fin.sum_univ_three]
  have hno_real : ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ A *ᵥ x = lam 0 • x := by
    rintro ⟨x, hx, heig⟩
    have hx2 : x 2 = 0 := by
      simpa [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 0
    have hx1 : 2 * x 1 = x 1 := by
      simpa [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 1
    have hx0 : x 0 = 0 := by
      simpa [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 2
    exact hx <| by ext i; fin_cases i <;> dsimp <;> linarith
  have hno_complex : ¬ ∃ x : Fin 3 → ℂ,
      x ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ x = (lam 0 : ℂ) • x := by
    rintro ⟨x, hx, heig⟩
    have hx2 : x 2 = 0 := by
      simpa [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 0
    have e1 : 2 * x 1 = x 1 := by
      simpa [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 1
    have hx0 : x 0 = 0 := by
      simpa [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun heig 2
    have hx1 : x 1 = 0 := by
      have hsub : (2 * x 1 - x 1 : ℂ) = 0 := sub_eq_zero.mpr e1
      simpa [two_mul] using hsub
    exact hx <| by ext i; fin_cases i <;> assumption
  have hmode0 : exactDMDMode V₁ W σ (lam 0) (fun i ↦ Weig i 0) = ![1, 0, 1] := by
    rw [exactDMDMode_def, hV₁_eq]
    dsimp only [W, Weig, lam]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hSinv, Matrix.mul_one]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  have hmode_ne : A *ᵥ exactDMDMode V₁ W σ (lam 0) (fun i ↦ Weig i 0) ≠
      lam 0 • exactDMDMode V₁ W σ (lam 0) (fun i ↦ Weig i 0) := fun h ↦ by
    rw [hmode0] at h
    have h0 := congr_fun h 0
    simp [A, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  have hrec_ne : exactDMDModeMatrix V₁ W σ Weig lam * tuAmplitudeMatrix Z σ W ≠ V₀ := fun h ↦ by
    have h20 := congr_fun (congr_fun h 2) 0
    have hB : tuAmplitudeMatrix Z σ W = 1 := by
      rw [tuAmplitudeMatrix_def]; ext a b; fin_cases a <;> fin_cases b <;> simp [Z, W, σ]
    rw [hB, Matrix.mul_one, exactDMDModeMatrix_apply, hmode0] at h20
    simp [V₀, U] at h20
  exact ⟨A, V₀, V₁, U, σ, W, Weig, Z, lam, rfl, hsvd, hincons, hlam, hbio, hred, hno_real,
    hno_complex, hmode_ne, hrec_ne⟩

end ModePowerAndWitnesses

end Papers.arxiv_2203_04728
