module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley and Chen Greif, "Eigenvalue
   Bounds for Saddle-Point Systems with Singular Leading Blocks", arXiv:2205.15430 (v1),
   https://arxiv.org/abs/2205.15430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2205_15430.LowestRankAugmentation

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Augmentation Bounds for General Rank-Deficient Leading Blocks

Formalization of Section 3.2 (`\label{sec:bnd_gen}`) of Susanne Bradley and Chen Greif,
*Eigenvalue Bounds for Saddle-Point Systems with Singular Leading Blocks* (`arXiv:2205.15430v1`):

1. **Spectral subset splitting (`Matrix.spectralCutMatrix`, `Matrix.spectralTopMatrix`,
   `Matrix.spectralBottomMatrix`)**: for a symmetric matrix `A` with orthonormal eigenbasis `b`
   and sorted eigenvalues `hA.eigenvalues₀`, partitioning the eigenbasis indices by a subset
   `S : Finset (Fin (Fintype.card n))` yields `A = A_S + A_{Sᶜ}` (`\label{eq:A_spec_split}`,
   `\label{eq:a_sum}`). Specializing `S` to the top `card n - card m` indices yields
   `A = A_{n-m}^{\max} + A_m^{\min}`, where `A_{n-m}^{\max}` is positive semidefinite of rank
   `card n - card m` whenever `card n - card m ≤ A.rank`, its smallest positive eigenvalue is
   `μ_{n-m}(A)`, and `A_m^{\min}` is positive semidefinite of rank at most `card m`.
2. **Comparison of positive saddle-point eigenvalues
   (`Matrix.PosSemidef.pos_eigenvalue_ge_of_subset`)**:
   when `A = A_S + A_{Sᶜ}` with `A_S, A_{Sᶜ}` positive semidefinite, Loewner monotonicity gives
   `μ_min(A_S + γ • Bᵀ B) ≤ μ_min(A + γ • Bᵀ B)`. Whenever `S` has size `card n - card m` and
   strictly positive eigenvalues on `S`, any positive eigenvalue `lam` of `saddleBlockMatrix A B`
   satisfies `min (μ_min⁺(A_S) * (1 - cos θ_S)) (σ_min(B) * √(1 - cos θ_S)) ≤ lam`.
3. **General rank-deficient bound (`\label{thm:rd_K_eig}`)**: specializing `S` to the
   top `card n - card m` indices gives `Matrix.PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub` and
   its kernel-complement form `Matrix.PosSemidef.pos_eigenvalue_ge_ker_of_rank_ge_sub` for every
   `A` with `card n - card m ≤ A.rank ≤ card n` (covering both rank-deficient and full-rank
   blocks).
4. **Rank-2 remark example (`Matrix.remarkA`, `Matrix.remarkB`, `Matrix.remarkK`, `n = 3, m = 2`)**:
   complete spectral and angle verification for `0 < α < 1`, confirming exact positive eigenvalues
   `α, 1, (1 + √5)/2`, vanishing spectral-split bound (`θ̃_min = 0`) when keeping the `λ = 1`
   eigenvector `e₀`, and tight bound `α` when instead keeping the `λ = α` eigenvector `e₁`.

## Main declarations

- Spectral splitting: `Matrix.spectralCutMatrix`, `Matrix.spectralCutMatrix_def`,
  `Matrix.isSymm_spectralCutMatrix`, `Matrix.isHermitian_spectralCutMatrix`,
  `Matrix.spectralCutMatrix_toEuclideanLin_basis`, `Matrix.posSemidef_spectralCutMatrix`,
  `Matrix.spectralCutMatrix_univ`, `Matrix.spectralCutMatrix_add_compl`,
  `Matrix.rangeSubspace_spectralCutMatrix`, `Matrix.rank_spectralCutMatrix`,
  `Matrix.spectralTopMatrix`, `Matrix.spectralTopMatrix_def`, `Matrix.spectralBottomMatrix`,
  `Matrix.spectralBottomMatrix_def`, `Matrix.spectralTopMatrix_add_spectralBottomMatrix`.
- General-rank bounds: `Matrix.PosSemidef.minEigenvalue_add_le_add_of_posSemidef`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_of_subset`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_ker_of_rank_ge_sub`.
- Section 3.2 Remark (`n = 3, m = 2`): `Matrix.remarkA`, `Matrix.remarkA_def`,
  `Matrix.remarkA_apply`, `Matrix.remarkB`, `Matrix.remarkB_def`, `Matrix.remarkB_apply`,
  `Matrix.remarkK`, `Matrix.remarkK_def`, `Matrix.remarkK_apply`, `Matrix.posSemidef_remarkA`,
  `Matrix.hasFullRowRank_remarkB`, `Matrix.isUnit_remarkK`, `Matrix.mem_spectrum_remarkK_iff`,
  `Matrix.pos_spectrum_remarkK_eq`, `Matrix.remarkK_top_eigenvector_in_range_transpose`,
  `Matrix.remarkK_alt_subset_tight_bound`.

## Source correspondence

Corresponds to `eig22-arxiv.tex` (`arXiv:2205.15430v1`),
Section 3.2 (`\label{sec:bnd_gen}`, lines 439–511):
- `\label{eq:A_spec_split}`, `\label{eq:a_sum}`: `Matrix.spectralCutMatrix`,
  `Matrix.spectralCutMatrix_add_compl`, `Matrix.spectralTopMatrix`,
  `Matrix.spectralBottomMatrix`, `Matrix.spectralTopMatrix_add_spectralBottomMatrix`.
- `\label{thm:rd_K_eig}`: `Matrix.PosSemidef.pos_eigenvalue_ge_of_subset`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub`,
  `Matrix.PosSemidef.pos_eigenvalue_ge_ker_of_rank_ge_sub`.
- Section 3.2 Remark (`n = 3, m = 2`, lines 488–511): `Matrix.remarkA`, `Matrix.remarkB`,
  `Matrix.remarkK`, `Matrix.pos_spectrum_remarkK_eq`,
  `Matrix.remarkK_top_eigenvector_in_range_transpose`, `Matrix.remarkK_alt_subset_tight_bound`.
-/

public section

namespace Papers.arxiv_2205_15430

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Spectral Subset Splitting `A = A_S + A_{Sᶜ}` -/

section SpectralSplitting

variable {n : Type*} [Fintype n]

/-- Spectral cut of a real symmetric matrix `A` along an orthonormal eigenbasis `b` and index
subset `S : Finset (Fin (Fintype.card n))`: the matrix `U * diagonal d_S * Uᵀ` whose restriction
to `span {b k | k ∈ S}` acts by `hA.eigenvalues₀ k` and vanishes on `span {b k | k ∈ Sᶜ}`. -/
noncomputable def spectralCutMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) : Matrix n n ℝ :=
  let d : Fin (Fintype.card n) → ℝ := fun k ↦ if k ∈ S then hA.eigenvalues₀ k else 0
  let U : Matrix n (Fin (Fintype.card n)) ℝ := Matrix.of fun i k ↦ (b k).ofLp i
  U * diagonal d * Uᵀ

/-- Definitional unfolding of `Matrix.spectralCutMatrix`. -/
theorem spectralCutMatrix_def [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) :
    spectralCutMatrix hA b S =
      (Matrix.of fun i k ↦ (b k).ofLp i) *
        diagonal (fun k ↦ if k ∈ S then hA.eigenvalues₀ k else 0) *
        (Matrix.of fun i k ↦ (b k).ofLp i)ᵀ := by
  rfl

private lemma basisMatrix_mulVec_ofLp
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (k : Fin (Fintype.card n)) :
    let U : Matrix n (Fin (Fintype.card n)) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
    Uᵀ *ᵥ (b k).ofLp = Pi.single k 1 := by
  classical
  intro U
  ext j
  have hdot : (Uᵀ *ᵥ (b k).ofLp) j = ⟪b j, b k⟫_ℝ := by
    simp only [mulVec, dotProduct, transpose_apply, U, of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot, orthonormal_iff_ite.mp b.orthonormal]
  simp [Pi.single_apply, eq_comm]

private lemma basisMatrix_mulVec_single
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (k : Fin (Fintype.card n)) :
    let U : Matrix n (Fin (Fintype.card n)) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
    U *ᵥ Pi.single k (1 : ℝ) = (b k).ofLp := by
  classical
  intro U
  ext i
  simp [mulVec, dotProduct, U, Pi.single_apply]

/-- `Matrix.spectralCutMatrix` is symmetric. -/
theorem isSymm_spectralCutMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) : (spectralCutMatrix hA b S).IsSymm := by
  rw [Matrix.IsSymm, spectralCutMatrix_def, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- `Matrix.spectralCutMatrix` is Hermitian. -/
theorem isHermitian_spectralCutMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) : (spectralCutMatrix hA b S).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_spectralCutMatrix hA b S)

/-- Action of `spectralCutMatrix hA b S` on each basis vector `b k`. -/
theorem spectralCutMatrix_toEuclideanLin_basis [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) (k : Fin (Fintype.card n)) :
    (spectralCutMatrix hA b S).toEuclideanLin (b k) =
      (if k ∈ S then hA.eigenvalues₀ k else 0) • b k := by
  apply WithLp.ofLp_injective 2
  let U : Matrix n (Fin (Fintype.card n)) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  let d : Fin (Fintype.card n) → ℝ := fun j ↦ if j ∈ S then hA.eigenvalues₀ j else 0
  have h1 : ((spectralCutMatrix hA b S).toEuclideanLin (b k)).ofLp =
      (U * diagonal d * Uᵀ) *ᵥ (b k).ofLp := by
    rw [spectralCutMatrix_def]; rfl
  rw [h1, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    basisMatrix_mulVec_ofLp]
  have hdiag : diagonal d *ᵥ Pi.single k (1 : ℝ) = d k • Pi.single k (1 : ℝ) := by
    ext i
    by_cases hi : i = k <;> simp [mulVec_diagonal, hi]
  rw [hdiag, mulVec_smul, basisMatrix_mulVec_single]
  rfl

/-- `spectralCutMatrix hA b S` is positive semidefinite whenever `hA` is positive semidefinite. -/
theorem posSemidef_spectralCutMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) : (spectralCutMatrix hA.isHermitian b S).PosSemidef := by
  rw [spectralCutMatrix_def]
  have hD : (diagonal fun k ↦ if k ∈ S then hA.isHermitian.eigenvalues₀ k else 0).PosSemidef := by
    refine PosSemidef.diagonal fun k ↦ ?_
    split_ifs
    · exact hA.eigenvalues₀_nonneg k
    · exact le_rfl
  let U : Matrix n (Fin (Fintype.card n)) ℝ := Matrix.of fun i k ↦ (b k).ofLp i
  have hres := hD.mul_mul_conjTranspose_same U
  simpa only [conjTranspose_eq_transpose_of_trivial] using hres

/-- When `b` is an eigenbasis of `A` matching `hA.eigenvalues₀`,
`spectralCutMatrix hA b Finset.univ` reconstructs `A`. -/
theorem spectralCutMatrix_univ [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (hb : ∀ k, A.toEuclideanLin (b k) = hA.eigenvalues₀ k • b k) :
    spectralCutMatrix hA b Finset.univ = A := by
  rw [← toEuclideanLin.injective.eq_iff]
  refine b.toBasis.ext fun k ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, spectralCutMatrix_toEuclideanLin_basis, hb]
  simp

/-- Additive spectral decomposition `A_S + A_{Sᶜ} = A` for any subset `S` of eigenbasis indices. -/
theorem spectralCutMatrix_add_compl [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (hb : ∀ k, A.toEuclideanLin (b k) = hA.eigenvalues₀ k • b k)
    (S : Finset (Fin (Fintype.card n))) :
    spectralCutMatrix hA b S + spectralCutMatrix hA b Sᶜ = A := by
  have huniv := spectralCutMatrix_univ hA b hb
  refine (Eq.trans ?_ huniv)
  rw [spectralCutMatrix_def, spectralCutMatrix_def, spectralCutMatrix_def,
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext k₁ k₂
  by_cases hk₁ : k₁ ∈ S
  · simp [diagonal_apply, hk₁]
  · simp [diagonal_apply, hk₁]

/-- Exact range subspace equality for `spectralCutMatrix hA b S`. -/
theorem rangeSubspace_spectralCutMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) :
    rangeSubspace (spectralCutMatrix hA b S) =
      Submodule.span ℝ (Set.image b {k | k ∈ S ∧ hA.eigenvalues₀ k ≠ 0}) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [rangeSubspace_def, LinearMap.mem_range] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [← b.sum_repr' y, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul, spectralCutMatrix_toEuclideanLin_basis]
    by_cases hmem : k ∈ S
    · by_cases h0 : hA.eigenvalues₀ k = 0
      · simp [hmem, h0]
      · simp only [hmem, ↓reduceIte, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ⟨hmem, h0⟩, rfl⟩)
    · simp [hmem]
  · rw [Submodule.span_le]
    rintro x ⟨k, ⟨hmem, hne⟩, rfl⟩
    change b k ∈ rangeSubspace (spectralCutMatrix hA b S)
    rw [rangeSubspace_def, LinearMap.mem_range]
    refine ⟨(hA.eigenvalues₀ k)⁻¹ • b k, ?_⟩
    rw [map_smul, spectralCutMatrix_toEuclideanLin_basis,
      ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
      smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Rank of `spectralCutMatrix hA b S` equals the count of `k ∈ S` with `hA.eigenvalues₀ k ≠ 0`. -/
theorem rank_spectralCutMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (S : Finset (Fin (Fintype.card n))) :
    (spectralCutMatrix hA b S).rank =
      (S.filter fun k ↦ hA.eigenvalues₀ k ≠ 0).card := by
  rw [← finrank_rangeSubspace, rangeSubspace_spectralCutMatrix]
  let T : Set (Fin (Fintype.card n)) := {k | k ∈ S ∧ hA.eigenvalues₀ k ≠ 0}
  have hli : LinearIndependent ℝ (fun p : T ↦ b p.1) :=
    b.toBasis.linearIndependent.comp (fun p : T ↦ p.1) Subtype.coe_injective
  have himg : Set.image b T = Set.range (fun p : T ↦ b p.1) := by
    ext x; simp [T]
  rw [himg, finrank_span_eq_card hli]
  have hcard : Nat.card T = (S.filter fun k ↦ hA.eigenvalues₀ k ≠ 0).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)
    simp [T]
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- Canonical top-`n - m` spectral split matrix $A_{n-m}^{\max}$ using the canonical eigenbasis
`eigenvectorBasis`. -/
noncomputable def spectralTopMatrix [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (m : ℕ) : Matrix n n ℝ :=
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun k ↦ k.val < Fintype.card n - m
  spectralCutMatrix hA b S

/-- Canonical bottom-`m` spectral remainder matrix $A_m^{\min}$ using the canonical eigenbasis
`eigenvectorBasis`. -/
noncomputable def spectralBottomMatrix [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (m : ℕ) : Matrix n n ℝ :=
  let hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card n)) := Finset.univ.filter fun k ↦ k.val < Fintype.card n - m
  spectralCutMatrix hA b Sᶜ

/-- Definitional unfolding of `Matrix.spectralTopMatrix`. -/
theorem spectralTopMatrix_def [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian) (m : ℕ) :
    spectralTopMatrix A hA m =
      spectralCutMatrix hA ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace) (Finset.univ.filter fun k ↦ k.val < Fintype.card n - m) := by
  rfl

/-- Definitional unfolding of `Matrix.spectralBottomMatrix`. -/
theorem spectralBottomMatrix_def [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (m : ℕ) :
    spectralBottomMatrix A hA m =
      spectralCutMatrix hA ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace) (Finset.univ.filter fun k ↦ k.val < Fintype.card n - m)ᶜ := by
  rfl

/-- Additive decomposition `A_{n-m}^{\max} + A_m^{\min} = A`. -/
theorem spectralTopMatrix_add_spectralBottomMatrix [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (m : ℕ) :
    spectralTopMatrix A hA m + spectralBottomMatrix A hA m = A := by
  rw [spectralTopMatrix_def, spectralBottomMatrix_def]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  refine spectralCutMatrix_add_compl hA (hT.eigenvectorBasis finrank_euclideanSpace) (fun k ↦ ?_) _
  simpa only [IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
    hT.apply_eigenvectorBasis finrank_euclideanSpace k

end SpectralSplitting

/-! ### 2. Loewner Comparison and General Rank-Deficient Bounds -/

section GeneralRankBounds

/-- **Loewner monotonicity of the minimum eigenvalue**: if `M` is Hermitian and `R` is positive
semidefinite, then `μ_min(M) ≤ μ_min(M + R)`. -/
theorem PosSemidef.minEigenvalue_add_le_add_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M R : Matrix n n ℝ} (hM : M.IsHermitian) (hR : R.PosSemidef) :
    hM.minEigenvalue ≤ (hM.add hR.isHermitian).minEigenvalue := by
  have hMR := hM.add hR.isHermitian
  obtain ⟨i, hi⟩ := hMR.isLeast_range_eigenvalues_minEigenvalue.1
  have hmem : hMR.minEigenvalue ∈ spectrum ℝ (M + R) := by
    rw [← hi]; exact hMR.eigenvalues_mem_spectrum_real i
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hMR).mp hmem
  have hvv_pos : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm fun h ↦ hv_ne ?_)
    exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h)
  have hM_le := hM.minEigenvalue_mul_dotProduct_le v
  have hR_nn : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg v
  have hquad : v ⬝ᵥ (M + R) *ᵥ v = hMR.minEigenvalue * (v ⬝ᵥ v) := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul]
  rw [add_mulVec, dotProduct_add] at hquad
  have hle : hM.minEigenvalue * (v ⬝ᵥ v) ≤ hMR.minEigenvalue * (v ⬝ᵥ v) := by linarith
  exact le_of_mul_le_mul_right hle hvv_pos

private lemma minPosEigenvalue_spectralCutMatrix_eq_inf'
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    {S : Finset (Fin (Fintype.card n))} (hS_ne : S.Nonempty)
    (hS_pos : ∀ k ∈ S, 0 < hA.isHermitian.eigenvalues₀ k) :
    let A_S := spectralCutMatrix hA.isHermitian b S
    have hA_S : A_S.PosSemidef := posSemidef_spectralCutMatrix hA b S
    have hAr : 0 < A_S.rank := by
      rw [rank_spectralCutMatrix]
      obtain ⟨k₀, hk₀⟩ := hS_ne
      exact Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, (hS_pos k₀ hk₀).ne'⟩⟩
    PosSemidef.minPosEigenvalue hA_S hAr = S.inf' hS_ne hA.isHermitian.eigenvalues₀ := by
  classical
  intro A_S hA_S hAr
  let μmin := S.inf' hS_ne hA.isHermitian.eigenvalues₀
  have hspec_val : ∀ k ∈ S, hA.isHermitian.eigenvalues₀ k ∈ spectrum ℝ A_S := fun k hk ↦ by
    refine (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hA_S.isHermitian).mpr
      ⟨(b k).ofLp, ?_, ?_⟩
    · intro h0
      have hnorm := b.orthonormal.1 k
      rw [show b k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · have hlin := spectralCutMatrix_toEuclideanLin_basis hA.isHermitian b S k
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hlin
      exact congrArg (WithLp.ofLp (p := 2)) hlin
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := S.exists_mem_eq_inf' hS_ne hA.isHermitian.eigenvalues₀
  have hμmin_pos : 0 < μmin := by
    change 0 < S.inf' hS_ne hA.isHermitian.eigenvalues₀
    rw [hk₀_eq]
    exact hS_pos k₀ hk₀
  have hμmin_mem : μmin ∈ spectrum ℝ A_S := by
    change S.inf' hS_ne hA.isHermitian.eigenvalues₀ ∈ spectrum ℝ A_S
    rw [hk₀_eq]
    exact hspec_val k₀ hk₀
  have hmin_le : PosSemidef.minPosEigenvalue hA_S hAr ≤ μmin :=
    PosSemidef.minPosEigenvalue_le_of_mem_spectrum_pos hA_S hAr hμmin_mem hμmin_pos
  have hle_spec : μmin ≤ PosSemidef.minPosEigenvalue hA_S hAr := by
    have hleast := (PosSemidef.isLeast_pos_spectrum_minPosEigenvalue hA_S hAr).1
    have hmem : PosSemidef.minPosEigenvalue hA_S hAr ∈ spectrum ℝ A_S := hleast.1
    have hpos : 0 < PosSemidef.minPosEigenvalue hA_S hAr := hleast.2
    obtain ⟨v, hv_ne, hv_eig⟩ :=
      (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hA_S.isHermitian).mp hmem
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h0)
    have hx_eig : A_S.toEuclideanLin x = PosSemidef.minPosEigenvalue hA_S hAr • x :=
      WithLp.ofLp_injective 2 hv_eig
    have hquad1 : ⟪x, A_S.toEuclideanLin x⟫_ℝ = PosSemidef.minPosEigenvalue hA_S hAr * ‖x‖ ^ 2 := by
      rw [hx_eig, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hrepr : ∀ k, A_S.toEuclideanLin (b k) =
        (if k ∈ S then hA.isHermitian.eigenvalues₀ k else 0) • b k :=
      spectralCutMatrix_toEuclideanLin_basis hA.isHermitian b S
    have hx_in_S : ∀ j ∉ S, ⟪b j, x⟫_ℝ = 0 := fun j hj ↦ by
      have hj_eig : ⟪b j, A_S.toEuclideanLin x⟫_ℝ =
          PosSemidef.minPosEigenvalue hA_S hAr * ⟪b j, x⟫_ℝ := by
        rw [hx_eig, real_inner_smul_right]
      have hsym : A_S.toEuclideanLin.IsSymmetric :=
        isSymmetric_toEuclideanLin_iff.mpr hA_S.isHermitian
      have hj_zero : ⟪b j, A_S.toEuclideanLin x⟫_ℝ = 0 := by
        rw [← hsym (b j) x, spectralCutMatrix_toEuclideanLin_basis,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj), zero_smul, inner_zero_left]
      exact (mul_eq_zero.mp (hj_eig.symm.trans hj_zero)).resolve_left hpos.ne'
    have hAx_S : A_S.toEuclideanLin x =
        ∑ k ∈ S, (hA.isHermitian.eigenvalues₀ k * ⟪b k, x⟫_ℝ) • b k := by
      have hexp : ∑ k, ⟪b k, x⟫_ℝ • b k = x := b.sum_repr' x
      conv_lhs => rw [← hexp, map_sum]
      have hsub : ∀ k ∈ Finset.univ, k ∉ S →
          A_S.toEuclideanLin (⟪b k, x⟫_ℝ • b k) = 0 := fun k _ hk ↦ by
        rw [hx_in_S k hk, zero_smul, map_zero]
      have heq1 : (∑ k : Fin (Fintype.card n), A_S.toEuclideanLin (⟪b k, x⟫_ℝ • b k)) =
          ∑ k ∈ S, A_S.toEuclideanLin (⟪b k, x⟫_ℝ • b k) :=
        (Finset.sum_subset (Finset.subset_univ S) hsub).symm
      rw [heq1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_smul, hrepr k, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), smul_smul, mul_comm]
    have hquad2 : ⟪x, A_S.toEuclideanLin x⟫_ℝ =
        ∑ k ∈ S, hA.isHermitian.eigenvalues₀ k * ⟪b k, x⟫_ℝ ^ 2 := by
      rw [hAx_S, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm x (b k)]
      ring
    have hparseval : ∑ k : Fin (Fintype.card n), ‖⟪b k, x⟫_ℝ‖ ^ 2 = ‖x‖ ^ 2 :=
      b.sum_sq_norm_inner_right x
    have hsum_eq_norm : ∑ k ∈ S, ⟪b k, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      rw [← hparseval]
      have hsub : ∀ k ∈ Finset.univ, k ∉ S → ‖⟪b k, x⟫_ℝ‖ ^ 2 = 0 := fun k _ hk ↦ by
        rw [hx_in_S k hk, norm_zero, zero_pow two_ne_zero]
      have hsub_eq := (Finset.sum_subset (Finset.subset_univ S) hsub).symm
      rw [hsub_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
    have hc_le :
        μmin * ∑ k ∈ S, ⟪b k, x⟫_ℝ ^ 2 ≤ PosSemidef.minPosEigenvalue hA_S hAr * ‖x‖ ^ 2 := by
      rw [← hquad1, hquad2, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ hk) (sq_nonneg _)
    rw [hsum_eq_norm] at hc_le
    exact le_of_mul_le_mul_right hc_le hnorm_pos
  exact le_antisymm hmin_le hle_spec

/-- **Subset spectral-drop bound**: for any positive-semidefinite matrix `A : Matrix n n ℝ`,
full-row-rank `B : Matrix m n ℝ` with invertible `saddleBlockMatrix A B`, orthonormal eigenbasis
`b` of `A` matching `hA.eigenvalues₀`, and subset `S : Finset (Fin (Fintype.card n))` of
cardinality `S.card + Fintype.card m = Fintype.card n` (`0 < S.card`) whose selected eigenvalues are
strictly positive, every positive eigenvalue `lam` of `saddleBlockMatrix A B` satisfies
`min (S.inf' hS_ne hA.isHermitian.eigenvalues₀ * (1 - cos θ_S))`
`(σ_min(B) * √(1 - cos θ_S)) ≤ lam`, where
`θ_S = minPrincipalAngle (rangeSubspace (spectralCutMatrix hA.isHermitian b S))`
`(rangeSubspace Bᵀ)`. -/
theorem PosSemidef.pos_eigenvalue_ge_of_subset {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (b : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n))
    (hb : ∀ k, A.toEuclideanLin (b k) = hA.isHermitian.eigenvalues₀ k • b k)
    {S : Finset (Fin (Fintype.card n))} (hS_ne : S.Nonempty)
    (hS_card : S.card + Fintype.card m = Fintype.card n)
    (hS_pos : ∀ k ∈ S, 0 < hA.isHermitian.eigenvalues₀ k) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    let A_S := spectralCutMatrix hA.isHermitian b S
    let θ := minPrincipalAngle (rangeSubspace A_S) (rangeSubspace Bᵀ)
    min (S.inf' hS_ne hA.isHermitian.eigenvalues₀ * (1 - Real.cos θ))
        (Bᵀ.minSingularValue * Real.sqrt (1 - Real.cos θ)) ≤ lam := by
  dsimp only
  let A_S := spectralCutMatrix hA.isHermitian b S
  let R := spectralCutMatrix hA.isHermitian b Sᶜ
  have hA_S : A_S.PosSemidef := posSemidef_spectralCutMatrix hA b S
  have hR : R.PosSemidef := posSemidef_spectralCutMatrix hA b Sᶜ
  have hsplit : A_S + R = A := spectralCutMatrix_add_compl hA.isHermitian b hb S
  have hrank_eq : A_S.rank = S.card := by
    rw [rank_spectralCutMatrix]
    have hfilt : S.filter (fun k ↦ hA.isHermitian.eigenvalues₀ k ≠ 0) = S :=
      Finset.filter_true_of_mem fun k hk ↦ (hS_pos k hk).ne'
    rw [hfilt]
  have hrank : A_S.rank + Fintype.card m = Fintype.card n := by rwa [hrank_eq]
  have hAr : 0 < A_S.rank := by rw [hrank_eq]; exact hS_ne.card_pos
  by_cases hm : Nonempty m
  · have : Nonempty n := Fintype.card_pos_iff.mp (by have := Fintype.card_pos (α := m); omega)
    let θ := minPrincipalAngle (rangeSubspace A_S) (rangeSubspace Bᵀ)
    let c := 1 - Real.cos θ
    let μ := S.inf' hS_ne hA.isHermitian.eigenvalues₀
    let bound := min (μ * c) (Bᵀ.minSingularValue * Real.sqrt c)
    have hμ_eq : PosSemidef.minPosEigenvalue hA_S hAr = μ :=
      minPosEigenvalue_spectralCutMatrix_eq_inf' hA b hS_ne hS_pos
    have hμ_pos : 0 < μ := by
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := S.exists_mem_eq_inf' hS_ne hA.isHermitian.eigenvalues₀
      change 0 < S.inf' hS_ne hA.isHermitian.eigenvalues₀
      rw [hk₀_eq]
      exact hS_pos k₀ hk₀
    have hc_nonneg : 0 ≤ c := sub_nonneg.mpr (cos_minPrincipalAngle_le_one _ _)
    by_cases hc0 : c = 0
    · have hmin0 : bound ≤ 0 := (min_le_left _ _).trans (by simp [c, hc0])
      exact hmin0.trans hpos.le
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      have hcos_lt : Real.cos θ < 1 := by linarith
      have hdisj_range : Disjoint (rangeSubspace A_S) (rangeSubspace Bᵀ) := by
        rw [disjoint_iff, Submodule.eq_bot_iff]
        intro v hv
        by_contra hv0
        have hproj1 : (rangeSubspace Bᵀ).starProjection ((rangeSubspace A_S).starProjection v) =
            v := by
          have hvA : (rangeSubspace A_S).starProjection v = v :=
            Submodule.starProjection_eq_self_iff.mpr hv.1
          rw [hvA]
          exact Submodule.starProjection_eq_self_iff.mpr hv.2
        have hop_ge : 1 ≤ ‖(rangeSubspace Bᵀ).starProjection ∘L
            (rangeSubspace A_S).starProjection‖ := by
          have hnorm := ((rangeSubspace Bᵀ).starProjection ∘L
            (rangeSubspace A_S).starProjection).le_opNorm v
          rw [ContinuousLinearMap.comp_apply, hproj1] at hnorm
          exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hv0)).mp hnorm
        rw [← cos_minPrincipalAngle_eq_opNorm] at hop_ge
        linarith
      have hBr : A_S.rank + B.rank = Fintype.card n := by rwa [HasFullRowRank.rank_eq_card hB]
      have hK_S : IsUnit (saddleBlockMatrix A_S B) := by
        rw [PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker hA_S hB]
        exact (disjoint_rangeSubspace_iff_disjoint_kerSubspace
          (isHermitian_iff_isSymm.mp hA_S.isHermitian) hBr).mp hdisj_range
      have hs_pos : 0 < Bᵀ.minSingularValue := transpose_minSingularValue_pos_of_hasFullRowRank hB
      have hbound_pos : 0 < bound :=
        lt_min (mul_pos hμ_pos hc_pos) (mul_pos hs_pos (Real.sqrt_pos.mpr hc_pos))
      let γ : ℝ := bound⁻¹
      have hγ_pos : 0 < γ := inv_pos.mpr hbound_pos
      have hWbound := PosSemidef.pos_eigenvalue_ge_min_smul_one hA hB hK hγ_pos hlam hpos
      have hbound_le_1 : bound ≤ μ * c := min_le_left _ _
      have hbound_le_2 : bound ≤ Bᵀ.minSingularValue * Real.sqrt c := min_le_right _ _
      have hcγs : bound ≤ c * (γ * Bᵀ.minSingularValue ^ 2) := by
        have hsq : bound ^ 2 ≤ Bᵀ.minSingularValue ^ 2 * c :=
          calc bound ^ 2 ≤ (Bᵀ.minSingularValue * Real.sqrt c) ^ 2 :=
                pow_le_pow_left₀ hbound_pos.le hbound_le_2 2
            _ = Bᵀ.minSingularValue ^ 2 * c := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
        have hdiv : bound ≤ c * Bᵀ.minSingularValue ^ 2 / bound :=
          (le_div_iff₀ hbound_pos).mpr (by linarith)
        simpa only [γ, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hdiv
      have hASγ_ge : bound ≤
          (PosSemidef.posDef_add_smul_transpose_mul
            hA_S hB hK_S hγ_pos).isHermitian.minEigenvalue :=
        calc bound ≤ c * min (PosSemidef.minPosEigenvalue hA_S hAr) (γ * Bᵀ.minSingularValue ^ 2) :=
              by
                rw [hμ_eq, mul_min_of_nonneg _ _ hc_pos.le]
                exact le_min (by linarith [hbound_le_1]) hcγs
          _ ≤ (PosSemidef.posDef_add_smul_transpose_mul
                hA_S hB hK_S hγ_pos).isHermitian.minEigenvalue :=
              PosSemidef.minEigenvalue_add_smul_ge_one_sub_cos hA_S hB hK_S hrank hAr hγ_pos
      have hAγ_eq : A + γ • (Bᵀ * B) = (A_S + γ • (Bᵀ * B)) + R := by
        rw [← hsplit]; abel
      have hLoewner := PosSemidef.minEigenvalue_add_le_add_of_posSemidef
        (PosSemidef.posDef_add_smul_transpose_mul hA_S hB hK_S hγ_pos).isHermitian hR
      have hAγ_ge : bound ≤
          (PosSemidef.posDef_add_smul_transpose_mul hA hB hK hγ_pos).isHermitian.minEigenvalue :=
        hASγ_ge.trans (hLoewner.trans_eq
          (IsHermitian.minEigenvalue_congr hAγ_eq.symm _ _))
      have hγ_inv : γ⁻¹ = bound := inv_inv bound
      calc bound = min bound γ⁻¹ := by rw [hγ_inv, min_self]
        _ ≤ min (PosSemidef.posDef_add_smul_transpose_mul
                hA hB hK hγ_pos).isHermitian.minEigenvalue γ⁻¹ :=
            min_le_min_right γ⁻¹ hAγ_ge
        _ ≤ lam := hWbound
  · have hEmp : IsEmpty m := not_nonempty_iff.mp hm
    have hs0 : Bᵀ.minSingularValue = 0 := by
      rw [transpose_minSingularValue_eq]
      exact B.toEuclideanLin.singularValues_of_finrank_le_right (by simp [finrank_euclideanSpace])
    rw [hs0, zero_mul]
    exact (min_le_right _ _).trans hpos.le

/-- **General rank-deficient positive-eigenvalue bound (range form)**: let `A : Matrix n n ℝ` be
positive semidefinite with `Fintype.card n - Fintype.card m ≤ A.rank` and
`Fintype.card m < Fintype.card n`, `B : Matrix m n ℝ` have full row rank, and
`saddleBlockMatrix A B` be invertible. Writing `k₀ = Fintype.card n - Fintype.card m - 1`
(`μ_{n-m}(A) = hA.isHermitian.eigenvalues₀ ⟨k₀, _⟩`) and
`A_max = spectralTopMatrix A hA.isHermitian (Fintype.card m)`, every positive eigenvalue `lam` of
`saddleBlockMatrix A B` satisfies
`min (μ_{n-m}(A) * (1 - cos θ̃_min)) (σ_min(B) * √(1 - cos θ̃_min)) ≤ lam`, where
`θ̃_min = minPrincipalAngle (rangeSubspace A_max) (rangeSubspace Bᵀ)`. -/
theorem PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : Fintype.card n - Fintype.card m ≤ A.rank) (hm_lt : Fintype.card m < Fintype.card n)
    {lam : ℝ} (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    let A_max := spectralTopMatrix A hA.isHermitian (Fintype.card m)
    let θ_tilde := minPrincipalAngle (rangeSubspace A_max) (rangeSubspace Bᵀ)
    let μ_nm := hA.isHermitian.eigenvalues₀ ⟨Fintype.card n - Fintype.card m - 1, by omega⟩
    min (μ_nm * (1 - Real.cos θ_tilde)) (Bᵀ.minSingularValue * Real.sqrt (1 - Real.cos θ_tilde)) ≤
      lam := by
  dsimp only
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun k ↦ k.val < Fintype.card n - Fintype.card m
  have hb : ∀ k, A.toEuclideanLin (b k) = hA.isHermitian.eigenvalues₀ k • b k := fun k ↦ by
    simpa only [IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace k
  let k_last : Fin (Fintype.card n) := ⟨Fintype.card n - Fintype.card m - 1, by omega⟩
  have hk_mem : k_last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k_last]; omega⟩
  have hS_ne : S.Nonempty := ⟨k_last, hk_mem⟩
  have hS_card : S.card + Fintype.card m = Fintype.card n := by
    have hcard : S.card = Fintype.card n - Fintype.card m := by
      have himg : S = Finset.image (Fin.castLE (by omega : Fintype.card n - Fintype.card m ≤
          Fintype.card n)) Finset.univ := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.isLt⟩
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
        Fintype.card_fin]
    omega
  have hS_pos : ∀ k ∈ S, 0 < hA.isHermitian.eigenvalues₀ k := fun k hk ↦ by
    have hk_lt : k.val < A.rank := lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hrank
    refine lt_of_le_of_ne (hA.eigenvalues₀_nonneg k) (fun h0 ↦ ?_)
    have hall : ∀ i : Fin (Fintype.card n), (k : ℕ) ≤ (i : ℕ) →
        hA.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦
      le_antisymm
        ((hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)).trans_eq h0.symm)
        (hA.eigenvalues₀_nonneg i)
    have hle : A.rank ≤ (k : ℕ) := (hA.rank_le_iff_eigenvalues₀_eq_zero k).mpr hall
    omega
  have hinf_eq : S.inf' hS_ne hA.isHermitian.eigenvalues₀ =
      hA.isHermitian.eigenvalues₀ k_last := by
    refine le_antisymm (Finset.inf'_le _ hk_mem) (Finset.le_inf' _ _ fun k hk ↦ ?_)
    have hk_lt : k.val < Fintype.card n - Fintype.card m := (Finset.mem_filter.mp hk).2
    have hle_val : k.val ≤ k_last.val := by
      change k.val ≤ Fintype.card n - Fintype.card m - 1; omega
    exact hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hle_val)
  have hbound := PosSemidef.pos_eigenvalue_ge_of_subset hA hB hK b hb hS_ne hS_card hS_pos hlam hpos
  dsimp only at hbound
  rwa [hinf_eq, ← spectralTopMatrix_def A hA.isHermitian (Fintype.card m)] at hbound

/-- **General rank-deficient positive-eigenvalue bound (orthogonal-complement kernel form)**:
under the hypotheses of `PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub`, the angle `θ̃_min` between
`rangeSubspace A_{n-m}^{\max}` and `rangeSubspace Bᵀ` equals the minimum principal angle `ψ̃_min`
between `kerSubspace B` and the span of the bottom `Fintype.card m` eigenvectors of `A`, and every
positive eigenvalue `lam` of `saddleBlockMatrix A B` satisfies
`min (μ_{n-m}(A) * (1 - cos ψ̃_min)) (σ_min(B) * √(1 - cos ψ̃_min)) ≤ lam`. -/
theorem PosSemidef.pos_eigenvalue_ge_ker_of_rank_ge_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosSemidef) (hB : B.HasFullRowRank) (hK : IsUnit (saddleBlockMatrix A B))
    (hrank : Fintype.card n - Fintype.card m ≤ A.rank) (hm_lt : Fintype.card m < Fintype.card n)
    {lam : ℝ} (hlam : lam ∈ spectrum ℝ (saddleBlockMatrix A B)) (hpos : 0 < lam) :
    let hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    let V_bot := Submodule.span ℝ (Set.image b {k | Fintype.card n - Fintype.card m ≤ k.val})
    let ψ_tilde := minPrincipalAngle (kerSubspace B) V_bot
    let μ_nm := hA.isHermitian.eigenvalues₀ ⟨Fintype.card n - Fintype.card m - 1, by omega⟩
    min (μ_nm * (1 - Real.cos ψ_tilde)) (Bᵀ.minSingularValue * Real.sqrt (1 - Real.cos ψ_tilde)) ≤
      lam := by
  dsimp only
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun k ↦ k.val < Fintype.card n - Fintype.card m
  let A_max := spectralTopMatrix A hA.isHermitian (Fintype.card m)
  let V_bot := Submodule.span ℝ (Set.image b {k | Fintype.card n - Fintype.card m ≤ k.val})
  have hS_pos : ∀ k ∈ S, hA.isHermitian.eigenvalues₀ k ≠ 0 := fun k hk ↦ by
    have hk_lt : k.val < A.rank := lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hrank
    refine fun h0 ↦ ?_
    have hall : ∀ i : Fin (Fintype.card n), (k : ℕ) ≤ (i : ℕ) →
        hA.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦
      le_antisymm
        ((hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)).trans_eq h0)
        (hA.eigenvalues₀_nonneg i)
    have hle : A.rank ≤ (k : ℕ) := (hA.rank_le_iff_eigenvalues₀_eq_zero k).mpr hall
    omega
  have hrange_Amax : rangeSubspace A_max =
      Submodule.span ℝ (Set.image b {k | k ∈ S}) := by
    rw [show A_max = spectralTopMatrix A hA.isHermitian (Fintype.card m) from rfl,
      spectralTopMatrix_def, rangeSubspace_spectralCutMatrix]
    congr 2; ext k
    exact ⟨fun ⟨hk, _⟩ ↦ hk, fun hk ↦ ⟨hk, hS_pos k hk⟩⟩
  have hAmax_orth : (rangeSubspace A_max)ᗮ = V_bot := by
    rw [hrange_Amax]
    ext x
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hx
      rw [← b.sum_repr' x]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hk : Fintype.card n - Fintype.card m ≤ k.val
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hzero : ⟪b k, x⟫_ℝ = 0 := hx (b k) (Submodule.subset_span ⟨k, hkS, rfl⟩)
        rw [hzero, zero_smul]
        exact Submodule.zero_mem _
    · intro hx u hu
      induction hu using Submodule.span_induction with
      | mem u hu_mem =>
        rcases hu_mem with ⟨k, hk_mem, rfl⟩
        have hk_lt : k.val < Fintype.card n - Fintype.card m := by
          have hk' : k ∈ S := hk_mem
          exact (Finset.mem_filter.mp hk').2
        induction hx using Submodule.span_induction with
        | mem v hv_mem =>
          rcases hv_mem with ⟨j, hj_ge, rfl⟩
          have hj' : Fintype.card n - Fintype.card m ≤ j.val := hj_ge
          have hne : k ≠ j := fun heq ↦ by omega
          exact b.orthonormal.2 hne
        | zero => exact inner_zero_right _
        | add v₁ v₂ _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
        | smul c v _ hv => rw [inner_smul_right, hv, mul_zero]
      | zero => exact inner_zero_left _
      | add u₁ u₂ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
      | smul c u _ hu => rw [inner_smul_left, starRingEnd_apply, star_trivial, hu, mul_zero]
  have hB_orth : (rangeSubspace Bᵀ)ᗮ = kerSubspace B :=
    rangeSubspace_transpose_orthogonal_eq_kerSubspace B
  have hrank_Amax : A_max.rank = Fintype.card n - Fintype.card m := by
    rw [show A_max = spectralTopMatrix A hA.isHermitian (Fintype.card m) from rfl,
      spectralTopMatrix_def, rank_spectralCutMatrix]
    have hfilt : S.filter (fun k ↦ hA.isHermitian.eigenvalues₀ k ≠ 0) = S :=
      Finset.filter_true_of_mem hS_pos
    rw [hfilt]
    have himg : S = Finset.image (Fin.castLE (by omega : Fintype.card n - Fintype.card m ≤
        Fintype.card n)) Finset.univ := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.isLt⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hdim : Module.finrank ℝ (rangeSubspace A_max) + Module.finrank ℝ (rangeSubspace Bᵀ) =
      Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_rangeSubspace, finrank_rangeSubspace, rank_transpose,
      HasFullRowRank.rank_eq_card hB, hrank_Amax, finrank_euclideanSpace]
    omega
  have hangle_eq : minPrincipalAngle (kerSubspace B) V_bot =
      minPrincipalAngle (rangeSubspace A_max) (rangeSubspace Bᵀ) := by
    calc minPrincipalAngle (kerSubspace B) V_bot
        = minPrincipalAngle V_bot (kerSubspace B) := minPrincipalAngle_comm _ _
      _ = minPrincipalAngle (rangeSubspace A_max)ᗮ (rangeSubspace Bᵀ)ᗮ := by
            simp only [hAmax_orth, hB_orth]
      _ = minPrincipalAngle (rangeSubspace A_max) (rangeSubspace Bᵀ) :=
            minPrincipalAngle_orthogonal_eq_of_finrank_add_eq _ _ hdim
  rw [hangle_eq]
  exact PosSemidef.pos_eigenvalue_ge_of_rank_ge_sub hA hB hK hrank hm_lt hlam hpos

end GeneralRankBounds

/-! ### 3. Rank-2 Singular-Block Remark Example (`n = 3, m = 2`) -/

section RemarkExample

/-- Leading `3 × 3` block `diag(1, α, 0)` of the `3 × 3` rank-2 remark example (`n = 3, m = 2`). -/
def remarkA (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![1, α, 0]

/-- Definitional unfolding of `Matrix.remarkA`. -/
theorem remarkA_def (α : ℝ) : remarkA α = diagonal ![1, α, 0] := by rfl

@[simp, grind =]
theorem remarkA_apply (α : ℝ) (i j : Fin 3) :
    remarkA α i j = if i = j then ![1, α, 0] i else 0 := by
  simp [remarkA_def, diagonal_apply]

/-- Constraint `2 × 3` block `[[0, 0, 1], [1, 0, 0]]` of the `3 × 3` rank-2 remark example. -/
def remarkB : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0]]

/-- Definitional unfolding of `Matrix.remarkB`. -/
theorem remarkB_def : remarkB = Matrix.of ![![0, 0, 1], ![1, 0, 0]] := by rfl

@[simp, grind =]
theorem remarkB_apply (i : Fin 2) (j : Fin 3) :
    remarkB i j = ![![0, 0, 1], ![1, 0, 0]] i j := by
  rfl

/-- Saddle-point `5 × 5` matrix of the `3 × 3` rank-2 remark example. -/
def remarkK (α : ℝ) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  saddleBlockMatrix (remarkA α) remarkB

/-- Definitional unfolding of `Matrix.remarkK`. -/
theorem remarkK_def (α : ℝ) : remarkK α = saddleBlockMatrix (remarkA α) remarkB := by rfl

@[simp, grind =]
theorem remarkK_apply (α : ℝ) (x y : Fin 3 ⊕ Fin 2) :
    remarkK α x y = saddleBlockMatrix (remarkA α) remarkB x y := by rfl

/-- `remarkA α` is positive semidefinite for `0 ≤ α`. -/
theorem posSemidef_remarkA {α : ℝ} (hα : 0 ≤ α) : (remarkA α).PosSemidef := by
  rw [remarkA_def, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [hα]

/-- `remarkB` has orthonormal rows (`remarkB * remarkBᵀ = 1`). -/
private lemma remarkB_mul_transpose : remarkB * remarkBᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `remarkB` has full row rank. -/
theorem hasFullRowRank_remarkB : remarkB.HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]
  intro y
  refine ⟨remarkBᵀ *ᵥ y, ?_⟩
  rw [mulVec_mulVec, remarkB_mul_transpose, one_mulVec]

/-- `(remarkB)ᵀ.minSingularValue = 1`. -/
theorem transpose_minSingularValue_remarkB : remarkBᵀ.minSingularValue = 1 := by
  have hsq := sq_transpose_minSingularValue_eq_minEigenvalue remarkB
  have hgram : remarkB * remarkBᴴ = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, remarkB_mul_transpose]
  rw [IsHermitian.minEigenvalue_congr hgram _ isHermitian_one, IsHermitian.minEigenvalue_one] at hsq
  nlinarith [remarkBᵀ.minSingularValue_nonneg]

/-- When `0 < α`, `remarkK α` is invertible (via disjoint kernels of `remarkA α` and `remarkB`). -/
theorem isUnit_remarkK {α : ℝ} (hα : 0 < α) : IsUnit (remarkK α) := by
  rw [remarkK_def, PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker
    (posSemidef_remarkA hα.le) hasFullRowRank_remarkB, disjoint_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf, mem_kerSubspace_iff_mulVec, mem_kerSubspace_iff_mulVec] at hx
  have ha0 := congrFun hx.1 0
  have ha1 := congrFun hx.1 1
  have hb0 := congrFun hx.2 0
  simp only [mulVec, dotProduct, Fin.sum_univ_three, remarkA_apply, remarkB_apply,
    Pi.zero_apply] at ha0 ha1 hb0
  norm_num at ha0 ha1 hb0
  have hx1 : x.ofLp 1 = 0 := ha1.resolve_left hα.ne'
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [ha0, hx1, hb0]

private lemma det_remarkK_sub_smul (α lam : ℝ) :
    (lam • (1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) - remarkK α).det =
      (lam - α) * (lam ^ 2 - lam - 1) * (lam ^ 2 - 1) := by
  let M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
    lam • (1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) - remarkK α
  let eBlock : (Fin 2 ⊕ Fin 1) ⊕ Fin 2 ≃ Fin 3 ⊕ Fin 2 :=
    Equiv.mk
      (fun x ↦ match x with
        | Sum.inl (Sum.inl 0) => Sum.inl 0
        | Sum.inl (Sum.inl 1) => Sum.inr 1
        | Sum.inl (Sum.inr 0) => Sum.inl 1
        | Sum.inr 0 => Sum.inl 2
        | Sum.inr 1 => Sum.inr 0)
      (fun x ↦ match x with
        | Sum.inl 0 => Sum.inl (Sum.inl 0)
        | Sum.inl 1 => Sum.inl (Sum.inr 0)
        | Sum.inl 2 => Sum.inr 0
        | Sum.inr 0 => Sum.inr 1
        | Sum.inr 1 => Sum.inl (Sum.inl 1))
      (fun x ↦ by
        rcases x with (x | x)
        · rcases x with (x | x) <;> fin_cases x <;> rfl
        · fin_cases x <;> rfl)
      (fun x ↦ by
        rcases x with (x | x) <;> fin_cases x <;> rfl)
  rw [← det_submatrix_equiv_self eBlock M]
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![lam - 1, -1], ![-1, lam]]
  let B₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![lam - α]]
  let B₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![lam, -1], ![-1, lam]]
  have heq : M.submatrix eBlock eBlock =
      fromBlocks (fromBlocks B₁ 0 0 B₂) 0 0 B₃ := by
    ext x y
    rcases x with ((x | x) | x) <;> rcases y with ((y | y) | y) <;>
      fin_cases x <;> fin_cases y <;>
      simp [M, eBlock, B₁, B₂, B₃]
  rw [heq, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_fin_two, det_fin_one, det_fin_two]
  simp [B₁, B₂, B₃]
  ring

/-- **Exact spectrum characterization of `remarkK α`**: `lam ∈ spectrum ℝ (remarkK α)` if and
only if `(lam - α) * (lam ^ 2 - lam - 1) * (lam ^ 2 - 1) = 0`. -/
theorem mem_spectrum_remarkK_iff (α lam : ℝ) :
    lam ∈ spectrum ℝ (remarkK α) ↔
      (lam - α) * (lam ^ 2 - lam - 1) * (lam ^ 2 - 1) = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_remarkK_sub_smul]

/-- **Positive eigenvalues of `remarkK α` (`0 < α`)**: the positive eigenvalues of `remarkK α` are
precisely `{α, 1, (1 + √5) / 2}`. -/
theorem pos_spectrum_remarkK_eq {α : ℝ} (hα_pos : 0 < α) :
    {lam ∈ spectrum ℝ (remarkK α) | 0 < lam} = {α, 1, (1 + Real.sqrt 5) / 2} := by
  ext lam
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_spectrum_remarkK_iff]
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  constructor
  · rintro ⟨hpoly, hpos⟩
    rcases mul_eq_zero.mp hpoly with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; linarith
      · right; right
        have hsq : (2 * lam - 1) ^ 2 = Real.sqrt 5 ^ 2 := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with heq | heq
        · linarith
        · exfalso
          have hsqrt5_gt : 2 < Real.sqrt 5 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
    · right; left
      have hsq : lam ^ 2 = 1 ^ 2 := by linarith
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with rfl | hneg
      · rfl
      · linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨by ring, hα_pos⟩
    · exact ⟨by norm_num, zero_lt_one⟩
    · refine ⟨?_, hphi_pos⟩
      have hquad : ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1 = 0 := by
        linear_combination hsqrt5 / 4
      rw [hquad, mul_zero, zero_mul]

/-- **Sharpness / conservatism remark for `remarkK α` (`0 < α < 1`)**: when keeping only the
largest-eigenvalue eigenvector `e₀` (corresponding to `λ = 1`) in `spectralTopMatrix`, that
eigenvector lies in `rangeSubspace remarkBᵀ`, so the resulting spectral-top bound has `θ̃_min = 0`
and evaluates to `0`. -/
theorem remarkK_top_eigenvector_in_range_transpose {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    let hA := posSemidef_remarkA hα_pos.le
    let A_max := spectralTopMatrix (remarkA α) hA.isHermitian (Fintype.card (Fin 2))
    (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ rangeSubspace remarkBᵀ ∧
    rangeSubspace A_max =
      Submodule.span ℝ {(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))} ∧
    minPrincipalAngle (rangeSubspace A_max) (rangeSubspace remarkBᵀ) = 0 ∧
    min (hA.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin 3) - Fintype.card (Fin 2) - 1, by decide⟩ *
        (1 - Real.cos (minPrincipalAngle (rangeSubspace A_max) (rangeSubspace remarkBᵀ))))
      (remarkBᵀ.minSingularValue *
        Real.sqrt
          (1 - Real.cos (minPrincipalAngle (rangeSubspace A_max) (rangeSubspace remarkBᵀ)))) =
      0 := by
  dsimp only
  have hA := posSemidef_remarkA hα_pos.le
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_B : e₀ ∈ rangeSubspace remarkBᵀ := by
    rw [mem_rangeSubspace_iff_exists_mulVec]
    refine ⟨![0, 1], ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, e₀]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hcases := sq_eq_one_iff.mp hsq
    rcases hcases with h1 | hneg1
    · exact h1
    · exfalso; linarith [norm_nonneg e₀]
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hAe₀ : (remarkA α).toEuclideanLin e₀ = (1 : ℝ) • e₀ := by
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [remarkA_def, e₀, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
  have heig_0 : hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 1 := by
    have h1_le : 1 ≤ hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ := by
      have hmax := hA.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
      have hquad : ⟪e₀, (remarkA α).toEuclideanLin e₀⟫_ℝ = 1 := by
        rw [hAe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
      rw [hquad, he₀_norm, one_pow, mul_one] at hmax
      exact hmax
    have hle_1 : hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ≤ 1 :=
      eigenvalues₀_zero_diagonal_le fun i ↦ by fin_cases i <;> simp [hα_lt.le]
    exact le_antisymm hle_1 h1_le
  have hb0_eig : (remarkA α).toEuclideanLin (b 0) = (1 : ℝ) • b 0 := by
    have h := hT.apply_eigenvectorBasis finrank_euclideanSpace 0
    have h0 : hT.eigenvalues finrank_euclideanSpace 0 = 1 := by
      change hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 1
      exact heig_0
    rw [h0] at h
    exact h
  have hb0_span : b 0 ∈ Submodule.span ℝ {e₀} := by
    have hmul : (remarkA α) *ᵥ (b 0).ofLp = (b 0).ofLp := by
      have h' := congrArg (WithLp.ofLp (p := 2)) hb0_eig
      change (remarkA α) *ᵥ (b 0).ofLp = ((1 : ℝ) • b 0).ofLp at h'
      simpa only [one_smul] using h'
    have h1 : α * (b 0).ofLp 1 = (b 0).ofLp 1 := by
      simpa [remarkA_def, mulVec_diagonal] using congrFun hmul 1
    have h2 : 0 = (b 0).ofLp 2 := by
      simpa [remarkA_def, mulVec_diagonal] using congrFun hmul 2
    have hb1 : (b 0).ofLp 1 = 0 := by
      have : (1 - α) * (b 0).ofLp 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hα_lt.ne')
    rw [Submodule.mem_span_singleton]
    refine ⟨(b 0).ofLp 0, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [e₀, hb1, ← h2]
  have hS_eq : (Finset.univ.filter fun k : Fin (Fintype.card (Fin 3)) ↦
      k.val < Fintype.card (Fin 3) - Fintype.card (Fin 2)) = {0} := by
    ext k
    fin_cases k <;> decide
  have hrange_Amax : rangeSubspace (spectralTopMatrix (remarkA α) hA.isHermitian
      (Fintype.card (Fin 2))) = Submodule.span ℝ {e₀} := by
    rw [spectralTopMatrix_def, rangeSubspace_spectralCutMatrix, hS_eq]
    have hset : {k : Fin (Fintype.card (Fin 3)) | k ∈ ({0} : Finset _) ∧
        hA.isHermitian.eigenvalues₀ k ≠ 0} = {0} := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      rintro rfl
      simpa only [show (0 : Fin (Fintype.card (Fin 3))) = ⟨0, by decide⟩ from rfl, heig_0] using
        one_ne_zero
    rw [hset, Set.image_singleton]
    have hb0_ne : b 0 ≠ 0 := fun h0 ↦ by
      have hnorm := b.orthonormal.1 0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hb0_span
    · rw [Submodule.mem_span_singleton] at hb0_span
      obtain ⟨c, hc⟩ := hb0_span
      have hc0 : c ≠ 0 := fun h0 ↦ hb0_ne (by rw [← hc, h0, zero_smul])
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  have hcos1 : Real.cos (minPrincipalAngle (rangeSubspace (spectralTopMatrix (remarkA α)
      hA.isHermitian (Fintype.card (Fin 2)))) (rangeSubspace remarkBᵀ)) = 1 := by
    refine le_antisymm (cos_minPrincipalAngle_le_one _ _) ?_
    rw [cos_minPrincipalAngle_eq_opNorm, hrange_Amax]
    have hop := ((rangeSubspace remarkBᵀ).starProjection ∘L
      (Submodule.span ℝ {e₀}).starProjection).le_opNorm e₀
    have hpe₀ : (Submodule.span ℝ {e₀}).starProjection e₀ = e₀ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₀))
    have hbe₀ : (rangeSubspace remarkBᵀ).starProjection e₀ = e₀ :=
      Submodule.starProjection_eq_self_iff.mpr he₀_B
    rw [ContinuousLinearMap.comp_apply, hpe₀, hbe₀, he₀_norm, mul_one] at hop
    exact hop
  have hangle0 : minPrincipalAngle (rangeSubspace (spectralTopMatrix (remarkA α) hA.isHermitian
      (Fintype.card (Fin 2)))) (rangeSubspace remarkBᵀ) = 0 := by
    have hmem1 : minPrincipalAngle (rangeSubspace (spectralTopMatrix (remarkA α) hA.isHermitian
        (Fintype.card (Fin 2)))) (rangeSubspace remarkBᵀ) ∈
        Set.Icc (0 : ℝ) Real.pi :=
      ⟨minPrincipalAngle_nonneg _ _,
        (minPrincipalAngle_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
    exact Real.injOn_cos hmem1 ⟨le_rfl, Real.pi_pos.le⟩ (hcos1.trans Real.cos_zero.symm)
  refine ⟨he₀_B, hrange_Amax, hangle0, ?_⟩
  rw [hangle0, Real.cos_zero, sub_self, mul_zero, Real.sqrt_zero, mul_zero, min_self]

/-- **Tightness of the alternative spectral subset `S = {1}` (`λ = α`) in the `3 × 3` remark**:
when keeping the eigenvector `e₁` (corresponding to `λ = α`), its span is orthogonal to
`rangeSubspace remarkBᵀ`, so the minimum principal angle is `π / 2`, the subset bound of
`pos_eigenvalue_ge_of_subset` evaluates to `α`, and every positive eigenvalue of `remarkK α` is at
least `α` (with equality attained at `lam = α`). -/
theorem remarkK_alt_subset_tight_bound {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    let hA := posSemidef_remarkA hα_pos.le
    ∃ b : OrthonormalBasis (Fin (Fintype.card (Fin 3))) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ k, (remarkA α).toEuclideanLin (b k) = hA.isHermitian.eigenvalues₀ k • b k) ∧
      minPrincipalAngle (rangeSubspace (spectralCutMatrix hA.isHermitian b ({1} : Finset _)))
          (rangeSubspace remarkBᵀ) = Real.pi / 2 ∧
      (let S : Finset (Fin (Fintype.card (Fin 3))) := {1}
       let hS_ne : S.Nonempty := Finset.singleton_nonempty 1
       let A_S := spectralCutMatrix hA.isHermitian b S
       let θ := minPrincipalAngle (rangeSubspace A_S) (rangeSubspace remarkBᵀ)
       min (S.inf' hS_ne hA.isHermitian.eigenvalues₀ * (1 - Real.cos θ))
           (remarkBᵀ.minSingularValue * Real.sqrt (1 - Real.cos θ)) = α) ∧
      α ∈ spectrum ℝ (remarkK α) ∧
      (∀ lam ∈ spectrum ℝ (remarkK α), 0 < lam → α ≤ lam) := by
  have hA := posSemidef_remarkA hα_pos.le
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let eFn : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  let bStd := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex eFn
  have hbStd_apply : ∀ k : Fin (Fintype.card (Fin 3)),
      bStd k = EuclideanSpace.single (eFn.symm k) (1 : ℝ) := fun k ↦ by
    simp [bStd, EuclideanSpace.basisFun_apply]
  have heig_std : ∀ i : Fin 3, (remarkA α).toEuclideanLin (EuclideanSpace.single i 1) =
      (![1, α, 0] i) • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [remarkA_def, toEuclideanLin, toLpLin_apply]
  have heig_0 : hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = 1 := by
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have h1_le : 1 ≤ hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ := by
      have hmax := hA.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₀
      have hquad : ⟪e₀, (remarkA α).toEuclideanLin e₀⟫_ℝ = 1 := by
        rw [heig_std 0, Matrix.cons_val_zero, one_smul, real_inner_self_eq_norm_sq, he₀_norm]
        norm_num
      rw [hquad, he₀_norm, one_pow, mul_one] at hmax
      exact hmax
    have hle_1 : hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ≤ 1 :=
      eigenvalues₀_zero_diagonal_le fun i ↦ by fin_cases i <;> simp [hα_lt.le]
    exact le_antisymm hle_1 h1_le
  have hrank2 : (remarkA α).rank = 2 := by
    rw [remarkA_def, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 3 // (![1, α, 0] : Fin 3 → ℝ) i ≠ 0} = 2 := by
      rw [Fintype.card_subtype]
      have hs : Finset.univ.filter (fun i : Fin 3 ↦ (![1, α, 0] : Fin 3 → ℝ) i ≠ 0) =
          {0, 1} := by
        ext i
        fin_cases i <;> simp [hα_pos.ne']
      rw [hs]
      decide
    exact hcard
  have heig_2 : hA.isHermitian.eigenvalues₀ ⟨2, by decide⟩ = 0 :=
    hA.eigenvalues₀_eq_zero_of_rank_le hrank2.le ⟨2, by decide⟩ le_rfl
  have heig_1 : hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = α := by
    have htr : (remarkA α).trace = 1 + α := by
      simp [Matrix.trace, Fin.sum_univ_three]
    have hsum : (remarkA α).trace =
        ∑ i : Fin (Fintype.card (Fin 3)), hA.isHermitian.eigenvalues₀ i := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues,
        ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))))]
      simp only [RCLike.ofReal_real_eq_id, id_eq, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
    have hsum3 : ∑ i : Fin (Fintype.card (Fin 3)), hA.isHermitian.eigenvalues₀ i =
        hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ +
          hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ +
          hA.isHermitian.eigenvalues₀ ⟨2, by decide⟩ := by
      rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 3)).symm, Fin.sum_univ_three]
      rfl
    linarith
  have hrange_eq : rangeSubspace (spectralCutMatrix hA.isHermitian bStd ({1} : Finset _)) =
      Submodule.span ℝ {e₁} := by
    rw [rangeSubspace_spectralCutMatrix]
    have hset : {k : Fin (Fintype.card (Fin 3)) | k ∈ ({1} : Finset _) ∧
        hA.isHermitian.eigenvalues₀ k ≠ 0} = {1} := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      rintro rfl
      simpa only [show (1 : Fin (Fintype.card (Fin 3))) = ⟨1, by decide⟩ from rfl, heig_1] using
        hα_pos.ne'
    rw [hset, Set.image_singleton, hbStd_apply]
    rfl
  have horth : Submodule.span ℝ {e₁} ⟂ rangeSubspace remarkBᵀ := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [mem_rangeSubspace_iff_exists_mulVec] at hv
    obtain ⟨y, hy⟩ := hv
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have hv1 : v.ofLp 1 = 0 := by
      have h := congrFun hy 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, remarkB_apply] at h
      simpa using h.symm
    have hinn : ⟪e₁, v⟫_ℝ = 0 := by
      simp [e₁, PiLp.inner_apply, hv1]
    rw [hinn, mul_zero]
  have hcos0 : Real.cos (minPrincipalAngle (rangeSubspace (spectralCutMatrix hA.isHermitian bStd
      ({1} : Finset _))) (rangeSubspace remarkBᵀ)) = 0 := by
    rw [cos_minPrincipalAngle_eq_opNorm, hrange_eq, ← Submodule.cosThetaMap_def,
      (Submodule.cosThetaMap_eq_zero_iff _ _).mpr horth, norm_zero]
  refine ⟨bStd, fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases k
    · rw [hbStd_apply]
      change (remarkA α).toEuclideanLin (EuclideanSpace.single 0 1) =
        hA.isHermitian.eigenvalues₀ ⟨0, by decide⟩ • EuclideanSpace.single 0 1
      rw [heig_0]
      simpa using heig_std 0
    · rw [hbStd_apply]
      change (remarkA α).toEuclideanLin (EuclideanSpace.single 1 1) =
        hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ • EuclideanSpace.single 1 1
      rw [heig_1]
      simpa using heig_std 1
    · rw [hbStd_apply]
      change (remarkA α).toEuclideanLin (EuclideanSpace.single 2 1) =
        hA.isHermitian.eigenvalues₀ ⟨2, by decide⟩ • EuclideanSpace.single 2 1
      rw [heig_2]
      simpa using heig_std 2
  · have hmem1 : minPrincipalAngle (rangeSubspace (spectralCutMatrix hA.isHermitian bStd
        ({1} : Finset _))) (rangeSubspace remarkBᵀ) ∈
        Set.Icc (0 : ℝ) Real.pi :=
      ⟨minPrincipalAngle_nonneg _ _,
        (minPrincipalAngle_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
    have hmem2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact Real.injOn_cos hmem1 hmem2 (hcos0.trans Real.cos_pi_div_two.symm)
  · dsimp only
    rw [hcos0, sub_zero, mul_one, Real.sqrt_one, mul_one, transpose_minSingularValue_remarkB,
      Finset.inf'_singleton]
    have h1 : hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩ = α := heig_1
    change min (hA.isHermitian.eigenvalues₀ ⟨1, by decide⟩) 1 = α
    rw [h1, min_eq_left hα_lt.le]
  · rw [mem_spectrum_remarkK_iff]
    ring
  · intro lam hlam hpos
    have hmem : lam ∈ {lam ∈ spectrum ℝ (remarkK α) | 0 < lam} := ⟨hlam, hpos⟩
    rw [pos_spectrum_remarkK_eq hα_pos] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact le_rfl
    · exact hα_lt.le
    · have hsqrt5_gt : 2 < Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith

end RemarkExample

end Papers.arxiv_2205_15430
