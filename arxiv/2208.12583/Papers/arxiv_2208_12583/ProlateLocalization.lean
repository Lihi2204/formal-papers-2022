/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dirckx, D. Huybrechs, R. Ongenae, "On
   the Computation of the SVD of Fourier Submatrices", arXiv:2208.12583,
   https://arxiv.org/abs/2208.12583, DOI: https://doi.org/10.1007/s10915-023-02171-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12583.FourierSubmatrixSVD

/-!
# Frequency Localization, DFT Parseval Identities, and Plateau Bounds for P-DPSS

Formalization of Section 3.4 (`fouriersub.tex:368–380`, column-wise DFTs `F_p * U`, `F_q * V`, and
time-frequency passband energy localization), the Section 3.1 Parseval plateau cardinality bound
(`fouriersub.tex:296–300, 156`), and concrete joint intended-domain SVD witnesses for `(3, 2, 2)`,
`(3, 1, 2)`, and `(3, 2, 1)` from Simon Dirckx, Daan Huybrechs, and Robbe Ongenae,
*On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), inside `namespace Papers.arxiv_2208_12583`.

## Main declarations

- **Column-wise DFT orthogonality & Parseval identities (Section 3.4)**:
  - `discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry`
  - `dftMatrix_mul_conjTranspose_mul_self_of_isometry`
  - `dftMatrix_mul_mem_unitaryGroup`
  - `discreteFourierMatrix_mul_mul_conjTranspose_of_unitary`
  - `sum_norm_sq_discreteFourierMatrix_mul_col`
  - `sum_norm_sq_discreteFourierMatrix_mul_row`
  - `exists_reduced_prolate_svd_dft_parseval`
  - `exists_full_prolate_svd_dft_unitary`
- **Time-frequency passband localization (Section 3.4) & Parseval plateau bound (Section 3.1)**:
  - `passband_energy_zeroPad_dft_eq`
  - `passband_energy_zeroPad_idft_eq`
  - `prolate_svd_frequency_localization`
  - `card_singularValues_fourierWindow_ge_le`
  - `card_singularValues_fourierWindow_ge_sqrt_le`
- **Concrete joint intended-domain SVD witnesses**:
  - `fourierWindow_three_two_two_joint_svd_witness`
  - `fourierWindow_three_one_two_joint_svd_witness`
  - `fourierWindow_three_two_one_joint_svd_witness`

## Source correspondence

- `fouriersub.tex`:
  - Section 3.4 (`fouriersub.tex:368–380`, column-wise DFTs `F_p U` and `F_q V` of the P-DPSS
    singular-vector matrices `U` and `V`):
    `discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry`,
    `dftMatrix_mul_conjTranspose_mul_self_of_isometry`,
    `dftMatrix_mul_mem_unitaryGroup`,
    `discreteFourierMatrix_mul_mul_conjTranspose_of_unitary`,
    `sum_norm_sq_discreteFourierMatrix_mul_col`,
    `sum_norm_sq_discreteFourierMatrix_mul_row`,
    `exists_reduced_prolate_svd_dft_parseval`,
    `exists_full_prolate_svd_dft_unitary`.
  - Section 3.4 (`fouriersub.tex:373–380`, time-frequency passband localization of singular vectors
    into low-frequency passband and high-frequency complement):
    `passband_energy_zeroPad_dft_eq`, `passband_energy_zeroPad_idft_eq`,
    `prolate_svd_frequency_localization`.
  - Section 3.1 (`fouriersub.tex:296–300, 156`, Parseval plateau cardinality bound `≤ p q / τ^2`):
    `card_singularValues_fourierWindow_ge_le`,
    `card_singularValues_fourierWindow_ge_sqrt_le`.
  - Joint intended-domain non-vacuity SVD witnesses for `(3, 2, 2)`, `(3, 1, 2)`, and `(3, 2, 1)`:
    `fourierWindow_three_two_two_joint_svd_witness`,
    `fourierWindow_three_one_two_joint_svd_witness`,
    `fourierWindow_three_two_one_joint_svd_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### 1. Section 3.4: Column-wise DFT Orthogonality & Parseval Identities -/

section DFTOrthogonality

/-- Column orthogonality of the column-wise unnormalized DFT `F_p * U` of any column-orthonormal
matrix `U : Matrix (Fin p) (Fin r) ℂ` (`Uᴴ * U = 1`). When `p = 0`, `Uᴴ * U = 1` forces `r = 0`,
so the identity `(F_p * U)ᴴ * (F_p * U) = (p : ℂ) • 1` holds unconditionally for all `p, r : ℕ`. -/
theorem discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry {p r : ℕ}
    {U : Matrix (Fin p) (Fin r) ℂ} (hU : Uᴴ * U = 1) :
    (discreteFourierMatrix p * U)ᴴ * (discreteFourierMatrix p * U) = (p : ℂ) • 1 := by
  by_cases hp : p = 0
  · subst hp
    ext k₁ k₂
    have hkk := congrFun (congrFun hU k₁) k₁
    simp [Matrix.mul_apply] at hkk
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (discreteFourierMatrix p)ᴴ,
      @discreteFourierMatrix_conjTranspose_mul_self p ⟨hp⟩, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hU]

/-- Column orthogonality of the unitary DFT `dftMatrix p * U` of any column-orthonormal matrix
`U : Matrix (Fin p) (Fin r) ℂ` (`Uᴴ * U = 1`) for `p ≠ 0`. -/
theorem dftMatrix_mul_conjTranspose_mul_self_of_isometry {p r : ℕ} [NeZero p]
    {U : Matrix (Fin p) (Fin r) ℂ} (hU : Uᴴ * U = 1) :
    (dftMatrix p * U)ᴴ * (dftMatrix p * U) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (dftMatrix p)ᴴ,
    dftMatrix_conjTranspose_mul_self p, Matrix.one_mul, hU]

/-- For `p ≠ 0` and any unitary matrix `U : Matrix.unitaryGroup (Fin p) ℂ`, its unitary DFT
`dftMatrix p * U` remains in `Matrix.unitaryGroup (Fin p) ℂ`. -/
theorem dftMatrix_mul_mem_unitaryGroup {p : ℕ} [NeZero p]
    (U : Matrix.unitaryGroup (Fin p) ℂ) :
    dftMatrix p * (U : Matrix (Fin p) (Fin p) ℂ) ∈ Matrix.unitaryGroup (Fin p) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr
    (dftMatrix_mul_conjTranspose_mul_self_of_isometry (Matrix.mem_unitaryGroup_iff'.mp U.2))

/-- Row orthogonality of `discreteFourierMatrix p * U` for `p ≠ 0` and any unitary matrix
`U : Matrix.unitaryGroup (Fin p) ℂ`: `(F_p * U) * (F_p * U)ᴴ = (p : ℂ) • 1`. -/
theorem discreteFourierMatrix_mul_mul_conjTranspose_of_unitary {p : ℕ} [NeZero p]
    (U : Matrix.unitaryGroup (Fin p) ℂ) :
    (discreteFourierMatrix p * (U : Matrix (Fin p) (Fin p) ℂ)) *
      (discreteFourierMatrix p * (U : Matrix (Fin p) (Fin p) ℂ))ᴴ = (p : ℂ) • 1 := by
  have hU : (U : Matrix (Fin p) (Fin p) ℂ) * (U : Matrix (Fin p) (Fin p) ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin p) (Fin p) ℂ),
    hU, Matrix.one_mul, discreteFourierMatrix_mul_conjTranspose]

/-- Column Parseval energy identity for `discreteFourierMatrix p * U`: each column of `F_p * U` has
squared Euclidean norm `p` whenever `Uᴴ * U = 1`. -/
theorem sum_norm_sq_discreteFourierMatrix_mul_col {p r : ℕ}
    {U : Matrix (Fin p) (Fin r) ℂ} (hU : Uᴴ * U = 1) (k : Fin r) :
    ∑ j : Fin p, ‖(discreteFourierMatrix p * U) j k‖ ^ 2 = (p : ℝ) := by
  have hk :=
    congrFun (congrFun (discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hU) k) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq k, smul_eq_mul, mul_one] at hk
  have hsum :
      ((∑ j : Fin p, ‖(discreteFourierMatrix p * U) j k‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← hk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact Complex.ofReal_injective hsum

/-- Row Parseval energy identity for `discreteFourierMatrix p * U` when `p ≠ 0` and
`U : Matrix.unitaryGroup (Fin p) ℂ`: each row of `F_p * U` has squared Euclidean norm `p`. -/
theorem sum_norm_sq_discreteFourierMatrix_mul_row {p : ℕ} [NeZero p]
    (U : Matrix.unitaryGroup (Fin p) ℂ) (j : Fin p) :
    ∑ k : Fin p, ‖(discreteFourierMatrix p * (U : Matrix (Fin p) (Fin p) ℂ)) j k‖ ^ 2 =
      (p : ℝ) := by
  have hj :=
    congrFun (congrFun (discreteFourierMatrix_mul_mul_conjTranspose_of_unitary U) j) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq j, smul_eq_mul, mul_one] at hj
  have hsum :
      ((∑ k : Fin p, ‖(discreteFourierMatrix p * (U : Matrix (Fin p) (Fin p) ℂ)) j k‖ ^ 2 : ℝ) :
          ℂ) =
        ((p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_natCast, ← hj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.conj_mul',
      Complex.ofReal_pow]
  exact Complex.ofReal_injective hsum

/-- **Column-wise DFT Parseval identities for the constructive reduced P-DPSS SVD (Section 3.4)**:
for `N ≠ 0`, `p ≤ N`, and `q ≤ N`, the reduced P-DPSS singular-vector matrices `U` and `V` from
`exists_reduced_prolate_svd` satisfy `(F_p * U)ᴴ * (F_p * U) = p • 1`,
`(F_q * V)ᴴ * (F_q * V) = q • 1`, and have column Parseval energies `p` and `q`. -/
theorem exists_reduced_prolate_svd_dft_parseval {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    (hq : q ≤ N) :
    ∃ (vtilde : Fin (min p q) → Fin q → ℝ) (utilde : Fin (min p q) → Fin p → ℝ)
      (phase : Fin (min p q) → ℂ),
      let σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
      let V : Matrix (Fin q) (Fin (min p q)) ℂ :=
        Matrix.of fun k r ↦ prolateRightSingularVec N p q (vtilde r) k
      let U : Matrix (Fin p) (Fin (min p q)) ℂ :=
        Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (utilde r)) j
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      fourierWindow N p q = U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * Vᴴ ∧
      (discreteFourierMatrix p * U)ᴴ * (discreteFourierMatrix p * U) = (p : ℂ) • 1 ∧
      (discreteFourierMatrix q * V)ᴴ * (discreteFourierMatrix q * V) = (q : ℂ) • 1 ∧
      (∀ r : Fin (min p q),
        ∑ j : Fin p, ‖(discreteFourierMatrix p * U) j r‖ ^ 2 = (p : ℝ)) ∧
      (∀ r : Fin (min p q),
        ∑ k : Fin q, ‖(discreteFourierMatrix q * V) k r‖ ^ 2 = (q : ℝ)) := by
  obtain ⟨vtilde, utilde, _, phase, _, _, _, _, _, hrest⟩ :=
    exists_reduced_prolate_svd hp hq (N := N)
  dsimp only at hrest
  rcases hrest with ⟨hUU, hVV, _, hSVD, _⟩
  refine ⟨vtilde, utilde, phase, hUU, hVV, hSVD,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hUU,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hVV,
    fun r ↦ sum_norm_sq_discreteFourierMatrix_mul_col hUU r,
    fun r ↦ sum_norm_sq_discreteFourierMatrix_mul_col hVV r⟩

/-- **DFT unitarity and row/column Parseval identities for the full P-DPSS SVD (Section 3.4)**:
for `N ≠ 0`, `p ≠ 0`, `q ≠ 0`, `p ≤ N`, and `q ≤ N`, the full unitary P-DPSS matrices
`U : unitaryGroup (Fin p) ℂ` and `V : unitaryGroup (Fin q) ℂ` from `exists_full_prolate_svd`
yield unitary matrices `dftMatrix p * U` and `dftMatrix q * V`, row and column orthogonality for
`F_p * U` and `F_q * V`, and row and column Parseval energy identities. -/
theorem exists_full_prolate_svd_dft_unitary {N p q : ℕ} [NeZero N] [NeZero p] [NeZero q]
    (hp : p ≤ N) (hq : q ≤ N) :
    ∃ (U : Matrix.unitaryGroup (Fin p) ℂ) (V : Matrix.unitaryGroup (Fin q) ℂ),
      let σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
      let Um : Matrix (Fin p) (Fin p) ℂ := (U : Matrix (Fin p) (Fin p) ℂ)
      let Vm : Matrix (Fin q) (Fin q) ℂ := (V : Matrix (Fin q) (Fin q) ℂ)
      fourierWindow N p q = Um * rectSigmaMatrix p q σ * Vmᴴ ∧
      dftMatrix p * Um ∈ Matrix.unitaryGroup (Fin p) ℂ ∧
      dftMatrix q * Vm ∈ Matrix.unitaryGroup (Fin q) ℂ ∧
      (discreteFourierMatrix p * Um)ᴴ * (discreteFourierMatrix p * Um) = (p : ℂ) • 1 ∧
      (discreteFourierMatrix p * Um) * (discreteFourierMatrix p * Um)ᴴ = (p : ℂ) • 1 ∧
      (discreteFourierMatrix q * Vm)ᴴ * (discreteFourierMatrix q * Vm) = (q : ℂ) • 1 ∧
      (discreteFourierMatrix q * Vm) * (discreteFourierMatrix q * Vm)ᴴ = (q : ℂ) • 1 ∧
      (∀ r : Fin p, ∑ j : Fin p, ‖(discreteFourierMatrix p * Um) j r‖ ^ 2 = (p : ℝ)) ∧
      (∀ j : Fin p, ∑ r : Fin p, ‖(discreteFourierMatrix p * Um) j r‖ ^ 2 = (p : ℝ)) ∧
      (∀ s : Fin q, ∑ k : Fin q, ‖(discreteFourierMatrix q * Vm) k s‖ ^ 2 = (q : ℝ)) ∧
      (∀ k : Fin q, ∑ s : Fin q, ‖(discreteFourierMatrix q * Vm) k s‖ ^ 2 = (q : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, U, V, hU_eq, hV_eq, _, _, _, hSVD⟩ :=
    exists_full_prolate_svd hp hq (N := N)
  have hUm : (U : Matrix (Fin p) (Fin p) ℂ)ᴴ * (U : Matrix (Fin p) (Fin p) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hVm : (V : Matrix (Fin q) (Fin q) ℂ)ᴴ * (V : Matrix (Fin q) (Fin q) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  refine ⟨U, V, by rwa [hU_eq, hV_eq],
    dftMatrix_mul_mem_unitaryGroup U,
    dftMatrix_mul_mem_unitaryGroup V,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hUm,
    discreteFourierMatrix_mul_mul_conjTranspose_of_unitary U,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hVm,
    discreteFourierMatrix_mul_mul_conjTranspose_of_unitary V,
    fun r ↦ sum_norm_sq_discreteFourierMatrix_mul_col hUm r,
    fun j ↦ sum_norm_sq_discreteFourierMatrix_mul_row U j,
    fun s ↦ sum_norm_sq_discreteFourierMatrix_mul_col hVm s,
    fun k ↦ sum_norm_sq_discreteFourierMatrix_mul_row V k⟩

end DFTOrthogonality

/-! ### 2. Passband Localization (Section 3.4) & Parseval Plateau Bound (Section 3.1) -/

section PassbandAndPlateau

private lemma star_dotProduct_self_eq_sum_norm_sq {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ x = ((∑ j : Fin n, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma sum_norm_sq_eq_one_of_norm_toLp {n : ℕ} {x : Fin n → ℂ}
    (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ = 1) :
    ∑ j : Fin n, ‖x j‖ ^ 2 = 1 := by
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 := by rw [hx, one_pow]
  rwa [EuclideanSpace.norm_sq_eq] at hsq

private lemma norm_col_eq_one_of_conjTranspose_mul_eq_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ}
    (hM : Mᴴ * M = 1) (r : Fin n) :
    ‖(WithLp.toLp 2 (M.col r) : EuclideanSpace ℂ (Fin m))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hr := congrFun (congrFun hM r) r
  rw [Matrix.mul_apply, Matrix.one_apply_eq r] at hr
  have hsum : ((∑ j : Fin m, ‖M.col r j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← hr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.col_apply, RCLike.star_def, Complex.conj_mul',
      Complex.ofReal_pow]
  exact Complex.ofReal_injective hsum

private lemma zeroPadMatrix_map_conjTranspose_mul_self {N q : ℕ} (hq : q ≤ N) :
    ((zeroPadMatrix N q).map Complex.ofReal)ᴴ * (zeroPadMatrix N q).map Complex.ofReal = 1 := by
  ext i j
  have hentry := congrFun (congrFun (zeroPadMatrix_transpose_mul hq) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hentry, Matrix.one_apply]
  split_ifs <;> simp

private lemma rowRestrictMatrix_map_mulVec_apply {p N : ℕ} (hp : p ≤ N) (x : Fin N → ℂ)
    (j : Fin p) :
    ((rowRestrictMatrix p N).map Complex.ofReal *ᵥ x) j = x (Fin.castLE hp j) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE hp j)]
  · simp
  · intro n _ hn
    have hne : (j : ℕ) ≠ n := fun h ↦ hn (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma conjTranspose_rowRestrictMatrix_map (p N : ℕ) :
    ((rowRestrictMatrix p N).map Complex.ofReal)ᴴ = (zeroPadMatrix N p).map Complex.ofReal := by
  ext k j
  simp [Matrix.conjTranspose_apply, eq_comm]

private lemma conjTranspose_zeroPadMatrix_map (N q : ℕ) :
    ((zeroPadMatrix N q).map Complex.ofReal)ᴴ = (rowRestrictMatrix q N).map Complex.ofReal := by
  ext k j
  simp [Matrix.conjTranspose_apply, eq_comm]

private lemma sum_filter_lt_eq_sum_castLE {N p : ℕ} (hp : p ≤ N) (f : Fin N → ℝ) :
    ∑ j : Fin N, (if j.1 < p then f j else 0) = ∑ j : Fin p, f (Fin.castLE hp j) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun j _ ↦ Fin.castLE hp j) (fun j _ ↦ by simp [j.2])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hp h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
  exact ⟨⟨n.1, hn⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma split_sum_lt_add_ge {N p : ℕ} (hp : p ≤ N) (f : Fin N → ℝ) :
    ∑ j : Fin p, f (Fin.castLE hp j) + ∑ j : Fin N, (if p ≤ j.1 then f j else 0) =
      ∑ j : Fin N, f j := by
  rw [← sum_filter_lt_eq_sum_castLE hp f, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < p
  · simp [hj, not_le.mpr hj]
  · simp [hj, not_lt.mp hj]

/-- **Time-frequency passband energy localization for right singular vectors (Section 3.4)**:
given unit vectors `v : Fin q → ℂ`, `u : Fin p → ℂ` with `A *ᵥ v = (σ : ℂ) • u`, the zero-padded
`N`-point DFT `X := F_N *ᵥ (E_q *ᵥ v)` has total energy `N`, passband energy `σ ^ 2` on the first
`p` frequencies, and out-of-band energy `N - σ ^ 2` on the remaining `N - p` frequencies. -/
theorem passband_energy_zeroPad_dft_eq {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {v : Fin q → ℂ} {u : Fin p → ℂ} {σ : ℝ}
    (hv_norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin q))‖ = 1)
    (hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p))‖ = 1)
    (hAv : fourierWindow N p q *ᵥ v = (σ : ℂ) • u) :
    let X : Fin N → ℂ :=
      discreteFourierMatrix N *ᵥ ((zeroPadMatrix N q).map Complex.ofReal *ᵥ v)
    ∑ j : Fin N, ‖X j‖ ^ 2 = (N : ℝ) ∧
      ∑ j : Fin p, ‖X (Fin.castLE hp j)‖ ^ 2 = σ ^ 2 ∧
      ∑ j : Fin N, (if p ≤ j.1 then ‖X j‖ ^ 2 else 0) = (N : ℝ) - σ ^ 2 := by
  intro X
  let z : Fin N → ℂ := (zeroPadMatrix N q).map Complex.ofReal *ᵥ v
  have hz_dot : star z ⬝ᵥ z = 1 := by
    calc star z ⬝ᵥ z
        = star v ⬝ᵥ ((((zeroPadMatrix N q).map Complex.ofReal)ᴴ *
            (zeroPadMatrix N q).map Complex.ofReal) *ᵥ v) := by
          dsimp [z]
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
      _ = star v ⬝ᵥ v := by
          rw [zeroPadMatrix_map_conjTranspose_mul_self hq, one_mulVec]
      _ = 1 := by
          rw [star_dotProduct_self_eq_sum_norm_sq, sum_norm_sq_eq_one_of_norm_toLp hv_norm,
            Complex.ofReal_one]
  have hX_total : ∑ j : Fin N, ‖X j‖ ^ 2 = (N : ℝ) := by
    have hdot : star X ⬝ᵥ X = (N : ℂ) := by
      calc star X ⬝ᵥ X
          = star z ⬝ᵥ (((discreteFourierMatrix N)ᴴ * discreteFourierMatrix N) *ᵥ z) := by
            dsimp [X]
            rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
        _ = star z ⬝ᵥ ((N : ℂ) • z) := by
            rw [discreteFourierMatrix_conjTranspose_mul_self N, smul_mulVec, one_mulVec]
        _ = (N : ℂ) * (star z ⬝ᵥ z) := by rw [dotProduct_smul, smul_eq_mul]
        _ = (N : ℂ) := by rw [hz_dot, mul_one]
    rw [star_dotProduct_self_eq_sum_norm_sq] at hdot
    exact Complex.ofReal_injective (by simpa using hdot)
  have hX_pass : ∑ j : Fin p, ‖X (Fin.castLE hp j)‖ ^ 2 = σ ^ 2 := by
    have hcoord (j : Fin p) : X (Fin.castLE hp j) = (σ : ℂ) * u j := by
      rw [← rowRestrictMatrix_map_mulVec_apply hp X j]
      dsimp [X]
      rw [← fourierWindow_mulVec_eq_rowRestrict_dft_zeroPad hp hq v, hAv, Pi.smul_apply,
        smul_eq_mul]
    simp_rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum, sum_norm_sq_eq_one_of_norm_toLp hu_norm, mul_one]
  have hX_stop : ∑ j : Fin N, (if p ≤ j.1 then ‖X j‖ ^ 2 else 0) = (N : ℝ) - σ ^ 2 := by
    have hsplit := split_sum_lt_add_ge hp (fun j ↦ ‖X j‖ ^ 2)
    linarith
  exact ⟨hX_total, hX_pass, hX_stop⟩

/-- **Dual time-frequency passband energy localization for left singular vectors (Section 3.4)**:
given unit vectors `v : Fin q → ℂ`, `u : Fin p → ℂ` with `Aᴴ *ᵥ u = (σ : ℂ) • v`, the zero-padded
inverse DFT `Y := F_Nᴴ *ᵥ (E_p *ᵥ u)` has total energy `N`, passband energy `σ ^ 2` on the first
`q` indices, and out-of-band energy `N - σ ^ 2` on the remaining `N - q` indices. -/
theorem passband_energy_zeroPad_idft_eq {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {v : Fin q → ℂ} {u : Fin p → ℂ} {σ : ℝ}
    (hv_norm : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin q))‖ = 1)
    (hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p))‖ = 1)
    (hAu : (fourierWindow N p q)ᴴ *ᵥ u = (σ : ℂ) • v) :
    let Y : Fin N → ℂ :=
      (discreteFourierMatrix N)ᴴ *ᵥ ((zeroPadMatrix N p).map Complex.ofReal *ᵥ u)
    ∑ k : Fin N, ‖Y k‖ ^ 2 = (N : ℝ) ∧
      ∑ k : Fin q, ‖Y (Fin.castLE hq k)‖ ^ 2 = σ ^ 2 ∧
      ∑ k : Fin N, (if q ≤ k.1 then ‖Y k‖ ^ 2 else 0) = (N : ℝ) - σ ^ 2 := by
  intro Y
  let w : Fin N → ℂ := (zeroPadMatrix N p).map Complex.ofReal *ᵥ u
  have hw_dot : star w ⬝ᵥ w = 1 := by
    calc star w ⬝ᵥ w
        = star u ⬝ᵥ ((((zeroPadMatrix N p).map Complex.ofReal)ᴴ *
            (zeroPadMatrix N p).map Complex.ofReal) *ᵥ u) := by
          dsimp [w]
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
      _ = star u ⬝ᵥ u := by
          rw [zeroPadMatrix_map_conjTranspose_mul_self hp, one_mulVec]
      _ = 1 := by
          rw [star_dotProduct_self_eq_sum_norm_sq, sum_norm_sq_eq_one_of_norm_toLp hu_norm,
            Complex.ofReal_one]
  have hY_total : ∑ k : Fin N, ‖Y k‖ ^ 2 = (N : ℝ) := by
    have hdot : star Y ⬝ᵥ Y = (N : ℂ) := by
      calc star Y ⬝ᵥ Y
          = star w ⬝ᵥ ((discreteFourierMatrix N * (discreteFourierMatrix N)ᴴ) *ᵥ w) := by
            dsimp [Y]
            rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
        _ = star w ⬝ᵥ ((N : ℂ) • w) := by
            rw [discreteFourierMatrix_mul_conjTranspose N, smul_mulVec, one_mulVec]
        _ = (N : ℂ) * (star w ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul]
        _ = (N : ℂ) := by rw [hw_dot, mul_one]
    rw [star_dotProduct_self_eq_sum_norm_sq] at hdot
    exact Complex.ofReal_injective (by simpa using hdot)
  have hY_pass : ∑ k : Fin q, ‖Y (Fin.castLE hq k)‖ ^ 2 = σ ^ 2 := by
    have hAh :
        (fourierWindow N p q)ᴴ =
          (rowRestrictMatrix q N).map Complex.ofReal * (discreteFourierMatrix N)ᴴ *
            (zeroPadMatrix N p).map Complex.ofReal := by
      rw [fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad hp hq, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_zeroPadMatrix_map, conjTranspose_rowRestrictMatrix_map,
        Matrix.mul_assoc]
    have hcoord (k : Fin q) : Y (Fin.castLE hq k) = (σ : ℂ) * v k := by
      rw [← rowRestrictMatrix_map_mulVec_apply hq Y k]
      dsimp [Y]
      rw [mulVec_mulVec, mulVec_mulVec, ← hAh, hAu, Pi.smul_apply, smul_eq_mul]
    simp_rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum, sum_norm_sq_eq_one_of_norm_toLp hv_norm, mul_one]
  have hY_stop : ∑ k : Fin N, (if q ≤ k.1 then ‖Y k‖ ^ 2 else 0) = (N : ℝ) - σ ^ 2 := by
    have hsplit := split_sum_lt_add_ge hq (fun k ↦ ‖Y k‖ ^ 2)
    linarith
  exact ⟨hY_total, hY_pass, hY_stop⟩

/-- **Frequency localization of the constructive P-DPSS SVD basis (Section 3.4)**: for `N ≠ 0`,
`p ≤ N`, and `q ≤ N`, every active singular pair `(U.col r, V.col r)` (`r : Fin (min p q)`) from
`exists_reduced_prolate_svd` satisfies both the forward DFT passband localization identity on
`F_N *ᵥ (E_q *ᵥ V.col r)` and the dual inverse DFT passband localization identity on
`F_Nᴴ *ᵥ (E_p *ᵥ U.col r)` with passband energy `σ_r ^ 2` and out-of-band energy `N - σ_r ^ 2`. -/
theorem prolate_svd_frequency_localization {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ∃ (vtilde : Fin (min p q) → Fin q → ℝ) (utilde : Fin (min p q) → Fin p → ℝ)
      (phase : Fin (min p q) → ℂ),
      let σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
      let V : Matrix (Fin q) (Fin (min p q)) ℂ :=
        Matrix.of fun k r ↦ prolateRightSingularVec N p q (vtilde r) k
      let U : Matrix (Fin p) (Fin (min p q)) ℂ :=
        Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (utilde r)) j
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      fourierWindow N p q = U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * Vᴴ ∧
      ∀ r : Fin (min p q),
        let X : Fin N → ℂ :=
          discreteFourierMatrix N *ᵥ ((zeroPadMatrix N q).map Complex.ofReal *ᵥ V.col r)
        let Y : Fin N → ℂ :=
          (discreteFourierMatrix N)ᴴ *ᵥ ((zeroPadMatrix N p).map Complex.ofReal *ᵥ U.col r)
        (∑ j : Fin N, ‖X j‖ ^ 2 = (N : ℝ)) ∧
        (∑ j : Fin p, ‖X (Fin.castLE hp j)‖ ^ 2 = σ r.1 ^ 2) ∧
        (∑ j : Fin N, (if p ≤ j.1 then ‖X j‖ ^ 2 else 0) = (N : ℝ) - σ r.1 ^ 2) ∧
        (∑ k : Fin N, ‖Y k‖ ^ 2 = (N : ℝ)) ∧
        (∑ k : Fin q, ‖Y (Fin.castLE hq k)‖ ^ 2 = σ r.1 ^ 2) ∧
        (∑ k : Fin N, (if q ≤ k.1 then ‖Y k‖ ^ 2 else 0) = (N : ℝ) - σ r.1 ^ 2) := by
  obtain ⟨vtilde, utilde, _, phase, _, _, _, _, _, hrest⟩ :=
    exists_reduced_prolate_svd hp hq (N := N)
  dsimp only at hrest
  rcases hrest with ⟨hUU, hVV, hcol, hSVD, _⟩
  refine ⟨vtilde, utilde, phase, hUU, hVV, hSVD, fun r ↦ ?_⟩
  have hVr_norm :
      ‖(WithLp.toLp 2 ((Matrix.of fun k s ↦
          prolateRightSingularVec N p q (vtilde s) k).col r) : EuclideanSpace ℂ (Fin q))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hVV r
  have hUr_norm :
      ‖(WithLp.toLp 2 ((Matrix.of fun j s ↦
          (phase s • prolateLeftSingularVec N p q (utilde s)) j).col r) :
        EuclideanSpace ℂ (Fin p))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hUU r
  obtain ⟨_, _, hAv, hAu, _⟩ := hcol r
  obtain ⟨hX1, hX2, hX3⟩ := passband_energy_zeroPad_dft_eq hp hq hVr_norm hUr_norm hAv
  obtain ⟨hY1, hY2, hY3⟩ := passband_energy_zeroPad_idft_eq hp hq hVr_norm hUr_norm hAu
  exact ⟨hX1, hX2, hX3, hY1, hY2, hY3⟩

/-- **Parseval plateau bound (Section 3.1, `fouriersub.tex:296–300, 156`)**: for any threshold
`τ > 0`, the number `K` of singular values of `fourierWindow N p q` at least `τ` satisfies
`K * τ ^ 2 ≤ p * q` (unconditionally for all `N, p, q : ℕ`). -/
theorem card_singularValues_fourierWindow_ge_le (N p q : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ((Finset.univ.filter fun k : Fin q ↦
      τ ≤ (toEuclideanLin (fourierWindow N p q)).singularValues k).card : ℝ) * τ ^ 2 ≤
      (p : ℝ) * (q : ℝ) := by
  let S : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q ↦
      τ ≤ (toEuclideanLin (fourierWindow N p q)).singularValues k
  calc ((S.card : ℕ) : ℝ) * τ ^ 2
      = ∑ _k ∈ S, τ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hle : τ ≤ (toEuclideanLin (fourierWindow N p q)).singularValues k :=
          (Finset.mem_filter.mp hk).2
        exact pow_le_pow_left₀ hτ.le hle 2
    _ ≤ ∑ k : Fin q, (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
    _ = (p : ℝ) * (q : ℝ) := sum_sq_singularValues_fourierWindow N p q

/-- **Plateau bound at `τ = √N` (Section 3.1)**: for `N ≠ 0`, the number of singular values of
`fourierWindow N p q` at least `√N` is at most `p * q / N`. -/
theorem card_singularValues_fourierWindow_ge_sqrt_le (N p q : ℕ) [NeZero N] :
    ((Finset.univ.filter fun k : Fin q ↦
      Real.sqrt N ≤ (toEuclideanLin (fourierWindow N p q)).singularValues k).card : ℝ) ≤
      (p : ℝ) * (q : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hbound := card_singularValues_fourierWindow_ge_le N p q hτ
  rw [Real.sq_sqrt hNpos.le] at hbound
  exact (le_div_iff₀ hNpos).mpr hbound

end PassbandAndPlateau

/-! ### 3. Concrete Joint Intended-Domain SVD Witnesses (`(3, 2, 2)`, `(3, 1, 2)`, `(3, 2, 1)`) -/

section JointWitnesses

private lemma norm_inv_sqrt_two_pair_real (s : ℝ) (hs : s ^ 2 = 1) :
    ‖(WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • ![1, s]) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, mul_pow, one_pow, mul_one]
  linear_combination 2 * hsq2 + ((Real.sqrt 2)⁻¹ ^ 2) * hs

private lemma orthonormal_hadamard_two :
    Orthonormal ℝ
      (fun r : Fin 2 ↦
        (WithLp.toLp 2 (![(Real.sqrt 2)⁻¹ • ![1, 1], (Real.sqrt 2)⁻¹ • ![1, -1]] r) :
          EuclideanSpace ℝ (Fin 2))) := by
  refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
  fin_cases r₁ <;> fin_cases r₂
  · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
    change ‖(WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • ![1, 1]) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1
    rw [norm_inv_sqrt_two_pair_real 1 (by norm_num), one_pow]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    dsimp
    ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    dsimp
    ring
  · simp only [↓reduceIte, real_inner_self_eq_norm_sq]
    change ‖(WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • ![1, -1]) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1
    rw [norm_inv_sqrt_two_pair_real (-1) (by norm_num), one_pow]

private lemma orthonormal_fin_one_unit :
    Orthonormal ℝ
      (fun r : Fin 1 ↦ (WithLp.toLp 2 ((fun _ ↦ ![1]) r) : EuclideanSpace ℝ (Fin 1))) := by
  refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
  fin_cases r₁; fin_cases r₂
  simp only [↓reduceIte, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp

private lemma conjTranspose_mul_eq_one_of_orthonormal_cols {p m : ℕ}
    (U : Matrix (Fin p) (Fin m) ℂ)
    (hU : Orthonormal ℂ (fun r : Fin m ↦ (WithLp.toLp 2 (U.col r) : EuclideanSpace ℂ (Fin p)))) :
    Uᴴ * U = 1 := by
  classical
  rw [orthonormal_iff_ite] at hU
  ext r₁ r₂
  have h := hU r₁ r₂
  rw [PiLp.inner_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply, Matrix.col_apply, RCLike.inner_apply, RCLike.star_def,
    mul_comm]

private lemma orthonormal_phase_left_cols {N p q m : ℕ} {u : Fin m → Fin p → ℝ}
    {phase : Fin m → ℂ} (hphase : ∀ r, ‖phase r‖ = 1)
    (hu : Orthonormal ℝ (fun r : Fin m ↦ (WithLp.toLp 2 (u r) : EuclideanSpace ℝ (Fin p)))) :
    let U : Matrix (Fin p) (Fin m) ℂ :=
      Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (u r)) j
    Uᴴ * U = 1 := by
  classical
  dsimp only
  refine conjTranspose_mul_eq_one_of_orthonormal_cols _ ?_
  have hu_left := orthonormal_prolateLeftSingularVec N p q hu
  refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
  have hcol (r : Fin m) :
      (WithLp.toLp 2 ((Matrix.of fun j s ↦
          (phase s • prolateLeftSingularVec N p q (u s)) j).col r) :
        EuclideanSpace ℂ (Fin p)) =
        phase r • (WithLp.toLp 2 (prolateLeftSingularVec N p q (u r)) :
          EuclideanSpace ℂ (Fin p)) :=
    WithLp.ofLp_injective 2 (by ext j; rfl)
  rw [hcol r₁, hcol r₂, inner_smul_left, inner_smul_right,
    (orthonormal_iff_ite.mp hu_left) r₁ r₂]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte, mul_one]
    rw [Complex.conj_mul', hphase r₁, Complex.ofReal_one, one_pow]
  · simp [hr]

private lemma eigenvalues₀_fin_one_real (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : M.IsHermitian) :
    hM.eigenvalues₀ 0 = M 0 0 := by
  have heig := hM.mulVec_eigenvectorBasis 0
  let b0 := (hM.eigenvectorBasis 0).ofLp
  have hb0_ne : b0 0 ≠ 0 := fun h0 ↦ by
    have hn := hM.eigenvectorBasis.orthonormal.1 0
    have hzero : b0 = 0 := funext fun i ↦ by fin_cases i; exact h0
    exact absurd (WithLp.ofLp_injective 2 hzero) (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  have hrow := congrFun heig 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul] at hrow
  have hev : hM.eigenvalues 0 = M 0 0 := mul_right_cancel₀ hb0_ne hrow.symm
  let idx := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm 0
  have hdef : hM.eigenvalues 0 = hM.eigenvalues₀ idx := rfl
  have hidx : idx = 0 := Fin.ext (by have hi := idx.2; simp at hi; omega)
  rwa [hdef, hidx] at hev

private lemma periodicProlateMatrix_three_one_two_eq :
    periodicProlateMatrix 3 1 2 = Matrix.of ![![1, 1], ![1, 1]] := by
  ext j k
  fin_cases j <;> fin_cases k
  · simp [periodicProlateMatrix_apply]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, periodicProlateMatrix_apply, zero_ne_one,
      ↓reduceIte, Nat.cast_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
      Nat.mod_succ, zero_sub, neg_mul, one_mul, Nat.cast_ofNat, Nat.succ_eq_add_one,
      Nat.reduceAdd, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero]
    have hsin : Real.sin (-(Real.pi / 3)) ≠ 0 := by
      rw [Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by linarith [Real.pi_pos])).ne'
    rw [show (-Real.pi / 3 : ℝ) = -(Real.pi / 3) by ring]
    exact div_self hsin
  · simp [periodicProlateMatrix_apply]
  · simp [periodicProlateMatrix_apply]

private lemma exp_pi_I_div_six_eq :
    Complex.exp ((Real.pi : ℂ) * Complex.I / 6) =
      (Real.sqrt 3 : ℂ) / 2 + (1 / 2 : ℂ) * Complex.I := by
  rw [show (Real.pi : ℂ) * Complex.I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

private lemma exp_pi_I_div_three_eq :
    Complex.exp ((Real.pi : ℂ) * Complex.I / 3) =
      (1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  rw [show (Real.pi : ℂ) * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma exp_neg_pi_I_div_three_eq :
    Complex.exp (-(Real.pi : ℂ) * Complex.I / 3) =
      (1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  rw [show -(Real.pi : ℂ) * Complex.I / 3 = (-(Real.pi / 3) : ℝ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma exp_neg_two_pi_I_div_three_eq :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I / 3 = (-(2 * Real.pi / 3) : ℝ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma norm_exp_real_mul_I_div (r : ℝ) (n : ℕ) :
    ‖Complex.exp ((r : ℂ) * Complex.I / (n : ℂ))‖ = 1 := by
  rw [show (r : ℂ) * Complex.I / (n : ℂ) = ((r / (n : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Concrete square `(N, p, q) = (3, 2, 2)` joint intended-domain SVD witness**: explicitly
constructs the real orthonormal P-DPSS eigenbasis `vtilde = utilde`, phase factors
`![exp (πi/6), exp (-πi/3)]`, and full unitary matrices `U, V : unitaryGroup (Fin 2) ℂ`,
verifying `J(2, 2)` and `S(2, 2)` eigenvector equations, `σ₀ = √3`, `σ₁ = 1`, the full SVD
factorization `A = U * rectSigmaMatrix 2 2 σ * Vᴴ`, DFT unitarity and Parseval identities for
`F_2 * U` and `F_2 * V`, and passband localization energies `3` and `1`. -/
theorem fourierWindow_three_two_two_joint_svd_witness :
    let vtilde : Fin 2 → Fin 2 → ℝ :=
      ![(Real.sqrt 2)⁻¹ • ![1, 1], (Real.sqrt 2)⁻¹ • ![1, -1]]
    let utilde : Fin 2 → Fin 2 → ℝ :=
      ![(Real.sqrt 2)⁻¹ • ![1, 1], (Real.sqrt 2)⁻¹ • ![1, -1]]
    let phase : Fin 2 → ℂ :=
      ![Complex.exp ((Real.pi : ℂ) * Complex.I / 6), Complex.exp (-(Real.pi : ℂ) * Complex.I / 3)]
    let Um : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec 3 2 2 (utilde r)) j
    let Vm : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun k r ↦ prolateRightSingularVec 3 2 2 (vtilde r) k
    let σ := fun k ↦ (toEuclideanLin (fourierWindow 3 2 2)).singularValues k
    Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin 2))) ∧
    Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin 2))) ∧
    prolateTridiag 3 2 2 *ᵥ vtilde 0 = (-1 : ℝ) • vtilde 0 ∧
    prolateTridiag 3 2 2 *ᵥ vtilde 1 = (1 / 2 : ℝ) • vtilde 1 ∧
    periodicProlateMatrix 3 2 2 *ᵥ vtilde 0 = (3 : ℝ) • vtilde 0 ∧
    periodicProlateMatrix 3 2 2 *ᵥ vtilde 1 = (1 : ℝ) • vtilde 1 ∧
    σ 0 = Real.sqrt 3 ∧
    σ 1 = 1 ∧
    ∃ (U V : Matrix.unitaryGroup (Fin 2) ℂ),
      (U : Matrix (Fin 2) (Fin 2) ℂ) = Um ∧
      (V : Matrix (Fin 2) (Fin 2) ℂ) = Vm ∧
      fourierWindow 3 2 2 =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * rectSigmaMatrix 2 2 σ *
          (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      dftMatrix 2 * (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      dftMatrix 2 * (V : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (discreteFourierMatrix 2 * (U : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (discreteFourierMatrix 2 * (U : Matrix (Fin 2) (Fin 2) ℂ)) = (2 : ℂ) • 1 ∧
      (discreteFourierMatrix 2 * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (discreteFourierMatrix 2 * (V : Matrix (Fin 2) (Fin 2) ℂ)) = (2 : ℂ) • 1 ∧
      ∑ j : Fin 2,
        ‖(discreteFourierMatrix 3 *ᵥ ((zeroPadMatrix 3 2).map Complex.ofReal *ᵥ
          (V : Matrix (Fin 2) (Fin 2) ℂ).col 0)) (Fin.castLE (by decide) j)‖ ^ 2 = 3 ∧
      ∑ j : Fin 2,
        ‖(discreteFourierMatrix 3 *ᵥ ((zeroPadMatrix 3 2).map Complex.ofReal *ᵥ
          (V : Matrix (Fin 2) (Fin 2) ℂ).col 1)) (Fin.castLE (by decide) j)‖ ^ 2 = 1 := by
  intro vtilde utilde phase Um Vm σ
  have hortho :
      Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin 2))) :=
    orthonormal_hadamard_two
  rcases prolateTridiag_three_two_two_witness with ⟨_, _, hJ11, hJ1m1, _⟩
  rcases periodicProlateMatrix_three_two_two_witness with ⟨_, _, _, _, _, _, _, hS11, hS1m1, _, _,
    hσ0, hσ1, _⟩
  have hvJ0 : prolateTridiag 3 2 2 *ᵥ vtilde 0 = (-1 : ℝ) • vtilde 0 := by
    dsimp [vtilde]; rw [mulVec_smul, hJ11, smul_comm]
  have hvJ1 : prolateTridiag 3 2 2 *ᵥ vtilde 1 = (1 / 2 : ℝ) • vtilde 1 := by
    dsimp [vtilde]; rw [mulVec_smul, hJ1m1, smul_comm]
  have hvS0 : periodicProlateMatrix 3 2 2 *ᵥ vtilde 0 = (3 : ℝ) • vtilde 0 := by
    dsimp [vtilde]; rw [mulVec_smul, hS11, smul_comm]
  have hvS1 : periodicProlateMatrix 3 2 2 *ᵥ vtilde 1 = (1 : ℝ) • vtilde 1 := by
    dsimp [vtilde]; rw [mulVec_smul, hS1m1, smul_comm]
  have hph : ∀ r : Fin 2, ‖phase r‖ = 1 := fun r ↦ by
    fin_cases r
    · simpa [phase, mul_div_assoc] using norm_exp_real_mul_I_div Real.pi 6
    · simpa [phase, neg_div] using norm_exp_real_mul_I_div (-Real.pi) 3
  have hUm_orth : Umᴴ * Um = 1 := orthonormal_phase_left_cols (N := 3) (p := 2) (q := 2) hph hortho
  have hVm_orth : Vmᴴ * Vm = 1 :=
    conjTranspose_mul_eq_one_of_orthonormal_cols Vm
      (orthonormal_prolateRightSingularVec 3 2 2 hortho)
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Um, (Matrix.mem_unitaryGroup_iff').mpr hUm_orth⟩
  let V : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Vm, (Matrix.mem_unitaryGroup_iff').mpr hVm_orth⟩
  have hVVh : Vm * Vmᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hmul3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hE_p3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2) / 3) =
      (1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (1 / 2) / 3 : ℂ) =
        (Real.pi : ℂ) * Complex.I / 3 by ring, exp_pi_I_div_three_eq]
  have hE_m3 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) / 3) =
      (1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [show (-(2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) / 3 : ℂ) =
        -(Real.pi : ℂ) * Complex.I / 3 by ring, exp_neg_pi_I_div_three_eq]
  have hE_m3' : Complex.exp (-((Real.pi : ℂ) * Complex.I) / 3) =
      (1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [show (-((Real.pi : ℂ) * Complex.I) / 3 : ℂ) =
        -(Real.pi : ℂ) * Complex.I / 3 by ring, exp_neg_pi_I_div_three_eq]
  have hE_m23 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) / 3) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    rw [show (-(2 * (Real.pi : ℂ) * Complex.I) / 3 : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I / 3 by ring, exp_neg_two_pi_I_div_three_eq]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by rw [sq, hmul3]
  have hcb3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by rw [pow_succ, hsq3]
  have hAv0 : fourierWindow 3 2 2 *ᵥ Vm.col 0 = (Real.sqrt 3 : ℂ) • Um.col 0 := by
    ext j
    fin_cases j
    · simp only [Um, Vm, vtilde, utilde, phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        prolateRightSingularVec_apply, prolateLeftSingularVec_apply, fourierWindow_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      norm_num
      rw [hE_p3, exp_pi_I_div_six_eq]
      ring_nf
      rw [hsq3]
      ring
    · simp only [Um, Vm, vtilde, utilde, phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        prolateRightSingularVec_apply, prolateLeftSingularVec_apply, fourierWindow_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      norm_num
      rw [hE_m23, hE_p3, exp_pi_I_div_six_eq, hE_m3]
      ring_nf
      rw [Complex.I_sq, hsq3, hcb3]
      ring
  have hAv1 : fourierWindow 3 2 2 *ᵥ Vm.col 1 = (1 : ℂ) • Um.col 1 := by
    ext j
    fin_cases j
    · simp only [Um, Vm, vtilde, utilde, phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        prolateRightSingularVec_apply, prolateLeftSingularVec_apply, fourierWindow_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      norm_num
      rw [hE_p3, hE_m3']
      ring
    · simp only [Um, Vm, vtilde, utilde, phase, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        prolateRightSingularVec_apply, prolateLeftSingularVec_apply, fourierWindow_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      norm_num
      rw [hE_m23, hE_p3, hE_m3', hE_m3]
      ring_nf
      rw [Complex.I_sq, hsq3]
      ring
  have hSVD : fourierWindow 3 2 2 = Um * rectSigmaMatrix 2 2 σ * Vmᴴ := by
    have hmul : fourierWindow 3 2 2 * Vm = Um * rectSigmaMatrix 2 2 σ := by
      ext j k
      fin_cases k
      · change (fourierWindow 3 2 2 *ᵥ Vm.col 0) j = (Um * rectSigmaMatrix 2 2 σ) j 0
        rw [hAv0, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [σ, hσ0, rectSigmaMatrix_apply, Matrix.col_apply]; ring
      · change (fourierWindow 3 2 2 *ᵥ Vm.col 1) j = (Um * rectSigmaMatrix 2 2 σ) j 1
        rw [hAv1, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [σ, hσ1, rectSigmaMatrix_apply, Matrix.col_apply]
    calc fourierWindow 3 2 2
        = (fourierWindow 3 2 2 * Vm) * Vmᴴ := by rw [Matrix.mul_assoc, hVVh, Matrix.mul_one]
      _ = Um * rectSigmaMatrix 2 2 σ * Vmᴴ := by rw [hmul]
  have hV0_norm : ‖(WithLp.toLp 2 (Vm.col 0) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hVm_orth 0
  have hV1_norm : ‖(WithLp.toLp 2 (Vm.col 1) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hVm_orth 1
  have hU0_norm : ‖(WithLp.toLp 2 (Um.col 0) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hUm_orth 0
  have hU1_norm : ‖(WithLp.toLp 2 (Um.col 1) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hUm_orth 1
  obtain ⟨_, hpass0, _⟩ := passband_energy_zeroPad_dft_eq (N := 3) (p := 2) (q := 2)
    (by decide) (by decide) hV0_norm hU0_norm hAv0
  obtain ⟨_, hpass1, _⟩ := passband_energy_zeroPad_dft_eq (N := 3) (p := 2) (q := 2)
    (by decide) (by decide) hV1_norm hU1_norm hAv1
  rw [Real.sq_sqrt (by norm_num)] at hpass0
  rw [one_pow] at hpass1
  refine ⟨hortho, hortho, hvJ0, hvJ1, hvS0, hvS1, hσ0, hσ1, U, V, rfl, rfl, hSVD,
    dftMatrix_mul_mem_unitaryGroup U, dftMatrix_mul_mem_unitaryGroup V,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hUm_orth,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hVm_orth,
    hpass0, hpass1⟩

/-- **Concrete rectangular `p < q` `(N, p, q) = (3, 1, 2)` joint intended-domain SVD witness**:
explicitly constructs `vtilde`, `utilde`, and full unitary matrices `U : unitaryGroup (Fin 1) ℂ`
(`U = 1`) and `V : unitaryGroup (Fin 2) ℂ`, verifying `J(1, 2)`/`S(1, 2)` and `J(2, 1)`/`S(2, 1)`
eigenvector equations, `σ₀ = √2`, `σ₁ = 0`, `rank = 1`, `A = U * rectSigmaMatrix 1 2 σ * Vᴴ`,
DFT orthogonality/unitarity for `F_1 * U` and `F_2 * V`, and passband energy `2`. -/
theorem fourierWindow_three_one_two_joint_svd_witness :
    let vtilde : Fin 2 → Fin 2 → ℝ :=
      ![(Real.sqrt 2)⁻¹ • ![1, 1], (Real.sqrt 2)⁻¹ • ![1, -1]]
    let utilde : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1]
    let Um : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun j r ↦ prolateLeftSingularVec 3 1 2 (utilde r) j
    let Vm : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun k r ↦ prolateRightSingularVec 3 1 2 (vtilde r) k
    let σ := fun k ↦ (toEuclideanLin (fourierWindow 3 1 2)).singularValues k
    Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin 2))) ∧
    Orthonormal ℝ (fun r : Fin 1 ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin 1))) ∧
    prolateTridiag 3 1 2 *ᵥ vtilde 0 = (-1 / 2 : ℝ) • vtilde 0 ∧
    prolateTridiag 3 1 2 *ᵥ vtilde 1 = (1 : ℝ) • vtilde 1 ∧
    periodicProlateMatrix 3 1 2 *ᵥ vtilde 0 = (2 : ℝ) • vtilde 0 ∧
    periodicProlateMatrix 3 1 2 *ᵥ vtilde 1 = (0 : ℝ) • vtilde 1 ∧
    prolateTridiag 3 2 1 *ᵥ utilde 0 = (-1 / 2 : ℝ) • utilde 0 ∧
    periodicProlateMatrix 3 2 1 *ᵥ utilde 0 = (2 : ℝ) • utilde 0 ∧
    (fourierWindow 3 1 2).rank = 1 ∧
    σ 0 = Real.sqrt 2 ∧
    σ 1 = 0 ∧
    Um = 1 ∧
    Vm = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]] ∧
    ∃ (U : Matrix.unitaryGroup (Fin 1) ℂ) (V : Matrix.unitaryGroup (Fin 2) ℂ),
      (U : Matrix (Fin 1) (Fin 1) ℂ) = Um ∧
      (V : Matrix (Fin 2) (Fin 2) ℂ) = Vm ∧
      fourierWindow 3 1 2 =
        (U : Matrix (Fin 1) (Fin 1) ℂ) * rectSigmaMatrix 1 2 σ *
          (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      dftMatrix 1 * (U : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      dftMatrix 2 * (V : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (discreteFourierMatrix 1 * (U : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
        (discreteFourierMatrix 1 * (U : Matrix (Fin 1) (Fin 1) ℂ)) = (1 : ℂ) • 1 ∧
      (discreteFourierMatrix 2 * (V : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (discreteFourierMatrix 2 * (V : Matrix (Fin 2) (Fin 2) ℂ)) = (2 : ℂ) • 1 ∧
      ∑ j : Fin 1,
        ‖(discreteFourierMatrix 3 *ᵥ ((zeroPadMatrix 3 2).map Complex.ofReal *ᵥ
          (V : Matrix (Fin 2) (Fin 2) ℂ).col 0)) (Fin.castLE (by decide) j)‖ ^ 2 = 2 := by
  intro vtilde utilde Um Vm σ
  have hv_ortho :
      Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin 2))) :=
    orthonormal_hadamard_two
  have hu_ortho :
      Orthonormal ℝ (fun r : Fin 1 ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin 1))) :=
    orthonormal_fin_one_unit
  rcases prolateTridiag_three_one_two_and_two_one_witness with
    ⟨_, hJ1_1m1, hJ1_11, _, _, _, hJ2_eq⟩
  have hvJ0 : prolateTridiag 3 1 2 *ᵥ vtilde 0 = (-1 / 2 : ℝ) • vtilde 0 := by
    dsimp [vtilde]; rw [mulVec_smul, hJ1_11, smul_comm]
  have hvJ1 : prolateTridiag 3 1 2 *ᵥ vtilde 1 = (1 : ℝ) • vtilde 1 := by
    dsimp [vtilde]; rw [mulVec_smul, hJ1_1m1, smul_comm]
  have hvS0 : periodicProlateMatrix 3 1 2 *ᵥ vtilde 0 = (2 : ℝ) • vtilde 0 := by
    rw [periodicProlateMatrix_three_one_two_eq]
    dsimp [vtilde]; rw [mulVec_smul, smul_comm]; congr 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hvS1 : periodicProlateMatrix 3 1 2 *ᵥ vtilde 1 = (0 : ℝ) • vtilde 1 := by
    rw [periodicProlateMatrix_three_one_two_eq]
    dsimp [vtilde]; rw [mulVec_smul, smul_comm]; congr 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have huJ0 : prolateTridiag 3 2 1 *ᵥ utilde 0 = (-1 / 2 : ℝ) • utilde 0 := by
    rw [hJ2_eq]
    ext i; fin_cases i; simp [utilde, Matrix.mulVec, dotProduct]
  have huS0 : periodicProlateMatrix 3 2 1 *ᵥ utilde 0 = (2 : ℝ) • utilde 0 := by
    ext i; fin_cases i; simp [utilde, Matrix.mulVec, dotProduct]
  have hrank : (fourierWindow 3 1 2).rank = 1 := by
    rw [rank_fourierWindow (by decide) (by decide)]
    decide
  have hσ0 : σ 0 = Real.sqrt 2 := by
    change (toEuclideanLin (fourierWindow 3 1 2)).singularValues
      ((0 : Fin (Fintype.card (Fin 1))) : ℕ) = Real.sqrt 2
    rw [singularValues_fourierWindow_eq_sqrt_eigenvalues₀_swap (N := 3) (p := 1) 2 (by decide) 0,
      eigenvalues₀_fin_one_real _ (isHermitian_periodicProlateMatrix 3 2 1),
      periodicProlateMatrix_apply_self]
    norm_num
  have hσ1 : σ 1 = 0 := by
    dsimp [σ]
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, hrank]
  have hUm_eq : Um = 1 := by
    ext j r; fin_cases j; fin_cases r
    simp [Um, utilde, prolateLeftSingularVec_apply]
  have hVm_eq : Vm = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]] := by
    ext k r; fin_cases k <;> fin_cases r <;>
    · simp [Vm, vtilde, prolateRightSingularVec_apply]
  have hUm_orth : Umᴴ * Um = 1 := by rw [hUm_eq, conjTranspose_one, Matrix.one_mul]
  have hVm_orth : Vmᴴ * Vm = 1 :=
    conjTranspose_mul_eq_one_of_orthonormal_cols Vm
      (orthonormal_prolateRightSingularVec 3 1 2 hv_ortho)
  let U : Matrix.unitaryGroup (Fin 1) ℂ := ⟨Um, (Matrix.mem_unitaryGroup_iff').mpr hUm_orth⟩
  let V : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Vm, (Matrix.mem_unitaryGroup_iff').mpr hVm_orth⟩
  have hVVh : Vm * Vmᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hmul2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hAv0 : fourierWindow 3 1 2 *ᵥ Vm.col 0 = (Real.sqrt 2 : ℂ) • Um.col 0 := by
    ext j; fin_cases j
    simp only [Um, Vm, vtilde, utilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      prolateRightSingularVec_apply, prolateLeftSingularVec_apply, fourierWindow_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
    norm_num
    have hsqrt2C : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ hsqrt2C
    rw [mul_add, mul_inv_cancel₀ hsqrt2C, hmul2]
    norm_num
  have hAv1 : fourierWindow 3 1 2 *ᵥ Vm.col 1 = 0 := by
    ext j; fin_cases j
    simp [Vm, vtilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.col_apply,
      prolateRightSingularVec_apply, fourierWindow_apply]
  have hSVD : fourierWindow 3 1 2 = Um * rectSigmaMatrix 1 2 σ * Vmᴴ := by
    have hmul : fourierWindow 3 1 2 * Vm = Um * rectSigmaMatrix 1 2 σ := by
      ext j k; fin_cases j; fin_cases k
      · change (fourierWindow 3 1 2 *ᵥ Vm.col 0) 0 = (Um * rectSigmaMatrix 1 2 σ) 0 0
        rw [hAv0, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        simp [σ, hσ0, rectSigmaMatrix_apply, Matrix.col_apply]; ring
      · change (fourierWindow 3 1 2 *ᵥ Vm.col 1) 0 = (Um * rectSigmaMatrix 1 2 σ) 0 1
        rw [hAv1, Pi.zero_apply, Matrix.mul_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        simp [rectSigmaMatrix_apply]
    calc fourierWindow 3 1 2
        = (fourierWindow 3 1 2 * Vm) * Vmᴴ := by rw [Matrix.mul_assoc, hVVh, Matrix.mul_one]
      _ = Um * rectSigmaMatrix 1 2 σ * Vmᴴ := by rw [hmul]
  have hV0_norm : ‖(WithLp.toLp 2 (Vm.col 0) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hVm_orth 0
  have hU0_norm : ‖(WithLp.toLp 2 (Um.col 0) : EuclideanSpace ℂ (Fin 1))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hUm_orth 0
  obtain ⟨_, hpass, _⟩ := passband_energy_zeroPad_dft_eq (N := 3) (p := 1) (q := 2)
    (by decide) (by decide) hV0_norm hU0_norm hAv0
  rw [Real.sq_sqrt (by norm_num)] at hpass
  refine ⟨hv_ortho, hu_ortho, hvJ0, hvJ1, hvS0, hvS1, huJ0, huS0, hrank, hσ0, hσ1, hUm_eq, hVm_eq,
    U, V, rfl, rfl, hSVD, dftMatrix_mul_mem_unitaryGroup U, dftMatrix_mul_mem_unitaryGroup V,
    by simpa using discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hUm_orth,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hVm_orth, hpass⟩

/-- **Concrete rectangular `p > q` `(N, p, q) = (3, 2, 1)` joint intended-domain SVD witness**:
explicitly constructs `vtilde`, `utilde`, and full unitary matrices `U : unitaryGroup (Fin 2) ℂ`
and `V : unitaryGroup (Fin 1) ℂ` (`V = 1`), verifying `J(2, 1)`/`S(2, 1)` and `J(1, 2)`/`S(1, 2)`
eigenvector equations, `σ₀ = √2`, `rank = 1`, `A = U * rectSigmaMatrix 2 1 σ * Vᴴ`, DFT
orthogonality/unitarity for `F_2 * U` and `F_1 * V`, and passband energy `2`. -/
theorem fourierWindow_three_two_one_joint_svd_witness :
    let vtilde : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1]
    let utilde : Fin 2 → Fin 2 → ℝ :=
      ![(Real.sqrt 2)⁻¹ • ![1, 1], (Real.sqrt 2)⁻¹ • ![1, -1]]
    let Um : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun j r ↦ prolateLeftSingularVec 3 2 1 (utilde r) j
    let Vm : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun k r ↦ prolateRightSingularVec 3 2 1 (vtilde r) k
    let σ := fun k ↦ (toEuclideanLin (fourierWindow 3 2 1)).singularValues k
    Orthonormal ℝ (fun r : Fin 1 ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin 1))) ∧
    Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin 2))) ∧
    prolateTridiag 3 2 1 *ᵥ vtilde 0 = (-1 / 2 : ℝ) • vtilde 0 ∧
    periodicProlateMatrix 3 2 1 *ᵥ vtilde 0 = (2 : ℝ) • vtilde 0 ∧
    prolateTridiag 3 1 2 *ᵥ utilde 0 = (-1 / 2 : ℝ) • utilde 0 ∧
    prolateTridiag 3 1 2 *ᵥ utilde 1 = (1 : ℝ) • utilde 1 ∧
    periodicProlateMatrix 3 1 2 *ᵥ utilde 0 = (2 : ℝ) • utilde 0 ∧
    periodicProlateMatrix 3 1 2 *ᵥ utilde 1 = (0 : ℝ) • utilde 1 ∧
    (fourierWindow 3 2 1).rank = 1 ∧
    σ 0 = Real.sqrt 2 ∧
    Um = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]] ∧
    Vm = 1 ∧
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (V : Matrix.unitaryGroup (Fin 1) ℂ),
      (U : Matrix (Fin 2) (Fin 2) ℂ) = Um ∧
      (V : Matrix (Fin 1) (Fin 1) ℂ) = Vm ∧
      fourierWindow 3 2 1 =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * rectSigmaMatrix 2 1 σ *
          (V : Matrix (Fin 1) (Fin 1) ℂ)ᴴ ∧
      dftMatrix 2 * (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      dftMatrix 1 * (V : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      (discreteFourierMatrix 2 * (U : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (discreteFourierMatrix 2 * (U : Matrix (Fin 2) (Fin 2) ℂ)) = (2 : ℂ) • 1 ∧
      (discreteFourierMatrix 1 * (V : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
        (discreteFourierMatrix 1 * (V : Matrix (Fin 1) (Fin 1) ℂ)) = (1 : ℂ) • 1 ∧
      ∑ j : Fin 2,
        ‖(discreteFourierMatrix 3 *ᵥ ((zeroPadMatrix 3 1).map Complex.ofReal *ᵥ
          (V : Matrix (Fin 1) (Fin 1) ℂ).col 0)) (Fin.castLE (by decide) j)‖ ^ 2 = 2 := by
  intro vtilde utilde Um Vm σ
  have hv_ortho :
      Orthonormal ℝ (fun r : Fin 1 ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin 1))) :=
    orthonormal_fin_one_unit
  have hu_ortho :
      Orthonormal ℝ (fun r : Fin 2 ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin 2))) :=
    orthonormal_hadamard_two
  rcases prolateTridiag_three_one_two_and_two_one_witness with
    ⟨_, hJ1_1m1, hJ1_11, _, _, _, hJ2_eq⟩
  have hvJ0 : prolateTridiag 3 2 1 *ᵥ vtilde 0 = (-1 / 2 : ℝ) • vtilde 0 := by
    rw [hJ2_eq]
    ext i; fin_cases i; simp [vtilde, Matrix.mulVec, dotProduct]
  have hvS0 : periodicProlateMatrix 3 2 1 *ᵥ vtilde 0 = (2 : ℝ) • vtilde 0 := by
    ext i; fin_cases i; simp [vtilde, Matrix.mulVec, dotProduct]
  have huJ0 : prolateTridiag 3 1 2 *ᵥ utilde 0 = (-1 / 2 : ℝ) • utilde 0 := by
    dsimp [utilde]; rw [mulVec_smul, hJ1_11, smul_comm]
  have huJ1 : prolateTridiag 3 1 2 *ᵥ utilde 1 = (1 : ℝ) • utilde 1 := by
    dsimp [utilde]; rw [mulVec_smul, hJ1_1m1, smul_comm]
  have huS0 : periodicProlateMatrix 3 1 2 *ᵥ utilde 0 = (2 : ℝ) • utilde 0 := by
    rw [periodicProlateMatrix_three_one_two_eq]
    dsimp [utilde]; rw [mulVec_smul, smul_comm]; congr 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have huS1 : periodicProlateMatrix 3 1 2 *ᵥ utilde 1 = (0 : ℝ) • utilde 1 := by
    rw [periodicProlateMatrix_three_one_two_eq]
    dsimp [utilde]; rw [mulVec_smul, smul_comm]; congr 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrank : (fourierWindow 3 2 1).rank = 1 := by
    rw [rank_fourierWindow (by decide) (by decide)]
    decide
  have hσ0 : σ 0 = Real.sqrt 2 := by
    change (toEuclideanLin (fourierWindow 3 2 1)).singularValues
      ((0 : Fin (Fintype.card (Fin 1))) : ℕ) = Real.sqrt 2
    rw [singularValues_fourierWindow_eq_sqrt_eigenvalues₀ (N := 3) (q := 1) 2 (by decide) 0,
      eigenvalues₀_fin_one_real _ (isHermitian_periodicProlateMatrix 3 2 1),
      periodicProlateMatrix_apply_self]
    norm_num
  have hUm_eq : Um = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![1, 1], ![1, -1]] := by
    ext j r; fin_cases j <;> fin_cases r <;>
    · simp [Um, utilde, prolateLeftSingularVec_apply]
  have hVm_eq : Vm = 1 := by
    ext k r; fin_cases k; fin_cases r
    simp [Vm, vtilde, prolateRightSingularVec_apply]
  have hUm_orth : Umᴴ * Um = 1 :=
    conjTranspose_mul_eq_one_of_orthonormal_cols Um
      (orthonormal_prolateLeftSingularVec 3 2 1 hu_ortho)
  have hVm_orth : Vmᴴ * Vm = 1 := by rw [hVm_eq, conjTranspose_one, Matrix.one_mul]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Um, (Matrix.mem_unitaryGroup_iff').mpr hUm_orth⟩
  let V : Matrix.unitaryGroup (Fin 1) ℂ := ⟨Vm, (Matrix.mem_unitaryGroup_iff').mpr hVm_orth⟩
  have hVVh : Vm * Vmᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  have hAv0 : fourierWindow 3 2 1 *ᵥ Vm.col 0 = (Real.sqrt 2 : ℂ) • Um.col 0 := by
    ext j; fin_cases j <;>
    · simp only [Um, Vm, vtilde, utilde, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.col_apply, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, prolateRightSingularVec_apply, prolateLeftSingularVec_apply,
        fourierWindow_apply, Matrix.cons_val_zero, Fin.val_zero]
      norm_num
  have hSVD : fourierWindow 3 2 1 = Um * rectSigmaMatrix 2 1 σ * Vmᴴ := by
    have hmul : fourierWindow 3 2 1 * Vm = Um * rectSigmaMatrix 2 1 σ := by
      ext j k; fin_cases k
      change (fourierWindow 3 2 1 *ᵥ Vm.col 0) j = (Um * rectSigmaMatrix 2 1 σ) j 0
      rw [hAv0, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j <;> (simp [σ, hσ0, rectSigmaMatrix_apply, Matrix.col_apply]; ring)
    calc fourierWindow 3 2 1
        = (fourierWindow 3 2 1 * Vm) * Vmᴴ := by rw [Matrix.mul_assoc, hVVh, Matrix.mul_one]
      _ = Um * rectSigmaMatrix 2 1 σ * Vmᴴ := by rw [hmul]
  have hV0_norm : ‖(WithLp.toLp 2 (Vm.col 0) : EuclideanSpace ℂ (Fin 1))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hVm_orth 0
  have hU0_norm : ‖(WithLp.toLp 2 (Um.col 0) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_col_eq_one_of_conjTranspose_mul_eq_one hUm_orth 0
  obtain ⟨_, hpass, _⟩ := passband_energy_zeroPad_dft_eq (N := 3) (p := 2) (q := 1)
    (by decide) (by decide) hV0_norm hU0_norm hAv0
  rw [Real.sq_sqrt (by norm_num)] at hpass
  refine ⟨hv_ortho, hu_ortho, hvJ0, hvS0, huJ0, huJ1, huS0, huS1, hrank, hσ0, hUm_eq, hVm_eq,
    U, V, rfl, rfl, hSVD, dftMatrix_mul_mem_unitaryGroup U, dftMatrix_mul_mem_unitaryGroup V,
    discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hUm_orth,
    by simpa using discreteFourierMatrix_mul_conjTranspose_mul_self_of_isometry hVm_orth, hpass⟩

end JointWitnesses

end Papers.arxiv_2208_12583
