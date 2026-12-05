module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bauckhage, Thore Gerlach, Nico
   Piatkowski, "QUBOs for Sorting Lists and Building Trees", arXiv:2203.08815,
   https://arxiv.org/abs/2203.08815. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_08815.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vectorization Lemma, Permutation Matrix Characterization, and QUBO Lagrangian

Formalizes:

* **Appendix Lemma 1 (`main.tex:462–498`, `lem:1`)**: For `M ∈ ℝ^{n × n}` and `v ∈ ℝ^n`,
  `Mᵀ v = (I_n ⊗ vᵀ) vec(M)` via the block-row decomposition `u_i` of `main.tex:481–497`.
* **Section 1.1 (`main.tex:130–136`)**: Characterization of `Matrix.IsPermutationMatrix P` via
  `P ∈ {0, 1}^{n × n}`, `P 1 = 1`, `Pᵀ 1 = 1`, and equivalence with binary doubly stochastic
  matrices (`doublyStochastic`).
* **Section 2 (`main.tex:180–239`, Eqs. `eq:matN`, `eq:qubo-step2`, `eq:matCr`, `eq:matCc`,
  `eq:matR`, `eq:vecR`)**: Kronecker vectorization identities `Zᵀ n = N z`, `Z 1 = C_r z`,
  `Zᵀ 1 = C_c z`, squared Euclidean penalty expansions, symmetry of `R`, and the Lagrangian
  reformulation `L(z, λ_r, λ_c) = zᵀ R z + rᵀ z`.
-/

public section

namespace Papers.arxiv_2203_08815

open Matrix
open scoped BigOperators

/-! ### Appendix Lemma 1: Vectorization Identity (`main.tex:462–498`, `lem:1`) -/

/-- The `i`-th block-sparse row vector `u_i ∈ ℝ^{n²}` containing `v` in block `i` and `0` in all
other blocks (`main.tex:483`). -/
def blockRowVec {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : Fin (n * n) → ℝ :=
  fun k ↦ if (finProdFinEquiv.symm k).1 = i then v (finProdFinEquiv.symm k).2 else 0

/-- Row `i` of `I_n ⊗ vᵀ` equals the block-sparse vector `u_i` (`main.tex:487–497`). -/
theorem kronEyeRow_row_eq_blockRowVec {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    kronEyeRow v i = blockRowVec v i := by
  ext k
  obtain ⟨⟨c, r⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [kronEyeRow_apply]
  simp only [blockRowVec, Equiv.symm_apply_apply]
  by_cases h : i = c
  · subst h; simp
  · have h' : c ≠ i := Ne.symm h
    simp [h, h']

/-- The inner product `u_iᵀ vec(M)` equals the `i`-th coordinate of `Mᵀ v` (`main.tex:485`). -/
theorem blockRowVec_dotProduct_vecMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin n) :
    blockRowVec v i ⬝ᵥ vecMat M = (Mᵀ *ᵥ v) i := by
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [blockRowVec, vecMat_apply, Equiv.symm_apply_apply, ↓reduceIte, transpose_apply]
    ring
  · intro c _ hc
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [blockRowVec, hc]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Appendix Lemma 1 (explicit formula, `main.tex:470–476`, `lem:1`)**:
For every `M ∈ ℝ^{n × n}` and `v ∈ ℝ^n`, with `m = vec(M)` and `V = I_n ⊗ vᵀ`,
`Mᵀ v = V m`. -/
theorem lemma1_vectorization_explicit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Mᵀ *ᵥ v = kronEyeRow v *ᵥ vecMat M := by
  ext i
  symm
  change kronEyeRow v i ⬝ᵥ vecMat M = (Mᵀ *ᵥ v) i
  rw [kronEyeRow_row_eq_blockRowVec, blockRowVec_dotProduct_vecMat]

/-- **Appendix Lemma 1 (existential form, `main.tex:462–469`, `lem:1`)**:
For every `M ∈ ℝ^{n × n}` and `v ∈ ℝ^n`, there exist `m ∈ ℝ^{n²}` and `V ∈ ℝ^{n × n²}`
such that `Mᵀ v = V m`. -/
theorem lemma1_vectorization {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∃ (m : Fin (n * n) → ℝ) (V : Matrix (Fin n) (Fin (n * n)) ℝ), Mᵀ *ᵥ v = V *ᵥ m :=
  ⟨vecMat M, kronEyeRow v, lemma1_vectorization_explicit M v⟩

/-! ### Section 2 Kronecker Vectorization Identities (`main.tex:180–195`) -/

/-- `Zᵀ n = N z` for `z = vec(Z)` and `N = I_n ⊗ nᵀ` (`main.tex:184`, `eq:qubo-step2`). -/
theorem matN_mulVec_vecMat {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (nvec : Fin n → ℝ) :
    Zᵀ *ᵥ nvec = matN nvec *ᵥ vecMat Z := by
  rw [matN_eq]
  exact lemma1_vectorization_explicit Z nvec

/-- Matricized form of `eq:qubo-step2`: `N z = mat(z)ᵀ n` for every `z ∈ ℝ^{n²}`. -/
theorem matN_mulVec_eq {n : ℕ} (nvec : Fin n → ℝ) (z : Fin (n * n) → ℝ) :
    matN nvec *ᵥ z = (matVec z)ᵀ *ᵥ nvec := by
  simpa only [vecMat_matVec] using (matN_mulVec_vecMat (matVec z) nvec).symm

/-- Companion identity for `vᵀ ⊗ I_n`: `(vᵀ ⊗ I_n) vec(M) = M v`. -/
theorem kronRowEye_mulVec_vecMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    M *ᵥ v = kronRowEye v *ᵥ vecMat M := by
  ext i
  symm
  change kronRowEye v i ⬝ᵥ vecMat M = (M *ᵥ v) i
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro r _ hr
    have hne : i ≠ r := Ne.symm hr
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Row-sum vectorization identity `Z 1 = C_r z` for `z = vec(Z)` (`main.tex:190`). -/
theorem matCr_mulVec_vecMat {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    Z *ᵥ (1 : Fin n → ℝ) = matCr n *ᵥ vecMat Z := by
  rw [matCr_eq]
  exact kronRowEye_mulVec_vecMat Z 1

/-- Matricized form of `Z 1 = C_r z`: `C_r z = mat(z) 1`. -/
theorem matCr_mulVec_eq {n : ℕ} (z : Fin (n * n) → ℝ) :
    matCr n *ᵥ z = matVec z *ᵥ (1 : Fin n → ℝ) := by
  simpa only [vecMat_matVec] using (matCr_mulVec_vecMat (matVec z)).symm

/-- Column-sum vectorization identity `Zᵀ 1 = C_c z` for `z = vec(Z)` (`main.tex:191`). -/
theorem matCc_mulVec_vecMat {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    Zᵀ *ᵥ (1 : Fin n → ℝ) = matCc n *ᵥ vecMat Z := by
  rw [matCc_eq]
  exact lemma1_vectorization_explicit Z 1

/-- Matricized form of `Zᵀ 1 = C_c z`: `C_c z = mat(z)ᵀ 1`. -/
theorem matCc_mulVec_eq {n : ℕ} (z : Fin (n * n) → ℝ) :
    matCc n *ᵥ z = (matVec z)ᵀ *ᵥ (1 : Fin n → ℝ) := by
  simpa only [vecMat_matVec] using (matCc_mulVec_vecMat (matVec z)).symm

/-- Identity linking `-(Z x)ᵀ n` and `-xᵀ Zᵀ n` (`main.tex:163–168`). -/
theorem neg_dotProduct_mulVec_eq {n : ℕ} (x nvec : Fin n → ℝ)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    -((Z *ᵥ x) ⬝ᵥ nvec) = -(x ⬝ᵥ (Zᵀ *ᵥ nvec)) := by
  rw [dotProduct_comm (Z *ᵥ x) nvec, dotProduct_mulVec, ← mulVec_transpose,
    dotProduct_comm (Zᵀ *ᵥ nvec) x]

/-- Objective equality between the matrix LP (`eq:qubo-step1`) and vector LP (`eq:qubo-step3`). -/
theorem objective_vec_eq_matrix {n : ℕ} (x nvec : Fin n → ℝ) (z : Fin (n * n) → ℝ) :
    -(x ⬝ᵥ (matN nvec *ᵥ z)) = -((matVec z *ᵥ x) ⬝ᵥ nvec) := by
  rw [matN_mulVec_eq, ← neg_dotProduct_mulVec_eq]

/-! ### Section 1.1: Permutation Matrix Characterization (`main.tex:130–136`) -/

private theorem exists_unique_one_of_binary_sum_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hbin : ∀ j, f j = 0 ∨ f j = 1) (hsum : ∑ j, f j = 1) :
    ∃ j, f j = 1 ∧ ∀ k, k ≠ j → f k = 0 := by
  classical
  have hnonneg : ∀ j, 0 ≤ f j := fun j ↦ by
    rcases hbin j with h | h <;> linarith
  have hex : ∃ j, f j = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ j, f j = 0 := fun j ↦ (hbin j).resolve_right (hall j)
    have : ∑ j, f j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun k hkj ↦ ?_⟩
  rcases hbin k with hk | hk
  · exact hk
  · exfalso
    have hpair : f j + f k ≤ ∑ i, f i := by
      have hsub : ({j, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnonneg i
      rwa [Finset.sum_pair (Ne.symm hkj)] at hle
    linarith

/-- **Permutation matrix characterization (`main.tex:131–135`)**:
A real `n × n` matrix `P` is a permutation matrix (`Matrix.IsPermutationMatrix P`) if and only
if `P ∈ {0, 1}^{n × n}`, `P 1 = 1`, and `Pᵀ 1 = 1`. -/
theorem isPermutationMatrix_iff_binary_row_col_sum {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsPermutationMatrix P ↔ IsBinaryMatrix P ∧ P *ᵥ 1 = 1 ∧ Pᵀ *ᵥ 1 = 1 := by
  rw [Matrix.isPermutationMatrix_iff_unique_one, isBinaryMatrix_iff]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      obtain ⟨j₀, hj₀, hrest⟩ := hrow i
      by_cases h : j = j₀
      · right; subst h; exact hj₀
      · left; exact hrest j h
    · ext i
      obtain ⟨j₀, hj₀, hrest⟩ := hrow i
      rw [mulVec, dotProduct, Pi.one_apply]
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro k _ hk; simp [hrest k hk]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · ext j
      obtain ⟨i₀, hi₀, hrest⟩ := hcol j
      rw [mulVec, dotProduct, Pi.one_apply]
      rw [Finset.sum_eq_single i₀]
      · simp [transpose_apply, hi₀]
      · intro k _ hk; simp [transpose_apply, hrest k hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
  · rintro ⟨hbin, hrow1, hcol1⟩
    constructor
    · intro i
      have hsum : ∑ j, P i j = 1 := by
        have hi := congr_fun hrow1 i
        simpa [mulVec, dotProduct] using hi
      exact exists_unique_one_of_binary_sum_eq_one (fun j ↦ hbin i j) hsum
    · intro j
      have hsum : ∑ i, P i j = 1 := by
        have hj := congr_fun hcol1 j
        simpa [mulVec, dotProduct, transpose_apply] using hj
      exact exists_unique_one_of_binary_sum_eq_one (fun i ↦ hbin i j) hsum

/-- Equivalence between `Matrix.IsPermutationMatrix P` and being a binary doubly stochastic matrix
(`Mathlib.Analysis.Convex.DoublyStochasticMatrix`). -/
theorem isPermutationMatrix_iff_binary_doublyStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.IsPermutationMatrix P ↔ IsBinaryMatrix P ∧ P ∈ doublyStochastic ℝ (Fin n) := by
  rw [isPermutationMatrix_iff_binary_row_col_sum, mem_doublyStochastic]
  constructor
  · rintro ⟨hbin, hr, hc⟩
    refine ⟨hbin, fun i j ↦ ?_, hr, ?_⟩
    · rcases (isBinaryMatrix_iff P).mp hbin i j with h | h <;> linarith
    · rw [← mulVec_transpose]; exact hc
  · rintro ⟨hbin, _, hr, hc⟩
    exact ⟨hbin, hr, by rwa [mulVec_transpose]⟩

/-- Vectorized permutation-matrix characterization: `mat(z)` is a permutation matrix iff `z` is
binary and satisfies `C_r z = 1` and `C_c z = 1` (`main.tex:190–206`). -/
theorem isPermutationMatrix_matVec_iff {n : ℕ} (z : Fin (n * n) → ℝ) :
    Matrix.IsPermutationMatrix (matVec z) ↔
      IsBinaryVec z ∧ matCr n *ᵥ z = 1 ∧ matCc n *ᵥ z = 1 := by
  rw [isPermutationMatrix_iff_binary_row_col_sum, isBinaryMatrix_matVec_iff,
    matCr_mulVec_eq, matCc_mulVec_eq]

/-! ### Squared Euclidean Penalty Expansions and QUBO Lagrangian (`main.tex:212–239`) -/

/-- `sqNorm v` agrees with the squared `L²` norm on Mathlib's `EuclideanSpace ℝ (Fin n)`. -/
theorem sqNorm_eq_euclidean_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    sqNorm v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sqNorm_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- `v = 1` if and only if `‖v - 1‖² = 0` (`main.tex:214–215`). -/
theorem eq_one_iff_sqNorm_sub_one_eq_zero {n : ℕ} (v : Fin n → ℝ) :
    v = (1 : Fin n → ℝ) ↔ sqNorm (v - 1) = 0 := by
  rw [sqNorm_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  constructor
  · intro hv i _
    rw [hv, sub_self, Pi.zero_apply, sq_eq_zero_iff]
  · intro h
    ext i
    have hi : (v i - 1) ^ 2 = 0 := h i (Finset.mem_univ i)
    have hsub : v i - 1 = 0 := sq_eq_zero_iff.mp hi
    simp only [Pi.one_apply]
    linarith

private theorem one_dotProduct_one (n : ℕ) : (1 : Fin n → ℝ) ⬝ᵥ (1 : Fin n → ℝ) = n := by
  simp [dotProduct]

/-- Quadratic expansion of `‖A z - 1‖²` (`main.tex:219–220`). -/
theorem sqNorm_mulVec_sub_one_expand {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (z : Fin m → ℝ) :
    sqNorm (A *ᵥ z - 1) =
      z ⬝ᵥ ((Aᵀ * A) *ᵥ z) - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ z)) + (1 : Fin n → ℝ) ⬝ᵥ 1 := by
  rw [sqNorm_eq_dotProduct, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_comm (A *ᵥ z) 1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    dotProduct_comm ((Aᵀ * A) *ᵥ z) z]
  ring

/-- Expansion of `‖C_r z - 1‖²` (`main.tex:219`). -/
theorem sqNorm_matCr_sub_one_expand {n : ℕ} (z : Fin (n * n) → ℝ) :
    sqNorm (matCr n *ᵥ z - 1) =
      z ⬝ᵥ (((matCr n)ᵀ * matCr n) *ᵥ z) - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (matCr n *ᵥ z)) + n := by
  rw [sqNorm_mulVec_sub_one_expand, one_dotProduct_one]

/-- Expansion of `‖C_c z - 1‖²` (`main.tex:220`). -/
theorem sqNorm_matCc_sub_one_expand {n : ℕ} (z : Fin (n * n) → ℝ) :
    sqNorm (matCc n *ᵥ z - 1) =
      z ⬝ᵥ (((matCc n)ᵀ * matCc n) *ᵥ z) - 2 * ((1 : Fin n → ℝ) ⬝ᵥ (matCc n *ᵥ z)) + n := by
  rw [sqNorm_mulVec_sub_one_expand, one_dotProduct_one]

/-- The Lagrangian equals the penalized objective minus `(λ_r + λ_c) n` (`main.tex:223–228`). -/
theorem quboLagrangian_eq_penalized_sub_const {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (z : Fin (n * n) → ℝ) :
    quboLagrangian x nvec lamR lamC z =
      -(x ⬝ᵥ (matN nvec *ᵥ z))
        + lamR * sqNorm (matCr n *ᵥ z - 1)
        + lamC * sqNorm (matCc n *ᵥ z - 1)
        - (lamR + lamC) * n := by
  rw [quboLagrangian_eq, sqNorm_matCr_sub_one_expand, sqNorm_matCc_sub_one_expand]
  ring

/-- Algebraic equivalence between the Lagrangian `L(z, λ_r, λ_c)` (`main.tex:225–231`) and the
QUBO objective `zᵀ R z + rᵀ z` (`main.tex:236–242`, `eq:matR`, `eq:vecR`, `eq:qubo-step4`). -/
theorem quboLagrangian_eq_quboObj {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (z : Fin (n * n) → ℝ) :
    quboLagrangian x nvec lamR lamC z =
      quboObj (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z := by
  rw [quboLagrangian_eq, quboObj_eq, quboMatR_eq, quboVecR_eq]
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  rw [sub_dotProduct, neg_dotProduct, smul_dotProduct]
  rw [transpose_add, transpose_smul, transpose_smul, add_mulVec, smul_mulVec, smul_mulVec,
    add_dotProduct, smul_dotProduct, smul_dotProduct]
  rw [mulVec_transpose, ← dotProduct_mulVec]
  rw [mulVec_transpose, ← dotProduct_mulVec]
  rw [mulVec_transpose, ← dotProduct_mulVec]
  simp only [smul_eq_mul]
  ring

/-- Direct penalty decomposition of the QUBO objective (`main.tex:223–243`). -/
theorem quboObj_eq_penalized_sub_const {n : ℕ} (x nvec : Fin n → ℝ) (lamR lamC : ℝ)
    (z : Fin (n * n) → ℝ) :
    quboObj (quboMatR n lamR lamC) (quboVecR x nvec lamR lamC) z =
      -(x ⬝ᵥ (matN nvec *ᵥ z))
        + lamR * sqNorm (matCr n *ᵥ z - 1)
        + lamC * sqNorm (matCc n *ᵥ z - 1)
        - (lamR + lamC) * n := by
  rw [← quboLagrangian_eq_quboObj, quboLagrangian_eq_penalized_sub_const]

/-- The QUBO matrix `R = λ_r C_rᵀ C_r + λ_c C_cᵀ C_c` (`eq:matR`) is symmetric. -/
theorem quboMatR_isSymm (n : ℕ) (lamR lamC : ℝ) : (quboMatR n lamR lamC).IsSymm := by
  rw [Matrix.IsSymm, quboMatR_eq, transpose_add, transpose_smul, transpose_smul,
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]

end Papers.arxiv_2203_08815
