module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Follow the Math!: The
   mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert)
   vector spaces", arXiv:2208.00384 (v1), https://arxiv.org/abs/2208.00384v1, DOI:
   https://doi.org/10.1007/s10701-022-00608-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2208_00384.LogicalEntropy
public import Papers.arxiv_2208_00384.Partitions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Density Matrices and Partition Measurement

Formalization of Section 5 ("Formulation using density matrices") of `arXiv:2208.00384v1`,
expressing finite set partitions and logical entropy via real-valued classical density matrices,
the set version of the Born rule, the Classical Lüders Mixture Operation Theorem, the set version
of the Measuring Measurement Theorem, the worked four-element example of Figure 6, and complete
families of partitions.

Recall Mathlib's order convention for `Finpartition (Finset.univ : Finset U)`: `π ≤ σ` means `π`
refines `σ` (`σ ≾ π` in the source paper), `⊥` is the discrete partition into singletons (`1_U`),
`⊤` is the indiscrete partition (`0_U` for nonempty `U`), and `π ⊓ σ` is the common refinement /
partition join (`π ∨ σ` in the source paper).

## Main declarations

- `Papers.arxiv_2208_00384.projMatrix`:
  diagonal projection matrix `P_S` onto a finite subset `S : Finset U`, together with idempotence
  `projMatrix_mul_self` and sandwich entry formula `projMatrix_mul_apply_mul_projMatrix`.
- `Papers.arxiv_2208_00384.blockDensityMatrix`,
  `Papers.arxiv_2208_00384.partitionDensityMatrix`:
  classical real-valued density matrices `ρ(B)` of a block and `ρ(π)` of a partition, convex
  decomposition `sum_blockProb_smul_blockDensityMatrix`, symmetry, unit trace, the set Born rule
  `trace_projMatrix_singleton_mul_partitionDensityMatrix`, purity
  `trace_partitionDensityMatrix_sq`, and logical entropy identity
  `logicalEntropy_eq_one_sub_trace_sq`.
- `Papers.arxiv_2208_00384.classicalLuders`,
  `Papers.arxiv_2208_00384.classicalLuders_partitionDensityMatrix`:
  the classical Lüders mixture operation `ρ̂ = ∑ C ∈ σ.parts, P_C ρ P_C` and Theorem 1
  (`classicalLuders σ (partitionDensityMatrix p π) = partitionDensityMatrix p (π ⊓ σ)`).
- `Papers.arxiv_2208_00384.sum_sq_zeroed_classicalLuders`,
  `Papers.arxiv_2208_00384.sum_sq_sub_classicalLuders_eq_sub`:
  Theorem 2 (Set version of Measuring Measurement Theorem), equating the sum of squares of the
  zeroed coherence entries to `h(π ⊓ σ) - h(π) = h(σ | π)`.
- `Papers.arxiv_2208_00384.rho4AbcD`, `Papers.arxiv_2208_00384.rho4AcBD`,
  `Papers.arxiv_2208_00384.classicalLuders_part4_example`,
  `Papers.arxiv_2208_00384.zeroed_sq_sum_part4_example`:
  the worked equiprobable `Fin 4` example (`{ac, bd} ∨ {abc, d} = {ac, b, d}`) of Figure 6.
- `Papers.arxiv_2208_00384.IsCompletePartitions`,
  `Papers.arxiv_2208_00384.partitionDensityMatrix_bot`:
  complete sets of partitions (`ℱ.inf id = ⊥`) and diagonalization of the discrete density
  matrix `ρ(⊥) = Matrix.diagonal p`.

## Source correspondence

- `FollowTheMathPaper2.tex` (`arXiv:2208.00384v1`):
  - Section 5 (`\section{Formulation using density matrices}`, lines 583–929) and Figure 6:
    `projMatrix`, `blockDensityMatrix`,
    `partitionDensityMatrix`, set Born rule, `logicalEntropy_eq_one_sub_trace_sq`,
    `classicalLuders`, Classical Lüders Mixture Operation Theorem (line 682), Set version of
    Measuring Measurement Theorem (line 727), the `Fin 4` worked example (lines 754–921), and
    complete sets of partitions (`IsCompletePartitions`, lines 922–929).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2208_00384

/-! ### 1. Diagonal projection matrices -/

section ProjectionMatrices

/-- The diagonal projection matrix `P_S` onto a subset `S : Finset U`, with diagonal entries
`1` for elements of `S` and `0` outside `S`. -/
def projMatrix {U : Type*} [DecidableEq U] (S : Finset U) : Matrix U U ℝ :=
  Matrix.diagonal fun u ↦ if u ∈ S then (1 : ℝ) else 0

/-- Definitional unfolding of `projMatrix`. -/
theorem projMatrix_def {U : Type*} [DecidableEq U] (S : Finset U) :
    projMatrix S = Matrix.diagonal fun u ↦ if u ∈ S then (1 : ℝ) else 0 := by
  unfold projMatrix; rfl

/-- Entry evaluation of `projMatrix S` at `(i, k)`. -/
@[simp]
theorem projMatrix_apply {U : Type*} [DecidableEq U] (S : Finset U) (i k : U) :
    projMatrix S i k = if i = k ∧ i ∈ S then (1 : ℝ) else 0 := by
  simp only [projMatrix_def, Matrix.diagonal_apply]
  by_cases hik : i = k <;> by_cases hi : i ∈ S <;> simp [hik, hi]

/-- `projMatrix S` is symmetric. -/
theorem projMatrix_isSymm {U : Type*} [DecidableEq U] (S : Finset U) :
    (projMatrix S).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, projMatrix_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- Every subset projection matrix `projMatrix S` is idempotent: `P_S * P_S = P_S`. -/
theorem projMatrix_mul_self {U : Type*} [Fintype U] [DecidableEq U] (S : Finset U) :
    projMatrix S * projMatrix S = projMatrix S := by
  ext i k
  simp only [projMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hik : i = k <;> by_cases hi : i ∈ S <;> simp [hik]

/-- Pre- and post-multiplying a matrix `M` by `projMatrix S` preserves entries `(i, k)` with
`i ∈ S ∧ k ∈ S` and zeroes all other entries. -/
theorem projMatrix_mul_apply_mul_projMatrix {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (M : Matrix U U ℝ) (i k : U) :
    (projMatrix S * M * projMatrix S) i k = if i ∈ S ∧ k ∈ S then M i k else 0 := by
  simp only [Matrix.mul_apply, projMatrix_apply, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  · simp [hk]

/-- Taking the trace of `projMatrix {u} * M` extracts the `(u, u)` diagonal entry of `M`. -/
theorem trace_projMatrix_singleton_mul {U : Type*} [Fintype U] [DecidableEq U]
    (u : U) (M : Matrix U U ℝ) :
    Matrix.trace (projMatrix ({u} : Finset U) * M) = M u u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projMatrix_apply, mem_singleton,
    ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  simp

end ProjectionMatrices

/-! ### 2. Classical density matrices of blocks and partitions -/

section DensityMatrices

/-- The classical real-valued density matrix `ρ(B)` of a block `B : Finset U` under point weights
`p : U → ℝ`, with `(i, k)`-entry `√(p i * p k) / Pr(B)` for `i, k ∈ B` (and `0` when
`Pr(B) = 0` or `(i, k) ∉ B ×ˢ B`). -/
noncomputable def blockDensityMatrix {U : Type*} [DecidableEq U]
    (p : U → ℝ) (B : Finset U) : Matrix U U ℝ :=
  Matrix.of fun i k ↦
    if i ∈ B ∧ k ∈ B then
      if blockProb p B = 0 then 0 else Real.sqrt (p i * p k) / blockProb p B
    else 0

/-- Definitional unfolding of `blockDensityMatrix`. -/
theorem blockDensityMatrix_def {U : Type*} [DecidableEq U] (p : U → ℝ) (B : Finset U) :
    blockDensityMatrix p B = Matrix.of fun i k ↦
      if i ∈ B ∧ k ∈ B then
        if blockProb p B = 0 then 0 else Real.sqrt (p i * p k) / blockProb p B
      else 0 := by
  unfold blockDensityMatrix; rfl

/-- Entry evaluation of `blockDensityMatrix p B` at `(i, k)`. -/
@[simp]
theorem blockDensityMatrix_apply {U : Type*} [DecidableEq U]
    (p : U → ℝ) (B : Finset U) (i k : U) :
    blockDensityMatrix p B i k =
      if i ∈ B ∧ k ∈ B then
        if blockProb p B = 0 then 0 else Real.sqrt (p i * p k) / blockProb p B
      else 0 := by
  unfold blockDensityMatrix; rfl

/-- `blockDensityMatrix p B` is symmetric. -/
theorem blockDensityMatrix_isSymm {U : Type*} [DecidableEq U] (p : U → ℝ) (B : Finset U) :
    (blockDensityMatrix p B).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, blockDensityMatrix_apply, and_comm (a := k ∈ B),
    mul_comm (p k) (p i)]

/-- For nonnegative weights `p` and a block `B` of nonzero probability, `blockDensityMatrix p B`
has trace `1`. -/
theorem trace_blockDensityMatrix {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) {B : Finset U} (hB : blockProb p B ≠ 0) :
    Matrix.trace (blockDensityMatrix p B) = 1 := by
  simp only [Matrix.trace, Matrix.diag, blockDensityMatrix_apply, and_self, hB, ↓reduceIte]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hdiag : ∀ i ∈ B, Real.sqrt (p i * p i) / blockProb p B = p i * (blockProb p B)⁻¹ := by
    intro i _
    rw [Real.sqrt_mul_self (hp i), div_eq_mul_inv]
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul, ← blockProb_def, mul_inv_cancel₀ hB]

/-- The classical real-valued density matrix `ρ(π)` of a partition `π` of
`Finset.univ : Finset U` with respect to point weights `p : U → ℝ`, with `(i, k)`-entry
`√(p i * p k)` when `(i, k) ∈ inditSet π` and `0` otherwise. -/
noncomputable def partitionDensityMatrix {U : Type*} [Fintype U] [DecidableEq U]
    (p : U → ℝ) (π : Finpartition (univ : Finset U)) : Matrix U U ℝ :=
  Matrix.of fun i k ↦ if (i, k) ∈ inditSet π then Real.sqrt (p i * p k) else 0

/-- Definitional unfolding of `partitionDensityMatrix`. -/
theorem partitionDensityMatrix_def {U : Type*} [Fintype U] [DecidableEq U]
    (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    partitionDensityMatrix p π =
      Matrix.of fun i k ↦ if (i, k) ∈ inditSet π then Real.sqrt (p i * p k) else 0 := by
  unfold partitionDensityMatrix; rfl

/-- Entry evaluation of `partitionDensityMatrix p π` at `(i, k)`. -/
@[simp]
theorem partitionDensityMatrix_apply {U : Type*} [Fintype U] [DecidableEq U]
    (p : U → ℝ) (π : Finpartition (univ : Finset U)) (i k : U) :
    partitionDensityMatrix p π i k =
      if (i, k) ∈ inditSet π then Real.sqrt (p i * p k) else 0 := by
  unfold partitionDensityMatrix; rfl

/-- For nonnegative weights `p : U → ℝ`, the probability-weighted mixture
`∑ B ∈ π.parts, blockProb p B • blockDensityMatrix p B` equals `partitionDensityMatrix p π`. -/
theorem sum_blockProb_smul_blockDensityMatrix {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (π : Finpartition (univ : Finset U)) :
    ∑ B ∈ π.parts, blockProb p B • blockDensityMatrix p B = partitionDensityMatrix p π := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockDensityMatrix_apply,
    partitionDensityMatrix_apply]
  have hterm : ∀ B ∈ π.parts,
      blockProb p B *
        (if i ∈ B ∧ k ∈ B then
          if blockProb p B = 0 then 0 else Real.sqrt (p i * p k) / blockProb p B
        else 0) =
      if i ∈ B ∧ k ∈ B then Real.sqrt (p i * p k) else 0 := by
    intro B _
    by_cases hik : i ∈ B ∧ k ∈ B
    · simp only [hik]
      by_cases h0 : blockProb p B = 0
      · simp only [h0, ↓reduceIte, zero_mul]
        rw [blockProb_def] at h0
        have hpi : p i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hp u).1 h0 i hik.1
        simp [hpi]
      · simp only [h0, ↓reduceIte]
        exact mul_div_cancel₀ _ h0
    · simp [hik]
  rw [Finset.sum_congr rfl hterm]
  by_cases hind : (i, k) ∈ inditSet π
  · simp only [hind, ↓reduceIte]
    obtain ⟨B₀, hB₀, hiB₀, hkB₀⟩ := mem_inditSet_iff_exists.1 hind
    rw [Finset.sum_eq_single B₀]
    · simp [hiB₀, hkB₀]
    · intro B hB hne
      have hnot : ¬ (i ∈ B ∧ k ∈ B) := fun ⟨hiB, _⟩ ↦
        Finset.disjoint_left.1 (π.disjoint hB hB₀ hne) hiB hiB₀
      simp [hnot]
    · intro hnotmem
      exact (hnotmem hB₀).elim
  · simp only [hind, ↓reduceIte]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hnot : ¬ (i ∈ B ∧ k ∈ B) := fun hik ↦
      hind (mem_inditSet_iff_exists.2 ⟨B, hB, hik.1, hik.2⟩)
    simp [hnot]

/-- `partitionDensityMatrix p π` is symmetric. -/
theorem partitionDensityMatrix_isSymm {U : Type*} [Fintype U] [DecidableEq U]
    (p : U → ℝ) (π : Finpartition (univ : Finset U)) :
    (partitionDensityMatrix p π).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, partitionDensityMatrix_apply, mul_comm (p k) (p i)]
  by_cases h : (k, i) ∈ inditSet π
  · simp [h, inditSet_symm h]
  · have h' : (i, k) ∉ inditSet π := fun h' ↦ h (inditSet_symm h')
    simp [h, h']

/-- For nonnegative weights `p`, the diagonal entries of `partitionDensityMatrix p π` equal `p`. -/
theorem partitionDensityMatrix_diag {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (π : Finpartition (univ : Finset U)) (u : U) :
    partitionDensityMatrix p π u u = p u := by
  simp only [partitionDensityMatrix_apply, refl_mem_inditSet, ↓reduceIte]
  exact Real.sqrt_mul_self (hp u)

/-- For a probability distribution `p` (`∀ u, 0 ≤ p u` and `∑ u, p u = 1`),
`partitionDensityMatrix p π` has trace `1`. -/
theorem trace_partitionDensityMatrix {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (hsum : ∑ u, p u = 1)
    (π : Finpartition (univ : Finset U)) :
    Matrix.trace (partitionDensityMatrix p π) = 1 := by
  simp only [Matrix.trace, Matrix.diag, partitionDensityMatrix_diag hp π]
  exact hsum

/-- **Set version of the Born Rule**: for nonnegative point weights `p`, the probability `p u` is
recovered as `Matrix.trace (projMatrix {u} * partitionDensityMatrix p π)`. -/
theorem trace_projMatrix_singleton_mul_partitionDensityMatrix {U : Type*} [Fintype U]
    [DecidableEq U] {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π : Finpartition (univ : Finset U)) (u : U) :
    Matrix.trace (projMatrix ({u} : Finset U) * partitionDensityMatrix p π) = p u := by
  rw [trace_projMatrix_singleton_mul, partitionDensityMatrix_diag hp π u]

/-- For nonnegative weights `p`, the trace of `partitionDensityMatrix p π ^ 2` equals the product
probability `prodProb p (inditSet π)`. -/
theorem trace_partitionDensityMatrix_sq_eq_prodProb {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (π : Finpartition (univ : Finset U)) :
    Matrix.trace (partitionDensityMatrix p π ^ 2) = prodProb p (inditSet π) := by
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, partitionDensityMatrix_apply]
  have hterm : ∀ i k : U,
      (if (i, k) ∈ inditSet π then Real.sqrt (p i * p k) else 0) *
        (if (k, i) ∈ inditSet π then Real.sqrt (p k * p i) else 0) =
      if (i, k) ∈ inditSet π then p i * p k else 0 := by
    intro i k
    by_cases h : (i, k) ∈ inditSet π
    · simp only [h, inditSet_symm h, ↓reduceIte, mul_comm (p k) (p i)]
      rw [← sq, Real.sq_sqrt (mul_nonneg (hp i) (hp k))]
    · simp [h]
  simp only [hterm]
  rw [← Fintype.sum_prod_type' (fun i k ↦ if (i, k) ∈ inditSet π then p i * p k else 0)]
  simp only [prodProb_def, ← Finset.sum_filter, Prod.mk.eta, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- **Purity formula**: for nonnegative point weights `p`, the trace of the squared density matrix
`ρ(π) ^ 2` equals the sum of squared block probabilities `∑ B ∈ π.parts, (blockProb p B) ^ 2`. -/
theorem trace_partitionDensityMatrix_sq {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (π : Finpartition (univ : Finset U)) :
    Matrix.trace (partitionDensityMatrix p π ^ 2) = ∑ B ∈ π.parts, (blockProb p B) ^ 2 := by
  rw [trace_partitionDensityMatrix_sq_eq_prodProb hp π, prodProb_inditSet_eq_sum_sq]

/-- **Logical entropy from density matrix purity**: for a probability distribution `p`,
`logicalEntropy p π = 1 - Matrix.trace (partitionDensityMatrix p π ^ 2)`. -/
theorem logicalEntropy_eq_one_sub_trace_sq {U : Type*} [Fintype U] [DecidableEq U]
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) (hsum : ∑ u, p u = 1)
    (π : Finpartition (univ : Finset U)) :
    logicalEntropy p π = 1 - Matrix.trace (partitionDensityMatrix p π ^ 2) := by
  rw [trace_partitionDensityMatrix_sq hp π, logicalEntropy_eq_one_sub_sum_sq hsum π]

end DensityMatrices

/-! ### 3. Classical Lüders mixture operation and Measuring Measurement Theorem -/

section LudersOperation

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The classical Lüders mixture operation `ρ̂ = ∑ C ∈ σ.parts, P_C ρ P_C` induced by a
measurement partition `σ` of `Finset.univ : Finset U` acting on a real matrix `ρ`. -/
def classicalLuders (σ : Finpartition (univ : Finset U)) (ρ : Matrix U U ℝ) : Matrix U U ℝ :=
  ∑ C ∈ σ.parts, projMatrix C * ρ * projMatrix C

/-- Definitional unfolding of `classicalLuders`. -/
theorem classicalLuders_def (σ : Finpartition (univ : Finset U)) (ρ : Matrix U U ℝ) :
    classicalLuders σ ρ = ∑ C ∈ σ.parts, projMatrix C * ρ * projMatrix C := by
  unfold classicalLuders; rfl

/-- **Classical Lüders Mixture Operation Theorem**: applying the Lüders mixture operation for a
measurement partition `σ` to the density matrix `ρ(π)` produces the density matrix `ρ(π ⊓ σ)` of
the common refinement (partition join) `π ⊓ σ`. -/
theorem classicalLuders_partitionDensityMatrix (p : U → ℝ)
    (π σ : Finpartition (univ : Finset U)) :
    classicalLuders σ (partitionDensityMatrix p π) = partitionDensityMatrix p (π ⊓ σ) := by
  ext i k
  simp only [classicalLuders_def, Matrix.sum_apply, projMatrix_mul_apply_mul_projMatrix,
    partitionDensityMatrix_apply, inditSet_inf, mem_inter]
  by_cases hσ : (i, k) ∈ inditSet σ
  · obtain ⟨C₀, hC₀, hiC₀, hkC₀⟩ := mem_inditSet_iff_exists.1 hσ
    rw [Finset.sum_eq_single C₀]
    · simp [hσ, hiC₀, hkC₀]
    · intro C hC hne
      have hnot : ¬ (i ∈ C ∧ k ∈ C) := fun ⟨hiC, _⟩ ↦
        Finset.disjoint_left.1 (σ.disjoint hC hC₀ hne) hiC hiC₀
      simp [hnot]
    · intro hnotmem
      exact (hnotmem hC₀).elim
  · have hsum0 :
        (∑ C ∈ σ.parts,
          if i ∈ C ∧ k ∈ C then
            if (i, k) ∈ inditSet π then Real.sqrt (p i * p k) else 0
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      have hnot : ¬ (i ∈ C ∧ k ∈ C) := fun hik ↦
        hσ (mem_inditSet_iff_exists.2 ⟨C, hC, hik.1, hik.2⟩)
      simp [hnot]
    rw [hsum0]
    simp [hσ]

/-- **Set version of Measuring Measurement Theorem (zeroed coherence pairs)**: for nonnegative
point weights `p`, the sum of squares of the entries of `ρ(π)` zeroed by the classical Lüders
mixture operation for `σ` (over `ditSet (π ⊓ σ) \ ditSet π`) equals the increase in logical
entropy `h(π ⊓ σ) - h(π)`. -/
theorem sum_sq_zeroed_classicalLuders {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    ∑ q ∈ ditSet (π ⊓ σ) \ ditSet π, ((partitionDensityMatrix p π) q.1 q.2) ^ 2 =
      logicalEntropy p (π ⊓ σ) - logicalEntropy p π := by
  have hterm : ∀ q ∈ ditSet (π ⊓ σ) \ ditSet π,
      ((partitionDensityMatrix p π) q.1 q.2) ^ 2 = p q.1 * p q.2 := by
    intro q hq
    have hnotdit : q ∉ ditSet π := (Finset.mem_sdiff.1 hq).2
    have hind : q ∈ inditSet π := notMem_ditSet_iff_mem_inditSet.1 hnotdit
    simp only [partitionDensityMatrix_apply, hind, ↓reduceIte]
    exact Real.sq_sqrt (mul_nonneg (hp q.1) (hp q.2))
  have hsdiff : ditSet (π ⊓ σ) \ ditSet π = ditSet σ \ ditSet π := by
    ext q
    simp only [Finset.mem_sdiff, ditSet_inf, Finset.mem_union]
    tauto
  rw [Finset.sum_congr rfl hterm, ← prodProb_def, hsdiff, ← condLogicalEntropy_def,
    condLogicalEntropy_eq_sub]

/-- **Set version of Measuring Measurement Theorem (conditional entropy form)**: the sum of
squares of the zeroed coherence entries equals the conditional logical entropy `h(σ | π)`. -/
theorem sum_sq_zeroed_classicalLuders_eq_condLogicalEntropy {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    ∑ q ∈ ditSet (π ⊓ σ) \ ditSet π, ((partitionDensityMatrix p π) q.1 q.2) ^ 2 =
      condLogicalEntropy p σ π := by
  rw [sum_sq_zeroed_classicalLuders hp π σ, condLogicalEntropy_eq_sub]

/-- **Set version of Measuring Measurement Theorem (matrix entrywise difference)**: the sum of
squared entry differences `(ρ(π) i k) ^ 2 - (classicalLuders σ ρ(π) i k) ^ 2` over all pairs
`(i, k) : U × U` equals `h(π ⊓ σ) - h(π)`. -/
theorem sum_sq_sub_classicalLuders_eq_sub {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    ∑ i : U, ∑ k : U,
      (((partitionDensityMatrix p π) i k) ^ 2 -
        ((classicalLuders σ (partitionDensityMatrix p π)) i k) ^ 2) =
      logicalEntropy p (π ⊓ σ) - logicalEntropy p π := by
  rw [classicalLuders_partitionDensityMatrix]
  have hsq_sum : ∀ τ : Finpartition (univ : Finset U),
      ∑ i : U, ∑ k : U, ((partitionDensityMatrix p τ) i k) ^ 2 = prodProb p (inditSet τ) := by
    intro τ
    have hdiag : ∀ i k : U,
        ((partitionDensityMatrix p τ) i k) ^ 2 =
          (partitionDensityMatrix p τ) i k * (partitionDensityMatrix p τ) k i := by
      intro i k
      rw [← (partitionDensityMatrix_isSymm p τ).apply i k, sq]
    simp only [hdiag, ← Matrix.mul_apply, ← sq]
    exact trace_partitionDensityMatrix_sq_eq_prodProb hp τ
  simp only [Finset.sum_sub_distrib, hsq_sum, ← compl_ditSet_eq_inditSet, prodProb_compl,
    logicalEntropy_def]
  ring

/-- Entrywise squared difference under `classicalLuders` equals `condLogicalEntropy p σ π`. -/
theorem sum_sq_sub_classicalLuders_eq_condLogicalEntropy {p : U → ℝ} (hp : ∀ u, 0 ≤ p u)
    (π σ : Finpartition (univ : Finset U)) :
    ∑ i : U, ∑ k : U,
      (((partitionDensityMatrix p π) i k) ^ 2 -
        ((classicalLuders σ (partitionDensityMatrix p π)) i k) ^ 2) =
      condLogicalEntropy p σ π := by
  rw [sum_sq_sub_classicalLuders_eq_sub hp π σ, condLogicalEntropy_eq_sub]

end LudersOperation

/-! ### 4. Worked `Fin 4` example (Figure 6) -/

section WorkedExampleFin4

/-- Pre-measurement density matrix `ρ({abc, d})` on equiprobable `Fin 4` (`0 = a, 1 = b, 2 = c,
3 = d`). -/
noncomputable def rho4AbcD : Matrix (Fin 4) (Fin 4) ℝ :=
  partitionDensityMatrix (uniformProb (Fin 4)) part4AbcD

/-- Post-measurement density matrix `ρ({ac, b, d})` on equiprobable `Fin 4`. -/
noncomputable def rho4AcBD : Matrix (Fin 4) (Fin 4) ℝ :=
  partitionDensityMatrix (uniformProb (Fin 4)) part4AcBD

/-- Explicit entries of `rho4AbcD`: `1 / 4` on `{0, 1, 2} × {0, 1, 2}` and `(3, 3)`, and `0`
elsewhere. -/
theorem rho4_abc_d_apply (i k : Fin 4) :
    rho4AbcD i k = if (i ≠ 3 ∧ k ≠ 3) ∨ (i = 3 ∧ k = 3) then (1 / 4 : ℝ) else 0 := by
  simp only [rho4AbcD, partitionDensityMatrix_apply, part4_abc_d_def, mem_inditSet_ker_iff,
    uniformProb_apply, Fintype.card_fin]
  have hsqrt : Real.sqrt ((1 / (4 : ℕ) : ℝ) * (1 / (4 : ℕ) : ℝ)) = 1 / 4 := by
    rw [show (1 / (4 : ℕ) : ℝ) = 1 / 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [hsqrt]
  fin_cases i <;> fin_cases k <;> simp

/-- Explicit entries of `rho4AcBD`: `1 / 4` on `{0, 2} × {0, 2}`, `(1, 1)`, and `(3, 3)`, and
`0` elsewhere. -/
theorem rho4_ac_b_d_apply (i k : Fin 4) :
    rho4AcBD i k =
      if ((i = 0 ∨ i = 2) ∧ (k = 0 ∨ k = 2)) ∨ (i = 1 ∧ k = 1) ∨ (i = 3 ∧ k = 3) then
        (1 / 4 : ℝ)
      else 0 := by
  simp only [rho4AcBD, partitionDensityMatrix_apply, part4_ac_b_d_def, mem_inditSet_ker_iff,
    uniformProb_apply, Fintype.card_fin]
  have hsqrt : Real.sqrt ((1 / (4 : ℕ) : ℝ) * (1 / (4 : ℕ) : ℝ)) = 1 / 4 := by
    rw [show (1 / (4 : ℕ) : ℝ) = 1 / 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [hsqrt]
  fin_cases i <;> fin_cases k <;> simp

/-- Explicit two-projector decomposition of the classical Lüders mixture operation for
`part4AcBd = {{0, 2}, {1, 3}}`. -/
theorem classicalLuders_part4_ac_bd_eq_add (ρ : Matrix (Fin 4) (Fin 4) ℝ) :
    classicalLuders part4AcBd ρ =
      projMatrix ({0, 2} : Finset (Fin 4)) * ρ * projMatrix ({0, 2} : Finset (Fin 4)) +
        projMatrix ({1, 3} : Finset (Fin 4)) * ρ * projMatrix ({1, 3} : Finset (Fin 4)) := by
  rw [classicalLuders_def, parts_part4_ac_bd, Finset.sum_pair (by decide)]

/-- In the worked `Fin 4` example of Figure 6, applying the classical Lüders mixture operation for
`{ac, bd}` to `ρ({abc, d})` yields `ρ({ac, b, d})`. -/
theorem classicalLuders_part4_example :
    classicalLuders part4AcBd rho4AbcD = rho4AcBD := by
  rw [rho4AbcD, rho4AcBD, classicalLuders_partitionDensityMatrix,
    inf_comm, part4_ac_bd_inf_abc_d]

/-- The logical entropy of `{abc, d}` under the equiprobable distribution on `Fin 4` is `3 / 8`. -/
theorem logicalEntropy_part4_abc_d :
    logicalEntropy (uniformProb (Fin 4)) part4AbcD = 3 / 8 := by
  rw [logicalEntropy_uniformProb_eq_one_sub_sum_sq, parts_part4_abc_d,
    Finset.sum_pair (by decide)]
  norm_num

/-- The logical entropy of `{ac, b, d}` under the equiprobable distribution on `Fin 4` is
`5 / 8`. -/
theorem logicalEntropy_part4_ac_b_d :
    logicalEntropy (uniformProb (Fin 4)) part4AcBD = 5 / 8 := by
  rw [logicalEntropy_uniformProb_eq_one_sub_sum_sq, parts_part4_ac_b_d]
  have h1 : ({0, 2} : Finset (Fin 4)) ∉ ({{1}, {3}} : Finset (Finset (Fin 4))) := by decide
  have h2 : ({1} : Finset (Fin 4)) ∉ ({{3}} : Finset (Finset (Fin 4))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  norm_num

/-- In the worked `Fin 4` example, the sum of squared differences between `rho4AbcD` and
`rho4AcBD` equals `1 / 4 = 5 / 8 - 3 / 8` (the four zeroed entries of `1 / 4` each contribute
`1 / 16`). -/
theorem zeroed_sq_sum_part4_example :
    ∑ i : Fin 4, ∑ k : Fin 4, ((rho4AbcD i k) ^ 2 - (rho4AcBD i k) ^ 2) = 1 / 4 := by
  have hstep :
      ∑ i : Fin 4, ∑ k : Fin 4, ((rho4AbcD i k) ^ 2 - (rho4AcBD i k) ^ 2) =
        logicalEntropy (uniformProb (Fin 4)) part4AcBD -
          logicalEntropy (uniformProb (Fin 4)) part4AbcD := by
    calc
      ∑ i : Fin 4, ∑ k : Fin 4, ((rho4AbcD i k) ^ 2 - (rho4AcBD i k) ^ 2) =
          ∑ i : Fin 4, ∑ k : Fin 4,
            ((rho4AbcD i k) ^ 2 - ((classicalLuders part4AcBd rho4AbcD) i k) ^ 2) := by
        rw [classicalLuders_part4_example]
      _ = logicalEntropy (uniformProb (Fin 4)) (part4AbcD ⊓ part4AcBd) -
            logicalEntropy (uniformProb (Fin 4)) part4AbcD :=
        sum_sq_sub_classicalLuders_eq_sub (uniformProb_nonneg (Fin 4)) part4AbcD part4AcBd
      _ = logicalEntropy (uniformProb (Fin 4)) part4AcBD -
            logicalEntropy (uniformProb (Fin 4)) part4AbcD := by
        rw [inf_comm, part4_ac_bd_inf_abc_d]
  rw [hstep, logicalEntropy_part4_ac_b_d, logicalEntropy_part4_abc_d]
  norm_num

end WorkedExampleFin4

/-! ### 5. Complete sets of partitions -/

section CompletePartitions

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- A finite set `ℱ` of partitions of `Finset.univ : Finset U` is *complete* if the common
refinement (partition join) `ℱ.inf id` of all partitions in `ℱ` is the discrete partition `⊥`
(`1_U`), the partition-logical analogue of Dirac's complete set of commuting observables. -/
def IsCompletePartitions (ℱ : Finset (Finpartition (univ : Finset U))) : Prop :=
  ℱ.inf id = ⊥

/-- Definitional unfolding of `IsCompletePartitions`. -/
theorem isCompletePartitions_def (ℱ : Finset (Finpartition (univ : Finset U))) :
    IsCompletePartitions ℱ = (ℱ.inf id = ⊥) := by
  unfold IsCompletePartitions; rfl

/-- `IsCompletePartitions ℱ` holds iff `ℱ.inf id = ⊥`. -/
@[simp, grind =]
theorem isCompletePartitions_iff (ℱ : Finset (Finpartition (univ : Finset U))) :
    IsCompletePartitions ℱ ↔ ℱ.inf id = ⊥ :=
  Iff.rfl

/-- For nonnegative point weights `p : U → ℝ`, the density matrix `ρ(⊥)` of the discrete
partition `⊥` (`1_U`) is the diagonal matrix `Matrix.diagonal p`. -/
theorem partitionDensityMatrix_bot {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) :
    partitionDensityMatrix p (⊥ : Finpartition (univ : Finset U)) = Matrix.diagonal p := by
  ext i k
  simp only [partitionDensityMatrix_apply, inditSet_bot, mem_filter, mem_univ, true_and,
    Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik
    simp [Real.sqrt_mul_self (hp i)]
  · simp [hik]

/-- If `ℱ` is a complete family of partitions (`IsCompletePartitions ℱ`) and `p` is pointwise
nonnegative, then the density matrix of the common refinement `ℱ.inf id` is the diagonal matrix
`Matrix.diagonal p` (with zero off-diagonal coherence entries). -/
theorem IsCompletePartitions.partitionDensityMatrix_inf_eq_diagonal
    {ℱ : Finset (Finpartition (univ : Finset U))} (hℱ : IsCompletePartitions ℱ)
    {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) :
    partitionDensityMatrix p (ℱ.inf id) = Matrix.diagonal p := by
  rw [hℱ, partitionDensityMatrix_bot hp]

/-- On `Fin 3`, `{part3AbC, part3ABc}` is a complete set of partitions. -/
theorem isCompletePartitions_part3_pair :
    IsCompletePartitions
      ({part3AbC, part3ABc} : Finset (Finpartition (univ : Finset (Fin 3)))) := by
  rw [isCompletePartitions_iff, Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq]
  exact part3_ab_c_a_bc_relations.2.2.1

end CompletePartitions

end Papers.arxiv_2208_00384
