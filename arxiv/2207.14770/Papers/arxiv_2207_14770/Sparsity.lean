module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.BlockSparse
public import Papers.arxiv_2207_14770.Stabilization

/-!
# Control with a Given Block Sparsity Structure

Formalizes Section 4 of Eising and Cortés (`arXiv:2207.14770v1`,
2022-07-29):

1. **Block sparsity subspaces (`\calM_{p,q}^\sigma`)**: `blockSparseSubmodule` for partitioned
   matrices `Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ` and sparsity masks
   `σ : Matrix (Fin k) (Fin ℓ) Bool`, together with the canonical support mask `blockSupportPattern`
   and communication-graph mask `neighborSparsity`.
2. **Structured quadratic stabilization and networked
   interpretations**: `IsInformativeForStructQuadStab`,
   `networkFeedback_eq_sum_nbrs`, and block-row/block-column zeroing lemmas.
3. **Block-row sparsity**: `mul_mem_blockSparseSubmodule_of_col_one`,
   `mul_inv_mem_blockSparseSubmodule_iff_of_col_one`, and the LMI equivalence
   `isInformativeForStructQuadStab_iff_exists_stabLMI_of_col_one` for `ℓ = 1`.
4. **Block-diagonal Lyapunov matrices**: `blockDiagPattern`,
   `inv_mem_blockSparseSubmodule_blockDiagPattern`,
   `mul_inv_mem_blockSparseSubmodule_iff_of_blockDiag`, the decoupled quadratic Lyapunov identity
   `dotProduct_inv_mulVec_eq_sum_of_blockDiag`, and the LMI equivalence
   `isInformativeForBlockDiagQuadStab_iff_exists_stabLMI`.

## Main declarations

- `Papers.arxiv_2207_14770.blockSparseSubmodule`,
  `Papers.arxiv_2207_14770.blockSupportPattern`,
  `Papers.arxiv_2207_14770.neighborSparsity`
- `Papers.arxiv_2207_14770.IsInformativeForStructQuadStab`,
  `Papers.arxiv_2207_14770.networkFeedback_eq_sum_nbrs`
- `Papers.arxiv_2207_14770.mul_inv_mem_blockSparseSubmodule_iff_of_col_one`,
  `Papers.arxiv_2207_14770.isInformativeForStructQuadStab_of_stabLMI_of_col_one`,
  `Papers.arxiv_2207_14770.isInformativeForStructQuadStab_iff_exists_stabLMI_of_col_one`
- `Papers.arxiv_2207_14770.blockDiagPattern`,
  `Papers.arxiv_2207_14770.inv_eq_blockDiagonal'_of_mem_blockDiag`,
  `Papers.arxiv_2207_14770.inv_mem_blockSparseSubmodule_blockDiagPattern`,
  `Papers.arxiv_2207_14770.mul_inv_mem_blockSparseSubmodule_iff_of_blockDiag`,
  `Papers.arxiv_2207_14770.dotProduct_inv_mulVec_eq_sum_of_blockDiag`,
  `Papers.arxiv_2207_14770.IsInformativeForBlockDiagQuadStab`,
  `Papers.arxiv_2207_14770.isInformativeForBlockDiagQuadStab_of_stabLMI`,
  `Papers.arxiv_2207_14770.isInformativeForBlockDiagQuadStab_iff_exists_stabLMI`

## Source correspondence

Formalizes Section 4 (, `\eqref{eq:part}`, Problem ,
Remark , Corollary , Remark 4.3, and Corollary
) of `arXiv:2207.14770v1` (`2022-07-29`).

## Formalization notes

None in Section 4 (under the standing Section 3 assumptions `Φ.IsSymm`, `(-Φ.toBlocks₂₂).PosDef`,
and `(consistentMatrices Φ B X_plus X_minus U_minus).Nonempty`).
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2207_14770

/-! ### Block sparsity subspaces and communication graphs -/

section BlockSparsity

/-- The real linear subspace `\calM_{p,q}^\sigma` of partitioned matrices
`Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ` whose `(i, j)` block
`sigmaBlock M i j` is zero whenever `σ i j = false`. -/
def blockSparseSubmodule {k ℓ : ℕ} (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (σ : Matrix (Fin k) (Fin ℓ) Bool) :
    Submodule ℝ (Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) where
  carrier := { M | ∀ (i : Fin k) (j : Fin ℓ), σ i j = false → sigmaBlock M i j = 0 }
  zero_mem' i j _ := sigmaBlock_zero i j
  add_mem' ha hb i j hσ := by rw [sigmaBlock_add, ha i j hσ, hb i j hσ, add_zero]
  smul_mem' c _ hm i j hσ := by rw [sigmaBlock_smul, hm i j hσ, smul_zero]

/-- Blockwise membership criterion for `blockSparseSubmodule`. -/
@[grind =]
theorem mem_blockSparseSubmodule_iff {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ} :
    M ∈ blockSparseSubmodule p q σ ↔
      ∀ (i : Fin k) (j : Fin ℓ), σ i j = false → sigmaBlock M i j = 0 := Iff.rfl

/-- Entrywise membership criterion for `blockSparseSubmodule`. -/
theorem mem_blockSparseSubmodule_iff_apply {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ} :
    M ∈ blockSparseSubmodule p q σ ↔
      ∀ (i : Fin k) (j : Fin ℓ) (a : Fin (p i)) (b : Fin (q j)),
        σ i j = false → M ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  exact ⟨fun h i j a b hσ ↦ (sigmaBlock_eq_zero_iff M i j).mp (h i j hσ) a b,
    fun h i j hσ ↦ (sigmaBlock_eq_zero_iff M i j).mpr fun a b ↦ h i j a b hσ⟩

/-- Monotonicity of `blockSparseSubmodule` under inclusion of sparsity masks. -/
theorem blockSparseSubmodule_mono {k ℓ : ℕ} (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    {σ τ : Matrix (Fin k) (Fin ℓ) Bool} (h : ∀ i j, σ i j = true → τ i j = true) :
    blockSparseSubmodule p q σ ≤ blockSparseSubmodule p q τ := by
  intro M hM i j hτ
  refine hM i j ?_
  cases hσ : σ i j
  · rfl
  · exfalso
    have := h i j hσ
    rw [hτ] at this
    exact Bool.false_ne_true this

/-- Every matrix belongs to `blockSparseSubmodule p q (Matrix.of fun _ _ ↦ true)`. -/
theorem mem_blockSparseSubmodule_top {k ℓ : ℕ} (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    M ∈ blockSparseSubmodule p q (Matrix.of fun _ _ ↦ true) := by
  intro i j hfalse
  simp only [Matrix.of_apply] at hfalse
  exact absurd hfalse.symm Bool.false_ne_true

/-- Equivalence identifying a sigma-partitioned matrix with a flat `(∑ i, p i) × (∑ j, q j)`
matrix as in `\eqref{eq:part}`. -/
@[expose]
def partitionReindexEquiv {k ℓ : ℕ} (p : Fin k → ℕ) (q : Fin ℓ → ℕ) :
    Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ ≃
      Matrix (Fin (∑ i : Fin k, p i)) (Fin (∑ j : Fin ℓ, q j)) ℝ :=
  Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv

/-- Canonical minimal block sparsity mask `blockSupportPattern M`
(`true` iff `sigmaBlock M i j ≠ 0`). -/
@[expose]
noncomputable def blockSupportPattern {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    Matrix (Fin k) (Fin ℓ) Bool :=
  @Matrix.of (Fin k) (Fin ℓ) Bool fun i j ↦
    @decide (sigmaBlock M i j ≠ 0) (Classical.propDecidable _)

/-- Entrywise characterization of `blockSupportPattern`. -/
@[simp, grind =]
theorem blockSupportPattern_apply_eq_true_iff {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) (i : Fin k) (j : Fin ℓ) :
    blockSupportPattern M i j = true ↔ sigmaBlock M i j ≠ 0 := by
  unfold blockSupportPattern
  rw [Matrix.of_apply, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- Every matrix belongs to the sparsity subspace induced by its own `blockSupportPattern`. -/
theorem mem_blockSparseSubmodule_blockSupportPattern {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    M ∈ blockSparseSubmodule p q (blockSupportPattern M) := by
  intro i j hfalse
  by_contra hne
  have htrue := (blockSupportPattern_apply_eq_true_iff M i j).mpr hne
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- Minimality of `blockSupportPattern M`: `M ∈ blockSparseSubmodule p q σ` if and only if
every nonzero block of `M` is allowed by `σ`. -/
theorem blockSupportPattern_subset_iff {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool} :
    (∀ i j, blockSupportPattern M i j = true → σ i j = true) ↔
      M ∈ blockSparseSubmodule p q σ := by
  constructor
  · intro h i j hσ
    by_contra hne
    have htrue := h i j ((blockSupportPattern_apply_eq_true_iff M i j).mpr hne)
    rw [hσ] at htrue
    exact Bool.false_ne_true htrue
  · intro hM i j hpat
    have hne := (blockSupportPattern_apply_eq_true_iff M i j).mp hpat
    cases hσ : σ i j
    · exact absurd (hM i j hσ) hne
    · rfl

/-- Block sparsity mask induced by a communication graph `nbrs : Fin r → Finset (Fin r)`:
agent `i` may use state feedback from agent `j` iff `j ∈ nbrs i`. -/
def neighborSparsity {r : ℕ} (nbrs : Fin r → Finset (Fin r)) : Matrix (Fin r) (Fin r) Bool :=
  Matrix.of fun i j ↦ decide (j ∈ nbrs i)

@[simp, grind =]
lemma neighborSparsity_apply {r : ℕ} (nbrs : Fin r → Finset (Fin r)) (i j : Fin r) :
    neighborSparsity nbrs i j = decide (j ∈ nbrs i) := by
  unfold neighborSparsity
  rfl

/-- When `K ∈ blockSparseSubmodule mi ni (neighborSparsity nbrs)`, the local control input
`(K *ᵥ x) ⟨i, a⟩` at agent `i` depends only on states `x_j` with `j ∈ nbrs i`. -/
theorem networkFeedback_eq_sum_nbrs {r : ℕ} {ni mi : Fin r → ℕ}
    (nbrs : Fin r → Finset (Fin r))
    {K : Matrix ((i : Fin r) × Fin (mi i)) ((j : Fin r) × Fin (ni j)) ℝ}
    (hK : K ∈ blockSparseSubmodule mi ni (neighborSparsity nbrs))
    (x : ((j : Fin r) × Fin (ni j)) → ℝ) (i : Fin r) (a : Fin (mi i)) :
    (K *ᵥ x) ⟨i, a⟩ =
      ∑ j ∈ nbrs i, (sigmaBlock K i j *ᵥ fun c ↦ x ⟨j, c⟩) a := by
  rw [networkFeedback_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hfalse : neighborSparsity nbrs i j = false := decide_eq_false hj
  have hblk : sigmaBlock K i j = 0 := hK i j hfalse
  change ((Matrix.of fun b c ↦ K ⟨i, b⟩ ⟨j, c⟩) *ᵥ fun c ↦ x ⟨j, c⟩) a = 0
  rw [← sigmaBlock_def K i j, hblk, zero_mulVec, Pi.zero_apply]

end BlockSparsity

/-! ### Structured quadratic stabilization and block-row sparsity -/

section StructuredStabilization

/-- Data `(U_minus, X_minus, X_plus)` are *informative for quadratic stabilization with block
sparsity structure `σ`* (`Problem 1`, ) if there exist a feedback gain
`K ∈ blockSparseSubmodule p q σ` and `P` quadratically stabilizing all consistent systems
`A ∈ Σ`. -/
@[expose]
def IsInformativeForStructQuadStab {k ℓ : ℕ} {T : Type*}
    [Fintype T] (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (σ : Matrix (Fin k) (Fin ℓ) Bool)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) : Prop :=
  ∃ K ∈ blockSparseSubmodule p q σ, ∃ P :
      Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ,
    IsQuadraticallyStabilizingFor B
      (consistentMatrices Φ B X_plus X_minus U_minus) K P

/-- Characterization of `IsInformativeForStructQuadStab`. -/
@[grind =]
theorem isInformativeForStructQuadStab_iff {k ℓ : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ} :
    IsInformativeForStructQuadStab p q σ Φ B X_plus X_minus U_minus ↔
      ∃ K : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ,
        K ∈ blockSparseSubmodule p q σ ∧
        ∃ P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ,
          P.PosDef ∧ ∀ A ∈ consistentMatrices Φ B X_plus X_minus U_minus,
            (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef := by
  simp only [IsInformativeForStructQuadStab, isQuadraticallyStabilizingFor_iff]

/-- Dropping all sparsity constraints recovers `IsInformativeForQuadStab`. -/
theorem isInformativeForStructQuadStab_top_iff {k ℓ : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ} :
    IsInformativeForStructQuadStab p q (Matrix.of fun _ _ ↦ true) Φ B X_plus X_minus U_minus ↔
      IsInformativeForQuadStab Φ B X_plus X_minus U_minus := by
  rw [isInformativeForStructQuadStab_iff, isInformativeForQuadStab_iff]
  exact ⟨fun ⟨K, _, P, h⟩ ↦ ⟨K, P, h⟩,
    fun ⟨K, P, h⟩ ↦ ⟨K, mem_blockSparseSubmodule_top p q K, P, h⟩⟩

/-- Remark, actuation specialization (`ℓ = 1`): if `K` belongs to
`blockSparseSubmodule mi q σ` with `σ i 0 = false`, agent `i` receives zero control `u_i = 0`. -/
theorem networkFeedback_eq_zero_of_col_one {r : ℕ} {mi : Fin r → ℕ} {q : Fin 1 → ℕ}
    {σ : Matrix (Fin r) (Fin 1) Bool}
    {K : Matrix ((i : Fin r) × Fin (mi i)) ((j : Fin 1) × Fin (q j)) ℝ}
    (hK : K ∈ blockSparseSubmodule mi q σ) {i : Fin r} (hσ : σ i 0 = false)
    (x : ((j : Fin 1) × Fin (q j)) → ℝ) (a : Fin (mi i)) :
    (K *ᵥ x) ⟨i, a⟩ = 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [(mem_blockSparseSubmodule_iff_apply.mp hK) i 0 a b hσ, zero_mul]

/-- Remark, observation specialization (`k = 1`): if `K` belongs to
`blockSparseSubmodule p ni σ` with `σ 0 j = false`, feedback `K *ᵥ x` is invariant under changing
agent `j`'s state `x_j`. -/
theorem networkFeedback_indep_of_row_one {r : ℕ} {p : Fin 1 → ℕ} {ni : Fin r → ℕ}
    {σ : Matrix (Fin 1) (Fin r) Bool}
    {K : Matrix ((i : Fin 1) × Fin (p i)) ((j : Fin r) × Fin (ni j)) ℝ}
    (hK : K ∈ blockSparseSubmodule p ni σ) {j₀ : Fin r} (hσ : σ 0 j₀ = false)
    (x y : ((j : Fin r) × Fin (ni j)) → ℝ)
    (hxy : ∀ j ≠ j₀, ∀ b : Fin (ni j), x ⟨j, b⟩ = y ⟨j, b⟩) :
    K *ᵥ x = K *ᵥ y := by
  ext ⟨i, a⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj
    rw [(mem_blockSparseSubmodule_iff_apply.mp hK) 0 j a b hσ, zero_mul, zero_mul]
  · rw [hxy j hj b]

/-- When `ℓ = 1`, right multiplication by any matrix preserves `blockSparseSubmodule p q σ`. -/
theorem mul_mem_blockSparseSubmodule_of_col_one {k : ℕ} {p : Fin k → ℕ} {q : Fin 1 → ℕ}
    {σ : Matrix (Fin k) (Fin 1) Bool}
    {M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin 1) × Fin (q j)) ℝ}
    (hM : M ∈ blockSparseSubmodule p q σ)
    (R : Matrix ((j : Fin 1) × Fin (q j)) ((j : Fin 1) × Fin (q j)) ℝ) :
    M * R ∈ blockSparseSubmodule p q σ := by
  rw [mem_blockSparseSubmodule_iff_apply] at hM ⊢
  intro i j a b hσ
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [hM i 0 a c hσ, zero_mul]

/-- When `ℓ = 1` and `P` is invertible (e.g. `P.PosDef`), `L * P⁻¹` and `L` have identical zero
block-rows: `L * P⁻¹ ∈ blockSparseSubmodule p q σ ↔ L ∈ blockSparseSubmodule p q σ`. -/
theorem mul_inv_mem_blockSparseSubmodule_iff_of_col_one {k : ℕ} {p : Fin k → ℕ} {q : Fin 1 → ℕ}
    {σ : Matrix (Fin k) (Fin 1) Bool}
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin 1) × Fin (q j)) ℝ)
    {P : Matrix ((j : Fin 1) × Fin (q j)) ((j : Fin 1) × Fin (q j)) ℝ}
    (hP : IsUnit P) :
    L * P⁻¹ ∈ blockSparseSubmodule p q σ ↔ L ∈ blockSparseSubmodule p q σ := by
  let _ : Invertible P := hP.invertible
  constructor
  · intro hLP
    have hL : L = (L * P⁻¹) * P := by
      rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [hL]
    exact mul_mem_blockSparseSubmodule_of_col_one hLP P
  · intro hL
    exact mul_mem_blockSparseSubmodule_of_col_one hL P⁻¹

/-- LMI sufficiency for **Corollary (, `ℓ = 1`)** without needing `hne` or
`hΦ₂₂`. -/
theorem isInformativeForStructQuadStab_of_stabLMI_of_col_one {k : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin 1 → ℕ}
    {σ : Matrix (Fin k) (Fin 1) Bool}
    {Φ : Matrix (((j : Fin 1) × Fin (q j)) ⊕ T) (((j : Fin 1) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin 1) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin 1) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {P : Matrix ((j : Fin 1) × Fin (q j)) ((j : Fin 1) × Fin (q j)) ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin 1) × Fin (q j)) ℝ}
    {α β : ℝ} (hP : P.PosDef) (hL : L ∈ blockSparseSubmodule p q σ) (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef) :
    IsInformativeForStructQuadStab p q σ Φ B X_plus X_minus U_minus :=
  ⟨L * P⁻¹, (mul_inv_mem_blockSparseSubmodule_iff_of_col_one L hP.isUnit).mpr hL, P,
    isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI⟩

/-- **Corollary: control with given block-rows (`ℓ = 1`)**: under the
standing Section 3 assumptions (`hΦ`, `hΦ₂₂`, `hne`), data `(U_minus, X_minus, X_plus)` are
informative for quadratic stabilization with `K ∈ blockSparseSubmodule p q σ` if and only if
`\eqref{eq:lmi stab}` is feasible with `P.PosDef`, `L ∈ blockSparseSubmodule p q σ`, `0 ≤ α`, and
`0 < β`. -/
theorem isInformativeForStructQuadStab_iff_exists_stabLMI_of_col_one {k : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin 1 → ℕ}
    {σ : Matrix (Fin k) (Fin 1) Bool}
    {Φ : Matrix (((j : Fin 1) × Fin (q j)) ⊕ T) (((j : Fin 1) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin 1) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin 1) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    IsInformativeForStructQuadStab p q σ Φ B X_plus X_minus U_minus ↔
      ∃ P : Matrix ((j : Fin 1) × Fin (q j)) ((j : Fin 1) × Fin (q j)) ℝ,
      ∃ L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin 1) × Fin (q j)) ℝ,
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        P.PosDef ∧ L ∈ blockSparseSubmodule p q σ ∧
        (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef := by
  constructor
  · rintro ⟨K, hK, P, hKP⟩
    obtain ⟨hP, α, hα, β, hβ, hLMI⟩ :=
      (isQuadraticallyStabilizingFor_iff_exists_stabLMI hΦ hΦ₂₂ hne K P).mp hKP
    refine ⟨P, K * P, α, hα, β, hβ, hP, ?_, hLMI⟩
    exact mul_mem_blockSparseSubmodule_of_col_one hK P
  · rintro ⟨P, L, α, hα, β, hβ, hP, hL, hLMI⟩
    exact isInformativeForStructQuadStab_of_stabLMI_of_col_one hP hL hα hβ hLMI

end StructuredStabilization

/-! ### Block-diagonal Lyapunov matrices and decoupled quadratic stabilization -/

section BlockDiagonalLyapunov

/-- The `ℓ × ℓ` block-diagonal sparsity mask `\bar{\sigma} = I_\ell`. -/
@[expose]
def blockDiagPattern (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) Bool :=
  Matrix.of fun i j ↦ decide (i = j)

@[simp, grind =]
lemma blockDiagPattern_apply (ℓ : ℕ) (i j : Fin ℓ) :
    blockDiagPattern ℓ i j = decide (i = j) := rfl

/-- A matrix `P` belongs to `blockSparseSubmodule q q (blockDiagPattern ℓ)` if and only if
`P = Matrix.blockDiagonal' (fun j ↦ sigmaBlock P j j)` (equivalently, `P = Matrix.blockDiagonal' D`
for some family `D` of diagonal blocks). -/
theorem mem_blockSparseSubmodule_blockDiagPattern_iff {ℓ : ℕ} {q : Fin ℓ → ℕ}
    (P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ) :
    P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ) ↔
      P = Matrix.blockDiagonal' (fun j : Fin ℓ ↦ sigmaBlock P j j) := by
  constructor
  · intro hP
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq, sigmaBlock_apply]
    · rw [Matrix.blockDiagonal'_apply_ne (fun r : Fin ℓ ↦ sigmaBlock P r r) a b hij]
      exact (mem_blockSparseSubmodule_iff_apply.mp hP) i j a b
        (by simp [blockDiagPattern_apply, hij])
  · intro hEq i j hfalse
    have hij : i ≠ j := by
      intro heq
      subst heq
      simp at hfalse
    rw [hEq, sigmaBlock_def]
    ext a b
    rw [Matrix.of_apply,
      Matrix.blockDiagonal'_apply_ne (fun r : Fin ℓ ↦ sigmaBlock P r r) a b hij,
      Matrix.zero_apply]

/-- A block-diagonal matrix `Matrix.blockDiagonal' D` belongs to
`blockSparseSubmodule q q (blockDiagPattern ℓ)`. -/
theorem blockDiagonal'_mem_blockSparseSubmodule {ℓ : ℕ} {q : Fin ℓ → ℕ}
    (D : ∀ j : Fin ℓ, Matrix (Fin (q j)) (Fin (q j)) ℝ) :
    Matrix.blockDiagonal' D ∈ blockSparseSubmodule q q (blockDiagPattern ℓ) := by
  rw [mem_blockSparseSubmodule_iff_apply]
  intro i j a b hfalse
  have hij : i ≠ j := by
    intro heq
    subst heq
    simp at hfalse
  exact Matrix.blockDiagonal'_apply_ne D a b hij

/-- Each diagonal block `sigmaBlock P j j` of a positive definite matrix `P` is positive
definite. -/
theorem posDef_sigmaBlock_diag {ℓ : ℕ} {q : Fin ℓ → ℕ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hP : P.PosDef) (j : Fin ℓ) : (sigmaBlock P j j).PosDef := by
  classical
  have hSym : (sigmaBlock P j j).IsSymm := by
    rw [IsSymm, ← sigmaBlock_transpose, hP.isHermitian.isSymm.eq]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSym) fun v hv ↦ ?_
  let w : ((i : Fin ℓ) × Fin (q i)) → ℝ :=
    fun p ↦ if h : p.1 = j then v (h ▸ p.2) else 0
  have hw_ne : w ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    intro h0
    have hwa : v a = 0 := by
      have h0ja := congrFun h0 ⟨j, a⟩
      have hwja : w ⟨j, a⟩ = v a := by
        dsimp [w]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      exact hwja.symm.trans h0ja
    exact ha hwa
  have hpos := hP.dotProduct_mulVec_pos hw_ne
  have hquad : w ⬝ᵥ P *ᵥ w = v ⬝ᵥ sigmaBlock P j j *ᵥ v := by
    simp only [dotProduct, mulVec, Fintype.sum_sigma, sigmaBlock_apply]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · refine congrArg₂ (· * ·) (by simp [w]) (Finset.sum_congr rfl fun b _ ↦ ?_)
        simp [w]
      · intro l _ hl
        exact Finset.sum_eq_zero fun b _ ↦ by simp [w, hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro l _ hl
      exact Finset.sum_eq_zero fun a _ ↦ by simp [w, hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  simpa only [star_trivial, hquad] using hpos

/-- Explicit formula for the inverse of an invertible block-diagonal matrix
`P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)`:
`P⁻¹ = blockDiagonal' (fun j ↦ (sigmaBlock P j j)⁻¹)`. -/
theorem inv_eq_blockDiagonal'_of_mem_blockDiag {ℓ : ℕ} {q : Fin ℓ → ℕ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hPdiag : P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)) (hPunit : IsUnit P) :
    P⁻¹ = Matrix.blockDiagonal' (fun j : Fin ℓ ↦ (sigmaBlock P j j)⁻¹) := by
  classical
  let D := fun j : Fin ℓ ↦ sigmaBlock P j j
  let _ : Invertible P := hPunit.invertible
  have hPD : P = Matrix.blockDiagonal' D :=
    (mem_blockSparseSubmodule_blockDiagPattern_iff P).mp hPdiag
  have hDR : ∀ j : Fin ℓ, D j * sigmaBlock P⁻¹ j j = 1 := fun j ↦ by
    ext a b
    have hmul := congrFun (congrFun (Matrix.mul_inv_of_invertible P) ⟨j, a⟩) ⟨j, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply] at hmul ⊢
    rw [Finset.sum_eq_single j] at hmul
    · refine hmul.trans ?_
      simp [Sigma.ext_iff]
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have h0 : P ⟨j, a⟩ ⟨r, c⟩ = 0 := by
        rw [hPD, Matrix.blockDiagonal'_apply_ne D a c hr.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hDinv : ∀ j : Fin ℓ, (D j)⁻¹ = sigmaBlock P⁻¹ j j :=
    fun j ↦ Matrix.inv_eq_right_inv (hDR j)
  refine Matrix.inv_eq_right_inv ?_
  rw [hPD, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1
  ext j a b
  have hblk : sigmaBlock (Matrix.blockDiagonal' D) j j = D j := by
    ext r c; simp [sigmaBlock_apply]
  change (D j * (sigmaBlock (Matrix.blockDiagonal' D) j j)⁻¹) a b =
    (1 : Matrix (Fin (q j)) (Fin (q j)) ℝ) a b
  rw [hblk, hDinv j]
  exact congrFun (congrFun (hDR j) a) b

/-- Inverse closure for block-diagonal matrices (`\bar{\sigma} = I_\ell`): if `P` is invertible
and block-diagonal, then `P⁻¹` is also block-diagonal. -/
theorem inv_mem_blockSparseSubmodule_blockDiagPattern {ℓ : ℕ} {q : Fin ℓ → ℕ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hPdiag : P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)) (hPunit : IsUnit P) :
    P⁻¹ ∈ blockSparseSubmodule q q (blockDiagPattern ℓ) := by
  rw [inv_eq_blockDiagonal'_of_mem_blockDiag hPdiag hPunit]
  exact blockDiagonal'_mem_blockSparseSubmodule _

/-- Block multiplication formula against a right block-diagonal factor `Matrix.blockDiagonal' D`. -/
theorem sigmaBlock_mul_blockDiagonal' {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    (M : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    (D : ∀ j : Fin ℓ, Matrix (Fin (q j)) (Fin (q j)) ℝ) (i : Fin k) (j : Fin ℓ) :
    sigmaBlock (M * Matrix.blockDiagonal' D) i j = sigmaBlock M i j * D j := by
  ext a b
  simp only [sigmaBlock_apply, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ ↦ by rw [Matrix.blockDiagonal'_apply_ne D c b hr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- When `P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)` is invertible (e.g. `P.PosDef`),
`L * P⁻¹` and `L` have the exact same block sparsity structure `σ`. -/
theorem mul_inv_mem_blockSparseSubmodule_iff_of_blockDiag {k ℓ : ℕ} {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    (L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ)
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hPdiag : P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)) (hPunit : IsUnit P) :
    L * P⁻¹ ∈ blockSparseSubmodule p q σ ↔ L ∈ blockSparseSubmodule p q σ := by
  have hPinv : P⁻¹ = Matrix.blockDiagonal' (fun j ↦ (sigmaBlock P j j)⁻¹) :=
    inv_eq_blockDiagonal'_of_mem_blockDiag hPdiag hPunit
  have hPD : P = Matrix.blockDiagonal' (fun j ↦ sigmaBlock P j j) :=
    (mem_blockSparseSubmodule_blockDiagPattern_iff P).mp hPdiag
  let _ : Invertible P := hPunit.invertible
  constructor
  · intro hLP i j hσ
    have hL : L = (L * P⁻¹) * Matrix.blockDiagonal' (fun j ↦ sigmaBlock P j j) := by
      rw [← hPD, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [hL, sigmaBlock_mul_blockDiagonal', hLP i j hσ, Matrix.zero_mul]
  · intro hL i j hσ
    rw [hPinv, sigmaBlock_mul_blockDiagonal', hL i j hσ, Matrix.zero_mul]

/-- **Remark (Block-diagonal `P` and decoupled Lyapunov functions)**: for any invertible
block-diagonal matrix `P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)`,
`x ⬝ᵥ P⁻¹ *ᵥ x = ∑ j, x_j ⬝ᵥ P_{jj}⁻¹ *ᵥ x_j`. -/
theorem dotProduct_inv_mulVec_eq_sum_of_blockDiag {ℓ : ℕ} {q : Fin ℓ → ℕ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    (hPdiag : P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)) (hPunit : IsUnit P)
    (x : ((j : Fin ℓ) × Fin (q j)) → ℝ) :
    x ⬝ᵥ P⁻¹ *ᵥ x =
      ∑ j : Fin ℓ, (fun a ↦ x ⟨j, a⟩) ⬝ᵥ (sigmaBlock P j j)⁻¹ *ᵥ (fun a ↦ x ⟨j, a⟩) := by
  rw [inv_eq_blockDiagonal'_of_mem_blockDiag hPdiag hPunit]
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  refine congrArg (x ⟨j, a⟩ * ·) ?_
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro r _ hr
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne (fun l : Fin ℓ ↦ (sigmaBlock P l l)⁻¹) a b hr.symm,
        zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Data `(U_minus, X_minus, X_plus)` are *informative for quadratic stabilization with feedback
gain `K ∈ blockSparseSubmodule p q σ` and block-diagonal Lyapunov matrix
`0 < P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)`*. -/
@[expose]
def IsInformativeForBlockDiagQuadStab {k ℓ : ℕ} {T : Type*}
    [Fintype T] (p : Fin k → ℕ) (q : Fin ℓ → ℕ)
    (σ : Matrix (Fin k) (Fin ℓ) Bool)
    (Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ)
    (B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ)
    (X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ)
    (U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ) : Prop :=
  ∃ K ∈ blockSparseSubmodule p q σ,
  ∃ P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ),
    IsQuadraticallyStabilizingFor B
      (consistentMatrices Φ B X_plus X_minus U_minus) K P

/-- Characterization of `IsInformativeForBlockDiagQuadStab`. -/
@[grind =]
theorem isInformativeForBlockDiagQuadStab_iff {k ℓ : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ} :
    IsInformativeForBlockDiagQuadStab p q σ Φ B X_plus X_minus U_minus ↔
      ∃ K : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ,
        K ∈ blockSparseSubmodule p q σ ∧
        ∃ P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ,
          P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ) ∧ P.PosDef ∧
          ∀ A ∈ consistentMatrices Φ B X_plus X_minus U_minus,
            (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef := by
  simp only [IsInformativeForBlockDiagQuadStab, isQuadraticallyStabilizingFor_iff]

/-- LMI sufficiency for **Corollary** without needing `hne` or `hΦ₂₂`. -/
theorem isInformativeForBlockDiagQuadStab_of_stabLMI {k ℓ : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    {P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ}
    {α β : ℝ} (hP : P.PosDef) (hPdiag : P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ))
    (hL : L ∈ blockSparseSubmodule p q σ) (hα : 0 ≤ α) (hβ : 0 < β)
    (hLMI : (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef) :
    IsInformativeForBlockDiagQuadStab p q σ Φ B X_plus X_minus U_minus :=
  ⟨L * P⁻¹, (mul_inv_mem_blockSparseSubmodule_iff_of_blockDiag L hPdiag hP.isUnit).mpr hL,
    P, hPdiag, isQuadraticallyStabilizingFor_of_stabLMI hP hα hβ hLMI⟩

/-- **Corollary: control with block-diagonal Lyapunov function**: under
the standing Section 3 assumptions (`hΦ`, `hΦ₂₂`, `hne`), data `(U_minus, X_minus, X_plus)` are
informative for quadratic stabilization with `K ∈ blockSparseSubmodule p q σ` and block-diagonal
`0 < P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)` if and only if `\eqref{eq:lmi stab}` is
feasible with `P.PosDef`, `P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ)`,
`L ∈ blockSparseSubmodule p q σ`, `0 ≤ α`, and `0 < β`. -/
theorem isInformativeForBlockDiagQuadStab_iff_exists_stabLMI {k ℓ : ℕ} {T : Type*}
    [Fintype T] {p : Fin k → ℕ} {q : Fin ℓ → ℕ}
    {σ : Matrix (Fin k) (Fin ℓ) Bool}
    {Φ : Matrix (((j : Fin ℓ) × Fin (q j)) ⊕ T) (((j : Fin ℓ) × Fin (q j)) ⊕ T) ℝ}
    (hΦ : Φ.IsSymm) (hΦ₂₂ : (-Φ.toBlocks₂₂).PosDef)
    {B : Matrix ((j : Fin ℓ) × Fin (q j)) ((i : Fin k) × Fin (p i)) ℝ}
    {X_plus X_minus : Matrix ((j : Fin ℓ) × Fin (q j)) T ℝ}
    {U_minus : Matrix ((i : Fin k) × Fin (p i)) T ℝ}
    (hne : (consistentMatrices Φ B X_plus X_minus U_minus).Nonempty) :
    IsInformativeForBlockDiagQuadStab p q σ Φ B X_plus X_minus U_minus ↔
      ∃ P : Matrix ((j : Fin ℓ) × Fin (q j)) ((j : Fin ℓ) × Fin (q j)) ℝ,
      ∃ L : Matrix ((i : Fin k) × Fin (p i)) ((j : Fin ℓ) × Fin (q j)) ℝ,
      ∃ α ≥ (0 : ℝ), ∃ β > (0 : ℝ),
        P.PosDef ∧ P ∈ blockSparseSubmodule q q (blockDiagPattern ℓ) ∧
        L ∈ blockSparseSubmodule p q σ ∧
        (stabLMI (dataInfoMatrix Φ B X_plus X_minus U_minus) B P L α β).PosSemidef := by
  constructor
  · rintro ⟨K, hK, P, hPdiag, hKP⟩
    obtain ⟨hP, α, hα, β, hβ, hLMI⟩ :=
      (isQuadraticallyStabilizingFor_iff_exists_stabLMI hΦ hΦ₂₂ hne K P).mp hKP
    refine ⟨P, K * P, α, hα, β, hβ, hP, hPdiag, ?_, hLMI⟩
    exact (mul_inv_mem_blockSparseSubmodule_iff_of_blockDiag (K * P) hPdiag hP.isUnit).mp (by
      let _ : Invertible P := hP.isUnit.invertible
      rwa [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one])
  · rintro ⟨P, L, α, hα, β, hβ, hP, hPdiag, hL, hLMI⟩
    exact isInformativeForBlockDiagQuadStab_of_stabLMI hP hPdiag hL hα hβ hLMI

end BlockDiagonalLyapunov

end Papers.arxiv_2207_14770
