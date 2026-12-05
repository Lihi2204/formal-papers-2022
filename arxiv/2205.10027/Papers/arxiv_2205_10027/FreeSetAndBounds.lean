module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2205_10027.Objective

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Free-Set Restriction, Proximal Models, and Symmetric Congruence Bounds

Formalizes the active-coordinate free set, Hadamard restriction mask, quadratic proximal Newton
model, and symmetric congruence Loewner bounds from Sections 3.2, 4.1, and 5.3 of Shalom,
Treister, and Yavneh (`arXiv:2205.10027v2`).

1. **Free set and restriction mask**: `freeSet S A α`, `freeMask S A α`, symmetry
   `isSymm_freeMask`, Hadamard idempotence `freeMask_hadamard_freeMask`, Frobenius projection
   identities `frobenius_inner_hadamard_freeMask_left` and `frobenius_norm_hadamard_freeMask_le`.
2. **Symmetric congruence bounds**: `inner_sandwich_bounds_of_mem_loewnerBox`,
   `inv_mem_loewnerBox_of_mem_loewnerBox`, `loewnerBox_of_posDef`, and
   `inner_inv_sandwich_bounds_of_mem_loewnerBox`.
3. **Proximal models**: `proxModelObj`, `proxNewtonObj`, and off-free-set optimality
   characterization `isMinOn_proxNewtonObj_compl_freeSet_zero`,
   `eq_zero_of_isMinOn_proxNewtonObj_compl_freeSet`, and
   `isMinOn_proxNewtonObj_compl_freeSet_iff_eq_zero`.

## Main declarations

- `Papers.arxiv_2205_10027.freeSet`, `Papers.arxiv_2205_10027.freeMask`,
  `Papers.arxiv_2205_10027.isSymm_freeMask`,
  `Papers.arxiv_2205_10027.freeMask_hadamard_freeMask`,
  `Papers.arxiv_2205_10027.frobenius_inner_hadamard_freeMask_left`,
  `Papers.arxiv_2205_10027.frobenius_norm_hadamard_freeMask_le`.
- `Papers.arxiv_2205_10027.inner_sandwich_bounds_of_mem_loewnerBox`,
  `Papers.arxiv_2205_10027.inv_mem_loewnerBox_of_mem_loewnerBox`,
  `Papers.arxiv_2205_10027.loewnerBox_of_posDef`,
  `Papers.arxiv_2205_10027.inner_inv_sandwich_bounds_of_mem_loewnerBox`.
- `Papers.arxiv_2205_10027.proxModelObj`, `Papers.arxiv_2205_10027.proxNewtonObj`,
  `Papers.arxiv_2205_10027.proxNewtonObj_eq`,
  `Papers.arxiv_2205_10027.isMinOn_proxNewtonObj_compl_freeSet_zero`,
  `Papers.arxiv_2205_10027.eq_zero_of_isMinOn_proxNewtonObj_compl_freeSet`,
  `Papers.arxiv_2205_10027.isMinOn_proxNewtonObj_compl_freeSet_iff_eq_zero`.

## Source correspondence

- `ex_article.tex`:
  - Eq. `\ref{eq:proximal_gen}`: `proxModelObj`, `proxNewtonObj`.
  - Section 4.1, Eq. `\ref{eq:free_set}` and Eq. `\ref{M}` (Hsieh et al. Lemma 7): `freeSet`,
    `freeMask`, `isMinOn_proxNewtonObj_compl_freeSet_zero`,
    `eq_zero_of_isMinOn_proxNewtonObj_compl_freeSet`,
    `isMinOn_proxNewtonObj_compl_freeSet_iff_eq_zero`.
  - Symmetric Hessian congruence bounds used in Section 5.3:
    `inner_sandwich_bounds_of_mem_loewnerBox`, `inv_mem_loewnerBox_of_mem_loewnerBox`,
    `inner_inv_sandwich_bounds_of_mem_loewnerBox`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Kronecker Matrix MatrixOrder NNReal

namespace Papers.arxiv_2205_10027

/-! ### 1. Free Set and Restriction Mask -/

section FreeSetAndMask

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The free set of active coordinates where either `A i j ≠ 0` or `|∇f(A) i j| > α`. -/
def freeSet (S A : Matrix n n ℝ) (α : ℝ) : Set (n × n) :=
  {p : n × n | A p.1 p.2 ≠ 0 ∨ α < |glassoGrad S A p.1 p.2|}

/-- Unfolded definition of `freeSet`. -/
theorem freeSet_def (S A : Matrix n n ℝ) (α : ℝ) :
    freeSet S A α = {p : n × n | A p.1 p.2 ≠ 0 ∨ α < |glassoGrad S A p.1 p.2|} := by rfl

/-- Membership characterization for `freeSet`. -/
@[simp, grind =]
theorem mem_freeSet_iff {S A : Matrix n n ℝ} {α : ℝ} {i j : n} :
    (i, j) ∈ freeSet S A α ↔ A i j ≠ 0 ∨ α < |glassoGrad S A i j| := by rfl

/-- When `S` and `A` are symmetric, `(i, j) ∈ freeSet S A α` iff `(j, i) ∈ freeSet S A α`. -/
theorem mem_freeSet_swap_iff {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm) (α : ℝ)
    (i j : n) : (i, j) ∈ freeSet S A α ↔ (j, i) ∈ freeSet S A α := by
  have hAij : A i j = A j i := by
    simpa [transpose_apply] using congrFun (congrFun hA.eq j) i
  have hG := isSymm_glassoGrad hS hA
  have hGij : glassoGrad S A i j = glassoGrad S A j i := by
    simpa [transpose_apply] using congrFun (congrFun hG.eq j) i
  simp only [mem_freeSet_iff, hAij, hGij]

/-- Indicator mask of the free set: `1` on `freeSet S A α` and `0` outside. -/
def freeMask (S A : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ := by
  classical
  exact Matrix.of fun i j ↦ if (i, j) ∈ freeSet S A α then 1 else 0

/-- Entrywise evaluation of `freeMask`. -/
theorem freeMask_apply (S A : Matrix n n ℝ) (α : ℝ) (i j : n)
    [Decidable ((i, j) ∈ freeSet S A α)] :
    freeMask S A α i j = if (i, j) ∈ freeSet S A α then 1 else 0 := by
  classical
  dsimp [freeMask]
  split_ifs <;> rfl

/-- Unfolded definition of `freeMask`. -/
theorem freeMask_def (S A : Matrix n n ℝ) (α : ℝ)
    [∀ i j : n, Decidable ((i, j) ∈ freeSet S A α)] :
    freeMask S A α = Matrix.of fun i j ↦ if (i, j) ∈ freeSet S A α then 1 else 0 := by
  ext i j
  rw [freeMask_apply, Matrix.of_apply]

/-- Entrywise evaluation of `freeMask` inside the free set. -/
@[simp, grind =]
theorem freeMask_apply_of_mem {S A : Matrix n n ℝ} {α : ℝ} {i j : n}
    (h : (i, j) ∈ freeSet S A α) : freeMask S A α i j = 1 := by
  classical
  rw [freeMask_apply, ite_eq_left_iff]
  exact fun h' ↦ False.elim (h' h)

/-- Entrywise evaluation of `freeMask` outside the free set. -/
@[simp, grind =]
theorem freeMask_apply_of_notMem {S A : Matrix n n ℝ} {α : ℝ} {i j : n}
    (h : (i, j) ∉ freeSet S A α) : freeMask S A α i j = 0 := by
  classical
  rw [freeMask_apply, ite_eq_right_iff]
  exact fun h' ↦ False.elim (h h')

/-- When `S` and `A` are symmetric, `freeMask S A α` is symmetric. -/
theorem isSymm_freeMask {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm) (α : ℝ) :
    (freeMask S A α).IsSymm := by
  classical
  ext i j
  simp only [transpose_apply, freeMask_apply, mem_freeSet_swap_iff hS hA α j i]

/-- Idempotence of `freeMask` under the Hadamard product: `M ⊙ M = M`. -/
theorem freeMask_hadamard_freeMask (S A : Matrix n n ℝ) (α : ℝ) :
    freeMask S A α ⊙ freeMask S A α = freeMask S A α := by
  classical
  ext i j
  simp only [hadamard_apply, freeMask_apply]
  split_ifs <;> ring

section FroNormMask
open scoped Matrix.Norms.Frobenius

/-- Hadamard masking with `freeMask` acts as a self-adjoint projection under the Frobenius inner
product: `⟪M ⊙ X, Y⟫_ℝ = ⟪X, M ⊙ Y⟫_ℝ`. -/
theorem frobenius_inner_hadamard_freeMask_left (S A : Matrix n n ℝ) (α : ℝ)
    (X Y : Matrix n n ℝ) :
    ⟪freeMask S A α ⊙ X, Y⟫_ℝ = ⟪X, freeMask S A α ⊙ Y⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hadamard_apply]
  ring

private lemma frobenius_norm_sq_eq_sum_sq (X : Matrix n n ℝ) :
    ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- Masking by `freeMask` does not increase the Frobenius norm: `‖M ⊙ D‖ ≤ ‖D‖`. -/
theorem frobenius_norm_hadamard_freeMask_le (S A : Matrix n n ℝ) (α : ℝ) (D : Matrix n n ℝ) :
    ‖freeMask S A α ⊙ D‖ ≤ ‖D‖ := by
  classical
  have hsq : ‖freeMask S A α ⊙ D‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [hadamard_apply, freeMask_apply]
    split_ifs
    · simp
    · simp [sq_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end FroNormMask

end FreeSetAndMask

/-! ### 2. Loewner Sandwich Bounds for Congruence `D ↦ M * D * M` -/

section SandwichBounds

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma frobenius_norm_sq_eq_sum_sq' (X : Matrix n n ℝ) :
    ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

private lemma frobenius_norm_sq_transpose (X : Matrix n n ℝ) : ‖Xᵀ‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq', frobenius_norm_sq_eq_sum_sq', Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [transpose_apply]

private lemma frobenius_norm_sq_eq_trace_transpose_mul (X : Matrix n n ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma smul_norm_sq_le_inner_mul {M : Matrix n n ℝ} {c : ℝ}
    (hcM : c • (1 : Matrix n n ℝ) ≤ M) (Y : Matrix n n ℝ) :
    c * ‖Y‖ ^ 2 ≤ ⟪Y, M * Y⟫_ℝ := by
  have hpsd : (M - c • (1 : Matrix n n ℝ)).PosSemidef := Matrix.le_iff.mp hcM
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hpsd
  rw [conjTranspose_eq_transpose_of_trivial] at hB
  have hdiff : ⟪Y, M * Y⟫_ℝ - c * ‖Y‖ ^ 2 = ‖B * Y‖ ^ 2 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
    have h1 : (B * Y)ᵀ * (B * Y) = Yᵀ * (M - c • (1 : Matrix n n ℝ)) * Y := by
      rw [transpose_mul, hB]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_sub Yᵀ M (c • 1), Matrix.sub_mul, trace_sub, Matrix.mul_assoc Yᵀ M Y,
      mul_smul_comm, mul_one, smul_mul_assoc, trace_smul, smul_eq_mul]
  linarith [sq_nonneg ‖B * Y‖]

private lemma inner_mul_le_smul_norm_sq {M : Matrix n n ℝ} {c : ℝ}
    (hMc : M ≤ c • (1 : Matrix n n ℝ)) (Y : Matrix n n ℝ) :
    ⟪Y, M * Y⟫_ℝ ≤ c * ‖Y‖ ^ 2 := by
  have hpsd : (c • (1 : Matrix n n ℝ) - M).PosSemidef := Matrix.le_iff.mp hMc
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hpsd
  rw [conjTranspose_eq_transpose_of_trivial] at hB
  have hdiff : c * ‖Y‖ ^ 2 - ⟪Y, M * Y⟫_ℝ = ‖B * Y‖ ^ 2 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
    have h1 : (B * Y)ᵀ * (B * Y) = Yᵀ * (c • (1 : Matrix n n ℝ) - M) * Y := by
      rw [transpose_mul, hB]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_sub Yᵀ (c • 1) M, Matrix.sub_mul, trace_sub, mul_smul_comm, mul_one,
      smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc Yᵀ M Y]
  linarith [sq_nonneg ‖B * Y‖]

/-- **Two-sided quadratic congruence bound**: if `0 ≤ c₁` and `c₁ • 1 ≤ M ≤ c₂ • 1`, then for
every matrix `D`, `c₁ ^ 2 * ‖D‖ ^ 2 ≤ ⟪D, M * D * M⟫_ℝ ≤ c₂ ^ 2 * ‖D‖ ^ 2`. -/
theorem inner_sandwich_bounds_of_mem_loewnerBox {M : Matrix n n ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hM : M ∈ loewnerBox c₁ c₂) (D : Matrix n n ℝ) :
    c₁ ^ 2 * ‖D‖ ^ 2 ≤ ⟪D, M * D * M⟫_ℝ ∧ ⟪D, M * D * M⟫_ℝ ≤ c₂ ^ 2 * ‖D‖ ^ 2 := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    rw [mem_loewnerBox_iff] at hM
    have hc₂ : 0 ≤ c₂ := by
      have h1 := (Matrix.le_iff.mp hM.1).diag_nonneg (i := i₀)
      have h2 := (Matrix.le_iff.mp hM.2).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h1 h2
      linarith
    have hMpsd : M.PosSemidef := by
      have hc₁1 : (c₁ • (1 : Matrix n n ℝ)).PosSemidef := PosSemidef.one.smul hc₁
      simpa only [add_sub_cancel] using hc₁1.add (Matrix.le_iff.mp hM.1)
    obtain ⟨C, hC⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hMpsd
    rw [conjTranspose_eq_transpose_of_trivial] at hC
    let X : Matrix n n ℝ := C * D
    have hX_norm : ‖X‖ ^ 2 = ⟪D, M * D⟫_ℝ := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial]
      change ((C * D)ᵀ * (C * D)).trace = (Dᵀ * (M * D)).trace
      have hmul : (C * D)ᵀ * (C * D) = Dᵀ * (M * D) := by
        rw [transpose_mul, hC]
        simp only [Matrix.mul_assoc]
      rw [hmul]
    have hquad_eq : ⟪D, M * D * M⟫_ℝ = ⟪Xᵀ, M * Xᵀ⟫_ℝ := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose]
      change (Dᵀ * (M * D * M)).trace = (X * (M * Xᵀ)).trace
      have hlhs : (Dᵀ * (M * D * M)).trace = (Xᵀ * X * M).trace := by
        have hmul : Dᵀ * (M * D * M) = Xᵀ * X * M := by
          simp only [X, transpose_mul, ← Matrix.mul_assoc, hC]
        rw [hmul]
      have hrhs : (X * (M * Xᵀ)).trace = (Xᵀ * X * M).trace := by
        calc (X * (M * Xᵀ)).trace = (M * Xᵀ * X).trace := by
              rw [Matrix.trace_mul_comm X (M * Xᵀ), Matrix.mul_assoc]
          _ = (Xᵀ * X * M).trace := by
              rw [Matrix.mul_assoc M Xᵀ X, Matrix.trace_mul_comm M (Xᵀ * X)]
      rw [hlhs, hrhs]
    have hX_low := smul_norm_sq_le_inner_mul hM.1 D
    have hX_up := inner_mul_le_smul_norm_sq hM.2 D
    have hXt_low := smul_norm_sq_le_inner_mul hM.1 Xᵀ
    have hXt_up := inner_mul_le_smul_norm_sq hM.2 Xᵀ
    rw [frobenius_norm_sq_transpose, hX_norm, ← hquad_eq] at hXt_low hXt_up
    refine ⟨?_, ?_⟩
    · calc c₁ ^ 2 * ‖D‖ ^ 2 = c₁ * (c₁ * ‖D‖ ^ 2) := by ring
        _ ≤ c₁ * ⟪D, M * D⟫_ℝ := mul_le_mul_of_nonneg_left hX_low hc₁
        _ ≤ ⟪D, M * D * M⟫_ℝ := hXt_low
    · calc ⟪D, M * D * M⟫_ℝ ≤ c₂ * ⟪D, M * D⟫_ℝ := hXt_up
        _ ≤ c₂ * (c₂ * ‖D‖ ^ 2) := mul_le_mul_of_nonneg_left hX_up hc₂
        _ = c₂ ^ 2 * ‖D‖ ^ 2 := by ring
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hD : D = 0 := Subsingleton.elim D 0
    subst hD
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      mul_zero, zero_mul, inner_zero_right]
    exact ⟨le_rfl, le_rfl⟩

/-- Inversion reverses a positive Loewner box: if `0 < β` and `A ∈ loewnerBox β γ`, then
`A⁻¹ ∈ loewnerBox γ⁻¹ β⁻¹`. -/
theorem inv_mem_loewnerBox_of_mem_loewnerBox {β γ : ℝ} (hβ : 0 < β) {A : Matrix n n ℝ}
    (hA : A ∈ loewnerBox β γ) : A⁻¹ ∈ loewnerBox γ⁻¹ β⁻¹ := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
    have hβγ : 0 < γ := by
      have h1 := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hA).1).diag_nonneg (i := i₀)
      have h2 := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hA).2).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h1 h2
      linarith
    have hinv_smul : ∀ {c : ℝ}, c ≠ 0 → (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
      intro c hc
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [mem_loewnerBox_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · simpa only [hinv_smul hβγ.ne'] using hApd.inv_le_inv hA.2
    · simpa only [hinv_smul hβ.ne'] using (PosDef.one.smul hβ).inv_le_inv hA.1
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [mem_loewnerBox_iff, Matrix.le_iff, Matrix.le_iff]
    refine ⟨?_, ?_⟩ <;> rw [Subsingleton.elim (_ - _) 0] <;> exact PosSemidef.zero

/-- Spectral Loewner box for any positive-definite matrix `A` on a nonempty finite index type:
`A ∈ loewnerBox hA.isHermitian.minEigenvalue hA.isHermitian.maxEigenvalue`. -/
theorem loewnerBox_of_posDef [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    A ∈ loewnerBox hA.isHermitian.minEigenvalue hA.isHermitian.maxEigenvalue := by
  have hAh := hA.isHermitian
  rw [mem_loewnerBox_iff]
  refine ⟨?_, ?_⟩
  · have h_herm : (hAh.minEigenvalue • (1 : Matrix n n ℝ)).IsHermitian := by
      rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]
    rw [le_iff_forall_inner_toEuclideanLin_le h_herm hAh]
    intro x
    have hlow := hAh.minEigenvalue_mul_norm_sq_le_re_inner x
    simp only [RCLike.re_to_real] at hlow
    have hdiag : ⟪x, (hAh.minEigenvalue • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ =
        hAh.minEigenvalue * ‖x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right,
        show (1 : Matrix n n ℝ).toEuclideanLin x = x by simp [toEuclideanLin, toLpLin_one],
        real_inner_self_eq_norm_sq]
    rwa [hdiag]
  · have h_herm : (hAh.maxEigenvalue • (1 : Matrix n n ℝ)).IsHermitian := by
      rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]
    rw [le_iff_forall_inner_toEuclideanLin_le hAh h_herm]
    intro x
    have hup := hAh.re_inner_le_maxEigenvalue_mul_norm_sq x
    simp only [RCLike.re_to_real] at hup
    have hdiag : ⟪x, (hAh.maxEigenvalue • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ =
        hAh.maxEigenvalue * ‖x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right,
        show (1 : Matrix n n ℝ).toEuclideanLin x = x by simp [toEuclideanLin, toLpLin_one],
        real_inner_self_eq_norm_sq]
    rwa [hdiag]

/-- Two-sided inverse Hessian sandwich bound over a positive Loewner box `loewnerBox β γ`:
$\gamma^{-2} \|D\|_F^2 \le \langle D, A^{-1} D A^{-1} \rangle_F \le \beta^{-2} \|D\|_F^2$. -/
theorem inner_inv_sandwich_bounds_of_mem_loewnerBox {β γ : ℝ} (hβ : 0 < β)
    {A : Matrix n n ℝ} (hA : A ∈ loewnerBox β γ) (D : Matrix n n ℝ) :
    γ⁻¹ ^ 2 * ‖D‖ ^ 2 ≤ ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ ∧ ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ ≤ β⁻¹ ^ 2 * ‖D‖ ^ 2 := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    have hγ : 0 < γ := by
      have h1 := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hA).1).diag_nonneg (i := i₀)
      have h2 := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hA).2).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h1 h2
      linarith
    exact inner_sandwich_bounds_of_mem_loewnerBox (inv_pos.mpr hγ).le
      (inv_mem_loewnerBox_of_mem_loewnerBox hβ hA) D
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hD : D = 0 := Subsingleton.elim D 0
    subst hD
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      mul_zero, zero_mul, inner_zero_right]
    exact ⟨le_rfl, le_rfl⟩

end SandwichBounds

/-! ### 3. General Proximal Models and Off-Free-Set Complement Property -/

section ProximalModels

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- General quadratic proximal model $\tilde{F}(A + D)$ with Hessian surrogate `H`. -/
def proxModelObj (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ)
    (H : Matrix (n × n) (n × n) ℝ) (D : Matrix n n ℝ) : ℝ :=
  glassoSmooth S A + ⟪glassoGrad S A, D⟫_ℝ + (1 / 2) * (Matrix.vec D ⬝ᵥ (H *ᵥ Matrix.vec D)) +
    α * (A + D).entryL1Norm

/-- Unfolded definition of `proxModelObj`. -/
theorem proxModelObj_def (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ)
    (H : Matrix (n × n) (n × n) ℝ) (D : Matrix n n ℝ) :
    proxModelObj S α A H D =
      glassoSmooth S A + ⟪glassoGrad S A, D⟫_ℝ +
        (1 / 2) * (Matrix.vec D ⬝ᵥ (H *ᵥ Matrix.vec D)) +
        α * (A + D).entryL1Norm := by rfl

/-- Proximal Newton model with exact Hessian $H = A^{-1} \otimes A^{-1}$. -/
def proxNewtonObj (S : Matrix n n ℝ) (α : ℝ) (A D : Matrix n n ℝ) : ℝ :=
  proxModelObj S α A (A⁻¹ ⊗ₖ A⁻¹) D

/-- Matrix form of `proxNewtonObj` when `A.PosDef`. -/
theorem proxNewtonObj_eq (S : Matrix n n ℝ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef)
    (D : Matrix n n ℝ) :
    proxNewtonObj S α A D =
      glassoSmooth S A + ⟪glassoGrad S A, D⟫_ℝ + (1 / 2) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ +
        α * (A + D).entryL1Norm := by
  rw [proxNewtonObj, proxModelObj_def, dotProduct_vec_kronecker_inv_vec hA D]

private lemma zero_le_inner_grad_add_l1_sub_of_compl_freeSet (S : Matrix n n ℝ) (α : ℝ)
    {A D : Matrix n n ℝ} (hD : ∀ i j : n, (i, j) ∈ freeSet S A α → D i j = 0) :
    0 ≤ ⟪glassoGrad S A, D⟫_ℝ + α * ((A + D).entryL1Norm - A.entryL1Norm) := by
  classical
  rw [frobenius_real_inner_eq_sum_mul, entryL1Norm_def, entryL1Norm_def, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hmem : (i, j) ∈ freeSet S A α
  · rw [Matrix.add_apply, hD i j hmem, mul_zero, add_zero, sub_self, mul_zero, add_zero]
  · have hnot := hmem
    rw [mem_freeSet_iff, not_or, not_not, not_lt] at hnot
    rw [Matrix.add_apply, hnot.1, zero_add, abs_zero, sub_zero]
    have hbd : |glassoGrad S A i j * D i j| ≤ α * |D i j| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hnot.2 (abs_nonneg _)
    linarith [neg_abs_le (glassoGrad S A i j * D i j)]

/-- Off-free-set complement optimality: restricting the exact proximal Newton model
`proxNewtonObj S α A` to directions vanishing on `freeSet S A α` is minimized at `D = 0`. -/
theorem isMinOn_proxNewtonObj_compl_freeSet_zero (S : Matrix n n ℝ) (α : ℝ)
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsMinOn (proxNewtonObj S α A)
      {D : Matrix n n ℝ | ∀ i j : n, (i, j) ∈ freeSet S A α → D i j = 0} 0 := by
  intro D hD
  change proxNewtonObj S α A 0 ≤ proxNewtonObj S α A D
  rw [proxNewtonObj_eq S α hA 0, proxNewtonObj_eq S α hA D, inner_zero_right, Matrix.mul_zero,
    Matrix.zero_mul, inner_zero_left, mul_zero, add_zero, add_zero, add_zero]
  have hlin := zero_le_inner_grad_add_l1_sub_of_compl_freeSet S α hD
  have hquad : 0 ≤ ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ := by
    by_cases hn : Nonempty n
    · have := (inner_inv_sandwich_bounds_of_mem_loewnerBox hA.minEigenvalue_pos
        (loewnerBox_of_posDef hA) D).1
      exact le_trans (by positivity) this
    · have : IsEmpty n := not_nonempty_iff.mp hn
      rw [Subsingleton.elim D 0, inner_zero_left]
  linarith

/-- Uniqueness of the zero minimizer for the off-free-set restricted proximal Newton model:
when `A` is positive definite, any minimizer `D` of `proxNewtonObj S α A` over
directions vanishing on `freeSet S A α` satisfies `D = 0`. -/
theorem eq_zero_of_isMinOn_proxNewtonObj_compl_freeSet {S : Matrix n n ℝ} {α : ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) {D : Matrix n n ℝ}
    (hD : ∀ i j : n, (i, j) ∈ freeSet S A α → D i j = 0)
    (hmin : IsMinOn (proxNewtonObj S α A)
      {X : Matrix n n ℝ | ∀ i j : n, (i, j) ∈ freeSet S A α → X i j = 0} D) :
    D = 0 := by
  by_cases hn : Nonempty n
  · let ⟨i₀⟩ := hn
    have hzero_mem : (0 : Matrix n n ℝ) ∈
        {X : Matrix n n ℝ | ∀ i j : n, (i, j) ∈ freeSet S A α → X i j = 0} := by
      intro i j _
      rfl
    have hle : proxNewtonObj S α A D ≤ proxNewtonObj S α A 0 := hmin hzero_mem
    rw [proxNewtonObj_eq S α hA D, proxNewtonObj_eq S α hA 0, inner_zero_right, Matrix.mul_zero,
      Matrix.zero_mul, inner_zero_left, mul_zero, add_zero, add_zero, add_zero] at hle
    have hlin := zero_le_inner_grad_add_l1_sub_of_compl_freeSet S α hD
    have hquad_le : ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ ≤ 0 := by linarith
    have hbox_mem := loewnerBox_of_posDef hA
    have hbox := inner_inv_sandwich_bounds_of_mem_loewnerBox hA.minEigenvalue_pos hbox_mem D
    have hmax_pos : 0 < hA.isHermitian.maxEigenvalue := by
      have h1 := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hbox_mem).1).diag_nonneg (i := i₀)
      have h2 := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hbox_mem).2).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h1 h2
      linarith [hA.minEigenvalue_pos]
    have hinv_pos : 0 < (hA.isHermitian.maxEigenvalue)⁻¹ ^ 2 :=
      pow_pos (inv_pos.mpr hmax_pos) 2
    have hnorm_sq_le : ‖D‖ ^ 2 ≤ 0 := by nlinarith [hbox.1]
    have hnorm_zero : ‖D‖ = 0 := by nlinarith [norm_nonneg D]
    exact norm_eq_zero.mp hnorm_zero
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim D 0

/-- Characterization of minimizers of the off-free-set restricted proximal Newton model
(Lemma 7 of Hsieh et al.): a direction `D` vanishing on `freeSet S A α` minimizes
`proxNewtonObj S α A` on that subspace if and only if `D = 0`. -/
theorem isMinOn_proxNewtonObj_compl_freeSet_iff_eq_zero {S : Matrix n n ℝ} {α : ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) {D : Matrix n n ℝ}
    (hD : ∀ i j : n, (i, j) ∈ freeSet S A α → D i j = 0) :
    IsMinOn (proxNewtonObj S α A)
      {X : Matrix n n ℝ | ∀ i j : n, (i, j) ∈ freeSet S A α → X i j = 0} D ↔ D = 0 := by
  refine ⟨fun hmin ↦ eq_zero_of_isMinOn_proxNewtonObj_compl_freeSet hA hD hmin, fun h0 ↦ ?_⟩
  subst h0
  exact isMinOn_proxNewtonObj_compl_freeSet_zero S α hA

end ProximalModels

end Papers.arxiv_2205_10027
