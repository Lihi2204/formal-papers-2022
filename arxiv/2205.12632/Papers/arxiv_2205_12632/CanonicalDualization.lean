module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer,
   Christian Ebenbauer, "Robust Differential Dynamic Programming", arXiv:2205.12632,
   https://arxiv.org/abs/2205.12632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12632.Problem
public import Papers.arxiv_2205_12632.Robustness
public import PaperLib.Optimization.Conic.Dualization

import Mathlib.Data.Fintype.BigOperators

/-!
# Robust DDP: Canonical Dualization Convexification (Section 4.3)

Formalization of Section 4.3 of *Robust Differential Dynamic Programming* (`arXiv:2205.12632`):

1. **Canonical factorization and multiplier-cone decomposition**: `canonicalQBar`,
   `canonicalQBar_isSymm`, block-diagonal equivalence `canonicalQBar_eq_fromRows`, block-diagonal
   positive definiteness (`posDef_blockDiagonal'`, `posDef_blockDiagonal`), and explicit
   factorization `canonicalQBar_of_multiplierCone` of `Q + ∑ i ∈ s, λ i • ((M_p i)ᵀ M_p i -
   (M_m i)ᵀ M_m i)` with positive definite diagonal blocks when `∀ i ∈ s, 0 < λ i`.
2. **Modified Dualization Lemma**: `W₁_mulVec_injective_of_left_inv`,
   `isUnit_of_modifiedDualization_dual`, and `modifiedDualizationLemma` via
   `Matrix.scherer_dualization_iff`.
3. **Repaired canonical primal, dual, and Schur-complement LMIs**: `canonicalProjK`,
   `canonicalProjW`, `fromCols_canonicalProjK_canonicalProjW`, `canonicalW11`–`canonicalW32`,
   `canonicalW1`, `canonicalW2`, `canonicalW1LeftInv`, `canonicalPrimalMatrix`,
   `canonicalPrimal_congruence_eq_backwardLMIKernel`, repaired `canonicalDualProj`,
   `canonicalDualDiag`, `canonicalDualMatrix`, repaired `canonicalDualSchurLMI`,
   `canonicalDualSchurLMI_iff_canonicalDual`, `isBackwardLMIFeasible_of_canonicalDualSchurLMI`, and
   joint convexity `convex_canonicalDualSchurLMI_feasible`.
4. **Nontrivial `Fin 1` witness and Section 4.3 discrepancy counterexamples**:
   `exists_canonicalDualSchurLMI_witness_fin_one` and three compiling counterexamples
   (`erratum_canonicalProj_swappedRows`, `erratum_canonicalDual_swappedOffDiag`,
   `erratum_canonicalSchur_w12_for_w21`).

Standard Lean axioms only.
-/

@[expose] public section

namespace Papers.arxiv_2205_12632

noncomputable section

open Matrix
open scoped BigOperators

/-! ## Part 1: Canonical Factorization and Multiplier-Cone Decomposition -/

section CanonicalFactorization

variable {X U W I0 I1 I2 : Type*}

/-- Canonical factorized matrix `Qbar = Π₀ᵀ S₀ Π₀ + Π₁ᵀ S₁ Π₁ - Π₂ᵀ S₂ Π₂` (`main.tex:832-850`).
-/
def canonicalQBar [Fintype I0] [Fintype I1] [Fintype I2]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (S₀ : Matrix I0 I0 ℝ) (S₁ : Matrix I1 I1 ℝ)
    (S₂ : Matrix I2 I2 ℝ) : Matrix (QIdx X U W) (QIdx X U W) ℝ :=
  Pi₀ᵀ * S₀ * Pi₀ + Pi₁ᵀ * S₁ * Pi₁ - Pi₂ᵀ * S₂ * Pi₂

/-- Definitional expansion of `canonicalQBar`. -/
theorem canonicalQBar_def [Fintype I0] [Fintype I1] [Fintype I2]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (S₀ : Matrix I0 I0 ℝ) (S₁ : Matrix I1 I1 ℝ)
    (S₂ : Matrix I2 I2 ℝ) :
    canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂ =
      Pi₀ᵀ * S₀ * Pi₀ + Pi₁ᵀ * S₁ * Pi₁ - Pi₂ᵀ * S₂ * Pi₂ := rfl

/-- Zero-weight simplification for `canonicalQBar`. -/
@[simp, grind =] theorem canonicalQBar_zero [Fintype I0] [Fintype I1] [Fintype I2]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) :
    canonicalQBar Pi₀ Pi₁ Pi₂ 0 0 0 = 0 := by
  simp [canonicalQBar_def]

/-- Symmetry inheritance for `canonicalQBar`. -/
theorem canonicalQBar_isSymm [Fintype I0] [Fintype I1] [Fintype I2]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) {S₀ : Matrix I0 I0 ℝ} {S₁ : Matrix I1 I1 ℝ}
    {S₂ : Matrix I2 I2 ℝ} (hS₀ : S₀.IsSymm) (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) :
    (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂).IsSymm := by
  simp only [canonicalQBar_def, Matrix.IsSymm, transpose_sub, transpose_add, transpose_mul,
    transpose_transpose, hS₀.eq, hS₁.eq, hS₂.eq, Matrix.mul_assoc]

/-- Block-diagonal congruence identity for `canonicalQBar` (`main.tex:834-850`). -/
theorem canonicalQBar_eq_fromRows [Fintype I0] [Fintype I1] [Fintype I2]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (S₀ : Matrix I0 I0 ℝ) (S₁ : Matrix I1 I1 ℝ)
    (S₂ : Matrix I2 I2 ℝ) :
    canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂ =
      (fromRows Pi₀ (fromRows Pi₁ Pi₂))ᵀ * fromBlocks S₀ 0 0 (fromBlocks S₁ 0 0 (-S₂)) *
        fromRows Pi₀ (fromRows Pi₁ Pi₂) := by
  rw [transpose_fromRows, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, canonicalQBar_def, sub_eq_add_neg, Matrix.mul_assoc, add_assoc]

/-- Block-diagonal positive definiteness for dependent matrix families `blockDiagonal'`. -/
theorem posDef_blockDiagonal' {ι : Type*} {m : ι → Type*} [Finite ι] [DecidableEq ι]
    [∀ i, Finite (m i)] {D : ∀ i, Matrix (m i) (m i) ℝ} (hD : ∀ i, (D i).PosDef) :
    (blockDiagonal' D).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (m i) := fun i ↦ Fintype.ofFinite (m i)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, blockDiagonal'_transpose]
    exact congrArg blockDiagonal' (funext fun i ↦
      (isHermitian_iff_isSymm.mp (hD i).isHermitian).eq)
  · have hne : ∃ i₀, (fun r ↦ x ⟨i₀, r⟩) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (funext fun ⟨i, r⟩ ↦ congrFun (hall i) r)
    obtain ⟨i₀, hi₀⟩ := hne
    have hsum : star x ⬝ᵥ blockDiagonal' D *ᵥ x =
        ∑ i : ι, (fun r ↦ x ⟨i, r⟩) ⬝ᵥ D i *ᵥ (fun r ↦ x ⟨i, r⟩) := by
      simp only [star_trivial, dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [Fintype.sum_eq_single i]
      · refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [blockDiagonal'_apply_eq]
      · intro j hj
        exact Finset.sum_eq_zero fun r' _ ↦ by
          rw [blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]
    rw [hsum]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ (fun r ↦ x ⟨i, r⟩) ⬝ᵥ D i *ᵥ (fun r ↦ x ⟨i, r⟩) :=
      fun i _ ↦ by simpa only [star_trivial] using (hD i).posSemidef.dotProduct_mulVec_nonneg _
    have hpos : 0 < (fun r ↦ x ⟨i₀, r⟩) ⬝ᵥ D i₀ *ᵥ (fun r ↦ x ⟨i₀, r⟩) := by
      simpa only [star_trivial] using (hD i₀).dotProduct_mulVec_pos hi₀
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

/-- Block-diagonal positive definiteness for uniform-size matrix families `blockDiagonal`. -/
theorem posDef_blockDiagonal {ι m : Type*} [Finite ι] [DecidableEq ι] [Finite m]
    {D : ι → Matrix m m ℝ} (hD : ∀ i, (D i).PosDef) : (blockDiagonal D).PosDef := by
  let e : m × ι ≃ Σ _ : ι, m := (Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm
  have hsub : blockDiagonal D = (blockDiagonal' D).submatrix e e := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    rfl
  rw [hsub]
  exact (posDef_blockDiagonal' hD).submatrix e.injective

section MultiplierConeDecomposition

/-- Stacked factor matrix `Π₁` (or `Π₂`) for a finite multiplier family over `s`. -/
def multiplierStackFactor {ι : Type*} (s : Finset ι) {R : ι → Type*}
    (M : ∀ i, Matrix (R i) (QIdx X U W) ℝ) : Matrix (Σ i : s, R i.1) (QIdx X U W) ℝ :=
  Matrix.of fun ⟨i, r⟩ q ↦ M i.1 r q

/-- Definitional expansion of `multiplierStackFactor`. -/
theorem multiplierStackFactor_def {ι : Type*} (s : Finset ι) {R : ι → Type*}
    (M : ∀ i, Matrix (R i) (QIdx X U W) ℝ) :
    multiplierStackFactor (X := X) (U := U) (W := W) s M =
      Matrix.of fun ⟨i, r⟩ q ↦ M i.1 r q := rfl

/-- Entry evaluation of `multiplierStackFactor`. -/
@[simp, grind =] theorem multiplierStackFactor_apply {ι : Type*} (s : Finset ι) {R : ι → Type*}
    (M : ∀ i, Matrix (R i) (QIdx X U W) ℝ) (i : s) (r : R i.1) (q : QIdx X U W) :
    multiplierStackFactor (X := X) (U := U) (W := W) s M ⟨i, r⟩ q = M i.1 r q := rfl

/-- Block-diagonal weight matrix `diag_{i ∈ s}(λ i • 1)` for `multiplierStackFactor`. -/
def multiplierScaleBlock {ι : Type*} [DecidableEq ι] (s : Finset ι) (R : ι → Type*)
    [∀ i, DecidableEq (R i)] (lam : ι → ℝ) :
    Matrix (Σ i : s, R i.1) (Σ i : s, R i.1) ℝ :=
  blockDiagonal' fun i : s ↦ lam i.1 • (1 : Matrix (R i.1) (R i.1) ℝ)

/-- Definitional expansion of `multiplierScaleBlock`. -/
theorem multiplierScaleBlock_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (R : ι → Type*)
    [∀ i, DecidableEq (R i)] (lam : ι → ℝ) :
    multiplierScaleBlock s R lam =
      blockDiagonal' fun i : s ↦ lam i.1 • (1 : Matrix (R i.1) (R i.1) ℝ) := rfl

/-- Symmetry of `multiplierScaleBlock`. -/
theorem multiplierScaleBlock_isSymm {ι : Type*} [DecidableEq ι] (s : Finset ι) (R : ι → Type*)
    [∀ i, DecidableEq (R i)] (lam : ι → ℝ) : (multiplierScaleBlock s R lam).IsSymm := by
  rw [multiplierScaleBlock_def, Matrix.IsSymm, blockDiagonal'_transpose]
  refine congrArg blockDiagonal' (funext fun i ↦ ?_)
  rw [transpose_smul, transpose_one]

/-- Positive definiteness of `multiplierScaleBlock` when all weights on `s` are strictly positive.
-/
theorem multiplierScaleBlock_posDef {ι : Type*} [DecidableEq ι] (s : Finset ι) (R : ι → Type*)
    [∀ i, Finite (R i)] [∀ i, DecidableEq (R i)] {lam : ι → ℝ} (hlam : ∀ i ∈ s, 0 < lam i) :
    (multiplierScaleBlock s R lam).PosDef := by
  rw [multiplierScaleBlock_def]
  exact posDef_blockDiagonal' fun i ↦ PosDef.one.smul (hlam i.1 i.2)

private lemma transpose_multiplierStackFactor_mul_scale_mul {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (M : ∀ i, Matrix (R i) (QIdx X U W) ℝ) (lam : ι → ℝ) :
    (multiplierStackFactor s M)ᵀ * multiplierScaleBlock s R lam * multiplierStackFactor s M =
      ∑ i ∈ s, lam i • ((M i)ᵀ * M i) := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.univ_sigma_univ, Finset.sum_sigma]
  have hinner : ∀ (j : s) (r' : R j.1),
      (∑ i : s, ∑ r : R i.1,
        multiplierStackFactor s M ⟨i, r⟩ a * multiplierScaleBlock s R lam ⟨i, r⟩ ⟨j, r'⟩) =
        lam j.1 * M j.1 r' a := by
    intro j r'
    rw [Fintype.sum_eq_single j]
    · simp [multiplierScaleBlock_def, blockDiagonal'_apply_eq, Matrix.one_apply, mul_ite, mul_comm]
    · intro i hij
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [multiplierScaleBlock_def, blockDiagonal'_apply_ne _ _ _ hij]
  simp_rw [hinner, multiplierStackFactor_apply]
  have hprod : ∑ i : s, lam i.1 * ∑ r : R i.1, M i.1 r a * M i.1 r b =
      ∑ i ∈ s, lam i * ∑ r : R i, M i r a * M i r b := by
    rw [← Finset.sum_coe_sort s]
  rw [← hprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Symmetric multiplier-cone decomposition (`main.tex:858-897`): decomposing
`Q + ∑ i ∈ s, λ i • ((M_p i)ᵀ M_p i - (M_m i)ᵀ M_m i)` as `canonicalQBar` with `S₀ = Q`,
`S₁ = multiplierScaleBlock s Rp lam`, `S₂ = multiplierScaleBlock s Rm lam`, both positive definite
whenever `∀ i ∈ s, 0 < lam i`. -/
theorem canonicalQBar_of_multiplierCone {ι : Type*} {Rp Rm : ι → Type*}
    [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq U] [DecidableEq W]
    [DecidableEq ι] [∀ i, Fintype (Rp i)] [∀ i, DecidableEq (Rp i)]
    [∀ i, Fintype (Rm i)] [∀ i, DecidableEq (Rm i)]
    (s : Finset ι) (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (M_p : ∀ i, Matrix (Rp i) (QIdx X U W) ℝ)
    (M_m : ∀ i, Matrix (Rm i) (QIdx X U W) ℝ) (lam : ι → ℝ) :
    let M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ :=
      fun i ↦ (M_p i)ᵀ * M_p i - (M_m i)ᵀ * M_m i
    (∀ i, (M_gen i).IsSymm) ∧
      Q + ∑ i ∈ s, lam i • M_gen i =
        canonicalQBar (1 : Matrix (QIdx X U W) (QIdx X U W) ℝ)
          (multiplierStackFactor s M_p) (multiplierStackFactor s M_m)
          Q (multiplierScaleBlock s Rp lam) (multiplierScaleBlock s Rm lam) ∧
      ((∀ i ∈ s, 0 < lam i) →
        (multiplierScaleBlock s Rp lam).PosDef ∧
          (multiplierScaleBlock s Rm lam).PosDef) := by
  refine ⟨fun i ↦ ?_, ?_, fun hpos ↦
    ⟨multiplierScaleBlock_posDef s Rp hpos, multiplierScaleBlock_posDef s Rm hpos⟩⟩
  · rw [Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, transpose_mul,
      transpose_transpose]
  · simp only [smul_sub, Finset.sum_sub_distrib, canonicalQBar_def, transpose_one,
      Matrix.one_mul, Matrix.mul_one,
      transpose_multiplierStackFactor_mul_scale_mul s M_p lam,
      transpose_multiplierStackFactor_mul_scale_mul s M_m lam]
    abel

private lemma uniform_stack_eq {ι Rp₀ : Type*} [DecidableEq ι] [Fintype Rp₀] [DecidableEq Rp₀]
    (s : Finset ι) (M : ι → Matrix Rp₀ (QIdx X U W) ℝ) (lam : ι → ℝ) :
    (Matrix.of fun (ri : Rp₀ × s) q ↦ M ri.2.1 ri.1 q)ᵀ *
        (blockDiagonal fun i : s ↦ lam i.1 • (1 : Matrix Rp₀ Rp₀ ℝ)) *
        Matrix.of (fun (ri : Rp₀ × s) q ↦ M ri.2.1 ri.1 q) =
      (multiplierStackFactor s M)ᵀ * multiplierScaleBlock s (fun _ ↦ Rp₀) lam *
        multiplierStackFactor s M := by
  let e : Rp₀ × s ≃ Σ _ : s, Rp₀ := (Equiv.prodComm Rp₀ s).trans (Equiv.sigmaEquivProd s Rp₀).symm
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, multiplierScaleBlock_def]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ⟨i, r⟩ _ ↦ ?_
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ⟨j, r'⟩ _ ↦ ?_
  simp [e, blockDiagonal_apply, blockDiagonal'_apply]

/-- Uniform-size `Matrix.blockDiagonal` specialization of `canonicalQBar_of_multiplierCone`. -/
theorem canonicalQBar_of_multiplierCone_uniform {ι Rp₀ Rm₀ : Type*}
    [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq U] [DecidableEq W]
    [DecidableEq ι] [Fintype Rp₀] [DecidableEq Rp₀] [Fintype Rm₀] [DecidableEq Rm₀]
    (s : Finset ι) (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (M_p : ι → Matrix Rp₀ (QIdx X U W) ℝ) (M_m : ι → Matrix Rm₀ (QIdx X U W) ℝ)
    (lam : ι → ℝ) :
    let M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ :=
      fun i ↦ (M_p i)ᵀ * M_p i - (M_m i)ᵀ * M_m i
    let Pi₁ : Matrix (Rp₀ × s) (QIdx X U W) ℝ := Matrix.of fun ⟨r, i⟩ q ↦ M_p i.1 r q
    let Pi₂ : Matrix (Rm₀ × s) (QIdx X U W) ℝ := Matrix.of fun ⟨r, i⟩ q ↦ M_m i.1 r q
    let S₁ : Matrix (Rp₀ × s) (Rp₀ × s) ℝ :=
      blockDiagonal fun i : s ↦ lam i.1 • (1 : Matrix Rp₀ Rp₀ ℝ)
    let S₂ : Matrix (Rm₀ × s) (Rm₀ × s) ℝ :=
      blockDiagonal fun i : s ↦ lam i.1 • (1 : Matrix Rm₀ Rm₀ ℝ)
    Q + ∑ i ∈ s, lam i • M_gen i =
      canonicalQBar (1 : Matrix (QIdx X U W) (QIdx X U W) ℝ) Pi₁ Pi₂ Q S₁ S₂ ∧
      ((∀ i ∈ s, 0 < lam i) → S₁.PosDef ∧ S₂.PosDef) := by
  have hmain := canonicalQBar_of_multiplierCone s Q M_p M_m lam
  refine ⟨?_, fun hpos ↦ ⟨posDef_blockDiagonal fun i ↦ PosDef.one.smul (hpos i.1 i.2),
    posDef_blockDiagonal fun i ↦ PosDef.one.smul (hpos i.1 i.2)⟩⟩
  rw [hmain.2.1, canonicalQBar_def, canonicalQBar_def]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, uniform_stack_eq]

end MultiplierConeDecomposition

end CanonicalFactorization

/-! ## Part 2: Modified Dualization Lemma (`lem:Dualization2`, `main.tex:956-1025`) -/

section ModifiedDualization

/-- Having a left inverse `W₁_pinv * W₁ = 1` implies `W₁.mulVec` is injective. -/
theorem W₁_mulVec_injective_of_left_inv {k m : Type*} [Fintype k] [Fintype m] [DecidableEq k]
    {W₁ : Matrix m k ℝ} {W₁_pinv : Matrix k m ℝ} (hpinv : W₁_pinv * W₁ = 1) :
    Function.Injective W₁.mulVec := by
  intro x y hxy
  have h1 := congrArg W₁_pinv.mulVec hxy
  simpa [mulVec_mulVec, hpinv] using h1

/-- Dual matrix inequalities in `lem:Dualization2` automatically force `IsUnit P`. -/
theorem isUnit_of_modifiedDualization_dual {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    (W₂ : Matrix n k ℝ) (W₁_pinv : Matrix k m ℝ)
    (hd1 : ((fromRows (W₂ * W₁_pinv)ᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ *
      fromRows (W₂ * W₁_pinv)ᵀ (-1 : Matrix n n ℝ)).PosDef)
    (hd2 : (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
      fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))).PosDef) :
    IsUnit P :=
  Matrix.isUnit_of_dual_dualization hd1 hd2

/-- **Modified Dualization Lemma (`lem:Dualization2`, `main.tex:956-1025`)**: when `W₁` admits a
left inverse `W₁_pinv * W₁ = 1`, the dual matrix inequalities with `W = W₂ * W₁_pinv` imply the
primal matrix inequalities with `(W₁; W₂)`. -/
theorem modifiedDualizationLemma {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    [DecidableEq k] [DecidableEq m] [DecidableEq n] {P : Matrix (m ⊕ n) (m ⊕ n) ℝ}
    (hP : P.IsSymm) (W₁ : Matrix m k ℝ) (W₂ : Matrix n k ℝ) (W₁_pinv : Matrix k m ℝ)
    (hpinv : W₁_pinv * W₁ = 1)
    (hd1 : ((fromRows (W₂ * W₁_pinv)ᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ *
      fromRows (W₂ * W₁_pinv)ᵀ (-1 : Matrix n n ℝ)).PosDef)
    (hd2 : (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
      fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))).PosDef) :
    (-((fromRows W₁ W₂)ᵀ * P * fromRows W₁ W₂)).PosDef ∧
      ((fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ))ᵀ * P *
        fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ)).PosDef := by
  obtain ⟨hp1, hp2⟩ := (Matrix.scherer_dualization_iff hP (W₂ * W₁_pinv)).mpr ⟨hd1, hd2⟩
  refine ⟨?_, hp2⟩
  have hprod : fromRows (1 : Matrix m m ℝ) (W₂ * W₁_pinv) * W₁ = fromRows W₁ W₂ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.mul_assoc, hpinv, Matrix.mul_one]
  have hcongr : -((fromRows W₁ W₂)ᵀ * P * fromRows W₁ W₂) =
      W₁ᴴ * (-((fromRows (1 : Matrix m m ℝ) (W₂ * W₁_pinv))ᵀ * P *
        fromRows (1 : Matrix m m ℝ) (W₂ * W₁_pinv))) * W₁ := by
    rw [← hprod, transpose_mul, conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [hcongr]
  exact hp1.conjTranspose_mul_mul_same (W₁_mulVec_injective_of_left_inv hpinv)

end ModifiedDualization

/-! ## Part 3: Repaired Canonical Primal, Dual, and Schur-Complement LMIs -/

section CanonicalDualSection

variable {X U W I0 I1 I2 : Type*}

/-- Repaired state-feedback projection `[I; K; 0]` mapping `(1, δx)` to `(1, δx, K(1, δx), 0)`
(`main.tex:930-935`, with `δu` and `δw` rows matching `QIdx X U W`). -/
def canonicalProjK [DecidableEq X] (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (QIdx X U W) (Unit ⊕ X) ℝ :=
  fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (fromRows K (0 : Matrix W (Unit ⊕ X) ℝ))

/-- Definitional expansion of `canonicalProjK`. -/
theorem canonicalProjK_def [DecidableEq X] (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalProjK (W := W) K =
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (fromRows K (0 : Matrix W (Unit ⊕ X) ℝ)) :=
  rfl

/-- Affine linearity of `canonicalProjK` under convex combinations. -/
theorem canonicalProjK_one_sub_smul_add_smul [DecidableEq X]
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    canonicalProjK (W := W) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • canonicalProjK K₁ + t • canonicalProjK K₂ := by
  ext (i | (i | i)) j <;> simp [canonicalProjK_def]; ring

/-- Repaired disturbance projection `[0; 0; I]` mapping `δw` to `(0, 0, 0, δw)`
(`main.tex:947-952`, with `δu` and `δw` rows matching `QIdx X U W`). -/
def canonicalProjW [DecidableEq W] : Matrix (QIdx X U W) W ℝ :=
  fromRows (0 : Matrix (Unit ⊕ X) W ℝ) (fromRows (0 : Matrix U W ℝ) (1 : Matrix W W ℝ))

/-- Definitional expansion of `canonicalProjW`. -/
theorem canonicalProjW_def [DecidableEq W] :
    (canonicalProjW : Matrix (QIdx X U W) W ℝ) =
      fromRows (0 : Matrix (Unit ⊕ X) W ℝ) (fromRows (0 : Matrix U W ℝ) (1 : Matrix W W ℝ)) :=
  rfl

/-- Combining `canonicalProjK K` and `canonicalProjW` columnwise recovers `backwardProj K`. -/
theorem fromCols_canonicalProjK_canonicalProjW [DecidableEq X] [DecidableEq W]
    (K : Matrix U (Unit ⊕ X) ℝ) :
    fromCols (canonicalProjK (W := W) K) canonicalProjW = backwardProj K := by
  rw [canonicalProjK_def, canonicalProjW_def, backwardProj_def, fromCols_fromRows_eq_fromBlocks]

/-- Explicit left inverse `W₁† = fromBlocks 1 0 (-W₁₂† W₁₁) W₁₂†` (`main.tex:1040-1049`). -/
def canonicalW1LeftInv [Fintype I2] [DecidableEq X]
    (W₁₂_pinv : Matrix W I2 ℝ) (W₁₁ : Matrix I2 (Unit ⊕ X) ℝ) :
    Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ I2) ℝ :=
  fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0 (-W₁₂_pinv * W₁₁) W₁₂_pinv

/-- Definitional expansion of `canonicalW1LeftInv`. -/
theorem canonicalW1LeftInv_def [Fintype I2] [DecidableEq X]
    (W₁₂_pinv : Matrix W I2 ℝ) (W₁₁ : Matrix I2 (Unit ⊕ X) ℝ) :
    canonicalW1LeftInv W₁₂_pinv W₁₁ =
      fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0 (-W₁₂_pinv * W₁₁) W₁₂_pinv := rfl

section WBlocks

variable [Fintype X] [Fintype U] [Fintype W]

/-- Canonical factor block `W₁₁(K) = Π₂ * canonicalProjK K` (`main.tex:920,926`). -/
def canonicalW11 [DecidableEq X] (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) : Matrix I2 (Unit ⊕ X) ℝ :=
  Pi₂ * canonicalProjK K

/-- Definitional expansion of `canonicalW11`. -/
theorem canonicalW11_def [DecidableEq X] (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalW11 Pi₂ K = Pi₂ * canonicalProjK K := rfl

/-- Affine linearity of `canonicalW11` under convex combinations. -/
theorem canonicalW11_one_sub_smul_add_smul [DecidableEq X] (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    canonicalW11 Pi₂ ((1 - t) • K₁ + t • K₂) =
      (1 - t) • canonicalW11 Pi₂ K₁ + t • canonicalW11 Pi₂ K₂ := by
  simp only [canonicalW11_def, canonicalProjK_one_sub_smul_add_smul, Matrix.mul_add,
    Matrix.mul_smul]

/-- Canonical factor block `W₁₂ = Π₂ * canonicalProjW` (`main.tex:937,943`). -/
def canonicalW12 [DecidableEq W] (Pi₂ : Matrix I2 (QIdx X U W) ℝ) : Matrix I2 W ℝ :=
  Pi₂ * canonicalProjW

/-- Definitional expansion of `canonicalW12`. -/
theorem canonicalW12_def [DecidableEq W] (Pi₂ : Matrix I2 (QIdx X U W) ℝ) :
    canonicalW12 Pi₂ = Pi₂ * canonicalProjW := rfl

/-- Canonical factor block `W₂₁(K) = Π₁ * canonicalProjK K` (`main.tex:921,927`). -/
def canonicalW21 [DecidableEq X] (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) : Matrix I1 (Unit ⊕ X) ℝ := Pi₁ * canonicalProjK K

/-- Definitional expansion of `canonicalW21`. -/
theorem canonicalW21_def [DecidableEq X] (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) : canonicalW21 Pi₁ K = Pi₁ * canonicalProjK K := rfl

/-- Affine linearity of `canonicalW21` under convex combinations. -/
theorem canonicalW21_one_sub_smul_add_smul [DecidableEq X] (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    canonicalW21 Pi₁ ((1 - t) • K₁ + t • K₂) =
      (1 - t) • canonicalW21 Pi₁ K₁ + t • canonicalW21 Pi₁ K₂ := by
  simp only [canonicalW21_def, canonicalProjK_one_sub_smul_add_smul, Matrix.mul_add,
    Matrix.mul_smul]

/-- Canonical factor block `W₂₂ = Π₁ * canonicalProjW` (`main.tex:938,944`). -/
def canonicalW22 [DecidableEq W] (Pi₁ : Matrix I1 (QIdx X U W) ℝ) : Matrix I1 W ℝ :=
  Pi₁ * canonicalProjW

/-- Definitional expansion of `canonicalW22`. -/
theorem canonicalW22_def [DecidableEq W] (Pi₁ : Matrix I1 (QIdx X U W) ℝ) :
    canonicalW22 Pi₁ = Pi₁ * canonicalProjW := rfl

/-- Canonical factor block `W₃₁(K) = Π₀ * canonicalProjK K` (`main.tex:922,928`). -/
def canonicalW31 [DecidableEq X] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) : Matrix I0 (Unit ⊕ X) ℝ := Pi₀ * canonicalProjK K

/-- Definitional expansion of `canonicalW31`. -/
theorem canonicalW31_def [DecidableEq X] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) : canonicalW31 Pi₀ K = Pi₀ * canonicalProjK K := rfl

/-- Affine linearity of `canonicalW31` under convex combinations. -/
theorem canonicalW31_one_sub_smul_add_smul [DecidableEq X] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    canonicalW31 Pi₀ ((1 - t) • K₁ + t • K₂) =
      (1 - t) • canonicalW31 Pi₀ K₁ + t • canonicalW31 Pi₀ K₂ := by
  simp only [canonicalW31_def, canonicalProjK_one_sub_smul_add_smul, Matrix.mul_add,
    Matrix.mul_smul]

/-- Canonical factor block `W₃₂ = Π₀ * canonicalProjW` (`main.tex:939,945`). -/
def canonicalW32 [DecidableEq W] (Pi₀ : Matrix I0 (QIdx X U W) ℝ) : Matrix I0 W ℝ :=
  Pi₀ * canonicalProjW

/-- Definitional expansion of `canonicalW32`. -/
theorem canonicalW32_def [DecidableEq W] (Pi₀ : Matrix I0 (QIdx X U W) ℝ) :
    canonicalW32 Pi₀ = Pi₀ * canonicalProjW := rfl

/-- Top primal factor `W₁(K) = fromBlocks 1 0 (W₁₁(K)) W₁₂` (`main.tex:1029-1032`). -/
def canonicalW1 [DecidableEq X] [DecidableEq W] (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) : Matrix ((Unit ⊕ X) ⊕ I2) ((Unit ⊕ X) ⊕ W) ℝ :=
  fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0 (canonicalW11 Pi₂ K) (canonicalW12 Pi₂)

/-- Definitional expansion of `canonicalW1`. -/
theorem canonicalW1_def [DecidableEq X] [DecidableEq W] (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalW1 Pi₂ K =
      fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0 (canonicalW11 Pi₂ K) (canonicalW12 Pi₂) :=
  rfl

/-- Bottom primal factor `W₂(K) = fromBlocks (W₂₁(K)) W₂₂ (W₃₁(K)) W₃₂` (`main.tex:1033-1036`).
-/
def canonicalW2 [DecidableEq X] [DecidableEq W] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (Pi₁ : Matrix I1 (QIdx X U W) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (I1 ⊕ I0) ((Unit ⊕ X) ⊕ W) ℝ :=
  fromBlocks (canonicalW21 Pi₁ K) (canonicalW22 Pi₁) (canonicalW31 Pi₀ K) (canonicalW32 Pi₀)

/-- Definitional expansion of `canonicalW2`. -/
theorem canonicalW2_def [DecidableEq X] [DecidableEq W] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (Pi₁ : Matrix I1 (QIdx X U W) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalW2 Pi₀ Pi₁ K =
      fromBlocks (canonicalW21 Pi₁ K) (canonicalW22 Pi₁) (canonicalW31 Pi₀ K) (canonicalW32 Pi₀) :=
  rfl

/-- When `W₁₂_pinv * canonicalW12 Pi₂ = 1`, `canonicalW1LeftInv` is a left inverse of
`canonicalW1 Pi₂ K`. -/
theorem canonicalW1LeftInv_mul_canonicalW1 [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (hpinv : W₁₂_pinv * canonicalW12 Pi₂ = 1) :
    canonicalW1LeftInv W₁₂_pinv (canonicalW11 Pi₂ K) * canonicalW1 Pi₂ K = 1 := by
  rw [canonicalW1LeftInv_def, canonicalW1_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.neg_mul, neg_add_cancel, hpinv, fromBlocks_one]

/-- Eliminated dual factor `Wtilde₁₁(K) = W₂₁(K) - W₂₂ W₁₂† W₁₁(K)` (`main.tex:1062,1067`). -/
def canonicalWtilde11 [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₁ : Matrix I1 (QIdx X U W) ℝ) (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) : Matrix I1 (Unit ⊕ X) ℝ :=
  canonicalW21 Pi₁ K - canonicalW22 Pi₁ * W₁₂_pinv * canonicalW11 Pi₂ K

/-- Definitional expansion of `canonicalWtilde11`. -/
theorem canonicalWtilde11_def [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₁ : Matrix I1 (QIdx X U W) ℝ) (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K =
      canonicalW21 Pi₁ K - canonicalW22 Pi₁ * W₁₂_pinv * canonicalW11 Pi₂ K := rfl

/-- Affine linearity of `canonicalWtilde11` under convex combinations. -/
theorem canonicalWtilde11_one_sub_smul_add_smul [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₁ : Matrix I1 (QIdx X U W) ℝ) (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv ((1 - t) • K₁ + t • K₂) =
      (1 - t) • canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K₁ +
        t • canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K₂ := by
  ext i j
  simp only [canonicalWtilde11_def, canonicalW21_one_sub_smul_add_smul,
    canonicalW11_one_sub_smul_add_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Eliminated dual factor `Wtilde₁₂ = W₂₂ W₁₂†` (`main.tex:1062,1067`). -/
def canonicalWtilde12 [DecidableEq W] (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) : Matrix I1 I2 ℝ := canonicalW22 Pi₁ * W₁₂_pinv

/-- Definitional expansion of `canonicalWtilde12`. -/
theorem canonicalWtilde12_def [DecidableEq W] (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) :
    canonicalWtilde12 Pi₁ W₁₂_pinv = canonicalW22 Pi₁ * W₁₂_pinv := rfl

/-- Eliminated dual factor `Wtilde₂₁(K) = W₃₁(K) - W₃₂ W₁₂† W₁₁(K)` (`main.tex:1063,1068`). -/
def canonicalWtilde21 [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) : Matrix I0 (Unit ⊕ X) ℝ :=
  canonicalW31 Pi₀ K - canonicalW32 Pi₀ * W₁₂_pinv * canonicalW11 Pi₂ K

/-- Definitional expansion of `canonicalWtilde21`. -/
theorem canonicalWtilde21_def [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K =
      canonicalW31 Pi₀ K - canonicalW32 Pi₀ * W₁₂_pinv * canonicalW11 Pi₂ K := rfl

/-- Affine linearity of `canonicalWtilde21` under convex combinations. -/
theorem canonicalWtilde21_one_sub_smul_add_smul [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv ((1 - t) • K₁ + t • K₂) =
      (1 - t) • canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K₁ +
        t • canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K₂ := by
  ext i j
  simp only [canonicalWtilde21_def, canonicalW31_one_sub_smul_add_smul,
    canonicalW11_one_sub_smul_add_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Eliminated dual factor `Wtilde₂₂ = W₃₂ W₁₂†` (`main.tex:1063,1068`). -/
def canonicalWtilde22 [DecidableEq W] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) : Matrix I0 I2 ℝ := canonicalW32 Pi₀ * W₁₂_pinv

/-- Definitional expansion of `canonicalWtilde22`. -/
theorem canonicalWtilde22_def [DecidableEq W] (Pi₀ : Matrix I0 (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W I2 ℝ) :
    canonicalWtilde22 Pi₀ W₁₂_pinv = canonicalW32 Pi₀ * W₁₂_pinv := rfl

/-- Explicit block product `W₂(K) * W₁†` (`main.tex:1050-1070`). -/
theorem canonicalW2_mul_canonicalW1LeftInv [Fintype I2] [DecidableEq X] [DecidableEq W]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalW2 Pi₀ Pi₁ K * canonicalW1LeftInv W₁₂_pinv (canonicalW11 Pi₂ K) =
      fromBlocks (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K) (canonicalWtilde12 Pi₁ W₁₂_pinv)
        (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K) (canonicalWtilde22 Pi₀ W₁₂_pinv) := by
  rw [canonicalW2_def, canonicalW1LeftInv_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    canonicalWtilde11_def, canonicalWtilde12_def, canonicalWtilde21_def, canonicalWtilde22_def,
    Matrix.mul_assoc, sub_eq_add_neg]

end WBlocks

section PrimalCanonical

/-- Canonical block-diagonal primal matrix `diag(-P, -S₂, S₁, S₀)` (`main.tex:902-907`). -/
def canonicalPrimalMatrix (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (S₂ : Matrix I2 I2 ℝ)
    (S₁ : Matrix I1 I1 ℝ) (S₀ : Matrix I0 I0 ℝ) :
    Matrix (((Unit ⊕ X) ⊕ I2) ⊕ (I1 ⊕ I0)) (((Unit ⊕ X) ⊕ I2) ⊕ (I1 ⊕ I0)) ℝ :=
  fromBlocks (fromBlocks (-P) 0 0 (-S₂)) 0 0 (fromBlocks S₁ 0 0 S₀)

/-- Definitional expansion of `canonicalPrimalMatrix`. -/
theorem canonicalPrimalMatrix_def (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (S₂ : Matrix I2 I2 ℝ)
    (S₁ : Matrix I1 I1 ℝ) (S₀ : Matrix I0 I0 ℝ) :
    canonicalPrimalMatrix P S₂ S₁ S₀ =
      fromBlocks (fromBlocks (-P) 0 0 (-S₂)) 0 0 (fromBlocks S₁ 0 0 S₀) := rfl

/-- Symmetry inheritance for `canonicalPrimalMatrix`. -/
theorem canonicalPrimalMatrix_isSymm {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {S₂ : Matrix I2 I2 ℝ}
    {S₁ : Matrix I1 I1 ℝ} {S₀ : Matrix I0 I0 ℝ}
    (hP : P.IsSymm) (hS₂ : S₂.IsSymm) (hS₁ : S₁.IsSymm) (hS₀ : S₀.IsSymm) :
    (canonicalPrimalMatrix P S₂ S₁ S₀).IsSymm := by
  rw [canonicalPrimalMatrix_def, Matrix.IsSymm, fromBlocks_transpose, fromBlocks_transpose,
    fromBlocks_transpose]
  simp only [transpose_zero, transpose_neg, hP.eq, hS₂.eq, hS₁.eq, hS₀.eq]

/-- Invertibility characterization of `canonicalPrimalMatrix` in terms of its four blocks. -/
theorem isUnit_canonicalPrimalMatrix_iff [Fintype X] [Fintype I2] [Fintype I1] [Fintype I0]
    [DecidableEq X] [DecidableEq I2] [DecidableEq I1] [DecidableEq I0]
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (S₂ : Matrix I2 I2 ℝ)
    (S₁ : Matrix I1 I1 ℝ) (S₀ : Matrix I0 I0 ℝ) :
    IsUnit (canonicalPrimalMatrix P S₂ S₁ S₀) ↔
      IsUnit P ∧ IsUnit S₂ ∧ IsUnit S₁ ∧ IsUnit S₀ := by
  rw [canonicalPrimalMatrix_def, isUnit_fromBlocks_zero₁₂, isUnit_fromBlocks_zero₁₂,
    isUnit_fromBlocks_zero₁₂, IsUnit.neg_iff, IsUnit.neg_iff, and_assoc]

private lemma inv_neg_canonical {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix l l ℝ} (hA : IsUnit A) : (-A)⁻¹ = -A⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)])

private lemma inv_fromBlocks_diag_canonical {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : IsUnit A) (hD : IsUnit D) :
    (fromBlocks A (0 : Matrix m n ℝ) 0 D)⁻¹ = fromBlocks A⁻¹ (0 : Matrix m n ℝ) 0 D⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD), fromBlocks_one])

/-- Exact congruence identity showing `(canonicalW1; canonicalW2)ᵀ * canonicalPrimalMatrix * ...`
equals `backwardLMIKernel (canonicalQBar ...) 0 P K` (`main.tex:898-916`). -/
theorem canonicalPrimal_congruence_eq_backwardLMIKernel
    [Fintype X] [Fintype U] [Fintype W] [Fintype I0] [Fintype I1] [Fintype I2]
    [DecidableEq X] [DecidableEq W]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (S₂ : Matrix I2 I2 ℝ)
    (S₁ : Matrix I1 I1 ℝ) (S₀ : Matrix I0 I0 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    (fromRows (canonicalW1 Pi₂ K) (canonicalW2 Pi₀ Pi₁ K))ᵀ * canonicalPrimalMatrix P S₂ S₁ S₀ *
        fromRows (canonicalW1 Pi₂ K) (canonicalW2 Pi₀ Pi₁ K) =
      backwardLMIKernel (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂) 0 P K := by
  let F_P : Matrix (Unit ⊕ X) ((Unit ⊕ X) ⊕ W) ℝ := fromCols 1 0
  let F₂ : Matrix I2 ((Unit ⊕ X) ⊕ W) ℝ := Pi₂ * backwardProj K
  let F₁ : Matrix I1 ((Unit ⊕ X) ⊕ W) ℝ := Pi₁ * backwardProj K
  let F₀ : Matrix I0 ((Unit ⊕ X) ⊕ W) ℝ := Pi₀ * backwardProj K
  have hW1 : canonicalW1 Pi₂ K = fromRows F_P F₂ := by
    rw [canonicalW1_def, ← fromRows_fromCols_eq_fromBlocks]
    congr 1
    rw [canonicalW11_def, canonicalW12_def, ← mul_fromCols, fromCols_canonicalProjK_canonicalProjW]
  have hW2 : canonicalW2 Pi₀ Pi₁ K = fromRows F₁ F₀ := by
    rw [canonicalW2_def, ← fromRows_fromCols_eq_fromBlocks]
    congr 1
    · rw [canonicalW21_def, canonicalW22_def, ← mul_fromCols,
        fromCols_canonicalProjK_canonicalProjW]
    · rw [canonicalW31_def, canonicalW32_def, ← mul_fromCols,
        fromCols_canonicalProjK_canonicalProjW]
  rw [hW1, hW2, canonicalPrimalMatrix_def, transpose_fromRows, transpose_fromRows,
    transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  have hP_part : F_Pᵀ * (-P) * F_P = (backwardProj (W := W) K)ᵀ * (-padValueMatrix P) *
      backwardProj K := by
    ext (i | i) (j | j) <;>
      simp [F_P, Matrix.mul_apply, Fintype.sum_sum_type, padValueMatrix_def,
        backwardProj_inl_inl, backwardProj_inl_inr, backwardProj_inr_inl_inl,
        backwardProj_inr_inr_inl, Matrix.one_apply]
  have hF2 : F₂ᵀ * (-S₂) * F₂ =
      (backwardProj K)ᵀ * (-(Pi₂ᵀ * S₂ * Pi₂)) * backwardProj K := by
    simp only [F₂, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hF1 : F₁ᵀ * S₁ * F₁ = (backwardProj K)ᵀ * (Pi₁ᵀ * S₁ * Pi₁) * backwardProj K := by
    simp only [F₁, transpose_mul, Matrix.mul_assoc]
  have hF0 : F₀ᵀ * S₀ * F₀ = (backwardProj K)ᵀ * (Pi₀ᵀ * S₀ * Pi₀) * backwardProj K := by
    simp only [F₀, transpose_mul, Matrix.mul_assoc]
  rw [hP_part, hF2, hF1, hF0, backwardLMIKernel_def, canonicalQBar_def, add_zero]
  simp only [← Matrix.mul_add, ← Matrix.add_mul, sub_eq_add_neg]
  congr 2; abel_nf

end PrimalCanonical

section DualAndSchurCanonical

/-- Dual block-diagonal matrix `diag(-Ptilde, -S₂tilde, S₁tilde, S₀tilde)` (`main.tex:1075-1080`).
-/
def canonicalDualDiag (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (S₁tilde : Matrix I1 I1 ℝ) (S₀tilde : Matrix I0 I0 ℝ) :
    Matrix (((Unit ⊕ X) ⊕ I2) ⊕ (I1 ⊕ I0)) (((Unit ⊕ X) ⊕ I2) ⊕ (I1 ⊕ I0)) ℝ :=
  fromBlocks (fromBlocks (-Ptilde) 0 0 (-S₂tilde)) 0 0 (fromBlocks S₁tilde 0 0 S₀tilde)

/-- Definitional expansion of `canonicalDualDiag`. -/
theorem canonicalDualDiag_def (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (S₁tilde : Matrix I1 I1 ℝ) (S₀tilde : Matrix I0 I0 ℝ) :
    canonicalDualDiag Ptilde S₂tilde S₁tilde S₀tilde =
      fromBlocks (fromBlocks (-Ptilde) 0 0 (-S₂tilde)) 0 0 (fromBlocks S₁tilde 0 0 S₀tilde) := rfl

/-- Inverse of `canonicalPrimalMatrix P S₂ S₁ S₀` equals `canonicalDualDiag P⁻¹ S₂⁻¹ S₁⁻¹ S₀⁻¹`.
-/
theorem canonicalPrimalMatrix_inv [Fintype X] [Fintype I0] [Fintype I1] [Fintype I2]
    [DecidableEq X] [DecidableEq I0] [DecidableEq I1] [DecidableEq I2]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {S₂ : Matrix I2 I2 ℝ}
    {S₁ : Matrix I1 I1 ℝ} {S₀ : Matrix I0 I0 ℝ}
    (hP : IsUnit P) (hS₂ : IsUnit S₂) (hS₁ : IsUnit S₁) (hS₀ : IsUnit S₀) :
    (canonicalPrimalMatrix P S₂ S₁ S₀)⁻¹ = canonicalDualDiag P⁻¹ S₂⁻¹ S₁⁻¹ S₀⁻¹ := by
  rw [canonicalPrimalMatrix_def, canonicalDualDiag_def,
    inv_fromBlocks_diag_canonical (isUnit_fromBlocks_zero₁₂.mpr ⟨hP.neg, hS₂.neg⟩)
      (isUnit_fromBlocks_zero₁₂.mpr ⟨hS₁, hS₀⟩),
    inv_fromBlocks_diag_canonical hP.neg hS₂.neg, inv_fromBlocks_diag_canonical hS₁ hS₀,
    inv_neg_canonical hP, inv_neg_canonical hS₂]

section CanonicalDualAndSchurDefs

variable [Fintype X] [Fintype U] [Fintype W] [Fintype I2] [DecidableEq X] [DecidableEq W]

/-- Repaired dual projection matrix placing `Wtilde₂₁(K)ᵀ` in `(1, 2)` and `Wtilde₁₂ᵀ` in
`(2, 1)` (`main.tex:1081-1086` repaired). -/
def canonicalDualProj [DecidableEq I0] [DecidableEq I1]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (((Unit ⊕ X) ⊕ I2) ⊕ (I1 ⊕ I0)) (I1 ⊕ I0) ℝ :=
  fromRows
    (fromBlocks
      (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K)ᵀ (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K)ᵀ
      (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ)
    (-1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ)

/-- Definitional expansion of `canonicalDualProj`. -/
theorem canonicalDualProj_def [DecidableEq I0] [DecidableEq I1]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalDualProj Pi₀ Pi₁ Pi₂ W₁₂_pinv K =
      fromRows
        (fromBlocks
          (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K)ᵀ (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K)ᵀ
          (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ)
        (-1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ) := rfl

/-- `canonicalDualProj` equals `fromRows (W₂(K) * W₁†)ᵀ (-1)`. -/
theorem canonicalDualProj_eq_fromRows_transpose_mul [DecidableEq I0] [DecidableEq I1]
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalDualProj Pi₀ Pi₁ Pi₂ W₁₂_pinv K =
      fromRows (canonicalW2 Pi₀ Pi₁ K * canonicalW1LeftInv W₁₂_pinv (canonicalW11 Pi₂ K))ᵀ
        (-1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ) := by
  rw [canonicalDualProj_def, canonicalW2_mul_canonicalW1LeftInv, fromBlocks_transpose]

/-- Repaired dual matrix inequality kernel (`main.tex:1072-1087`). -/
def canonicalDualMatrix [Fintype I0] [Fintype I1] [DecidableEq I0] [DecidableEq I1]
    (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) (S₁tilde : Matrix I1 I1 ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ :=
  (canonicalDualProj Pi₀ Pi₁ Pi₂ W₁₂_pinv K)ᵀ *
    canonicalDualDiag Ptilde S₂tilde S₁tilde S₀tilde *
    canonicalDualProj Pi₀ Pi₁ Pi₂ W₁₂_pinv K

/-- Definitional expansion of `canonicalDualMatrix`. -/
theorem canonicalDualMatrix_def [Fintype I0] [Fintype I1] [DecidableEq I0] [DecidableEq I1]
    (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) (S₁tilde : Matrix I1 I1 ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    canonicalDualMatrix Ptilde K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv =
      (canonicalDualProj Pi₀ Pi₁ Pi₂ W₁₂_pinv K)ᵀ *
        canonicalDualDiag Ptilde S₂tilde S₁tilde S₀tilde *
        canonicalDualProj Pi₀ Pi₁ Pi₂ W₁₂_pinv K := rfl

/-- Repaired dual Schur-complement LMI (`main.tex:1091-1095`), placing `Wtilde₂₁(K)` and
`Wtilde₂₁(K)ᵀ` in blocks `(2, 3)` and `(3, 2)`. -/
def canonicalDualSchurLMI
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) (S₁tilde : Matrix I1 I1 ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    Matrix ((I1 ⊕ I0) ⊕ (Unit ⊕ X)) ((I1 ⊕ I0) ⊕ (Unit ⊕ X)) ℝ :=
  let Wtilde₁₂ := canonicalWtilde12 Pi₁ W₁₂_pinv
  let Wtilde₂₂ := canonicalWtilde22 Pi₀ W₁₂_pinv
  let Wtilde₁₁ := canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K
  let Wtilde₂₁ := canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K
  fromBlocks
    (fromBlocks (S₁tilde - Wtilde₁₂ * S₂tilde * Wtilde₁₂ᵀ) (-Wtilde₁₂ * S₂tilde * Wtilde₂₂ᵀ)
      (-Wtilde₂₂ * S₂tilde * Wtilde₁₂ᵀ) (S₀tilde - Wtilde₂₂ * S₂tilde * Wtilde₂₂ᵀ))
    (fromRows Wtilde₁₁ Wtilde₂₁) (fromRows Wtilde₁₁ Wtilde₂₁)ᵀ P

/-- Definitional expansion of `canonicalDualSchurLMI`. -/
theorem canonicalDualSchurLMI_def
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) (S₁tilde : Matrix I1 I1 ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    canonicalDualSchurLMI P K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv =
      fromBlocks
        (fromBlocks
          (S₁tilde - canonicalWtilde12 Pi₁ W₁₂_pinv * S₂tilde * (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ)
          (-canonicalWtilde12 Pi₁ W₁₂_pinv * S₂tilde * (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ)
          (-canonicalWtilde22 Pi₀ W₁₂_pinv * S₂tilde * (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ)
          (S₀tilde - canonicalWtilde22 Pi₀ W₁₂_pinv * S₂tilde * (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ))
        (fromRows (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K) (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K))
        (fromRows (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K)
          (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K))ᵀ P := rfl

/-- Exact affine linearity of `canonicalDualSchurLMI` in `(P, K, S₀tilde, S₁tilde, S₂tilde)`. -/
theorem canonicalDualSchurLMI_one_sub_smul_add_smul
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ)
    (P₁ P₂ : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ)
    (S₀₁ S₀₂ : Matrix I0 I0 ℝ) (S₁₁ S₁₂ : Matrix I1 I1 ℝ) (S₂₁ S₂₂ : Matrix I2 I2 ℝ)
    (t : ℝ) :
    canonicalDualSchurLMI ((1 - t) • P₁ + t • P₂) ((1 - t) • K₁ + t • K₂)
        ((1 - t) • S₀₁ + t • S₀₂) ((1 - t) • S₁₁ + t • S₁₂) ((1 - t) • S₂₁ + t • S₂₂)
        Pi₀ Pi₁ Pi₂ W₁₂_pinv =
      (1 - t) • canonicalDualSchurLMI P₁ K₁ S₀₁ S₁₁ S₂₁ Pi₀ Pi₁ Pi₂ W₁₂_pinv +
        t • canonicalDualSchurLMI P₂ K₂ S₀₂ S₁₂ S₂₂ Pi₀ Pi₁ Pi₂ W₁₂_pinv := by
  simp only [canonicalDualSchurLMI_def, canonicalWtilde11_one_sub_smul_add_smul,
    canonicalWtilde21_one_sub_smul_add_smul]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] <;> ring

/-- Positive definiteness of `canonicalDualSchurLMI` implies `P.PosDef`. -/
theorem canonicalDualSchurLMI_posDef_to_posDef
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {S₀tilde : Matrix I0 I0 ℝ} {S₁tilde : Matrix I1 I1 ℝ} {S₂tilde : Matrix I2 I2 ℝ}
    {Pi₀ : Matrix I0 (QIdx X U W) ℝ} {Pi₁ : Matrix I1 (QIdx X U W) ℝ}
    {Pi₂ : Matrix I2 (QIdx X U W) ℝ} {W₁₂_pinv : Matrix W I2 ℝ}
    (h : (canonicalDualSchurLMI P K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef) :
    P.PosDef := by
  simpa [canonicalDualSchurLMI_def] using Matrix.posDef_toBlocks₂₂ h

private lemma canonicalDualMatrix_eq_schur [Fintype I0] [Fintype I1]
    [DecidableEq I0] [DecidableEq I1]
    (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) (S₁tilde : Matrix I1 I1 ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    canonicalDualMatrix Ptilde K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv =
      fromBlocks
        (S₁tilde - canonicalWtilde12 Pi₁ W₁₂_pinv * S₂tilde * (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ)
        (-canonicalWtilde12 Pi₁ W₁₂_pinv * S₂tilde * (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ)
        (-canonicalWtilde22 Pi₀ W₁₂_pinv * S₂tilde * (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ)
        (S₀tilde - canonicalWtilde22 Pi₀ W₁₂_pinv * S₂tilde * (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ) -
      fromRows (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K) (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K) *
        Ptilde *
        (fromRows (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K)
          (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K))ᵀ := by
  let A := canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K; let B := canonicalWtilde12 Pi₁ W₁₂_pinv
  let C := canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K; let D := canonicalWtilde22 Pi₀ W₁₂_pinv
  have h1 : (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ)ᵀ * fromBlocks (-Ptilde) 0 0 (-S₂tilde) *
      fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ =
      fromBlocks (-A * Ptilde * Aᵀ - B * S₂tilde * Bᵀ) (-A * Ptilde * Cᵀ - B * S₂tilde * Dᵀ)
        (-C * Ptilde * Aᵀ - D * S₂tilde * Bᵀ) (-C * Ptilde * Cᵀ - D * S₂tilde * Dᵀ) := by
    rw [fromBlocks_transpose]
    simp only [transpose_transpose, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  have h2 : (-1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ)ᵀ * fromBlocks S₁tilde 0 0 S₀tilde * (-1) =
      fromBlocks S₁tilde 0 0 S₀tilde := by
    simp only [transpose_neg, transpose_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.one_mul, Matrix.mul_one]
  have h3 : fromRows A C * Ptilde * (fromRows A C)ᵀ =
      fromBlocks (A * Ptilde * Aᵀ) (A * Ptilde * Cᵀ) (C * Ptilde * Aᵀ) (C * Ptilde * Cᵀ) := by
    rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
  rw [canonicalDualMatrix_def, canonicalDualProj_def, canonicalDualDiag_def, transpose_fromRows,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  change (fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ)ᵀ * fromBlocks (-Ptilde) 0 0 (-S₂tilde) *
      fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ + (-1)ᵀ * fromBlocks S₁tilde 0 0 S₀tilde * (-1) = _
  rw [h1, h2, h3]; ext (i | i) (j | j) <;> simp [A, B, C, D] <;> ring

/-- Exact equivalence between `canonicalDualSchurLMI` and `canonicalDualMatrix` with `P⁻¹`
whenever `P.PosDef` (`main.tex:1088-1096`). -/
theorem canonicalDualSchurLMI_iff_canonicalDual [Fintype I0] [Fintype I1]
    [DecidableEq I0] [DecidableEq I1]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} (hP : P.PosDef) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) (S₁tilde : Matrix I1 I1 ℝ) (S₂tilde : Matrix I2 I2 ℝ)
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    (canonicalDualSchurLMI P K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef ↔
      (canonicalDualMatrix P⁻¹ K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef := by
  rw [canonicalDualSchurLMI_def, Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ hP,
    canonicalDualMatrix_eq_schur]

/-- Soundness of the canonical dual Schur-complement LMI (`main.tex:1026-1097`): feasibility of
`canonicalDualSchurLMI P K S₀⁻¹ S₁⁻¹ S₂⁻¹ ...` implies `IsBackwardLMIFeasible (canonicalQBar ...) 0
P K` as well as `S₁.PosDef` and `S₀.PosDef`. -/
theorem isBackwardLMIFeasible_of_canonicalDualSchurLMI [Fintype I0] [Fintype I1]
    [DecidableEq I0] [DecidableEq I1] [DecidableEq I2]
    {Pi₀ : Matrix I0 (QIdx X U W) ℝ} {Pi₁ : Matrix I1 (QIdx X U W) ℝ}
    {Pi₂ : Matrix I2 (QIdx X U W) ℝ} {W₁₂_pinv : Matrix W I2 ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {S₀ : Matrix I0 I0 ℝ} {S₁ : Matrix I1 I1 ℝ} {S₂ : Matrix I2 I2 ℝ}
    (hS₀ : S₀.IsSymm) (hS₀u : IsUnit S₀) (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hP : P.PosDef)
    (hpinv : W₁₂_pinv * canonicalW12 Pi₂ = 1)
    (hSchur : (canonicalDualSchurLMI P K S₀⁻¹ S₁⁻¹ S₂⁻¹ Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef) :
    IsBackwardLMIFeasible (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂) 0 P K ∧
      S₁.PosDef ∧ S₀.PosDef := by
  have hDual1 : ((fromRows (canonicalW2 Pi₀ Pi₁ K * canonicalW1LeftInv W₁₂_pinv
        (canonicalW11 Pi₂ K))ᵀ (-1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ))ᵀ *
      (canonicalPrimalMatrix P S₂ S₁ S₀)⁻¹ *
      fromRows (canonicalW2 Pi₀ Pi₁ K * canonicalW1LeftInv W₁₂_pinv (canonicalW11 Pi₂ K))ᵀ
        (-1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ)).PosDef := by
    rw [canonicalPrimalMatrix_inv hP.isUnit hS₂.isUnit hS₁.isUnit hS₀u,
      ← canonicalDualProj_eq_fromRows_transpose_mul, ← canonicalDualMatrix_def]
    exact (canonicalDualSchurLMI_iff_canonicalDual hP K S₀⁻¹ S₁⁻¹ S₂⁻¹ Pi₀ Pi₁ Pi₂ W₁₂_pinv).mp
      hSchur
  have hDual2 : (-((fromRows (1 : Matrix ((Unit ⊕ X) ⊕ I2) ((Unit ⊕ X) ⊕ I2) ℝ)
        (0 : Matrix (I1 ⊕ I0) ((Unit ⊕ X) ⊕ I2) ℝ))ᵀ * (canonicalPrimalMatrix P S₂ S₁ S₀)⁻¹ *
      fromRows (1 : Matrix ((Unit ⊕ X) ⊕ I2) ((Unit ⊕ X) ⊕ I2) ℝ)
        (0 : Matrix (I1 ⊕ I0) ((Unit ⊕ X) ⊕ I2) ℝ))).PosDef := by
    rw [Matrix.transpose_fromRows_one_zero_mul_mul,
      canonicalPrimalMatrix_inv hP.isUnit hS₂.isUnit hS₁.isUnit hS₀u, canonicalDualDiag_def,
      toBlocks_fromBlocks₁₁]
    simp only [fromBlocks_neg, neg_neg, neg_zero]
    exact Matrix.posDef_fromBlocks_diag_iff.mpr ⟨hP.inv, hS₂.inv⟩
  have hPrimal := modifiedDualizationLemma
    (canonicalPrimalMatrix_isSymm (isHermitian_iff_isSymm.mp hP.isHermitian)
      (isHermitian_iff_isSymm.mp hS₂.isHermitian) (isHermitian_iff_isSymm.mp hS₁.isHermitian) hS₀)
    (canonicalW1 Pi₂ K) (canonicalW2 Pi₀ Pi₁ K)
    (canonicalW1LeftInv W₁₂_pinv (canonicalW11 Pi₂ K))
    (canonicalW1LeftInv_mul_canonicalW1 Pi₂ W₁₂_pinv K hpinv) hDual1 hDual2
  refine ⟨?_, ?_⟩
  · rw [isBackwardLMIFeasible_def, ← canonicalPrimal_congruence_eq_backwardLMIKernel]
    exact hPrimal.1
  · have h22 : ((fromRows (0 : Matrix ((Unit ⊕ X) ⊕ I2) (I1 ⊕ I0) ℝ)
        (1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ))ᵀ * canonicalPrimalMatrix P S₂ S₁ S₀ *
        fromRows (0 : Matrix ((Unit ⊕ X) ⊕ I2) (I1 ⊕ I0) ℝ)
          (1 : Matrix (I1 ⊕ I0) (I1 ⊕ I0) ℝ)) = fromBlocks S₁ 0 0 S₀ := by
      rw [Matrix.transpose_fromRows_zero_one_mul_mul, canonicalPrimalMatrix_def,
        toBlocks_fromBlocks₂₂]
    have hblk := hPrimal.2
    rw [h22, Matrix.posDef_fromBlocks_diag_iff] at hblk; exact hblk

private lemma posDef_one_sub_smul_add_smul {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • A + t • B).PosDef := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'; · simpa using hA
  rcases eq_or_lt_of_le ht1 with rfl | ht1'; · simpa using hB
  exact (hA.smul (sub_pos.mpr ht1')).add (hB.smul ht0')

/-- Joint convexity of the canonical dual Schur-complement LMI feasible set in
`(P, K, S₀tilde, S₁tilde, S₂tilde)`. -/
theorem convex_canonicalDualSchurLMI_feasible
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ) :
    Convex ℝ {x : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ ×
        Matrix I0 I0 ℝ × Matrix I1 I1 ℝ × Matrix I2 I2 ℝ |
      (canonicalDualSchurLMI x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef} := by
  rintro ⟨P₁, K₁, S₀₁, S₁₁, S₂₁⟩ h₁ ⟨P₂, K₂, S₀₂, S₁₂, S₂₂⟩ h₂ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  change (canonicalDualSchurLMI ((1 - b) • P₁ + b • P₂) ((1 - b) • K₁ + b • K₂)
    ((1 - b) • S₀₁ + b • S₀₂) ((1 - b) • S₁₁ + b • S₁₂) ((1 - b) • S₂₁ + b • S₂₂)
    Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef
  rw [canonicalDualSchurLMI_one_sub_smul_add_smul]
  exact posDef_one_sub_smul_add_smul h₁ h₂ hb (by linarith)

/-- Fixed-`S₀tilde` convexity corollary of `convex_canonicalDualSchurLMI_feasible` for constant
`S₀` (`main.tex:851, 1091-1097`). -/
theorem convex_canonicalDualSchurLMI_feasible_fixedS₀
    (Pi₀ : Matrix I0 (QIdx X U W) ℝ) (Pi₁ : Matrix I1 (QIdx X U W) ℝ)
    (Pi₂ : Matrix I2 (QIdx X U W) ℝ) (W₁₂_pinv : Matrix W I2 ℝ)
    (S₀tilde : Matrix I0 I0 ℝ) :
    Convex ℝ {x : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ ×
        Matrix I1 I1 ℝ × Matrix I2 I2 ℝ |
      (canonicalDualSchurLMI x.1 x.2.1 S₀tilde x.2.2.1 x.2.2.2
        Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef} := by
  rintro ⟨P₁, K₁, S₁₁, S₂₁⟩ h₁ ⟨P₂, K₂, S₁₂, S₂₂⟩ h₂ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hsum : (1 - b) • S₀tilde + b • S₀tilde = S₀tilde := by
    rw [← add_smul, sub_add_cancel, one_smul]
  change (canonicalDualSchurLMI ((1 - b) • P₁ + b • P₂) ((1 - b) • K₁ + b • K₂)
    S₀tilde ((1 - b) • S₁₁ + b • S₁₂) ((1 - b) • S₂₁ + b • S₂₂)
    Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef
  rw [← hsum, canonicalDualSchurLMI_one_sub_smul_add_smul]
  exact posDef_one_sub_smul_add_smul h₁ h₂ hb (by linarith)

end CanonicalDualAndSchurDefs

end DualAndSchurCanonical

end CanonicalDualSection

/-! ## Part 4: Nontrivial `Fin 1` Witness and Section 4.3 Discrepancy Counterexamples -/

section WitnessesAndErrata

private def cVec4 (a b c d : ℝ) : QIdx (Fin 1) (Fin 1) (Fin 1) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (Sum.elim (fun _ ↦ c) (fun _ ↦ d))

private def rowMat4 (a b c d : ℝ) : Matrix (Fin 1) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ :=
  Matrix.of fun _ q ↦ cVec4 a b c d q

private lemma inv_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private def fin1P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := (10 : ℝ) • 1

private def fin1K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ :=
  affineGainMatrix (fun _ ↦ 1) (Matrix.of ![![1]])

private lemma fin1P_posDef : fin1P.PosDef := PosDef.one.smul (by norm_num)

private lemma fin1P_inv : fin1P⁻¹ = (10 : ℝ)⁻¹ • 1 := inv_smul_one_eq (by norm_num)

private lemma fin1K_ne_zero : fin1K ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrFun h 0) (Sum.inl ()); simp [fin1K] at h0

private lemma fin1_quad_posDef {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hSymm : M.IsSymm)
    (hq : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ⬝ᵥ
        M *ᵥ Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
  let a := x (Sum.inl 0); let b := x (Sum.inr 0)
  have hxab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by rcases i with i | i <;> fin_cases i <;> [exact h0.1; exact h0.2])
  have hxsplit : x = Sum.elim (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
    ext (i | i) <;> simp [a, b, Fin.eq_zero]
  simpa only [star_trivial, hxsplit] using hq a b hxab

/-- Nontrivial `Fin 1` witness for Section 4.3 (`canonicalDualSchurLMI`) with `P, S₀, S₁, S₂ ≻ 0`,
`K ≠ 0`, `canonicalW12 Pi₂ ≠ 0`, `canonicalW11 Pi₂ K ≠ 0`, `W₁₂_pinv * canonicalW12 Pi₂ = 1`,
satisfying both `canonicalDualSchurLMI` and `IsBackwardLMIFeasible`. -/
theorem exists_canonicalDualSchurLMI_witness_fin_one :
    ∃ (Pi₀ Pi₁ Pi₂ : Matrix (Fin 1) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (W₁₂_pinv : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
      (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ) (S₀ S₁ S₂ : Matrix (Fin 1) (Fin 1) ℝ),
      P.PosDef ∧ S₀.PosDef ∧ S₁.PosDef ∧ S₂.PosDef ∧ K ≠ 0 ∧
      canonicalW12 Pi₂ ≠ 0 ∧ canonicalW11 Pi₂ K ≠ 0 ∧ W₁₂_pinv * canonicalW12 Pi₂ = 1 ∧
      (canonicalDualSchurLMI P K S₀⁻¹ S₁⁻¹ S₂⁻¹ Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef ∧
      IsBackwardLMIFeasible (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂) 0 P K := by
  let Pi₀ := rowMat4 0 1 0 1; let Pi₁ := rowMat4 0 0 1 1; let Pi₂ := rowMat4 1 0 0 1
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
  have hS₂ : S₂.PosDef := PosDef.one.smul (by norm_num)
  have hW12 : canonicalW12 Pi₂ = 1 := by
    ext i j; simp [canonicalW12_def, canonicalProjW_def, Pi₂, rowMat4, cVec4, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have hW11ne : canonicalW11 Pi₂ fin1K ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inl ())
    simp [canonicalW11_def, canonicalProjK_def, Pi₂, rowMat4, cVec4, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero] at h0
  have hpinv : (1 : Matrix (Fin 1) (Fin 1) ℝ) * canonicalW12 Pi₂ = 1 := by
    rw [hW12, Matrix.mul_one]
  have ht12 : canonicalWtilde12 Pi₁ (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; simp [canonicalWtilde12_def, canonicalW22_def, canonicalProjW_def, Pi₁, rowMat4, cVec4,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have ht22 : canonicalWtilde22 Pi₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; simp [canonicalWtilde22_def, canonicalW32_def, canonicalProjW_def, Pi₀, rowMat4, cVec4,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have ht11 : canonicalWtilde11 Pi₁ Pi₂ 1 fin1K =
      fromCols (0 : Matrix (Fin 1) Unit ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i (j | j) <;> simp [canonicalWtilde11_def, canonicalW21_def, canonicalW22_def,
      canonicalW11_def, canonicalProjK_def, canonicalProjW_def, Pi₁, Pi₂, rowMat4, cVec4, fin1K,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have ht21 : canonicalWtilde21 Pi₀ Pi₂ 1 fin1K =
      fromCols (Matrix.of fun (_ : Fin 1) (_ : Unit) ↦ (-1 : ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i (j | j) <;> simp [canonicalWtilde21_def, canonicalW31_def, canonicalW32_def,
      canonicalW11_def, canonicalProjK_def, canonicalProjW_def, Pi₀, Pi₂, rowMat4, cVec4, fin1K,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]
  have hS₂inv : S₂⁻¹ = (4 : ℝ)⁻¹ • 1 := inv_smul_one_eq (by norm_num)
  have hSchur : (canonicalDualSchurLMI fin1P fin1K (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ 1⁻¹ S₂⁻¹
      Pi₀ Pi₁ Pi₂ 1).PosDef := by
    rw [canonicalDualSchurLMI_def, Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ fin1P_posDef,
      fin1P_inv, hS₂inv, inv_one, ht11, ht12, ht21, ht22]
    refine fin1_quad_posDef ?_ fun a b hab ↦ ?_
    · rw [Matrix.IsSymm]; ext (i | i) (j | j) <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]
    · calc (0 : ℝ) < (7 * (a - b) ^ 2 + 6 * a ^ 2 + 4 * b ^ 2) / 20 := by
              rcases hab with ha | hb <;> positivity
        _ = _ := by
              simp [dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]; ring
  have hBack := (isBackwardLMIFeasible_of_canonicalDualSchurLMI
    (isHermitian_iff_isSymm.mp PosDef.one.isHermitian) isUnit_one PosDef.one hS₂ fin1P_posDef
    hpinv hSchur).1
  exact ⟨Pi₀, Pi₁, Pi₂, 1, fin1P, fin1K, 1, 1, S₂, fin1P_posDef, PosDef.one, PosDef.one, hS₂,
    fin1K_ne_zero, by rw [hW12]; exact one_ne_zero, hW11ne, hpinv, hSchur, hBack⟩

/-- Paper-literal state projection with swapped `δu` and `δw` rows (`main.tex:930-935`). -/
def canonicalProjKErratum {X U : Type*} [DecidableEq X] (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (QIdx X U U) (Unit ⊕ X) ℝ :=
  fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (fromRows (0 : Matrix U (Unit ⊕ X) ℝ) K)

/-- Definitional expansion of `canonicalProjKErratum`. -/
theorem canonicalProjKErratum_def {X U : Type*} [DecidableEq X] (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalProjKErratum K = fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
      (fromRows (0 : Matrix U (Unit ⊕ X) ℝ) K) := rfl

/-- Paper-literal disturbance projection with swapped `δu` and `δw` rows (`main.tex:947-952`). -/
def canonicalProjWErratum {X U : Type*} [DecidableEq U] : Matrix (QIdx X U U) U ℝ :=
  fromRows (0 : Matrix (Unit ⊕ X) U ℝ) (fromRows (1 : Matrix U U ℝ) (0 : Matrix U U ℝ))

/-- Definitional expansion of `canonicalProjWErratum`. -/
theorem canonicalProjWErratum_def {X U : Type*} [DecidableEq U] :
    (canonicalProjWErratum : Matrix (QIdx X U U) U ℝ) = fromRows (0 : Matrix (Unit ⊕ X) U ℝ)
      (fromRows (1 : Matrix U U ℝ) (0 : Matrix U U ℝ)) := rfl

/-- Row-swapped top primal factor `W₁` built from `canonicalProjKErratum` and
`canonicalProjWErratum`. -/
def canonicalW1Erratum {X U I2 : Type*} [Fintype X] [Fintype U] [DecidableEq X] [DecidableEq U]
    (Pi₂ : Matrix I2 (QIdx X U U) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix ((Unit ⊕ X) ⊕ I2) ((Unit ⊕ X) ⊕ U) ℝ :=
  fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0
    (Pi₂ * canonicalProjKErratum K) (Pi₂ * canonicalProjWErratum)

/-- Definitional expansion of `canonicalW1Erratum`. -/
theorem canonicalW1Erratum_def {X U I2 : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] (Pi₂ : Matrix I2 (QIdx X U U) ℝ)
    (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalW1Erratum Pi₂ K = fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0
      (Pi₂ * canonicalProjKErratum K) (Pi₂ * canonicalProjWErratum) := rfl

/-- Row-swapped bottom primal factor `W₂` built from `canonicalProjKErratum` and
`canonicalProjWErratum`. -/
def canonicalW2Erratum {X U I0 I1 : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] (Pi₀ : Matrix I0 (QIdx X U U) ℝ)
    (Pi₁ : Matrix I1 (QIdx X U U) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (I1 ⊕ I0) ((Unit ⊕ X) ⊕ U) ℝ :=
  fromBlocks (Pi₁ * canonicalProjKErratum K) (Pi₁ * canonicalProjWErratum)
    (Pi₀ * canonicalProjKErratum K) (Pi₀ * canonicalProjWErratum)

/-- Definitional expansion of `canonicalW2Erratum`. -/
theorem canonicalW2Erratum_def {X U I0 I1 : Type*} [Fintype X] [Fintype U]
    [DecidableEq X] [DecidableEq U] (Pi₀ : Matrix I0 (QIdx X U U) ℝ)
    (Pi₁ : Matrix I1 (QIdx X U U) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalW2Erratum Pi₀ Pi₁ K = fromBlocks (Pi₁ * canonicalProjKErratum K)
      (Pi₁ * canonicalProjWErratum) (Pi₀ * canonicalProjKErratum K) (Pi₀ * canonicalProjWErratum) :=
  rfl

/-- Counterexample (`main.tex:930-952`): under all standing assumptions (`P, S₀, S₁, S₂ ≻ 0`,
`K ≠ 0`, `W₁₂_pinv * canonicalW12 Pi₂ = 1`), both `IsBackwardLMIFeasible` and the repaired
`canonicalDualSchurLMI` hold strictly, whereas the row-swapped primal congruence of `main.tex`
fails negative definiteness. -/
theorem erratum_canonicalProj_swappedRows :
    ∃ (Pi₀ Pi₁ Pi₂ : Matrix (Fin 1) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (W₁₂_pinv : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
      (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ) (S₀ S₁ S₂ : Matrix (Fin 1) (Fin 1) ℝ),
      P.PosDef ∧ S₀.PosDef ∧ S₁.PosDef ∧ S₂.PosDef ∧ K ≠ 0 ∧
      W₁₂_pinv * canonicalW12 Pi₂ = 1 ∧
      IsBackwardLMIFeasible (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂) 0 P K ∧
      (canonicalDualSchurLMI P K S₀⁻¹ S₁⁻¹ S₂⁻¹ Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef ∧
      (∃ v : (Unit ⊕ Fin 1) ⊕ Fin 1 → ℝ,
        0 < v ⬝ᵥ ((fromRows (canonicalW1Erratum Pi₂ K) (canonicalW2Erratum Pi₀ Pi₁ K))ᵀ *
          canonicalPrimalMatrix P S₂ S₁ S₀ *
          fromRows (canonicalW1Erratum Pi₂ K) (canonicalW2Erratum Pi₀ Pi₁ K)) *ᵥ v) ∧
      ¬ (-((fromRows (canonicalW1Erratum Pi₂ K) (canonicalW2Erratum Pi₀ Pi₁ K))ᵀ *
          canonicalPrimalMatrix P S₂ S₁ S₀ *
          fromRows (canonicalW1Erratum Pi₂ K) (canonicalW2Erratum Pi₀ Pi₁ K))).PosDef := by
  let Pi₀ := rowMat4 0 0 1 0; let Pi₁ := rowMat4 0 0 1 0; let Pi₂ := rowMat4 0 0 0 1
  have hW12 : canonicalW12 Pi₂ = 1 := by
    ext i j; simp [canonicalW12_def, canonicalProjW_def, Pi₂, rowMat4, cVec4, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have hpinv : (1 : Matrix (Fin 1) (Fin 1) ℝ) * canonicalW12 Pi₂ = 1 := by
    rw [hW12, Matrix.mul_one]
  have ht12 : canonicalWtilde12 Pi₁ (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j; simp [canonicalWtilde12_def, canonicalW22_def, canonicalProjW_def, Pi₁, rowMat4, cVec4,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have ht22 : canonicalWtilde22 Pi₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j; simp [canonicalWtilde22_def, canonicalW32_def, canonicalProjW_def, Pi₀, rowMat4, cVec4,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have ht11 : canonicalWtilde11 Pi₁ Pi₂ 1 fin1K = fin1K := by
    ext i (j | j) <;> simp [canonicalWtilde11_def, canonicalW21_def, canonicalW22_def,
      canonicalW11_def, canonicalProjK_def, canonicalProjW_def, Pi₁, Pi₂, rowMat4, cVec4,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have ht21 : canonicalWtilde21 Pi₀ Pi₂ 1 fin1K = fin1K := by
    ext i (j | j) <;> simp [canonicalWtilde21_def, canonicalW31_def, canonicalW32_def,
      canonicalW11_def, canonicalProjK_def, canonicalProjW_def, Pi₀, Pi₂, rowMat4, cVec4,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.eq_zero]
  have hSchur : (canonicalDualSchurLMI fin1P fin1K (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ 1⁻¹ 1⁻¹
      Pi₀ Pi₁ Pi₂ 1).PosDef := by
    rw [canonicalDualSchurLMI_def, Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ fin1P_posDef,
      fin1P_inv, inv_one, ht11, ht12, ht21, ht22]
    refine fin1_quad_posDef ?_ fun a b hab ↦ ?_
    · rw [Matrix.IsSymm]; ext (i | i) (j | j) <;>
        simp [fin1K, Matrix.mul_apply, Fintype.sum_sum_type, Fin.eq_zero]
    · calc (0 : ℝ) < (3 * a ^ 2 + (a - b) ^ 2 + 3 * b ^ 2) / 5 := by
              rcases hab with ha | hb <;> positivity
        _ = _ := by
              simp [dotProduct, mulVec, fin1K, Matrix.mul_apply, Fintype.sum_sum_type,
                Matrix.one_apply, Fin.eq_zero]; ring
  have hBack := (isBackwardLMIFeasible_of_canonicalDualSchurLMI
    (isHermitian_iff_isSymm.mp PosDef.one.isHermitian) isUnit_one PosDef.one PosDef.one fin1P_posDef
    hpinv hSchur).1
  let v : (Unit ⊕ Fin 1) ⊕ Fin 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
  let M := fromRows (canonicalW1Erratum Pi₂ fin1K) (canonicalW2Erratum Pi₀ Pi₁ fin1K)
  have hW1v : canonicalW1Erratum Pi₂ fin1K *ᵥ v = 0 := by
    ext (i | i) <;>
      simp [canonicalW1Erratum_def, canonicalProjKErratum_def, canonicalProjWErratum_def, Pi₂,
        rowMat4, cVec4, v, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, Fin.eq_zero]
  have hW2v : canonicalW2Erratum Pi₀ Pi₁ fin1K *ᵥ v = Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) := by
    ext (i | i) <;>
      simp [canonicalW2Erratum_def, canonicalProjKErratum_def, canonicalProjWErratum_def, Pi₀,
        Pi₁, rowMat4, cVec4, v, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, Fin.eq_zero]
  have hPos : 0 < v ⬝ᵥ (Mᵀ * canonicalPrimalMatrix fin1P 1 1 1 * M) *ᵥ v := by
    have hMv : M *ᵥ v =
        Sum.elim (0 : (Unit ⊕ Fin 1) ⊕ Fin 1 → ℝ) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) := by
      rw [fromRows_mulVec, hW1v, hW2v]
    have hval : v ⬝ᵥ (Mᵀ * canonicalPrimalMatrix fin1P 1 1 1 * M) *ᵥ v = 2 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hMv]
      simp [canonicalPrimalMatrix_def, dotProduct, mulVec, Fintype.sum_sum_type,
        Matrix.one_apply, Fin.eq_zero]; norm_num
    linarith
  have hNotPosDef : ¬ Matrix.PosDef (-(Mᵀ * canonicalPrimalMatrix fin1P 1 1 1 * M)) := fun hneg ↦ by
    have hvne : v ≠ 0 := fun h ↦ by have hv0 := congrFun h (Sum.inr 0); simp [v] at hv0
    have hlt := hneg.dotProduct_mulVec_pos hvne
    simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos] at hlt; linarith
  exact ⟨Pi₀, Pi₁, Pi₂, 1, fin1P, fin1K, 1, 1, 1, fin1P_posDef, PosDef.one, PosDef.one, PosDef.one,
    fin1K_ne_zero, hpinv, hBack, hSchur, ⟨v, hPos⟩, hNotPosDef⟩

/-- Paper-literal dual projection omitting the block transposition (`main.tex:1082-1083`), well
typed when `I1 = I0` and `I2 = Unit ⊕ X`. -/
def canonicalDualProjErratum {X U W I0 : Type*} [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq W] [DecidableEq I0]
    (Pi₀ Pi₁ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix (Unit ⊕ X) (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (((Unit ⊕ X) ⊕ (Unit ⊕ X)) ⊕ (I0 ⊕ I0)) (I0 ⊕ I0) ℝ :=
  fromRows (fromBlocks (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K)ᵀ (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ
    (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K)ᵀ (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ)
    (-1 : Matrix (I0 ⊕ I0) (I0 ⊕ I0) ℝ)

/-- Definitional expansion of `canonicalDualProjErratum`. -/
theorem canonicalDualProjErratum_def {X U W I0 : Type*} [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq W] [DecidableEq I0]
    (Pi₀ Pi₁ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix (Unit ⊕ X) (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    canonicalDualProjErratum Pi₀ Pi₁ Pi₂ W₁₂_pinv K =
      fromRows (fromBlocks (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K)ᵀ
        (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ (canonicalWtilde21 Pi₀ Pi₂ W₁₂_pinv K)ᵀ
        (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ) (-1 : Matrix (I0 ⊕ I0) (I0 ⊕ I0) ℝ) := rfl

/-- Paper-literal dual matrix inequality kernel built from `canonicalDualProjErratum`. -/
def canonicalDualMatrixErratum {X U W I0 : Type*} [Fintype X] [Fintype U] [Fintype W]
    [Fintype I0] [DecidableEq X] [DecidableEq W] [DecidableEq I0]
    (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde S₁tilde : Matrix I0 I0 ℝ) (S₂tilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (Pi₀ Pi₁ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix (Unit ⊕ X) (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W (Unit ⊕ X) ℝ) : Matrix (I0 ⊕ I0) (I0 ⊕ I0) ℝ :=
  (canonicalDualProjErratum Pi₀ Pi₁ Pi₂ W₁₂_pinv K)ᵀ *
    canonicalDualDiag Ptilde S₂tilde S₁tilde S₀tilde *
    canonicalDualProjErratum Pi₀ Pi₁ Pi₂ W₁₂_pinv K

/-- Definitional expansion of `canonicalDualMatrixErratum`. -/
theorem canonicalDualMatrixErratum_def {X U W I0 : Type*} [Fintype X] [Fintype U] [Fintype W]
    [Fintype I0] [DecidableEq X] [DecidableEq W] [DecidableEq I0]
    (Ptilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde S₁tilde : Matrix I0 I0 ℝ) (S₂tilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (Pi₀ Pi₁ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix (Unit ⊕ X) (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W (Unit ⊕ X) ℝ) :
    canonicalDualMatrixErratum Ptilde K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv =
      (canonicalDualProjErratum Pi₀ Pi₁ Pi₂ W₁₂_pinv K)ᵀ *
        canonicalDualDiag Ptilde S₂tilde S₁tilde S₀tilde *
        canonicalDualProjErratum Pi₀ Pi₁ Pi₂ W₁₂_pinv K := rfl

/-- Paper-literal Schur-complement LMI placing `Wtilde₁₂` in `(2, 3)` and `Wtilde₁₂ᵀ` in `(3, 2)`
(`main.tex:1093-1094`), well typed when `I1 = I0` and `I2 = Unit ⊕ X`. -/
def canonicalDualSchurLMIErratum {X U W I0 : Type*} [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde S₁tilde : Matrix I0 I0 ℝ) (S₂tilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (Pi₀ Pi₁ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix (Unit ⊕ X) (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W (Unit ⊕ X) ℝ) :
    Matrix ((I0 ⊕ I0) ⊕ (Unit ⊕ X)) ((I0 ⊕ I0) ⊕ (Unit ⊕ X)) ℝ :=
  let Wtilde₁₂ := canonicalWtilde12 Pi₁ W₁₂_pinv
  let Wtilde₂₂ := canonicalWtilde22 Pi₀ W₁₂_pinv
  let Wtilde₁₁ := canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K
  fromBlocks
    (fromBlocks (S₁tilde - Wtilde₁₂ * S₂tilde * Wtilde₁₂ᵀ) (-Wtilde₁₂ * S₂tilde * Wtilde₂₂ᵀ)
      (-Wtilde₂₂ * S₂tilde * Wtilde₁₂ᵀ) (S₀tilde - Wtilde₂₂ * S₂tilde * Wtilde₂₂ᵀ))
    (fromRows Wtilde₁₁ Wtilde₁₂) (fromRows Wtilde₁₁ Wtilde₁₂)ᵀ P

/-- Definitional expansion of `canonicalDualSchurLMIErratum`. -/
theorem canonicalDualSchurLMIErratum_def {X U W I0 : Type*} [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (S₀tilde S₁tilde : Matrix I0 I0 ℝ) (S₂tilde : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (Pi₀ Pi₁ : Matrix I0 (QIdx X U W) ℝ) (Pi₂ : Matrix (Unit ⊕ X) (QIdx X U W) ℝ)
    (W₁₂_pinv : Matrix W (Unit ⊕ X) ℝ) :
    canonicalDualSchurLMIErratum P K S₀tilde S₁tilde S₂tilde Pi₀ Pi₁ Pi₂ W₁₂_pinv =
      fromBlocks
        (fromBlocks
          (S₁tilde - canonicalWtilde12 Pi₁ W₁₂_pinv * S₂tilde * (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ)
          (-canonicalWtilde12 Pi₁ W₁₂_pinv * S₂tilde * (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ)
          (-canonicalWtilde22 Pi₀ W₁₂_pinv * S₂tilde * (canonicalWtilde12 Pi₁ W₁₂_pinv)ᵀ)
          (S₀tilde - canonicalWtilde22 Pi₀ W₁₂_pinv * S₂tilde * (canonicalWtilde22 Pi₀ W₁₂_pinv)ᵀ))
        (fromRows (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K) (canonicalWtilde12 Pi₁ W₁₂_pinv))
        (fromRows (canonicalWtilde11 Pi₁ Pi₂ W₁₂_pinv K) (canonicalWtilde12 Pi₁ W₁₂_pinv))ᵀ P :=
  rfl

section SquareErrataWitness

private abbrev SqT := Unit ⊕ Fin 1

private def sqPi₀ : Matrix SqT (QIdx (Fin 1) (Fin 1) SqT) ℝ := fromCols 1 0

private def sqPi₁ : Matrix SqT (QIdx (Fin 1) (Fin 1) SqT) ℝ :=
  fromCols 0 (fromCols (0 : Matrix SqT (Fin 1) ℝ) ((4 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ)))

private def sqPi₂ : Matrix SqT (QIdx (Fin 1) (Fin 1) SqT) ℝ :=
  fromCols 0 (fromCols (0 : Matrix SqT (Fin 1) ℝ) (1 : Matrix SqT SqT ℝ))

private def sqK : Matrix (Fin 1) SqT ℝ := affineGainMatrix (fun _ ↦ 1) 0

private def sqP : Matrix SqT SqT ℝ :=
  diagonal (Sum.elim (fun _ ↦ (10 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)))

private lemma sqP_posDef : sqP.PosDef :=
  PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num

private lemma sqP_inv : sqP⁻¹ = diagonal (Sum.elim (fun _ ↦ (10 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ))) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [sqP, diagonal_mul_diagonal]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply, Fin.eq_zero]

private lemma sqS₂_posDef : ((10 : ℝ) • (1 : Matrix SqT SqT ℝ)).PosDef :=
  PosDef.one.smul (by norm_num)

private lemma sqS₂_inv : ((10 : ℝ) • (1 : Matrix SqT SqT ℝ))⁻¹ = (10 : ℝ)⁻¹ • 1 :=
  inv_smul_one_eq (by norm_num)

private lemma sqK_ne_zero : sqK ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrFun h 0) (Sum.inl ()); simp [sqK] at h0

private lemma sq_blocks :
    canonicalW12 sqPi₂ = 1 ∧ canonicalWtilde11 sqPi₁ sqPi₂ 1 sqK = 0 ∧
      canonicalWtilde12 sqPi₁ (1 : Matrix SqT SqT ℝ) = (4 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ) ∧
      canonicalWtilde21 sqPi₀ sqPi₂ 1 sqK = 1 ∧
      canonicalWtilde22 sqPi₀ (1 : Matrix SqT SqT ℝ) = 0 := by
  have hw11 : canonicalW11 sqPi₂ sqK = 0 := by
    rw [canonicalW11_def, sqPi₂, canonicalProjK_def, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  have hw12 : canonicalW12 sqPi₂ = 1 := by
    rw [canonicalW12_def, sqPi₂, canonicalProjW_def, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  have hw21 : canonicalW21 sqPi₁ sqK = 0 := by
    rw [canonicalW21_def, sqPi₁, canonicalProjK_def, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  have hw22 : canonicalW22 sqPi₁ = (4 : ℝ)⁻¹ • 1 := by
    rw [canonicalW22_def, sqPi₁, canonicalProjW_def, fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp
  have hw31 : canonicalW31 sqPi₀ sqK = 1 := by
    rw [canonicalW31_def, sqPi₀, canonicalProjK_def, fromCols_mul_fromRows]; simp
  have hw32 : canonicalW32 sqPi₀ = 0 := by
    rw [canonicalW32_def, sqPi₀, canonicalProjW_def, fromCols_mul_fromRows]; simp
  refine ⟨hw12, by simp [canonicalWtilde11_def, hw21, hw11], by simp [canonicalWtilde12_def, hw22],
    by simp [canonicalWtilde21_def, hw31, hw11], by simp [canonicalWtilde22_def, hw32]⟩

private lemma sq_pinv : (1 : Matrix SqT SqT ℝ) * canonicalW12 sqPi₂ = 1 := by
  rw [sq_blocks.1, Matrix.mul_one]

private lemma sq_not_isBackwardLMIFeasible :
    ¬ IsBackwardLMIFeasible (canonicalQBar sqPi₀ sqPi₁ sqPi₂ 1 1 ((10 : ℝ) • 1)) 0 sqP sqK := by
  intro hLMI
  let z : SqT → ℝ := Sum.elim (0 : Unit → ℝ) (fun _ ↦ 1)
  let v : SqT ⊕ SqT → ℝ := Sum.elim z 0
  have hvne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h (Sum.inl (Sum.inr 0)); simp [v, z] at h0
  have hpos := hLMI.neg_posDef.dotProduct_mulVec_pos hvne
  have hKz : sqK *ᵥ z = 0 := by
    ext i; simp [sqK, z, mulVec, dotProduct, Fintype.sum_sum_type]
  have hq : backwardProj sqK *ᵥ v = Sum.elim z 0 := by
    rw [backwardProj_mulVec_sumElim, hKz]; ext (i | (i | i)) <;> rfl
  have hPi₀ : sqPi₀ *ᵥ Sum.elim z 0 = z := by
    rw [sqPi₀, fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  have hPi₁ : sqPi₁ *ᵥ Sum.elim z 0 = 0 := by
    rw [sqPi₁, fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero]
  have hPi₂ : sqPi₂ *ᵥ Sum.elim z 0 = 0 := by
    rw [sqPi₂, fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero]
  have hquad : ∀ {I : Type} [Fintype I] (Pi : Matrix I (QIdx (Fin 1) (Fin 1) SqT) ℝ)
      (S : Matrix I I ℝ),
      Sum.elim z 0 ⬝ᵥ (Piᵀ * S * Pi) *ᵥ Sum.elim z 0 =
        (Pi *ᵥ Sum.elim z 0) ⬝ᵥ S *ᵥ (Pi *ᵥ Sum.elim z 0) := fun {I} _ Pi S ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hInl : Sum.elim z (0 : Fin 1 ⊕ SqT → ℝ) ∘ Sum.inl = z := rfl
  have hval : v ⬝ᵥ backwardLMIKernel (canonicalQBar sqPi₀ sqPi₁ sqPi₂ 1 1 ((10 : ℝ) • 1)) 0
      sqP sqK *ᵥ v = 1 / 2 := by
    rw [backwardLMIKernel_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hq, add_zero, sub_mulVec, dotProduct_sub, canonicalQBar_def,
      padValueMatrix_def, fromBlocks_mulVec, hInl, Matrix.zero_mulVec, add_zero,
      sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, sub_mulVec, add_mulVec,
      dotProduct_sub, dotProduct_add, hquad, hquad, hquad, hPi₀, hPi₁, hPi₂]
    simp [z, sqP, dotProduct, mulVec, Fintype.sum_sum_type, Fin.eq_zero]; norm_num
  simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos] at hpos; linarith

/-- Counterexample (`main.tex:1082-1083`): genuine square-dimension witness (`P, S₀, S₁, S₂ ≻ 0`,
`K ≠ 0`, `W₁₂_pinv * canonicalW12 Pi₂ = 1`) where the paper's off-diagonal-unswapped dual LMI
`canonicalDualMatrixErratum` holds strictly while `IsBackwardLMIFeasible` fails. -/
theorem erratum_canonicalDual_swappedOffDiag :
    ∃ (Pi₀ Pi₁ Pi₂ : Matrix (Unit ⊕ Fin 1) (QIdx (Fin 1) (Fin 1) (Unit ⊕ Fin 1)) ℝ)
      (W₁₂_pinv P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
      (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ)
      (S₀ S₁ S₂ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ),
      P.PosDef ∧ S₀.PosDef ∧ S₁.PosDef ∧ S₂.PosDef ∧ K ≠ 0 ∧
      W₁₂_pinv * canonicalW12 Pi₂ = 1 ∧
      (canonicalDualMatrixErratum P⁻¹ K S₀⁻¹ S₁⁻¹ S₂⁻¹ Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef ∧
      ¬ IsBackwardLMIFeasible (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂) 0 P K := by
  obtain ⟨_, ht11, ht12, ht21, ht22⟩ := sq_blocks
  have hErr : (canonicalDualMatrixErratum sqP⁻¹ sqK (1 : Matrix SqT SqT ℝ)⁻¹ 1⁻¹
      ((10 : ℝ) • 1)⁻¹ sqPi₀ sqPi₁ sqPi₂ 1).PosDef := by
    have hmat : canonicalDualMatrixErratum sqP⁻¹ sqK (1 : Matrix SqT SqT ℝ)⁻¹ 1⁻¹
        ((10 : ℝ) • 1)⁻¹ sqPi₀ sqPi₁ sqPi₂ 1 =
        fromBlocks ((9 / 10 : ℝ) • (1 : Matrix SqT SqT ℝ)) 0 0
          (diagonal (Sum.elim (fun _ ↦ (159 / 160 : ℝ)) (fun _ ↦ (7 / 8 : ℝ)))) := by
      rw [canonicalDualMatrixErratum_def, canonicalDualProjErratum_def, canonicalDualDiag_def,
        ht11, ht12, ht21, ht22, sqP_inv, sqS₂_inv, inv_one, transpose_fromRows,
        fromBlocks_transpose, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
      simp only [transpose_zero, transpose_smul, transpose_one, transpose_neg, Matrix.mul_zero,
        add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.one_mul,
        Matrix.mul_one]
      rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Fin.eq_zero] <;> norm_num
    rw [hmat, Matrix.posDef_fromBlocks_diag_iff]
    exact ⟨PosDef.one.smul (by norm_num),
      PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num⟩
  exact ⟨sqPi₀, sqPi₁, sqPi₂, 1, sqP, sqK, 1, 1, (10 : ℝ) • 1, sqP_posDef, PosDef.one,
    PosDef.one, sqS₂_posDef, sqK_ne_zero, sq_pinv, hErr, sq_not_isBackwardLMIFeasible⟩

/-- Counterexample (`main.tex:1093-1094`): genuine square-dimension witness (`P, S₀, S₁, S₂ ≻ 0`,
`K ≠ 0`, `W₁₂_pinv * canonicalW12 Pi₂ = 1`) where the paper's Schur LMI placing `Wtilde₁₂` in
`(2, 3)/(3, 2)` holds strictly while `IsBackwardLMIFeasible` fails. -/
theorem erratum_canonicalSchur_w12_for_w21 :
    ∃ (Pi₀ Pi₁ Pi₂ : Matrix (Unit ⊕ Fin 1) (QIdx (Fin 1) (Fin 1) (Unit ⊕ Fin 1)) ℝ)
      (W₁₂_pinv P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
      (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ)
      (S₀ S₁ S₂ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ),
      P.PosDef ∧ S₀.PosDef ∧ S₁.PosDef ∧ S₂.PosDef ∧ K ≠ 0 ∧
      W₁₂_pinv * canonicalW12 Pi₂ = 1 ∧
      (canonicalDualSchurLMIErratum P K S₀⁻¹ S₁⁻¹ S₂⁻¹ Pi₀ Pi₁ Pi₂ W₁₂_pinv).PosDef ∧
      ¬ IsBackwardLMIFeasible (canonicalQBar Pi₀ Pi₁ Pi₂ S₀ S₁ S₂) 0 P K := by
  obtain ⟨_, ht11, ht12, _, ht22⟩ := sq_blocks
  have hErr : (canonicalDualSchurLMIErratum sqP sqK (1 : Matrix SqT SqT ℝ)⁻¹ 1⁻¹
      ((10 : ℝ) • 1)⁻¹ sqPi₀ sqPi₁ sqPi₂ 1).PosDef := by
    rw [canonicalDualSchurLMIErratum_def,
      Matrix.fromBlocks_posDef_iff_of_posDef₂₂ _ _ sqP_posDef, ht11, ht12, ht22, sqP_inv,
      sqS₂_inv, inv_one]
    simp only [Matrix.zero_mul, Matrix.mul_zero, transpose_zero, neg_zero, sub_zero]
    have hmat :
        fromBlocks ((1 : Matrix SqT SqT ℝ) - (4 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ) *
            ((10 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ)) * ((4 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ))ᵀ)
          0 0 1 -
          fromRows (0 : Matrix SqT SqT ℝ) ((4 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ)) *
            diagonal (Sum.elim (fun _ ↦ (10 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ))) *
            (fromRows (0 : Matrix SqT SqT ℝ) ((4 : ℝ)⁻¹ • (1 : Matrix SqT SqT ℝ)))ᵀ =
        fromBlocks ((159 / 160 : ℝ) • (1 : Matrix SqT SqT ℝ)) 0 0
          (diagonal (Sum.elim (fun _ ↦ (159 / 160 : ℝ)) (fun _ ↦ (7 / 8 : ℝ)))) := by
      rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Fin.eq_zero] <;> norm_num
    rw [hmat, Matrix.posDef_fromBlocks_diag_iff]
    exact ⟨PosDef.one.smul (by norm_num),
      PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num⟩
  exact ⟨sqPi₀, sqPi₁, sqPi₂, 1, sqP, sqK, 1, 1, (10 : ℝ) • 1, sqP_posDef, PosDef.one,
    PosDef.one, sqS₂_posDef, sqK_ne_zero, sq_pinv, hErr, sq_not_isBackwardLMIFeasible⟩

end SquareErrataWitness

end WitnessesAndErrata

end

end Papers.arxiv_2205_12632
