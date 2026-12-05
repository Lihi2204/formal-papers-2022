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
import TauCeti.Analysis.Matrix.PosDef

/-!
# Robust DDP: Schur-Complement and Dualization Convexification of the Backward Pass

Formalization of Sections 4.1 and 4.2 of *Robust Differential Dynamic Programming*
(`arXiv:2205.12632`):

1. **Simple-case Schur-complement convexification (Section 4.1)**: `qbar33`, `padUBlock`,
   `simpleCaseKAug`, `simpleCaseL`, `simpleCaseSchurLMI`, the additive splitting
   `backwardLMIKernel_eq_simpleCaseL_add`, exact Schur-complement equivalence
   `isBackwardLMIFeasible_iff_simpleCaseSchurLMI`, affine linearity
   `simpleCaseSchurLMI_one_sub_smul_add_smul`, and convexity `convex_simpleCaseSchurLMI_feasible`.
2. **Dualization for convexification (Section 4.2)**: Lemma 1 bridge `dualizationLemma` via
   `Matrix.scherer_dualization_iff`, reversed multiplier indexing `revQIdxEquiv` and
   `revMultiplierMatrix`, augmented primal form `(primalAugMatrix, primalAugW)` and regularity
   block `regularityBlock`, dual equivalence `isBackwardLMIFeasible_and_regularity_iff_dualAug`,
   Schur-complement LMI `dualAugSchurLMI` and equivalence
   `isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI`, joint convexity
   `convex_dualAugSchurLMI_feasible` in `(P, K, Mtilde, Qtilde)`, and systematic perturbation
   relaxation `exists_posDef_perturbation_of_isBackwardLMIFeasible` and
   `isMultiplierRelaxation_add_smul_one`.
3. **Witnesses and index-discrepancy counterexample**: nontrivial `Fin 1` witnesses for both
   convexifications and the compiling counterexample `erratum_primalMI_m24` showing that
   substituting `M^{24}` at entry `(3, 2)` in the primal matrix inequality breaks symmetry and
   equivalence with `IsBackwardLMIFeasible`.

Standard Lean axioms only.
-/

@[expose] public section

namespace Papers.arxiv_2205_12632

noncomputable section

open Matrix
open scoped BigOperators

/-! ## Part 1: Section 4.1 — Simple-Case Schur Complement and Convexification -/

section SimpleCase

variable {X U W : Type*}

/-- Control-input diagonal block `Qbar^{33}` of a `QIdx X U W` matrix `Qbar`. -/
def qbar33 (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) : Matrix U U ℝ :=
  Qbar.toBlocks₂₂.toBlocks₁₁

/-- Definitional expansion of `qbar33`. -/
theorem qbar33_def (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar33 Qbar = Qbar.toBlocks₂₂.toBlocks₁₁ := rfl

/-- Entry evaluation of `qbar33`. -/
@[simp, grind =] theorem qbar33_apply (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) (i j : U) :
    qbar33 Qbar i j = Qbar (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := rfl

/-- Zero simplification for `qbar33`. -/
@[simp, grind =] theorem qbar33_zero :
    qbar33 (0 : Matrix (QIdx X U W) (QIdx X U W) ℝ) = 0 := rfl

/-- Zeroing of `qbar33` on `padValueMatrix P`. -/
@[simp, grind =] theorem qbar33_padValueMatrix (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) :
    qbar33 (padValueMatrix (U := U) (W := W) P) = 0 := rfl

/-- Additivity of `qbar33`. -/
theorem qbar33_add (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar33 (Q₁ + Q₂) = qbar33 Q₁ + qbar33 Q₂ := rfl

/-- Subtraction linearity of `qbar33`. -/
theorem qbar33_sub (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar33 (Q₁ - Q₂) = qbar33 Q₁ - qbar33 Q₂ := rfl

/-- Scalar homogeneity of `qbar33`. -/
theorem qbar33_smul (c : ℝ) (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar33 (c • Qbar) = c • qbar33 Qbar := rfl

/-- Symmetry inheritance for `qbar33`. -/
theorem qbar33_isSymm {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hQ : Qbar.IsSymm) :
    (qbar33 Qbar).IsSymm := by
  ext i j; exact hQ.apply (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))

/-- Embed a control-block matrix `A : Matrix U U ℝ` into `QIdx X U W` by zero-padding outside
the `(3, 3)` block. -/
def padUBlock (A : Matrix U U ℝ) : Matrix (QIdx X U W) (QIdx X U W) ℝ :=
  fromBlocks 0 0 0 (fromBlocks A (0 : Matrix U W ℝ) 0 0)

/-- Definitional expansion of `padUBlock`. -/
theorem padUBlock_def (A : Matrix U U ℝ) :
    padUBlock (X := X) (W := W) A =
      fromBlocks 0 0 0 (fromBlocks A (0 : Matrix U W ℝ) 0 0) := rfl

/-- Top-row block of `padUBlock` vanishes. -/
@[simp, grind =] theorem padUBlock_inl_left (A : Matrix U U ℝ) (i : Unit ⊕ X) (j : QIdx X U W) :
    padUBlock (X := X) (W := W) A (Sum.inl i) j = 0 := by
  cases j with
  | inl _ => rfl
  | inr j => cases j <;> rfl

/-- Left-column block of `padUBlock` vanishes. -/
@[simp, grind =] theorem padUBlock_inl_right (A : Matrix U U ℝ) (i : QIdx X U W) (j : Unit ⊕ X) :
    padUBlock (X := X) (W := W) A i (Sum.inl j) = 0 := by
  cases i with
  | inl _ => rfl
  | inr i => cases i <;> rfl

/-- Control-input diagonal block evaluation of `padUBlock`. -/
@[simp, grind =] theorem padUBlock_inr_inl_inr_inl (A : Matrix U U ℝ) (i j : U) :
    padUBlock (X := X) (W := W) A (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = A i j := rfl

/-- Off-diagonal `(U, W)` block of `padUBlock` vanishes. -/
@[simp, grind =] theorem padUBlock_inr_inl_inr_inr (A : Matrix U U ℝ) (i : U) (j : W) :
    padUBlock (X := X) (W := W) A (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0 := rfl

/-- Off-diagonal `(W, U)` block of `padUBlock` vanishes. -/
@[simp, grind =] theorem padUBlock_inr_inr_inr_inl (A : Matrix U U ℝ) (i : W) (j : U) :
    padUBlock (X := X) (W := W) A (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0 := rfl

/-- Bottom-right `(W, W)` block of `padUBlock` vanishes. -/
@[simp, grind =] theorem padUBlock_inr_inr_inr_inr (A : Matrix U U ℝ) (i j : W) :
    padUBlock (X := X) (W := W) A (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = 0 := rfl

/-- Zero simplification for `padUBlock`. -/
@[simp, grind =] theorem padUBlock_zero :
    padUBlock (X := X) (U := U) (W := W) 0 = 0 := by
  ext (i | (i | i)) (j | (j | j)) <;> rfl

/-- Symmetry inheritance for `padUBlock`. -/
theorem padUBlock_isSymm {A : Matrix U U ℝ} (hA : A.IsSymm) :
    (padUBlock (X := X) (W := W) A).IsSymm := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [hA.apply]

/-- Zero-extended gain block `[K  0]` acting on `((1, δx), δw)`. -/
def simpleCaseKAug (K : Matrix U (Unit ⊕ X) ℝ) : Matrix U ((Unit ⊕ X) ⊕ W) ℝ :=
  fromCols K (0 : Matrix U W ℝ)

/-- Definitional expansion of `simpleCaseKAug`. -/
theorem simpleCaseKAug_def (K : Matrix U (Unit ⊕ X) ℝ) :
    simpleCaseKAug (W := W) K = fromCols K (0 : Matrix U W ℝ) := rfl

/-- Left-column evaluation of `simpleCaseKAug`. -/
@[simp, grind =] theorem simpleCaseKAug_inl (K : Matrix U (Unit ⊕ X) ℝ) (i : U) (j : Unit ⊕ X) :
    simpleCaseKAug (W := W) K i (Sum.inl j) = K i j := rfl

/-- Right-column evaluation of `simpleCaseKAug`. -/
@[simp, grind =] theorem simpleCaseKAug_inr (K : Matrix U (Unit ⊕ X) ℝ) (i : U) (j : W) :
    simpleCaseKAug (W := W) K i (Sum.inr j) = 0 := rfl

/-- Affine linearity of `simpleCaseKAug` under convex combinations. -/
theorem simpleCaseKAug_one_sub_smul_add_smul (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    simpleCaseKAug (W := W) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • simpleCaseKAug K₁ + t • simpleCaseKAug K₂ := by
  ext i (j | j) <;> simp

section SimpleCaseAlgebra

variable [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq W]

private lemma transpose_backwardProj_mul_padUBlock_mul_backwardProj
    (K : Matrix U (Unit ⊕ X) ℝ) (A : Matrix U U ℝ) :
    (backwardProj (W := W) K)ᵀ * padUBlock A * backwardProj (W := W) K =
      (simpleCaseKAug K)ᵀ * A * simpleCaseKAug K := by
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, backwardProj_inr_inl_inl,
      backwardProj_inr_inl_inr]

/-- Matrix `L_t` obtained by removing the `(3, 3)` block of `Q + M` inside the backward LMI
congruence. -/
def simpleCaseL (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ :=
  (backwardProj K)ᵀ * (Q + M - padValueMatrix P - padUBlock (qbar33 (Q + M))) * backwardProj K

/-- Definitional expansion of `simpleCaseL`. -/
theorem simpleCaseL_def (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    simpleCaseL Q M P K =
      (backwardProj K)ᵀ * (Q + M - padValueMatrix P - padUBlock (qbar33 (Q + M))) *
        backwardProj K := rfl

/-- Decomposition of `backwardLMIKernel` into `simpleCaseL` plus the rank-updated `(3, 3)` term. -/
theorem backwardLMIKernel_eq_simpleCaseL_add (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    backwardLMIKernel Q M P K =
      simpleCaseL Q M P K + (simpleCaseKAug K)ᵀ * qbar33 (Q + M) * simpleCaseKAug K := by
  rw [backwardLMIKernel_def, simpleCaseL_def,
    ← transpose_backwardProj_mul_padUBlock_mul_backwardProj]
  simp only [← Matrix.mul_add, ← Matrix.add_mul, sub_add_cancel]

/-- Schur-complement LMI matrix for the simple case where the `U`-row/col blocks are fixed and
`qbar33 (Q + M)` is positive definite. -/
def simpleCaseSchurLMI [DecidableEq U] (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (((Unit ⊕ X) ⊕ W) ⊕ U) (((Unit ⊕ X) ⊕ W) ⊕ U) ℝ :=
  fromBlocks (simpleCaseL Q M P K) (simpleCaseKAug K)ᵀ (simpleCaseKAug K)
    (-(qbar33 (Q + M))⁻¹)

/-- Definitional expansion of `simpleCaseSchurLMI`. -/
theorem simpleCaseSchurLMI_def [DecidableEq U] (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    simpleCaseSchurLMI Q M P K =
      fromBlocks (simpleCaseL Q M P K) (simpleCaseKAug K)ᵀ (simpleCaseKAug K)
        (-(qbar33 (Q + M))⁻¹) := rfl

/-- Under `(qbar33 (Q + M)).PosDef`, `IsBackwardLMIFeasible Q M P K` is equivalent to negative
definiteness of `simpleCaseSchurLMI Q M P K`. -/
theorem isBackwardLMIFeasible_iff_simpleCaseSchurLMI [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (h33 : (qbar33 (Q + M)).PosDef) :
    IsBackwardLMIFeasible Q M P K ↔ (-simpleCaseSchurLMI Q M P K).PosDef := by
  have h33_inv : (qbar33 (Q + M))⁻¹.PosDef := h33.inv
  have h33_det : IsUnit (qbar33 (Q + M)).det := (isUnit_iff_isUnit_det _).mp h33.isUnit
  have h33_inv_inv : ((qbar33 (Q + M))⁻¹)⁻¹ = qbar33 (Q + M) :=
    Matrix.nonsing_inv_nonsing_inv _ h33_det
  rw [isBackwardLMIFeasible_def, backwardLMIKernel_eq_simpleCaseL_add, simpleCaseSchurLMI_def]
  have hblk :
      fromBlocks (simpleCaseL Q M P K) (simpleCaseKAug (W := W) K)ᵀ (simpleCaseKAug (W := W) K)
          (-(qbar33 (Q + M))⁻¹) =
        fromBlocks (simpleCaseL Q M P K) (simpleCaseKAug (W := W) K)ᵀ (simpleCaseKAug (W := W) K)ᵀᵀ
          (-(qbar33 (Q + M))⁻¹) := by
    rw [transpose_transpose]
  rw [hblk, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ h33_inv, transpose_transpose,
    h33_inv_inv]

private lemma backwardProj_congr_of_u_zero {R : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hrow : ∀ (u : U) (j : QIdx X U W), R (Sum.inr (Sum.inl u)) j = 0)
    (hcol : ∀ (i : QIdx X U W) (u : U), R i (Sum.inr (Sum.inl u)) = 0)
    (K : Matrix U (Unit ⊕ X) ℝ) :
    (backwardProj (W := W) K)ᵀ * R * backwardProj (W := W) K =
      (backwardProj (W := W) 0)ᵀ * R * backwardProj (W := W) 0 := by
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, hrow, hcol]

private lemma backwardProj_mul_mul_backwardProj_of_qbar33_zero
    {S : Matrix (QIdx X U W) (QIdx X U W) ℝ} (h33 : qbar33 S = 0)
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) :
    (backwardProj (W := W) K₁)ᵀ * S * backwardProj (W := W) K₂ =
      (backwardProj (W := W) K₁)ᵀ * S * backwardProj (W := W) 0 +
        (backwardProj (W := W) 0)ᵀ * S * backwardProj (W := W) K₂ -
        (backwardProj (W := W) 0)ᵀ * S * backwardProj (W := W) 0 := by
  have h0 : ∀ u₁ u₂ : U, S (Sum.inr (Sum.inl u₁)) (Sum.inr (Sum.inl u₂)) = 0 := fun u₁ u₂ ↦
    by simpa [qbar33_apply] using congrFun (congrFun h33 u₁) u₂
  ext (i | i) (j | j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, h0]
    ring
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma backwardProj_mul_one_sub_smul_add_smul_of_u33_zero
    {S : Matrix (QIdx X U W) (QIdx X U W) ℝ} (h33 : qbar33 S = 0)
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    (backwardProj (W := W) ((1 - t) • K₁ + t • K₂))ᵀ * S *
        backwardProj (W := W) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • ((backwardProj (W := W) K₁)ᵀ * S * backwardProj (W := W) K₁) +
        t • ((backwardProj (W := W) K₂)ᵀ * S * backwardProj (W := W) K₂) := by
  have hK : backwardProj (W := W) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • backwardProj (W := W) K₁ + t • backwardProj (W := W) K₂ := by
    ext (i | (i | i)) (j | j) <;> simp <;> split_ifs <;> ring
  rw [hK, transpose_add, transpose_smul, transpose_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [backwardProj_mul_mul_backwardProj_of_qbar33_zero h33 K₁ K₁,
    backwardProj_mul_mul_backwardProj_of_qbar33_zero h33 K₁ K₂,
    backwardProj_mul_mul_backwardProj_of_qbar33_zero h33 K₂ K₁,
    backwardProj_mul_mul_backwardProj_of_qbar33_zero h33 K₂ K₂]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Affine linearity of `simpleCaseL` when the `U`-row and `U`-column blocks of `Q + M` are fixed.
-/
theorem simpleCaseL_one_sub_smul_add_smul
    {Q₁ Q₂ M₁ M₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P₁ P₂ : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K₁ K₂ : Matrix U (Unit ⊕ X) ℝ}
    (hUrow : ∀ (u : U) (j : QIdx X U W),
      (Q₁ + M₁) (Sum.inr (Sum.inl u)) j = (Q₂ + M₂) (Sum.inr (Sum.inl u)) j)
    (hUcol : ∀ (i : QIdx X U W) (u : U),
      (Q₁ + M₁) i (Sum.inr (Sum.inl u)) = (Q₂ + M₂) i (Sum.inr (Sum.inl u))) (t : ℝ) :
    simpleCaseL ((1 - t) • Q₁ + t • Q₂) ((1 - t) • M₁ + t • M₂)
        ((1 - t) • P₁ + t • P₂) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • simpleCaseL Q₁ M₁ P₁ K₁ + t • simpleCaseL Q₂ M₂ P₂ K₂ := by
  let S := Q₁ + M₁ - padUBlock (qbar33 (Q₁ + M₁))
  let D := (Q₂ + M₂) - (Q₁ + M₁)
  have hS33 : qbar33 S = 0 := by ext i j; simp [S]
  have hDrow : ∀ (u : U) (j : QIdx X U W), D (Sum.inr (Sum.inl u)) j = 0 := fun u j ↦
    sub_eq_zero.mpr (hUrow u j).symm
  have hDcol : ∀ (i : QIdx X U W) (u : U), D i (Sum.inr (Sum.inl u)) = 0 := fun i u ↦
    sub_eq_zero.mpr (hUcol i u).symm
  have h33_eq : qbar33 (Q₂ + M₂) = qbar33 (Q₁ + M₁) := by ext i j; exact (hUrow i _).symm
  have hq_comb : ((1 - t) • Q₁ + t • Q₂) + ((1 - t) • M₁ + t • M₂) =
      (Q₁ + M₁) + t • D := by
    ext i j; simp [D]; ring
  have hq33_comb : qbar33 (((1 - t) • Q₁ + t • Q₂) + ((1 - t) • M₁ + t • M₂)) =
      qbar33 (Q₁ + M₁) := by
    rw [hq_comb, qbar33_add, qbar33_smul]
    have hD33 : qbar33 D = 0 := by ext i j; exact hDrow i _
    rw [hD33, smul_zero, add_zero]
  have hProw : ∀ (P' : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (u : U) (j : QIdx X U W),
      (padValueMatrix (U := U) (W := W) P') (Sum.inr (Sum.inl u)) j = 0 := fun P' u j ↦ by
    cases j <;> simp
  have hPcol : ∀ (P' : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (i : QIdx X U W) (u : U),
      (padValueMatrix (U := U) (W := W) P') i (Sum.inr (Sum.inl u)) = 0 := fun P' i u ↦ by
    cases i <;> simp
  rw [simpleCaseL_def, simpleCaseL_def, simpleCaseL_def]
  have hLHS_mat : ((1 - t) • Q₁ + t • Q₂) + ((1 - t) • M₁ + t • M₂) -
      padValueMatrix ((1 - t) • P₁ + t • P₂) -
      padUBlock (qbar33 (((1 - t) • Q₁ + t • Q₂) + ((1 - t) • M₁ + t • M₂))) =
      S + (t • D - padValueMatrix ((1 - t) • P₁ + t • P₂)) := by
    rw [hq33_comb, hq_comb]; simp only [S]; abel
  have h1_mat : Q₁ + M₁ - padValueMatrix P₁ - padUBlock (qbar33 (Q₁ + M₁)) =
      S + (-padValueMatrix P₁) := by simp only [S]; abel
  have h2_mat : Q₂ + M₂ - padValueMatrix P₂ - padUBlock (qbar33 (Q₂ + M₂)) =
      S + (D - padValueMatrix P₂) := by rw [h33_eq]; simp only [S, D]; abel
  have h_congrL := backwardProj_congr_of_u_zero
    (R := t • D - padValueMatrix ((1 - t) • P₁ + t • P₂))
    (fun u j ↦ by simp [hDrow u j, hProw _ u j])
    (fun i u ↦ by simp [hDcol i u, hPcol _ i u])
    ((1 - t) • K₁ + t • K₂)
  have h_congr1 := backwardProj_congr_of_u_zero
    (R := -padValueMatrix (U := U) (W := W) P₁)
    (fun u j ↦ by simp [hProw P₁ u j]) (fun i u ↦ by simp [hPcol P₁ i u]) K₁
  have h_congr2 := backwardProj_congr_of_u_zero
    (R := D - padValueMatrix (U := U) (W := W) P₂)
    (fun u j ↦ by simp [hDrow u j, hProw P₂ u j])
    (fun i u ↦ by simp [hDcol i u, hPcol P₂ i u]) K₂
  have hPcomb : padValueMatrix (U := U) (W := W) ((1 - t) • P₁ + t • P₂) =
      (1 - t) • padValueMatrix P₁ + t • padValueMatrix P₂ := by
    ext (i | i) (j | j) <;> simp
  rw [hLHS_mat, h1_mat, h2_mat]
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [backwardProj_mul_one_sub_smul_add_smul_of_u33_zero hS33 K₁ K₂ t,
    h_congrL, h_congr1, h_congr2, hPcomb]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact affine linearity of `simpleCaseSchurLMI` when the `U`-row and `U`-column blocks of
`Q + M` are fixed. -/
theorem simpleCaseSchurLMI_one_sub_smul_add_smul [DecidableEq U]
    {Q₁ Q₂ M₁ M₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P₁ P₂ : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K₁ K₂ : Matrix U (Unit ⊕ X) ℝ}
    (hUrow : ∀ (u : U) (j : QIdx X U W),
      (Q₁ + M₁) (Sum.inr (Sum.inl u)) j = (Q₂ + M₂) (Sum.inr (Sum.inl u)) j)
    (hUcol : ∀ (i : QIdx X U W) (u : U),
      (Q₁ + M₁) i (Sum.inr (Sum.inl u)) = (Q₂ + M₂) i (Sum.inr (Sum.inl u))) (t : ℝ) :
    simpleCaseSchurLMI ((1 - t) • Q₁ + t • Q₂) ((1 - t) • M₁ + t • M₂)
        ((1 - t) • P₁ + t • P₂) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • simpleCaseSchurLMI Q₁ M₁ P₁ K₁ + t • simpleCaseSchurLMI Q₂ M₂ P₂ K₂ := by
  have h33_eq : qbar33 (Q₂ + M₂) = qbar33 (Q₁ + M₁) := by ext i j; exact (hUrow i _).symm
  have h33_comb : qbar33 (((1 - t) • Q₁ + t • Q₂) + ((1 - t) • M₁ + t • M₂)) =
      qbar33 (Q₁ + M₁) := by
    ext i j
    simp only [qbar33_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hij := hUrow i (Sum.inr (Sum.inl j))
    simp only [Matrix.add_apply] at hij
    linear_combination -t * hij
  rw [simpleCaseSchurLMI_def, simpleCaseSchurLMI_def, simpleCaseSchurLMI_def,
    simpleCaseL_one_sub_smul_add_smul hUrow hUcol t, simpleCaseKAug_one_sub_smul_add_smul,
    h33_comb, h33_eq]
  ext (i | i) (j | j) <;> simp
  ring

/-- Joint convexity of the simple-case Schur-complement LMI feasible set when the `U`-row and
`U`-column blocks of `Q + M` match a fixed matrix `QbarU`. -/
theorem convex_simpleCaseSchurLMI_feasible [DecidableEq U]
    (QbarU : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Convex ℝ {x : Matrix (QIdx X U W) (QIdx X U W) ℝ ×
        Matrix (QIdx X U W) (QIdx X U W) ℝ ×
        Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ |
      (∀ (u : U) (j : QIdx X U W),
        (x.1 + x.2.1) (Sum.inr (Sum.inl u)) j = QbarU (Sum.inr (Sum.inl u)) j) ∧
      (∀ (i : QIdx X U W) (u : U),
        (x.1 + x.2.1) i (Sum.inr (Sum.inl u)) = QbarU i (Sum.inr (Sum.inl u))) ∧
      (-simpleCaseSchurLMI x.1 x.2.1 x.2.2.1 x.2.2.2).PosDef} := by
  rintro ⟨Q₁, M₁, P₁, K₁⟩ ⟨h1r, h1c, hL₁⟩ ⟨Q₂, M₂, P₂, K₂⟩ ⟨h2r, h2c, hL₂⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hUrow : ∀ (u : U) (j : QIdx X U W),
      (Q₁ + M₁) (Sum.inr (Sum.inl u)) j = (Q₂ + M₂) (Sum.inr (Sum.inl u)) j :=
    fun u j ↦ (h1r u j).trans (h2r u j).symm
  have hUcol : ∀ (i : QIdx X U W) (u : U),
      (Q₁ + M₁) i (Sum.inr (Sum.inl u)) = (Q₂ + M₂) i (Sum.inr (Sum.inl u)) :=
    fun i u ↦ (h1c i u).trans (h2c i u).symm
  refine ⟨fun u j ↦ ?_, fun i u ↦ ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have h1 := h1r u j; have h2 := h2r u j
    simp only [Matrix.add_apply] at h1 h2; linear_combination (1 - b) * h1 + b * h2
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have h1 := h1c i u; have h2 := h2c i u
    simp only [Matrix.add_apply] at h1 h2; linear_combination (1 - b) * h1 + b * h2
  · change (-simpleCaseSchurLMI ((1 - b) • Q₁ + b • Q₂) ((1 - b) • M₁ + b • M₂)
      ((1 - b) • P₁ + b • P₂) ((1 - b) • K₁ + b • K₂)).PosDef
    rw [simpleCaseSchurLMI_one_sub_smul_add_smul hUrow hUcol b]
    exact Matrix.convex_setOf_neg_posDef hL₁ hL₂ ha hb hab

/-- Under `(qbar33 QbarU).PosDef`, the backward-LMI feasible set with fixed `U`-row/column blocks
is convex. -/
theorem convex_simpleCaseSchurLMI_backwardLMIFeasible
    {QbarU : Matrix (QIdx X U W) (QIdx X U W) ℝ} (h33 : (qbar33 QbarU).PosDef) :
    Convex ℝ {x : Matrix (QIdx X U W) (QIdx X U W) ℝ ×
        Matrix (QIdx X U W) (QIdx X U W) ℝ ×
        Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ |
      (∀ (u : U) (j : QIdx X U W),
        (x.1 + x.2.1) (Sum.inr (Sum.inl u)) j = QbarU (Sum.inr (Sum.inl u)) j) ∧
      (∀ (i : QIdx X U W) (u : U),
        (x.1 + x.2.1) i (Sum.inr (Sum.inl u)) = QbarU i (Sum.inr (Sum.inl u))) ∧
      IsBackwardLMIFeasible x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  classical
  have hset :
      {x : Matrix (QIdx X U W) (QIdx X U W) ℝ × Matrix (QIdx X U W) (QIdx X U W) ℝ ×
          Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ |
        (∀ (u : U) (j : QIdx X U W),
          (x.1 + x.2.1) (Sum.inr (Sum.inl u)) j = QbarU (Sum.inr (Sum.inl u)) j) ∧
        (∀ (i : QIdx X U W) (u : U),
          (x.1 + x.2.1) i (Sum.inr (Sum.inl u)) = QbarU i (Sum.inr (Sum.inl u))) ∧
        IsBackwardLMIFeasible x.1 x.2.1 x.2.2.1 x.2.2.2} =
      {x : Matrix (QIdx X U W) (QIdx X U W) ℝ × Matrix (QIdx X U W) (QIdx X U W) ℝ ×
          Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ |
        (∀ (u : U) (j : QIdx X U W),
          (x.1 + x.2.1) (Sum.inr (Sum.inl u)) j = QbarU (Sum.inr (Sum.inl u)) j) ∧
        (∀ (i : QIdx X U W) (u : U),
          (x.1 + x.2.1) i (Sum.inr (Sum.inl u)) = QbarU i (Sum.inr (Sum.inl u))) ∧
        (-simpleCaseSchurLMI x.1 x.2.1 x.2.2.1 x.2.2.2).PosDef} := by
    ext ⟨Q, M, P, K⟩
    refine and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
    have hq33 : qbar33 (Q + M) = qbar33 QbarU := by ext i j; exact hr i (Sum.inr (Sum.inl j))
    exact isBackwardLMIFeasible_iff_simpleCaseSchurLMI (hq33 ▸ h33)
  rw [hset]; exact convex_simpleCaseSchurLMI_feasible QbarU

end SimpleCaseAlgebra

end SimpleCase

/-! ## Part 2: Section 4.2 — Dualization Lemma and Dual-Augmented Convexification -/

section DualizationConvexification

/-- Primal-dual matrix inequality dualization lemma for symmetric partitioned matrices. -/
theorem dualizationLemma {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hP : P.IsSymm) (W : Matrix n m ℝ) :
    (-((fromRows (1 : Matrix m m ℝ) W)ᵀ * P * fromRows (1 : Matrix m m ℝ) W)).PosDef ∧
      ((fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ))ᵀ * P *
        fromRows (0 : Matrix m n ℝ) (1 : Matrix n n ℝ)).PosDef ↔
    ((fromRows Wᵀ (-1 : Matrix n n ℝ))ᵀ * P⁻¹ * fromRows Wᵀ (-1 : Matrix n n ℝ)).PosDef ∧
      (-((fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))ᵀ * P⁻¹ *
        fromRows (1 : Matrix m m ℝ) (0 : Matrix n m ℝ))).PosDef :=
  Matrix.scherer_dualization_iff hP W

section DualizationDefs

variable {X U W : Type*}

/-- Primal congruence domain index `(1, δx, δw)`. -/
abbrev PrimalDomainIdx (X W : Type*) := (Unit ⊕ X) ⊕ W

/-- Auxiliary dual index collecting `(δu, δx, 1)` of the reversed multiplier and `(1, δx, δu, δw)`
of `Q`. -/
abbrev DualAuxIdx (X U W : Type*) := (U ⊕ X ⊕ Unit) ⊕ QIdx X U W

/-- Cached `DecidableEq` instance for `DualAuxIdx` to keep `Matrix` instance synthesis below
`synthInstance.maxSize`. -/
scoped instance instDecidableEqDualAuxIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq (DualAuxIdx X U W) := inferInstance

/-- Cached `Fintype` instance for `DualAuxIdx` to keep `Matrix` instance synthesis below
`synthInstance.maxSize`. -/
scoped instance instFintypeDualAuxIdx {X U W : Type*}
    [Fintype X] [Fintype U] [Fintype W] :
    Fintype (DualAuxIdx X U W) := inferInstance

/-- Equivalence reversing the block order `W ⊕ (U ⊕ X ⊕ Unit)` back to `QIdx X U W`. -/
def revQIdxEquiv (X U W : Type*) : W ⊕ (U ⊕ X ⊕ Unit) ≃ QIdx X U W where
  toFun
    | Sum.inl w => Sum.inr (Sum.inr w)
    | Sum.inr (Sum.inl u) => Sum.inr (Sum.inl u)
    | Sum.inr (Sum.inr (Sum.inl x)) => Sum.inl (Sum.inr x)
    | Sum.inr (Sum.inr (Sum.inr u)) => Sum.inl (Sum.inl u)
  invFun
    | Sum.inl (Sum.inl u) => Sum.inr (Sum.inr (Sum.inr u))
    | Sum.inl (Sum.inr x) => Sum.inr (Sum.inr (Sum.inl x))
    | Sum.inr (Sum.inl u) => Sum.inr (Sum.inl u)
    | Sum.inr (Sum.inr w) => Sum.inl w
  left_inv := by rintro (w | u | x | u) <;> rfl
  right_inv := by rintro ((u | x) | (u | w)) <;> rfl

/-- Left `Sum.inl` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_inl (w : W) :
    revQIdxEquiv X U W (Sum.inl w) = Sum.inr (Sum.inr w) := rfl

/-- `Sum.inr ∘ Sum.inl` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_inr_inl (u : U) :
    revQIdxEquiv X U W (Sum.inr (Sum.inl u)) = Sum.inr (Sum.inl u) := rfl

/-- `Sum.inr ∘ Sum.inr ∘ Sum.inl` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_inr_inr_inl (x : X) :
    revQIdxEquiv X U W (Sum.inr (Sum.inr (Sum.inl x))) = Sum.inl (Sum.inr x) := rfl

/-- `Sum.inr ∘ Sum.inr ∘ Sum.inr` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_inr_inr_inr (u : Unit) :
    revQIdxEquiv X U W (Sum.inr (Sum.inr (Sum.inr u))) = Sum.inl (Sum.inl u) := rfl

/-- Inverse `Sum.inl ∘ Sum.inl` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_symm_inl_inl (u : Unit) :
    (revQIdxEquiv X U W).symm (Sum.inl (Sum.inl u)) = Sum.inr (Sum.inr (Sum.inr u)) := rfl

/-- Inverse `Sum.inl ∘ Sum.inr` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_symm_inl_inr (x : X) :
    (revQIdxEquiv X U W).symm (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inr (Sum.inl x)) := rfl

/-- Inverse `Sum.inr ∘ Sum.inl` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_symm_inr_inl (u : U) :
    (revQIdxEquiv X U W).symm (Sum.inr (Sum.inl u)) = Sum.inr (Sum.inl u) := rfl

/-- Inverse `Sum.inr ∘ Sum.inr` evaluation of `revQIdxEquiv`. -/
@[simp, grind =] theorem revQIdxEquiv_symm_inr_inr (w : W) :
    (revQIdxEquiv X U W).symm (Sum.inr (Sum.inr w)) = Sum.inl w := rfl

/-- Reversed-block multiplier matrix placing `M^{44}` in the top-left `W × W` block and
`M^{3..1, 3..1}` in the bottom-right `(U ⊕ X ⊕ Unit)` block. -/
def revMultiplierMatrix (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ :=
  M.submatrix (revQIdxEquiv X U W) (revQIdxEquiv X U W)

/-- Definitional expansion of `revMultiplierMatrix`. -/
theorem revMultiplierMatrix_def (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    revMultiplierMatrix M = M.submatrix (revQIdxEquiv X U W) (revQIdxEquiv X U W) := rfl

/-- Entry evaluation of `revMultiplierMatrix`. -/
@[simp, grind =] theorem revMultiplierMatrix_apply (M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (i j : W ⊕ (U ⊕ X ⊕ Unit)) :
    revMultiplierMatrix M i j = M (revQIdxEquiv X U W i) (revQIdxEquiv X U W j) := rfl

/-- Symmetry preservation for `revMultiplierMatrix`. -/
theorem revMultiplierMatrix_isSymm {M : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hM : M.IsSymm) :
    (revMultiplierMatrix M).IsSymm := by
  ext i j; exact hM.apply (revQIdxEquiv X U W i) (revQIdxEquiv X U W j)

private lemma submatrix_equiv_isUnit_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℝ) (e : β ≃ α) :
    IsUnit (A.submatrix e e) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]

private lemma submatrix_equiv_inv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℝ) (e : β ≃ α) :
    (A.submatrix e e)⁻¹ = (A⁻¹).submatrix e e := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.submatrix_mul_equiv A A⁻¹ e e e,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
    ext i j; simp [Matrix.one_apply]
  · have hAe : ¬ IsUnit (A.submatrix e e) := mt (submatrix_equiv_isUnit_iff A e).mp hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hAe),
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hA)]
    ext i j; simp

/-- Invertibility of `revMultiplierMatrix M` is equivalent to invertibility of `M`. -/
theorem isUnit_revMultiplierMatrix_iff [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W] (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    IsUnit (revMultiplierMatrix M) ↔ IsUnit M :=
  submatrix_equiv_isUnit_iff M (revQIdxEquiv X U W)

/-- Inversion commutes with `revMultiplierMatrix`. -/
theorem revMultiplierMatrix_inv [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W] (M : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    (revMultiplierMatrix M)⁻¹ = revMultiplierMatrix M⁻¹ :=
  submatrix_equiv_inv M (revQIdxEquiv X U W)

/-- Index equivalence reordering `PrimalDomainIdx X W ⊕ DualAuxIdx X U W` into the
block-diagonal partition `(Unit ⊕ X) ⊕ ((W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W)`. -/
def primalAugIdxEquiv (X U W : Type*) :
    PrimalDomainIdx X W ⊕ DualAuxIdx X U W ≃
      (Unit ⊕ X) ⊕ ((W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W) where
  toFun
    | Sum.inl (Sum.inl ux) => Sum.inl ux
    | Sum.inl (Sum.inr w) => Sum.inr (Sum.inl (Sum.inl w))
    | Sum.inr (Sum.inl uxu) => Sum.inr (Sum.inl (Sum.inr uxu))
    | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr q)
  invFun
    | Sum.inl ux => Sum.inl (Sum.inl ux)
    | Sum.inr (Sum.inl (Sum.inl w)) => Sum.inl (Sum.inr w)
    | Sum.inr (Sum.inl (Sum.inr uxu)) => Sum.inr (Sum.inl uxu)
    | Sum.inr (Sum.inr q) => Sum.inr (Sum.inr q)
  left_inv := by rintro ((ux | w) | (uxu | q)) <;> rfl
  right_inv := by rintro (ux | ((w | uxu) | q)) <;> rfl

/-- Block-diagonal augmented primal matrix assembling `-P`, `revMultiplierMatrix M`, and `Q`
under the `PrimalDomainIdx X W ⊕ DualAuxIdx X U W` partition. -/
def primalAugMatrix (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Matrix (PrimalDomainIdx X W ⊕ DualAuxIdx X U W)
      (PrimalDomainIdx X W ⊕ DualAuxIdx X U W) ℝ :=
  (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q)).submatrix
    (primalAugIdxEquiv X U W) (primalAugIdxEquiv X U W)

/-- Definitional expansion of `primalAugMatrix`. -/
theorem primalAugMatrix_def (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    primalAugMatrix P M Q =
      (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q)).submatrix
        (primalAugIdxEquiv X U W) (primalAugIdxEquiv X U W) := rfl

/-- Symmetry inheritance for `primalAugMatrix`. -/
theorem primalAugMatrix_isSymm {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hP : P.IsSymm) (hM : M.IsSymm) (hQ : Q.IsSymm) :
    (primalAugMatrix P M Q).IsSymm := by
  rw [primalAugMatrix_def]
  refine Matrix.IsSymm.submatrix ?_ _
  simp only [Matrix.IsSymm, fromBlocks_transpose, transpose_zero, transpose_neg,
    hP.eq, (revMultiplierMatrix_isSymm hM).eq, hQ.eq]

/-- Auxiliary primal matrix `W(K)` mapping `(1, δx, δw)` to the bottom blocks of the augmented
primal congruence. -/
def primalAugW [DecidableEq X] [DecidableEq W] (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (DualAuxIdx X U W) (PrimalDomainIdx X W) ℝ :=
  fromRows
    (fromBlocks K (0 : Matrix U W ℝ)
      (fromBlocks (0 : Matrix X Unit ℝ) (1 : Matrix X X ℝ) (1 : Matrix Unit Unit ℝ) 0)
      (0 : Matrix (X ⊕ Unit) W ℝ))
    (backwardProj K)

/-- Definitional expansion of `primalAugW`. -/
theorem primalAugW_def [DecidableEq X] [DecidableEq W] (K : Matrix U (Unit ⊕ X) ℝ) :
    primalAugW (W := W) K =
      fromRows
        (fromBlocks K (0 : Matrix U W ℝ)
          (fromBlocks (0 : Matrix X Unit ℝ) (1 : Matrix X X ℝ) (1 : Matrix Unit Unit ℝ) 0)
          (0 : Matrix (X ⊕ Unit) W ℝ))
        (backwardProj K) := rfl

/-- Regularity block `diag(M^{3..1, 3..1}, Q)` required positive definite for dualization. -/
def regularityBlock (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ :=
  fromBlocks (revMultiplierMatrix M).toBlocks₂₂ 0 0 Q

/-- Definitional expansion of `regularityBlock`. -/
theorem regularityBlock_def (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    regularityBlock M Q = fromBlocks (revMultiplierMatrix M).toBlocks₂₂ 0 0 Q := rfl

/-- The `(2, 2)` block of `primalAugMatrix P M Q` equals `regularityBlock M Q`. -/
@[simp] theorem primalAugMatrix_toBlocks₂₂ (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    (primalAugMatrix P M Q).toBlocks₂₂ = regularityBlock M Q := by
  ext (i | i) (j | j) <;> rfl

/-- Positive definiteness of `regularityBlock M Q` splits into `(revMultiplierMatrix M).toBlocks₂₂`
and `Q`. -/
theorem regularityBlock_posDef_iff (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    (regularityBlock M Q).PosDef ↔ (revMultiplierMatrix M).toBlocks₂₂.PosDef ∧ Q.PosDef := by
  rw [regularityBlock_def, Matrix.posDef_fromBlocks_diag_iff]

/-- Positive definiteness of `(primalAugMatrix P M Q).toBlocks₂₂` splits into
`(revMultiplierMatrix M).toBlocks₂₂` and `Q`. -/
theorem primalAugMatrix_toBlocks₂₂_posDef_iff (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    (primalAugMatrix P M Q).toBlocks₂₂.PosDef ↔
      (revMultiplierMatrix M).toBlocks₂₂.PosDef ∧ Q.PosDef := by
  rw [primalAugMatrix_toBlocks₂₂, regularityBlock_posDef_iff]

/-- Dual Schur-complement coupling block `[Kᵀ, [0, 1; 1, 0] | I, Kᵀ, 0]` acting between
`Unit ⊕ X` and `DualAuxIdx X U W`. -/
def dualAugCouplingBlock [DecidableEq X] (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix (Unit ⊕ X) (DualAuxIdx X U W) ℝ :=
  fromCols
    (fromCols Kᵀ
      (fromBlocks (0 : Matrix Unit X ℝ) (1 : Matrix Unit Unit ℝ) (1 : Matrix X X ℝ) 0))
    (fromCols (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
      (fromCols Kᵀ (0 : Matrix (Unit ⊕ X) W ℝ)))

/-- Definitional expansion of `dualAugCouplingBlock`. -/
theorem dualAugCouplingBlock_def [DecidableEq X] (K : Matrix U (Unit ⊕ X) ℝ) :
    dualAugCouplingBlock (W := W) K =
      fromCols
        (fromCols Kᵀ
          (fromBlocks (0 : Matrix Unit X ℝ) (1 : Matrix Unit Unit ℝ) (1 : Matrix X X ℝ) 0))
        (fromCols (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
          (fromCols Kᵀ (0 : Matrix (Unit ⊕ X) W ℝ))) := rfl

/-- Exact affine linearity of `dualAugCouplingBlock` under convex combinations. -/
theorem dualAugCouplingBlock_one_sub_smul_add_smul [DecidableEq X]
    (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ) (t : ℝ) :
    dualAugCouplingBlock (W := W) ((1 - t) • K₁ + t • K₂) =
      (1 - t) • dualAugCouplingBlock K₁ + t • dualAugCouplingBlock K₂ := by
  ext (i | i) ((j | (j | j)) | ((j | j) | (j | j))) <;>
    simp [dualAugCouplingBlock_def] <;> ring

/-- Projection matrix selecting `[-I, 0]` on `U ⊕ X ⊕ Unit` and the `W`-block on `QIdx X U W`
for the dual augmented multiplier term. -/
def dualAugMProj [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (DualAuxIdx X U W) ℝ :=
  fromBlocks (0 : Matrix W (U ⊕ X ⊕ Unit) ℝ)
    (fromCols (0 : Matrix W (Unit ⊕ X) ℝ) (fromCols (0 : Matrix W U ℝ) (1 : Matrix W W ℝ)))
    (-1 : Matrix (U ⊕ X ⊕ Unit) (U ⊕ X ⊕ Unit) ℝ) 0

/-- Lower-right block of the dual Schur-complement LMI depending linearly on `(Mtilde, Qtilde)`. -/
def dualAugLowerBlock [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (Mtilde : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Qtilde : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ :=
  dualAugMProjᵀ * Mtilde * dualAugMProj + fromBlocks 0 0 0 Qtilde

/-- Definitional expansion of `dualAugLowerBlock`. -/
theorem dualAugLowerBlock_def [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (Mtilde : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Qtilde : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    dualAugLowerBlock Mtilde Qtilde =
      dualAugMProjᵀ * Mtilde * dualAugMProj + fromBlocks 0 0 0 Qtilde := rfl

/-- Additivity of `dualAugLowerBlock` in `(Mtilde, Qtilde)`. -/
theorem dualAugLowerBlock_add [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (M₁ M₂ : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    dualAugLowerBlock (M₁ + M₂) (Q₁ + Q₂) =
      dualAugLowerBlock M₁ Q₁ + dualAugLowerBlock M₂ Q₂ := by
  have hblk : fromBlocks (0 : Matrix (U ⊕ X ⊕ Unit) (U ⊕ X ⊕ Unit) ℝ) 0 0 (Q₁ + Q₂) =
      fromBlocks 0 0 0 Q₁ + fromBlocks 0 0 0 Q₂ := by
    rw [fromBlocks_add]; simp only [zero_add]
  rw [dualAugLowerBlock_def, dualAugLowerBlock_def, dualAugLowerBlock_def, hblk]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- Scalar homogeneity of `dualAugLowerBlock` in `(Mtilde, Qtilde)`. -/
theorem dualAugLowerBlock_smul [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (c : ℝ) (Mtilde : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Qtilde : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    dualAugLowerBlock (c • Mtilde) (c • Qtilde) = c • dualAugLowerBlock Mtilde Qtilde := by
  rw [dualAugLowerBlock_def, dualAugLowerBlock_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, fromBlocks_smul, smul_zero, smul_add]

/-- Affine linearity of `dualAugLowerBlock` under convex combinations. -/
theorem dualAugLowerBlock_one_sub_smul_add_smul [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (M₁ M₂ : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) (t : ℝ) :
    dualAugLowerBlock ((1 - t) • M₁ + t • M₂) ((1 - t) • Q₁ + t • Q₂) =
      (1 - t) • dualAugLowerBlock M₁ Q₁ + t • dualAugLowerBlock M₂ Q₂ := by
  rw [dualAugLowerBlock_add, dualAugLowerBlock_smul, dualAugLowerBlock_smul]

/-- Jointly convex Schur-complement LMI matrix in `(P, K, Mtilde, Qtilde)` for Section 4.2. -/
def dualAugSchurLMI [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (Mtilde : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Qtilde : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Matrix ((Unit ⊕ X) ⊕ DualAuxIdx X U W) ((Unit ⊕ X) ⊕ DualAuxIdx X U W) ℝ :=
  fromBlocks P (dualAugCouplingBlock K) (dualAugCouplingBlock K)ᵀ
    (dualAugLowerBlock Mtilde Qtilde)

/-- Definitional expansion of `dualAugSchurLMI`. -/
theorem dualAugSchurLMI_def [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (Mtilde : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Qtilde : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    dualAugSchurLMI P K Mtilde Qtilde =
      fromBlocks P (dualAugCouplingBlock K) (dualAugCouplingBlock K)ᵀ
        (dualAugLowerBlock Mtilde Qtilde) := rfl

/-- Exact affine linearity of `dualAugSchurLMI` in `(P, K, Mtilde, Qtilde)`. -/
theorem dualAugSchurLMI_one_sub_smul_add_smul [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    (P₁ P₂ : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K₁ K₂ : Matrix U (Unit ⊕ X) ℝ)
    (M₁ M₂ : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ)
    (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) (t : ℝ) :
    dualAugSchurLMI ((1 - t) • P₁ + t • P₂) ((1 - t) • K₁ + t • K₂)
        ((1 - t) • M₁ + t • M₂) ((1 - t) • Q₁ + t • Q₂) =
      (1 - t) • dualAugSchurLMI P₁ K₁ M₁ Q₁ + t • dualAugSchurLMI P₂ K₂ M₂ Q₂ := by
  rw [dualAugSchurLMI_def, dualAugSchurLMI_def, dualAugSchurLMI_def,
    dualAugCouplingBlock_one_sub_smul_add_smul, dualAugLowerBlock_one_sub_smul_add_smul,
    transpose_add, transpose_smul, transpose_smul, fromBlocks_smul, fromBlocks_smul,
    fromBlocks_add]

/-- Positive definiteness of `dualAugSchurLMI P K Mtilde Qtilde` implies `P.PosDef`. -/
theorem dualAugSchurLMI_posDef_to_posDef [Fintype X] [Fintype U] [Fintype W]
    [DecidableEq X] [DecidableEq U] [DecidableEq W]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {Mtilde : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ}
    {Qtilde : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (h : (dualAugSchurLMI P K Mtilde Qtilde).PosDef) : P.PosDef := by
  simpa [dualAugSchurLMI_def] using Matrix.posDef_toBlocks₁₁ h

private lemma inv_neg_of_isUnit {l : Type*} [Fintype l] [DecidableEq l]
    {A : Matrix l l ℝ} (hA : IsUnit A) : (-A)⁻¹ = -A⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)])

private lemma inv_fromBlocks_diag_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : IsUnit A) (hD : IsUnit D) :
    (fromBlocks A (0 : Matrix m n ℝ) 0 D)⁻¹ = fromBlocks A⁻¹ (0 : Matrix m n ℝ) 0 D⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD), fromBlocks_one])

end DualizationDefs

section DualizationTheorems

/-- Cached `DecidableEq` instance for `W ⊕ (U ⊕ X ⊕ Unit)`. -/
local instance instDecidableEqRevQIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq (W ⊕ (U ⊕ X ⊕ Unit)) := inferInstance

/-- Cached `DecidableEq` instance for `(W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W`. -/
local instance instDecidableEqRevAugSubIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq ((W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W) := inferInstance

/-- Cached `DecidableEq` instance for the block-diagonal `primalAugIdxEquiv` codomain. -/
local instance instDecidableEqPrimalAugTargetIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq ((Unit ⊕ X) ⊕ ((W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W)) := inferInstance

variable {X U W : Type*}
  [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq W]

/-- Exact congruence identity identifying `(1, primalAugW K)ᵀ * primalAugMatrix P M Q * (1, ...)`
with `backwardLMIKernel Q M P K`. -/
theorem primalAug_congruence_eq_backwardLMIKernel (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    (fromRows (1 : Matrix (PrimalDomainIdx X W) (PrimalDomainIdx X W) ℝ) (primalAugW K))ᵀ *
        primalAugMatrix P M Q *
        fromRows (1 : Matrix (PrimalDomainIdx X W) (PrimalDomainIdx X W) ℝ) (primalAugW K) =
      backwardLMIKernel Q M P K := by
  let e := primalAugIdxEquiv X U W
  let G := fromRows (1 : Matrix (PrimalDomainIdx X W) (PrimalDomainIdx X W) ℝ) (primalAugW K)
  let G_UX : Matrix (Unit ⊕ X) (PrimalDomainIdx X W) ℝ := fromCols 1 0
  let G_M : Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (PrimalDomainIdx X W) ℝ :=
    (backwardProj K).submatrix (revQIdxEquiv X U W) id
  have hG_sub : G.submatrix e.symm id = fromRows G_UX (fromRows G_M (backwardProj K)) := by
    ext (i | ((i | (i | (i | i))) | ((i | i) | (i | i)))) ((j | j) | j) <;>
      simp [G, G_UX, G_M, e, primalAugIdxEquiv, primalAugW_def, backwardProj_def,
        Matrix.one_apply, eq_comm]
  have hCongr : Gᵀ * primalAugMatrix P M Q * G =
      (G.submatrix e.symm id)ᵀ *
        fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q) *
        (G.submatrix e.symm id) := by
    ext a b
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, primalAugMatrix_def]
    calc ∑ k, (∑ r, G r a *
          (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q)) (e r) (e k)) * G k b
        = ∑ k, (∑ y, G (e.symm y) a *
            (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q)) y (e k)) * G k b := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← e.sum_comp]; simp [e]
      _ = ∑ z, (∑ y, G (e.symm y) a *
            (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q)) y z) *
            G (e.symm z) b := by
            rw [← e.sum_comp]; simp [e]
  have hSplit :
      (fromRows G_UX (fromRows G_M (backwardProj K)))ᵀ *
          fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrix M) 0 0 Q) *
          fromRows G_UX (fromRows G_M (backwardProj K)) =
        G_UXᵀ * (-P) * G_UX + G_Mᵀ * revMultiplierMatrix M * G_M +
          (backwardProj K)ᵀ * Q * backwardProj K := by
    rw [transpose_fromRows, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add, add_zero, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, Matrix.mul_assoc]
    abel
  have hP_part : G_UXᵀ * (-P) * G_UX =
      (backwardProj K)ᵀ * (-padValueMatrix P) * backwardProj K := by
    have h1 : G_UXᵀ * (-P) * G_UX = fromBlocks (-P) (0 : Matrix (Unit ⊕ X) W ℝ) 0 0 := by
      rw [show G_UX = fromCols 1 0 from rfl, Matrix.transpose_fromCols_mul_mul_fromCols]
      simp
    have h2 : (backwardProj K)ᵀ * (-padValueMatrix P) * backwardProj K =
        fromBlocks (-P) (0 : Matrix (Unit ⊕ X) W ℝ) 0 0 := by
      simp [backwardProj_def, padValueMatrix_def, fromBlocks_neg, fromBlocks_transpose,
        fromBlocks_multiply]
    exact h1.trans h2.symm
  have hM_part : G_Mᵀ * revMultiplierMatrix M * G_M =
      (backwardProj K)ᵀ * M * backwardProj K := by
    let rev := revQIdxEquiv X U W
    ext a b
    simp only [G_M, revMultiplierMatrix_def, Matrix.mul_apply, transpose_apply, submatrix_apply,
      id_eq]
    calc ∑ k, (∑ r, backwardProj K (rev r) a * M (rev r) (rev k)) * backwardProj K (rev k) b
        = ∑ k, (∑ r, backwardProj K r a * M r (rev k)) * backwardProj K (rev k) b := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [rev.sum_comp (fun r ↦ backwardProj K r a * M r (rev k))]
      _ = ∑ k, (∑ r, backwardProj K r a * M r k) * backwardProj K k b :=
            rev.sum_comp (fun k ↦ (∑ r, backwardProj K r a * M r k) * backwardProj K k b)
  rw [hCongr, hG_sub, hSplit, hP_part, hM_part, backwardLMIKernel_def]
  simp only [← Matrix.mul_add, ← Matrix.add_mul, sub_eq_add_neg, add_assoc]
  abel_nf

/-- Equivalence between `IsBackwardLMIFeasible Q M P K` and the primal congruence of
`primalAugMatrix P M Q` with `primalAugW K`. -/
theorem isBackwardLMIFeasible_iff_primalAug (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    IsBackwardLMIFeasible Q M P K ↔
      (-((fromRows (1 : Matrix (PrimalDomainIdx X W) (PrimalDomainIdx X W) ℝ) (primalAugW K))ᵀ *
          primalAugMatrix P M Q *
          fromRows (1 : Matrix (PrimalDomainIdx X W) (PrimalDomainIdx X W) ℝ)
            (primalAugW K))).PosDef := by
  rw [isBackwardLMIFeasible_def, primalAug_congruence_eq_backwardLMIKernel]

/-- Exact dualization equivalence linking
`IsBackwardLMIFeasible Q M P K ∧ (regularityBlock M Q).PosDef` to the dual augmented matrix
inequalities in `(primalAugMatrix P M Q)⁻¹`. -/
theorem isBackwardLMIFeasible_and_regularity_iff_dualAug [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hP : P.IsSymm) (hM : M.IsSymm) (hQ : Q.IsSymm) :
    IsBackwardLMIFeasible Q M P K ∧ (regularityBlock M Q).PosDef ↔
      ((fromRows (primalAugW K)ᵀ (-1 : Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ))ᵀ *
          (primalAugMatrix P M Q)⁻¹ *
          fromRows (primalAugW K)ᵀ (-1 : Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ)).PosDef ∧
        (-((primalAugMatrix P M Q)⁻¹).toBlocks₁₁).PosDef := by
  rw [isBackwardLMIFeasible_iff_primalAug, ← primalAugMatrix_toBlocks₂₂ (P := P)]
  exact Matrix.scherer_dualization_toBlocks_iff (primalAugMatrix_isSymm hP hM hQ) (primalAugW K)

private lemma primalAugMatrix_inv_eq_of_isUnit [DecidableEq U]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hP : IsUnit P) (hM : IsUnit (revMultiplierMatrix M)) (hQ : IsUnit Q) :
    (primalAugMatrix P M Q)⁻¹ =
      (fromBlocks (-P⁻¹) 0 0 (fromBlocks (revMultiplierMatrix M)⁻¹ 0 0 Q⁻¹)).submatrix
        (primalAugIdxEquiv X U W) (primalAugIdxEquiv X U W) := by
  rw [primalAugMatrix_def, submatrix_equiv_inv,
    inv_fromBlocks_diag_of_isUnit hP.neg (isUnit_fromBlocks_zero₁₂.mpr ⟨hM, hQ⟩),
    inv_fromBlocks_diag_of_isUnit hM hQ, inv_neg_of_isUnit hP]

private lemma isUnit_primalAugMatrix_iff_blocks [DecidableEq U]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ} :
    IsUnit (primalAugMatrix P M Q) ↔
      IsUnit P ∧ IsUnit (revMultiplierMatrix M) ∧ IsUnit Q := by
  rw [primalAugMatrix_def, submatrix_equiv_isUnit_iff, isUnit_fromBlocks_zero₁₂,
    isUnit_fromBlocks_zero₁₂, IsUnit.neg_iff]

private lemma dualAug_congruence_eq_dualAugLowerBlock_sub [DecidableEq U]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (K : Matrix U (Unit ⊕ X) ℝ)
    (hP : IsUnit P) (hM : IsUnit (revMultiplierMatrix M)) (hQ : IsUnit Q) :
    (fromRows (primalAugW K)ᵀ (-1 : Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ))ᵀ *
        (primalAugMatrix P M Q)⁻¹ *
        fromRows (primalAugW K)ᵀ (-1 : Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ) =
      dualAugLowerBlock (revMultiplierMatrix M)⁻¹ Q⁻¹ -
        (dualAugCouplingBlock K)ᵀ * P⁻¹ * dualAugCouplingBlock K := by
  let e := primalAugIdxEquiv X U W
  let F := fromRows (primalAugW (W := W) K)ᵀ
    (-1 : Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ)
  let F_Q : Matrix (QIdx X U W) (DualAuxIdx X U W) ℝ := fromCols 0 (-1)
  have hF_sub : F.submatrix e.symm id =
      fromRows (dualAugCouplingBlock K) (fromRows dualAugMProj F_Q) := by
    ext ((i | i) | ((i | (i | (i | i))) | ((i | i) | (i | i))))
      ((j | (j | (j | j))) | ((j | j) | (j | j))) <;>
      simp [F, F_Q, dualAugMProj, dualAugCouplingBlock_def, e, primalAugIdxEquiv, primalAugW_def,
        backwardProj_def, Matrix.one_apply, eq_comm]
  have hCongr : Fᵀ * (primalAugMatrix P M Q)⁻¹ * F =
      (F.submatrix e.symm id)ᵀ *
        fromBlocks (-P⁻¹) 0 0 (fromBlocks (revMultiplierMatrix M)⁻¹ 0 0 Q⁻¹) *
        (F.submatrix e.symm id) := by
    rw [primalAugMatrix_inv_eq_of_isUnit hP hM hQ]
    ext a b
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    calc ∑ k, (∑ r, F r a *
          (fromBlocks (-P⁻¹) 0 0
            (fromBlocks (revMultiplierMatrix M)⁻¹ 0 0 Q⁻¹)) (e r) (e k)) * F k b
        = ∑ k, (∑ y, F (e.symm y) a *
            (fromBlocks (-P⁻¹) 0 0
              (fromBlocks (revMultiplierMatrix M)⁻¹ 0 0 Q⁻¹)) y (e k)) * F k b := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← e.sum_comp]; simp [e]
      _ = ∑ z, (∑ y, F (e.symm y) a *
            (fromBlocks (-P⁻¹) 0 0
              (fromBlocks (revMultiplierMatrix M)⁻¹ 0 0 Q⁻¹)) y z) * F (e.symm z) b := by
            rw [← e.sum_comp]; simp [e]
  have hQ_part : F_Qᵀ * Q⁻¹ * F_Q = fromBlocks 0 0 0 Q⁻¹ := by
    rw [show F_Q = fromCols 0 (-1) from rfl, Matrix.transpose_fromCols_mul_mul_fromCols]
    simp
  rw [hCongr, hF_sub, transpose_fromRows, transpose_fromRows, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, add_zero, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, Matrix.mul_neg, Matrix.neg_mul]
  rw [dualAugLowerBlock_def, hQ_part]
  abel

private lemma neg_primalAugMatrix_inv_toBlocks₁₁_eq [DecidableEq U]
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {M Q : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hP : IsUnit P) (hM : IsUnit (revMultiplierMatrix M)) (hQ : IsUnit Q) :
    (-((primalAugMatrix P M Q)⁻¹).toBlocks₁₁) =
      fromBlocks P⁻¹ 0 0 (-((revMultiplierMatrix M)⁻¹).toBlocks₁₁) := by
  rw [primalAugMatrix_inv_eq_of_isUnit hP hM hQ]
  ext (i | i) (j | j) <;> simp [primalAugIdxEquiv, toBlocks₁₁]

private lemma isUnit_of_dualAugSchurLMI_posDef [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ}
    (h : (dualAugSchurLMI P K (revMultiplierMatrix M)⁻¹ Q⁻¹).PosDef) :
    IsUnit (revMultiplierMatrix M) ∧ IsUnit Q := by
  constructor
  · by_contra hM
    have hMinv : (revMultiplierMatrix M)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hM)
    have hdiag := h.diag_pos (i := Sum.inr (Sum.inl (Sum.inr (Sum.inr ()))))
    simp [dualAugSchurLMI_def, dualAugLowerBlock_def, hMinv] at hdiag
  · by_contra hQ
    have hQinv : Q⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (Matrix.isUnit_iff_isUnit_det _).mpr hQ)
    have hdiag := h.diag_pos (i := Sum.inr (Sum.inr (Sum.inl (Sum.inl ()))))
    have hcol : ∀ r, dualAugMProj (X := X) (U := U) (W := W) r
        (Sum.inr (Sum.inl (Sum.inl ()))) = 0 := fun r ↦ by
      rcases r with r | r <;> rfl
    simp [dualAugSchurLMI_def, dualAugLowerBlock_def, hQinv, Matrix.mul_apply, hcol] at hdiag

/-- Exact Schur-complement equivalence for Section 4.2 under `P.PosDef`. -/
theorem isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hQ : Q.IsSymm) (hM : M.IsSymm) (hP : P.PosDef) :
    IsBackwardLMIFeasible Q M P K ∧ (regularityBlock M Q).PosDef ↔
      (dualAugSchurLMI P K (revMultiplierMatrix M)⁻¹ Q⁻¹).PosDef ∧
        (-((revMultiplierMatrix M)⁻¹).toBlocks₁₁).PosDef := by
  rw [isBackwardLMIFeasible_and_regularity_iff_dualAug
    (isHermitian_iff_isSymm.mp hP.isHermitian) hM hQ]
  constructor
  · rintro ⟨h1, h2⟩
    have hAugUnit : IsUnit (primalAugMatrix P M Q) :=
      Matrix.isUnit_of_dual_dualization h1
        (by simpa [Matrix.transpose_fromRows_one_zero_mul_mul] using h2)
    obtain ⟨hPu, hMu, hQu⟩ := isUnit_primalAugMatrix_iff_blocks.mp hAugUnit
    rw [dualAug_congruence_eq_dualAugLowerBlock_sub K hPu hMu hQu] at h1
    rw [neg_primalAugMatrix_inv_toBlocks₁₁_eq hPu hMu hQu,
      Matrix.posDef_fromBlocks_diag_iff] at h2
    refine ⟨?_, h2.2⟩
    rw [dualAugSchurLMI_def, Matrix.fromBlocks_posDef_iff_of_posDef₁₁ hP]
    exact h1
  · rintro ⟨hSchur, hM44⟩
    obtain ⟨hMu, hQu⟩ := isUnit_of_dualAugSchurLMI_posDef hSchur
    have hPu : IsUnit P := hP.isUnit
    rw [dualAug_congruence_eq_dualAugLowerBlock_sub K hPu hMu hQu,
      neg_primalAugMatrix_inv_toBlocks₁₁_eq hPu hMu hQu, Matrix.posDef_fromBlocks_diag_iff]
    rw [dualAugSchurLMI_def, Matrix.fromBlocks_posDef_iff_of_posDef₁₁ hP] at hSchur
    exact ⟨hSchur, hP.inv, hM44⟩

/-- Full Section 4.2 equivalence absorbing `P.PosDef` into the dual Schur-complement LMI
(`main.tex:631`, `main.tex:787-824`). -/
theorem posDef_and_isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hQ : Q.IsSymm) (hM : M.IsSymm) :
    P.PosDef ∧ IsBackwardLMIFeasible Q M P K ∧ (regularityBlock M Q).PosDef ↔
      (dualAugSchurLMI P K (revMultiplierMatrix M)⁻¹ Q⁻¹).PosDef ∧
        (-((revMultiplierMatrix M)⁻¹).toBlocks₁₁).PosDef :=
  ⟨fun ⟨hP, h⟩ ↦ (isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI hQ hM hP).mp h,
    fun h ↦ have hP := dualAugSchurLMI_posDef_to_posDef h.1
      ⟨hP, (isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI hQ hM hP).mpr h⟩⟩

/-- Joint convexity of the dual Schur-complement LMI feasible set in `(P, K, Mtilde, Qtilde)`. -/
theorem convex_dualAugSchurLMI_feasible [DecidableEq U] :
    Convex ℝ {x : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ × Matrix U (Unit ⊕ X) ℝ ×
        Matrix (W ⊕ (U ⊕ X ⊕ Unit)) (W ⊕ (U ⊕ X ⊕ Unit)) ℝ ×
        Matrix (QIdx X U W) (QIdx X U W) ℝ |
      (dualAugSchurLMI x.1 x.2.1 x.2.2.1 x.2.2.2).PosDef ∧
        (-x.2.2.1.toBlocks₁₁).PosDef} := by
  rintro ⟨P₁, K₁, M₁, Q₁⟩ ⟨hS₁, hM₁⟩ ⟨P₂, K₂, M₂, Q₂⟩ ⟨hS₂, hM₂⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine ⟨?_, ?_⟩
  · change (dualAugSchurLMI ((1 - b) • P₁ + b • P₂) ((1 - b) • K₁ + b • K₂)
      ((1 - b) • M₁ + b • M₂) ((1 - b) • Q₁ + b • Q₂)).PosDef
    rw [dualAugSchurLMI_one_sub_smul_add_smul]
    exact Matrix.PosDef.one_sub_smul_add_smul hS₁ hS₂ ⟨hb, by linarith⟩
  · change (-((1 - b) • M₁ + b • M₂).toBlocks₁₁).PosDef
    have hblk : ((1 - b) • M₁ + b • M₂).toBlocks₁₁ =
        (1 - b) • M₁.toBlocks₁₁ + b • M₂.toBlocks₁₁ := by
      ext i j; rfl
    rw [hblk]
    exact Matrix.convex_setOf_neg_posDef hM₁ hM₂ ha hb hab

/-- Adding a nonnegative multiple `ε • 1` preserves `IsMultiplierRelaxation` (`main.tex:826`). -/
theorem isMultiplierRelaxation_add_smul_one {Z : Type*} [DecidableEq U]
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    {M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMultiplierRelaxation g C x_ref u_ref w_ref (M + ε • 1) := by
  refine ⟨?_, fun x u w Δ hΔ hw ↦ ?_⟩
  · rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_one, hM.isSymm.eq]
  · let q := augQVec (x - x_ref) (u - u_ref) (w - w_ref)
    have hqM : 0 ≤ q ⬝ᵥ M *ᵥ q := hM.2 x u w Δ hΔ hw
    have hq1 : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (q i)
    change 0 ≤ q ⬝ᵥ (M + ε • 1) *ᵥ q
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg hqM (mul_nonneg hε hq1)

/-- **Systematic perturbation relaxation (`main.tex:826`)**: if `regularityBlock M Q ≽ 0` and
`IsBackwardLMIFeasible Q M P K`, then adding `ε • 1` to both `M` and `Q` for a sufficiently small
`ε > 0` yields strict regularity `(regularityBlock (M + ε • 1) (Q + ε • 1)).PosDef` while
preserving `IsBackwardLMIFeasible (Q + ε • 1) (M + ε • 1) P K`. -/
theorem exists_posDef_perturbation_of_isBackwardLMIFeasible [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hQ : Q.IsSymm) (hM : M.IsSymm) (hP : P.IsSymm)
    (hreg : (regularityBlock M Q).PosSemidef) (hLMI : IsBackwardLMIFeasible Q M P K) :
    ∃ ε : ℝ, 0 < ε ∧
      (regularityBlock (M + ε • 1) (Q + ε • 1)).PosDef ∧
      IsBackwardLMIFeasible (Q + ε • 1) (M + ε • 1) P K := by
  have hreg_eq : ∀ t : ℝ,
      regularityBlock (M + t • 1) (Q + t • 1) = regularityBlock M Q + t • 1 := fun t ↦ by
    ext (i | i) (j | j) <;>
      simp [regularityBlock_def, toBlocks₂₂, Matrix.one_apply]
  let S₀ : Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ := -backwardLMIKernel Q M P K
  let D : Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ :=
    (2 : ℝ) • ((backwardProj (W := W) K)ᵀ * backwardProj K)
  have hker_eq : ∀ t : ℝ,
      -backwardLMIKernel (Q + t • 1) (M + t • 1) P K = S₀ - t • D := fun t ↦ by
    have h1 : (Q + t • 1) + (M + t • 1) - padValueMatrix P =
        (Q + M - padValueMatrix P) + (2 * t) • 1 := by
      ext i j; simp; ring
    rw [backwardLMIKernel_def, h1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← backwardLMIKernel_def, neg_add, ← sub_eq_add_neg]
    simp only [D, S₀, smul_smul, mul_comm t 2]
  have hS₀_symm : S₀.IsSymm := by
    rw [show S₀ = -backwardLMIKernel Q M P K from rfl, Matrix.IsSymm, transpose_neg]
    congr 1
    refine backwardLMIKernel_isSymm K ?_
    rw [Matrix.IsSymm, transpose_sub, transpose_add, hQ.eq, hM.eq, (padValueMatrix_isSymm hP).eq]
  have hD_symm : D.IsSymm := by
    rw [show D = (2 : ℝ) • ((backwardProj (W := W) K)ᵀ * backwardProj K) from rfl,
      Matrix.IsSymm, transpose_smul, transpose_mul, transpose_transpose]
  have hf_herm : ∀ t : ℝ, (S₀ - t • D).IsHermitian := fun t ↦
    isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, transpose_sub, transpose_smul, hS₀_symm.eq, hD_symm.eq])
  let f : ℝ → selfAdjoint (Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ) :=
    fun t ↦ ⟨S₀ - t • D, isHermitian_iff_isSelfAdjoint.mp (hf_herm t)⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
  have hopen :
      IsOpen (f ⁻¹' {A : selfAdjoint (Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ) |
        (A : Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ).PosDef}) :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf_cont
  have h0 : (0 : ℝ) ∈ f ⁻¹' {A | (A : Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ).PosDef} := by
    simpa [f, S₀] using hLMI.neg_posDef
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨δ / 2, half_pos hδ_pos, ?_, ?_⟩
  · have hε1 : ((δ / 2) • (1 : Matrix (DualAuxIdx X U W) (DualAuxIdx X U W) ℝ)).PosDef :=
      PosDef.one.smul (half_pos hδ_pos)
    rw [hreg_eq, add_comm]
    exact hε1.add_posSemidef hreg
  · rw [isBackwardLMIFeasible_def, hker_eq]
    refine hδ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos

/-- Systematic perturbation relaxation preserving `IsMultiplierRelaxation` alongside strict
regularity and backward-LMI feasibility (`main.tex:826`). -/
theorem exists_posDef_perturbation_of_isBackwardLMIFeasible_and_isMultiplierRelaxation
    {Z : Type*} [DecidableEq U]
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hQ : Q.IsSymm)
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M) (hP : P.IsSymm)
    (hreg : (regularityBlock M Q).PosSemidef) (hLMI : IsBackwardLMIFeasible Q M P K) :
    ∃ ε : ℝ, 0 < ε ∧
      (regularityBlock (M + ε • 1) (Q + ε • 1)).PosDef ∧
      IsBackwardLMIFeasible (Q + ε • 1) (M + ε • 1) P K ∧
      IsMultiplierRelaxation g C x_ref u_ref w_ref (M + ε • 1) := by
  obtain ⟨ε, hε, hregε, hLMIε⟩ :=
    exists_posDef_perturbation_of_isBackwardLMIFeasible hQ hM.isSymm hP hreg hLMI
  exact ⟨ε, hε, hregε, hLMIε, isMultiplierRelaxation_add_smul_one hM hε.le⟩

end DualizationTheorems

end DualizationConvexification

/-! ## Part 3: Nontrivial `Fin 1` Witnesses and Section 4.2 Index Discrepancy Counterexample -/

section WitnessesAndErratum

private def wVec4 (a b c d : ℝ) : QIdx (Fin 1) (Fin 1) (Fin 1) → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (Sum.elim (fun _ ↦ c) (fun _ ↦ d))

private def witnessQ : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ :=
  diagonal (wVec4 1 2 1 1)

private def witnessM : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ :=
  diagonal (wVec4 1 1 1 (-2))

private def witnessP : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  diagonal (Sum.elim (fun _ ↦ 3) (fun _ ↦ 6))

private def witnessK : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ :=
  affineGainMatrix 0 (Matrix.of ![![1]])

private lemma witnessQ_posDef : witnessQ.PosDef :=
  PosDef.diagonal fun i ↦ by rcases i with (_ | i) | (j | k) <;> norm_num [wVec4]

private lemma witnessP_posDef : witnessP.PosDef :=
  PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num

private lemma witnessM_isSymm : witnessM.IsSymm := isSymm_diagonal _

private lemma witnessM_isUnit : IsUnit witnessM := by
  have hdet : IsUnit witnessM.det := by
    rw [witnessM, det_diagonal]
    norm_num [wVec4, Fintype.prod_sum_type]
  exact (Matrix.isUnit_iff_isUnit_det witnessM).mpr hdet

private lemma witness_backwardLMI_negOne :
    backwardLMIKernel witnessQ witnessM witnessP witnessK = -1 := by
  rw [backwardLMIKernel_def]
  ext (i | i) (j | j)
  · rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
      simp [witnessQ, witnessM, witnessP, witnessK, wVec4, Matrix.mul_apply, Fintype.sum_sum_type,
        padValueMatrix_def, backwardProj_def, Matrix.one_apply, Fin.eq_zero] <;> norm_num
  · rcases i with ⟨⟩ | i <;>
      simp [witnessQ, witnessM, witnessP, witnessK, wVec4, Matrix.mul_apply, Fintype.sum_sum_type,
        padValueMatrix_def, backwardProj_def, Matrix.one_apply, Fin.eq_zero]
  · rcases j with ⟨⟩ | j <;>
      simp [witnessQ, witnessM, witnessP, witnessK, wVec4, Matrix.mul_apply, Fintype.sum_sum_type,
        padValueMatrix_def, backwardProj_def, Matrix.one_apply, Fin.eq_zero]
  · simp [witnessQ, witnessM, witnessP, witnessK, wVec4, Matrix.mul_apply, Fintype.sum_sum_type,
      padValueMatrix_def, backwardProj_def, Fin.eq_zero]
    norm_num

private lemma witness_isBackwardLMIFeasible :
    IsBackwardLMIFeasible witnessQ witnessM witnessP witnessK := by
  rw [isBackwardLMIFeasible_def, witness_backwardLMI_negOne, neg_neg]
  exact PosDef.one

private lemma witness_qbar33_posDef : (qbar33 (witnessQ + witnessM)).PosDef := by
  have h : qbar33 (witnessQ + witnessM) = diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp [witnessQ, witnessM, wVec4]; norm_num
  rw [h]; exact PosDef.diagonal fun _ ↦ by norm_num

private lemma witness_regularity_posDef : (regularityBlock witnessM witnessQ).PosDef := by
  rw [regularityBlock_posDef_iff]
  refine ⟨?_, witnessQ_posDef⟩
  have h : (revMultiplierMatrix witnessM).toBlocks₂₂ = 1 := by
    ext (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) <;>
      simp [toBlocks₂₂, witnessM, wVec4, Matrix.one_apply, Fin.eq_zero]
  rw [h]; exact PosDef.one

/-- Nontrivial `Fin 1` witness for Section 4.1 (`simpleCaseSchurLMI`) with `P, Q ≻ 0`,
`qbar33 (Q + M) ≻ 0`, `M ≠ 0`, and `K ≠ 0`. -/
theorem exists_simpleCaseSchurLMI_witness_fin_one :
    ∃ (Q M : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ),
      P.PosDef ∧ Q.PosDef ∧ M.IsSymm ∧ M ≠ 0 ∧ K ≠ 0 ∧ (qbar33 (Q + M)).PosDef ∧
      IsBackwardLMIFeasible Q M P K ∧ (-simpleCaseSchurLMI Q M P K).PosDef := by
  have hMne : witnessM ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h (Sum.inl (Sum.inl ()))) (Sum.inl (Sum.inl ()))
    simp [witnessM, wVec4] at h0
  have hKne : witnessK ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inr 0)
    simp [witnessK] at h0
  exact ⟨witnessQ, witnessM, witnessP, witnessK, witnessP_posDef, witnessQ_posDef,
    witnessM_isSymm, hMne, hKne, witness_qbar33_posDef, witness_isBackwardLMIFeasible,
    (isBackwardLMIFeasible_iff_simpleCaseSchurLMI witness_qbar33_posDef).mp
      witness_isBackwardLMIFeasible⟩

/-- Nontrivial `Fin 1` witness for Section 4.2 (`dualAugSchurLMI`) with `P, Q ≻ 0`,
`regularityBlock M Q ≻ 0`, `M.IsSymm`, `IsUnit M`, `M ≠ 0`, and `K ≠ 0`. -/
theorem exists_dualAugSchurLMI_witness_fin_one :
    ∃ (Q M : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ),
      P.PosDef ∧ Q.PosDef ∧ M.IsSymm ∧ IsUnit M ∧ M ≠ 0 ∧ K ≠ 0 ∧
      (regularityBlock M Q).PosDef ∧ IsBackwardLMIFeasible Q M P K ∧
      (dualAugSchurLMI P K (revMultiplierMatrix M)⁻¹ Q⁻¹).PosDef ∧
      (-((revMultiplierMatrix M)⁻¹).toBlocks₁₁).PosDef := by
  have hMne : witnessM ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h (Sum.inl (Sum.inl ()))) (Sum.inl (Sum.inl ()))
    simp [witnessM, wVec4] at h0
  have hKne : witnessK ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inr 0)
    simp [witnessK] at h0
  obtain ⟨hDual, hM44⟩ := (isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI
    (isHermitian_iff_isSymm.mp witnessQ_posDef.isHermitian) witnessM_isSymm witnessP_posDef).mp
    ⟨witness_isBackwardLMIFeasible, witness_regularity_posDef⟩
  exact ⟨witnessQ, witnessM, witnessP, witnessK, witnessP_posDef, witnessQ_posDef,
    witnessM_isSymm, witnessM_isUnit, hMne, hKne, witness_regularity_posDef,
    witness_isBackwardLMIFeasible, hDual, hM44⟩

/-- Erroneous reversed multiplier matrix replacing entry `(3, 2)` (`M^{23}`) by `M^{24}` when
`W = U`. -/
def revMultiplierMatrixErratum {X U : Type*}
    (M : Matrix (QIdx X U U) (QIdx X U U) ℝ) :
    Matrix (U ⊕ (U ⊕ X ⊕ Unit)) (U ⊕ (U ⊕ X ⊕ Unit)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inl u) =>
        M (Sum.inl (Sum.inr x)) (Sum.inr (Sum.inr u))
    | _, _ => revMultiplierMatrix M i j

/-- Definitional expansion of `revMultiplierMatrixErratum`. -/
theorem revMultiplierMatrixErratum_def {X U : Type*}
    (M : Matrix (QIdx X U U) (QIdx X U U) ℝ) :
    revMultiplierMatrixErratum M = Matrix.of fun i j ↦ match i, j with
      | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inl u) =>
          M (Sum.inl (Sum.inr x)) (Sum.inr (Sum.inr u))
      | _, _ => revMultiplierMatrix M i j := rfl

/-- Erroneous augmented primal matrix with `revMultiplierMatrixErratum` in place of
`revMultiplierMatrix`. -/
def primalAugMatrixErratum {X U : Type*}
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (M Q : Matrix (QIdx X U U) (QIdx X U U) ℝ) :
    Matrix (PrimalDomainIdx X U ⊕ DualAuxIdx X U U)
      (PrimalDomainIdx X U ⊕ DualAuxIdx X U U) ℝ :=
  (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrixErratum M) 0 0 Q)).submatrix
    (primalAugIdxEquiv X U U) (primalAugIdxEquiv X U U)

/-- Definitional expansion of `primalAugMatrixErratum`. -/
theorem primalAugMatrixErratum_def {X U : Type*}
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (M Q : Matrix (QIdx X U U) (QIdx X U U) ℝ) :
    primalAugMatrixErratum P M Q =
      (fromBlocks (-P) 0 0 (fromBlocks (revMultiplierMatrixErratum M) 0 0 Q)).submatrix
        (primalAugIdxEquiv X U U) (primalAugIdxEquiv X U U) := rfl

/-- Counterexample on `X = U = W = Fin 1` showing that replacing entry `(3, 2)` (`M^{23}`) by
`M^{24}` in the primal augmented matrix breaks symmetry of `primalAugMatrixErratum`, breaks
symmetry and negativity of the primal congruence, and breaks equivalence with
`IsBackwardLMIFeasible` even when `P, Q ≻ 0`, `regularityBlock M Q ≻ 0`, `M.IsSymm`, `IsUnit M`,
and `K ≠ 0`. -/
theorem erratum_primalMI_m24 :
    ∃ (Q M : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) (K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ),
      P.PosDef ∧ Q.PosDef ∧ M.IsSymm ∧ IsUnit M ∧ K ≠ 0 ∧ (regularityBlock M Q).PosDef ∧
      IsBackwardLMIFeasible Q M P K ∧ ¬ (primalAugMatrixErratum P M Q).IsSymm ∧
      ¬ ((fromRows (1 : Matrix (PrimalDomainIdx (Fin 1) (Fin 1))
            (PrimalDomainIdx (Fin 1) (Fin 1)) ℝ) (primalAugW K))ᵀ *
          primalAugMatrixErratum P M Q * fromRows 1 (primalAugW K)).IsSymm ∧
      (∃ v : PrimalDomainIdx (Fin 1) (Fin 1) → ℝ,
        0 < v ⬝ᵥ (((fromRows (1 : Matrix (PrimalDomainIdx (Fin 1) (Fin 1))
            (PrimalDomainIdx (Fin 1) (Fin 1)) ℝ) (primalAugW K))ᵀ *
            primalAugMatrixErratum P M Q * fromRows 1 (primalAugW K)) *ᵥ v)) ∧
      ¬ (-((fromRows (1 : Matrix (PrimalDomainIdx (Fin 1) (Fin 1))
            (PrimalDomainIdx (Fin 1) (Fin 1)) ℝ) (primalAugW K))ᵀ *
          primalAugMatrixErratum P M Q *
          fromRows (1 : Matrix (PrimalDomainIdx (Fin 1) (Fin 1))
            (PrimalDomainIdx (Fin 1) (Fin 1)) ℝ) (primalAugW K))).PosDef := by
  let Q : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ := 1
  let P : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := diagonal (Sum.elim (fun _ ↦ 12) (fun _ ↦ 10))
  let K : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ := affineGainMatrix (fun _ ↦ 1) (Matrix.of ![![1]])
  let e24 : QIdx (Fin 1) (Fin 1) (Fin 1) → ℝ := wVec4 0 1 0 0
  let e42 : QIdx (Fin 1) (Fin 1) (Fin 1) → ℝ := wVec4 0 0 0 1
  let M : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ :=
    diagonal (wVec4 1 2 1 (-100)) + (6 : ℝ) • (vecMulVec e24 e42 + vecMulVec e42 e24)
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num
  have hQ : Q.PosDef := PosDef.one
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, transpose_add, (isSymm_diagonal _).eq, transpose_smul, transpose_add,
      transpose_vecMulVec, transpose_vecMulVec, add_comm (vecMulVec e42 e24)]
  have hMunit : IsUnit M := by
    have hdet : IsUnit M.det := by
      let Minv : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ :=
        diagonal (wVec4 1 (100 / 236) 1 (-2 / 236)) +
          (6 / 236 : ℝ) • (vecMulVec e24 e42 + vecMulVec e42 e24)
      have hmul : M * Minv = 1 := by
        ext ((_ | i) | (i | i)) ((_ | j) | (j | j)) <;>
          simp [M, Minv, e24, e42, wVec4, vecMulVec, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, Fin.eq_zero] <;> norm_num
      have hminv : Minv * M = 1 := by
        ext ((_ | i) | (i | i)) ((_ | j) | (j | j)) <;>
          simp [M, Minv, e24, e42, wVec4, vecMulVec, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.one_apply, Fin.eq_zero] <;> norm_num
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact ⟨⟨M, Minv, hmul, hminv⟩, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  have hKne : K ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inl ()); simp [K] at h0
  have hReg : (regularityBlock M Q).PosDef := by
    rw [regularityBlock_posDef_iff]; refine ⟨?_, hQ⟩
    have h22 : (revMultiplierMatrix M).toBlocks₂₂ =
        diagonal (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 1))) := by
      ext (i | (i | ⟨⟩)) (j | (j | ⟨⟩)) <;>
        simp [toBlocks₂₂, M, e24, e42, wVec4, vecMulVec, Fin.eq_zero]
    rw [h22]; exact PosDef.diagonal fun i ↦ by rcases i with _ | _ | ⟨⟩ <;> norm_num
  have hLMI : IsBackwardLMIFeasible Q M P K := by
    rw [isBackwardLMIFeasible_def, posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_neg]; congr 1
      refine backwardLMIKernel_isSymm K ?_
      rw [Matrix.IsSymm, transpose_sub, transpose_add,
        (isHermitian_iff_isSymm.mp hQ.isHermitian).eq, hMsymm.eq,
        (padValueMatrix_isSymm (P := P) (isHermitian_iff_isSymm.mp hP.isHermitian)).eq]
    · simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos]
      let a := v (Sum.inl (Sum.inl ())); let b := v (Sum.inl (Sum.inr 0)); let c := v (Sum.inr 0)
      have hv_split : v = Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (fun _ ↦ c) := by
        ext ((_ | i) | j) <;> simp [a, b, c, Fin.eq_zero]
      have hval : v ⬝ᵥ backwardLMIKernel Q M P K *ᵥ v =
          -(6 * a ^ 2 + 2 * (a - b) ^ 2 + 2 * b ^ 2 + (b - 6 * c) ^ 2 + 63 * c ^ 2) := by
        rw [hv_split, backwardLMIKernel_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose]
        have hproj : backwardProj K *ᵥ Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (fun _ ↦ c) =
            wVec4 a b (a + b) c := by
          rw [backwardProj_mulVec_sumElim]; congr 1; congr 1; ext i
          simp [K, mulVec, dotProduct, Fintype.sum_sum_type, Fin.eq_zero]
        rw [hproj]
        simp [Q, M, P, e24, e42, wVec4, dotProduct, mulVec, Fintype.sum_sum_type,
          padValueMatrix_def, vecMulVec, Matrix.one_apply, Fin.eq_zero]
        ring
      rw [hval]; by_contra hle; push Not at hle
      have ha : a = 0 := by
        nlinarith [sq_nonneg (a - b), sq_nonneg b, sq_nonneg (b - 6 * c), sq_nonneg c]
      have hb : b = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg (a - b), sq_nonneg (b - 6 * c), sq_nonneg c]
      have hc : c = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg (a - b), sq_nonneg b, sq_nonneg (b - 6 * c)]
      apply hv; rw [hv_split, ha, hb, hc]; ext ((_ | i) | j) <;> simp
  let C_err := (fromRows (1 : Matrix (PrimalDomainIdx (Fin 1) (Fin 1))
      (PrimalDomainIdx (Fin 1) (Fin 1)) ℝ) (primalAugW K))ᵀ *
    primalAugMatrixErratum P M Q * fromRows 1 (primalAugW K)
  have hNotSymmMat : ¬ (primalAugMatrixErratum P M Q).IsSymm := by
    intro hsymm
    have h23 := congrFun (congrFun hsymm.eq
      (Sum.inr (Sum.inl (Sum.inl 0)))) (Sum.inr (Sum.inl (Sum.inr (Sum.inl 0))))
    simp [primalAugMatrixErratum_def, primalAugIdxEquiv, revMultiplierMatrixErratum_def,
      revMultiplierMatrix_apply, M, e24, e42, wVec4, vecMulVec] at h23
  have hNotSymmC : ¬ C_err.IsSymm := by
    intro hsymm
    have hxy := congrFun (congrFun hsymm.eq (Sum.inl (Sum.inl ()))) (Sum.inl (Sum.inr 0))
    simp [C_err, primalAugMatrixErratum_def, primalAugIdxEquiv, revMultiplierMatrixErratum_def,
      revMultiplierMatrix_apply, primalAugW_def, backwardProj_def, Matrix.mul_apply,
      Fintype.sum_sum_type, Q, P, K, M, e24, e42, wVec4, vecMulVec, Matrix.one_apply,
      Fin.eq_zero] at hxy
  let vx : PrimalDomainIdx (Fin 1) (Fin 1) → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
  have hPos : 0 < vx ⬝ᵥ C_err *ᵥ vx := by
    have hval : vx ⬝ᵥ C_err *ᵥ vx = 1 := by
      simp [C_err, vx, primalAugMatrixErratum_def, primalAugIdxEquiv,
        revMultiplierMatrixErratum_def, revMultiplierMatrix_apply, primalAugW_def, backwardProj_def,
        dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_sum_type, Q, P, K, M, e24, e42, wVec4,
        vecMulVec, Matrix.one_apply, Fin.eq_zero]
      norm_num
    linarith
  have hNotNegPosDef : ¬ (-C_err).PosDef := fun hneg ↦ by
    have hlt := hneg.dotProduct_mulVec_pos (x := vx) (fun h0 ↦ by
      have hv0 := congrFun h0 (Sum.inl (Sum.inr 0)); simp [vx] at hv0)
    simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos] at hlt
    linarith
  exact ⟨Q, M, P, K, hP, hQ, hMsymm, hMunit, hKne, hReg, hLMI, hNotSymmMat, hNotSymmC,
    ⟨vx, hPos⟩, hNotNegPosDef⟩

end WitnessesAndErratum

end

end Papers.arxiv_2205_12632
