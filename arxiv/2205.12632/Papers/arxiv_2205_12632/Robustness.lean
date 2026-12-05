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
public import PaperLib.Optimization.Conic.SProcedure

import Mathlib.Data.Fintype.BigOperators

/-!
# Robust DDP: Backward-Pass LMI, Schur Complement, and Robustness Guarantee

Formalization of Section 3 of *Robust Differential Dynamic Programming* (`arXiv:2205.12632`):
block padding and backward LMI (`padValueMatrix`, `qbar44`, `backwardProj`, `backwardLMIKernel`,
`IsBackwardLMIFeasible`, `IsBackwardLMIFeasible.neg_qbar44_posDef`), Schur elimination and
unboundedness (`forall_exists_lt_quadQApprox_of_not_neg_qbar44_posSemidef`,
`schurDisturbanceMat`, `schurControlMat`, `optimalAffineGain`, `worstCaseDisturbance`),
robustness step, Algorithm 1 forward rollout, and trace objective (`robustnessStep`,
`robustnessDDP_upper_bound`, `nominalForwardState`, `nominalForwardCost`,
`backwardTraceObjective`), and a `Fin 1` coupled witness. Standard Lean axioms only.
-/

@[expose] public section

namespace Papers.arxiv_2205_12632

noncomputable section

open Matrix
open scoped BigOperators

/-! ## Part 1: Block Padding, Backward Projection, and Backward LMI -/

section BackwardLMI

variable {X U W Z : Type*}

/-- Embed `(Unit ⊕ X)` matrix `P` into `QIdx X U W = (Unit ⊕ X) ⊕ (U ⊕ W)` by zero-padding. -/
def padValueMatrix (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) : Matrix (QIdx X U W) (QIdx X U W) ℝ :=
  fromBlocks P (0 : Matrix (Unit ⊕ X) (U ⊕ W) ℝ) 0 0

/-- Definitional expansion of `padValueMatrix`. -/
theorem padValueMatrix_def (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) :
    padValueMatrix (U := U) (W := W) P =
      fromBlocks P (0 : Matrix (Unit ⊕ X) (U ⊕ W) ℝ) 0 0 := rfl

@[simp, grind =] theorem padValueMatrix_inl_inl (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (i j : Unit ⊕ X) : padValueMatrix (U := U) (W := W) P (Sum.inl i) (Sum.inl j) = P i j := rfl
@[simp, grind =] theorem padValueMatrix_inl_inr (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (i : Unit ⊕ X) (j : U ⊕ W) :
    padValueMatrix (U := U) (W := W) P (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem padValueMatrix_inr_inl (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (i : U ⊕ W) (j : Unit ⊕ X) :
    padValueMatrix (U := U) (W := W) P (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp, grind =] theorem padValueMatrix_inr_inr (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (i j : U ⊕ W) : padValueMatrix (U := U) (W := W) P (Sum.inr i) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem padValueMatrix_zero :
    padValueMatrix (X := X) (U := U) (W := W) 0 = 0 := by ext (i | i) (j | j) <;> rfl

/-- Symmetry preservation for `padValueMatrix`. -/
theorem padValueMatrix_isSymm {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} (hP : P.IsSymm) :
    (padValueMatrix (U := U) (W := W) P).IsSymm := by ext (i | i) (j | j) <;> simp [hP.apply]

/-- Bottom-right `W × W` disturbance block `Qbar^{44}` of a `QIdx X U W` matrix `Qbar`. -/
def qbar44 (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) : Matrix W W ℝ := Qbar.toBlocks₂₂.toBlocks₂₂

/-- Definitional expansion of `qbar44`. -/
theorem qbar44_def (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar44 Qbar = Qbar.toBlocks₂₂.toBlocks₂₂ := rfl

@[simp, grind =] theorem qbar44_apply (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) (i j : W) :
    qbar44 Qbar i j = Qbar (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) := rfl
@[simp, grind =] theorem qbar44_zero : qbar44 (0 : Matrix (QIdx X U W) (QIdx X U W) ℝ) = 0 := rfl
@[simp, grind =] theorem qbar44_padValueMatrix (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) :
    qbar44 (padValueMatrix (U := U) (W := W) P) = 0 := rfl
theorem qbar44_add (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar44 (Q₁ + Q₂) = qbar44 Q₁ + qbar44 Q₂ := rfl
theorem qbar44_sub (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    qbar44 (Q₁ - Q₂) = qbar44 Q₁ - qbar44 Q₂ := rfl

/-- Symmetry preservation for `qbar44`. -/
theorem qbar44_isSymm {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hQ : Qbar.IsSymm) :
    (qbar44 Qbar).IsSymm := by ext i j; exact hQ.apply (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))

section QuadArithmetic

variable [Fintype X] [Fintype U] [Fintype W]

/-- Additivity of `quadQApprox` in the matrix argument. -/
theorem quadQApprox_add (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref w : W → ℝ) :
    quadQApprox (Q₁ + Q₂) x_ref u_ref w_ref x u w =
      quadQApprox Q₁ x_ref u_ref w_ref x u w + quadQApprox Q₂ x_ref u_ref w_ref x u w := by
  simp only [quadQApprox_def, add_mulVec, dotProduct_add]

/-- Subtraction linearity of `quadQApprox` in the matrix argument. -/
theorem quadQApprox_sub (Q₁ Q₂ : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref w : W → ℝ) :
    quadQApprox (Q₁ - Q₂) x_ref u_ref w_ref x u w =
      quadQApprox Q₁ x_ref u_ref w_ref x u w - quadQApprox Q₂ x_ref u_ref w_ref x u w := by
  simp only [quadQApprox_def, sub_mulVec, dotProduct_sub]

/-- Evaluating `quadQApprox` on `padValueMatrix P` recovers `quadVApprox P`. -/
@[simp, grind =] theorem quadQApprox_padValueMatrix (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
    (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref w : W → ℝ) :
    quadQApprox (padValueMatrix (U := U) (W := W) P) x_ref u_ref w_ref x u w =
      quadVApprox P x_ref x := by
  rw [quadQApprox_def, quadVApprox_def, augQVec_def]
  simp only [padValueMatrix_def, fromBlocks_mulVec, add_zero, zero_mulVec,
    sumElim_dotProduct_sumElim, dotProduct_zero]; rfl

end QuadArithmetic

section ProjAndKernel

variable [DecidableEq X] [DecidableEq W]

/-- Congruence matrix mapping `((1, δx), δw)` to `(1, δx, K (1, δx), δw)` (`main.tex:506-511`). -/
def backwardProj (K : Matrix U (Unit ⊕ X) ℝ) : Matrix (QIdx X U W) ((Unit ⊕ X) ⊕ W) ℝ :=
  fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0 (fromRows K 0) (fromRows 0 1)

/-- Definitional expansion of `backwardProj`. -/
theorem backwardProj_def (K : Matrix U (Unit ⊕ X) ℝ) :
    backwardProj (W := W) K =
      fromBlocks (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) 0 (fromRows K 0) (fromRows 0 1) := rfl

@[simp, grind =] theorem backwardProj_inl_inl (K : Matrix U (Unit ⊕ X) ℝ) (i j : Unit ⊕ X) :
    backwardProj (W := W) K (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [backwardProj_def, Matrix.one_apply]
@[simp, grind =] theorem backwardProj_inl_inr (K : Matrix U (Unit ⊕ X) ℝ) (i : Unit ⊕ X)
    (j : W) : backwardProj (W := W) K (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem backwardProj_inr_inl_inl (K : Matrix U (Unit ⊕ X) ℝ) (i : U)
    (j : Unit ⊕ X) : backwardProj (W := W) K (Sum.inr (Sum.inl i)) (Sum.inl j) = K i j := rfl
@[simp, grind =] theorem backwardProj_inr_inl_inr (K : Matrix U (Unit ⊕ X) ℝ) (i : U) (j : W) :
    backwardProj (W := W) K (Sum.inr (Sum.inl i)) (Sum.inr j) = 0 := rfl
@[simp, grind =] theorem backwardProj_inr_inr_inl (K : Matrix U (Unit ⊕ X) ℝ) (i : W)
    (j : Unit ⊕ X) : backwardProj (W := W) K (Sum.inr (Sum.inr i)) (Sum.inl j) = 0 := rfl
@[simp, grind =] theorem backwardProj_inr_inr_inr (K : Matrix U (Unit ⊕ X) ℝ) (i j : W) :
    backwardProj (W := W) K (Sum.inr (Sum.inr i)) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [backwardProj_def, Matrix.one_apply]

/-- Action of `backwardProj K` on any block vector `Sum.elim v dw`. -/
theorem backwardProj_mulVec_sumElim [Fintype X] [Fintype W] (K : Matrix U (Unit ⊕ X) ℝ)
    (v : Unit ⊕ X → ℝ) (dw : W → ℝ) :
    backwardProj K *ᵥ Sum.elim v dw = Sum.elim v (Sum.elim (K *ᵥ v) dw) := by
  ext (i | (j | k)) <;> simp [backwardProj_def, fromBlocks_mulVec, fromRows_mulVec]

/-- Action of `backwardProj K` on `Sum.elim (augStateVec dx) dw` produces `augQVec`. -/
theorem backwardProj_mulVec_augStateVec [Fintype X] [Fintype W] (K : Matrix U (Unit ⊕ X) ℝ)
    (dx : X → ℝ) (dw : W → ℝ) :
    backwardProj K *ᵥ Sum.elim (augStateVec dx) dw = augQVec dx (K *ᵥ augStateVec dx) dw := by
  rw [backwardProj_mulVec_sumElim, augStateVec_def, augQVec_def]

variable [Fintype X] [Fintype U] [Fintype W]

/-- Matrix kernel of the backward-pass matrix inequality in `(1, δx, δw)`. -/
def backwardLMIKernel (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    Matrix ((Unit ⊕ X) ⊕ W) ((Unit ⊕ X) ⊕ W) ℝ :=
  (backwardProj K)ᵀ * (Q + M - padValueMatrix P) * backwardProj K

/-- Definitional expansion of `backwardLMIKernel`. -/
theorem backwardLMIKernel_def (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    backwardLMIKernel Q M P K =
      (backwardProj K)ᵀ * (Q + M - padValueMatrix P) * backwardProj K := rfl

/-- Symmetry inheritance for `backwardLMIKernel`. -/
theorem backwardLMIKernel_isSymm {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} (K : Matrix U (Unit ⊕ X) ℝ)
    (hSymm : (Q + M - padValueMatrix P).IsSymm) : (backwardLMIKernel Q M P K).IsSymm := by
  rw [backwardLMIKernel_def, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    hSymm.eq, Matrix.mul_assoc]

/-- Quadratic-form expansion of `backwardLMIKernel` along `affinePolicy u_ref x_ref K x`. -/
theorem dotProduct_backwardLMIKernel_mulVec (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ)
    (x_ref x : X → ℝ) (u_ref : U → ℝ) (w_ref w : W → ℝ) :
    Sum.elim (augStateVec (x - x_ref)) (w - w_ref) ⬝ᵥ
        backwardLMIKernel Q M P K *ᵥ Sum.elim (augStateVec (x - x_ref)) (w - w_ref) =
      quadQApprox Q x_ref u_ref w_ref x (affinePolicy u_ref x_ref K x) w +
        quadQApprox M x_ref u_ref w_ref x (affinePolicy u_ref x_ref K x) w -
        quadVApprox P x_ref x := by
  rw [backwardLMIKernel_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    backwardProj_mulVec_augStateVec, ← affinePolicy_sub_ref u_ref x_ref K x]
  change quadQApprox (Q + M - padValueMatrix P) x_ref u_ref w_ref x
    (affinePolicy u_ref x_ref K x) w = _
  rw [quadQApprox_sub, quadQApprox_add, quadQApprox_padValueMatrix]

/-- Feasibility predicate for the backward-pass matrix inequality (`backwardLMIKernel ≺ 0`). -/
def IsBackwardLMIFeasible (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) : Prop :=
  (-backwardLMIKernel Q M P K).PosDef

/-- Definitional expansion of `IsBackwardLMIFeasible`. -/
theorem isBackwardLMIFeasible_def (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    IsBackwardLMIFeasible Q M P K ↔ (-backwardLMIKernel Q M P K).PosDef := Iff.rfl

/-- Positive definiteness of `-backwardLMIKernel Q M P K` from `IsBackwardLMIFeasible`. -/
theorem IsBackwardLMIFeasible.neg_posDef {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    (h : IsBackwardLMIFeasible Q M P K) : (-backwardLMIKernel Q M P K).PosDef := h

/-- Bottom-right disturbance-block negative definiteness `-(qbar44 (Q + M)) ≻ 0` implied by
`IsBackwardLMIFeasible Q M P K` (`main.tex:490,512`). -/
theorem IsBackwardLMIFeasible.neg_qbar44_posDef {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    (h : IsBackwardLMIFeasible Q M P K) : (-qbar44 (Q + M)).PosDef := by
  have hsub : (-backwardLMIKernel Q M P K).submatrix Sum.inr Sum.inr = -qbar44 (Q + M) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.neg_apply, backwardLMIKernel_def, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_sum_type, backwardProj_inl_inr,
      backwardProj_inr_inl_inr, backwardProj_inr_inr_inr, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, ite_mul, one_mul, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, padValueMatrix_inr_inr, sub_zero,
      qbar44_apply]
  exact hsub ▸ h.neg_posDef.submatrix Sum.inr_injective

end ProjAndKernel

end BackwardLMI

/-! ## Part 2: Section 3 Schur-Complement Derivation and Worst-Case Disturbance -/

section SchurDerivation

variable {X U W : Type*}

private lemma toBlocks₂₁_eq_transpose_toBlocks₁₂ {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hSymm : Qbar.IsSymm) :
    (Qbar.submatrix (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₂₁ =
      (Qbar.submatrix (Equiv.sumAssoc (Unit ⊕ X) U W)
        (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₁₂ᵀ := by
  ext i j; exact (hSymm.apply _ _).symm

private lemma backwardProj_submatrix_sumAssoc [DecidableEq X] [DecidableEq W]
    (K : Matrix U (Unit ⊕ X) ℝ) :
    (backwardProj (W := W) K).submatrix (Equiv.sumAssoc (Unit ⊕ X) U W) id =
      fromBlocks (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K) 0 0 1 := by
  ext ((i | i) | i) (j | j) <;> simp [backwardProj_def, Matrix.one_apply]

section SchurDefs

variable [Fintype W] [DecidableEq W]

/-- Schur complement of `Qbar` with respect to the disturbance block `qbar44 Qbar`. -/
def schurDisturbanceMat (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    Matrix ((Unit ⊕ X) ⊕ U) ((Unit ⊕ X) ⊕ U) ℝ :=
  let Qassoc := Qbar.submatrix (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)
  Qassoc.toBlocks₁₁ - Qassoc.toBlocks₁₂ * (qbar44 Qbar)⁻¹ * Qassoc.toBlocks₁₂ᵀ

/-- Definitional expansion of `schurDisturbanceMat`. -/
theorem schurDisturbanceMat_def (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    schurDisturbanceMat Qbar =
      let Qassoc := Qbar.submatrix (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)
      Qassoc.toBlocks₁₁ - Qassoc.toBlocks₁₂ * (qbar44 Qbar)⁻¹ * Qassoc.toBlocks₁₂ᵀ := rfl

/-- Subtracting `padValueMatrix P` shifts `schurDisturbanceMat` only by `fromBlocks P 0 0 0`. -/
theorem schurDisturbanceMat_sub_padValueMatrix (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) :
    schurDisturbanceMat (Qbar - padValueMatrix P) =
      schurDisturbanceMat Qbar - fromBlocks P (0 : Matrix (Unit ⊕ X) U ℝ) 0 0 := by
  rw [schurDisturbanceMat_def, schurDisturbanceMat_def, qbar44_sub, qbar44_padValueMatrix, sub_zero]
  dsimp only
  have h11 : ((Qbar - padValueMatrix P).submatrix (Equiv.sumAssoc (Unit ⊕ X) U W)
      (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₁₁ = (Qbar.submatrix
      (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₁₁ -
      fromBlocks P (0 : Matrix (Unit ⊕ X) U ℝ) 0 0 := by ext (i | i) (j | j) <;> simp [toBlocks₁₁]
  have h12 : ((Qbar - padValueMatrix P).submatrix (Equiv.sumAssoc (Unit ⊕ X) U W)
      (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₁₂ = (Qbar.submatrix
      (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₁₂ := by
    ext (i | i) j <;> simp [toBlocks₁₂]
  rw [h11, h12]; abel

end SchurDefs

private lemma sumElim_dotProduct_fromBlocks_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (v : m → ℝ) (w : n → ℝ) :
    Sum.elim v w ⬝ᵥ fromBlocks A B C D *ᵥ Sum.elim v w =
      v ⬝ᵥ A *ᵥ v + v ⬝ᵥ B *ᵥ w + w ⬝ᵥ C *ᵥ v + w ⬝ᵥ D *ᵥ w := by
  simp only [fromBlocks_mulVec, sumElim_dotProduct_sumElim, dotProduct_add]
  have hv : Sum.elim v w ∘ Sum.inl = v := rfl; have hw : Sum.elim v w ∘ Sum.inr = w := rfl
  rw [hv, hw]; ring

section SchurControlDefs

variable [Fintype W] [DecidableEq W]

/-- Symmetry preservation for `schurDisturbanceMat`. -/
theorem schurDisturbanceMat_isSymm {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hSymm : Qbar.IsSymm) : (schurDisturbanceMat Qbar).IsSymm := by
  let Qassoc := Qbar.submatrix (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)
  have h11 : Qassoc.toBlocks₁₁.IsSymm := by ext i j; exact hSymm.apply _ _
  have hDinv : (qbar44 Qbar)⁻¹ᵀ = (qbar44 Qbar)⁻¹ := by
    rw [transpose_nonsing_inv, (qbar44_isSymm hSymm).eq]
  rw [schurDisturbanceMat_def]; dsimp only
  rw [Matrix.IsSymm, transpose_sub, h11.eq, transpose_mul, transpose_mul, transpose_transpose,
    hDinv, Matrix.mul_assoc]

/-- Control Hessian block `Qbar^{33} - Qbar^{34} (Qbar^{44})^{-1} Qbar^{43}` (`main.tex:393`). -/
def schurControlMat (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) : Matrix U U ℝ :=
  (schurDisturbanceMat Qbar).toBlocks₂₂

/-- Definitional expansion of `schurControlMat`. -/
theorem schurControlMat_def (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    schurControlMat Qbar = (schurDisturbanceMat Qbar).toBlocks₂₂ := rfl

/-- Entrywise evaluation of `schurControlMat`. -/
@[simp, grind =] theorem schurControlMat_apply (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (i j : U) : schurControlMat Qbar i j = schurDisturbanceMat Qbar (Sum.inr i) (Sum.inr j) := rfl

/-- Symmetry preservation for `schurControlMat`. -/
theorem schurControlMat_isSymm {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hSymm : Qbar.IsSymm) : (schurControlMat Qbar).IsSymm := by
  ext i j; exact (schurDisturbanceMat_isSymm hSymm).apply (Sum.inr i) (Sum.inr j)

/-- Optimal affine control gain `K = -(S₂₂)⁻¹ S₂₁` from analytical minimization over `δu`
(`main.tex:393-404`). -/
def optimalAffineGain [Fintype U] [DecidableEq U]
    (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) : Matrix U (Unit ⊕ X) ℝ :=
  -(schurControlMat Qbar)⁻¹ * (schurDisturbanceMat Qbar).toBlocks₂₁

/-- Definitional expansion of `optimalAffineGain`. -/
theorem optimalAffineGain_def [Fintype U] [DecidableEq U]
    (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ) :
    optimalAffineGain Qbar =
      -(schurControlMat Qbar)⁻¹ * (schurDisturbanceMat Qbar).toBlocks₂₁ := rfl

end SchurControlDefs

section UnboundedDisturbance

variable [Fintype X] [Fintype U] [Fintype W]

/-- If `qbar44 Qbar` is not negative semidefinite, `quadQApprox Qbar` is unbounded above in `w`
(`main.tex:332`). -/
theorem forall_exists_lt_quadQApprox_of_not_neg_qbar44_posSemidef
    {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hSymm : Qbar.IsSymm)
    (hnot : ¬ (-qbar44 Qbar).PosSemidef) (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref : W → ℝ)
    (B : ℝ) : ∃ w : W → ℝ, B < quadQApprox Qbar x_ref u_ref w_ref x u w := by
  have hHerm : (-qbar44 Qbar).IsHermitian := by
    rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_neg, (qbar44_isSymm hSymm).eq]
  obtain ⟨d, hd⟩ : ∃ d : W → ℝ, d ⬝ᵥ (-qbar44 Qbar) *ᵥ d < 0 := by
    by_contra hall; push Not at hall
    exact hnot (posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun d ↦ by simpa using hall d⟩)
  have ha : 0 < d ⬝ᵥ qbar44 Qbar *ᵥ d := by simpa [neg_mulVec, dotProduct_neg] using hd
  let e := Equiv.sumAssoc (Unit ⊕ X) U W; let Qassoc := Qbar.submatrix e e
  let A := Qassoc.toBlocks₁₁; let C := Qassoc.toBlocks₁₂; let D := qbar44 Qbar
  let v := Sum.elim (augStateVec (x - x_ref)) (u - u_ref)
  have hQassoc : Qassoc = fromBlocks A C Cᵀ D :=
    (toBlocks₂₁_eq_transpose_toBlocks₁₂ hSymm) ▸ (fromBlocks_toBlocks Qassoc).symm
  let a : ℝ := d ⬝ᵥ D *ᵥ d; let b : ℝ := v ⬝ᵥ C *ᵥ d + d ⬝ᵥ Cᵀ *ᵥ v; let c : ℝ := v ⬝ᵥ A *ᵥ v
  let t : ℝ := max 1 ((|b| + |c| + |B| + 1) / a)
  refine ⟨w_ref + t • d, ?_⟩
  have hquad : quadQApprox Qbar x_ref u_ref w_ref x u (w_ref + t • d) =
      a * t ^ 2 + b * t + c := by
    have hQ_vec : augQVec (x - x_ref) (u - u_ref) ((w_ref + t • d) - w_ref) =
        (Sum.elim v (t • d)) ∘ e.symm := by
      ext ((_ | i) | (j | k)) <;> simp [v, e, add_sub_cancel_left]
    rw [quadQApprox_def, hQ_vec]
    have hreassoc : ((Sum.elim v (t • d)) ∘ e.symm) ⬝ᵥ Qbar *ᵥ ((Sum.elim v (t • d)) ∘ e.symm) =
        Sum.elim v (t • d) ⬝ᵥ Qassoc *ᵥ Sum.elim v (t • d) := by
      simp only [dotProduct, mulVec, Qassoc, submatrix_apply]
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.sum_comp]; simp
    rw [hreassoc, hQassoc, sumElim_dotProduct_fromBlocks_mulVec]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    dsimp only [a, b, c]; ring
  rw [hquad]
  have hat : |b| + |c| + |B| + 1 ≤ a * t := by
    simpa [mul_comm] using (div_le_iff₀ ha).mp (le_max_right (1 : ℝ) ((|b| + |c| + |B| + 1) / a))
  have hsq : a * t + b ≤ t * (a * t + b) :=
    le_mul_of_one_le_left (by linarith [neg_abs_le b, abs_nonneg c, abs_nonneg B]) (le_max_left _ _)
  have hquad_ge : t * (a * t + b) = a * t ^ 2 + b * t := by ring
  linarith [neg_abs_le b, neg_abs_le c, le_abs_self B]

end UnboundedDisturbance

section SchurTheorems

variable [Fintype X] [Fintype U] [Fintype W] [DecidableEq W]

/-- Approximate worst-case disturbance `\widetilde{Δ}(δx, δu)` maximizing the quadratic form
over `δw` when `qbar44 Qbar ≺ 0` (`main.tex:337-345`). -/
def worstCaseDisturbance (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (dx : X → ℝ) (du : U → ℝ) : W → ℝ :=
  -(qbar44 Qbar)⁻¹ *ᵥ ((Qbar.submatrix (Equiv.sumAssoc (Unit ⊕ X) U W)
    (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₂₁ *ᵥ Sum.elim (augStateVec dx) du)

/-- Definitional expansion of `worstCaseDisturbance`. -/
theorem worstCaseDisturbance_def (Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (dx : X → ℝ) (du : U → ℝ) :
    worstCaseDisturbance Qbar dx du = -(qbar44 Qbar)⁻¹ *ᵥ ((Qbar.submatrix
      (Equiv.sumAssoc (Unit ⊕ X) U W) (Equiv.sumAssoc (Unit ⊕ X) U W)).toBlocks₂₁ *ᵥ
        Sum.elim (augStateVec dx) du) := rfl

private lemma mul_eq_submatrix_mul_submatrix {m n α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix m β ℝ) (B : Matrix β n ℝ) :
    A * B = A.submatrix id e * B.submatrix e id := by
  ext i j; simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  exact (e.sum_comp fun b ↦ A i b * B b j).symm

/-- Completing-the-square identity for `quadQApprox` around `worstCaseDisturbance`. -/
theorem quadQApprox_eq_schurDisturbance_add_worstCaseDisturbance
    {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hSymm : Qbar.IsSymm)
    (h44 : (-qbar44 Qbar).PosDef) (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref w : W → ℝ) :
    quadQApprox Qbar x_ref u_ref w_ref x u w =
      Sum.elim (augStateVec (x - x_ref)) (u - u_ref) ⬝ᵥ
          schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref)) (u - u_ref) +
        ((w - w_ref) - worstCaseDisturbance Qbar (x - x_ref) (u - u_ref)) ⬝ᵥ
          qbar44 Qbar *ᵥ ((w - w_ref) - worstCaseDisturbance Qbar (x - x_ref) (u - u_ref)) := by
  let e := Equiv.sumAssoc (Unit ⊕ X) U W; let Qassoc := Qbar.submatrix e e
  let A := Qassoc.toBlocks₁₁; let B := Qassoc.toBlocks₁₂; let D := qbar44 Qbar
  let v := Sum.elim (augStateVec (x - x_ref)) (u - u_ref)
  let dw := w - w_ref; let dwStar := worstCaseDisturbance Qbar (x - x_ref) (u - u_ref)
  have hB21 : Qassoc.toBlocks₂₁ = Bᵀ := toBlocks₂₁_eq_transpose_toBlocks₁₂ hSymm
  have hQassoc : Qassoc = fromBlocks A B Bᵀ D := hB21 ▸ (fromBlocks_toBlocks Qassoc).symm
  have hquad_reassoc : quadQApprox Qbar x_ref u_ref w_ref x u w =
      Sum.elim v dw ⬝ᵥ Qassoc *ᵥ Sum.elim v dw := by
    have hQ_vec : augQVec (x - x_ref) (u - u_ref) (w - w_ref) = (Sum.elim v dw) ∘ e.symm := by
      ext ((_ | i) | (j | k)) <;> rfl
    rw [quadQApprox_def, hQ_vec]; simp only [dotProduct, mulVec, Qassoc, submatrix_apply]
    rw [← e.sum_comp]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.sum_comp]; simp
  let _ : Invertible D := ((isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
    h44.det_pos.ne' (by rw [Matrix.det_neg, h0, mul_zero]))).invertible
  have hD_mul_dwStar : D *ᵥ dwStar = -(Bᵀ *ᵥ v) := by
    dsimp only [dwStar, D, B, Qassoc]
    rw [worstCaseDisturbance_def, neg_mulVec, mulVec_neg, neg_inj, mulVec_mulVec,
      Matrix.mul_inv_of_invertible, one_mulVec, hB21]
  have hcross1 : dw ⬝ᵥ D *ᵥ dwStar = -(v ⬝ᵥ B *ᵥ dw) := by
    rw [hD_mul_dwStar, dotProduct_neg, dotProduct_comm, ← vecMul_transpose Bᵀ v,
      transpose_transpose, ← dotProduct_mulVec]
  have hcross2 : dwStar ⬝ᵥ D *ᵥ dw = -(dw ⬝ᵥ Bᵀ *ᵥ v) := by
    have hDsymm : Dᵀ = D := (qbar44_isSymm hSymm).eq
    rw [dotProduct_mulVec, show dwStar ᵥ* D = dwStar ᵥ* Dᵀ by rw [hDsymm], vecMul_transpose,
      hD_mul_dwStar, neg_dotProduct, dotProduct_comm]
  have hself : dwStar ⬝ᵥ D *ᵥ dwStar = v ⬝ᵥ (B * D⁻¹ * Bᵀ) *ᵥ v := by
    have h1 : dwStar = -(D⁻¹ *ᵥ (Bᵀ *ᵥ v)) := by
      dsimp only [dwStar, D, B, Qassoc]; rw [worstCaseDisturbance_def, neg_mulVec, hB21]
    rw [hD_mul_dwStar, dotProduct_neg, dotProduct_comm, ← vecMul_transpose Bᵀ v,
      transpose_transpose, ← dotProduct_mulVec v B, h1, mulVec_neg, dotProduct_neg, neg_neg,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad_reassoc, hQassoc, sumElim_dotProduct_fromBlocks_mulVec, schurDisturbanceMat_def]
  change v ⬝ᵥ A *ᵥ v + v ⬝ᵥ B *ᵥ dw + dw ⬝ᵥ Bᵀ *ᵥ v + dw ⬝ᵥ D *ᵥ dw =
    v ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ v + (dw - dwStar) ⬝ᵥ D *ᵥ (dw - dwStar)
  simp only [sub_mulVec, sub_dotProduct, dotProduct_sub, mulVec_sub, hcross1, hcross2, hself]; ring

/-- Worst-case quadratic upper bound over `w` in terms of `schurDisturbanceMat Qbar`. -/
theorem quadQApprox_le_schurDisturbance {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hSymm : Qbar.IsSymm) (h44 : (-qbar44 Qbar).PosDef)
    (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref w : W → ℝ) :
    quadQApprox Qbar x_ref u_ref w_ref x u w ≤
      Sum.elim (augStateVec (x - x_ref)) (u - u_ref) ⬝ᵥ
        schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref)) (u - u_ref) := by
  rw [quadQApprox_eq_schurDisturbance_add_worstCaseDisturbance hSymm h44 x_ref x u_ref u w_ref w]
  have hneg : 0 ≤
      ((w - w_ref) - worstCaseDisturbance Qbar (x - x_ref) (u - u_ref)) ⬝ᵥ (-qbar44 Qbar) *ᵥ
        ((w - w_ref) - worstCaseDisturbance Qbar (x - x_ref) (u - u_ref)) := by
    simpa only [star_trivial] using h44.posSemidef.dotProduct_mulVec_nonneg _
  rw [neg_mulVec, dotProduct_neg, neg_nonneg] at hneg; linarith

/-- Attainment of `quadQApprox_le_schurDisturbance` at `w_ref + worstCaseDisturbance ...`. -/
theorem quadQApprox_worstCaseDisturbance_eq {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    (hSymm : Qbar.IsSymm) (h44 : (-qbar44 Qbar).PosDef)
    (x_ref x : X → ℝ) (u_ref u : U → ℝ) (w_ref : W → ℝ) :
    quadQApprox Qbar x_ref u_ref w_ref x u
        (w_ref + worstCaseDisturbance Qbar (x - x_ref) (u - u_ref)) =
      Sum.elim (augStateVec (x - x_ref)) (u - u_ref) ⬝ᵥ
        schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref)) (u - u_ref) := by
  rw [quadQApprox_eq_schurDisturbance_add_worstCaseDisturbance hSymm h44]
  simp [add_sub_cancel_left]

/-- Completing-the-square identity for `schurDisturbanceMat Qbar` in `u - u_ref` around
`optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)` (`main.tex:393-404`). -/
theorem schurDisturbance_eq_min_add_optimalAffineGain [DecidableEq U]
    {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hSymm : Qbar.IsSymm)
    (h33 : (schurControlMat Qbar).PosDef) (x_ref x : X → ℝ) (u_ref u : U → ℝ) :
    Sum.elim (augStateVec (x - x_ref)) (u - u_ref) ⬝ᵥ
        schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref)) (u - u_ref) =
      Sum.elim (augStateVec (x - x_ref))
          (optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) ⬝ᵥ
        schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref))
          (optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) +
        ((u - u_ref) - optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) ⬝ᵥ
          schurControlMat Qbar *ᵥ
            ((u - u_ref) - optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) := by
  let S := schurDisturbanceMat Qbar
  let S₁₁ := S.toBlocks₁₁; let S₁₂ := S.toBlocks₁₂; let S₂₂ := schurControlMat Qbar
  let v := augStateVec (x - x_ref); let du := u - u_ref; let duStar := optimalAffineGain Qbar *ᵥ v
  have hSsymm : S.IsSymm := schurDisturbanceMat_isSymm hSymm
  have hS21 : S.toBlocks₂₁ = S₁₂ᵀ := by ext i j; exact (hSsymm.apply _ _).symm
  have hS : S = fromBlocks S₁₁ S₁₂ S₁₂ᵀ S₂₂ := hS21 ▸ (fromBlocks_toBlocks S).symm
  let _ : Invertible S₂₂ := h33.isUnit.invertible
  have hS22_mul : S₂₂ *ᵥ duStar = -(S₁₂ᵀ *ᵥ v) := by
    dsimp only [duStar, S₂₂]
    rw [optimalAffineGain_def, Matrix.neg_mul, neg_mulVec, mulVec_neg, neg_inj, mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul, hS21]
  have hcross1 : du ⬝ᵥ S₂₂ *ᵥ duStar = -(du ⬝ᵥ S₁₂ᵀ *ᵥ v) := by rw [hS22_mul, dotProduct_neg]
  have hcross2 : duStar ⬝ᵥ S₂₂ *ᵥ du = -(v ⬝ᵥ S₁₂ *ᵥ du) := by
    rw [dotProduct_mulVec, show duStar ᵥ* S₂₂ = duStar ᵥ* S₂₂ᵀ by
        rw [(schurControlMat_isSymm hSymm).eq], vecMul_transpose, hS22_mul, neg_dotProduct,
      ← vecMul_transpose S₁₂ᵀ v, transpose_transpose, ← dotProduct_mulVec]
  have hself1 : duStar ⬝ᵥ S₂₂ *ᵥ duStar = -(duStar ⬝ᵥ S₁₂ᵀ *ᵥ v) := by rw [hS22_mul, dotProduct_neg]
  have hself2 : duStar ⬝ᵥ S₂₂ *ᵥ duStar = -(v ⬝ᵥ S₁₂ *ᵥ duStar) := by
    rw [hself1, dotProduct_comm, ← vecMul_transpose S₁₂ᵀ v, transpose_transpose,
      ← dotProduct_mulVec]
  change Sum.elim v du ⬝ᵥ S *ᵥ Sum.elim v du =
    Sum.elim v duStar ⬝ᵥ S *ᵥ Sum.elim v duStar + (du - duStar) ⬝ᵥ S₂₂ *ᵥ (du - duStar)
  rw [hS, sumElim_dotProduct_fromBlocks_mulVec, sumElim_dotProduct_fromBlocks_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, hcross1, hcross2]
  linarith [hself1, hself2]

/-- Analytical minimization bound over `u`: `schurDisturbanceMat Qbar` attains its minimum at
`optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)` (`main.tex:393-404`). -/
theorem schurDisturbance_le_of_optimalAffineGain [DecidableEq U]
    {Qbar : Matrix (QIdx X U W) (QIdx X U W) ℝ} (hSymm : Qbar.IsSymm)
    (h33 : (schurControlMat Qbar).PosDef) (x_ref x : X → ℝ) (u_ref u : U → ℝ) :
    Sum.elim (augStateVec (x - x_ref))
          (optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) ⬝ᵥ
        schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref))
          (optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) ≤
      Sum.elim (augStateVec (x - x_ref)) (u - u_ref) ⬝ᵥ
        schurDisturbanceMat Qbar *ᵥ Sum.elim (augStateVec (x - x_ref)) (u - u_ref) := by
  rw [schurDisturbance_eq_min_add_optimalAffineGain hSymm h33 x_ref x u_ref u]
  have hpos : 0 ≤ ((u - u_ref) - optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) ⬝ᵥ
      schurControlMat Qbar *ᵥ
        ((u - u_ref) - optimalAffineGain Qbar *ᵥ augStateVec (x - x_ref)) := by
    simpa only [star_trivial] using h33.posSemidef.dotProduct_mulVec_nonneg _
  linarith

private lemma transpose_fromRows_one_mul_optimalGain {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (S : Matrix (m ⊕ n) (m ⊕ n) ℝ)
    (h21 : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ) (h22symm : S.toBlocks₂₂.IsSymm)
    (h22 : S.toBlocks₂₂.PosDef) :
    let K := -S.toBlocks₂₂⁻¹ * S.toBlocks₂₁
    (fromRows (1 : Matrix m m ℝ) K)ᵀ * S * fromRows (1 : Matrix m m ℝ) K =
      S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₁₂ᵀ := by
  intro K
  let _ : Invertible S.toBlocks₂₂ := h22.isUnit.invertible
  have hKT : Kᵀ = -S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ := by
    dsimp only [K]
    rw [Matrix.neg_mul, transpose_neg, transpose_mul, transpose_nonsing_inv, h22symm.eq,
      h21, transpose_transpose, Matrix.neg_mul]
  have hKT22 : (1 : Matrix m m ℝ) * S.toBlocks₁₂ + Kᵀ * S.toBlocks₂₂ = 0 := by
    rw [Matrix.one_mul, hKT, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.inv_mul_of_invertible, Matrix.mul_one, add_neg_cancel]
  have hS : S = fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
    (fromBlocks_toBlocks S).symm
  conv_lhs => rw [hS]
  rw [transpose_fromRows, transpose_one, fromCols_mul_fromBlocks, hKT22,
    fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero, hKT, h21]
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]

private lemma isBackwardLMIFeasible_iff_schur_aux [DecidableEq X]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hSymm : (Q + M - padValueMatrix P).IsSymm)
    (h44 : (-qbar44 (Q + M)).PosDef) :
    IsBackwardLMIFeasible Q M P K ↔
      (-((fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)ᵀ *
          schurDisturbanceMat (Q + M - padValueMatrix P) *
          fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)).PosDef := by
  let e := Equiv.sumAssoc (Unit ⊕ X) U W
  let R := Q + M - padValueMatrix P; let Rassoc := R.submatrix e e
  let F := fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K
  have hProj : (backwardProj (W := W) K).submatrix e id = fromBlocks F 0 0 1 :=
    backwardProj_submatrix_sumAssoc K
  have hKernel_eq : backwardLMIKernel Q M P K =
      (fromBlocks F 0 0 1)ᵀ * Rassoc * fromBlocks F 0 0 1 := by
    rw [backwardLMIKernel_def]
    change (backwardProj (W := W) K)ᵀ * R * backwardProj (W := W) K = _
    rw [Matrix.mul_assoc, mul_eq_submatrix_mul_submatrix e R (backwardProj (W := W) K), hProj,
      ← Matrix.mul_assoc,
      mul_eq_submatrix_mul_submatrix e (backwardProj (W := W) K)ᵀ (R.submatrix id e),
      ← transpose_submatrix, hProj, submatrix_submatrix]; rfl
  let A := Rassoc.toBlocks₁₁; let B := Rassoc.toBlocks₁₂
  have hRassoc : Rassoc = fromBlocks A B Bᵀ (qbar44 (Q + M)) := by
    have h21 : Rassoc.toBlocks₂₁ = Bᵀ := toBlocks₂₁_eq_transpose_toBlocks₁₂ hSymm
    have h22 : Rassoc.toBlocks₂₂ = qbar44 (Q + M) := by
      ext i j; simp [Rassoc, R, submatrix_apply, toBlocks₂₂, qbar44_apply, e]
    rw [← h21, ← h22]; exact (fromBlocks_toBlocks Rassoc).symm
  have hBlocks : (fromBlocks F (0 : Matrix ((Unit ⊕ X) ⊕ U) W ℝ) 0 1)ᵀ * Rassoc *
      fromBlocks F (0 : Matrix ((Unit ⊕ X) ⊕ U) W ℝ) 0 1 =
      fromBlocks (Fᵀ * A * F) (Fᵀ * B) (Fᵀ * B)ᵀ (-(-qbar44 (Q + M))) := by
    conv_lhs => rw [hRassoc]
    simp only [fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
      neg_neg, transpose_mul, transpose_transpose]
  rw [isBackwardLMIFeasible_def, hKernel_eq, hBlocks,
    neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ h44]
  have hInv : (-qbar44 (Q + M))⁻¹ = -(qbar44 (Q + M))⁻¹ := by
    let _ : Invertible (-qbar44 (Q + M)) := h44.isUnit.invertible
    have hmul : qbar44 (Q + M) * -(-qbar44 (Q + M))⁻¹ = 1 := by
      simpa [Matrix.neg_mul, Matrix.mul_neg] using Matrix.mul_inv_of_invertible (-qbar44 (Q + M))
    simpa using (congrArg (- ·) (Matrix.inv_eq_right_inv hmul)).symm
  have hSchur : Fᵀ * A * F + (Fᵀ * B) * (-qbar44 (Q + M))⁻¹ * (Fᵀ * B)ᵀ =
      Fᵀ * schurDisturbanceMat R * F := by
    rw [hInv, schurDisturbanceMat_def, show qbar44 R = qbar44 (Q + M) by simp [R, qbar44_sub]]
    dsimp only [A, B, Rassoc, e]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
      transpose_mul, transpose_transpose, Matrix.mul_assoc, sub_eq_add_neg]
  rw [hSchur]

/-- Substituting the analytical optimal affine gain `optimalAffineGain (Q + M)` into the
Schur-complement inequality yields `IsBackwardLMIFeasible Q M P (optimalAffineGain (Q + M))`
(`main.tex:393-404`, `main.tex:457-513`). -/
theorem isBackwardLMIFeasible_optimalAffineGain [DecidableEq X] [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    (hSymm : (Q + M - padValueMatrix P).IsSymm) (h44 : (-qbar44 (Q + M)).PosDef)
    (h33 : (schurControlMat (Q + M)).PosDef)
    (hSchur : (-((fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ)
        (optimalAffineGain (Q + M)))ᵀ * schurDisturbanceMat (Q + M) *
        fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)) - P)).PosDef) :
    IsBackwardLMIFeasible Q M P (optimalAffineGain (Q + M)) := by
  let R := Q + M - padValueMatrix P
  let S_R := schurDisturbanceMat R
  let S := schurDisturbanceMat (Q + M)
  have hsub : S_R = S - fromBlocks P (0 : Matrix (Unit ⊕ X) U ℝ) 0 0 :=
    schurDisturbanceMat_sub_padValueMatrix (Q + M) P
  have hSR_symm : S_R.IsSymm := schurDisturbanceMat_isSymm hSymm
  have hSR_21 : S_R.toBlocks₂₁ = S_R.toBlocks₁₂ᵀ := by
    ext i j; exact (hSR_symm.apply _ _).symm
  have h11 : S_R.toBlocks₁₁ = S.toBlocks₁₁ - P := by
    ext i j; simp [hsub, toBlocks₁₁]
  have h12 : S_R.toBlocks₁₂ = S.toBlocks₁₂ := by
    ext i j; simp [hsub, toBlocks₁₂]
  have h21 : S_R.toBlocks₂₁ = S.toBlocks₂₁ := by
    ext i j; simp [hsub, toBlocks₂₁]
  have h22 : S_R.toBlocks₂₂ = S.toBlocks₂₂ := by
    ext i j; simp [hsub, toBlocks₂₂]
  have hS_21 : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by rw [← h21, ← h12, hSR_21]
  have hSR_22symm : S_R.toBlocks₂₂.IsSymm := by
    ext i j; exact hSR_symm.apply (Sum.inr i) (Sum.inr j)
  have hS_22symm : S.toBlocks₂₂.IsSymm := h22 ▸ hSR_22symm
  have hS_22 : S.toBlocks₂₂.PosDef := h33
  have hSR_22 : S_R.toBlocks₂₂.PosDef := h22 ▸ hS_22
  have hK : optimalAffineGain R = optimalAffineGain (Q + M) := by
    rw [optimalAffineGain_def, optimalAffineGain_def, schurControlMat_def, schurControlMat_def,
      ← h21, ← h22]
  have hLHS := transpose_fromRows_one_mul_optimalGain S_R hSR_21 hSR_22symm hSR_22
  have hRHS := transpose_fromRows_one_mul_optimalGain S hS_21 hS_22symm hS_22
  change (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain R))ᵀ * S_R *
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain R) =
    S_R.toBlocks₁₁ - S_R.toBlocks₁₂ * S_R.toBlocks₂₂⁻¹ * S_R.toBlocks₁₂ᵀ at hLHS
  change (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)))ᵀ * S *
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)) =
    S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₁₂ᵀ at hRHS
  rw [hK] at hLHS
  have hEq : (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)))ᵀ * S_R *
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)) =
    (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)))ᵀ * S *
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)) - P := by
    rw [hLHS, hRHS, h11, h12, h22]; abel
  rw [isBackwardLMIFeasible_iff_schur_aux hSymm h44]
  change (-((fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)))ᵀ * S_R *
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (optimalAffineGain (Q + M)))).PosDef
  rw [hEq]
  exact hSchur

/-- Block Schur-complement equivalence for the backward-pass LMI (`main.tex:457-513`). -/
theorem isBackwardLMIFeasible_iff_schur_disturbance [DecidableEq X]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hSymm : (Q + M - padValueMatrix P).IsSymm)
    (h44 : (-qbar44 (Q + M)).PosDef) :
    IsBackwardLMIFeasible Q M P K ↔
      (-((fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)ᵀ *
          schurDisturbanceMat (Q + M - padValueMatrix P) *
          fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)).PosDef :=
  isBackwardLMIFeasible_iff_schur_aux hSymm h44

/-- Explicit `P`-subtraction identity for the Schur-eliminated backward-pass matrix
(`main.tex:408-455`). -/
theorem transpose_fromRows_one_mul_schurDisturbanceMat_sub
    [DecidableEq X] (Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ)
    (P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) (K : Matrix U (Unit ⊕ X) ℝ) :
    (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)ᵀ *
        schurDisturbanceMat (Q + M - padValueMatrix P) *
        fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K =
      (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)ᵀ *
          schurDisturbanceMat (Q + M) *
          fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K - P := by
  rw [schurDisturbanceMat_sub_padValueMatrix, Matrix.mul_sub, Matrix.sub_mul]
  have hP : (fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)ᵀ *
      fromBlocks P (0 : Matrix (Unit ⊕ X) U ℝ) 0 0 *
      fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K = P := by
    ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hP]

/-- Direct Schur-complement equivalence with explicit `P` subtraction (`main.tex:457-513`). -/
theorem isBackwardLMIFeasible_iff_schur_sub [DecidableEq X]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hSymm : (Q + M - padValueMatrix P).IsSymm)
    (h44 : (-qbar44 (Q + M)).PosDef) :
    IsBackwardLMIFeasible Q M P K ↔
      (-((fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K)ᵀ *
          schurDisturbanceMat (Q + M) *
          fromRows (1 : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) K - P)).PosDef := by
  rw [isBackwardLMIFeasible_iff_schur_disturbance hSymm h44,
    transpose_fromRows_one_mul_schurDisturbanceMat_sub]

end SchurTheorems

end SchurDerivation

/-! ## Part 3: Robustness Step and Finite-Horizon Upper Bounds -/

section TailAndPolicy

variable {X U W Z : Type*}

/-- Pointwise bound relating `tailCost` for any uncertainty realization `Δ` to `policyValue`. -/
theorem tailCost_le_policyValue {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)}
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {f₀ : (X → ℝ) → (U → ℝ) → ℝ}
    {V_T : (X → ℝ) → ℝ} {C : (Z → ℝ) → Set (W → ℝ)} (hwp : IsWellPosed g C)
    (π : ℕ → (X → ℝ) → (U → ℝ)) (Δ : ℕ → admissibleUncertainties C) (t N : ℕ) (x : X → ℝ) :
    (tailCost f g f₀ V_T C hwp π Δ t N x : EReal) ≤ policyValue f g f₀ V_T C hwp π t N x := by
  induction N generalizing t x with
  | zero => simp
  | succ N ih =>
    rw [tailCost_succ, policyValue_succ, EReal.coe_add]
    exact add_le_add_right (le_trans (ih (t + 1) _) (le_iSup (fun δ ↦ policyValue f g f₀ V_T C hwp π
      (t + 1) N (f x (π t x) (solvedDisturbance g C hwp x (π t x) δ))) (Δ t))) _

end TailAndPolicy

section RobustnessTheorems

section SProcedureBounds

variable {X U W Z : Type*} [Fintype X] [Fintype U] [Fintype W]
  {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}

/-- $\mathcal{S}$-procedure / Lagrangian relaxation upper bound over unconstrained disturbance
deviations `dw` (`\eqref{eq:worstCaseQ}`--`\eqref{eq:constrainedBellman}`, `main.tex:268-303`). -/
theorem sProcedure_iSup_quadQApprox_le (hwp : IsWellPosed g C)
    (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) {M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M) (x : X → ℝ) (u : U → ℝ) :
    (⨆ δ : admissibleUncertainties C,
        (quadQApprox Q x_ref u_ref w_ref x u (solvedDisturbance g C hwp x u δ) : EReal)) ≤
      ⨆ dw : W → ℝ, (quadQApprox (Q + M) x_ref u_ref w_ref x u dw : EReal) := by
  refine iSup_le fun δ ↦ ?_
  let w := solvedDisturbance g C hwp x u δ
  have hle : quadQApprox Q x_ref u_ref w_ref x u w ≤
      quadQApprox (Q + M) x_ref u_ref w_ref x u w := by
    rw [quadQApprox_add]
    linarith [hM.solvedDisturbance_nonneg hwp x u δ]
  exact le_trans (EReal.coe_le_coe_iff.mpr hle)
    (le_iSup (fun dw : W → ℝ ↦ (quadQApprox (Q + M) x_ref u_ref w_ref x u dw : EReal)) w)

/-- Generator-cone variant of `sProcedure_iSup_quadQApprox_le` for
`M ∈ conicMultiplierCone s M_gen`. -/
theorem sProcedure_iSup_quadQApprox_le_of_mem_conicMultiplierCone {ι : Type*}
    (hwp : IsWellPosed g C) (Q : Matrix (QIdx X U W) (QIdx X U W) ℝ) {s : Finset ι}
    {M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ} {M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    (hgen : ∀ i ∈ s, IsMultiplierRelaxation g C x_ref u_ref w_ref (M_gen i))
    (hM : M ∈ conicMultiplierCone s M_gen) (x : X → ℝ) (u : U → ℝ) :
    (⨆ δ : admissibleUncertainties C,
        (quadQApprox Q x_ref u_ref w_ref x u (solvedDisturbance g C hwp x u δ) : EReal)) ≤
      ⨆ dw : W → ℝ, (quadQApprox (Q + M) x_ref u_ref w_ref x u dw : EReal) :=
  sProcedure_iSup_quadQApprox_le hwp Q
    (isMultiplierRelaxation_of_mem_conicMultiplierCone hgen hM) x u

end SProcedureBounds

variable {X U W Z : Type*} [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq W]
variable {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)}
  {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)}
  {f₀ : (X → ℝ) → (U → ℝ) → ℝ} {V_T : (X → ℝ) → ℝ} {C : (Z → ℝ) → Set (W → ℝ)}

/-- Pointwise strict inequality implied by `IsBackwardLMIFeasible`. -/
theorem quadQApprox_add_lt_quadVApprox_of_backwardLMI
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    (hLMI : IsBackwardLMIFeasible Q M P K)
    (x_ref x : X → ℝ) (u_ref : U → ℝ) (w_ref w : W → ℝ) :
    quadQApprox Q x_ref u_ref w_ref x (affinePolicy u_ref x_ref K x) w +
      quadQApprox M x_ref u_ref w_ref x (affinePolicy u_ref x_ref K x) w <
      quadVApprox P x_ref x := by
  let v : (Unit ⊕ X) ⊕ W → ℝ := Sum.elim (augStateVec (x - x_ref)) (w - w_ref)
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h (Sum.inl (Sum.inl ()))
  have hpos : 0 < v ⬝ᵥ (-backwardLMIKernel Q M P K) *ᵥ v := by
    simpa only [star_trivial] using hLMI.neg_posDef.dotProduct_mulVec_pos hv
  rw [neg_mulVec, dotProduct_neg, neg_pos, dotProduct_backwardLMIKernel_mulVec] at hpos; linarith

private lemma iSup_solvedDisturbance_le_quadVApprox_sub (hwp : IsWellPosed g C)
    {V_next : (X → ℝ) → ℝ} {val : (X → ℝ) → EReal}
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    (hval : ∀ y, val y ≤ (V_next y : EReal))
    (hQ : ∀ x u w, f₀ x u + V_next (f x u w) ≤ quadQApprox Q x_ref u_ref w_ref x u w)
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M)
    (hLMI : IsBackwardLMIFeasible Q M P K) (x : X → ℝ) :
    (f₀ x (affinePolicy u_ref x_ref K x) : EReal) + ⨆ δ : admissibleUncertainties C,
        val (f x (affinePolicy u_ref x_ref K x)
          (solvedDisturbance g C hwp x (affinePolicy u_ref x_ref K x) δ)) ≤
      (quadVApprox P x_ref x : EReal) := by
  let u := affinePolicy u_ref x_ref K x
  have hsup : (⨆ δ : admissibleUncertainties C, val (f x u (solvedDisturbance g C hwp x u δ))) ≤
      ((quadVApprox P x_ref x - f₀ x u : ℝ) : EReal) := iSup_le fun δ ↦ by
    have := hQ x u (solvedDisturbance g C hwp x u δ)
    have := hM.solvedDisturbance_nonneg hwp x u δ
    have := quadQApprox_add_lt_quadVApprox_of_backwardLMI hLMI x_ref x u_ref w_ref
      (solvedDisturbance g C hwp x u δ)
    exact le_trans (hval _) (EReal.coe_le_coe_iff.mpr (by linarith))
  refine le_trans (add_le_add_right hsup (f₀ x u : EReal)) ?_
  rw [← EReal.coe_add, add_sub_cancel]

/-- One-step backward-pass upper bound on `policyValue`. -/
theorem policyValue_step_le_quadVApprox (hwp : IsWellPosed g C) {π : ℕ → (X → ℝ) → (U → ℝ)}
    {t N : ℕ} {V_next : (X → ℝ) → ℝ} {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ} (hπt : π t = affinePolicy u_ref x_ref K)
    (hV_next : ∀ y, policyValue f g f₀ V_T C hwp π (t + 1) N y ≤ (V_next y : EReal))
    (hQ : ∀ x u w, f₀ x u + V_next (f x u w) ≤ quadQApprox Q x_ref u_ref w_ref x u w)
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M)
    (hLMI : IsBackwardLMIFeasible Q M P K) (x : X → ℝ) :
    policyValue f g f₀ V_T C hwp π t (N + 1) x ≤ (quadVApprox P x_ref x : EReal) := by
  rw [policyValue_succ, hπt]
  exact iSup_solvedDisturbance_le_quadVApprox_sub hwp hV_next hQ hM hLMI x

/-- **Robustness step (`thm:robustnessStep`, `main.tex:544-563`)**:
`quadVApprox P x_ref` upper-bounds `optimalValue ... (N + 1)`. -/
theorem robustnessStep (hwp : IsWellPosed g C) {N : ℕ} {V_next : (X → ℝ) → ℝ}
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    (hV_next : ∀ y, optimalValue f g f₀ V_T C hwp N y ≤ (V_next y : EReal))
    (hQ : ∀ x u w, f₀ x u + V_next (f x u w) ≤ quadQApprox Q x_ref u_ref w_ref x u w)
    (hM : IsMultiplierRelaxation g C x_ref u_ref w_ref M)
    (hLMI : IsBackwardLMIFeasible Q M P K) (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp (N + 1) x ≤ (quadVApprox P x_ref x : EReal) := by
  rw [optimalValue_succ]
  exact iInf_le_of_le (affinePolicy u_ref x_ref K x)
    (iSup_solvedDisturbance_le_quadVApprox_sub hwp hV_next hQ hM hLMI x)

/-- Generator-cone variant of `robustnessStep` for `M ∈ conicMultiplierCone s M_gen`. -/
theorem robustnessStep_of_mem_conicMultiplierCone {ι : Type*} (hwp : IsWellPosed g C)
    {N : ℕ} {V_next : (X → ℝ) → ℝ} {s : Finset ι}
    {M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ} {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {K : Matrix U (Unit ⊕ X) ℝ}
    {x_ref : X → ℝ} {u_ref : U → ℝ} {w_ref : W → ℝ}
    (hV_next : ∀ y, optimalValue f g f₀ V_T C hwp N y ≤ (V_next y : EReal))
    (hQ : ∀ x u w, f₀ x u + V_next (f x u w) ≤ quadQApprox Q x_ref u_ref w_ref x u w)
    (hgen : ∀ i ∈ s, IsMultiplierRelaxation g C x_ref u_ref w_ref (M_gen i))
    (hM : M ∈ conicMultiplierCone s M_gen) (hLMI : IsBackwardLMIFeasible Q M P K) (x : X → ℝ) :
    optimalValue f g f₀ V_T C hwp (N + 1) x ≤ (quadVApprox P x_ref x : EReal) :=
  robustnessStep hwp hV_next hQ (isMultiplierRelaxation_of_mem_conicMultiplierCone hgen hM) hLMI x

/-- **Finite-horizon Robust DDP upper bound (`cor:robustnessDDP`, `main.tex:569-575`)**. -/
theorem robustnessDDP_upper_bound (hwp : IsWellPosed g C) (T : ℕ)
    {P : ℕ → Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {x_ref : ℕ → (X → ℝ)}
    {u_ref : ℕ → (U → ℝ)} {w_ref : ℕ → (W → ℝ)}
    {Q M : ℕ → Matrix (QIdx X U W) (QIdx X U W) ℝ} {K : ℕ → Matrix U (Unit ⊕ X) ℝ}
    (hV_T : ∀ x, V_T x ≤ quadVApprox (P T) (x_ref T) x)
    (hQ : ∀ t < T, ∀ x u w, f₀ x u + quadVApprox (P (t + 1)) (x_ref (t + 1)) (f x u w) ≤
      quadQApprox (Q t) (x_ref t) (u_ref t) (w_ref t) x u w)
    (hM : ∀ t < T, IsMultiplierRelaxation g C (x_ref t) (u_ref t) (w_ref t) (M t))
    (hLMI : ∀ t < T, IsBackwardLMIFeasible (Q t) (M t) (P t) (K t)) :
    let π : ℕ → (X → ℝ) → (U → ℝ) := fun t ↦ affinePolicy (u_ref t) (x_ref t) (K t)
    ∀ t ≤ T, ∀ x : X → ℝ,
      optimalValue f g f₀ V_T C hwp (T - t) x ≤ policyValue f g f₀ V_T C hwp π t (T - t) x ∧
        policyValue f g f₀ V_T C hwp π t (T - t) x ≤ (quadVApprox (P t) (x_ref t) x : EReal) := by
  let π : ℕ → (X → ℝ) → (U → ℝ) := fun t ↦ affinePolicy (u_ref t) (x_ref t) (K t)
  have hback : ∀ k ≤ T, ∀ x : X → ℝ,
      policyValue f g f₀ V_T C hwp π (T - k) k x ≤
        (quadVApprox (P (T - k)) (x_ref (T - k)) x : EReal) := by
    intro k hk
    induction k with
    | zero => intro x; simpa using EReal.coe_le_coe_iff.mpr (hV_T x)
    | succ k ih =>
      intro x; have ht : T - (k + 1) < T := by omega
      have hsucc : T - (k + 1) + 1 = T - k := by omega
      refine policyValue_step_le_quadVApprox hwp (t := T - (k + 1)) rfl
        (fun y ↦ by rw [hsucc]; exact ih (Nat.le_of_succ_le hk) y)
        (fun x' u' w' ↦ by simpa only [hsucc] using hQ _ ht x' u' w') (hM _ ht) (hLMI _ ht) x
  dsimp only; intro t ht x
  refine ⟨optimalValue_le_policyValue f g f₀ V_T C hwp π t (T - t) x, ?_⟩
  simpa [show T - (T - t) = t by omega] using hback (T - t) (Nat.sub_le T t) x

/-- Generator-cone variant of `robustnessDDP_upper_bound`. -/
theorem robustnessDDP_upper_bound_of_mem_conicMultiplierCone {ι : Type*}
    (hwp : IsWellPosed g C) (T : ℕ) {s : Finset ι}
    {M_gen : ι → Matrix (QIdx X U W) (QIdx X U W) ℝ}
    {P : ℕ → Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {x_ref : ℕ → (X → ℝ)}
    {u_ref : ℕ → (U → ℝ)} {w_ref : ℕ → (W → ℝ)}
    {Q M : ℕ → Matrix (QIdx X U W) (QIdx X U W) ℝ} {K : ℕ → Matrix U (Unit ⊕ X) ℝ}
    (hV_T : ∀ x, V_T x ≤ quadVApprox (P T) (x_ref T) x)
    (hQ : ∀ t < T, ∀ x u w, f₀ x u + quadVApprox (P (t + 1)) (x_ref (t + 1)) (f x u w) ≤
      quadQApprox (Q t) (x_ref t) (u_ref t) (w_ref t) x u w)
    (hgen : ∀ t < T, ∀ i ∈ s, IsMultiplierRelaxation g C (x_ref t) (u_ref t) (w_ref t) (M_gen i))
    (hM : ∀ t < T, M t ∈ conicMultiplierCone s M_gen)
    (hLMI : ∀ t < T, IsBackwardLMIFeasible (Q t) (M t) (P t) (K t)) :
    let π : ℕ → (X → ℝ) → (U → ℝ) := fun t ↦ affinePolicy (u_ref t) (x_ref t) (K t)
    ∀ t ≤ T, ∀ x : X → ℝ,
      optimalValue f g f₀ V_T C hwp (T - t) x ≤ policyValue f g f₀ V_T C hwp π t (T - t) x ∧
        policyValue f g f₀ V_T C hwp π t (T - t) x ≤ (quadVApprox (P t) (x_ref t) x : EReal) :=
  robustnessDDP_upper_bound hwp T hV_T hQ
    (fun t ht ↦ isMultiplierRelaxation_of_mem_conicMultiplierCone (hgen t ht) (hM t ht)) hLMI

/-- Real-valued upper bound on `closedLoopCost` for any admissible uncertainty sequence `Δ`. -/
theorem closedLoopCost_le_quadVApprox (hwp : IsWellPosed g C) (T : ℕ)
    {P : ℕ → Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {x_ref : ℕ → (X → ℝ)}
    {u_ref : ℕ → (U → ℝ)} {w_ref : ℕ → (W → ℝ)}
    {Q M : ℕ → Matrix (QIdx X U W) (QIdx X U W) ℝ} {K : ℕ → Matrix U (Unit ⊕ X) ℝ}
    (hV_T : ∀ x, V_T x ≤ quadVApprox (P T) (x_ref T) x)
    (hQ : ∀ t < T, ∀ x u w, f₀ x u + quadVApprox (P (t + 1)) (x_ref (t + 1)) (f x u w) ≤
      quadQApprox (Q t) (x_ref t) (u_ref t) (w_ref t) x u w)
    (hM : ∀ t < T, IsMultiplierRelaxation g C (x_ref t) (u_ref t) (w_ref t) (M t))
    (hLMI : ∀ t < T, IsBackwardLMIFeasible (Q t) (M t) (P t) (K t))
    (Δ : ℕ → admissibleUncertainties C) (x₀ : X → ℝ) :
    closedLoopCost f g f₀ V_T C hwp (fun t ↦ affinePolicy (u_ref t) (x_ref t) (K t)) Δ T x₀ ≤
      quadVApprox (P 0) (x_ref 0) x₀ := by
  let π : ℕ → (X → ℝ) → (U → ℝ) := fun t ↦ affinePolicy (u_ref t) (x_ref t) (K t)
  have hpol := (robustnessDDP_upper_bound hwp T hV_T hQ hM hLMI 0 (Nat.zero_le T) x₀).2
  rw [Nat.sub_zero] at hpol
  have htail := tailCost_le_policyValue (f := f) (f₀ := f₀) (V_T := V_T) hwp π Δ 0 T x₀
  rw [tailCost_zero_eq_closedLoopCost] at htail; exact EReal.coe_le_coe_iff.mp (le_trans htail hpol)

end RobustnessTheorems

section AlgorithmOne

variable {X U W Z : Type*} [Fintype X]

/-- Nominal forward rollout `x_t` with `w_t = 0` (`alg:1`, `main.tex:227-233,532-537`). -/
def nominalForwardState (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)) (u_ref : ℕ → U → ℝ)
    (x_ref : ℕ → X → ℝ) (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (x₀ : X → ℝ) : ℕ → X → ℝ
  | 0 => x₀
  | t + 1 =>
    let x := nominalForwardState f u_ref x_ref K x₀ t
    f x (affinePolicy (u_ref t) (x_ref t) (K t) x) 0

/-- Initial state of `nominalForwardState` at `t = 0`. -/
@[simp, grind =] theorem nominalForwardState_zero (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ) (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (x₀ : X → ℝ) :
    nominalForwardState f u_ref x_ref K x₀ 0 = x₀ := rfl

/-- One-step transition of `nominalForwardState` at `t + 1`. -/
@[simp, grind =] theorem nominalForwardState_succ (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ) (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (x₀ : X → ℝ)
    (t : ℕ) :
    nominalForwardState f u_ref x_ref K x₀ (t + 1) =
      f (nominalForwardState f u_ref x_ref K x₀ t)
        (affinePolicy (u_ref t) (x_ref t) (K t) (nominalForwardState f u_ref x_ref K x₀ t)) 0 :=
  rfl

/-- Under `IsWellPosed g C` and `∀ z, 0 ∈ C z`, `nominalForwardState` equals `closedLoopState`
under zero uncertainty. -/
theorem nominalForwardState_eq_closedLoopState_zero
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    (hwp : IsWellPosed g C) (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)) (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ)
    (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (x₀ : X → ℝ) (t : ℕ) :
    nominalForwardState f u_ref x_ref K x₀ t =
      closedLoopState f g C hwp (fun k ↦ affinePolicy (u_ref k) (x_ref k) (K k))
        (fun _ ↦ ⟨0, zero_mem_admissibleUncertainties hC0⟩) x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [nominalForwardState_succ, closedLoopState_succ, ih, solvedDisturbance_zero hwp _ _ _ rfl]

/-- Finite-horizon nominal rollout cost with `w_t = 0` (`alg:1`, `main.tex:227-233,532-537`). -/
def nominalForwardCost (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)) (f₀ : (X → ℝ) → (U → ℝ) → ℝ)
    (V_T : (X → ℝ) → ℝ) (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ) (K : ℕ → Matrix U (Unit ⊕ X) ℝ)
    (T : ℕ) (x₀ : X → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, f₀ (nominalForwardState f u_ref x_ref K x₀ t)
      (affinePolicy (u_ref t) (x_ref t) (K t) (nominalForwardState f u_ref x_ref K x₀ t))) +
    V_T (nominalForwardState f u_ref x_ref K x₀ T)

/-- Definitional expansion of `nominalForwardCost`. -/
theorem nominalForwardCost_def (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (V_T : (X → ℝ) → ℝ) (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ)
    (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (T : ℕ) (x₀ : X → ℝ) :
    nominalForwardCost f f₀ V_T u_ref x_ref K T x₀ =
      (∑ t ∈ Finset.range T, f₀ (nominalForwardState f u_ref x_ref K x₀ t)
          (affinePolicy (u_ref t) (x_ref t) (K t)
            (nominalForwardState f u_ref x_ref K x₀ t))) +
        V_T (nominalForwardState f u_ref x_ref K x₀ T) := rfl

/-- Zero-horizon evaluation of `nominalForwardCost`. -/
@[simp, grind =] theorem nominalForwardCost_zero (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ))
    (f₀ : (X → ℝ) → (U → ℝ) → ℝ) (V_T : (X → ℝ) → ℝ) (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ)
    (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (x₀ : X → ℝ) :
    nominalForwardCost f f₀ V_T u_ref x_ref K 0 x₀ = V_T x₀ := by simp [nominalForwardCost_def]

/-- Under `IsWellPosed g C` and `∀ z, 0 ∈ C z`, `nominalForwardCost` equals `closedLoopCost`
under zero uncertainty. -/
theorem nominalForwardCost_eq_closedLoopCost_zero
    {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)} {C : (Z → ℝ) → Set (W → ℝ)}
    (hwp : IsWellPosed g C) (hC0 : ∀ z, (0 : W → ℝ) ∈ C z)
    (f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)) (f₀ : (X → ℝ) → (U → ℝ) → ℝ)
    (V_T : (X → ℝ) → ℝ) (u_ref : ℕ → U → ℝ) (x_ref : ℕ → X → ℝ)
    (K : ℕ → Matrix U (Unit ⊕ X) ℝ) (T : ℕ) (x₀ : X → ℝ) :
    nominalForwardCost f f₀ V_T u_ref x_ref K T x₀ =
      closedLoopCost f g f₀ V_T C hwp (fun k ↦ affinePolicy (u_ref k) (x_ref k) (K k))
        (fun _ ↦ ⟨0, zero_mem_admissibleUncertainties hC0⟩) T x₀ := by
  rw [nominalForwardCost_def, closedLoopCost_def]
  simp_rw [nominalForwardState_eq_closedLoopState_zero hwp hC0]

/-- Nominal forward-pass cost upper bound when `∀ z, 0 ∈ C z`, combining
`nominalForwardCost_eq_closedLoopCost_zero` and `closedLoopCost_le_quadVApprox`. -/
theorem nominalForwardCost_le_quadVApprox [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq W]
    {f : (X → ℝ) → (U → ℝ) → (W → ℝ) → (X → ℝ)} {g : (X → ℝ) → (U → ℝ) → (W → ℝ) → (Z → ℝ)}
    {f₀ : (X → ℝ) → (U → ℝ) → ℝ} {V_T : (X → ℝ) → ℝ} {C : (Z → ℝ) → Set (W → ℝ)}
    (hwp : IsWellPosed g C) (hC0 : ∀ z, (0 : W → ℝ) ∈ C z) (T : ℕ)
    {P : ℕ → Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} {x_ref : ℕ → (X → ℝ)}
    {u_ref : ℕ → (U → ℝ)} {w_ref : ℕ → (W → ℝ)}
    {Q M : ℕ → Matrix (QIdx X U W) (QIdx X U W) ℝ} {K : ℕ → Matrix U (Unit ⊕ X) ℝ}
    (hV_T : ∀ x, V_T x ≤ quadVApprox (P T) (x_ref T) x)
    (hQ : ∀ t < T, ∀ x u w, f₀ x u + quadVApprox (P (t + 1)) (x_ref (t + 1)) (f x u w) ≤
      quadQApprox (Q t) (x_ref t) (u_ref t) (w_ref t) x u w)
    (hM : ∀ t < T, IsMultiplierRelaxation g C (x_ref t) (u_ref t) (w_ref t) (M t))
    (hLMI : ∀ t < T, IsBackwardLMIFeasible (Q t) (M t) (P t) (K t)) (x₀ : X → ℝ) :
    nominalForwardCost f f₀ V_T u_ref x_ref K T x₀ ≤ quadVApprox (P 0) (x_ref 0) x₀ := by
  rw [nominalForwardCost_eq_closedLoopCost_zero hwp hC0]
  exact closedLoopCost_le_quadVApprox hwp T hV_T hQ hM hLMI
    (fun _ ↦ ⟨0, zero_mem_admissibleUncertainties hC0⟩) x₀

section TraceObjective

open scoped MatrixOrder

/-- Trace objective `\trace (\Sigma_t P_t)` minimized in the backward pass (`main.tex:517`). -/
def backwardTraceObjective (S P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) : ℝ := (S * P).trace

/-- Definitional expansion of `backwardTraceObjective`. -/
theorem backwardTraceObjective_def (S P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ) :
    backwardTraceObjective S P = (S * P).trace := rfl

/-- Loewner monotonicity of `backwardTraceObjective` when `S` is positive semidefinite. -/
theorem backwardTraceObjective_le_of_posSemidef
    {S P₁ P₂ : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ} (hS : S.PosSemidef) (hle : P₁ ≤ P₂) :
    backwardTraceObjective S P₁ ≤ backwardTraceObjective S P₂ := by
  classical
  obtain ⟨R, hR, -, hRS⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hS.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hS.nonneg)
  have hdiff : backwardTraceObjective S P₂ - backwardTraceObjective S P₁ =
      (R * (P₂ - P₁) * Rᴴ).trace := by
    rw [backwardTraceObjective_def, backwardTraceObjective_def, ← Matrix.trace_sub,
      ← Matrix.mul_sub, ← hRS, Matrix.trace_mul_comm (R * R) (P₂ - P₁), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((P₂ - P₁) * R) R, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      hR.star_eq]
  have hnonneg : 0 ≤ (R * (P₂ - P₁) * Rᴴ).trace :=
    ((Matrix.le_iff.mp hle).mul_mul_conjTranspose_same R).trace_nonneg
  linarith

end TraceObjective

end AlgorithmOne

/-! ## Part 4: Nontrivial `Fin 1` Coupled Intended-Domain Witness -/

section Witness

private abbrev WIdx := QIdx (Fin 1) (Fin 1) (Fin 1)

private def outerMat {ι : Type*} (c : ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ c * u i * u j
private lemma outerMat_isSymm {ι : Type*} (c : ℝ) (u : ι → ℝ) : (outerMat c u).IsSymm := by
  ext i j; simp [outerMat, mul_left_comm, mul_comm]
private lemma dotProduct_outerMat_mulVec {ι : Type*} [Fintype ι] (c : ℝ) (u q : ι → ℝ) :
    q ⬝ᵥ outerMat c u *ᵥ q = c * (u ⬝ᵥ q) ^ 2 := by
  simp only [dotProduct, mulVec, outerMat, Matrix.of_apply]
  have h1 : ∀ i : ι, q i * ∑ j : ι, c * u i * u j * q j =
      (c * (u i * q i)) * ∑ j : ι, u j * q j := fun i ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring

private def wVec (a b c d : ℝ) : WIdx → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (Sum.elim (fun _ ↦ c) (fun _ ↦ d))
private lemma wVec_dot (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    wVec a₁ b₁ c₁ d₁ ⬝ᵥ wVec a₂ b₂ c₂ d₂ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂ := by
  simp [wVec, dotProduct, add_assoc]

private def witnessF (x u w : Fin 1 → ℝ) : Fin 1 → ℝ := x + u + w
private def witnessG (x u _w : Fin 1 → ℝ) : Fin 1 → ℝ := x + u
private def witnessF0 (x u : Fin 1 → ℝ) : ℝ := (x 0) ^ 2 + (u 0) ^ 2
private def witnessVT (x : Fin 1 → ℝ) : ℝ := (x 0) ^ 2
private def witnessC (z : Fin 1 → ℝ) : Set (Fin 1 → ℝ) := {w | (w 0) ^ 2 ≤ (1 / 4 : ℝ) * (z 0) ^ 2}
private def witnessQ0 : Matrix WIdx WIdx ℝ :=
  outerMat (1 / 2) (wVec 1 0 0 0) + outerMat 1 (wVec 0 1 0 0) +
    outerMat 1 (wVec 0 0 1 0) + outerMat 1 (wVec 0 1 1 1)
private def witnessMGen : Matrix WIdx WIdx ℝ :=
  outerMat (1 / 4) (wVec 0 1 1 0) - outerMat 1 (wVec 0 0 0 1)
private def witnessM0 : Matrix WIdx WIdx ℝ := (2 : ℝ) • witnessMGen
private def witnessP0 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ 3))
private def witnessP1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  diagonal (Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 1))
private def witnessK0 : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ :=
  affineGainMatrix 0 (Matrix.of ![![-(1 / 2 : ℝ)]])
private def witnessPSeq : ℕ → Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ :=
  fun k ↦ if k = 0 then witnessP0 else witnessP1

private lemma witness_augQVec (x u w : Fin 1 → ℝ) :
    augQVec (x - 0) (u - 0) (w - 0) = wVec 1 (x 0) (u 0) (w 0) := by
  ext ((_ | i) | (j | k)) <;> simp [wVec, sub_zero, Fin.eq_zero]

private lemma witness_isWellPosed : IsWellPosed witnessG witnessC := fun x u Δ _ ↦
  ⟨(Δ (witnessG x u 0), witnessG x u 0), ⟨rfl, rfl⟩,
    fun ⟨_, _⟩ ⟨hz', hw'⟩ ↦ Prod.ext (hw'.trans (congrArg Δ hz')) hz'⟩

private lemma witness_isMultiplierRelaxation :
    IsMultiplierRelaxation witnessG witnessC 0 0 0 witnessMGen := by
  refine ⟨(outerMat_isSymm _ _).sub (outerMat_isSymm _ _), fun x u w Δ hΔ hw ↦ ?_⟩
  have hmem : (w 0) ^ 2 ≤ (1 / 4 : ℝ) * (x 0 + u 0) ^ 2 := by rw [hw]; exact hΔ (witnessG x u w)
  rw [witness_augQVec, witnessMGen, sub_mulVec, dotProduct_sub, dotProduct_outerMat_mulVec,
    dotProduct_outerMat_mulVec, wVec_dot, wVec_dot]
  simp only [zero_mul, one_mul, zero_add, add_zero]; linarith

private lemma witness_isBackwardLMIFeasible :
    IsBackwardLMIFeasible witnessQ0 witnessM0 witnessP0 witnessK0 := by
  rw [isBackwardLMIFeasible_def, posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_neg]; congr 1
    refine backwardLMIKernel_isSymm witnessK0 ?_
    have hQsymm : witnessQ0.IsSymm := (((outerMat_isSymm _ _).add (outerMat_isSymm _ _)).add
      (outerMat_isSymm _ _)).add (outerMat_isSymm _ _)
    have hM0symm : witnessM0.IsSymm := by
      simpa [witnessM0, Matrix.IsSymm] using
        congrArg ((2 : ℝ) • ·) witness_isMultiplierRelaxation.isSymm.eq
    rw [Matrix.IsSymm, transpose_sub, transpose_add, hQsymm.eq, hM0symm.eq,
      (padValueMatrix_isSymm (P := witnessP0) (isSymm_diagonal _)).eq]
  · simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos]
    let a := v (Sum.inl (Sum.inl ())); let b := v (Sum.inl (Sum.inr 0)); let c := v (Sum.inr 0)
    have hv_split : v = Sum.elim (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) (fun _ ↦ c) := by
      ext ((_ | i) | j) <;> simp [a, b, c, Fin.eq_zero]
    let q : WIdx → ℝ := wVec a b (-(1 / 2 : ℝ) * b) c
    have hproj : backwardProj witnessK0 *ᵥ v = q := by
      rw [hv_split, backwardProj_mulVec_sumElim]; congr 1; congr 1; ext i
      simp [witnessK0, mulVec, dotProduct, Fintype.sum_sum_type, Fin.eq_zero]
    rw [backwardLMIKernel_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hproj]
    have hval : q ⬝ᵥ (witnessQ0 + witnessM0 - padValueMatrix witnessP0) *ᵥ q =
        -(1 / 2 * a ^ 2 + 9 / 8 * b ^ 2 + (1 / 2 * b - c) ^ 2) := by
      simp only [q, witnessQ0, witnessM0, witnessMGen, witnessP0, padValueMatrix_def,
        fromBlocks_mulVec, add_zero, zero_mulVec, sub_mulVec, add_mulVec, smul_sub, smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_outerMat_mulVec,
        wVec_dot]
      simp [wVec, dotProduct, mulVec]; ring
    rw [hval]; by_contra hle; push Not at hle
    have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg (1 / 2 * b - c)]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg (1 / 2 * b - c)]
    have hc : c = 0 := by
      have hbc : (1 / 2 * b - c) ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      rw [hb] at hbc; simpa using hbc
    apply hv; rw [hv_split, ha, hb, hc]; ext ((_ | i) | j) <;> simp

private lemma witness_hVT_le :
    ∀ x : Fin 1 → ℝ, witnessVT x ≤ quadVApprox (witnessPSeq 1) 0 x := fun x ↦ by
  simp [witnessPSeq, witnessVT, quadVApprox_def, witnessP1, augStateVec_def, dotProduct, mulVec]
  linarith

private lemma witness_hQ_le :
    ∀ t < 1, ∀ x u w : Fin 1 → ℝ,
      witnessF0 x u + quadVApprox (witnessPSeq (t + 1)) 0 (witnessF x u w) ≤
        quadQApprox ((fun _ ↦ witnessQ0) t) 0 0 0 x u w := by
  intro t ht x u w; obtain rfl : t = 0 := by omega
  have hP1 : quadVApprox witnessP1 0 (witnessF x u w) = 1 / 2 + (x 0 + u 0 + w 0) ^ 2 := by
    simp [witnessF, quadVApprox_def, witnessP1, augStateVec_def, dotProduct, mulVec]; ring
  have hQ0 : quadQApprox witnessQ0 0 0 0 x u w =
      1 / 2 + (x 0) ^ 2 + (u 0) ^ 2 + (x 0 + u 0 + w 0) ^ 2 := by
    rw [quadQApprox_def, witness_augQVec]
    simp [witnessQ0, add_mulVec, dotProduct_add, dotProduct_outerMat_mulVec, wVec_dot]
  change witnessF0 x u + quadVApprox witnessP1 0 (witnessF x u w) ≤
    quadQApprox witnessQ0 0 0 0 x u w
  rw [hP1, hQ0, witnessF0]; linarith

/-- Nontrivial `Fin 1` coupled intended-domain witness verifying all hypotheses and conclusions of
`robustnessDDP_upper_bound_of_mem_conicMultiplierCone` and `closedLoopCost_le_quadVApprox` with
`f(x,u,w) = x + u + w`, `g(x,u,w) = x + u`, `C z = {w | (w 0)^2 ≤ (1/4)*(z 0)^2}`, multiplier
`λ = 2`, nonzero `M ∈ conicMultiplierCone`, nonzero gain `K = -1/2`, and `P₀ = diag(1, 3) ≻ 0`.
-/
theorem exists_nontrivial_robustnessDDP_witness_fin_one :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (f₀ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (V_T : (Fin 1 → ℝ) → ℝ)
      (C : (Fin 1 → ℝ) → Set (Fin 1 → ℝ)) (hwp : IsWellPosed g C)
      (M_gen Q₀ M₀ : Matrix (QIdx (Fin 1) (Fin 1) (Fin 1)) (QIdx (Fin 1) (Fin 1) (Fin 1)) ℝ)
      (P₀ P₁ : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ) (K₀ : Matrix (Fin 1) (Unit ⊕ Fin 1) ℝ),
      P₀ = diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ 3)) ∧
      P₀.PosDef ∧ P₁.PosDef ∧ M₀ = (2 : ℝ) • M_gen ∧
      M₀ ∈ conicMultiplierCone ({()} : Finset Unit) (fun _ ↦ M_gen) ∧
      M₀ ≠ 0 ∧ K₀ ≠ 0 ∧ IsMultiplierRelaxation g C 0 0 0 M_gen ∧
      IsBackwardLMIFeasible Q₀ M₀ P₀ K₀ ∧
      (∀ t ≤ 1, ∀ x : Fin 1 → ℝ,
        let P : ℕ → Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ := fun k ↦ if k = 0 then P₀ else P₁
        let π := fun _ ↦ affinePolicy 0 0 K₀
        optimalValue f g f₀ V_T C hwp (1 - t) x ≤
            policyValue f g f₀ V_T C hwp π t (1 - t) x ∧
          policyValue f g f₀ V_T C hwp π t (1 - t) x ≤ (quadVApprox (P t) 0 x : EReal)) ∧
      (∀ (Δ : ℕ → admissibleUncertainties C) (x₀ : Fin 1 → ℝ),
        closedLoopCost f g f₀ V_T C hwp (fun _ ↦ affinePolicy 0 0 K₀) Δ 1 x₀ ≤
          quadVApprox P₀ 0 x₀) := by
  have hP0 : witnessP0.PosDef := PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num
  have hP1 : witnessP1.PosDef := PosDef.diagonal fun i ↦ by rcases i with _ | i <;> norm_num
  have hM0_mem : witnessM0 ∈ conicMultiplierCone ({()} : Finset Unit) (fun _ ↦ witnessMGen) :=
    ⟨fun _ ↦ 2, fun _ _ ↦ by norm_num, by simp [witnessM0]⟩
  have hM0_ne : witnessM0 ≠ 0 := fun h0 ↦ by
    simpa [witnessM0, witnessMGen, outerMat, wVec] using
      congrFun (congrFun h0 (Sum.inr (Sum.inr 0))) (Sum.inr (Sum.inr 0))
  have hK0_ne : witnessK0 ≠ 0 := fun h0 ↦ by
    simpa [witnessK0] using congrFun (congrFun h0 0) (Sum.inr 0)
  have hLMI_t : ∀ t < 1, IsBackwardLMIFeasible ((fun _ ↦ witnessQ0) t) ((fun _ ↦ witnessM0) t)
      (witnessPSeq t) ((fun _ ↦ witnessK0) t) := fun t ht ↦ by
    obtain rfl : t = 0 := by omega
    exact witness_isBackwardLMIFeasible
  refine ⟨witnessF, witnessG, witnessF0, witnessVT, witnessC, witness_isWellPosed, witnessMGen,
    witnessQ0, witnessM0, witnessP0, witnessP1, witnessK0, rfl, hP0, hP1, rfl, hM0_mem, hM0_ne,
    hK0_ne, witness_isMultiplierRelaxation, witness_isBackwardLMIFeasible, ?_, ?_⟩
  · exact robustnessDDP_upper_bound_of_mem_conicMultiplierCone witness_isWellPosed 1
      (P := witnessPSeq) (x_ref := fun _ ↦ 0) (u_ref := fun _ ↦ 0) (w_ref := fun _ ↦ 0)
      (Q := fun _ ↦ witnessQ0) (M := fun _ ↦ witnessM0) (K := fun _ ↦ witnessK0)
      witness_hVT_le witness_hQ_le (fun _ _ _ _ ↦ witness_isMultiplierRelaxation)
      (fun _ _ ↦ hM0_mem) hLMI_t
  · exact closedLoopCost_le_quadVApprox witness_isWellPosed 1
      (P := witnessPSeq) (x_ref := fun _ ↦ 0) (u_ref := fun _ ↦ 0) (w_ref := fun _ ↦ 0)
      (Q := fun _ ↦ witnessQ0) (M := fun _ ↦ witnessM0) (K := fun _ ↦ witnessK0)
      witness_hVT_le witness_hQ_le (fun _ _ ↦ isMultiplierRelaxation_of_mem_conicMultiplierCone
        (fun _ _ ↦ witness_isMultiplierRelaxation) hM0_mem) hLMI_t

end Witness

end

end Papers.arxiv_2205_12632
