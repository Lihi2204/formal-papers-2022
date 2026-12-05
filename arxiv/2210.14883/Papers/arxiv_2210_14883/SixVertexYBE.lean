module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import «Papers».arxiv_2210_14883.SixVertexMatrix
public import «Papers».arxiv_2210_14883.YangBaxterGeneral
import Mathlib.Tactic.LinearCombination

/-!
# Complete Solution of the Six-Vertex Yang-Baxter Equation

This module formalizes the complete entrywise and weight-level classification of solutions to the
Yang-Baxter equation $[[u, w, v]] = 0$ on six-vertex matrices (`arXiv:2210.14883v1`, Section 2 and
Appendix A) in Lean with standard axioms:
1. Explicit $8 \times 8$ tensor-leg matrices `SixVertex.leg12Mat` and `SixVertex.leg23Mat` on
   `threeQubitBasis R` and reduction of $[[u, w, v]] = 0$ to the 13 weight equations of
   Appendix A (`SixVertex.isSolution_ofWeights_iff`).
2. Complete solution of $[[u, w, v]] = 0$ for $u, w, v \in S$
   (`SixVertex.isSolution_sixVertexS_tfae`) in all three solving regimes: solving for $w$
   (`SixVertex.ybComposeMat`, `SixVertex.IsYBComposableWeights`), solving for $u$
   (`SixVertex.ybLeftSolveMat`), and solving for $v$ (`SixVertex.ybRightSolveMat`), together
   with scalar uniqueness.
3. Spectral-statistic reformulation on $S^\times$ (`SixVertex.isSolution_sixVertexSTimes_tfae`)
   and closure dichotomy (`SixVertex.closure_dichotomy_sixVertexSTimes`) showing any subset of
   $S^\times$ closed under the Yang-Baxter equation consists solely of free-fermionic matrices or
   solely of constant-field matrices.

## Main declarations

* `SixVertex.leg12Mat`, `SixVertex.leg23Mat`, `SixVertex.ybEquations13`,
  `SixVertex.isSolution_ofWeights_iff`.
* `SixVertex.IsYBComposableWeights`, `SixVertex.ybComposeMat`, `SixVertex.ybLeftSolveMat`,
  `SixVertex.ybRightSolveMat`, `SixVertex.ybComposeMat_scalar_unique`,
  `SixVertex.ybLeftSolveMat_scalar_unique`, `SixVertex.ybRightSolveMat_scalar_unique`,
  `SixVertex.isSolution_sixVertexS_unique_middle`, `SixVertex.isSolution_sixVertexS_unique_left`,
  `SixVertex.isSolution_sixVertexS_unique_right`, `SixVertex.isUnit_ybComposeMat_iff`,
  `SixVertex.ybComposeMat_mem_sixVertexS_iff`, `SixVertex.isSolution_sixVertexS_iff_compose`,
  `SixVertex.isSolution_sixVertexS_iff_leftSolve`,
  `SixVertex.isSolution_sixVertexS_iff_rightSolve`, `SixVertex.isSolution_sixVertexS_tfae`.
* `SixVertex.isSolution_sixVertexSTimes_tfae`,
  `SixVertex.isFreeFermionic_of_isSolution_sixVertexSTimes`,
  `SixVertex.closure_dichotomy_sixVertexSTimes`,
  `SixVertex.closure_dichotomy_projSixVertexSTimes`.

## Source correspondence

* Section 2, Theorem 2.2 (`\label{thm:ybequation}`, `\label{eq:conditionforybcomposition}`,
  lines 133–200) and Appendix A (`\label{section:ybproof}`, lines 686–740):
  `SixVertex.isSolution_ofWeights_iff`, `SixVertex.IsYBComposableWeights`,
  `SixVertex.ybComposeMat`, `SixVertex.ybLeftSolveMat`, `SixVertex.ybRightSolveMat`,
  `SixVertex.isSolution_sixVertexS_unique_middle`, `SixVertex.isSolution_sixVertexS_unique_left`,
  `SixVertex.isSolution_sixVertexS_unique_right`, `SixVertex.isSolution_sixVertexS_tfae`.
* Section 2, Corollary 2.5 (lines 226–241): `SixVertex.isSolution_sixVertexSTimes_tfae`.
* Section 2, Proposition 2.6 (lines 249–256): `SixVertex.closure_dichotomy_sixVertexSTimes`,
  `SixVertex.closure_dichotomy_projSixVertexSTimes`.
* Section 4.2, Remark 4.7 (lines 680–682):
  `SixVertex.isFreeFermionic_of_isSolution_sixVertexSTimes`.

## Formalization notes

* Section 2, Theorem 2.2(1) line 140 (`arXiv:2210.14883v1`): the right-hand side prints
  $(a_2^*(v) - a_1(u)) b_1(u)$ instead of $(a_2^*(v) - a_1(v)) b_1(u)$ (compare Appendix A line 736,
  which has the correct $(a_1(v) - a_2^*(v)) b_1(u) = (a_2(u) - a_1^*(u)) b_1(v)$), refuted over
  $\mathbb{C}$ by `SixVertex.counterexample_thm22_item1_cond_ne`. Similarly, Theorem 2.2(2) line 161
  prints $(a_2(v) - a_1^*(w)) b_2(v)$ instead of $(a_2^*(w) - a_1(w)) b_2(v)$ (equating lines 172
  and 173), refuted by `SixVertex.counterexample_thm22_item2_cond_ne`; and Theorem 2.2(3) line 191
  prints $b_1(w) a_1(u) - b_1(u) a_2(w)$ instead of $b_1(w) a_1(u) - b_1(u) a_1(w)$, refuted by
  `SixVertex.counterexample_thm22_item3_b1_ne` (whereas line 193, $a_2(u) b_2(w) - a_2(w) b_2(u)$,
  agrees with line 194 via line 183, formalized in `SixVertex.wB2_ybRightSolveMat_alt`).
* Section 2, Corollary 2.5 items (1) and (3), lines 229 and 231 (`arXiv:2210.14883v1`): mirroring
  the transposed ratio prefactors in lines 237–238, item (1) has $\Delta(u) = \Delta(v^{-1})$, i.e.
  $\Delta_1(u) = (a_1(v)/a_2(v)) \Delta_1(v)$ and $\Delta_2(u) = (a_2(v)/a_1(v)) \Delta_2(v)$, and
  item (3) has $\Delta(u^{-1}) = \Delta(w^{-1})$, i.e.
  $(a_1(u)/a_2(u)) \Delta_1(u) = (a_1(w)/a_2(w)) \Delta_1(w)$ and
  $(a_2(u)/a_1(u)) \Delta_2(u) = (a_2(w)/a_1(w)) \Delta_2(w)$, refuted over $\mathbb{C}$ by
  `SixVertex.counterexample_cor25_item1_ne` and `SixVertex.counterexample_cor25_item3_ne`.
-/

open scoped MatrixGroups TensorProduct

@[expose] public section

namespace Papers.arxiv_2210_14883.SixVertex

open Papers.arxiv_2210_14883.YangBaxter

/-! ### 1. Explicit $8 \times 8$ Tensor-Leg Matrices and the 13 YBE Equations -/

section EightByEight

variable {R : Type*} [CommRing R]

/-- Unpack an index `i : Fin 8` into triple qubit indices `(i₁, i₂, i₃) ∈ Fin 2 × Fin 2 × Fin 2`. -/
def split3 (i : Fin 8) : Fin 2 × Fin 2 × Fin 2 :=
  let p := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm i
  let q := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm p.1
  (q.1, q.2, p.2)

/-- Explicit $8 \times 8$ matrix of $u \otimes 1$ in `threeQubitBasis R`. -/
def leg12Mat (u : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j ↦
    let pi := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm i
    let pj := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm j
    if pi.2 = pj.2 then u pi.1 pj.1 else 0

/-- Explicit $8 \times 8$ matrix of $1 \otimes u$ in `threeQubitBasis R`. -/
def leg23Mat (u : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j ↦
    let (i₁, i₂, i₃) := split3 i
    let (j₁, j₂, j₃) := split3 j
    if i₁ = j₁ then
      u ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (i₂, i₃))
        ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (j₂, j₃))
    else 0

theorem leg12Mat_def (u : Matrix (Fin 4) (Fin 4) R) :
    leg12Mat u = Matrix.of fun i j ↦
      let pi := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm i
      let pj := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm j
      if pi.2 = pj.2 then u pi.1 pj.1 else 0 := rfl

theorem leg23Mat_def (u : Matrix (Fin 4) (Fin 4) R) :
    leg23Mat u = Matrix.of fun i j ↦
      let (i₁, i₂, i₃) := split3 i
      let (j₁, j₂, j₃) := split3 j
      if i₁ = j₁ then
        u ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (i₂, i₃))
          ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (j₂, j₃))
      else 0 := rfl

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ j : Fin 8, P j := by
  intro j; fin_cases j <;> assumption

private lemma finProdFinEquiv_symm_0 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 0 = (0, 0) := by decide
private lemma finProdFinEquiv_symm_1 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 1 = (0, 1) := by decide
private lemma finProdFinEquiv_symm_2 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 2 = (1, 0) := by decide
private lemma finProdFinEquiv_symm_3 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 3 = (1, 1) := by decide
private lemma finProdFinEquiv_symm_4 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 4 = (2, 0) := by decide
private lemma finProdFinEquiv_symm_5 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 5 = (2, 1) := by decide
private lemma finProdFinEquiv_symm_6 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 6 = (3, 0) := by decide
private lemma finProdFinEquiv_symm_7 :
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).symm 7 = (3, 1) := by decide

private lemma finProdFinEquiv2_symm_0 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 0 = (0, 0) := by decide
private lemma finProdFinEquiv2_symm_1 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 1 = (0, 1) := by decide
private lemma finProdFinEquiv2_symm_2 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 2 = (1, 0) := by decide
private lemma finProdFinEquiv2_symm_3 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 3 = (1, 1) := by decide

private lemma finProdFinEquiv2_00 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (0, 0) = 0 := by decide
private lemma finProdFinEquiv2_01 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (0, 1) = 1 := by decide
private lemma finProdFinEquiv2_10 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (1, 0) = 2 := by decide
private lemma finProdFinEquiv2_11 :
    (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (1, 1) = 3 := by decide

private lemma threeQubitBasis_0 :
    threeQubitBasis R 0 = twoQubitBasis R 0 ⊗ₜ[R] stdBasis2 R 0 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (0, 0) = 0 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_1 :
    threeQubitBasis R 1 = twoQubitBasis R 0 ⊗ₜ[R] stdBasis2 R 1 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (0, 1) = 1 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_2 :
    threeQubitBasis R 2 = twoQubitBasis R 1 ⊗ₜ[R] stdBasis2 R 0 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (1, 0) = 2 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_3 :
    threeQubitBasis R 3 = twoQubitBasis R 1 ⊗ₜ[R] stdBasis2 R 1 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (1, 1) = 3 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_4 :
    threeQubitBasis R 4 = twoQubitBasis R 2 ⊗ₜ[R] stdBasis2 R 0 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (2, 0) = 4 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_5 :
    threeQubitBasis R 5 = twoQubitBasis R 2 ⊗ₜ[R] stdBasis2 R 1 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (2, 1) = 5 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_6 :
    threeQubitBasis R 6 = twoQubitBasis R 3 ⊗ₜ[R] stdBasis2 R 0 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (3, 0) = 6 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]
private lemma threeQubitBasis_7 :
    threeQubitBasis R 7 = twoQubitBasis R 3 ⊗ₜ[R] stdBasis2 R 1 := by
  have h : (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (3, 1) = 7 := by decide
  rw [← h, threeQubitBasis_finProdFinEquiv]

@[simp, grind =] theorem mat8ToEnd3_leg12Mat (u : Matrix (Fin 4) (Fin 4) R) :
    mat8ToEnd3 R (leg12Mat u) = leg12AlgHom (matToEnd R u) := by
  apply (threeQubitBasis R).ext
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [mat8ToEnd3_apply_threeQubitBasis, Fin.sum_univ_eight]
     simp only [threeQubitBasis_0, threeQubitBasis_1, threeQubitBasis_2, threeQubitBasis_3,
       threeQubitBasis_4, threeQubitBasis_5, threeQubitBasis_6, threeQubitBasis_7,
       twoQubitBasis_zero, twoQubitBasis_one, twoQubitBasis_two, twoQubitBasis_three,
       leg12AlgHom_tmul, leg12Mat_def, Matrix.of_apply,
       finProdFinEquiv_symm_0, finProdFinEquiv_symm_1, finProdFinEquiv_symm_2,
       finProdFinEquiv_symm_3, finProdFinEquiv_symm_4, finProdFinEquiv_symm_5,
       finProdFinEquiv_symm_6, finProdFinEquiv_symm_7, Fin.reduceEq, ↓reduceIte,
       zero_smul, add_zero, zero_add]
     simp only [← twoQubitBasis_zero, ← twoQubitBasis_one, ← twoQubitBasis_two,
       ← twoQubitBasis_three, matToEnd_apply_twoQubitBasis, Fin.sum_univ_four,
       TensorProduct.add_tmul, TensorProduct.smul_tmul', add_assoc])

@[simp, grind =] theorem mat8ToEnd3_leg23Mat (u : Matrix (Fin 4) (Fin 4) R) :
    mat8ToEnd3 R (leg23Mat u) = leg23AlgHom (matToEnd R u) := by
  apply (threeQubitBasis R).ext
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [mat8ToEnd3_apply_threeQubitBasis, Fin.sum_univ_eight]
     simp only [threeQubitBasis_0, threeQubitBasis_1, threeQubitBasis_2, threeQubitBasis_3,
       threeQubitBasis_4, threeQubitBasis_5, threeQubitBasis_6, threeQubitBasis_7,
       twoQubitBasis_zero, twoQubitBasis_one, twoQubitBasis_two, twoQubitBasis_three,
       leg23AlgHom_tmul, leg23Mat_def, Matrix.of_apply, split3,
       finProdFinEquiv_symm_0, finProdFinEquiv_symm_1, finProdFinEquiv_symm_2,
       finProdFinEquiv_symm_3, finProdFinEquiv_symm_4, finProdFinEquiv_symm_5,
       finProdFinEquiv_symm_6, finProdFinEquiv_symm_7, finProdFinEquiv2_symm_0,
       finProdFinEquiv2_symm_1, finProdFinEquiv2_symm_2, finProdFinEquiv2_symm_3,
       finProdFinEquiv2_00, finProdFinEquiv2_01, finProdFinEquiv2_10, finProdFinEquiv2_11,
       Fin.reduceEq, ↓reduceIte, zero_smul, add_zero, zero_add, add_assoc]
     simp only [← twoQubitBasis_zero, ← twoQubitBasis_one, ← twoQubitBasis_two,
       ← twoQubitBasis_three, matToEnd_apply_twoQubitBasis]
     simp only [twoQubitBasis_zero, twoQubitBasis_one, twoQubitBasis_two, twoQubitBasis_three,
       Fin.sum_univ_four, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add,
       LinearEquiv.map_smul, TensorProduct.assoc_symm_tmul, add_assoc])

/-- Equivalence between `IsSolution (matToEnd R u) (matToEnd R w) (matToEnd R v)` and the
$8 \times 8$ matrix commutator identity on `leg12Mat` and `leg23Mat`. -/
theorem isSolution_matToEnd_iff_mat8 (u w v : Matrix (Fin 4) (Fin 4) R) :
    IsSolution (matToEnd R u) (matToEnd R w) (matToEnd R v) ↔
      leg12Mat u * leg23Mat w * leg12Mat v - leg23Mat v * leg12Mat w * leg23Mat u = 0 := by
  rw [isSolution_iff, YangBaxter.commutator_def, ← mat8ToEnd3_leg12Mat, ← mat8ToEnd3_leg23Mat,
    ← mat8ToEnd3_leg12Mat, ← mat8ToEnd3_leg23Mat, ← mat8ToEnd3_leg12Mat, ← mat8ToEnd3_leg23Mat,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub]
  exact ⟨fun h ↦ (mat8ToEnd3 R).injective (h.trans (map_zero (mat8ToEnd3 R)).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- The 13 scalar polynomial equations governing $[[u, w, v]] = 0$ for six-vertex matrices
(Appendix A, lines 695–707). -/
def ybEquations13 (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R) : Prop :=
  c₁w * c₂u * c₂v = c₁u * c₁v * c₂w ∧
  a₁w * c₁u * c₁v + b₁v * b₂u * c₁w = a₁u * a₁v * c₁w ∧
  a₁w * b₁u * c₁v + b₁v * c₁w * c₂u = a₁u * b₁w * c₁v ∧
  a₁w * b₂v * c₁u + b₂u * c₁w * c₂v = a₁v * b₂w * c₁u ∧
  a₁w * b₁u * c₂v + b₁v * c₁u * c₂w = a₁u * b₁w * c₂v ∧
  a₂w * c₁u * c₁v + b₁u * b₂v * c₁w = a₂u * a₂v * c₁w ∧
  a₂w * b₁v * c₁u + b₁u * c₁w * c₂v = a₂v * b₁w * c₁u ∧
  a₁w * b₂v * c₂u + b₂u * c₁v * c₂w = a₁v * b₂w * c₂u ∧
  a₁w * c₂u * c₂v + b₁v * b₂u * c₂w = a₁u * a₁v * c₂w ∧
  a₂w * b₂u * c₁v + b₂v * c₁w * c₂u = a₂u * b₂w * c₁v ∧
  a₂w * b₁v * c₂u + b₁u * c₁v * c₂w = a₂v * b₁w * c₂u ∧
  a₂w * b₂u * c₂v + b₂v * c₁u * c₂w = a₂u * b₂w * c₂v ∧
  a₂w * c₂u * c₂v + b₁u * b₂v * c₂w = a₂u * a₂v * c₂w

private lemma leg12_ofWeights_eq (a₁ a₂ b₁ b₂ c₁ c₂ : R) :
    leg12Mat (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) =
      Matrix.of fun i j : Fin 8 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then a₁
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then c₁
        else if (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5) then b₁
        else if (i = 4 ∧ j = 2) ∨ (i = 5 ∧ j = 3) then b₂
        else if (i = 4 ∧ j = 4) ∨ (i = 5 ∧ j = 5) then c₂
        else if (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 7) then a₂
        else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma leg23_ofWeights_eq (a₁ a₂ b₁ b₂ c₁ c₂ : R) :
    leg23Mat (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) =
      Matrix.of fun i j : Fin 8 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 4 ∧ j = 4) then a₁
        else if (i = 1 ∧ j = 1) ∨ (i = 5 ∧ j = 5) then c₁
        else if (i = 1 ∧ j = 2) ∨ (i = 5 ∧ j = 6) then b₁
        else if (i = 2 ∧ j = 1) ∨ (i = 6 ∧ j = 5) then b₂
        else if (i = 2 ∧ j = 2) ∨ (i = 6 ∧ j = 6) then c₂
        else if (i = 3 ∧ j = 3) ∨ (i = 7 ∧ j = 7) then a₂
        else 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def ybTripleProdEq (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R) (i j : Fin 8) : Prop :=
  (leg12Mat (ofWeights a₁u a₂u b₁u b₂u c₁u c₂u) *
    leg23Mat (ofWeights a₁w a₂w b₁w b₂w c₁w c₂w) *
    leg12Mat (ofWeights a₁v a₂v b₁v b₂v c₁v c₂v)) i j =
  (leg23Mat (ofWeights a₁v a₂v b₁v b₂v c₁v c₂v) *
    leg12Mat (ofWeights a₁w a₂w b₁w b₂w c₁w c₂w) *
    leg23Mat (ofWeights a₁u a₂u b₁u b₂u c₁u c₂u)) i j

private lemma ybTripleProdEq_of_forall_fin8 (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R) (i : Fin 8)
    (h : ∀ j : Fin 8,
      (∑ k : Fin 8, (∑ l : Fin 8,
        (if (i = 0 ∧ l = 0) ∨ (i = 1 ∧ l = 1) then a₁u
         else if (i = 2 ∧ l = 2) ∨ (i = 3 ∧ l = 3) then c₁u
         else if (i = 2 ∧ l = 4) ∨ (i = 3 ∧ l = 5) then b₁u
         else if (i = 4 ∧ l = 2) ∨ (i = 5 ∧ l = 3) then b₂u
         else if (i = 4 ∧ l = 4) ∨ (i = 5 ∧ l = 5) then c₂u
         else if (i = 6 ∧ l = 6) ∨ (i = 7 ∧ l = 7) then a₂u
         else 0) *
        (if (l = 0 ∧ k = 0) ∨ (l = 4 ∧ k = 4) then a₁w
         else if (l = 1 ∧ k = 1) ∨ (l = 5 ∧ k = 5) then c₁w
         else if (l = 1 ∧ k = 2) ∨ (l = 5 ∧ k = 6) then b₁w
         else if (l = 2 ∧ k = 1) ∨ (l = 6 ∧ k = 5) then b₂w
         else if (l = 2 ∧ k = 2) ∨ (l = 6 ∧ k = 6) then c₂w
         else if (l = 3 ∧ k = 3) ∨ (l = 7 ∧ k = 7) then a₂w
         else 0)) *
        (if (k = 0 ∧ j = 0) ∨ (k = 1 ∧ j = 1) then a₁v
         else if (k = 2 ∧ j = 2) ∨ (k = 3 ∧ j = 3) then c₁v
         else if (k = 2 ∧ j = 4) ∨ (k = 3 ∧ j = 5) then b₁v
         else if (k = 4 ∧ j = 2) ∨ (k = 5 ∧ j = 3) then b₂v
         else if (k = 4 ∧ j = 4) ∨ (k = 5 ∧ j = 5) then c₂v
         else if (k = 6 ∧ j = 6) ∨ (k = 7 ∧ j = 7) then a₂v
         else 0)) =
      ∑ k : Fin 8, (∑ l : Fin 8,
        (if (i = 0 ∧ l = 0) ∨ (i = 4 ∧ l = 4) then a₁v
         else if (i = 1 ∧ l = 1) ∨ (i = 5 ∧ l = 5) then c₁v
         else if (i = 1 ∧ l = 2) ∨ (i = 5 ∧ l = 6) then b₁v
         else if (i = 2 ∧ l = 1) ∨ (i = 6 ∧ l = 5) then b₂v
         else if (i = 2 ∧ l = 2) ∨ (i = 6 ∧ l = 6) then c₂v
         else if (i = 3 ∧ l = 3) ∨ (i = 7 ∧ l = 7) then a₂v
         else 0) *
        (if (l = 0 ∧ k = 0) ∨ (l = 1 ∧ k = 1) then a₁w
         else if (l = 2 ∧ k = 2) ∨ (l = 3 ∧ k = 3) then c₁w
         else if (l = 2 ∧ k = 4) ∨ (l = 3 ∧ k = 5) then b₁w
         else if (l = 4 ∧ k = 2) ∨ (l = 5 ∧ k = 3) then b₂w
         else if (l = 4 ∧ k = 4) ∨ (l = 5 ∧ k = 5) then c₂w
         else if (l = 6 ∧ k = 6) ∨ (l = 7 ∧ k = 7) then a₂w
         else 0)) *
        (if (k = 0 ∧ j = 0) ∨ (k = 4 ∧ j = 4) then a₁u
         else if (k = 1 ∧ j = 1) ∨ (k = 5 ∧ j = 5) then c₁u
         else if (k = 1 ∧ j = 2) ∨ (k = 5 ∧ j = 6) then b₁u
         else if (k = 2 ∧ j = 1) ∨ (k = 6 ∧ j = 5) then b₂u
         else if (k = 2 ∧ j = 2) ∨ (k = 6 ∧ j = 6) then c₂u
         else if (k = 3 ∧ j = 3) ∨ (k = 7 ∧ j = 7) then a₂u
         else 0)) (j : Fin 8) :
    ybTripleProdEq a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v i j := by
  unfold ybTripleProdEq
  rw [leg12_ofWeights_eq, leg23_ofWeights_eq, leg12_ofWeights_eq,
    leg23_ofWeights_eq, leg12_ofWeights_eq, leg23_ofWeights_eq]
  simpa only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.of_apply] using h j

private lemma isSolution_ofWeights_bwd_row (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R)
    (heq : ybEquations13 a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v)
    {i : Fin 8} (j : Fin 8) (hi : i = 0 ∨ i = 1) :
    ybTripleProdEq a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v i j := by
  rcases heq with ⟨_, e2, e3, _, _, _, _, _, _, _, _, _, _⟩
  refine ybTripleProdEq_of_forall_fin8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
    (forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) j
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]; ring
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e2
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e3
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]; ring
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]

private lemma isSolution_ofWeights_bwd_row23 (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R)
    (heq : ybEquations13 a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v)
    {i : Fin 8} (j : Fin 8) (hi : i = 2 ∨ i = 3) :
    ybTripleProdEq a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v i j := by
  rcases heq with ⟨e1, _, _, e4, e5, e6, e7, _, _, _, _, _, _⟩
  refine ybTripleProdEq_of_forall_fin8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
    (forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) j
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e4
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e1
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e6
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e5
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e7
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]; ring
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]

private lemma isSolution_ofWeights_bwd_row45 (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R)
    (heq : ybEquations13 a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v)
    {i : Fin 8} (j : Fin 8) (hi : i = 4 ∨ i = 5) :
    ybTripleProdEq a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v i j := by
  rcases heq with ⟨e1, _, _, _, _, _, _, e8, e9, e10, e11, _, _⟩
  refine ybTripleProdEq_of_forall_fin8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
    (forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) j
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]; ring
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e8
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e10
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e9
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination e1
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e11
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]

private lemma isSolution_ofWeights_bwd_row67 (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R)
    (heq : ybEquations13 a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v)
    {i : Fin 8} (j : Fin 8) (hi : i = 6 ∨ i = 7) :
    ybTripleProdEq a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
      a₁v a₂v b₁v b₂v c₁v c₂v i j := by
  rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, _, e12, e13⟩
  refine ybTripleProdEq_of_forall_fin8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
    (forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) j
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]; ring
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e12
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    linear_combination -e13
  · rcases hi with rfl | rfl <;> simp only [Fin.sum_univ_eight, Fin.reduceEq, true_and, false_and,
      or_true, or_false, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]; ring

/-- Appendix A reduction: for three six-vertex matrices `ofWeights ...`, the Yang-Baxter equation
holds if and only if the 13 scalar weight equations of Appendix A hold. -/
theorem isSolution_ofWeights_iff (a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
    a₁v a₂v b₁v b₂v c₁v c₂v : R) :
    IsSolution (matToEnd R (ofWeights a₁u a₂u b₁u b₂u c₁u c₂u))
      (matToEnd R (ofWeights a₁w a₂w b₁w b₂w c₁w c₂w))
      (matToEnd R (ofWeights a₁v a₂v b₁v b₂v c₁v c₂v)) ↔
      ybEquations13 a₁u a₂u b₁u b₂u c₁u c₂u a₁w a₂w b₁w b₂w c₁w c₂w
        a₁v a₂v b₁v b₂v c₁v c₂v := by
  rw [isSolution_matToEnd_iff_mat8, sub_eq_zero, ← Matrix.ext_iff]
  constructor
  · intro h
    rw [leg12_ofWeights_eq, leg23_ofWeights_eq, leg12_ofWeights_eq,
      leg23_ofWeights_eq, leg12_ofWeights_eq, leg23_ofWeights_eq] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_eight, Matrix.of_apply] at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h22 := h 2 2
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h22; linear_combination -h22
    · have h11 := h 1 1
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h11; linear_combination -h11
    · have h12 := h 1 2
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h12; linear_combination -h12
    · have h21 := h 2 1
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h21; linear_combination -h21
    · have h24 := h 2 4
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h24; linear_combination h24
    · have h33 := h 3 3
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h33; linear_combination h33
    · have h35 := h 3 5
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h35; linear_combination h35
    · have h42 := h 4 2
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h42; linear_combination h42
    · have h44 := h 4 4
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h44; linear_combination h44
    · have h53 := h 5 3
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h53; linear_combination h53
    · have h56 := h 5 6
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h56; linear_combination -h56
    · have h65 := h 6 5
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h65; linear_combination -h65
    · have h66 := h 6 6
      simp only [Fin.reduceEq, true_and, false_and, or_true, or_false, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add] at h66; linear_combination -h66
  · intro heq i j
    fin_cases i
    · exact isSolution_ofWeights_bwd_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inl rfl)
    · exact isSolution_ofWeights_bwd_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inr rfl)
    · exact isSolution_ofWeights_bwd_row23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inl rfl)
    · exact isSolution_ofWeights_bwd_row23 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inr rfl)
    · exact isSolution_ofWeights_bwd_row45 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inl rfl)
    · exact isSolution_ofWeights_bwd_row45 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inr rfl)
    · exact isSolution_ofWeights_bwd_row67 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inl rfl)
    · exact isSolution_ofWeights_bwd_row67 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq j (Or.inr rfl)

end EightByEight

/-! ### 2. Complete Solution of the Six-Vertex Yang-Baxter Equation on $S$ -/

section SolveOnS

variable {K : Type*} [Field K]

/-- Consistency condition for solving $[[u, w, v]] = 0$ for $w$ in terms of $u, v$:
$(a_1^*(u) - a_2(u)) b_1(v) = (a_2^*(v) - a_1(v)) b_1(u)$ and
$(a_1^*(v) - a_2(v)) b_2(u) = (a_2^*(u) - a_1(u)) b_2(v)$. -/
def IsYBComposableWeights (u v : Matrix (Fin 4) (Fin 4) K) : Prop :=
  (wA1 (dualMat u) - wA2 u) * wB1 v = (wA2 (dualMat v) - wA1 v) * wB1 u ∧
  (wA1 (dualMat v) - wA2 v) * wB2 u = (wA2 (dualMat u) - wA1 u) * wB2 v

theorem isYBComposableWeights_def (u v : Matrix (Fin 4) (Fin 4) K) :
    IsYBComposableWeights u v =
      ((wA1 (dualMat u) - wA2 u) * wB1 v = (wA2 (dualMat v) - wA1 v) * wB1 u ∧
       (wA1 (dualMat v) - wA2 v) * wB2 u = (wA2 (dualMat u) - wA1 u) * wB2 v) := rfl

/-- Canonical representative `ybComposeMat u v` for the middle solution $w$ of $[[u, w, v]] = 0$
normalized by $c_1(w) = c_1(u) c_1(v)$ and $c_2(w) = c_2(u) c_2(v)$. -/
def ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights
    (wA1 u * wA1 v - wB1 v * wB2 u)
    (wA2 u * wA2 v - wB1 u * wB2 v)
    (wA1 (dualMat u) * wB1 v + wA1 v * wB1 u)
    (wA1 (dualMat v) * wB2 u + wA1 u * wB2 v)
    (wC1 u * wC1 v)
    (wC2 u * wC2 v)

theorem ybComposeMat_def (u v : Matrix (Fin 4) (Fin 4) K) :
    ybComposeMat u v = ofWeights
      (wA1 u * wA1 v - wB1 v * wB2 u)
      (wA2 u * wA2 v - wB1 u * wB2 v)
      (wA1 (dualMat u) * wB1 v + wA1 v * wB1 u)
      (wA1 (dualMat v) * wB2 u + wA1 u * wB2 v)
      (wC1 u * wC1 v)
      (wC2 u * wC2 v) := rfl

@[simp] theorem isSixVertexMat_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    IsSixVertexMat (ybComposeMat u v) := isSixVertexMat_ofWeights ..
@[simp, grind =] theorem wA1_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    wA1 (ybComposeMat u v) = wA1 u * wA1 v - wB1 v * wB2 u := rfl
@[simp, grind =] theorem wA2_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    wA2 (ybComposeMat u v) = wA2 u * wA2 v - wB1 u * wB2 v := rfl
@[simp, grind =] theorem wB1_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    wB1 (ybComposeMat u v) = wA1 (dualMat u) * wB1 v + wA1 v * wB1 u := rfl
@[simp, grind =] theorem wB2_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    wB2 (ybComposeMat u v) = wA1 (dualMat v) * wB2 u + wA1 u * wB2 v := rfl
@[simp, grind =] theorem wC1_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    wC1 (ybComposeMat u v) = wC1 u * wC1 v := rfl
@[simp, grind =] theorem wC2_ybComposeMat (u v : Matrix (Fin 4) (Fin 4) K) :
    wC2 (ybComposeMat u v) = wC2 u * wC2 v := rfl

/-- Alternative expression for $b_1(w)$ when `IsYBComposableWeights u v` holds. -/
theorem wB1_ybComposeMat_alt {u v : Matrix (Fin 4) (Fin 4) K} (h : IsYBComposableWeights u v) :
    wB1 (ybComposeMat u v) = wA2 (dualMat v) * wB1 u + wA2 u * wB1 v := by
  rw [wB1_ybComposeMat]; linear_combination h.1

/-- Alternative expression for $b_2(w)$ when `IsYBComposableWeights u v` holds. -/
theorem wB2_ybComposeMat_alt {u v : Matrix (Fin 4) (Fin 4) K} (h : IsYBComposableWeights u v) :
    wB2 (ybComposeMat u v) = wA2 (dualMat u) * wB2 v + wA2 v * wB2 u := by
  rw [wB2_ybComposeMat]; linear_combination h.2

/-- Homogeneity of `ybComposeMat` under unit scalar multiplication in the left factor. -/
@[simp, grind =] theorem ybComposeMat_smul_left (c : Kˣ) (u v : Matrix (Fin 4) (Fin 4) K) :
    ybComposeMat (c.1 • u) v = c.1 • ybComposeMat u v := by
  rw [ybComposeMat_def, ybComposeMat_def, ofWeights_smul]; congr 1 <;>
    simp [smul_eq_mul] <;> ring

/-- Homogeneity of `ybComposeMat` under unit scalar multiplication in the right factor. -/
@[simp, grind =] theorem ybComposeMat_smul_right (c : Kˣ) (u v : Matrix (Fin 4) (Fin 4) K) :
    ybComposeMat u (c.1 • v) = c.1 • ybComposeMat u v := by
  rw [ybComposeMat_def, ybComposeMat_def, ofWeights_smul]; congr 1 <;>
    simp [smul_eq_mul] <;> ring

/-- Invariance of `IsYBComposableWeights` under unit scalar multiplication in either factor. -/
@[simp, grind =] theorem isYBComposableWeights_smul_left_iff (c : Kˣ)
    (u v : Matrix (Fin 4) (Fin 4) K) :
    IsYBComposableWeights (c.1 • u) v ↔ IsYBComposableWeights u v := by
  simp only [IsYBComposableWeights, dualMat_smul_unit, wA1_smul, wA2_smul, wB1_smul, wB2_smul,
    smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_left_cancel₀ c.ne_zero (by linear_combination h1),
      mul_left_cancel₀ c.ne_zero (by linear_combination h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination c.1 * h1, by linear_combination c.1 * h2⟩

@[simp, grind =] theorem isYBComposableWeights_smul_right_iff (c : Kˣ)
    (u v : Matrix (Fin 4) (Fin 4) K) :
    IsYBComposableWeights u (c.1 • v) ↔ IsYBComposableWeights u v := by
  simp only [IsYBComposableWeights, dualMat_smul_unit, wA1_smul, wA2_smul, wB1_smul, wB2_smul,
    smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mul_left_cancel₀ c.ne_zero (by linear_combination h1),
      mul_left_cancel₀ c.ne_zero (by linear_combination h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination c.1 * h1, by linear_combination c.1 * h2⟩

/-- Sufficiency of Theorem 2.2(1): if $a_1(u), a_2(u), a_1(v), a_2(v) \neq 0$ and
`IsYBComposableWeights u v`, then `ybComposeMat u v` solves $[[u, w, v]] = 0$. -/
theorem isSolution_ybComposeMat {u v : Matrix (Fin 4) (Fin 4) K}
    (hu : IsSixVertexMat u) (hv : IsSixVertexMat v)
    (ha1u : wA1 u ≠ 0) (ha2u : wA2 u ≠ 0) (ha1v : wA1 v ≠ 0) (ha2v : wA2 v ≠ 0)
    (hcomp : IsYBComposableWeights u v) :
    IsSolution (matToEnd K u) (matToEnd K (ybComposeMat u v)) (matToEnd K v) := by
  rw [ybComposeMat_def, hu.eq, hv.eq]
  simp only [wA1_ofWeights, wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights,
    wC2_ofWeights]
  rw [isSolution_ofWeights_iff]
  have hdu1 : wA1 u * wA1 (dualMat (ofWeights (wA1 u) (wA2 u) (wB1 u) (wB2 u) (wC1 u) (wC2 u))) =
      wC1 u * wC2 u - wB1 u * wB2 u := by
    rw [← hu.eq]; exact mul_wA1_dualMat ha1u
  have hdu2 : wA2 u * wA2 (dualMat (ofWeights (wA1 u) (wA2 u) (wB1 u) (wB2 u) (wC1 u) (wC2 u))) =
      wC1 u * wC2 u - wB1 u * wB2 u := by
    rw [← hu.eq]; exact mul_wA2_dualMat ha2u
  have hdv1 : wA1 v * wA1 (dualMat (ofWeights (wA1 v) (wA2 v) (wB1 v) (wB2 v) (wC1 v) (wC2 v))) =
      wC1 v * wC2 v - wB1 v * wB2 v := by
    rw [← hv.eq]; exact mul_wA1_dualMat ha1v
  have hdv2 : wA2 v * wA2 (dualMat (ofWeights (wA1 v) (wA2 v) (wB1 v) (wB2 v) (wC1 v) (wC2 v))) =
      wC1 v * wC2 v - wB1 v * wB2 v := by
    rw [← hv.eq]; exact mul_wA2_dualMat ha2v
  have hcomp' :
      (wA1 (dualMat (ofWeights (wA1 u) (wA2 u) (wB1 u) (wB2 u) (wC1 u) (wC2 u))) - wA2 u) *
        wB1 v =
      (wA2 (dualMat (ofWeights (wA1 v) (wA2 v) (wB1 v) (wB2 v) (wC1 v) (wC2 v))) - wA1 v) *
        wB1 u ∧
      (wA1 (dualMat (ofWeights (wA1 v) (wA2 v) (wB1 v) (wB2 v) (wC1 v) (wC2 v))) - wA2 v) *
        wB2 u =
      (wA2 (dualMat (ofWeights (wA1 u) (wA2 u) (wB1 u) (wB2 u) (wC1 u) (wC2 u))) - wA1 u) *
        wB2 v := by
    rw [← hu.eq, ← hv.eq]; exact hcomp
  rcases hcomp' with ⟨hc1, hc2⟩
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · linear_combination -wB1 v * wC1 v * hdu1
  · linear_combination -wB2 u * wC1 u * hdv1
  · linear_combination -wB1 v * wC2 v * hdu1
  · ring
  · linear_combination -wB1 u * wC1 u * hdv2 - wA2 v * wC1 u * hc1
  · linear_combination -wB2 u * wC2 u * hdv1
  · ring
  · linear_combination -wB2 v * wC1 v * hdu2 - wA2 u * wC1 v * hc2
  · linear_combination -wB1 u * wC2 u * hdv2 - wA2 v * wC2 u * hc1
  · linear_combination -wB2 v * wC2 v * hdu2 - wA2 u * wC2 v * hc2
  · ring

/-- Theorem 2.2(1): for $u, w, v \in S$, $[[u, w, v]] = 0$ holds if and only if
`IsYBComposableWeights u.1 v.1` holds and $w = c \cdot \mathrm{ybComposeMat}(u, v)$ for some
(unique) unit $c \in K^\times$. -/
theorem isSolution_sixVertexS_iff_compose {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw : w ∈ SixVertexS K) (hv : v ∈ SixVertexS K) :
    IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      IsYBComposableWeights u.1 v.1 ∧ ∃ c : Kˣ, w.1 = c.1 • ybComposeMat u.1 v.1 := by
  have ha1u := wA1_ne_zero_of_mem_sixVertexS hu
  have ha2u := wA2_ne_zero_of_mem_sixVertexS hu
  have ha1v := wA1_ne_zero_of_mem_sixVertexS hv
  have ha2v := wA2_ne_zero_of_mem_sixVertexS hv
  refine ⟨fun hsol ↦ ?_, fun ⟨hcomp, c, hwc⟩ ↦ ?_⟩
  · rw [hu.1.eq, hw.1.eq, hv.1.eq, isSolution_ofWeights_iff] at hsol
    rcases hsol with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
    have hc12 : wC1 u.1 * wC1 v.1 ≠ 0 := mul_ne_zero hu.2.1 hv.2.1
    let c₀ : K := wC1 w.1 / (wC1 u.1 * wC1 v.1)
    have hc₀_ne : c₀ ≠ 0 := div_ne_zero hw.2.1 hc12
    let c : Kˣ := Units.mk0 c₀ hc₀_ne
    have hwc1 : wC1 w.1 = c.1 * (wC1 u.1 * wC1 v.1) := (div_mul_cancel₀ _ hc12).symm
    have hwc2 : wC2 w.1 = c.1 * (wC2 u.1 * wC2 v.1) := by
      apply mul_right_cancel₀ hc12
      linear_combination -e1 + wC2 u.1 * wC2 v.1 * hwc1
    have hwa1 : wA1 w.1 = c.1 * (wA1 u.1 * wA1 v.1 - wB1 v.1 * wB2 u.1) := by
      apply mul_right_cancel₀ hc12
      linear_combination e2 + (wA1 u.1 * wA1 v.1 - wB1 v.1 * wB2 u.1) * hwc1
    have hwa2 : wA2 w.1 = c.1 * (wA2 u.1 * wA2 v.1 - wB1 u.1 * wB2 v.1) := by
      apply mul_right_cancel₀ hc12
      linear_combination e6 + (wA2 u.1 * wA2 v.1 - wB1 u.1 * wB2 v.1) * hwc1
    have hdu1 := mul_wA1_dualMat ha1u
    have hdu2 := mul_wA2_dualMat ha2u
    have hdv1 := mul_wA1_dualMat ha1v
    have hdv2 := mul_wA2_dualMat ha2v
    have hwb1 : wB1 w.1 = c.1 * (wA1 (dualMat u.1) * wB1 v.1 + wA1 v.1 * wB1 u.1) := by
      apply mul_right_cancel₀ (mul_ne_zero ha1u hv.2.1)
      linear_combination -e3 + wB1 u.1 * wC1 v.1 * hwa1 + wB1 v.1 * wC2 u.1 * hwc1 -
        c.1 * (wB1 v.1 * wC1 v.1 * hdu1)
    have hwb1' : wB1 w.1 = c.1 * (wA2 (dualMat v.1) * wB1 u.1 + wA2 u.1 * wB1 v.1) := by
      apply mul_right_cancel₀ (mul_ne_zero ha2v hu.2.1)
      linear_combination -e7 + wB1 v.1 * wC1 u.1 * hwa2 + wB1 u.1 * wC2 v.1 * hwc1 -
        c.1 * (wB1 u.1 * wC1 u.1 * hdv2)
    have hwb2 : wB2 w.1 = c.1 * (wA1 (dualMat v.1) * wB2 u.1 + wA1 u.1 * wB2 v.1) := by
      apply mul_right_cancel₀ (mul_ne_zero ha1v hu.2.1)
      linear_combination -e4 + wB2 v.1 * wC1 u.1 * hwa1 + wB2 u.1 * wC2 v.1 * hwc1 -
        c.1 * (wB2 u.1 * wC1 u.1 * hdv1)
    have hwb2' : wB2 w.1 = c.1 * (wA2 (dualMat u.1) * wB2 v.1 + wA2 v.1 * wB2 u.1) := by
      apply mul_right_cancel₀ (mul_ne_zero ha2u hv.2.1)
      linear_combination -e10 + wB2 u.1 * wC1 v.1 * hwa2 + wB2 v.1 * wC2 u.1 * hwc1 -
        c.1 * (wB2 v.1 * wC1 v.1 * hdu2)
    have hcomp : IsYBComposableWeights u.1 v.1 := by
      have h1 := mul_left_cancel₀ c.ne_zero (hwb1.symm.trans hwb1')
      have h2 := mul_left_cancel₀ c.ne_zero (hwb2.symm.trans hwb2')
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    refine ⟨hcomp, c, ?_⟩
    apply hw.1.ext ((isSixVertexMat_ybComposeMat u.1 v.1).smul c.1) <;>
      simp [hwa1, hwa2, hwb1, hwb2, hwc1, hwc2, smul_eq_mul]
  · rw [hwc, _root_.map_smul, isSolution_units_smul_middle_iff]
    exact isSolution_ybComposeMat hu.1 hv.1 ha1u ha2u ha1v ha2v hcomp

/-- Uniqueness of the scalar factor in Theorem 2.2(1) for $w \in S$. -/
theorem ybComposeMat_scalar_unique {u w v : GL (Fin 4) K} (hw : w ∈ SixVertexS K)
    {c₁ c₂ : Kˣ} (h1 : w.1 = c₁.1 • ybComposeMat u.1 v.1)
    (h2 : w.1 = c₂.1 • ybComposeMat u.1 v.1) : c₁ = c₂ := by
  have heq : c₁.1 * (wC1 u.1 * wC1 v.1) = c₂.1 * (wC1 u.1 * wC1 v.1) := by
    have := congrArg wC1 (h1.symm.trans h2); simpa [smul_eq_mul] using this
  have hne : c₁.1 * (wC1 u.1 * wC1 v.1) ≠ 0 := by
    have := congrArg wC1 h1; rw [wC1_smul, wC1_ybComposeMat, smul_eq_mul] at this
    exact this ▸ hw.2.1
  exact Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul hne) heq)

/-- Canonical representative `ybLeftSolveMat w v` for solving $[[u, w, v]] = 0$ for $u$ in terms
of $w$ and $v$ (Theorem 2.2(2)). -/
def ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights
    (wA1 w * wA1 (dualMat v) + wB1 v * wB2 w)
    (wA2 w * wA2 (dualMat v) + wB1 w * wB2 v)
    (wB1 w * wA2 v - wB1 v * wA2 w)
    (wA1 v * wB2 w - wA1 w * wB2 v)
    (wC1 w * wC2 v)
    (wC1 v * wC2 w)

theorem ybLeftSolveMat_def (w v : Matrix (Fin 4) (Fin 4) K) :
    ybLeftSolveMat w v = ofWeights
      (wA1 w * wA1 (dualMat v) + wB1 v * wB2 w)
      (wA2 w * wA2 (dualMat v) + wB1 w * wB2 v)
      (wB1 w * wA2 v - wB1 v * wA2 w)
      (wA1 v * wB2 w - wA1 w * wB2 v)
      (wC1 w * wC2 v)
      (wC1 v * wC2 w) := rfl

@[simp] theorem isSixVertexMat_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    IsSixVertexMat (ybLeftSolveMat w v) := isSixVertexMat_ofWeights ..
@[simp, grind =] theorem wA1_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    wA1 (ybLeftSolveMat w v) = wA1 w * wA1 (dualMat v) + wB1 v * wB2 w := rfl
@[simp, grind =] theorem wA2_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    wA2 (ybLeftSolveMat w v) = wA2 w * wA2 (dualMat v) + wB1 w * wB2 v := rfl
@[simp, grind =] theorem wB1_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    wB1 (ybLeftSolveMat w v) = wB1 w * wA2 v - wB1 v * wA2 w := rfl
@[simp, grind =] theorem wB2_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    wB2 (ybLeftSolveMat w v) = wA1 v * wB2 w - wA1 w * wB2 v := rfl
@[simp, grind =] theorem wC1_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    wC1 (ybLeftSolveMat w v) = wC1 w * wC2 v := rfl
@[simp, grind =] theorem wC2_ybLeftSolveMat (w v : Matrix (Fin 4) (Fin 4) K) :
    wC2 (ybLeftSolveMat w v) = wC1 v * wC2 w := rfl

/-- Alternative expression for $b_1(u)$ in Theorem 2.2(2) (line 171). -/
theorem wB1_ybLeftSolveMat_alt {w v : Matrix (Fin 4) (Fin 4) K}
    (h : (wA2 w - wA1 (dualMat w)) * wB1 v = (wA2 v - wA1 (dualMat v)) * wB1 w) :
    wB1 (ybLeftSolveMat w v) = wB1 w * wA1 (dualMat v) - wB1 v * wA1 (dualMat w) := by
  rw [wB1_ybLeftSolveMat]; linear_combination -h

/-- Alternative expression for $b_2(u)$ in Theorem 2.2(2) (line 173). -/
theorem wB2_ybLeftSolveMat_alt {w v : Matrix (Fin 4) (Fin 4) K}
    (h : (wA2 (dualMat w) - wA1 w) * wB2 v = (wA2 (dualMat v) - wA1 v) * wB2 w) :
    wB2 (ybLeftSolveMat w v) = wA2 (dualMat v) * wB2 w - wA2 (dualMat w) * wB2 v := by
  rw [wB2_ybLeftSolveMat]; linear_combination h

/-- Canonical representative `ybRightSolveMat u w` for solving $[[u, w, v]] = 0$ for $v$ in terms
of $u$ and $w$ (Theorem 2.2(3)). -/
def ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights
    (wA1 w * wA1 (dualMat u) + wB1 w * wB2 u)
    (wA2 w * wA2 (dualMat u) + wB1 u * wB2 w)
    (wB1 w * wA1 u - wB1 u * wA1 w)
    (wA1 (dualMat u) * wB2 w - wA1 (dualMat w) * wB2 u)
    (wC1 w * wC2 u)
    (wC1 u * wC2 w)

theorem ybRightSolveMat_def (u w : Matrix (Fin 4) (Fin 4) K) :
    ybRightSolveMat u w = ofWeights
      (wA1 w * wA1 (dualMat u) + wB1 w * wB2 u)
      (wA2 w * wA2 (dualMat u) + wB1 u * wB2 w)
      (wB1 w * wA1 u - wB1 u * wA1 w)
      (wA1 (dualMat u) * wB2 w - wA1 (dualMat w) * wB2 u)
      (wC1 w * wC2 u)
      (wC1 u * wC2 w) := rfl

@[simp] theorem isSixVertexMat_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    IsSixVertexMat (ybRightSolveMat u w) := isSixVertexMat_ofWeights ..
@[simp, grind =] theorem wA1_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    wA1 (ybRightSolveMat u w) = wA1 w * wA1 (dualMat u) + wB1 w * wB2 u := rfl
@[simp, grind =] theorem wA2_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    wA2 (ybRightSolveMat u w) = wA2 w * wA2 (dualMat u) + wB1 u * wB2 w := rfl
@[simp, grind =] theorem wB1_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    wB1 (ybRightSolveMat u w) = wB1 w * wA1 u - wB1 u * wA1 w := rfl
@[simp, grind =] theorem wB2_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    wB2 (ybRightSolveMat u w) = wA1 (dualMat u) * wB2 w - wA1 (dualMat w) * wB2 u := rfl
@[simp, grind =] theorem wC1_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    wC1 (ybRightSolveMat u w) = wC1 w * wC2 u := rfl
@[simp, grind =] theorem wC2_ybRightSolveMat (u w : Matrix (Fin 4) (Fin 4) K) :
    wC2 (ybRightSolveMat u w) = wC1 u * wC2 w := rfl

/-- Alternative expression for $b_1(v)$ in Theorem 2.2(3) (line 192). -/
theorem wB1_ybRightSolveMat_alt {u w : Matrix (Fin 4) (Fin 4) K}
    (h : (wA1 u - wA2 (dualMat u)) * wB1 w = (wA1 w - wA2 (dualMat w)) * wB1 u) :
    wB1 (ybRightSolveMat u w) = wB1 w * wA2 (dualMat u) - wB1 u * wA2 (dualMat w) := by
  rw [wB1_ybRightSolveMat]; linear_combination h

/-- Alternative expression for $b_2(v)$ in Theorem 2.2(3) (line 193). -/
theorem wB2_ybRightSolveMat_alt {u w : Matrix (Fin 4) (Fin 4) K}
    (h : (wA2 u - wA1 (dualMat u)) * wB2 w = (wA2 w - wA1 (dualMat w)) * wB2 u) :
    wB2 (ybRightSolveMat u w) = wA2 u * wB2 w - wA2 w * wB2 u := by
  rw [wB2_ybRightSolveMat]; linear_combination -h

/-- Uniqueness of the scalar factor in Theorem 2.2(2) for $u \in S$. -/
theorem ybLeftSolveMat_scalar_unique {u w v : GL (Fin 4) K} (hu : u ∈ SixVertexS K)
    {c₁ c₂ : Kˣ} (h1 : u.1 = c₁.1 • ybLeftSolveMat w.1 v.1)
    (h2 : u.1 = c₂.1 • ybLeftSolveMat w.1 v.1) : c₁ = c₂ := by
  have heq : c₁.1 * (wC1 w.1 * wC2 v.1) = c₂.1 * (wC1 w.1 * wC2 v.1) := by
    have := congrArg wC1 (h1.symm.trans h2)
    simpa [smul_eq_mul] using this
  have hne : c₁.1 * (wC1 w.1 * wC2 v.1) ≠ 0 := by
    have := congrArg wC1 h1
    rw [wC1_smul, wC1_ybLeftSolveMat, smul_eq_mul] at this
    exact this ▸ hu.2.1
  exact Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul hne) heq)

/-- Uniqueness of the scalar factor in Theorem 2.2(3) for $v \in S$. -/
theorem ybRightSolveMat_scalar_unique {u w v : GL (Fin 4) K} (hv : v ∈ SixVertexS K)
    {c₁ c₂ : Kˣ} (h1 : v.1 = c₁.1 • ybRightSolveMat u.1 w.1)
    (h2 : v.1 = c₂.1 • ybRightSolveMat u.1 w.1) : c₁ = c₂ := by
  have heq : c₁.1 * (wC1 w.1 * wC2 u.1) = c₂.1 * (wC1 w.1 * wC2 u.1) := by
    have := congrArg wC1 (h1.symm.trans h2)
    simpa [smul_eq_mul] using this
  have hne : c₁.1 * (wC1 w.1 * wC2 u.1) ≠ 0 := by
    have := congrArg wC1 h1
    rw [wC1_smul, wC1_ybRightSolveMat, smul_eq_mul] at this
    exact this ▸ hv.2.1
  exact Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul hne) heq)

private lemma isYBComposableWeights_inv_right_iff {w v : GL (Fin 4) K}
    (hv : v ∈ SixVertexS K) :
    IsYBComposableWeights w.1 (v⁻¹ : GL (Fin 4) K).1 ↔
      (wA2 w.1 - wA1 (dualMat w.1)) * wB1 v.1 = (wA2 v.1 - wA1 (dualMat v.1)) * wB1 w.1 ∧
      (wA2 (dualMat w.1) - wA1 w.1) * wB2 v.1 = (wA2 (dualMat v.1) - wA1 v.1) * wB2 w.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hv
  rw [coe_inv_eq_inv_smul_dualMat hv.1]
  change IsYBComposableWeights w.1 ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat v.1) ↔ _
  rw [isYBComposableWeights_smul_right_iff, isYBComposableWeights_def, dualMat_dualMat hv.1,
    wB1_dualMat, wB2_dualMat]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination h2⟩

private lemma isYBComposableWeights_inv_left_iff {u w : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) :
    IsYBComposableWeights (u⁻¹ : GL (Fin 4) K).1 w.1 ↔
      (wA1 u.1 - wA2 (dualMat u.1)) * wB1 w.1 = (wA1 w.1 - wA2 (dualMat w.1)) * wB1 u.1 ∧
      (wA2 u.1 - wA1 (dualMat u.1)) * wB2 w.1 = (wA2 w.1 - wA1 (dualMat w.1)) * wB2 u.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu
  rw [coe_inv_eq_inv_smul_dualMat hu.1]
  change IsYBComposableWeights ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat u.1) w.1 ↔ _
  rw [isYBComposableWeights_smul_left_iff, isYBComposableWeights_def, dualMat_dualMat hu.1,
    wB1_dualMat, wB2_dualMat]
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨by linear_combination h1, by linear_combination -h2⟩

private lemma ybComposeMat_inv_right {w v : GL (Fin 4) K}
    (hw : w ∈ SixVertexS K) (hv : v ∈ SixVertexS K)
    (hcomp : (wA2 w.1 - wA1 (dualMat w.1)) * wB1 v.1 =
      (wA2 v.1 - wA1 (dualMat v.1)) * wB1 w.1) :
    ybComposeMat w.1 (v⁻¹ : GL (Fin 4) K).1 =
      (wC1 v.1 * wC2 v.1 - wB1 v.1 * wB2 v.1)⁻¹ • ybLeftSolveMat w.1 v.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hv
  have ha1w := wA1_ne_zero_of_mem_sixVertexS hw
  have ha1v := wA1_ne_zero_of_mem_sixVertexS hv
  have ha2v := wA2_ne_zero_of_mem_sixVertexS hv
  rw [coe_inv_eq_inv_smul_dualMat hv.1]
  change ybComposeMat w.1 ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat v.1) = _
  rw [ybComposeMat_smul_right]
  apply ((isSixVertexMat_ybComposeMat w.1 (dualMat v.1)).smul _).ext
    ((isSixVertexMat_ofWeights ..).smul _)
  · simp only [Units.val_mk0, wA1_smul, wA1_ybComposeMat, wA1_dualMat, wB1_dualMat,
      wA1_ofWeights, smul_eq_mul]; field_simp [hd, ha1v]; ring
  · simp only [Units.val_mk0, wA2_smul, wA2_ybComposeMat, wA2_dualMat, wB2_dualMat,
      wA2_ofWeights, smul_eq_mul]; field_simp [hd, ha2v]; ring
  · have hcomp' := hcomp
    rw [wA1_dualMat, wA1_dualMat] at hcomp'
    simp only [Units.val_mk0, wB1_smul, wB1_ybComposeMat, wB1_dualMat, wA1_dualMat,
      wB1_ofWeights, smul_eq_mul]
    field_simp [hd, ha1w, ha1v] at hcomp' ⊢; linear_combination hcomp'
  · simp only [Units.val_mk0, wB2_smul, wB2_ybComposeMat, dualMat_dualMat hv.1, wB2_dualMat,
      wB2_ofWeights, smul_eq_mul]; ring
  · simp only [Units.val_mk0, wC1_smul, wC1_ybComposeMat, wC1_dualMat, wC1_ofWeights, smul_eq_mul]
  · simp only [Units.val_mk0, wC2_smul, wC2_ybComposeMat, wC2_dualMat, wC2_ofWeights, smul_eq_mul]
    ring

private lemma ybComposeMat_inv_left {u : GL (Fin 4) K} (w : GL (Fin 4) K)
    (hu : u ∈ SixVertexS K) :
    ybComposeMat (u⁻¹ : GL (Fin 4) K).1 w.1 =
      (wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1)⁻¹ • ybRightSolveMat u.1 w.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu
  have ha1u := wA1_ne_zero_of_mem_sixVertexS hu
  have ha2u := wA2_ne_zero_of_mem_sixVertexS hu
  rw [coe_inv_eq_inv_smul_dualMat hu.1]
  change ybComposeMat ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat u.1) w.1 = _
  rw [ybComposeMat_smul_left]
  apply ((isSixVertexMat_ybComposeMat (dualMat u.1) w.1).smul _).ext
    ((isSixVertexMat_ofWeights ..).smul _)
  · simp only [Units.val_mk0, wA1_smul, wA1_ybComposeMat, wA1_dualMat, wB2_dualMat,
      wA1_ofWeights, smul_eq_mul]; field_simp [hd, ha1u]; ring
  · simp only [Units.val_mk0, wA2_smul, wA2_ybComposeMat, wA2_dualMat, wB1_dualMat,
      wA2_ofWeights, smul_eq_mul]; field_simp [hd, ha2u]; ring
  · simp only [Units.val_mk0, wB1_smul, wB1_ybComposeMat, dualMat_dualMat hu.1, wB1_dualMat,
      wB1_ofWeights, smul_eq_mul]; ring
  · simp only [Units.val_mk0, wB2_smul, wB2_ybComposeMat, wB2_dualMat,
      wB2_ofWeights, smul_eq_mul]; ring
  · simp only [Units.val_mk0, wC1_smul, wC1_ybComposeMat, wC1_dualMat, wC1_ofWeights, smul_eq_mul]
    ring
  · simp only [Units.val_mk0, wC2_smul, wC2_ybComposeMat, wC2_dualMat, wC2_ofWeights, smul_eq_mul]

/-- Theorem 2.2(2): solving $[[u, w, v]] = 0$ for $u \in S$ in terms of $w, v \in S$. -/
theorem isSolution_sixVertexS_iff_leftSolve {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw : w ∈ SixVertexS K) (hv : v ∈ SixVertexS K) :
    IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      ((wA2 w.1 - wA1 (dualMat w.1)) * wB1 v.1 = (wA2 v.1 - wA1 (dualMat v.1)) * wB1 w.1 ∧
       (wA2 (dualMat w.1) - wA1 w.1) * wB2 v.1 = (wA2 (dualMat v.1) - wA1 v.1) * wB2 w.1) ∧
      ∃ c : Kˣ, u.1 = c.1 • ybLeftSolveMat w.1 v.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hv
  have hiff := isSolution_units_iff_right_inv (glToAut K u) (glToAut K w) (glToAut K v)
  simp only [coe_glToAut, ← map_inv] at hiff
  rw [hiff, isSolution_sixVertexS_iff_compose hw hu (inv_mem_sixVertexS hv),
    isYBComposableWeights_inv_right_iff hv]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, c, hc⟩
    rw [ybComposeMat_inv_right hw hv hc1] at hc
    refine ⟨⟨hc1, hc2⟩, c * Units.mk0 _ (inv_ne_zero hd), ?_⟩
    rw [hc, Units.val_mul, Units.val_mk0, mul_smul]
  · rintro ⟨⟨hc1, hc2⟩, c, hc⟩
    refine ⟨⟨hc1, hc2⟩, c * Units.mk0 _ hd, ?_⟩
    rw [ybComposeMat_inv_right hw hv hc1, hc, Units.val_mul, Units.val_mk0, smul_smul,
      mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- Theorem 2.2(3): solving $[[u, w, v]] = 0$ for $v \in S$ in terms of $u, w \in S$. -/
theorem isSolution_sixVertexS_iff_rightSolve {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw : w ∈ SixVertexS K) (hv : v ∈ SixVertexS K) :
    IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      ((wA1 u.1 - wA2 (dualMat u.1)) * wB1 w.1 = (wA1 w.1 - wA2 (dualMat w.1)) * wB1 u.1 ∧
       (wA2 u.1 - wA1 (dualMat u.1)) * wB2 w.1 = (wA2 w.1 - wA1 (dualMat w.1)) * wB2 u.1) ∧
      ∃ c : Kˣ, v.1 = c.1 • ybRightSolveMat u.1 w.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu
  have hiff := isSolution_units_iff_left_inv (glToAut K u) (glToAut K w) (glToAut K v)
  simp only [coe_glToAut, ← map_inv] at hiff
  rw [hiff, isSolution_sixVertexS_iff_compose (inv_mem_sixVertexS hu) hv hw,
    isYBComposableWeights_inv_left_iff hu]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, c, hc⟩
    rw [ybComposeMat_inv_left w hu] at hc
    refine ⟨⟨hc1, hc2⟩, c * Units.mk0 _ (inv_ne_zero hd), ?_⟩
    rw [hc, Units.val_mul, Units.val_mk0, mul_smul]
  · rintro ⟨⟨hc1, hc2⟩, c, hc⟩
    refine ⟨⟨hc1, hc2⟩, c * Units.mk0 _ hd, ?_⟩
    rw [ybComposeMat_inv_left w hu, hc, Units.val_mul, Units.val_mk0, smul_smul,
      mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- Full four-way equivalence of Theorem 2.2 on $S$: $[[u, w, v]] = 0$ is equivalent to each of the
three explicit solving cases (solving for $w$, for $u$, or for $v$). -/
theorem isSolution_sixVertexS_tfae {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw : w ∈ SixVertexS K) (hv : v ∈ SixVertexS K) :
    List.TFAE
      [IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1),
       IsYBComposableWeights u.1 v.1 ∧ ∃ c : Kˣ, w.1 = c.1 • ybComposeMat u.1 v.1,
       ((wA2 w.1 - wA1 (dualMat w.1)) * wB1 v.1 = (wA2 v.1 - wA1 (dualMat v.1)) * wB1 w.1 ∧
        (wA2 (dualMat w.1) - wA1 w.1) * wB2 v.1 = (wA2 (dualMat v.1) - wA1 v.1) * wB2 w.1) ∧
         ∃ c : Kˣ, u.1 = c.1 • ybLeftSolveMat w.1 v.1,
       ((wA1 u.1 - wA2 (dualMat u.1)) * wB1 w.1 = (wA1 w.1 - wA2 (dualMat w.1)) * wB1 u.1 ∧
        (wA2 u.1 - wA1 (dualMat u.1)) * wB2 w.1 = (wA2 w.1 - wA1 (dualMat w.1)) * wB2 u.1) ∧
         ∃ c : Kˣ, v.1 = c.1 • ybRightSolveMat u.1 w.1] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨isSolution_sixVertexS_iff_compose hu hw hv,
    (isSolution_sixVertexS_iff_compose hu hw hv).symm.trans
      (isSolution_sixVertexS_iff_leftSolve hu hw hv),
    (isSolution_sixVertexS_iff_leftSolve hu hw hv).symm.trans
      (isSolution_sixVertexS_iff_rightSolve hu hw hv),
    List.tfae_singleton _⟩

/-- Projective-up-to-unit uniqueness of the middle solution $w \in S$ in Theorem 2.2(1). -/
theorem isSolution_sixVertexS_unique_middle {u w₁ w₂ v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw₁ : w₁ ∈ SixVertexS K) (hw₂ : w₂ ∈ SixVertexS K)
    (hv : v ∈ SixVertexS K)
    (h1 : IsSolution (matToEnd K u.1) (matToEnd K w₁.1) (matToEnd K v.1))
    (h2 : IsSolution (matToEnd K u.1) (matToEnd K w₂.1) (matToEnd K v.1)) :
    ∃ c : Kˣ, w₁.1 = c.1 • w₂.1 := by
  obtain ⟨_, c₁, hc₁⟩ := (isSolution_sixVertexS_iff_compose hu hw₁ hv).mp h1
  obtain ⟨_, c₂, hc₂⟩ := (isSolution_sixVertexS_iff_compose hu hw₂ hv).mp h2
  exact ⟨c₁ * c₂⁻¹, by rw [hc₁, hc₂, smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]⟩

/-- Projective-up-to-unit uniqueness of the left solution $u \in S$ in Theorem 2.2(2). -/
theorem isSolution_sixVertexS_unique_left {u₁ u₂ w v : GL (Fin 4) K}
    (hu₁ : u₁ ∈ SixVertexS K) (hu₂ : u₂ ∈ SixVertexS K) (hw : w ∈ SixVertexS K)
    (hv : v ∈ SixVertexS K)
    (h1 : IsSolution (matToEnd K u₁.1) (matToEnd K w.1) (matToEnd K v.1))
    (h2 : IsSolution (matToEnd K u₂.1) (matToEnd K w.1) (matToEnd K v.1)) :
    ∃ c : Kˣ, u₁.1 = c.1 • u₂.1 := by
  obtain ⟨_, c₁, hc₁⟩ := (isSolution_sixVertexS_iff_leftSolve hu₁ hw hv).mp h1
  obtain ⟨_, c₂, hc₂⟩ := (isSolution_sixVertexS_iff_leftSolve hu₂ hw hv).mp h2
  exact ⟨c₁ * c₂⁻¹, by rw [hc₁, hc₂, smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]⟩

/-- Projective-up-to-unit uniqueness of the right solution $v \in S$ in Theorem 2.2(3). -/
theorem isSolution_sixVertexS_unique_right {u w v₁ v₂ : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hw : w ∈ SixVertexS K) (hv₁ : v₁ ∈ SixVertexS K)
    (hv₂ : v₂ ∈ SixVertexS K)
    (h1 : IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v₁.1))
    (h2 : IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v₂.1)) :
    ∃ c : Kˣ, v₁.1 = c.1 • v₂.1 := by
  obtain ⟨_, c₁, hc₁⟩ := (isSolution_sixVertexS_iff_rightSolve hu hw hv₁).mp h1
  obtain ⟨_, c₂, hc₂⟩ := (isSolution_sixVertexS_iff_rightSolve hu hw hv₂).mp h2
  exact ⟨c₁ * c₂⁻¹, by rw [hc₁, hc₂, smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]⟩

/-- Invertibility criterion for `ybComposeMat u v` in terms of $a_1$, $a_2$, and
$c_1 c_2 - b_1 b_2$. -/
theorem isUnit_ybComposeMat_iff (u v : Matrix (Fin 4) (Fin 4) K) :
    IsUnit (ybComposeMat u v) ↔
      wA1 (ybComposeMat u v) ≠ 0 ∧ wA2 (ybComposeMat u v) ≠ 0 ∧
        wC1 (ybComposeMat u v) * wC2 (ybComposeMat u v) -
          wB1 (ybComposeMat u v) * wB2 (ybComposeMat u v) ≠ 0 := by
  rw [ybComposeMat_def, isUnit_ofWeights_iff]; simp only [isUnit_iff_ne_zero]; rfl

/-- Characterization of when `ybComposeMat u.1 v.1` arises from an element of $S$ for $u, v \in S$
in terms of $a_1$, $a_2$, and $c_1 c_2 - b_1 b_2$. -/
theorem ybComposeMat_mem_sixVertexS_iff {u v : GL (Fin 4) K}
    (hu : u ∈ SixVertexS K) (hv : v ∈ SixVertexS K) :
    (∃ w ∈ SixVertexS K, w.1 = ybComposeMat u.1 v.1) ↔
      wA1 (ybComposeMat u.1 v.1) ≠ 0 ∧ wA2 (ybComposeMat u.1 v.1) ≠ 0 ∧
        wC1 (ybComposeMat u.1 v.1) * wC2 (ybComposeMat u.1 v.1) -
          wB1 (ybComposeMat u.1 v.1) * wB2 (ybComposeMat u.1 v.1) ≠ 0 := by
  refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun ⟨ha1, ha2, hd⟩ ↦ ?_⟩
  · rw [← hweq]
    exact ⟨wA1_ne_zero_of_mem_sixVertexS hw, wA2_ne_zero_of_mem_sixVertexS hw,
      wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hw⟩
  · refine ⟨glOfWeights (wA1 (ybComposeMat u.1 v.1)) (wA2 (ybComposeMat u.1 v.1))
      (wB1 (ybComposeMat u.1 v.1)) (wB2 (ybComposeMat u.1 v.1))
      (wC1 (ybComposeMat u.1 v.1)) (wC2 (ybComposeMat u.1 v.1)) ha1 ha2 hd,
      ⟨glOfWeights_mem_sixVertexSubgroup .., mul_ne_zero hu.2.1 hv.2.1,
        mul_ne_zero hu.2.2 hv.2.2⟩,
      (isSixVertexMat_ybComposeMat u.1 v.1).eq.symm⟩

/-- Over $\mathbb{C}$, `counterexampleU` does not solve $[[u, \mathrm{ybComposeMat}(u, u), u]] = 0$
because `IsYBComposableWeights counterexampleU.1 counterexampleU.1` fails ($255 \neq 170$). -/
theorem not_isSolution_counterexampleU_self :
    ¬ IsSolution (matToEnd ℂ counterexampleU.1)
      (matToEnd ℂ (ybComposeMat counterexampleU.1 counterexampleU.1))
      (matToEnd ℂ counterexampleU.1) := by
  intro hsol
  set w : GL (Fin 4) ℂ :=
    glOfWeights (-31) (-26) 280 392 121 169 (by norm_num) (by norm_num) (by norm_num)
  have hw : w ∈ SixVertexS ℂ := by
    refine ⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩ <;> simp [w]
  have hw_eq : w.1 = ybComposeMat counterexampleU.1 counterexampleU.1 := by
    apply hw.1.ext (isSixVertexMat_ybComposeMat _ _) <;>
      simp [counterexampleU, w, dualMat_def] <;> norm_num
  rw [← hw_eq] at hsol
  have hcomp :=
    ((isSolution_sixVertexS_iff_compose counterexampleU_mem_sixVertexSTimes.1 hw
      counterexampleU_mem_sixVertexSTimes.1).mp hsol).1.1
  simp only [counterexampleU, coe_glOfWeights, dualMat_def, wA1_ofWeights, wA2_ofWeights,
    wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights] at hcomp
  norm_num at hcomp

/-- Over $\mathbb{C}$, pairing `u = counterexampleU` with
`v = glOfWeights 12 2 20 7 22 26` yields a genuine Yang-Baxter solution
$[[u, \mathrm{ybComposeMat}(u, v), v]] = 0$ while refuting the literal printed consistency
condition $(a_1^*(u) - a_2(u)) b_1(v) = (a_2^*(v) - a_1(u)) b_1(u)$ in
`ybgroupoid.tex` line 140 ($1020 \neq 1070$). -/
theorem counterexample_thm22_item1_cond_ne :
    let u := counterexampleU
    let v : GL (Fin 4) ℂ :=
      glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
    IsSolution (matToEnd ℂ u.1) (matToEnd ℂ (ybComposeMat u.1 v.1)) (matToEnd ℂ v.1) ∧
      (wA1 (dualMat u.1) - wA2 u.1) * wB1 v.1 ≠
        (wA2 (dualMat v.1) - wA1 u.1) * wB1 u.1 := by
  dsimp only
  set v : GL (Fin 4) ℂ :=
    glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
  have hv : v ∈ SixVertexS ℂ := by
    refine ⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩ <;> simp [v]
  have hcomp : IsYBComposableWeights counterexampleU.1 v.1 := by
    simp only [IsYBComposableWeights, counterexampleU, v, coe_glOfWeights, dualMat_def,
      wA1_ofWeights, wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights,
      wC2_ofWeights]
    norm_num
  refine ⟨isSolution_ybComposeMat counterexampleU_mem_sixVertexSTimes.1.1 hv.1
    (wA1_ne_zero_of_mem_sixVertexS counterexampleU_mem_sixVertexSTimes.1)
    (wA2_ne_zero_of_mem_sixVertexS counterexampleU_mem_sixVertexSTimes.1)
    (wA1_ne_zero_of_mem_sixVertexS hv) (wA2_ne_zero_of_mem_sixVertexS hv) hcomp, ?_⟩
  simp only [counterexampleU, v, coe_glOfWeights, dualMat_def, wA1_ofWeights,
    wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
  norm_num

end SolveOnS

/-! ### 3. Spectral-Statistic Reformulation on $S^\times$ and Closure Dichotomy -/

section SpectralReformulation

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- On $S^\times$, `IsYBComposableWeights u.1 v.1` is equivalent to $\Delta(u) = \Delta(v^{-1})$,
i.e. $\Delta_1(u) = (a_1(v)/a_2(v))\Delta_1(v)$ and $\Delta_2(u) = (a_2(v)/a_1(v))\Delta_2(v)$. -/
theorem isYBComposableWeights_iff_deltaPair_inv {u v : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) (hv : v ∈ SixVertexSTimes K) :
    IsYBComposableWeights u.1 v.1 ↔
      deltaPair u.1 = deltaPair (v⁻¹ : GL (Fin 4) K).1 := by
  have h2 := NeZero.ne (2 : K)
  have ha1u := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2u := wA2_ne_zero_of_mem_sixVertexS hu.1
  have ha1v := wA1_ne_zero_of_mem_sixVertexS hv.1
  have ha2v := wA2_ne_zero_of_mem_sixVertexS hv.1
  rw [deltaPair_def, deltaPair_def, Prod.mk.injEq, delta1_inv hv, delta2_inv hv,
    isYBComposableWeights_def]
  have heq1 : (wA1 (dualMat u.1) - wA2 u.1) * wB1 v.1 = (wA2 (dualMat v.1) - wA1 v.1) * wB1 u.1 ↔
      delta1 u.1 = (wA1 v.1 / wA2 v.1) * delta1 v.1 := by
    rw [delta1_eq_div ha1u, delta1_eq_div ha1v, wA1_dualMat, wA2_dualMat]
    constructor <;> intro h
    · field_simp [h2, ha1u, ha2u, ha1v, ha2v, hu.2.1, hv.2.1, hv.2.2]
      have h' : ((wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1) / wA1 u.1 - wA2 u.1) * wB1 v.1 =
          ((wC1 v.1 * wC2 v.1 - wB1 v.1 * wB2 v.1) / wA2 v.1 - wA1 v.1) * wB1 u.1 := h
      field_simp [ha1u, ha2v] at h'; linear_combination -h'
    · field_simp [h2, ha1u, ha2u, ha1v, ha2v, hu.2.1, hv.2.1, hv.2.2] at h
      field_simp [ha1u, ha2v]; linear_combination -h
  have heq2 : (wA1 (dualMat v.1) - wA2 v.1) * wB2 u.1 = (wA2 (dualMat u.1) - wA1 u.1) * wB2 v.1 ↔
      delta2 u.1 = (wA2 v.1 / wA1 v.1) * delta2 v.1 := by
    rw [delta2_eq_div ha2u, delta2_eq_div ha2v, wA1_dualMat, wA2_dualMat]
    constructor <;> intro h
    · field_simp [h2, ha1u, ha2u, ha1v, ha2v, hu.2.2, hv.2.1, hv.2.2]
      have h' : ((wC1 v.1 * wC2 v.1 - wB1 v.1 * wB2 v.1) / wA1 v.1 - wA2 v.1) * wB2 u.1 =
          ((wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1) / wA2 u.1 - wA1 u.1) * wB2 v.1 := h
      field_simp [ha1v, ha2u] at h'; linear_combination h'
    · field_simp [h2, ha1u, ha2u, ha1v, ha2v, hu.2.2, hv.2.1, hv.2.2] at h
      field_simp [ha1v, ha2u]; linear_combination h
  exact and_congr heq1 heq2

/-- Corollary 2.5 on $S^\times$: four-way spectral-statistic reformulation of $[[u, w, v]] = 0$. -/
theorem isSolution_sixVertexSTimes_tfae {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) (hw : w ∈ SixVertexSTimes K) (hv : v ∈ SixVertexSTimes K) :
    List.TFAE
      [IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1),
       deltaPair u.1 = deltaPair (v⁻¹ : GL (Fin 4) K).1 ∧
         ∃ c : Kˣ, w.1 = c.1 • ybComposeMat u.1 v.1,
       deltaPair w.1 = deltaPair v.1 ∧ ∃ c : Kˣ, u.1 = c.1 • ybLeftSolveMat w.1 v.1,
       deltaPair (u⁻¹ : GL (Fin 4) K).1 = deltaPair (w⁻¹ : GL (Fin 4) K).1 ∧
         ∃ c : Kˣ, v.1 = c.1 • ybRightSolveMat u.1 w.1] := by
  have h2 := NeZero.ne (2 : K)
  have ha1u := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2u := wA2_ne_zero_of_mem_sixVertexS hu.1
  have ha1w := wA1_ne_zero_of_mem_sixVertexS hw.1
  have ha2w := wA2_ne_zero_of_mem_sixVertexS hw.1
  have ha1v := wA1_ne_zero_of_mem_sixVertexS hv.1
  have ha2v := wA2_ne_zero_of_mem_sixVertexS hv.1
  have h1 : IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      deltaPair u.1 = deltaPair (v⁻¹ : GL (Fin 4) K).1 ∧
        ∃ c : Kˣ, w.1 = c.1 • ybComposeMat u.1 v.1 := by
    rw [isSolution_sixVertexS_iff_compose hu.1 hw.1 hv.1,
      isYBComposableWeights_iff_deltaPair_inv hu hv]
  have h2_iff : IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      deltaPair w.1 = deltaPair v.1 ∧ ∃ c : Kˣ, u.1 = c.1 • ybLeftSolveMat w.1 v.1 := by
    rw [isSolution_sixVertexS_iff_leftSolve hu.1 hw.1 hv.1]
    refine and_congr_left fun _ ↦ ?_
    rw [deltaPair_def, deltaPair_def, Prod.mk.injEq, delta1_def, delta1_def, delta2_def,
      delta2_def]
    constructor <;> rintro ⟨e1, e2⟩
    · refine ⟨?_, ?_⟩
      · field_simp [h2, hw.2.1, hv.2.1]; linear_combination e1
      · field_simp [h2, hw.2.2, hv.2.2]; linear_combination -e2
    · refine ⟨?_, ?_⟩
      · field_simp [h2, hw.2.1, hv.2.1] at e1; linear_combination e1
      · field_simp [h2, hw.2.2, hv.2.2] at e2; linear_combination -e2
  have h3_iff : IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) ↔
      deltaPair (u⁻¹ : GL (Fin 4) K).1 = deltaPair (w⁻¹ : GL (Fin 4) K).1 ∧
        ∃ c : Kˣ, v.1 = c.1 • ybRightSolveMat u.1 w.1 := by
    rw [isSolution_sixVertexS_iff_rightSolve hu.1 hw.1 hv.1]
    refine and_congr_left fun _ ↦ ?_
    rw [deltaPair_def, deltaPair_def, Prod.mk.injEq, delta1_inv hu, delta1_inv hw,
      delta2_inv hu, delta2_inv hw, delta1_eq_div ha1u, delta1_eq_div ha1w,
      delta2_eq_div ha2u, delta2_eq_div ha2w]
    constructor <;> rintro ⟨e1, e2⟩
    · refine ⟨?_, ?_⟩
      · field_simp [h2, ha1u, ha2u, ha1w, ha2w, hu.2.1, hw.2.1, hu.2.2, hw.2.2]
        have e1' := e1; rw [wA2_dualMat, wA2_dualMat] at e1'
        field_simp [ha2u, ha2w] at e1'; linear_combination e1'
      · field_simp [h2, ha1u, ha2u, ha1w, ha2w, hu.2.1, hw.2.1, hu.2.2, hw.2.2]
        have e2' := e2; rw [wA1_dualMat, wA1_dualMat] at e2'
        field_simp [ha1u, ha1w] at e2'; linear_combination e2'
    · refine ⟨?_, ?_⟩
      · field_simp [h2, ha1u, ha2u, ha1w, ha2w, hu.2.1, hw.2.1, hu.2.2, hw.2.2] at e1
        rw [wA2_dualMat, wA2_dualMat]; field_simp [ha2u, ha2w]; linear_combination e1
      · field_simp [h2, ha1u, ha2u, ha1w, ha2w, hu.2.1, hw.2.1, hu.2.2, hw.2.2] at e2
        rw [wA1_dualMat, wA1_dualMat]; field_simp [ha1u, ha1w]; linear_combination e2
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨h1, h1.symm.trans h2_iff, h2_iff.symm.trans h3_iff, List.tfae_singleton _⟩

/-- Proposition 2.6: any subset $A \subseteq S^\times$ closed under the Yang-Baxter equation
consists solely of free-fermionic matrices or solely of constant-field matrices. -/
theorem closure_dichotomy_sixVertexSTimes {A : Set (GL (Fin 4) K)}
    (hA : A ⊆ SixVertexSTimes K)
    (hclosed : ∀ u ∈ A, ∀ v ∈ A,
      ∃ w ∈ A, IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1)) :
    (∀ u ∈ A, IsFreeFermionic u.1) ∨ (∀ u ∈ A, IsConstantField u.1) := by
  by_cases hff : ∀ u ∈ A, IsFreeFermionic u.1
  · exact Or.inl hff
  · push Not at hff
    obtain ⟨u₀, hu₀A, hu₀_nff⟩ := hff
    have hu₀ := hA hu₀A
    have hd1_u₀ : delta1 u₀.1 ≠ 0 := by
      intro h0
      have hd2_u₀ : delta2 u₀.1 = 0 := by
        have ha1 := wA1_ne_zero_of_mem_sixVertexS hu₀.1
        have ha2 := wA2_ne_zero_of_mem_sixVertexS hu₀.1
        rw [delta1_eq_div ha1] at h0
        have hnum : wA1 u₀.1 * wA2 u₀.1 + wB1 u₀.1 * wB2 u₀.1 - wC1 u₀.1 * wC2 u₀.1 = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right
            (mul_ne_zero (mul_ne_zero (NeZero.ne (2 : K)) ha1) hu₀.2.1)
        rw [delta2_eq_div ha2, hnum, zero_div]
      exact hu₀_nff ((isFreeFermionic_iff_deltaPair_eq_zero hu₀).mpr (Prod.ext h0 hd2_u₀))
    right; intro v hvA
    have hv := hA hvA
    obtain ⟨w, hwA, hsol⟩ := hclosed v hvA u₀ hu₀A
    have h12 : IsSolution (matToEnd K v.1) (matToEnd K w.1) (matToEnd K u₀.1) ↔
        deltaPair v.1 = deltaPair (u₀⁻¹ : GL (Fin 4) K).1 ∧
          ∃ c : Kˣ, w.1 = c.1 • ybComposeMat v.1 u₀.1 :=
      (isSolution_sixVertexSTimes_tfae hv (hA hwA) hu₀).out 1 2 rfl rfl
    have hcomp := (h12.mp hsol).1
    have hd1_eq : delta1 v.1 = (wA1 u₀.1 / wA2 u₀.1) * delta1 u₀.1 :=
      (congrArg Prod.fst hcomp).trans (delta1_inv hu₀)
    obtain ⟨w', hw'A, hsol'⟩ := hclosed u₀ hu₀A v hvA
    have h12' : IsSolution (matToEnd K u₀.1) (matToEnd K w'.1) (matToEnd K v.1) ↔
        deltaPair u₀.1 = deltaPair (v⁻¹ : GL (Fin 4) K).1 ∧
          ∃ c : Kˣ, w'.1 = c.1 • ybComposeMat u₀.1 v.1 :=
      (isSolution_sixVertexSTimes_tfae hu₀ (hA hw'A) hv).out 1 2 rfl rfl
    have hcomp' := (h12'.mp hsol').1
    have hd1_eq' : delta1 u₀.1 = (wA1 v.1 / wA2 v.1) * delta1 v.1 :=
      (congrArg Prod.fst hcomp').trans (delta1_inv hv)
    obtain ⟨w'', hw''A, hsol''⟩ := hclosed u₀ hu₀A u₀ hu₀A
    have h12'' : IsSolution (matToEnd K u₀.1) (matToEnd K w''.1) (matToEnd K u₀.1) ↔
        deltaPair u₀.1 = deltaPair (u₀⁻¹ : GL (Fin 4) K).1 ∧
          ∃ c : Kˣ, w''.1 = c.1 • ybComposeMat u₀.1 u₀.1 :=
      (isSolution_sixVertexSTimes_tfae hu₀ (hA hw''A) hu₀).out 1 2 rfl rfl
    have hcomp'' := (h12''.mp hsol'').1
    have hu₀_cf : wA1 u₀.1 = wA2 u₀.1 := by
      have hself : delta1 u₀.1 = (wA1 u₀.1 / wA2 u₀.1) * delta1 u₀.1 :=
        (congrArg Prod.fst hcomp'').trans (delta1_inv hu₀)
      have hratio : wA1 u₀.1 / wA2 u₀.1 = 1 :=
        mul_right_cancel₀ hd1_u₀ (hself.symm.trans (one_mul _).symm)
      exact (div_eq_one_iff_eq (wA2_ne_zero_of_mem_sixVertexS hu₀.1)).mp hratio
    rw [hu₀_cf, div_self (wA2_ne_zero_of_mem_sixVertexS hu₀.1), one_mul] at hd1_eq
    rw [hd1_eq] at hd1_eq'
    have hratio_v : wA1 v.1 / wA2 v.1 = 1 :=
      mul_right_cancel₀ hd1_u₀ (hd1_eq'.symm.trans (one_mul _).symm)
    exact (div_eq_one_iff_eq (wA2_ne_zero_of_mem_sixVertexS hv.1)).mp hratio_v

omit [NeZero (2 : K)] in
private lemma coe_mul_scalar_sixVertex (u : GL (Fin 4) K) (c : Kˣ) :
    (u * Matrix.GeneralLinearGroup.scalar (Fin 4) c).1 = c.1 • u.1 := by
  ext i j; simp [Matrix.mul_diagonal, mul_comm]

omit [NeZero (2 : K)] in
private lemma matToEnd_out_mk_sixVertex (u : GL (Fin 4) K) :
    ∃ c : Kˣ,
      matToEnd K u.1 =
        c.1 • matToEnd K (Quotient.out (Matrix.ProjGenLinGroup.mk u)).1 := by
  have hmk : Matrix.ProjGenLinGroup.mk (Quotient.out (Matrix.ProjGenLinGroup.mk u)) =
      Matrix.ProjGenLinGroup.mk u := Quotient.out_eq (Matrix.ProjGenLinGroup.mk u)
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
  refine ⟨c, ?_⟩
  conv_lhs => rw [← hc]
  rw [coe_mul_scalar_sixVertex, _root_.map_smul]

/-- Projective Proposition 2.6: any subset $A \subseteq \mathbb{P}(S^\times)$ closed under
the Yang-Baxter equation consists solely of free-fermionic classes or solely of
constant-field classes. -/
theorem closure_dichotomy_projSixVertexSTimes {A : Set PGL(4, K)}
    (hA : A ⊆ ProjSixVertexSTimes K)
    (hclosed : ∀ p ∈ A, ∀ q ∈ A, ∃ r ∈ A,
      IsSolution (matToEnd K (Quotient.out p).1)
        (matToEnd K (Quotient.out r).1)
        (matToEnd K (Quotient.out q).1)) :
    (∀ p ∈ A, IsFreeFermionic (Quotient.out p).1) ∨
      (∀ p ∈ A, IsConstantField (Quotient.out p).1) := by
  let Ã : Set (GL (Fin 4) K) := {u : GL (Fin 4) K | Matrix.ProjGenLinGroup.mk u ∈ A}
  have hÃ : Ã ⊆ SixVertexSTimes K := fun u hu ↦ mk_mem_projSixVertexSTimes_iff.mp (hA hu)
  have hÃ_closed : ∀ u ∈ Ã, ∀ v ∈ Ã,
      ∃ w ∈ Ã, IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1) := by
    intro u hu v hv
    obtain ⟨r, hrA, hsol⟩ := hclosed _ hu _ hv
    refine ⟨Quotient.out r, ?_, ?_⟩
    · have hmk : Matrix.ProjGenLinGroup.mk (Quotient.out r) = r := Quotient.out_eq r
      change Matrix.ProjGenLinGroup.mk (Quotient.out r) ∈ A
      rw [hmk]; exact hrA
    · obtain ⟨cu, hcu⟩ := matToEnd_out_mk_sixVertex u
      obtain ⟨cv, hcv⟩ := matToEnd_out_mk_sixVertex v
      rw [hcu, hcv, isSolution_units_smul_left_iff, isSolution_units_smul_right_iff]
      exact hsol
  rcases closure_dichotomy_sixVertexSTimes hÃ hÃ_closed with hff | hcf
  · exact Or.inl fun p hp ↦ hff (Quotient.out p) (by
      have hmk : Matrix.ProjGenLinGroup.mk (Quotient.out p) = p := Quotient.out_eq p
      change Matrix.ProjGenLinGroup.mk (Quotient.out p) ∈ A
      rw [hmk]; exact hp)
  · exact Or.inr fun p hp ↦ hcf (Quotient.out p) (by
      have hmk : Matrix.ProjGenLinGroup.mk (Quotient.out p) = p := Quotient.out_eq p
      change Matrix.ProjGenLinGroup.mk (Quotient.out p) ∈ A
      rw [hmk]; exact hp)

/-- Remark 4.7: in any triple $u, w, v \in S^\times$ solving YBE, if one factor is
free-fermionic then all three are. -/
theorem isFreeFermionic_of_isSolution_sixVertexSTimes {u w v : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) (hw : w ∈ SixVertexSTimes K) (hv : v ∈ SixVertexSTimes K)
    (hsol : IsSolution (matToEnd K u.1) (matToEnd K w.1) (matToEnd K v.1)) :
    (IsFreeFermionic u.1 → IsFreeFermionic v.1 ∧ IsFreeFermionic w.1) ∧
      (IsFreeFermionic v.1 → IsFreeFermionic u.1 ∧ IsFreeFermionic w.1) ∧
      (IsFreeFermionic w.1 → IsFreeFermionic u.1 ∧ IsFreeFermionic v.1) := by
  have huv := (((isSolution_sixVertexSTimes_tfae hu hw hv).out 1 2 rfl rfl).mp hsol).1
  have hwv := (((isSolution_sixVertexSTimes_tfae hu hw hv).out 1 3 rfl rfl).mp hsol).1
  have hvi : deltaPair (v⁻¹ : GL (Fin 4) K).1 = (0, 0) ↔ deltaPair v.1 = (0, 0) := by
    have ha1 := wA1_ne_zero_of_mem_sixVertexS hv.1
    have ha2 := wA2_ne_zero_of_mem_sixVertexS hv.1
    rw [deltaPair_def, deltaPair_def, Prod.mk.injEq, Prod.mk.injEq, delta1_inv hv, delta2_inv hv,
      mul_eq_zero, mul_eq_zero, or_iff_right (div_ne_zero ha1 ha2),
      or_iff_right (div_ne_zero ha2 ha1)]
  rw [isFreeFermionic_iff_deltaPair_eq_zero hu, isFreeFermionic_iff_deltaPair_eq_zero hv,
    isFreeFermionic_iff_deltaPair_eq_zero hw, huv, hwv, hvi]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ ⟨h, h⟩, fun h ↦ ⟨h, h⟩⟩

end SpectralReformulation

/-- Over $\mathbb{C}$, pairing `u = counterexampleU` with
`v = glOfWeights 12 2 20 7 22 26` gives a genuine Yang-Baxter solution in $S^\times(\mathbb{C})$
refuting the printed Corollary 2.5(1) relation
$\Delta_1(u) = (a_2(v)/a_1(v)) \Delta_1(v)$ in `ybgroupoid.tex` line 229
($-51/10 \neq -17/120$). -/
theorem counterexample_cor25_item1_ne :
    let u := counterexampleU
    let v : GL (Fin 4) ℂ :=
      glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
    IsSolution (matToEnd ℂ u.1) (matToEnd ℂ (ybComposeMat u.1 v.1)) (matToEnd ℂ v.1) ∧
      delta1 u.1 ≠ (wA2 v.1 / wA1 v.1) * delta1 v.1 := by
  refine ⟨counterexample_thm22_item1_cond_ne.1, ?_⟩
  simp only [counterexampleU, coe_glOfWeights, delta1_def, dualMat_def, wA1_ofWeights,
    wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
  norm_num

/-- Over $\mathbb{C}$, pairing `u = counterexampleU` with
`v = glOfWeights 12 2 20 7 22 26` and `w = glOfWeights (-116) (-29) 1140 266 242 338` gives
a genuine Yang-Baxter solution $[[u, w, v]] = 0$ in $S^\times(\mathbb{C})$ refuting the
printed Corollary 2.5(3) relation $(a_2(u)/a_1(u)) \Delta_1(u) = \Delta_1(w)$ in
`ybgroupoid.tex` line 231 ($-153/20 \neq -17/20$). -/
theorem counterexample_cor25_item3_ne :
    let u := counterexampleU
    let v : GL (Fin 4) ℂ :=
      glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
    let w : GL (Fin 4) ℂ :=
      glOfWeights (-116) (-29) 1140 266 242 338 (by norm_num) (by norm_num) (by norm_num)
    w ∈ SixVertexSTimes ℂ ∧
      w.1 = ybComposeMat u.1 v.1 ∧
      IsSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ v.1) ∧
      (wA2 u.1 / wA1 u.1) * delta1 u.1 ≠ delta1 w.1 := by
  dsimp only
  set v : GL (Fin 4) ℂ :=
    glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
  set w : GL (Fin 4) ℂ :=
    glOfWeights (-116) (-29) 1140 266 242 338 (by norm_num) (by norm_num) (by norm_num)
  have hw_mem : w ∈ SixVertexSTimes ℂ := by
    refine ⟨⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩, ?_, ?_⟩ <;> simp [w]
  have hw_eq : w.1 = ybComposeMat counterexampleU.1 v.1 := by
    apply (glOfWeights_mem_sixVertexSubgroup (-116) (-29) 1140 266 242 338
      (by norm_num) (by norm_num) (by norm_num)).ext (isSixVertexMat_ybComposeMat _ _) <;>
      simp [counterexampleU, v, dualMat_def] <;> norm_num
  refine ⟨hw_mem, hw_eq, hw_eq ▸ counterexample_thm22_item1_cond_ne.1, ?_⟩
  simp only [counterexampleU, w, coe_glOfWeights, delta1_def, dualMat_def, wA1_ofWeights,
    wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
  norm_num

/-- Refutation of the printed Theorem 2.2(2) condition in `ybgroupoid.tex` line 161. -/
theorem counterexample_thm22_item2_cond_ne :
    let u := counterexampleU
    let v : GL (Fin 4) ℂ := glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
    let w : GL (Fin 4) ℂ :=
      glOfWeights (-116) (-29) 1140 266 242 338 (by norm_num) (by norm_num) (by norm_num)
    IsSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ v.1) ∧
      (wA2 v.1 - wA1 (dualMat w.1)) * wB2 v.1 ≠ (wA2 (dualMat v.1) - wA1 v.1) * wB2 w.1 := by
  refine ⟨counterexample_cor25_item3_ne.2.2.1, ?_⟩
  simp only [coe_glOfWeights, dualMat_def, wA1_ofWeights, wA2_ofWeights, wB1_ofWeights,
    wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]; norm_num

/-- Refutation of the printed Theorem 2.2(3) $b_1(v)$ formula in `ybgroupoid.tex` line 191. -/
theorem counterexample_thm22_item3_b1_ne :
    let u := counterexampleU
    let v : GL (Fin 4) ℂ := glOfWeights 12 2 20 7 22 26 (by norm_num) (by norm_num) (by norm_num)
    let w : GL (Fin 4) ℂ :=
      glOfWeights (-116) (-29) 1140 266 242 338 (by norm_num) (by norm_num) (by norm_num)
    IsSolution (matToEnd ℂ u.1) (matToEnd ℂ w.1) (matToEnd ℂ v.1) ∧
      ¬ ∃ c : ℂˣ, wB1 v.1 = c.1 * (wB1 w.1 * wA1 u.1 - wB1 u.1 * wA2 w.1) ∧
        wC1 v.1 = c.1 * (wC1 w.1 * wC2 u.1) := by
  refine ⟨counterexample_cor25_item3_ne.2.2.1, fun ⟨c, hb1, hc1⟩ ↦ ?_⟩
  simp only [counterexampleU, coe_glOfWeights, wA1_ofWeights, wA2_ofWeights, wB1_ofWeights,
    wC1_ofWeights, wC2_ofWeights] at hb1 hc1
  have h : (20 : ℂ) * (242 * 13) = 22 * (1140 * 2 - 5 * (-29)) := by
    linear_combination (242 * 13 : ℂ) * hb1 - (1140 * 2 - 5 * (-29) : ℂ) * hc1
  norm_num at h

end Papers.arxiv_2210_14883.SixVertex
