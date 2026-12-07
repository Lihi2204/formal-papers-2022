module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ghorbani, Mathieu Huot, Shideh
   Hashemian, Amir Shaikhha, "Compiling Structured Tensor Algebra", arXiv:2211.10482,
   https://arxiv.org/abs/2211.10482. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10482.Soundness
public import Papers.arxiv_2211_10482.StructuredLA

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 & Section 6.2: General Inference Rules, Corollary & Use Cases (`arXiv:2211.10482`)

This module formalizes the three general-case structure inference rules of Figure 9
(`main.tex:761-795`), the three unique-set rules of Figure 8 (`main.tex:638-660`),
Corollary [Soundness of Inference] (`main.tex:1144-1145`), and the Section 5.3–5.4 use cases
(UHS, RMD, DTTV) of *Compiling Structured Tensor Algebra* (`arXiv:2211.10482`):

- **Rule 6 (General overlapping multiplication, `main.tex:765-770`)**: concrete vector and
  `2 × 2` identical-row/identical-column matrix counterexamples refuting literal Rule 6 when
  `M_R` and `V_R` disagree on shared indices; literal soundness under `RedundancyCompatible`;
  and unconditional soundness of the repaired Rule 6 adding the disagreement set to `T_U`.
- **Rule 7 (General addition, `main.tex:776-780`)** and **Rule 8 (Projection / marginalization,
  `main.tex:783-787`)**: cancellation counterexamples for exact support, and unconditional
  soundness for `projImpl`.
- **Figure 8 (`fig:uniqueset`, `main.tex:638-660`)**: all three empty-redundancy unique-set rules.
- **Corollary [Soundness of Inference] (`main.tex:1144-1145`)**: end-to-end preservation of
  `HasReductionProps` (including lossless reconstruction Property (5)) across all inference rules.
- **Use Cases (`main.tex:874-970`)**: UHS (upper-triangular Hadamard symmetric), RMD (row times
  diagonal via Figure 8 multiplication and projection), and DTTV (diagonal 3-tensor times vector).
-/

public section

namespace Papers.arxiv_2211_10482

open scoped Matrix

section Rule6GeneralMul

/-- Tensor multiplication with arbitrary shared indices `σ` and disjoint indices `α, β`
(`main.tex:765`): `T(a, s, b) = M(a, s) * V(s, b)`. -/
@[expose] public def tensorOverlapMul {α σ β : Type*} (M : α × σ → ℝ) (V : σ × β → ℝ) :
    α × σ × β → ℝ :=
  fun p ↦ M (p.1, p.2.1) * V (p.2.1, p.2.2)

public theorem tensorOverlapMul_apply {α σ β : Type*} (M : α × σ → ℝ) (V : σ × β → ℝ)
    (a : α) (s : σ) (b : β) :
    tensorOverlapMul M V (a, s, b) = M (a, s) * V (s, b) := by
  rfl

/-- Literal unique-set formula of Figure 9 Rule 6 (`main.tex:767-768`). -/
@[expose] public noncomputable def literalRule6Unique {α σ β : Type*}
    (sM : TensorStructure (α × σ)) (sV : TensorStructure (σ × β)) : α × σ × β → ℝ :=
  fun p ↦
    propInd
      ((sM.U (p.1, p.2.1) = 1 ∧ sV.U (p.2.1, p.2.2) = 1) ∨
       (sM.U (p.1, p.2.1) = 1 ∧ ∃ s' b', sV.R (p.2.1, p.2.2) (s', b') = 1) ∨
       ((∃ a' s', sM.R (p.1, p.2.1) (a', s') = 1) ∧ sV.U (p.2.1, p.2.2) = 1))

public theorem literalRule6Unique_apply {α σ β : Type*}
    (sM : TensorStructure (α × σ)) (sV : TensorStructure (σ × β))
    (a : α) (s : σ) (b : β) :
    literalRule6Unique sM sV (a, s, b) =
      propInd
        ((sM.U (a, s) = 1 ∧ sV.U (s, b) = 1) ∨
         (sM.U (a, s) = 1 ∧ ∃ s' b', sV.R (s, b) (s', b') = 1) ∨
         ((∃ a' s', sM.R (a, s) (a', s') = 1) ∧ sV.U (s, b) = 1)) := rfl

/-- Literal redundancy-map formula of Figure 9 Rule 6 (`main.tex:769`). -/
@[expose] public def literalRule6Redundancy {α σ β : Type*}
    (sM : TensorStructure (α × σ)) (sV : TensorStructure (σ × β)) :
    Matrix (α × σ × β) (α × σ × β) ℝ :=
  Matrix.of fun p q ↦
    sM.R (p.1, p.2.1) (q.1, q.2.1) * sV.R (p.2.1, p.2.2) (q.2.1, q.2.2)

public theorem literalRule6Redundancy_apply {α σ β : Type*}
    (sM : TensorStructure (α × σ)) (sV : TensorStructure (σ × β))
    (a : α) (s : σ) (b : β) (a' : α) (s' : σ) (b' : β) :
    literalRule6Redundancy sM sV (a, s, b) (a', s', b') =
      sM.R (a, s) (a', s') * sV.R (s, b) (s', b') := rfl

/-- Repaired unique-set formula for Figure 9 Rule 6: extends `literalRule6Unique` with the
disagreement locus where both `(a, s) ∈ dom(M_R)` and `(s, b) ∈ dom(V_R)` yet their targets
disagree on the shared index `s'`. -/
@[expose] public noncomputable def repairedRule6Unique {α σ β : Type*}
    (sM : TensorStructure (α × σ)) (sV : TensorStructure (σ × β)) : α × σ × β → ℝ :=
  fun p ↦
    propInd
      ((sM.U (p.1, p.2.1) = 1 ∧ sV.U (p.2.1, p.2.2) = 1) ∨
       (sM.U (p.1, p.2.1) = 1 ∧ ∃ s' b', sV.R (p.2.1, p.2.2) (s', b') = 1) ∨
       ((∃ a' s', sM.R (p.1, p.2.1) (a', s') = 1) ∧ sV.U (p.2.1, p.2.2) = 1) ∨
       ((∃ a' s', sM.R (p.1, p.2.1) (a', s') = 1) ∧
        (∃ s'' b', sV.R (p.2.1, p.2.2) (s'', b') = 1) ∧
        ¬ ∃ a' s' b', sM.R (p.1, p.2.1) (a', s') = 1 ∧ sV.R (p.2.1, p.2.2) (s', b') = 1))

public theorem repairedRule6Unique_apply {α σ β : Type*}
    (sM : TensorStructure (α × σ)) (sV : TensorStructure (σ × β))
    (a : α) (s : σ) (b : β) :
    repairedRule6Unique sM sV (a, s, b) =
      propInd
        ((sM.U (a, s) = 1 ∧ sV.U (s, b) = 1) ∨
         (sM.U (a, s) = 1 ∧ ∃ s' b', sV.R (s, b) (s', b') = 1) ∨
         ((∃ a' s', sM.R (a, s) (a', s') = 1) ∧ sV.U (s, b) = 1) ∨
         ((∃ a' s', sM.R (a, s) (a', s') = 1) ∧
          (∃ s'' b', sV.R (s, b) (s'', b') = 1) ∧
          ¬ ∃ a' s' b', sM.R (a, s) (a', s') = 1 ∧ sV.R (s, b) (s', b') = 1)) := rfl

/-- Shared-index compatibility condition on redundancy maps `M_R` and `V_R`: whenever `(a, s)`
is redundant under `M_R` and `(s, b)` is redundant under `V_R`, their targets agree on `σ`. -/
@[expose] public def RedundancyCompatible {α σ β : Type*}
    (R_M : Matrix (α × σ) (α × σ) ℝ) (R_V : Matrix (σ × β) (σ × β) ℝ) : Prop :=
  ∀ a s b a' s₁ s₂ b', R_M (a, s) (a', s₁) = 1 → R_V (s, b) (s₂, b') = 1 → s₁ = s₂

public theorem redundancyCompatible_iff {α σ β : Type*}
    (R_M : Matrix (α × σ) (α × σ) ℝ) (R_V : Matrix (σ × β) (σ × β) ℝ) :
    RedundancyCompatible R_M R_V ↔
      ∀ a s b a' s₁ s₂ b', R_M (a, s) (a', s₁) = 1 → R_V (s, b) (s₂, b') = 1 → s₁ = s₂ := by
  rfl

/-- Counterexample 6a to literal Figure 9 Rule 6 (`main.tex:765-770`): 1D Hadamard product of
`M = (2, 3, 2)` (`M_R(2, 0) = 1`) and `V = (5, 7, 7)` (`V_R(2, 1) = 1`). Literal Rule 6 drops
entry `2`, reconstructing `0 ≠ 14 = T(2)`. -/
public theorem literal_rule6_counterexample_vec :
    ∃ (M : PUnit × Fin 3 → ℝ) (V : Fin 3 × PUnit → ℝ)
      (solM : ReductionSolution M) (solV : ReductionSolution V),
      solM.IsTight ∧ solV.IsTight ∧
      tensorOverlapMul M V ≠
        tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV)) (tensorOverlapMul M V) +
          literalRule6Redundancy (projImpl solM) (projImpl solV) *ᵥ
            tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV))
              (tensorOverlapMul M V) := by
  let M : PUnit × Fin 3 → ℝ := fun p ↦ if p.2 = 1 then 3 else 2
  let V : Fin 3 × PUnit → ℝ := fun p ↦ if p.1 = 0 then 5 else 7
  let PM : Matrix (PUnit × Fin 3) (PUnit × Fin 3) ℝ :=
    Matrix.diagonal fun p ↦ if p.2 = 2 then 0 else 1
  let RM : Matrix (PUnit × Fin 3) (PUnit × Fin 3) ℝ :=
    Matrix.of fun p q ↦ if p.2 = 2 then (if q.2 = 0 then 1 else 0)
      else (if q = p then 1 else 0)
  let PV : Matrix (Fin 3 × PUnit) (Fin 3 × PUnit) ℝ :=
    Matrix.diagonal fun p ↦ if p.1 = 2 then 0 else 1
  let RV : Matrix (Fin 3 × PUnit) (Fin 3 × PUnit) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 2 then (if q.1 = 1 then 1 else 0)
      else (if q = p then 1 else 0)
  have hPMvec : PM *ᵥ M = fun p ↦ (if p.2 = 2 then 0 else 1) * M p := by
    ext p; rw [Matrix.mulVec_diagonal]
  have hPVvec : PV *ᵥ V = fun p ↦ (if p.1 = 2 then 0 else 1) * V p := by
    ext p; rw [Matrix.mulVec_diagonal]
  let solM : ReductionSolution M :=
    { R := RM, P := PM,
      isPartialInj_R := by
        constructor
        · intro ⟨u, i⟩ ⟨v, j⟩
          cases u; cases v; fin_cases i <;> fin_cases j <;> simp [RM]
        · intro ⟨u, i⟩
          cases u
          rw [Fintype.sum_prod_type]
          fin_cases i <;> simp [RM]
      isCoordProj_P := isCoordProj_diagonal fun p ↦ by split_ifs <;> simp
      reconstruct := by
        rw [hPMvec]
        ext ⟨u, i⟩
        cases u
        simp only [Matrix.mulVec, dotProduct, RM, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        fin_cases i <;> simp [M, Fin.sum_univ_three]
      proj_comp_recon := by
        ext ⟨u, i⟩ ⟨v, j⟩
        cases u; cases v
        fin_cases i <;> fin_cases j <;> simp [RM, PM, Matrix.diagonal_mul]
      recon_comp_proj := by
        ext ⟨u, i⟩ ⟨v, j⟩
        cases u; cases v
        fin_cases i <;> fin_cases j <;> simp [RM, PM, Matrix.mul_diagonal] }
  let solV : ReductionSolution V :=
    { R := RV, P := PV,
      isPartialInj_R := by
        constructor
        · intro ⟨i, u⟩ ⟨j, v⟩
          cases u; cases v; fin_cases i <;> fin_cases j <;> simp [RV]
        · intro ⟨i, u⟩
          cases u
          rw [Fintype.sum_prod_type]
          fin_cases i <;> simp [RV, Fin.sum_univ_three]
      isCoordProj_P := isCoordProj_diagonal fun p ↦ by split_ifs <;> simp
      reconstruct := by
        rw [hPVvec]
        ext ⟨i, u⟩
        cases u
        simp only [Matrix.mulVec, dotProduct, RV, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        fin_cases i <;> simp [V, Fin.sum_univ_three]
      proj_comp_recon := by
        ext ⟨i, u⟩ ⟨j, v⟩
        cases u; cases v
        fin_cases i <;> fin_cases j <;> simp [RV, PV, Matrix.diagonal_mul]
      recon_comp_proj := by
        ext ⟨i, u⟩ ⟨j, v⟩
        cases u; cases v
        fin_cases i <;> fin_cases j <;> simp [RV, PV, Matrix.mul_diagonal] }
  refine ⟨M, V, solM, solV, ?_, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext ⟨u, i⟩
    cases u
    change solM.P.diag (PUnit.unit, i) = forget (PM *ᵥ M) (PUnit.unit, i)
    rw [hPMvec]
    fin_cases i
    · rw [forget_apply_of_ne_zero (by simp [M])]; simp [solM, PM]
    · rw [forget_apply_of_ne_zero (by simp [M])]; simp [solM, PM]
    · rw [forget_apply_of_eq_zero (by simp)]; simp [solM, PM]
  · rw [ReductionSolution.isTight_iff]
    ext ⟨i, u⟩
    cases u
    change solV.P.diag (i, PUnit.unit) = forget (PV *ᵥ V) (i, PUnit.unit)
    rw [hPVvec]
    fin_cases i
    · rw [forget_apply_of_ne_zero (by simp [V])]; simp [solV, PV]
    · rw [forget_apply_of_ne_zero (by simp [V])]; simp [solV, PV]
    · rw [forget_apply_of_eq_zero (by simp)]; simp [solV, PV]
  · intro hrec
    have h2 := congrFun hrec (PUnit.unit, 2, PUnit.unit)
    have hT2 : tensorOverlapMul M V (PUnit.unit, 2, PUnit.unit) = 14 := by
      simp [tensorOverlapMul_apply, M, V]
      norm_num
    have hU2 : literalRule6Unique (projImpl solM) (projImpl solV)
        (PUnit.unit, 2, PUnit.unit) = 0 := by
      rw [literalRule6Unique, propInd_of_neg]
      simp [projImpl_U, solM, solV, PM, PV]
    have hR2 : ∀ q, literalRule6Redundancy (projImpl solM) (projImpl solV)
        (PUnit.unit, 2, PUnit.unit) q = 0 := by
      intro ⟨u, s', v⟩
      cases u; cases v
      fin_cases s' <;>
        simp [literalRule6Redundancy, projImpl_R, solM, solV, RM, PM, RV, PV]
    have hTC2 : tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV))
        (tensorOverlapMul M V) (PUnit.unit, 2, PUnit.unit) = 0 := by
      rw [tensorHadamard_apply, hU2, zero_mul]
    rw [hT2, Pi.add_apply, hTC2, mulVec_apply_of_row_zero hR2] at h2
    norm_num at h2

/-- Counterexample 6b to literal Figure 9 Rule 6 (`main.tex:765-770`) using standard matrix
structures from the paper: Hadamard product of a `2 × 2` identical-row matrix (`main.tex:507-514`)
and a `2 × 2` identical-column matrix drops entry `(1, 1)` (`0 ≠ 6`). -/
public theorem literal_rule6_counterexample_matrix :
    ∃ (M : PUnit × (Fin 2 × Fin 2) → ℝ) (V : (Fin 2 × Fin 2) × PUnit → ℝ)
      (solM : ReductionSolution M) (solV : ReductionSolution V),
      solM.IsTight ∧ solV.IsTight ∧
      tensorOverlapMul M V ≠
        tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV)) (tensorOverlapMul M V) +
          literalRule6Redundancy (projImpl solM) (projImpl solV) *ᵥ
            tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV))
              (tensorOverlapMul M V) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 3
  let solA : ReductionSolution (matrixToTensor A) := identicalRowMatrixSolution (fun _ _ ↦ rfl)
  let solBT : ReductionSolution (matrixToTensor Bᵀ) := identicalRowMatrixSolution (fun _ _ ↦ rfl)
  let eL : Fin 2 × Fin 2 ≃ PUnit × (Fin 2 × Fin 2) := (Equiv.punitProd _).symm
  let eR : Fin 2 × Fin 2 ≃ (Fin 2 × Fin 2) × PUnit := (Equiv.prodPUnit _).symm
  let eSwap : Fin 2 × Fin 2 ≃ (Fin 2 × Fin 2) × PUnit :=
    (Equiv.prodComm (Fin 2) (Fin 2)).trans eR
  let solM : ReductionSolution (matrixToTensor A ∘ eL.symm) := solA.reindex eL
  let solV : ReductionSolution (matrixToTensor Bᵀ ∘ eSwap.symm) := solBT.reindex eSwap
  have hUM : ∀ (u : PUnit) (i j : Fin 2),
      (projImpl solM).U (u, (i, j)) = if i = 0 then 1 else 0 := fun u i j ↦ by
    rw [projImpl_reindex_U]
    exact (identicalRowMatrixSolution_projImpl (fun _ _ ↦ rfl) i j 0 0).1
  have hUV : ∀ (i j : Fin 2) (u : PUnit),
      (projImpl solV).U ((i, j), u) = if j = 0 then 1 else 0 := fun i j u ↦ by
    rw [projImpl_reindex_U]
    exact (identicalRowMatrixSolution_projImpl (fun _ _ ↦ rfl) j i 0 0).1
  have hRM : ∀ (u v : PUnit) (i j i' j' : Fin 2),
      (projImpl solM).R (u, (i, j)) (v, (i', j')) =
        if i ≠ 0 ∧ i' = 0 ∧ j' = j then 1 else 0 := fun u v i j i' j' ↦ by
    rw [projImpl_reindex_R]
    exact (identicalRowMatrixSolution_projImpl (fun _ _ ↦ rfl) i j i' j').2
  have hRV : ∀ (i j i' j' : Fin 2) (u v : PUnit),
      (projImpl solV).R ((i, j), u) ((i', j'), v) =
        if j ≠ 0 ∧ j' = 0 ∧ i' = i then 1 else 0 := fun i j i' j' u v ↦ by
    rw [projImpl_reindex_R]
    exact (identicalRowMatrixSolution_projImpl (fun _ _ ↦ rfl) j i j' i').2
  have htightM : solM.IsTight := by
    rw [ReductionSolution.isTight_iff]
    ext ⟨u, i, j⟩
    have hdiag : solM.P.diag (u, (i, j)) = if i = 0 then 1 else 0 := by
      simpa [projImpl_U] using hUM u i j
    have hPM : (solM.P *ᵥ (matrixToTensor A ∘ eL.symm)) (u, (i, j)) =
        (if i = 0 then 1 else 0) * A i j := by
      rw [solM.isCoordProj_P.eq_diagonal_diag, Matrix.mulVec_diagonal, hdiag]
      simp [eL, matrixToTensor_apply]
    rw [hdiag]
    fin_cases i <;> fin_cases j
    · rw [forget_apply_of_ne_zero (by rw [hPM]; simp [A])]; simp
    · rw [forget_apply_of_ne_zero (by rw [hPM]; simp [A])]; simp
    · rw [forget_apply_of_eq_zero (by rw [hPM]; simp)]; simp
    · rw [forget_apply_of_eq_zero (by rw [hPM]; simp)]; simp
  have htightV : solV.IsTight := by
    rw [ReductionSolution.isTight_iff]
    ext ⟨⟨i, j⟩, u⟩
    have hdiag : solV.P.diag ((i, j), u) = if j = 0 then 1 else 0 := by
      simpa [projImpl_U] using hUV i j u
    have hPV : (solV.P *ᵥ (matrixToTensor Bᵀ ∘ eSwap.symm)) ((i, j), u) =
        (if j = 0 then 1 else 0) * B i j := by
      rw [solV.isCoordProj_P.eq_diagonal_diag, Matrix.mulVec_diagonal, hdiag]
      simp [eSwap, eR, matrixToTensor_apply]
    rw [hdiag]
    fin_cases i <;> fin_cases j
    · rw [forget_apply_of_ne_zero (by rw [hPV]; simp [B])]; simp
    · rw [forget_apply_of_eq_zero (by rw [hPV]; simp)]; simp
    · rw [forget_apply_of_ne_zero (by rw [hPV]; simp [B])]; simp
    · rw [forget_apply_of_eq_zero (by rw [hPV]; simp)]; simp
  refine ⟨matrixToTensor A ∘ eL.symm, matrixToTensor Bᵀ ∘ eSwap.symm, solM, solV,
    htightM, htightV, ?_⟩
  intro hrec
  have h11 := congrFun hrec (PUnit.unit, (1, 1), PUnit.unit)
  have hT11 : tensorOverlapMul (matrixToTensor A ∘ eL.symm)
      (matrixToTensor Bᵀ ∘ eSwap.symm) (PUnit.unit, (1, 1), PUnit.unit) = 6 := by
    simp [tensorOverlapMul_apply, eL, eSwap, eR, matrixToTensor_apply, A, B]
    norm_num
  have hU11 : literalRule6Unique (projImpl solM) (projImpl solV)
      (PUnit.unit, (1, 1), PUnit.unit) = 0 := by
    rw [literalRule6Unique, propInd_of_neg]
    have hm0 : (projImpl solM).U (PUnit.unit, (1, 1)) = 0 := by simpa using hUM PUnit.unit 1 1
    have hv0 : (projImpl solV).U ((1, 1), PUnit.unit) = 0 := by simpa using hUV 1 1 PUnit.unit
    simp [hm0, hv0]
  have hR11 : ∀ q, literalRule6Redundancy (projImpl solM) (projImpl solV)
      (PUnit.unit, (1, 1), PUnit.unit) q = 0 := by
    intro ⟨u, ⟨i', j'⟩, v⟩
    simp only [literalRule6Redundancy, Matrix.of_apply, hRM PUnit.unit u 1 1 i' j',
      hRV 1 1 i' j' PUnit.unit v]
    fin_cases i' <;> fin_cases j' <;> simp
  have hTC11 : tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV))
      (tensorOverlapMul (matrixToTensor A ∘ eL.symm) (matrixToTensor Bᵀ ∘ eSwap.symm))
      (PUnit.unit, (1, 1), PUnit.unit) = 0 := by
    rw [tensorHadamard_apply, hU11, zero_mul]
  rw [hT11, Pi.add_apply, hTC11, mulVec_apply_of_row_zero hR11] at h11
  norm_num at h11

private theorem rule6Redundancy_isPartialInjRel {α σ β : Type*}
    [Fintype α] [Fintype σ] [Fintype β]
    {sM : TensorStructure (α × σ)} {sV : TensorStructure (σ × β)}
    (hRM : IsPartialInjRel sM.R) (hRV : IsPartialInjRel sV.R) :
    IsPartialInjRel (literalRule6Redundancy sM sV) := by
  classical
  constructor
  · intro p q
    simp only [literalRule6Redundancy, Matrix.of_apply]
    rcases hRM.entry_zero_or_one (p.1, p.2.1) (q.1, q.2.1) with h1 | h1 <;>
      rcases hRV.entry_zero_or_one (p.2.1, p.2.2) (q.2.1, q.2.2) with h2 | h2 <;>
      simp [h1, h2]
  · intro ⟨a, s, b⟩
    simp only [literalRule6Redundancy, Matrix.of_apply]
    rcases hRM.exists_unique_or_zero (a, s) with hM0 | ⟨⟨a', s₁⟩, hM1, hMuniq⟩
    · have : ∀ q : α × σ × β, sM.R (a, s) (q.1, q.2.1) * sV.R (s, b) (q.2.1, q.2.2) = 0 :=
        fun q ↦ by rw [hM0 (q.1, q.2.1), zero_mul]
      simp [this]
    · rcases hRV.exists_unique_or_zero (s, b) with hV0 | ⟨⟨s₂, b'⟩, hV1, hVuniq⟩
      · have : ∀ q : α × σ × β, sM.R (a, s) (q.1, q.2.1) * sV.R (s, b) (q.2.1, q.2.2) = 0 :=
          fun q ↦ by rw [hV0 (q.2.1, q.2.2), mul_zero]
        simp [this]
      · by_cases hs : s₁ = s₂
        · subst hs
          rw [Finset.sum_eq_single (a', s₁, b')]
          · rw [hM1, hV1, one_mul]
          · intro ⟨a'', s'', b''⟩ _ hne
            by_cases h1 : (a'', s'') = (a', s₁)
            · have ha'' : a'' = a' := (Prod.mk.inj h1).1
              have hs'' : s'' = s₁ := (Prod.mk.inj h1).2
              rw [ha'', hs'']
              have hb : (s₁, b'') ≠ (s₁, b') := fun h ↦ hne (by
                have hb' : b'' = b' := (Prod.mk.inj h).2
                rw [ha'', hs'', hb'])
              rw [hVuniq (s₁, b'') hb, mul_zero]
            · rw [hMuniq (a'', s'') h1, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · have : ∀ q : α × σ × β, sM.R (a, s) (q.1, q.2.1) * sV.R (s, b) (q.2.1, q.2.2) = 0 := by
            intro ⟨a'', s'', b''⟩
            by_cases h1 : (a'', s'') = (a', s₁)
            · have ha'' : a'' = a' := (Prod.mk.inj h1).1
              have hs'' : s'' = s₁ := (Prod.mk.inj h1).2
              rw [ha'', hs'']
              have h2 : (s₁, b'') ≠ (s₂, b') := fun h ↦ hs (Prod.mk.inj h).1
              rw [hVuniq (s₁, b'') h2, mul_zero]
            · rw [hMuniq (a'', s'') h1, zero_mul]
          simp [this]

private theorem entry_eq_of_redundancy_eq_one {ι : Type*} [Fintype ι]
    {T : ι → ℝ} {s : TensorStructure ι} (hs : ValidTensorStructure T s)
    {x x' : ι} (hR : s.R x x' = 1) :
    T x = T x' := by
  have hU0 : s.U x = 0 := by
    rcases hs.unique_zero_or_one x with h0 | h1
    · exact h0
    · exfalso
      have := hs.unique_disjoint_redundancy x x'
      rw [h1, hR, mul_one] at this
      norm_num at this
  have hCx0 : s.C x = 0 := by
    rw [hs.compressed_eq, tensorHadamard_apply, hU0, zero_mul]
  have hUx'1 : s.U x' = 1 := hs.redundancy_target_unique x x' hR
  have hCx' : s.C x' = T x' := by
    rw [hs.compressed_eq, tensorHadamard_apply, hUx'1, one_mul]
  have hrec := congrFun hs.reconstruct x
  rw [Pi.add_apply, hCx0, zero_add,
    hs.redundancy_partialInj.mulVec_apply_of_eq_one hR, hCx'] at hrec
  exact hrec

private theorem mem_unique_or_redundancy_of_ne_zero {ι : Type*} [Fintype ι]
    {T : ι → ℝ} {s : TensorStructure ι} (hs : ValidTensorStructure T s)
    {x : ι} (hx : T x ≠ 0) :
    s.U x = 1 ∨ ∃ x', s.R x x' = 1 := by
  rcases hs.unique_zero_or_one x with h0 | h1
  · right
    have hCx0 : s.C x = 0 := by
      rw [hs.compressed_eq, tensorHadamard_apply, h0, zero_mul]
    rcases hs.redundancy_partialInj.exists_unique_or_zero x with hrow0 | ⟨x', hx'1, _⟩
    · exfalso
      have hrec := congrFun hs.reconstruct x
      rw [Pi.add_apply, hCx0, zero_add, mulVec_apply_of_row_zero hrow0] at hrec
      exact hx hrec
    · exact ⟨x', hx'1⟩
  · exact Or.inl h1

/-- Repaired Rule 6 (`main.tex:765-770`): unconditional `ValidTensorStructure` for
`tensorOverlapMul M V` without any compatibility restriction. -/
public theorem soundness_rule6_mul_repaired_valid {α σ β : Type*}
    [Fintype α] [Fintype σ] [Fintype β]
    {M : α × σ → ℝ} {V : σ × β → ℝ}
    {sM : TensorStructure (α × σ)} {sV : TensorStructure (σ × β)}
    (hsM : ValidTensorStructure M sM) (hsV : ValidTensorStructure V sV) :
    ValidTensorStructure (tensorOverlapMul M V)
      ⟨repairedRule6Unique sM sV, literalRule6Redundancy sM sV,
        tensorHadamard (repairedRule6Unique sM sV) (tensorOverlapMul M V)⟩ := by
  let T := tensorOverlapMul M V
  let T_U := repairedRule6Unique sM sV
  let T_R := literalRule6Redundancy sM sV
  have hU01 : ∀ p, T_U p = 0 ∨ T_U p = 1 := fun p ↦ propInd_eq_zero_or_one _
  have hRpart : IsPartialInjRel T_R :=
    rule6Redundancy_isPartialInjRel hsM.redundancy_partialInj hsV.redundancy_partialInj
  have hdisj : ∀ p q, T_U p * T_R p q = 0 := by
    intro ⟨a, s, b⟩ ⟨a', s', b'⟩
    rcases hRpart.entry_zero_or_one (a, s, b) (a', s', b') with h0 | h1
    · rw [h0, mul_zero]
    · have hRM1 : sM.R (a, s) (a', s') = 1 := by
        simp only [T_R, literalRule6Redundancy, Matrix.of_apply] at h1
        rcases hsM.redundancy_partialInj.entry_zero_or_one (a, s) (a', s') with hm0 | hm1
        · rw [hm0, zero_mul] at h1; norm_num at h1
        · exact hm1
      have hRV1 : sV.R (s, b) (s', b') = 1 := by
        simp only [T_R, literalRule6Redundancy, Matrix.of_apply] at h1
        rcases hsV.redundancy_partialInj.entry_zero_or_one (s, b) (s', b') with hv0 | hv1
        · rw [hv0, mul_zero] at h1; norm_num at h1
        · exact hv1
      have hMU0 : sM.U (a, s) ≠ 1 := by
        intro hm
        have := hsM.unique_disjoint_redundancy (a, s) (a', s')
        rw [hm, hRM1, mul_one] at this
        norm_num at this
      have hVU0 : sV.U (s, b) ≠ 1 := by
        intro hv
        have := hsV.unique_disjoint_redundancy (s, b) (s', b')
        rw [hv, hRV1, mul_one] at this
        norm_num at this
      have hU0 : T_U (a, s, b) = 0 := by
        dsimp only [T_U]
        rw [repairedRule6Unique, propInd_of_neg]
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hno⟩)
        · exact absurd h hMU0
        · exact absurd h hMU0
        · exact absurd h hVU0
        · exact absurd ⟨a', s', b', hRM1, hRV1⟩ hno
      rw [hU0, zero_mul]
  have htarget : ∀ p q, T_R p q = 1 → T_U q = 1 := by
    intro ⟨a, s, b⟩ ⟨a', s', b'⟩ h1
    simp only [T_R, literalRule6Redundancy, Matrix.of_apply] at h1
    have hRM1 : sM.R (a, s) (a', s') = 1 := by
      rcases hsM.redundancy_partialInj.entry_zero_or_one (a, s) (a', s') with hm0 | hm1
      · rw [hm0, zero_mul] at h1; norm_num at h1
      · exact hm1
    have hRV1 : sV.R (s, b) (s', b') = 1 := by
      rcases hsV.redundancy_partialInj.entry_zero_or_one (s, b) (s', b') with hv0 | hv1
      · rw [hv0, mul_zero] at h1; norm_num at h1
      · exact hv1
    have hMU' : sM.U (a', s') = 1 := hsM.redundancy_target_unique (a, s) (a', s') hRM1
    have hVU' : sV.U (s', b') = 1 := hsV.redundancy_target_unique (s, b) (s', b') hRV1
    dsimp only [T_U]
    rw [repairedRule6Unique, propInd_of_pos]
    exact Or.inl ⟨hMU', hVU'⟩
  have hrec : T = tensorHadamard T_U T + T_R *ᵥ tensorHadamard T_U T := by
    ext ⟨a, s, b⟩
    rw [Pi.add_apply, tensorHadamard_apply]
    rcases hU01 (a, s, b) with hU0 | hU1
    · rw [hU0, zero_mul, zero_add]
      rcases hRpart.exists_unique_or_zero (a, s, b) with hrow0 | ⟨⟨a', s', b'⟩, h1, _⟩
      · rw [mulVec_apply_of_row_zero hrow0]
        by_contra hTne
        have hMne : M (a, s) ≠ 0 := fun h0 ↦ hTne (by simp [T, tensorOverlapMul_apply, h0])
        have hVne : V (s, b) ≠ 0 := fun h0 ↦ hTne (by simp [T, tensorOverlapMul_apply, h0])
        have hMmem := mem_unique_or_redundancy_of_ne_zero hsM hMne
        have hVmem := mem_unique_or_redundancy_of_ne_zero hsV hVne
        have hcond :
            (sM.U (a, s) = 1 ∧ sV.U (s, b) = 1) ∨
            (sM.U (a, s) = 1 ∧ ∃ s' b', sV.R (s, b) (s', b') = 1) ∨
            ((∃ a' s', sM.R (a, s) (a', s') = 1) ∧ sV.U (s, b) = 1) ∨
            ((∃ a' s', sM.R (a, s) (a', s') = 1) ∧
             (∃ s'' b', sV.R (s, b) (s'', b') = 1) ∧
             ¬ ∃ a' s' b', sM.R (a, s) (a', s') = 1 ∧ sV.R (s, b) (s', b') = 1) := by
          rcases hMmem with hMU | ⟨⟨a', s'⟩, hMR⟩ <;>
            rcases hVmem with hVU | ⟨⟨s'', b'⟩, hVR⟩
          · exact Or.inl ⟨hMU, hVU⟩
          · exact Or.inr (Or.inl ⟨hMU, s'', b', hVR⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨⟨a', s', hMR⟩, hVU⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨⟨a', s', hMR⟩, ⟨s'', b', hVR⟩, ?_⟩))
            rintro ⟨a₀, s₀, b₀, hm, hv⟩
            have h0 := hrow0 (a₀, s₀, b₀)
            simp only [T_R, literalRule6Redundancy, Matrix.of_apply, hm, hv, mul_one] at h0
            norm_num at h0
        have hU1' : T_U (a, s, b) = 1 := by
          dsimp only [T_U]
          rw [repairedRule6Unique, propInd_of_pos hcond]
        rw [hU1'] at hU0
        norm_num at hU0
      · rw [hRpart.mulVec_apply_of_eq_one h1, tensorHadamard_apply,
          htarget (a, s, b) (a', s', b') h1, one_mul]
        simp only [T_R, literalRule6Redundancy, Matrix.of_apply] at h1
        have hRM1 : sM.R (a, s) (a', s') = 1 := by
          rcases hsM.redundancy_partialInj.entry_zero_or_one (a, s) (a', s') with hm0 | hm1
          · rw [hm0, zero_mul] at h1; norm_num at h1
          · exact hm1
        have hRV1 : sV.R (s, b) (s', b') = 1 := by
          rcases hsV.redundancy_partialInj.entry_zero_or_one (s, b) (s', b') with hv0 | hv1
          · rw [hv0, mul_zero] at h1; norm_num at h1
          · exact hv1
        dsimp only [T]
        rw [tensorOverlapMul_apply, tensorOverlapMul_apply,
          entry_eq_of_redundancy_eq_one hsM hRM1, entry_eq_of_redundancy_eq_one hsV hRV1]
    · have hrow0 : ∀ q, T_R (a, s, b) q = 0 := fun q ↦ by
        have := hdisj (a, s, b) q
        rw [hU1, one_mul] at this
        exact this
      rw [hU1, one_mul, mulVec_apply_of_row_zero hrow0, add_zero]
  refine ⟨⟨hdisj, rfl, ?_, ?_, hrec⟩, hU01, hRpart, htarget⟩
  · intro p q
    dsimp only
    rw [tensorHadamard_apply]
    calc
      T_U p * T p * T_R p q = T p * (T_U p * T_R p q) := by ring
      _ = 0 := by rw [hdisj p q, mul_zero]
  · ext p
    dsimp only
    rw [tensorHadamard_apply]
    rcases hU01 p with h | h <;> (dsimp only [T_U] at h; rw [h]; ring)

/-- Repaired Rule 6 `ReductionSolution` constructor for `tensorOverlapMul M V`. -/
public noncomputable def rule6MulRepairedSolution {α σ β : Type*}
    [Fintype α] [Fintype σ] [Fintype β]
    [DecidableEq α] [DecidableEq σ] [DecidableEq β]
    {M : α × σ → ℝ} {V : σ × β → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V) :
    ReductionSolution (tensorOverlapMul M V) :=
  reductionSolutionOfValid
    (soundness_rule6_mul_repaired_valid
      (projImpl_validTensorStructure solM) (projImpl_validTensorStructure solV))

/-- Soundness Theorem for literal Figure 9 Rule 6 (`main.tex:765-770`) under shared-index
compatibility `RedundancyCompatible`: when `M_R` and `V_R` agree on shared indices `σ`, the
repaired unique set coincides with `literalRule6Unique`, so literal Rule 6 is sound. -/
public theorem soundness_rule6_mul_compatible {α σ β : Type*}
    [Fintype α] [Fintype σ] [Fintype β]
    [DecidableEq α] [DecidableEq σ] [DecidableEq β]
    {M : α × σ → ℝ} {V : σ × β → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V)
    (hcompat : RedundancyCompatible (projImpl solM).R (projImpl solV).R) :
    ∃ solT : ReductionSolution (tensorOverlapMul M V),
      projImpl solT =
        ⟨literalRule6Unique (projImpl solM) (projImpl solV),
         literalRule6Redundancy (projImpl solM) (projImpl solV),
         tensorHadamard (literalRule6Unique (projImpl solM) (projImpl solV))
           (tensorOverlapMul M V)⟩ := by
  have hUeq : repairedRule6Unique (projImpl solM) (projImpl solV) =
      literalRule6Unique (projImpl solM) (projImpl solV) := by
    ext ⟨a, s, b⟩
    rw [repairedRule6Unique, literalRule6Unique]
    refine propInd_congr ⟨?_, ?_⟩
    · rintro (h1 | h2 | h3 | ⟨⟨a', s₁, hm⟩, ⟨s₂, b', hv⟩, hno⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exfalso
        have hs := hcompat a s b a' s₁ s₂ b' hm hv
        subst hs
        exact hno ⟨a', s₁, b', hm, hv⟩
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
  refine ⟨rule6MulRepairedSolution solM solV, ?_⟩
  rw [rule6MulRepairedSolution, projImpl_reductionSolutionOfValid, hUeq]

end Rule6GeneralMul

section Rule7And8

/-- Literal unique-set formula of Figure 9 Rule 7 (`main.tex:778`). -/
@[expose] public noncomputable def rule7AddUnique {ι : Type*}
    (sM sV : TensorStructure ι) : ι → ℝ :=
  fun x ↦
    propInd (sM.U x = 1 ∨ (∃ x', sM.R x x' = 1) ∨ sV.U x = 1 ∨ (∃ x', sV.R x x' = 1))

public theorem rule7AddUnique_apply {ι : Type*}
    (sM sV : TensorStructure ι) (x : ι) :
    rule7AddUnique sM sV x =
      propInd (sM.U x = 1 ∨ (∃ x', sM.R x x' = 1) ∨ sV.U x = 1 ∨ (∃ x', sV.R x x' = 1)) := by
  rfl

/-- Figure 9 Rule 7 (`main.tex:776-780`): general addition with `T_R = 0`. -/
public noncomputable def rule7AddSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M V : ι → ℝ} (solM : ReductionSolution M) (solV : ReductionSolution V) :
    ReductionSolution (M + V) :=
  let T_U := rule7AddUnique (projImpl solM) (projImpl solV)
  have hU01 : ∀ x, T_U x = 0 ∨ T_U x = 1 := fun x ↦ propInd_eq_zero_or_one _
  have hValidM := projImpl_validTensorStructure solM
  have hValidV := projImpl_validTensorStructure solV
  reductionSolutionOfValid (s := ⟨T_U, 0, tensorHadamard T_U (M + V)⟩)
    ⟨⟨fun _ _ ↦ mul_zero _,
      rfl,
      fun _ _ ↦ mul_zero _,
      by
        ext x
        dsimp only
        rw [tensorHadamard_apply]
        rcases hU01 x with h | h <;> rw [h] <;> ring,
      by
        ext x
        dsimp only
        rw [Matrix.zero_mulVec, add_zero, tensorHadamard_apply, Pi.add_apply]
        by_cases h0 : M x + V x = 0
        · rw [h0, mul_zero]
        · have hMV : M x ≠ 0 ∨ V x ≠ 0 := by
            by_contra hboth
            push Not at hboth
            exact h0 (by rw [hboth.1, hboth.2, add_zero])
          have hU1 : T_U x = 1 := by
            dsimp only [T_U]
            rw [rule7AddUnique, propInd_of_pos]
            rcases hMV with hMne | hVne
            · rcases mem_unique_or_redundancy_of_ne_zero hValidM hMne with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
            · rcases mem_unique_or_redundancy_of_ne_zero hValidV hVne with h1 | h2
              · exact Or.inr (Or.inr (Or.inl h1))
              · exact Or.inr (Or.inr (Or.inr h2))
          rw [hU1, one_mul]⟩,
      hU01,
      ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp⟩,
      fun _ _ h ↦ by simp at h⟩

/-- Soundness Theorem for Figure 9 Rule 7 (`main.tex:776-780`): `projImpl` matches Rule 7
verbatim. -/
public theorem soundness_rule7_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M V : ι → ℝ} (solM : ReductionSolution M) (solV : ReductionSolution V) :
    projImpl (rule7AddSolution solM solV) =
      ⟨rule7AddUnique (projImpl solM) (projImpl solV), 0,
        tensorHadamard (rule7AddUnique (projImpl solM) (projImpl solV)) (M + V)⟩ := by
  have h : projImpl (rule7AddSolution solM solV) =
      ⟨rule7AddUnique (projImpl solM) (projImpl solV), 0,
        tensorHadamard (rule7AddUnique (projImpl solM) (projImpl solV)) (M + V)⟩ := by
    rw [rule7AddSolution, projImpl_reductionSolutionOfValid]
  exact h

/-- Cancellation counterexample for exact support in Rule 7 (`main.tex:776-780`). -/
public theorem rule7_exact_support_cancellation_counterexample :
    ∃ (M V : Fin 1 → ℝ) (solM : ReductionSolution M) (solV : ReductionSolution V),
      solM.IsTight ∧ solV.IsTight ∧
      ∀ P : Matrix (Fin 1) (Fin 1) ℝ,
        forget (P *ᵥ (M + V)) ≠ rule7AddUnique (projImpl solM) (projImpl solV) := by
  let M : Fin 1 → ℝ := fun _ ↦ 1
  let V : Fin 1 → ℝ := fun _ ↦ -1
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ 1
  let solM : ReductionSolution M :=
    { R := I1, P := I1,
      isPartialInj_R := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isPartialInjRel,
      isCoordProj_P := isCoordProj_diagonal fun _ ↦ Or.inr rfl,
      reconstruct := by ext i; simp [I1, M],
      proj_comp_recon := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem,
      recon_comp_proj := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem }
  let solV : ReductionSolution V :=
    { R := I1, P := I1,
      isPartialInj_R := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isPartialInjRel,
      isCoordProj_P := isCoordProj_diagonal fun _ ↦ Or.inr rfl,
      reconstruct := by ext i; simp [I1, V],
      proj_comp_recon := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem,
      recon_comp_proj := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem }
  refine ⟨M, V, solM, solV, ?_, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]; ext i
    rw [forget_apply_of_ne_zero (by simp [solM, I1, M])]; simp [solM, I1]
  · rw [ReductionSolution.isTight_iff]; ext i
    rw [forget_apply_of_ne_zero (by simp [solV, I1, V])]; simp [solV, I1]
  · intro P hP
    have h0 : M + V = 0 := by ext i; simp [M, V]
    rw [h0, Matrix.mulVec_zero, forget_zero] at hP
    have hval := congrFun hP 0
    have h1 : rule7AddUnique (projImpl solM) (projImpl solV) 0 = 1 := by
      rw [rule7AddUnique, propInd_of_pos]
      left
      simp [projImpl_U, solM, I1]
    rw [h1] at hval
    simp at hval

/-- Marginalization / projection of a tensor `M : α × β → ℝ` along the `β` coordinate
(`main.tex:783`): `T(a) = ∑ b, M(a, b)`. -/
@[expose] public def tensorProject {α β : Type*} [Fintype β] (M : α × β → ℝ) : α → ℝ :=
  fun a ↦ ∑ b : β, M (a, b)

public theorem tensorProject_apply {α β : Type*} [Fintype β] (M : α × β → ℝ) (a : α) :
    tensorProject M a = ∑ b : β, M (a, b) := by
  rfl

/-- Literal unique-set formula of Figure 9 Rule 8 (`main.tex:785`). -/
@[expose] public noncomputable def rule8ProjUnique {α β : Type*}
    (sM : TensorStructure (α × β)) : α → ℝ :=
  fun a ↦ propInd (∃ b : β, sM.U (a, b) = 1 ∨ ∃ p' : α × β, sM.R (a, b) p' = 1)

public theorem rule8ProjUnique_apply {α β : Type*}
    (sM : TensorStructure (α × β)) (a : α) :
    rule8ProjUnique sM a =
      propInd (∃ b : β, sM.U (a, b) = 1 ∨ ∃ p' : α × β, sM.R (a, b) p' = 1) := rfl

/-- Figure 9 Rule 8 (`main.tex:783-787`): projection / marginalization with `T_R = 0`. -/
public noncomputable def rule8ProjSolution {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : α × β → ℝ} (solM : ReductionSolution M) :
    ReductionSolution (tensorProject M) :=
  let T_U := rule8ProjUnique (projImpl solM)
  have hU01 : ∀ a, T_U a = 0 ∨ T_U a = 1 := fun a ↦ propInd_eq_zero_or_one _
  have hValidM := projImpl_validTensorStructure solM
  reductionSolutionOfValid (s := ⟨T_U, 0, tensorHadamard T_U (tensorProject M)⟩)
    ⟨⟨fun _ _ ↦ mul_zero _,
      rfl,
      fun _ _ ↦ mul_zero _,
      by
        ext a
        dsimp only
        rw [tensorHadamard_apply]
        rcases hU01 a with h | h <;> rw [h] <;> ring,
      by
        ext a
        dsimp only
        rw [Matrix.zero_mulVec, add_zero, tensorHadamard_apply]
        by_cases h0 : tensorProject M a = 0
        · rw [h0, mul_zero]
        · have hex : ∃ b : β, M (a, b) ≠ 0 := by
            by_contra hall
            push Not at hall
            exact h0 (Finset.sum_eq_zero fun b _ ↦ hall b)
          rcases hex with ⟨b, hb⟩
          have hU1 : T_U a = 1 := by
            dsimp only [T_U]
            rw [rule8ProjUnique, propInd_of_pos]
            exact ⟨b, mem_unique_or_redundancy_of_ne_zero hValidM hb⟩
          rw [hU1, one_mul]⟩,
      hU01,
      ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp⟩,
      fun _ _ h ↦ by simp at h⟩

/-- Soundness Theorem for Figure 9 Rule 8 (`main.tex:783-787`): `projImpl` matches Rule 8
verbatim. -/
public theorem soundness_rule8_proj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {M : α × β → ℝ} (solM : ReductionSolution M) :
    projImpl (rule8ProjSolution solM) =
      ⟨rule8ProjUnique (projImpl solM), 0,
        tensorHadamard (rule8ProjUnique (projImpl solM)) (tensorProject M)⟩ := by
  have h : projImpl (rule8ProjSolution solM) =
      ⟨rule8ProjUnique (projImpl solM), 0,
        tensorHadamard (rule8ProjUnique (projImpl solM)) (tensorProject M)⟩ := by
    rw [rule8ProjSolution, projImpl_reductionSolutionOfValid]
  exact h

/-- Cancellation counterexample for exact support in Rule 8 (`main.tex:783-787`). -/
public theorem rule8_exact_support_cancellation_counterexample :
    ∃ (M : Fin 1 × Fin 2 → ℝ) (solM : ReductionSolution M),
      solM.IsTight ∧
      ∀ P : Matrix (Fin 1) (Fin 1) ℝ,
        forget (P *ᵥ tensorProject M) ≠ rule8ProjUnique (projImpl solM) := by
  let M : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else -1
  let I : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1
  let solM : ReductionSolution M :=
    { R := I, P := I,
      isPartialInj_R := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isPartialInjRel,
      isCoordProj_P := isCoordProj_diagonal fun _ ↦ Or.inr rfl,
      reconstruct := by ext p; simp [I, M],
      proj_comp_recon := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem,
      recon_comp_proj := (isCoordProj_diagonal fun _ ↦ Or.inr rfl).isOrthogonalProj.idem }
  refine ⟨M, solM, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext ⟨i, j⟩
    fin_cases i; fin_cases j
    · rw [forget_apply_of_ne_zero (by simp [solM, I, M])]; simp [solM, I]
    · rw [forget_apply_of_ne_zero (by simp [solM, I, M])]; simp [solM, I]
  · intro P hP
    have h0 : tensorProject M = 0 := by
      ext i
      simp [tensorProject, M, Fin.sum_univ_two]
    rw [h0, Matrix.mulVec_zero, forget_zero] at hP
    have hval := congrFun hP 0
    have h1 : rule8ProjUnique (projImpl solM) 0 = 1 := by
      rw [rule8ProjUnique, propInd_of_pos]
      exact ⟨0, Or.inl (by simp [projImpl_U, solM, I])⟩
    rw [h1] at hval
    simp at hval

end Rule7And8

section Figure8AndCorollary

/-- Figure 8 (`fig:uniqueset`, `main.tex:638-660`): all three unique-set inference rules when
input redundancy maps are empty (`M_R = 0`, `V_R = 0`) yield lossless `ValidTensorStructure`s
with empty output redundancy map (`T_R = 0`). -/
public theorem soundness_figure8_unique_sets
    {α σ β : Type*} [Fintype α] [Fintype σ] [Fintype β]
    [DecidableEq α] [DecidableEq σ] [DecidableEq β]
    {M : α × σ → ℝ} {V : σ × β → ℝ} {A B : α × β → ℝ}
    (solM : ReductionSolution M) (solV : ReductionSolution V)
    (solA : ReductionSolution A) (solB : ReductionSolution B)
    (hRM : (projImpl solM).R = 0) (hRV : (projImpl solV).R = 0)
    (hRA : (projImpl solA).R = 0) (hRB : (projImpl solB).R = 0) :
    ValidTensorStructure (tensorOverlapMul M V)
      ⟨fun p ↦ (projImpl solM).U (p.1, p.2.1) * (projImpl solV).U (p.2.1, p.2.2), 0,
        tensorHadamard (fun p ↦ (projImpl solM).U (p.1, p.2.1) * (projImpl solV).U (p.2.1, p.2.2))
          (tensorOverlapMul M V)⟩ ∧
    ValidTensorStructure (A + B)
      ⟨fun p ↦ propInd ((projImpl solA).U p = 1 ∨ (projImpl solB).U p = 1), 0,
        tensorHadamard (fun p ↦ propInd ((projImpl solA).U p = 1 ∨ (projImpl solB).U p = 1))
          (A + B)⟩ ∧
    ValidTensorStructure (tensorProject A)
      ⟨fun a ↦ propInd (∃ b : β, (projImpl solA).U (a, b) = 1), 0,
        tensorHadamard (fun a ↦ propInd (∃ b : β, (projImpl solA).U (a, b) = 1))
          (tensorProject A)⟩ := by
  have hcompat : RedundancyCompatible (projImpl solM).R (projImpl solV).R := by
    intro a s b a' s₁ s₂ b' hm _
    rw [hRM, Matrix.zero_apply] at hm
    norm_num at hm
  refine ⟨?_, ?_, ?_⟩
  · rcases soundness_rule6_mul_compatible solM solV hcompat with ⟨solT, hsolT⟩
    have hValid := projImpl_validTensorStructure solT
    rw [hsolT] at hValid
    have hUeq : literalRule6Unique (projImpl solM) (projImpl solV) =
        fun p ↦ (projImpl solM).U (p.1, p.2.1) * (projImpl solV).U (p.2.1, p.2.2) := by
      ext ⟨a, s, b⟩
      rw [literalRule6Unique]
      rcases (projImpl_validTensorStructure solM).unique_zero_or_one (a, s) with hm0 | hm1 <;>
        rcases (projImpl_validTensorStructure solV).unique_zero_or_one (s, b) with hv0 | hv1
      · rw [hm0, hv0, mul_zero, propInd_of_neg]
        rw [hRM, hRV]; simp
      · rw [hm0, hv1, zero_mul, propInd_of_neg]
        rw [hRM, hRV]; simp
      · rw [hm1, hv0, mul_zero, propInd_of_neg]
        rw [hRM, hRV]; simp
      · rw [hm1, hv1, mul_one, propInd_of_pos]; exact Or.inl ⟨rfl, rfl⟩
    have hReq : literalRule6Redundancy (projImpl solM) (projImpl solV) = 0 := by
      ext p q
      rw [literalRule6Redundancy, Matrix.of_apply, hRM]
      simp
    rw [hUeq, hReq] at hValid
    exact hValid
  · have hValid := projImpl_validTensorStructure (rule7AddSolution solA solB)
    rw [soundness_rule7_add] at hValid
    have hUeq : rule7AddUnique (projImpl solA) (projImpl solB) =
        fun p ↦ propInd ((projImpl solA).U p = 1 ∨ (projImpl solB).U p = 1) := by
      ext p
      rw [rule7AddUnique]
      refine propInd_congr ?_
      rw [hRA, hRB]
      simp
    rw [hUeq] at hValid
    exact hValid
  · have hValid := projImpl_validTensorStructure (rule8ProjSolution solA)
    rw [soundness_rule8_proj] at hValid
    have hUeq : rule8ProjUnique (projImpl solA) =
        fun a ↦ propInd (∃ b : β, (projImpl solA).U (a, b) = 1) := by
      ext a
      rw [rule8ProjUnique]
      refine propInd_congr ?_
      rw [hRA]
      simp
    rw [hUeq] at hValid
    exact hValid

/-- Corollary [Soundness of Inference] for repaired Rule 1 (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule1
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : ι → ℝ} {sM : TensorStructure ι} (hsM : ValidTensorStructure M sM) :
    HasReductionProps (tensorOuter M M)
      (projImpl (rule1SelfOuterSolution (reductionSolutionOfValid hsM))) :=
  (projImpl_validTensorStructure
    (rule1SelfOuterSolution (reductionSolutionOfValid hsM))).toHasReductionProps

/-- Corollary [Soundness of Inference] for Rule 2 disjoint outer product (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule2
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : ι → ℝ} {V : κ → ℝ} {sM : TensorStructure ι} {sV : TensorStructure κ}
    (hsM : ValidTensorStructure M sM) (hsV : ValidTensorStructure V sV) :
    HasReductionProps (tensorOuter M V)
      (projImpl (rule2OuterSolution
        (reductionSolutionOfValid hsM) (reductionSolutionOfValid hsV))) :=
  (projImpl_validTensorStructure
    (rule2OuterSolution (reductionSolutionOfValid hsM)
      (reductionSolutionOfValid hsV))).toHasReductionProps

/-- Corollary [Soundness of Inference] for Rule 3 identical-structure addition
(`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule3
    {ι : Type*} [Fintype ι]
    {M V : ι → ℝ} {sM sV : TensorStructure ι}
    (hsM : ValidTensorStructure M sM) (hsV : ValidTensorStructure V sV)
    (hU : sM.U = sV.U) (hR : sM.R = sV.R) :
    HasReductionProps (M + V) ⟨sM.U, sM.R, tensorHadamard sM.U (M + V)⟩ := by
  classical
  have hU' : (projImpl (reductionSolutionOfValid hsM)).U =
      (projImpl (reductionSolutionOfValid hsV)).U := by
    rw [projImpl_reductionSolutionOfValid, projImpl_reductionSolutionOfValid, hU]
  have hR' : (projImpl (reductionSolutionOfValid hsM)).R =
      (projImpl (reductionSolutionOfValid hsV)).R := by
    rw [projImpl_reductionSolutionOfValid, projImpl_reductionSolutionOfValid, hR]
  have hValid := projImpl_validTensorStructure
    (rule3AddSameSolution (reductionSolutionOfValid hsM) (reductionSolutionOfValid hsV) hU' hR')
  have hUeq : (projImpl (rule3AddSameSolution (reductionSolutionOfValid hsM)
      (reductionSolutionOfValid hsV) hU' hR')).U = sM.U := by
    rw [(soundness_rule3_addSame _ _ hU' hR').1, projImpl_reductionSolutionOfValid]
  have hReq : (projImpl (rule3AddSameSolution (reductionSolutionOfValid hsM)
      (reductionSolutionOfValid hsV) hU' hR')).R = sM.R := by
    rw [(soundness_rule3_addSame _ _ hU' hR').2, projImpl_reductionSolutionOfValid]
  have hCeq : (projImpl (rule3AddSameSolution (reductionSolutionOfValid hsM)
      (reductionSolutionOfValid hsV) hU' hR')).C = tensorHadamard sM.U (M + V) := by
    rw [hValid.compressed_eq, hUeq]
  have hstruct : projImpl (rule3AddSameSolution (reductionSolutionOfValid hsM)
      (reductionSolutionOfValid hsV) hU' hR') = ⟨sM.U, sM.R, tensorHadamard sM.U (M + V)⟩ := by
    ext i <;> [exact congrFun hUeq i; exact congrFun (congrFun hReq i) _; exact congrFun hCeq i]
  rw [hstruct] at hValid
  exact hValid.toHasReductionProps

/-- Corollary [Soundness of Inference] for Rule 4 direct sum (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule4
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : ι → ℝ} {V : κ → ℝ} {sM : TensorStructure ι} {sV : TensorStructure κ}
    (hsM : ValidTensorStructure M sM) (hsV : ValidTensorStructure V sV) :
    HasReductionProps (tensorDirectSum M V)
      (projImpl (rule4DirectSumSolution
        (reductionSolutionOfValid hsM) (reductionSolutionOfValid hsV))) :=
  (projImpl_validTensorStructure
    (rule4DirectSumSolution (reductionSolutionOfValid hsM)
      (reductionSolutionOfValid hsV))).toHasReductionProps

/-- Corollary [Soundness of Inference] for Rule 5 box tensor (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule5
    {k : ℕ} {dims : Fin k → ℕ} (b c : Fin k → ℕ)
    (hbc : ∀ j : Fin k, b j < c j ∧ b j < dims j) :
    HasReductionProps (boxTensor (dims := dims) b c)
      (projImpl (rule5BoxSolution b c hbc)) :=
  (projImpl_validTensorStructure _).toHasReductionProps

/-- Corollary [Soundness of Inference] for repaired Rule 6 (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule6
    {α σ β : Type*} [Fintype α] [Fintype σ] [Fintype β]
    {M : α × σ → ℝ} {V : σ × β → ℝ}
    {sM : TensorStructure (α × σ)} {sV : TensorStructure (σ × β)}
    (hsM : ValidTensorStructure M sM) (hsV : ValidTensorStructure V sV) :
    HasReductionProps (tensorOverlapMul M V)
      ⟨repairedRule6Unique sM sV, literalRule6Redundancy sM sV,
        tensorHadamard (repairedRule6Unique sM sV) (tensorOverlapMul M V)⟩ :=
  (soundness_rule6_mul_repaired_valid hsM hsV).toHasReductionProps

/-- Corollary [Soundness of Inference] for Rule 7 general addition (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule7
    {ι : Type*} [Fintype ι]
    {M V : ι → ℝ} {sM sV : TensorStructure ι}
    (hsM : ValidTensorStructure M sM) (hsV : ValidTensorStructure V sV) :
    HasReductionProps (M + V)
      ⟨rule7AddUnique sM sV, 0, tensorHadamard (rule7AddUnique sM sV) (M + V)⟩ := by
  classical
  have hValid := projImpl_validTensorStructure
    (rule7AddSolution (reductionSolutionOfValid hsM) (reductionSolutionOfValid hsV))
  rw [soundness_rule7_add, projImpl_reductionSolutionOfValid, projImpl_reductionSolutionOfValid]
    at hValid
  exact hValid.toHasReductionProps

/-- Corollary [Soundness of Inference] for Rule 8 projection (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_rule8
    {α β : Type*} [Fintype α] [Fintype β]
    {M : α × β → ℝ} {sM : TensorStructure (α × β)} (hsM : ValidTensorStructure M sM) :
    HasReductionProps (tensorProject M)
      ⟨rule8ProjUnique sM, 0, tensorHadamard (rule8ProjUnique sM) (tensorProject M)⟩ := by
  classical
  have hValid := projImpl_validTensorStructure (rule8ProjSolution (reductionSolutionOfValid hsM))
  rw [soundness_rule8_proj, projImpl_reductionSolutionOfValid] at hValid
  exact hValid.toHasReductionProps

/-- Corollary [Soundness of Inference] for the Default fallback rule (`main.tex:1144-1145`). -/
public theorem corollary_soundness_of_inference_default
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ℝ) :
    HasReductionProps T (projImpl (defaultRuleSolution T)) :=
  (projImpl_validTensorStructure _).toHasReductionProps

end Figure8AndCorollary

section UseCases

/-- Section 5.3 Use Case 1 (UHS, `main.tex:874-899`): upper-triangular Hadamard product by a
symmetric matrix infers upper-triangular unique set `i ≤ j` and empty redundancy map via literal
Figure 9 Rule 6 (which is compatible because `M_R = 0`). -/
public theorem useCase_UHS {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMupper : ∀ i j, j < i → M i j = 0) (hNsymm : N.IsSymm) :
    ValidTensorStructure
      (fun p : PUnit × (Fin n × Fin n) × PUnit ↦ (M ⊙ N) p.2.1.1 p.2.1.2)
      ⟨fun p ↦ if p.2.1.1 ≤ p.2.1.2 then 1 else 0, 0,
        tensorHadamard (fun p ↦ if p.2.1.1 ≤ p.2.1.2 then 1 else 0)
          (fun p : PUnit × (Fin n × Fin n) × PUnit ↦ (M ⊙ N) p.2.1.1 p.2.1.2)⟩ := by
  let eL : Fin n × Fin n ≃ PUnit × (Fin n × Fin n) := (Equiv.punitProd _).symm
  let eR : Fin n × Fin n ≃ (Fin n × Fin n) × PUnit := (Equiv.prodPUnit _).symm
  let solM0 : ReductionSolution (matrixToTensor M) :=
    { R := Matrix.diagonal fun p : Fin n × Fin n ↦ if p.1 ≤ p.2 then 1 else 0
      P := Matrix.diagonal fun p : Fin n × Fin n ↦ if p.1 ≤ p.2 then 1 else 0
      isPartialInj_R := (isCoordProj_diagonal fun p ↦ by split_ifs <;> simp).isPartialInjRel
      isCoordProj_P := isCoordProj_diagonal fun p ↦ by split_ifs <;> simp
      reconstruct := by
        ext ⟨i, j⟩
        simp only [Matrix.mulVec_diagonal, matrixToTensor_apply]
        by_cases hle : i ≤ j
        · simp [hle]
        · have hlt : j < i := lt_of_not_ge hle
          simp [hle, hMupper i j hlt]
      proj_comp_recon :=
        (isCoordProj_diagonal fun p ↦ by split_ifs <;> simp).isOrthogonalProj.idem
      recon_comp_proj :=
        (isCoordProj_diagonal fun p ↦ by split_ifs <;> simp).isOrthogonalProj.idem }
  let solM := solM0.reindex eL
  let solN := (symmetricMatrixSolution hNsymm).reindex eR
  have hRM0 : (projImpl solM).R = 0 := by
    ext p q
    rw [projImpl_reindex_R, projImpl_R]
    simp [solM0]
  have hcompat : RedundancyCompatible (projImpl solM).R (projImpl solN).R := by
    intro a s b a' s₁ s₂ b' hm _
    rw [hRM0, Matrix.zero_apply] at hm
    norm_num at hm
  rcases soundness_rule6_mul_compatible solM solN hcompat with ⟨solT, hsolT⟩
  have hValid := projImpl_validTensorStructure solT
  rw [hsolT] at hValid
  have hTeq : tensorOverlapMul (matrixToTensor M ∘ eL.symm) (matrixToTensor N ∘ eR.symm) =
      fun p : PUnit × (Fin n × Fin n) × PUnit ↦ (M ⊙ N) p.2.1.1 p.2.1.2 := by
    ext ⟨u, ⟨i, j⟩, v⟩
    simp [tensorOverlapMul_apply, eL, eR, matrixToTensor_apply, Matrix.hadamard_apply]
  have hUeq : literalRule6Unique (projImpl solM) (projImpl solN) =
      fun p : PUnit × (Fin n × Fin n) × PUnit ↦ if p.2.1.1 ≤ p.2.1.2 then 1 else 0 := by
    ext ⟨u, ⟨i, j⟩, v⟩
    rw [literalRule6Unique]
    have hUM : (projImpl solM).U (u, (i, j)) = if i ≤ j then 1 else 0 := by
      rw [projImpl_reindex_U, projImpl_U]
      simp [solM0, eL]
    have hUN : (projImpl solN).U ((i, j), v) = if i ≤ j then 1 else 0 := by
      rw [projImpl_reindex_U]
      exact (symmetricMatrixSolution_projImpl hNsymm i j i j).1
    by_cases hle : i ≤ j
    · rw [propInd_of_pos]
      · simp [hle]
      · left
        simp [hUM, hUN, hle]
    · rw [propInd_of_neg]
      · simp [hle]
      · rw [hUM, hUN, hRM0]
        simp [hle]
  have hReq : literalRule6Redundancy (projImpl solM) (projImpl solN) = 0 := by
    ext p q
    rw [literalRule6Redundancy, Matrix.of_apply, hRM0]
    simp
  rw [hTeq, hUeq, hReq] at hValid
  exact hValid

/-- Section 5.3 Use Case 2 (RMD, `main.tex:901-927`): multiplying an `m × n` row matrix `M`
(nonzeros in row `r`) by an `n × n` diagonal matrix `N` infers row-only unique set `i = r` via
Figure 8 multiplication `(i, k, j)` followed by Figure 8 projection over `k`. -/
public theorem useCase_RMD {m n : ℕ} {r : Fin m}
    {M : Matrix (Fin m) (Fin n) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsRowOnly r M) (hN : IsDiagonal N) :
    ValidTensorStructure (matrixToTensor (M * N))
      ⟨fun p ↦ if p.1 = r then 1 else 0, 0,
        tensorHadamard (fun p ↦ if p.1 = r then 1 else 0) (matrixToTensor (M * N))⟩ := by
  let solM := rowOnlyMatrixSolution hM
  let solN := diagonalMatrixSolution hN
  have hRM : (projImpl solM).R = 0 := (rowOnlyMatrixSolution_projImpl hM).2
  have hRN : (projImpl solN).R = 0 := (diagonalMatrixSolution_projImpl hN).2
  have hcompat : RedundancyCompatible (projImpl solM).R (projImpl solN).R := by
    intro a s b a' s₁ s₂ b' hm _
    rw [hRM, Matrix.zero_apply] at hm
    norm_num at hm
  rcases soundness_rule6_mul_compatible solM solN hcompat with ⟨solS, hsolS⟩
  let e : Fin m × Fin n × Fin n ≃ (Fin m × Fin n) × Fin n :=
    { toFun := fun p ↦ ((p.1, p.2.2), p.2.1)
      invFun := fun p ↦ (p.1.1, p.2, p.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let solS' := solS.reindex e
  have hValid := projImpl_validTensorStructure (rule8ProjSolution solS')
  rw [soundness_rule8_proj] at hValid
  have hTeq : tensorProject (tensorOverlapMul (matrixToTensor M) (matrixToTensor N) ∘ e.symm) =
      matrixToTensor (M * N) := by
    ext ⟨i, j⟩
    simp [tensorProject, tensorOverlapMul_apply, e, matrixToTensor_apply, Matrix.mul_apply]
  have hS'R : (projImpl solS').R = 0 := by
    ext p q
    rw [projImpl_reindex_R, hsolS]
    dsimp only
    rw [literalRule6Redundancy, Matrix.of_apply, hRM]
    simp
  have hUeq : rule8ProjUnique (projImpl solS') =
      fun p : Fin m × Fin n ↦ if p.1 = r then 1 else 0 := by
    ext ⟨i, j⟩
    rw [rule8ProjUnique]
    have hS'U : ∀ k : Fin n, (projImpl solS').U ((i, j), k) =
        if i = r ∧ k = j then 1 else 0 := fun k ↦ by
      rw [projImpl_reindex_U]
      change (projImpl solS).U (i, k, j) = _
      rw [hsolS]
      dsimp only
      rw [literalRule6Unique]
      have hUM : (projImpl solM).U (i, k) = if i = r then 1 else 0 :=
        (rowOnlyMatrixSolution_projImpl hM).1 i k
      have hUN : (projImpl solN).U (k, j) = if k = j then 1 else 0 :=
        (diagonalMatrixSolution_projImpl hN).1 k j
      by_cases hcond : i = r ∧ k = j
      · rcases hcond with ⟨rfl, rfl⟩
        rw [propInd_of_pos]
        · simp
        · left
          simp [hUM, hUN]
      · rw [propInd_of_neg]
        · simp [hcond]
        · rw [hRM, hRN, hUM, hUN]
          simp only [Matrix.zero_apply, zero_ne_one, exists_false, and_false, false_and, or_false]
          intro ⟨hm, hn⟩
          by_cases hir : i = r
          · by_cases hkj : k = j
            · exact hcond ⟨hir, hkj⟩
            · simp [hkj] at hn
          · simp [hir] at hm
    by_cases hir : i = r
    · subst hir
      rw [propInd_of_pos]
      · simp
      · exact ⟨j, Or.inl (by simp [hS'U j])⟩
    · rw [propInd_of_neg]
      · simp [hir]
      · rintro ⟨k, hk | ⟨_, h0⟩⟩
        · simp [hS'U k, hir] at hk
        · rw [hS'R] at h0
          simp at h0
  rw [hTeq, hUeq] at hValid
  exact hValid

/-- Section 5.4 Use Case 2 (DTTV, `main.tex:934-970`): contracting a diagonal 3-tensor `M`
(nonzeros only at `i = j = k`) with a vector `N` yields a diagonal matrix unique set `i = j`
and empty redundancy map. -/
public theorem useCase_DTTV {m : ℕ}
    {M : (Fin m × Fin m) × Fin m → ℝ} {N : Fin m → ℝ}
    (hMdiag : ∀ i j k, ¬ (i = j ∧ j = k) → M ((i, j), k) = 0) :
    ValidTensorStructure
      (fun p : Fin m × Fin m ↦ ∑ k : Fin m, M (p, k) * N k)
      ⟨fun p ↦ if p.1 = p.2 then 1 else 0, 0,
        tensorHadamard (fun p ↦ if p.1 = p.2 then 1 else 0)
          (fun p : Fin m × Fin m ↦ ∑ k : Fin m, M (p, k) * N k)⟩ := by
  let B : (Fin m × Fin m) × Fin m → ℝ := fun p ↦ M p * N p.2
  let solB : ReductionSolution B :=
    { R := Matrix.diagonal fun p : (Fin m × Fin m) × Fin m ↦
        if p.1.1 = p.1.2 ∧ p.1.2 = p.2 then 1 else 0
      P := Matrix.diagonal fun p : (Fin m × Fin m) × Fin m ↦
        if p.1.1 = p.1.2 ∧ p.1.2 = p.2 then 1 else 0
      isPartialInj_R := (isCoordProj_diagonal fun p ↦ by split_ifs <;> simp).isPartialInjRel
      isCoordProj_P := isCoordProj_diagonal fun p ↦ by split_ifs <;> simp
      reconstruct := by
        ext ⟨⟨i, j⟩, k⟩
        simp only [Matrix.mulVec_diagonal, B]
        by_cases h : i = j ∧ j = k
        · simp [h]
        · simp [h, hMdiag i j k h]
      proj_comp_recon :=
        (isCoordProj_diagonal fun p ↦ by split_ifs <;> simp).isOrthogonalProj.idem
      recon_comp_proj :=
        (isCoordProj_diagonal fun p ↦ by split_ifs <;> simp).isOrthogonalProj.idem }
  have hValid := projImpl_validTensorStructure (rule8ProjSolution solB)
  rw [soundness_rule8_proj] at hValid
  have hUeq : rule8ProjUnique (projImpl solB) =
      fun p : Fin m × Fin m ↦ if p.1 = p.2 then 1 else 0 := by
    ext ⟨i, j⟩
    rw [rule8ProjUnique]
    by_cases hij : i = j
    · subst hij
      rw [propInd_of_pos]
      · simp
      · exact ⟨i, Or.inl (by simp [projImpl_U, solB])⟩
    · rw [propInd_of_neg]
      · simp [hij]
      · rintro ⟨k, hk | ⟨_, h0⟩⟩
        · simp [projImpl_U, solB, hij] at hk
        · simp [projImpl_R, solB] at h0
  have hAeq : tensorProject B = fun p : Fin m × Fin m ↦ ∑ k : Fin m, M (p, k) * N k := rfl
  rw [hUeq, hAeq] at hValid
  exact hValid

end UseCases

end Papers.arxiv_2211_10482
