module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v3), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2202_03607.StatesOverTime
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# EPR State Over Time, Noise-Induced Positivity, and Leifer–Spekkens Tangency

This module formalizes Example 2.15, Remark 2.16 (with Figure 1), and Remark 2.17 (with Equation
(2.18) and Figure 2) from Fullwood and Parzygnat, *On quantum states over time*
(`arXiv:2202.03607v3`):

* **Example 2.15** (`mainv3.tex`, lines 1027–1038): for
  $\mathcal{A} = \mathcal{B} = \mathbb{M}_2(\mathbb{C})$, $\omega = \frac{1}{2}\mathrm{tr}$, and
  $F(B) = \begin{bmatrix}0 & 1 \\ -1 & 0\end{bmatrix} B^{\mathsf{T}}
  \begin{bmatrix}0 & -1 \\ 1 & 0\end{bmatrix}$, $F$ is unital and positive, not completely positive
  (bridged to `CStarMatrix.not_exists_completelyPositiveMap_transposeLinearMap` via unitary
  conjugation), and $\mathscr{D}[F \star \omega]$ is the entangled EPR singlet density matrix.
* **Remark 2.16 & Figure 1 (`PAN.png`)** (`mainv3.tex`, lines 1041–1072): depolarizing noise
  perturbations $\omega_{p,\epsilon} = (1-\epsilon)\omega_p + \frac{\epsilon}{2}\mathrm{tr}$ and
  $F_\delta = (1-\delta)\mathrm{id}_{\mathbb{M}_2(\mathbb{C})} +
  \frac{\delta}{2}(\mathrm{!}_{\mathbb{M}_2(\mathbb{C})} \circ \mathrm{tr})$ for
  $\rho_p = \mathrm{diag}(p, 1-p)$; exact expansion of $F_\delta \star \omega_{p,\epsilon}$, exact
  $4 \times 4$ density matrix, characteristic polynomial, exact smallest eigenvalue
  $\lambda_{\mathrm{corr}}(p,\delta,\epsilon)$ (including the missing $-\epsilon^2$ term), exact
  positivity threshold characterizing the boundary surface of Figure 1, and formal counterexamples
  to two minor typographical slips in `mainv3.tex` lines 1054 and 1062.
* **Remark 2.17, Equation (2.18), & Figure 2 (`LStangentFPex1.png`, `LStangentFPex2.png`)**
  (`mainv3.tex`, lines 1074–1099): Leifer–Spekkens state over time density
  $\mathscr{D}[F \star_{\mathrm{LS}} \omega] =
  (\sqrt{\rho} \otimes \mathds{1})\mathscr{D}[F](\sqrt{\rho} \otimes \mathds{1})$, first-order
  tangency (`HasDerivAt`) between $(F \star \omega_p)(M \otimes N)$ and
  $(F \star_{\mathrm{LS}} \omega_p)(M \otimes N)$ at $p = 1/2$, strict positivity on $[0,1]$ for the
  effect pair of Figure 2(a), and negativity at $p = 0$ (while $P_{\mathrm{LS}} \ge 0$ on $[0,1]$)
  for the effect pair of Figure 2(b).

## Main declarations

* `Papers.arxiv_2202_03607.matrix2TensorEquiv`: canonical $^*$-algebra equivalence
  $\mathbb{M}_2(\mathbb{C}) \otimes_{\mathbb{C}} \mathbb{M}_2(\mathbb{C}) \simeq_{\star}
  \mathbb{M}_4(\mathbb{C})$ in computational basis order $(0,0),(0,1),(1,0),(1,1)$.
* `Papers.arxiv_2202_03607.eprMap`, `Papers.arxiv_2202_03607.eprMap_isUnitalMap`,
  `Papers.arxiv_2202_03607.eprMap_isPositiveMap`,
  `Papers.arxiv_2202_03607.not_exists_completelyPositiveMap_eprMap`,
  `Papers.arxiv_2202_03607.eprDensityMatrix4_eq`,
  `Papers.arxiv_2202_03607.eprDensityMatrix4_isDensityMatrix`,
  `Papers.arxiv_2202_03607.isState_statesOverTimeStar_eprMap`: Example 2.15.
* `Papers.arxiv_2202_03607.noisyQubitState`, `Papers.arxiv_2202_03607.noisyIdChannel`,
  `Papers.arxiv_2202_03607.statesOverTimeStar_noisyIdChannel_noisyQubitState`,
  `Papers.arxiv_2202_03607.noisyDensityMatrix4_eq`,
  `Papers.arxiv_2202_03607.noisyMinEigenvalue`,
  `Papers.arxiv_2202_03607.isState_noisy_iff_nonneg_noisyMinEigenvalue`,
  `Papers.arxiv_2202_03607.counterexample_noisy_expansion_typo`,
  `Papers.arxiv_2202_03607.counterexample_noisy_eigenvalue_typo`: Remark 2.16 and Figure 1.
* `Papers.arxiv_2202_03607.leiferSpekkensDensity`,
  `Papers.arxiv_2202_03607.leiferSpekkensState`,
  `Papers.arxiv_2202_03607.leiferSpekkensState_tmul`,
  `Papers.arxiv_2202_03607.leiferSpekkensState_nonneg_of_posSemidef`,
  `Papers.arxiv_2202_03607.probLS`, `Papers.arxiv_2202_03607.probFP`,
  `Papers.arxiv_2202_03607.probLS_at_half_eq_probFP`,
  `Papers.arxiv_2202_03607.hasDerivAt_probLS_at_half`,
  `Papers.arxiv_2202_03607.fig2a_probFP_pos`,
  `Papers.arxiv_2202_03607.fig2b_probFP_zero_neg`,
  `Papers.arxiv_2202_03607.fig2b_probLS_nonneg`: Remark 2.17, Equation (2.18), and Figure 2.

## Source correspondence

* Example 2.15 (`mainv3.tex`, lines 1027–1038): `eprSpinFlip`, `eprMap`, `halfTraceState`,
  `eprMap_isUnitalMap`, `eprMap_isPositiveMap`, `not_exists_completelyPositiveMap_eprMap`,
  `eprDensityMatrix4_eq`, `eprDensityMatrix4_isDensityMatrix`,
  `isState_statesOverTimeStar_eprMap`.
* Remark 2.16 and Figure 1 (, , lines 1041–1072):
  `qubitDiagDensity`, `qubitDiagState`, `noisyQubitState`, `noisyIdChannel`,
  `statesOverTimeStar_noisyIdChannel_noisyQubitState`, `noisyDensityMatrix4_eq`,
  `charpoly_noisyDensityMatrix4`, `noisyMinEigenvalue`,
  `isState_noisy_iff_nonneg_noisyMinEigenvalue`, `counterexample_noisy_expansion_typo`,
  `counterexample_noisy_eigenvalue_typo`.
* Remark 2.17, Equation (2.18), and Figure 2 (,
  , lines 1074–1099):
  `leiferSpekkensDensity`, `leiferSpekkensState`, `leiferSpekkensState_tmul`,
  `leiferSpekkensState_nonneg_of_posSemidef`, `probLS`, `probFP`,
  `probLS_at_half_eq_probFP`, `hasDerivAt_probLS_at_half`, `fig2aEffectM`, `fig2aEffectN`,
  `fig2a_probFP_pos`, `fig2bEffectM`, `fig2bEffectN`, `fig2b_probFP_zero_neg`,
  `fig2b_probLS_nonneg`.

## Formalization notes

* In Remark 2.16 (`mainv3.tex`, line 1054), the second term of the noisy expansion is printed as
  `(1-\delta)\epsilon(\omega \circ \mathrm{bloom}_F)` instead of
  `(1-\delta)\epsilon((\frac{1}{2}\mathrm{tr}) \circ \mathrm{bloom}_F)`; the $4 \times 4$ matrix
  at line 1058 agrees with the corrected expansion
  (`statesOverTimeStar_noisyIdChannel_noisyQubitState` vs. `counterexample_noisy_expansion_typo`).
* In Remark 2.16 (`mainv3.tex`, line 1062), the discriminant polynomial inside
  $\lambda(p,\delta,\epsilon)$ is printed as
  $5 - 4p(1-\epsilon)^2 + 4p^2(1-\epsilon)^2 - 2(1-\epsilon)\epsilon$, omitting $-\epsilon^2$; the
  actual smallest eigenvalue of the $4 \times 4$ matrix at line 1058 includes $-\epsilon^2$
  (`charpoly_noisyDensityMatrix4` vs. `counterexample_noisy_eigenvalue_typo`).
-/

public section

noncomputable section

open scoped Matrix TensorProduct Kronecker ComplexOrder MatrixOrder CStarAlgebra

namespace Papers.arxiv_2202_03607

/-! ### Computational-basis $4 \times 4$ Kronecker isomorphism -/

section Matrix2Tensor

/-- Canonical $^*$-algebra equivalence
$\mathbb{M}_2(\mathbb{C}) \otimes_{\mathbb{C}} \mathbb{M}_2(\mathbb{C}) \simeq_{\star}
\mathbb{M}_4(\mathbb{C})$ sending $A \otimes B$ to the $4 \times 4$ Kronecker product $A \otimesₖ B$
indexed in lexicographic qubit order $(0,0),(0,1),(1,0),(1,1)$ via `finProdFinEquiv`. -/
def matrix2TensorEquiv :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ :=
  let d : Fin 1 → ℕ := fun _ ↦ 2
  let e1 : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] MultiMatrixFin d :=
    { toFun := fun A _ ↦ A
      invFun := fun M ↦ M 0
      left_inv := fun _ ↦ rfl
      right_inv := fun M ↦ by funext z; fin_cases z; rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  ((tensorStarAlgEquivCongr e1 e1).trans (multiMatrixTensorStarAlgEquiv d d)).trans
    { toFun := fun M ↦ M 0
      invFun := fun N _ ↦ N
      left_inv := fun M ↦ by funext z; fin_cases z; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }

/-- On pure tensors, `matrix2TensorEquiv` evaluates to the reindexed Kronecker product
`(A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv`. -/
theorem matrix2TensorEquiv_tmul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matrix2TensorEquiv (A ⊗ₜ[ℂ] B) =
      Matrix.reindex (finProdFinEquiv (m := 2) (n := 2))
        (finProdFinEquiv (m := 2) (n := 2)) (A ⊗ₖ B) :=
  multiMatrixLeftHom_mul_rightHom (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 2)
    (fun _ ↦ A) (fun _ ↦ B) 0

/-- Entrywise formula for `matrix2TensorEquiv` on pure tensors. -/
@[simp]
theorem matrix2TensorEquiv_tmul_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (r s : Fin 4) :
    matrix2TensorEquiv (A ⊗ₜ[ℂ] B) r s =
      A ((finProdFinEquiv (m := 2) (n := 2)).symm r).1
        ((finProdFinEquiv (m := 2) (n := 2)).symm s).1 *
      B ((finProdFinEquiv (m := 2) (n := 2)).symm r).2
        ((finProdFinEquiv (m := 2) (n := 2)).symm s).2 := by
  rw [matrix2TensorEquiv_tmul]
  rfl

private theorem finProdFinEquiv_symm_0 :
    ((finProdFinEquiv (m := 2) (n := 2)).symm 0).1 = 0 ∧
      ((finProdFinEquiv (m := 2) (n := 2)).symm 0).2 = 0 := by decide

private theorem finProdFinEquiv_symm_1 :
    ((finProdFinEquiv (m := 2) (n := 2)).symm 1).1 = 0 ∧
      ((finProdFinEquiv (m := 2) (n := 2)).symm 1).2 = 1 := by decide

private theorem finProdFinEquiv_symm_2 :
    ((finProdFinEquiv (m := 2) (n := 2)).symm 2).1 = 1 ∧
      ((finProdFinEquiv (m := 2) (n := 2)).symm 2).2 = 0 := by decide

private theorem finProdFinEquiv_symm_3 :
    ((finProdFinEquiv (m := 2) (n := 2)).symm 3).1 = 1 ∧
      ((finProdFinEquiv (m := 2) (n := 2)).symm 3).2 = 1 := by decide

/-- Explicit $4 \times 4$ matrix formula for `matrix2TensorEquiv (A ⊗ₜ[ℂ] B)`. -/
theorem matrix2TensorEquiv_tmul_eq (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    matrix2TensorEquiv (A ⊗ₜ[ℂ] B) =
      !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
         A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
         A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
         A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1] := by
  ext r s
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
    · rw [matrix2TensorEquiv_tmul_apply]
      simp only [finProdFinEquiv_symm_0, finProdFinEquiv_symm_1, finProdFinEquiv_symm_2,
        finProdFinEquiv_symm_3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]

/-- `matrix2TensorEquiv` preserves the canonical trace `algTrace`. -/
@[simp]
theorem trace_matrix2TensorEquiv (x : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    (matrix2TensorEquiv x).trace = algTrace x := by
  induction x using TensorProduct.inductionOn with
  | tmul A B =>
    rw [matrix2TensorEquiv_tmul, trace_matrix_reindex, Matrix.trace_kronecker, algTrace_tmul,
      algTrace_matrix_apply, algTrace_matrix_apply]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, Matrix.trace_add, map_add, hx₁, hx₂]

/-- `matrix2TensorEquiv` preserves and reflects `IsPositive`. -/
theorem isPositive_matrix2TensorEquiv_iff
    (x : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    IsPositive (matrix2TensorEquiv x) ↔ IsPositive x :=
  isPositive_map_iff_of_starAlgEquiv matrix2TensorEquiv x

/-- A functional $\Phi$ on $\mathbb{M}_2(\mathbb{C}) \otimes \mathbb{M}_2(\mathbb{C})$ is a state if
and only if `matrix2TensorEquiv (functionalDensity Φ)` is a $4 \times 4$ density matrix. -/
theorem isState_iff_isDensityMatrix_matrix2TensorEquiv
    (Φ : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    IsState Φ ↔ (matrix2TensorEquiv (functionalDensity Φ)).IsDensityMatrix := by
  rw [isState_iff_functionalDensity, isDensityMatrix_iff_isPositive_and_algTrace,
    isPositive_matrix2TensorEquiv_iff, algTrace_matrix_apply, trace_matrix2TensorEquiv]

end Matrix2Tensor

/-! ### Example 2.15: The EPR state as a state over time -/

section Example215

/-- The unitary spin-flip matrix $J = \begin{bmatrix}0 & 1 \\ -1 & 0\end{bmatrix}$ on
$\mathbb{C}^2$. -/
def eprSpinFlip : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Adjoint of `eprSpinFlip`: $J^\dagger = \begin{bmatrix}0 & -1 \\ 1 & 0\end{bmatrix} = -J$. -/
theorem conjTranspose_eprSpinFlip : eprSpinFlipᴴ = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eprSpinFlip]

/-- Unitarity of `eprSpinFlip`: $J J^\dagger = \mathds{1}_2$. -/
@[simp]
theorem eprSpinFlip_mul_conjTranspose : eprSpinFlip * eprSpinFlipᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eprSpinFlip, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left unitarity of `eprSpinFlip`: $J^\dagger J = \mathds{1}_2$. -/
@[simp]
theorem conjTranspose_mul_eprSpinFlip : eprSpinFlipᴴ * eprSpinFlip = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eprSpinFlip, Matrix.mul_apply, Fin.sum_univ_two]

/-- The positive, unital, non-completely-positive qubit inference map
$F(B) = \begin{bmatrix}0 & 1 \\ -1 & 0\end{bmatrix} B^{\mathsf{T}}
\begin{bmatrix}0 & -1 \\ 1 & 0\end{bmatrix}$ on $\mathbb{M}_2(\mathbb{C})$. -/
def eprMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun B := eprSpinFlip * Bᵀ * eprSpinFlipᴴ
  map_add' B₁ B₂ := by rw [Matrix.transpose_add, mul_add, add_mul]
  map_smul' c B := by
    rw [Matrix.transpose_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply]

/-- Evaluating `eprMap` gives $J B^{\mathsf{T}} J^\dagger$. -/
theorem eprMap_apply (B : Matrix (Fin 2) (Fin 2) ℂ) :
    eprMap B = eprSpinFlip * Bᵀ * eprSpinFlipᴴ := by rfl

/-- Explicit $2 \times 2$ entrywise formula for `eprMap B`:
$F\begin{bmatrix}a & b \\ c & d\end{bmatrix} = \begin{bmatrix}d & -b \\ -c & a\end{bmatrix}$. -/
theorem eprMap_entry (B : Matrix (Fin 2) (Fin 2) ℂ) :
    eprMap B = !![B 1 1, -B 0 1; -B 1 0, B 0 0] := by
  ext i j
  rw [eprMap_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, eprSpinFlip, Matrix.conjTranspose_apply,
    Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `eprMap` is unital. -/
theorem eprMap_isUnitalMap : IsUnitalMap eprMap := by
  rw [isUnitalMap_iff, eprMap_apply, Matrix.transpose_one, mul_one, eprSpinFlip_mul_conjTranspose]

/-- `eprMap` is positive. -/
theorem eprMap_isPositiveMap : IsPositiveMap eprMap := by
  rintro _ ⟨M, rfl⟩
  refine ⟨(M.map star) * eprSpinFlipᴴ, ?_⟩
  change eprSpinFlip * (Mᴴ * M)ᵀ * eprSpinFlipᴴ =
    ((M.map star) * eprSpinFlipᴴ)ᴴ * ((M.map star) * eprSpinFlipᴴ)
  have h1 : (Mᴴ * M)ᵀ = Mᵀ * M.map star := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.star_def, Fin.sum_univ_two]
    ring
  have h2 : (M.map star)ᴴ = Mᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]
  rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h2]
  simp [Matrix.mul_assoc]

/-- `eprMap` is $\dagger$-preserving. -/
theorem eprMap_isSelfAdjointMap : IsSelfAdjointMap eprMap :=
  eprMap_isPositiveMap.isSelfAdjointMap

/-- `eprMap` is self-adjoint with respect to the Hilbert–Schmidt inner product: $F^* = F$. -/
theorem hsAdjoint_eprMap : hsAdjoint eprMap = eprMap := by
  symm
  rw [eq_hsAdjoint_iff]
  intro A B
  rw [algTrace_matrix_apply, algTrace_matrix_apply]
  change (Aᴴ * eprMap B).trace = ((eprMap A)ᴴ * B).trace
  rw [eprMap_entry A, eprMap_entry B, Matrix.trace, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg]
  ring

/-- `eprMap` transported to `CStarMatrix (Fin 2) (Fin 2) ℂ` for Choi/complete-positivity
analysis. -/
def cstarEprMap :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv.toAlgEquiv.toLinearMap ∘ₗ eprMap ∘ₗ
    CStarMatrix.ofMatrixStarAlgEquiv.symm.toAlgEquiv.toLinearMap

/-- `eprMap` is not completely positive: `cstarEprMap` does not lift to a
`CompletelyPositiveMap` on `CStarMatrix (Fin 2) (Fin 2) ℂ`, proved by composing with inner
conjugation by `eprSpinFlip` to recover `CStarMatrix.transposeLinearMap (Fin 2)`. -/
theorem not_exists_completelyPositiveMap_eprMap :
    ¬ ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ,
        φ.toLinearMap = cstarEprMap := by
  rintro ⟨φ, hφ⟩
  let J : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix eprSpinFlip
  have hJ1 : J * star J = 1 := by
    change CStarMatrix.ofMatrix (eprSpinFlip * eprSpinFlipᴴ) = 1
    rw [eprSpinFlip_mul_conjTranspose]; rfl
  have hJ2 : star J * J = 1 := by
    change CStarMatrix.ofMatrix (eprSpinFlipᴴ * eprSpinFlip) = 1
    rw [conjTranspose_mul_eprSpinFlip]; rfl
  let conjJ : CStarMatrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ star J * X * J
      invFun := fun Y ↦ J * Y * star J
      left_inv := fun X ↦ by
        calc J * (star J * X * J) * star J
            = (J * star J) * X * (J * star J) := by simp [mul_assoc]
          _ = X := by rw [hJ1, one_mul, mul_one]
      right_inv := fun Y ↦ by
        calc star J * (J * Y * star J) * J
            = (star J * J) * Y * (star J * J) := by simp [mul_assoc]
          _ = Y := by rw [hJ2, one_mul, mul_one]
      map_mul' := fun X Y ↦ by
        calc star J * (X * Y) * J
            = star J * X * (1 * Y) * J := by rw [one_mul]; simp [mul_assoc]
          _ = star J * X * ((J * star J) * Y) * J := by rw [hJ1]
          _ = (star J * X * J) * (star J * Y * J) := by simp [mul_assoc]
      map_add' := fun X Y ↦ by rw [mul_add, add_mul]
      map_smul' := fun c X ↦ by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      map_star' := fun X ↦ by simp [mul_assoc] }
  let ψ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toLinearMap := conjJ.toAlgEquiv.toLinearMap.comp φ.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        have hmap : M.map (conjJ.toAlgEquiv.toLinearMap.comp φ.toLinearMap) =
            (M.map φ.toLinearMap).map conjJ.toNonUnitalStarAlgHom := by
          ext a b; rfl
        rw [hmap]
        exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
          conjJ.toNonUnitalStarAlgHom k (M.map φ.toLinearMap)
          (φ.map_cstarMatrix_nonneg' k M hM) }
  refine CStarMatrix.not_exists_completelyPositiveMap_transposeLinearMap (n := Fin 2) ⟨ψ, ?_⟩
  ext X i j
  have happ : ψ.toLinearMap X = conjJ (cstarEprMap X) := by
    have hψ : ψ.toLinearMap X = conjJ (φ.toLinearMap X) := rfl
    rw [hψ, hφ]
  let M : Matrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix.symm X
  have hmat : CStarMatrix.ofMatrix.symm (conjJ (cstarEprMap X)) = Mᵀ := by
    change eprSpinFlipᴴ * (eprSpinFlip * Mᵀ * eprSpinFlipᴴ) * eprSpinFlip = Mᵀ
    have hassoc : eprSpinFlipᴴ * (eprSpinFlip * Mᵀ * eprSpinFlipᴴ) * eprSpinFlip =
        (eprSpinFlipᴴ * eprSpinFlip) * Mᵀ * (eprSpinFlipᴴ * eprSpinFlip) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, conjTranspose_mul_eprSpinFlip, one_mul, mul_one]
  exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N i j)
    ((congrArg CStarMatrix.ofMatrix.symm happ).trans hmat)

/-- The maximally mixed qubit state $\omega = \frac{1}{2}\mathrm{tr}$ on
$\mathbb{M}_2(\mathbb{C})$. -/
def halfTraceState : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • algTrace (A := Matrix (Fin 2) (Fin 2) ℂ)

/-- `halfTraceState` is a genuine state on $\mathbb{M}_2(\mathbb{C})$. -/
theorem isState_halfTraceState : IsState halfTraceState := by
  refine ⟨?_, ?_⟩
  · intro M hM
    rw [halfTraceState, LinearMap.smul_apply, isPositive_complex_iff]
    obtain ⟨hre, him⟩ := hM.algTrace_nonneg
    have hval : (2 : ℂ)⁻¹ • algTrace M = (((algTrace M).re / 2 : ℝ) : ℂ) := by
      rw [smul_eq_mul]
      apply Complex.ext
      · simp [Complex.mul_re, div_eq_inv_mul]
      · rw [algTrace_matrix_apply] at him
        simp [Complex.mul_im, him]
    rw [hval, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  · rw [isUnitalMap_iff]
    change (2 : ℂ)⁻¹ * algTrace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [algTrace_matrix_apply, Matrix.trace_one, Fintype.card_fin]
    norm_num

/-- Density matrix of `halfTraceState`:
$\mathscr{D}[\frac{1}{2}\mathrm{tr}] = \frac{1}{2}\mathds{1}_2$. -/
@[simp]
theorem functionalDensity_halfTraceState :
    functionalDensity halfTraceState = (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  symm
  rw [eq_functionalDensity_iff]
  intro M
  rw [Algebra.smul_mul_assoc, one_mul, map_smul]
  rfl

/-- Explicit $4 \times 4$ matrix formula for $\mathscr{D}[F \star \omega]$ with
$F = \mathrm{eprMap}$ and $\omega = \frac{1}{2}\mathrm{tr}$:
$\mathscr{D}[F \star \omega] = \frac{1}{2}\begin{bmatrix}
0 & 0 & 0 & 0 \\ 0 & 1 & -1 & 0 \\ 0 & -1 & 1 & 0 \\ 0 & 0 & 0 & 0
\end{bmatrix}$. -/
theorem eprDensityMatrix4_eq :
    matrix2TensorEquiv (functionalDensity (statesOverTimeStar eprMap halfTraceState)) =
      (2 : ℂ)⁻¹ • !![(0 : ℂ), 0, 0, 0; 0, 1, -1, 0; 0, -1, 1, 0; 0, 0, 0, 0] := by
  have hunit : ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₜ[ℂ]
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ)⁻¹ • 1 := by
    change includeLeftMap _ _ ((2 : ℂ)⁻¹ • 1) = (2 : ℂ)⁻¹ • 1
    rw [map_smul, includeLeftMap_apply]
    rfl
  have hd : functionalDensity (statesOverTimeStar eprMap halfTraceState) =
      (2 : ℂ)⁻¹ • channelDensity eprMap := by
    rw [functionalDensity_statesOverTimeStar, functionalDensity_halfTraceState, hunit,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul, ← smul_add, smul_smul]
    module
  have hsum : channelDensity eprMap =
      Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] eprMap (Matrix.single 0 0 (1 : ℂ)) +
      Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] eprMap (Matrix.single 1 0 (1 : ℂ)) +
      Matrix.single 1 0 (1 : ℂ) ⊗ₜ[ℂ] eprMap (Matrix.single 0 1 (1 : ℂ)) +
      Matrix.single 1 1 (1 : ℂ) ⊗ₜ[ℂ] eprMap (Matrix.single 1 1 (1 : ℂ)) := by
    rw [channelDensity_matrix_of_isSelfAdjointMap eprMap_isSelfAdjointMap, hsAdjoint_eprMap,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    abel
  rw [hd, hsum, map_smul, map_add, map_add, map_add,
    matrix2TensorEquiv_tmul_eq, matrix2TensorEquiv_tmul_eq, matrix2TensorEquiv_tmul_eq,
    matrix2TensorEquiv_tmul_eq]
  simp only [eprMap_entry]
  ext r s
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply]
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.single]

/-- The EPR state-over-time density matrix is a genuine $4 \times 4$ density matrix
(positive semidefinite of unit trace). -/
theorem eprDensityMatrix4_isDensityMatrix :
    (matrix2TensorEquiv
      (functionalDensity (statesOverTimeStar eprMap halfTraceState))).IsDensityMatrix := by
  rw [eprDensityMatrix4_eq, isDensityMatrix_iff_isPositive_and_algTrace]
  constructor
  · let P : Matrix (Fin 4) (Fin 4) ℂ :=
      (2 : ℂ)⁻¹ • !![(0 : ℂ), 0, 0, 0; 0, 1, -1, 0; 0, -1, 1, 0; 0, 0, 0, 0]
    refine ⟨P, ?_⟩
    change P = Pᴴ * P
    have hPherm : Pᴴ = P := by
      ext r s
      fin_cases r <;> fin_cases s <;> simp [P, Matrix.conjTranspose_apply]
    rw [hPherm]
    ext r s
    rw [Matrix.mul_apply]
    fin_cases r <;> fin_cases s <;>
      simp [P, Fin.sum_univ_four] <;> norm_num
  · rw [algTrace_matrix_apply, Matrix.trace_smul, Matrix.trace]
    simp [Fin.sum_univ_four]
    norm_num

/-- Consequently, `statesOverTimeStar eprMap halfTraceState` is a genuine quantum state on
$\mathbb{M}_2(\mathbb{C}) \otimes \mathbb{M}_2(\mathbb{C})$ even though `eprMap` is not completely
positive. -/
theorem isState_statesOverTimeStar_eprMap :
    IsState (statesOverTimeStar eprMap halfTraceState) :=
  (isState_iff_isDensityMatrix_matrix2TensorEquiv _).mpr eprDensityMatrix4_isDensityMatrix

end Example215

/-! ### Remark 2.16 and Figure 1 (`PAN.png`): Depolarizing noise and positivity threshold -/

section Remark216

/-- Diagonal qubit matrix $\rho_p = \begin{bmatrix}p & 0 \\ 0 & 1 - p\end{bmatrix}$. -/
def qubitDiagDensity (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p : ℂ), 0; 0, ((1 - p : ℝ) : ℂ)]

/-- The functional $\omega_p = \mathrm{tr}(\rho_p\,\cdot)$ associated with `qubitDiagDensity p`. -/
def qubitDiagState (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (functionalDensityEquiv (Matrix (Fin 2) (Fin 2) ℂ)).symm (qubitDiagDensity p)

/-- The functional density of `qubitDiagState p` is `qubitDiagDensity p`. -/
@[simp]
theorem functionalDensity_qubitDiagState (p : ℝ) :
    functionalDensity (qubitDiagState p) = qubitDiagDensity p := by
  rw [qubitDiagState, ← functionalDensityEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Evaluating `qubitDiagState p` on $A \in \mathbb{M}_2(\mathbb{C})$ yields
$p A_{00} + (1 - p) A_{11}$. -/
theorem qubitDiagState_apply (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDiagState p A = (p : ℂ) * A 0 0 + ((1 - p : ℝ) : ℂ) * A 1 1 := by
  have h := algTrace_functionalDensity_mul (qubitDiagState p) A
  rw [functionalDensity_qubitDiagState, algTrace_matrix_apply] at h
  rw [← h, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [qubitDiagDensity]

/-- For $p \in [0, 1]$, `qubitDiagDensity p` is positive semidefinite. -/
theorem posSemidef_qubitDiagDensity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (qubitDiagDensity p).PosSemidef := by
  have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) p 0 (1 - p)
  have hprod : (0 : ℝ) ^ 2 ≤ p * (1 - p) := by
    have : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    linarith
  simpa [qubitDiagDensity] using h.mpr ⟨hp0, sub_nonneg.mpr hp1, hprod⟩

/-- For $p \in [0, 1]$, `qubitDiagState p` is a positive linear functional. -/
theorem isPositiveMap_qubitDiagState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPositiveMap (qubitDiagState p) := by
  rw [isPositiveMap_iff_isPositive_functionalDensity, functionalDensity_qubitDiagState,
    isPositive_matrix_iff]
  exact posSemidef_qubitDiagDensity hp0 hp1

/-- For $p \in [0, 1]$, `qubitDiagState p` is a genuine state on $\mathbb{M}_2(\mathbb{C})$. -/
theorem isState_qubitDiagState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsState (qubitDiagState p) := by
  refine ⟨isPositiveMap_qubitDiagState hp0 hp1, ?_⟩
  rw [isUnitalMap_iff, qubitDiagState_apply]
  simp

/-- Depolarizing-noise perturbation of the initial diagonal qubit state:
$\omega_{p,\epsilon} := (1 - \epsilon)\omega_p + \frac{\epsilon}{2}\mathrm{tr}$. -/
def noisyQubitState (p ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  ((1 - ε : ℝ) : ℂ) • qubitDiagState p + ((ε / 2 : ℝ) : ℂ) • algTrace

/-- Functional density of `noisyQubitState p ε`. -/
theorem functionalDensity_noisyQubitState (p ε : ℝ) :
    functionalDensity (noisyQubitState p ε) =
      !![(((1 - ε) * p + ε / 2 : ℝ) : ℂ), 0; 0, (((1 - ε) * (1 - p) + ε / 2 : ℝ) : ℂ)] := by
  rw [noisyQubitState, functionalDensity_add, functionalDensity_smul, functionalDensity_smul,
    functionalDensity_qubitDiagState, functionalDensity_algTrace]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitDiagDensity]

/-- Depolarizing-noise perturbation of the identity channel on $\mathbb{M}_2(\mathbb{C})$:
$F_\delta := (1 - \delta)\mathrm{id}_{\mathbb{M}_2(\mathbb{C})} +
\frac{\delta}{2}(\mathrm{!}_{\mathbb{M}_2(\mathbb{C})} \circ \mathrm{tr})$. -/
def noisyIdChannel (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - δ : ℝ) : ℂ) • LinearMap.id +
    ((δ / 2 : ℝ) : ℂ) • (shriekMap (Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ algTrace)

/-- Tensor product of two linear functionals
$\omega \otimes \xi : \mathcal{A} \otimes \mathcal{B} \to \mathbb{C}$ sending
$a \otimes b \mapsto \omega(a)\xi(b)$. -/
def tensorFunctional {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ω : A →ₗ[ℂ] ℂ) (ξ : B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℂ ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map ω ξ

/-- Evaluating `tensorFunctional ω ξ` on $a \otimes b$ gives $\omega(a)\,\xi(b)$. -/
@[simp]
theorem tensorFunctional_tmul {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ω : A →ₗ[ℂ] ℂ) (ξ : B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    tensorFunctional ω ξ (a ⊗ₜ[ℂ] b) = ω a * ξ b := by
  simp [tensorFunctional, mul_comm]

/-- Functional density of a product functional $\omega \otimes \xi$. -/
@[simp]
theorem functionalDensity_tensorFunctional {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (ω : A →ₗ[ℂ] ℂ) (ξ : B →ₗ[ℂ] ℂ) :
    functionalDensity (tensorFunctional ω ξ) = functionalDensity ω ⊗ₜ[ℂ] functionalDensity ξ := by
  symm
  rw [eq_functionalDensity_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, algTrace_tmul, algTrace_functionalDensity_mul,
      algTrace_functionalDensity_mul, tensorFunctional_tmul]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [mul_add, map_add, map_add, hx₁, hx₂]

/-- Bilinear expansion of $F_\delta \star \omega_{p,\epsilon}$ for the noisy identity channel and
noisy diagonal qubit state:
$F_\delta \star \omega_{p,\epsilon} = (1-\delta)(1-\epsilon)(\mathrm{id} \star \omega_p) +
(1-\delta)\epsilon\bigl((\frac{1}{2}\mathrm{tr}) \circ \mathrm{bloom}_{\mathrm{id}}\bigr) +
\frac{\delta(1-\epsilon)}{2}(\omega_p \otimes \mathrm{tr}) +
\frac{\delta\epsilon}{4}(\mathrm{tr} \otimes \mathrm{tr})$. -/
theorem statesOverTimeStar_noisyIdChannel_noisyQubitState (p ε δ : ℝ) :
    statesOverTimeStar (noisyIdChannel δ) (noisyQubitState p ε) =
      (((1 - δ) * (1 - ε) : ℝ) : ℂ) • statesOverTimeStar LinearMap.id (qubitDiagState p) +
      (((1 - δ) * ε : ℝ) : ℂ) • (halfTraceState ∘ₗ bloom LinearMap.id) +
      (((δ * (1 - ε) / 2 : ℝ)) : ℂ) • tensorFunctional (qubitDiagState p) algTrace +
      (((δ * ε / 4 : ℝ)) : ℂ) • tensorFunctional algTrace algTrace := by
  rw [noisyIdChannel, noisyQubitState, statesOverTimeStar_add_left,
    statesOverTimeStar_smul_left, statesOverTimeStar_smul_left,
    statesOverTimeStar_add_right, statesOverTimeStar_add_right,
    statesOverTimeStar_smul_right, statesOverTimeStar_smul_right,
    statesOverTimeStar_smul_right, statesOverTimeStar_smul_right]
  apply TensorProduct.ext'
  intro A B
  have hcomm : algTrace (B * A) = algTrace (A * B) := algTrace_mul_comm B A
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    statesOverTimeStar_tmul, LinearMap.id_apply, shriekMap_apply, halfTraceState,
    bloom_tmul, tensorFunctional_tmul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    mul_one, one_mul, map_smul, smul_eq_mul, hcomm]
  push_cast
  ring

/-- Counterexample showing that replacing
$(\frac{1}{2}\mathrm{tr}) \circ \mathrm{bloom}_{\mathrm{id}}$ by
$\omega_p \circ \mathrm{bloom}_{\mathrm{id}}$ in the bilinear expansion of
$F_\delta \star \omega_{p,\epsilon}$ fails at $(p, \epsilon, \delta) = (1, 1, 0)$ on
$E_{11} \otimes E_{11}$ ($1/2 \neq 0$). -/
theorem counterexample_noisy_expansion_typo :
    let p : ℝ := 1
    let ε : ℝ := 1
    let δ : ℝ := 0
    statesOverTimeStar (noisyIdChannel δ) (noisyQubitState p ε) ≠
      (((1 - δ) * (1 - ε) : ℝ) : ℂ) • statesOverTimeStar LinearMap.id (qubitDiagState p) +
      (((1 - δ) * ε : ℝ) : ℂ) • (qubitDiagState p ∘ₗ bloom LinearMap.id) +
      (((δ * (1 - ε) / 2 : ℝ)) : ℂ) • tensorFunctional (qubitDiagState p) algTrace +
      (((δ * ε / 4 : ℝ)) : ℂ) • tensorFunctional algTrace algTrace := by
  intro p ε δ h
  let E11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  have heval := congrArg (fun Φ ↦ Φ (E11 ⊗ₜ[ℂ] E11)) h
  have htr : algTrace (E11 * E11) = 1 := by
    dsimp only [E11]
    rw [Matrix.single_mul_single_same, mul_one, algTrace_matrix_apply, Matrix.trace,
      Fin.sum_univ_two]
    simp [Matrix.single]
  have hω : qubitDiagState 1 (E11 * E11) = 0 := by
    dsimp only [E11]
    rw [Matrix.single_mul_single_same, mul_one, qubitDiagState_apply]
    simp [Matrix.single]
  rw [statesOverTimeStar_noisyIdChannel_noisyQubitState] at heval
  simp only [p, ε, δ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    bloom_tmul, LinearMap.id_apply, halfTraceState, smul_eq_mul, htr, hω] at heval
  norm_num at heval

/-- Explicit $4 \times 4$ matrix representing the noisy qubit state over time
$F_\delta \star \omega_{p,\epsilon}$. -/
def noisyTargetMatrix4 (p δ ε : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a : ℝ := (1 - ε) * p + ε / 2
  let b : ℝ := (1 - ε) * (1 - p) + ε / 2
  !![(((1 - δ / 2) * a : ℝ) : ℂ), 0, 0, 0;
     0, (((δ / 2) * a : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ), 0;
     0, (((1 - δ) / 2 : ℝ) : ℂ), (((δ / 2) * b : ℝ) : ℂ), 0;
     0, 0, 0, (((1 - δ / 2) * b : ℝ) : ℂ)]

/-- Explicit $4 \times 4$ swap matrix representing
$\mathscr{D}[\mathrm{id}_{\mathbb{M}_2(\mathbb{C})}]$. -/
theorem matrix2TensorEquiv_channelDensity_id :
    matrix2TensorEquiv (channelDensity (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _)) =
      !![(1 : ℂ), 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
  have hsum : channelDensity (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) =
      Matrix.single 0 0 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 0 0 (1 : ℂ) +
      Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ) +
      Matrix.single 1 0 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 0 1 (1 : ℂ) +
      Matrix.single 1 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 1 (1 : ℂ) := by
    rw [channelDensity_id_matrix_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    abel
  rw [hsum, map_add, map_add, map_add,
    matrix2TensorEquiv_tmul_eq, matrix2TensorEquiv_tmul_eq,
    matrix2TensorEquiv_tmul_eq, matrix2TensorEquiv_tmul_eq]
  ext r s
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
  fin_cases r <;> fin_cases s <;> simp [Matrix.single]

/-- Exact $4 \times 4$ density matrix of $F_\delta \star \omega_{p,\epsilon}$, equal to
`noisyTargetMatrix4 p δ ε`. -/
theorem noisyDensityMatrix4_eq (p δ ε : ℝ) :
    matrix2TensorEquiv
        (functionalDensity (statesOverTimeStar (noisyIdChannel δ) (noisyQubitState p ε))) =
      noisyTargetMatrix4 p δ ε := by
  have hDshriek : channelDensity
      (shriekMap (Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ algTrace (A := Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    symm
    rw [eq_channelDensity_iff]
    intro x
    rw [one_mul]
    induction x using TensorProduct.inductionOn with
    | tmul A B =>
      rw [algTrace_tmul, channelState_tmul, LinearMap.comp_apply, shriekMap_apply,
        Algebra.mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]
    | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
  have hDF : channelDensity (noisyIdChannel δ) =
      ((1 - δ : ℝ) : ℂ) • channelDensity (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) +
      ((δ / 2 : ℝ) : ℂ) • 1 := by
    rw [noisyIdChannel, ← channelDensityEquiv_apply, map_add, map_smul, map_smul,
      channelDensityEquiv_apply, channelDensityEquiv_apply, hDshriek]
  set a : ℝ := (1 - ε) * p + ε / 2
  set b : ℝ := (1 - ε) * (1 - p) + ε / 2
  have hrho4 : matrix2TensorEquiv (functionalDensity (noisyQubitState p ε) ⊗ₜ[ℂ]
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      !![(a : ℂ), 0, 0, 0; 0, (a : ℂ), 0, 0; 0, 0, (b : ℂ), 0; 0, 0, 0, (b : ℂ)] := by
    rw [functionalDensity_noisyQubitState, matrix2TensorEquiv_tmul_eq]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [a, b]
  have hDF4 : matrix2TensorEquiv (channelDensity (noisyIdChannel δ)) =
      !![((1 - δ / 2 : ℝ) : ℂ), 0, 0, 0;
         0, ((δ / 2 : ℝ) : ℂ), ((1 - δ : ℝ) : ℂ), 0;
         0, ((1 - δ : ℝ) : ℂ), ((δ / 2 : ℝ) : ℂ), 0;
         0, 0, 0, ((1 - δ / 2 : ℝ) : ℂ)] := by
    rw [hDF, map_add, map_smul, map_smul, matrix2TensorEquiv_channelDensity_id, map_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] <;>
      ring
  rw [functionalDensity_statesOverTimeStar, map_smul, map_add, map_mul, map_mul, hDF4, hrho4]
  ext r s
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  fin_cases r <;> fin_cases s <;>
    simp [noisyTargetMatrix4, a, b, Fin.sum_univ_four,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] <;> ring

/-- Characteristic polynomial of the $4 \times 4$ noisy density matrix `noisyTargetMatrix4 p δ ε`,
factoring into the outer diagonal linear factors and the central $2 \times 2$ quadratic factor
whose discriminant contains the $-\epsilon^2$ term. -/
theorem charpoly_noisyDensityMatrix4 (p δ ε : ℝ) :
    let a : ℝ := (1 - ε) * p + ε / 2
    let b : ℝ := (1 - ε) * (1 - p) + ε / 2
    (noisyTargetMatrix4 p δ ε).charpoly =
      (Polynomial.X - Polynomial.C (((1 - δ / 2) * a : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - δ / 2) * b : ℝ) : ℂ)) *
      (Polynomial.X ^ 2 - Polynomial.C ((δ / 2 : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((δ ^ 2 * a * b / 4 - (1 - δ) ^ 2 / 4 : ℝ) : ℂ)) := by
  intro a b
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [noisyTargetMatrix4, a, b, Matrix.charmatrix_apply,
    Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  have hne02 : (0 : Fin 4) ≠ 2 := by decide
  have hne03 : (0 : Fin 4) ≠ 3 := by decide
  have hne12 : (1 : Fin 4) ≠ 2 := by decide
  have hne13 : (1 : Fin 4) ≠ 3 := by decide
  have hne20 : (2 : Fin 4) ≠ 0 := by decide
  have hne21 : (2 : Fin 4) ≠ 1 := by decide
  have hne23 : (2 : Fin 4) ≠ 3 := by decide
  have hne30 : (3 : Fin 4) ≠ 0 := by decide
  have hne31 : (3 : Fin 4) ≠ 1 := by decide
  have hne32 : (3 : Fin 4) ≠ 2 := by decide
  simp only [hne02, hne03, hne12, hne13, hne20, hne21, hne23, hne30, hne31, hne32, ↓reduceIte,
    zero_sub, map_zero]
  have hcast :
      Polynomial.C ((δ ^ 2 * ((1 - ε) * p + ε / 2) * ((1 - ε) * (1 - p) + ε / 2) / 4 -
        (1 - δ) ^ 2 / 4 : ℝ) : ℂ) =
      Polynomial.C (((δ / 2) * ((1 - ε) * p + ε / 2) : ℝ) : ℂ) *
        Polynomial.C (((δ / 2) * ((1 - ε) * (1 - p) + ε / 2) : ℝ) : ℂ) -
      Polynomial.C (((1 - δ) / 2 : ℝ) : ℂ) * Polynomial.C (((1 - δ) / 2 : ℝ) : ℂ) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    push_cast
    ring
  have htr_cast :
      Polynomial.C ((δ / 2 : ℝ) : ℂ) =
        Polynomial.C (((δ / 2) * ((1 - ε) * p + ε / 2) : ℝ) : ℂ) +
        Polynomial.C (((δ / 2) * ((1 - ε) * (1 - p) + ε / 2) : ℝ) : ℂ) := by
    rw [← map_add]
    congr 1
    push_cast
    ring
  rw [hcast, htr_cast]
  ring

/-- Polynomial identity showing that the discriminant of the central $2 \times 2$ block of
`noisyTargetMatrix4 p δ ε` equals
$\frac{1}{4}\bigl(4 - 8\delta + \delta^2(5 - 4p(1-\epsilon)^2 + 4p^2(1-\epsilon)^2
- 2(1-\epsilon)\epsilon - \epsilon^2)\bigr)$. -/
theorem noisyDiscriminant_eq (p δ ε : ℝ) :
    let a : ℝ := (1 - ε) * p + ε / 2
    let b : ℝ := (1 - ε) * (1 - p) + ε / 2
    (δ / 2) ^ 2 - 4 * (δ ^ 2 * a * b / 4 - (1 - δ) ^ 2 / 4) =
      (4 - 8 * δ + δ ^ 2 *
        (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2)) / 4 := by
  intro a b
  dsimp only [a, b]
  ring

/-- Nonnegativity of the noisy central-block discriminant for all
$(p, \delta, \epsilon) \in \mathbb{R}^3$. -/
theorem noisyDiscriminant_nonneg (p δ ε : ℝ) :
    0 ≤ 4 - 8 * δ + δ ^ 2 *
      (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2) := by
  have hsq :
      4 - 8 * δ + δ ^ 2 *
        (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2) =
      4 * (1 - δ) ^ 2 + δ ^ 2 * (1 - ε) ^ 2 * (2 * p - 1) ^ 2 := by ring
  rw [hsq]
  positivity

/-- Smallest eigenvalue $\lambda_{\mathrm{corr}}(p, \delta, \epsilon)$ of the central
$2 \times 2$ block of `noisyTargetMatrix4 p δ ε`, including the $-\epsilon^2$ term inside the
square root. -/
def noisyMinEigenvalue (p δ ε : ℝ) : ℝ :=
  (δ - Real.sqrt (4 - 8 * δ + δ ^ 2 *
    (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2))) / 4

/-- `noisyMinEigenvalue p δ ε` is an exact root of the characteristic polynomial of
`noisyTargetMatrix4 p δ ε`. -/
theorem isRoot_charpoly_noisyMinEigenvalue (p δ ε : ℝ) :
    Polynomial.IsRoot (noisyTargetMatrix4 p δ ε).charpoly ((noisyMinEigenvalue p δ ε : ℝ) : ℂ) := by
  rw [Polynomial.IsRoot.def, charpoly_noisyDensityMatrix4]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  suffices hquad :
      (((noisyMinEigenvalue p δ ε : ℝ) : ℂ) ^ 2 -
        ((δ / 2 : ℝ) : ℂ) * ((noisyMinEigenvalue p δ ε : ℝ) : ℂ) +
        ((δ ^ 2 * ((1 - ε) * p + ε / 2) * ((1 - ε) * (1 - p) + ε / 2) / 4 -
          (1 - δ) ^ 2 / 4 : ℝ) : ℂ)) = 0 by
    rw [hquad, mul_zero]
  norm_cast
  set D : ℝ := 4 - 8 * δ + δ ^ 2 *
    (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2)
  have hD : Real.sqrt D ^ 2 = D := Real.sq_sqrt (noisyDiscriminant_nonneg p δ ε)
  have h1 : ((δ - Real.sqrt D) / 4) ^ 2 - (δ / 2) * ((δ - Real.sqrt D) / 4) =
      (Real.sqrt D ^ 2 - δ ^ 2) / 16 := by ring
  rw [noisyMinEigenvalue, h1, hD]
  dsimp only [D]
  ring

/-- Counterexample showing that omitting $-\epsilon^2$ inside the square root of
`noisyMinEigenvalue` fails at $(p, \delta, \epsilon) = (0, 3/4, 1)$: the true smallest eigenvalue
is `noisyMinEigenvalue 0 (3/4) 1 = 1/16 > 0`, whereas the formula without $-\epsilon^2$ evaluates
to $(3 - \sqrt{13})/16 < 0$ and is not a root of the characteristic polynomial. -/
theorem counterexample_noisy_eigenvalue_typo :
    let p : ℝ := 0
    let δ : ℝ := 3 / 4
    let ε : ℝ := 1
    let lamPaper : ℝ := (δ - Real.sqrt (4 - 8 * δ + δ ^ 2 *
      (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε))) / 4
    noisyMinEigenvalue p δ ε = 1 / 16 ∧
      lamPaper < 0 ∧
      ¬ Polynomial.IsRoot (noisyTargetMatrix4 p δ ε).charpoly (lamPaper : ℂ) := by
  intro p δ ε lamPaper
  have htrue_rad : (4 - 8 * δ + δ ^ 2 *
      (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2)) =
      (1 / 2 : ℝ) ^ 2 := by
    dsimp only [p, δ, ε]
    norm_num
  have htrue : noisyMinEigenvalue p δ ε = 1 / 16 := by
    rw [noisyMinEigenvalue, htrue_rad, Real.sqrt_sq (by norm_num)]
    dsimp only [δ]
    norm_num
  have hrad : (4 - 8 * δ + δ ^ 2 *
      (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε)) = 13 / 16 := by
    dsimp only [p, δ, ε]
    norm_num
  have hgt : (3 / 4 : ℝ) < Real.sqrt (13 / 16) := by
    have h9 : (3 / 4 : ℝ) = Real.sqrt (9 / 16) := by
      rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hneg : lamPaper < 0 := by
    have hlam : lamPaper = (3 / 4 - Real.sqrt (13 / 16)) / 4 := by
      dsimp only [lamPaper, δ]
      rw [hrad]
    linarith
  refine ⟨htrue, hneg, fun hroot ↦ ?_⟩
  rw [Polynomial.IsRoot.def, charpoly_noisyDensityMatrix4] at hroot
  have heval : (((Polynomial.X - Polynomial.C (((1 - δ / 2) * ((1 - ε) * p + ε / 2) : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - δ / 2) * ((1 - ε) * (1 - p) + ε / 2) : ℝ) : ℂ)) *
      (Polynomial.X ^ 2 - Polynomial.C ((δ / 2 : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((δ ^ 2 * ((1 - ε) * p + ε / 2) * ((1 - ε) * (1 - p) + ε / 2) / 4 -
          (1 - δ) ^ 2 / 4 : ℝ) : ℂ))).eval (lamPaper : ℂ)) =
      (((lamPaper - 5 / 16) ^ 3 * (lamPaper - 1 / 16) : ℝ) : ℂ) := by
    simp only [p, δ, ε, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    ring
  rw [heval, Complex.ofReal_eq_zero] at hroot
  have hnz1 : (lamPaper - 5 / 16) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
  have hnz2 : lamPaper - 1 / 16 ≠ 0 := by linarith
  exact mul_ne_zero hnz1 hnz2 hroot

/-- Positivity characterization for the noisy qubit state over time: for
$(p, \delta, \epsilon) \in [0, 1]^3$, $F_\delta \star \omega_{p,\epsilon}$ is a genuine state if
and only if the smallest eigenvalue `noisyMinEigenvalue p δ ε` is nonnegative, which in turn holds
if and only if
$(1 - \delta)^2 \le \delta^2 \bigl((1 - \epsilon)p + \frac{\epsilon}{2}\bigr)
\bigl((1 - \epsilon)(1 - p) + \frac{\epsilon}{2}\bigr)$. -/
theorem isState_noisy_iff_nonneg_noisyMinEigenvalue {p δ ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (IsState (statesOverTimeStar (noisyIdChannel δ) (noisyQubitState p ε)) ↔
      0 ≤ noisyMinEigenvalue p δ ε) ∧
    (0 ≤ noisyMinEigenvalue p δ ε ↔
      (1 - δ) ^ 2 ≤ δ ^ 2 * ((1 - ε) * p + ε / 2) * ((1 - ε) * (1 - p) + ε / 2)) := by
  set a : ℝ := (1 - ε) * p + ε / 2
  set b : ℝ := (1 - ε) * (1 - p) + ε / 2
  have ha : 0 ≤ a := by dsimp [a]; nlinarith
  have hb : 0 ≤ b := by dsimp [b]; nlinarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  set D : ℝ := 4 - 8 * δ + δ ^ 2 *
    (5 - 4 * p * (1 - ε) ^ 2 + 4 * p ^ 2 * (1 - ε) ^ 2 - 2 * (1 - ε) * ε - ε ^ 2)
  have hD_id : δ ^ 2 - D = 16 * (δ ^ 2 * a * b / 4 - (1 - δ) ^ 2 / 4) := by
    dsimp [D, a, b]; ring
  have heig_iff : 0 ≤ noisyMinEigenvalue p δ ε ↔
      (1 - δ) ^ 2 ≤ δ ^ 2 * a * b := by
    rw [noisyMinEigenvalue]
    have hdiv : 0 ≤ (δ - Real.sqrt D) / 4 ↔ Real.sqrt D ≤ δ := by
      constructor <;> intro h <;> linarith
    rw [hdiv]
    constructor
    · intro hle
      have hsq : Real.sqrt D ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg D]) hle
      rw [Real.sq_sqrt (noisyDiscriminant_nonneg p δ ε)] at hsq
      linarith
    · intro hle
      have hDle : D ≤ δ ^ 2 := by linarith
      exact (Real.sqrt_le_iff).mpr ⟨hδ0, hDle⟩
  refine ⟨?_, heig_iff⟩
  rw [isState_iff_isDensityMatrix_matrix2TensorEquiv, noisyDensityMatrix4_eq,
    Matrix.isDensityMatrix_iff, heig_iff]
  have htr : (noisyTargetMatrix4 p δ ε).trace = 1 := by
    rw [Matrix.trace]
    simp only [noisyTargetMatrix4, Fin.sum_univ_four, Matrix.diag_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_cast
    dsimp [a, b] at hab ⊢
    nlinarith
  rw [htr, and_iff_left rfl]
  have hHerm : (noisyTargetMatrix4 p δ ε).IsHermitian := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [noisyTargetMatrix4, Matrix.conjTranspose_apply]
  let midMat : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(((δ / 2) * a : ℝ) : ℂ), (((1 - δ) / 2 : ℝ) : ℂ);
       (((1 - δ) / 2 : ℝ) : ℂ), (((δ / 2) * b : ℝ) : ℂ)]
  have hmid_iff : midMat.PosSemidef ↔
      0 ≤ (δ / 2) * a ∧ 0 ≤ (δ / 2) * b ∧ ((1 - δ) / 2) ^ 2 ≤ ((δ / 2) * a) * ((δ / 2) * b) :=
    Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) ((δ / 2) * a) ((1 - δ) / 2) ((δ / 2) * b)
  constructor
  · intro hpsd
    let e : Fin 2 → Fin 4 := ![1, 2]
    have hsub : ((noisyTargetMatrix4 p δ ε).submatrix e e).PosSemidef := hpsd.submatrix e
    have hsub_eq : (noisyTargetMatrix4 p δ ε).submatrix e e = midMat := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hsub_eq, hmid_iff] at hsub
    nlinarith [hsub.2.2]
  · intro hineq
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
    intro x
    have hquad : star x ⬝ᵥ (noisyTargetMatrix4 p δ ε) *ᵥ x =
        (((1 - δ / 2) * a : ℝ) : ℂ) * (star (x 0) * x 0) +
        (((1 - δ / 2) * b : ℝ) : ℂ) * (star (x 3) * x 3) +
        (![star (x 1), star (x 2)] ⬝ᵥ midMat *ᵥ ![x 1, x 2]) := by
      simp only [noisyTargetMatrix4, midMat, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
        Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hquad]
    have h0 : 0 ≤ (((1 - δ / 2) * a : ℝ) : ℂ) * (star (x 0) * x 0) :=
      mul_nonneg (Complex.zero_le_real.mpr (by nlinarith)) (star_mul_self_nonneg (x 0))
    have h3 : 0 ≤ (((1 - δ / 2) * b : ℝ) : ℂ) * (star (x 3) * x 3) :=
      mul_nonneg (Complex.zero_le_real.mpr (by nlinarith)) (star_mul_self_nonneg (x 3))
    have hmid_psd : midMat.PosSemidef :=
      hmid_iff.mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hmid := hmid_psd.dotProduct_mulVec_nonneg ![x 1, x 2]
    have hstar_vec : star (![x 1, x 2] : Fin 2 → ℂ) = ![star (x 1), star (x 2)] := by
      ext i; fin_cases i <;> rfl
    rw [← hstar_vec]
    exact add_nonneg (add_nonneg h0 h3) hmid

end Remark216

/-! ### Leifer–Spekkens tangency -/

section Remark217

/-- The Leifer–Spekkens state-over-time density
$\mathscr{D}[F \star_{\mathrm{LS}} \omega] :=
(\sqrt{\rho} \otimes \mathds{1}_n)\,\mathscr{D}[F]\,(\sqrt{\rho} \otimes \mathds{1}_n)$ with
$\rho = \mathscr{D}[\omega]$. -/
def leiferSpekkensDensity {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ω : Matrix m m ℂ →ₗ[ℂ] ℂ) :
    Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ :=
  let s := CFC.sqrt (functionalDensity ω) ⊗ₜ[ℂ] (1 : Matrix n n ℂ)
  s * channelDensity F * s

/-- The Leifer–Spekkens state over time functional $F \star_{\mathrm{LS}} \omega$ defined via
$\mathscr{D}[F \star_{\mathrm{LS}} \omega]$. -/
def leiferSpekkensState {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ω : Matrix m m ℂ →ₗ[ℂ] ℂ) :
    Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
  (functionalDensityEquiv (Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ)).symm (leiferSpekkensDensity F ω)

/-- Functional density of `leiferSpekkensState F ω`. -/
@[simp]
theorem functionalDensity_leiferSpekkensState {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ω : Matrix m m ℂ →ₗ[ℂ] ℂ) :
    functionalDensity (leiferSpekkensState F ω) = leiferSpekkensDensity F ω := by
  rw [leiferSpekkensState, ← functionalDensityEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Evaluating `leiferSpekkensState F ω` on $M \otimes N$ gives
$\mathrm{tr}(\sqrt{\rho}\, M\, \sqrt{\rho}\, F(N))$. -/
theorem leiferSpekkensState_tmul {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (ω : Matrix m m ℂ →ₗ[ℂ] ℂ)
    (M : Matrix m m ℂ) (N : Matrix n n ℂ) :
    leiferSpekkensState F ω (M ⊗ₜ[ℂ] N) =
      algTrace (CFC.sqrt (functionalDensity ω) * M * CFC.sqrt (functionalDensity ω) * F N) := by
  rw [← algTrace_functionalDensity_mul, functionalDensity_leiferSpekkensState,
    leiferSpekkensDensity]
  set r : Matrix m m ℂ := CFC.sqrt (functionalDensity ω)
  have h1 : r ⊗ₜ[ℂ] (1 : Matrix n n ℂ) * channelDensity F * (r ⊗ₜ[ℂ] 1) * (M ⊗ₜ[ℂ] N) =
      (r ⊗ₜ[ℂ] 1) * (channelDensity F * ((r * M) ⊗ₜ[ℂ] N)) := by
    calc r ⊗ₜ[ℂ] (1 : Matrix n n ℂ) * channelDensity F * (r ⊗ₜ[ℂ] 1) * (M ⊗ₜ[ℂ] N)
        = (r ⊗ₜ[ℂ] 1) * (channelDensity F * ((r ⊗ₜ[ℂ] 1) * (M ⊗ₜ[ℂ] N))) := by simp [mul_assoc]
      _ = (r ⊗ₜ[ℂ] 1) * (channelDensity F * ((r * M) ⊗ₜ[ℂ] N)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have h2 : ((r * M) ⊗ₜ[ℂ] N) * (r ⊗ₜ[ℂ] (1 : Matrix n n ℂ)) = (r * M * r) ⊗ₜ[ℂ] N := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h1, algTrace_mul_comm (r ⊗ₜ[ℂ] (1 : Matrix n n ℂ)), mul_assoc, h2,
    algTrace_channelDensity_mul, channelState_tmul]

/-- When $M, N \ge 0$, $F$ is a positive map, and $\omega$ is a positive linear functional
($\mathscr{D}[\omega] \ge 0$), the Leifer–Spekkens evaluation
$(F \star_{\mathrm{LS}} \omega)(M \otimes N)$ has nonnegative real part and zero imaginary part. -/
theorem leiferSpekkensState_nonneg_of_posSemidef {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hF : IsPositiveMap F)
    {ω : Matrix m m ℂ →ₗ[ℂ] ℂ} (hω : IsPositiveMap ω)
    {M : Matrix m m ℂ} {N : Matrix n n ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    0 ≤ (leiferSpekkensState F ω (M ⊗ₜ[ℂ] N)).re ∧
      (leiferSpekkensState F ω (M ⊗ₜ[ℂ] N)).im = 0 := by
  rw [leiferSpekkensState_tmul F ω M N]
  have hρ_psd : (functionalDensity ω).PosSemidef :=
    (isPositive_matrix_iff _).mp ((isPositiveMap_iff_isPositive_functionalDensity ω).mp hω)
  let hH := hρ_psd.isHermitian
  let U : Matrix.unitaryGroup m ℂ := hH.eigenvectorUnitary
  let S : Matrix m m ℂ :=
    (U : Matrix m m ℂ) * Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) *
      (U : Matrix m m ℂ)ᴴ
  have hS_psd : S.PosSemidef :=
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Complex.zero_le_real.mpr (Real.sqrt_nonneg _)).mul_mul_conjTranspose_same (U : Matrix m m ℂ)
  have hS_sq : S * S = functionalDensity ω := by
    have hUU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
      change star (U : Matrix m m ℂ) * (U : Matrix m m ℂ) = 1
      exact Matrix.mem_unitaryGroup_iff'.mp U.prop
    have hspec : functionalDensity ω = (U : Matrix m m ℂ) *
        Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (U : Matrix m m ℂ)ᴴ := by
      have h := hH.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
        at h
      exact h
    calc S * S
        = (U : Matrix m m ℂ) * Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) *
            (U : Matrix m m ℂ)ᴴ := by
          simp only [S, Matrix.mul_assoc]
      _ = (U : Matrix m m ℂ) *
            (Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) *
              Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ))) *
            (U : Matrix m m ℂ)ᴴ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix m m ℂ) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            (U : Matrix m m ℂ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          congr 1
          funext i
          norm_cast
          exact Real.mul_self_sqrt (hρ_psd.eigenvalues_nonneg i)
      _ = functionalDensity ω := hspec.symm
  have hr_eq : CFC.sqrt (functionalDensity ω) = S :=
    CFC.sqrt_unique (a := functionalDensity ω) (b := S) hS_sq
      (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
  set r : Matrix m m ℂ := CFC.sqrt (functionalDensity ω)
  have hr_herm : Matrix.IsHermitian r := by
    rw [hr_eq]
    exact hS_psd.isHermitian
  obtain ⟨A, hA⟩ := (isPositive_matrix_iff M).mpr hM
  have hsnd : IsPositive (r * M * r) := by
    refine ⟨A * r, ?_⟩
    change r * M * r = (A * r)ᴴ * (A * r)
    have hM' : M = Aᴴ * A := hA
    rw [Matrix.conjTranspose_mul, hr_herm.eq, hM']
    simp [Matrix.mul_assoc]
  have hFN : IsPositive (F N) := hF N ((isPositive_matrix_iff N).mpr hN)
  exact (isPositive_iff_forall_algTrace_nonneg (F N)).mp hFN (r * M * r) hsnd

/-- Diagonal formula for the matrix square root of `qubitDiagDensity p` for $p \in [0, 1]$:
$\sqrt{\mathrm{diag}(p, 1 - p)} = \mathrm{diag}(\sqrt{p}, \sqrt{1 - p})$. -/
theorem sqrt_qubitDiagDensity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    CFC.sqrt (qubitDiagDensity p) =
      !![(Real.sqrt p : ℂ), 0; 0, (Real.sqrt (1 - p) : ℂ)] := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.sqrt p : ℂ), 0; 0, (Real.sqrt (1 - p) : ℂ)]
  have hS_psd : S.PosSemidef := by
    have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) (Real.sqrt p) 0 (Real.sqrt (1 - p))
    have hprod : (0 : ℝ) ^ 2 ≤ Real.sqrt p * Real.sqrt (1 - p) := by
      have : 0 ≤ Real.sqrt p * Real.sqrt (1 - p) :=
        mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg (1 - p))
      linarith
    simpa [S] using h.mpr ⟨Real.sqrt_nonneg p, Real.sqrt_nonneg (1 - p), hprod⟩
  refine CFC.sqrt_unique (a := qubitDiagDensity p) (b := S) ?_
    (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
  ext i j
  have hp_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hp0
  have hp1_sq : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  fin_cases i <;> fin_cases j <;>
    simp [S, qubitDiagDensity, Matrix.mul_apply, Fin.sum_univ_two, hp_sq, hp1_sq]

/-- The Leifer–Spekkens qubit probability curve
$P_{\mathrm{LS}}(M, N; p) :=
\mathrm{Re}\bigl((\mathrm{id}_{\mathbb{M}_2(\mathbb{C})} \star_{\mathrm{LS}} \omega_p)
(M \otimes N)\bigr)$ along $\rho_p = \mathrm{diag}(p, 1 - p)$. -/
def probLS (M N : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ) : ℝ :=
  (leiferSpekkensState LinearMap.id (qubitDiagState p) (M ⊗ₜ[ℂ] N)).re

/-- The Fullwood–Parzygnat qubit quasi-probability curve
$P_{\mathrm{FP}}(M, N; p) := \mathrm{Re}\bigl((\mathrm{id}_{\mathbb{M}_2(\mathbb{C})} \star
\omega_p)(M \otimes N)\bigr)$ along $\rho_p = \mathrm{diag}(p, 1 - p)$. -/
def probFP (M N : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ) : ℝ :=
  (statesOverTimeStar LinearMap.id (qubitDiagState p) (M ⊗ₜ[ℂ] N)).re

/-- Explicit closed form for `probLS M N p` on $p \in [0, 1]$:
$P_{\mathrm{LS}}(M, N; p) = p\,\mathrm{Re}(M_{00} N_{00}) + (1 - p)\,\mathrm{Re}(M_{11} N_{11}) +
\sqrt{p(1 - p)}\,\mathrm{Re}(M_{01} N_{10} + M_{10} N_{01})$. -/
theorem probLS_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    probLS M N p =
      p * (M 0 0 * N 0 0).re + (1 - p) * (M 1 1 * N 1 1).re +
        Real.sqrt (p * (1 - p)) * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re := by
  rw [probLS, leiferSpekkensState_tmul LinearMap.id (qubitDiagState p) M N,
    functionalDensity_qubitDiagState, sqrt_qubitDiagDensity hp0 hp1, algTrace_matrix_apply,
    LinearMap.id_apply, Matrix.trace]
  have hp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
  have hp1_sq : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p :=
    Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hprod : Real.sqrt p * Real.sqrt (1 - p) = Real.sqrt (p * (1 - p)) :=
    (Real.sqrt_mul hp0 (1 - p)).symm
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
    add_zero, zero_add]
  have h1 : (Real.sqrt p : ℂ) * M 0 0 * (Real.sqrt p : ℂ) * N 0 0 +
      (Real.sqrt p : ℂ) * M 0 1 * (Real.sqrt (1 - p) : ℂ) * N 1 0 +
      ((Real.sqrt (1 - p) : ℂ) * M 1 0 * (Real.sqrt p : ℂ) * N 0 1 +
       (Real.sqrt (1 - p) : ℂ) * M 1 1 * (Real.sqrt (1 - p) : ℂ) * N 1 1) =
      ((Real.sqrt p * Real.sqrt p : ℝ) : ℂ) * (M 0 0 * N 0 0) +
      ((Real.sqrt (1 - p) * Real.sqrt (1 - p) : ℝ) : ℂ) * (M 1 1 * N 1 1) +
      ((Real.sqrt p * Real.sqrt (1 - p) : ℝ) : ℂ) * (M 0 1 * N 1 0 + M 1 0 * N 0 1) := by
    push_cast; ring
  rw [h1, hp_sq, hp1_sq, hprod]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- Explicit affine formula for `probFP M N p` for all $p \in \mathbb{R}$:
$P_{\mathrm{FP}}(M, N; p) = p\,\mathrm{Re}(M_{00} N_{00}) + (1 - p)\,\mathrm{Re}(M_{11} N_{11}) +
\frac{1}{2}\,\mathrm{Re}(M_{01} N_{10} + M_{10} N_{01})$. -/
theorem probFP_eq (p : ℝ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    probFP M N p =
      p * (M 0 0 * N 0 0).re + (1 - p) * (M 1 1 * N 1 1).re +
        (1 / 2 : ℝ) * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re := by
  have heval : statesOverTimeStar LinearMap.id (qubitDiagState p) (M ⊗ₜ[ℂ] N) =
      (p : ℂ) * (M 0 0 * N 0 0) + ((1 - p : ℝ) : ℂ) * (M 1 1 * N 1 1) +
      ((1 / 2 : ℝ) : ℂ) * (M 0 1 * N 1 0 + M 1 0 * N 0 1) := by
    rw [statesOverTimeStar_tmul, LinearMap.id_apply, qubitDiagState_apply, qubitDiagState_apply]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    ring
  rw [probFP, heval]
  simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- At the maximally mixed state $p = 1/2$ ($\omega_{1/2} = \frac{1}{2}\mathrm{tr}$), the
Fullwood–Parzygnat and Leifer–Spekkens qubit prescriptions agree:
$P_{\mathrm{LS}}(M, N; 1/2) = P_{\mathrm{FP}}(M, N; 1/2)$. -/
theorem probLS_at_half_eq_probFP (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    probLS M N (1 / 2) = probFP M N (1 / 2) := by
  rw [probLS_eq (by norm_num) (by norm_num), probFP_eq]
  have hsq : Real.sqrt (1 / 2 * (1 - 1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (1 / 2 * (1 - 1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]

/-- Derivative of the affine Fullwood–Parzygnat curve `probFP M N` at every $p \in \mathbb{R}$. -/
theorem hasDerivAt_probFP (M N : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ) :
    HasDerivAt (probFP M N) ((M 0 0 * N 0 0).re - (M 1 1 * N 1 1).re) p := by
  have hfun : probFP M N = fun q : ℝ ↦
      q * (M 0 0 * N 0 0).re + (1 - q) * (M 1 1 * N 1 1).re +
        (1 / 2 : ℝ) * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re := by
    ext q; exact probFP_eq q M N
  rw [hfun]
  have h1 : HasDerivAt (fun q : ℝ ↦ q * (M 0 0 * N 0 0).re) (1 * (M 0 0 * N 0 0).re) p :=
    (hasDerivAt_id p).mul_const _
  have h2 : HasDerivAt (fun q : ℝ ↦ (1 - q) * (M 1 1 * N 1 1).re)
      ((0 - 1) * (M 1 1 * N 1 1).re) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const _
  have h12 := (h1.add h2).add_const ((1 / 2 : ℝ) * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re)
  convert h12 using 1
  ring

/-- First-order tangency of the Fullwood–Parzygnat state over time to the Leifer–Spekkens state
over time at the maximally mixed qubit state $p = 1/2$: `probLS M N` and `probFP M N` take the
same value and share the same derivative
$(M_{00} N_{00})_{\mathrm{re}} - (M_{11} N_{11})_{\mathrm{re}}$ at $p = 1/2$. -/
theorem hasDerivAt_probLS_at_half (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (probLS M N) ((M 0 0 * N 0 0).re - (M 1 1 * N 1 1).re) (1 / 2) ∧
      HasDerivAt (probFP M N) ((M 0 0 * N 0 0).re - (M 1 1 * N 1 1).re) (1 / 2) ∧
      probLS M N (1 / 2) = probFP M N (1 / 2) := by
  refine ⟨?_, hasDerivAt_probFP M N (1 / 2), probLS_at_half_eq_probFP M N⟩
  let g : ℝ → ℝ := fun q ↦
    q * (M 0 0 * N 0 0).re + (1 - q) * (M 1 1 * N 1 1).re +
      Real.sqrt (q * (1 - q)) * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re
  have hev : probLS M N =ᶠ[nhds (1 / 2 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with q hq
    exact probLS_eq (le_of_lt hq.1) (le_of_lt hq.2) M N
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (0 - 1) (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 2 : ℝ))
  have hpoly : HasDerivAt (fun q : ℝ ↦ q * (1 - q)) 0 (1 / 2) := by
    have hp := (hasDerivAt_id (1 / 2 : ℝ)).mul hsub
    have hfn : ((id : ℝ → ℝ) * fun q ↦ 1 - q) = fun q : ℝ ↦ q * (1 - q) := rfl
    rw [hfn] at hp
    convert hp using 1
    simp
    norm_num
  have hsqrt : HasDerivAt (fun q : ℝ ↦ Real.sqrt (q * (1 - q))) 0 (1 / 2) := by
    have hs := hpoly.sqrt (by norm_num : (1 / 2 : ℝ) * (1 - 1 / 2) ≠ 0)
    convert hs using 1
    norm_num
  have hlin1 : HasDerivAt (fun q : ℝ ↦ q * (M 0 0 * N 0 0).re)
      (1 * (M 0 0 * N 0 0).re) (1 / 2) := (hasDerivAt_id _).mul_const _
  have hlin2 : HasDerivAt (fun q : ℝ ↦ (1 - q) * (M 1 1 * N 1 1).re)
      ((0 - 1) * (M 1 1 * N 1 1).re) (1 / 2) := hsub.mul_const _
  have hsq_term : HasDerivAt
      (fun q : ℝ ↦ Real.sqrt (q * (1 - q)) * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re)
      (0 * (M 0 1 * N 1 0 + M 1 0 * N 0 1).re) (1 / 2) :=
    hsqrt.mul_const _
  convert (hlin1.add hlin2).add hsq_term using 1
  ring

/-- Alice's effect $M = \begin{bmatrix}0.4 & -0.2 + 0.2i \\ -0.2 - 0.2i & 0.8\end{bmatrix}$ for the
positive tangent-line witness. -/
def fig2aEffectM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 / 5 : ℂ), -(1 / 5 : ℂ) + (1 / 5 : ℂ) * Complex.I;
     -(1 / 5 : ℂ) - (1 / 5 : ℂ) * Complex.I, (4 / 5 : ℂ)]

/-- Bob's effect $N = \begin{bmatrix}0.6 & -0.4 - 0.1i \\ -0.4 + 0.1i & 0.5\end{bmatrix}$ for the
positive tangent-line witness. -/
def fig2aEffectN : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), -(2 / 5 : ℂ) - (1 / 10 : ℂ) * Complex.I;
     -(2 / 5 : ℂ) + (1 / 10 : ℂ) * Complex.I, (1 / 2 : ℂ)]

/-- Both `fig2aEffectM` and `fig2aEffectN` are valid quantum effects
($0 \le E \le \mathds{1}_2$). -/
theorem fig2aEffects_isEffect :
    fig2aEffectM.PosSemidef ∧ (1 - fig2aEffectM).PosSemidef ∧
      fig2aEffectN.PosSemidef ∧ (1 - fig2aEffectN).PosSemidef := by
  have hM_herm : fig2aEffectM.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fig2aEffectM, Matrix.conjTranspose_apply]
    ring
  have hM1_herm : (1 - fig2aEffectM).IsHermitian :=
    Matrix.IsHermitian.sub Matrix.isHermitian_one hM_herm
  have hN_herm : fig2aEffectN.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fig2aEffectN, Matrix.conjTranspose_apply]
    ring
  have hN1_herm : (1 - fig2aEffectN).IsHermitian :=
    Matrix.IsHermitian.sub Matrix.isHermitian_one hN_herm
  refine ⟨hM_herm.posSemidef_iff_trace_nonneg_and_det_nonneg.mpr ?_,
    hM1_herm.posSemidef_iff_trace_nonneg_and_det_nonneg.mpr ?_,
    hN_herm.posSemidef_iff_trace_nonneg_and_det_nonneg.mpr ?_,
    hN1_herm.posSemidef_iff_trace_nonneg_and_det_nonneg.mpr ?_⟩ <;>
  · rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [fig2aEffectM, fig2aEffectN, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    constructor
    · rw [Complex.nonneg_iff]; simp; norm_num
    · rw [Complex.nonneg_iff]
      constructor <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im] <;> norm_num

/-- For `fig2aEffectM` and `fig2aEffectN`, the tangent line `probFP fig2aEffectM fig2aEffectN p`
equals $\frac{23}{50} - \frac{4}{25}p$ (running linearly from $0.46$ at $p = 0$ to $0.30$ at
$p = 1$, i.e. $2 \times$ the plotted y-axis values $0.23 \to 0.15$) and stays strictly positive for
all $p \le 1$ (in particular on $p \in [0, 1]$). -/
theorem fig2a_probFP_pos {p : ℝ} (hp1 : p ≤ 1) :
    probFP fig2aEffectM fig2aEffectN p = 23 / 50 - 4 / 25 * p ∧
      0 < probFP fig2aEffectM fig2aEffectN p := by
  have heq : probFP fig2aEffectM fig2aEffectN p = 23 / 50 - 4 / 25 * p := by
    rw [probFP_eq]
    simp [fig2aEffectM, fig2aEffectN, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  exact ⟨heq, by linarith⟩

/-- Alice's effect $M = \begin{bmatrix}0.6 & -0.4 \\ -0.4 & 0.3\end{bmatrix}$ for the
sign-changing tangent-line witness. -/
def fig2bEffectM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), (-2 / 5 : ℂ); (-2 / 5 : ℂ), (3 / 10 : ℂ)]

/-- Bob's effect $N = \begin{bmatrix}0.7 & 0.4 \\ 0.4 & 0.4\end{bmatrix}$ for the
sign-changing tangent-line witness. -/
def fig2bEffectN : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(7 / 10 : ℂ), (2 / 5 : ℂ); (2 / 5 : ℂ), (2 / 5 : ℂ)]

/-- Both `fig2bEffectM` and `fig2bEffectN` are valid quantum effects
($0 \le E \le \mathds{1}_2$). -/
theorem fig2bEffects_isEffect :
    fig2bEffectM.PosSemidef ∧ (1 - fig2bEffectM).PosSemidef ∧
      fig2bEffectN.PosSemidef ∧ (1 - fig2bEffectN).PosSemidef := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) (3 / 5) (-2 / 5) (3 / 10)
    simpa [fig2bEffectM] using h.mpr (by norm_num)
  · have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) (2 / 5) (2 / 5) (7 / 10)
    have hm : 1 - fig2bEffectM = !![(2 / 5 : ℂ), (2 / 5 : ℂ); (2 / 5 : ℂ), (7 / 10 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [fig2bEffectM] <;> norm_num
    rw [hm]; simpa using h.mpr (by norm_num)
  · have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) (7 / 10) (2 / 5) (2 / 5)
    simpa [fig2bEffectN] using h.mpr (by norm_num)
  · have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℂ) (3 / 10) (-2 / 5) (3 / 5)
    have hn : 1 - fig2bEffectN = !![(3 / 10 : ℂ), (-2 / 5 : ℂ); (-2 / 5 : ℂ), (3 / 5 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [fig2bEffectN] <;> norm_num
    rw [hn]; simpa using h.mpr (by norm_num)

/-- For `fig2bEffectM` and `fig2bEffectN`, the tangent line `probFP fig2bEffectM fig2bEffectN p`
equals $\frac{3}{10}p - \frac{1}{25}$ (running from $-0.04$ at $p = 0$ to $0.26$ at $p = 1$, i.e.
$2 \times$ the plotted y-axis values $-0.02 \to 0.13$), which drops strictly below zero on
$[0, 2/15)$ (in particular, $-1/25 < 0$ at $p = 0$). -/
theorem fig2b_probFP_zero_neg :
    (∀ p : ℝ, probFP fig2bEffectM fig2bEffectN p = 3 / 10 * p - 1 / 25) ∧
      probFP fig2bEffectM fig2bEffectN 0 < 0 := by
  have heq : ∀ p : ℝ, probFP fig2bEffectM fig2bEffectN p = 3 / 10 * p - 1 / 25 := fun p ↦ by
    rw [probFP_eq]
    simp [fig2bEffectM, fig2bEffectN]
    ring
  exact ⟨heq, by rw [heq 0]; norm_num⟩

/-- By contrast, for all $p \in [0, 1]$, the Leifer–Spekkens probability
`probLS fig2bEffectM fig2bEffectN p` stays nonnegative on `fig2bEffectM` and `fig2bEffectN`. -/
theorem fig2b_probLS_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ probLS fig2bEffectM fig2bEffectN p :=
  (leiferSpekkensState_nonneg_of_posSemidef (fun _ h ↦ h)
    (isPositiveMap_qubitDiagState hp0 hp1)
    fig2bEffects_isEffect.1 fig2bEffects_isEffect.2.2.1).1

end Remark217

end Papers.arxiv_2202_03607
