module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Cai, "Vectorized Adjoint Sensitivity
   Method for Graph Convolutional Neural Ordinary Differential Equations", arXiv:2209.06886
   (v1), https://arxiv.org/abs/2209.06886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06886.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Papers.arxiv_2209_06886.CalculusAndJacobians
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Vectorized Adjoint Equations for Matrix Multiplication and GCDE

Formalizes the vectorized adjoint sensitivity derivations from Jack Cai, *Vectorized Adjoint
Sensitivity Method for Graph Convolutional Neural Ordinary Differential Equations*
(`arXiv:2209.06886v1`), Sections 2.4–2.6, together with the continuous-time ODE and parameter
gradient forms from Equations (4)–(6), (22)–(28), and (30)–(33).

## Main declarations

- `bilinearPullbackRowMatrix_eq`: intermediate row-rolled identity
  $-\mathrm{roll}_{\mathrm{row}}(\frac{\partial L}{\partial \mathbf{c}}^T J_{\widehat{h} \circ
  \widehat{g}}) = -Y (\frac{\partial L}{\partial C})^T X$ (Equations (24)–(27)).
- `vectorized_fHat_pullback`, `vectorized_fHatRow_pullback`: general vectorized adjoint formula
  $-X^T \frac{\partial L}{\partial C} Y^T$ for $f(A) = X A Y$ (Equation (28)).
- `vectorized_gHat_pullback`, `vectorized_gHatRow_pullback`: general vectorized adjoint formula
  $-X^T \frac{\partial L}{\partial B}$ for $g(A) = X A$ (Equation (31)).
- `jacobian_gcdeStateHat_of_ne_zero`, `jacobian_gcdeParamHat_of_ne_zero`: exact unrolled GCDE
  Jacobians away from zero pre-activations of $A H W$ (Equations (22)–(23), (29)).
- `vectorized_gcdeState_adjoint`, `vectorized_gcdeState_adjoint_symm`,
  `gcde_adjoint_ode_vectorized`: vectorized hidden-state adjoint equations for GCDE (repaired
  Equation (30), replacing $\mathrm{step}(H)$ with $\mathrm{step}(A H W)$).
- `vectorized_gcdeParam_adjoint`, `vectorized_gcdeParamRow_adjoint`,
  `gcde_adjoint_paramGrad_vectorized`: vectorized filter-parameter adjoint equations for GCDE
  (repaired Equation (33), using hidden-state adjoint $\frac{\partial L}{\partial H}$ and
  $\mathrm{step}(A H W)$).

## Source correspondence

- `main.tex` (`arXiv:2209.06886v1`), Sections 2.4–2.6
  (Equations (22)–(33)) and Equations (4)–(6).
-/

public section

namespace Papers.arxiv_2209_06886

open scoped Matrix

/-! ### Helper Lemmas on Matrix Unrolling, Diagonal Scaling, and Hadamard Products -/

private lemma diagonal_mul_mulVec_eq_hadamard {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (u : Fin (m * n) → ℝ) :
    (Matrix.diagonal (unrollRow M))ᵀ *ᵥ u = unrollRow (rollRow u ⊙ M) := by
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, unrollRow_finProdFinEquiv,
    unrollRow_finProdFinEquiv, Matrix.hadamard_apply, rollRow_apply, mul_comm]

private lemma rollRow_hasDerivAt_entry {m n : ℕ} {a : ℝ → Fin (m * n) → ℝ}
    {a' : Fin (m * n) → ℝ} {t : ℝ} (ha : HasDerivAt a a' t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s ↦ rollRow (a s) i j) (rollRow a' i j) t := by
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m * n) ↦ ℝ)
    (finProdFinEquiv (i, j))).hasFDerivAt.comp_hasDerivAt t ha
  convert hcomp using 1
  · ext s; simp [rollRow_apply]
  · simp [rollRow_apply]

private lemma rollRow_neg_eq {m n : ℕ} (v : Fin (m * n) → ℝ) :
    rollRow (-v) = -rollRow v := by
  ext i j
  simp

private lemma rollRow_unrollRow_hadamard {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    rollRow (unrollRow M) ⊙ N = M ⊙ N := by
  rw [rollRow_unrollRow]

/-! ### Section 2.5: General Vectorized Adjoint for $f(A) = X A Y$ (Equations (24)–(28)) -/

/-- Row-rolled intermediate matrix $-(Y \cdot (\frac{\partial L}{\partial C})^T \cdot X)$
appearing in Equations (24)–(27) for $f(A) = X A Y$ with row-major $C$ and column-major $A$. -/
theorem bilinearPullbackRowMatrix_eq {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) (dLdC : Matrix (Fin m) (Fin q) ℝ) :
    rollRow (m := p) (n := n) (-((jacobian (fHat X Y) a)ᵀ *ᵥ unrollRow dLdC)) =
      -(Y * dLdCᵀ * X) := by
  rw [jacobian_fHat]
  ext k j
  rw [Matrix.neg_apply, rollRow_apply, Pi.neg_apply, Matrix.mulVec_transpose]
  rw [Matrix.vecMul_eq_sum]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := q))]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, unrollRow_finProdFinEquiv,
    jacBilinearMat_finProdFinEquiv]
  congr 1
  rw [Matrix.mul_apply]
  calc
    ∑ i : Fin m, ∑ l : Fin q, dLdC i l • (Y k l * X i j)
      = ∑ i : Fin m, (∑ l : Fin q, Y k l * dLdC i l) * X i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [smul_eq_mul]
          ring
    _ = ∑ i : Fin m, (Y * dLdCᵀ) k i * X i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_apply]
          simp [Matrix.transpose_apply]

/-- Intermediate matrix $E = Y \cdot (\frac{\partial L}{\partial C})^T$ from Equations (25)–(26)
satisfying `rollRow (-Jᵀ d) = -E * X`. -/
theorem bilinearPullback_intermediate_E {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) (dLdC : Matrix (Fin m) (Fin q) ℝ) :
    let E : Matrix (Fin p) (Fin m) ℝ := Y * dLdCᵀ
    rollRow (m := p) (n := n) (-((jacobian (fHat X Y) a)ᵀ *ᵥ unrollRow dLdC)) = -(E * X) :=
  bilinearPullbackRowMatrix_eq X Y a dLdC

/-- General vectorized adjoint equation for $f(A) = X A Y$ (Equation (28)):
$$\mathrm{vectorized}\!\left(-\frac{\partial L}{\partial \mathbf{c}}^T
J_{\widehat{h} \circ \widehat{g}}\right) = -X^T \frac{\partial L}{\partial C} Y^T.$$ -/
theorem vectorized_fHat_pullback {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (p * n) → ℝ) (dLdC : Matrix (Fin m) (Fin q) ℝ) :
    vectorizedColPullback (-((jacobian (fHat X Y) a)ᵀ *ᵥ unrollRow dLdC)) =
      -(Xᵀ * dLdC * Yᵀ) := by
  rw [vectorizedColPullback_eq_transpose_rollRow, bilinearPullbackRowMatrix_eq]
  simp [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Consistent row-major version of the general vectorized adjoint equation for $f(A) = X A Y$:
using row-major unrolling on both input $A$ and output $C$ yields the same formula
$-X^T \frac{\partial L}{\partial C} Y^T$. -/
theorem vectorized_fHatRow_pullback {m n p q : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin p) (Fin q) ℝ)
    (a : Fin (n * p) → ℝ) (dLdC : Matrix (Fin m) (Fin q) ℝ) :
    rollRow (m := n) (n := p)
        (-((jacobian (fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u * Y)) a)ᵀ *ᵥ
          unrollRow dLdC)) =
      -(Xᵀ * dLdC * Yᵀ) := by
  let L : (Fin (n * p) → ℝ) →ₗ[ℝ] (Fin (m * q) → ℝ) :=
    { toFun := fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u * Y)
      map_add' := fun u v ↦ by
        ext r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, l⟩, rfl⟩
        have hadd : rollRow (m := n) (n := p) (u + v) =
            rollRow (m := n) (n := p) u + rollRow (m := n) (n := p) v := by
          ext j k; simp
        simp [hadd, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c u ↦ by
        ext r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, l⟩, rfl⟩
        have hsmul : rollRow (m := n) (n := p) (c • u) =
            c • rollRow (m := n) (n := p) u := by
          ext j k; simp
        simp [hsmul, Matrix.mul_smul, Matrix.smul_mul] }
  have hderiv : HasFDerivAt (fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u * Y))
      L.toContinuousLinearMap a :=
    L.toContinuousLinearMap.hasFDerivAt
  ext j k
  rw [Matrix.neg_apply, rollRow_apply, Pi.neg_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := q))]
  rw [Fintype.sum_prod_type]
  have hjac : ∀ (i : Fin m) (l : Fin q),
      jacobian (fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u * Y)) a
        (finProdFinEquiv (i, l)) (finProdFinEquiv (j, k)) = X i j * Y k l := by
    intro i l
    rw [jacobian_apply, hderiv.fderiv]
    change L (Pi.single (finProdFinEquiv (j, k)) 1) (finProdFinEquiv (i, l)) = X i j * Y k l
    change unrollRow (X * rollRow (m := n) (n := p) (Pi.single (finProdFinEquiv (j, k)) 1) * Y)
      (finProdFinEquiv (i, l)) = X i j * Y k l
    rw [unrollRow_finProdFinEquiv, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    have hsingle : ∀ r : Fin n, ∀ s : Fin p,
        rollRow (m := n) (n := p) (Pi.single (finProdFinEquiv (j, k)) 1) r s =
          if r = j ∧ s = k then 1 else 0 := by
      intro r s
      rw [rollRow_apply, Pi.single_apply]
      simp [finProdFinEquiv.apply_eq_iff_eq]
    calc
      ∑ s : Fin p, (∑ r : Fin n, X i r *
          rollRow (m := n) (n := p) (Pi.single (finProdFinEquiv (j, k)) 1) r s) * Y s l
        = ∑ s : Fin p, (∑ r : Fin n,
            if r = j ∧ s = k then X i r else 0) * Y s l := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hsingle r s]
              split_ifs <;> simp
      _ = ∑ s : Fin p, (if s = k then X i j else 0) * Y s l := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hsk : s = k
              · subst hsk; simp [Finset.sum_ite_eq']
              · simp [hsk]
      _ = X i j * Y k l := by
              simp [Finset.sum_ite_eq']
  simp only [Finset.sum_apply, Pi.smul_apply, unrollRow_finProdFinEquiv, hjac]
  congr 1
  calc
    ∑ i : Fin m, ∑ l : Fin q, dLdC i l • (X i j * Y k l)
      = ∑ i : Fin m, (∑ l : Fin q, X i j * dLdC i l * Y k l) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [smul_eq_mul]
          ring
    _ = ∑ l : Fin q, (∑ i : Fin m, Xᵀ j i * dLdC i l) * Yᵀ l k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.transpose_apply, mul_comm]
    _ = (Xᵀ * dLdC * Yᵀ) j k := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply]

/-! ### Section 2.6: General Vectorized Adjoint for $g(A) = X A$ (Equation (31)) -/

/-- General vectorized adjoint equation for $g(A) = X A$ (Equation (31)):
$$\mathrm{vectorized}\!\left(-\frac{\partial L}{\partial \mathbf{b}}^T J_{\widehat{g}}\right) =
-X^T \frac{\partial L}{\partial B}.$$ -/
theorem vectorized_gHat_pullback {m n p : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (a : Fin (p * n) → ℝ) (dLdB : Matrix (Fin m) (Fin p) ℝ) :
    vectorizedColPullback (-((jacobian (gHat X p) a)ᵀ *ᵥ unrollRow dLdB)) = -(Xᵀ * dLdB) := by
  rw [jacobian_gHat]
  ext j k
  rw [Matrix.neg_apply, vectorizedColPullback_def, rollCol_apply, Pi.neg_apply,
    Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m) (n := p))]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, unrollRow_finProdFinEquiv,
    jacLeftMulMat_finProdFinEquiv]
  congr 1
  rw [Matrix.mul_apply]
  calc
    ∑ i : Fin m, ∑ k' : Fin p, dLdB i k' • (if k' = k then X i j else 0)
      = ∑ i : Fin m, dLdB i k * X i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [smul_eq_mul]
    _ = ∑ i : Fin m, Xᵀ j i * dLdB i k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.transpose_apply, mul_comm]

/-- Consistent row-major version of the general vectorized adjoint equation for $g(A) = X A$:
$$\mathrm{roll}_{\mathrm{row}}\!\left(-\frac{\partial L}{\partial \mathbf{b}}^T
J_{\widehat{g}_{\mathrm{row}}}\right) = -X^T \frac{\partial L}{\partial B}.$$ -/
theorem vectorized_gHatRow_pullback {m n p : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (a : Fin (n * p) → ℝ) (dLdB : Matrix (Fin m) (Fin p) ℝ) :
    rollRow (m := n) (n := p)
        (-((jacobian (fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u)) a)ᵀ *ᵥ
          unrollRow dLdB)) =
      -(Xᵀ * dLdB) := by
  have hone : (fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u)) =
      (fun u ↦ unrollRow (X * rollRow (m := n) (n := p) u *
        (1 : Matrix (Fin p) (Fin p) ℝ))) := by
    ext u r
    simp
  rw [hone, vectorized_fHatRow_pullback]
  simp

/-! ### Sections 2.4–2.6: Vectorized Adjoint for GCDE (Eqs. (22), (23), (30), (33)) -/

lemma gcdeStateHat_eq_relu_fHat {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ) (h : Fin (C * N) → ℝ) :
    gcdeStateHat A W h = fun i ↦ relu (fHat A W h i) := by
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  simp [gcdeStateHat_def, gcdeDynamics_def, fHat_def]

lemma gcdeStateRowHat_eq_relu_fHatRow {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ) (h : Fin (N * C) → ℝ) :
    gcdeStateRowHat A W h = fun i ↦ relu (unrollRow (A * rollRow h * W) i) := by
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  simp [gcdeStateRowHat_def, gcdeDynamics_def]

lemma gcdeParamHat_eq_relu_gHat {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ) (w : Fin (C * C) → ℝ) :
    gcdeParamHat A H w = fun i ↦ relu (gHat (A * H) C w i) := by
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  simp [gcdeParamHat_def, gcdeDynamics_def, gHat_def, Matrix.mul_assoc]

lemma gcdeParamRowHat_eq_relu_gHatRow {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ) (w : Fin (C * C) → ℝ) :
    gcdeParamRowHat A H w = fun i ↦ relu (unrollRow ((A * H) * rollRow w) i) := by
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  simp [gcdeParamRowHat_def, gcdeDynamics_def, Matrix.mul_assoc]

private lemma unrollRow_ne_zero_of_forall {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, M i j ≠ 0) : ∀ r : Fin (m * n), unrollRow M r ≠ 0 := by
  intro r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  rw [unrollRow_finProdFinEquiv]
  exact hM i j

private lemma step_unrollRow_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (fun i ↦ step (unrollRow M i)) = unrollRow (stepMatrix M) := by
  ext r
  rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
  simp

/-- Jacobian of the column-unrolled GCDE state dynamics with respect to $\mathbf{h}$ at any point
where all entries of the pre-activation $A H W$ are nonzero (Equations (22), (29)). -/
theorem jacobian_gcdeStateHat_of_ne_zero {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (H : Matrix (Fin N) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    jacobian (gcdeStateHat A W) (unrollCol H) =
      Matrix.diagonal (unrollRow (stepMatrix (A * H * W))) * jacBilinearMat A W := by
  have hcomp : gcdeStateHat A W =
      (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i)) ∘ fHat A W := by
    ext h i
    exact gcdeStateHat_eq_relu_fHat A W h ▸ rfl
  have hf : fHat A W (unrollCol H) = unrollRow (A * H * W) := by
    simp [fHat_def]
  have hdiff_relu : DifferentiableAt ℝ (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i))
      (fHat A W (unrollCol H)) := by
    rw [hf]
    exact (hasFDerivAt_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW)).differentiableAt
  rw [hcomp, jacobian_comp hdiff_relu (differentiableAt_fHat A W (unrollCol H)), hf]
  rw [jacobian_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW), jacobian_fHat]
  rw [step_unrollRow_eq]

/-- Jacobian of the column-unrolled GCDE dynamics with respect to filter parameters $\mathbf{w}$ at
any point where all entries of $A H W$ are nonzero (Equations (23), (29)). -/
theorem jacobian_gcdeParamHat_of_ne_zero {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    jacobian (gcdeParamHat A H) (unrollCol W) =
      Matrix.diagonal (unrollRow (stepMatrix (A * H * W))) * jacLeftMulMat (A * H) C := by
  have hcomp : gcdeParamHat A H =
      (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i)) ∘ gHat (A * H) C := by
    ext w i
    exact gcdeParamHat_eq_relu_gHat A H w ▸ rfl
  have hg : gHat (A * H) C (unrollCol W) = unrollRow (A * H * W) := by
    simp [gHat_def, Matrix.mul_assoc]
  have hdiff_relu : DifferentiableAt ℝ (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i))
      (gHat (A * H) C (unrollCol W)) := by
    rw [hg]
    exact (hasFDerivAt_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW)).differentiableAt
  rw [hcomp, jacobian_comp hdiff_relu (differentiableAt_gHat (A * H) C (unrollCol W)), hg]
  rw [jacobian_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW), jacobian_gHat]
  rw [step_unrollRow_eq]

/-- Repaired vectorized Equation (22) / Equation (30) (general adjacency matrix $A$):
$$\mathrm{vectorized}\!\left(-\frac{\partial L}{\partial \mathbf{h}(t)}^T
\frac{\partial \widehat{f}(\mathbf{h}(t), A, W)}{\partial \mathbf{h}(t)}\right) =
-A^T \cdot \left(\frac{\partial L}{\partial H(t)} \odot \mathrm{step}(A H(t) W)\right) \cdot W^T.$$
Note that the derivative of $\mathrm{ReLU}$ evaluates `stepMatrix` at $A H W$, repairing the
paper's $\mathrm{step}(H)$ typo (see `README.md#formalization-notes`). -/
theorem vectorized_gcdeState_adjoint {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (H dLdH : Matrix (Fin N) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    vectorizedColPullback (-((jacobian (gcdeStateHat A W) (unrollCol H))ᵀ *ᵥ unrollRow dLdH)) =
      -(Aᵀ * (dLdH ⊙ stepMatrix (A * H * W)) * Wᵀ) := by
  rw [jacobian_gcdeStateHat_of_ne_zero A W H hAHW, Matrix.transpose_mul]
  rw [← Matrix.mulVec_mulVec, diagonal_mul_mulVec_eq_hadamard, rollRow_unrollRow]
  rw [← jacobian_fHat A W (unrollCol H)]
  exact vectorized_fHat_pullback A W (unrollCol H) (dLdH ⊙ stepMatrix (A * H * W))

/-- Repaired vectorized Equation (22) / Equation (30) for symmetric graph adjacency matrix
$A^T = A$:
$$\mathrm{vectorized}\!\left(-\frac{\partial L}{\partial \mathbf{h}(t)}^T
\frac{\partial \widehat{f}(\mathbf{h}(t), A, W)}{\partial \mathbf{h}(t)}\right) =
-A \cdot \left(\frac{\partial L}{\partial H(t)} \odot \mathrm{step}(A H(t) W)\right) \cdot W^T.$$ -/
theorem vectorized_gcdeState_adjoint_symm {N C : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = A) (W : Matrix (Fin C) (Fin C) ℝ)
    (H dLdH : Matrix (Fin N) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    vectorizedColPullback (-((jacobian (gcdeStateHat A W) (unrollCol H))ᵀ *ᵥ unrollRow dLdH)) =
      -(A * (dLdH ⊙ stepMatrix (A * H * W)) * Wᵀ) := by
  rw [vectorized_gcdeState_adjoint A W H dLdH hAHW, hA]

/-- Consistent row-major vectorized hidden-state adjoint for GCDE (repaired Equation (30)):
rolling the right-hand side of Equation (4) into an $N \times C$ matrix equals
$-A^T \cdot (\frac{\partial L}{\partial H} \odot \mathrm{step}(A H W)) \cdot W^T$. -/
theorem vectorized_gcdeStateRow_adjoint {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (H dLdH : Matrix (Fin N) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    rollRow (m := N) (n := C)
        (-((jacobian (gcdeStateRowHat A W) (unrollRow H))ᵀ *ᵥ unrollRow dLdH)) =
      -(Aᵀ * (dLdH ⊙ stepMatrix (A * H * W)) * Wᵀ) := by
  let fLin : (Fin (N * C) → ℝ) → Fin (N * C) → ℝ :=
    fun u ↦ unrollRow (A * rollRow (m := N) (n := C) u * W)
  let L : (Fin (N * C) → ℝ) →ₗ[ℝ] (Fin (N * C) → ℝ) :=
    { toFun := fLin
      map_add' := fun u v ↦ by
        ext r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
        have hadd : rollRow (m := N) (n := C) (u + v) =
            rollRow (m := N) (n := C) u + rollRow (m := N) (n := C) v := by
          ext k l; simp
        simp [fLin, hadd, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c u ↦ by
        ext r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
        have hsmul : rollRow (m := N) (n := C) (c • u) =
            c • rollRow (m := N) (n := C) u := by
          ext k l; simp
        simp [fLin, hsmul, Matrix.mul_smul, Matrix.smul_mul] }
  have hf : fLin (unrollRow H) = unrollRow (A * H * W) := by
    simp [fLin]
  have hcomp : gcdeStateRowHat A W =
      (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i)) ∘ fLin := by
    ext h i
    exact gcdeStateRowHat_eq_relu_fHatRow A W h ▸ rfl
  have hdiff_relu : DifferentiableAt ℝ (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i))
      (fLin (unrollRow H)) := by
    rw [hf]
    exact (hasFDerivAt_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW)).differentiableAt
  have hdiff_fLin : DifferentiableAt ℝ fLin (unrollRow H) :=
    L.toContinuousLinearMap.differentiableAt
  rw [hcomp, jacobian_comp hdiff_relu hdiff_fLin, hf]
  rw [jacobian_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW)]
  rw [step_unrollRow_eq, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    diagonal_mul_mulVec_eq_hadamard, rollRow_unrollRow]
  exact vectorized_fHatRow_pullback A W (unrollRow H) (dLdH ⊙ stepMatrix (A * H * W))

/-- Continuous-time GCDE adjoint ODE in matrix form (Equations (4), (6), (22), and (30)):
if `a` solves the unrolled adjoint ODE `IsAdjointTrajectory` for `gcdeStateRowHat A W` along a
hidden-state trajectory `H`, then at every $t \in [t_0, t_1]$ where $(A H(t) W)_{ij} \neq 0$,
the rolled adjoint matrix $A_{\mathrm{mat}}(t) = \mathrm{roll}_{\mathrm{row}}(a(t))$ satisfies
$$\frac{d}{dt} A_{\mathrm{mat}}(t) =
-A^T \cdot \left(A_{\mathrm{mat}}(t) \odot \mathrm{step}(A H(t) W)\right) \cdot W^T$$
entrywise. -/
theorem gcde_adjoint_ode_vectorized {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (H : ℝ → Matrix (Fin N) (Fin C) ℝ) (t₀ t₁ : ℝ)
    (a : ℝ → (Fin (N * C) → ℝ))
    (ha : IsAdjointTrajectory (fun h _ (_ : Fin (C * C) → ℝ) ↦ gcdeStateRowHat A W h)
      (fun t ↦ unrollRow (H t)) 0 t₀ t₁ a)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) (hAHW : ∀ i j, (A * H t * W) i j ≠ 0)
    (i : Fin N) (j : Fin C) :
    HasDerivAt (fun s ↦ rollRow (a s) i j)
      ((-(Aᵀ * (rollRow (a t) ⊙ stepMatrix (A * H t * W)) * Wᵀ)) i j) t := by
  have hderiv := rollRow_hasDerivAt_entry (ha t ht) i j
  have hrhs := vectorized_gcdeStateRow_adjoint A W (H t) (rollRow (a t)) hAHW
  rw [unrollRow_rollRow] at hrhs
  have hcoord : rollRow (-((jacobian (gcdeStateRowHat A W) (unrollRow (H t)))ᵀ *ᵥ a t)) i j =
      (-(Aᵀ * (rollRow (a t) ⊙ stepMatrix (A * H t * W)) * Wᵀ)) i j :=
    congrFun (congrFun hrhs i) j
  rwa [hcoord] at hderiv

/-- Continuous-time GCDE adjoint ODE in matrix form for symmetric adjacency matrix $A^T = A$
(repaired Equation (30)). -/
theorem gcde_adjoint_ode_vectorized_symm {N C : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = A) (W : Matrix (Fin C) (Fin C) ℝ)
    (H : ℝ → Matrix (Fin N) (Fin C) ℝ) (t₀ t₁ : ℝ)
    (a : ℝ → (Fin (N * C) → ℝ))
    (ha : IsAdjointTrajectory (fun h _ (_ : Fin (C * C) → ℝ) ↦ gcdeStateRowHat A W h)
      (fun t ↦ unrollRow (H t)) 0 t₀ t₁ a)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) (hAHW : ∀ i j, (A * H t * W) i j ≠ 0)
    (i : Fin N) (j : Fin C) :
    HasDerivAt (fun s ↦ rollRow (a s) i j)
      ((-(A * (rollRow (a t) ⊙ stepMatrix (A * H t * W)) * Wᵀ)) i j) t := by
  have h := gcde_adjoint_ode_vectorized A W H t₀ t₁ a ha ht hAHW i j
  rwa [hA] at h

/-- Repaired vectorized Equation (23) / Equation (33):
$$\mathrm{vectorized}\!\left(-\frac{\partial L}{\partial \mathbf{h}(t)}^T
\frac{\partial \widehat{f}(\mathbf{h}(t), A, W)}{\partial \mathbf{w}}\right) =
-(A H(t))^T \cdot \left(\frac{\partial L}{\partial H(t)} \odot \mathrm{step}(A H(t) W)\right).$$
This repairs Equation (33) by evaluating `step` at $A H W$ and pulling back the hidden-state
adjoint $\frac{\partial L}{\partial H(t)}$ rather than $\frac{\partial L}{\partial W}$ (see
`README.md#formalization-notes`). -/
theorem vectorized_gcdeParam_adjoint {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H dLdH : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    vectorizedColPullback (-((jacobian (gcdeParamHat A H) (unrollCol W))ᵀ *ᵥ unrollRow dLdH)) =
      -((A * H)ᵀ * (dLdH ⊙ stepMatrix (A * H * W))) := by
  rw [jacobian_gcdeParamHat_of_ne_zero A H W hAHW, Matrix.transpose_mul]
  rw [← Matrix.mulVec_mulVec, diagonal_mul_mulVec_eq_hadamard, rollRow_unrollRow]
  rw [← jacobian_gHat (A * H) C (unrollCol W)]
  exact vectorized_gHat_pullback (A * H) (unrollCol W) (dLdH ⊙ stepMatrix (A * H * W))

/-- Consistent row-major vectorized parameter adjoint for GCDE (repaired Equation (33)). -/
theorem vectorized_gcdeParamRow_adjoint {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (H dLdH : Matrix (Fin N) (Fin C) ℝ)
    (W : Matrix (Fin C) (Fin C) ℝ) (hAHW : ∀ i j, (A * H * W) i j ≠ 0) :
    rollRow (m := C) (n := C)
        (-((jacobian (gcdeParamRowHat A H) (unrollRow W))ᵀ *ᵥ unrollRow dLdH)) =
      -((A * H)ᵀ * (dLdH ⊙ stepMatrix (A * H * W))) := by
  let gLin : (Fin (C * C) → ℝ) → Fin (N * C) → ℝ :=
    fun u ↦ unrollRow ((A * H) * rollRow (m := C) (n := C) u)
  let L : (Fin (C * C) → ℝ) →ₗ[ℝ] (Fin (N * C) → ℝ) :=
    { toFun := gLin
      map_add' := fun u v ↦ by
        ext r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
        have hadd : rollRow (m := C) (n := C) (u + v) =
            rollRow (m := C) (n := C) u + rollRow (m := C) (n := C) v := by
          ext k l; simp
        simp [gLin, hadd, Matrix.mul_add]
      map_smul' := fun c u ↦ by
        ext r
        rcases finProdFinEquiv.surjective r with ⟨⟨i, j⟩, rfl⟩
        have hsmul : rollRow (m := C) (n := C) (c • u) =
            c • rollRow (m := C) (n := C) u := by
          ext k l; simp
        simp [gLin, hsmul, Matrix.mul_smul] }
  have hg : gLin (unrollRow W) = unrollRow (A * H * W) := by
    simp [gLin, Matrix.mul_assoc]
  have hcomp : gcdeParamRowHat A H =
      (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i)) ∘ gLin := by
    ext w i
    exact gcdeParamRowHat_eq_relu_gHatRow A H w ▸ rfl
  have hdiff_relu : DifferentiableAt ℝ (fun v : Fin (N * C) → ℝ ↦ fun i ↦ relu (v i))
      (gLin (unrollRow W)) := by
    rw [hg]
    exact (hasFDerivAt_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW)).differentiableAt
  have hdiff_gLin : DifferentiableAt ℝ gLin (unrollRow W) :=
    L.toContinuousLinearMap.differentiableAt
  rw [hcomp, jacobian_comp hdiff_relu hdiff_gLin, hg]
  rw [jacobian_relu_vec_of_ne_zero (unrollRow_ne_zero_of_forall hAHW)]
  rw [step_unrollRow_eq, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    diagonal_mul_mulVec_eq_hadamard, rollRow_unrollRow]
  exact vectorized_gHatRow_pullback (A * H) (unrollRow W) (dLdH ⊙ stepMatrix (A * H * W))

/-- Vectorized parameter gradient integral for GCDE (Equations (5), (23), and repaired (33)):
assuming $A H(t) W$ has nonzero entries on $[t_0, t_1]$ and the adjoint integrand is interval
integrable, the matrix-rolled `adjointParamGrad` equals
$\int_{t_0}^{t_1} (A H(t))^T \cdot (\mathrm{roll}_{\mathrm{row}}(a(t)) \odot
\mathrm{step}(A H(t) W))\,dt$ entrywise. -/
theorem gcde_adjoint_paramGrad_vectorized {N C : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (W : Matrix (Fin C) (Fin C) ℝ)
    (H : ℝ → Matrix (Fin N) (Fin C) ℝ) (a : ℝ → (Fin (N * C) → ℝ)) (t₀ t₁ : ℝ)
    (hAHW : ∀ t ∈ Set.uIcc t₀ t₁, ∀ i j, (A * H t * W) i j ≠ 0)
    (hint : IntervalIntegrable
      (fun t ↦ (jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t)
      MeasureTheory.volume t₁ t₀)
    (i j : Fin C) :
    rollRow (m := C) (n := C)
        (adjointParamGrad (fun h _ w ↦ gcdeStateRowHat A (rollRow w) h)
          (fun t ↦ unrollRow (H t)) a (unrollRow W) t₀ t₁) i j =
      ∫ t in t₀..t₁,
        ((A * H t)ᵀ * (rollRow (a t) ⊙ stepMatrix (A * H t * W))) i j := by
  have hfun : (fun t ↦ (jacobian (fun φ ↦ gcdeStateRowHat A (rollRow φ) (unrollRow (H t)))
      (unrollRow W))ᵀ *ᵥ a t) =
      (fun t ↦ (jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t) := by
    ext t k
    have hgcde : (fun φ ↦ gcdeStateRowHat A (rollRow φ) (unrollRow (H t))) =
        gcdeParamRowHat A (H t) := by
      ext φ r
      simp [gcdeStateRowHat_def, gcdeParamRowHat_def]
    rw [hgcde]
  rw [adjointParamGrad_def, hfun, rollRow_neg_eq, Matrix.neg_apply, rollRow_apply]
  let e : (Fin (C * C) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (C * C) ↦ ℝ) (finProdFinEquiv (i, j))
  change -(e (∫ t in t₁..t₀,
      (jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t)) = _
  have hcomm : (∫ t in t₁..t₀,
        e ((jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t)) =
      e (∫ t in t₁..t₀, (jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t) :=
    e.intervalIntegral_comp_comm hint
  rw [← hcomm]
  have hsymm :
      -(∫ t in t₁..t₀,
          e ((jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t)) =
        ∫ t in t₀..t₁,
          e ((jacobian (fun φ ↦ gcdeParamRowHat A (H t) φ) (unrollRow W))ᵀ *ᵥ a t) := by
    rw [intervalIntegral.integral_symm t₀ t₁, neg_neg]
  rw [hsymm]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hstep := vectorized_gcdeParamRow_adjoint A (H t) (rollRow (a t)) W (hAHW t ht)
  rw [unrollRow_rollRow] at hstep
  have hcoord := congrFun (congrFun hstep i) j
  have hpos := congrArg Neg.neg hcoord
  simpa [e, rollRow_apply] using hpos

end Papers.arxiv_2209_06886
