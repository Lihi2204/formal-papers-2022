module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v2, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SimultaneousDiagonalization
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Algebra.Polynomial.Splits
public import Papers.arxiv_2209_06753.BilayerModel

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linearization and Instability of Homogeneous Steady States in Interconnected IO Systems

Formalizes the global Kronecker Jacobian and Fréchet linearization of spatially coupled MIMO
input-output systems about a homogeneous steady state, modal block-diagonalization under commuting
symmetric connectivity matrices, local exponential stability from modal Hurwitz stability, the
determinant-sign instability criterion via the intermediate value theorem, the implicit-branch
transfer Jacobian chain rule and Sylvester determinant reduction, and the SISO and DIDO
connectivity-driven instability criteria under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.06753».globalJacobian`, `globalJacobian_eq_add_mul_interwovenMatrix`,
  `IOSystem.hasFDerivAt_vectorField_homogeneousVec`.
* `Papers.«arxiv-2209.06753».modePencil`, `sum_smul_mul_kroneckerDiag_mul`,
  `kronecker_conj_globalJacobian`, `kronecker_conj_globalJacobian_eq_reindex_blockDiagonal`,
  `charpoly_globalJacobian_of_simultaneous_diag`,
  `isHurwitzStable_globalJacobian_iff_of_simultaneous_diag`,
  `exists_pos_re_root_globalJacobian_iff_of_simultaneous_diag`,
  `exists_pos_real_root_globalJacobian_iff_of_simultaneous_diag`,
  `exists_orthogonal_modePencil_stability_of_commute_isSymm`,
  `exists_orthogonal_modePencil_stability_of_isConnectivityMatrix`,
  `IOSystem.exists_localExpDecay_homogeneousVec_of_modePencil_isHurwitzStable`.
* `Papers.«arxiv-2209.06753».neg_one_pow_mul_det_pos_of_isHurwitzStable`,
  `exists_pos_real_root_charpoly_of_neg_one_pow_mul_det_neg`,
  `exists_pos_re_root_and_not_isHurwitzStable_of_neg_one_pow_mul_det_neg`,
  `transferJacobian_eq_neg_mul_inv_mul`, `det_modePencil_eq_det_mul_det_one_add`,
  `det_modePencil_eq_det_mul_det_one_sub`, `det_one_sub_eq_prod_roots_of_splits`,
  `coe_det_one_sub_eq_prod_complex_roots`, `det_one_sub_eq_re_prod_complex_roots`,
  `exists_pos_real_root_modePencil_of_det_one_sub_neg`,
  `exists_pos_eigenvalue_globalJacobian_of_det_one_sub_neg`,
  `exists_pos_eigenvalue_globalJacobian_of_prod_roots_neg`,
  `exists_pos_eigenvalue_globalJacobian_of_common_eigenvector`.
* `Papers.«arxiv-2209.06753».det_one_sub_fin_one`, `siso_instability_of_one_lt_mul`,
  `det_one_sub_fin_two`, `dido_instability_of_one_lt_trace_sub_det`,
  `dido_instability_of_common_eigenvector`, `exists_dido_connectivity_instability_witness`.

## Source correspondence

* `arXiv:2209.06753v2`, Sec. 2.2 (`\label{sec:large_Scale_instability}`, lines 415–507):
  Lemma 2.3 (`\label{lemma:large_linear}`, lines 420–447), Lemma 2.4 (`\label{lemma:suff_stable}`,
  lines 450–452), Theorem 2.1 (`\label{thm: HSS instability det}`, `\label{eqn:Hss_instab_cond}`,
  `\label{eqn: char_poly_set}`, lines 457–476), and Corollary 2.1 (`\label{cor:instab_cond}`,
  `\label{SISO bif}`, `\label{DIDO bif}`, `\label{eqn: dido_ineq}`, lines 479–501).
-/

public section

namespace Papers.arxiv_2209_06753

open Matrix Polynomial
open scoped Kronecker Matrix Topology

/-! ### 1. Global Jacobian and Fréchet linearization of the interconnected IO system -/

section GlobalJacobian

private lemma mul_kroneckerDiag_mul_apply {State Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (i : Chan) (s₁ s₂ : State) :
    (B * kroneckerDiag (R := ℝ) i * C) s₁ s₂ = B s₁ i * C i s₂ := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i]; · simp
    intro k hki; simp [hki]
  · intro k hki
    have h0 : (B * kroneckerDiag (R := ℝ) i) s₁ k = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hki]
    rw [h0, zero_mul]

/-- Global Jacobian matrix `1 ⊗ₖ A + ∑ i, W i ⊗ₖ (B * D_i * C)` of a coupled IO system. -/
def globalJacobian {Cell State Chan : Type*} [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan]
    (W : Chan → Matrix Cell Cell ℝ) (A : Matrix State State ℝ) (B : Matrix State Chan ℝ)
    (C : Matrix Chan State ℝ) : Matrix (Cell × State) (Cell × State) ℝ :=
  (1 : Matrix Cell Cell ℝ) ⊗ₖ A + ∑ i : Chan, W i ⊗ₖ (B * kroneckerDiag i * C)
theorem globalJacobian_def {Cell State Chan : Type*} [DecidableEq Cell] [Fintype Chan]
    [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ) (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) : globalJacobian W A B C =
      (1 : Matrix Cell Cell ℝ) ⊗ₖ A + ∑ i : Chan, W i ⊗ₖ (B * kroneckerDiag i * C) := by rfl
@[simp] theorem globalJacobian_apply {Cell State Chan : Type*} [DecidableEq Cell] [Fintype Chan]
    [DecidableEq Chan] (W : Chan → Matrix Cell Cell ℝ) (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (p q : Cell × State) :
    globalJacobian W A B C p q = (if p.1 = q.1 then A p.2 q.2 else 0) +
      ∑ i : Chan, W i p.1 q.1 * (B p.2 i * C i q.2) := by
  rw [globalJacobian_def, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply]
  congr 1; · split_ifs <;> simp
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.kroneckerMap_apply, mul_kroneckerDiag_mul_apply]

/-- Interwoven Kronecker factorization
`globalJacobian W A B C = (1 ⊗ₖ A) + (1 ⊗ₖ B) * interwovenMatrix W * (1 ⊗ₖ C)`. -/
theorem globalJacobian_eq_add_mul_interwovenMatrix {Cell State Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype Chan] [DecidableEq Chan]
    (W : Chan → Matrix Cell Cell ℝ) (A : Matrix State State ℝ) (B : Matrix State Chan ℝ)
    (C : Matrix Chan State ℝ) : globalJacobian W A B C = (1 : Matrix Cell Cell ℝ) ⊗ₖ A +
      ((1 : Matrix Cell Cell ℝ) ⊗ₖ B) * interwovenMatrix W * ((1 : Matrix Cell Cell ℝ) ⊗ₖ C) := by
  rw [globalJacobian_def, interwovenMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma globalJacobian_mulVec_apply {Cell State Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype State] [Fintype Chan] [DecidableEq Chan]
    (W : Chan → Matrix Cell Cell ℝ) (A : Matrix State State ℝ) (B : Matrix State Chan ℝ)
    (C : Matrix Chan State ℝ) (dx : Cell × State → ℝ) (c : Cell) (s : State) :
    (globalJacobian W A B C *ᵥ dx) (c, s) = (A *ᵥ fun t ↦ dx (c, t)) s +
      ∑ i : Chan, B s i * ∑ k : Cell, W i c k * (C *ᵥ fun t ↦ dx (k, t)) i := by
  rw [Matrix.mulVec, dotProduct]; simp only [globalJacobian_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]; simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single c]
    · simp [Matrix.mulVec, dotProduct]
    · intro k _ hkc; exact Finset.sum_eq_zero fun t _ ↦ by simp [Ne.symm hkc]
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
  · trans (∑ k : Cell, ∑ i : Chan, ∑ t : State, W i c k * (B s i * C i t) * dx (k, t))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

private noncomputable def cellSliceCLM (Cell State : Type*) [Fintype Cell] [Fintype State]
    (c : Cell) : (Cell × State → ℝ) →L[ℝ] (State → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x s ↦ x (c, s), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] private lemma cellSliceCLM_apply {Cell State : Type*} [Fintype Cell] [Fintype State]
    (c : Cell) (x : Cell × State → ℝ) (s : State) :
    cellSliceCLM Cell State c x s = x (c, s) := rfl

private noncomputable def inputSliceCLM {Cell State Chan : Type*} [Fintype Cell] [Fintype State]
    (W : Chan → Matrix Cell Cell ℝ) (C : Matrix Chan State ℝ) (c : Cell) :
    (Cell × State → ℝ) →L[ℝ] (Chan → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dx j ↦ ∑ k : Cell, W j c k * (C *ᵥ cellSliceCLM Cell State k dx) j
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_add, Matrix.mulVec_add, Pi.add_apply, mul_add]
      map_smul' := fun r x ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring }
@[simp] private lemma inputSliceCLM_apply {Cell State Chan : Type*} [Fintype Cell] [Fintype State]
    (W : Chan → Matrix Cell Cell ℝ) (C : Matrix Chan State ℝ) (c : Cell)
    (dx : Cell × State → ℝ) (j : Chan) :
    inputSliceCLM W C c dx j = ∑ k : Cell, W j c k * (C *ᵥ cellSliceCLM Cell State k dx) j := rfl

/-- **Fréchet linearization of the global interconnected IO system at a homogeneous state**:
under unit-row-sum connectivity `∀ j, W j *ᵥ 1 = 1`, if `(x, u) ↦ sys.f x u` has Fréchet
derivative `(A, B)` at `(x₀, sys.h x₀)` and `sys.h` has Fréchet derivative `C` at `x₀`, then
`sys.vectorField W` has derivative `globalJacobian W A B C` at `homogeneousVec Cell x₀`. -/
theorem IOSystem.hasFDerivAt_vectorField_homogeneousVec {Cell State Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype State] [Fintype Chan] [DecidableEq Chan]
    (sys : IOSystem State Chan) {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    {x₀ : State → ℝ} {A : Matrix State State ℝ} {B : Matrix State Chan ℝ}
    {C : Matrix Chan State ℝ}
    (hf : HasFDerivAt (fun p : (State → ℝ) × (Chan → ℝ) ↦ sys.f p.1 p.2)
      ((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (x₀, sys.h x₀))
    (hh : HasFDerivAt sys.h (LinearMap.toContinuousLinearMap C.mulVecLin) x₀) :
    HasFDerivAt (sys.vectorField W)
      (LinearMap.toContinuousLinearMap (globalJacobian W A B C).mulVecLin)
      (homogeneousVec Cell x₀) := by
  let xStar : Cell × State → ℝ := homogeneousVec Cell x₀
  have hslice_eq : ∀ c : Cell, cellSliceCLM Cell State c xStar = x₀ := fun c ↦ by
    ext s; simp [xStar]
  have hh_cell : ∀ k : Cell, HasFDerivAt (fun x : Cell × State → ℝ ↦ sys.h (fun s ↦ x (k, s)))
      ((LinearMap.toContinuousLinearMap C.mulVecLin).comp (cellSliceCLM Cell State k)) xStar :=
    fun k ↦ HasFDerivAt.comp xStar
      (show HasFDerivAt sys.h _ (cellSliceCLM Cell State k xStar) by rwa [hslice_eq k])
      (cellSliceCLM Cell State k).hasFDerivAt
  have hin_coord : ∀ (c : Cell) (j : Chan),
      HasFDerivAt (fun x : Cell × State → ℝ ↦ sys.inputVec W x (c, j))
        ((ContinuousLinearMap.proj j).comp (inputSliceCLM W C c)) xStar := fun c j ↦ by
    let pr : (Chan → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (show HasFDerivAt (fun x : Cell × State → ℝ ↦ sys.h (fun s ↦ x (k, s)) j)
        (pr.comp ((LinearMap.toContinuousLinearMap C.mulVecLin).comp (cellSliceCLM Cell State k)))
        xStar from HasFDerivAt.comp xStar pr.hasFDerivAt (hh_cell k)).const_mul (W j c k)
    rw [show (fun x : Cell × State → ℝ ↦ sys.inputVec W x (c, j)) =
      fun x ↦ ∑ k : Cell, W j c k * sys.h (fun s ↦ x (k, s)) j from
        funext fun x ↦ sys.inputVec_apply W x c j]
    convert hsum using 1; ext dx; simp [pr, sum_apply, smul_eq_mul]
  have hin_eq : ∀ c : Cell, (fun j : Chan ↦ sys.inputVec W xStar (c, j)) = sys.h x₀ := fun c ↦ by
    ext j; simpa [xStar] using congr_fun (sys.inputVec_homogeneousVec hW x₀) (c, j)
  have hf_cell : ∀ c : Cell, HasFDerivAt
      (fun x : Cell × State → ℝ ↦ sys.f (fun s ↦ x (c, s)) (fun j ↦ sys.inputVec W x (c, j)))
      (((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)).comp
        ((cellSliceCLM Cell State c).prod (inputSliceCLM W C c))) xStar := fun c ↦ by
    have hpair := (cellSliceCLM Cell State c).hasFDerivAt.prodMk
      (hasFDerivAt_pi.mpr fun j ↦ hin_coord c j)
    have hf' : HasFDerivAt (fun p : (State → ℝ) × (Chan → ℝ) ↦ sys.f p.1 p.2)
        ((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
          (LinearMap.toContinuousLinearMap B.mulVecLin))
        (cellSliceCLM Cell State c xStar, fun j ↦ sys.inputVec W xStar (c, j)) := by
      rwa [hslice_eq c, hin_eq c]
    exact HasFDerivAt.comp xStar hf' hpair
  have hpi : HasFDerivAt (sys.vectorField W)
      (ContinuousLinearMap.pi fun p : Cell × State ↦ (ContinuousLinearMap.proj p.2).comp
        (((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
          (LinearMap.toContinuousLinearMap B.mulVecLin)).comp
          ((cellSliceCLM Cell State p.1).prod (inputSliceCLM W C p.1)))) xStar := by
    rw [funext (sys.vectorField_def W), hasFDerivAt_pi]; intro ⟨c, s⟩
    exact HasFDerivAt.comp xStar (ContinuousLinearMap.proj (R := ℝ) s).hasFDerivAt (hf_cell c)
  convert hpi using 1; ext dx ⟨c, s⟩
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply, Pi.add_apply]
  rw [globalJacobian_mulVec_apply]; rfl

end GlobalJacobian

/-! ### 2. Modal pencil reduction and local exponential stability of the HSS -/

section ModalPencilDefs

/-- Single-mode `State × State` Jacobian pencil `A + B * Λ * C` for a channel matrix `Λ`. -/
def modePencil {State Chan : Type*} [Fintype Chan] (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (Λ : Matrix Chan Chan ℝ) :
    Matrix State State ℝ := A + B * Λ * C
theorem modePencil_def {State Chan : Type*} [Fintype Chan] (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (Λ : Matrix Chan Chan ℝ) :
    modePencil A B C Λ = A + B * Λ * C := by rfl
@[simp] theorem modePencil_apply {State Chan : Type*} [Fintype Chan] (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (Λ : Matrix Chan Chan ℝ)
    (s₁ s₂ : State) : modePencil A B C Λ s₁ s₂ = A s₁ s₂ + (B * Λ * C) s₁ s₂ := by rfl

/-- Channel-sum identity `(∑ i, lam i k • (B * D_i * C)) = B * diagonal (lam · k) * C`. -/
theorem sum_smul_mul_kroneckerDiag_mul {Cell State Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (lam : Chan → Cell → ℝ) (k : Cell) :
    (∑ i : Chan, lam i k • (B * kroneckerDiag i * C)) =
      B * Matrix.diagonal (fun i ↦ lam i k) * C := by
  ext s₁ s₂; rw [Matrix.sum_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, mul_kroneckerDiag_mul_apply, Matrix.mul_diagonal, smul_eq_mul]; ring

private lemma add_sum_smul_eq_modePencil {Cell State Chan : Type*} [Fintype Chan]
    [DecidableEq Chan] (A : Matrix State State ℝ) (B : Matrix State Chan ℝ)
    (C : Matrix Chan State ℝ) (lam : Chan → Cell → ℝ) (k : Cell) :
    A + ∑ i : Chan, lam i k • (B * kroneckerDiag i * C) =
      modePencil A B C (Matrix.diagonal fun i ↦ lam i k) := by
  rw [sum_smul_mul_kroneckerDiag_mul, modePencil_def]

end ModalPencilDefs

section ModalReduction

variable {Cell State Chan : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype State]
  [DecidableEq State] [Fintype Chan] [DecidableEq Chan]

/-- Similarity conjugation of `globalJacobian W A B C` by `U ⊗ₖ 1` under simultaneous
diagonalization `U⁻¹ * W i * U = diagonal (lam i)`. -/
theorem kronecker_conj_globalJacobian {U : Matrix Cell Cell ℝ} (hU : IsUnit U)
    {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    (U⁻¹ ⊗ₖ (1 : Matrix State State ℝ)) * globalJacobian W A B C *
      (U ⊗ₖ (1 : Matrix State State ℝ)) = (1 : Matrix Cell Cell ℝ) ⊗ₖ A +
        ∑ i : Chan, Matrix.diagonal (lam i) ⊗ₖ (B * kroneckerDiag i * C) :=
  Matrix.kronecker_conj_one_kronecker_add_sum hU (fun i _ ↦ hdiag i) A
    fun i ↦ B * kroneckerDiag i * C

/-- Reindexed block-diagonal form of `(U⁻¹ ⊗ₖ 1) * globalJacobian W A B C * (U ⊗ₖ 1)` with
diagonal blocks `modePencil A B C (diagonal fun i ↦ lam i k)`. -/
theorem kronecker_conj_globalJacobian_eq_reindex_blockDiagonal {U : Matrix Cell Cell ℝ}
    (hU : IsUnit U) {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    (U⁻¹ ⊗ₖ (1 : Matrix State State ℝ)) * globalJacobian W A B C *
        (U ⊗ₖ (1 : Matrix State State ℝ)) =
      Matrix.reindex (Equiv.prodComm State Cell) (Equiv.prodComm State Cell)
        (Matrix.blockDiagonal fun k : Cell ↦
          modePencil A B C (Matrix.diagonal fun i ↦ lam i k)) := by
  rw [kronecker_conj_globalJacobian hU hdiag,
    Matrix.one_kronecker_add_sum_diagonal_kronecker_eq_reindex_blockDiagonal]
  simp_rw [add_sum_smul_eq_modePencil]

/-- Characteristic polynomial factorization of `globalJacobian W A B C` into the product of the
characteristic polynomials of `modePencil A B C (diagonal fun i ↦ lam i k)`. -/
theorem charpoly_globalJacobian_of_simultaneous_diag {U : Matrix Cell Cell ℝ} (hU : IsUnit U)
    {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    (globalJacobian W A B C).charpoly =
      ∏ k : Cell, (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).charpoly := by
  rw [globalJacobian_def,
    Matrix.charpoly_one_kronecker_add_sum_of_simultaneous_diag hU (fun i _ ↦ hdiag i)]
  simp_rw [add_sum_smul_eq_modePencil]

private lemma aeval_charpoly_globalJacobian_eq_zero_iff {U : Matrix Cell Cell ℝ} (hU : IsUnit U)
    {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (z : ℂ) :
    aeval z (globalJacobian W A B C).charpoly = 0 ↔
      ∃ k : Cell, aeval z (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).charpoly = 0 := by
  rw [charpoly_globalJacobian_of_simultaneous_diag hU hdiag, map_prod, Finset.prod_eq_zero_iff]
  simp

private lemma isRoot_charpoly_globalJacobian_iff {U : Matrix Cell Cell ℝ} (hU : IsUnit U)
    {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (μ : ℝ) :
    (globalJacobian W A B C).charpoly.IsRoot μ ↔
      ∃ k : Cell, (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).charpoly.IsRoot μ := by
  simp only [Polynomial.IsRoot.def, charpoly_globalJacobian_of_simultaneous_diag hU hdiag,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

/-- **Modal Hurwitz stability equivalence**: under simultaneous diagonalization of `W`,
`globalJacobian W A B C` is Hurwitz stable iff every modal pencil is Hurwitz stable. -/
theorem isHurwitzStable_globalJacobian_iff_of_simultaneous_diag {U : Matrix Cell Cell ℝ}
    (hU : IsUnit U) {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    (globalJacobian W A B C).IsHurwitzStable ↔
      ∀ k : Cell, (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, aeval_charpoly_globalJacobian_eq_zero_iff hU hdiag]
  exact ⟨fun h k z hz ↦ h z ⟨k, hz⟩, fun h z ⟨k, hz⟩ ↦ h k z hz⟩

/-- Existence of a complex eigenvalue of `globalJacobian W A B C` with positive real part is
equivalent to existence of such an eigenvalue for some modal pencil `k : Cell`. -/
theorem exists_pos_re_root_globalJacobian_iff_of_simultaneous_diag {U : Matrix Cell Cell ℝ}
    (hU : IsUnit U) {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    (∃ z : ℂ, 0 < z.re ∧ aeval z (globalJacobian W A B C).charpoly = 0) ↔ ∃ k : Cell, ∃ z : ℂ,
      0 < z.re ∧ aeval z (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).charpoly = 0 := by
  simp only [aeval_charpoly_globalJacobian_eq_zero_iff hU hdiag]
  exact ⟨fun ⟨z, hz, k, hk⟩ ↦ ⟨k, z, hz, hk⟩, fun ⟨k, z, hz, hk⟩ ↦ ⟨z, hz, k, hk⟩⟩

/-- Existence of a positive real characteristic root of `globalJacobian W A B C` is equivalent to
existence of such a root for some modal pencil `k : Cell`. -/
theorem exists_pos_real_root_globalJacobian_iff_of_simultaneous_diag {U : Matrix Cell Cell ℝ}
    (hU : IsUnit U) {W : Chan → Matrix Cell Cell ℝ} {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (A : Matrix State State ℝ) (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian W A B C).charpoly.IsRoot μ) ↔ ∃ k : Cell, ∃ μ : ℝ,
      0 < μ ∧ (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).charpoly.IsRoot μ := by
  simp only [isRoot_charpoly_globalJacobian_iff hU hdiag]
  exact ⟨fun ⟨μ, hμ, k, hk⟩ ↦ ⟨k, μ, hμ, hk⟩, fun ⟨k, μ, hμ, hk⟩ ↦ ⟨μ, hμ, k, hk⟩⟩

/-- **Simultaneous orthogonal modal reduction for commuting symmetric connectivity matrices**:
pairwise commuting real symmetric `W` admit an orthogonal eigenbasis `U` reducing Hurwitz
stability of `globalJacobian W A B C` to the `State × State` modal pencils. -/
theorem exists_orthogonal_modePencil_stability_of_commute_isSymm {W : Chan → Matrix Cell Cell ℝ}
    (hS : ∀ i, (W i).IsSymm) (hcomm : ∀ i j, Commute (W i) (W j)) (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    ∃ (U : Matrix Cell Cell ℝ) (lam : Chan → Cell → ℝ), U ∈ Matrix.orthogonalGroup Cell ℝ ∧
      IsUnit U ∧ (∀ i, U⁻¹ * W i * U = Matrix.diagonal (lam i)) ∧
      (∀ i k, (W i).charpoly.IsRoot (lam i k)) ∧ ((globalJacobian W A B C).IsHurwitzStable ↔
        ∀ k : Cell, (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).IsHurwitzStable) := by
  obtain ⟨U, lam, hU_orth, hU_unit, _, hdiag, hroot, _⟩ :=
    Matrix.IsSymm.exists_orthogonal_simultaneous_diag hS hcomm
  exact ⟨U, lam, hU_orth, hU_unit, hdiag, hroot,
    isHurwitzStable_globalJacobian_iff_of_simultaneous_diag hU_unit hdiag A B C⟩

/-- Specialization of `exists_orthogonal_modePencil_stability_of_commute_isSymm` to
`IsConnectivityMatrix`. -/
theorem exists_orthogonal_modePencil_stability_of_isConnectivityMatrix
    {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ i, IsConnectivityMatrix (W i))
    (hcomm : ∀ i j, Commute (W i) (W j)) (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) :
    ∃ (U : Matrix Cell Cell ℝ) (lam : Chan → Cell → ℝ), U ∈ Matrix.orthogonalGroup Cell ℝ ∧
      IsUnit U ∧ (∀ i, U⁻¹ * W i * U = Matrix.diagonal (lam i)) ∧
      (∀ i k, (W i).charpoly.IsRoot (lam i k)) ∧ ((globalJacobian W A B C).IsHurwitzStable ↔
        ∀ k : Cell, (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).IsHurwitzStable) :=
  exists_orthogonal_modePencil_stability_of_commute_isSymm
    (fun i ↦ (isConnectivityMatrix_iff.mp (hW i)).2.1) hcomm A B C

/-- **Nonlinear local exponential stability of the HSS from modal Hurwitz stability**: if
`homogeneousVec Cell x₀` is a homogeneous steady state, `W` has unit row sums and is
simultaneously diagonalized by `U` with eigenvalues `lam`, and every modal pencil is Hurwitz
stable, then solutions of `x' = sys.vectorField W x` starting near `homogeneousVec Cell x₀`
remain in the `r`-ball and decay exponentially. -/
theorem IOSystem.exists_localExpDecay_homogeneousVec_of_modePencil_isHurwitzStable
    (sys : IOSystem State Chan) {W : Chan → Matrix Cell Cell ℝ} (hW : ∀ j, W j *ᵥ 1 = 1)
    {x₀ : State → ℝ} (hx₀ : sys.IsHomogeneousSteadyState W x₀)
    {A : Matrix State State ℝ} {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ}
    (hf : HasFDerivAt (fun p : (State → ℝ) × (Chan → ℝ) ↦ sys.f p.1 p.2)
      ((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (x₀, sys.h x₀))
    (hh : HasFDerivAt sys.h (LinearMap.toContinuousLinearMap C.mulVecLin) x₀)
    {U : Matrix Cell Cell ℝ} (hU : IsUnit U) {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (hmodes : ∀ k : Cell, (modePencil A B C (Matrix.diagonal fun i ↦ lam i k)).IsHurwitzStable)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Cell × State → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (sys.vectorField W (x t)) (Set.Ici 0) t) →
        ‖x 0 - homogeneousVec Cell x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - homogeneousVec Cell x₀‖ < r ∧
          ‖x t - homogeneousVec Cell x₀‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - homogeneousVec Cell x₀‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (IOSystem.isHomogeneousSteadyState_iff.mp hx₀)
    (sys.hasFDerivAt_vectorField_homogeneousVec hW hf hh)
    ((isHurwitzStable_globalJacobian_iff_of_simultaneous_diag hU hdiag A B C).mpr hmodes)

end ModalReduction

/-! ### 3. Determinant sign of Hurwitz matrices and positive real eigenvalue criterion -/

section DeterminantInstabilityCriterion

/-- If `M : Matrix n n ℝ` is Hurwitz stable, then `(-1) ^ Fintype.card n * M.det > 0`. -/
theorem neg_one_pow_mul_det_pos_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) : 0 < (-1 : ℝ) ^ Fintype.card n * M.det :=
  hM.neg_one_pow_mul_det_pos

/-- **Opposite determinant sign implies a strictly positive real characteristic root**: if
`(-1) ^ Fintype.card n * M.det < 0`, then `M.charpoly` has a root `μ > 0` in `ℝ`. -/
theorem exists_pos_real_root_charpoly_of_neg_one_pow_mul_det_neg {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hdet : (-1 : ℝ) ^ Fintype.card n * M.det < 0) :
    ∃ μ : ℝ, 0 < μ ∧ M.charpoly.IsRoot μ := by
  have hne : Nonempty n := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    rw [Fintype.card_eq_zero, Matrix.det_isEmpty] at hdet; norm_num at hdet
  have h0 : M.charpoly.eval 0 = (-1 : ℝ) ^ Fintype.card n * M.det := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
  have hdeg : 0 < M.charpoly.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    (by rw [M.charpoly_natDegree_eq_dim]; exact Fintype.card_pos)
  have hlc : 0 ≤ M.charpoly.leadingCoeff := by
    rw [M.charpoly_monic.leadingCoeff]; exact zero_le_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    (M.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc) 1)
  have hmem : (0 : ℝ) ∈ Set.Icc (M.charpoly.eval 0) (M.charpoly.eval (max 0 N)) :=
    ⟨(h0 ▸ hdet).le, le_trans zero_le_one (hN (max 0 N) (le_max_right 0 N))⟩
  obtain ⟨μ, hμ_mem, hμ_eval⟩ :=
    intermediate_value_Icc (le_max_left 0 N) M.charpoly.continuous.continuousOn hmem
  dsimp only at hμ_eval
  have hμ_ne : μ ≠ 0 := fun hμ0 ↦ by rw [hμ0, h0] at hμ_eval; exact hdet.ne hμ_eval
  exact ⟨μ, lt_of_le_of_ne hμ_mem.1 (Ne.symm hμ_ne), hμ_eval⟩

private lemma aeval_complex_of_isRoot_real {p : ℝ[X]} {μ : ℝ} (hμ : p.IsRoot μ) :
    aeval (μ : ℂ) p = 0 := by
  change aeval (algebraMap ℝ ℂ μ) p = 0
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, hμ.eq_zero, map_zero]

/-- If `(-1) ^ Fintype.card n * M.det < 0`, then `M` has a positive real characteristic root,
hence a complex eigenvalue with positive real part, and is not Hurwitz stable. -/
theorem exists_pos_re_root_and_not_isHurwitzStable_of_neg_one_pow_mul_det_neg {n : Type*}
    [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hdet : (-1 : ℝ) ^ Fintype.card n * M.det < 0) :
    (∃ μ : ℝ, 0 < μ ∧ M.charpoly.IsRoot μ) ∧
      (∃ z : ℂ, 0 < z.re ∧ aeval z M.charpoly = 0) ∧ ¬ M.IsHurwitzStable := by
  obtain ⟨μ, hμ_pos, hμ_root⟩ := exists_pos_real_root_charpoly_of_neg_one_pow_mul_det_neg hdet
  have hz : aeval (μ : ℂ) M.charpoly = 0 := aeval_complex_of_isRoot_real hμ_root
  refine ⟨⟨μ, hμ_pos, hμ_root⟩, ⟨(μ : ℂ), by simpa using hμ_pos, hz⟩, fun hH ↦ ?_⟩
  have hneg := Matrix.isHurwitzStable_iff.mp hH (μ : ℂ) hz
  simp only [Complex.ofReal_re] at hneg; exact lt_asymm hμ_pos hneg

end DeterminantInstabilityCriterion

/-! ### 4. Transfer Jacobian chain rule, Sylvester determinant identity, and MIMO instability -/

section TransferChainRuleAndSylvester

variable {State Chan : Type*} [Fintype State] [DecidableEq State] [Fintype Chan]

/-- **Implicit-branch transfer Jacobian formula `DT = -C * A⁻¹ * B`**: if `sys.f (S u) u = 0` and
`T u = sys.h (S u)` hold on a neighborhood of `u₀` with `S u₀ = x₀`, `S` has Fréchet derivative
`DS` at `u₀`, `T` has Fréchet derivative `DT` at `u₀`, `sys.f` has joint Fréchet derivative
`(A, B)` at `(x₀, u₀)` with `IsUnit A`, and `sys.h` has Fréchet derivative `C` at `x₀`, then
`DT = -C * A⁻¹ * B`. -/
theorem transferJacobian_eq_neg_mul_inv_mul (sys : IOSystem State Chan)
    {S : (Chan → ℝ) → State → ℝ} {T : (Chan → ℝ) → Chan → ℝ} {u₀ : Chan → ℝ} {x₀ : State → ℝ}
    (hx₀ : S u₀ = x₀) (hfS : ∀ᶠ u in 𝓝 u₀, sys.f (S u) u = 0)
    (hThS : ∀ᶠ u in 𝓝 u₀, T u = sys.h (S u)) {DS : (Chan → ℝ) →L[ℝ] (State → ℝ)}
    (hS : HasFDerivAt S DS u₀) {DT : Matrix Chan Chan ℝ}
    (hT : HasFDerivAt T (LinearMap.toContinuousLinearMap DT.mulVecLin) u₀)
    {A : Matrix State State ℝ} {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ} (hA : IsUnit A)
    (hf : HasFDerivAt (fun p : (State → ℝ) × (Chan → ℝ) ↦ sys.f p.1 p.2)
      ((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (x₀, u₀))
    (hh : HasFDerivAt sys.h (LinearMap.toContinuousLinearMap C.mulVecLin) x₀) :
    DT = -C * A⁻¹ * B := by
  let pair : (Chan → ℝ) → (State → ℝ) × (Chan → ℝ) := fun u ↦ (S u, u)
  have hf_at : HasFDerivAt (fun p : (State → ℝ) × (Chan → ℝ) ↦ sys.f p.1 p.2)
      ((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)) (pair u₀) := by dsimp [pair]; rwa [hx₀]
  have hf_comp : HasFDerivAt (fun u : Chan → ℝ ↦ sys.f (S u) u)
      (((LinearMap.toContinuousLinearMap A.mulVecLin).coprod
        (LinearMap.toContinuousLinearMap B.mulVecLin)).comp
        (DS.prod (ContinuousLinearMap.id ℝ (Chan → ℝ)))) u₀ :=
    HasFDerivAt.comp u₀ hf_at (hS.prodMk (hasFDerivAt_id u₀))
  have hker := hf_comp.unique ((hasFDerivAt_const (0 : State → ℝ) u₀).congr_of_eventuallyEq hfS)
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hDS : ∀ v : Chan → ℝ, DS v = -((A⁻¹ * B) *ᵥ v) := fun v ↦ by
    have hv : A *ᵥ DS v + B *ᵥ v = 0 := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.prod_apply] using DFunLike.congr_fun hker v
    have hmul := congrArg (A⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left hv)
    rwa [Matrix.mulVec_mulVec, hinvA, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec] at hmul
  have hh_at : HasFDerivAt sys.h (LinearMap.toContinuousLinearMap C.mulVecLin) (S u₀) := by
    rwa [hx₀]
  have hDT_eq := hT.unique ((HasFDerivAt.comp u₀ hh_at hS).congr_of_eventuallyEq hThS)
  have hveq : ∀ v : Chan → ℝ, DT *ᵥ v = (-C * A⁻¹ * B) *ᵥ v := fun v ↦ by
    have hv := DFunLike.congr_fun hDT_eq v
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      ContinuousLinearMap.comp_apply, hDS, Matrix.mulVec_neg] at hv
    rw [hv, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  classical
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congr_fun (hveq (Pi.single j 1)) i

variable [DecidableEq Chan]

/-- **Sylvester determinant reduction for a modal pencil**: when `IsUnit A`,
`(modePencil A B C Λ).det = A.det * (1 + Λ * C * A⁻¹ * B).det`. -/
theorem det_modePencil_eq_det_mul_det_one_add {A : Matrix State State ℝ} (hA : IsUnit A)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (Λ : Matrix Chan Chan ℝ) :
    (modePencil A B C Λ).det = A.det * (1 + Λ * C * A⁻¹ * B).det := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hfac : modePencil A B C Λ = A * (1 + (A⁻¹ * B) * (Λ * C)) := by
    rw [modePencil_def, Matrix.mul_add, Matrix.mul_one]
    congr 1; simp only [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]; simp only [Matrix.mul_assoc]

/-- **Sylvester determinant reduction in terms of `DT = -C * A⁻¹ * B`**: when `IsUnit A` and
`DT = -C * A⁻¹ * B`, `(modePencil A B C Λ).det = A.det * (1 - Λ * DT).det`. -/
theorem det_modePencil_eq_det_mul_det_one_sub {A : Matrix State State ℝ} (hA : IsUnit A)
    {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ} {DT : Matrix Chan Chan ℝ}
    (hDT : DT = -C * A⁻¹ * B) (Λ : Matrix Chan Chan ℝ) :
    (modePencil A B C Λ).det = A.det * (1 - Λ * DT).det := by
  rw [det_modePencil_eq_det_mul_det_one_add hA B C Λ, hDT]
  congr 2; simp [sub_eq_add_neg, Matrix.mul_assoc, Matrix.neg_mul]

/-- Single-mode instability: if `A` is Hurwitz stable, `DT = -C * A⁻¹ * B`, and
`(1 - Λ * DT).det < 0`, then `modePencil A B C Λ` has a strictly positive real characteristic root
and is not Hurwitz stable. -/
theorem exists_pos_real_root_modePencil_of_det_one_sub_neg {A : Matrix State State ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ}
    {DT : Matrix Chan Chan ℝ} (hDT : DT = -C * A⁻¹ * B) {Λ : Matrix Chan Chan ℝ}
    (hdet : (1 - Λ * DT).det < 0) :
    (∃ μ : ℝ, 0 < μ ∧ (modePencil A B C Λ).charpoly.IsRoot μ) ∧
      ¬ (modePencil A B C Λ).IsHurwitzStable := by
  have hsign : (-1 : ℝ) ^ Fintype.card State * (modePencil A B C Λ).det < 0 := by
    rw [det_modePencil_eq_det_mul_det_one_sub hA.isUnit hDT, ← mul_assoc]
    exact mul_neg_of_pos_of_neg hA.neg_one_pow_mul_det_pos hdet
  obtain ⟨hpos, _, hnot⟩ :=
    exists_pos_re_root_and_not_isHurwitzStable_of_neg_one_pow_mul_det_neg hsign
  exact ⟨hpos, hnot⟩

end TransferChainRuleAndSylvester

section EigenvalueProductAndMIMOInstability

/-- Over `ℝ`, whenever `K.charpoly` splits into linear factors, `(1 - K).det` equals the product
`∏ (1 - μ)` over `K.charpoly.roots`. -/
theorem det_one_sub_eq_prod_roots_of_splits {Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    {K : Matrix Chan Chan ℝ} (hsplit : K.charpoly.Splits) :
    (1 - K).det = (K.charpoly.roots.map fun μ : ℝ ↦ 1 - μ).prod := by
  have heval : K.charpoly.eval 1 = (1 - K).det := by rw [Matrix.eval_charpoly, map_one]
  rw [← heval, hsplit.eval_eq_prod_roots 1, K.charpoly_monic.leadingCoeff, one_mul]

/-- Unconditional complex characteristic-root product identity: for every real square matrix
`K : Matrix Chan Chan ℝ`, `((1 - K).det : ℂ)` equals `∏ (1 - μ)` over
`(K.map (algebraMap ℝ ℂ)).charpoly.roots` (counting algebraic multiplicity). -/
theorem coe_det_one_sub_eq_prod_complex_roots {Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    (K : Matrix Chan Chan ℝ) : ((1 - K).det : ℂ) =
      (((K.map (algebraMap ℝ ℂ)).charpoly.roots.map fun μ : ℂ ↦ 1 - μ).prod) := by
  let KC : Matrix Chan Chan ℂ := K.map (algebraMap ℝ ℂ)
  have hcast : ((1 - K).det : ℂ) = (1 - KC).det := by
    change algebraMap ℝ ℂ (1 - K).det = (1 - KC).det
    rw [RingHom.map_det]; congr 1; ext i j; by_cases hij : i = j <;> simp [KC, hij]
  have heval : KC.charpoly.eval 1 = (1 - KC).det := by rw [Matrix.eval_charpoly, map_one]
  rw [hcast, ← heval, (IsAlgClosed.splits KC.charpoly).eval_eq_prod_roots 1,
    KC.charpoly_monic.leadingCoeff, one_mul]

/-- Real-part form of `coe_det_one_sub_eq_prod_complex_roots`: `(1 - K).det` equals the real part
of the complex characteristic-root product `∏ (1 - μ)`. -/
theorem det_one_sub_eq_re_prod_complex_roots {Chan : Type*} [Fintype Chan] [DecidableEq Chan]
    (K : Matrix Chan Chan ℝ) :
    (1 - K).det = (((K.map (algebraMap ℝ ℂ)).charpoly.roots.map fun μ : ℂ ↦ 1 - μ).prod).re := by
  simpa using congrArg Complex.re (coe_det_one_sub_eq_prod_complex_roots K)

variable {Cell State Chan : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype State]
  [DecidableEq State] [Fintype Chan] [DecidableEq Chan]

/-- **MIMO HSS determinant instability criterion**: under Hurwitz intracellular Jacobian `A`,
`DT = -C * A⁻¹ * B`, and simultaneous diagonalization `U⁻¹ * W i * U = diagonal (lam i)`, if
`(1 - diagonal (lam · k) * DT).det < 0` for some mode `k : Cell`, then `globalJacobian W A B C`
admits a strictly positive real characteristic root and is not Hurwitz stable. -/
theorem exists_pos_eigenvalue_globalJacobian_of_det_one_sub_neg {A : Matrix State State ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ}
    {DT : Matrix Chan Chan ℝ} (hDT : DT = -C * A⁻¹ * B) {W : Chan → Matrix Cell Cell ℝ}
    {U : Matrix Cell Cell ℝ} (hU : IsUnit U) {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (hex : ∃ k : Cell, (1 - Matrix.diagonal (fun i ↦ lam i k) * DT).det < 0) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian W A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian W A B C).IsHurwitzStable := by
  obtain ⟨k, hk⟩ := hex
  obtain ⟨⟨μ, hμ_pos, hμ_root⟩, hnot_k⟩ :=
    exists_pos_real_root_modePencil_of_det_one_sub_neg hA hDT hk
  refine ⟨⟨μ, hμ_pos,
    (isRoot_charpoly_globalJacobian_iff hU hdiag A B C μ).mpr ⟨k, hμ_root⟩⟩, fun hH ↦ ?_⟩
  exact hnot_k ((isHurwitzStable_globalJacobian_iff_of_simultaneous_diag hU hdiag A B C).mp hH k)

/-- **MIMO HSS eigenvalue-product instability criterion**: under Hurwitz intracellular Jacobian
`A`, `DT = -C * A⁻¹ * B`, and simultaneous diagonalization of `W`, if the product `∏ (1 - μ)` over
the eigenvalues `μ` of `diagonal (lam · k) * DT` is negative for some mode `k : Cell`, then
`globalJacobian W A B C` has a strictly positive real characteristic root and is not Hurwitz
stable. -/
theorem exists_pos_eigenvalue_globalJacobian_of_prod_roots_neg {A : Matrix State State ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ}
    {DT : Matrix Chan Chan ℝ} (hDT : DT = -C * A⁻¹ * B) {W : Chan → Matrix Cell Cell ℝ}
    {U : Matrix Cell Cell ℝ} (hU : IsUnit U) {lam : Chan → Cell → ℝ}
    (hdiag : ∀ i : Chan, U⁻¹ * W i * U = Matrix.diagonal (lam i))
    (hex : ∃ k : Cell,
      ((((Matrix.diagonal (fun i ↦ lam i k) * DT).map (algebraMap ℝ ℂ)).charpoly.roots.map
        fun μ : ℂ ↦ 1 - μ).prod).re < 0) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian W A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian W A B C).IsHurwitzStable := by
  obtain ⟨k, hk⟩ := hex
  refine exists_pos_eigenvalue_globalJacobian_of_det_one_sub_neg hA hDT hU hdiag ⟨k, ?_⟩
  rwa [det_one_sub_eq_re_prod_complex_roots (Matrix.diagonal (fun i ↦ lam i k) * DT)]

end EigenvalueProductAndMIMOInstability

/-! ### 5. Joint-eigenvector Kronecker lift and SISO / DIDO instability corollaries -/

section CorollariesSISOAndDIDO

private lemma isRoot_charpoly_iff_exists_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (μ : ℝ) : M.charpoly.IsRoot μ ↔ ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff,
    ← Matrix.mulVec_injective_iff_isUnit]
  let L : (n → ℝ) →ₗ[ℝ] (n → ℝ) := (algebraMap ℝ (Matrix n n ℝ) μ - M).mulVecLin
  change ¬ Function.Injective L ↔ _; rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; push Not
  refine exists_congr fun v ↦ ⟨fun ⟨hL, hv⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hMv⟩ ↦ ⟨?_, hv⟩⟩
  · have hsub : μ • v - M *ᵥ v = 0 := by
      simpa [L, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec] using hL
    exact (sub_eq_zero.mp hsub).symm
  · change (algebraMap ℝ (Matrix n n ℝ) μ - M) *ᵥ v = 0
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hMv, sub_self]

private lemma globalJacobian_mulVec_kronecker {Cell State Chan : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype State] [Fintype Chan] [DecidableEq Chan]
    {W : Chan → Matrix Cell Cell ℝ} {v : Cell → ℝ} {μW : Chan → ℝ}
    (hv : ∀ i : Chan, W i *ᵥ v = μW i • v) (A : Matrix State State ℝ)
    (B : Matrix State Chan ℝ) (C : Matrix Chan State ℝ) (w : State → ℝ) :
    globalJacobian W A B C *ᵥ (fun p : Cell × State ↦ v p.1 * w p.2) =
      fun p : Cell × State ↦ v p.1 * (modePencil A B C (Matrix.diagonal μW) *ᵥ w) p.2 := by
  ext ⟨c, s⟩
  rw [globalJacobian_mulVec_apply, modePencil_def, Matrix.add_mulVec, Pi.add_apply, mul_add]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  · have hC : ∀ (k : Cell) (i : Chan), (C *ᵥ fun t ↦ v k * w t) i = v k * (C *ᵥ w) i :=
      fun k i ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hWv : ∀ i : Chan, (∑ k : Cell, W i c k * v k) = μW i * v c := fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using congr_fun (hv i) c
    have hrhs : ((B * Matrix.diagonal μW * C) *ᵥ w) s =
        ∑ i : Chan, B s i * μW i * (C *ᵥ w) i := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (∑ i : Chan, B s i * (Matrix.diagonal μW *ᵥ (C *ᵥ w)) i) = _
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal]; ring
    simp_rw [hC, ← mul_assoc, ← Finset.sum_mul, hWv]
    rw [hrhs, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Common-eigenvector MIMO instability**: if `v ≠ 0` is a joint eigenvector of `W` with
eigenvalues `μW : Chan → ℝ` (`∀ i, W i *ᵥ v = μW i • v`) and `(1 - diagonal μW * DT).det < 0`
(with `A` Hurwitz stable and `DT = -C * A⁻¹ * B`), then `globalJacobian W A B C` has a strictly
positive real characteristic root and is not Hurwitz stable. -/
theorem exists_pos_eigenvalue_globalJacobian_of_common_eigenvector {Cell State Chan : Type*}
    [Fintype Cell] [DecidableEq Cell] [Fintype State] [DecidableEq State] [Fintype Chan]
    [DecidableEq Chan] {A : Matrix State State ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix State Chan ℝ} {C : Matrix Chan State ℝ} {DT : Matrix Chan Chan ℝ}
    (hDT : DT = -C * A⁻¹ * B) {W : Chan → Matrix Cell Cell ℝ} {v : Cell → ℝ} (hv0 : v ≠ 0)
    {μW : Chan → ℝ} (hv : ∀ i : Chan, W i *ᵥ v = μW i • v)
    (hdet : (1 - Matrix.diagonal μW * DT).det < 0) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian W A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian W A B C).IsHurwitzStable := by
  obtain ⟨⟨μ, hμ_pos, hμ_root⟩, _⟩ :=
    exists_pos_real_root_modePencil_of_det_one_sub_neg hA hDT hdet
  obtain ⟨w, hw0, hw⟩ := (isRoot_charpoly_iff_exists_eigenvector _ μ).mp hμ_root
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hv0; obtain ⟨s, hs⟩ := Function.ne_iff.mp hw0
  let u : Cell × State → ℝ := fun p ↦ v p.1 * w p.2
  have hu0 : u ≠ 0 := fun h ↦ mul_ne_zero hc hs (congr_fun h (c, s))
  have hu_eig : globalJacobian W A B C *ᵥ u = μ • u := by
    rw [globalJacobian_mulVec_kronecker hv A B C w, hw]; ext ⟨c', s'⟩; simp [u, mul_left_comm]
  have hrootJ := (isRoot_charpoly_iff_exists_eigenvector _ μ).mpr ⟨u, hu0, hu_eig⟩
  refine ⟨⟨μ, hμ_pos, hrootJ⟩, fun hH ↦ ?_⟩
  have hneg := Matrix.isHurwitzStable_iff.mp hH (μ : ℂ) (aeval_complex_of_isRoot_real hrootJ)
  simp only [Complex.ofReal_re] at hneg; exact lt_asymm hμ_pos hneg

/-- For a `1 × 1` matrix `M : Matrix (Fin 1) (Fin 1) ℝ`, `(1 - M).det = 1 - M 0 0`. -/
theorem det_one_sub_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : (1 - M).det = 1 - M 0 0 := by
  rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq]

/-- **SISO HSS instability (`Chan = Fin 1`)**: if `A` is Hurwitz stable, `DT = -C * A⁻¹ * B`,
`μ_W` is a real characteristic root of `W₀`, and `1 < μ_W * DT 0 0`, then
`globalJacobian ![W₀] A B C` has a strictly positive real characteristic root and is not Hurwitz
stable. -/
theorem siso_instability_of_one_lt_mul {Cell State : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype State] [DecidableEq State] {A : Matrix State State ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix State (Fin 1) ℝ} {C : Matrix (Fin 1) State ℝ} {DT : Matrix (Fin 1) (Fin 1) ℝ}
    (hDT : DT = -C * A⁻¹ * B) {W₀ : Matrix Cell Cell ℝ} {μ_W : ℝ}
    (hroot : W₀.charpoly.IsRoot μ_W) (hineq : 1 < μ_W * DT 0 0) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian ![W₀] A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian ![W₀] A B C).IsHurwitzStable := by
  obtain ⟨v, hv0, hv⟩ := (isRoot_charpoly_iff_exists_eigenvector W₀ μ_W).mp hroot
  refine exists_pos_eigenvalue_globalJacobian_of_common_eigenvector hA hDT hv0
    (μW := ![μ_W]) (fun i ↦ by fin_cases i; simpa using hv) ?_
  rw [det_one_sub_fin_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero]; linarith

/-- For a `2 × 2` matrix `M : Matrix (Fin 2) (Fin 2) ℝ`, `(1 - M).det = 1 - M.trace + M.det`. -/
theorem det_one_sub_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 - M).det = 1 - M.trace + M.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
    Fin.isValue, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; ring

/-- **DIDO HSS instability (`Chan = Fin 2`, simultaneous diagonalization form)**: if `W₁, W₂` are
simultaneously diagonalized by `U` with eigenvalues `lam₁, lam₂`, `A` is Hurwitz stable,
`DT = -C * A⁻¹ * B`, and `1 < (diagonal ![lam₁ k, lam₂ k] * DT).trace -
(diagonal ![lam₁ k, lam₂ k] * DT).det` for some mode `k : Cell`, then
`globalJacobian ![W₁, W₂] A B C` has a positive real characteristic root and is not Hurwitz
stable. -/
theorem dido_instability_of_one_lt_trace_sub_det {Cell State : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype State] [DecidableEq State] {A : Matrix State State ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix State (Fin 2) ℝ} {C : Matrix (Fin 2) State ℝ}
    {DT : Matrix (Fin 2) (Fin 2) ℝ} (hDT : DT = -C * A⁻¹ * B) {W₁ W₂ U : Matrix Cell Cell ℝ}
    (hU : IsUnit U) {lam₁ lam₂ : Cell → ℝ} (hdiag₁ : U⁻¹ * W₁ * U = Matrix.diagonal lam₁)
    (hdiag₂ : U⁻¹ * W₂ * U = Matrix.diagonal lam₂)
    (hineq : ∃ k : Cell, 1 < (Matrix.diagonal ![lam₁ k, lam₂ k] * DT).trace -
      (Matrix.diagonal ![lam₁ k, lam₂ k] * DT).det) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian ![W₁, W₂] A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian ![W₁, W₂] A B C).IsHurwitzStable := by
  let lam : Fin 2 → Cell → ℝ := ![lam₁, lam₂]
  have hdiag : ∀ i : Fin 2, U⁻¹ * ![W₁, W₂] i * U = Matrix.diagonal (lam i) := fun i ↦ by
    fin_cases i; exacts [hdiag₁, hdiag₂]
  obtain ⟨k, hk⟩ := hineq
  have hlam_eq : (fun i : Fin 2 ↦ lam i k) = ![lam₁ k, lam₂ k] := by ext i; fin_cases i <;> rfl
  refine exists_pos_eigenvalue_globalJacobian_of_det_one_sub_neg hA hDT hU hdiag ⟨k, ?_⟩
  rw [hlam_eq, det_one_sub_fin_two]; linarith

/-- **DIDO HSS instability (`Chan = Fin 2`, common eigenvector form)**: if `v ≠ 0` satisfies
`W₁ *ᵥ v = μ₁ • v` and `W₂ *ᵥ v = μ₂ • v`, `A` is Hurwitz stable, `DT = -C * A⁻¹ * B`, and
`1 < (diagonal ![μ₁, μ₂] * DT).trace - (diagonal ![μ₁, μ₂] * DT).det`, then
`globalJacobian ![W₁, W₂] A B C` has a strictly positive real characteristic root and is not
Hurwitz stable. -/
theorem dido_instability_of_common_eigenvector {Cell State : Type*} [Fintype Cell]
    [DecidableEq Cell] [Fintype State] [DecidableEq State] {A : Matrix State State ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix State (Fin 2) ℝ} {C : Matrix (Fin 2) State ℝ}
    {DT : Matrix (Fin 2) (Fin 2) ℝ} (hDT : DT = -C * A⁻¹ * B) {W₁ W₂ : Matrix Cell Cell ℝ}
    {v : Cell → ℝ} (hv0 : v ≠ 0) {μ₁ μ₂ : ℝ} (hv₁ : W₁ *ᵥ v = μ₁ • v) (hv₂ : W₂ *ᵥ v = μ₂ • v)
    (hineq : 1 < (Matrix.diagonal ![μ₁, μ₂] * DT).trace -
      (Matrix.diagonal ![μ₁, μ₂] * DT).det) :
    (∃ μ : ℝ, 0 < μ ∧ (globalJacobian ![W₁, W₂] A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian ![W₁, W₂] A B C).IsHurwitzStable := by
  refine exists_pos_eigenvalue_globalJacobian_of_common_eigenvector hA hDT hv0
    (μW := ![μ₁, μ₂]) (fun i ↦ by fin_cases i <;> assumption) ?_
  rw [det_one_sub_fin_two]; linarith

end CorollariesSISOAndDIDO

/-! ### 6. Intended-domain sanity witness for connectivity-driven DIDO instability -/

section SanityWitness

private lemma isConnectivityMatrix_two_circulant {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsConnectivityMatrix (Matrix.of ![![1 - p, p], ![p, 1 - p]]) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 - p, p], ![p, 1 - p]]
  have hpos : ∀ i j : Fin 2, 0 < W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [W] <;> linarith
  rw [isConnectivityMatrix_iff]
  refine ⟨⟨fun i j ↦ (hpos i j).le, ?_⟩, ?_, fun i j ↦ (hpos i j).le, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · let := Matrix.toQuiver W; rw [Quiver.isSStronglyConnected_iff]; intro u v
    exact ⟨Quiver.Path.nil.cons (PLift.up (hpos u v)), by
      rw [Quiver.Path.length_cons, Quiver.Path.length_nil]; omega⟩

/-- **Non-degenerate intended-domain sanity witness**: on `Cell = Fin 2`, `State = Fin 2`,
`Chan = Fin 2`, there exist distinct commuting non-diagonal connectivity matrices `W₁, W₂`
(`IsConnectivityMatrix`), Hurwitz-stable `A` and homogeneous mode `modePencil A B C 1`, and
simultaneous orthogonal eigenvalues satisfying `1 < trace(Λ * DT) - det(Λ * DT)`. -/
theorem exists_dido_connectivity_instability_witness :
    ∃ (W₁ W₂ A B C DT U : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : Fin 2 → ℝ),
      IsConnectivityMatrix W₁ ∧ IsConnectivityMatrix W₂ ∧ W₁ ≠ W₂ ∧ W₁ 0 1 ≠ 0 ∧
      Commute W₁ W₂ ∧ U ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ IsUnit U ∧
      U⁻¹ * W₁ * U = Matrix.diagonal lam₁ ∧ U⁻¹ * W₂ * U = Matrix.diagonal lam₂ ∧
      A.IsHurwitzStable ∧ (modePencil A B C 1).IsHurwitzStable ∧ DT = -C * A⁻¹ * B ∧
      (∃ k : Fin 2, 1 < (Matrix.diagonal ![lam₁ k, lam₂ k] * DT).trace -
        (Matrix.diagonal ![lam₁ k, lam₂ k] * DT).det) ∧
      (∃ μ : ℝ, 0 < μ ∧ (globalJacobian ![W₁, W₂] A B C).charpoly.IsRoot μ) ∧
      ¬ (globalJacobian ![W₁, W₂] A B C).IsHurwitzStable := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 3 / 4], ![3 / 4, 1 / 4]]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 5, 4 / 5], ![4 / 5, 1 / 5]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1; let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3, 1], ![1, -1]]
  have hW₁ : IsConnectivityMatrix W₁ :=
    (show W₁ = Matrix.of ![![1 - 3 / 4, 3 / 4], ![3 / 4, 1 - 3 / 4]] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [W₁]) ▸
      isConnectivityMatrix_two_circulant (p := 3 / 4) (by norm_num) (by norm_num)
  have hW₂ : IsConnectivityMatrix W₂ :=
    (show W₂ = Matrix.of ![![1 - 4 / 5, 4 / 5], ![4 / 5, 1 - 4 / 5]] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [W₂]) ▸
      isConnectivityMatrix_two_circulant (p := 4 / 5) (by norm_num) (by norm_num)
  have hcomm_pair : Commute W₁ W₂ := by
    rw [Commute, SemiconjBy]; ext i j
    fin_cases i <;> fin_cases j <;> simp [W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨U, lam, hU_orth, hU_unit, _, hdiag, _, hrange⟩ :=
    Matrix.IsSymm.exists_orthogonal_simultaneous_diag (W := ![W₁, W₂])
      (fun i ↦ by fin_cases i; exacts [(isConnectivityMatrix_iff.mp hW₁).2.1,
        (isConnectivityMatrix_iff.mp hW₂).2.1])
      (fun i j ↦ by fin_cases i <;> fin_cases j; exacts [Commute.refl W₁, hcomm_pair,
        hcomm_pair.symm, Commute.refl W₂])
  have hdiag₁ : U⁻¹ * W₁ * U = Matrix.diagonal (lam 0) := hdiag 0
  have hdiag₂ : U⁻¹ * W₂ * U = Matrix.diagonal (lam 1) := hdiag 1
  have hrel : (15 : ℝ) • W₂ = (16 : ℝ) • W₁ - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [W₁, W₂]
  have hinv_mul : U⁻¹ * U = 1 :=
    Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit)
  have hlam_rel : ∀ k : Fin 2, 15 * lam 1 k = 16 * lam 0 k - 1 := fun k ↦ by
    have hconj := congrArg (fun M ↦ (U⁻¹ * M * U) k k) hrel
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hinv_mul, hdiag₁, hdiag₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul] at hconj; exact hconj
  have hmem_range : (-1 / 2 : ℝ) ∈ Set.range (lam 0) := by
    rw [← hrange 0]; change W₁.charpoly.IsRoot (-1 / 2)
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    simp only [Matrix.det_fin_two, W₁, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; norm_num
  obtain ⟨k, hk0⟩ := hmem_range
  have hk1 : lam 1 k = -3 / 5 := by linarith [hlam_rel k]
  have hA : A.IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hhom : (modePencil A B C 1).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    simp only [modePencil_def, A, B, C, Matrix.mul_one, Matrix.one_mul, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; norm_num
  have hDT : C = -C * A⁻¹ * B := by
    have hinvA : A⁻¹ = -1 := Matrix.inv_eq_right_inv (by simp [A]); simp [A, B, C, hinvA]
  have hineq_k : 1 < (Matrix.diagonal ![lam 0 k, lam 1 k] * C).trace -
      (Matrix.diagonal ![lam 0 k, lam 1 k] * C).det := by
    rw [hk0, hk1]
    simp only [C, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]; norm_num
  obtain ⟨hpos_root, hnot_stab⟩ :=
    dido_instability_of_one_lt_trace_sub_det hA hDT hU_unit hdiag₁ hdiag₂ ⟨k, hineq_k⟩
  refine ⟨W₁, W₂, A, B, C, C, U, lam 0, lam 1, hW₁, hW₂, ?_, by norm_num [W₁], hcomm_pair,
    hU_orth, hU_unit, hdiag₁, hdiag₂, hA, hhom, hDT, ⟨k, hineq_k⟩, hpos_root, hnot_stab⟩
  intro h12; have h01 := congr_fun (congr_fun h12 0) 1; norm_num [W₁, W₂] at h01

end SanityWitness

end Papers.arxiv_2209_06753
