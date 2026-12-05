module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.Model
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Controller Backstepping Kernels `φ(x)`, `k(x, y)`, and Output-Feedback Control Law

This module formalizes the controller backstepping ODE kernel `φ(x)`, PDE kernel `k(x, y)`,
and output-feedback boundary control law `U(t)` of Section 4 (, equations
`\eqref{eqn:controller}`–`\eqref{N1}`) of `arXiv:2203.16733` ("Neuron Growth Output-Feedback
Control by PDE Backstepping" by Cenk Demir, Shumon Koga, and Miroslav Krstic).

The Volterra resolvent `q(x, y)` and inverse ODE kernel `φ_inv(ξ)` (`\eqref{bkst-back}`) are
developed in `Papers.arxiv_2203_16733.ControllerResolvent`.

All results are proved under standard Lean axioms.

## Main declarations

* `controllerMatN1`, `controllerInitRow`, `controllerPhi`, `contDiff_controllerPhi`,
  `controllerPhi_zero`, `deriv_controllerPhi_zero`, `controllerPhi_ode`: `4 × 4` companion matrix
  `N₁`, matrix-exponential ODE kernel `φ(x)`, `C²` regularity, initial conditions, and second-order
  matrix ODE.
* `controllerMatN1Corrected`, `controllerPhiCorrected`, `contDiff_controllerPhiCorrected`,
  `controllerPhiCorrected_zero`, `deriv_controllerPhiCorrected_zero`, `controllerPhiCorrected_ode`:
  sign-corrected companion matrix (`-(1 / D) B Hᵀ` in the bottom-right block) and its ODE kernel.
* `controllerKernelK`, `controllerKernelKCorrected`, `contDiff_controllerKernelK`,
  `contDiff_controllerKernelKCorrected`, `controllerKernelK_diag`,
  `controllerKernelKCorrected_diag`, `partialFst_controllerKernelK`,
  `partialFst_controllerKernelKCorrected`, `partialSnd_controllerKernelK`,
  `partialSnd_controllerKernelKCorrected`: translation-invariant controller backstepping kernel
  `k(x, y) = -(1 / D) φ(x - y) ⬝ B`, diagonal condition `k(x, x) = β / D`, and spatial partial
  derivatives.
* `outputFeedbackControl`, `outputFeedbackControlCorrected`: output-feedback boundary control law
  `U(t)` (`\eqref{eqn:controller}`) and its sign-corrected companion-matrix counterpart.

## Source correspondence

* `BIB_CDC21.tex` (Section 4, Subsection 4.1):
  –.

## Source discrepancy notes

* In `\eqref{N1}`, the bottom-right `2 × 2` block of the companion matrix `N₁` is written
  `\frac{1}{D}(B H^\top + a I)`. Evaluating `ŵ_t - (D ŵ_{xx} - a ŵ_x - g ŵ)` with
  `k(x, y) = -\frac{1}{D} \phi(x - y)^\top B` yields `(D k_y + a k) H^\top =
  (\phi' - \frac{a}{D} \phi)^\top B H^\top`, which requires `-\frac{1}{D} B H^\top` in the
  bottom-right block (`controllerMatN1Corrected`). We formalize both `\eqref{N1}` verbatim
  (`controllerMatN1`, `controllerPhi`, `controllerKernelK`, `outputFeedbackControl`) and the
  sign-corrected companion matrix (`controllerMatN1Corrected`, `controllerPhiCorrected`,
  `controllerKernelKCorrected`, `outputFeedbackControlCorrected`).
-/

@[expose] public section

namespace Papers.arxiv_2203_16733

open Filter Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Controller Companion Matrix `N₁` and Kernel `φ(x)` -/

section CompanionMatrixAndPhi

private def blockCompanionMat (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then 0 else A₁₂ ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then (if i.val - 2 = j.val then 1 else 0)
      else A₂₂ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

private lemma blockCompanionMat_mulVec_castAdd (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 4 → ℝ) (i : Fin 2) :
    (blockCompanionMat A₁₂ A₂₂ *ᵥ v) (Fin.castAdd 2 i) =
      (A₁₂ *ᵥ fun j ↦ v (Fin.natAdd 2 j)) i := by
  fin_cases i <;> simp [blockCompanionMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_two]

private lemma blockCompanionMat_mulVec_natAdd (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 4 → ℝ) (i : Fin 2) :
    (blockCompanionMat A₁₂ A₂₂ *ᵥ v) (Fin.natAdd 2 i) =
      v (Fin.castAdd 2 i) + (A₂₂ *ᵥ fun j ↦ v (Fin.natAdd 2 j)) i := by
  fin_cases i <;> simp [blockCompanionMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_two] <;> ring

private lemma fin_castAdd_ne_natAdd (j i : Fin 2) : Fin.castAdd 2 j ≠ Fin.natAdd 2 i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma blockCompanionMat_mulVec_single_castAdd (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin 2) :
    blockCompanionMat A₁₂ A₂₂ *ᵥ Pi.single (Fin.castAdd 2 i) (1 : ℝ) =
      Pi.single (Fin.natAdd 2 i) (1 : ℝ) := by
  ext k
  fin_cases k <;> fin_cases i <;>
    simp [blockCompanionMat, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma blockCompanionMat_mulVec_single_natAdd_castAdd (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    (blockCompanionMat A₁₂ A₂₂ *ᵥ Pi.single (Fin.natAdd 2 i) (1 : ℝ)) (Fin.castAdd 2 j) =
      (A₁₂ *ᵥ Pi.single i (1 : ℝ)) j := by
  rw [blockCompanionMat_mulVec_castAdd]
  congr 1
  ext m
  by_cases hmi : m = i
  · subst hmi; simp
  · have hne : Fin.natAdd 2 m ≠ Fin.natAdd 2 i := fun h ↦ hmi (Fin.natAdd_injective 2 2 h)
    rw [Pi.single_eq_of_ne (M := fun _ : Fin 4 ↦ ℝ) hne,
      Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ ℝ) hmi]

private lemma blockCompanionMat_mulVec_single_natAdd_natAdd (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    (blockCompanionMat A₁₂ A₂₂ *ᵥ Pi.single (Fin.natAdd 2 i) (1 : ℝ)) (Fin.natAdd 2 j) =
      (A₂₂ *ᵥ Pi.single i (1 : ℝ)) j := by
  rw [blockCompanionMat_mulVec_natAdd]
  have h0 : (Pi.single (Fin.natAdd 2 i) (1 : ℝ)) (Fin.castAdd 2 j) = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin 4 ↦ ℝ) (fin_castAdd_ne_natAdd j i) _
  rw [h0, zero_add]
  congr 1
  ext m
  by_cases hmi : m = i
  · subst hmi; simp
  · have hne : Fin.natAdd 2 m ≠ Fin.natAdd 2 i := fun h ↦ hmi (Fin.natAdd_injective 2 2 h)
    rw [Pi.single_eq_of_ne (M := fun _ : Fin 4 ↦ ℝ) hne,
      Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ ℝ) hmi]

private noncomputable def matExpLin (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  NormedSpace.exp (x • LinearMap.toContinuousLinearMap M.mulVecLin)

private lemma hasDerivAt_matExpLin (M : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    HasDerivAt (matExpLin M)
      (matExpLin M x * LinearMap.toContinuousLinearMap M.mulVecLin) x :=
  hasDerivAt_exp_smul_const (LinearMap.toContinuousLinearMap M.mulVecLin) x

private lemma hasDerivAt_matExpLin_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (fun u ↦ matExpLin M u v) (matExpLin M x (M *ᵥ v)) x := by
  have h := (ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) v).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_matExpLin M x)
  simpa [Function.comp_def, mul_apply_eq_comp] using h

private lemma contDiff_matExpLin (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ n : ℕ, ContDiff ℝ n (matExpLin M)
  | 0 => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_matExpLin M x).continuousAt)
  | n + 1 => by
    change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (matExpLin M)
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_matExpLin M x).differentiableAt, by simp, ?_⟩
    have heq : deriv (matExpLin M) =
        fun x ↦ matExpLin M x * LinearMap.toContinuousLinearMap M.mulVecLin :=
      funext fun x ↦ (hasDerivAt_matExpLin M x).deriv
    rw [heq]
    exact (contDiff_matExpLin M n).mul contDiff_const

/-- Companion matrix `N₁ ∈ ℝ^{4 × 4}` from `\eqref{N1}`. -/
noncomputable def controllerMatN1 (p : AxonParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A₁₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p))
  let A₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / p.D) • (Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)
  fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then 0 else A₁₂ ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then (if i.val - 2 = j.val then 1 else 0)
      else A₂₂ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

/-- Sign-corrected companion matrix matching the exact backstepping kernel PDE/ODE coupling
(`-\frac{1}{D} B H^\top` in the bottom-right `2 × 2` block). -/
noncomputable def controllerMatN1Corrected (p : AxonParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A₁₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p))
  let A₂₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / p.D) • (-Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)
  fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then 0 else A₁₂ ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then (if i.val - 2 = j.val then 1 else 0)
      else A₂₂ ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

private lemma controllerMatN1_eq_blockCompanion (p : AxonParams) :
    controllerMatN1 p =
      blockCompanionMat
        ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
        ((1 / p.D) • (Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) := by
  rfl

private lemma controllerMatN1Corrected_eq_blockCompanion (p : AxonParams) :
    controllerMatN1Corrected p =
      blockCompanionMat
        ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
        ((1 / p.D) • (-Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) := by
  rfl

/-- Initial row vector `[Hᵀ, Kᵀ - (1 / D) Hᵀ B Hᵀ]` in `ℝ⁴` from `\eqref{eqn:controller}`. -/
noncomputable def controllerInitRow (p : AxonParams) (k₁ k₂ : ℝ) : Fin 4 → ℝ :=
  fun k ↦ match finSumFinEquiv.symm k with
    | Sum.inl i => plantH p i
    | Sum.inr i =>
      controllerGainVec k₁ k₂ i - (1 / p.D) * dotProduct (plantH p) (plantB p) * plantH p i

@[simp, grind =]
theorem controllerInitRow_apply_castAdd (p : AxonParams) (k₁ k₂ : ℝ) (i : Fin 2) :
    controllerInitRow p k₁ k₂ (Fin.castAdd 2 i) = plantH p i := by
  have h : finSumFinEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  rw [controllerInitRow, h]

theorem controllerInitRow_apply_natAdd (p : AxonParams) (k₁ k₂ : ℝ) (i : Fin 2) :
    controllerInitRow p k₁ k₂ (Fin.natAdd 2 i) =
      controllerGainVec k₁ k₂ i - (1 / p.D) * dotProduct (plantH p) (plantB p) * plantH p i := by
  have h : finSumFinEquiv.symm (Fin.natAdd 2 i) = Sum.inr i :=
    finSumFinEquiv.symm_apply_apply (Sum.inr i)
  rw [controllerInitRow, h]

private lemma hasDerivAt_fin2 {f : ℝ → Fin 2 → ℝ} {f' : Fin 2 → ℝ} {x : ℝ}
    (h0 : HasDerivAt (fun t ↦ f t 0) (f' 0) x) (h1 : HasDerivAt (fun t ↦ f t 1) (f' 1) x) :
    HasDerivAt f f' x := by
  have heq : f = fun t ↦ f t 0 • Pi.single 0 1 + f t 1 • Pi.single 1 1 := by
    ext t i; fin_cases i <;> simp
  have heq' : f' = f' 0 • Pi.single 0 1 + f' 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [heq, heq']
  exact (h0.smul_const _).add (h1.smul_const _)

private noncomputable def companionPhi (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ) : Fin 2 → ℝ :=
  fun i ↦ dotProduct R (matExpLin (blockCompanionMat A₁₂ A₂₂) x (Pi.single (Fin.castAdd 2 i) 1))

private noncomputable def companionPhiDeriv (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ) : Fin 2 → ℝ :=
  fun i ↦ dotProduct R (matExpLin (blockCompanionMat A₁₂ A₂₂) x (Pi.single (Fin.natAdd 2 i) 1))

private lemma hasDerivAt_companionPhi_coord (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ) (i : Fin 2) :
    HasDerivAt (fun u ↦ companionPhi R A₁₂ A₂₂ u i) (companionPhiDeriv R A₁₂ A₂₂ x i) x := by
  set M := blockCompanionMat A₁₂ A₂₂
  have h1 := hasDerivAt_matExpLin_apply M (Pi.single (Fin.castAdd 2 i) 1) x
  have hd : HasDerivAt (fun u ↦ dotProduct R (matExpLin M u (Pi.single (Fin.castAdd 2 i) 1)))
      (dotProduct R (matExpLin M x (M *ᵥ Pi.single (Fin.castAdd 2 i) 1))) x := by
    simp only [dotProduct, Fin.sum_univ_four]
    have hc : ∀ k : Fin 4, HasDerivAt (fun u ↦ matExpLin M u (Pi.single (Fin.castAdd 2 i) 1) k)
        (matExpLin M x (M *ᵥ Pi.single (Fin.castAdd 2 i) 1) k) x := fun k ↦ by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
          x h1
    exact ((((hc 0).const_mul (R 0)).add ((hc 1).const_mul (R 1))).add
      ((hc 2).const_mul (R 2))).add ((hc 3).const_mul (R 3))
  refine hd.congr_deriv ?_
  dsimp [companionPhiDeriv, M]
  rw [blockCompanionMat_mulVec_single_castAdd]

private lemma hasDerivAt_companionPhi (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ) :
    HasDerivAt (companionPhi R A₁₂ A₂₂) (companionPhiDeriv R A₁₂ A₂₂ x) x :=
  hasDerivAt_fin2 (hasDerivAt_companionPhi_coord R A₁₂ A₂₂ x 0)
    (hasDerivAt_companionPhi_coord R A₁₂ A₂₂ x 1)

private lemma hasDerivAt_companionPhiDeriv_coord (R : Fin 4 → ℝ)
    (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) (i : Fin 2) :
    HasDerivAt (fun u ↦ companionPhiDeriv R A₁₂ A₂₂ u i)
      (dotProduct (companionPhi R A₁₂ A₂₂ x) (A₁₂ *ᵥ Pi.single i 1) +
        dotProduct (companionPhiDeriv R A₁₂ A₂₂ x) (A₂₂ *ᵥ Pi.single i 1)) x := by
  set M := blockCompanionMat A₁₂ A₂₂
  have h1 := hasDerivAt_matExpLin_apply M (Pi.single (Fin.natAdd 2 i) 1) x
  have hd : HasDerivAt (fun u ↦ dotProduct R (matExpLin M u (Pi.single (Fin.natAdd 2 i) 1)))
      (dotProduct R (matExpLin M x (M *ᵥ Pi.single (Fin.natAdd 2 i) 1))) x := by
    simp only [dotProduct, Fin.sum_univ_four]
    have hc : ∀ k : Fin 4, HasDerivAt (fun u ↦ matExpLin M u (Pi.single (Fin.natAdd 2 i) 1) k)
        (matExpLin M x (M *ᵥ Pi.single (Fin.natAdd 2 i) 1) k) x := fun k ↦ by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt
          x h1
    exact ((((hc 0).const_mul (R 0)).add ((hc 1).const_mul (R 1))).add
      ((hc 2).const_mul (R 2))).add ((hc 3).const_mul (R 3))
  refine hd.congr_deriv ?_
  set v : Fin 4 → ℝ := M *ᵥ Pi.single (Fin.natAdd 2 i) 1
  have hv_decomp : v =
      (∑ j : Fin 2, v (Fin.castAdd 2 j) • Pi.single (Fin.castAdd 2 j) (1 : ℝ)) +
      (∑ j : Fin 2, v (Fin.natAdd 2 j) • Pi.single (Fin.natAdd 2 j) (1 : ℝ)) := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_two]
  have hlin : dotProduct R (matExpLin M x v) =
      (∑ j : Fin 2, v (Fin.castAdd 2 j) * companionPhi R A₁₂ A₂₂ x j) +
      (∑ j : Fin 2, v (Fin.natAdd 2 j) * companionPhiDeriv R A₁₂ A₂₂ x j) := by
    have hv_eq : matExpLin M x v =
        (∑ j : Fin 2, v (Fin.castAdd 2 j) • matExpLin M x (Pi.single (Fin.castAdd 2 j) 1)) +
        (∑ j : Fin 2, v (Fin.natAdd 2 j) • matExpLin M x (Pi.single (Fin.natAdd 2 j) 1)) := by
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    rw [hv_eq, dotProduct_add, dotProduct_sum, dotProduct_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
      rw [dotProduct_smul, smul_eq_mul]; rfl
  rw [hlin]
  simp only [dotProduct, Fin.sum_univ_two]
  have hc0 : v (Fin.castAdd (2 : ℕ) (0 : Fin 2)) = (A₁₂ *ᵥ Pi.single i 1) 0 := by
    dsimp [v]; exact blockCompanionMat_mulVec_single_natAdd_castAdd A₁₂ A₂₂ i 0
  have hc1 : v (Fin.castAdd (2 : ℕ) (1 : Fin 2)) = (A₁₂ *ᵥ Pi.single i 1) 1 := by
    dsimp [v]; exact blockCompanionMat_mulVec_single_natAdd_castAdd A₁₂ A₂₂ i 1
  have hn0 : v (Fin.natAdd (2 : ℕ) (0 : Fin 2)) = (A₂₂ *ᵥ Pi.single i 1) 0 := by
    dsimp [v]; exact blockCompanionMat_mulVec_single_natAdd_natAdd A₁₂ A₂₂ i 0
  have hn1 : v (Fin.natAdd (2 : ℕ) (1 : Fin 2)) = (A₂₂ *ᵥ Pi.single i 1) 1 := by
    dsimp [v]; exact blockCompanionMat_mulVec_single_natAdd_natAdd A₁₂ A₂₂ i 1
  rw [hc0, hc1, hn0, hn1]
  ring

private lemma hasDerivAt_companionPhiDeriv (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ) :
    HasDerivAt (companionPhiDeriv R A₁₂ A₂₂)
      (fun i ↦ dotProduct (companionPhi R A₁₂ A₂₂ x) (A₁₂ *ᵥ Pi.single i 1) +
        dotProduct (companionPhiDeriv R A₁₂ A₂₂ x) (A₂₂ *ᵥ Pi.single i 1)) x :=
  hasDerivAt_fin2 (hasDerivAt_companionPhiDeriv_coord R A₁₂ A₂₂ x 0)
    (hasDerivAt_companionPhiDeriv_coord R A₁₂ A₂₂ x 1)

private lemma contDiff_companionPhi (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ 2 (companionPhi R A₁₂ A₂₂) := by
  rw [contDiff_pi]
  intro i
  set M := blockCompanionMat A₁₂ A₂₂
  have h1 : ContDiff ℝ 2 (fun x ↦ matExpLin M x (Pi.single (Fin.castAdd 2 i) 1)) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) (Pi.single (Fin.castAdd 2 i) 1)).contDiff.comp
        (contDiff_matExpLin M 2)
  have hk : ∀ k : Fin 4,
      ContDiff ℝ 2 (fun x ↦ R k * matExpLin M x (Pi.single (Fin.castAdd 2 i) 1) k) :=
    fun k ↦ contDiff_const.mul ((contDiff_pi.mp h1) k)
  simp only [companionPhi, dotProduct, Fin.sum_univ_four]
  exact (((hk 0).add (hk 1)).add (hk 2)).add (hk 3)

private lemma companionPhi_ode (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : ℝ) (X_hat : Fin 2 → ℝ) :
    dotProduct (deriv (deriv (companionPhi R A₁₂ A₂₂)) ξ) X_hat =
      dotProduct (companionPhi R A₁₂ A₂₂ ξ) (A₁₂ *ᵥ X_hat) +
        dotProduct (deriv (companionPhi R A₁₂ A₂₂) ξ) (A₂₂ *ᵥ X_hat) := by
  have hd1 : deriv (companionPhi R A₁₂ A₂₂) = companionPhiDeriv R A₁₂ A₂₂ :=
    funext fun x ↦ (hasDerivAt_companionPhi R A₁₂ A₂₂ x).deriv
  rw [hd1, (hasDerivAt_companionPhiDeriv R A₁₂ A₂₂ ξ).deriv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Controller ODE backstepping kernel `φ(x) ∈ ℝ²` from `\eqref{eqn:controller}`. -/
noncomputable def controllerPhi (p : AxonParams) (k₁ k₂ x : ℝ) : Fin 2 → ℝ :=
  fun i ↦ dotProduct (controllerInitRow p k₁ k₂)
    (NormedSpace.exp (x • LinearMap.toContinuousLinearMap (controllerMatN1 p).mulVecLin)
      (Pi.single (Fin.castAdd 2 i) 1))

/-- Sign-corrected controller ODE backstepping kernel generated by `controllerMatN1Corrected`. -/
noncomputable def controllerPhiCorrected (p : AxonParams) (k₁ k₂ x : ℝ) : Fin 2 → ℝ :=
  fun i ↦ dotProduct (controllerInitRow p k₁ k₂)
    (NormedSpace.exp (x • LinearMap.toContinuousLinearMap (controllerMatN1Corrected p).mulVecLin)
      (Pi.single (Fin.castAdd 2 i) 1))

theorem controllerPhi_def (p : AxonParams) (k₁ k₂ x : ℝ) :
    controllerPhi p k₁ k₂ x = fun i ↦ dotProduct (controllerInitRow p k₁ k₂)
      (NormedSpace.exp (x • LinearMap.toContinuousLinearMap (controllerMatN1 p).mulVecLin)
        (Pi.single (Fin.castAdd 2 i) 1)) := rfl

@[simp, grind =]
theorem controllerPhi_apply (p : AxonParams) (k₁ k₂ x : ℝ) (i : Fin 2) :
    controllerPhi p k₁ k₂ x i = dotProduct (controllerInitRow p k₁ k₂)
      (NormedSpace.exp (x • LinearMap.toContinuousLinearMap (controllerMatN1 p).mulVecLin)
        (Pi.single (Fin.castAdd 2 i) 1)) := rfl

theorem controllerPhiCorrected_def (p : AxonParams) (k₁ k₂ x : ℝ) :
    controllerPhiCorrected p k₁ k₂ x = fun i ↦ dotProduct (controllerInitRow p k₁ k₂)
      (NormedSpace.exp (x • LinearMap.toContinuousLinearMap (controllerMatN1Corrected p).mulVecLin)
        (Pi.single (Fin.castAdd 2 i) 1)) := rfl

@[simp, grind =]
theorem controllerPhiCorrected_apply (p : AxonParams) (k₁ k₂ x : ℝ) (i : Fin 2) :
    controllerPhiCorrected p k₁ k₂ x i = dotProduct (controllerInitRow p k₁ k₂)
      (NormedSpace.exp (x • LinearMap.toContinuousLinearMap (controllerMatN1Corrected p).mulVecLin)
        (Pi.single (Fin.castAdd 2 i) 1)) := rfl

private lemma controllerPhi_eq_companion (p : AxonParams) (k₁ k₂ : ℝ) :
    controllerPhi p k₁ k₂ = companionPhi (controllerInitRow p k₁ k₂)
      ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
      ((1 / p.D) • (Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) := by
  funext x i
  simp only [controllerPhi, controllerMatN1_eq_blockCompanion, companionPhi, matExpLin]

private lemma controllerPhiCorrected_eq_companion (p : AxonParams) (k₁ k₂ : ℝ) :
    controllerPhiCorrected p k₁ k₂ = companionPhi (controllerInitRow p k₁ k₂)
      ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
      ((1 / p.D) • (-Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) := by
  funext x i
  simp only [controllerPhiCorrected, controllerMatN1Corrected_eq_blockCompanion, companionPhi,
    matExpLin]

private lemma companionPhiDeriv_zero_apply (R : Fin 4 → ℝ) (A₁₂ A₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin 2) :
    companionPhiDeriv R A₁₂ A₂₂ 0 i = R (Fin.natAdd 2 i) := by
  dsimp [companionPhiDeriv, matExpLin]
  rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, dotProduct_single, mul_one]

/-- Initial condition `φ(0) = H`. -/
@[simp]
theorem controllerPhi_zero (p : AxonParams) (k₁ k₂ : ℝ) :
    controllerPhi p k₁ k₂ 0 = plantH p := by
  ext i
  simp [controllerPhi, NormedSpace.exp_zero, dotProduct_single]

/-- Initial derivative `φ'(0) = K - (1 / D)(H ⬝ B) H`. -/
@[simp]
theorem deriv_controllerPhi_zero (p : AxonParams) (k₁ k₂ : ℝ) :
    deriv (controllerPhi p k₁ k₂) 0 = fun i ↦
      controllerGainVec k₁ k₂ i - (1 / p.D) * dotProduct (plantH p) (plantB p) * plantH p i := by
  have hd : deriv (controllerPhi p k₁ k₂) 0 =
      companionPhiDeriv (controllerInitRow p k₁ k₂)
        ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
        ((1 / p.D) • (Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) 0 := by
    rw [controllerPhi_eq_companion]
    exact (hasDerivAt_companionPhi _ _ _ 0).deriv
  rw [hd]
  ext i
  rw [companionPhiDeriv_zero_apply, controllerInitRow_apply_natAdd]

/-- Global `C²` regularity of `controllerPhi p k₁ k₂`. -/
theorem contDiff_controllerPhi (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (controllerPhi p k₁ k₂) := by
  rw [controllerPhi_eq_companion]; exact contDiff_companionPhi _ _ _

/-- Second-order matrix ODE satisfied by `controllerPhi p k₁ k₂`. -/
theorem controllerPhi_ode (p : AxonParams) (k₁ k₂ ξ : ℝ) (X_hat : Fin 2 → ℝ) :
    p.D * dotProduct (deriv (deriv (controllerPhi p k₁ k₂)) ξ) X_hat -
      p.a * dotProduct (deriv (controllerPhi p k₁ k₂) ξ) X_hat -
      p.g * dotProduct (controllerPhi p k₁ k₂ ξ) X_hat =
      dotProduct (controllerPhi p k₁ k₂ ξ) (plantA p *ᵥ X_hat) +
        dotProduct (deriv (controllerPhi p k₁ k₂) ξ + (p.a / p.D) • controllerPhi p k₁ k₂ ξ)
          (plantB p) * dotProduct (plantH p) X_hat := by
  have hode := companionPhi_ode (controllerInitRow p k₁ k₂)
    ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
    ((1 / p.D) • (Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) ξ X_hat
  rw [← controllerPhi_eq_companion] at hode
  rw [hode]
  have hD : p.D ≠ 0 := p.hD.ne'
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  field_simp [hD]
  ring

/-- Initial condition `φ_corr(0) = H`. -/
@[simp]
theorem controllerPhiCorrected_zero (p : AxonParams) (k₁ k₂ : ℝ) :
    controllerPhiCorrected p k₁ k₂ 0 = plantH p := by
  ext i
  simp [controllerPhiCorrected, NormedSpace.exp_zero, dotProduct_single]

/-- Initial derivative `φ_corr'(0) = K - (1 / D)(H ⬝ B) H`. -/
@[simp]
theorem deriv_controllerPhiCorrected_zero (p : AxonParams) (k₁ k₂ : ℝ) :
    deriv (controllerPhiCorrected p k₁ k₂) 0 = fun i ↦
      controllerGainVec k₁ k₂ i - (1 / p.D) * dotProduct (plantH p) (plantB p) * plantH p i := by
  have hd : deriv (controllerPhiCorrected p k₁ k₂) 0 =
      companionPhiDeriv (controllerInitRow p k₁ k₂)
        ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
        ((1 / p.D) • (-Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) 0 := by
    rw [controllerPhiCorrected_eq_companion]
    exact (hasDerivAt_companionPhi _ _ _ 0).deriv
  rw [hd]
  ext i
  rw [companionPhiDeriv_zero_apply, controllerInitRow_apply_natAdd]

/-- Global `C²` regularity of `controllerPhiCorrected p k₁ k₂`. -/
theorem contDiff_controllerPhiCorrected (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (controllerPhiCorrected p k₁ k₂) := by
  rw [controllerPhiCorrected_eq_companion]; exact contDiff_companionPhi _ _ _

/-- Second-order matrix ODE satisfied by `controllerPhiCorrected p k₁ k₂`. -/
theorem controllerPhiCorrected_ode (p : AxonParams) (k₁ k₂ ξ : ℝ) (X_hat : Fin 2 → ℝ) :
    p.D * dotProduct (deriv (deriv (controllerPhiCorrected p k₁ k₂)) ξ) X_hat -
      p.a * dotProduct (deriv (controllerPhiCorrected p k₁ k₂) ξ) X_hat -
      p.g * dotProduct (controllerPhiCorrected p k₁ k₂ ξ) X_hat =
      dotProduct (controllerPhiCorrected p k₁ k₂ ξ) (plantA p *ᵥ X_hat) -
        dotProduct (deriv (controllerPhiCorrected p k₁ k₂) ξ -
          (p.a / p.D) • controllerPhiCorrected p k₁ k₂ ξ) (plantB p) *
          dotProduct (plantH p) X_hat := by
  have hode := companionPhi_ode (controllerInitRow p k₁ k₂)
    ((1 / p.D) • (p.g • 1 + plantA p + (p.a / p.D) • Matrix.vecMulVec (plantB p) (plantH p)))
    ((1 / p.D) • (-Matrix.vecMulVec (plantB p) (plantH p) + p.a • 1)) ξ X_hat
  rw [← controllerPhiCorrected_eq_companion] at hode
  rw [hode]
  have hD : p.D ≠ 0 := p.hD.ne'
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  field_simp [hD]
  ring

end CompanionMatrixAndPhi

/-! ### 2. Controller PDE Kernel `k(x, y)` and Output-Feedback Control Law -/

section ControllerKernelAndControl

/-- Translation-invariant controller PDE kernel `k(x, y) = -(1 / D) φ(x - y) ⬝ B`. -/
noncomputable def controllerKernelK (p : AxonParams) (k₁ k₂ x y : ℝ) : ℝ :=
  -(1 / p.D) * dotProduct (controllerPhi p k₁ k₂ (x - y)) (plantB p)

/-- Sign-corrected controller PDE kernel generated by `controllerPhiCorrected`. -/
noncomputable def controllerKernelKCorrected (p : AxonParams) (k₁ k₂ x y : ℝ) : ℝ :=
  -(1 / p.D) * dotProduct (controllerPhiCorrected p k₁ k₂ (x - y)) (plantB p)

theorem controllerKernelK_def (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelK p k₁ k₂ x y =
      -(1 / p.D) * dotProduct (controllerPhi p k₁ k₂ (x - y)) (plantB p) := rfl

@[simp, grind =]
theorem controllerKernelK_apply (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelK p k₁ k₂ x y =
      -(1 / p.D) * dotProduct (controllerPhi p k₁ k₂ (x - y)) (plantB p) := rfl

theorem controllerKernelKCorrected_def (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelKCorrected p k₁ k₂ x y =
      -(1 / p.D) * dotProduct (controllerPhiCorrected p k₁ k₂ (x - y)) (plantB p) := rfl

@[simp, grind =]
theorem controllerKernelKCorrected_apply (p : AxonParams) (k₁ k₂ x y : ℝ) :
    controllerKernelKCorrected p k₁ k₂ x y =
      -(1 / p.D) * dotProduct (controllerPhiCorrected p k₁ k₂ (x - y)) (plantB p) := rfl

private lemma dotProduct_plantH_plantB (p : AxonParams) :
    dotProduct (plantH p) (plantB p) = -p.beta := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma contDiff_shift_dotProduct_B (p : AxonParams) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (Function.uncurry fun x y ↦ -(1 / p.D) * dotProduct (φ (x - y)) (plantB p)) := by
  have hsub : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.1 - q.2) := contDiff_fst.sub contDiff_snd
  have hcomp : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ φ (q.1 - q.2)) := hφ.comp hsub
  have heq : (Function.uncurry fun x y ↦ -(1 / p.D) * dotProduct (φ (x - y)) (plantB p)) =
      fun q : ℝ × ℝ ↦ -(1 / p.D) * ∑ i : Fin 2, φ (q.1 - q.2) i * plantB p i := by
    ext ⟨x, y⟩; simp [dotProduct]
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_pi.mp hcomp i).mul contDiff_const)

/-- Global `C²(ℝ²)` regularity of `controllerKernelK`. -/
theorem contDiff_controllerKernelK (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (controllerKernelK p k₁ k₂)) :=
  contDiff_shift_dotProduct_B p (contDiff_controllerPhi p k₁ k₂)

/-- Global `C²(ℝ²)` regularity of `controllerKernelKCorrected`. -/
theorem contDiff_controllerKernelKCorrected (p : AxonParams) (k₁ k₂ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) :=
  contDiff_shift_dotProduct_B p (contDiff_controllerPhiCorrected p k₁ k₂)

/-- Diagonal evaluation `k(x, x) = β / D`. -/
theorem controllerKernelK_diag (p : AxonParams) (k₁ k₂ x : ℝ) :
    controllerKernelK p k₁ k₂ x x = p.beta / p.D := by
  rw [controllerKernelK_apply, sub_self, controllerPhi_zero, dotProduct_plantH_plantB]
  ring

/-- Diagonal evaluation `k_corr(x, x) = β / D`. -/
theorem controllerKernelKCorrected_diag (p : AxonParams) (k₁ k₂ x : ℝ) :
    controllerKernelKCorrected p k₁ k₂ x x = p.beta / p.D := by
  rw [controllerKernelKCorrected_apply, sub_self, controllerPhiCorrected_zero,
    dotProduct_plantH_plantB]
  ring

private lemma partialFst_shift_dotProduct_B (p : AxonParams) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x y : ℝ) :
    partialFst (Function.uncurry fun a b ↦ -(1 / p.D) * dotProduct (φ (a - b)) (plantB p)) (x, y) =
      -(1 / p.D) * dotProduct (deriv φ (x - y)) (plantB p) := by
  have hd : HasDerivAt (fun z ↦ φ (z - y)) (deriv φ (x - y)) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - y) 1 x := (hasDerivAt_id x).sub_const y
    have h2 : HasDerivAt φ (deriv φ (x - y)) (x - y) :=
      (hφ.differentiable (by norm_num) (x - y)).hasDerivAt
    simpa [Function.comp_def] using h2.scomp x h1
  have hdot : HasDerivAt (fun z ↦ -(1 / p.D) * dotProduct (φ (z - y)) (plantB p))
      (-(1 / p.D) * dotProduct (deriv φ (x - y)) (plantB p)) x := by
    have hc : ∀ i : Fin 2, HasDerivAt (fun z ↦ φ (z - y) i) (deriv φ (x - y) i) x := fun i ↦ by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
          x hd
    simp only [dotProduct, Fin.sum_univ_two]
    exact (((hc 0).mul_const (plantB p 0)).add ((hc 1).mul_const (plantB p 1))).const_mul _
  exact hdot.deriv

private lemma partialSnd_shift_dotProduct_B (p : AxonParams) {φ : ℝ → Fin 2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x y : ℝ) :
    partialSnd (Function.uncurry fun a b ↦ -(1 / p.D) * dotProduct (φ (a - b)) (plantB p)) (x, y) =
      -(-(1 / p.D) * dotProduct (deriv φ (x - y)) (plantB p)) := by
  have hd : HasDerivAt (fun z ↦ φ (x - z)) (-deriv φ (x - y)) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ x - z) (-1) y := HasDerivAt.const_sub x (hasDerivAt_id y)
    have h2 : HasDerivAt φ (deriv φ (x - y)) (x - y) :=
      (hφ.differentiable (by norm_num) (x - y)).hasDerivAt
    simpa [Function.comp_def] using h2.scomp y h1
  have hdot : HasDerivAt (fun z ↦ -(1 / p.D) * dotProduct (φ (x - z)) (plantB p))
      (-(-(1 / p.D) * dotProduct (deriv φ (x - y)) (plantB p))) y := by
    have hc : ∀ i : Fin 2, HasDerivAt (fun z ↦ φ (x - z) i) ((-deriv φ (x - y)) i) y :=
      fun i ↦ by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
            y hd
    have hsum : HasDerivAt (fun z ↦ ∑ i : Fin 2, φ (x - z) i * plantB p i)
        (∑ i : Fin 2, (-deriv φ (x - y)) i * plantB p i) y := by
      simp only [Fin.sum_univ_two]
      exact ((hc 0).mul_const (plantB p 0)).add ((hc 1).mul_const (plantB p 1))
    refine (hsum.const_mul (-(1 / p.D))).congr_deriv ?_
    simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    ring
  exact hdot.deriv

/-- First spatial partial derivative `∂_x k(x, y) = -(1 / D) φ'(x - y) ⬝ B`. -/
theorem partialFst_controllerKernelK (p : AxonParams) (k₁ k₂ x y : ℝ) :
    partialFst (Function.uncurry (controllerKernelK p k₁ k₂)) (x, y) =
      -(1 / p.D) * dotProduct (deriv (controllerPhi p k₁ k₂) (x - y)) (plantB p) :=
  partialFst_shift_dotProduct_B p (contDiff_controllerPhi p k₁ k₂) x y

/-- First spatial partial derivative `∂_x k_corr(x, y) = -(1 / D) φ_corr'(x - y) ⬝ B`. -/
theorem partialFst_controllerKernelKCorrected (p : AxonParams) (k₁ k₂ x y : ℝ) :
    partialFst (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) (x, y) =
      -(1 / p.D) * dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (x - y)) (plantB p) :=
  partialFst_shift_dotProduct_B p (contDiff_controllerPhiCorrected p k₁ k₂) x y

/-- Translation-invariant antisymmetry `∂_y k(x, y) = -∂_x k(x, y)`. -/
theorem partialSnd_controllerKernelK (p : AxonParams) (k₁ k₂ x y : ℝ) :
    partialSnd (Function.uncurry (controllerKernelK p k₁ k₂)) (x, y) =
      -partialFst (Function.uncurry (controllerKernelK p k₁ k₂)) (x, y) := by
  rw [partialFst_controllerKernelK]
  exact partialSnd_shift_dotProduct_B p (contDiff_controllerPhi p k₁ k₂) x y

/-- Translation-invariant antisymmetry `∂_y k_corr(x, y) = -∂_x k_corr(x, y)`. -/
theorem partialSnd_controllerKernelKCorrected (p : AxonParams) (k₁ k₂ x y : ℝ) :
    partialSnd (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) (x, y) =
      -partialFst (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) (x, y) := by
  rw [partialFst_controllerKernelKCorrected]
  exact partialSnd_shift_dotProduct_B p (contDiff_controllerPhiCorrected p k₁ k₂) x y

/-- Observer-based output-feedback boundary control law `U(t)` from `\eqref{eqn:controller}`. -/
noncomputable def outputFeedbackControl (p : AxonParams) (k₁ k₂ gamma₂ : ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
    dotProduct (deriv (controllerPhi p k₁ k₂) (-l t) - gamma₂ • controllerPhi p k₁ k₂ (-l t))
      (X_hat t) -
    (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
      dotProduct (deriv (controllerPhi p k₁ k₂) (-y) - gamma₂ • controllerPhi p k₁ k₂ (-y))
        (plantB p) * u_hat y t

/-- Sign-corrected output-feedback boundary control law generated by `controllerPhiCorrected`. -/
noncomputable def outputFeedbackControlCorrected (p : AxonParams) (k₁ k₂ gamma₂ : ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
    dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (-l t) -
      gamma₂ • controllerPhiCorrected p k₁ k₂ (-l t)) (X_hat t) -
    (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
      dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (-y) -
        gamma₂ • controllerPhiCorrected p k₁ k₂ (-y)) (plantB p) * u_hat y t

theorem outputFeedbackControl_def (p : AxonParams) (k₁ k₂ gamma₂ : ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    outputFeedbackControl p k₁ k₂ gamma₂ u_hat X_hat l t =
      ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
        dotProduct (deriv (controllerPhi p k₁ k₂) (-l t) - gamma₂ • controllerPhi p k₁ k₂ (-l t))
          (X_hat t) -
        (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
          dotProduct (deriv (controllerPhi p k₁ k₂) (-y) - gamma₂ • controllerPhi p k₁ k₂ (-y))
            (plantB p) * u_hat y t := rfl

@[simp, grind =]
theorem outputFeedbackControl_apply (p : AxonParams) (k₁ k₂ gamma₂ : ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    outputFeedbackControl p k₁ k₂ gamma₂ u_hat X_hat l t =
      ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
        dotProduct (deriv (controllerPhi p k₁ k₂) (-l t) - gamma₂ • controllerPhi p k₁ k₂ (-l t))
          (X_hat t) -
        (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
          dotProduct (deriv (controllerPhi p k₁ k₂) (-y) - gamma₂ • controllerPhi p k₁ k₂ (-y))
            (plantB p) * u_hat y t := rfl

theorem outputFeedbackControlCorrected_def (p : AxonParams) (k₁ k₂ gamma₂ : ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l t =
      ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
        dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (-l t) -
          gamma₂ • controllerPhiCorrected p k₁ k₂ (-l t)) (X_hat t) -
        (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
          dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (-y) -
            gamma₂ • controllerPhiCorrected p k₁ k₂ (-y)) (plantB p) * u_hat y t := rfl

@[simp, grind =]
theorem outputFeedbackControlCorrected_apply (p : AxonParams) (k₁ k₂ gamma₂ : ℝ)
    (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (l : ℝ → ℝ) (t : ℝ) :
    outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l t =
      ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
        dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (-l t) -
          gamma₂ • controllerPhiCorrected p k₁ k₂ (-l t)) (X_hat t) -
        (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
          dotProduct (deriv (controllerPhiCorrected p k₁ k₂) (-y) -
            gamma₂ • controllerPhiCorrected p k₁ k₂ (-y)) (plantB p) * u_hat y t := rfl

end ControllerKernelAndControl

end Papers.arxiv_2203_16733

end
