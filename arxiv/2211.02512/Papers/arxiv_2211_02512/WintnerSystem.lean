module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Tsygvintsev, "On some collinear
   configurations in the planar three-body problem", arXiv:2211.02512 (v7),
   https://arxiv.org/abs/2211.02512v7, DOI: https://doi.org/10.1088/1361-6544/ad073d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02512.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Wintner–Conley Adjugate, Riccati, and Deviatoric Systems

Wintner–Conley adjugate product $\dot X \widetilde X$, Riccati matrix $C = \dot X X^{-1}$,
second-order area ODE $\ddot \Delta_1 = \mathrm{Tr}(A)\Delta_1 + 2\Delta_2$, Frobenius angular
momentum pairing with $L$, traceless deviatoric decomposition `\eqref{form}`, and non-vacuity
witnesses for syzygies and generalised syzygies, supporting Tsygvintsev's *On some collinear
configurations in the planar three-body problem*.

## Main declarations

- `wintnerAdjMul`, `wintnerRiccatiMat`, `hasDerivAt_wintnerAdjMul`,
  `hasDerivAt_wintnerAdjMul_eq_basis`, `hasDerivWithinAt_deriv_posAreaDet`,
  `hasDerivAt_deriv_posAreaDet`, `hasDerivAt_wintnerRiccatiMat`,
  `hasDerivAt_wintnerRiccatiMat_add_trace`.
- `angularMomentumMatrixL`, `inner_angularMomentumMatrixL_wintnerForceBasis`,
  `inner_wintnerForceBasis_angularMomentumMatrixL`, `inner_wintnerAdjMul_angularMomentumMatrixL`,
  `hasDerivAt_inner_wintnerAdjMul_angularMomentumMatrixL`, `wintnerForceDevBasis`,
  `hasDerivAt_wintnerAdjMul_sub_half_trace`, `hasDerivWithinAt_wintnerAdjMul_sub_half_deriv`,
  `hasDerivAt_wintnerAdjMul_sub_half_deriv`, `diagSignMat`, `wintnerAdjMul_sub_half_trace_eq`,
  `wintnerAdjMul_sub_half_trace_eq_angularMomentumComplex`.
- Syzygy, origin-collinearity, and generalised-syzygy positive and negative witnesses.

## Source correspondence

From `arxiv29sep.tex`: `\eqref{RIC}`–`\eqref{form}`
(`\eqref{RIC}`–`\eqref{Trace2}`, `\eqref{fff1}`–`\eqref{meqs}`,
`\eqref{MMM3}`–`\eqref{finalreduced}`, `\eqref{form}`, and unlabelled $L$ and $I$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Adjugate product, Riccati equation, and second-order area ODE -/

section WintnerAdjMulAndRiccati

private lemma hasDerivAt_matrix_mul {n : Type*} [Fintype n] {M N : ℝ → Matrix n n ℝ}
    {M' N' : Matrix n n ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N t + M t * N') t :=
  hasDerivAt_matrix_iff.mpr fun i j ↦
    (HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_matrix_iff.mp hM) i k).mul
      ((hasDerivAt_matrix_iff.mp hN) k j)).congr_deriv <| by
        simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_matrix_adjugate {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s).adjugate) M'.adjugate t := by
  rw [hasDerivAt_matrix_iff] at hM ⊢; intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exacts [hM 1 1, (hM 0 1).fun_neg, (hM 1 0).fun_neg, hM 0 0]

/-- The adjugate matrix product $\dot X(t) \widetilde{X(t)}$. -/
noncomputable def wintnerAdjMul (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) * (wintnerMat m (z t)).adjugate

lemma wintnerAdjMul_def (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    wintnerAdjMul m z t =
      wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) * (wintnerMat m (z t)).adjugate := by rfl
@[simp, grind =] lemma wintnerAdjMul_apply (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    wintnerAdjMul m z t =
      wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) * (wintnerMat m (z t)).adjugate := by rfl

/-- The Wintner–Conley Riccati matrix $C(t) = \dot X(t) X(t)^{-1}$. -/
noncomputable def wintnerRiccatiMat (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) * (wintnerMat m (z t))⁻¹

lemma wintnerRiccatiMat_def (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    wintnerRiccatiMat m z t =
      wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) * (wintnerMat m (z t))⁻¹ := by rfl
@[simp, grind =] lemma wintnerRiccatiMat_apply (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    wintnerRiccatiMat m z t =
      wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) * (wintnerMat m (z t))⁻¹ := by rfl

private lemma matrix_inv_eq_inv_det_smul_adjugate (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A⁻¹ = A.det⁻¹ • A.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Factorization $\dot X(t) \widetilde{X(t)} = \Delta_1(t)\, C(t)$ when $\Delta_1(t) \ne 0$. -/
theorem wintnerAdjMul_eq_smul_wintnerRiccatiMat (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) {t : ℝ}
    (hdet : posAreaDet m (z t) ≠ 0) :
    wintnerAdjMul m z t = posAreaDet m (z t) • wintnerRiccatiMat m z t := by
  rw [wintnerRiccatiMat_apply, wintnerAdjMul_apply, matrix_inv_eq_inv_det_smul_adjugate,
    Matrix.mul_smul, smul_smul, ← posAreaDet_def, mul_inv_cancel₀ hdet, one_smul]

/-- Formula $C(t) = \Delta_1(t)^{-1} \dot X(t) \widetilde{X(t)}$ for the Riccati matrix. -/
theorem wintnerRiccatiMat_eq_inv_smul_wintnerAdjMul (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    wintnerRiccatiMat m z t = (posAreaDet m (z t))⁻¹ • wintnerAdjMul m z t := by
  rw [wintnerRiccatiMat_apply, wintnerAdjMul_apply, matrix_inv_eq_inv_det_smul_adjugate,
    Matrix.mul_smul, posAreaDet_def]

/-- Liouville trace identity $\mathrm{Tr}(\dot X \widetilde X) = \dot \Delta_1$. -/
theorem trace_wintnerAdjMul (m : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {t : ℝ}
    (hz0 : DifferentiableAt ℝ (fun s ↦ z s 0) t) (hz1 : DifferentiableAt ℝ (fun s ↦ z s 1) t) :
    (wintnerAdjMul m z t).trace = deriv (fun s ↦ posAreaDet m (z s)) t :=
  (hasDerivAt_posAreaDet m hz0.hasDerivAt hz1.hasDerivAt).deriv.symm

/-- Determinant identity $\det(\dot X \widetilde X) = \Delta_1 \Delta_2$. -/
theorem det_wintnerAdjMul (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) :
    (wintnerAdjMul m z t).det =
      posAreaDet m (z t) * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) := by
  rw [wintnerAdjMul_apply, Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin, pow_one,
    posAreaDet_def, posAreaDet_def, mul_comm]

/-- Trace identity $\mathrm{Tr}(C(t)) = \dot \Delta_1(t) / \Delta_1(t)$ for the Riccati matrix. -/
theorem trace_wintnerRiccatiMat (m : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {t : ℝ}
    (hz0 : DifferentiableAt ℝ (fun s ↦ z s 0) t) (hz1 : DifferentiableAt ℝ (fun s ↦ z s 1) t) :
    (wintnerRiccatiMat m z t).trace =
      deriv (fun s ↦ posAreaDet m (z s)) t / posAreaDet m (z t) := by
  rw [wintnerRiccatiMat_eq_inv_smul_wintnerAdjMul, Matrix.trace_smul, smul_eq_mul,
    trace_wintnerAdjMul m hz0 hz1, inv_mul_eq_div]

/-- Determinant identity $\det C(t) = \Delta_2(t) / \Delta_1(t)$ when $\Delta_1(t) \ne 0$. -/
theorem det_wintnerRiccatiMat (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) {t : ℝ}
    (hdet : posAreaDet m (z t) ≠ 0) :
    (wintnerRiccatiMat m z t).det =
      posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) / posAreaDet m (z t) := by
  rw [wintnerRiccatiMat_eq_inv_smul_wintnerAdjMul, Matrix.det_smul, Fintype.card_fin,
    det_wintnerAdjMul]; field_simp [hdet]

/-- Matrix derivative identity $\frac{d}{dt}(\dot X \widetilde X) = \Delta_1 A + \Delta_2 I_2$ at
any $t \in I$ along a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerAdjMul {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (wintnerAdjMul m z) (posAreaDet m (z t) • wintnerForceMat m (z t) +
      posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t := by
  have hX := hasDerivAt_wintnerMat m (v := fun k ↦ deriv (fun u ↦ z u k) t)
    (hsol.differentiableAt ht 0).hasDerivAt (hsol.differentiableAt ht 1).hasDerivAt
  have hmul := hasDerivAt_matrix_mul (hasDerivAt_deriv_wintnerMat hsol ht hP)
    (hasDerivAt_matrix_adjugate hX)
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    ← posAreaDet_def, ← posAreaDet_def] at hmul
  exact hmul

/-- Basis expansion
$\frac{d}{dt}(\dot X \widetilde X) = \sum_{k=0}^2 (\Delta_1 \rho_k - \Delta_2 / M) A_k$
at any $t \in I$ along a Newtonian solution when $M \ne 0$ and `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerAdjMul_eq_basis {m : Fin 3 → ℝ} (hM : totalMass m ≠ 0)
    {z : ℝ → Fin 3 → ℂ} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (wintnerAdjMul m z) (∑ k : Fin 3, (posAreaDet m (z t) * invCubeDist (z t) k -
      posAreaDet m (fun j ↦ deriv (fun u ↦ z u j) t) / totalMass m) •
      wintnerForceBasis m k) t := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      -((totalMass m)⁻¹ • (∑ k : Fin 3, wintnerForceBasis m k)) := by
    rw [← smul_neg, neg_sum_wintnerForceBasis, smul_smul, inv_mul_cancel₀ hM, one_smul]
  have heq : posAreaDet m (z t) • wintnerForceMat m (z t) +
      posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ∑ k : Fin 3, (posAreaDet m (z t) * invCubeDist (z t) k -
        posAreaDet m (fun j ↦ deriv (fun u ↦ z u j) t) / totalMass m) •
        wintnerForceBasis m k := by
    rw [wintnerForceMat_eq_sum, Finset.smul_sum, h1, smul_neg, smul_smul, Finset.smul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← neg_smul, ← add_smul]; rfl
  exact heq ▸ hasDerivAt_wintnerAdjMul hsol ht hP

/-- Time derivative
$\frac{d}{dt}\mathrm{Tr}(\dot X \widetilde X) = \mathrm{Tr}(A)\Delta_1 + 2\Delta_2$ at any
$t \in I$ along a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerAdjMul_trace {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ (wintnerAdjMul m z s).trace) ((wintnerForceMat m (z t)).trace *
      posAreaDet m (z t) + 2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) t := by
  have hAdj := hasDerivAt_matrix_iff.mp (hasDerivAt_wintnerAdjMul hsol ht hP)
  refine (HasDerivAt.fun_sum fun i _ ↦ hAdj i i).congr_deriv ?_
  change (posAreaDet m (z t) • wintnerForceMat m (z t) +
    posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = _
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat]; ring

/-- **Second-order area ODE** within $I$, $\ddot \Delta_1 = \mathrm{Tr}(A)\Delta_1 + 2\Delta_2$,
at any $t \in I$ along a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivWithinAt_deriv_posAreaDet {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivWithinAt (fun s ↦ deriv (fun u ↦ posAreaDet m (z u)) s)
      ((wintnerForceMat m (z t)).trace * posAreaDet m (z t) +
        2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) I t :=
  (hasDerivAt_wintnerAdjMul_trace hsol ht hP).hasDerivWithinAt.congr_of_mem (fun _ hs ↦
    (trace_wintnerAdjMul m (hsol.differentiableAt hs 0) (hsol.differentiableAt hs 1)).symm) ht

/-- **Second-order area ODE** $\ddot \Delta_1 = \mathrm{Tr}(A)\Delta_1 + 2\Delta_2$ when
$I \in \mathcal{N}(t)$ along a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_deriv_posAreaDet {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : I ∈ nhds t)
    (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ posAreaDet m (z u)) s)
      ((wintnerForceMat m (z t)).trace * posAreaDet m (z t) +
        2 * posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t)) t :=
  (hasDerivAt_wintnerAdjMul_trace hsol (mem_of_mem_nhds ht) hP).congr_of_eventuallyEq
    (Filter.eventually_of_mem ht fun _ hs ↦
      (trace_wintnerAdjMul m (hsol.differentiableAt hs 0) (hsol.differentiableAt hs 1)).symm)

private lemma hasDerivAt_matrix_inv_fin_two {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t := by
  have hMe := hasDerivAt_matrix_iff.mp hM
  let d' := (M' 0 0 * M t 1 1 + M t 0 0 * M' 1 1) - (M' 0 1 * M t 1 0 + M t 0 1 * M' 1 0)
  have hdet_deriv : HasDerivAt (fun s ↦ (M s).det) d' t := by
    simpa only [Matrix.det_fin_two] using
      ((hMe 0 0).fun_mul (hMe 1 1)).fun_sub ((hMe 0 1).fun_mul (hMe 1 0))
  have hAdj := hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_adjugate hM)
  let N' := (-d' / (M t).det ^ 2) • (M t).adjugate + (M t).det⁻¹ • M'.adjugate
  have hN : HasDerivAt (fun s ↦ (M s)⁻¹) N' t := hasDerivAt_matrix_iff.mpr fun i j ↦
    ((hdet_deriv.inv hdet).fun_mul (hAdj i j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [matrix_inv_eq_inv_det_smul_adjugate])
  have hzero : M' * (M t)⁻¹ + M t * N' = 0 := by
    ext i j; exact ((hasDerivAt_matrix_iff.mp (hasDerivAt_matrix_mul hM hN)) i j).unique
      ((hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).congr_of_eventuallyEq
        ((hdet_deriv.continuousAt.eventually_ne hdet).mono fun s hs ↦ congr_fun (congr_fun
          (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)) i) j))
  have hN'_eq : N' = -(M t)⁻¹ * M' * (M t)⁻¹ := by
    calc N' = (M t)⁻¹ * (M t * N') := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
            Matrix.one_mul]
      _ = -(M t)⁻¹ * M' * (M t)⁻¹ := by
          rw [eq_neg_of_add_eq_zero_right hzero]; simp only [Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
  exact hN'_eq ▸ hN

/-- **Matrix Riccati equation** $\dot C + C^2 = A$ for $C(t) = \dot X(t) X(t)^{-1}$ whenever
$\Delta_1(t) \ne 0$. -/
theorem hasDerivAt_wintnerRiccatiMat {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) (hdet : posAreaDet m (z t) ≠ 0) :
    HasDerivAt (wintnerRiccatiMat m z)
      (wintnerForceMat m (z t) - wintnerRiccatiMat m z t ^ 2) t := by
  have hX := hasDerivAt_wintnerMat m (v := fun k ↦ deriv (fun u ↦ z u k) t)
    (hsol.differentiableAt ht 0).hasDerivAt (hsol.differentiableAt ht 1).hasDerivAt
  have hmul := hasDerivAt_matrix_mul (hasDerivAt_deriv_wintnerMat hsol ht hP)
    (hasDerivAt_matrix_inv_fin_two hX (by simpa [posAreaDet_def] using hdet))
  rwa [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posAreaDet_def m (z t) ▸ hdet)),
    Matrix.mul_one, show wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) t) *
        (-(wintnerMat m (z t))⁻¹ * (wintnerMat m fun k ↦ deriv (fun u ↦ z u k) t) *
          (wintnerMat m (z t))⁻¹) = -(wintnerRiccatiMat m z t ^ 2) by
      simp only [sq, wintnerRiccatiMat_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc],
    ← sub_eq_add_neg] at hmul

private lemma cayleyHamilton_fin_two (C : Matrix (Fin 2) (Fin 2) ℝ) :
    C ^ 2 - C.trace • C + C.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j; rw [Matrix.add_apply, Matrix.sub_apply, sq, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Trace–determinant Riccati identity** $\dot C + \mathrm{Tr}(C)\, C = A + \det(C)\, I_2$
whenever $\Delta_1(t) \ne 0$. -/
theorem hasDerivAt_wintnerRiccatiMat_add_trace {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) (hdet : posAreaDet m (z t) ≠ 0) :
    HasDerivAt (wintnerRiccatiMat m z) (wintnerForceMat m (z t) +
      (wintnerRiccatiMat m z t).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (wintnerRiccatiMat m z t).trace • wintnerRiccatiMat m z t) t := by
  have hch := cayleyHamilton_fin_two (wintnerRiccatiMat m z t)
  have heq : wintnerForceMat m (z t) - wintnerRiccatiMat m z t ^ 2 =
      wintnerForceMat m (z t) + (wintnerRiccatiMat m z t).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (wintnerRiccatiMat m z t).trace • wintnerRiccatiMat m z t := by
    rw [← sub_eq_zero] at hch ⊢; abel_nf at hch ⊢; exact neg_eq_zero.mp (by rw [← hch]; abel)
  exact heq ▸ hasDerivAt_wintnerRiccatiMat hsol ht hP hdet

end WintnerAdjMulAndRiccati

/-! ### Frobenius inner product, angular momentum matrix $L$, and deviatoric decomposition -/

section FrobeniusAngularMomentumAndDeviatoric

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- The angular-momentum matrix
$L = \begin{bmatrix} -m_2^{-1} & m_0^{-1} + m_2^{-1} \\
-m_1^{-1} - m_2^{-1} & m_2^{-1} \end{bmatrix}$ (in 0-based indices). -/
noncomputable def angularMomentumMatrixL (m : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(m 2)⁻¹, (m 0)⁻¹ + (m 2)⁻¹], ![-(m 1)⁻¹ - (m 2)⁻¹, (m 2)⁻¹]]

lemma angularMomentumMatrixL_def (m : Fin 3 → ℝ) :
    angularMomentumMatrixL m =
      Matrix.of ![![-(m 2)⁻¹, (m 0)⁻¹ + (m 2)⁻¹], ![-(m 1)⁻¹ - (m 2)⁻¹, (m 2)⁻¹]] := by rfl
@[simp, grind =] lemma angularMomentumMatrixL_zero_zero (m : Fin 3 → ℝ) :
    angularMomentumMatrixL m 0 0 = -(m 2)⁻¹ := by rfl
@[simp, grind =] lemma angularMomentumMatrixL_zero_one (m : Fin 3 → ℝ) :
    angularMomentumMatrixL m 0 1 = (m 0)⁻¹ + (m 2)⁻¹ := by rfl
@[simp, grind =] lemma angularMomentumMatrixL_one_zero (m : Fin 3 → ℝ) :
    angularMomentumMatrixL m 1 0 = -(m 1)⁻¹ - (m 2)⁻¹ := by rfl
@[simp, grind =] lemma angularMomentumMatrixL_one_one (m : Fin 3 → ℝ) :
    angularMomentumMatrixL m 1 1 = (m 2)⁻¹ := by rfl

private lemma inner_one_angularMomentumMatrixL (m : Fin 3 → ℝ) :
    ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), angularMomentumMatrixL m⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Matrix.one_apply]

/-- Orthogonality $\langle L, A_k \rangle = 0$ for all $k \in \mathrm{Fin}\, 3$ when all masses
are nonzero. -/
theorem inner_angularMomentumMatrixL_wintnerForceBasis {m : Fin 3 → ℝ} (hm : ∀ j, m j ≠ 0)
    (k : Fin 3) : ⟪angularMomentumMatrixL m, wintnerForceBasis m k⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases k <;> simp <;> field_simp [hm 0, hm 1, hm 2] <;> ring

/-- Commuted orthogonality $\langle A_k, L \rangle = 0$ for all $k \in \mathrm{Fin}\, 3$ when all
masses are nonzero. -/
theorem inner_wintnerForceBasis_angularMomentumMatrixL {m : Fin 3 → ℝ} (hm : ∀ j, m j ≠ 0)
    (k : Fin 3) : ⟪wintnerForceBasis m k, angularMomentumMatrixL m⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_angularMomentumMatrixL_wintnerForceBasis hm k

/-- Exact angular momentum pairing
$\langle X(v) \widetilde{X(z)}, L \rangle = J_{\mathbb{C}}(m, z, v)$
when all masses are nonzero and both position and velocity linear momenta vanish. -/
theorem inner_wintnerAdjMul_angularMomentumMatrixL {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {z v : Fin 3 → ℂ} (hPz : linearMomentum m z = 0) (hPv : linearMomentum m v = 0) :
    ⟪wintnerMat m v * (wintnerMat m z).adjugate, angularMomentumMatrixL m⟫_ℝ =
      angularMomentumComplex m z v := by
  have hpart (q : Fin 3 → ℂ) (hPq : linearMomentum m q = 0) :
      (q 2).re = -(m 0 * (q 0).re + m 1 * (q 1).re) / m 2 ∧
      (q 2).im = -(m 0 * (q 0).im + m 1 * (q 1).im) / m 2 := by
    have hq2 : m 2 • q 2 = -(m 0 • q 0 + m 1 • q 1) := by
      simpa only [wintnerCoord_apply] using wintnerCoord_two_eq_neg hPq
    refine ⟨eq_div_of_mul_eq (hm 2) ?_, eq_div_of_mul_eq (hm 2) ?_⟩
    · simpa [mul_comm] using congr_arg Complex.re hq2
    · simpa [mul_comm] using congr_arg Complex.im hq2
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    angularMomentumComplex_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    wintnerMat_zero_zero, wintnerMat_zero_one, wintnerMat_one_zero, wintnerMat_one_one,
    wintnerCoord_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, angularMomentumMatrixL_zero_zero,
    angularMomentumMatrixL_zero_one, angularMomentumMatrixL_one_zero,
    angularMomentumMatrixL_one_one, (hpart z hPz).1, (hpart z hPz).2, (hpart v hPv).1,
    (hpart v hPv).2]; field_simp [hm 0, hm 1, hm 2]; ring

/-- Constancy of $\langle \dot X \widetilde X, L \rangle$ via Wintner–Conley orthogonality along a
Newtonian three-body solution whenever all masses are nonzero and `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_inner_wintnerAdjMul_angularMomentumMatrixL {m : Fin 3 → ℝ}
    (hm : ∀ k, m k ≠ 0) {z : ℝ → Fin 3 → ℂ} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I)
    {t : ℝ} (ht : t ∈ I) (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ ⟪wintnerAdjMul m z s, angularMomentumMatrixL m⟫_ℝ) 0 t := by
  have hAdj := hasDerivAt_matrix_iff.mp (hasDerivAt_wintnerAdjMul hsol ht hP)
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      wintnerAdjMul m z s i j * angularMomentumMatrixL m i j)
      ⟪posAreaDet m (z t) • wintnerForceMat m (z t) +
        posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ), angularMomentumMatrixL m⟫_ℝ t := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hAdj i j).mul_const (angularMomentumMatrixL m i j)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    Matrix.frobenius_real_inner_eq_sum_mul _ _)).congr_deriv ?_
  simp only [inner_add_left, Matrix.frobenius_inner_smul_left, conj_trivial,
    inner_one_angularMomentumMatrixL, mul_zero, add_zero, wintnerForceMat_eq_sum, sum_inner,
    inner_wintnerForceBasis_angularMomentumMatrixL hm, Finset.sum_const_zero]

/-- Traceless deviatoric basis matrices $\tilde A_k = A_k - \frac{\mathrm{Tr}(A_k)}{2} I_2$. -/
noncomputable def wintnerForceDevBasis (m : Fin 3 → ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  wintnerForceBasis m k - ((wintnerForceBasis m k).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma wintnerForceDevBasis_def (m : Fin 3 → ℝ) (k : Fin 3) :
    wintnerForceDevBasis m k = wintnerForceBasis m k -
      ((wintnerForceBasis m k).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp, grind =] lemma wintnerForceDevBasis_apply (m : Fin 3 → ℝ) (k : Fin 3) :
    wintnerForceDevBasis m k = wintnerForceBasis m k -
      ((wintnerForceBasis m k).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

@[grind =] lemma trace_wintnerForceDevBasis (m : Fin 3 → ℝ) (k : Fin 3) :
    (wintnerForceDevBasis m k).trace = 0 := by
  rw [wintnerForceDevBasis_apply, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]; ring

/-- Zero-sum identity $\sum_{k=0}^2 \tilde A_k = 0$ for the deviatoric force basis matrices. -/
theorem sum_wintnerForceDevBasis (m : Fin 3 → ℝ) : ∑ k : Fin 3, wintnerForceDevBasis m k = 0 := by
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [wintnerForceDevBasis_apply, Matrix.trace_fin_two] <;> ring

lemma wintnerForceDevBasis_zero_eq (m : Fin 3 → ℝ) :
    wintnerForceDevBasis m 0 =
      Matrix.of ![![(m 2 + m 1) / 2, 0], ![-m 1, -((m 2 + m 1) / 2)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wintnerForceDevBasis_apply, Matrix.trace_fin_two] <;> ring

lemma wintnerForceDevBasis_one_eq (m : Fin 3 → ℝ) :
    wintnerForceDevBasis m 1 =
      Matrix.of ![![-((m 0 + m 2) / 2), -m 0], ![0, (m 0 + m 2) / 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wintnerForceDevBasis_apply, Matrix.trace_fin_two] <;> ring

/-- **Reduced deviatoric matrix ODE**
$\frac{d}{dt}\left(\dot X \widetilde X - \frac{\mathrm{Tr}(\dot X \widetilde X)}{2} I_2\right)
= \Delta_1(\rho_0 - \rho_2)\tilde A_0 + \Delta_1(\rho_1 - \rho_2)\tilde A_1$ at any $t \in I$ along
a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerAdjMul_sub_half_trace {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ wintnerAdjMul m z s -
        ((wintnerAdjMul m z s).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((posAreaDet m (z t) * (invCubeDist (z t) 0 - invCubeDist (z t) 2)) •
          wintnerForceDevBasis m 0 +
        (posAreaDet m (z t) * (invCubeDist (z t) 1 - invCubeDist (z t) 2)) •
          wintnerForceDevBasis m 1) t := by
  have hAdj := hasDerivAt_matrix_iff.mp (hasDerivAt_wintnerAdjMul hsol ht hP)
  have hTr := (hasDerivAt_wintnerAdjMul_trace hsol ht hP).div_const 2
  have h2 : wintnerForceDevBasis m 2 = -(wintnerForceDevBasis m 0 + wintnerForceDevBasis m 1) :=
    eq_neg_of_add_eq_zero_right <| by
      simpa only [Fin.sum_univ_three] using sum_wintnerForceDevBasis m
  have hA_dev : wintnerForceMat m (z t) - ((wintnerForceMat m (z t)).trace / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (invCubeDist (z t) 0 - invCubeDist (z t) 2) • wintnerForceDevBasis m 0 +
        (invCubeDist (z t) 1 - invCubeDist (z t) 2) • wintnerForceDevBasis m 1 := by
    have hsum : wintnerForceMat m (z t) - ((wintnerForceMat m (z t)).trace / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        ∑ k : Fin 3, invCubeDist (z t) k • wintnerForceDevBasis m k := by
      rw [wintnerForceMat_eq_sum, Matrix.trace_sum, Finset.sum_div, Finset.sum_smul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, ← smul_smul, ← smul_sub,
          wintnerForceDevBasis_def]
    rw [hsum, Fin.sum_univ_three, h2, smul_neg, smul_add, sub_smul, sub_smul]; abel
  rw [hasDerivAt_matrix_iff]; intro i j
  refine ((hAdj i j).sub (hTr.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j))).congr_deriv ?_
  have hmat := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ posAreaDet m (z t) * M i j) hA_dev
  change posAreaDet m (z t) * _ = posAreaDet m (z t) * _ at hmat
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hmat ⊢; linarith

/-- **Reduced deviatoric matrix ODE** within $I$ expressed via $\dot\Delta_1$ at any $t \in I$
along a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivWithinAt_wintnerAdjMul_sub_half_deriv {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) :
    HasDerivWithinAt (fun s ↦ wintnerAdjMul m z s -
        (deriv (fun u ↦ posAreaDet m (z u)) s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((posAreaDet m (z t) * (invCubeDist (z t) 0 - invCubeDist (z t) 2)) •
          wintnerForceDevBasis m 0 +
        (posAreaDet m (z t) * (invCubeDist (z t) 1 - invCubeDist (z t) 2)) •
          wintnerForceDevBasis m 1) I t :=
  hasDerivWithinAt_matrix_iff.mpr fun i j ↦
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_wintnerAdjMul_sub_half_trace hsol ht hP))
      i j).hasDerivWithinAt.congr_of_mem (fun s hs ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          trace_wintnerAdjMul m (hsol.differentiableAt hs 0) (hsol.differentiableAt hs 1)]) ht

/-- **Reduced deviatoric matrix ODE** expressed via $\dot\Delta_1$ when $I \in \mathcal{N}(t)$
along a Newtonian solution with `linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_wintnerAdjMul_sub_half_deriv {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : I ∈ nhds t)
    (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ wintnerAdjMul m z s -
        (deriv (fun u ↦ posAreaDet m (z u)) s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((posAreaDet m (z t) * (invCubeDist (z t) 0 - invCubeDist (z t) 2)) •
          wintnerForceDevBasis m 0 +
        (posAreaDet m (z t) * (invCubeDist (z t) 1 - invCubeDist (z t) 2)) •
          wintnerForceDevBasis m 1) t :=
  hasDerivAt_matrix_iff.mpr fun i j ↦
    ((hasDerivAt_matrix_iff.mp (hasDerivAt_wintnerAdjMul_sub_half_trace hsol
      (mem_of_mem_nhds ht) hP)) i j).congr_of_eventuallyEq
      (Filter.eventually_of_mem ht fun s hs ↦ by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          trace_wintnerAdjMul m (hsol.differentiableAt hs 0) (hsol.differentiableAt hs 1)])

/-- Diagonal sign matrix $J = \mathrm{diag}(1, -1)$. -/
noncomputable def diagSignMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
lemma diagSignMat_def : diagSignMat = Matrix.diagonal ![1, -1] := by rfl
@[simp, grind =] lemma diagSignMat_zero_zero : diagSignMat 0 0 = 1 := by rfl
@[simp, grind =] lemma diagSignMat_zero_one : diagSignMat 0 1 = 0 := by rfl
@[simp, grind =] lemma diagSignMat_one_zero : diagSignMat 1 0 = 0 := by rfl
@[simp, grind =] lemma diagSignMat_one_one : diagSignMat 1 1 = -1 := by rfl

/-- **Exact decomposition of the traceless matrix**
$\dot X \widetilde X - \frac{\mathrm{Tr}(\dot X \widetilde X)}{2} I_2$ for nonzero masses. -/
theorem wintnerAdjMul_sub_half_trace_eq {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0) (z v : Fin 3 → ℂ) :
    let M := wintnerMat m v * (wintnerMat m z).adjugate
    let a := m 0 ^ 2 * complexAreaCLM (z 0) (v 0)
    let b := m 1 ^ 2 * complexAreaCLM (z 1) (v 1)
    M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (b / m 1) • wintnerForceDevBasis m 0 - (a / m 0) • wintnerForceDevBasis m 1 -
        (⟪M, angularMomentumMatrixL m⟫_ℝ * (m 2 / 2)) • diagSignMat := by
  intro M a b; ext i j
  rw [wintnerForceDevBasis_zero_eq, wintnerForceDevBasis_one_eq,
    Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two,
    Matrix.trace_fin_two]; dsimp only [M, a, b]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, wintnerMat_zero_zero, wintnerMat_zero_one,
    wintnerMat_one_zero, wintnerMat_one_one, wintnerCoord_apply, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    complexAreaCLM_apply, angularMomentumMatrixL_zero_zero, angularMomentumMatrixL_zero_one,
    angularMomentumMatrixL_one_zero, angularMomentumMatrixL_one_one]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hm 0, hm 1, hm 2] <;> ring

/-- Specialization of `wintnerAdjMul_sub_half_trace_eq` using `Dynamics.angularMomentumComplex`
when both position and velocity linear momenta vanish. -/
theorem wintnerAdjMul_sub_half_trace_eq_angularMomentumComplex {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {z v : Fin 3 → ℂ} (hPz : linearMomentum m z = 0) (hPv : linearMomentum m v = 0) :
    let M := wintnerMat m v * (wintnerMat m z).adjugate
    let a := m 0 ^ 2 * complexAreaCLM (z 0) (v 0)
    let b := m 1 ^ 2 * complexAreaCLM (z 1) (v 1)
    M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (b / m 1) • wintnerForceDevBasis m 0 - (a / m 0) • wintnerForceDevBasis m 1 -
        (angularMomentumComplex m z v * (m 2 / 2)) • diagSignMat := by
  simpa only [inner_wintnerAdjMul_angularMomentumMatrixL hm hPz hPv] using
    wintnerAdjMul_sub_half_trace_eq hm z v

end FrobeniusAngularMomentumAndDeviatoric

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `IsSyzygy` (collinear triple not passing through the origin) that is not
`IsCollinearOrigin`. -/
theorem isSyzygy_collinear_nonorigin :
    IsSyzygy ![(1 : ℂ), 1 + Complex.I, 1 + (2 : ℝ) • Complex.I] := by
  rw [isSyzygy_iff, collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))]
  refine ⟨Complex.I, fun p ⟨k, hk⟩ ↦ hk ▸ ?_⟩
  fin_cases k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp [add_comm]⟩; exact ⟨2, by simp [add_comm]⟩]

/-- Negative witness showing `![1, 1 + i, 1 + 2i]` is not collinear with the origin. -/
theorem not_isCollinearOrigin_collinear_nonorigin :
    ¬ IsCollinearOrigin ![(1 : ℂ), 1 + Complex.I, 1 + (2 : ℝ) • Complex.I] := by
  rw [isCollinearOrigin_iff_complexAreaCLM]; intro h
  have h01 := h 0 1; simp [complexAreaCLM_apply] at h01

/-- Positive witness showing `![1, 2, -3]` is collinear with the origin. -/
theorem isCollinearOrigin_real_triple : IsCollinearOrigin ![(1 : ℂ), (2 : ℂ), (-3 : ℂ)] := by
  rw [isCollinearOrigin_iff_complexAreaCLM]; intro i j
  fin_cases i <;> fin_cases j <;> simp [complexAreaCLM_apply]

/-- Negative witness showing `![0, 1, i]` does not form a syzygy. -/
theorem not_isSyzygy_zero_one_I : ¬ IsSyzygy ![(0 : ℂ), (1 : ℂ), Complex.I] := by
  rw [isSyzygy_iff, show Set.range ![(0 : ℂ), (1 : ℂ), Complex.I] =
      insert 0 (Set.range ![(1 : ℂ), Complex.I]) by
    ext w; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, eq_comm]]
  exact not_collinear_zero_one_I

/-- Witness for `IsGeneralisedSyzygy` via collinear velocities while positions are non-collinear. -/
theorem isGeneralisedSyzygy_vel_only_witness :
    let z : ℝ → Fin 3 → ℂ :=
      fun t ↦ ![1 + (t : ℂ), Complex.I + (2 : ℂ) * t, -1 - Complex.I - (3 : ℂ) * t]
    IsGeneralisedSyzygy z 0 ∧ ¬ IsSyzygy (z 0) ∧ linearMomentum (fun _ ↦ (1 : ℝ)) (z 0) = 0 := by
  intro z
  have hP : linearMomentum (fun _ ↦ (1 : ℝ)) (z 0) = 0 := by
    simp [linearMomentum_def, Fin.sum_univ_three, z]
  have hr : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
  have hvel : (fun k ↦ deriv (fun u ↦ z u k) 0) = ![(1 : ℂ), (2 : ℂ), (-3 : ℂ)] := by
    ext k; fin_cases k <;> [simpa [z] using (hr.const_add (1 : ℂ)).deriv;
      simpa [z] using ((hr.const_mul (2 : ℂ)).const_add Complex.I).deriv;
      simpa [z] using ((hr.const_mul (3 : ℂ)).const_sub (-1 - Complex.I)).deriv]
  refine ⟨isGeneralisedSyzygy_iff.mpr (Or.inr (hvel ▸ isCollinearOrigin_real_triple)), ?_, hP⟩
  rw [← posAreaDet_eq_zero_iff_isSyzygy (fun _ ↦ one_ne_zero)
    (by simp [totalMass_def]) hP, posAreaDet_eq_complexAreaCLM]; simp [z, complexAreaCLM_apply]

/-- Negative witness showing `IsGeneralisedSyzygy` is non-tautological. -/
theorem not_isGeneralisedSyzygy_witness :
    let z : ℝ → Fin 3 → ℂ :=
      fun t ↦ ![(1 + t : ℂ), Complex.I + Complex.I * (t : ℂ),
        -(1 + Complex.I) - (1 + Complex.I) * (t : ℂ)]
    ¬ IsGeneralisedSyzygy z 0 := by
  intro z h
  have hr : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
  rw [isGeneralisedSyzygy_iff] at h
  rcases h with hpos | hvel
  · rw [isCollinearOrigin_iff_complexAreaCLM] at hpos
    have h01 := hpos 0 1; simp [z, complexAreaCLM_apply] at h01
  · rw [isCollinearOrigin_iff_complexAreaCLM] at hvel
    have h01 := hvel 0 1
    rw [show deriv (fun u ↦ z u 0) 0 = (1 : ℂ) from by simpa [z] using (hr.const_add 1).deriv,
      show deriv (fun u ↦ z u 1) 0 = Complex.I from by
        simpa [z] using ((hr.const_mul Complex.I).const_add Complex.I).deriv] at h01
    simp [complexAreaCLM_apply] at h01

end Witnesses

end Papers.arxiv_2211_02512
