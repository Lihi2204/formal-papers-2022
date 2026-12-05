module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongmin Song, Xiaoran Zhang, Sascha
   Eisenträger, Ankit Ankit, "High-order implicit time integration scheme with controllable
   numerical dissipation based on mixed-order Padé expansions", arXiv:2206.04183,
   https://arxiv.org/abs/2206.04183, DOI: https://doi.org/10.1016/j.compstruc.2023.107071.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2206_04183.TimeStepping

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Undamped Modal Analysis and Spectral Radius Properties

Section 5.1–5.2 inside
`namespace Papers.arxiv_2206_04183` for Chongmin Song, Xiaoran Zhang, Sascha Eisenträger, and
Ankit Ankit, *"High-order implicit time integration scheme with controllable numerical dissipation
based on mixed-order Padé expansions"* (`arXiv:2206.04183`):

* **Undamped modal decomposition**:
  generalized eigenproblem $\mathbf{K}\boldsymbol{\phi} = \omega^2 \mathbf{M}\boldsymbol{\phi}$,
  natural period $T = 2\pi / \omega$, state-space eigenvectors
  $\boldsymbol{\psi}^{\pm} = \begin{Bmatrix} \pm \mathrm{i}\omega\Delta t\boldsymbol{\phi} \\
  \boldsymbol{\phi} \end{Bmatrix}$, purely imaginary conjugate spectrum of $\mathbf{A}_0$,
  invertible modal matrix $\boldsymbol{\Psi}$, two-way decoupling of the continuous undamped ODE
  and discrete mixed-order Padé stepping, exact harmonic continuous solution with constant
  amplitude, and polynomial eigenvector action.
* **Polar amplification, spectral radius, phase angle, period error, and damping ratio**:
  `padeAmplification`, `padeModeAmplification`, `padeSpectralRadius`, `padePhaseAngle`,
  `padePosPhaseAngle` (`myArg`), `padeNumericalFreq`, `padeNumericalPeriod`,
  `padeRelativePeriodError`, `padeDampingRatio`, and `padeAmplitudeRatio`, with exact polar and
  discrete trajectory formulas.
* **Diagonal preservation, $L$-stability, and mixed-order dissipation**:
  $\rho = 1$ and $\bar{\zeta} = 0$ for diagonal Padé $(M, M)$ ($\alpha = 1$), exact imaginary-axis
  energy dissipation $1 - \rho^2 = (1 - \alpha^2)(2\pi x)^{2M}/\|Q(2\pi x \mathrm{i})\|^2$ for
  $1 \le M$ and $M - 2 \le L < M$, strict $\rho < 1$ when $0 \le \alpha < 1$ and $x \ne 0$, and
  high-frequency limits $\rho(x) \to \alpha$ (including $\rho \to 0$ at $\alpha = 0$).
* **Coupled 2-DOF modal decoupling witness**: full modal decoupling benchmark on
  `(coupledMassTwo, coupledStiffTwo)`.

## Main declarations

* `undampedPeriod`, `undampedStateEigenvector`, `undampedModalMatrix`,
  `undampedStateSpaceMatrix_mulVec_eigenvector`,
  `re_eq_zero_of_undampedStateSpaceMatrix_eigenpair`, `isUnit_undampedModalMatrix`,
  `isSemilinearMatrixODESolution_undampedState_iff_decoupled`,
  `isPadeStepping_undamped_iff_decoupled`, `isPadeSteppingEq_undamped_modal_trajectory`.
* `padeAmplification`, `padeModeAmplification`, `padeSpectralRadius`, `padePhaseAngle`,
  `padePosPhaseAngle`, `padeNumericalFreq`, `padeNumericalPeriod`, `padeRelativePeriodError`,
  `padeDampingRatio`, `padeAmplitudeRatio`.
* `matrixMixedPadeDenom_diag_eq_num_neg`, `padeSpectralRadius_diag`, `padeSpectralRadius_le_one`,
  `one_sub_sq_padeSpectralRadius`, `padeSpectralRadius_lt_one_of_lt`,
  `tendsto_padeSpectralRadius_atTop`, `coupledTwo_undamped_modal_witness`.

## Source correspondence

`HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`),
Section `\label{sec:Analysis-of-time-stepping}`:
* `\label{eq:free vibration of undamped system}`–`\label{eq:Analytical-w-sln}` (lines 574–677):
  undamped modal eigenpairs, `undampedModalMatrix`, and decoupled continuous evolution.
* `\label{eq:Analytical-stepping}`–`\label{eq:Analytical-amplitudeRatioNp}`,
  `\label{fig:MathematicaCode}` (lines 683–832): Padé modal decoupling, polar quantities, period
  error, damping ratio, and amplitude ratio.
* `\label{eq:Pade-diag-PQ}`–`\label{eq:Pade-sbudiag-rho-infty-1}` (lines 906–1029):
  diagonal preservation, mixed-order dissipation, and high-frequency spectral radius limits.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Polynomial NumericalAnalysis
open scoped Matrix Nat Real Topology

namespace Papers.arxiv_2206_04183

/-! ### Undamped Modal Eigenpairs, Modal Matrix, and ODE Decoupling -/

section UndampedModal

/-- Natural vibration period $T = 2\pi / \omega$ (`eq:Analysis-Tn`). -/
noncomputable def undampedPeriod (ω : ℝ) : ℝ := 2 * Real.pi / ω

theorem undampedPeriod_def (ω : ℝ) : undampedPeriod ω = 2 * Real.pi / ω := rfl

/-- Strict positivity of the natural vibration period $T = 2\pi / \omega$ for $\omega > 0$. -/
theorem undampedPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < undampedPeriod ω :=
  div_pos (mul_pos two_pos Real.pi_pos) hω

/-- Classical free undamped vibration `IsSecondOrderForcedODE M 0 K 0 u v` is equivalent to the
homogeneous first-order state-space ODE governed by `undampedStateSpaceMatrix M K dt`. -/
theorem isSecondOrderForcedODE_undamped_iff_stateSpaceODE {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : IsUnit M) {u v : ℝ → n → ℝ} (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    IsSecondOrderForcedODE M 0 K 0 u v ↔
      IsSemilinearMatrixODESolution (undampedStateSpaceMatrix M K dt) 0
        (fun s ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt s))
          (u (dimensionlessTime t0 dt s))) := by
  have hzero : (fun (s : ℝ) (_ : n ⊕ n → ℝ) ↦
      stateSpaceForce M dt ((0 : ℝ → n → ℝ) (dimensionlessTime t0 dt s))) = 0 := by
    ext s z i; exact congrFun (stateSpaceForce_zero M dt) i
  rw [undampedStateSpaceMatrix_eq_stateSpaceMatrix_zero,
    isSecondOrderForcedODE_iff_stateSpaceODE hM t0 hdt, hzero]

/-- Undamped state-space eigenvector
$\boldsymbol{\psi} = \begin{Bmatrix} s (\omega\Delta t)\boldsymbol{\phi} \\
\boldsymbol{\phi} \end{Bmatrix}$ on `n ⊕ n → ℂ` for $s \in \{\mathrm{i}, -\mathrm{i}\}$
(`eq:Analysis-A-eigenvector`). -/
noncomputable def undampedStateEigenvector {n : Type*} (s : ℂ) (ω dt : ℝ) (phi : n → ℝ) :
    n ⊕ n → ℂ :=
  Sum.elim ((s * ((ω * dt : ℝ) : ℂ)) • (algebraMap ℝ ℂ ∘ phi)) (algebraMap ℝ ℂ ∘ phi)

theorem undampedStateEigenvector_def {n : Type*} (s : ℂ) (ω dt : ℝ) (phi : n → ℝ) :
    undampedStateEigenvector s ω dt phi =
      Sum.elim ((s * ((ω * dt : ℝ) : ℂ)) • (algebraMap ℝ ℂ ∘ phi))
        (algebraMap ℝ ℂ ∘ phi) := rfl

@[simp, grind =]
theorem undampedStateEigenvector_inl {n : Type*} (s : ℂ) (ω dt : ℝ) (phi : n → ℝ) (i : n) :
    undampedStateEigenvector s ω dt phi (Sum.inl i) =
      s * ((ω * dt : ℝ) : ℂ) * (phi i : ℂ) := by
  simp [undampedStateEigenvector]

@[simp, grind =]
theorem undampedStateEigenvector_inr {n : Type*} (s : ℂ) (ω dt : ℝ) (phi : n → ℝ) (i : n) :
    undampedStateEigenvector s ω dt phi (Sum.inr i) = (phi i : ℂ) := rfl

/-- Any nonzero displacement mode `phi ≠ 0` lifts to a nonzero `undampedStateEigenvector`. -/
theorem undampedStateEigenvector_ne_zero {n : Type*} (s : ℂ) (ω dt : ℝ) {phi : n → ℝ}
    (hphi : phi ≠ 0) : undampedStateEigenvector s ω dt phi ≠ 0 := by
  intro h0
  apply hphi
  ext i
  have hi := congrFun h0 (Sum.inr i)
  simpa [undampedStateEigenvector_inr] using hi

/-- Complex conjugation maps the $+\mathrm{i}$ undamped state-space eigenvector to the $-\mathrm{i}$
eigenvector. -/
theorem star_undampedStateEigenvector_I {n : Type*} (ω dt : ℝ) (phi : n → ℝ) :
    star (undampedStateEigenvector Complex.I ω dt phi) =
      undampedStateEigenvector (-Complex.I) ω dt phi := by
  ext (i | i) <;> simp [undampedStateEigenvector]

private lemma undampedStateSpaceMatrix_map_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M K : Matrix n n ℝ) (dt : ℝ) :
    (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks 0
        (-(((dt : ℂ) ^ 2) • ((M⁻¹).map (algebraMap ℝ ℂ) * K.map (algebraMap ℝ ℂ)))) 1 0 := by
  rw [undampedStateSpaceMatrix_def]
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Finset.mul_sum, Matrix.one_apply, apply_ite]

private lemma fromBlocks_diagonal_elim {n : Type*} [DecidableEq n] {R : Type*} [Zero R]
    (a b : n → R) :
    Matrix.diagonal (Sum.elim a b) =
      Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal b) := by
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

/-- Forward eigenpair theorem (`eq:Analysis-eigenA`–`eq:Analysis-A-eigenvector`): whenever
$\mathbf{K}\boldsymbol{\phi} = \omega^2 \mathbf{M}\boldsymbol{\phi}$ and $s^2 = -1$,
`undampedStateEigenvector s ω dt phi` is an eigenvector of the complexified undamped state-space
matrix with eigenvalue $s \omega \Delta t$. -/
theorem undampedStateSpaceMatrix_mulVec_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : IsUnit M) {ω dt : ℝ} {phi : n → ℝ}
    (hKM : Matrix.IsPencilEigenpair K M (ω ^ 2) phi) {s : ℂ} (hs : s ^ 2 = -1) :
    undampedStateEigenvector s ω dt phi ≠ 0 ∧
      (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ
          undampedStateEigenvector s ω dt phi =
        (s * ((ω * dt : ℝ) : ℂ)) • undampedStateEigenvector s ω dt phi := by
  refine ⟨undampedStateEigenvector_ne_zero s ω dt hKM.ne_zero, ?_⟩
  have hMinvK_real : (M⁻¹ * K) *ᵥ phi = (ω ^ 2) • phi := by
    rw [← Matrix.mulVec_mulVec, hKM.mulVec_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec]
  have hMinvK_c : ((M⁻¹).map (algebraMap ℝ ℂ) * K.map (algebraMap ℝ ℂ)) *ᵥ
        (algebraMap ℝ ℂ ∘ phi) =
      (((ω ^ 2 : ℝ) : ℂ)) • (algebraMap ℝ ℂ ∘ phi) := by
    ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun hMinvK_real i)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul] using hi
  rw [undampedStateSpaceMatrix_map_eq, undampedStateEigenvector_def, Matrix.fromBlocks_mulVec]
  have hinr : (Sum.elim ((s * ((ω * dt : ℝ) : ℂ)) • (algebraMap ℝ ℂ ∘ phi))
      (algebraMap ℝ ℂ ∘ phi)) ∘ Sum.inr = algebraMap ℝ ℂ ∘ phi := rfl
  have hinl : (Sum.elim ((s * ((ω * dt : ℝ) : ℂ)) • (algebraMap ℝ ℂ ∘ phi))
      (algebraMap ℝ ℂ ∘ phi)) ∘ Sum.inl =
      (s * ((ω * dt : ℝ) : ℂ)) • (algebraMap ℝ ℂ ∘ phi) := rfl
  ext (i | i)
  · rw [Sum.elim_inl, hinr, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec, Matrix.smul_mulVec,
      hMinvK_c]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Function.comp_apply,
      Complex.coe_algebraMap]
    push_cast
    linear_combination (-(ω * dt : ℂ) ^ 2 * (phi i : ℂ)) * hs
  · rw [Sum.elim_inr, hinl, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr, Function.comp_apply,
      Complex.coe_algebraMap]

/-- Specialization of `undampedStateSpaceMatrix_mulVec_eigenvector` at the conjugate pair
$\lambda = +\mathrm{i}\omega\Delta t$ and $\lambda = -\mathrm{i}\omega\Delta t$. -/
theorem undampedStateSpaceMatrix_mulVec_eigenvector_I_pair {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : IsUnit M) {ω dt : ℝ} {phi : n → ℝ}
    (hKM : Matrix.IsPencilEigenpair K M (ω ^ 2) phi) :
    ((undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ
        undampedStateEigenvector Complex.I ω dt phi =
      (Complex.I * ((ω * dt : ℝ) : ℂ)) • undampedStateEigenvector Complex.I ω dt phi) ∧
    ((undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ
        undampedStateEigenvector (-Complex.I) ω dt phi =
      (-(Complex.I * ((ω * dt : ℝ) : ℂ))) •
        undampedStateEigenvector (-Complex.I) ω dt phi) := by
  have hpos := (undampedStateSpaceMatrix_mulVec_eigenvector hM hKM Complex.I_sq (dt := dt)).2
  have hneg := (undampedStateSpaceMatrix_mulVec_eigenvector hM hKM
    (by rw [neg_sq, Complex.I_sq]) (dt := dt)).2
  exact ⟨hpos, by simpa only [neg_mul] using hneg⟩

private lemma star_dotProduct_map_mulVec_symm {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℂ) :
    star x ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ x) =
      (((fun i ↦ (x i).re) ⬝ᵥ (A *ᵥ fun i ↦ (x i).re) +
        (fun i ↦ (x i).im) ⬝ᵥ (A *ᵥ fun i ↦ (x i).im) : ℝ) : ℂ) := by
  have hsym : ∀ i j : n, A j i = A i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.im_sum, Complex.mul_im, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.im_sum,
      Complex.re_sum, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, neg_mul]
    have ha : (∑ i : n, (x i).re * ∑ j : n, A i j * (x j).im) =
        ∑ i : n, ∑ j : n, A i j * (x i).re * (x j).im :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb : (∑ i : n, (x i).im * ∑ j : n, A i j * (x j).re) =
        ∑ i : n, ∑ j : n, A i j * (x i).im * (x j).re :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [← sub_eq_add_neg]
    rw [Finset.sum_sub_distrib, ha, hb, sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym i j]; ring

/-- Converse purely imaginary conjugate-pair spectrum theorem (lines 623–626): for positive
definite mass `M`, positive semidefinite stiffness `K`, and any complex eigenvector `ψ ≠ 0` of
`(undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ)` with eigenvalue `lam`, the eigenvalue is
purely imaginary (`lam.re = 0`) and `star ψ` is an eigenvector with eigenvalue `-lam`. -/
theorem re_eq_zero_of_undampedStateSpaceMatrix_eigenpair {n : Type*} [Fintype n] [DecidableEq n]
    {M K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosSemidef) (dt : ℝ)
    {lam : ℂ} {ψ : n ⊕ n → ℂ} (hψ : ψ ≠ 0)
    (heig : (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) :
    lam.re = 0 ∧
      (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ star ψ = (-lam) • star ψ := by
  let ψ1 : n → ℂ := fun i ↦ ψ (Sum.inl i)
  let ψ2 : n → ℂ := fun i ↦ ψ (Sum.inr i)
  have hψ_split : ψ = Sum.elim ψ1 ψ2 := by ext (i | i) <;> rfl
  have heig' := heig
  rw [hψ_split, undampedStateSpaceMatrix_map_eq, Matrix.fromBlocks_mulVec] at heig'
  have hrow1 : -(((dt : ℂ) ^ 2) • (((M⁻¹).map (algebraMap ℝ ℂ) * K.map (algebraMap ℝ ℂ)) *ᵥ ψ2)) =
      lam • ψ1 := by
    ext i
    have hi := congrFun heig' (Sum.inl i)
    simpa [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec] using hi
  have hrow2 : ψ1 = lam • ψ2 := by
    ext i
    have hi := congrFun heig' (Sum.inr i)
    simpa [Matrix.one_mulVec, Matrix.zero_mulVec] using hi
  have hψ2 : ψ2 ≠ 0 := by
    intro h0
    apply hψ
    have h1 : ψ1 = 0 := by rw [hrow2, h0, smul_zero]
    rw [hψ_split, h1, h0]
    ext (i | i) <;> simp
  have hquad : -(((dt : ℂ) ^ 2) • (K.map (algebraMap ℝ ℂ) *ᵥ ψ2)) =
      (lam ^ 2) • (M.map (algebraMap ℝ ℂ) *ᵥ ψ2) := by
    have hMmap := congrArg (fun v ↦ M.map (algebraMap ℝ ℂ) *ᵥ v) hrow1
    have hMinv : M.map (algebraMap ℝ ℂ) * (M⁻¹).map (algebraMap ℝ ℂ) = 1 := by
      have hM_det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M hM_det,
        Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMinv,
      Matrix.one_mul, hrow2, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, ← sq] at hMmap
    exact hMmap
  have hdot := congrArg (star ψ2 ⬝ᵥ ·) hquad
  rw [dotProduct_neg, dotProduct_smul, dotProduct_smul,
    star_dotProduct_map_mulVec_symm hK.isHermitian,
    star_dotProduct_map_mulVec_symm hM.isHermitian] at hdot
  let yr : n → ℝ := fun i ↦ (ψ2 i).re
  let yi : n → ℝ := fun i ↦ (ψ2 i).im
  have hy_ne : yr ≠ 0 ∨ yi ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ2 (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  let a : ℝ := yr ⬝ᵥ (M *ᵥ yr) + yi ⬝ᵥ (M *ᵥ yi)
  let k : ℝ := yr ⬝ᵥ (K *ᵥ yr) + yi ⬝ᵥ (K *ᵥ yi)
  have ha_pos : 0 < a := by
    rcases hy_ne with hyr | hyi
    · exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hyr)
        (by simpa using hM.posSemidef.dotProduct_mulVec_nonneg yi)
    · exact add_pos_of_nonneg_of_pos (by simpa using hM.posSemidef.dotProduct_mulVec_nonneg yr)
        (by simpa using hM.dotProduct_mulVec_pos hyi)
  have hk_nn : 0 ≤ k := add_nonneg (by simpa using hK.dotProduct_mulVec_nonneg yr)
    (by simpa using hK.dotProduct_mulVec_nonneg yi)
  have hlam2 : lam ^ 2 = ((-(dt ^ 2 * k / a) : ℝ) : ℂ) := by
    have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    refine mul_right_cancel₀ ha_c ?_
    have hdot' : -(dt : ℂ) ^ 2 * (k : ℂ) = lam ^ 2 * (a : ℂ) := by
      simpa [a, k, yr, yi, smul_eq_mul] using hdot
    rw [← hdot']
    push_cast
    field_simp [ha_pos.ne']
  have hre : lam.re = 0 := by
    have him2 : (lam ^ 2).im = 0 := by rw [hlam2, Complex.ofReal_im]
    have hre2 : (lam ^ 2).re = -(dt ^ 2 * k / a) := by rw [hlam2, Complex.ofReal_re]
    rw [sq, Complex.mul_im] at him2
    rw [sq, Complex.mul_re] at hre2
    have him0 : 2 * lam.re * lam.im = 0 := by linarith
    by_contra hre_ne
    have him_eq0 : lam.im = 0 :=
      (mul_eq_zero.mp him0).resolve_left (mul_ne_zero two_ne_zero hre_ne)
    rw [him_eq0, mul_zero, sub_zero] at hre2
    have hpos : 0 < lam.re * lam.re := mul_self_pos.mpr hre_ne
    have hnonpos : -(dt ^ 2 * k / a) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (mul_nonneg (sq_nonneg dt) hk_nn) ha_pos.le)
    linarith
  have hstar : (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ star ψ =
      (-lam) • star ψ := by
    have hconj := congrArg star heig
    have hstar_mv : star ((undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ ψ) =
        (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) *ᵥ star ψ := by
      ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hstar_lam : starRingEnd ℂ lam = -lam := Complex.ext (by simp [hre]) (by simp)
    rw [hstar_mv, Pi.star_def, star_smul, Complex.star_def, hstar_lam] at hconj
    exact hconj
  exact ⟨hre, hstar⟩

/-- Full complex modal eigenvector matrix $\boldsymbol{\Psi}$ (`eq:Analysis-w-def`, line 631)
with columns $\boldsymbol{\psi}_j^+$ (`Sum.inl j`) and $\boldsymbol{\psi}_j^-$ (`Sum.inr j`). -/
noncomputable def undampedModalMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (ω : n → ℝ) (dt : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  let Vc := V.map (algebraMap ℝ ℂ)
  let D := Matrix.diagonal fun j : n ↦ Complex.I * ((ω j * dt : ℝ) : ℂ)
  Matrix.fromBlocks (Vc * D) (Vc * (-D)) Vc Vc

theorem undampedModalMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (ω : n → ℝ) (dt : ℝ) :
    undampedModalMatrix V ω dt =
      Matrix.fromBlocks
        (V.map (algebraMap ℝ ℂ) * Matrix.diagonal fun j : n ↦ Complex.I * ((ω j * dt : ℝ) : ℂ))
        (V.map (algebraMap ℝ ℂ) *
          Matrix.diagonal fun j : n ↦ -(Complex.I * ((ω j * dt : ℝ) : ℂ)))
        (V.map (algebraMap ℝ ℂ)) (V.map (algebraMap ℝ ℂ)) := by
  simp [undampedModalMatrix, Matrix.diagonal_neg]

/-- Left block column `Sum.inl j` of `undampedModalMatrix V ω dt` equals the $+\mathrm{i}$
state-space eigenvector attached to mode column `j`. -/
theorem undampedModalMatrix_col_inl {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (ω : n → ℝ) (dt : ℝ) (j : n) :
    (fun i : n ⊕ n ↦ undampedModalMatrix V ω dt i (Sum.inl j)) =
      undampedStateEigenvector Complex.I (ω j) dt (fun i ↦ V i j) := by
  ext (i | i) <;>
    simp [undampedModalMatrix_def, Matrix.mul_diagonal, undampedStateEigenvector, mul_comm]

/-- Right block column `Sum.inr j` of `undampedModalMatrix V ω dt` equals the $-\mathrm{i}$
state-space eigenvector attached to mode column `j`. -/
theorem undampedModalMatrix_col_inr {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (ω : n → ℝ) (dt : ℝ) (j : n) :
    (fun i : n ⊕ n ↦ undampedModalMatrix V ω dt i (Sum.inr j)) =
      undampedStateEigenvector (-Complex.I) (ω j) dt (fun i ↦ V i j) := by
  ext (i | i) <;>
    simp [undampedModalMatrix_def, Matrix.mul_diagonal, undampedStateEigenvector, mul_comm]

/-- Modal diagonalization identity $\mathbf{A}_0 \boldsymbol{\Psi} = \boldsymbol{\Psi}
\mathrm{diag}(\mathrm{i}\omega_j\Delta t, -\mathrm{i}\omega_j\Delta t)$ under a
`K, M`-pencil eigenbasis. -/
theorem undampedStateSpaceMatrix_mul_undampedModalMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M K V : Matrix n n ℝ} {d ω : n → ℝ} (hKM : Matrix.IsPencilEigenbasis K M V d)
    (hω : ∀ j, ω j ^ 2 = d j) (dt : ℝ) :
    (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ) * undampedModalMatrix V ω dt =
      undampedModalMatrix V ω dt * Matrix.diagonal (Sum.elim
        (fun j : n ↦ Complex.I * ((ω j * dt : ℝ) : ℂ))
        (fun j : n ↦ -(Complex.I * ((ω j * dt : ℝ) : ℂ)))) := by
  have hM : IsUnit M := hKM.isUnit_right
  have hMinvKV : M⁻¹ * K * V = V * Matrix.diagonal d := by
    calc
      M⁻¹ * K * V = M⁻¹ * (K * V) := Matrix.mul_assoc _ _ _
      _ = M⁻¹ * (M * V * Matrix.diagonal d) := by rw [hKM.mul_eq_mul_diagonal]
      _ = (M⁻¹ * M) * V * Matrix.diagonal d := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d := by
        rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mul]
  have hMinvKV_c : (M⁻¹).map (algebraMap ℝ ℂ) * K.map (algebraMap ℝ ℂ) *
        V.map (algebraMap ℝ ℂ) =
      V.map (algebraMap ℝ ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) := by
    let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
    have hmap : fC.mapMatrix (M⁻¹ * K * V) = fC.mapMatrix (V * Matrix.diagonal d) :=
      congrArg fC.mapMatrix hMinvKV
    rw [map_mul, map_mul, map_mul] at hmap
    refine hmap.trans ?_
    ext i j
    simp [fC]
  let lam : n → ℂ := fun j ↦ Complex.I * ((ω j * dt : ℝ) : ℂ)
  let D := Matrix.diagonal lam
  have hDsq : D * D = -(((dt : ℂ) ^ 2) • Matrix.diagonal (fun j ↦ (d j : ℂ))) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [lam, Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      have hd : (d i : ℂ) = ((ω i : ℂ) ^ 2) := by exact_mod_cast (hω i).symm
      rw [hd]
      push_cast
      linear_combination ((ω i : ℂ) * (dt : ℂ)) ^ 2 * Complex.I_sq
    · simp [hij]
  rw [undampedStateSpaceMatrix_map_eq, undampedModalMatrix_def, fromBlocks_diagonal_elim,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.smul_mul, hMinvKV_c,
      Matrix.mul_zero, add_zero, Matrix.mul_assoc, hDsq, Matrix.mul_neg, Matrix.mul_smul]
  · rw [Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.smul_mul, hMinvKV_c,
      Matrix.mul_zero, zero_add, Matrix.mul_assoc, ← Matrix.diagonal_neg, neg_mul_neg, hDsq,
      Matrix.mul_neg, Matrix.mul_smul]
  · simp
  · simp

/-- Determinant formula for `undampedModalMatrix V ω dt`. -/
theorem det_undampedModalMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (ω : n → ℝ) (dt : ℝ) :
    (undampedModalMatrix V ω dt).det =
      (2 : ℂ) ^ Fintype.card n * (V.map (algebraMap ℝ ℂ)).det ^ 2 *
        ∏ j : n, (Complex.I * ((ω j * dt : ℝ) : ℂ)) := by
  let Vc := V.map (algebraMap ℝ ℂ)
  let D := Matrix.diagonal fun j : n ↦ Complex.I * ((ω j * dt : ℝ) : ℂ)
  let E : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 1 (-1) 0 1
  have hE : E.det = 1 := by rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : undampedModalMatrix V ω dt * E =
      Matrix.fromBlocks (Vc * D) (-((2 : ℂ) • (Vc * D))) Vc 0 := by
    rw [undampedModalMatrix_def]
    simp only [E, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_neg]
    congr 1
    · rw [← Matrix.diagonal_neg, Matrix.mul_neg, ← neg_add, ← two_smul ℂ (Vc * D)]
    · rw [neg_add_cancel]
  have hdet_mul := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hE, mul_one,
    Matrix.det_fromBlocks_of_commute_bottom (Commute.zero_right Vc), Matrix.mul_zero, zero_sub,
    Matrix.neg_mul, neg_neg, Matrix.smul_mul, Matrix.det_smul,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_mul
  rw [hdet_mul]
  ring

/-- Invertibility of the full modal eigenvector matrix `undampedModalMatrix V ω dt` whenever
`(K, M)` admits `M`-orthonormal eigenbasis `V`, all natural frequencies are nonzero, and
`dt ≠ 0`. -/
theorem isUnit_undampedModalMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {K M V : Matrix n n ℝ} {d ω : n → ℝ} (hKM : Matrix.IsPencilEigenbasis K M V d)
    (hω : ∀ j, ω j ≠ 0) {dt : ℝ} (hdt : dt ≠ 0) :
    IsUnit (undampedModalMatrix V ω dt) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_undampedModalMatrix, isUnit_iff_ne_zero]
  have hVdet : V.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp hKM.isUnit)
  have hVcdet : (V.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix V).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hVdet
  have hprod : (∏ j : n, (Complex.I * ((ω j * dt : ℝ) : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (hω j) hdt))
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero 2 hVcdet)) hprod

/-- Existence of a full invertible modal eigenbasis and positive natural frequencies
$\omega_j > 0$ ($\omega_j^2 = d_j$) for positive definite stiffness and mass matrices `K, M`
and `dt ≠ 0`. -/
theorem exists_undampedModalMatrix_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {K M : Matrix n n ℝ} (hK : K.PosDef) (hM : M.PosDef) {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ (V : Matrix n n ℝ) (ω : n → ℝ),
      Matrix.IsPencilEigenbasis K M V (fun j ↦ ω j ^ 2) ∧ (∀ j, 0 < ω j) ∧
        IsUnit (undampedModalMatrix V ω dt) := by
  obtain ⟨V, d, hKM, _⟩ := hM.exists_isPencilEigenbasis hK.isHermitian.isSymm
  have hd_pos : ∀ j, 0 < d j := hKM.posDef_iff.mp hK
  let ω : n → ℝ := fun j ↦ Real.sqrt (d j)
  have hω_sq : (fun j ↦ ω j ^ 2) = d := funext fun j ↦ Real.sq_sqrt (hd_pos j).le
  have hω_pos : ∀ j, 0 < ω j := fun j ↦ Real.sqrt_pos.mpr (hd_pos j)
  refine ⟨V, ω, hω_sq ▸ hKM, hω_pos, isUnit_undampedModalMatrix hKM (fun j ↦ (hω_pos j).ne') hdt⟩

/-- Two-way modal decoupling of the continuous-time undamped state-space ODE (`eq:Analysis-w-def`–
`eq:Analytical-w-ODE-omega`): under $\mathbf{z}(s) = \boldsymbol{\Psi}\mathbf{w}(s)$, $\mathbf{z}$
solves $\mathbf{z}' = \mathbf{A}_0\mathbf{z}$ iff each generalized coordinate $w_j^+, w_j^-$ solves
$(w_j^\pm)' = \pm \mathrm{i}\omega_j\Delta t\, w_j^\pm$. -/
theorem isSemilinearMatrixODESolution_undampedState_iff_decoupled {n : Type*} [Fintype n]
    [DecidableEq n] {K M V : Matrix n n ℝ} {d ω : n → ℝ}
    (hKM : Matrix.IsPencilEigenbasis K M V d) (hω : ∀ j, ω j ^ 2 = d j)
    (hω_ne : ∀ j, ω j ≠ 0) {dt : ℝ} (hdt : dt ≠ 0) (w : ℝ → n ⊕ n → ℂ) :
    let Ψ := undampedModalMatrix V ω dt
    let Ac := (undampedStateSpaceMatrix M K dt).map (algebraMap ℝ ℂ)
    (∀ s : ℝ, HasDerivAt (fun r ↦ Ψ *ᵥ w r) (Ac *ᵥ (Ψ *ᵥ w s)) s) ↔
      ∀ s : ℝ,
        (∀ j : n, HasDerivAt (fun r ↦ w r (Sum.inl j))
          ((Complex.I * ((ω j * dt : ℝ) : ℂ)) * w s (Sum.inl j)) s) ∧
        (∀ j : n, HasDerivAt (fun r ↦ w r (Sum.inr j))
          ((-(Complex.I * ((ω j * dt : ℝ) : ℂ))) * w s (Sum.inr j)) s) := by
  intro Ψ Ac
  let Λ : n ⊕ n → ℂ := Sum.elim
    (fun j : n ↦ Complex.I * ((ω j * dt : ℝ) : ℂ))
    (fun j : n ↦ -(Complex.I * ((ω j * dt : ℝ) : ℂ)))
  have hΨ_mul : Ac * Ψ = Ψ * Matrix.diagonal Λ :=
    undampedStateSpaceMatrix_mul_undampedModalMatrix hKM hω dt
  have hΨ_unit : IsUnit Ψ := isUnit_undampedModalMatrix hKM hω_ne hdt
  let LΨ : (n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ) := Matrix.mulVecLin Ψ |>.toContinuousLinearMap
  let LΨinv : (n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ) := Matrix.mulVecLin Ψ⁻¹ |>.toContinuousLinearMap
  have hcomp : ∀ s : ℝ, Ac *ᵥ (Ψ *ᵥ w s) = Ψ *ᵥ (Matrix.diagonal Λ *ᵥ w s) := fun s ↦ by
    rw [Matrix.mulVec_mulVec, hΨ_mul, ← Matrix.mulVec_mulVec]
  constructor
  · intro hz s
    have hzs := (LΨinv.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hz s)
    have hfun : (LΨinv.restrictScalars ℝ ∘ fun r ↦ Ψ *ᵥ w r) = w := by
      ext r k
      change (Ψ⁻¹ *ᵥ (Ψ *ᵥ w r)) k = w r k
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul Ψ ((Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ_unit), Matrix.one_mulVec]
    have hder : LΨinv (Ac *ᵥ (Ψ *ᵥ w s)) = Matrix.diagonal Λ *ᵥ w s := by
      change Ψ⁻¹ *ᵥ (Ac *ᵥ (Ψ *ᵥ w s)) = _
      rw [hcomp s, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul Ψ ((Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ_unit), Matrix.one_mulVec]
    rw [hfun, ContinuousLinearMap.coe_restrictScalars', hder, hasDerivAt_pi] at hzs
    exact ⟨fun j ↦ by simpa [Λ, Matrix.mulVec_diagonal, mul_assoc] using hzs (Sum.inl j),
      fun j ↦ by simpa [Λ, Matrix.mulVec_diagonal, mul_assoc] using hzs (Sum.inr j)⟩
  · intro hw s
    have hws : HasDerivAt w (Matrix.diagonal Λ *ᵥ w s) s := by
      rw [hasDerivAt_pi]
      rintro (j | j)
      · simpa [Λ, Matrix.mulVec_diagonal, mul_assoc] using (hw s).1 j
      · simpa [Λ, Matrix.mulVec_diagonal, mul_assoc] using (hw s).2 j
    have hzs := (LΨ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hws
    have hLΨ_d : (LΨ.restrictScalars ℝ) (Matrix.diagonal Λ *ᵥ w s) = Ac *ᵥ (Ψ *ᵥ w s) := by
      change Ψ *ᵥ (Matrix.diagonal Λ *ᵥ w s) = _
      exact (hcomp s).symm
    change HasDerivAt (LΨ.restrictScalars ℝ ∘ w) _ s at hzs
    rwa [show LΨ.restrictScalars ℝ ∘ w = fun r ↦ Ψ *ᵥ w r from rfl, hLΨ_d] at hzs

/-- Exact continuous-time scalar modal solution (`eq:Analytical-w-sln-general`–
`eq:Analytical-w-sln`): if $w'(s) = \lambda w(s)$ everywhere on $\mathbb{R}$, then
$w(s) = w(0) e^{\lambda s}$, and when $\mathrm{Re}\,\lambda = 0$, the modal amplitude
$\|w(s)\| = \|w(0)\|$ is constant in time. -/
theorem modal_continuous_solution {w : ℝ → ℂ} {lam : ℂ}
    (hw : ∀ s : ℝ, HasDerivAt w (lam * w s) s) (s : ℝ) :
    w s = w 0 * Complex.exp (lam * (s : ℂ)) ∧
      (lam.re = 0 → ‖w s‖ = ‖w 0‖) := by
  let g : ℝ → ℂ := fun r ↦ w r * Complex.exp (-lam * (r : ℂ))
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hexp_c : HasDerivAt (fun x : ℂ ↦ Complex.exp (-lam * x))
        (Complex.exp (-lam * (r : ℂ)) * (-lam)) (r : ℂ) := by
      have hid : HasDerivAt (fun x : ℂ ↦ -lam * x) (-lam * 1) (r : ℂ) :=
        (hasDerivAt_id' (r : ℂ)).const_mul (-lam)
      rw [mul_one] at hid
      exact (Complex.hasDerivAt_exp (-lam * (r : ℂ))).comp (r : ℂ) hid
    have hexp_r : HasDerivAt (fun x : ℝ ↦ Complex.exp (-lam * (x : ℂ)))
        ((-lam) * Complex.exp (-lam * (r : ℂ))) r := by
      simpa only [Function.comp_def, mul_comm (Complex.exp _)] using hexp_c.comp_ofReal
    refine ((hw r).mul hexp_r).congr_deriv ?_
    ring
  have hg_const : g s = g 0 := is_const_of_deriv_eq_zero
    (fun r ↦ (hg_deriv r).differentiableAt) (fun r ↦ (hg_deriv r).deriv) s 0
  have hsol : w s = w 0 * Complex.exp (lam * (s : ℂ)) := by
    have hs := congrArg (· * Complex.exp (lam * (s : ℂ))) hg_const
    dsimp only [g] at hs
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_assoc, ← Complex.exp_add,
      neg_mul, neg_add_cancel, Complex.exp_zero, mul_one] at hs
    exact hs
  refine ⟨hsol, fun hre ↦ ?_⟩
  rw [hsol, norm_mul]
  have hre_z : (lam * (s : ℂ)).re = 0 := by simp [Complex.mul_re, hre]
  rw [Complex.norm_exp, hre_z, Real.exp_zero, mul_one]

/-- Specialization of `modal_continuous_solution` to $\lambda = \mathrm{i}\omega\Delta t$ and
natural period $T = 2\pi / \omega$ (`eq:Analytical-stepping-exact` and `eq:Analytical-w-sln`). -/
theorem modal_continuous_solution_period {w : ℝ → ℂ} {ω dt : ℝ} (hω : ω ≠ 0)
    (hw : ∀ s : ℝ, HasDerivAt w ((Complex.I * ((ω * dt : ℝ) : ℂ)) * w s) s) (t : ℝ) :
    w 1 = w 0 * Complex.exp (Complex.I * ((2 * Real.pi * (dt / undampedPeriod ω) : ℝ) : ℂ)) ∧
      (dt ≠ 0 →
        w (t / dt) =
          w 0 * Complex.exp (Complex.I * ((2 * Real.pi * (t / undampedPeriod ω) : ℝ) : ℂ))) := by
  have h1 := (modal_continuous_solution hw 1).1
  have harg1 : Complex.I * ((ω * dt : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (dt / undampedPeriod ω) : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, mul_one]
    congr 1
    rw [undampedPeriod_def]
    exact_mod_cast (by field_simp [hω] : ω * dt = 2 * Real.pi * (dt / (2 * Real.pi / ω)))
  refine ⟨harg1 ▸ h1, fun hdt ↦ ?_⟩
  have ht := (modal_continuous_solution hw (t / dt)).1
  have hargt : Complex.I * ((ω * dt : ℝ) : ℂ) * ((t / dt : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (t / undampedPeriod ω) : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul]
    congr 1
    rw [undampedPeriod_def]
    exact_mod_cast (by field_simp [hω, hdt] :
      ω * dt * (t / dt) = 2 * Real.pi * (t / (2 * Real.pi / ω)))
  exact hargt ▸ ht

/-- Power eigenvector identity $\mathbf{A}^i \boldsymbol{\psi} = \lambda^i \boldsymbol{\psi}$
(`eq:eigen-powerA-1`). -/
theorem pow_map_mulVec_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {ψ : m → ℂ} {lam : ℂ}
    (hψ : A.map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) (i : ℕ) :
    (A ^ i).map (algebraMap ℝ ℂ) *ᵥ ψ = lam ^ i • ψ := by
  induction i with
  | zero =>
    rw [pow_zero, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.one_mulVec,
      pow_zero, one_smul]
  | succ i ih =>
    rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hψ,
      smul_smul, ← pow_succ]

/-- Polynomial eigenvector identity $p(\mathbf{A}) \boldsymbol{\psi} = p(\lambda) \boldsymbol{\psi}$
(`eq:Analytical-eigen-PQ`). -/
theorem aeval_map_mulVec_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {ψ : m → ℂ} {lam : ℂ}
    (hψ : A.map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) (p : ℝ[X]) :
    (aeval A p).map (algebraMap ℝ ℂ) *ᵥ ψ = (aeval lam p) • ψ := by
  let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hmap_sum : ∀ (s : Finset ℕ) (g : ℕ → Matrix m m ℝ),
      (∑ i ∈ s, g i).map fC = ∑ i ∈ s, (g i).map fC := by
    intro s g
    ext r c
    simp [Matrix.sum_apply]
  rw [Polynomial.aeval_eq_sum_range, hmap_sum, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : ((p.coeff i • A ^ i : Matrix m m ℝ).map fC) =
      (p.coeff i : ℂ) • ((A ^ i).map fC) := by
    ext r s; simp [fC]
  rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, hsmul,
    Matrix.smul_mulVec, pow_map_mulVec_of_mulVec_eq hψ i, smul_smul, Complex.real_smul]

/-- Action of the complexified mixed-order Padé numerator $\mathbf{P}(\mathbf{A})$ on an
eigenvector $\mathbf{A}\boldsymbol{\psi} = \lambda\boldsymbol{\psi}$ scales $\boldsymbol{\psi}$ by
$P_{L,M;\alpha}(\lambda)$. -/
theorem matrixMixedPadeNum_map_mulVec_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    (L M : ℕ) (α : ℝ) {A : Matrix m m ℝ} {ψ : m → ℂ} {lam : ℂ}
    (hψ : A.map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) :
    (matrixMixedPadeNum L M α A).map (algebraMap ℝ ℂ) *ᵥ ψ =
      (aeval lam (Polynomial.mixedPadeExpNum L M α)) • ψ := by
  rw [matrixMixedPadeNum_def]
  exact aeval_map_mulVec_of_mulVec_eq hψ _

/-- Action of the complexified mixed-order Padé denominator $\mathbf{Q}(\mathbf{A})$ on an
eigenvector $\mathbf{A}\boldsymbol{\psi} = \lambda\boldsymbol{\psi}$ scales $\boldsymbol{\psi}$ by
$Q_{L,M;\alpha}(\lambda)$. -/
theorem matrixMixedPadeDenom_map_mulVec_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    (L M : ℕ) (α : ℝ) {A : Matrix m m ℝ} {ψ : m → ℂ} {lam : ℂ}
    (hψ : A.map (algebraMap ℝ ℂ) *ᵥ ψ = lam • ψ) :
    (matrixMixedPadeDenom L M α A).map (algebraMap ℝ ℂ) *ᵥ ψ =
      (aeval lam (Polynomial.mixedPadeExpDenom L M α)) • ψ := by
  rw [matrixMixedPadeDenom_def]
  exact aeval_map_mulVec_of_mulVec_eq hψ _

end UndampedModal

/-! ### Scalar Amplification, Polar Decomposition, Period Error, and Damping Ratio -/

section ScalarQuantities

/-- Mixed-order Padé rational amplification factor $R_{L,M;\alpha}(z) = P_{L,M;\alpha}(z) /
Q_{L,M;\alpha}(z)$ on $\mathbb{C}$ (`eq:Analytical-amplificationFactor`). -/
noncomputable def padeAmplification (L M : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  aeval z (Polynomial.mixedPadeExpNum L M α) / aeval z (Polynomial.mixedPadeExpDenom L M α)

theorem padeAmplification_def (L M : ℕ) (α : ℝ) (z : ℂ) :
    padeAmplification L M α z =
      aeval z (Polynomial.mixedPadeExpNum L M α) / aeval z (Polynomial.mixedPadeExpDenom L M α) :=
  rfl

/-- Modal Padé amplification factor at imaginary eigenvalue $\lambda = \mathrm{i} 2\pi x$ where
$x = \Delta t / T$ (`fig:MathematicaCode`, line 816). -/
noncomputable def padeModeAmplification (L M : ℕ) (α x : ℝ) : ℂ :=
  padeAmplification L M α (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem padeModeAmplification_def (L M : ℕ) (α x : ℝ) :
    padeModeAmplification L M α x =
      padeAmplification L M α (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := rfl

/-- Spectral radius $\rho = |R(\mathrm{i}2\pi x)|$ (`eq:Analytical-rho`). -/
noncomputable def padeSpectralRadius (L M : ℕ) (α x : ℝ) : ℝ :=
  ‖padeModeAmplification L M α x‖

theorem padeSpectralRadius_def (L M : ℕ) (α x : ℝ) :
    padeSpectralRadius L M α x = ‖padeModeAmplification L M α x‖ := rfl

/-- Principal phase angle $\bar{\Omega} = \arg(R)$ in $(-\pi, \pi]$ (`eq:Analytical-arg`). -/
noncomputable def padePhaseAngle (L M : ℕ) (α x : ℝ) : ℝ :=
  (padeModeAmplification L M α x).arg

theorem padePhaseAngle_def (L M : ℕ) (α x : ℝ) :
    padePhaseAngle L M α x = (padeModeAmplification L M α x).arg := rfl

/-- Positive-shifted phase angle matching `myArg[x, R]` in `fig:MathematicaCode` (line 822):
adds $2\pi$ when $\mathrm{Im}(R) < 0$ or $1 < x$. -/
noncomputable def padePosPhaseAngle (L M : ℕ) (α x : ℝ) : ℝ :=
  let R := padeModeAmplification L M α x
  if R.im < 0 ∨ 1 < x then R.arg + 2 * Real.pi else R.arg

theorem padePosPhaseAngle_def (L M : ℕ) (α x : ℝ) :
    padePosPhaseAngle L M α x =
      if (padeModeAmplification L M α x).im < 0 ∨ 1 < x then
        (padeModeAmplification L M α x).arg + 2 * Real.pi
      else (padeModeAmplification L M α x).arg := rfl

/-- Numerical angular frequency $\bar{\omega} = \bar{\Omega} / \Delta t$
(`eq:Analytical-stepping-omega`). -/
noncomputable def padeNumericalFreq (Ωbar dt : ℝ) : ℝ := Ωbar / dt

theorem padeNumericalFreq_def (Ωbar dt : ℝ) : padeNumericalFreq Ωbar dt = Ωbar / dt := rfl

/-- Numerical period $\bar{T} = 2\pi / \bar{\omega} = 2\pi \Delta t / \bar{\Omega}$
(`eq:Analytical-stepping-T`). -/
noncomputable def padeNumericalPeriod (Ωbar dt : ℝ) : ℝ := 2 * Real.pi * dt / Ωbar

theorem padeNumericalPeriod_def (Ωbar dt : ℝ) :
    padeNumericalPeriod Ωbar dt = 2 * Real.pi * dt / Ωbar := rfl

/-- Relative period error $(\bar{T} - T)/T = 2\pi (\Delta t / T) / \bar{\Omega} - 1$
(`eq:Analytical-stepping-periodError`). -/
noncomputable def padeRelativePeriodError (x Ωbar : ℝ) : ℝ := 2 * Real.pi * x / Ωbar - 1

theorem padeRelativePeriodError_def (x Ωbar : ℝ) :
    padeRelativePeriodError x Ωbar = 2 * Real.pi * x / Ωbar - 1 := rfl

/-- Numerical damping ratio $\bar{\zeta} = -\ln \rho / \bar{\Omega}$
(`eq:Analytical-dampingRatio`). -/
noncomputable def padeDampingRatio (ρ Ωbar : ℝ) : ℝ := -Real.log ρ / Ωbar

theorem padeDampingRatio_def (ρ Ωbar : ℝ) :
    padeDampingRatio ρ Ωbar = -Real.log ρ / Ωbar := rfl

/-- Amplitude ratio after $N_p$ periods $\rho^{N_p / x}$ (`eq:Analytical-amplitudeRatio1`,
`eq:Analytical-amplitudeRatioNp`). -/
noncomputable def padeAmplitudeRatio (ρ x Np : ℝ) : ℝ := ρ ^ (Np / x)

theorem padeAmplitudeRatio_def (ρ x Np : ℝ) : padeAmplitudeRatio ρ x Np = ρ ^ (Np / x) := rfl

/-- Polar decomposition (`eq:Analytical-R-polar`, `eq:Analytical-R-dt`):
$R = \rho e^{\mathrm{i}\bar{\Omega}}$ for both `padePhaseAngle` and `padePosPhaseAngle`. -/
theorem padeModeAmplification_polar (L M : ℕ) (α x : ℝ) :
    padeModeAmplification L M α x =
      (padeSpectralRadius L M α x : ℂ) *
        Complex.exp ((padePhaseAngle L M α x : ℂ) * Complex.I) ∧
    padeModeAmplification L M α x =
      (padeSpectralRadius L M α x : ℂ) *
        Complex.exp ((padePosPhaseAngle L M α x : ℂ) * Complex.I) := by
  refine ⟨(Complex.norm_mul_exp_arg_mul_I (padeModeAmplification L M α x)).symm, ?_⟩
  rw [padePosPhaseAngle_def, padeSpectralRadius_def]
  split_ifs
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Phase-normalized ratio $R / \rho = e^{\mathrm{i}\bar{\Omega}}$ whenever $R \ne 0$
(`fig:MathematicaCode`, line 820, Section `\label{subsec:Period-error}`, line 1039). -/
theorem padeModeAmplification_div_spectralRadius {L M : ℕ} {α x : ℝ}
    (hR : padeModeAmplification L M α x ≠ 0) :
    padeModeAmplification L M α x / (padeSpectralRadius L M α x : ℂ) =
      Complex.exp ((padePhaseAngle L M α x : ℂ) * Complex.I) ∧
    padeModeAmplification L M α x / (padeSpectralRadius L M α x : ℂ) =
      Complex.exp ((padePosPhaseAngle L M α x : ℂ) * Complex.I) := by
  have hρ : (padeSpectralRadius L M α x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hR)
  obtain ⟨hp1, hp2⟩ := padeModeAmplification_polar L M α x
  exact ⟨by rw [div_eq_iff hρ, hp1, mul_comm], by rw [div_eq_iff hρ, hp2, mul_comm]⟩

/-- Discrete step power and period/damping algebraic identities (`eq:Analytical-w-sln-discrete`,
`eq:Analytical-stepping-periodError`, `eq:Analytical-dampingRatio-def`–
`eq:Analytical-dampingRatio`). -/
theorem discrete_modal_polar_identities {L M : ℕ} {α x dt : ℝ} (w₀ : ℂ) (n : ℕ)
    (hdt : dt ≠ 0) (hΩ : padePosPhaseAngle L M α x ≠ 0) :
    let ρ := padeSpectralRadius L M α x
    let Ωbar := padePosPhaseAngle L M α x
    let ωbar := padeNumericalFreq Ωbar dt
    let Tbar := padeNumericalPeriod Ωbar dt
    let ζbar := padeDampingRatio ρ Ωbar
    let t_n : ℝ := (n : ℝ) * dt
    w₀ * padeModeAmplification L M α x ^ n =
        w₀ * (ρ ^ n : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (t_n / Tbar) : ℝ) : ℂ)) ∧
      (0 < ρ →
        w₀ * (ρ ^ n : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (t_n / Tbar) : ℝ) : ℂ)) =
          w₀ * (Real.exp (-ζbar * ωbar * t_n) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (t_n / Tbar) : ℝ) : ℂ))) ∧
      (∀ {T : ℝ}, T ≠ 0 → x = dt / T →
        (Tbar - T) / T = padeRelativePeriodError x Ωbar) := by
  intro ρ Ωbar ωbar Tbar ζbar t_n
  have hTbar : 2 * Real.pi * (t_n / Tbar) = (n : ℝ) * Ωbar := by
    dsimp only [Tbar, t_n, padeNumericalPeriod_def]
    field_simp [hdt, hΩ]
  refine ⟨?_, fun hρ ↦ ?_, fun {T} hT hx ↦ ?_⟩
  · have hpolar := (padeModeAmplification_polar L M α x).2
    rw [hTbar, hpolar, mul_pow, mul_assoc]
    congr 2
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  · have hr : ρ ^ n = Real.exp (-ζbar * ωbar * t_n) := by
      have hΩ' : Ωbar ≠ 0 := hΩ
      dsimp only [ζbar, ωbar, t_n, padeDampingRatio_def, padeNumericalFreq_def]
      have harg : -(-Real.log ρ / Ωbar) * (Ωbar / dt) * ((n : ℝ) * dt) =
          (n : ℝ) * Real.log ρ := by
        field_simp [hΩ', hdt]
      rw [harg, Real.exp_nat_mul, Real.exp_log hρ]
    have hamp : (ρ ^ n : ℂ) = (Real.exp (-ζbar * ωbar * t_n) : ℂ) := by exact_mod_cast hr
    rw [hamp]
  · dsimp only [Tbar, padeNumericalPeriod_def, padeRelativePeriodError_def]
    rw [hx]
    field_simp [hT, hΩ]

end ScalarQuantities

/-! ### Undamped Modal Padé Stepping Decoupling -/

section PadeModalDecoupling

/-- Two-way modal decoupling of the free-vibration Padé time-stepping equation
$\mathbf{Q}(\mathbf{A}_0)\mathbf{z}_n = \mathbf{P}(\mathbf{A}_0)\mathbf{z}_{n-1}$
(`eq:Analytical-stepping`, `eq:eq:Analytical-stepping-decoupled`, `eq:Analytical-stepping-w-eq`). -/
theorem isPadeStepping_undamped_iff_decoupled {n : Type*} [Fintype n] [DecidableEq n]
    (L M : ℕ) (α : ℝ) {K M₀ V : Matrix n n ℝ} {d ω : n → ℝ}
    (hKM : Matrix.IsPencilEigenbasis K M₀ V d) (hω : ∀ j, ω j ^ 2 = d j)
    (hω_ne : ∀ j, ω j ≠ 0) {dt : ℝ} (hdt : dt ≠ 0) (wNext wPrev : n ⊕ n → ℂ) :
    let Ψ := undampedModalMatrix V ω dt
    let A₀ := undampedStateSpaceMatrix M₀ K dt
    ((matrixMixedPadeDenom L M α A₀).map (algebraMap ℝ ℂ) *ᵥ (Ψ *ᵥ wNext) =
        (matrixMixedPadeNum L M α A₀).map (algebraMap ℝ ℂ) *ᵥ (Ψ *ᵥ wPrev)) ↔
      (∀ j : n,
        (aeval (Complex.I * ((ω j * dt : ℝ) : ℂ)) (Polynomial.mixedPadeExpDenom L M α) *
            wNext (Sum.inl j) =
          aeval (Complex.I * ((ω j * dt : ℝ) : ℂ)) (Polynomial.mixedPadeExpNum L M α) *
            wPrev (Sum.inl j)) ∧
        (aeval (-(Complex.I * ((ω j * dt : ℝ) : ℂ))) (Polynomial.mixedPadeExpDenom L M α) *
            wNext (Sum.inr j) =
          aeval (-(Complex.I * ((ω j * dt : ℝ) : ℂ))) (Polynomial.mixedPadeExpNum L M α) *
            wPrev (Sum.inr j))) := by
  intro Ψ A₀
  have hM₀ : IsUnit M₀ := hKM.isUnit_right
  have hΨ_unit : IsUnit Ψ := isUnit_undampedModalMatrix hKM hω_ne hdt
  let Λ : n ⊕ n → ℂ := Sum.elim
    (fun j : n ↦ Complex.I * ((ω j * dt : ℝ) : ℂ))
    (fun j : n ↦ -(Complex.I * ((ω j * dt : ℝ) : ℂ)))
  have hcol_eig : ∀ k : n ⊕ n,
      A₀.map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ Ψ i k) = Λ k • (fun i ↦ Ψ i k) := by
    rintro (j | j)
    · rw [undampedModalMatrix_col_inl]
      exact (undampedStateSpaceMatrix_mulVec_eigenvector_I_pair hM₀
        (hω j ▸ hKM.isPencilEigenpair j) (dt := dt)).1
    · rw [undampedModalMatrix_col_inr]
      exact (undampedStateSpaceMatrix_mulVec_eigenvector_I_pair hM₀
        (hω j ▸ hKM.isPencilEigenpair j) (dt := dt)).2
  have hlin : ∀ w : n ⊕ n → ℂ, Ψ *ᵥ w = ∑ k : n ⊕ n, w k • (fun i ↦ Ψ i k) := fun w ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hpoly_Ψ : ∀ (p : ℝ[X]) (w : n ⊕ n → ℂ),
      (aeval A₀ p).map (algebraMap ℝ ℂ) *ᵥ (Ψ *ᵥ w) =
        Ψ *ᵥ (fun k ↦ aeval (Λ k) p * w k) := fun p w ↦ by
    rw [hlin w, hlin (fun k ↦ aeval (Λ k) p * w k), Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, aeval_map_mulVec_of_mulVec_eq (hcol_eig k) p, smul_smul, mul_comm (w k)]
  rw [matrixMixedPadeDenom_def, matrixMixedPadeNum_def,
    hpoly_Ψ (Polynomial.mixedPadeExpDenom L M α) wNext,
    hpoly_Ψ (Polynomial.mixedPadeExpNum L M α) wPrev,
    (Matrix.mulVec_injective_iff_isUnit.mpr hΨ_unit).eq_iff]
  constructor
  · intro heq j
    exact ⟨by simpa [Λ] using congrFun heq (Sum.inl j),
      by simpa [Λ] using congrFun heq (Sum.inr j)⟩
  · intro heq
    ext (j | j)
    · simpa [Λ] using (heq j).1
    · simpa [Λ] using (heq j).2

/-- Modal amplification trajectory theorem for free-vibration `IsPadeSteppingEq` in the Ehle
regime ($1 \le M$, $M - 2 \le L \le M$, $\alpha \in [0, 1]$): transforming any real stepping
sequence `z : ℕ → n ⊕ n → ℝ` via `w step := (undampedModalMatrix V ω dt)⁻¹ *ᵥ (fC ∘ z step)`
decouples every step into
`w (step + 1) (Sum.inl j) = padeModeAmplification L M α (dt / T j) * w step (Sum.inl j)` and
`w step (Sum.inl j) = padeModeAmplification L M α (dt / T j) ^ step * w 0 (Sum.inl j)`. -/
theorem isPadeSteppingEq_undamped_modal_trajectory {n : Type*} [Fintype n] [DecidableEq n]
    {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {K M₀ V : Matrix n n ℝ} {d ω : n → ℝ}
    (hKM : Matrix.IsPencilEigenbasis K M₀ V d) (hω : ∀ j, ω j ^ 2 = d j)
    (hω_ne : ∀ j, ω j ≠ 0) {dt : ℝ} (hdt : dt ≠ 0) {z : ℕ → n ⊕ n → ℝ}
    (hz : ∀ step : ℕ, IsPadeSteppingEq L M α (undampedStateSpaceMatrix M₀ K dt)
      (z (step + 1)) (z step) 0 0) :
    let Ψ := undampedModalMatrix V ω dt
    let fC := algebraMap ℝ ℂ
    let w : ℕ → n ⊕ n → ℂ := fun step ↦ Ψ⁻¹ *ᵥ (fC ∘ z step)
    (∀ step : ℕ, ∀ j : n,
      w (step + 1) (Sum.inl j) =
        padeModeAmplification L M α (dt / undampedPeriod (ω j)) * w step (Sum.inl j)) ∧
    (∀ step : ℕ, ∀ j : n,
      w step (Sum.inl j) =
        padeModeAmplification L M α (dt / undampedPeriod (ω j)) ^ step * w 0 (Sum.inl j)) := by
  intro Ψ fC w
  have hΨ_unit : IsUnit Ψ := isUnit_undampedModalMatrix hKM hω_ne hdt
  have hΨ_mul_inv : ∀ step : ℕ, Ψ *ᵥ w step = fC ∘ z step := fun step ↦ by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Ψ ((Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ_unit), Matrix.one_mulVec]
  have hstep_dec : ∀ step : ℕ, ∀ j : n,
      w (step + 1) (Sum.inl j) =
        padeModeAmplification L M α (dt / undampedPeriod (ω j)) * w step (Sum.inl j) := by
    intro step j
    have hpe := (isPadeSteppingEq_iff L M α (undampedStateSpaceMatrix M₀ K dt)
      (z (step + 1)) (z step) 0 0).mp (hz step)
    rw [padeSteppingRHS_zero_forcing] at hpe
    have hpe_c :
        (matrixMixedPadeDenom L M α (undampedStateSpaceMatrix M₀ K dt)).map (algebraMap ℝ ℂ) *ᵥ
            (Ψ *ᵥ w (step + 1)) =
          (matrixMixedPadeNum L M α (undampedStateSpaceMatrix M₀ K dt)).map (algebraMap ℝ ℂ) *ᵥ
            (Ψ *ᵥ w step) := by
      rw [hΨ_mul_inv (step + 1), hΨ_mul_inv step]
      ext i
      have hi := congrArg (algebraMap ℝ ℂ) (congrFun hpe i)
      simpa [fC, Matrix.mulVec, dotProduct] using hi
    have hmod := ((isPadeStepping_undamped_iff_decoupled L M α hKM hω hω_ne hdt
      (w (step + 1)) (w step)).mp hpe_c j).1
    have hlam : Complex.I * ((ω j * dt : ℝ) : ℂ) =
        (((2 * Real.pi * (dt / undampedPeriod (ω j)) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_comm Complex.I]
      congr 1
      rw [undampedPeriod_def]
      exact_mod_cast (by field_simp [hω_ne j] :
        ω j * dt = 2 * Real.pi * (dt / (2 * Real.pi / ω j)))
    have hq_ne :
        aeval (Complex.I * ((ω j * dt : ℝ) : ℂ)) (Polynomial.mixedPadeExpDenom L M α) ≠ 0 :=
      Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 (by simp)
    rw [padeModeAmplification_def, padeAmplification_def, ← hlam, div_mul_eq_mul_div,
      eq_div_iff hq_ne]
    linear_combination hmod
  refine ⟨hstep_dec, fun step j ↦ ?_⟩
  induction step with
  | zero => simp
  | succ k ih => rw [hstep_dec k j, ih, pow_succ', mul_assoc]

end PadeModalDecoupling

/-! ### Spectral Radius, Diagonal Preservation, and High-Frequency Limits -/

section SpectralRadiusAnalysis

/-- Diagonal Padé reflection symmetry $\mathbf{Q}_{M/M}(\mathbf{A}) = \mathbf{P}_{M/M}(-\mathbf{A})$
(`eq:Pade-diag-PQ`). -/
theorem matrixMixedPadeDenom_diag_eq_num_neg {m : Type*} [Fintype m] [DecidableEq m]
    (M : ℕ) (α : ℝ) (A : Matrix m m ℝ) :
    matrixMixedPadeDenom M M α A = matrixMixedPadeNum M M α (-A) := by
  rw [matrixMixedPadeDenom_diag, matrixMixedPadeNum_diag,
    ← Polynomial.scaledPadeExpNum_diag_comp_neg_X M, Polynomial.map_comp,
    Polynomial.map_neg, Polynomial.map_X, Polynomial.aeval_comp, Polynomial.aeval_neg,
    Polynomial.aeval_X]

/-- For diagonal Padé $(M, M)$, the spectral radius equals $1$ at every step size
(`eq:Pade-diag-rho`), and consequently the numerical damping ratio vanishes identically. -/
theorem padeSpectralRadius_diag (M : ℕ) (α x : ℝ) :
    padeSpectralRadius M M α x = 1 ∧
      padeDampingRatio (padeSpectralRadius M M α x) (padePosPhaseAngle M M α x) = 0 := by
  have hρ : padeSpectralRadius M M α x = 1 := by
    let z : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
    let P : ℝ[X] := (Polynomial.scaledPadeExpNum M M).map (algebraMap ℚ ℝ)
    let Q : ℝ[X] := (Polynomial.scaledPadeExpDenom M M).map (algebraMap ℚ ℝ)
    have hR : padeModeAmplification M M α x = aeval z P / aeval z Q := by
      rw [padeModeAmplification_def, padeAmplification_def,
        Polynomial.mixedPadeExpNum_diag, Polynomial.mixedPadeExpDenom_diag]
    have hconj : starRingEnd ℂ (aeval z P) = aeval (-z) P := by
      rw [aeval_def, Polynomial.hom_eval₂]
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
        ext r; simp
      have hz : starRingEnd ℂ z = -z := by apply Complex.ext <;> simp [z]
      rw [hcomp, hz, ← aeval_def]
    have hPQ : aeval (-z) P = aeval z Q := by
      dsimp [P, Q]
      rw [← Polynomial.scaledPadeExpNum_diag_comp_neg_X M, Polynomial.map_comp,
        Polynomial.map_neg, Polynomial.map_X, Polynomial.aeval_comp, Polynomial.aeval_neg,
        Polynomial.aeval_X]
    have hnorm : ‖aeval z P‖ = ‖aeval z Q‖ := by
      rw [← hPQ, ← hconj, Complex.norm_conj]
    have hq_ne : aeval z Q ≠ 0 := by
      cases M with
      | zero =>
        have hQ0 : Polynomial.scaledPadeExpDenom 0 0 = 1 := by
          ext j
          rw [Polynomial.coeff_scaledPadeExpDenom, Polynomial.coeff_one]
          cases j <;> simp
        simp [Q, hQ0]
      | succ k =>
        have hq := Polynomial.aeval_mixedPadeExpDenom_ne_zero (L := k + 1) (M := k + 1)
          (Nat.succ_pos k) (by omega) le_rfl (α := 1) zero_le_one le_rfl
          (z := z) (by simp [z])
        rwa [Polynomial.mixedPadeExpDenom_diag] at hq
    rw [padeSpectralRadius_def, hR, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hq_ne)]
  exact ⟨hρ, by rw [hρ, padeDampingRatio_def, Real.log_one, neg_zero, zero_div]⟩

/-- At $\alpha = 1$, mixed-order Padé reduces to diagonal Padé and has spectral radius $1$
everywhere. -/
theorem padeSpectralRadius_one (L M : ℕ) (x : ℝ) :
    padeSpectralRadius L M 1 x = 1 := by
  have h1 : padeModeAmplification L M 1 x = padeModeAmplification M M 1 x := by
    simp [padeModeAmplification_def, padeAmplification_def]
  rw [padeSpectralRadius_def, h1, ← padeSpectralRadius_def]
  exact (padeSpectralRadius_diag M 1 x).1

/-- Throughout the Ehle $A$-stability regime ($1 \le M$, $M - 2 \le L \le M$, $\alpha \in [0, 1]$),
the spectral radius satisfies $\rho \le 1$ at every step size (`subsec:Spectral-radius`). -/
theorem padeSpectralRadius_le_one {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    padeSpectralRadius L M α x ≤ 1 := by
  rw [padeSpectralRadius_def, padeModeAmplification_def, padeAmplification_def]
  exact Polynomial.isAStableAmplification_mixedPadeExp hM hML hLM hα0 hα1
    (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) (by simp)

/-- Closed-form imaginary-axis dissipation identity: for $1 \le M$, $M - 2 \le L < M$, and
$\alpha \in [0, 1]$,
$$1 - \rho^2 = \frac{(1 - \alpha^2)(2\pi x)^{2M}}{\|Q_{L,M;\alpha}(2\pi x \mathrm{i})\|^2}.$$ -/
theorem one_sub_sq_padeSpectralRadius {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L < M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    1 - padeSpectralRadius L M α x ^ 2 =
      (1 - α ^ 2) * (2 * Real.pi * x) ^ (2 * M) /
        ‖aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          (Polynomial.mixedPadeExpDenom L M α)‖ ^ 2 := by
  have hQ0 : (Polynomial.mixedPadeExpDenom L M α).eval 0 ≠ 0 :=
    (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne'
  have hq_ne : aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      (Polynomial.mixedPadeExpDenom L M α) ≠ 0 :=
    Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM.le hα0 hα1 (by simp)
  have hnorm_ne : ‖aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      (Polynomial.mixedPadeExpDenom L M α)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_ne)
  have henergy := Polynomial.norm_sq_aeval_imag_mixedPadeExpDenom_sub hM hML hLM hQ0
    (2 * Real.pi * x)
  rw [padeSpectralRadius_def, padeModeAmplification_def, padeAmplification_def, norm_div, div_pow]
  field_simp [hnorm_ne]
  exact henergy

/-- Strict dissipation $\rho < 1$ whenever $1 \le M$, $M - 2 \le L < M$, $0 \le \alpha < 1$, and
$x \ne 0$ (line 973). -/
theorem padeSpectralRadius_lt_one_of_lt {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L < M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {x : ℝ} (hx : x ≠ 0) :
    padeSpectralRadius L M α x < 1 := by
  have hsub := one_sub_sq_padeSpectralRadius hM hML hLM hα0 hα1.le x
  have hq_ne : aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      (Polynomial.mixedPadeExpDenom L M α) ≠ 0 :=
    Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM.le hα0 hα1.le (by simp)
  have hq_pos : 0 < ‖aeval (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      (Polynomial.mixedPadeExpDenom L M α)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hq_ne) 2
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hy_pos : 0 < (2 * Real.pi * x) ^ (2 * M) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx)) M
  have hpos : 0 < 1 - padeSpectralRadius L M α x ^ 2 := by
    rw [hsub]
    exact div_pos (mul_pos h1α hy_pos) hq_pos
  have hnn : 0 ≤ padeSpectralRadius L M α x := norm_nonneg _
  nlinarith

/-- High-frequency amplification limit (`eq:Pade-sbudiag-rho-infty-1`): for $L < M$, as
$x \to +\infty$, `padeModeAmplification L M α x → (-1) ^ M * α` and
`padeSpectralRadius L M α x → |α|` (so `→ α` when `0 ≤ α`, and `→ 0` at `α = 0` for
$L$-stability, `eq:Pade-sbudiag-rho-infty`). -/
theorem tendsto_padeModeAmplification_atTop {L M : ℕ} (hLM : L < M) (α : ℝ) :
    Tendsto (padeModeAmplification L M α) atTop (𝓝 ((-1 : ℂ) ^ M * α)) := by
  have hcob : Tendsto (fun x : ℝ ↦ (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
      atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hnorm : (fun x : ℝ ↦ ‖(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)‖) =
        fun x : ℝ ↦ 2 * Real.pi * |x| := by
      ext x
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hpi]
    rw [hnorm]
    exact Tendsto.const_mul_atTop hpi (tendsto_abs_atTop_atTop.comp tendsto_id)
  have hcomp := (Polynomial.tendsto_mixedPadeExp_cobounded hLM α).comp hcob
  rw [show padeModeAmplification L M α =
      (fun z : ℂ ↦ aeval z (Polynomial.mixedPadeExpNum L M α) /
        aeval z (Polynomial.mixedPadeExpDenom L M α)) ∘
        fun x : ℝ ↦ (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by
    ext x; rw [Function.comp_apply, padeModeAmplification_def, padeAmplification_def]]
  exact hcomp

/-- High-frequency spectral radius limit: for $L < M$ and $\alpha \ge 0$,
$\lim_{x \to +\infty} \rho_{L,M;\alpha}(x) = \alpha$. -/
theorem tendsto_padeSpectralRadius_atTop {L M : ℕ} (hLM : L < M) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (padeSpectralRadius L M α) atTop (𝓝 α) := by
  have hnorm := (tendsto_padeModeAmplification_atTop hLM α).norm
  have hlim : ‖(-1 : ℂ) ^ M * (α : ℂ)‖ = α := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hα]
  rw [hlim] at hnorm
  rw [show padeSpectralRadius L M α = fun x ↦ ‖padeModeAmplification L M α x‖ by
    ext x; rw [padeSpectralRadius_def]]
  exact hnorm

/-- Sub-diagonal $L$-stability limit: for $L < M$ and $\alpha = 0$,
$\lim_{x \to +\infty} \rho_{L,M;0}(x) = 0$. -/
theorem tendsto_padeSpectralRadius_zero_atTop {L M : ℕ} (hLM : L < M) :
    Tendsto (padeSpectralRadius L M 0) atTop (𝓝 0) :=
  tendsto_padeSpectralRadius_atTop hLM le_rfl

end SpectralRadiusAnalysis

/-! ### Coupled 2-DOF Undamped Modal Witness -/

section ConcreteWitnesses

/-- Non-vacuous intended-domain witness on `(coupledStiffTwo, coupledMassTwo)`: existence of an
invertible complex modal matrix `Ψ`, strictly positive natural frequencies `ω`, and full modal
decoupling of the mixed-order Padé stepping equation at `dt = 1 / 2`. -/
theorem coupledTwo_undamped_modal_witness {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (z0 : Fin 2 ⊕ Fin 2 → ℝ) :
    let dt : ℝ := 1 / 2
    let A₀ := undampedStateSpaceMatrix coupledMassTwo coupledStiffTwo dt
    let z := padeTrajectory L M α A₀ z0 0 0
    ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ),
      Matrix.IsPencilEigenbasis coupledStiffTwo coupledMassTwo V (fun j ↦ ω j ^ 2) ∧
        (∀ j, 0 < ω j) ∧ IsUnit (undampedModalMatrix V ω dt) ∧
        ∀ step : ℕ, ∀ j : Fin 2,
          ((undampedModalMatrix V ω dt)⁻¹ *ᵥ (algebraMap ℝ ℂ ∘ z step)) (Sum.inl j) =
            padeModeAmplification L M α (dt / undampedPeriod (ω j)) ^ step *
              ((undampedModalMatrix V ω dt)⁻¹ *ᵥ (algebraMap ℝ ℂ ∘ z 0)) (Sum.inl j) := by
  intro dt A₀ z
  have hdt : dt ≠ 0 := by norm_num [dt]
  obtain ⟨V, ω, hKM, hω_pos, hΨ⟩ := exists_undampedModalMatrix_of_posDef
    posDef_coupledStiffTwo posDef_coupledMassTwo hdt
  have hQ : IsUnit (matrixMixedPadeDenom L M α A₀) := by
    dsimp only [A₀]
    rw [undampedStateSpaceMatrix_eq_stateSpaceMatrix_zero]
    exact isUnit_matrixMixedPadeDenom_stateSpaceMatrix hM hML hLM hα0 hα1
      posDef_coupledMassTwo Matrix.PosSemidef.zero posDef_coupledStiffTwo.posSemidef (by norm_num)
  have htraj := (isPadeSteppingEq_undamped_modal_trajectory hM hML hLM hα0 hα1 hKM
    (fun _ ↦ rfl) (fun j ↦ (hω_pos j).ne') hdt
    (fun step ↦ isPadeSteppingEq_padeTrajectory hQ z0 0 0 step)).2
  exact ⟨V, ω, hKM, hω_pos, hΨ, htraj⟩

end ConcreteWitnesses

end Papers.arxiv_2206_04183
