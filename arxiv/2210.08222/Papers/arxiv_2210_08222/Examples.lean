/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Papers.arxiv_2210_08222.Dynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Electromagnetism Parameterization and Plane-Wave Example

This module formalizes Section 4 (*Electromagnetism -- examples*, Eqs. (27)–(31)) and
Section 4.1 (*Example: Plane wave*, Eqs. (32)–(33)) of Zatloukal and Vedl
(`arXiv:2210.08222`). Section 4.2 (Dirac magnetic monopole) and Appendix A (universal
rotating blade via Darboux coordinates) are formalized in `MonopoleDarboux.lean`.

* **Section 4 ($n = 1$, $N = 2$ parameterization, Eqs. (27)–(31))**:
  For three real functions $\alpha, \beta, \rho : \mathbb{R}^d \to \mathbb{R}$, the normalized
  column vector
  $$V = \begin{pmatrix} e^{i\alpha} \cos\rho \\ e^{i\beta} \sin\rho \end{pmatrix}$$
  satisfies $V^\dagger V = 1$, produces the rotating blade
  $$R = 2 V V^\dagger - I = \begin{pmatrix} \cos 2\rho & e^{i(\alpha - \beta)} \sin 2\rho \\
    e^{-i(\alpha - \beta)} \sin 2\rho & -\cos 2\rho \end{pmatrix}$$
  (manifestly invariant under a common shift $(\alpha, \beta) \mapsto (\alpha + \gamma,
  \beta + \gamma)$), solves Eq. (3) for the $U(1)$ potential
  $$A_\mu = \cos^2\rho\,\partial_\mu \alpha + \sin^2\rho\,\partial_\mu \beta,$$
  or $A = \cos^2\rho\,d\alpha + \sin^2\rho\,d\beta$ as a differential $1$-form, and has
  decomposable Faraday curvature $2$-form $F = dA = d(\cos^2\rho) \wedge d(\alpha - \beta)$:
  $$F_{\mu\nu} = \partial_\mu(\cos^2\rho)\,\partial_\nu(\alpha - \beta) -
    \partial_\nu(\cos^2\rho)\,\partial_\mu(\alpha - \beta),$$
  whose canonical Pfaffian vanishes identically on $\mathbb{R}^4$ ($F \wedge F = 0$, i.e.
  $\mathbf{B} \cdot \mathbf{E} = 0$). The orthogonal complement vector
  $$W = \begin{pmatrix} -e^{-i\beta} \sin\rho \\ e^{-i\alpha} \cos\rho \end{pmatrix}$$
  satisfies $W^\dagger W = 1$, $V^\dagger W = 0$, $V V^\dagger + W W^\dagger = I_2$,
  complementary connection $C_\mu = -A_\mu$, and complementary field strength
  $G_{\mu\nu} = -F_{\mu\nu}$.
* **Section 4.1 (Plane wave, Eqs. (32)–(33))**:
  For wave-vector $k \in \mathbb{R}^d$ and polarization $n \in \mathbb{R}^d$, the plane-wave
  four-potential $A_\mu(x) = n_\mu \sin(k \cdot x)$ is realized by
  $\alpha(x) = n \cdot x$, $\beta(x) = -n \cdot x$, $\rho(x) = \tfrac{1}{2} k \cdot x -
  \tfrac{\pi}{4}$. We compute $F_{\mu\nu}(x) = (k_\mu n_\nu - k_\nu n_\mu)\cos(k \cdot x)$,
  characterize vacuum Maxwell solutions ($\partial^\mu F_{\mu\nu} = 0$), and prove that the
  modified frame-varied Maxwell equation $(\partial^\mu F_{\mu\nu}) \partial^\nu R = 0$
  (Eq. (23)) holds everywhere on $\mathbb{R}^d$ (for $k \ne 0$) if and only if
  $$(k_\mu k^\mu)(n_\nu n^\nu) = (k_\mu n^\mu)^2,$$
  strictly generalizing the vacuum Maxwell condition $k_\mu k^\mu = k_\mu n^\mu = 0$,
  together with an explicit 4D Minkowski non-Maxwell plane-wave solution of Eq. (23).

## Main declarations

* `Papers.arxiv_2210_08222.Examples.emFrame`,
  `Papers.arxiv_2210_08222.Examples.emComplement`,
  `Papers.arxiv_2210_08222.Examples.emBladeMatrix`,
  `Papers.arxiv_2210_08222.Examples.emPotentialForm`: $V$, $W$, $R$, and the $1$-form $A$.
* `Papers.arxiv_2210_08222.Examples.emFrame_iso`,
  `Papers.arxiv_2210_08222.Examples.emFrame_rotatingBlade`,
  `Papers.arxiv_2210_08222.Examples.emBladeMatrix_shift`,
  `Papers.arxiv_2210_08222.Examples.emFrame_potOfFrame`,
  `Papers.arxiv_2210_08222.Examples.emPotentialForm_basis`,
  `Papers.arxiv_2210_08222.Examples.extDeriv_emPotentialForm`,
  `Papers.arxiv_2210_08222.Examples.emFrame_fieldStrength`,
  `Papers.arxiv_2210_08222.Examples.emFrame_fieldStrength_isAlternating`,
  `Papers.arxiv_2210_08222.Examples.emFrame_pfaffian_eq_zero`,
  `Papers.arxiv_2210_08222.Examples.emFrame_canonical_pfaffian_eq_zero`:
  Eqs. (27)–(30), exterior derivative $F = dA$, and canonical Pfaffian $F \wedge F = 0$.
* `Papers.arxiv_2210_08222.Examples.emComplement_iso`,
  `Papers.arxiv_2210_08222.Examples.emComplement_orth`,
  `Papers.arxiv_2210_08222.Examples.emComplement_completeness`,
  `Papers.arxiv_2210_08222.Examples.emComplement_potOfFrame`,
  `Papers.arxiv_2210_08222.Examples.emComplement_fieldStrength`: Eq. (31), $C_\mu = -A_\mu$,
  $G_{\mu\nu} = -F_{\mu\nu}$.
* `Papers.arxiv_2210_08222.Examples.planeWaveFrame`,
  `Papers.arxiv_2210_08222.Examples.planeWave_potOfFrame`,
  `Papers.arxiv_2210_08222.Examples.planeWave_fieldStrength`,
  `Papers.arxiv_2210_08222.Examples.planeWave_maxwellDiv`,
  `Papers.arxiv_2210_08222.Examples.planeWave_maxwell_iff`,
  `Papers.arxiv_2210_08222.Examples.planeWave_modifiedMaxwell_entries`,
  `Papers.arxiv_2210_08222.Examples.planeWave_modifiedMaxwell_iff`,
  `Papers.arxiv_2210_08222.Examples.planeWave_modifiedMaxwell_of_maxwell_cond`,
  `Papers.arxiv_2210_08222.Examples.planeWave_nonMaxwell_solution`: Section 4.1, Eqs. (32)–(33).

## Source correspondence

* `ShapeOp.tex` (Section 4 `\label{sec:Examples}`, Eqs.
  `\label{Vem}`, (30)–(33)).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Complex Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace Papers.arxiv_2210_08222.Examples

open Papers.arxiv_2210_08222.YangMills Papers.arxiv_2210_08222.Dynamics

variable {d : ℕ}

/-! ### Helper calculus lemmas for complex exponentials and trig functions -/

private theorem partialDeriv_cexp_I_real {φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ Complex.exp ((I : ℂ) * (φ y : ℂ))) x =
      (I : ℂ) * ((partialDeriv μ φ x : ℝ) : ℂ) * Complex.exp ((I : ℂ) * (φ x : ℂ)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((I : ℂ) * (t : ℂ)))
      ((I : ℂ) * Complex.exp ((I : ℂ) * (φ x : ℂ))) (φ x) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (I : ℂ) * (t : ℂ)) (I : ℂ) (φ x) := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (((hasDerivAt_id (φ x)).ofReal_comp).const_mul (I : ℂ))
    simpa only [mul_comm] using hmul.cexp
  rw [partialDeriv_comp_real h1 hφ μ, Complex.real_smul]
  ring

private theorem partialDeriv_cos_complex {ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ (Real.cos (ρ y) : ℂ)) x =
      -(((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin (ρ x) : ℂ)) (ρ x) := by
    simpa only [Complex.ofReal_neg] using
      (Real.hasDerivAt_cos (ρ x)).ofReal_comp
  rw [partialDeriv_comp_real h1 hρ μ, Complex.real_smul]
  ring

private theorem partialDeriv_sin_complex {ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (μ : Fin d) :
    partialDeriv μ (fun y ↦ (Real.sin (ρ y) : ℂ)) x =
      ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos (ρ x) : ℂ) (ρ x) :=
    (Real.hasDerivAt_sin (ρ x)).ofReal_comp
  rw [partialDeriv_comp_real h1 hρ μ, Complex.real_smul]

private theorem star_cexp_I_real (t : ℝ) :
    star (Complex.exp ((I : ℂ) * (t : ℂ))) = Complex.exp (-(I : ℂ) * (t : ℂ)) := by
  rw [star_def, ← Complex.exp_conj]
  simp [mul_comm]

private theorem conj_cexp_I_real (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((I : ℂ) * (t : ℂ))) = Complex.exp (-(I : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_conj]
  simp [mul_comm]

private theorem conj_cexp_neg_I_real (t : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(I : ℂ) * (t : ℂ))) = Complex.exp ((I : ℂ) * (t : ℂ)) := by
  rw [← Complex.exp_conj]
  simp [mul_comm]

private theorem conj_cexp_I_mul_self (t : ℝ) :
    Complex.exp (-(I : ℂ) * (t : ℂ)) * Complex.exp ((I : ℂ) * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  simp

private theorem cexp_I_mul_conj_self (t : ℝ) :
    Complex.exp ((I : ℂ) * (t : ℂ)) * Complex.exp (-(I : ℂ) * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  simp

/-! ### Section 4: $n = 1$, $N = 2$ electromagnetic frame and rotating blade (Eqs. 27–31) -/

section EMTwoComponent

/-- The `2 × 1` normalized column vector `V = (e^{iα} cos ρ, e^{iβ} sin ρ)^T`. -/
noncomputable def emFrame (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦
    match i with
    | ⟨0, _⟩ => Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)
    | ⟨1, _⟩ => Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ)

/-- Definitional unfolding of `emFrame`. -/
theorem emFrame_def (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    emFrame α β ρ x =
      Matrix.of fun i _ ↦
        match i with
        | ⟨0, _⟩ => Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)
        | ⟨1, _⟩ => Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ) := rfl

/-- Orthogonal complement vector `W = (-e^{-iβ} sin ρ, e^{-iα} cos ρ)^T`. -/
noncomputable def emComplement (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦
    match i with
    | ⟨0, _⟩ => -(Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ))
    | ⟨1, _⟩ => Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)

/-- Definitional unfolding of `emComplement`. -/
theorem emComplement_def (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    emComplement α β ρ x =
      Matrix.of fun i _ ↦
        match i with
        | ⟨0, _⟩ => -(Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ))
        | ⟨1, _⟩ => Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) := rfl

/-- Explicit `2 × 2` electromagnetic rotating blade matrix. -/
noncomputable def emBladeMatrix (α β ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos (2 * ρ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => Complex.exp ((I : ℂ) * ((α - β : ℝ) : ℂ)) * (Real.sin (2 * ρ) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => Complex.exp (-(I : ℂ) * ((α - β : ℝ) : ℂ)) * (Real.sin (2 * ρ) : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => -(Real.cos (2 * ρ) : ℂ)

/-- Definitional unfolding of `emBladeMatrix`. -/
theorem emBladeMatrix_def (α β ρ : ℝ) :
    emBladeMatrix α β ρ =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (Real.cos (2 * ρ) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ => Complex.exp ((I : ℂ) * ((α - β : ℝ) : ℂ)) * (Real.sin (2 * ρ) : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ =>
            Complex.exp (-(I : ℂ) * ((α - β : ℝ) : ℂ)) * (Real.sin (2 * ρ) : ℂ)
        | ⟨1, _⟩, ⟨1, _⟩ => -(Real.cos (2 * ρ) : ℂ) := rfl

/-- Isometric normalization `V† V = I_1` for `emFrame`. -/
theorem emFrame_iso (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (emFrame α β ρ x)ᴴ * emFrame α β ρ x = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, emFrame,
    Matrix.of_apply, Matrix.one_apply_eq, Complex.star_def, map_mul, conj_cexp_I_real,
    Complex.conj_ofReal]
  have h1 : Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) *
      (Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)) =
      ((Real.cos (ρ x) ^ 2 : ℝ) : ℂ) := by
    calc _ = (Complex.exp (-(I : ℂ) * (α x : ℂ)) * Complex.exp ((I : ℂ) * (α x : ℂ))) *
          ((Real.cos (ρ x) : ℂ) * (Real.cos (ρ x) : ℂ)) := by ring
      _ = ((Real.cos (ρ x) ^ 2 : ℝ) : ℂ) := by
          rw [conj_cexp_I_mul_self, one_mul, Complex.ofReal_pow, sq]
  have h2 : Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ) *
      (Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ)) =
      ((Real.sin (ρ x) ^ 2 : ℝ) : ℂ) := by
    calc _ = (Complex.exp (-(I : ℂ) * (β x : ℂ)) * Complex.exp ((I : ℂ) * (β x : ℂ))) *
          ((Real.sin (ρ x) : ℂ) * (Real.sin (ρ x) : ℂ)) := by ring
      _ = ((Real.sin (ρ x) ^ 2 : ℝ) : ℂ) := by
          rw [conj_cexp_I_mul_self, one_mul, Complex.ofReal_pow, sq]
  rw [h1, h2, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]

/-- The rotating blade `2 V V† - I` of `emFrame` equals the explicit `2 × 2` matrix
`emBladeMatrix (α x) (β x) (ρ x)`. -/
theorem emFrame_rotatingBlade (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    rotatingBlade (emFrame α β ρ) x = emBladeMatrix (α x) (β x) (ρ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotatingBlade_def, proj_def, emFrame, emBladeMatrix, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
      Complex.star_def, map_mul, conj_cexp_I_real, Complex.conj_ofReal, ite_true, ite_false,
      Fin.isValue, Fin.reduceEq, sub_zero]
  · have h0 : (2 : ℂ) * (Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) *
        (Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ))) - 1 =
        ((2 * Real.cos (ρ x) ^ 2 - 1 : ℝ) : ℂ) := by
      calc _ = (2 : ℂ) *
            (Complex.exp ((I : ℂ) * (α x : ℂ)) * Complex.exp (-(I : ℂ) * (α x : ℂ))) *
            ((Real.cos (ρ x) : ℂ) ^ 2) - 1 := by ring
        _ = _ := by
            rw [cexp_I_mul_conj_self, mul_one]
            push_cast
            ring
    rw [h0, ← Real.cos_two_mul]
  · have hexp : Complex.exp ((I : ℂ) * (α x : ℂ)) * Complex.exp (-(I : ℂ) * (β x : ℂ)) =
        Complex.exp ((I : ℂ) * ((α x - β x : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (2 : ℂ) * (Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) *
            (Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ)))
        = (Complex.exp ((I : ℂ) * (α x : ℂ)) * Complex.exp (-(I : ℂ) * (β x : ℂ))) *
            ((2 * Real.sin (ρ x) * Real.cos (ρ x) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.exp ((I : ℂ) * ((α x - β x : ℝ) : ℂ)) * (Real.sin (2 * ρ x) : ℂ) := by
          rw [hexp, ← Real.sin_two_mul]
  · have hexp : Complex.exp ((I : ℂ) * (β x : ℂ)) * Complex.exp (-(I : ℂ) * (α x : ℂ)) =
        Complex.exp (-(I : ℂ) * ((α x - β x : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (2 : ℂ) * (Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ) *
            (Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)))
        = (Complex.exp ((I : ℂ) * (β x : ℂ)) * Complex.exp (-(I : ℂ) * (α x : ℂ))) *
            ((2 * Real.sin (ρ x) * Real.cos (ρ x) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.exp (-(I : ℂ) * ((α x - β x : ℝ) : ℂ)) * (Real.sin (2 * ρ x) : ℂ) := by
          rw [hexp, ← Real.sin_two_mul]
  · have h1 : (2 : ℂ) * (Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ) *
        (Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ))) - 1 =
        ((2 * Real.sin (ρ x) ^ 2 - 1 : ℝ) : ℂ) := by
      calc _ = (2 : ℂ) *
            (Complex.exp ((I : ℂ) * (β x : ℂ)) * Complex.exp (-(I : ℂ) * (β x : ℂ))) *
            ((Real.sin (ρ x) : ℂ) ^ 2) - 1 := by ring
        _ = _ := by
            rw [cexp_I_mul_conj_self, mul_one]
            push_cast
            ring
    rw [h1, Real.cos_two_mul', ← Complex.ofReal_neg]
    congr 1
    have hcs := Real.cos_sq_add_sin_sq (ρ x)
    linarith

/-- Gauge invariance of `emBladeMatrix` under common phase shift `(α, β) ↦ (α + γ, β + γ)`. -/
theorem emBladeMatrix_shift (α β ρ γ : ℝ) :
    emBladeMatrix (α + γ) (β + γ) ρ = emBladeMatrix α β ρ := by
  simp only [emBladeMatrix, add_sub_add_right_eq_sub]

/-- Differentiability of `emFrame`. -/
theorem emFrame_differentiableAt {α β ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (hρ : DifferentiableAt ℝ ρ x) :
    DifferentiableAt ℝ (emFrame α β ρ) x := by
  rw [differentiableAt_matrix_iff]
  intro i j
  fin_cases i
  · change DifferentiableAt ℝ
      (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ)) * (Real.cos (ρ y) : ℂ)) x
    have h1 : DifferentiableAt ℝ (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ))) x :=
      ((Complex.ofRealCLM.differentiableAt.comp x hα).const_mul (I : ℂ)).cexp
    have h2 : DifferentiableAt ℝ (fun y ↦ (Real.cos (ρ y) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hρ.cos
    exact h1.fun_mul h2
  · change DifferentiableAt ℝ
      (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ)) * (Real.sin (ρ y) : ℂ)) x
    have h1 : DifferentiableAt ℝ (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ))) x :=
      ((Complex.ofRealCLM.differentiableAt.comp x hβ).const_mul (I : ℂ)).cexp
    have h2 : DifferentiableAt ℝ (fun y ↦ (Real.sin (ρ y) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hρ.sin
    exact h1.fun_mul h2

/-- The `U(1)` gauge potential induced by `emFrame α β ρ` is
`A_μ = cos^2 ρ · ∂_μ α + sin^2 ρ · ∂_μ β`. -/
theorem emFrame_potOfFrame {α β ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (hρ : DifferentiableAt ℝ ρ x)
    (μ : Fin d) :
    potOfFrame (emFrame α β ρ) μ x 0 0 =
      ((Real.cos (ρ x) ^ 2 * partialDeriv μ α x +
        Real.sin (ρ x) ^ 2 * partialDeriv μ β x : ℝ) : ℂ) := by
  have hV := emFrame_differentiableAt hα hβ hρ
  have hd0 : partialDeriv μ (emFrame α β ρ) x 0 0 =
      ((I : ℂ) * ((partialDeriv μ α x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ) -
        ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ)) *
        Complex.exp ((I : ℂ) * (α x : ℂ)) := by
    rw [partialDeriv_matrix_apply hV μ 0 0]
    change partialDeriv μ
      (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ)) * (Real.cos (ρ y) : ℂ)) x = _
    have h1 : DifferentiableAt ℝ (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ))) x :=
      ((Complex.ofRealCLM.differentiableAt.comp x hα).const_mul (I : ℂ)).cexp
    have h2 : DifferentiableAt ℝ (fun y ↦ (Real.cos (ρ y) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hρ.cos
    have hprod : HasFDerivAt
        (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ)) * (Real.cos (ρ y) : ℂ))
        (Complex.exp ((I : ℂ) * (α x : ℂ)) • fderiv ℝ (fun y ↦ (Real.cos (ρ y) : ℂ)) x +
          (Real.cos (ρ x) : ℂ) • fderiv ℝ (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ))) x) x :=
      h1.hasFDerivAt.fun_mul h2.hasFDerivAt
    rw [partialDeriv_def, hprod.fderiv]
    change Complex.exp ((I : ℂ) * (α x : ℂ)) * partialDeriv μ (fun y ↦ (Real.cos (ρ y) : ℂ)) x +
      (Real.cos (ρ x) : ℂ) * partialDeriv μ (fun y ↦ Complex.exp ((I : ℂ) * (α y : ℂ))) x = _
    rw [partialDeriv_cos_complex hρ μ, partialDeriv_cexp_I_real hα μ]
    ring
  have hd1 : partialDeriv μ (emFrame α β ρ) x 1 0 =
      ((I : ℂ) * ((partialDeriv μ β x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ) +
        ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ)) *
        Complex.exp ((I : ℂ) * (β x : ℂ)) := by
    rw [partialDeriv_matrix_apply hV μ 1 0]
    change partialDeriv μ
      (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ)) * (Real.sin (ρ y) : ℂ)) x = _
    have h1 : DifferentiableAt ℝ (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ))) x :=
      ((Complex.ofRealCLM.differentiableAt.comp x hβ).const_mul (I : ℂ)).cexp
    have h2 : DifferentiableAt ℝ (fun y ↦ (Real.sin (ρ y) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hρ.sin
    have hprod : HasFDerivAt
        (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ)) * (Real.sin (ρ y) : ℂ))
        (Complex.exp ((I : ℂ) * (β x : ℂ)) • fderiv ℝ (fun y ↦ (Real.sin (ρ y) : ℂ)) x +
          (Real.sin (ρ x) : ℂ) • fderiv ℝ (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ))) x) x :=
      h1.hasFDerivAt.fun_mul h2.hasFDerivAt
    rw [partialDeriv_def, hprod.fderiv]
    change Complex.exp ((I : ℂ) * (β x : ℂ)) * partialDeriv μ (fun y ↦ (Real.sin (ρ y) : ℂ)) x +
      (Real.sin (ρ x) : ℂ) * partialDeriv μ (fun y ↦ Complex.exp ((I : ℂ) * (β y : ℂ))) x = _
    rw [partialDeriv_sin_complex hρ μ, partialDeriv_cexp_I_real hβ μ]
    ring
  simp only [potOfFrame_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, smul_eq_mul, hd0, hd1, emFrame, Matrix.of_apply, Complex.star_def,
    map_mul, conj_cexp_I_real, Complex.conj_ofReal]
  have heα := conj_cexp_I_mul_self (α x)
  have heβ := conj_cexp_I_mul_self (β x)
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  calc (-I : ℂ) *
      (Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) *
        (((I : ℂ) * ((partialDeriv μ α x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ) -
          ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ)) *
          Complex.exp ((I : ℂ) * (α x : ℂ))) +
       Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ) *
        (((I : ℂ) * ((partialDeriv μ β x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ) +
          ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ)) *
          Complex.exp ((I : ℂ) * (β x : ℂ))))
      = (-I : ℂ) *
        ((Complex.exp (-(I : ℂ) * (α x : ℂ)) * Complex.exp ((I : ℂ) * (α x : ℂ))) *
          ((Real.cos (ρ x) : ℂ) *
            ((I : ℂ) * ((partialDeriv μ α x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ) -
              ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ))) +
         (Complex.exp (-(I : ℂ) * (β x : ℂ)) * Complex.exp ((I : ℂ) * (β x : ℂ))) *
          ((Real.sin (ρ x) : ℂ) *
            ((I : ℂ) * ((partialDeriv μ β x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ) +
              ((partialDeriv μ ρ x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ)))) := by ring
    _ = ((Real.cos (ρ x) ^ 2 * partialDeriv μ α x +
          Real.sin (ρ x) ^ 2 * partialDeriv μ β x : ℝ) : ℂ) := by
        rw [heα, heβ, one_mul, one_mul]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
        linear_combination -((partialDeriv μ α x : ℝ) : ℂ) * (Real.cos (ρ x) : ℂ) ^ 2 * hI2 -
          ((partialDeriv μ β x : ℝ) : ℂ) * (Real.sin (ρ x) : ℂ) ^ 2 * hI2

/-- Differential `1`-form `A = cos^2 ρ dα + sin^2 ρ dβ` on `ℝ^d`. -/
noncomputable def emPotentialForm (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (Fin d → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℝ) ℝ (0 : Fin 1)
    (Real.cos (ρ x) ^ 2 • fderiv ℝ α x + Real.sin (ρ x) ^ 2 • fderiv ℝ β x)

/-- Definitional unfolding of `emPotentialForm`. -/
theorem emPotentialForm_def (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    emPotentialForm α β ρ x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℝ) ℝ (0 : Fin 1)
        (Real.cos (ρ x) ^ 2 • fderiv ℝ α x + Real.sin (ρ x) ^ 2 • fderiv ℝ β x) := rfl

@[simp]
theorem emPotentialForm_apply (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (v : Fin 1 → (Fin d → ℝ)) :
    emPotentialForm α β ρ x v =
      Real.cos (ρ x) ^ 2 * fderiv ℝ α x (v 0) +
        Real.sin (ρ x) ^ 2 * fderiv ℝ β x (v 0) := by
  simp [emPotentialForm_def]

/-- Evaluating `emPotentialForm α β ρ x` on the `μ`-th standard basis vector recovers the real
coordinate potential `cos^2 ρ · ∂_μ α + sin^2 ρ · ∂_μ β`. -/
theorem emPotentialForm_basis (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (μ : Fin d) :
    emPotentialForm α β ρ x (fun _ ↦ Pi.single μ 1) =
      Real.cos (ρ x) ^ 2 * partialDeriv μ α x +
        Real.sin (ρ x) ^ 2 * partialDeriv μ β x := by
  simp [partialDeriv_def]

/-- The Faraday tensor of `emFrame α β ρ` is the decomposable `2`-form
`F_{μν} = ∂_μ(cos^2 ρ) ∂_ν(α - β) - ∂_ν(cos^2 ρ) ∂_μ(α - β)`. -/
theorem emFrame_fieldStrength {α β ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hρ : ContDiffAt ℝ 2 ρ x)
    (μ ν : Fin d) :
    fieldStrength (potOfFrame (emFrame α β ρ)) μ ν x 0 0 =
      ((partialDeriv μ (fun y ↦ Real.cos (ρ y) ^ 2) x *
          partialDeriv ν (fun y ↦ α y - β y) x -
        partialDeriv ν (fun y ↦ Real.cos (ρ y) ^ 2) x *
          partialDeriv μ (fun y ↦ α y - β y) x : ℝ) : ℂ) := by
  have hαev : ∀ᶠ y in nhds x, DifferentiableAt ℝ α y :=
    (hα.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hβev : ∀ᶠ y in nhds x, DifferentiableAt ℝ β y :=
    (hβ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hρev : ∀ᶠ y in nhds x, DifferentiableAt ℝ ρ y :=
    (hρ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hAev : ∀ τ : Fin d, ∀ᶠ y in nhds x,
      potOfFrame (emFrame α β ρ) τ y 0 0 =
        ((Real.cos (ρ y) ^ 2 * partialDeriv τ (fun z ↦ α z - β z) y +
          partialDeriv τ β y : ℝ) : ℂ) := by
    intro τ
    filter_upwards [hαev, hβev, hρev] with y hyα hyβ hyρ
    rw [emFrame_potOfFrame hyα hyβ hyρ τ]
    congr 1
    rw [partialDeriv_sub hyα hyβ τ]
    have hcs := Real.cos_sq_add_sin_sq (ρ y)
    linear_combination (partialDeriv τ β y) * hcs
  have hcos2 : DifferentiableAt ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x := by
    have h := (hρ.differentiableAt (by simp)).cos
    simpa only [sq] using h.fun_mul h
  have hαβ2 : ContDiffAt ℝ 2 (fun y ↦ α y - β y) x := hα.sub hβ
  have hd_real : ∀ γ τ : Fin d,
      partialDeriv γ (fun y ↦ potOfFrame (emFrame α β ρ) τ y 0 0) x =
        ((partialDeriv γ (fun y ↦ Real.cos (ρ y) ^ 2) x *
            partialDeriv τ (fun y ↦ α y - β y) x +
          Real.cos (ρ x) ^ 2 *
            partialDeriv γ (partialDeriv τ (fun y ↦ α y - β y)) x +
          partialDeriv γ (partialDeriv τ β) x : ℝ) : ℂ) := by
    intro γ τ
    rw [partialDeriv_congr_of_eventuallyEq (hAev τ) γ]
    have h1 : DifferentiableAt ℝ
        (fun y ↦ Real.cos (ρ y) ^ 2 * partialDeriv τ (fun z ↦ α z - β z) y +
          partialDeriv τ β y) x :=
      (hcos2.fun_mul (differentiableAt_partialDeriv hαβ2 τ)).add
        (differentiableAt_partialDeriv hβ τ)
    have hof := partialDeriv_comp_clm Complex.ofRealCLM h1 γ
    simp only [Complex.ofRealCLM_apply] at hof
    rw [hof]
    congr 1
    rw [partialDeriv_add (hcos2.fun_mul (differentiableAt_partialDeriv hαβ2 τ))
        (differentiableAt_partialDeriv hβ τ) γ]
    have hprod : HasFDerivAt
        (fun y ↦ Real.cos (ρ y) ^ 2 * partialDeriv τ (fun z ↦ α z - β z) y)
        (Real.cos (ρ x) ^ 2 • fderiv ℝ (partialDeriv τ (fun z ↦ α z - β z)) x +
          partialDeriv τ (fun z ↦ α z - β z) x • fderiv ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x) x :=
      hcos2.hasFDerivAt.fun_mul (differentiableAt_partialDeriv hαβ2 τ).hasFDerivAt
    have hmul : partialDeriv γ
        (fun y ↦ Real.cos (ρ y) ^ 2 * partialDeriv τ (fun z ↦ α z - β z) y) x =
        partialDeriv γ (fun y ↦ Real.cos (ρ y) ^ 2) x *
          partialDeriv τ (fun z ↦ α z - β z) x +
        Real.cos (ρ x) ^ 2 * partialDeriv γ (partialDeriv τ (fun z ↦ α z - β z)) x := by
      rw [partialDeriv_def, hprod.fderiv]
      change Real.cos (ρ x) ^ 2 * partialDeriv γ (partialDeriv τ (fun z ↦ α z - β z)) x +
        partialDeriv τ (fun z ↦ α z - β z) x * partialDeriv γ (fun y ↦ Real.cos (ρ y) ^ 2) x = _
      ring
    rw [hmul]
  have hAdiff : ∀ τ : Fin d, DifferentiableAt ℝ (potOfFrame (emFrame α β ρ) τ) x := by
    intro τ
    rw [differentiableAt_matrix_iff]
    intro i j; fin_cases i; fin_cases j
    have h1 : DifferentiableAt ℝ
        (fun y ↦ ((Real.cos (ρ y) ^ 2 * partialDeriv τ (fun z ↦ α z - β z) y +
          partialDeriv τ β y : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        ((hcos2.fun_mul (differentiableAt_partialDeriv hαβ2 τ)).add
          (differentiableAt_partialDeriv hβ τ))
    exact h1.congr_of_eventuallyEq (hAev τ)
  simp only [fieldStrength_def, matComm_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, mul_comm,
    sub_self, smul_zero, add_zero]
  rw [partialDeriv_matrix_apply (hAdiff ν) μ 0 0, partialDeriv_matrix_apply (hAdiff μ) ν 0 0,
    hd_real μ ν, hd_real ν μ, partialDeriv_comm hαβ2 μ ν, partialDeriv_comm hβ μ ν]
  push_cast
  ring

/-- For `C^2` functions `α, β, ρ` at `x`, the exterior derivative `F = dA` of
`emPotentialForm α β ρ` is the decomposable `2`-form `d(cos^2 ρ) ∧ d(α - β)`, and its evaluation
on coordinate basis vectors matches `fieldStrength (potOfFrame (emFrame α β ρ))`. -/
theorem extDeriv_emPotentialForm {α β ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hρ : ContDiffAt ℝ 2 ρ x) :
    (∀ u v : Fin d → ℝ,
      extDeriv (emPotentialForm α β ρ) x ![u, v] =
        fderiv ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x u * fderiv ℝ (fun y ↦ α y - β y) x v -
          fderiv ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x v * fderiv ℝ (fun y ↦ α y - β y) x u) ∧
    (∀ μ ν : Fin d,
      ((extDeriv (emPotentialForm α β ρ) x ![Pi.single μ 1, Pi.single ν 1] : ℝ) : ℂ) =
        fieldStrength (potOfFrame (emFrame α β ρ)) μ ν x 0 0) := by
  have hρ1 : DifferentiableAt ℝ ρ x := hρ.differentiableAt (by simp)
  have hcos2 : DifferentiableAt ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x := by
    simpa only [sq] using hρ1.cos.fun_mul hρ1.cos
  have hsin2 : DifferentiableAt ℝ (fun y ↦ Real.sin (ρ y) ^ 2) x := by
    simpa only [sq] using hρ1.sin.fun_mul hρ1.sin
  have hdfα : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdfβ : DifferentiableAt ℝ (fderiv ℝ β) x :=
    (hβ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hω : DifferentiableAt ℝ (emPotentialForm α β ρ) x := by
    let e : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin d → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingletonLIE
        (𝕜 := ℝ) (E := Fin d → ℝ) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
    exact e.differentiableAt.comp x ((hcos2.smul hdfα).add (hsin2.smul hdfβ))
  have hαev : ∀ᶠ y in nhds x, DifferentiableAt ℝ α y :=
    (hα.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hβev : ∀ᶠ y in nhds x, DifferentiableAt ℝ β y :=
    (hβ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hαβ2 : ContDiffAt ℝ 2 (fun y ↦ α y - β y) x := hα.sub hβ
  have hdfαβ : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ α y - β y)) x :=
    (hαβ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdir : ∀ u w : Fin d → ℝ,
      fderiv ℝ (fun y ↦ emPotentialForm α β ρ y (fun _ ↦ w)) x u =
        fderiv ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x u * fderiv ℝ (fun y ↦ α y - β y) x w +
          Real.cos (ρ x) ^ 2 * fderiv ℝ (fderiv ℝ (fun y ↦ α y - β y)) x u w +
          fderiv ℝ (fderiv ℝ β) x u w := by
    intro u w
    have hev : (fun y ↦ emPotentialForm α β ρ y (fun _ ↦ w)) =ᶠ[nhds x]
        fun y ↦ Real.cos (ρ y) ^ 2 * fderiv ℝ (fun z ↦ α z - β z) y w + fderiv ℝ β y w := by
      filter_upwards [hαev, hβev] with y hyα hyβ
      simp only [emPotentialForm_apply, fderiv_fun_sub hyα hyβ, sub_apply]
      have hcs := Real.cos_sq_add_sin_sq (ρ y)
      linear_combination (fderiv ℝ β y w) * hcs
    rw [hev.fderiv_eq]
    have hwαβ : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ α z - β z) y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (fun z ↦ α z - β z)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdfαβ.hasFDerivAt
    have hwβ : HasFDerivAt (fun y ↦ fderiv ℝ β y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ β) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdfβ.hasFDerivAt
    have hfull := (hcos2.hasFDerivAt.fun_mul hwαβ).add hwβ
    change fderiv ℝ ((fun y ↦ Real.cos (ρ y) ^ 2 * fderiv ℝ (fun z ↦ α z - β z) y w) +
      fun y ↦ fderiv ℝ β y w) x u = _
    rw [hfull.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  have hpair : ∀ u v : Fin d → ℝ,
      extDeriv (emPotentialForm α β ρ) x ![u, v] =
        fderiv ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x u * fderiv ℝ (fun y ↦ α y - β y) x v -
          fderiv ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x v * fderiv ℝ (fun y ↦ α y - β y) x u := by
    intro u v
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hω u v, hdir u v, hdir v u,
      (hαβ2.isSymmSndFDerivAt (by simp)).eq u v, (hβ.isSymmSndFDerivAt (by simp)).eq u v]
    ring
  refine ⟨hpair, fun μ ν ↦ ?_⟩
  rw [hpair, emFrame_fieldStrength hα hβ hρ μ ν]
  simp [partialDeriv_def]

/-- Any Abelian (`n = 1`) field-strength matrix `M μ ν = F_{μν}(x)_{0,0}` is alternating. -/
theorem abelian_fieldStrength_isAlternating
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ) (x : Fin d → ℝ) :
    (Matrix.of fun μ ν : Fin d ↦ fieldStrength A μ ν x 0 0).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun μ ↦ ?_⟩
  · ext μ ν
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
      (fieldStrength_antisymm A ν μ x)
    exact h
  · simp [Matrix.of_apply, fieldStrength_fin1]

/-- The Faraday curvature matrix `M μ ν = F_{μν}(x)_{0,0}` of `emFrame α β ρ` is alternating. -/
theorem emFrame_fieldStrength_isAlternating (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (Matrix.of fun μ ν : Fin d ↦
      fieldStrength (potOfFrame (emFrame α β ρ)) μ ν x 0 0).IsAlternating :=
  abelian_fieldStrength_isAlternating (potOfFrame (emFrame α β ρ)) x

/-- Decomposability identity `F_{01} F_{23} - F_{02} F_{13} + F_{03} F_{12} = 0` (`F ∧ F = 0`,
i.e. `B · E = 0`) in 4D spacetime for any `N = 2` electromagnetic rotating blade. -/
theorem emFrame_pfaffian_eq_zero {α β ρ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hρ : ContDiffAt ℝ 2 ρ x) :
    let F := fun μ ν ↦ fieldStrength (potOfFrame (emFrame α β ρ)) μ ν x 0 0
    F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2 = 0 := by
  intro F
  simp only [F, emFrame_fieldStrength hα hβ hρ]
  push_cast
  ring

/-- Canonical `Matrix.IsAlternating.pfaffian` vanishing for any `N = 2` electromagnetic rotating
blade on 4D spacetime (`d = 2 * 2 = 4`). -/
theorem emFrame_canonical_pfaffian_eq_zero {α β ρ : (Fin (2 * 2) → ℝ) → ℝ}
    {x : Fin (2 * 2) → ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hρ : ContDiffAt ℝ 2 ρ x) :
    (emFrame_fieldStrength_isAlternating α β ρ x).pfaffian = 0 := by
  rw [Matrix.IsAlternating.pfaffian_two]
  exact emFrame_pfaffian_eq_zero hα hβ hρ

/-- Isometric normalization `W† W = I_1` for the orthogonal complement `emComplement`. -/
theorem emComplement_iso (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (emComplement α β ρ x)ᴴ * emComplement α β ρ x = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, emComplement,
    Matrix.of_apply, Matrix.one_apply_eq, Complex.star_def, map_neg, map_mul,
    conj_cexp_neg_I_real, Complex.conj_ofReal]
  have h1 : Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ) *
      (Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ)) =
      ((Real.sin (ρ x) ^ 2 : ℝ) : ℂ) := by
    calc _ = (Complex.exp ((I : ℂ) * (β x : ℂ)) * Complex.exp (-(I : ℂ) * (β x : ℂ))) *
          ((Real.sin (ρ x) : ℂ) ^ 2) := by ring
      _ = _ := by rw [cexp_I_mul_conj_self, one_mul, Complex.ofReal_pow]
  have h2 : Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) *
      (Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)) =
      ((Real.cos (ρ x) ^ 2 : ℝ) : ℂ) := by
    calc _ = (Complex.exp ((I : ℂ) * (α x : ℂ)) * Complex.exp (-(I : ℂ) * (α x : ℂ))) *
          ((Real.cos (ρ x) : ℂ) ^ 2) := by ring
      _ = _ := by rw [cexp_I_mul_conj_self, one_mul, Complex.ofReal_pow]
  have hsum : -(Complex.exp ((I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ)) *
      -(Complex.exp (-(I : ℂ) * (β x : ℂ)) * (Real.sin (ρ x) : ℂ)) +
      Complex.exp ((I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ) *
      (Complex.exp (-(I : ℂ) * (α x : ℂ)) * (Real.cos (ρ x) : ℂ)) =
      ((Real.sin (ρ x) ^ 2 + Real.cos (ρ x) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add]
    linear_combination h1 + h2
  rw [hsum, Real.sin_sq_add_cos_sq, Complex.ofReal_one]

/-- Orthogonality `V† W = 0` between `emFrame` and `emComplement`. -/
theorem emComplement_orth (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (emFrame α β ρ x)ᴴ * emComplement α β ρ x = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, emFrame,
    emComplement, Matrix.of_apply, Matrix.zero_apply, Complex.star_def, map_mul,
    conj_cexp_I_real, Complex.conj_ofReal]
  ring

/-- Completeness `V V† + W W† = I_2` of `emFrame` and `emComplement`. -/
theorem emComplement_completeness (α β ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    emFrame α β ρ x * (emFrame α β ρ x)ᴴ +
      emComplement α β ρ x * (emComplement α β ρ x)ᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one,
      emFrame, emComplement, Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false, Complex.star_def, map_neg, map_mul,
      conj_cexp_I_real, conj_cexp_neg_I_real, Complex.conj_ofReal]
  · calc _ = (Complex.exp ((I : ℂ) * (α x : ℂ)) * Complex.exp (-(I : ℂ) * (α x : ℂ))) *
            ((Real.cos (ρ x) : ℂ) ^ 2) +
          (Complex.exp (-(I : ℂ) * (β x : ℂ)) * Complex.exp ((I : ℂ) * (β x : ℂ))) *
            ((Real.sin (ρ x) : ℂ) ^ 2) := by ring
      _ = ((Real.cos (ρ x) ^ 2 + Real.sin (ρ x) ^ 2 : ℝ) : ℂ) := by
          rw [cexp_I_mul_conj_self, conj_cexp_I_mul_self, one_mul, one_mul]
          push_cast; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  · ring
  · ring
  · calc _ = (Complex.exp ((I : ℂ) * (β x : ℂ)) * Complex.exp (-(I : ℂ) * (β x : ℂ))) *
            ((Real.sin (ρ x) : ℂ) ^ 2) +
          (Complex.exp (-(I : ℂ) * (α x : ℂ)) * Complex.exp ((I : ℂ) * (α x : ℂ))) *
            ((Real.cos (ρ x) : ℂ) ^ 2) := by ring
      _ = ((Real.sin (ρ x) ^ 2 + Real.cos (ρ x) ^ 2 : ℝ) : ℂ) := by
          rw [cexp_I_mul_conj_self, conj_cexp_I_mul_self, one_mul, one_mul]
          push_cast; ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq, Complex.ofReal_one]

private theorem emComplement_eq_emFrame (α β ρ : (Fin d → ℝ) → ℝ) :
    emComplement α β ρ =
      emFrame (fun y ↦ -β y + Real.pi) (fun y ↦ -α y) (fun y ↦ Real.pi / 2 - ρ y) := by
  funext y
  ext i j
  fin_cases i
  · simp only [emComplement, emFrame, Matrix.of_apply, Real.cos_pi_div_two_sub]
    rw [show (I : ℂ) * ((-β y + Real.pi : ℝ) : ℂ) = -(I : ℂ) * (β y : ℂ) + Real.pi * I by
        simp only [Complex.ofReal_add, Complex.ofReal_neg]; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · simp only [emComplement, emFrame, Matrix.of_apply, Real.sin_pi_div_two_sub]
    congr 2
    simp only [Complex.ofReal_neg]
    ring

/-- Complementary connection identity `C_μ = -A_μ` for `emComplement` and `emFrame`. -/
theorem emComplement_potOfFrame {α β ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (hρ : DifferentiableAt ℝ ρ x)
    (μ : Fin d) :
    potOfFrame (emComplement α β ρ) μ x = -potOfFrame (emFrame α β ρ) μ x := by
  rw [emComplement_eq_emFrame]
  ext i j
  fin_cases i; fin_cases j
  change potOfFrame (emFrame (fun y ↦ -β y + Real.pi) (fun y ↦ -α y) (fun y ↦ Real.pi / 2 - ρ y))
      μ x 0 0 = (-potOfFrame (emFrame α β ρ) μ x) 0 0
  have h1 : DifferentiableAt ℝ (fun y ↦ -β y + Real.pi) x := hβ.neg.add (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun y ↦ -α y) x := hα.neg
  have h3 : DifferentiableAt ℝ (fun y ↦ Real.pi / 2 - ρ y) x :=
    (differentiableAt_const _).sub hρ
  rw [emFrame_potOfFrame h1 h2 h3 μ, Matrix.neg_apply, emFrame_potOfFrame hα hβ hρ μ]
  have hd1 : partialDeriv μ (fun y ↦ -β y + Real.pi) x = -partialDeriv μ β x := by
    rw [partialDeriv_add (f := fun y ↦ -β y) (g := fun _ ↦ Real.pi)
      hβ.neg (differentiableAt_const _) μ, partialDeriv_const, add_zero]
    exact partialDeriv_neg β x μ
  have hd2 : partialDeriv μ (fun y ↦ -α y) x = -partialDeriv μ α x := partialDeriv_neg α x μ
  rw [hd1, hd2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  ring

/-- Complementary field-strength identity `G_{μν} = -F_{μν}` for `emComplement` and `emFrame`. -/
theorem emComplement_fieldStrength {α β ρ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hα : ContDiffAt ℝ 2 α x) (hβ : ContDiffAt ℝ 2 β x) (hρ : ContDiffAt ℝ 2 ρ x)
    (μ ν : Fin d) :
    fieldStrength (potOfFrame (emComplement α β ρ)) μ ν x =
      -fieldStrength (potOfFrame (emFrame α β ρ)) μ ν x := by
  have h1 : ContDiffAt ℝ 2 (fun y ↦ -β y + Real.pi) x := hβ.neg.add contDiffAt_const
  have h2 : ContDiffAt ℝ 2 (fun y ↦ -α y) x := hα.neg
  have h3 : ContDiffAt ℝ 2 (fun y ↦ Real.pi / 2 - ρ y) x := contDiffAt_const.sub hρ
  have hcos : ∀ τ : Fin d,
      partialDeriv τ (fun y ↦ Real.cos (Real.pi / 2 - ρ y) ^ 2) x =
        -partialDeriv τ (fun y ↦ Real.cos (ρ y) ^ 2) x := fun τ ↦ by
    have hfun : (fun y ↦ Real.cos (Real.pi / 2 - ρ y) ^ 2) =
        fun y ↦ 1 - Real.cos (ρ y) ^ 2 := by
      ext y
      rw [Real.cos_pi_div_two_sub, Real.sin_sq]
    have hcos2 : DifferentiableAt ℝ (fun y ↦ Real.cos (ρ y) ^ 2) x := by
      have h := (hρ.differentiableAt (by simp)).cos
      simpa only [sq] using h.fun_mul h
    rw [hfun, partialDeriv_sub (differentiableAt_const _) hcos2 τ, partialDeriv_const, zero_sub]
  have hphase : ∀ τ : Fin d,
      partialDeriv τ (fun y ↦ (-β y + Real.pi) - (-α y)) x =
        partialDeriv τ (fun y ↦ α y - β y) x := fun τ ↦ by
    have hfun : (fun y ↦ (-β y + Real.pi) - (-α y)) =
        fun y ↦ (α y - β y) + Real.pi := by
      ext y; ring
    rw [hfun, partialDeriv_add ((hα.sub hβ).differentiableAt (by simp))
        (differentiableAt_const _) τ, partialDeriv_const, add_zero]
  ext i j
  fin_cases i; fin_cases j
  change fieldStrength (potOfFrame (emComplement α β ρ)) μ ν x 0 0 =
    (-fieldStrength (potOfFrame (emFrame α β ρ)) μ ν x) 0 0
  rw [emComplement_eq_emFrame, emFrame_fieldStrength h1 h2 h3 μ ν, Matrix.neg_apply,
    emFrame_fieldStrength hα hβ hρ μ ν, hcos μ, hcos ν, hphase μ, hphase ν]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

end EMTwoComponent

/-! ### Section 4.1: Electromagnetic plane wave (Eqs. 32–33) -/

section PlaneWave

/-- Plane-wave linear phase `α(x) = n · x`. -/
noncomputable def planeWaveAlpha (n : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ ν : Fin d, n ν * x ν

/-- Opposite plane-wave linear phase `β(x) = -n · x`. -/
noncomputable def planeWaveBeta (n : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  -(∑ ν : Fin d, n ν * x ν)

/-- Plane-wave mixing angle `ρ(x) = (1/2) k · x - π/4`. -/
noncomputable def planeWaveRho (k : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ ν : Fin d, k ν * x ν) - Real.pi / 4

/-- Two-component normalized frame `V(x)` realizing an electromagnetic plane wave with wave
vector `k` and polarization `n`. -/
noncomputable def planeWaveFrame (k n : Fin d → ℝ) (x : Fin d → ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  emFrame (planeWaveAlpha n) (planeWaveBeta n) (planeWaveRho k) x

/-- Definitional unfolding of `planeWaveFrame`. -/
theorem planeWaveFrame_def (k n : Fin d → ℝ) (x : Fin d → ℝ) :
    planeWaveFrame k n x =
      emFrame (planeWaveAlpha n) (planeWaveBeta n) (planeWaveRho k) x := rfl

private theorem planeWaveAlpha_contDiff (n : Fin d → ℝ) :
    ContDiff ℝ 2 (planeWaveAlpha n) := by
  unfold planeWaveAlpha
  refine ContDiff.sum fun ν _ ↦ contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ν).contDiff

private theorem planeWaveBeta_contDiff (n : Fin d → ℝ) :
    ContDiff ℝ 2 (planeWaveBeta n) :=
  (planeWaveAlpha_contDiff n).neg

private theorem planeWaveRho_contDiff (k : Fin d → ℝ) :
    ContDiff ℝ 2 (planeWaveRho k) :=
  (contDiff_const.mul (planeWaveAlpha_contDiff k)).sub contDiff_const

private theorem partialDeriv_planeWaveAlpha (n : Fin d → ℝ) (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv μ (planeWaveAlpha n) x = n μ :=
  partialDeriv_linear n μ x

private theorem partialDeriv_planeWaveBeta (n : Fin d → ℝ) (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv μ (planeWaveBeta n) x = -n μ := by
  change partialDeriv μ (fun y ↦ -planeWaveAlpha n y) x = _
  rw [partialDeriv_neg, partialDeriv_planeWaveAlpha]

private theorem partialDeriv_planeWaveRho (k : Fin d → ℝ) (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv μ (planeWaveRho k) x = (1 / 2 : ℝ) * k μ := by
  have h1 : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * planeWaveAlpha k y) x :=
    ((planeWaveAlpha_contDiff k).differentiable (by simp) x).const_mul (1 / 2 : ℝ)
  change partialDeriv μ (fun y ↦ (1 / 2 : ℝ) * planeWaveAlpha k y - Real.pi / 4) x = _
  rw [partialDeriv_sub h1 (differentiableAt_const _), partialDeriv_const, sub_zero]
  have h2 := partialDeriv_const_smul (1 / 2 : ℝ)
    ((planeWaveAlpha_contDiff k).differentiable (by simp) x) μ
  simpa only [smul_eq_mul, partialDeriv_planeWaveAlpha] using h2

/-- The plane-wave frame induces the four-potential `A_μ(x) = n_μ sin(k · x)`. -/
theorem planeWave_potOfFrame (k n : Fin d → ℝ) (μ : Fin d) (x : Fin d → ℝ) :
    potOfFrame (planeWaveFrame k n) μ x 0 0 =
      ((n μ * Real.sin (∑ ν : Fin d, k ν * x ν) : ℝ) : ℂ) := by
  have hα := (planeWaveAlpha_contDiff n).differentiable (by simp) x
  have hβ := (planeWaveBeta_contDiff n).differentiable (by simp) x
  have hρ := (planeWaveRho_contDiff k).differentiable (by simp) x
  have hfun : planeWaveFrame k n =
      emFrame (planeWaveAlpha n) (planeWaveBeta n) (planeWaveRho k) := rfl
  rw [hfun, emFrame_potOfFrame hα hβ hρ μ,
    partialDeriv_planeWaveAlpha, partialDeriv_planeWaveBeta]
  congr 1
  have htrig : Real.cos (planeWaveRho k x) ^ 2 - Real.sin (planeWaveRho k x) ^ 2 =
      Real.sin (∑ ν : Fin d, k ν * x ν) := by
    rw [← Real.cos_two_mul', planeWaveRho]
    have harg : 2 * ((1 / 2 : ℝ) * (∑ ν : Fin d, k ν * x ν) - Real.pi / 4) =
        (∑ ν : Fin d, k ν * x ν) - Real.pi / 2 := by ring
    rw [harg, Real.cos_sub_pi_div_two]
  linear_combination n μ * htrig

/-- Faraday curvature of the plane wave: `F_{μν}(x) = (k_μ n_ν - k_ν n_μ) cos(k · x)`. -/
theorem planeWave_fieldStrength (k n : Fin d → ℝ) (μ ν : Fin d) (x : Fin d → ℝ) :
    fieldStrength (potOfFrame (planeWaveFrame k n)) μ ν x 0 0 =
      (((k μ * n ν - k ν * n μ) * Real.cos (∑ α : Fin d, k α * x α) : ℝ) : ℂ) := by
  have hAeq : ∀ τ : Fin d, potOfFrame (planeWaveFrame k n) τ =
      fun y ↦ Matrix.of fun _ _ ↦ ((n τ * Real.sin (∑ α : Fin d, k α * y α) : ℝ) : ℂ) := by
    intro τ; funext y; ext i j; fin_cases i; fin_cases j
    exact planeWave_potOfFrame k n τ y
  have hdA : ∀ γ τ : Fin d,
      partialDeriv γ (potOfFrame (planeWaveFrame k n) τ) x 0 0 =
        ((n τ * k γ * Real.cos (∑ α : Fin d, k α * x α) : ℝ) : ℂ) := by
    intro γ τ
    have hdiff : DifferentiableAt ℝ (potOfFrame (planeWaveFrame k n) τ) x := by
      rw [hAeq τ, differentiableAt_matrix_iff]
      intro i j
      change DifferentiableAt ℝ (fun y ↦ ((n τ * Real.sin (planeWaveAlpha k y) : ℝ) : ℂ)) x
      exact Complex.ofRealCLM.differentiableAt.comp x
        (((planeWaveAlpha_contDiff k).differentiable (by simp) x).sin.const_mul (n τ))
    rw [partialDeriv_matrix_apply hdiff γ 0 0]
    have hfun : (fun y ↦ potOfFrame (planeWaveFrame k n) τ y 0 0) =
        (fun y ↦ ((n τ * Real.sin (planeWaveAlpha k y) : ℝ) : ℂ)) := by
      funext y; exact planeWave_potOfFrame k n τ y
    rw [hfun]
    have hg : HasDerivAt (fun t : ℝ ↦ ((n τ * Real.sin t : ℝ) : ℂ))
        (((n τ * Real.cos (planeWaveAlpha k x) : ℝ) : ℂ)) (planeWaveAlpha k x) := by
      simpa only [Complex.ofReal_mul] using
        ((Real.hasDerivAt_sin (planeWaveAlpha k x)).const_mul (n τ)).ofReal_comp
    rw [partialDeriv_comp_real hg ((planeWaveAlpha_contDiff k).differentiable (by simp) x) γ,
      partialDeriv_planeWaveAlpha, Complex.real_smul]
    unfold planeWaveAlpha
    push_cast
    ring
  simp only [fieldStrength_def, matComm_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, mul_comm,
    sub_self, smul_zero, add_zero]
  rw [hdA μ ν, hdA ν μ]
  push_cast
  ring

/-- Maxwell divergence of the plane wave:
`∂^μ F_{μν}(x) = -((k · k) n_ν - (k · n) k_ν) sin(k · x)`,
where `u · v = ∑_μ η_μ u_μ v_μ`. -/
theorem planeWave_maxwellDiv (η k n : Fin d → ℝ) (ν : Fin d) (x : Fin d → ℝ) :
    maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x =
      -(((((∑ μ : Fin d, η μ * k μ * k μ) * n ν -
           (∑ μ : Fin d, η μ * k μ * n μ) * k ν) *
          Real.sin (∑ α : Fin d, k α * x α) : ℝ) : ℂ)) := by
  rw [maxwellDiv_def]
  have hterm : ∀ μ : Fin d,
      partialDeriv μ (fun y ↦ fieldStrength (potOfFrame (planeWaveFrame k n)) μ ν y 0 0) x =
        -((((k μ * n ν - k ν * n μ) * k μ * Real.sin (∑ α : Fin d, k α * x α) : ℝ) : ℂ)) := by
    intro μ
    have hfun : (fun y ↦ fieldStrength (potOfFrame (planeWaveFrame k n)) μ ν y 0 0) =
        (fun y ↦ (((k μ * n ν - k ν * n μ) * Real.cos (planeWaveAlpha k y) : ℝ) : ℂ)) := by
      funext y; exact planeWave_fieldStrength k n μ ν y
    rw [hfun]
    have hg : HasDerivAt (fun t : ℝ ↦ (((k μ * n ν - k ν * n μ) * Real.cos t : ℝ) : ℂ))
        (((((k μ * n ν - k ν * n μ) * (-Real.sin (planeWaveAlpha k x)) : ℝ) : ℂ)))
        (planeWaveAlpha k x) :=
      ((Real.hasDerivAt_cos (planeWaveAlpha k x)).const_mul (k μ * n ν - k ν * n μ)).ofReal_comp
    rw [partialDeriv_comp_real hg ((planeWaveAlpha_contDiff k).differentiable (by simp) x) μ,
      partialDeriv_planeWaveAlpha, Complex.real_smul]
    unfold planeWaveAlpha
    push_cast
    ring
  simp_rw [hterm]
  have hreal : ∑ μ : Fin d,
        η μ * -((k μ * n ν - k ν * n μ) * k μ * Real.sin (∑ α : Fin d, k α * x α)) =
      -(((∑ μ : Fin d, η μ * k μ * k μ) * n ν -
         (∑ μ : Fin d, η μ * k μ * n μ) * k ν) * Real.sin (∑ α : Fin d, k α * x α)) := by
    simp only [Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ by ring
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg] using hcast

/-- For a nonzero wave vector `k`, the plane wave satisfies the vacuum Maxwell equation
`∂^μ F_{μν} = 0` everywhere on `ℝ^d` if and only if `(k · k) n_ν = (k · n) k_ν` for all `ν`. -/
theorem planeWave_maxwell_iff (η k n : Fin d → ℝ) (hk : ∃ μ, k μ ≠ 0) :
    (∀ ν : Fin d, ∀ x : Fin d → ℝ,
      maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x = 0) ↔
      ∀ ν : Fin d,
        (∑ μ : Fin d, η μ * k μ * k μ) * n ν = (∑ μ : Fin d, η μ * k μ * n μ) * k ν := by
  constructor
  · intro hall ν
    obtain ⟨μ₀, hμ₀⟩ := hk
    let x₀ : Fin d → ℝ := Pi.single μ₀ ((Real.pi / 2) / k μ₀)
    have hkx : ∑ α : Fin d, k α * x₀ α = Real.pi / 2 := by
      rw [Finset.sum_eq_single μ₀]
      · simp [x₀, mul_div_cancel₀ _ hμ₀]
      · intro α _ hα; simp [x₀, Pi.single_eq_of_ne hα]
      · intro h; exact (h (Finset.mem_univ μ₀)).elim
    have h0 := hall ν x₀
    rw [planeWave_maxwellDiv, hkx, Real.sin_pi_div_two, mul_one, neg_eq_zero] at h0
    have hR : (∑ μ : Fin d, η μ * k μ * k μ) * n ν -
        (∑ μ : Fin d, η μ * k μ * n μ) * k ν = 0 := by exact_mod_cast h0
    linarith
  · intro hcond ν x
    rw [planeWave_maxwellDiv, hcond ν, sub_self, zero_mul, Complex.ofReal_zero, neg_zero]

/-- Matrix entries of `(∂^μ F_{μν}) ∂^ν R` for the plane wave: diagonal entries vanish
identically because `∑_ν η_ν ((k·k) n_ν - (k·n) k_ν) k_ν = 0`, while off-diagonal entries are
proportional to `((k · k)(n · n) - (k · n)^2) * sin(k · x) * cos(k · x)`. -/
theorem planeWave_modifiedMaxwell_entries (η k n : Fin d → ℝ) (x : Fin d → ℝ) :
    let M := ∑ ν : Fin d, (η ν : ℂ) •
      (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x •
        partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x)
    let kk := ∑ μ : Fin d, η μ * k μ * k μ
    let nn := ∑ μ : Fin d, η μ * n μ * n μ
    let kn := ∑ μ : Fin d, η μ * k μ * n μ
    M 0 0 = 0 ∧ M 1 1 = 0 ∧
    M 0 1 = (((2 * I : ℂ) * ((kk * nn - kn ^ 2 : ℝ) : ℂ) *
        (Real.sin (∑ α : Fin d, k α * x α) : ℂ) *
        (Real.cos (∑ α : Fin d, k α * x α) : ℂ)) *
        Complex.exp ((I : ℂ) * ((2 * ∑ α : Fin d, n α * x α : ℝ) : ℂ))) ∧
    M 1 0 = (((-2 * I : ℂ) * ((kk * nn - kn ^ 2 : ℝ) : ℂ) *
        (Real.sin (∑ α : Fin d, k α * x α) : ℂ) *
        (Real.cos (∑ α : Fin d, k α * x α) : ℂ)) *
        Complex.exp (-(I : ℂ) * ((2 * ∑ α : Fin d, n α * x α : ℝ) : ℂ))) := by
  intro M kk nn kn
  have hReq : rotatingBlade (planeWaveFrame k n) = fun y ↦
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (Real.sin (planeWaveAlpha k y) : ℂ)
        | ⟨0, _⟩, ⟨1, _⟩ =>
            Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ)) *
              (-Real.cos (planeWaveAlpha k y) : ℂ)
        | ⟨1, _⟩, ⟨0, _⟩ =>
            Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ)) *
              (-Real.cos (planeWaveAlpha k y) : ℂ)
        | ⟨1, _⟩, ⟨1, _⟩ => -(Real.sin (planeWaveAlpha k y) : ℂ) := by
    funext y
    have hfun : planeWaveFrame k n =
        emFrame (planeWaveAlpha n) (planeWaveBeta n) (planeWaveRho k) := rfl
    rw [hfun, emFrame_rotatingBlade]
    ext i j
    have h2ρ : 2 * planeWaveRho k y = planeWaveAlpha k y - Real.pi / 2 := by
      unfold planeWaveRho planeWaveAlpha; ring
    have hαβ : planeWaveAlpha n y - planeWaveBeta n y = 2 * planeWaveAlpha n y := by
      unfold planeWaveAlpha planeWaveBeta; ring
    fin_cases i <;> fin_cases j <;>
      simp only [emBladeMatrix, Matrix.of_apply, h2ρ, hαβ, Real.cos_sub_pi_div_two,
        Real.sin_sub_pi_div_two, Complex.ofReal_neg]
  have hRdiff : DifferentiableAt ℝ (rotatingBlade (planeWaveFrame k n)) x := by
    rw [hReq, differentiableAt_matrix_iff]
    intro i j
    have hk := (planeWaveAlpha_contDiff k).differentiable (by simp) x
    have hn := (planeWaveAlpha_contDiff n).differentiable (by simp) x
    have hsin : DifferentiableAt ℝ (fun y ↦ (Real.sin (planeWaveAlpha k y) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        ((Real.differentiableAt_sin (x := planeWaveAlpha k x)).comp x hk)
    have hcos : DifferentiableAt ℝ (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x :=
      (Complex.ofRealCLM.differentiableAt.comp x
        ((Real.differentiableAt_cos (x := planeWaveAlpha k x)).comp x hk)).neg
    have hexpP : DifferentiableAt ℝ
        (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ))) x :=
      Complex.differentiableAt_exp.comp x
        ((Complex.ofRealCLM.differentiableAt.comp x (hn.const_mul 2)).const_mul (I : ℂ))
    have hexpM : DifferentiableAt ℝ
        (fun y ↦ Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ))) x :=
      Complex.differentiableAt_exp.comp x
        ((Complex.ofRealCLM.differentiableAt.comp x (hn.const_mul 2)).const_mul (-I : ℂ))
    fin_cases i <;> fin_cases j
    · exact hsin
    · exact hexpP.fun_mul hcos
    · exact hexpM.fun_mul hcos
    · exact hsin.neg
  have hd00 : ∀ ν : Fin d, partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x 0 0 =
      (k ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ) := by
    intro ν
    rw [partialDeriv_matrix_apply hRdiff ν 0 0]
    have hfun : (fun y ↦ rotatingBlade (planeWaveFrame k n) y 0 0) =
        (fun y ↦ (Real.sin (planeWaveAlpha k y) : ℂ)) := by funext y; rw [hReq]; rfl
    rw [hfun, partialDeriv_sin_complex ((planeWaveAlpha_contDiff k).differentiable (by simp) x) ν,
      partialDeriv_planeWaveAlpha]
  have hd11 : ∀ ν : Fin d, partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x 1 1 =
      -((k ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ)) := by
    intro ν
    rw [partialDeriv_matrix_apply hRdiff ν 1 1]
    have hfun : (fun y ↦ rotatingBlade (planeWaveFrame k n) y 1 1) =
        (fun y ↦ -(Real.sin (planeWaveAlpha k y) : ℂ)) := by funext y; rw [hReq]; rfl
    rw [hfun, partialDeriv_neg,
      partialDeriv_sin_complex ((planeWaveAlpha_contDiff k).differentiable (by simp) x) ν,
      partialDeriv_planeWaveAlpha]
  have hd01 : ∀ ν : Fin d, partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x 0 1 =
      (-(2 * I : ℂ) * (n ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ) +
        (k ν : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ)) *
        Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)) := by
    intro ν
    rw [partialDeriv_matrix_apply hRdiff ν 0 1]
    have hfun : (fun y ↦ rotatingBlade (planeWaveFrame k n) y 0 1) =
        (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ)) *
          (-Real.cos (planeWaveAlpha k y) : ℂ)) := by funext y; rw [hReq]; rfl
    rw [hfun]
    have hk := (planeWaveAlpha_contDiff k).differentiable (by simp) x
    have hn := (planeWaveAlpha_contDiff n).differentiable (by simp) x
    have h1 : DifferentiableAt ℝ
        (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ))) x :=
      Complex.differentiableAt_exp.comp x
        ((Complex.ofRealCLM.differentiableAt.comp x (hn.const_mul 2)).const_mul (I : ℂ))
    have h2 : DifferentiableAt ℝ (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x :=
      (Complex.ofRealCLM.differentiableAt.comp x
        ((Real.differentiableAt_cos (x := planeWaveAlpha k x)).comp x hk)).neg
    have hprod : HasFDerivAt
        (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ)) *
          (-Real.cos (planeWaveAlpha k y) : ℂ))
        (Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)) •
            fderiv ℝ (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x +
          (-Real.cos (planeWaveAlpha k x) : ℂ) •
            fderiv ℝ (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ))) x) x :=
      h1.hasFDerivAt.fun_mul h2.hasFDerivAt
    rw [partialDeriv_def, hprod.fderiv]
    change Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)) *
        partialDeriv ν (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x +
      (-Real.cos (planeWaveAlpha k x) : ℂ) *
        partialDeriv ν (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ))) x = _
    have hd_negcos : partialDeriv ν (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x =
        (k ν : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ) := by
      have hneg : (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) =
          (fun y ↦ -(Real.cos (planeWaveAlpha k y) : ℂ)) := by funext y; push_cast; rfl
      rw [hneg, partialDeriv_neg, partialDeriv_cos_complex hk ν, partialDeriv_planeWaveAlpha,
        neg_neg]
    have hd_exp : partialDeriv ν
        (fun y ↦ Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n y : ℝ) : ℂ))) x =
        (I : ℂ) * ((2 * n ν : ℝ) : ℂ) *
          Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)) := by
      rw [partialDeriv_cexp_I_real (hn.const_mul 2) ν]
      have h2n : partialDeriv ν (fun y ↦ 2 * planeWaveAlpha n y) x = 2 * n ν := by
        have h := partialDeriv_const_smul (2 : ℝ) hn ν
        simpa only [smul_eq_mul, partialDeriv_planeWaveAlpha] using h
      rw [h2n]
    rw [hd_negcos, hd_exp]
    push_cast
    ring
  have hd10 : ∀ ν : Fin d, partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x 1 0 =
      ((2 * I : ℂ) * (n ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ) +
        (k ν : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ)) *
        Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)) := by
    intro ν
    rw [partialDeriv_matrix_apply hRdiff ν 1 0]
    have hfun : (fun y ↦ rotatingBlade (planeWaveFrame k n) y 1 0) =
        (fun y ↦ Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n y) : ℝ) : ℂ)) *
          (-Real.cos (planeWaveAlpha k y) : ℂ)) := by
      funext y; rw [hReq]; simp only [Matrix.of_apply, Complex.ofReal_neg, mul_neg, neg_mul]
    rw [hfun]
    have hk := (planeWaveAlpha_contDiff k).differentiable (by simp) x
    have hn := (planeWaveAlpha_contDiff n).differentiable (by simp) x
    have hneg2n : DifferentiableAt ℝ (fun y ↦ -(2 * planeWaveAlpha n y)) x :=
      (hn.const_mul 2).neg
    have h1 : DifferentiableAt ℝ
        (fun y ↦ Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n y) : ℝ) : ℂ))) x :=
      Complex.differentiableAt_exp.comp x
        ((Complex.ofRealCLM.differentiableAt.comp x hneg2n).const_mul (I : ℂ))
    have h2 : DifferentiableAt ℝ (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x :=
      (Complex.ofRealCLM.differentiableAt.comp x
        ((Real.differentiableAt_cos (x := planeWaveAlpha k x)).comp x hk)).neg
    have hprod : HasFDerivAt
        (fun y ↦ Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n y) : ℝ) : ℂ)) *
          (-Real.cos (planeWaveAlpha k y) : ℂ))
        (Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n x) : ℝ) : ℂ)) •
            fderiv ℝ (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x +
          (-Real.cos (planeWaveAlpha k x) : ℂ) •
            fderiv ℝ
              (fun y ↦ Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n y) : ℝ) : ℂ))) x) x :=
      h1.hasFDerivAt.fun_mul h2.hasFDerivAt
    rw [partialDeriv_def, hprod.fderiv]
    change Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n x) : ℝ) : ℂ)) *
        partialDeriv ν (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x +
      (-Real.cos (planeWaveAlpha k x) : ℂ) *
        partialDeriv ν
          (fun y ↦ Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n y) : ℝ) : ℂ))) x = _
    have hd_negcos : partialDeriv ν (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) x =
        (k ν : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ) := by
      have hneg : (fun y ↦ (-Real.cos (planeWaveAlpha k y) : ℂ)) =
          (fun y ↦ -(Real.cos (planeWaveAlpha k y) : ℂ)) := by funext y; push_cast; rfl
      rw [hneg, partialDeriv_neg, partialDeriv_cos_complex hk ν, partialDeriv_planeWaveAlpha,
        neg_neg]
    have hd_exp : partialDeriv ν
        (fun y ↦ Complex.exp ((I : ℂ) * ((-(2 * planeWaveAlpha n y) : ℝ) : ℂ))) x =
        (I : ℂ) * ((-(2 * n ν) : ℝ) : ℂ) *
          Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)) := by
      rw [partialDeriv_cexp_I_real hneg2n ν]
      have h2n : partialDeriv ν (fun y ↦ -(2 * planeWaveAlpha n y)) x = -(2 * n ν) := by
        rw [partialDeriv_neg]
        have h := partialDeriv_const_smul (2 : ℝ) hn ν
        simpa only [smul_eq_mul, partialDeriv_planeWaveAlpha] using congrArg Neg.neg h
      rw [h2n]
      simp only [Complex.ofReal_neg, mul_neg, neg_mul]
    rw [hd_negcos, hd_exp]
    simp only [Complex.ofReal_neg, mul_neg, neg_mul]
    push_cast
    ring
  have horth_k : ∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (k ν : ℂ)) = 0 := by
    have hr : ∑ ν : Fin d, η ν * ((kk * n ν - kn * k ν) * k ν) = 0 := by
      have hexp : ∀ ν : Fin d, η ν * ((kk * n ν - kn * k ν) * k ν) =
          kk * (η ν * k ν * n ν) - kn * (η ν * k ν * k ν) := fun ν ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change kk * kn - kn * kk = 0
      ring
    exact_mod_cast hr
  have hdot_n : ∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (n ν : ℂ)) =
      ((kk * nn - kn ^ 2 : ℝ) : ℂ) := by
    have hr : ∑ ν : Fin d, η ν * ((kk * n ν - kn * k ν) * n ν) = kk * nn - kn ^ 2 := by
      have hexp : ∀ ν : Fin d, η ν * ((kk * n ν - kn * k ν) * n ν) =
          kk * (η ν * n ν * n ν) - kn * (η ν * k ν * n ν) := fun ν ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change kk * nn - kn * kn = kk * nn - kn ^ 2
      ring
    exact_mod_cast hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, planeWave_maxwellDiv, hd00]
    have hpull : ∑ ν : Fin d, (η ν : ℂ) *
        (-(((kk * n ν - kn * k ν) * Real.sin (∑ α : Fin d, k α * x α) : ℝ) : ℂ) *
          ((k ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ))) =
        -((Real.sin (∑ α : Fin d, k α * x α) : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ)) *
          ∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (k ν : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      push_cast; ring
    rw [hpull, horth_k, mul_zero]
  · simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, planeWave_maxwellDiv, hd11]
    have hpull : ∑ ν : Fin d, (η ν : ℂ) *
        (-(((kk * n ν - kn * k ν) * Real.sin (∑ α : Fin d, k α * x α) : ℝ) : ℂ) *
          -((k ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ))) =
        ((Real.sin (∑ α : Fin d, k α * x α) : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ)) *
          ∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (k ν : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      push_cast; ring
    rw [hpull, horth_k, mul_zero]
  · simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, planeWave_maxwellDiv, hd01]
    have hsplit : ∑ ν : Fin d, (η ν : ℂ) *
        (-(((kk * n ν - kn * k ν) * Real.sin (∑ α : Fin d, k α * x α) : ℝ) : ℂ) *
          ((-(2 * I : ℂ) * (n ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ) +
            (k ν : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ)) *
            Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)))) =
        ((2 * I : ℂ) * (Real.sin (∑ α : Fin d, k α * x α) : ℂ) *
          (Real.cos (planeWaveAlpha k x) : ℂ) *
          Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ))) *
          (∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (n ν : ℂ))) -
        ((Real.sin (∑ α : Fin d, k α * x α) : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ) *
          Complex.exp ((I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ))) *
          (∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (k ν : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      push_cast; ring
    rw [hsplit, hdot_n, horth_k, mul_zero, sub_zero]
    unfold planeWaveAlpha
    ring
  · simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, planeWave_maxwellDiv, hd10]
    have hsplit : ∑ ν : Fin d, (η ν : ℂ) *
        (-(((kk * n ν - kn * k ν) * Real.sin (∑ α : Fin d, k α * x α) : ℝ) : ℂ) *
          (((2 * I : ℂ) * (n ν : ℂ) * (Real.cos (planeWaveAlpha k x) : ℂ) +
            (k ν : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ)) *
            Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ)))) =
        ((-2 * I : ℂ) * (Real.sin (∑ α : Fin d, k α * x α) : ℂ) *
          (Real.cos (planeWaveAlpha k x) : ℂ) *
          Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ))) *
          (∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (n ν : ℂ))) -
        ((Real.sin (∑ α : Fin d, k α * x α) : ℂ) * (Real.sin (planeWaveAlpha k x) : ℂ) *
          Complex.exp (-(I : ℂ) * ((2 * planeWaveAlpha n x : ℝ) : ℂ))) *
          (∑ ν : Fin d, (η ν : ℂ) * (((kk * n ν - kn * k ν : ℝ) : ℂ) * (k ν : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      push_cast; ring
    rw [hsplit, hdot_n, horth_k, mul_zero, sub_zero]
    unfold planeWaveAlpha
    ring

/-- For a nonzero wave vector `k`, the plane wave satisfies the frame-varied modified Maxwell
equation `(∂^μ F_{μν}) ∂^ν R = 0` everywhere on `ℝ^d` if and only if
`(k · k)(n · n) = (k · n)^2`. -/
theorem planeWave_modifiedMaxwell_iff (η k n : Fin d → ℝ) (hk : ∃ μ, k μ ≠ 0) :
    (∀ x : Fin d → ℝ,
      ∑ ν : Fin d, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x •
          partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x) = 0) ↔
      (∑ μ : Fin d, η μ * k μ * k μ) * (∑ μ : Fin d, η μ * n μ * n μ) =
        (∑ μ : Fin d, η μ * k μ * n μ) ^ 2 := by
  constructor
  · intro hall
    obtain ⟨μ₀, hμ₀⟩ := hk
    let x₀ : Fin d → ℝ := Pi.single μ₀ ((Real.pi / 4) / k μ₀)
    have hkx : ∑ α : Fin d, k α * x₀ α = Real.pi / 4 := by
      rw [Finset.sum_eq_single μ₀]
      · simp [x₀, mul_div_cancel₀ _ hμ₀]
      · intro α _ hα; simp [x₀, Pi.single_eq_of_ne hα]
      · intro h; exact (h (Finset.mem_univ μ₀)).elim
    have h01 := (planeWave_modifiedMaxwell_entries η k n x₀).2.2.1
    have hzero : (∑ ν : Fin d, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x₀ •
          partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x₀)) 0 1 = 0 := by
      rw [hall x₀]; rfl
    rw [hzero, hkx, Real.sin_pi_div_four, Real.cos_pi_div_four] at h01
    have hne : ((2 * I : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        Complex.exp ((I : ℂ) * ((2 * ∑ α : Fin d, n α * x₀ α : ℝ) : ℂ))) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (Complex.exp_ne_zero _)
      · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
      · exact_mod_cast div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
      · exact_mod_cast div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
    have hfac : (((∑ μ : Fin d, η μ * k μ * k μ) * (∑ μ : Fin d, η μ * n μ * n μ) -
        (∑ μ : Fin d, η μ * k μ * n μ) ^ 2 : ℝ) : ℂ) *
        ((2 * I : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          Complex.exp ((I : ℂ) * ((2 * ∑ α : Fin d, n α * x₀ α : ℝ) : ℂ))) = 0 := by
      linear_combination -h01
    have hzeroC := (mul_eq_zero.mp hfac).resolve_right hne
    have hzeroR : (∑ μ : Fin d, η μ * k μ * k μ) * (∑ μ : Fin d, η μ * n μ * n μ) -
        (∑ μ : Fin d, η μ * k μ * n μ) ^ 2 = 0 := by exact_mod_cast hzeroC
    linarith
  · intro heq x
    have hsub : (∑ μ : Fin d, η μ * k μ * k μ) * (∑ μ : Fin d, η μ * n μ * n μ) -
        (∑ μ : Fin d, η μ * k μ * n μ) ^ 2 = 0 := sub_eq_zero.mpr heq
    obtain ⟨h00, h11, h01, h10⟩ := planeWave_modifiedMaxwell_entries η k n x
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · change (∑ ν : Fin d, (η ν : ℂ) •
          (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x •
            partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x)) 0 1 = 0
      rw [h01, hsub]; simp
    · change (∑ ν : Fin d, (η ν : ℂ) •
          (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x •
            partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x)) 1 0 = 0
      rw [h10, hsub]; simp
    · exact h11

/-- Vacuum Maxwell plane-wave conditions `k · k = 0` and `k · n = 0` imply both the vacuum
Maxwell equation `∂^μ F_{μν} = 0` and the modified frame-varied Maxwell equation
`(∂^μ F_{μν}) ∂^ν R = 0` everywhere on `ℝ^d`. -/
theorem planeWave_modifiedMaxwell_of_maxwell_cond {η k n : Fin d → ℝ}
    (hkk : ∑ μ : Fin d, η μ * k μ * k μ = 0)
    (hkn : ∑ μ : Fin d, η μ * k μ * n μ = 0) :
    (∀ ν : Fin d, ∀ x : Fin d → ℝ,
      maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x = 0) ∧
    (∀ x : Fin d → ℝ,
      ∑ ν : Fin d, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x •
          partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x) = 0) := by
  have hmax : ∀ ν : Fin d, ∀ x : Fin d → ℝ,
      maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x = 0 := by
    intro ν x
    rw [planeWave_maxwellDiv, hkk, hkn]
    simp
  refine ⟨hmax, fun x ↦ ?_⟩
  simp [hmax]

/-- In 4D Minkowski spacetime `η = (1, -1, -1, -1)`, the plane wave with spacelike wave vector
`k = (0, 1, 0, 0)` (`k · k = -1`) and lightlike orthogonal polarization `n = (1, 0, 1, 0)`
(`n · n = 0`, `k · n = 0`) satisfies `(∂^μ F_{μν}) ∂^ν R = 0` everywhere while violating
`∂^μ F_{μν} = 0` at `x = (0, π/2, 0, 0)`. -/
theorem planeWave_nonMaxwell_solution :
    let η : Fin 4 → ℝ := ![1, -1, -1, -1]
    let k : Fin 4 → ℝ := ![0, 1, 0, 0]
    let n : Fin 4 → ℝ := ![1, 0, 1, 0]
    (∀ x : Fin 4 → ℝ,
      ∑ ν : Fin 4, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame (planeWaveFrame k n)) ν x •
          partialDeriv ν (rotatingBlade (planeWaveFrame k n)) x) = 0) ∧
    maxwellDiv η (potOfFrame (planeWaveFrame k n)) 0 ![0, Real.pi / 2, 0, 0] ≠ 0 := by
  intro η k n
  constructor
  · rw [planeWave_modifiedMaxwell_iff η k n ⟨1, by simp [k]⟩]
    simp [η, k, n, Fin.sum_univ_four]
  · rw [planeWave_maxwellDiv]
    simp [η, k, n, Fin.sum_univ_four]

end PlaneWave

end Papers.arxiv_2210_08222.Examples
