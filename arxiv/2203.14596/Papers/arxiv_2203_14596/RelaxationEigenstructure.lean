module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2203_14596.Relaxation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Eigenstructure, Hyperbolicity, and Linear Degeneracy of the Off-Equilibrium Relaxation System

Companion module to `Papers.«arxiv-2203.14596».Relaxation` establishing the characteristic
polynomial, 11 right eigenvectors, hyperbolicity away from sonic resonance, Fréchet linear
degeneracy of all 11 characteristic fields, non-vacuity witness, and supersonic sonic-resonance
counterexample (`arXiv:2203.14596`, Section 7 and Appendix D).

## Main declarations

* `Papers.«arxiv-2203.14596».eigvecZero1`–`Papers.«arxiv-2203.14596».eigvecZero5`,
  `Papers.«arxiv-2203.14596».eigvecAdv1`–`Papers.«arxiv-2203.14596».eigvecAdv4`,
  `Papers.«arxiv-2203.14596».eigvecAcoustPos`,
  `Papers.«arxiv-2203.14596».eigvecAcoustNeg`,
  `Papers.«arxiv-2203.14596».relaxationEigenvectors`: all 11 right eigenvectors and their
  eigenvalue equations (`relaxationMatrix_mulVec_*`).
* `Papers.«arxiv-2203.14596».relaxationMatrix_charpoly`: exact characteristic polynomial
  $X^5 (X - u^P / (1-\alpha))^4 (X - a / (\alpha \rho^P)) (X + a / (\alpha \rho^P))$.
* `Papers.«arxiv-2203.14596».relaxationEigenvectors_linearIndependent`,
  `Papers.«arxiv-2203.14596».relaxationMatrix_hyperbolic`,
  `Papers.«arxiv-2203.14596».relaxation_nonvacuity_witness`,
  `Papers.«arxiv-2203.14596».not_relaxationMatrix_diagonalizable_at_sonic_resonance`: linear
  independence, spanning basis, hyperbolicity away from sonic resonance, non-vacuity witness, and
  failure of diagonalizability at sonic resonance $\alpha \rho^P u^P = (1 - \alpha) a$.
* `Papers.«arxiv-2203.14596».relaxation_linearlyDegenerate`: Fréchet-derivative verification of
  linear degeneracy of all 11 characteristic fields.

## Source correspondence

Corresponds to `main.tex`, Section 7 (proposition at lines
1728–1733) and Appendix D (`\label{eq: eigenvectors}`, lines 3865–3926).

## Formalization notes

* In Section 7 (lines 1728–1733) and Appendix D (`\eqref{eq: eigenvectors}`, lines 3915–3925),
  the off-equilibrium ($\nu = 0$) relaxation system is stated unconditionally to be hyperbolic with
  eigenvectors $\mathbf{r}_{\pm}$ having denominator $\rho^P u^P \mp a$ (or
  $\alpha \rho^P u^P \mp (1 - \alpha) a$ for general $\alpha \in (0, 1)$). When the advection
  eigenvalue $u^P / (1 - \alpha)$ collides with an acoustic eigenvalue $\pm a / (\alpha \rho^P)$
  (sonic resonance $\alpha \rho^P u^P = \pm (1 - \alpha) a$), the algebraic multiplicity rises
  to $5$ while the geometric multiplicity drops to $4$, so no basis of 11 real eigenvectors exists
  (`not_relaxationMatrix_diagonalizable_at_sonic_resonance`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_14596

open Matrix Polynomial

/-- First eigenvector associated with eigenvalue $0$: $e_2 = (0, 0, 1, 0, \dots, 0)^T$. -/
def eigvecZero1 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 2 => 1
  | _ => 0

/-- Component evaluation of `eigvecZero1`. -/
theorem eigvecZero1_apply (i : Fin 11) :
    eigvecZero1 i = match i.1 with | 2 => 1 | _ => 0 := rfl

/-- Second eigenvector associated with eigenvalue $0$: $(0, -\rho^P, 0, 1, 0, \dots, 0)^T$. -/
def eigvecZero2 (ρP : ℝ) : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 1 => -ρP
  | 3 => 1
  | _ => 0

/-- Component evaluation of `eigvecZero2`. -/
theorem eigvecZero2_apply (ρP : ℝ) (i : Fin 11) :
    eigvecZero2 ρP i = match i.1 with | 1 => -ρP | 3 => 1 | _ => 0 := rfl

/-- Third eigenvector associated with eigenvalue $0$: $e_4 = (0, 0, 0, 0, 1, 0, \dots, 0)^T$. -/
def eigvecZero3 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 4 => 1
  | _ => 0

/-- Component evaluation of `eigvecZero3`. -/
theorem eigvecZero3_apply (i : Fin 11) :
    eigvecZero3 i = match i.1 with | 4 => 1 | _ => 0 := rfl

/-- Fourth eigenvector associated with eigenvalue $0$: $e_5 = (0, 0, 0, 0, 0, 1, 0, \dots, 0)^T$. -/
def eigvecZero4 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 5 => 1
  | _ => 0

/-- Component evaluation of `eigvecZero4`. -/
theorem eigvecZero4_apply (i : Fin 11) :
    eigvecZero4 i = match i.1 with | 5 => 1 | _ => 0 := rfl

/-- Fifth eigenvector associated with eigenvalue $0$:
$e_6 = (0, 0, 0, 0, 0, 0, 1, 0, \dots, 0)^T$. -/
def eigvecZero5 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 6 => 1
  | _ => 0

/-- Component evaluation of `eigvecZero5`. -/
theorem eigvecZero5_apply (i : Fin 11) :
    eigvecZero5 i = match i.1 with | 6 => 1 | _ => 0 := rfl

/-- First eigenvector associated with advection eigenvalue $u^P/(1-\alpha)$: $e_7$. -/
def eigvecAdv1 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 7 => 1
  | _ => 0

/-- Component evaluation of `eigvecAdv1`. -/
theorem eigvecAdv1_apply (i : Fin 11) :
    eigvecAdv1 i = match i.1 with | 7 => 1 | _ => 0 := rfl

/-- Second eigenvector associated with advection eigenvalue $u^P/(1-\alpha)$: $e_8$. -/
def eigvecAdv2 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 8 => 1
  | _ => 0

/-- Component evaluation of `eigvecAdv2`. -/
theorem eigvecAdv2_apply (i : Fin 11) :
    eigvecAdv2 i = match i.1 with | 8 => 1 | _ => 0 := rfl

/-- Third eigenvector associated with advection eigenvalue $u^P/(1-\alpha)$: $e_9$. -/
def eigvecAdv3 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 9 => 1
  | _ => 0

/-- Component evaluation of `eigvecAdv3`. -/
theorem eigvecAdv3_apply (i : Fin 11) :
    eigvecAdv3 i = match i.1 with | 9 => 1 | _ => 0 := rfl

/-- Fourth eigenvector associated with advection eigenvalue $u^P/(1-\alpha)$: $e_{10}$. -/
def eigvecAdv4 : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 10 => 1
  | _ => 0

/-- Component evaluation of `eigvecAdv4`. -/
theorem eigvecAdv4_apply (i : Fin 11) :
    eigvecAdv4 i = match i.1 with | 10 => 1 | _ => 0 := rfl

/-- Right-going acoustic eigenvector associated with eigenvalue $+a/(\alpha \rho^P)$. -/
def eigvecAcoustPos (α a ρP uP ρA : ℝ) : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 0 => 1
  | 1 => a
  | 10 => -(α * ρP * ρA) / (α * ρP * uP - (1 - α) * a)
  | _ => 0

/-- Component evaluation of `eigvecAcoustPos`. -/
theorem eigvecAcoustPos_apply (α a ρP uP ρA : ℝ) (i : Fin 11) :
    eigvecAcoustPos α a ρP uP ρA i =
      match i.1 with
      | 0 => 1
      | 1 => a
      | 10 => -(α * ρP * ρA) / (α * ρP * uP - (1 - α) * a)
      | _ => 0 :=
  rfl

/-- Left-going acoustic eigenvector associated with eigenvalue $-a/(\alpha \rho^P)$. -/
def eigvecAcoustNeg (α a ρP uP ρA : ℝ) : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 0 => 1
  | 1 => -a
  | 10 => -(α * ρP * ρA) / (α * ρP * uP + (1 - α) * a)
  | _ => 0

/-- Component evaluation of `eigvecAcoustNeg`. -/
theorem eigvecAcoustNeg_apply (α a ρP uP ρA : ℝ) (i : Fin 11) :
    eigvecAcoustNeg α a ρP uP ρA i =
      match i.1 with
      | 0 => 1
      | 1 => -a
      | 10 => -(α * ρP * ρA) / (α * ρP * uP + (1 - α) * a)
      | _ => 0 :=
  rfl

/-- At $\alpha = 1/2$, `eigvecAcoustPos` reduces to the symmetric formula
$[1, a, 0, \dots, 0, -\rho^P \rho^A / (\rho^P u^P - a)]^T$. -/
theorem eigvecAcoustPos_half (a ρP uP ρA : ℝ) :
    eigvecAcoustPos (1 / 2) a ρP uP ρA = fun i : Fin 11 ↦
      match i.1 with
      | 0 => 1
      | 1 => a
      | 10 => -(ρP * ρA) / (ρP * uP - a)
      | _ => 0 := by
  ext i
  fin_cases i <;>
    first
    | rfl
    | (simp only [eigvecAcoustPos_apply]
       have hden : ((1 / 2 : ℝ) * ρP * uP - (1 - 1 / 2) * a) = (1 / 2) * (ρP * uP - a) := by
         ring
       rw [hden]
       simp only [div_eq_mul_inv, mul_inv]
       norm_num
       ring)

/-- At $\alpha = 1/2$, `eigvecAcoustNeg` reduces to the symmetric formula
$[1, -a, 0, \dots, 0, -\rho^P \rho^A / (\rho^P u^P + a)]^T$. -/
theorem eigvecAcoustNeg_half (a ρP uP ρA : ℝ) :
    eigvecAcoustNeg (1 / 2) a ρP uP ρA = fun i : Fin 11 ↦
      match i.1 with
      | 0 => 1
      | 1 => -a
      | 10 => -(ρP * ρA) / (ρP * uP + a)
      | _ => 0 := by
  ext i
  fin_cases i <;>
    first
    | rfl
    | (simp only [eigvecAcoustNeg_apply]
       have hden : ((1 / 2 : ℝ) * ρP * uP + (1 - 1 / 2) * a) = (1 / 2) * (ρP * uP + a) := by
         ring
       rw [hden]
       simp only [div_eq_mul_inv, mul_inv]
       norm_num
       ring)

/-- Family of all 11 eigenvectors of `relaxationMatrix` indexed by `Fin 11`. -/
def relaxationEigenvectors (α a ρP uP ρA : ℝ) : Fin 11 → (Fin 11 → ℝ)
  | ⟨0, _⟩ => eigvecZero1
  | ⟨1, _⟩ => eigvecZero2 ρP
  | ⟨2, _⟩ => eigvecZero3
  | ⟨3, _⟩ => eigvecZero4
  | ⟨4, _⟩ => eigvecZero5
  | ⟨5, _⟩ => eigvecAdv1
  | ⟨6, _⟩ => eigvecAdv2
  | ⟨7, _⟩ => eigvecAdv3
  | ⟨8, _⟩ => eigvecAdv4
  | ⟨9, _⟩ => eigvecAcoustPos α a ρP uP ρA
  | ⟨10, _⟩ => eigvecAcoustNeg α a ρP uP ρA

/-- Column-index unfolding of `relaxationEigenvectors`. -/
theorem relaxationEigenvectors_apply (α a ρP uP ρA : ℝ) (k : Fin 11) :
    relaxationEigenvectors α a ρP uP ρA k =
      match k.1 with
      | 0 => eigvecZero1
      | 1 => eigvecZero2 ρP
      | 2 => eigvecZero3
      | 3 => eigvecZero4
      | 4 => eigvecZero5
      | 5 => eigvecAdv1
      | 6 => eigvecAdv2
      | 7 => eigvecAdv3
      | 8 => eigvecAdv4
      | 9 => eigvecAcoustPos α a ρP uP ρA
      | _ => eigvecAcoustNeg α a ρP uP ρA := by
  fin_cases k <;> rfl

/-- Family of the 11 eigenvalues of `relaxationMatrix` matching `relaxationEigenvectors`. -/
def relaxationEigenvalues (α a ρP uP : ℝ) : Fin 11 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => uP / (1 - α)
  | ⟨6, _⟩ => uP / (1 - α)
  | ⟨7, _⟩ => uP / (1 - α)
  | ⟨8, _⟩ => uP / (1 - α)
  | ⟨9, _⟩ => a / (α * ρP)
  | ⟨10, _⟩ => -(a / (α * ρP))

/-- Index evaluation of `relaxationEigenvalues`. -/
theorem relaxationEigenvalues_apply (α a ρP uP : ℝ) (k : Fin 11) :
    relaxationEigenvalues α a ρP uP k =
      match k.1 with
      | 5 | 6 | 7 | 8 => uP / (1 - α)
      | 9 => a / (α * ρP)
      | 10 => -(a / (α * ρP))
      | _ => 0 := by
  fin_cases k <;> rfl

private lemma sum_univ_eleven (f : Fin 11 → ℝ) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have huniv : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- `eigvecZero1` lies in the kernel of `relaxationMatrix`. -/
theorem relaxationMatrix_mulVec_eigvecZero1 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecZero1 = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecZero1_apply]

/-- `eigvecZero2 ρP` lies in the kernel of `relaxationMatrix` when `ρP ≠ 0`. -/
theorem relaxationMatrix_mulVec_eigvecZero2 {α a ρP uP ρA : ℝ} (hρP : ρP ≠ 0) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecZero2 ρP = 0 := by
  ext i
  fin_cases i <;>
    try (simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply,
      eigvecZero2_apply]; done)
  dsimp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [sum_univ_eleven]
  simp only [relaxationMatrix_apply, eigvecZero2_apply]
  norm_num
  rw [mul_right_comm ρP⁻¹ α⁻¹ ρP, inv_mul_cancel₀ hρP]
  ring

/-- `eigvecZero3` lies in the kernel of `relaxationMatrix`. -/
theorem relaxationMatrix_mulVec_eigvecZero3 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecZero3 = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecZero3_apply]

/-- `eigvecZero4` lies in the kernel of `relaxationMatrix`. -/
theorem relaxationMatrix_mulVec_eigvecZero4 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecZero4 = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecZero4_apply]

/-- `eigvecZero5` lies in the kernel of `relaxationMatrix`. -/
theorem relaxationMatrix_mulVec_eigvecZero5 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecZero5 = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecZero5_apply]

/-- `eigvecAdv1` is a right eigenvector of `relaxationMatrix` with eigenvalue `uP / (1 - α)`. -/
theorem relaxationMatrix_mulVec_eigvecAdv1 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecAdv1 = (uP / (1 - α)) • eigvecAdv1 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecAdv1_apply]

/-- `eigvecAdv2` is a right eigenvector of `relaxationMatrix` with eigenvalue `uP / (1 - α)`. -/
theorem relaxationMatrix_mulVec_eigvecAdv2 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecAdv2 = (uP / (1 - α)) • eigvecAdv2 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecAdv2_apply]

/-- `eigvecAdv3` is a right eigenvector of `relaxationMatrix` with eigenvalue `uP / (1 - α)`. -/
theorem relaxationMatrix_mulVec_eigvecAdv3 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecAdv3 = (uP / (1 - α)) • eigvecAdv3 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecAdv3_apply]

/-- `eigvecAdv4` is a right eigenvector of `relaxationMatrix` with eigenvalue `uP / (1 - α)`. -/
theorem relaxationMatrix_mulVec_eigvecAdv4 (α a ρP uP ρA : ℝ) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecAdv4 = (uP / (1 - α)) • eigvecAdv4 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply, eigvecAdv4_apply]

/-- `eigvecAcoustPos` is a right eigenvector of `relaxationMatrix` with eigenvalue
`a / (α * ρP)` under non-degeneracy and non-resonance `α * ρP * uP ≠ (1 - α) * a`. -/
theorem relaxationMatrix_mulVec_eigvecAcoustPos
    {α a ρP uP ρA : ℝ} (hα : α ≠ 0) (hα1 : 1 - α ≠ 0) (hρP : ρP ≠ 0)
    (hres : α * ρP * uP ≠ (1 - α) * a) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecAcoustPos α a ρP uP ρA =
      (a / (α * ρP)) • eigvecAcoustPos α a ρP uP ρA := by
  have hden : α * ρP * uP - (1 - α) * a ≠ 0 := sub_ne_zero.mpr hres
  ext i
  fin_cases i <;>
    try (simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply,
      eigvecAcoustPos_apply]; done)
  · dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_univ_eleven]
    simp only [relaxationMatrix_apply, eigvecAcoustPos_apply]
    norm_num
    ring
  · dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_univ_eleven]
    simp only [relaxationMatrix_apply, eigvecAcoustPos_apply]
    norm_num
    ring
  · dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_univ_eleven]
    simp only [relaxationMatrix_apply, eigvecAcoustPos_apply]
    norm_num
    field_simp [hα, hα1, hρP]
    have hden' : α * uP * ρP - (1 - α) * a ≠ 0 := fun h ↦ hden (by linarith)
    field_simp [hden']
    ring

/-- `eigvecAcoustNeg` is a right eigenvector of `relaxationMatrix` with eigenvalue
`-(a / (α * ρP))` under non-degeneracy and non-resonance `α * ρP * uP ≠ -(1 - α) * a`. -/
theorem relaxationMatrix_mulVec_eigvecAcoustNeg
    {α a ρP uP ρA : ℝ} (hα : α ≠ 0) (hα1 : 1 - α ≠ 0) (hρP : ρP ≠ 0)
    (hres : α * ρP * uP ≠ -(1 - α) * a) :
    relaxationMatrix α a ρP uP ρA *ᵥ eigvecAcoustNeg α a ρP uP ρA =
      (-(a / (α * ρP))) • eigvecAcoustNeg α a ρP uP ρA := by
  have hden : α * ρP * uP + (1 - α) * a ≠ 0 := fun h ↦ hres (by linarith)
  ext i
  fin_cases i <;>
    try (simp [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply,
      eigvecAcoustNeg_apply]; done)
  · dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_univ_eleven]
    simp only [relaxationMatrix_apply, eigvecAcoustNeg_apply]
    norm_num
    ring
  · dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_univ_eleven]
    simp only [relaxationMatrix_apply, eigvecAcoustNeg_apply]
    norm_num
    ring
  · dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_univ_eleven]
    simp only [relaxationMatrix_apply, eigvecAcoustNeg_apply]
    norm_num
    field_simp [hα, hα1, hρP]
    have hden' : α * uP * ρP + (1 - α) * a ≠ 0 := fun h ↦ hden (by linarith)
    field_simp [hden']
    ring

/-! ### 3. Characteristic polynomial, linear independence, and hyperbolicity -/

private def relaxationBlockMap : Fin 11 → Fin 10
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 7
  | ⟨8, _⟩ => 8
  | ⟨9, _⟩ => 9
  | ⟨10, _⟩ => 0

private lemma relaxationMatrix_blockTriangular (α a ρP uP ρA : ℝ) :
    (relaxationMatrix α a ρP uP ρA).BlockTriangular relaxationBlockMap := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [relaxationBlockMap, relaxationMatrix_apply]

private lemma charpoly_toSquareBlock_of_unique
    (M : Matrix (Fin 11) (Fin 11) ℝ) (k : Fin 10) (i₀ : Fin 11)
    (hi₀ : relaxationBlockMap i₀ = k)
    (huniq : ∀ j : Fin 11, relaxationBlockMap j = k → j = i₀) :
    (M.toSquareBlock relaxationBlockMap k).charpoly =
      Polynomial.X - Polynomial.C (M i₀ i₀) := by
  let _ : Unique {j : Fin 11 // relaxationBlockMap j = k} :=
    ⟨⟨⟨i₀, hi₀⟩⟩, fun j ↦ Subtype.ext (huniq j.1 j.2)⟩
  rw [Matrix.charpoly, Matrix.det_unique]
  change (M.toSquareBlock relaxationBlockMap k).charmatrix ⟨i₀, hi₀⟩ ⟨i₀, hi₀⟩ = _
  rw [Matrix.charmatrix_apply_eq, Matrix.toSquareBlock_def]
  rfl

private lemma charpoly_toSquareBlock_one (α a ρP uP ρA : ℝ) :
    ((relaxationMatrix α a ρP uP ρA).toSquareBlock relaxationBlockMap 1).charpoly =
      (Polynomial.X - Polynomial.C (a / (α * ρP))) *
        (Polynomial.X + Polynomial.C (a / (α * ρP))) := by
  let B := (relaxationMatrix α a ρP uP ρA).toSquareBlock relaxationBlockMap 1
  let e : Fin 2 ≃ {j : Fin 11 // relaxationBlockMap j = 1} :=
    { toFun := fun
        | ⟨0, _⟩ => ⟨0, rfl⟩
        | ⟨1, _⟩ => ⟨1, rfl⟩
      invFun := fun j ↦
        if j.1 = 0 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun j ↦ by
        rcases j with ⟨j, hj⟩
        fin_cases j <;> simp [relaxationBlockMap] at hj <;> rfl }
  have hreindex : B.charpoly = (Matrix.reindex e.symm e.symm B).charpoly :=
    (Matrix.charpoly_reindex e.symm B).symm
  rw [hreindex, Matrix.charpoly, Matrix.det_fin_two]
  have h00 : (Matrix.reindex e.symm e.symm B).charmatrix 0 0 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq]
    have hM00 : Matrix.reindex e.symm e.symm B 0 0 = 0 := by
      simp [B, e, Matrix.toSquareBlock_def, relaxationMatrix_apply]
    simp [hM00]
  have h11 : (Matrix.reindex e.symm e.symm B).charmatrix 1 1 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq]
    have hM11 : Matrix.reindex e.symm e.symm B 1 1 = 0 := by
      simp [B, e, Matrix.toSquareBlock_def, relaxationMatrix_apply]
    simp [hM11]
  have h01 : (Matrix.reindex e.symm e.symm B).charmatrix 0 1 =
      -Polynomial.C (1 / (α * ρP)) := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
    have hM01 : Matrix.reindex e.symm e.symm B 0 1 = 1 / (α * ρP) := by
      simp [B, e, Matrix.toSquareBlock_def, relaxationMatrix_apply]
    rw [hM01]
  have h10 : (Matrix.reindex e.symm e.symm B).charmatrix 1 0 =
      -Polynomial.C (a ^ 2 / (α * ρP)) := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]
    have hM10 : Matrix.reindex e.symm e.symm B 1 0 = a ^ 2 / (α * ρP) := by
      simp [B, e, Matrix.toSquareBlock_def, relaxationMatrix_apply]
    rw [hM10]
  rw [h00, h11, h01, h10]
  have hprod :
      (1 / (α * ρP)) * (a ^ 2 / (α * ρP)) = (a / (α * ρP)) * (a / (α * ρP)) := by
    simp only [div_eq_mul_inv]
    ring
  calc
    Polynomial.X * Polynomial.X -
        -Polynomial.C (1 / (α * ρP)) * -Polynomial.C (a ^ 2 / (α * ρP))
        = Polynomial.X * Polynomial.X -
            Polynomial.C ((1 / (α * ρP)) * (a ^ 2 / (α * ρP))) := by
          simp [map_mul]
    _ = Polynomial.X * Polynomial.X -
          Polynomial.C ((a / (α * ρP)) * (a / (α * ρP))) := by
          rw [hprod]
    _ = (Polynomial.X - Polynomial.C (a / (α * ρP))) *
          (Polynomial.X + Polynomial.C (a / (α * ρP))) := by
          rw [map_mul]
          ring

private lemma prod_univ_ten (f : Fin 10 → ℝ[X]) :
    ∏ k : Fin 10, f k =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
    decide
  rw [huniv]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  ring

/-- Exact characteristic polynomial of the $11 \times 11$ relaxation matrix `relaxationMatrix`,
holding unconditionally over `ℝ`. -/
theorem relaxationMatrix_charpoly (α a ρP uP ρA : ℝ) :
    (relaxationMatrix α a ρP uP ρA).charpoly =
      Polynomial.X ^ 5 *
        (Polynomial.X - Polynomial.C (uP / (1 - α))) ^ 4 *
        (Polynomial.X - Polynomial.C (a / (α * ρP))) *
        (Polynomial.X + Polynomial.C (a / (α * ρP))) := by
  let M := relaxationMatrix α a ρP uP ρA
  have hbt : M.BlockTriangular relaxationBlockMap :=
    relaxationMatrix_blockTriangular α a ρP uP ρA
  rw [hbt.charpoly]
  have himg : Finset.image relaxationBlockMap Finset.univ = Finset.univ := by decide
  rw [himg, prod_univ_ten]
  have hb0 : (M.toSquareBlock relaxationBlockMap 0).charpoly =
      Polynomial.X - Polynomial.C (uP / (1 - α)) := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 0 10 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb1 : (M.toSquareBlock relaxationBlockMap 1).charpoly =
      (Polynomial.X - Polynomial.C (a / (α * ρP))) *
        (Polynomial.X + Polynomial.C (a / (α * ρP))) :=
    charpoly_toSquareBlock_one α a ρP uP ρA
  have hb2 : (M.toSquareBlock relaxationBlockMap 2).charpoly = Polynomial.X := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 2 2 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb3 : (M.toSquareBlock relaxationBlockMap 3).charpoly = Polynomial.X := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 3 3 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb4 : (M.toSquareBlock relaxationBlockMap 4).charpoly = Polynomial.X := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 4 4 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb5 : (M.toSquareBlock relaxationBlockMap 5).charpoly = Polynomial.X := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 5 5 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb6 : (M.toSquareBlock relaxationBlockMap 6).charpoly = Polynomial.X := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 6 6 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb7 : (M.toSquareBlock relaxationBlockMap 7).charpoly =
      Polynomial.X - Polynomial.C (uP / (1 - α)) := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 7 7 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb8 : (M.toSquareBlock relaxationBlockMap 8).charpoly =
      Polynomial.X - Polynomial.C (uP / (1 - α)) := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 8 8 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  have hb9 : (M.toSquareBlock relaxationBlockMap 9).charpoly =
      Polynomial.X - Polynomial.C (uP / (1 - α)) := by
    simpa [M, relaxationMatrix_apply] using charpoly_toSquareBlock_of_unique M 9 9 rfl
      (fun j hj ↦ by fin_cases j <;> simp_all [relaxationBlockMap])
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  ring

/-- Linear independence of the 11 eigenvectors `relaxationEigenvectors` whenever `a ≠ 0`. -/
theorem relaxationEigenvectors_linearIndependent
    {α a ρP uP ρA : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ (relaxationEigenvectors α a ρP uP ρA) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have coord (j : Fin 11) :
      (∑ k : Fin 11, c k • relaxationEigenvectors α a ρP uP ρA k) j = 0 :=
    congrFun hc j
  have h2 : c 0 = 0 := by
    have h := coord 2
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h3 : c 1 = 0 := by
    have h := coord 3
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h4 : c 2 = 0 := by
    have h := coord 4
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h5 : c 3 = 0 := by
    have h := coord 5
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h6 : c 4 = 0 := by
    have h := coord 6
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h7 : c 5 = 0 := by
    have h := coord 7
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h8 : c 6 = 0 := by
    have h := coord 8
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h9 : c 7 = 0 := by
    have h := coord 9
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h0 : c 9 + c 10 = 0 := by
    have h := coord 0
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply] using h
  have h1 : a * (c 9 - c 10) = 0 := by
    have h := coord 1
    simp [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply, h3] at h
    linarith
  have h910_diff : c 9 - c 10 = 0 := (mul_eq_zero.mp h1).resolve_left ha
  have hc9 : c 9 = 0 := by linarith
  have hc10 : c 10 = 0 := by linarith
  have h10 : c 8 = 0 := by
    have h := coord 10
    simpa [sum_univ_eleven, relaxationEigenvectors_apply, eigvecZero1_apply, eigvecZero2_apply,
      eigvecZero3_apply, eigvecZero4_apply, eigvecZero5_apply, eigvecAdv1_apply, eigvecAdv2_apply,
      eigvecAdv3_apply, eigvecAdv4_apply, eigvecAcoustPos_apply, eigvecAcoustNeg_apply, hc9,
      hc10] using h
  fin_cases i <;> assumption

/-- The 11 eigenvectors `relaxationEigenvectors` span `Fin 11 → ℝ` whenever `a ≠ 0`. -/
theorem relaxationEigenvectors_span {α a ρP uP ρA : ℝ} (ha : a ≠ 0) :
    Submodule.span ℝ (Set.range (relaxationEigenvectors α a ρP uP ρA)) = ⊤ := by
  have hli :=
    relaxationEigenvectors_linearIndependent (α := α) (ρP := ρP) (uP := uP) (ρA := ρA) ha
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]

/-- Hyperbolicity of the off-equilibrium relaxation matrix: under non-degeneracy
(`α ≠ 0`, `1 - α ≠ 0`, `ρP ≠ 0`, `a ≠ 0`) and non-resonance
(`α * ρP * uP ≠ ± (1 - α) * a`), `relaxationMatrix` admits a spanning basis of 11 linearly
independent real eigenvectors with eigenvalues `relaxationEigenvalues`. -/
theorem relaxationMatrix_hyperbolic
    {α a ρP uP ρA : ℝ} (hα : α ≠ 0) (hα1 : 1 - α ≠ 0) (hρP : ρP ≠ 0) (ha : a ≠ 0)
    (hresPos : α * ρP * uP ≠ (1 - α) * a) (hresNeg : α * ρP * uP ≠ -(1 - α) * a) :
    (∀ k : Fin 11,
      relaxationMatrix α a ρP uP ρA *ᵥ relaxationEigenvectors α a ρP uP ρA k =
        relaxationEigenvalues α a ρP uP k • relaxationEigenvectors α a ρP uP ρA k) ∧
      LinearIndependent ℝ (relaxationEigenvectors α a ρP uP ρA) ∧
      Submodule.span ℝ (Set.range (relaxationEigenvectors α a ρP uP ρA)) = ⊤ := by
  refine ⟨fun k ↦ ?_, relaxationEigenvectors_linearIndependent ha,
    relaxationEigenvectors_span ha⟩
  fin_cases k
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecZero1 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecZero2 hρP
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecZero3 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecZero4 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecZero5 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecAdv1 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecAdv2 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecAdv3 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecAdv4 α a ρP uP ρA
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecAcoustPos hα hα1 hρP hresPos
  · simpa [relaxationEigenvectors_apply, relaxationEigenvalues_apply] using
      relaxationMatrix_mulVec_eigvecAcoustNeg hα hα1 hρP hresNeg

/-! ### 4. Linear degeneracy of all 11 characteristic fields -/

private lemma hasFDerivAt_eigenvalAdv (α : ℝ) (W : Fin 11 → ℝ) :
    HasFDerivAt (fun V : Fin 11 → ℝ ↦ V 0 / (1 - α))
      ((1 - α)⁻¹ •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 0)) W := by
  have hproj : HasFDerivAt (fun V : Fin 11 → ℝ ↦ V 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 0) W :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 0).hasFDerivAt
  simpa [div_eq_mul_inv, mul_comm] using hproj.const_mul (1 - α)⁻¹

private lemma hasFDerivAt_eigenvalAcoustPos
    {α a : ℝ} {W : Fin 11 → ℝ} (hα : α ≠ 0) (hρP : W 2 ≠ 0) :
    HasFDerivAt (fun V : Fin 11 → ℝ ↦ a / (α * V 2))
      ((a * -((α * W 2) ^ 2)⁻¹ * α) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2)) W := by
  have hproj : HasFDerivAt (fun V : Fin 11 → ℝ ↦ V 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2) W :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2).hasFDerivAt
  have hmul : HasFDerivAt (fun V : Fin 11 → ℝ ↦ α * V 2)
      (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2) W :=
    hproj.const_mul α
  have hinv : HasFDerivAt (fun V : Fin 11 → ℝ ↦ (α * V 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((α * W 2) ^ 2)⁻¹)).comp
        (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2)) W :=
    (hasFDerivAt_inv (mul_ne_zero hα hρP)).comp W hmul
  have ha : HasFDerivAt (fun V : Fin 11 → ℝ ↦ a / (α * V 2))
      (a • ((ContinuousLinearMap.toSpanSingleton ℝ (-((α * W 2) ^ 2)⁻¹)).comp
        (α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2))) W := by
    simpa [div_eq_mul_inv] using hinv.const_mul a
  convert ha using 1
  ext v
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- Linear degeneracy of the first stationary characteristic field along `eigvecZero1`. -/
theorem relaxation_linearlyDegenerate_zero1 (W : Fin 11 → ℝ) :
    fderiv ℝ (fun _ : Fin 11 → ℝ ↦ (0 : ℝ)) W eigvecZero1 = 0 := by
  rw [(hasFDerivAt_const (0 : ℝ) W).fderiv]
  rfl

/-- Linear degeneracy of the second stationary characteristic field along `eigvecZero2`. -/
theorem relaxation_linearlyDegenerate_zero2 (W : Fin 11 → ℝ) :
    fderiv ℝ (fun _ : Fin 11 → ℝ ↦ (0 : ℝ)) W (eigvecZero2 (W 2)) = 0 := by
  rw [(hasFDerivAt_const (0 : ℝ) W).fderiv]
  rfl

/-- Linear degeneracy of the third stationary characteristic field along `eigvecZero3`. -/
theorem relaxation_linearlyDegenerate_zero3 (W : Fin 11 → ℝ) :
    fderiv ℝ (fun _ : Fin 11 → ℝ ↦ (0 : ℝ)) W eigvecZero3 = 0 := by
  rw [(hasFDerivAt_const (0 : ℝ) W).fderiv]
  rfl

/-- Linear degeneracy of the fourth stationary characteristic field along `eigvecZero4`. -/
theorem relaxation_linearlyDegenerate_zero4 (W : Fin 11 → ℝ) :
    fderiv ℝ (fun _ : Fin 11 → ℝ ↦ (0 : ℝ)) W eigvecZero4 = 0 := by
  rw [(hasFDerivAt_const (0 : ℝ) W).fderiv]
  rfl

/-- Linear degeneracy of the fifth stationary characteristic field along `eigvecZero5`. -/
theorem relaxation_linearlyDegenerate_zero5 (W : Fin 11 → ℝ) :
    fderiv ℝ (fun _ : Fin 11 → ℝ ↦ (0 : ℝ)) W eigvecZero5 = 0 := by
  rw [(hasFDerivAt_const (0 : ℝ) W).fderiv]
  rfl

/-- Linear degeneracy of the first advection characteristic field along `eigvecAdv1`. -/
theorem relaxation_linearlyDegenerate_adv1 (α : ℝ) (W : Fin 11 → ℝ) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ V 0 / (1 - α)) W eigvecAdv1 = 0 := by
  rw [(hasFDerivAt_eigenvalAdv α W).fderiv]
  simp [eigvecAdv1_apply]

/-- Linear degeneracy of the second advection characteristic field along `eigvecAdv2`. -/
theorem relaxation_linearlyDegenerate_adv2 (α : ℝ) (W : Fin 11 → ℝ) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ V 0 / (1 - α)) W eigvecAdv2 = 0 := by
  rw [(hasFDerivAt_eigenvalAdv α W).fderiv]
  simp [eigvecAdv2_apply]

/-- Linear degeneracy of the third advection characteristic field along `eigvecAdv3`. -/
theorem relaxation_linearlyDegenerate_adv3 (α : ℝ) (W : Fin 11 → ℝ) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ V 0 / (1 - α)) W eigvecAdv3 = 0 := by
  rw [(hasFDerivAt_eigenvalAdv α W).fderiv]
  simp [eigvecAdv3_apply]

/-- Linear degeneracy of the fourth advection characteristic field along `eigvecAdv4`. -/
theorem relaxation_linearlyDegenerate_adv4 (α : ℝ) (W : Fin 11 → ℝ) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ V 0 / (1 - α)) W eigvecAdv4 = 0 := by
  rw [(hasFDerivAt_eigenvalAdv α W).fderiv]
  simp [eigvecAdv4_apply]

/-- Linear degeneracy of the right-going acoustic field `W ↦ a / (α * W 2)` along
`eigvecAcoustPos`. -/
theorem relaxation_linearlyDegenerate_acoustPos
    {α a : ℝ} {W : Fin 11 → ℝ} (hα : α ≠ 0) (hρP : W 2 ≠ 0) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ a / (α * V 2)) W
      (eigvecAcoustPos α a (W 2) (W 0) (W 10)) = 0 := by
  rw [(hasFDerivAt_eigenvalAcoustPos hα hρP).fderiv]
  simp [eigvecAcoustPos_apply]

/-- Linear degeneracy of the left-going acoustic field `W ↦ -(a / (α * W 2))` along
`eigvecAcoustNeg`. -/
theorem relaxation_linearlyDegenerate_acoustNeg
    {α a : ℝ} {W : Fin 11 → ℝ} (hα : α ≠ 0) (hρP : W 2 ≠ 0) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ -(a / (α * V 2))) W
      (eigvecAcoustNeg α a (W 2) (W 0) (W 10)) = 0 := by
  have hneg : HasFDerivAt (fun V : Fin 11 → ℝ ↦ -(a / (α * V 2)))
      (-((a * -((α * W 2) ^ 2)⁻¹ * α) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2))) W :=
    (hasFDerivAt_eigenvalAcoustPos hα hρP).neg
  rw [hneg.fderiv]
  simp [eigvecAcoustNeg_apply]

/-- Unified linear degeneracy of all 11 characteristic fields at any state `W` with `W 2 ≠ 0`. -/
theorem relaxation_linearlyDegenerate
    {α a : ℝ} {W : Fin 11 → ℝ} (hα : α ≠ 0) (hρP : W 2 ≠ 0) (k : Fin 11) :
    fderiv ℝ (fun V : Fin 11 → ℝ ↦ relaxationEigenvalues α a (V 2) (V 0) k) W
      (relaxationEigenvectors α a (W 2) (W 0) (W 10) k) = 0 := by
  fin_cases k
  · exact relaxation_linearlyDegenerate_zero1 W
  · exact relaxation_linearlyDegenerate_zero2 W
  · exact relaxation_linearlyDegenerate_zero3 W
  · exact relaxation_linearlyDegenerate_zero4 W
  · exact relaxation_linearlyDegenerate_zero5 W
  · exact relaxation_linearlyDegenerate_adv1 α W
  · exact relaxation_linearlyDegenerate_adv2 α W
  · exact relaxation_linearlyDegenerate_adv3 α W
  · exact relaxation_linearlyDegenerate_adv4 α W
  · exact relaxation_linearlyDegenerate_acoustPos hα hρP
  · exact relaxation_linearlyDegenerate_acoustNeg hα hρP

/-- Non-vacuity witness on a genuine subsonic admissible relaxation state:
$\alpha = 1/2$, $a = 2$, $\rho^P = 1$, $u^P = 1/2$, $\rho^A = 1$. -/
theorem relaxation_nonvacuity_witness :
    ∃ (α a : ℝ) (W : Fin 11 → ℝ),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ α ≠ 0 ∧ 1 - α ≠ 0 ∧ W 2 ≠ 0 ∧ a ≠ 0 ∧
      α * W 2 * W 0 ≠ (1 - α) * a ∧ α * W 2 * W 0 ≠ -(1 - α) * a ∧
      LinearIndependent ℝ (relaxationEigenvectors α a (W 2) (W 0) (W 10)) ∧
      (∀ k : Fin 11,
        fderiv ℝ (fun V : Fin 11 → ℝ ↦ relaxationEigenvalues α a (V 2) (V 0) k) W
          (relaxationEigenvectors α a (W 2) (W 0) (W 10) k) = 0) := by
  refine ⟨1 / 2, 2, fun i : Fin 11 ↦
    match i.1 with
    | 0 => 1 / 2
    | 2 => 1
    | 10 => 1
    | _ => 1, ?_⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hα0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hα1 : (1 - 1 / 2 : ℝ) ≠ 0 := by norm_num
  have hρP : (1 : ℝ) ≠ 0 := one_ne_zero
  have ha : (2 : ℝ) ≠ 0 := by norm_num
  have hresPos : (1 / 2 : ℝ) * 1 * (1 / 2) ≠ (1 - 1 / 2) * 2 := by norm_num
  have hresNeg : (1 / 2 : ℝ) * 1 * (1 / 2) ≠ -(1 - 1 / 2) * 2 := by norm_num
  refine ⟨hα, hα0, hα1, hρP, ha, hresPos, hresNeg,
    relaxationEigenvectors_linearIndependent ha,
    fun k ↦ relaxation_linearlyDegenerate hα0 hρP k⟩

/-- Counterexample at sonic resonance $\alpha \rho^P u^P = (1 - \alpha) a$ on an admissible
supersonic ideal-gas state ($\gamma = 5/3$, $\alpha = 1/2$, $\rho^P = \rho^A = 1$, $e^P = 3/5$,
$p^P = 2/5$, $(c^P)^2 = 2/3 < 1 = a^2$, $u^P = 1$): every eigenvector of `relaxationMatrix` lies
in the hyperplane $w_0 + w_1 + w_3 = 0$, so `relaxationMatrix` admits no 11 linearly independent or
spanning real eigenvectors. -/
theorem not_relaxationMatrix_diagonalizable_at_sonic_resonance :
    let α : ℝ := 1 / 2
    let a : ℝ := 1
    let ρP : ℝ := 1
    let uP : ℝ := 1
    let ρA : ℝ := 1
    let M := relaxationMatrix α a ρP uP ρA
    α ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ρP ∧ 0 < ρA ∧ 0 < a ∧
      ((5 / 3 : ℝ) * ((5 / 3 - 1) * ρP * (3 / 5)) < a ^ 2) ∧
      α * ρP * uP = (1 - α) * a ∧
      ∀ (v : Fin 11 → (Fin 11 → ℝ)) (μ : Fin 11 → ℝ),
        (∀ k, M *ᵥ v k = μ k • v k) →
        ¬ LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) ≠ ⊤ := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun v μ heig ↦ ?_⟩
  have hker : ∀ k : Fin 11, v k 0 + v k 1 + v k 3 = 0 := fun k ↦ by
    have hk := heig k
    have hrow0 : 2 * v k 1 + 2 * v k 3 = μ k * v k 0 := by
      have h := congrFun hk 0
      simpa [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply] using h
    have hrow1 : 2 * v k 0 = μ k * v k 1 := by
      have h := congrFun hk 1
      simpa [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply] using h
    have hrow3 : (0 : ℝ) = μ k * v k 3 := by
      have h := congrFun hk 3
      simpa [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply] using h
    have hrow10 : 2 * v k 0 + 2 * v k 10 = μ k * v k 10 := by
      have h := congrFun hk 10
      simp only [Matrix.mulVec, dotProduct, sum_univ_eleven, relaxationMatrix_apply,
        Pi.smul_apply, smul_eq_mul] at h
      norm_num at h
      linarith
    by_cases hμ0 : μ k = 0
    · rw [hμ0, zero_mul] at hrow0 hrow1
      linarith
    · by_cases hμ2 : μ k = 2
      · rw [hμ2] at hrow0 hrow1 hrow3 hrow10
        linarith
      · by_cases hμn2 : μ k = -2
        · rw [hμn2] at hrow1 hrow3
          linarith
        · have hv3 : v k 3 = 0 :=
            (mul_eq_zero.mp hrow3.symm).resolve_left hμ0
          have hsq : (μ k - 2) * (μ k + 2) * v k 0 = 0 := by
            have h1 : μ k * (μ k * v k 0) = μ k * (2 * v k 1 + 2 * v k 3) := by rw [hrow0]
            rw [hv3, mul_zero, add_zero] at h1
            linarith [show μ k * (2 * v k 1) = 2 * (μ k * v k 1) by ring, hrow1]
          have hv0 : v k 0 = 0 :=
            (mul_eq_zero.mp hsq).resolve_left
              (mul_ne_zero (sub_ne_zero.mpr hμ2) (fun h ↦ hμn2 (by linarith)))
          rw [hv0, mul_zero] at hrow1
          have hv1 : v k 1 = 0 := (mul_eq_zero.mp hrow1.symm).resolve_left hμ0
          linarith
  have hspan_ne : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro htop
    let e0 : Fin 11 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have he0_mem : e0 ∈ Submodule.span ℝ (Set.range v) := htop.symm ▸ Submodule.mem_top
    have hinv : ∀ w ∈ Submodule.span ℝ (Set.range v), w 0 + w 1 + w 3 = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        exact hker k
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply]; linarith
      | smul r x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show r * x 0 + r * x 1 + r * x 3 = r * (x 0 + x 1 + x 3) by ring, hx, mul_zero]
    have he0_zero := hinv e0 he0_mem
    simp [e0] at he0_zero
  refine ⟨fun hli ↦ hspan_ne ?_, hspan_ne⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]

end Papers.arxiv_2203_14596
