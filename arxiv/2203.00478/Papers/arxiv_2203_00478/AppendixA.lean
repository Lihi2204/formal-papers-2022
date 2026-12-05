module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Long-term properties of finite-correlation time isotropic stochastic systems",
   arXiv:2203.00478, https://arxiv.org/abs/2203.00478, DOI:
   https://doi.org/10.1103/PhysRevE.105.054130. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00478.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Appendix A: Discrete Iwasawa Expansions and Functional Jacobian Determinant

This module formalizes Appendix A of Il'yn, Kopyev, Sirota, and Zybin (`arXiv:2203.00478`),
proven under standard Lean axioms:

* **Stratonovich / Cayley discretization (`\ref{Ap-1}`, `\ref{App-theta}`, `\ref{App-R-theta}`,
  `\ref{App-A-Iw}`, `\ref{App-A-X}`)**:
  Defines the Cayley step `cayleyStep θ dt = (1 - (dt / 2) • θ)⁻¹ * (1 + (dt / 2) • θ)`, proves
  that it preserves the orthogonal group `O(d)` for skew-symmetric `θ`, establishes the
  Stratonovich midpoint identities `R₁ - R₀ = dt • (((1 / 2 : ℝ) • (R₀ + R₁)) * θ)` and
  `(1 / 2 : ℝ) • (R₀⁻¹ * R₁ - R₁⁻¹ * R₀)`, and derives the second-order `O(dt²)` discrete
  Iwasawa expansion for `A_dt`.
* **Causal block-triangular determinant, Kronecker conjugation, and Jacobian trace
  (`\ref{App-J-prod}`, `\ref{App-det-withoutR}`)**:
  Proves that a causal block lower-triangular matrix over `Fin N × ι` has determinant equal to
  the product of its diagonal block determinants, proves that matrix conjugation
  `conjLinearMap R : Y ↦ R * Y * Rᵀ` (`R ∈ O(d)`) preserves the Frobenius inner product and has
  unit determinant modulus, and proves the exact trace identity
  `LinearMap.trace ℝ _ (commutatorDriftMap X) = Matrix.trace (jacobianShiftMatrix d * X)`.
* **Itô second-order discretization equivalence (`\ref{App-Ito}`, `\ref{App-Ito-Iw}`)**:
  Establishes that the second-order Itô discrete updates for `R`, `D`, and `D * Z` produce the
  identical `O(dt²)` expansion for `A_t` as the Stratonovich discretization.

## Main declarations

* `cayleyStep`, `cayleyStep_mem_orthogonalGroup`, `stratonovich_rotation_step_eq`,
  `stratonovich_theta_midpoint`, `stratonovich_iwasawa_product_expansion`,
  `stratonovich_discrete_iwasawa_expansion`:
  Cayley step, orthogonality preservation, midpoint identities, and Stratonovich `O(dt²)`
  Iwasawa expansion.
* `det_blockLowerTriangular_fin`:
  Factorization of the determinant of a causal block lower-triangular matrix.
* `conjLinearMap`, `conjLinearMap_isometry`, `kroneckerConjMatrix`,
  `kroneckerConjMatrix_mem_orthogonalGroup`, `abs_det_conjLinearMap_eq_one`,
  `abs_det_toMatrix_conjLinearMap_eq_one`:
  Frobenius isometry and unit determinant modulus of orthogonal matrix conjugation.
* `commutatorDriftMap`, `trace_commutatorDriftMap_eq`:
  Exact Jacobian trace formula `\mathrm{tr}(dM/dX) = \mathrm{tr}(\boldsymbol{\eta}_0 \mathbf{X})`.
* `ito_step_residual_isBigO`, `ito_discrete_iwasawa_expansion`:
  Second-order Itô discrete Iwasawa expansion matching `\ref{App-A-X}`.

## Source correspondence

* `main.tex` (Appendix A, lines 749–982):
  `\ref{Ap-1}`, `\ref{App-A-Iw}`, `\ref{App-theta}`, `\ref{App-R-theta}`, `\ref{App-A-X}`,
  `\ref{App-J-prod}`, `\ref{App-det-withoutR}`, `\ref{App-Ito}`, `\ref{App-Ito-Iw}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2203_00478

/-! ### 1. Stratonovich / Cayley Discretization -/

section StratonovichCayley

/-- Cayley transform step `(1 - (dt / 2) • θ)⁻¹ * (1 + (dt / 2) • θ)` used for the Stratonovich
orthogonal update (`\ref{App-R-theta}`). -/
def cayleyStep {d : ℕ} (θ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - (dt / 2) • θ)⁻¹ * (1 + (dt / 2) • θ)

/-- Unfolding lemma for `cayleyStep`. -/
theorem cayleyStep_def {d : ℕ} (θ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    cayleyStep θ dt = (1 - (dt / 2) • θ)⁻¹ * (1 + (dt / 2) • θ) :=
  rfl

@[simp]
theorem cayleyStep_zero {d : ℕ} (θ : Matrix (Fin d) (Fin d) ℝ) :
    cayleyStep θ 0 = 1 := by
  simp [cayleyStep_def]

private theorem mul_nonsing_inv_of_isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

private theorem nonsing_inv_mul_of_isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

private theorem cayley_factors_comm {d : ℕ} (θ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (1 - c • θ) * (1 + c • θ) = (1 + c • θ) * (1 - c • θ) := by
  simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm]
  module

/-- For skew-symmetric `θ`, the Cayley step preserves `Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem cayleyStep_mem_orthogonalGroup {d : ℕ} {θ : Matrix (Fin d) (Fin d) ℝ}
    (hθ : θᵀ = -θ) {dt : ℝ} (hunit : IsUnit (1 - (dt / 2) • θ)) :
    cayleyStep θ dt ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, cayleyStep_def]
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - (dt / 2) • θ
  set B : Matrix (Fin d) (Fin d) ℝ := 1 + (dt / 2) • θ
  have hAT : Aᵀ = B := by
    simp [A, B, Matrix.transpose_smul, hθ, sub_eq_add_neg]
  have hBT : Bᵀ = A := by
    simp [A, B, Matrix.transpose_smul, hθ, sub_eq_add_neg]
  have hBunit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hAT, Matrix.det_transpose]
    exact A.isUnit_iff_isUnit_det.mp hunit
  calc
    (A⁻¹ * B) * (A⁻¹ * B)ᵀ = (A⁻¹ * B) * (Bᵀ * (A⁻¹)ᵀ) := by rw [Matrix.transpose_mul]
    _ = (A⁻¹ * B) * (A * (Aᵀ)⁻¹) := by rw [hBT, Matrix.transpose_nonsing_inv]
    _ = A⁻¹ * (B * A) * B⁻¹ := by rw [hAT]; simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (A * B) * B⁻¹ := by rw [cayley_factors_comm]
    _ = (A⁻¹ * A) * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul_of_isUnit hunit, mul_nonsing_inv_of_isUnit hBunit, mul_one]

/-- Stratonovich midpoint rotation step identity `R₁ - R₀ = dt • (((1 / 2 : ℝ) • (R₀ + R₁)) * θ)`
(`\ref{App-R-theta}`). -/
theorem stratonovich_rotation_step_eq {d : ℕ} (R₀ θ : Matrix (Fin d) (Fin d) ℝ) {dt : ℝ}
    (hunit : IsUnit (1 - (dt / 2) • θ)) {R₁ : Matrix (Fin d) (Fin d) ℝ}
    (hR₁ : R₁ = R₀ * cayleyStep θ dt) :
    R₁ - R₀ = dt • (((1 / 2 : ℝ) • (R₀ + R₁)) * θ) := by
  subst hR₁
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - (dt / 2) • θ
  set B : Matrix (Fin d) (Fin d) ℝ := 1 + (dt / 2) • θ
  have hAA : A⁻¹ * A = 1 := nonsing_inv_mul_of_isUnit hunit
  have hplus : 1 + cayleyStep θ dt = (2 : ℝ) • A⁻¹ := by
    calc
      1 + A⁻¹ * B = A⁻¹ * A + A⁻¹ * B := by rw [hAA]
      _ = A⁻¹ * (A + B) := by rw [← Matrix.mul_add]
      _ = A⁻¹ * ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          congr 1
          simp only [A, B]
          module
      _ = (2 : ℝ) • A⁻¹ := by rw [mul_smul_comm, mul_one]
  have hminus : cayleyStep θ dt - 1 = dt • (A⁻¹ * θ) := by
    calc
      A⁻¹ * B - 1 = A⁻¹ * B - A⁻¹ * A := by rw [hAA]
      _ = A⁻¹ * (B - A) := by rw [← Matrix.mul_sub]
      _ = A⁻¹ * (dt • θ) := by
          congr 1
          simp only [A, B]
          module
      _ = dt • (A⁻¹ * θ) := mul_smul_comm dt A⁻¹ θ
  have hsum : R₀ + R₀ * cayleyStep θ dt = R₀ * (1 + cayleyStep θ dt) := by
    rw [Matrix.mul_add, Matrix.mul_one]
  have hdiff : R₀ * cayleyStep θ dt - R₀ = R₀ * (cayleyStep θ dt - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
  rw [hsum, hplus, hdiff, hminus]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
  module

/-- Exact Cayley midpoint skew-symmetric increment formula corresponding to `\ref{App-theta}`. -/
theorem stratonovich_theta_midpoint {d : ℕ} {R₀ θ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : IsUnit R₀) {dt : ℝ}
    (hunit₁ : IsUnit (1 - (dt / 2) • θ)) (hunit₂ : IsUnit (1 + (dt / 2) • θ))
    {R₁ : Matrix (Fin d) (Fin d) ℝ} (hR₁ : R₁ = R₀ * cayleyStep θ dt) :
    (1 / 2 : ℝ) • (R₀⁻¹ * R₁ - R₁⁻¹ * R₀) =
      dt • ((1 - (dt ^ 2 / 4) • θ ^ 2)⁻¹ * θ) := by
  subst hR₁
  set A : Matrix (Fin d) (Fin d) ℝ := 1 - (dt / 2) • θ
  set B : Matrix (Fin d) (Fin d) ℝ := 1 + (dt / 2) • θ
  have hUinv : (cayleyStep θ dt)⁻¹ = B⁻¹ * A := by
    rw [cayleyStep_def, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
      (A.isUnit_iff_isUnit_det.mp hunit₁)]
  have hR₀_inv_mul : R₀⁻¹ * R₀ = 1 := nonsing_inv_mul_of_isUnit hR₀
  have hleft : R₀⁻¹ * (R₀ * cayleyStep θ dt) = cayleyStep θ dt := by
    rw [← Matrix.mul_assoc, hR₀_inv_mul, one_mul]
  have hright : (R₀ * cayleyStep θ dt)⁻¹ * R₀ = (cayleyStep θ dt)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, hR₀_inv_mul, mul_one]
  have hAB_eq : (1 : Matrix (Fin d) (Fin d) ℝ) - (dt ^ 2 / 4) • θ ^ 2 = A * B := by
    simp only [A, B, sq, mul_add, sub_mul, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]
    module
  have hAB_inv : (1 - (dt ^ 2 / 4) • θ ^ 2)⁻¹ = B⁻¹ * A⁻¹ := by
    rw [hAB_eq, Matrix.mul_inv_rev]
  have hcomm_Binv_A : B⁻¹ * A = A * B⁻¹ := by
    calc
      B⁻¹ * A = (B⁻¹ * A) * (B * B⁻¹) := by rw [mul_nonsing_inv_of_isUnit hunit₂, mul_one]
      _ = B⁻¹ * (A * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B * A) * B⁻¹ := by rw [cayley_factors_comm]
      _ = (B⁻¹ * B) * (A * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * B⁻¹ := by rw [nonsing_inv_mul_of_isUnit hunit₂, one_mul]
  have hcomm_B_Ainv : B * A⁻¹ = A⁻¹ * B := by
    calc
      B * A⁻¹ = (A⁻¹ * A) * (B * A⁻¹) := by rw [nonsing_inv_mul_of_isUnit hunit₁, one_mul]
      _ = A⁻¹ * (A * B) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B * A) * A⁻¹ := by rw [cayley_factors_comm]
      _ = (A⁻¹ * B) * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * B := by rw [mul_nonsing_inv_of_isUnit hunit₁, mul_one]
  rw [hleft, hright, hUinv, hcomm_Binv_A, cayleyStep_def, hAB_inv]
  have hdiff : A⁻¹ * B - A * B⁻¹ = B⁻¹ * (B * B - A * A) * A⁻¹ := by
    have hc1 : (B⁻¹ * A⁻¹) * (B * B) = B⁻¹ * (B * B) * A⁻¹ := by
      calc
        (B⁻¹ * A⁻¹) * (B * B) = B⁻¹ * (A⁻¹ * B) * B := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * (B * A⁻¹) * B := by rw [hcomm_B_Ainv]
        _ = B⁻¹ * B * (A⁻¹ * B) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * B * (B * A⁻¹) := by rw [hcomm_B_Ainv]
        _ = B⁻¹ * (B * B) * A⁻¹ := by simp only [Matrix.mul_assoc]
    have hc2 : (A * A) * (B⁻¹ * A⁻¹) = B⁻¹ * (A * A) * A⁻¹ := by
      calc
        (A * A) * (B⁻¹ * A⁻¹) = A * (A * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A * (B⁻¹ * A) * A⁻¹ := by rw [← hcomm_Binv_A]
        _ = (A * B⁻¹) * A * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (B⁻¹ * A) * A * A⁻¹ := by rw [← hcomm_Binv_A]
        _ = B⁻¹ * (A * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    calc
      A⁻¹ * B - A * B⁻¹ = (B⁻¹ * B) * (A⁻¹ * B) - (A * B⁻¹) * (A * A⁻¹) := by
          rw [nonsing_inv_mul_of_isUnit hunit₂, one_mul,
            mul_nonsing_inv_of_isUnit hunit₁, mul_one]
      _ = B⁻¹ * (B * A⁻¹) * B - A * (B⁻¹ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (A⁻¹ * B) * B - A * (A * B⁻¹) * A⁻¹ := by rw [hcomm_B_Ainv, hcomm_Binv_A]
      _ = (B⁻¹ * A⁻¹) * (B * B) - (A * A) * (B⁻¹ * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B * B) * A⁻¹ - B⁻¹ * (A * A) * A⁻¹ := by rw [hc1, hc2]
      _ = B⁻¹ * (B * B - A * A) * A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hBBA : B * B - A * A = (2 * dt) • θ := by
    simp only [A, B, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]
    module
  have hAinv_θ : A⁻¹ * θ = θ * A⁻¹ := by
    have hθA : θ * A = A * θ := by
      simp only [A, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    calc
      A⁻¹ * θ = (A⁻¹ * θ) * (A * A⁻¹) := by rw [mul_nonsing_inv_of_isUnit hunit₁, mul_one]
      _ = A⁻¹ * (θ * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * θ) * A⁻¹ := by rw [hθA]
      _ = (A⁻¹ * A) * (θ * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = θ * A⁻¹ := by rw [nonsing_inv_mul_of_isUnit hunit₁, one_mul]
  rw [hdiff, hBBA]
  calc
    (1 / 2 : ℝ) • (B⁻¹ * ((2 * dt) • θ) * A⁻¹) =
        ((1 / 2 : ℝ) * (2 * dt)) • (B⁻¹ * (θ * A⁻¹)) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.mul_assoc]
    _ = dt • (B⁻¹ * A⁻¹ * θ) := by
          rw [← hAinv_θ, Matrix.mul_assoc]
          ring_nf

/-- One-step Stratonovich Cayley update for the orthogonal factor `R`. -/
def stratonovichStepR {d : ℕ} (R₀ θ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  R₀ * cayleyStep θ dt

/-- One-step Stratonovich Cayley update for the diagonal factor `D` (`\ref{App-A-Iw}`). -/
def stratonovichStepD {d : ℕ} (D₀ ξ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  cayleyStep ξ dt * D₀

/-- One-step Stratonovich midpoint Cayley update for the upper unitriangular factor `Z`
(`\ref{App-A-Iw}`, line 818). -/
def stratonovichStepZ {d : ℕ} (D₀ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ)
    (Z₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let Dmid := (1 / 2 : ℝ) • (D₀ + stratonovichStepD D₀ ξ dt)
  cayleyStep (Dmid⁻¹ * ζ * Dmid) dt * Z₀

/-- One-step Stratonovich discrete product `Q₁ = R₁ * D₁ * Z₁`. -/
def stratonovichStepQ {d : ℕ} (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  stratonovichStepR R₀ θ dt * stratonovichStepD D₀ ξ dt * stratonovichStepZ D₀ ξ ζ dt Z₀

/-- Discrete Stratonovich drift matrix `A_dt` solving `Q₁ - Q₀ = A_dt * ((Q₀ + Q₁) / 2) * dt`
(`\ref{Ap-1}`). -/
def stratonovichApproxA {d : ℕ} (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let Q₀ := R₀ * D₀ * Z₀
  let Q₁ := stratonovichStepQ R₀ D₀ Z₀ θ ξ ζ dt
  dt⁻¹ • ((Q₁ - Q₀) * ((1 / 2 : ℝ) • (Q₀ + Q₁))⁻¹)

/-! #### Asymptotic Taylor-jet helpers in `dt` around `0` -/

private def quadJet {d : ℕ} (A₀ A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A₀ + dt • A₁ + dt ^ 2 • A₂

private theorem isBigO_dt_pow_succ {n : ℕ} :
    (fun dt : ℝ ↦ dt ^ (n + 1)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ n) := by
  have hpow : (fun dt : ℝ ↦ dt ^ (n + 1)) = (fun dt : ℝ ↦ dt ^ n * dt) := by
    funext dt; ring
  rw [hpow]
  have hid : (fun dt : ℝ ↦ dt) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with dt hdt
    rw [Metric.mem_ball, dist_zero_right] at hdt
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    exact hdt.le
  simpa using (isBigO_refl (fun dt : ℝ ↦ dt ^ n) (𝓝 0)).mul hid

private theorem isBigO_smul_dt_pow {d : ℕ} (n : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (fun dt : ℝ ↦ dt ^ n • M) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ n) :=
  Asymptotics.isBigO_iff.mpr ⟨‖M‖, Filter.Eventually.of_forall fun dt ↦ by
    rw [norm_smul, mul_comm]⟩

private theorem tendsto_matrix_inv_of_tendsto_isUnit {d : ℕ}
    {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hF : Tendsto F (𝓝 (0 : ℝ)) (𝓝 L)) (hL : IsUnit L) :
    Tendsto (fun dt ↦ (F dt)⁻¹) (𝓝 (0 : ℝ)) (𝓝 L⁻¹) := by
  have hdetL : L.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det L).mp hL |>.ne_zero
  have hdet : Tendsto (fun dt ↦ (F dt).det) (𝓝 (0 : ℝ)) (𝓝 L.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hF
  have hadj : Tendsto (fun dt ↦ (F dt).adjugate) (𝓝 (0 : ℝ)) (𝓝 L.adjugate) :=
    (Continuous.matrix_adjugate continuous_id).continuousAt.tendsto.comp hF
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using (hdet.inv₀ hdetL).smul hadj

private theorem isBigO_one_of_tendsto {d : ℕ}
    {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hF : Tendsto F (𝓝 (0 : ℝ)) (𝓝 L)) :
    F =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hball : ∀ᶠ dt in 𝓝 (0 : ℝ), F dt ∈ Metric.ball L 1 :=
    hF (Metric.ball_mem_nhds L zero_lt_one)
  refine Asymptotics.isBigO_iff.mpr ⟨‖L‖ + 1, ?_⟩
  filter_upwards [hball] with dt hdt
  rw [Metric.mem_ball, dist_eq_norm] at hdt
  have htri : ‖F dt‖ ≤ ‖F dt - L‖ + ‖L‖ := by
    simpa using norm_add_le (F dt - L) L
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  linarith

private theorem isUnit_eventually_of_tendsto {d : ℕ}
    {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hF : Tendsto F (𝓝 (0 : ℝ)) (𝓝 L)) (hL : IsUnit L) :
    ∀ᶠ dt in 𝓝 (0 : ℝ), IsUnit (F dt) := by
  have hdetL : L.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det L).mp hL |>.ne_zero
  have hdet : Tendsto (fun dt ↦ (F dt).det) (𝓝 (0 : ℝ)) (𝓝 L.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hF
  filter_upwards [hdet.eventually_ne hdetL] with dt hne
  exact (Matrix.isUnit_iff_isUnit_det (F dt)).mpr (Ne.isUnit hne)

private theorem tendsto_quadJet {d : ℕ} (A₀ A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (quadJet A₀ A₁ A₂) (𝓝 (0 : ℝ)) (𝓝 A₀) := by
  have hcont : Continuous (quadJet A₀ A₁ A₂) :=
    (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_pow 2).smul continuous_const)
  simpa [quadJet] using hcont.continuousAt (x := (0 : ℝ)).tendsto

private theorem isBigO_one_of_quadJet {d : ℕ} {F : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A₀ A₁ A₂ : Matrix (Fin d) (Fin d) ℝ}
    (hF : (fun dt ↦ F dt - quadJet A₀ A₁ A₂ dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3)) :
    F =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hrem : (fun dt ↦ F dt - quadJet A₀ A₁ A₂ dt) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hF.trans (isBigO_dt_pow_succ.trans (isBigO_dt_pow_succ.trans
      (by simpa using isBigO_dt_pow_succ (n := 0))))
  simpa [sub_add_cancel] using hrem.add (isBigO_one_of_tendsto (tendsto_quadJet A₀ A₁ A₂))

private theorem quadJet_mul_eq {d : ℕ} (A₀ A₁ A₂ B₀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ)
    (dt : ℝ) :
    quadJet A₀ A₁ A₂ dt * quadJet B₀ B₁ B₂ dt =
      quadJet (A₀ * B₀) (A₀ * B₁ + A₁ * B₀) (A₀ * B₂ + A₁ * B₁ + A₂ * B₀) dt +
        (dt ^ 3 • (A₁ * B₂ + A₂ * B₁) + dt ^ 4 • (A₂ * B₂)) := by
  simp only [quadJet, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

private theorem quadJet_mul_isBigO {d : ℕ}
    (A₀ A₁ A₂ B₀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    (fun dt : ℝ ↦ quadJet A₀ A₁ A₂ dt * quadJet B₀ B₁ B₂ dt -
      quadJet (A₀ * B₀) (A₀ * B₁ + A₁ * B₀) (A₀ * B₂ + A₁ * B₁ + A₂ * B₀) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  have h3 := isBigO_smul_dt_pow 3 (A₁ * B₂ + A₂ * B₁)
  have h4 := (isBigO_smul_dt_pow 4 (A₂ * B₂)).trans (isBigO_dt_pow_succ (n := 3))
  refine (h3.add h4).congr' ?_ EventuallyEq.rfl
  filter_upwards with dt
  rw [quadJet_mul_eq]
  abel

private theorem isBigO_mul_quadJet {d : ℕ} {F G : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A₀ A₁ A₂ B₀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ}
    (hF : (fun dt ↦ F dt - quadJet A₀ A₁ A₂ dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3))
    (hG : (fun dt ↦ G dt - quadJet B₀ B₁ B₂ dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3)) :
    (fun dt ↦ F dt * G dt -
      quadJet (A₀ * B₀) (A₀ * B₁ + A₁ * B₀) (A₀ * B₂ + A₁ * B₁ + A₂ * B₀) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  have hFb := isBigO_one_of_quadJet hF
  have hLb : quadJet B₀ B₁ B₂ =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto (tendsto_quadJet B₀ B₁ B₂)
  have ht1 := hFb.mul hG
  have ht2 := hF.mul hLb
  simp only [one_mul, mul_one] at ht1 ht2
  have htot := (ht1.add ht2).add (quadJet_mul_isBigO A₀ A₁ A₂ B₀ B₁ B₂)
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards with dt
  noncomm_ring

private theorem isBigO_inv_quadJet {d : ℕ} {F : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A₀ A₁ A₂ : Matrix (Fin d) (Fin d) ℝ} (hA₀ : IsUnit A₀)
    (hF : (fun dt ↦ F dt - quadJet A₀ A₁ A₂ dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3)) :
    (fun dt ↦ (F dt)⁻¹ -
      quadJet A₀⁻¹ (-(A₀⁻¹ * A₁ * A₀⁻¹))
        (A₀⁻¹ * A₁ * A₀⁻¹ * A₁ * A₀⁻¹ - A₀⁻¹ * A₂ * A₀⁻¹) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  set B₁ := -(A₀⁻¹ * A₁ * A₀⁻¹)
  set B₂ := A₀⁻¹ * A₁ * A₀⁻¹ * A₁ * A₀⁻¹ - A₀⁻¹ * A₂ * A₀⁻¹
  set J : ℝ → Matrix (Fin d) (Fin d) ℝ := quadJet A₀⁻¹ B₁ B₂
  have hF_tend : Tendsto F (𝓝 (0 : ℝ)) (𝓝 A₀) := by
    have h0 : Tendsto (fun dt ↦ F dt - quadJet A₀ A₁ A₂ dt) (𝓝 (0 : ℝ)) (𝓝 0) :=
      hF.trans_tendsto (by simpa using (continuous_pow 3).continuousAt (x := (0 : ℝ)).tendsto)
    simpa using h0.add (tendsto_quadJet A₀ A₁ A₂)
  have hF_unit : ∀ᶠ dt in 𝓝 (0 : ℝ), IsUnit (F dt) :=
    isUnit_eventually_of_tendsto hF_tend hA₀
  have hFinv_bound : (fun dt ↦ (F dt)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto (tendsto_matrix_inv_of_tendsto_isUnit hF_tend hA₀)
  have hJ_self : (fun dt ↦ J dt - quadJet A₀⁻¹ B₁ B₂ dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) :=
    (isBigO_zero (fun dt : ℝ ↦ dt ^ 3) (𝓝 0)).congr'
      (Filter.Eventually.of_forall fun dt ↦ by simp [J]) EventuallyEq.rfl
  have hFJ : (fun dt ↦ F dt * J dt - 1) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    have hp := isBigO_mul_quadJet hF hJ_self
    have hA₀r : A₀ * A₀⁻¹ = 1 := mul_nonsing_inv_of_isUnit hA₀
    have hc1 : A₀ * B₁ + A₁ * A₀⁻¹ = 0 := by
      simp only [B₁, Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A₀, hA₀r, one_mul, neg_add_cancel]
    have hc2 : A₀ * B₂ + A₁ * B₁ + A₂ * A₀⁻¹ = 0 := by
      simp only [B₁, B₂, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A₀, ← Matrix.mul_assoc A₀, hA₀r, one_mul, one_mul]
      abel
    simpa only [quadJet, hA₀r, hc1, hc2, smul_zero, add_zero] using hp
  have hres := (hFinv_bound.mul hFJ).neg_left
  simp only [one_mul] at hres
  refine hres.congr' ?_ EventuallyEq.rfl
  filter_upwards [hF_unit] with dt hu
  have hinv_l := nonsing_inv_mul_of_isUnit hu
  calc
    -((F dt)⁻¹ * (F dt * J dt - 1)) = (F dt)⁻¹ - J dt := by
      rw [Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, hinv_l, one_mul, neg_sub]

private theorem cayleyStep_isBigO_quadJet {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (fun dt : ℝ ↦ cayleyStep M dt - quadJet 1 M ((1 / 2 : ℝ) • M ^ 2) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  set A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun dt ↦ 1 - (dt / 2) • M
  have hA_tend : Tendsto A (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous A :=
      continuous_const.sub ((continuous_id.div_const 2).smul continuous_const)
    simpa [A] using hcont.continuousAt (x := (0 : ℝ)).tendsto
  have hA_unit : ∀ᶠ dt in 𝓝 (0 : ℝ), IsUnit (A dt) :=
    isUnit_eventually_of_tendsto hA_tend isUnit_one
  have hAinv_bound : (fun dt ↦ (A dt)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto (tendsto_matrix_inv_of_tendsto_isUnit hA_tend isUnit_one)
  have hprod := hAinv_bound.mul (isBigO_smul_dt_pow 3 ((1 / 4 : ℝ) • M ^ 3))
  simp only [one_mul] at hprod
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hA_unit] with dt hunit
  have hAA := nonsing_inv_mul_of_isUnit hunit
  have hpoly : (1 + (dt / 2) • M) - A dt * quadJet 1 M ((1 / 2 : ℝ) • M ^ 2) dt =
      dt ^ 3 • ((1 / 4 : ℝ) • M ^ 3) := by
    simp only [A, quadJet, sq, pow_three, sub_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]
    module
  calc
    (A dt)⁻¹ * (dt ^ 3 • ((1 / 4 : ℝ) • M ^ 3)) =
        (A dt)⁻¹ * ((1 + (dt / 2) • M) - A dt * quadJet 1 M ((1 / 2 : ℝ) • M ^ 2) dt) := by
          rw [hpoly]
    _ = cayleyStep M dt - quadJet 1 M ((1 / 2 : ℝ) • M ^ 2) dt := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, hAA, one_mul, cayleyStep_def]

private theorem stratonovichStepQ_isBigO {d : ℕ}
    (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (hR₀ : IsUnit R₀) (hD₀ : IsUnit D₀) :
    let X := ξ + ζ + θ
    let Q₀ := R₀ * D₀ * Z₀
    (fun dt : ℝ ↦
      stratonovichStepQ R₀ D₀ Z₀ θ ξ ζ dt -
        quadJet 1 (R₀ * X * R₀⁻¹)
          ((1 / 2 : ℝ) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)) dt * Q₀) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  intro X Q₀
  have hR₀l : R₀⁻¹ * R₀ = 1 := nonsing_inv_mul_of_isUnit hR₀
  have hD₀l : D₀⁻¹ * D₀ = 1 := nonsing_inv_mul_of_isUnit hD₀
  have hD₀r : D₀ * D₀⁻¹ = 1 := mul_nonsing_inv_of_isUnit hD₀
  set Dmid : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun dt ↦ (1 / 2 : ℝ) • (D₀ + stratonovichStepD D₀ ξ dt)
  have hDmid_quad : (fun dt ↦ Dmid dt -
      quadJet D₀ ((1 / 2 : ℝ) • (ξ * D₀)) ((1 / 4 : ℝ) • (ξ ^ 2 * D₀)) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    have hD₀_b : (fun _ : ℝ ↦ D₀) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_one_of_tendsto tendsto_const_nhds
    have h1 := ((cayleyStep_isBigO_quadJet ξ).mul hD₀_b).const_smul_left (1 / 2 : ℝ)
    refine h1.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ by simp)
    filter_upwards with dt
    simp only [Dmid, stratonovichStepD, quadJet, Pi.smul_apply, sq,
      sub_mul, add_mul, one_mul, smul_mul_assoc, Matrix.mul_assoc]
    module
  have hDmid_inv_lin : (fun dt ↦ (Dmid dt)⁻¹ -
      (D₀⁻¹ + dt • (-(1 / 2 : ℝ) • (D₀⁻¹ * ξ)))) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
    have hinv := isBigO_inv_quadJet hD₀ hDmid_quad
    have hrem := hinv.trans (isBigO_dt_pow_succ (n := 2))
    have hsq := isBigO_smul_dt_pow 2
      (D₀⁻¹ * ((1 / 2 : ℝ) • (ξ * D₀)) * D₀⁻¹ * ((1 / 2 : ℝ) • (ξ * D₀)) * D₀⁻¹ -
        D₀⁻¹ * ((1 / 4 : ℝ) • (ξ ^ 2 * D₀)) * D₀⁻¹)
    refine (hrem.add hsq).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet]
    have hc1 : -(D₀⁻¹ * ((1 / 2 : ℝ) • (ξ * D₀)) * D₀⁻¹) = -(1 / 2 : ℝ) • (D₀⁻¹ * ξ) := by
      simp only [mul_smul_comm, smul_mul_assoc, neg_smul, Matrix.mul_assoc]
      rw [hD₀r, mul_one]
    rw [hc1]
    abel
  set MZ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun dt ↦ (Dmid dt)⁻¹ * ζ * Dmid dt
  have hMZ_lin : (fun dt ↦ MZ dt -
      ((D₀⁻¹ * ζ * D₀) + dt • ((1 / 2 : ℝ) • (D₀⁻¹ * (ζ * ξ - ξ * ζ) * D₀)))) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
    have hDmid_lin : (fun dt ↦ Dmid dt - (D₀ + dt • ((1 / 2 : ℝ) • (ξ * D₀)))) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 2) := by
      have hr := hDmid_quad.trans (isBigO_dt_pow_succ (n := 2))
      have hs := isBigO_smul_dt_pow 2 ((1 / 4 : ℝ) • (ξ ^ 2 * D₀))
      refine (hr.add hs).congr' ?_ EventuallyEq.rfl
      filter_upwards with dt; simp only [quadJet]; abel
    have hinv_b : (fun dt ↦ (Dmid dt)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_one_of_quadJet (isBigO_inv_quadJet hD₀ hDmid_quad)
    have hlin_b : (fun dt : ℝ ↦ D₀ + dt • ((1 / 2 : ℝ) • (ξ * D₀))) =O[𝓝 (0 : ℝ)]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      have ht : Tendsto (fun dt : ℝ ↦ D₀ + dt • ((1 / 2 : ℝ) • (ξ * D₀))) (𝓝 (0 : ℝ)) (𝓝 D₀) := by
        convert tendsto_quadJet D₀ ((1 / 2 : ℝ) • (ξ * D₀)) 0 using 1
        funext dt; simp [quadJet]
      exact isBigO_one_of_tendsto ht
    have hζ_b : (fun _ : ℝ ↦ ζ) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_one_of_tendsto tendsto_const_nhds
    have ht1 :
        (fun dt ↦ (Dmid dt)⁻¹ * ζ * (Dmid dt - (D₀ + dt • ((1 / 2 : ℝ) • (ξ * D₀))))) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 2) :=
      ((hinv_b.mul hζ_b).mul hDmid_lin).congr'
        EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ by simp only [one_mul])
    have ht2 : (fun dt ↦ ((Dmid dt)⁻¹ - (D₀⁻¹ + dt • (-(1 / 2 : ℝ) • (D₀⁻¹ * ξ)))) * ζ *
        (D₀ + dt • ((1 / 2 : ℝ) • (ξ * D₀)))) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 2) :=
      ((hDmid_inv_lin.mul hζ_b).mul hlin_b).congr'
        EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ by simp only [mul_one])
    have ht3 := isBigO_smul_dt_pow 2 ((-(1 / 2 : ℝ) • (D₀⁻¹ * ξ)) * ζ * ((1 / 2 : ℝ) • (ξ * D₀)))
    refine ((ht1.add ht2).add ht3).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [MZ, mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, Matrix.mul_assoc]
    module
  -- Expand `cayleyStep (MZ dt) dt` to order `dt²`
  have hMZ_b : MZ =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hr : (fun dt ↦ MZ dt -
        ((D₀⁻¹ * ζ * D₀) + dt • ((1 / 2 : ℝ) • (D₀⁻¹ * (ζ * ξ - ξ * ζ) * D₀)))) =O[𝓝 (0 : ℝ)]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
      hMZ_lin.trans ((isBigO_dt_pow_succ (n := 1)).trans (isBigO_dt_pow_succ (n := 0)))
    have hl := isBigO_one_of_tendsto (tendsto_quadJet (D₀⁻¹ * ζ * D₀)
      ((1 / 2 : ℝ) • (D₀⁻¹ * (ζ * ξ - ξ * ζ) * D₀)) 0)
    refine (hr.add hl).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet, smul_zero, add_zero, sub_add_cancel]
  have hAMZ_tend : Tendsto (fun dt : ℝ ↦ 1 - (dt / 2) • MZ dt) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun dt : ℝ ↦ (dt / 2) • MZ dt) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hb : (fun dt : ℝ ↦ dt • ((1 / 2 : ℝ) • MZ dt)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
        simpa using (isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).smul (hMZ_b.const_smul_left (1 / 2 : ℝ))
      refine (hb.trans_tendsto tendsto_id).congr fun dt ↦ ?_
      rw [smul_smul]; ring_nf
    simpa using tendsto_const_nhds.sub h0
  have hAMZ_unit : ∀ᶠ dt in 𝓝 (0 : ℝ), IsUnit (1 - (dt / 2) • MZ dt) :=
    isUnit_eventually_of_tendsto hAMZ_tend isUnit_one
  have hAMZ_inv_b : (fun dt ↦ (1 - (dt / 2) • MZ dt)⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto (tendsto_matrix_inv_of_tendsto_isUnit hAMZ_tend isUnit_one)
  have hMZ_cub :
      (fun dt ↦ (dt ^ 3 / 4) • (MZ dt ^ 2 * MZ dt)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    have hp := ((isBigO_refl (fun dt : ℝ ↦ dt ^ 3) (𝓝 0)).smul
      ((hMZ_b.mul hMZ_b).mul hMZ_b)).const_smul_left (1 / 4 : ℝ)
    refine hp.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ by simp)
    filter_upwards with dt
    simp only [Pi.smul_apply, sq]; rw [smul_smul]; ring_nf
  have hcayMZ_raw : (fun dt ↦ cayleyStep (MZ dt) dt -
      (1 + dt • MZ dt + (dt ^ 2 / 2) • MZ dt ^ 2)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    have hp := hAMZ_inv_b.mul hMZ_cub
    simp only [one_mul] at hp
    refine hp.congr' ?_ EventuallyEq.rfl
    filter_upwards [hAMZ_unit] with dt hu
    have hAA := nonsing_inv_mul_of_isUnit hu
    have hpoly : (1 + (dt / 2) • MZ dt) -
        (1 - (dt / 2) • MZ dt) * (1 + dt • MZ dt + (dt ^ 2 / 2) • MZ dt ^ 2) =
        (dt ^ 3 / 4) • (MZ dt ^ 2 * MZ dt) := by
      simp only [sq, sub_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
      module
    calc
      (1 - (dt / 2) • MZ dt)⁻¹ * ((dt ^ 3 / 4) • (MZ dt ^ 2 * MZ dt)) =
          (1 - (dt / 2) • MZ dt)⁻¹ * ((1 + (dt / 2) • MZ dt) -
            (1 - (dt / 2) • MZ dt) * (1 + dt • MZ dt + (dt ^ 2 / 2) • MZ dt ^ 2)) := by
            rw [hpoly]
      _ = cayleyStep (MZ dt) dt - (1 + dt • MZ dt + (dt ^ 2 / 2) • MZ dt ^ 2) := by
            rw [Matrix.mul_sub, ← Matrix.mul_assoc, hAA, one_mul, cayleyStep_def]
  have hMZ_o1 : (fun dt ↦ MZ dt - D₀⁻¹ * ζ * D₀) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
    have hr := hMZ_lin.trans (isBigO_dt_pow_succ (n := 1))
    have hl := isBigO_smul_dt_pow 1 ((1 / 2 : ℝ) • (D₀⁻¹ * (ζ * ξ - ξ * ζ) * D₀))
    refine (hr.add hl).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ by simp)
    filter_upwards with dt; simp only [pow_one]; abel
  have hMZ2_o1 : (fun dt ↦ MZ dt ^ 2 - (D₀⁻¹ * ζ * D₀) ^ 2) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
    have hM0_b : (fun _ : ℝ ↦ D₀⁻¹ * ζ * D₀) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_one_of_tendsto tendsto_const_nhds
    have ht1 := hMZ_o1.mul hMZ_b
    have ht2 := hM0_b.mul hMZ_o1
    simp only [mul_one, one_mul] at ht1 ht2
    refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt; simp only [sq]; noncomm_ring
  have hcayMZ_quad : (fun dt ↦ cayleyStep (MZ dt) dt -
      quadJet 1 (D₀⁻¹ * ζ * D₀)
        ((1 / 2 : ℝ) • (D₀⁻¹ * (ζ ^ 2 + ζ * ξ - ξ * ζ) * D₀)) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    have ht1 : (fun dt ↦ dt • (MZ dt -
        ((D₀⁻¹ * ζ * D₀) + dt • ((1 / 2 : ℝ) • (D₀⁻¹ * (ζ * ξ - ξ * ζ) * D₀))))) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 3) := by
      have hp := (isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).smul hMZ_lin
      refine hp.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ by ring)
      filter_upwards with dt
      rw [smul_smul]
    have ht2 : (fun dt ↦ (dt ^ 2 / 2) • (MZ dt ^ 2 - (D₀⁻¹ * ζ * D₀) ^ 2)) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 3) := by
      have hp :=
        ((isBigO_refl (fun dt : ℝ ↦ dt ^ 2) (𝓝 0)).smul hMZ2_o1).const_smul_left (1 / 2 : ℝ)
      refine hp.congr' ?_ ?_
      · filter_upwards with dt
        simp only [Pi.smul_apply]; rw [smul_smul]; ring_nf
      · filter_upwards with dt
        simp only [smul_eq_mul]; ring
    have hconj_sq : (D₀⁻¹ * ζ * D₀) ^ 2 = D₀⁻¹ * ζ ^ 2 * D₀ := by
      simp only [sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D₀, hD₀r, one_mul]
    refine ((hcayMZ_raw.add ht1).add ht2).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    rw [hconj_sq]
    simp only [quadJet, sq, mul_add, mul_sub, add_mul, sub_mul, smul_add, smul_sub, smul_smul]
    module
  have hD₀inv_b : (fun _ : ℝ ↦ D₀⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto tendsto_const_nhds
  have hDZ₀_b : (fun _ : ℝ ↦ D₀ * Z₀) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto tendsto_const_nhds
  have hconj_Z : (fun dt ↦ D₀ * cayleyStep (MZ dt) dt * D₀⁻¹ -
      quadJet 1 ζ ((1 / 2 : ℝ) • (ζ ^ 2 + ζ * ξ - ξ * ζ)) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine (((hcayMZ_quad.const_mul_left D₀).mul hD₀inv_b).congr' ?_
      (Filter.Eventually.of_forall fun _ ↦ mul_one _))
    filter_upwards with dt
    simp only [quadJet, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one]
    simp only [Matrix.mul_assoc, hD₀r, mul_one]
    simp only [← Matrix.mul_assoc, hD₀r, one_mul]
  have hDZ_quad : (fun dt ↦
      (cayleyStep ξ dt * (D₀ * cayleyStep (MZ dt) dt * D₀⁻¹)) * (D₀ * Z₀) -
        quadJet (D₀ * Z₀) ((ξ + ζ) * (D₀ * Z₀))
          (((1 / 2 : ℝ) • (ζ ^ 2 + ζ * ξ - ξ * ζ) + ξ * ζ + (1 / 2 : ℝ) • ξ ^ 2) *
            (D₀ * Z₀)) dt) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3) := by
    refine (((isBigO_mul_quadJet (cayleyStep_isBigO_quadJet ξ) hconj_Z).mul hDZ₀_b).congr'
      ?_ (Filter.Eventually.of_forall fun _ ↦ mul_one _))
    filter_upwards with dt
    simp only [quadJet, sub_mul, add_mul, one_mul, mul_one, smul_mul_assoc]
    module
  have hQ_left : (fun dt ↦ R₀ * cayleyStep θ dt -
      quadJet R₀ (R₀ * θ) ((1 / 2 : ℝ) • (R₀ * θ ^ 2)) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine ((cayleyStep_isBigO_quadJet θ).const_mul_left R₀).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet, Matrix.mul_sub, Matrix.mul_add, mul_smul_comm, mul_one]
  refine (isBigO_mul_quadJet hQ_left hDZ_quad).congr' ?_ EventuallyEq.rfl
  filter_upwards with dt
  simp only [stratonovichStepQ, stratonovichStepR, stratonovichStepD, stratonovichStepZ,
    Q₀, X, quadJet, sq]
  have hD₀_step : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (cayleyStep ξ dt * D₀) * (cayleyStep M dt * Z₀) =
        (cayleyStep ξ dt * (D₀ * cayleyStep M dt * D₀⁻¹)) * (D₀ * Z₀) := fun M ↦ by
    calc
      (cayleyStep ξ dt * D₀) * (cayleyStep M dt * Z₀) =
          cayleyStep ξ dt * (D₀ * cayleyStep M dt) * (D₀⁻¹ * D₀) * Z₀ := by
            rw [hD₀l, mul_one]; simp only [Matrix.mul_assoc]
      _ = (cayleyStep ξ dt * (D₀ * cayleyStep M dt * D₀⁻¹)) * (D₀ * Z₀) := by
            simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc (R₀ * cayleyStep θ dt), hD₀_step]
  congr 1
  simp only [sub_mul, add_mul, mul_add, mul_sub, one_mul,
    smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc R₀⁻¹ R₀, hR₀l, one_mul]
  module

/-- Second-order Stratonovich Iwasawa product expansion (`\ref{App-A-Iw}`, `\ref{App-A-X}`):
`(1 / 2) • (Q₁ * Q₀⁻¹ - Q₀ * Q₁⁻¹) = R₀ * (X * dt + (1 / 2) [θ, X] * dt²) * R₀⁻¹ + O(dt³)`. -/
theorem stratonovich_iwasawa_product_expansion {d : ℕ}
    (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ)
    (hR₀ : IsUnit R₀) (hD₀ : IsUnit D₀) (hZ₀ : IsUnit Z₀) :
    let X := ξ + ζ + θ
    let Q₀ := R₀ * D₀ * Z₀
    let Q₁ := stratonovichStepQ R₀ D₀ Z₀ θ ξ ζ
    (fun dt : ℝ ↦
      (1 / 2 : ℝ) • (Q₁ dt * Q₀⁻¹ - Q₀ * (Q₁ dt)⁻¹) -
        R₀ * (dt • X + (dt ^ 2 / 2) • (θ * X - X * θ)) * R₀⁻¹) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  intro X Q₀ Q₁
  have hQ₀ : IsUnit Q₀ := (hR₀.mul hD₀).mul hZ₀
  set B₁ : Matrix (Fin d) (Fin d) ℝ := R₀ * X * R₀⁻¹
  set B₂ : Matrix (Fin d) (Fin d) ℝ :=
    (1 / 2 : ℝ) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)
  have hQ₁_quad : (fun dt ↦ Q₁ dt - quadJet Q₀ (B₁ * Q₀) (B₂ * Q₀) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine (stratonovichStepQ_isBigO R₀ D₀ Z₀ θ ξ ζ hR₀ hD₀).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet, Matrix.add_mul, smul_mul_assoc, one_mul, B₁, B₂, Q₁, X, Q₀]
  have hQ₀inv_b : (fun _ : ℝ ↦ Q₀⁻¹) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_tendsto tendsto_const_nhds
  have hterm1 : (fun dt ↦ Q₁ dt * Q₀⁻¹ - quadJet 1 B₁ B₂ dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine (hQ₁_quad.mul hQ₀inv_b).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ mul_one _)
    filter_upwards with dt
    simp only [quadJet, Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, Matrix.mul_assoc,
      mul_nonsing_inv_of_isUnit hQ₀, mul_one]
  have hQ₁_inv := isBigO_inv_quadJet hQ₀ hQ₁_quad
  have hterm2 : (fun dt ↦ Q₀ * (Q₁ dt)⁻¹ - quadJet 1 (-B₁) (B₁ ^ 2 - B₂) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    have hQ₀r : Q₀ * Q₀⁻¹ = 1 := mul_nonsing_inv_of_isUnit hQ₀
    refine (hQ₁_inv.const_mul_left Q₀).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet, Matrix.mul_sub, Matrix.mul_add, mul_smul_comm, Matrix.mul_neg]
    simp only [← Matrix.mul_assoc, hQ₀r, one_mul, sq]
    simp only [Matrix.mul_assoc, hQ₀r, mul_one]
  have hB₁_sq : B₁ ^ 2 = R₀ * X ^ 2 * R₀⁻¹ := by
    simp only [B₁, sq, Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc R₀⁻¹ R₀, nonsing_inv_mul_of_isUnit hR₀, one_mul]
  have hB₂_sub : B₂ - (1 / 2 : ℝ) • B₁ ^ 2 =
      (1 / 2 : ℝ) • (R₀ * (θ * X - X * θ) * R₀⁻¹) := by
    rw [hB₁_sq]
    simp only [B₂, Matrix.mul_add, Matrix.add_mul, smul_add, add_sub_cancel_left]
  refine ((hterm1.sub hterm2).const_smul_left (1 / 2 : ℝ)).congr' ?_ EventuallyEq.rfl
  filter_upwards with dt
  simp only [Pi.smul_apply, quadJet]
  have hquad_diff :
      (1 + dt • B₁ + dt ^ 2 • B₂) - (1 + dt • (-B₁) + dt ^ 2 • (B₁ ^ 2 - B₂)) =
        (2 : ℝ) • (dt • B₁ + dt ^ 2 • (B₂ - (1 / 2 : ℝ) • B₁ ^ 2)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hsub_quad :
      (Q₁ dt * Q₀⁻¹ - (1 + dt • B₁ + dt ^ 2 • B₂)) -
        (Q₀ * (Q₁ dt)⁻¹ - (1 + dt • (-B₁) + dt ^ 2 • (B₁ ^ 2 - B₂))) =
      (Q₁ dt * Q₀⁻¹ - Q₀ * (Q₁ dt)⁻¹) -
        ((1 + dt • B₁ + dt ^ 2 • B₂) - (1 + dt • (-B₁) + dt ^ 2 • (B₁ ^ 2 - B₂))) := by
    abel
  rw [hsub_quad, hquad_diff, hB₂_sub, smul_sub, smul_smul]
  norm_num
  simp only [B₁, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
  ring_nf

/-- Second-order Stratonovich discrete Iwasawa expansion (`\ref{App-A-X}`):
`A_dt - R₀ * (X + (dt / 2) • [θ, X]) * R₀⁻¹ = O(dt²)` as `dt → 0` (`dt ≠ 0`). -/
theorem stratonovich_discrete_iwasawa_expansion {d : ℕ}
    (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ)
    (hR₀ : IsUnit R₀) (hD₀ : IsUnit D₀) (hZ₀ : IsUnit Z₀) :
    let X := ξ + ζ + θ
    (fun dt : ℝ ↦
      stratonovichApproxA R₀ D₀ Z₀ θ ξ ζ dt -
        R₀ * (X + (dt / 2) • (θ * X - X * θ)) * R₀⁻¹) =O[𝓝[≠] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
  intro X
  set Q₀ := R₀ * D₀ * Z₀
  set Q₁ := stratonovichStepQ R₀ D₀ Z₀ θ ξ ζ
  have hQ₀ : IsUnit Q₀ := (hR₀.mul hD₀).mul hZ₀
  set B₁ : Matrix (Fin d) (Fin d) ℝ := R₀ * X * R₀⁻¹
  set B₂ : Matrix (Fin d) (Fin d) ℝ :=
    (1 / 2 : ℝ) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)
  have hQ₁_quad : (fun dt ↦ Q₁ dt - quadJet Q₀ (B₁ * Q₀) (B₂ * Q₀) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine (stratonovichStepQ_isBigO R₀ D₀ Z₀ θ ξ ζ hR₀ hD₀).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet, Matrix.add_mul, smul_mul_assoc, one_mul, B₁, B₂, Q₁, X, Q₀]
  have hdiff_quad : (fun dt ↦ (Q₁ dt - Q₀) - quadJet 0 (B₁ * Q₀) (B₂ * Q₀) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine hQ₁_quad.congr' ?_ EventuallyEq.rfl
    filter_upwards with dt; simp only [quadJet, zero_add]; abel
  set Qmid : ℝ → Matrix (Fin d) (Fin d) ℝ := fun dt ↦ (1 / 2 : ℝ) • (Q₀ + Q₁ dt)
  have hQmid_quad : (fun dt ↦ Qmid dt -
      quadJet Q₀ ((1 / 2 : ℝ) • (B₁ * Q₀)) ((1 / 2 : ℝ) • (B₂ * Q₀)) dt) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine (hQ₁_quad.const_smul_left (1 / 2 : ℝ)).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [Qmid, quadJet, Pi.smul_apply]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hQmid_inv := isBigO_inv_quadJet hQ₀ hQmid_quad
  have hnum_quad := isBigO_mul_quadJet hdiff_quad hQmid_inv
  have hQ₀r : Q₀ * Q₀⁻¹ = 1 := mul_nonsing_inv_of_isUnit hQ₀
  have hcancelQ : ∀ M : Matrix (Fin d) (Fin d) ℝ, M * Q₀ * Q₀⁻¹ = M := fun M ↦ by
    rw [Matrix.mul_assoc, hQ₀r, mul_one]
  have hcancelQ2 : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      A * Q₀ * (Q₀⁻¹ * (B * Q₀) * Q₀⁻¹) = A * B := fun A B ↦ by
    calc
      A * Q₀ * (Q₀⁻¹ * (B * Q₀) * Q₀⁻¹) = (A * (Q₀ * Q₀⁻¹)) * (B * (Q₀ * Q₀⁻¹)) := by
        simp only [Matrix.mul_assoc]
      _ = A * B := by rw [hQ₀r, mul_one, mul_one]
  have hB₁_sq : B₁ ^ 2 = R₀ * X ^ 2 * R₀⁻¹ := by
    simp only [B₁, sq, Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc R₀⁻¹ R₀, nonsing_inv_mul_of_isUnit hR₀, one_mul]
  have hnum_o3 : (fun dt ↦ (Q₁ dt - Q₀) * (Qmid dt)⁻¹ -
      (dt • B₁ + dt ^ 2 • (B₂ - (1 / 2 : ℝ) • B₁ ^ 2))) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine hnum_quad.congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    simp only [quadJet, zero_mul, zero_add, Matrix.mul_neg, smul_mul_assoc, mul_smul_comm]
    rw [hcancelQ B₁, hcancelQ B₂, hcancelQ2 B₁ B₁]
    simp only [sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hinv_dt : (fun dt : ℝ ↦ dt⁻¹) =O[𝓝[≠] (0 : ℝ)] (fun dt : ℝ ↦ dt⁻¹) :=
    isBigO_refl (fun dt : ℝ ↦ dt⁻¹) (𝓝[≠] 0)
  have hB₂_sub : B₂ - (1 / 2 : ℝ) • B₁ ^ 2 =
      (1 / 2 : ℝ) • (R₀ * (θ * X - X * θ) * R₀⁻¹) := by
    rw [hB₁_sq]
    simp only [B₂, Matrix.mul_add, Matrix.add_mul, smul_add, add_sub_cancel_left]
  refine (hinv_dt.smul (hnum_o3.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    rw [hB₂_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hdt, one_smul, smul_smul,
      smul_smul]
    have hcoeff : dt⁻¹ * dt ^ 2 * (1 / 2 : ℝ) = dt / 2 := by field_simp [hdt]
    rw [hcoeff]
    change stratonovichApproxA R₀ D₀ Z₀ θ ξ ζ dt -
        (B₁ + (dt / 2) • (R₀ * (θ * X - X * θ) * R₀⁻¹)) =
      stratonovichApproxA R₀ D₀ Z₀ θ ξ ζ dt -
        R₀ * (X + (dt / 2) • (θ * X - X * θ)) * R₀⁻¹
    congr 1
    simp only [B₁, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc]
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    rw [smul_eq_mul]; field_simp [hdt]

end StratonovichCayley

/-! ### 2. Causal Block-Triangular Determinant, Kronecker Conjugation & Jacobian Trace -/

section CausalJacobian

/-- Determinant of a causal block lower-triangular matrix over `Fin N × ι` (`\ref{App-J-prod}`). -/
theorem det_blockLowerTriangular_fin {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin N × ι) (Fin N × ι) ℝ)
    (hM : ∀ (t t' : Fin N) (α β : ι), t < t' → M (t, α) (t', β) = 0) :
    M.det = ∏ t : Fin N, (M.submatrix (fun α ↦ (t, α)) (fun β ↦ (t, β))).det := by
  let b : Fin N × ι → (Fin N)ᵒᵈ := fun p ↦ OrderDual.toDual p.1
  have hBT : M.BlockTriangular b := by
    intro i j hij
    exact hM i.1 j.1 i.2 j.2 (OrderDual.toDual_lt_toDual.mp hij)
  rw [hBT.det_fintype]
  refine (Equiv.prod_comp OrderDual.toDual
    (fun k : (Fin N)ᵒᵈ ↦ (M.toSquareBlock b k).det)).symm.trans ?_
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  let e : ι ≃ { p : Fin N × ι // b p = OrderDual.toDual t } :=
    { toFun := fun α ↦ ⟨(t, α), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨t', α⟩, ht⟩ ↦ by
        cases OrderDual.toDual.injective ht
        rfl }
  have hsub : (M.toSquareBlock b (OrderDual.toDual t)).reindex e.symm e.symm =
      M.submatrix (fun α ↦ (t, α)) (fun β ↦ (t, β)) := by
    ext α β
    rfl
  rw [← hsub, Matrix.det_reindex_self]

/-- Conjugation linear map `Y ↦ R * Y * Rᵀ` on `Matrix (Fin d) (Fin d) ℝ`
(`\ref{App-det-withoutR}`). -/
def conjLinearMap {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun Y := R * Y * Rᵀ
  map_add' Y W := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp

/-- Unfolding lemma for `conjLinearMap`. -/
theorem conjLinearMap_def {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    conjLinearMap R =
      { toFun := fun Y ↦ R * Y * Rᵀ
        map_add' := fun Y W ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c Y ↦ by simp } :=
  rfl

@[simp]
theorem conjLinearMap_apply {d : ℕ} (R Y : Matrix (Fin d) (Fin d) ℝ) :
    conjLinearMap R Y = R * Y * Rᵀ :=
  rfl

/-- Orthogonal conjugation preserves the Frobenius inner product `Matrix.trace (Yᵀ * W)`
(`\ref{App-det-withoutR}`). -/
theorem conjLinearMap_isometry {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (Y W : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace ((conjLinearMap R Y)ᵀ * conjLinearMap R W) = Matrix.trace (Yᵀ * W) := by
  have hR' : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR
  simp only [conjLinearMap_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    Matrix.trace (R * (Yᵀ * Rᵀ) * (R * W * Rᵀ)) =
        Matrix.trace (R * (Yᵀ * (Rᵀ * R) * W) * Rᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (R * (Yᵀ * W) * Rᵀ) := by rw [hR', mul_one]
    _ = Matrix.trace (Rᵀ * (R * (Yᵀ * W))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Rᵀ * R) * (Yᵀ * W)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Yᵀ * W) := by rw [hR', one_mul]

/-- The `d² × d²` Kronecker conjugation matrix `ℛ_{(ij),(km)} = R_{ik} R_{jm}`
(`\ref{App-det-withoutR}`, line 874). -/
def kroneckerConjMatrix {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun α β ↦ R α.1 β.1 * R α.2 β.2

@[simp]
theorem kroneckerConjMatrix_apply {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (α β : Fin d × Fin d) :
    kroneckerConjMatrix R α β = R α.1 β.1 * R α.2 β.2 :=
  rfl

/-- When `R ∈ O(d)`, the Kronecker conjugation matrix `ℛ_{(ij),(km)} = R_{ik} R_{jm}` belongs
to `Matrix.orthogonalGroup (Fin d × Fin d) ℝ` (`\ref{App-det-withoutR}`, line 889). -/
theorem kroneckerConjMatrix_mem_orthogonalGroup {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    kroneckerConjMatrix R ∈ Matrix.orthogonalGroup (Fin d × Fin d) ℝ := by
  have hR' : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR
  rw [Matrix.mem_orthogonalGroup_iff']
  ext ⟨k, m⟩ ⟨k', m'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kroneckerConjMatrix_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hfactor :
      (∑ i : Fin d, ∑ j : Fin d, (R i k * R j m) * (R i k' * R j m')) =
        (∑ i : Fin d, R i k * R i k') * (∑ j : Fin d, R j m * R j m') := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfactor]
  have h1 : (∑ i : Fin d, R i k * R i k') = (1 : Matrix (Fin d) (Fin d) ℝ) k k' := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hR' k) k'
  have h2 : (∑ j : Fin d, R j m * R j m') = (1 : Matrix (Fin d) (Fin d) ℝ) m m' := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hR' m) m'
  rw [h1, h2]
  simp only [Matrix.one_apply]
  by_cases hk : k = k' <;> by_cases hm : m = m' <;> simp [hk, hm]

private theorem abs_det_eq_one_of_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.orthogonalGroup ι ℝ) :
    |M.det| = 1 := by
  have hM' : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hM
  have hsq : M.det ^ 2 = 1 := by
    calc
      M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
      _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
      _ = 1 := by rw [hM', Matrix.det_one]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

/-- Linear equivalence flattening `Fin d × Fin d → ℝ` to `Matrix (Fin d) (Fin d) ℝ`. -/
def matrixFlattenEquiv (d : ℕ) :
    (Fin d × Fin d → ℝ) ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearEquiv.curry ℝ ℝ (Fin d) (Fin d)

/-- Unfolding lemma for `matrixFlattenEquiv`. -/
theorem matrixFlattenEquiv_def (d : ℕ) :
    matrixFlattenEquiv d = LinearEquiv.curry ℝ ℝ (Fin d) (Fin d) :=
  rfl

@[simp]
theorem matrixFlattenEquiv_apply {d : ℕ} (v : Fin d × Fin d → ℝ) (i j : Fin d) :
    matrixFlattenEquiv d v i j = v (i, j) :=
  rfl

private def matrixBasis (d : ℕ) :
    Module.Basis (Fin d × Fin d) ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  (Pi.basisFun ℝ (Fin d × Fin d)).map (matrixFlattenEquiv d)

private theorem matrixBasis_apply {d : ℕ} (p : Fin d × Fin d) :
    matrixBasis d p = Matrix.single p.1 p.2 (1 : ℝ) := by
  ext i j
  simp only [matrixBasis, Module.Basis.map_apply, Pi.basisFun_apply, matrixFlattenEquiv_apply,
    Pi.single_apply, Matrix.single_apply, Prod.ext_iff]
  by_cases hi : i = p.1 <;> by_cases hj : j = p.2 <;> simp [hi, hj, eq_comm]

private theorem matrixBasis_repr_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d × Fin d) :
    (matrixBasis d).repr M p = M p.1 p.2 :=
  rfl

/-- The determinant of `conjLinearMap R` for `R ∈ O(d)` has modulus `1`
(`\ref{App-det-withoutR}`). -/
theorem abs_det_conjLinearMap_eq_one {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    |LinearMap.det (conjLinearMap R)| = 1 := by
  rw [← LinearMap.det_toMatrix (matrixBasis d) (conjLinearMap R)]
  have hmat : LinearMap.toMatrix (matrixBasis d) (matrixBasis d) (conjLinearMap R) =
      kroneckerConjMatrix R := by
    ext ⟨i, j⟩ ⟨k, m⟩
    simp [LinearMap.toMatrix_apply, matrixBasis_apply, matrixBasis_repr_apply, Matrix.mul_apply,
      Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  rw [hmat]
  exact abs_det_eq_one_of_mem_orthogonalGroup (kroneckerConjMatrix_mem_orthogonalGroup hR)

/-- Matrix representation version of `abs_det_conjLinearMap_eq_one` via `LinearMap.toMatrix'`
on flattened `Fin d × Fin d → ℝ` coordinates (`\ref{App-det-withoutR}`). -/
theorem abs_det_toMatrix_conjLinearMap_eq_one {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    |(LinearMap.toMatrix'
      ((matrixFlattenEquiv d).symm.conj (conjLinearMap R))).det| = 1 := by
  have hmat : LinearMap.toMatrix' ((matrixFlattenEquiv d).symm.conj (conjLinearMap R)) =
      kroneckerConjMatrix R := by
    ext ⟨i, j⟩ ⟨k, m⟩
    change (R * matrixFlattenEquiv d (Pi.single (k, m) (1 : ℝ)) * Rᵀ) i j = R i k * R j m
    simp [matrixFlattenEquiv_apply, Matrix.mul_apply, Pi.single_apply, Prod.ext_iff, ite_and]
  rw [hmat]
  exact abs_det_eq_one_of_mem_orthogonalGroup (kroneckerConjMatrix_mem_orthogonalGroup hR)

private theorem skewPart_add {d : ℕ} (Y W : Matrix (Fin d) (Fin d) ℝ) :
    skewPart (Y + W) = skewPart Y + skewPart W := by
  ext i j
  simp only [skewPart_apply, Matrix.add_apply]
  split_ifs <;> ring

private theorem skewPart_smul {d : ℕ} (c : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    skewPart (c • Y) = c • skewPart Y := by
  ext i j
  simp only [skewPart_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Linearization at `X` of the commutator drift `(1 / 2) [skewPart X, X]`
(`\ref{App-det-withoutR}`, lines 882–908). -/
def commutatorDriftMap {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun Y := (1 / 2 : ℝ) • (skewPart Y * X - X * skewPart Y + skewPart X * Y - Y * skewPart X)
  map_add' Y W := by
    rw [skewPart_add]
    simp only [add_mul, mul_add, smul_add, smul_sub]
    module
  map_smul' c Y := by
    simp only [RingHom.id_apply]
    rw [skewPart_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    module

@[simp]
theorem commutatorDriftMap_apply {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    commutatorDriftMap X Y =
      (1 / 2 : ℝ) • (skewPart Y * X - X * skewPart Y + skewPart X * Y - Y * skewPart X) :=
  rfl

private theorem skewPart_single_row {d : ℕ} (i j k : Fin d) :
    skewPart (Matrix.single i j (1 : ℝ)) i k = if j < i ∧ k = j then 1 else 0 := by
  simp only [skewPart_apply, Matrix.single_apply]
  rcases lt_trichotomy k i with hki | rfl | hik
  · simp only [hki, ↓reduceIte, true_and]
    by_cases hkj : k = j
    · subst hkj; simp [hki]
    · have hjk : j ≠ k := Ne.symm hkj
      simp [hkj, hjk]
  · simp only [lt_irrefl, ↓reduceIte]
    exact (ite_eq_right_iff.mpr fun hjk ↦ absurd hjk.2 hjk.1.ne').symm
  · have hnot : ¬ k < i := not_lt.mpr hik.le
    simp only [hnot, hik, ↓reduceIte, hik.ne, false_and, neg_zero]
    by_cases hji : j < i
    · simp [hji, (hji.trans hik).ne']
    · simp [hji]

private theorem skewPart_single_col {d : ℕ} (i j k : Fin d) :
    skewPart (Matrix.single i j (1 : ℝ)) k j = if j < i ∧ k = i then 1 else 0 := by
  simp only [skewPart_apply, Matrix.single_apply]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · simp only [hjk, ↓reduceIte, and_true]
    by_cases hki : k = i
    · subst hki; simp [hjk]
    · have hik : i ≠ k := Ne.symm hki
      simp [hki, hik]
  · simp only [lt_irrefl, ↓reduceIte]
    exact (ite_eq_right_iff.mpr fun hji ↦ absurd hji.2 hji.1.ne).symm
  · have hnot : ¬ j < k := not_lt.mpr hkj.le
    simp only [hnot, hkj, ↓reduceIte, hkj.ne', and_false, neg_zero]
    by_cases hji : j < i
    · simp [hji, (hkj.trans hji).ne]
    · simp [hji]

private theorem commutatorDriftMap_single_diag {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    commutatorDriftMap X (Matrix.single i j (1 : ℝ)) i j =
      if j < i then (1 / 2 : ℝ) * (X j j - X i i) else 0 := by
  have h1 : (skewPart X * Matrix.single i j (1 : ℝ)) i j = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [skewPart_apply]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (Matrix.single i j (1 : ℝ) * skewPart X) i j = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [skewPart_apply]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h3 : (skewPart (Matrix.single i j (1 : ℝ)) * X) i j = if j < i then X j j else 0 := by
    simp only [Matrix.mul_apply, skewPart_single_row]
    by_cases hji : j < i <;> simp [hji]
  have h4 : (X * skewPart (Matrix.single i j (1 : ℝ))) i j = if j < i then X i i else 0 := by
    simp only [Matrix.mul_apply, skewPart_single_col]
    by_cases hji : j < i <;> simp [hji]
  simp only [commutatorDriftMap_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    h1, h2, h3, h4, smul_eq_mul]
  split_ifs <;> ring

private theorem card_filter_lt_fin (d : ℕ) (k : Fin d) :
    (Finset.univ.filter fun j : Fin d ↦ j < k).card = k.1 := by
  have himg : (Finset.univ.filter fun j : Fin d ↦ j < k).image Fin.val = Finset.range k.1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨?_, fun hm ↦ ⟨⟨m, lt_trans hm k.isLt⟩, hm, rfl⟩⟩
    rintro ⟨j, hjk, rfl⟩
    exact hjk
  rw [← Finset.card_range k.1, ← himg, Finset.card_image_of_injective _ Fin.val_injective]

private theorem card_filter_gt_fin (d : ℕ) (k : Fin d) :
    (Finset.univ.filter fun i : Fin d ↦ k < i).card = d - 1 - k.1 := by
  have hcompl : (Finset.univ.filter fun i : Fin d ↦ k < i) =
      Finset.univ \ (insert k (Finset.univ.filter fun j : Fin d ↦ j < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.univ.filter (fun j : Fin d ↦ j < k) := by simp
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem),
    card_filter_lt_fin]
  omega

/-- Exact Jacobian trace identity (`\ref{App-det-withoutR}`, lines 895–918):
`LinearMap.trace ℝ _ (commutatorDriftMap X) = Matrix.trace (jacobianShiftMatrix d * X)`. -/
theorem trace_commutatorDriftMap_eq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.trace ℝ _ (commutatorDriftMap X) = Matrix.trace (jacobianShiftMatrix d * X) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (matrixBasis d) (commutatorDriftMap X),
    trace_jacobianShiftMatrix_mul X]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, matrixBasis_apply,
    matrixBasis_repr_apply, commutatorDriftMap_single_diag, Fintype.sum_prod_type]
  have hsplit :
      (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 / 2 : ℝ) * (X j j - X i i) else 0) =
        (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 / 2 : ℝ) * X j j else 0) -
          (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 / 2 : ℝ) * X i i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hfirst :
      (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 / 2 : ℝ) * X j j else 0) =
        ∑ k : Fin d, ((d - 1 - k.1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * X k k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_gt_fin]
  have hsecond :
      (∑ i : Fin d, ∑ j : Fin d, if j < i then (1 / 2 : ℝ) * X i i else 0) =
        ∑ k : Fin d, (k.1 : ℝ) * ((1 / 2 : ℝ) * X k k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_lt_fin]
  rw [hsplit, hfirst, hsecond, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : k.1 ≤ d - 1 := Nat.le_sub_one_of_lt k.isLt
  have hcast : ((d - 1 - k.1 : ℕ) : ℝ) = (d : ℝ) - 1 - (k.1 : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hcast]
  ring

end CausalJacobian

/-! ### 3. Itô Second-Order Discretization Equivalence -/

section ItoDiscretization

/-- Second-order Itô discrete update for the orthogonal factor `R` (`\ref{App-Ito-Iw}`,
line 960). -/
def itoStepR {d : ℕ} (R₀ θ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  R₀ * (1 + dt • θ + (dt ^ 2 / 2) • θ ^ 2)

/-- Second-order Itô discrete update for the diagonal factor `D` (line 956). -/
def itoStepD {d : ℕ} (D₀ ξ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 + dt • ξ + (dt ^ 2 / 2) • ξ ^ 2) * D₀

/-- Second-order Itô discrete update for the upper-triangular product `D * Z` (line 964). -/
def itoStepDZ {d : ℕ} (D₀ Z₀ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 + dt • (ξ + ζ) + (dt ^ 2 / 2) • (ξ + ζ) ^ 2) * (D₀ * Z₀)

/-- Second-order Itô discrete product `Q₁ = R₁ * (D Z)₁` (`\ref{App-Ito-Iw}`). -/
def itoStepQ {d : ℕ} (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  itoStepR R₀ θ dt * itoStepDZ D₀ Z₀ ξ ζ dt

/-- Second-order drift matrix `R₀ * (X + (dt / 2) • [θ, X]) * R₀⁻¹` (`\ref{App-A-X}`,
line 974). -/
def itoApproxA {d : ℕ} (R₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let X := ξ + ζ + θ
  R₀ * (X + (dt / 2) • (θ * X - X * θ)) * R₀⁻¹

private theorem conj_mul_conj {d : ℕ} {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : IsUnit R₀) (A B : Matrix (Fin d) (Fin d) ℝ) :
    (R₀ * A * R₀⁻¹) * (R₀ * B * R₀⁻¹) = R₀ * (A * B) * R₀⁻¹ := by
  calc
    (R₀ * A * R₀⁻¹) * (R₀ * B * R₀⁻¹) = R₀ * A * (R₀⁻¹ * R₀) * B * R₀⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = R₀ * (A * B) * R₀⁻¹ := by
      rw [nonsing_inv_mul_of_isUnit hR₀, mul_one]; simp only [Matrix.mul_assoc]

private theorem conj_mul_right {d : ℕ} {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : IsUnit R₀) (A M : Matrix (Fin d) (Fin d) ℝ) :
    (R₀ * A * R₀⁻¹) * (R₀ * M) = R₀ * (A * M) := by
  calc
    (R₀ * A * R₀⁻¹) * (R₀ * M) = R₀ * A * (R₀⁻¹ * R₀) * M := by
      simp only [Matrix.mul_assoc]
    _ = R₀ * (A * M) := by
      rw [nonsing_inv_mul_of_isUnit hR₀, mul_one]; simp only [Matrix.mul_assoc]

private theorem itoStepQ_poly_id {d : ℕ} (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ)
    (hR₀ : IsUnit R₀) (dt : ℝ) :
    let X := ξ + ζ + θ
    let Q₀ := R₀ * D₀ * Z₀
    itoStepQ R₀ D₀ Z₀ θ ξ ζ dt -
      (1 + dt • (R₀ * X * R₀⁻¹) +
        (dt ^ 2 / 2) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)) * Q₀ =
      dt ^ 3 • ((1 / 2 : ℝ) •
        (R₀ * (θ * (ξ + ζ) ^ 2 + θ ^ 2 * (ξ + ζ)) * D₀ * Z₀)) +
        dt ^ 4 • ((1 / 4 : ℝ) • (R₀ * (θ ^ 2 * (ξ + ζ) ^ 2) * D₀ * Z₀)) := by
  intro X Q₀
  have hconj : (1 + dt • (R₀ * X * R₀⁻¹) +
      (dt ^ 2 / 2) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)) * Q₀ =
      R₀ * (1 + dt • X + (dt ^ 2 / 2) • (X ^ 2 + (θ * X - X * θ))) * D₀ * Z₀ := by
    have hQ₀_assoc : Q₀ = R₀ * (D₀ * Z₀) := Matrix.mul_assoc R₀ D₀ Z₀
    rw [hQ₀_assoc]
    simp only [Matrix.add_mul, smul_mul_assoc, one_mul, conj_mul_right hR₀]
    simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      Matrix.mul_assoc]
  rw [hconj]
  have hcore :
      (1 + dt • θ + (dt ^ 2 / 2) • θ ^ 2) *
          (1 + dt • (ξ + ζ) + (dt ^ 2 / 2) • (ξ + ζ) ^ 2) -
        (1 + dt • X + (dt ^ 2 / 2) • (X ^ 2 + (θ * X - X * θ))) =
      dt ^ 3 • ((1 / 2 : ℝ) • (θ * (ξ + ζ) ^ 2 + θ ^ 2 * (ξ + ζ))) +
        dt ^ 4 • ((1 / 4 : ℝ) • (θ ^ 2 * (ξ + ζ) ^ 2)) := by
    simp only [X, sq, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
    module
  have hfactor :
      itoStepQ R₀ D₀ Z₀ θ ξ ζ dt -
        R₀ * (1 + dt • X + (dt ^ 2 / 2) • (X ^ 2 + (θ * X - X * θ))) * D₀ * Z₀ =
      R₀ * (((1 + dt • θ + (dt ^ 2 / 2) • θ ^ 2) *
          (1 + dt • (ξ + ζ) + (dt ^ 2 / 2) • (ξ + ζ) ^ 2) -
        (1 + dt • X + (dt ^ 2 / 2) • (X ^ 2 + (θ * X - X * θ)))) * (D₀ * Z₀)) := by
    simp only [itoStepQ, itoStepR, itoStepDZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hfactor, hcore]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]

/-- `itoApproxA` satisfies the second-order Itô step equation (`\ref{App-Ito}`) up to `O(dt³)`. -/
theorem ito_step_residual_isBigO {d : ℕ} (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ)
    (hR₀ : IsUnit R₀) :
    let Q₀ := R₀ * D₀ * Z₀
    (fun dt : ℝ ↦
      itoStepQ R₀ D₀ Z₀ θ ξ ζ dt -
        (1 + dt • itoApproxA R₀ θ ξ ζ dt +
          (dt ^ 2 / 2) • (itoApproxA R₀ θ ξ ζ dt) ^ 2) * Q₀) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
  intro Q₀
  set X := ξ + ζ + θ
  set C := θ * X - X * θ
  have h1 := isBigO_smul_dt_pow 3
    ((1 / 2 : ℝ) • (R₀ * (θ * (ξ + ζ) ^ 2 + θ ^ 2 * (ξ + ζ)) * D₀ * Z₀))
  have h2 := (isBigO_smul_dt_pow 4
    ((1 / 4 : ℝ) • (R₀ * (θ ^ 2 * (ξ + ζ) ^ 2) * D₀ * Z₀))).trans (isBigO_dt_pow_succ (n := 3))
  have h3 := (isBigO_smul_dt_pow 3
    ((1 / 4 : ℝ) • (R₀ * (X * C + C * X) * D₀ * Z₀))).neg_left
  have h4 := ((isBigO_smul_dt_pow 4
    ((1 / 8 : ℝ) • (R₀ * C ^ 2 * D₀ * Z₀))).trans (isBigO_dt_pow_succ (n := 3))).neg_left
  refine (((h1.add h2).add h3).add h4).congr' ?_ EventuallyEq.rfl
  filter_upwards with dt
  have hpoly := itoStepQ_poly_id R₀ D₀ Z₀ θ ξ ζ hR₀ dt
  have hC_sq : (itoApproxA R₀ θ ξ ζ dt) ^ 2 = R₀ * (X + (dt / 2) • C) ^ 2 * R₀⁻¹ := by
    simp only [itoApproxA, X, C, sq, conj_mul_conj hR₀]
  have hQ₀_assoc : Q₀ = R₀ * (D₀ * Z₀) := Matrix.mul_assoc R₀ D₀ Z₀
  have hpoly_core :
      (1 + dt • (X + (dt / 2) • C) + (dt ^ 2 / 2) • (X + (dt / 2) • C) ^ 2) -
        (1 + dt • X + (dt ^ 2 / 2) • (X ^ 2 + C)) =
      dt ^ 3 • ((1 / 4 : ℝ) • (X * C + C * X)) + dt ^ 4 • ((1 / 8 : ℝ) • C ^ 2) := by
    simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  have hdiff_ito : (1 + dt • itoApproxA R₀ θ ξ ζ dt +
      (dt ^ 2 / 2) • (itoApproxA R₀ θ ξ ζ dt) ^ 2) * Q₀ -
      (1 + dt • (R₀ * X * R₀⁻¹) + (dt ^ 2 / 2) • (R₀ * (X ^ 2 + C) * R₀⁻¹)) * Q₀ =
      dt ^ 3 • ((1 / 4 : ℝ) • (R₀ * (X * C + C * X) * D₀ * Z₀)) +
        dt ^ 4 • ((1 / 8 : ℝ) • (R₀ * C ^ 2 * D₀ * Z₀)) := by
    rw [hC_sq, hQ₀_assoc]
    have hfactor :
        (1 + dt • itoApproxA R₀ θ ξ ζ dt +
            (dt ^ 2 / 2) • (R₀ * (X + (dt / 2) • C) ^ 2 * R₀⁻¹)) * (R₀ * (D₀ * Z₀)) -
          (1 + dt • (R₀ * X * R₀⁻¹) + (dt ^ 2 / 2) • (R₀ * (X ^ 2 + C) * R₀⁻¹)) *
            (R₀ * (D₀ * Z₀)) =
        R₀ * (((1 + dt • (X + (dt / 2) • C) + (dt ^ 2 / 2) • (X + (dt / 2) • C) ^ 2) -
          (1 + dt • X + (dt ^ 2 / 2) • (X ^ 2 + C))) * (D₀ * Z₀)) := by
      simp only [itoApproxA, X, C, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
        smul_mul_assoc, mul_smul_comm, one_mul, conj_mul_right hR₀]
    rw [hfactor, hpoly_core]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
  have hsub_eq : itoStepQ R₀ D₀ Z₀ θ ξ ζ dt -
      (1 + dt • itoApproxA R₀ θ ξ ζ dt +
        (dt ^ 2 / 2) • (itoApproxA R₀ θ ξ ζ dt) ^ 2) * Q₀ =
      (itoStepQ R₀ D₀ Z₀ θ ξ ζ dt -
        (1 + dt • (R₀ * X * R₀⁻¹) + (dt ^ 2 / 2) • (R₀ * (X ^ 2 + C) * R₀⁻¹)) * Q₀) -
        ((1 + dt • itoApproxA R₀ θ ξ ζ dt +
          (dt ^ 2 / 2) • (itoApproxA R₀ θ ξ ζ dt) ^ 2) * Q₀ -
          (1 + dt • (R₀ * X * R₀⁻¹) + (dt ^ 2 / 2) • (R₀ * (X ^ 2 + C) * R₀⁻¹)) * Q₀) := by
    abel
  rw [hsub_eq, hpoly, hdiff_ito]
  simp only [X, C]
  abel

/-- Second-order Itô discrete Iwasawa expansion (`\ref{App-Ito}`, `\ref{App-Ito-Iw}`,
`\ref{App-A-X}`): any locally bounded `A(dt)` solving the second-order Itô step equation
`Q₁ = (1 + dt • A + (dt² / 2) • A²) * Q₀` satisfies
`A(dt) - R₀ * (X + (dt / 2) • [θ, X]) * R₀⁻¹ = O(dt²)` as `dt → 0` (`dt ≠ 0`). -/
theorem ito_discrete_iwasawa_expansion {d : ℕ}
    (R₀ D₀ Z₀ θ ξ ζ : Matrix (Fin d) (Fin d) ℝ)
    (hR₀ : IsUnit R₀) (hD₀ : IsUnit D₀) (hZ₀ : IsUnit Z₀)
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA_bound : A =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hstep : ∀ᶠ dt in 𝓝 (0 : ℝ),
      itoStepQ R₀ D₀ Z₀ θ ξ ζ dt =
        (1 + dt • A dt + (dt ^ 2 / 2) • (A dt) ^ 2) * (R₀ * D₀ * Z₀)) :
    let X := ξ + ζ + θ
    (fun dt : ℝ ↦
      A dt - R₀ * (X + (dt / 2) • (θ * X - X * θ)) * R₀⁻¹) =O[𝓝[≠] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
  intro X
  set Q₀ := R₀ * D₀ * Z₀
  have hQ₀ : IsUnit Q₀ := (hR₀.mul hD₀).mul hZ₀
  have hQ₀r : Q₀ * Q₀⁻¹ = 1 := mul_nonsing_inv_of_isUnit hQ₀
  have hcancel : ∀ M : Matrix (Fin d) (Fin d) ℝ, (M * Q₀) * Q₀⁻¹ = M := fun M ↦ by
    rw [Matrix.mul_assoc, hQ₀r, mul_one]
  set A₀ := R₀ * X * R₀⁻¹
  set A₁ := (1 / 2 : ℝ) • (R₀ * (θ * X - X * θ) * R₀⁻¹)
  have hA₀_sq : A₀ ^ 2 = R₀ * X ^ 2 * R₀⁻¹ := by
    simp only [A₀, sq, conj_mul_conj hR₀]
  have hQ_rhs : (fun dt : ℝ ↦
      dt • A dt + (dt ^ 2 / 2) • (A dt) ^ 2 -
        (dt • A₀ + (dt ^ 2 / 2) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹))) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    have h1 := isBigO_smul_dt_pow 3
      ((1 / 2 : ℝ) • (R₀ * (θ * (ξ + ζ) ^ 2 + θ ^ 2 * (ξ + ζ)) * D₀ * Z₀ * Q₀⁻¹))
    have h2 := (isBigO_smul_dt_pow 4
      ((1 / 4 : ℝ) • (R₀ * (θ ^ 2 * (ξ + ζ) ^ 2) * D₀ * Z₀ * Q₀⁻¹))).trans
      (isBigO_dt_pow_succ (n := 3))
    refine (h1.add h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hstep] with dt hdt
    have hpoly := itoStepQ_poly_id R₀ D₀ Z₀ θ ξ ζ hR₀ dt
    change itoStepQ R₀ D₀ Z₀ θ ξ ζ dt -
        (1 + dt • A₀ + (dt ^ 2 / 2) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)) * Q₀ =
      dt ^ 3 • ((1 / 2 : ℝ) • (R₀ * (θ * (ξ + ζ) ^ 2 + θ ^ 2 * (ξ + ζ)) * D₀ * Z₀)) +
        dt ^ 4 • ((1 / 4 : ℝ) • (R₀ * (θ ^ 2 * (ξ + ζ) ^ 2) * D₀ * Z₀)) at hpoly
    rw [hdt] at hpoly
    have hmul := congrArg (· * Q₀⁻¹) hpoly
    simp only [Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, one_mul, hcancel, hQ₀r] at hmul
    convert hmul.symm using 1
    simp only [Matrix.mul_assoc]
    rw [add_assoc (1 : Matrix (Fin d) (Fin d) ℝ), add_assoc (1 : Matrix (Fin d) (Fin d) ℝ),
      add_sub_add_left_eq_sub]
  have hA_sq_bound : (fun dt : ℝ ↦ (dt ^ 2 / 2) • (A dt) ^ 2) =O[𝓝 (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 2) := by
    have hp := ((isBigO_refl (fun dt : ℝ ↦ dt ^ 2) (𝓝 0)).smul
      (hA_bound.mul hA_bound)).const_smul_left (1 / 2 : ℝ)
    refine hp.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ by ring)
    filter_upwards with dt
    simp only [Pi.smul_apply, sq]; rw [smul_smul]; ring_nf
  have hdtA_o2 : (fun dt : ℝ ↦ dt • (A dt - A₀)) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2) := by
    have hr := hQ_rhs.trans (isBigO_dt_pow_succ (n := 2))
    have hlin2 := isBigO_smul_dt_pow 2
      ((1 / 2 : ℝ) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹))
    refine ((hr.sub hA_sq_bound).add hlin2).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    have hsm : (dt ^ 2 / 2) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹) =
        dt ^ 2 • ((1 / 2 : ℝ) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹)) := by
      rw [smul_smul]; ring_nf
    rw [hsm, smul_sub]
    abel
  have hA_o1 : (fun dt : ℝ ↦ A dt - A₀) =O[𝓝[≠] (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
    have hinv_dt : (fun dt : ℝ ↦ dt⁻¹) =O[𝓝[≠] (0 : ℝ)] (fun dt : ℝ ↦ dt⁻¹) :=
      isBigO_refl (fun dt : ℝ ↦ dt⁻¹) (𝓝[≠] 0)
    refine (hinv_dt.smul (hdtA_o2.mono nhdsWithin_le_nhds)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
      simp only [smul_smul, inv_mul_cancel₀ hdt, one_smul]
    · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
      rw [smul_eq_mul]; field_simp [hdt]
  have hAsq_diff : (fun dt : ℝ ↦ (A dt) ^ 2 - A₀ ^ 2) =O[𝓝[≠] (0 : ℝ)] (fun dt : ℝ ↦ dt) := by
    have hA₀_bound : (fun _ : ℝ ↦ A₀) =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_iff.mpr ⟨‖A₀‖, Filter.Eventually.of_forall fun _ ↦ by simp⟩
    have ht1 := hA_o1.mul (hA_bound.mono nhdsWithin_le_nhds)
    have ht2 := hA₀_bound.mul hA_o1
    simp only [mul_one, one_mul] at ht1 ht2
    refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt; simp only [sq]; noncomm_ring
  have hdt2_Asq : (fun dt : ℝ ↦ (dt ^ 2 / 2) • ((A dt) ^ 2 - A₀ ^ 2)) =O[𝓝[≠] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    have hp := ((isBigO_refl (fun dt : ℝ ↦ dt ^ 2) (𝓝[≠] 0)).smul hAsq_diff).const_smul_left
      (1 / 2 : ℝ)
    refine hp.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ by ring)
    filter_upwards with dt
    simp only [Pi.smul_apply]; rw [smul_smul]; ring_nf
  have hdtA_o3 : (fun dt : ℝ ↦ dt • (A dt - (A₀ + dt • A₁))) =O[𝓝[≠] (0 : ℝ)]
      (fun dt : ℝ ↦ dt ^ 3) := by
    refine ((hQ_rhs.mono nhdsWithin_le_nhds).sub hdt2_Asq).congr' ?_ EventuallyEq.rfl
    filter_upwards with dt
    have hsplit_conj : (dt ^ 2 / 2) • (R₀ * (X ^ 2 + (θ * X - X * θ)) * R₀⁻¹) =
        (dt ^ 2 / 2) • A₀ ^ 2 + dt • (dt • A₁) := by
      rw [hA₀_sq]
      simp only [A₁]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hsplit_conj]
    simp only [smul_sub, smul_add]
    abel
  have hinv_dt : (fun dt : ℝ ↦ dt⁻¹) =O[𝓝[≠] (0 : ℝ)] (fun dt : ℝ ↦ dt⁻¹) :=
    isBigO_refl (fun dt : ℝ ↦ dt⁻¹) (𝓝[≠] 0)
  refine (hinv_dt.smul hdtA_o3).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    simp only [smul_smul, inv_mul_cancel₀ hdt, one_smul, A₀, A₁]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · filter_upwards [self_mem_nhdsWithin] with dt (hdt : dt ≠ 0)
    rw [smul_eq_mul]; field_simp [hdt]

end ItoDiscretization

end Papers.arxiv_2203_00478
