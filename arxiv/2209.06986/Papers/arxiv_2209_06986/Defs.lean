module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.Flow

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Core Definitions and Conjugation for 3D Nilpotent Polynomial Vector Fields

This file defines the family of real $3$-dimensional nilpotent polynomial vector fields studied in
Castañeda and Rebollo-Perdomo (`arXiv:2209.06986`), together with the polynomial automorphism
$\Psi$ of Section 2, the conjugated discrete and continuous dynamical systems, polynomial first
integrals, functional independence, escape to infinity along maximal integral curves, and
isochronous periodic surfaces (Definition 4.1).
-/

namespace Papers.arxiv_2209_06986

open Polynomial Filter Topology MeasureTheory Set
open scoped Manifold

public section

noncomputable section

/-- A real $3$-dimensional nilpotent polynomial vector field of the form (1)–(3) in
`arXiv:2209.06986`:
`F₁(x, y) = P₁(y + A₁(x))`,
`F₂(x, y, z) = P₂(z + A₂(x) / (d₂ p_{d₂})) - A₁'(x) F₁(x, y)`,
`F₃(x, y) = -(1 / (d₂ p_{d₂})) [-(1/2) A₁''(x) F₁(x, y)² + A₂'(x) F₁(x, y)] + A₃`,
with `dᵢ = deg Pᵢ ≥ 1`, `A₁(x) = a₁₀ + a₁₁ x + a₁₂ x²`, `A₂(x) = a₂₀ + a₂₁ x`, and
`d₂ > 1 → a₁₂ = 0`. -/
structure NilpotentVectorField where
  /-- Univariate polynomial `P₁ ∈ ℝ[s]`. -/
  P₁ : Polynomial ℝ
  /-- Univariate polynomial `P₂ ∈ ℝ[s]`. -/
  P₂ : Polynomial ℝ
  /-- Condition `d₁ := deg P₁ ≥ 1`. -/
  hP₁ : 1 ≤ P₁.natDegree
  /-- Condition `d₂ := deg P₂ ≥ 1`. -/
  hP₂ : 1 ≤ P₂.natDegree
  /-- Constant coefficient of `A₁`. -/
  a₁₀ : ℝ
  /-- Linear coefficient of `A₁`. -/
  a₁₁ : ℝ
  /-- Quadratic coefficient of `A₁`. -/
  a₁₂ : ℝ
  /-- Constant coefficient of `A₂`. -/
  a₂₀ : ℝ
  /-- Linear coefficient of `A₂`. -/
  a₂₁ : ℝ
  /-- Constant term `A₃ ∈ ℝ`. -/
  A₃ : ℝ
  /-- Nilpotency compatibility condition: if `deg P₂ > 1`, then `A₁'' ≡ 0` (i.e. `a₁₂ = 0`). -/
  hd₂ : 1 < P₂.natDegree → a₁₂ = 0

namespace NilpotentVectorField

variable (S : NilpotentVectorField)

/-- Degree `d₁ = deg P₁`. -/
def d₁ : ℕ := S.P₁.natDegree

/-- Degree `d₂ = deg P₂`. -/
def d₂ : ℕ := S.P₂.natDegree

/-- Leading coefficient `p_{d₁}` of `P₁`. -/
def p₁ : ℝ := S.P₁.leadingCoeff

/-- Leading coefficient `p_{d₂}` of `P₂`. -/
def p₂ : ℝ := S.P₂.leadingCoeff

/-- The scaling factor `d₂ * p_{d₂}` appearing in (2). -/
def denom : ℝ := (S.d₂ : ℝ) * S.p₂

/-- The polynomial `A₁(x) = a₁₀ + a₁₁ x + a₁₂ x²`. -/
def A₁ : Polynomial ℝ := C S.a₁₀ + C S.a₁₁ * X + C S.a₁₂ * X ^ 2

/-- The polynomial `A₂(x) = a₂₀ + a₂₁ x`. -/
def A₂ : Polynomial ℝ := C S.a₂₀ + C S.a₂₁ * X

/-- Bifurcation parameter `μ = A₃ a₁₂ p_{d₂} p_{d₁}²` from Proposition 1.3(2). -/
def mu : ℝ := S.A₃ * S.a₁₂ * S.p₂ * S.p₁ ^ 2

@[simp] theorem d₁_eq : S.d₁ = S.P₁.natDegree := by unfold d₁; rfl
@[simp] theorem d₂_eq : S.d₂ = S.P₂.natDegree := by unfold d₂; rfl
@[simp] theorem p₁_eq : S.p₁ = S.P₁.leadingCoeff := by unfold p₁; rfl
@[simp] theorem p₂_eq : S.p₂ = S.P₂.leadingCoeff := by unfold p₂; rfl
@[simp] theorem denom_eq : S.denom = (S.d₂ : ℝ) * S.p₂ := by unfold denom; rfl
@[simp] theorem mu_eq : S.mu = S.A₃ * S.a₁₂ * S.p₂ * S.p₁ ^ 2 := by unfold mu; rfl

theorem A₁_def : S.A₁ = C S.a₁₀ + C S.a₁₁ * X + C S.a₁₂ * X ^ 2 := by unfold A₁; rfl
theorem A₂_def : S.A₂ = C S.a₂₀ + C S.a₂₁ * X := by unfold A₂; rfl

@[simp] theorem eval_A₁ (x : ℝ) : S.A₁.eval x = S.a₁₀ + S.a₁₁ * x + S.a₁₂ * x ^ 2 := by
  simp [A₁]

@[simp] theorem eval_A₂ (x : ℝ) : S.A₂.eval x = S.a₂₀ + S.a₂₁ * x := by
  simp [A₂]

theorem derivative_A₁ : Polynomial.derivative S.A₁ = C S.a₁₁ + C (2 * S.a₁₂) * X := by
  simp [A₁, derivative_add, derivative_mul, derivative_C, derivative_X, map_mul,
    Polynomial.C_ofNat]
  ring

@[simp] theorem eval_derivative_A₁ (x : ℝ) :
    (Polynomial.derivative S.A₁).eval x = S.a₁₁ + 2 * S.a₁₂ * x := by
  rw [derivative_A₁]
  simp

theorem second_derivative_A₁ :
    Polynomial.derivative (Polynomial.derivative S.A₁) = C (2 * S.a₁₂) := by
  rw [derivative_A₁]
  simp [derivative_add, derivative_mul, derivative_C, derivative_X]

@[simp] theorem eval_second_derivative_A₁ (x : ℝ) :
    (Polynomial.derivative (Polynomial.derivative S.A₁)).eval x = 2 * S.a₁₂ := by
  rw [second_derivative_A₁]
  simp

theorem derivative_A₂ : Polynomial.derivative S.A₂ = C S.a₂₁ := by
  simp [A₂, derivative_add, derivative_mul, derivative_C, derivative_X]

@[simp] theorem eval_derivative_A₂ (x : ℝ) :
    (Polynomial.derivative S.A₂).eval x = S.a₂₁ := by
  rw [derivative_A₂]
  simp

theorem P₁_ne_zero : S.P₁ ≠ 0 := by
  intro h
  have := S.hP₁
  simp [h] at this

theorem P₂_ne_zero : S.P₂ ≠ 0 := by
  intro h
  have := S.hP₂
  simp [h] at this

theorem p₁_ne_zero : S.p₁ ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr S.P₁_ne_zero

theorem p₂_ne_zero : S.p₂ ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr S.P₂_ne_zero

theorem d₁_pos : 0 < S.d₁ := lt_of_lt_of_le Nat.zero_lt_one S.hP₁
theorem d₂_pos : 0 < S.d₂ := lt_of_lt_of_le Nat.zero_lt_one S.hP₂

theorem denom_ne_zero : S.denom ≠ 0 := by
  rw [denom_eq]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt S.d₂_pos)) S.p₂_ne_zero

theorem coeff_A₁_two : S.A₁.coeff 2 = S.a₁₂ := by
  simp [A₁]

theorem coeff_A₁_one : S.A₁.coeff 1 = S.a₁₁ := by
  simp [A₁, coeff_C]

theorem natDegree_A₁_le_two : S.A₁.natDegree ≤ 2 := by
  rw [A₁_def]
  compute_degree!

theorem natDegree_A₁_eq_two_iff : S.A₁.natDegree = 2 ↔ S.a₁₂ ≠ 0 := by
  constructor
  · intro h ha
    have hle : S.A₁.natDegree ≤ 1 := by
      rw [A₁_def, ha, map_zero, zero_mul, add_zero]
      compute_degree!
    omega
  · intro ha
    apply le_antisymm S.natDegree_A₁_le_two
    apply Polynomial.le_natDegree_of_ne_zero
    rwa [S.coeff_A₁_two]

theorem natDegree_A₁_le_one_iff : S.A₁.natDegree ≤ 1 ↔ S.a₁₂ = 0 := by
  constructor
  · intro h
    by_contra ha
    have := S.natDegree_A₁_eq_two_iff.mpr ha
    omega
  · intro ha
    rw [A₁_def, ha, map_zero, zero_mul, add_zero]
    compute_degree!

theorem a₁₂_eq_zero_of_natDegree_A₁_eq_one (h : S.A₁.natDegree = 1) : S.a₁₂ = 0 :=
  S.natDegree_A₁_le_one_iff.mp (le_of_eq h)

theorem d₂_eq_one_of_a₁₂_ne_zero (h : S.a₁₂ ≠ 0) : S.d₂ = 1 := by
  have h1 : 1 ≤ S.P₂.natDegree := S.hP₂
  by_contra hne
  exact h (S.hd₂ (lt_of_le_of_ne h1 (Ne.symm hne)))

/-- First component `F₁(x, y) = P₁(y + A₁(x))` of the vector field (2). -/
def F₁ (x y : ℝ) : ℝ := S.P₁.eval (y + S.A₁.eval x)

/-- Second component `F₂(x, y, z) = P₂(z + A₂(x)/(d₂ p_{d₂})) - A₁'(x) F₁(x, y)`. -/
def F₂ (x y z : ℝ) : ℝ :=
  S.P₂.eval (z + S.A₂.eval x / S.denom) - (Polynomial.derivative S.A₁).eval x * S.F₁ x y

/-- Third component `F₃(x, y)` of the vector field (2):
`-(1/(d₂ p_{d₂})) [-(1/2) A₁''(x) F₁(x, y)² + A₂'(x) F₁(x, y)] + A₃`. -/
def F₃ (x y : ℝ) : ℝ :=
  -(1 / S.denom) * (-(1 / 2 : ℝ) * (Polynomial.derivative (Polynomial.derivative S.A₁)).eval x *
    (S.F₁ x y) ^ 2 + (Polynomial.derivative S.A₂).eval x * S.F₁ x y) + S.A₃

/-- The 3D nilpotent polynomial vector field `F : ℝ³ → ℝ³` of equation (2). -/
def F (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![S.F₁ (p 0) (p 1), S.F₂ (p 0) (p 1) (p 2), S.F₃ (p 0) (p 1)]

@[simp] theorem F_apply_zero (p : Fin 3 → ℝ) : S.F p 0 = S.F₁ (p 0) (p 1) := by unfold F; rfl
@[simp] theorem F_apply_one (p : Fin 3 → ℝ) : S.F p 1 = S.F₂ (p 0) (p 1) (p 2) := by unfold F; rfl
@[simp] theorem F_apply_two (p : Fin 3 → ℝ) : S.F p 2 = S.F₃ (p 0) (p 1) := by unfold F; rfl

theorem F₁_def (x y : ℝ) : S.F₁ x y = S.P₁.eval (y + (S.a₁₀ + S.a₁₁ * x + S.a₁₂ * x ^ 2)) := by
  simp [F₁]

theorem F₂_def (x y z : ℝ) :
    S.F₂ x y z = S.P₂.eval (z + (S.a₂₀ + S.a₂₁ * x) / S.denom) -
      (S.a₁₁ + 2 * S.a₁₂ * x) * S.F₁ x y := by
  simp [F₂]

theorem F₃_def (x y : ℝ) :
    S.F₃ x y = S.a₁₂ / S.denom * (S.F₁ x y) ^ 2 - S.a₂₁ / S.denom * S.F₁ x y + S.A₃ := by
  simp only [F₃, eval_second_derivative_A₁, eval_derivative_A₂]
  ring

/-- Polynomial automorphism `Ψ(u, v, w) = (u, v - A₁(u), w - A₂(u)/(d₂ p_{d₂}))` of (6). -/
def Psi (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0, q 1 - S.A₁.eval (q 0), q 2 - S.A₂.eval (q 0) / S.denom]

/-- Inverse polynomial automorphism `Ψ⁻¹(x, y, z)` of (7):
`(x, y + A₁(x), z + A₂(x)/(d₂ p_{d₂}))`. -/
def PsiInv (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 1 + S.A₁.eval (p 0), p 2 + S.A₂.eval (p 0) / S.denom]

@[simp] theorem Psi_apply_zero (q : Fin 3 → ℝ) : S.Psi q 0 = q 0 := by unfold Psi; rfl
@[simp] theorem Psi_apply_one (q : Fin 3 → ℝ) : S.Psi q 1 = q 1 - S.A₁.eval (q 0) := by
  unfold Psi; rfl
@[simp] theorem Psi_apply_two (q : Fin 3 → ℝ) : S.Psi q 2 = q 2 - S.A₂.eval (q 0) / S.denom := by
  unfold Psi; rfl

@[simp] theorem PsiInv_apply_zero (p : Fin 3 → ℝ) : S.PsiInv p 0 = p 0 := by unfold PsiInv; rfl
@[simp] theorem PsiInv_apply_one (p : Fin 3 → ℝ) : S.PsiInv p 1 = p 1 + S.A₁.eval (p 0) := by
  unfold PsiInv; rfl
@[simp] theorem PsiInv_apply_two (p : Fin 3 → ℝ) :
    S.PsiInv p 2 = p 2 + S.A₂.eval (p 0) / S.denom := by unfold PsiInv; rfl

@[simp] theorem Psi_PsiInv (p : Fin 3 → ℝ) : S.Psi (S.PsiInv p) = p := by
  ext i
  fin_cases i <;> simp [Psi, PsiInv]

@[simp] theorem PsiInv_Psi (q : Fin 3 → ℝ) : S.PsiInv (S.Psi q) = q := by
  ext i
  fin_cases i <;> simp [Psi, PsiInv]

private theorem contDiff_poly_eval {n : WithTop ℕ∞} (P : Polynomial ℝ) :
    ContDiff ℝ n (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow k)

theorem continuous_Psi : Continuous S.Psi := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 1).sub
      (((contDiff_poly_eval (n := 0) S.A₁).continuous).comp (continuous_apply 0))
  · exact (continuous_apply 2).sub
      ((((contDiff_poly_eval (n := 0) S.A₂).continuous).comp (continuous_apply 0)).div_const
        S.denom)

theorem continuous_PsiInv : Continuous S.PsiInv := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact (continuous_apply 1).add
      (((contDiff_poly_eval (n := 0) S.A₁).continuous).comp (continuous_apply 0))
  · exact (continuous_apply 2).add
      ((((contDiff_poly_eval (n := 0) S.A₂).continuous).comp (continuous_apply 0)).div_const
        S.denom)

/-- `Ψ` as a homeomorphism of `ℝ³`. -/
def PsiHomeomorph : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := S.Psi
  invFun := S.PsiInv
  left_inv := S.PsiInv_Psi
  right_inv := S.Psi_PsiInv
  continuous_toFun := S.continuous_Psi
  continuous_invFun := S.continuous_PsiInv

@[simp] theorem PsiHomeomorph_apply (q : Fin 3 → ℝ) : S.PsiHomeomorph q = S.Psi q := by
  unfold PsiHomeomorph; rfl
@[simp] theorem PsiHomeomorph_symm_apply (p : Fin 3 → ℝ) :
    S.PsiHomeomorph.symm p = S.PsiInv p := by unfold PsiHomeomorph; rfl

/-- Conjugated discrete map `G = Ψ⁻¹ ∘ F ∘ Ψ` of equation (8). -/
def G (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![S.P₁.eval (q 1),
    S.P₂.eval (q 2) + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) - 2 * q 0) + S.a₁₀,
    S.a₁₂ / S.denom * (S.P₁.eval (q 1)) ^ 2 + S.A₃ + S.a₂₀ / S.denom]

@[simp] theorem G_apply_zero (q : Fin 3 → ℝ) : S.G q 0 = S.P₁.eval (q 1) := by unfold G; rfl
@[simp] theorem G_apply_one (q : Fin 3 → ℝ) :
    S.G q 1 = S.P₂.eval (q 2) + S.a₁₂ * S.P₁.eval (q 1) * (S.P₁.eval (q 1) - 2 * q 0) +
      S.a₁₀ := by unfold G; rfl
@[simp] theorem G_apply_two (q : Fin 3 → ℝ) :
    S.G q 2 = S.a₁₂ / S.denom * (S.P₁.eval (q 1)) ^ 2 + S.A₃ + S.a₂₀ / S.denom := by
  unfold G; rfl

/-- Section 2 discrete conjugacy: `Ψ⁻¹ ∘ F ∘ Ψ = G`. -/
theorem PsiInv_comp_F_comp_Psi (q : Fin 3 → ℝ) : S.PsiInv (S.F (S.Psi q)) = S.G q := by
  ext i
  fin_cases i
  · change S.PsiInv (S.F (S.Psi q)) 0 = S.G q 0
    simp [F₁]
  · change S.PsiInv (S.F (S.Psi q)) 1 = S.G q 1
    simp only [PsiInv_apply_one, F_apply_one, F_apply_zero, Psi_apply_zero, Psi_apply_one,
      Psi_apply_two, F₂_def, F₁, eval_A₁, eval_A₂, G_apply_one]
    have hsub : q 1 - (S.a₁₀ + S.a₁₁ * q 0 + S.a₁₂ * q 0 ^ 2) +
        (S.a₁₀ + S.a₁₁ * q 0 + S.a₁₂ * q 0 ^ 2) = q 1 := by ring
    have hsub2 : q 2 - (S.a₂₀ + S.a₂₁ * q 0) / S.denom +
        (S.a₂₀ + S.a₂₁ * q 0) / S.denom = q 2 := by ring
    rw [hsub, hsub2]
    ring
  · change S.PsiInv (S.F (S.Psi q)) 2 = S.G q 2
    simp only [PsiInv_apply_two, F_apply_two, F_apply_zero, Psi_apply_zero, Psi_apply_one,
      F₃_def, F₁, eval_A₁, eval_A₂, G_apply_two]
    have hsub : q 1 - (S.a₁₀ + S.a₁₁ * q 0 + S.a₁₂ * q 0 ^ 2) +
        (S.a₁₀ + S.a₁₁ * q 0 + S.a₁₂ * q 0 ^ 2) = q 1 := by ring
    rw [hsub]
    ring

/-- Conjugacy of iterates: `F^[n] (Ψ q) = Ψ (G^[n] q)`. -/
theorem iterate_F_Psi (n : ℕ) (q : Fin 3 → ℝ) : S.F^[n] (S.Psi q) = S.Psi (S.G^[n] q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : S.F (S.Psi q) = S.Psi (S.G q) := by
      rw [← S.PsiInv_comp_F_comp_Psi q, S.Psi_PsiInv]
    rw [hstep, ih]

/-- Conjugacy of iterates in inverse form: `G^[n] (Ψ⁻¹ p) = Ψ⁻¹ (F^[n] p)`. -/
theorem iterate_G_PsiInv (n : ℕ) (p : Fin 3 → ℝ) :
    S.G^[n] (S.PsiInv p) = S.PsiInv (S.F^[n] p) := by
  have h := S.iterate_F_Psi n (S.PsiInv p)
  rw [S.Psi_PsiInv] at h
  rw [h, S.PsiInv_Psi]

/-- Conjugated continuous vector field `Ftilde(u, v, w) = (P₁(v), P₂(w), (a₁₂/(d₂ p₂)) P₁(v)² + A₃)`
of equation (9). -/
def Ftilde (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![S.P₁.eval (q 1), S.P₂.eval (q 2), S.a₁₂ / S.denom * (S.P₁.eval (q 1)) ^ 2 + S.A₃]

@[simp] theorem Ftilde_apply_zero (q : Fin 3 → ℝ) : S.Ftilde q 0 = S.P₁.eval (q 1) := by
  unfold Ftilde; rfl
@[simp] theorem Ftilde_apply_one (q : Fin 3 → ℝ) : S.Ftilde q 1 = S.P₂.eval (q 2) := by
  unfold Ftilde; rfl
@[simp] theorem Ftilde_apply_two (q : Fin 3 → ℝ) :
    S.Ftilde q 2 = S.a₁₂ / S.denom * (S.P₁.eval (q 1)) ^ 2 + S.A₃ := by
  unfold Ftilde; rfl

theorem contDiff_F {n : WithTop ℕ∞} : ContDiff ℝ n S.F := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · change ContDiff ℝ n (fun p : Fin 3 → ℝ => S.P₁.eval (p 1 + S.A₁.eval (p 0)))
    exact (contDiff_poly_eval S.P₁).comp
      ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).add
        ((contDiff_poly_eval S.A₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)))
  · change ContDiff ℝ n (fun p : Fin 3 → ℝ =>
      S.P₂.eval (p 2 + S.A₂.eval (p 0) / S.denom) -
      (Polynomial.derivative S.A₁).eval (p 0) * S.P₁.eval (p 1 + S.A₁.eval (p 0)))
    exact ((contDiff_poly_eval S.P₂).comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).add
      (((contDiff_poly_eval S.A₂).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).div_const
        S.denom))).sub
      (((contDiff_poly_eval (Polynomial.derivative S.A₁)).comp
          (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).mul
        ((contDiff_poly_eval S.P₁).comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).add
          ((contDiff_poly_eval S.A₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)))))
  · change ContDiff ℝ n (fun p : Fin 3 → ℝ => S.F₃ (p 0) (p 1))
    have hF1 : ContDiff ℝ n (fun p : Fin 3 → ℝ => S.F₁ (p 0) (p 1)) :=
      (contDiff_poly_eval S.P₁).comp ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).add
        ((contDiff_poly_eval S.A₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)))
    have hEq : (fun p : Fin 3 → ℝ => S.F₃ (p 0) (p 1)) =
        fun p => S.a₁₂ / S.denom * (S.F₁ (p 0) (p 1)) ^ 2 -
          S.a₂₁ / S.denom * S.F₁ (p 0) (p 1) + S.A₃ := by
      funext p; exact S.F₃_def (p 0) (p 1)
    rw [hEq]
    exact (((contDiff_const.mul (hF1.pow 2)).sub (contDiff_const.mul hF1)).add contDiff_const)

theorem contDiff_Ftilde {n : WithTop ℕ∞} : ContDiff ℝ n S.Ftilde := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiff_poly_eval S.P₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)
  · exact (contDiff_poly_eval S.P₂).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)
  · exact (contDiff_const.mul
      (((contDiff_poly_eval S.P₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).pow 2)).add
      contDiff_const

theorem contDiff_Psi {n : WithTop ℕ∞} : ContDiff ℝ n S.Psi := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).sub
      ((contDiff_poly_eval S.A₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0))
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).sub
      (((contDiff_poly_eval S.A₂).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).div_const
        S.denom)

theorem contDiff_PsiInv {n : WithTop ℕ∞} : ContDiff ℝ n S.PsiInv := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).add
      ((contDiff_poly_eval S.A₁).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0))
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).add
      (((contDiff_poly_eval S.A₂).comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).div_const
        S.denom)

/-- Section 2 ODE conjugacy: `γ` solves `γ' = F(γ)` implies `Ψ⁻¹ ∘ γ` solves
`(Ψ⁻¹ ∘ γ)' = Ftilde(Ψ⁻¹ ∘ γ)`. -/
theorem hasDerivAt_PsiInv_comp {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (S.F (γ t)) t) :
    HasDerivAt (fun s => S.PsiInv (γ s)) (S.Ftilde (S.PsiInv (γ t))) t := by
  rw [hasDerivAt_pi] at hγ ⊢
  intro i
  have h0 : HasDerivAt (fun s => γ s 0) (S.F₁ (γ t 0) (γ t 1)) t := hγ 0
  have h1 : HasDerivAt (fun s => γ s 1) (S.F₂ (γ t 0) (γ t 1) (γ t 2)) t := hγ 1
  have h2 : HasDerivAt (fun s => γ s 2) (S.F₃ (γ t 0) (γ t 1)) t := hγ 2
  fin_cases i
  · change HasDerivAt (fun s => S.PsiInv (γ s) 0) (S.Ftilde (S.PsiInv (γ t)) 0) t
    simpa [PsiInv, Ftilde, F₁] using h0
  · change HasDerivAt (fun s => γ s 1 + S.A₁.eval (γ s 0)) (S.Ftilde (S.PsiInv (γ t)) 1) t
    have hA1 : HasDerivAt (fun s => S.A₁.eval (γ s 0))
        ((Polynomial.derivative S.A₁).eval (γ t 0) * S.F₁ (γ t 0) (γ t 1)) t := by
      simpa [Function.comp_def] using (S.A₁.hasDerivAt (γ t 0)).comp t h0
    have hsum : HasDerivAt (fun s => γ s 1 + S.A₁.eval (γ s 0))
        (S.F₂ (γ t 0) (γ t 1) (γ t 2) +
          (Polynomial.derivative S.A₁).eval (γ t 0) * S.F₁ (γ t 0) (γ t 1)) t :=
      h1.add hA1
    have hval : S.F₂ (γ t 0) (γ t 1) (γ t 2) +
        (Polynomial.derivative S.A₁).eval (γ t 0) * S.F₁ (γ t 0) (γ t 1) =
        S.Ftilde (S.PsiInv (γ t)) 1 := by
      simp [F₂, Ftilde, PsiInv]
    rwa [hval] at hsum
  · change HasDerivAt (fun s => γ s 2 + S.A₂.eval (γ s 0) / S.denom)
      (S.Ftilde (S.PsiInv (γ t)) 2) t
    have hA2 : HasDerivAt (fun s => S.A₂.eval (γ s 0) / S.denom)
        ((Polynomial.derivative S.A₂).eval (γ t 0) * S.F₁ (γ t 0) (γ t 1) / S.denom) t := by
      simpa [Function.comp_def] using ((S.A₂.hasDerivAt (γ t 0)).comp t h0).div_const S.denom
    have hsum : HasDerivAt (fun s => γ s 2 + S.A₂.eval (γ s 0) / S.denom)
        (S.F₃ (γ t 0) (γ t 1) +
          (Polynomial.derivative S.A₂).eval (γ t 0) * S.F₁ (γ t 0) (γ t 1) / S.denom) t :=
      h2.add hA2
    have hval : S.F₃ (γ t 0) (γ t 1) +
        (Polynomial.derivative S.A₂).eval (γ t 0) * S.F₁ (γ t 0) (γ t 1) / S.denom =
        S.Ftilde (S.PsiInv (γ t)) 2 := by
      simp only [Ftilde_apply_two, PsiInv_apply_one, F₃_def, F₁, eval_derivative_A₂]
      ring
    rwa [hval] at hsum

/-- Inverse direction of Section 2 ODE conjugacy: `η` solves `η' = Ftilde(η)` implies `Ψ ∘ η` solves
`(Ψ ∘ η)' = F(Ψ ∘ η)`. -/
theorem hasDerivAt_Psi_comp {η : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hη : HasDerivAt η (S.Ftilde (η t)) t) :
    HasDerivAt (fun s => S.Psi (η s)) (S.F (S.Psi (η t))) t := by
  rw [hasDerivAt_pi] at hη ⊢
  intro i
  have h0 : HasDerivAt (fun s => η s 0) (S.P₁.eval (η t 1)) t := hη 0
  have h1 : HasDerivAt (fun s => η s 1) (S.P₂.eval (η t 2)) t := hη 1
  have h2 : HasDerivAt (fun s => η s 2)
      (S.a₁₂ / S.denom * (S.P₁.eval (η t 1)) ^ 2 + S.A₃) t := hη 2
  have hF1 : S.F₁ (S.Psi (η t) 0) (S.Psi (η t) 1) = S.P₁.eval (η t 1) := by
    simp [F₁, Psi]
  fin_cases i
  · change HasDerivAt (fun s => η s 0) (S.F (S.Psi (η t)) 0) t
    rw [F_apply_zero, hF1]
    exact h0
  · change HasDerivAt (fun s => η s 1 - S.A₁.eval (η s 0)) (S.F (S.Psi (η t)) 1) t
    have hA1 : HasDerivAt (fun s => S.A₁.eval (η s 0))
        ((Polynomial.derivative S.A₁).eval (η t 0) * S.P₁.eval (η t 1)) t := by
      simpa [Function.comp_def] using (S.A₁.hasDerivAt (η t 0)).comp t h0
    have hsub : HasDerivAt (fun s => η s 1 - S.A₁.eval (η s 0))
        (S.P₂.eval (η t 2) - (Polynomial.derivative S.A₁).eval (η t 0) * S.P₁.eval (η t 1)) t :=
      h1.sub hA1
    have hval : S.P₂.eval (η t 2) -
        (Polynomial.derivative S.A₁).eval (η t 0) * S.P₁.eval (η t 1) =
        S.F (S.Psi (η t)) 1 := by
      rw [F_apply_one, F₂, hF1]
      simp [Psi]
    rwa [hval] at hsub
  · change HasDerivAt (fun s => η s 2 - S.A₂.eval (η s 0) / S.denom) (S.F (S.Psi (η t)) 2) t
    have hA2 : HasDerivAt (fun s => S.A₂.eval (η s 0) / S.denom)
        ((Polynomial.derivative S.A₂).eval (η t 0) * S.P₁.eval (η t 1) / S.denom) t := by
      simpa [Function.comp_def] using ((S.A₂.hasDerivAt (η t 0)).comp t h0).div_const S.denom
    have hsub : HasDerivAt (fun s => η s 2 - S.A₂.eval (η s 0) / S.denom)
        (S.a₁₂ / S.denom * (S.P₁.eval (η t 1)) ^ 2 + S.A₃ -
          (Polynomial.derivative S.A₂).eval (η t 0) * S.P₁.eval (η t 1) / S.denom) t :=
      h2.sub hA2
    have hval : S.a₁₂ / S.denom * (S.P₁.eval (η t 1)) ^ 2 + S.A₃ -
        (Polynomial.derivative S.A₂).eval (η t 0) * S.P₁.eval (η t 1) / S.denom =
        S.F (S.Psi (η t)) 2 := by
      rw [F_apply_two, F₃_def, hF1, eval_derivative_A₂]
      ring
    rwa [hval] at hsub

end NilpotentVectorField

/-! ### Continuous Dynamics, Maximal Integral Curves, Integrability, and Periodic Surfaces -/

/-- A `C^1` vector field on `ℝ³` satisfies the manifold `CMDiff 1` condition on the tangent
bundle of `Fin 3 → ℝ`. -/
theorem cmdiff_tangentBundle_of_contDiff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hv : ContDiff ℝ 1 v) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ)).tangent 1
      (fun y : Fin 3 → ℝ => (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) := by
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ?_⟩
  · have hcont : Continuous (fun y : Fin 3 → ℝ =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℝ)).symm (y, v y)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℝ)).symm.continuous.comp
        (continuous_id.prodMk hv.continuous)
    exact hcont
  · have hcd : ContDiff ℝ 1 (fun z : Fin 3 → ℝ => (z, v z)) := contDiff_id.prodMk hv
    exact hcd.contDiffOn.congr fun z _ => by
      simp [extChartAt, tangentBundle_model_space_chartAt, Bundle.TotalSpace.toProd]; rfl

/-- Equivalence between `IsMIntegralCurveOn` on `ℝ³` (over an open set) and pointwise
`HasDerivAt`. -/
theorem isMIntegralCurveOn_iff_hasDerivAt {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (hs : IsOpen s) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) γ
        (fun y => (v y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) s ↔
      ∀ t ∈ s, HasDerivAt γ (v (γ t)) t := by
  let vf : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := v
  change IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) γ vf s ↔ _
  rw [TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn]
  constructor
  · intro h t ht
    exact (h t ht).hasDerivAt (hs.mem_nhds ht)
  · intro h t ht
    exact (h t ht).hasDerivWithinAt

/-- Equivalence between global `IsMIntegralCurve` on `ℝ³` and `∀ t, HasDerivAt γ (v (γ t)) t`. -/
theorem isMIntegralCurve_iff_hasDerivAt {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ → Fin 3 → ℝ} :
    IsMIntegralCurve (I := 𝓘(ℝ, Fin 3 → ℝ)) γ
        (fun y => (v y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) ↔
      ∀ t, HasDerivAt γ (v (γ t)) t := by
  let vf : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y := v
  change IsMIntegralCurve (I := 𝓘(ℝ, Fin 3 → ℝ)) γ vf ↔ _
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  exact (isMIntegralCurveOn_iff_hasDerivAt isOpen_univ).trans (by simp)

/-- Maximal existence interval of the trajectory of `v` starting at `p` at time `0`. -/
def maxInterval (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Set ℝ :=
  maximalIntegralCurveInterval (I := 𝓘(ℝ, Fin 3 → ℝ))
    (fun y => (v y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) p

/-- Maximal integral curve of `v` starting at `p` at time `0`. -/
def maxTrajectory (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : ℝ → Fin 3 → ℝ :=
  maximalIntegralCurve (I := 𝓘(ℝ, Fin 3 → ℝ))
    (fun y => (v y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) p

/-- A trajectory of `v` starting at `p` goes to infinity in forward time: as `t` approaches the
right endpoint of the maximal interval `maxInterval v p`, `‖maxTrajectory v p t‖ → +∞`. -/
def EscapesToInfinityForward (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Prop :=
  ∀ R : ℝ, ∃ T ∈ maxInterval v p, ∀ t ∈ maxInterval v p, T ≤ t → R ≤ ‖maxTrajectory v p t‖

/-- A trajectory of `v` starting at `p` goes to infinity in backward time: as `t` approaches the
left endpoint of the maximal interval `maxInterval v p`, `‖maxTrajectory v p t‖ → +∞`. -/
def EscapesToInfinityBackward (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Prop :=
  ∀ R : ℝ, ∃ T ∈ maxInterval v p, ∀ t ∈ maxInterval v p, t ≤ T → R ≤ ‖maxTrajectory v p t‖

/-- A trajectory escapes to infinity in both forward and backward time. -/
def EscapesToInfinityBoth (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Prop :=
  EscapesToInfinityForward v p ∧ EscapesToInfinityBackward v p

theorem isOpen_maxInterval (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    IsOpen (maxInterval v p) :=
  isOpen_maximalIntegralCurveInterval

theorem ordConnected_maxInterval (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    (maxInterval v p).OrdConnected :=
  ordConnected_maximalIntegralCurveInterval

theorem zero_mem_maxInterval {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hv : ContDiff ℝ 1 v)
    (p : Fin 3 → ℝ) : (0 : ℝ) ∈ maxInterval v p :=
  zero_mem_maximalIntegralCurveInterval
    (cmdiff_tangentBundle_of_contDiff hv).contMDiffAt

@[simp] theorem maxTrajectory_zero (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    maxTrajectory v p 0 = p :=
  maximalIntegralCurve_zero

theorem hasDerivAt_maxTrajectory {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hv : ContDiff ℝ 1 v)
    (p : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ maxInterval v p) :
    HasDerivAt (maxTrajectory v p) (v (maxTrajectory v p t)) t := by
  have hcurve := isMIntegralCurveOn_maximalIntegralCurve (I := 𝓘(ℝ, Fin 3 → ℝ)) (x := p)
    (cmdiff_tangentBundle_of_contDiff hv)
  exact ((isMIntegralCurveOn_iff_hasDerivAt (isOpen_maxInterval v p)).mp hcurve) t ht

theorem maxInterval_eq_univ_of_global {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {γ : ℝ → Fin 3 → ℝ}
    {p : Fin 3 → ℝ} (h0 : γ 0 = p) (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) :
    maxInterval v p = univ :=
  IsMIntegralCurve.maximalIntegralCurveInterval_eq_univ
    (isMIntegralCurve_iff_hasDerivAt.mpr hγ) h0

theorem maxTrajectory_eq_of_global {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hv : ContDiff ℝ 1 v)
    {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) (t : ℝ) :
    maxTrajectory v (γ 0) t = γ t :=
  IsMIntegralCurve.maximalIntegralCurve_eq
    (cmdiff_tangentBundle_of_contDiff hv) (isMIntegralCurve_iff_hasDerivAt.mpr hγ) t

/-- Forward finite-time blowup automatically implies `EscapesToInfinityForward`. -/
theorem escapesToInfinityForward_of_bddAbove {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hv : ContDiff ℝ 1 v) {p : Fin 3 → ℝ} (hbdd : BddAbove (maxInterval v p)) :
    EscapesToInfinityForward v p := by
  have hne : (maxInterval v p).Nonempty := ⟨0, zero_mem_maxInterval hv p⟩
  set b := sSup (maxInterval v p)
  have hLUB : IsLUB (maxInterval v p) b := isLUB_csSup hne hbdd
  intro R
  have hcomp : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) (max R 0)) :=
    isCompact_closedBall _ _
  have hev := eventually_notMem_nhdsLT_maximalIntegralCurve
    (cmdiff_tangentBundle_of_contDiff hv) hLUB hcomp
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hmem⟩
  obtain ⟨a, ha_lt, hb_pos, hIoo⟩ :=
    exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hLUB
  set T := max (b - ε / 2) ((a + b) / 2)
  have hTb : T < b := by
    apply max_lt
    · linarith
    · linarith
  have hTa : a < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hT_mem : T ∈ maxInterval v p := hIoo ⟨hTa, hTb⟩
  refine ⟨T, hT_mem, fun t ht hTt => ?_⟩
  have htb : t < b := by
    rcases lt_or_eq_of_le (hLUB.1 ht) with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_maxInterval v p) t ht
      have htδ : t + δ / 2 ∈ maxInterval v p :=
        hball (by simp [abs_of_pos hδ]; linarith)
      have := hLUB.1 htδ
      linarith
  have hdist : dist t b < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htb)]
    have h1 : b - ε / 2 ≤ T := le_max_left _ _
    linarith
  have hnot := hmem hdist htb
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact le_trans (le_max_left R 0) (le_of_lt hnot)

/-- Backward finite-time blowup automatically implies `EscapesToInfinityBackward`. -/
theorem escapesToInfinityBackward_of_bddBelow {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hv : ContDiff ℝ 1 v) {p : Fin 3 → ℝ} (hbdd : BddBelow (maxInterval v p)) :
    EscapesToInfinityBackward v p := by
  have hne : (maxInterval v p).Nonempty := ⟨0, zero_mem_maxInterval hv p⟩
  set a := sInf (maxInterval v p)
  have hGLB : IsGLB (maxInterval v p) a := isGLB_csInf hne hbdd
  intro R
  have hcomp : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) (max R 0)) :=
    isCompact_closedBall _ _
  have hev := eventually_notMem_nhdsGT_maximalIntegralCurve
    (cmdiff_tangentBundle_of_contDiff hv) hGLB hcomp
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hmem⟩
  obtain ⟨b, hb_pos, ha_neg, hIoo⟩ :=
    exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hGLB
  set T := min (a + ε / 2) ((a + b) / 2)
  have haT : a < T := by
    apply lt_min
    · linarith
    · linarith
  have hTb : T < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hT_mem : T ∈ maxInterval v p := hIoo ⟨haT, hTb⟩
  refine ⟨T, hT_mem, fun t ht htT => ?_⟩
  have hat : a < t := by
    rcases lt_or_eq_of_le (hGLB.1 ht) with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_maxInterval v p) t ht
      have htδ : t - δ / 2 ∈ maxInterval v p :=
        hball (by simp [abs_of_pos hδ]; linarith)
      have := hGLB.1 htδ
      linarith
  have hdist : dist t a < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)]
    have h1 : T ≤ a + ε / 2 := min_le_left _ _
    linarith
  have hnot := hmem hdist hat
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  exact le_trans (le_max_left R 0) (le_of_lt hnot)

/-- If the maximal interval is not bounded above, it contains `[0, ∞)`. -/
theorem Ici_zero_subset_maxInterval_of_not_bddAbove {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hv : ContDiff ℝ 1 v) {p : Fin 3 → ℝ} (h : ¬ BddAbove (maxInterval v p)) :
    Ici (0 : ℝ) ⊆ maxInterval v p := by
  intro t ht
  rw [not_bddAbove_iff] at h
  obtain ⟨s, hs, hts⟩ := h t
  exact (ordConnected_maxInterval v p).out (zero_mem_maxInterval hv p) hs ⟨ht, le_of_lt hts⟩

/-- If the maximal interval is not bounded below, it contains `(-∞, 0]`. -/
theorem Iic_zero_subset_maxInterval_of_not_bddBelow {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hv : ContDiff ℝ 1 v) {p : Fin 3 → ℝ} (h : ¬ BddBelow (maxInterval v p)) :
    Iic (0 : ℝ) ⊆ maxInterval v p := by
  intro t ht
  rw [not_bddBelow_iff] at h
  obtain ⟨s, hs, hst⟩ := h t
  exact (ordConnected_maxInterval v p).out hs (zero_mem_maxInterval hv p) ⟨le_of_lt hst, ht⟩

/-- Transfer of maximal integral curves under a `C^1` diffeomorphism conjugating `v` and `w`. -/
theorem maxInterval_eq_of_diffeo {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (v (Φ.symm (η t))) t)
    (p : Fin 3 → ℝ) :
    maxInterval w (Φ p) = maxInterval v p := by
  apply Set.Subset.antisymm
  · intro t ht
    obtain ⟨η, a, b, hη, hη0, h0, htab, _⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hη' := (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mp hη
    have hγ' : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) (fun s => Φ.symm (η s))
        (fun y => (v y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) (Ioo a b) :=
      (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mpr fun s hs => hΦinv η s (hη' s hs)
    have hγ0 : Φ.symm (η 0) = p := by rw [hη0]; exact Φ.symm_apply_apply p
    exact IsMIntegralCurveOn.subset_maximalIntegralCurveInterval hγ' h0 hγ0 htab
  · intro t ht
    obtain ⟨γ, a, b, hγ, hγ0, h0, htab, _⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
    have hγ' := (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mp hγ
    have hη' : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) (fun s => Φ (γ s))
        (fun y => (w y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) (Ioo a b) :=
      (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mpr fun s hs => hΦ γ s (hγ' s hs)
    have hη0 : Φ (γ 0) = Φ p := congrArg Φ hγ0
    exact IsMIntegralCurveOn.subset_maximalIntegralCurveInterval hη' h0 hη0 htab

/-- Transfer of maximal trajectory values under a conjugating `C^1` diffeomorphism. -/
theorem maxTrajectory_comp_of_diffeo {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (w (Φ (γ t))) t)
    (p : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ maxInterval v p) :
    Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) t := by
  obtain ⟨γ, a, b, hγ, hγ0, h0, htab, hval⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hγ' := (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mp hγ
  have hη : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) (fun s => Φ (γ s))
      (fun y => (w y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) (Ioo a b) :=
    (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mpr fun s hs => hΦ γ s (hγ' s hs)
  have hη0 : Φ (γ 0) = Φ p := congrArg Φ hγ0
  have heq := IsMIntegralCurveOn.eqOn_maximalIntegralCurve
    (cmdiff_tangentBundle_of_contDiff hw) hη h0 hη0 htab
  unfold maxTrajectory
  rw [hval, heq]

/-- Forward transfer of maximal interval membership under a time-scaled `C^1` diffeomorphism. -/
private theorem mem_maxInterval_of_timeScaled_diffeo {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : α ≠ 0)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (p : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ maxInterval v p) :
    α * t ∈ maxInterval w (Φ p) := by
  obtain ⟨γ, a, b, hγ, hγ0, h0, htab, _⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hγ' := (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mp hγ
  set a' := min (α * a) (α * b)
  set b' := max (α * a) (α * b)
  have hdiv_mem : ∀ s ∈ Ioo a' b', s / α ∈ Ioo a b := fun s hs => by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have ha' : a' = α * b := min_eq_right (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * a := max_eq_left (by nlinarith [h0.1, h0.2])
      rw [ha', hb'] at hs
      exact ⟨(lt_div_iff_of_neg hneg).mpr (by linarith [hs.2]),
        (div_lt_iff_of_neg hneg).mpr (by linarith [hs.1])⟩
    · have ha' : a' = α * a := min_eq_left (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * b := max_eq_right (by nlinarith [h0.1, h0.2])
      rw [ha', hb'] at hs
      exact ⟨(lt_div_iff₀ hpos).mpr (by linarith [hs.1]),
        (div_lt_iff₀ hpos).mpr (by linarith [hs.2])⟩
  have hmul_mem : ∀ u ∈ Ioo a b, α * u ∈ Ioo a' b' := fun u hu => by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have ha' : a' = α * b := min_eq_right (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * a := max_eq_left (by nlinarith [h0.1, h0.2])
      rw [ha', hb']
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    · have ha' : a' = α * a := min_eq_left (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * b := max_eq_right (by nlinarith [h0.1, h0.2])
      rw [ha', hb']
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hη' : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) (fun s => Φ (γ (s / α)))
      (fun y => (w y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) (Ioo a' b') := by
    refine (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mpr fun s hs => ?_
    have h1 := hΦ γ (s / α) (hγ' (s / α) (hdiv_mem s hs))
    have h2 : HasDerivAt (fun u : ℝ => u / α) (1 / α) s := (hasDerivAt_id s).div_const α
    have hc := h1.scomp s h2
    have hsmul : α⁻¹ • (α • w (Φ (γ (s / α)))) = w (Φ (γ (s / α))) := by
      rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    simpa [Function.comp_def, one_div, hsmul] using hc
  have h0' : (0 : ℝ) ∈ Ioo a' b' := by simpa using hmul_mem 0 h0
  have hη0 : Φ (γ (0 / α)) = Φ p := by simp [hγ0]
  exact IsMIntegralCurveOn.subset_maximalIntegralCurveInterval hη' h0' hη0 (hmul_mem t htab)

/-- Transfer of maximal interval membership under a time-scaled `C^1` diffeomorphism. -/
theorem mem_maxInterval_iff_of_timeScaled_diffeo {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : α ≠ 0)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (α⁻¹ • v (Φ.symm (η t))) t)
    (p : Fin 3 → ℝ) (t : ℝ) :
    t ∈ maxInterval v p ↔ α * t ∈ maxInterval w (Φ p) := by
  constructor
  · exact mem_maxInterval_of_timeScaled_diffeo Φ hα hΦ p
  · intro ht
    have h1 := mem_maxInterval_of_timeScaled_diffeo Φ.symm (inv_ne_zero hα) hΦinv (Φ p) ht
    simpa [inv_mul_cancel_left₀ hα] using h1

/-- Transfer of maximal trajectory values under a time-scaled `C^1` diffeomorphism. -/
theorem maxTrajectory_comp_of_timeScaled_diffeo {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) {α : ℝ} (hα : α ≠ 0)
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (α • w (Φ (γ t))) t)
    (p : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ maxInterval v p) :
    Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) (α * t) := by
  obtain ⟨γ, a, b, hγ, hγ0, h0, htab, hval⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hγ' := (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mp hγ
  set a' := min (α * a) (α * b)
  set b' := max (α * a) (α * b)
  have hdiv_mem : ∀ s ∈ Ioo a' b', s / α ∈ Ioo a b := fun s hs => by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have ha' : a' = α * b := min_eq_right (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * a := max_eq_left (by nlinarith [h0.1, h0.2])
      rw [ha', hb'] at hs
      exact ⟨(lt_div_iff_of_neg hneg).mpr (by linarith [hs.2]),
        (div_lt_iff_of_neg hneg).mpr (by linarith [hs.1])⟩
    · have ha' : a' = α * a := min_eq_left (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * b := max_eq_right (by nlinarith [h0.1, h0.2])
      rw [ha', hb'] at hs
      exact ⟨(lt_div_iff₀ hpos).mpr (by linarith [hs.1]),
        (div_lt_iff₀ hpos).mpr (by linarith [hs.2])⟩
  have hmul_mem : ∀ u ∈ Ioo a b, α * u ∈ Ioo a' b' := fun u hu => by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have ha' : a' = α * b := min_eq_right (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * a := max_eq_left (by nlinarith [h0.1, h0.2])
      rw [ha', hb']
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    · have ha' : a' = α * a := min_eq_left (by nlinarith [h0.1, h0.2])
      have hb' : b' = α * b := max_eq_right (by nlinarith [h0.1, h0.2])
      rw [ha', hb']
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hη : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 3 → ℝ)) (fun s => Φ (γ (s / α)))
      (fun y => (w y : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y)) (Ioo a' b') := by
    refine (isMIntegralCurveOn_iff_hasDerivAt isOpen_Ioo).mpr fun s hs => ?_
    have h1 := hΦ γ (s / α) (hγ' (s / α) (hdiv_mem s hs))
    have h2 : HasDerivAt (fun u : ℝ => u / α) (1 / α) s := (hasDerivAt_id s).div_const α
    have hc := h1.scomp s h2
    have hsmul : α⁻¹ • (α • w (Φ (γ (s / α)))) = w (Φ (γ (s / α))) := by
      rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    simpa [Function.comp_def, one_div, hsmul] using hc
  have h0' : (0 : ℝ) ∈ Ioo a' b' := by simpa using hmul_mem 0 h0
  have hη0 : Φ (γ (0 / α)) = Φ p := by simp [hγ0]
  have heq := IsMIntegralCurveOn.eqOn_maximalIntegralCurve
    (cmdiff_tangentBundle_of_contDiff hw) hη h0' hη0 (hmul_mem t htab)
  unfold maxTrajectory
  rw [hval]
  simpa [mul_div_cancel_left₀ t hα] using heq.symm

/-- A homeomorphism of `ℝ³` preserves forward and backward escape to infinity. -/
theorem escapesToInfinityBoth_iff_of_diffeo {v w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hw : ContDiff ℝ 1 w)
    (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (hΦ : ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt γ (v (γ t)) t → HasDerivAt (fun s => Φ (γ s)) (w (Φ (γ t))) t)
    (hΦinv : ∀ (η : ℝ → Fin 3 → ℝ) (t : ℝ),
      HasDerivAt η (w (η t)) t → HasDerivAt (fun s => Φ.symm (η s)) (v (Φ.symm (η t))) t)
    (p : Fin 3 → ℝ) :
    EscapesToInfinityBoth v p ↔ EscapesToInfinityBoth w (Φ p) := by
  have hI : maxInterval w (Φ p) = maxInterval v p :=
    maxInterval_eq_of_diffeo Φ hΦ hΦinv p
  have hTraj : ∀ t ∈ maxInterval v p, Φ (maxTrajectory v p t) = maxTrajectory w (Φ p) t :=
    fun t ht => maxTrajectory_comp_of_diffeo hw Φ hΦ p ht
  have hfwd : ∀ (f : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (g : ℝ → Fin 3 → ℝ) (J : Set ℝ),
      (∀ R, ∃ T ∈ J, ∀ t ∈ J, T ≤ t → R ≤ ‖g t‖) →
      (∀ R, ∃ T ∈ J, ∀ t ∈ J, T ≤ t → R ≤ ‖f (g t)‖) := by
    intro f g J hg R
    have hcomp : IsCompact (f.symm '' Metric.closedBall (0 : Fin 3 → ℝ) (max R 0)) :=
      (isCompact_closedBall _ _).image f.symm.continuous
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    obtain ⟨T, hT, hgt⟩ := hg (M + 1)
    refine ⟨T, hT, fun t ht hTt => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : f (g t) ∈ Metric.closedBall (0 : Fin 3 → ℝ) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (le_of_lt hlt) (le_max_left R 0)
    have hmem2 : g t ∈ f.symm '' Metric.closedBall (0 : Fin 3 → ℝ) (max R 0) :=
      ⟨f (g t), hmem, f.symm_apply_apply (g t)⟩
    have hle : ‖g t‖ ≤ M := by
      have := hM hmem2
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    linarith [hgt t ht hTt]
  have hbwd : ∀ (f : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (g : ℝ → Fin 3 → ℝ) (J : Set ℝ),
      (∀ R, ∃ T ∈ J, ∀ t ∈ J, t ≤ T → R ≤ ‖g t‖) →
      (∀ R, ∃ T ∈ J, ∀ t ∈ J, t ≤ T → R ≤ ‖f (g t)‖) := by
    intro f g J hg R
    have hcomp : IsCompact (f.symm '' Metric.closedBall (0 : Fin 3 → ℝ) (max R 0)) :=
      (isCompact_closedBall _ _).image f.symm.continuous
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    obtain ⟨T, hT, hgt⟩ := hg (M + 1)
    refine ⟨T, hT, fun t ht htT => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : f (g t) ∈ Metric.closedBall (0 : Fin 3 → ℝ) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (le_of_lt hlt) (le_max_left R 0)
    have hmem2 : g t ∈ f.symm '' Metric.closedBall (0 : Fin 3 → ℝ) (max R 0) :=
      ⟨f (g t), hmem, f.symm_apply_apply (g t)⟩
    have hle : ‖g t‖ ≤ M := by
      have := hM hmem2
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    linarith [hgt t ht htT]
  constructor
  · rintro ⟨hf, hb⟩
    constructor
    · intro R
      obtain ⟨T, hT, hge⟩ := hfwd Φ (maxTrajectory v p) (maxInterval v p) hf R
      refine ⟨T, hI.symm ▸ hT, fun t ht hTt => ?_⟩
      have htv : t ∈ maxInterval v p := hI ▸ ht
      rw [← hTraj t htv]
      exact hge t htv hTt
    · intro R
      obtain ⟨T, hT, hge⟩ := hbwd Φ (maxTrajectory v p) (maxInterval v p) hb R
      refine ⟨T, hI.symm ▸ hT, fun t ht htT => ?_⟩
      have htv : t ∈ maxInterval v p := hI ▸ ht
      rw [← hTraj t htv]
      exact hge t htv htT
  · rintro ⟨hf, hb⟩
    constructor
    · intro R
      obtain ⟨T, hT, hge⟩ := hfwd Φ.symm (maxTrajectory w (Φ p)) (maxInterval w (Φ p)) hf R
      refine ⟨T, hI ▸ hT, fun t ht hTt => ?_⟩
      have htw : t ∈ maxInterval w (Φ p) := hI.symm ▸ ht
      have heq : Φ.symm (maxTrajectory w (Φ p) t) = maxTrajectory v p t := by
        rw [← hTraj t ht, Φ.symm_apply_apply]
      rw [← heq]
      exact hge t htw hTt
    · intro R
      obtain ⟨T, hT, hge⟩ := hbwd Φ.symm (maxTrajectory w (Φ p)) (maxInterval w (Φ p)) hb R
      refine ⟨T, hI ▸ hT, fun t ht htT => ?_⟩
      have htw : t ∈ maxInterval w (Φ p) := hI.symm ▸ ht
      have heq : Φ.symm (maxTrajectory w (Φ p) t) = maxTrajectory v p t := by
        rw [← hTraj t ht, Φ.symm_apply_apply]
      rw [← heq]
      exact hge t htw htT

/-- Polynomial gradient of `H ∈ ℝ[X₀, X₁, X₂]` evaluated at `p ∈ ℝ³`. -/
def mvPolyGrad (H : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => MvPolynomial.eval p (MvPolynomial.pderiv i H)

@[simp] theorem mvPolyGrad_apply (H : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    mvPolyGrad H p i = MvPolynomial.eval p (MvPolynomial.pderiv i H) := by
  unfold mvPolyGrad; rfl

/-- `H ∈ ℝ[x, y, z]` is a polynomial first integral of `v` on `ℝ³` if `H` is non-constant and
`⟨v(p), ∇H(p)⟩ = 0` for all `p ∈ ℝ³` (Section 4, lines 483–491). -/
def IsPolynomialFirstIntegral (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (H : MvPolynomial (Fin 3) ℝ) : Prop :=
  (∃ p q : Fin 3 → ℝ, MvPolynomial.eval p H ≠ MvPolynomial.eval q H) ∧
    ∀ p : Fin 3 → ℝ, ∑ i : Fin 3, v p i * mvPolyGrad H p i = 0

theorem isPolynomialFirstIntegral_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {H : MvPolynomial (Fin 3) ℝ} :
    IsPolynomialFirstIntegral v H ↔
      (∃ p q : Fin 3 → ℝ, MvPolynomial.eval p H ≠ MvPolynomial.eval q H) ∧
        ∀ p : Fin 3 → ℝ, ∑ i : Fin 3, v p i * mvPolyGrad H p i = 0 := by
  unfold IsPolynomialFirstIntegral; rfl

/-- Two polynomial functions `H₁, H₂` are functionally independent on `ℝ³` if their gradients
`∇H₁(p)` and `∇H₂(p)` are linearly independent on a full Lebesgue measure subset of `ℝ³`
(Section 4, lines 490–491). -/
def AreFunctionallyIndependent (H₁ H₂ : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ᵐ p ∂(volume : Measure (Fin 3 → ℝ)),
    LinearIndependent ℝ ![mvPolyGrad H₁ p, mvPolyGrad H₂ p]

theorem areFunctionallyIndependent_iff {H₁ H₂ : MvPolynomial (Fin 3) ℝ} :
    AreFunctionallyIndependent H₁ H₂ ↔
      ∀ᵐ p ∂(volume : Measure (Fin 3 → ℝ)),
        LinearIndependent ℝ ![mvPolyGrad H₁ p, mvPolyGrad H₂ p] := by
  unfold AreFunctionallyIndependent; rfl

/-- Differential system `v` is polynomially integrable on `ℝ³`. -/
def IsPolynomiallyIntegrable (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ H : MvPolynomial (Fin 3) ℝ, IsPolynomialFirstIntegral v H

theorem isPolynomiallyIntegrable_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} :
    IsPolynomiallyIntegrable v ↔ ∃ H : MvPolynomial (Fin 3) ℝ, IsPolynomialFirstIntegral v H := by
  unfold IsPolynomiallyIntegrable; rfl

/-- Differential system `v` is polynomially completely integrable on `ℝ³`. -/
def IsPolynomiallyCompletelyIntegrable (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ H₁ H₂ : MvPolynomial (Fin 3) ℝ,
    IsPolynomialFirstIntegral v H₁ ∧
    IsPolynomialFirstIntegral v H₂ ∧
    AreFunctionallyIndependent H₁ H₂

theorem isPolynomiallyCompletelyIntegrable_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} :
    IsPolynomiallyCompletelyIntegrable v ↔
      ∃ H₁ H₂ : MvPolynomial (Fin 3) ℝ,
        IsPolynomialFirstIntegral v H₁ ∧
        IsPolynomialFirstIntegral v H₂ ∧
        AreFunctionallyIndependent H₁ H₂ := by
  unfold IsPolynomiallyCompletelyIntegrable; rfl

/-- The trajectory of `v` starting at `p` is a non-constant periodic orbit with minimal period
`T > 0`. -/
def IsPeriodicOrbitWithPeriod (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  maxInterval v p = univ ∧
  (∀ t : ℝ, maxTrajectory v p (t + T) = maxTrajectory v p t) ∧
  (∀ t : ℝ, 0 < t → t < T → maxTrajectory v p t ≠ p)

theorem isPeriodicOrbitWithPeriod_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {T : ℝ} :
    IsPeriodicOrbitWithPeriod v p T ↔
      0 < T ∧ maxInterval v p = univ ∧
        (∀ t : ℝ, maxTrajectory v p (t + T) = maxTrajectory v p t) ∧
        (∀ t : ℝ, 0 < t → t < T → maxTrajectory v p t ≠ p) := by
  unfold IsPeriodicOrbitWithPeriod; rfl

/-- Definition 4.1 (`iso`): `S ⊂ ℝ³` is a periodic surface of `v` if `S` is a surface
(homeomorphic to a cylinder `ℝ × S¹` and closed in `ℝ³`) that is flow-invariant and foliated by
non-constant periodic orbits of `v`. -/
def IsPeriodicSurface (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (S : Set (Fin 3 → ℝ)) : Prop :=
  Nonempty ((ℝ × Circle) ≃ₜ S) ∧
  IsClosed S ∧
  (∀ p ∈ S, ∀ t : ℝ, maxTrajectory v p t ∈ S) ∧
  (∀ p ∈ S, ∃ T : ℝ, IsPeriodicOrbitWithPeriod v p T)

theorem isPeriodicSurface_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {S : Set (Fin 3 → ℝ)} :
    IsPeriodicSurface v S ↔
      Nonempty ((ℝ × Circle) ≃ₜ S) ∧ IsClosed S ∧
        (∀ p ∈ S, ∀ t : ℝ, maxTrajectory v p t ∈ S) ∧
        (∀ p ∈ S, ∃ T : ℝ, IsPeriodicOrbitWithPeriod v p T) := by
  unfold IsPeriodicSurface; rfl

/-- Definition 4.1 (`iso`): `S ⊂ ℝ³` is an isochronous periodic surface of `v` with common period
`T > 0` if `S` is a periodic surface whose periodic orbits all have the same minimal period `T`. -/
def IsIsochronousPeriodicSurface (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (S : Set (Fin 3 → ℝ)) (T : ℝ) : Prop :=
  Nonempty ((ℝ × Circle) ≃ₜ S) ∧
  IsClosed S ∧
  (∀ p ∈ S, ∀ t : ℝ, maxTrajectory v p t ∈ S) ∧
  (∀ p ∈ S, IsPeriodicOrbitWithPeriod v p T)

theorem isIsochronousPeriodicSurface_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : Set (Fin 3 → ℝ)} {T : ℝ} :
    IsIsochronousPeriodicSurface v S T ↔
      Nonempty ((ℝ × Circle) ≃ₜ S) ∧ IsClosed S ∧
        (∀ p ∈ S, ∀ t : ℝ, maxTrajectory v p t ∈ S) ∧
        (∀ p ∈ S, IsPeriodicOrbitWithPeriod v p T) := by
  unfold IsIsochronousPeriodicSurface; rfl

theorem escapesToInfinityForward_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ} :
    EscapesToInfinityForward v p ↔
      ∀ R : ℝ, ∃ T ∈ maxInterval v p, ∀ t ∈ maxInterval v p, T ≤ t → R ≤ ‖maxTrajectory v p t‖ := by
  unfold EscapesToInfinityForward; rfl

theorem escapesToInfinityBackward_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ} :
    EscapesToInfinityBackward v p ↔
      ∀ R : ℝ, ∃ T ∈ maxInterval v p, ∀ t ∈ maxInterval v p, t ≤ T → R ≤ ‖maxTrajectory v p t‖ := by
  unfold EscapesToInfinityBackward; rfl

theorem escapesToInfinityBoth_iff {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ} :
    EscapesToInfinityBoth v p ↔
      EscapesToInfinityForward v p ∧ EscapesToInfinityBackward v p := by
  unfold EscapesToInfinityBoth; rfl

end

end

end Papers.arxiv_2209_06986
