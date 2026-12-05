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

public import Papers.arxiv_2209_06986.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Polynomial Integrability and Complete Integrability

This file proves Theorem 2 of Castañeda and Rebollo-Perdomo (`arXiv:2209.06986`):
1. Every 3D nilpotent polynomial vector field `S.F` in the family is polynomially integrable, via
   the Hamiltonian first integral (11) of the conjugated system `S.Ftilde` pulled back along `Ψ⁻¹`.
2. When `deg A₁ ≤ 1` (equivalently `a₁₂ = 0`), `S.F` is polynomially completely integrable, with
   explicit functionally independent pairs of polynomial first integrals in both regimes `A₃ = 0`
   and `A₃ ≠ 0`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2209_06986

open Polynomial Filter Topology MeasureTheory Set

public section

noncomputable section

/-! ### Univariate Polynomial Antiderivative and Embedding -/

/-- Formal polynomial antiderivative with zero constant term:
`∫ (∑ c_n X^n) = ∑ (c_n / (n + 1)) X^{n + 1}`. -/
def polyAntideriv (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun n c => Polynomial.monomial (n + 1) (c / ((n : ℝ) + 1))

theorem polyAntideriv_def (P : Polynomial ℝ) :
    polyAntideriv P = P.sum fun n c => Polynomial.monomial (n + 1) (c / ((n : ℝ) + 1)) := by
  unfold polyAntideriv; rfl

/-- The formal derivative of `polyAntideriv P` equals `P`. -/
@[simp] theorem derivative_polyAntideriv (P : Polynomial ℝ) :
    Polynomial.derivative (polyAntideriv P) = P := by
  rw [polyAntideriv_def, Polynomial.sum_def, map_sum]
  conv_rhs => rw [P.as_sum_support]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.derivative_monomial]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [div_mul_cancel₀ _ hne]

/-- Every nonzero real polynomial has a non-constant antiderivative. -/
theorem polyAntideriv_ne_const {P : Polynomial ℝ} (hP : P ≠ 0) :
    ∃ x y : ℝ, (polyAntideriv P).eval x ≠ (polyAntideriv P).eval y := by
  by_contra h
  push Not at h
  have hconst : polyAntideriv P = Polynomial.C ((polyAntideriv P).eval 0) := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_C] using h x 0
  have hderiv : Polynomial.derivative (polyAntideriv P) = 0 := by
    rw [hconst, Polynomial.derivative_C]
  rw [derivative_polyAntideriv] at hderiv
  exact hP hderiv

/-- Embed a univariate polynomial `P ∈ ℝ[t]` into `MvPolynomial (Fin 3) ℝ` in variable `i`. -/
def polyToMv (i : Fin 3) (P : Polynomial ℝ) : MvPolynomial (Fin 3) ℝ :=
  Polynomial.aeval (MvPolynomial.X i) P

theorem polyToMv_def (i : Fin 3) (P : Polynomial ℝ) :
    polyToMv i P = Polynomial.aeval (MvPolynomial.X i) P := by
  unfold polyToMv; rfl

/-- Evaluating `polyToMv i P` at `p` equals `P.eval (p i)`. -/
@[simp] theorem eval_polyToMv (p : Fin 3 → ℝ) (i : Fin 3) (P : Polynomial ℝ) :
    MvPolynomial.eval p (polyToMv i P) = P.eval (p i) := by
  rw [polyToMv_def]
  induction P using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n a _ => simp [map_mul, map_pow]

/-- Differentiating `polyToMv i P` with respect to its own variable `i` corresponds to univariate
differentiation. -/
@[simp] theorem pderiv_polyToMv_self (i : Fin 3) (P : Polynomial ℝ) :
    MvPolynomial.pderiv i (polyToMv i P) = polyToMv i (Polynomial.derivative P) := by
  rw [polyToMv_def, polyToMv_def]
  induction P using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, MvPolynomial.pderiv_mul, ih, Polynomial.derivative_mul,
      map_add, map_mul]
    simp

/-- Differentiating `polyToMv j P` with respect to a distinct variable `i ≠ j` yields `0`. -/
@[simp] theorem pderiv_polyToMv_ne {i j : Fin 3} (hij : i ≠ j) (P : Polynomial ℝ) :
    MvPolynomial.pderiv i (polyToMv j P) = 0 := by
  rw [polyToMv_def]
  induction P using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, MvPolynomial.pderiv_mul, ih]
    simp [hij.symm]

/-! ### Polynomial Pullback Along `PsiInv` -/

/-- Pullback of a multivariate polynomial `H(u, v, w)` along the polynomial automorphism
`Ψ⁻¹(x, y, z) = (x, y + A₁(x), z + A₂(x) / (d₂ p_{d₂}))`. -/
def pullbackPsiInv (S : NilpotentVectorField) (H : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 1 + polyToMv 0 S.A₁,
      MvPolynomial.X 2 + MvPolynomial.C (1 / S.denom) * polyToMv 0 S.A₂] H

theorem pullbackPsiInv_def (S : NilpotentVectorField) (H : MvPolynomial (Fin 3) ℝ) :
    pullbackPsiInv S H = MvPolynomial.aeval
      ![MvPolynomial.X 0,
        MvPolynomial.X 1 + polyToMv 0 S.A₁,
        MvPolynomial.X 2 + MvPolynomial.C (1 / S.denom) * polyToMv 0 S.A₂] H := by
  unfold pullbackPsiInv; rfl

/-- Evaluating `pullbackPsiInv S H` at `p` equals evaluating `H` at `S.PsiInv p`. -/
@[simp] theorem eval_pullbackPsiInv (S : NilpotentVectorField) (H : MvPolynomial (Fin 3) ℝ)
    (p : Fin 3 → ℝ) :
    MvPolynomial.eval p (pullbackPsiInv S H) = MvPolynomial.eval (S.PsiInv p) H := by
  rw [pullbackPsiInv_def]
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add H₁ H₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X H i ih =>
    rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    fin_cases i
    · simp
    · simp
    · simp [div_eq_inv_mul]

private theorem pullbackPsiInv_C (S : NilpotentVectorField) (a : ℝ) :
    pullbackPsiInv S (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [pullbackPsiInv_def]; simp

private theorem pullbackPsiInv_add (S : NilpotentVectorField) (H₁ H₂ : MvPolynomial (Fin 3) ℝ) :
    pullbackPsiInv S (H₁ + H₂) = pullbackPsiInv S H₁ + pullbackPsiInv S H₂ := by
  rw [pullbackPsiInv_def, pullbackPsiInv_def, pullbackPsiInv_def, map_add]

private theorem pullbackPsiInv_mul (S : NilpotentVectorField) (H₁ H₂ : MvPolynomial (Fin 3) ℝ) :
    pullbackPsiInv S (H₁ * H₂) = pullbackPsiInv S H₁ * pullbackPsiInv S H₂ := by
  rw [pullbackPsiInv_def, pullbackPsiInv_def, pullbackPsiInv_def, map_mul]

private theorem pullbackPsiInv_X_zero (S : NilpotentVectorField) :
    pullbackPsiInv S (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [pullbackPsiInv_def]; simp

private theorem pullbackPsiInv_X_one (S : NilpotentVectorField) :
    pullbackPsiInv S (MvPolynomial.X 1) = MvPolynomial.X 1 + polyToMv 0 S.A₁ := by
  rw [pullbackPsiInv_def]; simp

private theorem pullbackPsiInv_X_two (S : NilpotentVectorField) :
    pullbackPsiInv S (MvPolynomial.X 2) =
      MvPolynomial.X 2 + MvPolynomial.C (1 / S.denom) * polyToMv 0 S.A₂ := by
  rw [pullbackPsiInv_def]; simp

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem mvPolyGrad_pullbackPsiInv_linear (S : NilpotentVectorField)
    (H : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) (k : Fin 3) (c : Fin 3 → ℝ)
    (hc : ∀ i : Fin 3, mvPolyGrad (pullbackPsiInv S (MvPolynomial.X i)) p k = c i) :
    mvPolyGrad (pullbackPsiInv S H) p k =
      c 0 * mvPolyGrad H (S.PsiInv p) 0 +
        c 1 * mvPolyGrad H (S.PsiInv p) 1 +
        c 2 * mvPolyGrad H (S.PsiInv p) 2 := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp [pullbackPsiInv_C]
  | add H₁ H₂ h₁ h₂ =>
    simp only [pullbackPsiInv_add, mvPolyGrad_apply, map_add] at h₁ h₂ ⊢
    linarith
  | mul_X H i ih =>
    have hci := hc i
    simp only [pullbackPsiInv_mul, mvPolyGrad_apply, MvPolynomial.pderiv_mul, map_add, map_mul,
      eval_pullbackPsiInv, MvPolynomial.eval_X] at ih hci ⊢
    rw [ih, hci]
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), map_one, map_zero]
      ring
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), map_one, map_zero]
      ring
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), map_one, map_zero]
      ring

/-- Chain rule for the `x`-derivative of `pullbackPsiInv S H`. -/
theorem mvPolyGrad_pullbackPsiInv_zero (S : NilpotentVectorField) (H : MvPolynomial (Fin 3) ℝ)
    (p : Fin 3 → ℝ) :
    mvPolyGrad (pullbackPsiInv S H) p 0 =
      mvPolyGrad H (S.PsiInv p) 0 +
        (Polynomial.derivative S.A₁).eval (p 0) * mvPolyGrad H (S.PsiInv p) 1 +
        (S.a₂₁ / S.denom) * mvPolyGrad H (S.PsiInv p) 2 := by
  have h := mvPolyGrad_pullbackPsiInv_linear S H p 0
    ![1, (Polynomial.derivative S.A₁).eval (p 0), S.a₂₁ / S.denom] fun i => by
      rcases fin3_cases i with rfl | rfl | rfl
      · simp [mvPolyGrad_apply, pullbackPsiInv_X_zero]
      · simp [mvPolyGrad_apply, pullbackPsiInv_X_one]
      · simp [mvPolyGrad_apply, pullbackPsiInv_X_two, div_eq_inv_mul, mul_comm]
  simpa using h

/-- Chain rule for the `y`-derivative of `pullbackPsiInv S H`. -/
theorem mvPolyGrad_pullbackPsiInv_one (S : NilpotentVectorField) (H : MvPolynomial (Fin 3) ℝ)
    (p : Fin 3 → ℝ) :
    mvPolyGrad (pullbackPsiInv S H) p 1 = mvPolyGrad H (S.PsiInv p) 1 := by
  have h := mvPolyGrad_pullbackPsiInv_linear S H p 1 ![0, 1, 0] fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · simp [mvPolyGrad_apply, pullbackPsiInv_X_zero]
    · simp [mvPolyGrad_apply, pullbackPsiInv_X_one]
    · simp [mvPolyGrad_apply, pullbackPsiInv_X_two]
  simpa using h

/-- Chain rule for the `z`-derivative of `pullbackPsiInv S H`. -/
theorem mvPolyGrad_pullbackPsiInv_two (S : NilpotentVectorField) (H : MvPolynomial (Fin 3) ℝ)
    (p : Fin 3 → ℝ) :
    mvPolyGrad (pullbackPsiInv S H) p 2 = mvPolyGrad H (S.PsiInv p) 2 := by
  have h := mvPolyGrad_pullbackPsiInv_linear S H p 2 ![0, 0, 1] fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · simp [mvPolyGrad_apply, pullbackPsiInv_X_zero]
    · simp [mvPolyGrad_apply, pullbackPsiInv_X_one]
    · simp [mvPolyGrad_apply, pullbackPsiInv_X_two]
  simpa using h

/-- Pulling back a polynomial first integral of `S.Ftilde` along `Ψ⁻¹` yields a polynomial first
integral of `S.F`. -/
theorem isPolynomialFirstIntegral_pullbackPsiInv (S : NilpotentVectorField)
    {H : MvPolynomial (Fin 3) ℝ} (hH : IsPolynomialFirstIntegral S.Ftilde H) :
    IsPolynomialFirstIntegral S.F (pullbackPsiInv S H) := by
  rw [isPolynomialFirstIntegral_iff] at hH ⊢
  rcases hH with ⟨⟨q₁, q₂, hne⟩, horth⟩
  refine ⟨⟨S.Psi q₁, S.Psi q₂, ?_⟩, fun p => ?_⟩
  · simpa [eval_pullbackPsiInv, S.PsiInv_Psi] using hne
  · have hq := horth (S.PsiInv p)
    rw [Fin.sum_univ_three] at hq ⊢
    rw [mvPolyGrad_pullbackPsiInv_zero, mvPolyGrad_pullbackPsiInv_one,
      mvPolyGrad_pullbackPsiInv_two]
    simp only [S.F_apply_zero, S.F_apply_one, S.F_apply_two, S.F₂_def, S.F₃_def, S.F₁_def,
      S.eval_derivative_A₁, S.Ftilde_apply_zero, S.Ftilde_apply_one, S.Ftilde_apply_two,
      S.PsiInv_apply_one, S.PsiInv_apply_two, S.eval_A₁, S.eval_A₂] at hq ⊢
    linear_combination hq

/-- Pointwise linear independence of gradients is preserved under pullback along `Ψ⁻¹`. -/
theorem linearIndependent_mvPolyGrad_pullbackPsiInv_iff (S : NilpotentVectorField)
    (H₁ H₂ : MvPolynomial (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    LinearIndependent ℝ
        ![mvPolyGrad (pullbackPsiInv S H₁) p, mvPolyGrad (pullbackPsiInv S H₂) p] ↔
      LinearIndependent ℝ
        ![mvPolyGrad H₁ (S.PsiInv p), mvPolyGrad H₂ (S.PsiInv p)] := by
  have heq : ∀ c : Fin 2 → ℝ,
      (∑ i : Fin 2, c i •
          ![mvPolyGrad (pullbackPsiInv S H₁) p, mvPolyGrad (pullbackPsiInv S H₂) p] i = 0) ↔
      (∑ i : Fin 2, c i •
          ![mvPolyGrad H₁ (S.PsiInv p), mvPolyGrad H₂ (S.PsiInv p)] i = 0) := by
    intro c
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, funext_iff,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    constructor
    · intro h i
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      rw [mvPolyGrad_pullbackPsiInv_zero, mvPolyGrad_pullbackPsiInv_zero] at h0
      rw [mvPolyGrad_pullbackPsiInv_one, mvPolyGrad_pullbackPsiInv_one] at h1
      rw [mvPolyGrad_pullbackPsiInv_two, mvPolyGrad_pullbackPsiInv_two] at h2
      rcases fin3_cases i with rfl | rfl | rfl
      · linear_combination h0 - (Polynomial.derivative S.A₁).eval (p 0) * h1 -
          (S.a₂₁ / S.denom) * h2
      · exact h1
      · exact h2
    · intro h i
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [mvPolyGrad_pullbackPsiInv_zero, mvPolyGrad_pullbackPsiInv_zero]
        linear_combination h0 + (Polynomial.derivative S.A₁).eval (p 0) * h1 +
          (S.a₂₁ / S.denom) * h2
      · rw [mvPolyGrad_pullbackPsiInv_one, mvPolyGrad_pullbackPsiInv_one]
        exact h1
      · rw [mvPolyGrad_pullbackPsiInv_two, mvPolyGrad_pullbackPsiInv_two]
        exact h2
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    exact h c ((heq c).mpr hc)
  · intro h c hc
    exact h c ((heq c).mp hc)

/-! ### General Polynomial Integrability -/

/-- General polynomial first integral of the conjugated vector field `S.Ftilde`:
`H(u, v, w) = ∫ P₂(w) dw - (a₁₂ / (d₂ p_{d₂})) ∫ P₁(v)² dv - A₃ v`. -/
def HtildeGeneral (S : NilpotentVectorField) : MvPolynomial (Fin 3) ℝ :=
  polyToMv 2 (polyAntideriv S.P₂) -
    MvPolynomial.C (S.a₁₂ / S.denom) * polyToMv 1 (polyAntideriv (S.P₁ ^ 2)) -
    MvPolynomial.C S.A₃ * MvPolynomial.X 1

theorem HtildeGeneral_def (S : NilpotentVectorField) :
    HtildeGeneral S = polyToMv 2 (polyAntideriv S.P₂) -
      MvPolynomial.C (S.a₁₂ / S.denom) * polyToMv 1 (polyAntideriv (S.P₁ ^ 2)) -
      MvPolynomial.C S.A₃ * MvPolynomial.X 1 := by
  unfold HtildeGeneral; rfl

/-- `HtildeGeneral S` is a polynomial first integral of `S.Ftilde`. -/
theorem isPolynomialFirstIntegral_HtildeGeneral (S : NilpotentVectorField) :
    IsPolynomialFirstIntegral S.Ftilde (HtildeGeneral S) := by
  rw [isPolynomialFirstIntegral_iff]
  constructor
  · obtain ⟨w₁, w₂, hw⟩ := polyAntideriv_ne_const S.P₂_ne_zero
    refine ⟨![0, 0, w₁], ![0, 0, w₂], ?_⟩
    rw [HtildeGeneral_def]
    simp only [map_sub, map_mul, eval_polyToMv, MvPolynomial.eval_C, MvPolynomial.eval_X]
    change (polyAntideriv S.P₂).eval w₁ -
        S.a₁₂ / S.denom * (polyAntideriv (S.P₁ ^ 2)).eval 0 - S.A₃ * 0 ≠
      (polyAntideriv S.P₂).eval w₂ -
        S.a₁₂ / S.denom * (polyAntideriv (S.P₁ ^ 2)).eval 0 - S.A₃ * 0
    intro heq
    apply hw
    linarith
  · intro q
    rw [Fin.sum_univ_three]
    have hg0 : mvPolyGrad (HtildeGeneral S) q 0 = 0 := by
      rw [mvPolyGrad_apply, HtildeGeneral_def]
      simp
    have hg1 : mvPolyGrad (HtildeGeneral S) q 1 =
        -(S.a₁₂ / S.denom) * (S.P₁.eval (q 1)) ^ 2 - S.A₃ := by
      rw [mvPolyGrad_apply, HtildeGeneral_def]
      simp
    have hg2 : mvPolyGrad (HtildeGeneral S) q 2 = S.P₂.eval (q 2) := by
      rw [mvPolyGrad_apply, HtildeGeneral_def]
      simp
    rw [hg0, hg1, hg2]
    simp only [S.Ftilde_apply_zero, S.Ftilde_apply_one, S.Ftilde_apply_two]
    ring

/-- Every nilpotent polynomial vector field in the family is polynomially integrable. -/
theorem theorem_2_integrable (S : NilpotentVectorField) : IsPolynomiallyIntegrable S.F := by
  rw [isPolynomiallyIntegrable_iff]
  exact ⟨pullbackPsiInv S (HtildeGeneral S),
    isPolynomialFirstIntegral_pullbackPsiInv S (isPolynomialFirstIntegral_HtildeGeneral S)⟩

/-! ### Polynomial Complete Integrability when `deg A₁ ≤ 1` -/

/-- Recursive auxiliary polynomials `ξ_j(w)` with `ξ_0(w) = w` and `ξ_{j+1}(w) = ∫ P₂(w) ξ_j(w) dw`.
-/
def xi (P₂ : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | j + 1 => polyAntideriv (P₂ * xi P₂ j)

@[simp] theorem xi_zero (P₂ : Polynomial ℝ) : xi P₂ 0 = Polynomial.X := by
  conv_lhs => unfold xi

@[simp] theorem xi_succ (P₂ : Polynomial ℝ) (j : ℕ) :
    xi P₂ (j + 1) = polyAntideriv (P₂ * xi P₂ j) := by
  conv_lhs => unfold xi

theorem derivative_xi_zero (P₂ : Polynomial ℝ) : Polynomial.derivative (xi P₂ 0) = 1 := by
  simp

theorem derivative_xi_succ (P₂ : Polynomial ℝ) (j : ℕ) :
    Polynomial.derivative (xi P₂ (j + 1)) = P₂ * xi P₂ j := by
  simp

/-- Second polynomial first integral of `S.Ftilde` when `a₁₂ = 0` and `A₃ = 0`:
`H₂(u, v, w) = ∫ P₁(v) dv - u P₂(w)`. -/
def HtildeCompleteZeroSecond (S : NilpotentVectorField) : MvPolynomial (Fin 3) ℝ :=
  polyToMv 1 (polyAntideriv S.P₁) - MvPolynomial.X 0 * polyToMv 2 S.P₂

theorem HtildeCompleteZeroSecond_def (S : NilpotentVectorField) :
    HtildeCompleteZeroSecond S =
      polyToMv 1 (polyAntideriv S.P₁) - MvPolynomial.X 0 * polyToMv 2 S.P₂ := by
  unfold HtildeCompleteZeroSecond; rfl

/-- First polynomial first integral of `S.Ftilde` when `a₁₂ = 0` and `A₃ ≠ 0`:
`H₁(u, v, w) = ∫ P₂(w) dw - A₃ v`. -/
def HtildeCompleteNonzeroFirst (S : NilpotentVectorField) : MvPolynomial (Fin 3) ℝ :=
  polyToMv 2 (polyAntideriv S.P₂) - MvPolynomial.C S.A₃ * MvPolynomial.X 1

theorem HtildeCompleteNonzeroFirst_def (S : NilpotentVectorField) :
    HtildeCompleteNonzeroFirst S =
      polyToMv 2 (polyAntideriv S.P₂) - MvPolynomial.C S.A₃ * MvPolynomial.X 1 := by
  unfold HtildeCompleteNonzeroFirst; rfl

/-- Second polynomial first integral of `S.Ftilde` when `a₁₂ = 0` and `A₃ ≠ 0`:
`H₂(u, v, w) = A₃^{d₁ + 1} u - ∑_{j=0}^{d₁} (-1)^j A₃^{d₁ - j} P₁^{(j)}(v) ξ_j(w)`. -/
def HtildeCompleteNonzeroSecond (S : NilpotentVectorField) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (S.A₃ ^ (S.d₁ + 1)) * MvPolynomial.X 0 -
    ∑ j ∈ Finset.range (S.d₁ + 1),
      MvPolynomial.C ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
        polyToMv 1 (Polynomial.derivative^[j] S.P₁) * polyToMv 2 (xi S.P₂ j)

theorem HtildeCompleteNonzeroSecond_def (S : NilpotentVectorField) :
    HtildeCompleteNonzeroSecond S =
      MvPolynomial.C (S.A₃ ^ (S.d₁ + 1)) * MvPolynomial.X 0 -
        ∑ j ∈ Finset.range (S.d₁ + 1),
          MvPolynomial.C ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
            polyToMv 1 (Polynomial.derivative^[j] S.P₁) * polyToMv 2 (xi S.P₂ j) := by
  unfold HtildeCompleteNonzeroSecond; rfl

private theorem volume_graph_coord_two_eq_zero {f : ℝ → ℝ} (hf : Continuous f) :
    (volume : Measure (Fin 3 → ℝ)) {p : Fin 3 → ℝ | p 2 = f (p 0)} = 0 := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hmp : MeasurePreserving e volume (volume.prod volume) := by
    have h := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ))
      (2 : Fin 3)
    rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]
    exact h
  let s : Set (ℝ × (Fin 2 → ℝ)) := {z | z.1 = f (z.2 0)}
  have hpre : e ⁻¹' s = {p : Fin 3 → ℝ | p 2 = f (p 0)} := by
    ext p
    simp [s, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth, Fin.succAbove]
  have hs_meas : MeasurableSet s := by
    have hc : Continuous (fun z : ℝ × (Fin 2 → ℝ) => z.1 - f (z.2 0)) :=
      continuous_fst.sub (hf.comp ((continuous_apply 0).comp continuous_snd))
    have hclosed : IsClosed s := by
      have : s = (fun z : ℝ × (Fin 2 → ℝ) => z.1 - f (z.2 0)) ⁻¹' {0} := by
        ext z; simp [s, sub_eq_zero]
      rw [this]
      exact isClosed_singleton.preimage hc
    exact hclosed.measurableSet
  rw [← hpre, hmp.measure_preimage hs_meas.nullMeasurableSet, Measure.prod_apply_symm hs_meas]
  have hfiber : ∀ y : Fin 2 → ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' s) = 0 := by
    intro y
    have hsing : (fun x : ℝ => (x, y)) ⁻¹' s = {f (y 0)} := by
      ext x; simp [s]
    rw [hsing, Real.volume_singleton]
  simp [hfiber]

private theorem ae_eval_P₂_PsiInv_ne_zero (S : NilpotentVectorField) :
    ∀ᵐ p ∂(volume : Measure (Fin 3 → ℝ)), S.P₂.eval (S.PsiInv p 2) ≠ 0 := by
  rw [ae_iff]
  have hsub : {p : Fin 3 → ℝ | ¬ S.P₂.eval (S.PsiInv p 2) ≠ 0} ⊆
      ⋃ r ∈ S.P₂.roots.toFinset,
        {p : Fin 3 → ℝ | p 2 = r - S.A₂.eval (p 0) / S.denom} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, not_not, S.PsiInv_apply_two] at hp
    have hroot : p 2 + S.A₂.eval (p 0) / S.denom ∈ S.P₂.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots S.P₂_ne_zero, Polynomial.IsRoot.def]
      exact hp
    refine Set.mem_biUnion hroot ?_
    simp only [Set.mem_ofPred_eq]
    ring
  refine measure_mono_null hsub ?_
  refine (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun r _ => ?_
  have hcont : Continuous (fun x : ℝ => r - S.A₂.eval x / S.denom) := by
    have heq : (fun x : ℝ => r - S.A₂.eval x / S.denom) =
        fun x => r - (S.a₂₀ + S.a₂₁ * x) / S.denom := by
      funext x; simp [S.eval_A₂]
    rw [heq]
    fun_prop
  exact volume_graph_coord_two_eq_zero hcont

private theorem isPolynomialFirstIntegral_X_two_of_zero (S : NilpotentVectorField)
    (ha₁₂ : S.a₁₂ = 0) (hA₃ : S.A₃ = 0) :
    IsPolynomialFirstIntegral S.Ftilde (MvPolynomial.X 2) := by
  rw [isPolynomialFirstIntegral_iff]
  refine ⟨⟨![0, 0, 0], ![0, 0, 1], by simp⟩, fun q => ?_⟩
  rw [Fin.sum_univ_three]
  simp [mvPolyGrad_apply, ha₁₂, hA₃]

private theorem isPolynomialFirstIntegral_completeZeroSecond (S : NilpotentVectorField)
    (ha₁₂ : S.a₁₂ = 0) (hA₃ : S.A₃ = 0) :
    IsPolynomialFirstIntegral S.Ftilde (HtildeCompleteZeroSecond S) := by
  rw [isPolynomialFirstIntegral_iff]
  constructor
  · have hex : ∃ w : ℝ, S.P₂.eval w ≠ 0 := by
      by_contra h
      push Not at h
      exact S.P₂_ne_zero (Polynomial.funext fun w => by simp [h w])
    obtain ⟨w, hw⟩ := hex
    refine ⟨![0, 0, w], ![1, 0, w], ?_⟩
    rw [HtildeCompleteZeroSecond_def]
    simp only [map_sub, map_mul, eval_polyToMv, MvPolynomial.eval_X]
    change (polyAntideriv S.P₁).eval 0 - 0 * S.P₂.eval w ≠
      (polyAntideriv S.P₁).eval 0 - 1 * S.P₂.eval w
    intro heq
    apply hw
    linarith
  · intro q
    rw [Fin.sum_univ_three]
    have hg0 : mvPolyGrad (HtildeCompleteZeroSecond S) q 0 = -S.P₂.eval (q 2) := by
      rw [mvPolyGrad_apply, HtildeCompleteZeroSecond_def]
      simp
    have hg1 : mvPolyGrad (HtildeCompleteZeroSecond S) q 1 = S.P₁.eval (q 1) := by
      rw [mvPolyGrad_apply, HtildeCompleteZeroSecond_def]
      simp
    rw [hg0, hg1]
    simp only [S.Ftilde_apply_zero, S.Ftilde_apply_one, S.Ftilde_apply_two, ha₁₂, hA₃]
    ring

private theorem complete_integrable_of_A₃_eq_zero (S : NilpotentVectorField)
    (ha₁₂ : S.a₁₂ = 0) (hA₃ : S.A₃ = 0) :
    IsPolynomiallyCompletelyIntegrable S.F := by
  rw [isPolynomiallyCompletelyIntegrable_iff]
  refine ⟨pullbackPsiInv S (MvPolynomial.X 2),
    pullbackPsiInv S (HtildeCompleteZeroSecond S),
    isPolynomialFirstIntegral_pullbackPsiInv S
      (isPolynomialFirstIntegral_X_two_of_zero S ha₁₂ hA₃),
    isPolynomialFirstIntegral_pullbackPsiInv S
      (isPolynomialFirstIntegral_completeZeroSecond S ha₁₂ hA₃), ?_⟩
  rw [areFunctionallyIndependent_iff]
  filter_upwards [ae_eval_P₂_PsiInv_ne_zero S] with p hp
  rw [linearIndependent_mvPolyGrad_pullbackPsiInv_iff, Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 * mvPolyGrad (MvPolynomial.X 2) (S.PsiInv p) 0 +
      c 1 * mvPolyGrad (HtildeCompleteZeroSecond S) (S.PsiInv p) 0 = 0 := by
    have := congrFun hc 0
    simpa [Fin.sum_univ_two] using this
  have h2 : c 0 * mvPolyGrad (MvPolynomial.X 2) (S.PsiInv p) 2 +
      c 1 * mvPolyGrad (HtildeCompleteZeroSecond S) (S.PsiInv p) 2 = 0 := by
    have := congrFun hc 2
    simpa [Fin.sum_univ_two] using this
  have h10 : mvPolyGrad (MvPolynomial.X 2) (S.PsiInv p) 0 = 0 := by
    simp [mvPolyGrad_apply]
  have h12 : mvPolyGrad (MvPolynomial.X 2) (S.PsiInv p) 2 = 1 := by
    simp [mvPolyGrad_apply]
  have h20 : mvPolyGrad (HtildeCompleteZeroSecond S) (S.PsiInv p) 0 =
      -S.P₂.eval (S.PsiInv p 2) := by
    rw [mvPolyGrad_apply, HtildeCompleteZeroSecond_def]
    simp
  rw [h10, h20] at h0
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * (-S.P₂.eval (S.PsiInv p 2)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr hp)
  rw [h12, hc1] at h2
  have hc0 : c 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private theorem isPolynomialFirstIntegral_completeNonzeroFirst (S : NilpotentVectorField)
    (ha₁₂ : S.a₁₂ = 0) :
    IsPolynomialFirstIntegral S.Ftilde (HtildeCompleteNonzeroFirst S) := by
  have heq : HtildeGeneral S = HtildeCompleteNonzeroFirst S := by
    rw [HtildeGeneral_def, HtildeCompleteNonzeroFirst_def, ha₁₂]
    simp
  rw [← heq]
  exact isPolynomialFirstIntegral_HtildeGeneral S

private theorem isPolynomialFirstIntegral_completeNonzeroSecond (S : NilpotentVectorField)
    (ha₁₂ : S.a₁₂ = 0) (hA₃ : S.A₃ ≠ 0) :
    IsPolynomialFirstIntegral S.Ftilde (HtildeCompleteNonzeroSecond S) := by
  rw [isPolynomialFirstIntegral_iff]
  constructor
  · refine ⟨![0, 0, 0], ![1, 0, 0], ?_⟩
    rw [HtildeCompleteNonzeroSecond_def]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_polyToMv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    intro heq
    have hpow : S.A₃ ^ (S.d₁ + 1) = 0 := by linarith
    exact pow_ne_zero (S.d₁ + 1) hA₃ hpow
  · intro q
    rw [Fin.sum_univ_three]
    have hg0 : mvPolyGrad (HtildeCompleteNonzeroSecond S) q 0 = S.A₃ ^ (S.d₁ + 1) := by
      rw [mvPolyGrad_apply, HtildeCompleteNonzeroSecond_def]
      simp [map_sum]
    have hg1 : mvPolyGrad (HtildeCompleteNonzeroSecond S) q 1 =
        - ∑ j ∈ Finset.range (S.d₁ + 1),
            ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
              (Polynomial.derivative^[j + 1] S.P₁).eval (q 1) * (xi S.P₂ j).eval (q 2) := by
      rw [mvPolyGrad_apply, HtildeCompleteNonzeroSecond_def]
      simp only [map_sub, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_polyToMv_self,
        pderiv_polyToMv_ne (by decide : (1 : Fin 3) ≠ 2),
        map_neg, map_mul, zero_mul, mul_zero, add_zero, zero_add, zero_sub,
        MvPolynomial.eval_C, eval_polyToMv, Function.iterate_succ_apply']
    have hg2 : mvPolyGrad (HtildeCompleteNonzeroSecond S) q 2 =
        - ∑ j ∈ Finset.range (S.d₁ + 1),
            ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
              (Polynomial.derivative^[j] S.P₁).eval (q 1) *
              (Polynomial.derivative (xi S.P₂ j)).eval (q 2) := by
      rw [mvPolyGrad_apply, HtildeCompleteNonzeroSecond_def]
      simp [map_sum]
    rw [hg0, hg1, hg2]
    simp only [S.Ftilde_apply_zero, S.Ftilde_apply_one, S.Ftilde_apply_two, ha₁₂, zero_div,
      zero_mul, zero_add]
    have hlast : (Polynomial.derivative^[S.d₁ + 1] S.P₁).eval (q 1) = 0 := by
      rw [Polynomial.iterate_derivative_eq_zero (by rw [S.d₁_eq]; exact Nat.lt_succ_self _),
        Polynomial.eval_zero]
    have hsum1 :
        ∑ j ∈ Finset.range (S.d₁ + 1),
          ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
            (Polynomial.derivative^[j + 1] S.P₁).eval (q 1) * (xi S.P₂ j).eval (q 2) =
        ∑ j ∈ Finset.range S.d₁,
          ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
            (Polynomial.derivative^[j + 1] S.P₁).eval (q 1) * (xi S.P₂ j).eval (q 2) := by
      rw [Finset.sum_range_succ, hlast]
      simp
    have hsum2 :
        S.A₃ * ∑ j ∈ Finset.range (S.d₁ + 1),
            ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
              (Polynomial.derivative^[j] S.P₁).eval (q 1) *
              (Polynomial.derivative (xi S.P₂ j)).eval (q 2) =
          S.A₃ ^ (S.d₁ + 1) * S.P₁.eval (q 1) -
            S.P₂.eval (q 2) * ∑ j ∈ Finset.range S.d₁,
              ((-1 : ℝ) ^ j * S.A₃ ^ (S.d₁ - j)) *
                (Polynomial.derivative^[j + 1] S.P₁).eval (q 1) * (xi S.P₂ j).eval (q 2) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [pow_zero, Nat.sub_zero, one_mul, Function.iterate_zero, id_eq,
        derivative_xi_zero, Polynomial.eval_one, mul_one, derivative_xi_succ, Polynomial.eval_mul]
      have hfirst : S.A₃ * (S.A₃ ^ S.d₁ * S.P₁.eval (q 1)) =
          S.A₃ ^ (S.d₁ + 1) * S.P₁.eval (q 1) := by
        rw [pow_succ']
        ring
      have hrest :
          ∑ k ∈ Finset.range S.d₁,
            S.A₃ * (((-1 : ℝ) ^ (k + 1) * S.A₃ ^ (S.d₁ - (k + 1))) *
              (Polynomial.derivative^[k + 1] S.P₁).eval (q 1) *
              (S.P₂.eval (q 2) * (xi S.P₂ k).eval (q 2))) =
          - ∑ k ∈ Finset.range S.d₁,
            S.P₂.eval (q 2) * (((-1 : ℝ) ^ k * S.A₃ ^ (S.d₁ - k)) *
              (Polynomial.derivative^[k + 1] S.P₁).eval (q 1) * (xi S.P₂ k).eval (q 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < S.d₁ := Finset.mem_range.mp hk
        have hexp : S.d₁ - (k + 1) + 1 = S.d₁ - k := by omega
        have hpow : S.A₃ * S.A₃ ^ (S.d₁ - (k + 1)) = S.A₃ ^ (S.d₁ - k) := by
          rw [← pow_succ', hexp]
        rw [pow_succ]
        calc
          S.A₃ * ((-1 : ℝ) ^ k * -1 * S.A₃ ^ (S.d₁ - (k + 1)) *
              (Polynomial.derivative^[k + 1] S.P₁).eval (q 1) *
              (S.P₂.eval (q 2) * (xi S.P₂ k).eval (q 2)))
            = - (S.P₂.eval (q 2) * ((-1 : ℝ) ^ k * (S.A₃ * S.A₃ ^ (S.d₁ - (k + 1))) *
              (Polynomial.derivative^[k + 1] S.P₁).eval (q 1) * (xi S.P₂ k).eval (q 2))) := by
              ring
          _ = - (S.P₂.eval (q 2) * ((-1 : ℝ) ^ k * S.A₃ ^ (S.d₁ - k) *
              (Polynomial.derivative^[k + 1] S.P₁).eval (q 1) * (xi S.P₂ k).eval (q 2))) := by
              rw [hpow]
      rw [hrest, hfirst]
      ring
    rw [hsum1]
    linear_combination -hsum2

private theorem complete_integrable_of_A₃_ne_zero (S : NilpotentVectorField)
    (ha₁₂ : S.a₁₂ = 0) (hA₃ : S.A₃ ≠ 0) :
    IsPolynomiallyCompletelyIntegrable S.F := by
  rw [isPolynomiallyCompletelyIntegrable_iff]
  refine ⟨pullbackPsiInv S (HtildeCompleteNonzeroFirst S),
    pullbackPsiInv S (HtildeCompleteNonzeroSecond S),
    isPolynomialFirstIntegral_pullbackPsiInv S
      (isPolynomialFirstIntegral_completeNonzeroFirst S ha₁₂),
    isPolynomialFirstIntegral_pullbackPsiInv S
      (isPolynomialFirstIntegral_completeNonzeroSecond S ha₁₂ hA₃), ?_⟩
  rw [areFunctionallyIndependent_iff]
  refine Filter.Eventually.of_forall fun p => ?_
  rw [linearIndependent_mvPolyGrad_pullbackPsiInv_iff, Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 * mvPolyGrad (HtildeCompleteNonzeroFirst S) (S.PsiInv p) 0 +
      c 1 * mvPolyGrad (HtildeCompleteNonzeroSecond S) (S.PsiInv p) 0 = 0 := by
    have := congrFun hc 0
    simpa [Fin.sum_univ_two] using this
  have h1 : c 0 * mvPolyGrad (HtildeCompleteNonzeroFirst S) (S.PsiInv p) 1 +
      c 1 * mvPolyGrad (HtildeCompleteNonzeroSecond S) (S.PsiInv p) 1 = 0 := by
    have := congrFun hc 1
    simpa [Fin.sum_univ_two] using this
  have h10 : mvPolyGrad (HtildeCompleteNonzeroFirst S) (S.PsiInv p) 0 = 0 := by
    rw [mvPolyGrad_apply, HtildeCompleteNonzeroFirst_def]
    simp
  have h11 : mvPolyGrad (HtildeCompleteNonzeroFirst S) (S.PsiInv p) 1 = -S.A₃ := by
    rw [mvPolyGrad_apply, HtildeCompleteNonzeroFirst_def]
    simp
  have h20 : mvPolyGrad (HtildeCompleteNonzeroSecond S) (S.PsiInv p) 0 = S.A₃ ^ (S.d₁ + 1) := by
    rw [mvPolyGrad_apply, HtildeCompleteNonzeroSecond_def]
    simp [map_sum]
  rw [h10, h20] at h0
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * S.A₃ ^ (S.d₁ + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero (S.d₁ + 1) hA₃)
  rw [h11, hc1] at h1
  have hc0 : c 0 = 0 := by
    have hmul : c 0 * (-S.A₃) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr hA₃)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- When `deg A₁ ≤ 1`, the nilpotent polynomial vector field `S.F` is polynomially completely
integrable. -/
theorem theorem_2_completely_integrable (S : NilpotentVectorField) (hA₁ : S.A₁.natDegree ≤ 1) :
    IsPolynomiallyCompletelyIntegrable S.F := by
  have ha₁₂ : S.a₁₂ = 0 := S.natDegree_A₁_le_one_iff.mp hA₁
  by_cases hA₃ : S.A₃ = 0
  · exact complete_integrable_of_A₃_eq_zero S ha₁₂ hA₃
  · exact complete_integrable_of_A₃_ne_zero S ha₁₂ hA₃

/-- Combined polynomial integrability and complete integrability result for `S.F`. -/
theorem theorem_2 (S : NilpotentVectorField) :
    IsPolynomiallyIntegrable S.F ∧
      (S.A₁.natDegree ≤ 1 → IsPolynomiallyCompletelyIntegrable S.F) :=
  ⟨theorem_2_integrable S, theorem_2_completely_integrable S⟩

end

end

end Papers.arxiv_2209_06986
