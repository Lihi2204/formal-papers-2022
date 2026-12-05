module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_00495.VanLoanGSVD

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Brownian Motion PDEs and Matrix Jacobi Process Reduction

This module formalizes Section 5, Section 5.1, and
Section 5.2 (`\label{sec:gsvdbm2}`, together with the Jacobi corner matrix of Section 1.2) of
Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Brownian motion PDE for $Q^\theta_{n_1, n_2}$ (`qThetaDerivZero`,
   `hasDerivAt_eval_qThetaOper_zero`, `homogeneous_pderiv_quad_identity`,
   `qThetaOper_homogeneous_curve_pde_at_zero`)**: $\theta = 0$ generator (Lemma 5.1), total
   derivative along root curves, homogeneous partial-derivative identity (Lemma 5.2), and
   `\label{eq:jacobipde}`.
2. **Jacobi substitution (`jacobiSubstPoly`, `jacobiSubstPoly_curve_pde_at_zero`,
   `jacobi_root_ode_at_zero`, `jacobi_genCharPoly_root_ode_at_zero`)**: $h(x, u) = p(x, u - 1, u)$
   chain rules and the finite free Jacobi root ODE `\label{eq:prefinal}` along $\tilde{x}(\theta)
   = 0$.
3. **Matrix Jacobi process revisited (`projCornerMatrix`, `jacobiCornerMatrix`,
   `gsvdMatrix_eq_conj_upperLeftCorner_of_isFullSVD`, `isometric_jacobiSubstPoly_nodal_deriv`,
   `isometric_jacobi_root_deriv_eq_jacobiDrift`, `exists_isometric_stackRows_distinct_roots`)**:
   SVD upper-left corner equivalence $W = V C^{\mathsf{T}} C V^{\mathsf{T}}$, isometric column
   specialization (Lemma 5.3), reduction of `\label{eq:prefinal}` to the classical $\beta = 1$
   Jacobi drift `\label{eq:jacobi_SDE}`, and a $2 \times 2$ intended-domain non-vacuity witness.

## Main declarations

- `Papers.arxiv_2205_00495.qThetaDerivZero`,
  `Papers.arxiv_2205_00495.hasDerivAt_coeff_qThetaOper_zero`,
  `Papers.arxiv_2205_00495.hasDerivAt_eval_qThetaOper_zero`,
  `Papers.arxiv_2205_00495.homogeneous_pderiv_quad_identity`,
  `Papers.arxiv_2205_00495.qThetaOper_homogeneous_curve_pde_at_zero`,
  `Papers.arxiv_2205_00495.qThetaOper_genCharPoly_curve_pde_at_zero`
- `Papers.arxiv_2205_00495.jacobiSubstPoly`,
  `Papers.arxiv_2205_00495.jacobiSubstPoly_curve_pde_at_zero`,
  `Papers.arxiv_2205_00495.jacobi_root_ode_at_zero`,
  `Papers.arxiv_2205_00495.jacobi_genCharPoly_root_ode_at_zero`
- `Papers.arxiv_2205_00495.projCornerMatrix`, `Papers.arxiv_2205_00495.jacobiCornerMatrix`,
  `Papers.arxiv_2205_00495.gsvdMatrix_eq_conj_upperLeftCorner_of_isFullSVD`,
  `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_eq_upperLeftCorner_of_isFullSVD`,
  `Papers.arxiv_2205_00495.isometric_jacobiSubstPoly_nodal_deriv`,
  `Papers.arxiv_2205_00495.jacobi_drift_algebraic_eq`,
  `Papers.arxiv_2205_00495.isometric_jacobi_root_deriv_eq_jacobiDrift`,
  `Papers.arxiv_2205_00495.exists_isometric_stackRows_distinct_roots`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- Section 1.2 (`\label{sec:RMT}`, lines 564--569): `projCornerMatrix`, `jacobiCornerMatrix`,
  `posSemidef_jacobiCornerMatrix`.
- Section 5 (`\label{sec:bm}`, Lemma 5.1 lines 1426--1488, Lemma 5.2 lines 1510--1530):
  `qThetaDerivZero`, `hasDerivAt_eval_qThetaOper_zero`,
  `homogeneous_pderiv_quad_identity`, `qThetaOper_homogeneous_curve_pde_at_zero`.
- Section 5.1: `jacobiSubstPoly`,
  `jacobiSubstPoly_curve_pde_at_zero`, `jacobi_root_ode_at_zero`,
  `jacobi_genCharPoly_root_ode_at_zero`.
- Section 5.2 (`\label{sec:gsvdbm2}`, Lemma 5.3 lines 1744--1790, reduction to
  `\label{eq:jacobi_SDE}` lines 1792--1806): `gsvdMatrix_eq_conj_upperLeftCorner_of_isFullSVD`,
  `isometric_jacobiSubstPoly_nodal_deriv`, `jacobi_drift_algebraic_eq`,
  `isometric_jacobi_root_deriv_eq_jacobiDrift`, `exists_isometric_stackRows_distinct_roots`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_00495

open Filter
open scoped Matrix MatrixOrder Polynomial Topology

/-! ### 2. Brownian Motion Differential Equations for $Q^\theta_{n_1, n_2}$ -/

section BrownianMotionPDE

/-- Infinitesimal generator of $Q^\theta_{n_1, n_2}$ at $\theta = 0$:
$(n_1 y + n_2 z) p_1 - y^2 p_{12} - z^2 p_{13}$ on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def qThetaDerivZero (n₁ n₂ : ℕ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun p :=
    ((n₁ : ℝ) • MvPolynomial.X 1 + (n₂ : ℝ) • MvPolynomial.X 2) * MvPolynomial.pderiv 0 p -
      MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) -
      MvPolynomial.X 2 ^ 2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p)
  map_add' p q := by simp only [map_add, mul_add]; ring
  map_smul' r p := by simp [Algebra.smul_def]; ring

/-- Definitional unfolding of `qThetaDerivZero`. -/
theorem qThetaDerivZero_def (n₁ n₂ : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    qThetaDerivZero n₁ n₂ p =
      ((n₁ : ℝ) • MvPolynomial.X 1 + (n₂ : ℝ) • MvPolynomial.X 2) * MvPolynomial.pderiv 0 p -
        MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) -
        MvPolynomial.X 2 ^ 2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p) := by rfl

@[simp, grind =]
theorem qThetaDerivZero_apply (n₁ n₂ : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    qThetaDerivZero n₁ n₂ p =
      ((n₁ : ℝ) • MvPolynomial.X 1 + (n₂ : ℝ) • MvPolynomial.X 2) * MvPolynomial.pderiv 0 p -
        MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) -
        MvPolynomial.X 2 ^ 2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p) := by rfl

/-- Evaluation of `qThetaDerivZero n₁ n₂ p` at `(x, y, z)`. -/
theorem eval_qThetaDerivZero (n₁ n₂ : ℕ) (p : MvPolynomial (Fin 3) ℝ) (x y z : ℝ) :
    MvPolynomial.eval ![x, y, z] (qThetaDerivZero n₁ n₂ p) =
      ((n₁ : ℝ) * y + (n₂ : ℝ) * z) * MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 0 p) -
        y ^ 2 * MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p)) -
        z ^ 2 * MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p)) := by
  rw [qThetaDerivZero_apply]; simp [Algebra.smul_def]

private theorem qThetaDerivZero_monomial_fin3Exp (n₁ n₂ i j m : ℕ) (c : ℝ) :
    qThetaDerivZero n₁ n₂ (MvPolynomial.monomial (fin3Exp i j m) c) =
      MvPolynomial.monomial (fin3Exp (i - 1) (j + 1) m) (c * (i : ℝ) * ((n₁ : ℝ) - (j : ℝ))) +
        MvPolynomial.monomial (fin3Exp (i - 1) j (m + 1)) (c * (i : ℝ) * ((n₂ : ℝ) - (m : ℝ))) := by
  rw [qThetaDerivZero_apply]
  have hy1 : (n₁ : ℝ) • MvPolynomial.X 1 *
      MvPolynomial.pderiv 0 (MvPolynomial.monomial (fin3Exp i j m) c) =
      MvPolynomial.monomial (fin3Exp (i - 1) (j + 1) m) (c * (i : ℝ) * (n₁ : ℝ)) := by
    rw [smul_mul_assoc, ← yMulDx_apply, yMulDx_monomial_fin3Exp, MvPolynomial.smul_monomial,
      smul_eq_mul]; exact congrArg _ (by ring)
  have hz1 : (n₂ : ℝ) • MvPolynomial.X 2 *
      MvPolynomial.pderiv 0 (MvPolynomial.monomial (fin3Exp i j m) c) =
      MvPolynomial.monomial (fin3Exp (i - 1) j (m + 1)) (c * (i : ℝ) * (n₂ : ℝ)) := by
    rw [smul_mul_assoc, ← zMulDx_apply, zMulDx_monomial_fin3Exp, MvPolynomial.smul_monomial,
      smul_eq_mul]; exact congrArg _ (by ring)
  have hy2 : MvPolynomial.X (1 : Fin 3) ^ 2 *
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 (MvPolynomial.monomial (fin3Exp i j m) c)) =
      MvPolynomial.monomial (fin3Exp (i - 1) (j + 1) m) (c * (i : ℝ) * (j : ℝ)) := by
    rw [MvPolynomial.pderiv_monomial, fin3Exp_apply_zero]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · have hsub0 : fin3Exp i j m - Finsupp.single 0 1 = fin3Exp (i - 1) j m := by
        ext v; fin_cases v <;> simp [fin3Exp_def]
      rw [hsub0, MvPolynomial.pderiv_monomial, fin3Exp_apply_one]
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg₂ (fun e r ↦ MvPolynomial.monomial e r) ?_ (by ring)
        ext v; fin_cases v <;> simp [fin3Exp_def]; omega
  have hz2 : MvPolynomial.X (2 : Fin 3) ^ 2 *
      MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 (MvPolynomial.monomial (fin3Exp i j m) c)) =
      MvPolynomial.monomial (fin3Exp (i - 1) j (m + 1)) (c * (i : ℝ) * (m : ℝ)) := by
    rw [MvPolynomial.pderiv_monomial, fin3Exp_apply_zero]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · have hsub0 : fin3Exp i j m - Finsupp.single 0 1 = fin3Exp (i - 1) j m := by
        ext v; fin_cases v <;> simp [fin3Exp_def]
      rw [hsub0, MvPolynomial.pderiv_monomial, fin3Exp_apply_two]
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg₂ (fun e r ↦ MvPolynomial.monomial e r) ?_ (by ring)
        ext v; fin_cases v <;> simp [fin3Exp_def]; omega
  rw [add_mul, hy1, hz1, hy2, hz2]
  have hre : ∀ a₁ b₁ a₂ b₂ : MvPolynomial (Fin 3) ℝ,
      (a₁ + a₂) - b₁ - b₂ = (a₁ - b₁) + (a₂ - b₂) := fun _ _ _ _ ↦ by ring
  rw [hre, ← map_sub (MvPolynomial.monomial _), ← map_sub (MvPolynomial.monomial _)]
  exact congrArg₂ (· + ·) (congrArg _ (by ring)) (congrArg _ (by ring))

private theorem hasDerivAt_eval_mvPoly_fin3 (p : MvPolynomial (Fin 3) ℝ)
    {xtilde ytilde ztilde : ℝ → ℝ} {x' y' z' t₀ : ℝ}
    (hx : HasDerivAt xtilde x' t₀) (hy : HasDerivAt ytilde y' t₀) (hz : HasDerivAt ztilde z' t₀) :
    HasDerivAt (fun θ ↦ MvPolynomial.eval ![xtilde θ, ytilde θ, ztilde θ] p)
      (MvPolynomial.eval ![xtilde t₀, ytilde t₀, ztilde t₀] (MvPolynomial.pderiv 0 p) * x' +
        MvPolynomial.eval ![xtilde t₀, ytilde t₀, ztilde t₀] (MvPolynomial.pderiv 1 p) * y' +
        MvPolynomial.eval ![xtilde t₀, ytilde t₀, ztilde t₀] (MvPolynomial.pderiv 2 p) * z')
      t₀ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add p q hp hq => simp only [map_add, add_mul]; exact (hp.add hq).congr_deriv (by ring)
  | mul_X p v hp =>
      match v with
      | 0 =>
          simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero]
          refine (hp.mul hx).congr_deriv ?_
          simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]; ring
      | 1 =>
          simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
          refine (hp.mul hy).congr_deriv ?_
          simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
      | 2 =>
          simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons]
          refine (hp.mul hz).congr_deriv ?_
          simp [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring

private theorem hasDerivAt_pow_mul_zero (d : ℕ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun θ : ℝ ↦ θ ^ d * f θ) (if d = 0 then f' else if d = 1 then f 0 else 0) 0 := by
  rcases d with _ | _ | k
  · simpa using hf
  · simpa [Pi.mul_def] using (hasDerivAt_id (0 : ℝ)).mul hf
  · have hpow : HasDerivAt (fun θ : ℝ ↦ θ ^ (k + 2)) 0 0 := by
      simpa [zero_pow (Nat.succ_ne_zero k)] using hasDerivAt_pow (k + 2) (0 : ℝ)
    simpa [Pi.mul_def, zero_pow (by omega : k + 2 ≠ 0)] using hpow.mul hf

private theorem hasDerivAt_double_sum_pow_zero (a b : ℕ)
    {f : ℕ → ℕ → ℝ → ℝ} {f' : ℕ → ℕ → ℝ} (hf : ∀ r₁ r₂, HasDerivAt (f r₁ r₂) (f' r₁ r₂) 0) :
    HasDerivAt
      (fun θ : ℝ ↦ ∑ r₁ ∈ Finset.range (a + 1), ∑ r₂ ∈ Finset.range (b + 1),
        θ ^ (r₁ + r₂) * f r₁ r₂ θ)
      (f' 0 0 + (if 1 ≤ a then f 1 0 0 else 0) + (if 1 ≤ b then f 0 1 0 else 0)) 0 := by
  have hsum : HasDerivAt
      (fun θ : ℝ ↦ ∑ r₁ ∈ Finset.range (a + 1), ∑ r₂ ∈ Finset.range (b + 1),
        θ ^ (r₁ + r₂) * f r₁ r₂ θ)
      (∑ r₁ ∈ Finset.range (a + 1), ∑ r₂ ∈ Finset.range (b + 1),
        if r₁ + r₂ = 0 then f' r₁ r₂ else if r₁ + r₂ = 1 then f r₁ r₂ 0 else 0) 0 :=
    HasDerivAt.fun_sum fun r₁ _ ↦ HasDerivAt.fun_sum fun r₂ _ ↦ hasDerivAt_pow_mul_zero _ (hf r₁ r₂)
  refine hsum.congr_deriv ?_; rw [Finset.sum_range_succ']
  have hrow0 : (∑ r₂ ∈ Finset.range (b + 1),
      if 0 + r₂ = 0 then f' 0 r₂ else if 0 + r₂ = 1 then f 0 r₂ 0 else 0) =
      f' 0 0 + (if 1 ≤ b then f 0 1 0 else 0) := by
    rw [Finset.sum_range_succ']
    rcases b with _ | b'
    · simp
    · rw [Finset.sum_range_succ']
      have hrest : (∑ k ∈ Finset.range b',
          if 0 + (k + 1 + 1) = 0 then f' 0 (k + 1 + 1)
          else if 0 + (k + 1 + 1) = 1 then f 0 (k + 1 + 1) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hk0 : 0 + (k + 1 + 1) ≠ 0 := by omega
          have hk1 : 0 + (k + 1 + 1) ≠ 1 := by omega
          simp only [hk0, hk1, ↓reduceIte]
      rw [hrest]; simp; ring
  have hrows : (∑ k ∈ Finset.range a, ∑ r₂ ∈ Finset.range (b + 1),
      if k + 1 + r₂ = 0 then f' (k + 1) r₂ else if k + 1 + r₂ = 1 then f (k + 1) r₂ 0 else 0) =
      if 1 ≤ a then f 1 0 0 else 0 := by
    rcases a with _ | a'
    · simp
    · rw [Finset.sum_range_succ']
      have htail : (∑ k ∈ Finset.range a', ∑ r₂ ∈ Finset.range (b + 1),
          if k + 1 + 1 + r₂ = 0 then f' (k + 1 + 1) r₂
          else if k + 1 + 1 + r₂ = 1 then f (k + 1 + 1) r₂ 0 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
          have hk0 : k + 1 + 1 + r₂ ≠ 0 := by omega
          have hk1 : k + 1 + 1 + r₂ ≠ 1 := by omega
          simp only [hk0, hk1, ↓reduceIte]
      rw [htail, zero_add, Finset.sum_range_succ']
      have hrow1_tail : (∑ r₂ ∈ Finset.range b,
          if 0 + 1 + (r₂ + 1) = 0 then f' 1 (r₂ + 1)
          else if 0 + 1 + (r₂ + 1) = 1 then f 1 (r₂ + 1) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun r₂ _ ↦ by
          have hk0 : 0 + 1 + (r₂ + 1) ≠ 0 := by omega
          have hk1 : 0 + 1 + (r₂ + 1) ≠ 1 := by omega
          simp only [hk0, hk1, ↓reduceIte]
      rw [hrow1_tail]; simp
  rw [hrow0, hrows]; ring

private noncomputable def qThetaMonomialTerm (n₁ n₂ i j m : ℕ) (c : ℝ) (r₁ r₂ : ℕ) :
    MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.monomial (fin3Exp (i - (r₁ + r₂)) (j + r₁) (m + r₂))
    (c * ((n₁ - j).choose r₁ : ℝ) * ((n₂ - m).choose r₂ : ℝ) * (i.descFactorial (r₁ + r₂) : ℝ))

private theorem qThetaMonomialTerm_linear_eq {n₁ n₂ i j m : ℕ} (c : ℝ)
    (hj : j ≤ n₁) (hm : m ≤ n₂) :
    (if 1 ≤ n₁ - j then qThetaMonomialTerm n₁ n₂ i j m c 1 0 else 0) +
        (if 1 ≤ n₂ - m then qThetaMonomialTerm n₁ n₂ i j m c 0 1 else 0) =
      qThetaDerivZero n₁ n₂ (MvPolynomial.monomial (fin3Exp i j m) c) := by
  rw [qThetaDerivZero_monomial_fin3Exp]; congr 1
  · by_cases h1 : 1 ≤ n₁ - j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; dsimp only [qThetaMonomialTerm]
      simp only [Nat.add_zero, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one,
        Nat.descFactorial_one, Nat.cast_sub hj]
      exact congrArg (MvPolynomial.monomial _) (by ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hjeq : j = n₁ := by omega
      subst hjeq; simp
  · by_cases h2 : 1 ≤ n₂ - m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; dsimp only [qThetaMonomialTerm]
      simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
        Nat.descFactorial_one, Nat.cast_sub hm]
      exact congrArg (MvPolynomial.monomial _) (by ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      have hmeq : m = n₂ := by omega
      subst hmeq; simp

/-- Coefficient-level derivative of `qThetaOper n₁ n₂ θ p` at `θ = 0` when `p.degreeOf 1 ≤ n₁`
and `p.degreeOf 2 ≤ n₂`. -/
theorem hasDerivAt_coeff_qThetaOper_zero {n₁ n₂ : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂) (e : Fin 3 →₀ ℕ) :
    HasDerivAt (fun θ ↦ (qThetaOper n₁ n₂ θ p).coeff e) ((qThetaDerivZero n₁ n₂ p).coeff e) 0 := by
  have hmono : ∀ (i j m : ℕ) (c : ℝ), j ≤ n₁ → m ≤ n₂ →
      HasDerivAt (fun θ ↦ (qThetaOper n₁ n₂ θ (MvPolynomial.monomial (fin3Exp i j m) c)).coeff e)
        ((qThetaDerivZero n₁ n₂ (MvPolynomial.monomial (fin3Exp i j m) c)).coeff e) 0 := by
    intro i j m c hj hm; let T := qThetaMonomialTerm n₁ n₂ i j m c
    have hexp : ∀ θ : ℝ,
        (qThetaOper n₁ n₂ θ (MvPolynomial.monomial (fin3Exp i j m) c)).coeff e =
          ∑ r₁ ∈ Finset.range (n₁ - j + 1), ∑ r₂ ∈ Finset.range (n₂ - m + 1),
            θ ^ (r₁ + r₂) * (T r₁ r₂).coeff e := fun θ ↦ by
      rw [qThetaOper_monomial_fin3Exp_eq_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [MvPolynomial.coeff_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      simp only [T, qThetaMonomialTerm, MvPolynomial.coeff_monomial]; split_ifs <;> ring
    simp_rw [hexp]
    refine (hasDerivAt_double_sum_pow_zero (n₁ - j) (n₂ - m)
      (f := fun r₁ r₂ _ ↦ (T r₁ r₂).coeff e) (f' := fun _ _ ↦ 0)
      (fun r₁ r₂ ↦ hasDerivAt_const 0 ((T r₁ r₂).coeff e))).congr_deriv ?_
    have hcoeff_add : ∀ q₁ q₂ : MvPolynomial (Fin 3) ℝ,
        (q₁ + q₂).coeff e = q₁.coeff e + q₂.coeff e := fun q₁ q₂ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [zero_add, ← qThetaMonomialTerm_linear_eq c hj hm, hcoeff_add]
    congr 1 <;> (split_ifs <;> simp [T])
  classical
  have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  have hrew : (fun θ ↦ (qThetaOper n₁ n₂ θ p).coeff e) =
      fun θ ↦ ∑ d ∈ p.support,
        (qThetaOper n₁ n₂ θ (MvPolynomial.monomial d (p.coeff d))).coeff e := by
    ext θ; conv_lhs => rw [hp_sum, map_sum, MvPolynomial.coeff_sum]
  rw [hrew]
  have hsum : HasDerivAt
      (fun θ ↦ ∑ d ∈ p.support,
        (qThetaOper n₁ n₂ θ (MvPolynomial.monomial d (p.coeff d))).coeff e)
      (∑ d ∈ p.support,
        (qThetaDerivZero n₁ n₂ (MvPolynomial.monomial d (p.coeff d))).coeff e) 0 :=
    HasDerivAt.fun_sum fun d hd ↦ by
      have hd_eq : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.monomial (fin3Exp (d 0) (d 1) (d 2)) (p.coeff d) :=
        congrArg (fun e' ↦ MvPolynomial.monomial e' (p.coeff d)) (eq_fin3Exp d)
      rw [hd_eq]
      exact hmono (d 0) (d 1) (d 2) (p.coeff d)
        (MvPolynomial.degreeOf_le_iff.mp hdeg1 d hd) (MvPolynomial.degreeOf_le_iff.mp hdeg2 d hd)
  exact hsum.congr_deriv (by conv_rhs => rw [hp_sum, map_sum, MvPolynomial.coeff_sum])

/-- Total derivative at `θ = 0` of `MvPolynomial.eval ![xtilde θ, ytilde θ, ztilde θ]
(qThetaOper n₁ n₂ θ p)` along curves differentiable at `0`. -/
theorem hasDerivAt_eval_qThetaOper_curve_zero {n₁ n₂ : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂)
    {xtilde ytilde ztilde : ℝ → ℝ} {x' y' z' : ℝ}
    (hx : HasDerivAt xtilde x' 0) (hy : HasDerivAt ytilde y' 0) (hz : HasDerivAt ztilde z' 0) :
    HasDerivAt (fun θ ↦ MvPolynomial.eval ![xtilde θ, ytilde θ, ztilde θ] (qThetaOper n₁ n₂ θ p))
      (MvPolynomial.eval ![xtilde 0, ytilde 0, ztilde 0] (MvPolynomial.pderiv 0 p) * x' +
        MvPolynomial.eval ![xtilde 0, ytilde 0, ztilde 0] (MvPolynomial.pderiv 1 p) * y' +
        MvPolynomial.eval ![xtilde 0, ytilde 0, ztilde 0] (MvPolynomial.pderiv 2 p) * z' +
        MvPolynomial.eval ![xtilde 0, ytilde 0, ztilde 0] (qThetaDerivZero n₁ n₂ p)) 0 := by
  let v : ℝ → Fin 3 → ℝ := fun θ ↦ ![xtilde θ, ytilde θ, ztilde θ]
  let D₀ : MvPolynomial (Fin 3) ℝ → ℝ := fun q ↦
    MvPolynomial.eval (v 0) (MvPolynomial.pderiv 0 q) * x' +
      MvPolynomial.eval (v 0) (MvPolynomial.pderiv 1 q) * y' +
      MvPolynomial.eval (v 0) (MvPolynomial.pderiv 2 q) * z' +
      MvPolynomial.eval (v 0) (qThetaDerivZero n₁ n₂ q)
  have hmono : ∀ (i j m : ℕ) (c : ℝ), j ≤ n₁ → m ≤ n₂ →
      HasDerivAt (fun θ ↦ MvPolynomial.eval (v θ)
        (qThetaOper n₁ n₂ θ (MvPolynomial.monomial (fin3Exp i j m) c)))
        (D₀ (MvPolynomial.monomial (fin3Exp i j m) c)) 0 := by
    intro i j m c hj hm; let T := qThetaMonomialTerm n₁ n₂ i j m c
    have hexp : ∀ θ : ℝ,
        MvPolynomial.eval (v θ) (qThetaOper n₁ n₂ θ (MvPolynomial.monomial (fin3Exp i j m) c)) =
          ∑ r₁ ∈ Finset.range (n₁ - j + 1), ∑ r₂ ∈ Finset.range (n₂ - m + 1),
            θ ^ (r₁ + r₂) * MvPolynomial.eval (v θ) (T r₁ r₂) := fun θ ↦ by
      rw [qThetaOper_monomial_fin3Exp_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      simp only [T, qThetaMonomialTerm, MvPolynomial.eval_monomial]; ring
    simp_rw [hexp]
    refine (hasDerivAt_double_sum_pow_zero (n₁ - j) (n₂ - m)
      (f := fun r₁ r₂ θ ↦ MvPolynomial.eval (v θ) (T r₁ r₂))
      (f' := fun r₁ r₂ ↦ MvPolynomial.eval (v 0) (MvPolynomial.pderiv 0 (T r₁ r₂)) * x' +
        MvPolynomial.eval (v 0) (MvPolynomial.pderiv 1 (T r₁ r₂)) * y' +
        MvPolynomial.eval (v 0) (MvPolynomial.pderiv 2 (T r₁ r₂)) * z')
      (fun r₁ r₂ ↦ hasDerivAt_eval_mvPoly_fin3 (T r₁ r₂) hx hy hz)).congr_deriv ?_
    have hT00 : T 0 0 = MvPolynomial.monomial (fin3Exp i j m) c := by simp [T, qThetaMonomialTerm]
    dsimp only [D₀]; rw [hT00, ← qThetaMonomialTerm_linear_eq c hj hm, map_add, add_assoc]
    congr 2 <;> (split_ifs <;> simp [T])
  classical
  have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  have hrew : (fun θ ↦ MvPolynomial.eval (v θ) (qThetaOper n₁ n₂ θ p)) =
      fun θ ↦ ∑ d ∈ p.support,
        MvPolynomial.eval (v θ) (qThetaOper n₁ n₂ θ (MvPolynomial.monomial d (p.coeff d))) := by
    ext θ; conv_lhs => rw [hp_sum, map_sum, map_sum]
  change HasDerivAt (fun θ ↦ MvPolynomial.eval (v θ) (qThetaOper n₁ n₂ θ p)) (D₀ p) 0
  rw [hrew]
  have hsum : HasDerivAt
      (fun θ ↦ ∑ d ∈ p.support,
        MvPolynomial.eval (v θ) (qThetaOper n₁ n₂ θ (MvPolynomial.monomial d (p.coeff d))))
      (∑ d ∈ p.support, D₀ (MvPolynomial.monomial d (p.coeff d))) 0 :=
    HasDerivAt.fun_sum fun d hd ↦ by
      have hd_eq : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.monomial (fin3Exp (d 0) (d 1) (d 2)) (p.coeff d) :=
        congrArg (fun e' ↦ MvPolynomial.monomial e' (p.coeff d)) (eq_fin3Exp d)
      rw [hd_eq]
      exact hmono (d 0) (d 1) (d 2) (p.coeff d)
        (MvPolynomial.degreeOf_le_iff.mp hdeg1 d hd) (MvPolynomial.degreeOf_le_iff.mp hdeg2 d hd)
  refine hsum.congr_deriv ?_
  dsimp only [D₀]; conv_rhs => rw [hp_sum]
  simp only [map_sum, Finset.sum_mul, Finset.sum_add_distrib]

/-- Pointwise infinitesimal generator of `qThetaOper` at `θ = 0`: for `p.degreeOf 1 ≤ n₁` and
`p.degreeOf 2 ≤ n₂`,
$\partial_\theta Q^\theta_{n_1, n_2}\{p\}(x, y, z)|_{\theta = 0} = (n_1 y + n_2 z) p_1 - y^2 p_{12}
- z^2 p_{13}$. -/
theorem hasDerivAt_eval_qThetaOper_zero {n₁ n₂ : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂) (x y z : ℝ) :
    HasDerivAt (fun θ ↦ MvPolynomial.eval ![x, y, z] (qThetaOper n₁ n₂ θ p))
      (((n₁ : ℝ) * y + (n₂ : ℝ) * z) * MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 0 p) -
        y ^ 2 * MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p)) -
        z ^ 2 * MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p)))
      0 := by
  simpa [eval_qThetaDerivZero] using hasDerivAt_eval_qThetaOper_curve_zero hdeg1 hdeg2
    (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_const (0 : ℝ) y) (hasDerivAt_const (0 : ℝ) z)

/-- Specialization of `hasDerivAt_eval_qThetaOper_zero` to `p = genCharPoly A B`. -/
theorem hasDerivAt_eval_qThetaOper_genCharPoly_zero {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) (x y z : ℝ) :
    HasDerivAt (fun θ ↦ MvPolynomial.eval ![x, y, z] (qThetaOper n₁ n₂ θ (genCharPoly A B)))
      (((n₁ : ℝ) * y + (n₂ : ℝ) * z) *
          MvPolynomial.eval ![x, y, z] (MvPolynomial.pderiv 0 (genCharPoly A B)) -
        y ^ 2 * MvPolynomial.eval ![x, y, z]
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 (genCharPoly A B))) -
        z ^ 2 * MvPolynomial.eval ![x, y, z]
          (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 (genCharPoly A B)))) 0 :=
  hasDerivAt_eval_qThetaOper_zero (degreeOf_one_genCharPoly_le A B)
    (degreeOf_two_genCharPoly_le A B) x y z

/-- Implicit differentiation along $(\tilde{x}(\theta), \tilde{y}(\theta), \tilde{z}(\theta))$ with
$\tilde{p}(\tilde{x}(\theta), \tilde{y}(\theta), \tilde{z}(\theta), \theta) = 0$ near $\theta = 0$.
-/
theorem qThetaOper_curve_deriv_at_zero {n₁ n₂ : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂)
    {xtilde ytilde ztilde : ℝ → ℝ} {x' y' z' : ℝ}
    (hx : HasDerivAt xtilde x' 0) (hy : HasDerivAt ytilde y' 0) (hz : HasDerivAt ztilde z' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![xtilde θ, ytilde θ, ztilde θ] (qThetaOper n₁ n₂ θ p) = 0) :
    let v₀ : Fin 3 → ℝ := ![xtilde 0, ytilde 0, ztilde 0]
    MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) * x' +
        MvPolynomial.eval v₀ (MvPolynomial.pderiv 1 p) * y' +
        MvPolynomial.eval v₀ (MvPolynomial.pderiv 2 p) * z' =
      -((n₁ : ℝ) * ytilde 0 + (n₂ : ℝ) * ztilde 0) *
          MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) +
        ytilde 0 ^ 2 * MvPolynomial.eval v₀ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p)) +
        ztilde 0 ^ 2 *
          MvPolynomial.eval v₀ (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p)) := by
  intro v₀
  have heq := (hasDerivAt_eval_qThetaOper_curve_zero hdeg1 hdeg2 hx hy hz).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hroot)
  rw [eval_qThetaDerivZero] at heq; dsimp only [v₀]; linarith

/-- Euler's homogeneous polynomial identity on `MvPolynomial (Fin 3) ℝ`. -/
theorem euler_isHomogeneous_fin3 {m : ℕ} {f : MvPolynomial (Fin 3) ℝ} (hf : f.IsHomogeneous m) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 f + MvPolynomial.X 1 * MvPolynomial.pderiv 1 f +
        MvPolynomial.X 2 * MvPolynomial.pderiv 2 f = (m : ℝ) • f := by
  classical
  have hmulX : ∀ (v : Fin 3) (d : Fin 3 →₀ ℕ) (c : ℝ),
      MvPolynomial.X v * MvPolynomial.pderiv v (MvPolynomial.monomial d c) =
        MvPolynomial.monomial d (c * (d v : ℝ)) := fun v d c ↦ by
    rw [MvPolynomial.pderiv_monomial]
    rcases eq_or_ne (d v) 0 with h0 | hne
    · simp [h0]
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e ↦ MvPolynomial.monomial e (c * (d v : ℝ))) (Finsupp.ext fun w ↦ ?_)
      by_cases hw : v = w
      · subst hw; simp; omega
      · simp [hw]
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hmulX 0 d, hmulX 1 d, hmulX 2 d, ← map_add (MvPolynomial.monomial d),
    ← map_add (MvPolynomial.monomial d), MvPolynomial.smul_monomial, smul_eq_mul]
  have hw := hf (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
  have hdeg : d 0 + d 1 + d 2 = m := by simpa [Fin.sum_univ_three] using hw
  have hdegR : (d 0 : ℝ) + (d 1 : ℝ) + (d 2 : ℝ) = (m : ℝ) := by exact_mod_cast hdeg
  exact congrArg (MvPolynomial.monomial d) (by rw [← hdegR]; ring)

/-- Homogeneous second-partial differential identity: for `d`-homogeneous `p : MvPolynomial (Fin 3)
ℝ`, $y^2 p_{12} + z^2 p_{13} = (d - 1)(y + z) p_1 - x(y + z) p_{11} - y z (p_{12} + p_{13})$. -/
theorem homogeneous_pderiv_quad_identity {d : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous d) :
    MvPolynomial.X 1 ^ 2 * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p) =
      ((d : ℝ) - 1) • ((MvPolynomial.X 1 + MvPolynomial.X 2) * MvPolynomial.pderiv 0 p) -
        MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 2) *
          MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p) -
        MvPolynomial.X 1 * MvPolynomial.X 2 *
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) +
            MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p)) := by
  classical
  rcases d with _ | m
  · have hp0 : MvPolynomial.pderiv 0 p = 0 := by
      rw [p.as_sum, map_sum]; refine Finset.sum_eq_zero fun e he ↦ ?_
      have hw := hp (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
      have hdeg : e 0 + e 1 + e 2 = 0 := by simpa [Fin.sum_univ_three] using hw
      have he0 : e 0 = 0 := by omega
      simp [MvPolynomial.pderiv_monomial, he0]
    simp [hp0]
  · have hp1 : (MvPolynomial.pderiv 0 p).IsHomogeneous m := by
      rw [p.as_sum, map_sum]; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
      rw [MvPolynomial.pderiv_monomial]
      rcases eq_or_ne (e 0) 0 with he0 | he0
      · simp [he0, MvPolynomial.isHomogeneous_zero]
      · refine MvPolynomial.isHomogeneous_monomial _ ?_
        have hw := hp (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
        have hdeg : e 0 + e 1 + e 2 = m + 1 := by simpa [Fin.sum_univ_three] using hw
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        simp only [Fin.sum_univ_three, smul_eq_mul, mul_one, Finsupp.tsub_apply,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        omega
    have hmul := congrArg ((MvPolynomial.X 1 + MvPolynomial.X 2) * ·)
      (euler_isHomogeneous_fin3 hp1)
    have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hcast]; simp only [Algebra.smul_def] at hmul ⊢; linear_combination hmul

/-- Homogeneous curve PDE along `(rx θ, ry θ, rz θ)` at `θ = 0` for `k`-homogeneous `p`. -/
theorem qThetaOper_homogeneous_curve_pde_at_zero {n₁ n₂ k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂) (hp : p.IsHomogeneous k)
    {xtilde ytilde ztilde : ℝ → ℝ} {x' y' z' : ℝ}
    (hx : HasDerivAt xtilde x' 0) (hy : HasDerivAt ytilde y' 0) (hz : HasDerivAt ztilde z' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![xtilde θ, ytilde θ, ztilde θ] (qThetaOper n₁ n₂ θ p) = 0) :
    let v₀ : Fin 3 → ℝ := ![xtilde 0, ytilde 0, ztilde 0]
    MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) * x' +
        MvPolynomial.eval v₀ (MvPolynomial.pderiv 1 p) * y' +
        MvPolynomial.eval v₀ (MvPolynomial.pderiv 2 p) * z' =
      -((n₁ : ℝ) - (k : ℝ) + 1) * ytilde 0 * MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) -
        ((n₂ : ℝ) - (k : ℝ) + 1) * ztilde 0 * MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) -
        xtilde 0 * (ytilde 0 + ztilde 0) *
          MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) -
        ytilde 0 * ztilde 0 *
          (MvPolynomial.eval v₀ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p)) +
            MvPolynomial.eval v₀ (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p))) := by
  intro v₀
  have hcurve := qThetaOper_curve_deriv_at_zero hdeg1 hdeg2 hx hy hz hroot
  have hquad := congrArg (MvPolynomial.eval v₀) (homogeneous_pderiv_quad_identity hp)
  simp only [v₀, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Algebra.smul_def, map_natCast, map_one] at hcurve hquad ⊢
  linarith

/-- Specialization of `qThetaOper_homogeneous_curve_pde_at_zero` to `p = genCharPoly A B`. -/
theorem qThetaOper_genCharPoly_curve_pde_at_zero {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    {xtilde ytilde ztilde : ℝ → ℝ} {x' y' z' : ℝ}
    (hx : HasDerivAt xtilde x' 0) (hy : HasDerivAt ytilde y' 0) (hz : HasDerivAt ztilde z' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![xtilde θ, ytilde θ, ztilde θ]
        (qThetaOper n₁ n₂ θ (genCharPoly A B)) = 0) :
    let p := genCharPoly A B; let v₀ : Fin 3 → ℝ := ![xtilde 0, ytilde 0, ztilde 0]
    MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) * x' +
        MvPolynomial.eval v₀ (MvPolynomial.pderiv 1 p) * y' +
        MvPolynomial.eval v₀ (MvPolynomial.pderiv 2 p) * z' =
      -((n₁ : ℝ) - (k : ℝ) + 1) * ytilde 0 * MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) -
        ((n₂ : ℝ) - (k : ℝ) + 1) * ztilde 0 * MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 p) -
        xtilde 0 * (ytilde 0 + ztilde 0) *
          MvPolynomial.eval v₀ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) -
        ytilde 0 * ztilde 0 *
          (MvPolynomial.eval v₀ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p)) +
            MvPolynomial.eval v₀ (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p))) :=
  qThetaOper_homogeneous_curve_pde_at_zero (degreeOf_one_genCharPoly_le A B)
    (degreeOf_two_genCharPoly_le A B) (isHomogeneous_genCharPoly A B) hx hy hz hroot

end BrownianMotionPDE

/-! ### 3. Jacobi Process Substitution -/

section JacobiSubstitution

/-- Bivariate Jacobi substitution $h(x, u) = p(x, u - 1, u)$ on `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def jacobiSubstPoly (p : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - 1, MvPolynomial.X 1] p

/-- Definitional unfolding of `jacobiSubstPoly`. -/
theorem jacobiSubstPoly_def (p : MvPolynomial (Fin 3) ℝ) :
    jacobiSubstPoly p =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - 1, MvPolynomial.X 1] p := by rfl

@[simp, grind =]
theorem eval_jacobiSubstPoly (p : MvPolynomial (Fin 3) ℝ) (x u : ℝ) :
    MvPolynomial.eval ![x, u] (jacobiSubstPoly p) = MvPolynomial.eval ![x, u - 1, u] p := by
  rw [jacobiSubstPoly_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q v hq => match v with | 0 | 1 | 2 => simp [map_mul, hq]

/-- $\partial_x (p(x, u - 1, u)) = (\partial_x p)(x, u - 1, u)$. -/
theorem pderiv_zero_jacobiSubstPoly (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv 0 (jacobiSubstPoly p) = jacobiSubstPoly (MvPolynomial.pderiv 0 p) := by
  simp only [jacobiSubstPoly_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q v hq =>
      match v with
      | 0 => simp [map_mul, hq]
      | 1 =>
          simp [map_mul, hq, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      | 2 =>
          simp [map_mul, hq, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]

/-- $\partial_u (p(x, u - 1, u)) = (\partial_y p + \partial_z p)(x, u - 1, u)$. -/
theorem pderiv_one_jacobiSubstPoly (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv 1 (jacobiSubstPoly p) =
      jacobiSubstPoly (MvPolynomial.pderiv 1 p + MvPolynomial.pderiv 2 p) := by
  simp only [jacobiSubstPoly_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]; ring
  | mul_X q v hq =>
      match v with
      | 0 =>
          simp [map_mul, hq, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]; ring
      | 1 => simp [map_mul, hq, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
      | 2 => simp [map_mul, hq, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring

/-- Second partial derivative $h_{11} = \partial_x^2 h$ of `jacobiSubstPoly p`. -/
theorem pderiv_zero_pderiv_zero_jacobiSubstPoly (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (jacobiSubstPoly p)) =
      jacobiSubstPoly (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) := by
  rw [pderiv_zero_jacobiSubstPoly, pderiv_zero_jacobiSubstPoly]

/-- Mixed partial derivative $h_{12} = \partial_u \partial_x h$ of `jacobiSubstPoly p`. -/
theorem pderiv_one_pderiv_zero_jacobiSubstPoly (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 (jacobiSubstPoly p)) =
      jacobiSubstPoly (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 p) +
        MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 p)) := by
  rw [pderiv_zero_jacobiSubstPoly, pderiv_one_jacobiSubstPoly]

/-- Curve PDE in $(\tilde{x}(\theta), \tilde{w}(\theta))$ under $\tilde{y} = \tilde{w} - 1$,
$\tilde{z} = \tilde{w}$. -/
theorem jacobiSubstPoly_curve_pde_at_zero {n₁ n₂ k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂) (hp : p.IsHomogeneous k)
    {xtilde wtilde : ℝ → ℝ} {x' w' : ℝ}
    (hx : HasDerivAt xtilde x' 0) (hw : HasDerivAt wtilde w' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![xtilde θ, wtilde θ - 1, wtilde θ] (qThetaOper n₁ n₂ θ p) = 0) :
    let h := jacobiSubstPoly p; let u₀ : Fin 2 → ℝ := ![xtilde 0, wtilde 0]
    x' * MvPolynomial.eval u₀ (MvPolynomial.pderiv 0 h) +
        w' * MvPolynomial.eval u₀ (MvPolynomial.pderiv 1 h) =
      -((n₁ : ℝ) - (k : ℝ) + 1) * (wtilde 0 - 1) * MvPolynomial.eval u₀ (MvPolynomial.pderiv 0 h) -
        ((n₂ : ℝ) - (k : ℝ) + 1) * wtilde 0 * MvPolynomial.eval u₀ (MvPolynomial.pderiv 0 h) -
        xtilde 0 * (2 * wtilde 0 - 1) *
          MvPolynomial.eval u₀ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 h)) -
        wtilde 0 * (wtilde 0 - 1) *
          MvPolynomial.eval u₀ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h)) := by
  intro h u₀
  have hpde := qThetaOper_homogeneous_curve_pde_at_zero hdeg1 hdeg2 hp hx (hw.sub_const 1) hw hroot
  dsimp only [h, u₀]
  rw [pderiv_zero_pderiv_zero_jacobiSubstPoly, pderiv_one_pderiv_zero_jacobiSubstPoly,
    pderiv_zero_jacobiSubstPoly, pderiv_one_jacobiSubstPoly]
  simp only [eval_jacobiSubstPoly, map_add] at hpde ⊢; linarith

/-- Finite free Jacobi root evolution ODE along `(0, ru θ - 1, ru θ)` at `θ = 0`. -/
theorem jacobi_root_ode_at_zero {n₁ n₂ k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hdeg1 : p.degreeOf 1 ≤ n₁) (hdeg2 : p.degreeOf 2 ≤ n₂) (hp : p.IsHomogeneous k)
    {wtilde : ℝ → ℝ} {w' : ℝ} (hw : HasDerivAt wtilde w' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![0, wtilde θ - 1, wtilde θ] (qThetaOper n₁ n₂ θ p) = 0)
    (hh1 : MvPolynomial.eval ![0, wtilde 0] (MvPolynomial.pderiv 0 (jacobiSubstPoly p)) ≠ 0) :
    let h := jacobiSubstPoly p; let w₀ := wtilde 0
    w' * (MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 1 h) /
        MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 0 h)) =
      -((n₁ : ℝ) - (k : ℝ) + 1) * (w₀ - 1) - ((n₂ : ℝ) - (k : ℝ) + 1) * w₀ -
        w₀ * (w₀ - 1) *
          (MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h)) /
            MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 0 h)) := by
  intro h w₀
  have hpde := jacobiSubstPoly_curve_pde_at_zero hdeg1 hdeg2 hp
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hw hroot
  dsimp only [h, w₀] at hpde hh1 ⊢; field_simp [hh1]; linarith

/-- Specialization of `jacobi_root_ode_at_zero` to `p = genCharPoly A B`. -/
theorem jacobi_genCharPoly_root_ode_at_zero {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    {wtilde : ℝ → ℝ} {w' : ℝ} (hw : HasDerivAt wtilde w' 0)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![0, wtilde θ - 1, wtilde θ]
        (qThetaOper n₁ n₂ θ (genCharPoly A B)) = 0)
    (hh1 : MvPolynomial.eval ![0, wtilde 0]
      (MvPolynomial.pderiv 0 (jacobiSubstPoly (genCharPoly A B))) ≠ 0) :
    let h := jacobiSubstPoly (genCharPoly A B); let w₀ := wtilde 0
    w' * (MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 1 h) /
        MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 0 h)) =
      -((n₁ : ℝ) - (k : ℝ) + 1) * (w₀ - 1) - ((n₂ : ℝ) - (k : ℝ) + 1) * w₀ -
        w₀ * (w₀ - 1) *
          (MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h)) /
            MvPolynomial.eval ![0, w₀] (MvPolynomial.pderiv 0 h)) :=
  jacobi_root_ode_at_zero (degreeOf_one_genCharPoly_le A B) (degreeOf_two_genCharPoly_le A B)
    (isHomogeneous_genCharPoly A B) hw hroot hh1

end JacobiSubstitution

/-! ### 4. The Matrix Jacobi Process Revisited -/

section MatrixJacobiRevisited

/-- The $k \times n$ upper-left projection matrix $P_k = [I_k \;\; 0_{k \times (n - k)}]$. -/
def projCornerMatrix (k n : ℕ) (h : k ≤ n) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = Fin.castLE h i then 1 else 0

/-- Definitional unfolding of `projCornerMatrix`. -/
theorem projCornerMatrix_def (k n : ℕ) (h : k ≤ n) :
    projCornerMatrix k n h = Matrix.of fun i j ↦ if j = Fin.castLE h i then 1 else 0 := by rfl

@[simp, grind =]
theorem projCornerMatrix_apply (k n : ℕ) (h : k ≤ n) (i : Fin k) (j : Fin n) :
    projCornerMatrix k n h i j = if i.1 = j.1 then 1 else 0 := by
  rw [projCornerMatrix_def, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (congrArg Fin.val h1).symm h2
  · exact absurd (Fin.ext h3.symm) h1
  · rfl

@[simp]
theorem projCornerMatrix_mul_transpose (k n : ℕ) (h : k ≤ n) :
    projCornerMatrix k n h * (projCornerMatrix k n h)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hji : j.1 ≠ i.1 := fun hv ↦ hij (Fin.ext hv.symm)
      simp [hij, hji]
  · intro c _ hc; simp [show i.1 ≠ c.1 from fun hv ↦ hc (Fin.ext hv.symm)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

@[simp]
theorem projCornerMatrix_mul_stackRows {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    projCornerMatrix n₁ (n₁ + n₂) (Nat.le_add_right n₁ n₂) * Matrix.stackRows M₁ M₂ = M₁ := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd n₂ i)]
  · simp [Matrix.stackRows_apply, i.2]
  · intro c _ hc; simp [show i.1 ≠ c.1 from fun hv ↦ hc (Fin.ext hv.symm)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Matrix Jacobi corner matrix $J_m := P_m Q P_p^{\mathsf{T}} P_p Q^{\mathsf{T}} P_m^{\mathsf{T}}$
for $m, p \le n$. -/
def jacobiCornerMatrix (m p n : ℕ) (hm : m ≤ n) (hp : p ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  projCornerMatrix m n hm * Q * (projCornerMatrix p n hp)ᵀ *
    projCornerMatrix p n hp * Qᵀ * (projCornerMatrix m n hm)ᵀ

/-- Definitional unfolding of `jacobiCornerMatrix`. -/
theorem jacobiCornerMatrix_def (m p n : ℕ) (hm : m ≤ n) (hp : p ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    jacobiCornerMatrix m p n hm hp Q =
      projCornerMatrix m n hm * Q * (projCornerMatrix p n hp)ᵀ *
        projCornerMatrix p n hp * Qᵀ * (projCornerMatrix m n hm)ᵀ := by rfl

/-- `jacobiCornerMatrix m p n hm hp Q` is positive semidefinite. -/
theorem posSemidef_jacobiCornerMatrix (m p n : ℕ) (hm : m ≤ n) (hp : p ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    (jacobiCornerMatrix m p n hm hp Q).PosSemidef := by
  have hfac : jacobiCornerMatrix m p n hm hp Q =
      (projCornerMatrix p n hp * Qᵀ * (projCornerMatrix m n hm)ᵀ)ᵀ *
        (projCornerMatrix p n hp * Qᵀ * (projCornerMatrix m n hm)ᵀ) := by
    rw [jacobiCornerMatrix_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hfac, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Block-projection sandwich representation of `gsvdMatrix M₁ M₂`. -/
theorem gsvdMatrix_eq_sandwich_projCornerMatrix {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    let M := Matrix.stackRows M₁ M₂
    let P := projCornerMatrix n₁ (n₁ + n₂) (Nat.le_add_right n₁ n₂)
    gsvdMatrix M₁ M₂ = (CFC.sqrt (Mᵀ * M))⁻¹ * Mᵀ * Pᵀ * P * M * (CFC.sqrt (Mᵀ * M))⁻¹ := by
  intro M P
  have hPM : P * M = M₁ := projCornerMatrix_mul_stackRows M₁ M₂
  have hMPt : Mᵀ * Pᵀ = M₁ᵀ := by rw [← Matrix.transpose_mul, hPM]
  rw [gsvdMatrix_def, ← Matrix.transpose_stackRows_mul_stackRows M₁ M₂]
  change (CFC.sqrt (Mᵀ * M))⁻¹ * (M₁ᵀ * M₁) * (CFC.sqrt (Mᵀ * M))⁻¹ = _
  rw [← hMPt, ← hPM]; simp only [Matrix.mul_assoc]

/-- Upper-left $n_1 \times k$ submatrix of $U$ agrees with $P_{n_1} U P_k^{\mathsf{T}}$. -/
theorem submatrix_upperLeft_eq_projCornerMatrix {n₁ n₂ k : ℕ} (hk : k ≤ n₁ + n₂)
    (U : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ) :
    U.submatrix (Fin.castAdd n₂) (Fin.castLE hk) =
      projCornerMatrix n₁ (n₁ + n₂) (Nat.le_add_right n₁ n₂) * U *
        (projCornerMatrix k (n₁ + n₂) hk)ᵀ := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd n₂ i)]
  · simp only [projCornerMatrix_apply, Fin.val_castAdd, ↓reduceIte, one_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.sum_eq_single (Fin.castLE hk j)]
    · simp [Matrix.submatrix_apply]
    · intro c _ hc; simp [show j.1 ≠ c.1 from fun hv ↦ hc (Fin.ext hv.symm)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro r _ hr; simp [show i.1 ≠ r.1 from fun hv ↦ hr (Fin.ext hv.symm)]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- SVD corner equivalence: if `M = Matrix.stackRows M₁ M₂` has `(Mᵀ * M).PosDef` and
`D.IsFullSVD M` (`k ≤ n₁ + n₂`), then `gsvdMatrix M₁ M₂ = D.V * (Cᵀ * C) * D.Vᵀ`. -/
theorem gsvdMatrix_eq_conj_upperLeftCorner_of_isFullSVD {n₁ n₂ k : ℕ} (hk : k ≤ n₁ + n₂)
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    {D : Matrix.FullSVD (n₁ + n₂) k}
    (hpos : ((Matrix.stackRows M₁ M₂)ᵀ * Matrix.stackRows M₁ M₂).PosDef)
    (hD : D.IsFullSVD (Matrix.stackRows M₁ M₂)) :
    let C := D.U.submatrix (Fin.castAdd n₂) (Fin.castLE hk)
    gsvdMatrix M₁ M₂ = D.V * (Cᵀ * C) * D.Vᵀ := by
  intro C; let M := Matrix.stackRows M₁ M₂
  rw [Matrix.FullSVD.isFullSVD_iff, Matrix.FullSVD.eval_def] at hD
  rcases hD with ⟨hU, hV, hs_nn, _, hM_eq⟩
  let P_k := projCornerMatrix k (n₁ + n₂) hk
  let P_1 := projCornerMatrix n₁ (n₁ + n₂) (Nat.le_add_right n₁ n₂)
  let d : Fin k → ℝ := fun j ↦ D.s ⟨j.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le j.2 hk, j.2⟩⟩
  let D₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal d
  have hsig : D.sigmaMatrix = P_kᵀ * D₀ := by
    ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · dsimp only [P_k, D₀]
      rw [Matrix.transpose_apply, projCornerMatrix_apply, Matrix.diagonal_apply_eq,
        Matrix.FullSVD.sigmaMatrix_apply]
      split_ifs with h1 h2 h3
      · rw [one_mul]; dsimp only [d]; congr 1; exact Fin.ext h1
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · rw [zero_mul]
    · intro c _ hc; dsimp only [D₀]; rw [Matrix.diagonal_apply_ne d hc, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n₁ + n₂)) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hV
  have hPkPkt : P_k * P_kᵀ = 1 := projCornerMatrix_mul_transpose k (n₁ + n₂) hk
  have hD₀_symm : D₀ᵀ = D₀ := Matrix.diagonal_transpose d
  let R := D.V * D₀ * D.Vᵀ
  have hR_nn : 0 ≤ R := by
    refine Matrix.nonneg_iff_posSemidef.mpr ?_
    have hfac : R = (Matrix.diagonal (fun j ↦ Real.sqrt (d j)) * D.Vᵀ)ᵀ *
        (Matrix.diagonal (fun j ↦ Real.sqrt (d j)) * D.Vᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      have hsq : Matrix.diagonal (fun j ↦ Real.sqrt (d j)) *
          (Matrix.diagonal (fun j ↦ Real.sqrt (d j)) * D.Vᵀ) = D₀ * D.Vᵀ := by
        rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 1; ext i j
        by_cases hij : i = j
        · subst hij; simp only [D₀, Matrix.diagonal_apply_eq, ← sq]; exact Real.sq_sqrt (hs_nn _)
        · simp [D₀, hij]
      rw [hsq, ← Matrix.mul_assoc]
    rw [hfac, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hRR : R * R = Mᵀ * M := by
    have hM' : M = D.U * (P_kᵀ * D₀) * D.Vᵀ := by dsimp only [M]; rw [hM_eq, hsig]
    rw [hM']
    simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, hD₀_symm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᵀ D.U (P_kᵀ * (D₀ * D.Vᵀ)), hUtU, Matrix.one_mul,
      ← Matrix.mul_assoc P_k P_kᵀ (D₀ * D.Vᵀ), hPkPkt, Matrix.one_mul,
      ← Matrix.mul_assoc D.Vᵀ D.V (D₀ * D.Vᵀ), hVtV, Matrix.one_mul]
  have hsqrt : CFC.sqrt (Mᵀ * M) = R := by rw [← hRR, CFC.sqrt_mul_self R hR_nn]
  have hMtM_det : (Mᵀ * M).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero
  have hR_det : R.det ≠ 0 :=
    (mul_ne_zero_iff.mp (by rw [← Matrix.det_mul, hRR]; exact hMtM_det)).1
  have hD₀_det : IsUnit D₀.det := by
    rw [isUnit_iff_ne_zero]; intro h0; apply hR_det
    dsimp only [R]; rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
  have hR_inv : R⁻¹ = D.V * D₀⁻¹ * D.Vᵀ := by
    apply Matrix.inv_eq_right_inv
    calc (D.V * D₀ * D.Vᵀ) * (D.V * D₀⁻¹ * D.Vᵀ)
        = D.V * (D₀ * ((D.Vᵀ * D.V) * (D₀⁻¹ * D.Vᵀ))) := by simp only [Matrix.mul_assoc]
      _ = D.V * ((D₀ * D₀⁻¹) * D.Vᵀ) := by rw [hVtV, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv D₀ hD₀_det, Matrix.one_mul, hVVt]
  have hMRinv : M * R⁻¹ = D.U * P_kᵀ * D.Vᵀ := by
    dsimp only [M]; rw [hM_eq, hsig, hR_inv]
    calc D.U * (P_kᵀ * D₀) * D.Vᵀ * (D.V * D₀⁻¹ * D.Vᵀ)
        = D.U * (P_kᵀ * (D₀ * ((D.Vᵀ * D.V) * (D₀⁻¹ * D.Vᵀ)))) := by simp only [Matrix.mul_assoc]
      _ = D.U * (P_kᵀ * ((D₀ * D₀⁻¹) * D.Vᵀ)) := by rw [hVtV, Matrix.one_mul, Matrix.mul_assoc]
      _ = D.U * P_kᵀ * D.Vᵀ := by
        rw [Matrix.mul_nonsing_inv D₀ hD₀_det, Matrix.one_mul, Matrix.mul_assoc]
  have hM₁Rinv : M₁ * (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹ = C * D.Vᵀ := by
    rw [← Matrix.transpose_stackRows_mul_stackRows M₁ M₂]
    change M₁ * (CFC.sqrt (Mᵀ * M))⁻¹ = C * D.Vᵀ
    rw [hsqrt, ← projCornerMatrix_mul_stackRows M₁ M₂]
    change (P_1 * M) * R⁻¹ = C * D.Vᵀ
    rw [Matrix.mul_assoc P_1 M R⁻¹, hMRinv]
    have hC : C = P_1 * D.U * P_kᵀ := submatrix_upperLeft_eq_projCornerMatrix hk D.U
    rw [hC]; simp only [Matrix.mul_assoc]
  rw [gsvdMatrix_eq_transpose_mul_self, hM₁Rinv, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Characteristic polynomial of `gsvdMatrix M₁ M₂` equals that of `Cᵀ * C` for the upper-left
$n_1 \times k$ submatrix `C` of `D.U`. -/
theorem detSubCharPoly_gsvdMatrix_eq_upperLeftCorner_of_isFullSVD {n₁ n₂ k : ℕ}
    (hk : k ≤ n₁ + n₂) {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    {D : Matrix.FullSVD (n₁ + n₂) k}
    (hpos : ((Matrix.stackRows M₁ M₂)ᵀ * Matrix.stackRows M₁ M₂).PosDef)
    (hD : D.IsFullSVD (Matrix.stackRows M₁ M₂)) :
    let C := D.U.submatrix (Fin.castAdd n₂) (Fin.castLE hk)
    detSubCharPoly (gsvdMatrix M₁ M₂) = detSubCharPoly (Cᵀ * C) := by
  intro C
  have hW := gsvdMatrix_eq_conj_upperLeftCorner_of_isFullSVD hk hpos hD
  have hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D _).mp hD).2.1
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hV
  apply Polynomial.funext; intro x
  rw [eval_detSubCharPoly, eval_detSubCharPoly, hW]
  have hpen : x • (1 : Matrix (Fin k) (Fin k) ℝ) - D.V * (Cᵀ * C) * D.Vᵀ =
      D.V * (x • (1 : Matrix (Fin k) (Fin k) ℝ) - Cᵀ * C) * D.Vᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVt]
  have hdetV : D.V.det * D.Vᵀ.det = 1 := by rw [← Matrix.det_mul, hVVt, Matrix.det_one]
  rw [hpen, Matrix.det_mul, Matrix.det_mul]
  calc D.V.det * (x • (1 : Matrix (Fin k) (Fin k) ℝ) - Cᵀ * C).det * D.Vᵀ.det
      = (D.V.det * D.Vᵀ.det) * (x • (1 : Matrix (Fin k) (Fin k) ℝ) - Cᵀ * C).det := by ring
    _ = (x • (1 : Matrix (Fin k) (Fin k) ℝ) - Cᵀ * C).det := by rw [hdetV, one_mul]

/-- `Cᵀ * C` for the upper-left $n_1 \times k$ submatrix of `U` equals `jacobiCornerMatrix ... Uᵀ`.
-/
theorem upperLeftCorner_transpose_mul_self_eq_jacobiCornerMatrix {n₁ n₂ k : ℕ}
    (hk : k ≤ n₁ + n₂) (U : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ) :
    let C := U.submatrix (Fin.castAdd n₂) (Fin.castLE hk)
    Cᵀ * C = jacobiCornerMatrix k n₁ (n₁ + n₂) hk (Nat.le_add_right n₁ n₂) Uᵀ := by
  intro C
  have hC : C = projCornerMatrix n₁ (n₁ + n₂) (Nat.le_add_right n₁ n₂) * U *
      (projCornerMatrix k (n₁ + n₂) hk)ᵀ := submatrix_upperLeft_eq_projCornerMatrix hk U
  rw [hC, jacobiCornerMatrix_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem pderiv_aeval_X0_add_X1 (i : Fin 2) (g : ℝ[X]) :
    MvPolynomial.pderiv i
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) g) =
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
        (Polynomial.derivative g) := by
  have hd : MvPolynomial.pderiv i
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) = 1 := by
    match i with
    | 0 => simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    | 1 => simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  induction g using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a ih =>
      have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by rw [pow_succ, ← mul_assoc]
      rw [hmul, map_mul, MvPolynomial.pderiv_mul, ih]
      conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul]
      rw [Polynomial.aeval_X, hd, mul_one]

private theorem eval_aeval_X0_add_X1 (g : ℝ[X]) (x u : ℝ) :
    MvPolynomial.eval ![x, u]
        (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) g) =
      g.eval (x + u) := by
  induction g using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a ih =>
      have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by rw [pow_succ, ← mul_assoc]
      rw [hmul, map_mul, map_mul, ih]; simp

private theorem aeval_zero_X_aeval_X0_add_X1 (g : ℝ[X]) :
    MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X]
      (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) g) = g := by
  induction g using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a ih =>
      have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by rw [pow_succ, ← mul_assoc]
      rw [hmul, map_mul, map_mul, ih, Polynomial.aeval_X]; simp

private theorem stackRows_isometric_iff {n₁ n₂ k : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin k) ℝ) (A₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    (Matrix.stackRows A₁ A₂)ᵀ * Matrix.stackRows A₁ A₂ = 1 ↔ A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1 := by
  rw [Matrix.transpose_stackRows_mul_stackRows]

/-- Bivariate polynomial identity for `jacobiSubstPoly (genCharPoly A₁ A₂)` when
`A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1`: $h(x, u) = \det[(x + u) I_k - A_1^{\mathsf{T}} A_1]$. -/
theorem jacobiSubstPoly_genCharPoly_eq_aeval {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hA : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1) :
    jacobiSubstPoly (genCharPoly A₁ A₂) =
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
        (detSubCharPoly (A₁ᵀ * A₁)) := by
  apply MvPolynomial.funext; intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, eval_jacobiSubstPoly, eval_genCharPoly, eval_aeval_X0_add_X1, eval_detSubCharPoly]
  rw [eq_sub_of_add_eq' hA]; congr 1; module

/-- Pointwise evaluation $h(x, u) = \det[(x + u) I_k - A_1^{\mathsf{T}} A_1]$ under
`A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1`. -/
theorem eval_jacobiSubstPoly_isometric {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hA : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1) (x u : ℝ) :
    MvPolynomial.eval ![x, u] (jacobiSubstPoly (genCharPoly A₁ A₂)) =
      ((x + u) • (1 : Matrix (Fin k) (Fin k) ℝ) - A₁ᵀ * A₁).det := by
  rw [jacobiSubstPoly_genCharPoly_eq_aeval hA, eval_aeval_X0_add_X1, eval_detSubCharPoly]

/-- Univariate slice $h(0, u)$ under `A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1` equals `detSubCharPoly (A₁ᵀ * A₁)`.
-/
theorem jacobiSubstPoly_slice_zero_eq_detSubCharPoly {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hA : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1) :
    MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X] (jacobiSubstPoly (genCharPoly A₁ A₂)) =
      detSubCharPoly (A₁ᵀ * A₁) := by
  rw [jacobiSubstPoly_genCharPoly_eq_aeval hA, aeval_zero_X_aeval_X0_add_X1]

/-- Under isometric stacked columns `A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1`, `∂_x h = ∂_u h` identically for
`h = jacobiSubstPoly (genCharPoly A₁ A₂)`. -/
theorem pderiv_zero_jacobiSubstPoly_eq_pderiv_one {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hA : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1) :
    let h := jacobiSubstPoly (genCharPoly A₁ A₂)
    MvPolynomial.pderiv 0 h = MvPolynomial.pderiv 1 h ∧
      ∀ u : ℝ, MvPolynomial.eval ![0, u] (MvPolynomial.pderiv 0 h) =
        MvPolynomial.eval ![0, u] (MvPolynomial.pderiv 1 h) := by
  intro h
  have hp : MvPolynomial.pderiv 0 h = MvPolynomial.pderiv 1 h := by
    dsimp only [h]
    rw [jacobiSubstPoly_genCharPoly_eq_aeval hA, pderiv_aeval_X0_add_X1, pderiv_aeval_X0_add_X1]
  exact ⟨hp, fun u ↦ by rw [hp]⟩

/-- Second-derivative symmetry `h_{12} = h_{22}` under `A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1`. -/
theorem pderiv_mixed_jacobiSubstPoly_eq_pderiv_second {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hA : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1) :
    let h := jacobiSubstPoly (genCharPoly A₁ A₂)
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h) =
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 h) ∧
      ∀ u : ℝ, MvPolynomial.eval ![0, u] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h)) =
        MvPolynomial.eval ![0, u] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 h)) := by
  intro h
  have hp := congrArg (MvPolynomial.pderiv 1) (pderiv_zero_jacobiSubstPoly_eq_pderiv_one hA).1
  exact ⟨hp, fun u ↦ by rw [hp]⟩

/-- Nodal logarithmic derivative evaluation for `jacobiSubstPoly (genCharPoly A₁ A₂)` under
isometric stacked columns. -/
theorem isometric_jacobiSubstPoly_nodal_deriv {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ} {lam : Fin k → ℝ}
    (hA : (Matrix.stackRows A₁ A₂)ᵀ * Matrix.stackRows A₁ A₂ = 1)
    (hnodal : MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X]
      (jacobiSubstPoly (genCharPoly A₁ A₂)) = nodalPoly lam)
    (hdistinct : Pairwise fun i j ↦ lam i ≠ lam j) (i : Fin k) :
    let h := jacobiSubstPoly (genCharPoly A₁ A₂)
    (∀ u : ℝ, MvPolynomial.eval ![0, u] (MvPolynomial.pderiv 0 h) =
        MvPolynomial.eval ![0, u] (MvPolynomial.pderiv 1 h)) ∧
      MvPolynomial.eval ![0, lam i] (MvPolynomial.pderiv 0 h) ≠ 0 ∧
      MvPolynomial.eval ![0, lam i] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h)) /
          MvPolynomial.eval ![0, lam i] (MvPolynomial.pderiv 0 h) =
        ∑ j ∈ Finset.univ.erase i, 2 / (lam i - lam j) := by
  intro h
  have hA' : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1 := (stackRows_isometric_iff A₁ A₂).mp hA
  have hg : detSubCharPoly (A₁ᵀ * A₁) = nodalPoly lam := by
    rw [← jacobiSubstPoly_slice_zero_eq_detSubCharPoly hA']; exact hnodal
  have hh_eq : h = Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
      (nodalPoly lam) := by dsimp only [h]; rw [jacobiSubstPoly_genCharPoly_eq_aeval hA', hg]
  have hev1 : MvPolynomial.eval ![0, lam i] (MvPolynomial.pderiv 0 h) =
      (Polynomial.derivative (nodalPoly lam)).eval (lam i) := by
    rw [hh_eq, pderiv_aeval_X0_add_X1, eval_aeval_X0_add_X1, zero_add]
  have hev12 : MvPolynomial.eval ![0, lam i] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 h)) =
      (Polynomial.derivative^[2] (nodalPoly lam)).eval (lam i) := by
    rw [hh_eq, pderiv_aeval_X0_add_X1, pderiv_aeval_X0_add_X1, eval_aeval_X0_add_X1, zero_add]; rfl
  refine ⟨(pderiv_zero_jacobiSubstPoly_eq_pderiv_one hA').2, ?_, ?_⟩
  · rw [hev1]; exact eval_derivative_nodalPoly_ne_zero hdistinct i
  · rw [hev12, hev1]; exact eval_second_derivative_div_derivative_nodalPoly hdistinct i

/-- Algebraic equivalence of the two Jacobi root-velocity expressions and
`jacobiDrift 1 (n₁ : ℝ) (n₂ : ℝ) lam i` for distinct nodes `lam`. -/
theorem jacobi_drift_algebraic_eq (n₁ n₂ : ℕ) {k : ℕ} {lam : Fin k → ℝ}
    (hdistinct : Pairwise fun a b ↦ lam a ≠ lam b) (i : Fin k) :
    -((n₁ : ℝ) - (k : ℝ) + 1) * (lam i - 1) - ((n₂ : ℝ) - (k : ℝ) + 1) * lam i -
        ∑ j ∈ Finset.univ.erase i, 2 * lam i * (lam i - 1) / (lam i - lam j) =
      -(n₁ : ℝ) * (lam i - 1) - (n₂ : ℝ) * lam i +
        ∑ j ∈ Finset.univ.erase i,
          (lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j) ∧
      -(n₁ : ℝ) * (lam i - 1) - (n₂ : ℝ) * lam i +
          ∑ j ∈ Finset.univ.erase i,
            (lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j) =
        jacobiDrift 1 (n₁ : ℝ) (n₂ : ℝ) lam i := by
  refine ⟨?_, by rw [jacobiDrift_apply]; ring⟩
  have hsum_diff : (∑ j ∈ Finset.univ.erase i,
      ((lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j) +
        2 * lam i * (lam i - 1) / (lam i - lam j))) = ((k : ℝ) - 1) * (2 * lam i - 1) := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j) +
          2 * lam i * (lam i - 1) / (lam i - lam j) = 2 * lam i - 1 := fun j hj ↦ by
      have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hdistinct (Finset.mem_erase.mp hj).1.symm)
      field_simp [hne]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hk_pos : 1 ≤ k := by have := i.2; omega
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [Finset.sum_add_distrib] at hsum_diff; linarith

/-- Reduction of the finite free Jacobi root velocity under isometric stacked columns to the
classical $\beta = 1$ Jacobi SDE drift `jacobiDrift 1 (n₁ : ℝ) (n₂ : ℝ) lam i`. -/
theorem isometric_jacobi_root_deriv_eq_jacobiDrift {n₁ n₂ k : ℕ}
    {A₁ : Matrix (Fin n₁) (Fin k) ℝ} {A₂ : Matrix (Fin n₂) (Fin k) ℝ}
    {lam : Fin k → ℝ} (i : Fin k)
    (hA : (Matrix.stackRows A₁ A₂)ᵀ * Matrix.stackRows A₁ A₂ = 1)
    (hnodal : MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X]
      (jacobiSubstPoly (genCharPoly A₁ A₂)) = nodalPoly lam)
    (hdistinct : Pairwise fun a b ↦ lam a ≠ lam b) {wtilde : ℝ → ℝ} {w' : ℝ}
    (hw : HasDerivAt wtilde w' 0) (hw0 : wtilde 0 = lam i)
    (hroot : ∀ᶠ θ in 𝓝 0,
      MvPolynomial.eval ![0, wtilde θ - 1, wtilde θ]
        (qThetaOper n₁ n₂ θ (genCharPoly A₁ A₂)) = 0) :
    (w' = -((n₁ : ℝ) - (k : ℝ) + 1) * (lam i - 1) - ((n₂ : ℝ) - (k : ℝ) + 1) * lam i -
        ∑ j ∈ Finset.univ.erase i, 2 * lam i * (lam i - 1) / (lam i - lam j)) ∧
      (w' = -(n₁ : ℝ) * (lam i - 1) - (n₂ : ℝ) * lam i +
        ∑ j ∈ Finset.univ.erase i,
          (lam i * (1 - lam j) + lam j * (1 - lam i)) / (lam i - lam j)) ∧
      w' = jacobiDrift 1 (n₁ : ℝ) (n₂ : ℝ) lam i := by
  obtain ⟨h12_eq, hh1_ne, hdiv⟩ := isometric_jacobiSubstPoly_nodal_deriv hA hnodal hdistinct i
  have hh1_w0 : MvPolynomial.eval ![0, wtilde 0]
      (MvPolynomial.pderiv 0 (jacobiSubstPoly (genCharPoly A₁ A₂))) ≠ 0 := by rwa [hw0]
  have hode := jacobi_genCharPoly_root_ode_at_zero A₁ A₂ hw hroot hh1_w0
  dsimp only at hode
  rw [hw0, ← h12_eq (lam i), div_self hh1_ne, mul_one, hdiv, Finset.mul_sum] at hode
  have hode' : w' = -((n₁ : ℝ) - (k : ℝ) + 1) * (lam i - 1) - ((n₂ : ℝ) - (k : ℝ) + 1) * lam i -
      ∑ j ∈ Finset.univ.erase i, 2 * lam i * (lam i - 1) / (lam i - lam j) := by
    rw [hode]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨halg1, halg2⟩ := jacobi_drift_algebraic_eq n₁ n₂ hdistinct i
  exact ⟨hode', hode'.trans halg1, (hode'.trans halg1).trans halg2⟩

/-- Concrete intended-domain non-vacuity witness on $2 \times 2$ real matrices with distinct
squared GSV roots $\lambda = (9/25, 16/25) \in (0, 1)^2$. -/
theorem exists_isometric_stackRows_distinct_roots :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      (Matrix.stackRows A₁ A₂)ᵀ * Matrix.stackRows A₁ A₂ = 1 ∧
      (∀ i, 0 < lam i ∧ lam i < 1) ∧
      (Pairwise fun i j ↦ lam i ≠ lam j) ∧
      MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X] (jacobiSubstPoly (genCharPoly A₁ A₂)) =
        nodalPoly lam := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 5, 4 / 5]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 5, 3 / 5]
  let lam : Fin 2 → ℝ := ![9 / 25, 16 / 25]
  have hgram : A₁ᵀ * A₁ + A₂ᵀ * A₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁, A₂, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A₁, A₂, lam, (stackRows_isometric_iff A₁ A₂).mpr hgram, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [lam]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [lam]
  · rw [jacobiSubstPoly_slice_zero_eq_detSubCharPoly hgram]
    apply Polynomial.funext; intro x
    rw [eval_detSubCharPoly, eval_nodalPoly, Fin.prod_univ_two]
    have hpen : x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁ᵀ * A₁ =
        Matrix.diagonal ![x - 9 / 25, x - 16 / 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hpen, Matrix.det_diagonal, Fin.prod_univ_two]; simp [lam]

end MatrixJacobiRevisited

end Papers.arxiv_2205_00495
