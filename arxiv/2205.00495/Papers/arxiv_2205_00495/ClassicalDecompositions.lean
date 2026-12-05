module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Papers.arxiv_2205_00495.GaussianPerturbation
public import Papers.arxiv_2205_00495.HermiteConvolution

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.RingTheory.Binomial

/-!
# Classical Laguerre and Jacobi Decompositions

This module formalizes Section 4.3 of Adam W. Marcus,
*Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Unperturbed expected generalized characteristic polynomial**
   (`expect_genCharPoly_unit_noise`).
2. **SVD--Laguerre decomposition and differential operator identity**
   (`one_sub_derivative_pow_X_pow_eq_genLaguerre`, `expect_svdCharPoly_unit_noise_eq_genLaguerre`,
   `integral_det_svd_unit_noise_eq_genLaguerre`).
3. **GSVD--Jacobi decomposition and source discrepancy counterexample**
   (`expect_gsvdCharPoly_unit_noise_eq_jacobiPoly`,
   `integral_det_gsvd_unit_noise_eq_jacobiPoly`,
   `counterexample_gsvd_jacobi_without_factorial`).

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 4.3 (`\label{sec:classical}`, lines 1353--1384):
- Unperturbed bivariate identity: `expect_genCharPoly_unit_noise`.
- SVD--Laguerre display: `one_sub_derivative_pow_X_pow_eq_genLaguerre`,
  `expect_svdCharPoly_unit_noise_eq_genLaguerre`, `integral_det_svd_unit_noise_eq_genLaguerre`.
- GSVD--Jacobi display: `expect_gsvdCharPoly_unit_noise_eq_jacobiPoly`,
  `integral_det_gsvd_unit_noise_eq_jacobiPoly`, `counterexample_gsvd_jacobi_without_factorial`.

## Formalization Notes

- **Section 4.3, unnumbered GSVD--Jacobi display (`arXiv:2205.00495v1`, `main.super.tex`
  lines 1376--1379)**: $(1 + (z - 1)\partial_x)^{n_1}(1 + z\partial_x)^{n_2}\{x^k\}$ omits
  evaluation at $x = 0$, and $P_k^{(n_2 - k, n_1 - k)}(2x - 1)$ writes $2x - 1$ for $2z - 1$ and
  omits the factor $k!$, witnessed at $n_1 = n_2 = k = 2$, $z = 1$ on `rademacherPairMeasure 2 2 2`
  by `counterexample_gsvd_jacobi_without_factorial` and repaired by
  `expect_gsvdCharPoly_unit_noise_eq_jacobiPoly` and `integral_det_gsvd_unit_noise_eq_jacobiPoly`.
-/

public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped Matrix Nat Polynomial

/-! ### Classical Laguerre and Jacobi Decompositions and Source Discrepancy Counterexample -/

section ClassicalDecompositions

private theorem X_zero_pow_eq_monomial (k : ℕ) :
    (MvPolynomial.X 0 ^ k : MvPolynomial (Fin 3) ℝ) = MvPolynomial.monomial (fin3Exp k 0 0) 1 := by
  have h := monomialXYZ_eq_monomial k 0 0
  rwa [monomialXYZ_def, pow_zero, mul_one, pow_zero, mul_one] at h

private theorem aeval_monomial_fin3Exp (w : Fin 3 → ℝ[X]) (a b c : ℕ) (r : ℝ) :
    MvPolynomial.aeval w (MvPolynomial.monomial (fin3Exp a b c) r) =
      Polynomial.C r * w 0 ^ a * w 1 ^ b * w 2 ^ c := by
  rw [← mul_one r, ← smul_eq_mul, ← MvPolynomial.smul_monomial, ← monomialXYZ_eq_monomial,
    monomialXYZ_def, map_smul, Polynomial.smul_eq_C_mul, smul_eq_mul, mul_one, map_mul, map_mul,
    map_pow, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    ← mul_assoc, ← mul_assoc]

/-- Expected generalized characteristic polynomial of unperturbed unit-variance noise:
$\mathbb{E}[p_{X_1, X_2}(x, y, z)] = (1 + y \partial_x)^{n_1}(1 + z \partial_x)^{n_2}\{x^k\}$. -/
theorem expect_genCharPoly_unit_noise {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) :
    expectMvPoly μ (fun ω ↦ genCharPoly (X₁ ω) (X₂ ω)) =
      ((1 + yMulDx) ^ n₁) (((1 + zMulDx) ^ n₂) (MvPolynomial.X 0 ^ k)) := by
  have h := expect_genCharPoly_perturbation (0 : Matrix (Fin n₁) (Fin k) ℝ)
    (0 : Matrix (Fin n₂) (Fin k) ℝ) hX₁ hX₂ h12 zero_le_one
  simp only [Real.sqrt_one, one_smul, zero_add, genCharPoly_zero_zero] at h
  rw [h, X_zero_pow_eq_monomial, qThetaOper_monomial, fin3Exp_apply_one, fin3Exp_apply_two,
    Nat.sub_zero, Nat.sub_zero, one_smul, one_smul]

private theorem integrable_coeff_genCharPoly_noise {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (e : Fin 3 →₀ ℕ) :
    Integrable (fun ω ↦ (genCharPoly (X₁ ω) (X₂ ω)).coeff e) μ := by
  classical
  let L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ := (uOperY n₁).comp (uOperZ n₂)
  have hcoef : ∀ ω, (genCharPoly (X₁ ω) (X₂ ω)).coeff e =
      ∑ m ∈ suppBound k n₁ n₂, (transGenCharPoly (X₁ ω) (X₂ ω)).coeff m *
        (L (MvPolynomial.monomial m 1)).coeff e := fun ω ↦ by
    rw [← uOperY_uOperZ_transGenCharPoly]
    change (L (transGenCharPoly (X₁ ω) (X₂ ω))).coeff e = _
    conv_lhs => rw [(transGenCharPoly (X₁ ω) (X₂ ω)).as_sum, map_sum, MvPolynomial.coeff_sum]
    have hsub : (∑ m ∈ (transGenCharPoly (X₁ ω) (X₂ ω)).support,
        (L (MvPolynomial.monomial m ((transGenCharPoly (X₁ ω) (X₂ ω)).coeff m))).coeff e) =
        ∑ m ∈ suppBound k n₁ n₂,
          (L (MvPolynomial.monomial m ((transGenCharPoly (X₁ ω) (X₂ ω)).coeff m))).coeff e :=
      Finset.sum_subset (support_transGenCharPoly_subset _ _) fun m _ hm ↦ by
        simp [MvPolynomial.notMem_support_iff.mp hm]
    rw [hsub]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← mul_one ((transGenCharPoly (X₁ ω) (X₂ ω)).coeff m), ← smul_eq_mul,
      ← MvPolynomial.smul_monomial, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  simp_rw [hcoef]
  exact integrable_finsetSum _ fun m _ ↦ (integrable_coeff_transGenCharPoly_memLp
    (fun x y ↦ hX₁.memLp_entry x y (2 * k))
    (fun x y ↦ hX₂.memLp_entry x y (2 * k)) m).mul_const _

private theorem eval_aeval_poly {w : Fin 3 → ℝ[X]} (P : MvPolynomial (Fin 3) ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval w P) =
      MvPolynomial.eval (fun i ↦ Polynomial.eval t (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp => simp [ihp]

private theorem aeval_svd_expect_genCharPoly {n₁ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) :
    MvPolynomial.aeval ![Polynomial.X, (-1 : ℝ[X]), 0]
      (expectMvPoly μ (fun ω ↦ genCharPoly (X₁ ω) (0 : Matrix (Fin 0) (Fin k) ℝ))) =
      expectPoly μ (fun ω ↦ detSubCharPoly ((X₁ ω)ᵀ * X₁ ω)) := by
  let L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ[X] :=
    (MvPolynomial.aeval ![Polynomial.X, (-1 : ℝ[X]), 0]).toLinearMap
  have hX₂ := isSymmetricUnitVarMatrix_zero_fin0 (k := k) μ
  have hL : ∀ M : Matrix (Fin n₁) (Fin k) ℝ,
      L (genCharPoly M (0 : Matrix (Fin 0) (Fin k) ℝ)) = detSubCharPoly (Mᵀ * M) := fun M ↦ by
    apply Polynomial.funext; intro t
    change Polynomial.eval t (MvPolynomial.aeval ![Polynomial.X, (-1 : ℝ[X]), 0] _) = _
    rw [eval_aeval_poly, eval_detSubCharPoly]
    have hv : (fun i : Fin 3 ↦ Polynomial.eval t (![Polynomial.X, (-1 : ℝ[X]), 0] i)) =
        ![t, -1, 0] := by ext i; fin_cases i <;> simp
    rw [hv, eval_genCharPoly]; simp [sub_eq_add_neg]
  have hmap := map_linearMap_to_poly_expectMvPoly_of_support_subset μ L
    (F := fun ω ↦ genCharPoly (X₁ ω) (0 : Matrix (Fin 0) (Fin k) ℝ)) (S := suppBound k n₁ 0)
    (fun ω m hm ↦ MvPolynomial.notMem_support_iff.mp fun h ↦ hm (support_genCharPoly_subset _ _ h))
    (fun m _ ↦ integrable_coeff_genCharPoly_noise hX₁ hX₂ m)
  simpa [L, hL] using hmap

private theorem sum_choose_descFactorial_eq_genLaguerre (n₁ k : ℕ) :
    (∑ r ∈ Finset.range (n₁ + 1),
      Polynomial.C ((n₁.choose r : ℝ) * (k.descFactorial r : ℝ) * (-1 : ℝ) ^ r) *
        Polynomial.X ^ (k - r)) =
      ((-1 : ℝ) ^ k * (k ! : ℝ)) • Polynomial.genLaguerre ℝ ((n₁ : ℝ) - (k : ℝ)) k := by
  rw [Polynomial.genLaguerre_def, sub_add_cancel, Finset.smul_sum]
  have htrunc : (∑ r ∈ Finset.range (n₁ + 1),
      Polynomial.C ((n₁.choose r : ℝ) * (k.descFactorial r : ℝ) * (-1 : ℝ) ^ r) *
        Polynomial.X ^ (k - r)) =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C ((n₁.choose r : ℝ) * (k.descFactorial r : ℝ) * (-1 : ℝ) ^ r) *
          Polynomial.X ^ (k - r) := by
    by_cases hnk : n₁ ≤ k
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : n₁ < r), Nat.cast_zero, zero_mul, zero_mul,
        map_zero, zero_mul]
    · symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot ↦ ?_
      rw [Finset.mem_range] at hnot
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < r), Nat.cast_zero, mul_zero,
        zero_mul, map_zero, zero_mul]
  rw [htrunc, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hjk, Ring.choose_natCast,
    ← smul_mul_assoc, Polynomial.smul_eq_C_mul, ← map_mul]
  congr 2
  have hfac : (j ! : ℝ) * (k.descFactorial (k - j) : ℝ) = (k ! : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose k (k - j)
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k j)
    have h3 : j ! * k.descFactorial (k - j) = k ! := by
      rw [h1, Nat.sub_sub_self hjk] at *; linarith
    exact_mod_cast h3
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k - j) := by
    have hk : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
    conv_lhs => rw [hk, pow_add]
    rw [mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, mul_one]
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  calc (n₁.choose (k - j) : ℝ) * (k.descFactorial (k - j) : ℝ) * (-1 : ℝ) ^ (k - j)
      = (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * ((j ! : ℝ) * (k.descFactorial (k - j) : ℝ)) *
          (n₁.choose (k - j) : ℝ) / (j ! : ℝ) := by rw [hsign]; field_simp [hjf]
    _ = ((-1 : ℝ) ^ k * (k ! : ℝ)) *
          ((-1 : ℝ) ^ j * (n₁.choose (k - j) : ℝ) / (j ! : ℝ)) := by rw [hfac]; ring

/-- Univariate differential operator representation of the generalized Laguerre polynomial:
$((1 - \partial_x)^{n_1})\{x^k\} = (-1)^k k!\, L_k^{(n_1 - k)}(x)$ in $\mathbb{R}[x]$. -/
theorem one_sub_derivative_pow_X_pow_eq_genLaguerre (n₁ k : ℕ) :
    ((1 - Polynomial.derivative (R := ℝ)) ^ n₁) (Polynomial.X ^ k) =
      ((-1 : ℝ) ^ k * (k ! : ℝ)) • Polynomial.genLaguerre ℝ ((n₁ : ℝ) - (k : ℝ)) k := by
  have hneg_pow : ∀ (r m : ℕ), ((-Polynomial.derivative (R := ℝ)) ^ r) (Polynomial.X ^ m) =
      Polynomial.C ((m.descFactorial r : ℝ) * (-1 : ℝ) ^ r) * Polynomial.X ^ (m - r) := by
    intro r
    induction r with
    | zero => intro m; simp
    | succ r ih =>
      intro m
      rw [pow_succ', mul_apply_eq_comp, ih m, LinearMap.neg_apply,
        Polynomial.derivative_C_mul_X_pow]
      have hdf : m.descFactorial (r + 1) = (m - r) * m.descFactorial r :=
        Nat.descFactorial_succ m r
      have hsr : (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) := by rw [pow_succ]; ring
      rw [hdf, hsr, Nat.sub_sub, Nat.add_comm r 1]
      simp [map_neg, map_mul, mul_assoc, mul_comm]
  have hcomm : Commute (-Polynomial.derivative (R := ℝ)) (1 : Module.End ℝ ℝ[X]) :=
    Commute.one_right _
  rw [sub_eq_neg_add, hcomm.add_pow, LinearMap.sum_apply, ← sum_choose_descFactorial_eq_genLaguerre]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_pow, mul_one]
  have hnat : ∀ y : ℝ[X], ((n₁.choose r : Module.End ℝ ℝ[X])) y = (n₁.choose r : ℝ) • y :=
    fun y ↦ by
      induction n₁.choose r with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, LinearMap.add_apply, ih, one_apply_eq_self, Nat.cast_succ,
          add_smul, one_smul]
  rw [mul_apply_eq_comp, hnat, map_smul, hneg_pow r k, Polynomial.smul_eq_C_mul, ← mul_assoc,
    ← map_mul]
  congr 2; ring

/-- SVD--Laguerre decomposition: for a symmetric unit-variance random matrix
$X_1 \in \mathcal{M}_{n_1, k}(\mathbb{R})$,
$\mathbb{E}[\det(x I_k - X_1^{\mathsf{T}} X_1)] =
(-1)^k k!\, L_k^{(n_1 - k)}(x)$. -/
theorem expect_svdCharPoly_unit_noise_eq_genLaguerre {n₁ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} (hX₁ : IsSymmetricUnitVarMatrix μ X₁) :
    expectPoly μ (fun ω ↦ detSubCharPoly ((X₁ ω)ᵀ * X₁ ω)) =
      ((-1 : ℝ) ^ k * (k ! : ℝ)) • Polynomial.genLaguerre ℝ ((n₁ : ℝ) - (k : ℝ)) k := by
  have hX₂ := isSymmetricUnitVarMatrix_zero_fin0 (k := k) μ
  rw [← aeval_svd_expect_genCharPoly hX₁,
    expect_genCharPoly_unit_noise hX₁ hX₂ (indepFun_const_right X₁ 0), pow_zero, one_apply_eq_self,
    show (1 + yMulDx) = 1 + (1 : ℝ) • yMulDx by simp, X_zero_pow_eq_monomial,
    one_add_smul_yMulDx_pow_monomial, map_sum, ← sum_choose_descFactorial_eq_genLaguerre]
  simp_rw [zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [aeval_monomial_fin3Exp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    pow_zero, mul_one, one_mul, one_pow]
  have hm1 : (-1 : ℝ[X]) ^ r = Polynomial.C ((-1 : ℝ) ^ r) := by
    rw [← Polynomial.C_1, ← map_neg, ← map_pow]
  rw [hm1, mul_right_comm, ← map_mul]

/-- Pointwise integral form of the SVD--Laguerre decomposition. -/
theorem integral_det_svd_unit_noise_eq_genLaguerre {n₁ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (x : ℝ) :
    ∫ ω, (x • (1 : Matrix (Fin k) (Fin k) ℝ) - (X₁ ω)ᵀ * X₁ ω).det ∂μ =
      (-1 : ℝ) ^ k * (k ! : ℝ) *
        (Polynomial.genLaguerre ℝ ((n₁ : ℝ) - (k : ℝ)) k).eval x := by
  have hpoly := congrArg (Polynomial.eval x) (expect_svdCharPoly_unit_noise_eq_genLaguerre hX₁)
  have hX₂ := isSymmetricUnitVarMatrix_zero_fin0 (k := k) μ
  rw [← aeval_svd_expect_genCharPoly hX₁, eval_aeval_poly] at hpoly
  have hvx : (fun i : Fin 3 ↦ Polynomial.eval x (![Polynomial.X, (-1 : ℝ[X]), 0] i)) =
      ![x, -1, 0] := by ext i; fin_cases i <;> simp
  rw [hvx, eval_expectMvPoly_of_support_subset μ (S := suppBound k n₁ 0)
    (fun ω m hm ↦ MvPolynomial.notMem_support_iff.mp fun h ↦ hm (support_genCharPoly_subset _ _ h))
    (fun m _ ↦ integrable_coeff_genCharPoly_noise hX₁ hX₂ m), Polynomial.eval_smul,
    smul_eq_mul] at hpoly
  simpa only [eval_genCharPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, neg_one_smul, zero_smul, add_zero, ← sub_eq_add_neg] using hpoly

private theorem aeval_gsvd_expect_genCharPoly {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂) :
    MvPolynomial.aeval ![0, Polynomial.X - 1, Polynomial.X]
      (expectMvPoly μ (fun ω ↦ genCharPoly (X₁ ω) (X₂ ω))) =
      expectPoly μ (fun ω ↦
        (((Polynomial.X - 1 : ℝ[X]) • ((X₁ ω)ᵀ * X₁ ω).map Polynomial.C) +
          (Polynomial.X : ℝ[X]) • ((X₂ ω)ᵀ * X₂ ω).map Polynomial.C).det) := by
  let L : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ[X] :=
    (MvPolynomial.aeval ![0, Polynomial.X - 1, Polynomial.X]).toLinearMap
  have hL : ∀ (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ),
      L (genCharPoly M₁ M₂) =
        (((Polynomial.X - 1 : ℝ[X]) • (M₁ᵀ * M₁).map Polynomial.C) +
          (Polynomial.X : ℝ[X]) • (M₂ᵀ * M₂).map Polynomial.C).det := fun M₁ M₂ ↦ by
    apply Polynomial.funext; intro z
    change Polynomial.eval z (MvPolynomial.aeval ![0, Polynomial.X - 1, Polynomial.X] _) = _
    rw [eval_aeval_poly]
    have hv : (fun i : Fin 3 ↦ Polynomial.eval z (![0, Polynomial.X - 1, Polynomial.X] i)) =
        ![0, z - 1, z] := by ext i; fin_cases i <;> simp
    rw [hv, eval_genCharPoly, zero_smul, zero_add, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, smul_eq_mul]
  have hmap := map_linearMap_to_poly_expectMvPoly_of_support_subset μ L
    (F := fun ω ↦ genCharPoly (X₁ ω) (X₂ ω)) (S := suppBound k n₁ n₂)
    (fun ω m hm ↦ MvPolynomial.notMem_support_iff.mp fun h ↦ hm (support_genCharPoly_subset _ _ h))
    (fun m _ ↦ integrable_coeff_genCharPoly_noise hX₁ hX₂ m)
  simpa [L, hL] using hmap

/-- GSVD--Jacobi decomposition: for independent symmetric unit-variance random matrices
$X_1 \in \mathcal{M}_{n_1, k}(\mathbb{R})$ and $X_2 \in \mathcal{M}_{n_2, k}(\mathbb{R})$,
$\mathbb{E}[\det((z - 1) X_1^{\mathsf{T}} X_1 + z X_2^{\mathsf{T}} X_2)] =
k!\, P_k^{(n_2 - k, n_1 - k)}(2z - 1)$. -/
theorem expect_gsvdCharPoly_unit_noise_eq_jacobiPoly {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) :
    expectPoly μ (fun ω ↦
      (((Polynomial.X - 1 : ℝ[X]) • ((X₁ ω)ᵀ * X₁ ω).map Polynomial.C) +
        (Polynomial.X : ℝ[X]) • ((X₂ ω)ᵀ * X₂ ω).map Polynomial.C).det) =
      (k ! : ℝ) • (Polynomial.jacobiPoly ℝ ((n₂ : ℝ) - (k : ℝ)) ((n₁ : ℝ) - (k : ℝ)) k).comp
        (Polynomial.C 2 * Polynomial.X - 1) := by
  have hq1 : expectMvPoly μ (fun ω ↦ genCharPoly (X₁ ω) (X₂ ω)) =
      qThetaOper n₁ n₂ 1 (MvPolynomial.monomial (fin3Exp k 0 0) 1) := by
    have h := expect_genCharPoly_perturbation (0 : Matrix (Fin n₁) (Fin k) ℝ)
      (0 : Matrix (Fin n₂) (Fin k) ℝ) hX₁ hX₂ h12 zero_le_one
    simp only [Real.sqrt_one, one_smul, zero_add, genCharPoly_zero_zero] at h
    rwa [X_zero_pow_eq_monomial] at h
  rw [← aeval_gsvd_expect_genCharPoly hX₁ hX₂, hq1, qThetaOper_monomial_fin3Exp_eq_sum,
    Nat.sub_zero, Nat.sub_zero, map_sum]
  simp_rw [zero_add, one_mul, one_pow, mul_one, map_sum]
  have haeval_term : ∀ r₁ r₂ : ℕ,
      MvPolynomial.aeval ![0, Polynomial.X - 1, Polynomial.X]
        (MvPolynomial.monomial (fin3Exp (k - (r₁ + r₂)) r₁ r₂)
          ((n₁.choose r₁ : ℝ) * (n₂.choose r₂ : ℝ) * (k.descFactorial (r₁ + r₂) : ℝ))) =
        if r₁ + r₂ = k then
          Polynomial.C ((k ! : ℝ) * (n₂.choose r₂ : ℝ) * (n₁.choose r₁ : ℝ)) *
            (Polynomial.X - 1) ^ r₁ * Polynomial.X ^ r₂
        else 0 := fun r₁ r₂ ↦ by
    rw [aeval_monomial_fin3Exp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    split_ifs with heq
    · rw [heq, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
      congr 2; congr 1; ring
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · rw [zero_pow (by omega : k - (r₁ + r₂) ≠ 0), mul_zero, zero_mul, zero_mul]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, mul_zero, map_zero, zero_mul,
          zero_mul, zero_mul]
  simp_rw [haeval_term]
  rw [Finset.sum_comm]
  have hinner : ∀ r₂ : ℕ,
      (∑ r₁ ∈ Finset.range (n₁ + 1),
        if r₁ + r₂ = k then
          Polynomial.C ((k ! : ℝ) * (n₂.choose r₂ : ℝ) * (n₁.choose r₁ : ℝ)) *
            (Polynomial.X - 1) ^ r₁ * Polynomial.X ^ r₂
        else 0) =
      if r₂ ≤ k then
        Polynomial.C ((k ! : ℝ) * (n₂.choose r₂ : ℝ) * (n₁.choose (k - r₂) : ℝ)) *
          (Polynomial.X - 1) ^ (k - r₂) * Polynomial.X ^ r₂
      else 0 := fun r₂ ↦ by
    split_ifs with hr₂
    · by_cases hn1 : k - r₂ ≤ n₁
      · rw [Finset.sum_eq_single (k - r₂)]
        · split_ifs <;> [rfl; omega]
        · intro r₁ _ hne; split_ifs <;> [omega; rfl]
        · intro abs; exact absurd (Finset.mem_range.mpr (by omega)) abs
      · rw [Nat.choose_eq_zero_of_lt (by omega : n₁ < k - r₂), Nat.cast_zero, mul_zero, map_zero,
          zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun r₁ hr₁ ↦ ?_
        have := Finset.mem_range.mp hr₁; split_ifs <;> [omega; rfl]
    · refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      split_ifs <;> [omega; rfl]
  simp_rw [hinner]
  have houter : (∑ r₂ ∈ Finset.range (n₂ + 1),
      if r₂ ≤ k then
        Polynomial.C ((k ! : ℝ) * (n₂.choose r₂ : ℝ) * (n₁.choose (k - r₂) : ℝ)) *
          (Polynomial.X - 1) ^ (k - r₂) * Polynomial.X ^ r₂
      else 0) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((k ! : ℝ) * (n₂.choose j : ℝ) * (n₁.choose (k - j) : ℝ)) *
          (Polynomial.X - 1) ^ (k - j) * Polynomial.X ^ j := by
    by_cases hnk : n₂ ≤ k
    · rw [Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj; split_ifs <;> [rfl; omega]]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_
      have hjn : n₂ < j := by rw [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hjn, Nat.cast_zero, mul_zero, zero_mul,
        map_zero, zero_mul, zero_mul]
    · symm; refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot ↦ ?_)
      · have := Finset.mem_range.mp hj; split_ifs <;> [rfl; omega]
      · rw [Finset.mem_range] at hnot; split_ifs <;> [omega; rfl]
  rw [houter, Polynomial.jacobiPoly_def, sub_add_cancel, sub_add_cancel, Polynomial.sum_comp,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Ring.choose_natCast, Ring.choose_natCast, Polynomial.mul_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp]
  have hp1 : Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.C 2 * Polynomial.X - 1 - 1) =
      Polynomial.X - 1 := by
    apply Polynomial.funext; intro t; simp; ring
  have hp2 : Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.C 2 * Polynomial.X - 1 + 1) =
      Polynomial.X := by
    apply Polynomial.funext; intro t; simp
  rw [hp1, hp2]
  simp [Polynomial.smul_eq_C_mul, mul_assoc]

/-- Pointwise integral form of the GSVD--Jacobi decomposition. -/
theorem integral_det_gsvd_unit_noise_eq_jacobiPoly {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) (z : ℝ) :
    ∫ ω, ((z - 1) • ((X₁ ω)ᵀ * X₁ ω) + z • ((X₂ ω)ᵀ * X₂ ω)).det ∂μ =
      (k ! : ℝ) * (Polynomial.jacobiPoly ℝ ((n₂ : ℝ) - (k : ℝ)) ((n₁ : ℝ) - (k : ℝ)) k).eval
        (2 * z - 1) := by
  have hpoly := congrArg (Polynomial.eval z)
    (expect_gsvdCharPoly_unit_noise_eq_jacobiPoly hX₁ hX₂ h12)
  rw [← aeval_gsvd_expect_genCharPoly hX₁ hX₂, eval_aeval_poly] at hpoly
  have hvz : (fun i : Fin 3 ↦ Polynomial.eval z (![0, Polynomial.X - 1, Polynomial.X] i)) =
      ![0, z - 1, z] := by ext i; fin_cases i <;> simp
  rw [hvz, eval_expectMvPoly_of_support_subset μ (S := suppBound k n₁ n₂)
    (fun ω m hm ↦ MvPolynomial.notMem_support_iff.mp fun h ↦ hm (support_genCharPoly_subset _ _ h))
    (fun m _ ↦ integrable_coeff_genCharPoly_noise hX₁ hX₂ m), Polynomial.eval_smul,
    Polynomial.eval_comp, smul_eq_mul] at hpoly
  simpa only [eval_genCharPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, zero_smul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using hpoly

/-- Concrete counterexample on `rademacherPairMeasure 2 2 2` at $n_1 = n_2 = k = 2$ and $z = 1$
showing that omitting the $k!$ prefactor in the GSVD--Jacobi identity fails:
the expected determinant equals $2$, whereas $P_2^{(0, 0)}(2 \cdot 1 - 1) = 1 \neq 2$. -/
theorem counterexample_gsvd_jacobi_without_factorial :
    let μ := rademacherPairMeasure 2 2 2
    let z : ℝ := 1
    (∫ ω, ((z - 1) • ((rademacherPairFst ω)ᵀ * rademacherPairFst ω) +
        z • ((rademacherPairSnd ω)ᵀ * rademacherPairSnd ω)).det ∂μ = 2) ∧
      ((Polynomial.jacobiPoly ℝ ((2 : ℝ) - (2 : ℝ)) ((2 : ℝ) - (2 : ℝ)) 2).eval (2 * z - 1) =
        1) ∧
      (∫ ω, ((z - 1) • ((rademacherPairFst ω)ᵀ * rademacherPairFst ω) +
          z • ((rademacherPairSnd ω)ᵀ * rademacherPairSnd ω)).det ∂μ ≠
        (Polynomial.jacobiPoly ℝ ((2 : ℝ) - (2 : ℝ)) ((2 : ℝ) - (2 : ℝ)) 2).eval
          (2 * z - 1)) := by
  dsimp only
  have hint := integral_det_gsvd_unit_noise_eq_jacobiPoly
    (isSymmetricUnitVarMatrix_rademacherPairFst 2 2 2)
    (isSymmetricUnitVarMatrix_rademacherPairSnd 2 2 2)
    (indepFun_rademacherPair 2 2 2) 1
  simp only [Nat.cast_ofNat] at hint
  have hjac : (Polynomial.jacobiPoly ℝ ((2 : ℝ) - (2 : ℝ)) ((2 : ℝ) - (2 : ℝ)) 2).eval
      (2 * (1 : ℝ) - 1) = 1 := by
    have h1 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [sub_self, h1, Polynomial.eval_one_jacobiPoly, zero_add]
    simpa using Ring.choose_natCast (R := ℝ) 2 2
  have hint2 : ∫ ω, (((1 : ℝ) - 1) • ((rademacherPairFst ω)ᵀ * rademacherPairFst ω) +
      (1 : ℝ) • ((rademacherPairSnd ω)ᵀ * rademacherPairSnd ω)).det
      ∂rademacherPairMeasure 2 2 2 = 2 := by
    rw [hint, hjac]; norm_num
  exact ⟨hint2, hjac, by rw [hint2, hjac]; norm_num⟩

end ClassicalDecompositions

end Papers.arxiv_2205_00495
