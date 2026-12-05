module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.Preliminaries
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Generalized Characteristic Polynomials, Minor Expansions, and $Q^\theta_{s,t}$

This module formalizes the trivariate generalized characteristic polynomial, variable-degree
reversal operators, Cauchy--Binet stacked-minor expansion, and differential evolution operator
$Q^\theta_{s,t}$ in Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under
standard Lean axioms:

1. **Generalized characteristic polynomials (`genCharPoly`)**:
   $p_{A, B}(x, y, z) = \det[x I_k + y A^{\mathsf{T}} A + z B^{\mathsf{T}} B]$, evaluation,
   homogeneity of degree $k$, Laguerre and GSVD specializations, and left $\mathcal{SPM}$
   invariance.
2. **Variable-degree reversal operators (`uOper`, `uOperY`, `uOperZ`)**: coordinate degree reversal
   $U^y_s, U^z_t$, degree bounds, involutivity, commutativity, and evaluation for nonzero $y, z$.
3. **Cauchy--Binet stacked-minor expansion (`stackedMatrix`, `stackedMinor`, `minorSumCoeff`,
   `transGenCharPoly`)**: expansion of $p_{A, B}$ and $q_{A, B} = U^y_{n_1} U^z_{n_2} p_{A, B}$ in
   terms of sums of squared $(r + s) \times (r + s)$ minors of the stacked matrix $[A ; B]$.
4. **Differential evolution operator (`yMulDx`, `zMulDx`, `qThetaOper`)**: the linear operator
   $Q^\theta_{s,t}[x^i y^j z^k] = (1 + \theta y \partial_x)^{s - j} (1 + \theta z \partial_x)^{t -
   k}\{x^i y^j z^k\}$, zero-time identity, and explicit binomial/falling-factorial expansions.

## Main declarations

- `Papers.arxiv_2205_00495.fin3Exp`, `Papers.arxiv_2205_00495.suppBound`,
  `Papers.arxiv_2205_00495.monomialXYZ`
- `Papers.arxiv_2205_00495.genCharPoly`, `Papers.arxiv_2205_00495.eval_genCharPoly`,
  `Papers.arxiv_2205_00495.isHomogeneous_genCharPoly`,
  `Papers.arxiv_2205_00495.eval_genCharPoly_spec_laguerre`,
  `Papers.arxiv_2205_00495.eval_genCharPoly_spec_gsvd`
- `Papers.arxiv_2205_00495.uOper`, `Papers.arxiv_2205_00495.uOperY`,
  `Papers.arxiv_2205_00495.uOperZ`
- `Papers.arxiv_2205_00495.stackedMatrix`, `Papers.arxiv_2205_00495.stackedMinor`,
  `Papers.arxiv_2205_00495.minorSumCoeff`, `Papers.arxiv_2205_00495.transGenCharPoly`,
  `Papers.arxiv_2205_00495.genCharPoly_eq_sum_minorSumCoeff`,
  `Papers.arxiv_2205_00495.transGenCharPoly_eq_sum_minorSumCoeff`
- `Papers.arxiv_2205_00495.yMulDx`, `Papers.arxiv_2205_00495.zMulDx`,
  `Papers.arxiv_2205_00495.qThetaOper`, `Papers.arxiv_2205_00495.qThetaOper_monomial`,
  `Papers.arxiv_2205_00495.qThetaOper_zero_theta`,
  `Papers.arxiv_2205_00495.one_add_smul_yMulDx_pow_monomial`,
  `Papers.arxiv_2205_00495.one_add_smul_zMulDx_pow_monomial`,
  `Papers.arxiv_2205_00495.qThetaOper_monomial_fin3Exp_eq_sum`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- `\label{sec:cp}`, `\label{eq:xyzcp}`: `genCharPoly`, `eval_genCharPoly`,
  `eval_genCharPoly_spec_laguerre`, `eval_genCharPoly_spec_gsvd`, `transGenCharPoly`,
  `genCharPoly_eq_sum_minorSumCoeff`, `transGenCharPoly_eq_sum_minorSumCoeff`.
- `\label{eq:uoper}`: `uOper`, `uOperY`, `uOperZ`.
- `\label{eq:bm}`: `yMulDx`, `zMulDx`, `qThetaOper`, `qThetaOper_monomial`,
  `qThetaOper_zero_theta`, `qThetaOper_monomial_fin3Exp_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### 1. Generalized Characteristic Polynomials, Reversal Operators, and Minor Expansion -/

section ExponentHelpers

/-- The trivariate exponent vector $(a, b, c) \in (\mathrm{Fin}\ 3 \to_0 \mathbb{N})$
corresponding to the monomial $x^a y^b z^c$. -/
noncomputable def fin3Exp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- Definitional unfolding of `fin3Exp`. -/
theorem fin3Exp_def (a b c : ℕ) :
    fin3Exp a b c = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := rfl

@[simp, grind =]
theorem fin3Exp_apply_zero (a b c : ℕ) : fin3Exp a b c 0 = a := by simp [fin3Exp]

@[simp, grind =]
theorem fin3Exp_apply_one (a b c : ℕ) : fin3Exp a b c 1 = b := by simp [fin3Exp]

@[simp, grind =]
theorem fin3Exp_apply_two (a b c : ℕ) : fin3Exp a b c 2 = c := by simp [fin3Exp]

/-- Every exponent vector `m : Fin 3 →₀ ℕ` splits into `fin3Exp (m 0) (m 1) (m 2)`. -/
theorem eq_fin3Exp (m : Fin 3 →₀ ℕ) : m = fin3Exp (m 0) (m 1) (m 2) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem fin3Exp_inj {a b c a' b' c' : ℕ} :
    fin3Exp a b c = fin3Exp a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ by subst h0; subst h1; subst h2; rfl⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1
  · simpa using DFunLike.congr_fun h 2

/-- The finite set of exponent vectors bounded coordinatewise by `(k, n₁, n₂)`. -/
noncomputable def suppBound (k n₁ n₂ : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (k + 1) ×ˢ Finset.range (n₁ + 1)) ×ˢ Finset.range (n₂ + 1)).image
    fun p ↦ fin3Exp p.1.1 p.1.2 p.2

/-- Membership characterization for `suppBound k n₁ n₂`. -/
theorem mem_suppBound_iff {k n₁ n₂ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ suppBound k n₁ n₂ ↔ m 0 ≤ k ∧ m 1 ≤ n₁ ∧ m 2 ≤ n₂ := by
  simp only [suppBound, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, c, ⟨⟨ha, hb⟩, hc⟩, rfl⟩
    simp [ha, hb, hc]
  · rintro ⟨h0, h1, h2⟩
    exact ⟨m 0, m 1, m 2, ⟨⟨h0, h1⟩, h2⟩, (eq_fin3Exp m).symm⟩

/-- The reference monomial $x^k y^{n_1} z^{n_2} \in \mathbb{R}[x, y, z]$. -/
noncomputable def monomialXYZ (k n₁ n₂ : ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ n₁ * MvPolynomial.X 2 ^ n₂

/-- Definitional unfolding of `monomialXYZ`. -/
theorem monomialXYZ_def (k n₁ n₂ : ℕ) :
    monomialXYZ k n₁ n₂ = MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ n₁ * MvPolynomial.X 2 ^ n₂ :=
  rfl

/-- Express `monomialXYZ` as a single `MvPolynomial.monomial`. -/
theorem monomialXYZ_eq_monomial (k n₁ n₂ : ℕ) :
    monomialXYZ k n₁ n₂ = MvPolynomial.monomial (fin3Exp k n₁ n₂) (1 : ℝ) := by
  simp [monomialXYZ, fin3Exp, MvPolynomial.X_pow_eq_monomial]

@[simp, grind =]
theorem coeff_monomialXYZ (k n₁ n₂ : ℕ) (m : Fin 3 →₀ ℕ) :
    (monomialXYZ k n₁ n₂).coeff m = if m = fin3Exp k n₁ n₂ then 1 else 0 := by
  rw [monomialXYZ_eq_monomial, MvPolynomial.coeff_monomial]
  simp_rw [eq_comm]

@[simp]
theorem degreeOf_zero_monomialXYZ (k n₁ n₂ : ℕ) :
    (monomialXYZ k n₁ n₂).degreeOf 0 = k := by
  rw [monomialXYZ_eq_monomial, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero,
    fin3Exp_apply_zero]

@[simp]
theorem degreeOf_one_monomialXYZ (k n₁ n₂ : ℕ) :
    (monomialXYZ k n₁ n₂).degreeOf 1 = n₁ := by
  rw [monomialXYZ_eq_monomial, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero,
    fin3Exp_apply_one]

@[simp]
theorem degreeOf_two_monomialXYZ (k n₁ n₂ : ℕ) :
    (monomialXYZ k n₁ n₂).degreeOf 2 = n₂ := by
  rw [monomialXYZ_eq_monomial, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero,
    fin3Exp_apply_two]

end ExponentHelpers

section GenCharPolyBasic

/-- The trivariate generalized characteristic polynomial
$p_{A, B}(x, y, z) = \det[x I_k + y A^{\mathsf{T}} A + z B^{\mathsf{T}} B]$ for real matrices
$A \in \mathcal{M}_{n_1, k}(\mathbb{R})$ and $B \in \mathcal{M}_{n_2, k}(\mathbb{R})$. -/
noncomputable def genCharPoly {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  Matrix.det
    ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) •
        (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℝ)) +
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) •
        (Aᵀ * A).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) +
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) •
        (Bᵀ * B).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ))

/-- Definitional unfolding of `genCharPoly`. -/
theorem genCharPoly_def {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    genCharPoly A B =
      Matrix.det
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) •
            (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℝ)) +
          (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) •
            (Aᵀ * A).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) +
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) •
            (Bᵀ * B).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ)) := rfl

/-- Pointwise evaluation of `genCharPoly A B` at `(x, y, z) : ℝ × ℝ × ℝ`. -/
@[simp, grind =]
theorem eval_genCharPoly {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) (x y z : ℝ) :
    MvPolynomial.eval ![x, y, z] (genCharPoly A B) =
      (x • (1 : Matrix (Fin k) (Fin k) ℝ) + y • (Aᵀ * A) + z • (Bᵀ * B)).det := by
  rw [genCharPoly_def, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  by_cases hij : i = j <;>
    simp [hij, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]

/-- For zero matrices, `genCharPoly 0 0 = X 0 ^ k`. -/
@[simp]
theorem genCharPoly_zero_zero (n₁ n₂ k : ℕ) :
    genCharPoly (0 : Matrix (Fin n₁) (Fin k) ℝ) (0 : Matrix (Fin n₂) (Fin k) ℝ) =
      MvPolynomial.X 0 ^ k := by
  rw [genCharPoly_def]
  simp only [Matrix.transpose_zero, Matrix.zero_mul]
  have hz : (0 : Matrix (Fin k) (Fin k) ℝ).map
      (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) = 0 := by ext; simp
  rw [hz, smul_zero, add_zero, smul_zero, add_zero]
  have hdiag : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) •
      (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℝ)) =
      Matrix.diagonal (fun _ ↦ MvPolynomial.X 0) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]

/-- `genCharPoly A B` is homogeneous of degree `k`. -/
theorem isHomogeneous_genCharPoly {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (genCharPoly A B).IsHomogeneous k := by
  rw [genCharPoly_def, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul,
    show ((σ.sign : ℤ) : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C ((σ.sign : ℤ) : ℝ) by simp]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : (∏ i : Fin k, ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) •
      (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℝ)) +
      (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) •
        (Aᵀ * A).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) +
      (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) •
        (Bᵀ * B).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ)) (σ i) i).IsHomogeneous
        (∑ _ : Fin k, 1) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have h0 : (MvPolynomial.X (0 : Fin 3) *
        ((1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℝ)) (σ i) i)).IsHomogeneous 1 := by
      by_cases hij : σ i = i
      · rw [hij, Matrix.one_apply_eq, mul_one]; exact MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)
      · rw [Matrix.one_apply_ne hij, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 3) ℝ 1
    have h1 : (MvPolynomial.X (1 : Fin 3) *
        MvPolynomial.C ((Aᵀ * A) (σ i) i)).IsHomogeneous 1 := by
      rw [mul_comm]; exact (MvPolynomial.isHomogeneous_X ℝ 1).C_mul _
    have h2 : (MvPolynomial.X (2 : Fin 3) *
        MvPolynomial.C ((Bᵀ * B) (σ i) i)).IsHomogeneous 1 := by
      rw [mul_comm]; exact (MvPolynomial.isHomogeneous_X ℝ 2).C_mul _
    exact (h0.add h1).add h2
  simpa using hprod

/-- Specialization of `genCharPoly A B` at `(x, 0, -1)` recovers $\det(x I_k - B^{\mathsf{T}} B)$.
-/
theorem eval_genCharPoly_spec_laguerre {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) (x : ℝ) :
    MvPolynomial.eval ![x, 0, -1] (genCharPoly A B) =
      (x • (1 : Matrix (Fin k) (Fin k) ℝ) - Bᵀ * B).det := by
  rw [eval_genCharPoly]; simp [sub_eq_add_neg]

/-- Specialization of `genCharPoly A B` at `(0, z - 1, z)` recovers the GSVD characteristic
polynomial $\det((z - 1) A^{\mathsf{T}} A + z B^{\mathsf{T}} B)$. -/
theorem eval_genCharPoly_spec_gsvd {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) (z : ℝ) :
    MvPolynomial.eval ![0, z - 1, z] (genCharPoly A B) =
      ((z - 1) • (Aᵀ * A) + z • (Bᵀ * B)).det := by
  rw [eval_genCharPoly]; simp

/-- Left multiplication by signed permutation matrices leaves `genCharPoly` invariant. -/
theorem genCharPoly_spm_left {n₁ n₂ k : ℕ}
    (g₁ : SignedPerm n₁) (g₂ : SignedPerm n₂)
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    genCharPoly (signedPermMatrix g₁ * A) (signedPermMatrix g₂ * B) = genCharPoly A B := by
  have hA : (signedPermMatrix g₁ * A)ᵀ * (signedPermMatrix g₁ * A) = Aᵀ * A := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (signedPermMatrix g₁)ᵀ,
      transpose_mul_signedPermMatrix, Matrix.one_mul]
  have hB : (signedPermMatrix g₂ * B)ᵀ * (signedPermMatrix g₂ * B) = Bᵀ * B := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (signedPermMatrix g₂)ᵀ,
      transpose_mul_signedPermMatrix, Matrix.one_mul]
  rw [genCharPoly_def, hA, hB, genCharPoly_def]

end GenCharPolyBasic

section ReversalOperator

/-- Variable-degree reversal linear operator $U^v_s$ on `MvPolynomial (Fin 3) ℝ`, acting on
monomials $X^m$ by reversing the exponent $m_v \mapsto s - m_v$ when $m_v \le s$ and annihilating
monomials with $m_v > s$. -/
noncomputable def uOper (v : Fin 3) (s : ℕ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun p := (AddMonoidAlgebra.coeff p).sum fun m c ↦
    if m v ≤ s then MvPolynomial.monomial (m.update v (s - m v)) c else 0
  map_add' p q := by
    classical
    change (AddMonoidAlgebra.coeff p + AddMonoidAlgebra.coeff q).sum _ = _
    exact Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
      (fun _ _ _ ↦ by split_ifs <;> simp [map_add])
  map_smul' r p := by
    classical
    change (r • AddMonoidAlgebra.coeff p).sum _ = _
    rw [Finsupp.sum_smul_index' (fun _ ↦ by split_ifs <;> simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only; split_ifs <;> simp [MvPolynomial.smul_monomial]

/-- Action of `uOper v s` on a single monomial. -/
@[simp, grind =]
theorem uOper_monomial (v : Fin 3) (s : ℕ) (m : Fin 3 →₀ ℕ) (c : ℝ) :
    uOper v s (MvPolynomial.monomial m c) =
      if m v ≤ s then MvPolynomial.monomial (m.update v (s - m v)) c else 0 := by
  dsimp [uOper]
  exact MvPolynomial.sum_monomial_eq (by split_ifs <;> simp)

/-- Reversal operator $U^y_s$ in the second indeterminate $y = X_1$. -/
noncomputable abbrev uOperY (s : ℕ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  uOper 1 s

/-- Reversal operator $U^z_t$ in the third indeterminate $z = X_2$. -/
noncomputable abbrev uOperZ (t : ℕ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  uOper 2 t

/-- Every monomial in the image of `uOper v s` has `v`-exponent at most `s`. -/
theorem degreeOf_uOper_le (v : Fin 3) (s : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    (uOper v s p).degreeOf v ≤ s := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]; intro n hn; rw [MvPolynomial.mem_support_iff] at hn
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add] at hn
      change (AddMonoidAlgebra.coeff (uOper v s p + uOper v s q)) n ≠ 0 at hn
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hn
      by_cases hpn : (uOper v s p).coeff n ≠ 0
      · exact hp hpn
      · push Not at hpn; rw [hpn, zero_add] at hn; exact hq hn
  | monomial m c =>
      rw [uOper_monomial] at hn; split_ifs at hn with hle
      · rw [MvPolynomial.coeff_monomial] at hn; split_ifs at hn with hmn
        · rw [← hmn, Finsupp.coe_update, Function.update_self]; omega
        · exact absurd rfl hn
      · simp at hn

/-- `uOper v s` does not increase `degreeOf w` for variables `w ≠ v`. -/
theorem degreeOf_uOper_of_ne {v w : Fin 3} (hvw : w ≠ v) (s : ℕ)
    (p : MvPolynomial (Fin 3) ℝ) :
    (uOper v s p).degreeOf w ≤ p.degreeOf w := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]; intro n hn; rw [MvPolynomial.mem_support_iff] at hn
  have hexp : uOper v s p = ∑ m ∈ p.support, uOper v s (MvPolynomial.monomial m (p.coeff m)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hexp, MvPolynomial.coeff_sum] at hn
  obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [uOper_monomial] at hmn; split_ifs at hmn with hle
  · rw [MvPolynomial.coeff_monomial] at hmn; split_ifs at hmn with heq
    · subst heq; rw [Finsupp.coe_update, Function.update_of_ne hvw]
      exact MvPolynomial.monomial_le_degreeOf w hm
    · exact absurd rfl hmn
  · simp at hmn

/-- `uOper v s` is involutive on polynomials with `degreeOf v p ≤ s`. -/
theorem uOper_involutive_of_degreeOf_le {v : Fin 3} {s : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.degreeOf v ≤ s) : uOper v s (uOper v s p) = p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmv : m v ≤ s := (MvPolynomial.monomial_le_degreeOf v hm).trans hp
  rw [uOper_monomial, ite_eq_left hmv, uOper_monomial]
  have hupd : (m.update v (s - m v)) v ≤ s := by
    rw [Finsupp.coe_update, Function.update_self]; omega
  rw [ite_eq_left hupd, Finsupp.update_idem]
  simp only [Finsupp.coe_update, Function.update_self, Nat.sub_sub_self hmv, Finsupp.update_self]

/-- Reversal operators in distinct coordinates commute. -/
theorem uOper_comm {v₁ v₂ : Fin 3} (h : v₁ ≠ v₂) (s₁ s₂ : ℕ)
    (p : MvPolynomial (Fin 3) ℝ) :
    uOper v₁ s₁ (uOper v₂ s₂ p) = uOper v₂ s₂ (uOper v₁ s₁ p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m c =>
      simp only [uOper_monomial]
      by_cases h₂ : m v₂ ≤ s₂ <;> by_cases h₁ : m v₁ ≤ s₁
      · have h₁' : (m.update v₂ (s₂ - m v₂)) v₁ ≤ s₁ := by
          classical simp [Finsupp.coe_update, Function.update_of_ne h, h₁]
        have h₂' : (m.update v₁ (s₁ - m v₁)) v₂ ≤ s₂ := by
          classical simp [Finsupp.coe_update, Function.update_of_ne h.symm, h₂]
        simp only [h₂, h₁, h₁', h₂', ↓reduceIte, uOper_monomial]; classical
        simp only [Finsupp.coe_update, Function.update_of_ne h, Function.update_of_ne h.symm]
        rw [Finsupp.update_comm m h]
      · have h₁' : ¬ (m.update v₂ (s₂ - m v₂)) v₁ ≤ s₁ := by
          classical simp [Finsupp.coe_update, Function.update_of_ne h, h₁]
        simp only [h₂, h₁, ↓reduceIte, uOper_monomial, map_zero]; rw [ite_eq_right h₁']
      · have h₂' : ¬ (m.update v₁ (s₁ - m v₁)) v₂ ≤ s₂ := by
          classical simp [Finsupp.coe_update, Function.update_of_ne h.symm, h₂]
        simp only [h₂, h₁, ↓reduceIte, uOper_monomial, map_zero]; rw [ite_eq_right h₂']
      · simp [h₂, h₁]

/-- `uOperY` and `uOperZ` commute. -/
theorem uOperY_uOperZ_comm (s t : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    uOperY s (uOperZ t p) = uOperZ t (uOperY s p) :=
  uOper_comm (by decide) s t p

/-- Evaluation of `uOperY s p` at `(x, y, z)` for `y ≠ 0` and `p.degreeOf 1 ≤ s`. -/
theorem eval_uOperY_of_ne_zero {s : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.degreeOf 1 ≤ s)
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) (z : ℝ) :
    MvPolynomial.eval ![x, y, z] (uOperY s p) = y ^ s * MvPolynomial.eval ![x, y⁻¹, z] p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.eval_sum]
  conv_rhs => rw [p.as_sum, MvPolynomial.eval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : m 1 ≤ s := (MvPolynomial.monomial_le_degreeOf 1 hm).trans hp
  rw [uOper_monomial, ite_eq_left hm1, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    Fin.prod_univ_three, Fin.prod_univ_three]
  have h2a : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl
  have h2b : (![x, y⁻¹, z] : Fin 3 → ℝ) 2 = z := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2a, h2b,
    Finsupp.coe_update, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  rw [show y ^ (s - m 1) = y ^ s * (y⁻¹) ^ m 1 by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hy), ← pow_add,
      Nat.sub_add_cancel hm1]]; ring

/-- Evaluation of `uOperZ t p` at `(x, y, z)` for `z ≠ 0` and `p.degreeOf 2 ≤ t`. -/
theorem eval_uOperZ_of_ne_zero {t : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.degreeOf 2 ≤ t)
    (x y : ℝ) {z : ℝ} (hz : z ≠ 0) :
    MvPolynomial.eval ![x, y, z] (uOperZ t p) = z ^ t * MvPolynomial.eval ![x, y, z⁻¹] p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.eval_sum]
  conv_rhs => rw [p.as_sum, MvPolynomial.eval_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm2 : m 2 ≤ t := (MvPolynomial.monomial_le_degreeOf 2 hm).trans hp
  rw [uOper_monomial, ite_eq_left hm2, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    Fin.prod_univ_three, Fin.prod_univ_three]
  have h2a : (![x, y, z] : Fin 3 → ℝ) 2 = z := rfl
  have h2b : (![x, y, z⁻¹] : Fin 3 → ℝ) 2 = z⁻¹ := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2a, h2b,
    Finsupp.coe_update, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rw [show z ^ (t - m 2) = z ^ t * (z⁻¹) ^ m 2 by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hz), ← pow_add,
      Nat.sub_add_cancel hm2]]; ring

end ReversalOperator

section MinorExpansion

/-- The square $(r + s) \times (r + s)$ stacked submatrix formed by taking rows `I₁` of `A` on
top of rows `I₂` of `B` and columns `K` in increasing index order. -/
noncomputable def stackedMatrix {n₁ n₂ k r s : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) (K : Finset (Fin k))
    (hI₁ : I₁.card = r) (hI₂ : I₂.card = s) (hK : K.card = r + s) :
    Matrix (Fin (r + s)) (Fin (r + s)) ℝ :=
  Matrix.of fun i j ↦
    Fin.append (fun a ↦ A (I₁.orderEmbOfFin hI₁ a))
      (fun b ↦ B (I₂.orderEmbOfFin hI₂ b)) i (K.orderEmbOfFin hK j)

/-- Entry evaluation of `stackedMatrix`. -/
@[simp, grind =]
theorem stackedMatrix_apply {n₁ n₂ k r s : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) (K : Finset (Fin k))
    (hI₁ : I₁.card = r) (hI₂ : I₂.card = s) (hK : K.card = r + s)
    (i j : Fin (r + s)) :
    stackedMatrix A B I₁ I₂ K hI₁ hI₂ hK i j =
      Fin.append (fun a ↦ A (I₁.orderEmbOfFin hI₁ a))
        (fun b ↦ B (I₂.orderEmbOfFin hI₂ b)) i (K.orderEmbOfFin hK j) := rfl

/-- The $(|I_1| + |I_2|) \times (|I_1| + |I_2|)$ minor of the stacked matrix $[A ; B]$ on row
subsets `I₁ ⊆ Fin n₁`, `I₂ ⊆ Fin n₂` and column subset `K ⊆ Fin k` (returning `0` when
`|I₁| + |I₂| ≠ |K|`). -/
noncomputable def stackedMinor {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) (K : Finset (Fin k)) : ℝ :=
  if h : I₁.card + I₂.card = K.card then
    (stackedMatrix A B I₁ I₂ K rfl rfl h.symm).det
  else 0

/-- Definitional unfolding of `stackedMinor`. -/
theorem stackedMinor_def {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) (K : Finset (Fin k)) :
    stackedMinor A B I₁ I₂ K =
      if h : I₁.card + I₂.card = K.card then
        (stackedMatrix A B I₁ I₂ K rfl rfl h.symm).det
      else 0 := rfl

/-- Sum of squared `(r + s) × (r + s)` stacked minors of `[A ; B]` with `r` rows from `A` and
`s` rows from `B`. -/
noncomputable def minorSumCoeff {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) (r s : ℕ) : ℝ :=
  ∑ I₁ ∈ Finset.univ.powersetCard r,
    ∑ I₂ ∈ Finset.univ.powersetCard s,
      ∑ K ∈ Finset.univ.powersetCard (r + s), (stackedMinor A B I₁ I₂ K) ^ 2

/-- Definitional unfolding of `minorSumCoeff`. -/
theorem minorSumCoeff_def {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) (r s : ℕ) :
    minorSumCoeff A B r s =
      ∑ I₁ ∈ Finset.univ.powersetCard r,
        ∑ I₂ ∈ Finset.univ.powersetCard s,
          ∑ K ∈ Finset.univ.powersetCard (r + s), (stackedMinor A B I₁ I₂ K) ^ 2 := rfl

private theorem det_fin_eq_zero {n : ℕ} (hn : n = 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = 1 := by
  subst hn; exact Matrix.det_isEmpty

private theorem det_fin_eq_one {n : ℕ} (hn : n = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    M.det = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  subst hn; exact Matrix.det_unique M

/-- The `(0, 0)` minor sum coefficient is always `1`. -/
@[simp]
theorem minorSumCoeff_zero_zero {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    minorSumCoeff A B 0 0 = 1 := by
  simp only [minorSumCoeff_def, add_zero, Finset.powersetCard_zero, Finset.sum_singleton]
  rw [stackedMinor_def, dite_eq_left (by simp), det_fin_eq_zero (by simp), one_pow]

/-- The `(1, 0)` minor sum coefficient equals $\mathrm{Tr}(A A^{\mathsf{T}})$. -/
theorem minorSumCoeff_one_zero {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    minorSumCoeff A B 1 0 = (A * Aᵀ).trace := by
  simp only [minorSumCoeff_def, add_zero, Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hsq : ∀ (i : Fin n₁) (j : Fin k), stackedMinor A B {i} ∅ {j} = A i j := fun i j ↦ by
    have hcard : ({i} : Finset (Fin n₁)).card + (∅ : Finset (Fin n₂)).card =
        ({j} : Finset (Fin k)).card := by simp
    have hn : ({i} : Finset (Fin n₁)).card + (∅ : Finset (Fin n₂)).card = 1 := by simp
    rw [stackedMinor_def, dite_eq_left hcard, det_fin_eq_one hn, stackedMatrix_apply]
    have h0 : ({i} : Finset (Fin n₁)).orderEmbOfFin rfl ⟨0, by simp⟩ = i :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
    have hk : ({j} : Finset (Fin k)).orderEmbOfFin hcard.symm ⟨0, by omega⟩ = j :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
    have hcast : (⟨0, by omega⟩ : Fin (({i} : Finset (Fin n₁)).card +
        (∅ : Finset (Fin n₂)).card)) = Fin.castAdd (∅ : Finset (Fin n₂)).card ⟨0, by simp⟩ := by
      ext; rfl
    nth_rw 1 [hcast]; rw [Fin.append_left, h0]; exact congrArg (A i) hk
  simp_rw [hsq, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- The `(0, 1)` minor sum coefficient equals $\mathrm{Tr}(B B^{\mathsf{T}})$. -/
theorem minorSumCoeff_zero_one {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    minorSumCoeff A B 0 1 = (B * Bᵀ).trace := by
  simp only [minorSumCoeff_def, zero_add, Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hsq : ∀ (i : Fin n₂) (j : Fin k), stackedMinor A B ∅ {i} {j} = B i j := fun i j ↦ by
    have hcard : (∅ : Finset (Fin n₁)).card + ({i} : Finset (Fin n₂)).card =
        ({j} : Finset (Fin k)).card := by simp
    have hn : (∅ : Finset (Fin n₁)).card + ({i} : Finset (Fin n₂)).card = 1 := by simp
    rw [stackedMinor_def, dite_eq_left hcard, det_fin_eq_one hn, stackedMatrix_apply]
    have h0 : ({i} : Finset (Fin n₂)).orderEmbOfFin rfl ⟨0, by simp⟩ = i :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
    have hk : ({j} : Finset (Fin k)).orderEmbOfFin hcard.symm ⟨0, by omega⟩ = j :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)
    have hcast : (⟨0, by omega⟩ : Fin ((∅ : Finset (Fin n₁)).card +
        ({i} : Finset (Fin n₂)).card)) = Fin.natAdd (∅ : Finset (Fin n₁)).card ⟨0, by simp⟩ := by
      ext; simp
    nth_rw 1 [hcast]; rw [Fin.append_right, h0]; exact congrArg (B i) hk
  simp_rw [hsq, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- For zero matrices, `minorSumCoeff 0 0 r s = 0` whenever `r + s ≠ 0`. -/
theorem minorSumCoeff_zero_zero_of_ne_zero {n₁ n₂ k r s : ℕ} (hrs : r + s ≠ 0) :
    minorSumCoeff (0 : Matrix (Fin n₁) (Fin k) ℝ) (0 : Matrix (Fin n₂) (Fin k) ℝ) r s = 0 := by
  simp only [minorSumCoeff_def]
  refine Finset.sum_eq_zero fun I₁ hI₁ ↦ Finset.sum_eq_zero fun I₂ hI₂ ↦
    Finset.sum_eq_zero fun K hK ↦ ?_
  have hr : I₁.card = r := (Finset.mem_powersetCard.mp hI₁).2
  have hs : I₂.card = s := (Finset.mem_powersetCard.mp hI₂).2
  have hk : K.card = r + s := (Finset.mem_powersetCard.mp hK).2
  have hne0 : 0 < I₁.card + I₂.card := by omega
  have hdet0 : stackedMinor (0 : Matrix (Fin n₁) (Fin k) ℝ)
      (0 : Matrix (Fin n₂) (Fin k) ℝ) I₁ I₂ K = 0 := by
    rw [stackedMinor_def, dite_eq_left (by omega)]
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hne0⟩ fun j ↦ by
      simp only [stackedMatrix_apply]
      cases (⟨0, hne0⟩ : Fin (I₁.card + I₂.card)) using Fin.addCases <;> simp
  simp [hdet0]

private noncomputable def splitFst {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) : Finset (Fin n₁) :=
  Finset.univ.filter fun i ↦ finSumFinEquiv (Sum.inl i) ∈ S

private noncomputable def splitSnd {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) : Finset (Fin n₂) :=
  Finset.univ.filter fun j ↦ finSumFinEquiv (Sum.inr j) ∈ S

private noncomputable def mergeSets (n₁ n₂ : ℕ)
    (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) : Finset (Fin (n₁ + n₂)) :=
  I₁.map ⟨fun i ↦ finSumFinEquiv (Sum.inl i),
      fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩ ∪
    I₂.map ⟨fun j ↦ finSumFinEquiv (Sum.inr j),
      fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩

private theorem castAdd_ne_natAdd {n₁ n₂ : ℕ} (x : Fin n₁) (y : Fin n₂) :
    Fin.castAdd n₂ x ≠ Fin.natAdd n₁ y := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private theorem mem_mergeSets_inl {n₁ n₂ : ℕ} {I₁ : Finset (Fin n₁)} {I₂ : Finset (Fin n₂)}
    {i : Fin n₁} :
    finSumFinEquiv (Sum.inl i) ∈ mergeSets n₁ n₂ I₁ I₂ ↔ i ∈ I₁ := by
  simp only [mergeSets, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  refine ⟨fun h ↦ h.elim (fun ⟨a, ha, h'⟩ ↦ ?_) (fun ⟨b, _, h'⟩ ↦ ?_),
    fun hi ↦ Or.inl ⟨i, hi, rfl⟩⟩
  · have := congrArg Fin.val h'; simp only [Fin.val_castAdd] at this
    rwa [show i = a from Fin.ext this.symm]
  · exact absurd h'.symm (castAdd_ne_natAdd i b)

private theorem mem_mergeSets_inr {n₁ n₂ : ℕ} {I₁ : Finset (Fin n₁)} {I₂ : Finset (Fin n₂)}
    {j : Fin n₂} :
    finSumFinEquiv (Sum.inr j) ∈ mergeSets n₁ n₂ I₁ I₂ ↔ j ∈ I₂ := by
  simp only [mergeSets, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  refine ⟨fun h ↦ h.elim (fun ⟨a, _, h'⟩ ↦ ?_) (fun ⟨b, hb, h'⟩ ↦ ?_),
    fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
  · exact absurd h' (castAdd_ne_natAdd a j)
  · have := congrArg Fin.val h'; simp only [Fin.val_natAdd] at this
    rwa [show j = b from Fin.ext (by omega)]

private theorem card_mergeSets {n₁ n₂ : ℕ} (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) :
    (mergeSets n₁ n₂ I₁ I₂).card = I₁.card + I₂.card := by
  rw [mergeSets, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]; intro x hx₁ hx₂; simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨a, _, rfl⟩; rcases hx₂ with ⟨b, _, hb⟩
    exact absurd (finSumFinEquiv.injective hb) (by simp)

private theorem splitFst_mergeSets {n₁ n₂ : ℕ} (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) :
    splitFst (mergeSets n₁ n₂ I₁ I₂) = I₁ := by
  ext i; rw [splitFst, Finset.mem_filter]
  exact ⟨fun h ↦ mem_mergeSets_inl.mp h.2, fun h ↦ ⟨Finset.mem_univ _, mem_mergeSets_inl.mpr h⟩⟩

private theorem splitSnd_mergeSets {n₁ n₂ : ℕ} (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)) :
    splitSnd (mergeSets n₁ n₂ I₁ I₂) = I₂ := by
  ext j; rw [splitSnd, Finset.mem_filter]
  exact ⟨fun h ↦ mem_mergeSets_inr.mp h.2, fun h ↦ ⟨Finset.mem_univ _, mem_mergeSets_inr.mpr h⟩⟩

private theorem mergeSets_split {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) :
    mergeSets n₁ n₂ (splitFst S) (splitSnd S) = S := by
  ext x; obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective x
  cases u with
  | inl i =>
      rw [mem_mergeSets_inl, splitFst]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  | inr j =>
      rw [mem_mergeSets_inr, splitSnd]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_splitFst_add_splitSnd {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂))) :
    (splitFst S).card + (splitSnd S).card = S.card := by
  rw [← card_mergeSets, mergeSets_split]

private theorem orderEmbOfFin_mergeSets {n₁ n₂ r s m : ℕ}
    {I₁ : Finset (Fin n₁)} {I₂ : Finset (Fin n₂)}
    (hr : I₁.card = r) (hs : I₂.card = s) (hrm : r + s = m)
    (hm : (mergeSets n₁ n₂ I₁ I₂).card = m) :
    ((mergeSets n₁ n₂ I₁ I₂).orderEmbOfFin hm : Fin m → Fin (n₁ + n₂)) =
      Fin.append (fun a ↦ finSumFinEquiv (Sum.inl (I₁.orderEmbOfFin hr a)))
        (fun b ↦ finSumFinEquiv (Sum.inr (I₂.orderEmbOfFin hs b))) ∘ Fin.cast hrm.symm := by
  let f : Fin m → Fin (n₁ + n₂) :=
    Fin.append (fun a ↦ finSumFinEquiv (Sum.inl (I₁.orderEmbOfFin hr a)))
      (fun b ↦ finSumFinEquiv (Sum.inr (I₂.orderEmbOfFin hs b))) ∘ Fin.cast hrm.symm
  have hf_strict : StrictMono f := by
    intro u v huv; dsimp only [f, Function.comp_apply]
    have huv' : (u.cast hrm.symm : ℕ) < (v.cast hrm.symm : ℕ) := huv
    cases hu : u.cast hrm.symm using Fin.addCases <;>
      cases hv : v.cast hrm.symm using Fin.addCases
    · rename_i a a'; simp only [Fin.append_left, finSumFinEquiv_apply_left]
      have ha : a < a' := by
        rw [Fin.lt_def]; have h1 : (Fin.castAdd s a : ℕ) < (Fin.castAdd s a' : ℕ) := by
          rw [← hu, ← hv]; exact huv'
        simpa using h1
      have h1 := (I₁.orderEmbOfFin hr).strictMono ha; rw [Fin.lt_def] at h1 ⊢; simpa using h1
    · simp only [Fin.append_left, Fin.append_right, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      exact Nat.lt_add_right _ (I₁.orderEmbOfFin hr _).isLt
    · exfalso; rename_i b a
      have h1 : (Fin.natAdd r b : ℕ) < (Fin.castAdd s a : ℕ) := by rw [← hu, ← hv]; exact huv'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; have := a.isLt; omega
    · rename_i b b'; simp only [Fin.append_right, finSumFinEquiv_apply_right]
      have hb : b < b' := by
        rw [Fin.lt_def]; have h1 : (Fin.natAdd r b : ℕ) < (Fin.natAdd r b' : ℕ) := by
          rw [← hu, ← hv]; exact huv'
        simp only [Fin.val_natAdd] at h1; omega
      have h2 := (I₂.orderEmbOfFin hs).strictMono hb
      rw [Fin.lt_def] at h2 ⊢; simp only [Fin.val_natAdd]; omega
  have hmem : ∀ w : Fin m, f w ∈ mergeSets n₁ n₂ I₁ I₂ := fun w ↦ by
    dsimp only [f, Function.comp_apply]
    cases w.cast hrm.symm using Fin.addCases with
    | left a => rw [Fin.append_left, mem_mergeSets_inl]; exact Finset.orderEmbOfFin_mem _ _ _
    | right b => rw [Fin.append_right, mem_mergeSets_inr]; exact Finset.orderEmbOfFin_mem _ _ _
  have huniq := Finset.orderEmbOfFin_unique' hm (f := OrderEmbedding.ofStrictMono f hf_strict) hmem
  exact congrArg (fun (g : Fin m ↪o Fin (n₁ + n₂)) ↦ (g : Fin m → Fin (n₁ + n₂))) huniq.symm

/-- Cauchy--Binet minor expansion of `genCharPoly A B`: every monomial in `genCharPoly A B` has
exponent `![k - (r + s), r, s]` with `r ≤ n₁`, `s ≤ n₂`, `r + s ≤ k`, and coefficient
`minorSumCoeff A B r s`. -/
theorem genCharPoly_eq_sum_minorSumCoeff {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    genCharPoly A B =
      ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s)
        else 0 := by
  classical
  let S := MvPolynomial (Fin 2) ℝ
  let Y : S := MvPolynomial.X 0
  let Z : S := MvPolynomial.X 1
  let W : Matrix (Fin k) (Fin k) S :=
    Y • (Aᵀ * A).map (MvPolynomial.C : ℝ →+* S) + Z • (Bᵀ * B).map (MvPolynomial.C : ℝ →+* S)
  let base : S →+* MvPolynomial (Fin 3) ℝ := (MvPolynomial.rename ![1, 2]).toRingHom
  let toFin3 : Polynomial S →+* MvPolynomial (Fin 3) ℝ :=
    Polynomial.eval₂RingHom base (MvPolynomial.X 0)
  have hbase_Y : base Y = MvPolynomial.X 1 := by
    change MvPolynomial.rename ![1, 2] (MvPolynomial.X 0) = _; rw [MvPolynomial.rename_X]; rfl
  have hbase_Z : base Z = MvPolynomial.X 2 := by
    change MvPolynomial.rename ![1, 2] (MvPolynomial.X 1) = _; rw [MvPolynomial.rename_X]; rfl
  have hbase_C : ∀ c : ℝ, base (MvPolynomial.C c) = MvPolynomial.C c := fun c ↦ by
    change MvPolynomial.rename ![1, 2] (MvPolynomial.C c) = _; rw [MvPolynomial.rename_C]
  have hcp_eq : toFin3 (-W).charpoly = genCharPoly A B := by
    rw [Matrix.charpoly, RingHom.map_det, genCharPoly_def]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    have hto : ∀ s : S, toFin3 (Polynomial.C s) = base s := fun s ↦ by simp [toFin3]
    have htoX : toFin3 Polynomial.X = MvPolynomial.X 0 := by simp [toFin3]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Matrix.neg_apply, map_neg, sub_neg_eq_add, hto,
      W, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hbase_Y, hbase_Z]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, hbase_C, htoX]; ring
    · simp only [hij, ↓reduceIte, map_zero, zero_add, Matrix.one_apply_ne hij, mul_zero, hbase_C]
  have hpoly_sum : (-W).charpoly =
      ∑ m ∈ Finset.range (k + 1),
        Polynomial.C ((-W).charpoly.coeff (k - m)) * Polynomial.X ^ (k - m) := by
    have hdeg : (-W).charpoly.natDegree = k := by simp
    have h1 := Polynomial.as_sum_range' (-W).charpoly (k + 1) (by omega)
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h1
    conv_lhs =>
      rw [h1, ← Finset.sum_range_reflect
        (fun i ↦ Polynomial.C ((-W).charpoly.coeff i) * Polynomial.X ^ i) (k + 1)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_sub_cancel]
  have hcoeff_m : ∀ m ∈ Finset.range (k + 1),
      (-W).charpoly.coeff (k - m) =
        ∑ r ∈ Finset.range (m + 1),
          Y ^ r * Z ^ (m - r) * MvPolynomial.C
            (∑ I₁ ∈ Finset.univ.powersetCard r,
              ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
                ∑ K ∈ Finset.univ.powersetCard m, (stackedMinor A B I₁ I₂ K) ^ 2) := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcm := Matrix.charpoly_coeff_eq_sum_minors (-W) m (by simpa using hmk)
    simp only [Fintype.card_fin] at hcm; rw [hcm]
    have hneg_det : ∀ K ∈ Finset.univ.powersetCard m,
        ((-1 : S) ^ m * ((-W).submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)).det) =
          (W.submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)).det := fun K hK ↦ by
      have hKcard : K.card = m := (Finset.mem_powersetCard.mp hK).2
      have hsub : ((-W).submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)) =
          -(W.submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)) := by ext; simp
      rw [hsub, Matrix.det_neg, Fintype.card_coe, hKcard, ← mul_assoc, ← mul_pow]
      have h11 : (-1 : S) * -1 = 1 := by ring
      rw [h11, one_pow, one_mul]
    calc
      (-1 : S) ^ m * ∑ K ∈ Finset.univ.powersetCard m,
          ((-W).submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)).det
        = ∑ K ∈ Finset.univ.powersetCard m,
            (-1 : S) ^ m *
              ((-W).submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)).det := by
          rw [Finset.mul_sum]
      _ = ∑ K ∈ Finset.univ.powersetCard m,
            (W.submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)).det :=
          Finset.sum_congr rfl hneg_det
      _ = ∑ K ∈ Finset.univ.powersetCard m,
            ∑ r ∈ Finset.range (m + 1),
              Y ^ r * Z ^ (m - r) * MvPolynomial.C
                (∑ I₁ ∈ Finset.univ.powersetCard r,
                  ∑ I₂ ∈ Finset.univ.powersetCard (m - r), (stackedMinor A B I₁ I₂ K) ^ 2) := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          have hKcard : K.card = m := (Finset.mem_powersetCard.mp hK).2
          let eK : Fin m ≃o ↥K := K.orderIsoOfFin hKcard
          have heK_sub : (W.submatrix (Subtype.val : K → Fin k) (Subtype.val : K → Fin k)).det =
              (W.submatrix (K.orderEmbOfFin hKcard) (K.orderEmbOfFin hKcard)).det := by
            rw [← Matrix.det_submatrix_equiv_self eK.toEquiv]; rfl
          rw [heK_sub]
          let x : Fin m → Fin (n₁ + n₂) → S := fun a u ↦
            (finSumFinEquiv.symm u).elim
              (fun i ↦ Y * MvPolynomial.C (A i (K.orderEmbOfFin hKcard a)))
              (fun j ↦ Z * MvPolynomial.C (B j (K.orderEmbOfFin hKcard a)))
          let y : Fin m → Fin (n₁ + n₂) → S := fun a u ↦
            (finSumFinEquiv.symm u).elim
              (fun i ↦ MvPolynomial.C (A i (K.orderEmbOfFin hKcard a)))
              (fun j ↦ MvPolynomial.C (B j (K.orderEmbOfFin hKcard a)))
          have hgram : Matrix.of x * (Matrix.of y).transpose =
              W.submatrix (K.orderEmbOfFin hKcard) (K.orderEmbOfFin hKcard) := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Matrix.submatrix_apply, W, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
              smul_eq_mul]
            rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
            simp only [x, y, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]
          rw [← hgram, TauCeti.det_mul_transpose_eq_sum_plucker_mul x y]
          have hplucker : ∀ s : Set.powersetCard (Fin (n₁ + n₂)) m,
              TauCeti.plucker x s * TauCeti.plucker y s =
                Y ^ (splitFst s.val).card * Z ^ (splitSnd s.val).card *
                  MvPolynomial.C ((stackedMinor A B (splitFst s.val) (splitSnd s.val) K) ^ 2) := by
            intro s
            let I₁ := splitFst s.val
            let I₂ := splitSnd s.val
            have hs_eq : mergeSets n₁ n₂ I₁ I₂ = s.val := mergeSets_split s.val
            have hsc : s.val.card = m := by simp
            have hcard : I₁.card + I₂.card = m := (card_splitFst_add_splitSnd s.val).trans hsc
            have hm_merge : (mergeSets n₁ n₂ I₁ I₂).card = m := hs_eq.symm ▸ hsc
            have hofFin : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) =
                (Fin.append (fun a ↦ finSumFinEquiv (Sum.inl (I₁.orderEmbOfFin rfl a)))
                  (fun b ↦ finSumFinEquiv (Sum.inr (I₂.orderEmbOfFin rfl b)))) ∘
                    Fin.cast hcard.symm := by
              have h1 := orderEmbOfFin_mergeSets (r := I₁.card) (s := I₂.card) rfl rfl hcard
                hm_merge
              have hord : ∀ (U V : Finset (Fin (n₁ + n₂))) (hU : U.card = m) (hV : V.card = m),
                  U = V → U.orderEmbOfFin hU = V.orderEmbOfFin hV := by
                rintro U _ hU _ rfl; rfl
              change ⇑(s.val.orderEmbOfFin hsc) = _
              rw [hord s.val (mergeSets n₁ n₂ I₁ I₂) hsc hm_merge hs_eq.symm]; exact h1
            let scale : Fin m → S := fun b ↦
              (Fin.append (fun _ : Fin I₁.card ↦ Y) (fun _ : Fin I₂.card ↦ Z))
                (b.cast hcard.symm)
            have hpx : TauCeti.plucker x s =
                (∏ b : Fin m, scale b) * TauCeti.plucker y s := by
              rw [TauCeti.plucker_apply, TauCeti.plucker_apply, ← Matrix.det_mul_row scale]
              refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
              simp only [Matrix.of_apply, hofFin, Function.comp_apply, scale]
              cases (b.cast hcard.symm) using Fin.addCases <;> simp [x, y]
            have hprod_scale : ∏ b : Fin m, scale b = Y ^ I₁.card * Z ^ I₂.card := by
              rw [← Equiv.prod_comp (finCongr hcard) scale]
              have hsc' : ∀ w : Fin (I₁.card + I₂.card),
                  scale (finCongr hcard w) =
                    Fin.append (fun _ : Fin I₁.card ↦ Y) (fun _ : Fin I₂.card ↦ Z) w := fun w ↦ by
                simp [scale]
              simp_rw [hsc', Fin.prod_univ_add, Fin.append_left, Fin.append_right,
                Finset.prod_const, Finset.card_fin]
            have hpy : TauCeti.plucker y s =
                MvPolynomial.C (stackedMinor A B I₁ I₂ K) := by
              rw [TauCeti.plucker_apply, stackedMinor_def, dite_eq_left (by omega),
                ← Matrix.det_transpose, RingHom.map_det]
              have hK_cast : ∀ a : Fin m,
                  K.orderEmbOfFin hKcard a =
                    K.orderEmbOfFin (by omega : K.card = I₁.card + I₂.card)
                      (a.cast hcard.symm) := fun a ↦ by
                rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]; rfl
              have hcast_eq : (Matrix.of fun a b ↦
                  y a ((Set.powersetCard.ofFinEmbEquiv.symm s) b))ᵀ =
                  (Matrix.map (stackedMatrix A B I₁ I₂ K rfl rfl (by omega))
                    MvPolynomial.C).submatrix (Fin.cast hcard.symm) (Fin.cast hcard.symm) := by
                ext b a
                simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
                  Matrix.map_apply, stackedMatrix_apply, hofFin, Function.comp_apply]
                cases hb : b.cast hcard.symm using Fin.addCases <;>
                  simp [y, Fin.append_left, Fin.append_right, hK_cast a]
              rw [hcast_eq]; exact Matrix.det_submatrix_equiv_self (finCongr hcard.symm) _
            rw [hpx, hprod_scale, hpy, map_pow, sq]; ring
          simp_rw [hplucker]
          have hbij : ∑ s : Set.powersetCard (Fin (n₁ + n₂)) m,
              Y ^ (splitFst s.val).card * Z ^ (splitSnd s.val).card *
                MvPolynomial.C ((stackedMinor A B (splitFst s.val) (splitSnd s.val) K) ^ 2) =
              ∑ r ∈ Finset.range (m + 1),
                ∑ I₁ ∈ Finset.univ.powersetCard r,
                  ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
                    Y ^ r * Z ^ (m - r) * MvPolynomial.C ((stackedMinor A B I₁ I₂ K) ^ 2) := by
            let T := (Finset.range (m + 1)).sigma fun r ↦
              (Finset.univ : Finset (Fin n₁)).powersetCard r ×ˢ
                (Finset.univ : Finset (Fin n₂)).powersetCard (m - r)
            conv_rhs =>
              arg 2; ext r; rw [← Finset.sum_product']
            rw [Finset.sum_sigma']
            refine Finset.sum_bij'
              (fun s _ ↦ ⟨(splitFst s.val).card, (splitFst s.val, splitSnd s.val)⟩)
              (fun p hp ↦ ⟨mergeSets n₁ n₂ p.2.1 p.2.2, by
                have hp' := Finset.mem_sigma.mp hp
                rw [Set.powersetCard.mem_iff, card_mergeSets]
                have h1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.2).1).2
                have h2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.2).2).2
                have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
                omega⟩) ?_ ?_ ?_ ?_ ?_
            · intro s _; have hcard := card_splitFst_add_splitSnd s.val
              have hsc : s.val.card = m := by simp
              refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
                Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
                  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp; omega⟩⟩⟩
            · exact fun _ _ ↦ Finset.mem_univ _
            · intro s _; ext x; simp [mergeSets_split]
            · rintro ⟨r, ⟨I₁, I₂⟩⟩ hp; have hp' := Finset.mem_sigma.mp hp
              have h1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp'.2).1).2
              simp [splitFst_mergeSets, splitSnd_mergeSets, h1]
            · intro s _; have hcard := card_splitFst_add_splitSnd s.val
              have hsc : s.val.card = m := by simp
              dsimp; rw [show (splitSnd s.val).card = m - (splitFst s.val).card by omega]
          rw [hbij]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [← Finset.mul_sum, ← map_sum]
      _ = ∑ r ∈ Finset.range (m + 1),
            Y ^ r * Z ^ (m - r) * MvPolynomial.C
              (∑ I₁ ∈ Finset.univ.powersetCard r,
                ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
                  ∑ K ∈ Finset.univ.powersetCard m, (stackedMinor A B I₁ I₂ K) ^ 2) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [← Finset.mul_sum, ← map_sum]
          refine congrArg (fun t ↦ Y ^ r * Z ^ (m - r) * MvPolynomial.C t) ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun I₁ _ ↦ Finset.sum_comm
  rw [← hcp_eq, hpoly_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      toFin3 (Polynomial.C ((-W).charpoly.coeff (k - m)) * Polynomial.X ^ (k - m)) =
        ∑ r ∈ Finset.range (m + 1),
          MvPolynomial.monomial (fin3Exp (k - m) r (m - r))
            (∑ I₁ ∈ Finset.univ.powersetCard r,
              ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
                ∑ K ∈ Finset.univ.powersetCard m, (stackedMinor A B I₁ I₂ K) ^ 2) := by
    intro m hm
    have hcx : toFin3 (Polynomial.C ((-W).charpoly.coeff (k - m)) * Polynomial.X ^ (k - m)) =
        base ((-W).charpoly.coeff (k - m)) * MvPolynomial.X 0 ^ (k - m) := by simp [toFin3]
    rw [hcx, hcoeff_m m hm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_mul, map_pow, hbase_Y, hbase_Z, hbase_C]
    have hsm : MvPolynomial.X (1 : Fin 3) ^ r * MvPolynomial.X 2 ^ (m - r) *
        (MvPolynomial.C (∑ I₁ ∈ Finset.univ.powersetCard r,
          ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
            ∑ K ∈ Finset.univ.powersetCard m, (stackedMinor A B I₁ I₂ K) ^ 2) :
          MvPolynomial (Fin 3) ℝ) * MvPolynomial.X 0 ^ (k - m) =
        (∑ I₁ ∈ Finset.univ.powersetCard r,
          ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
            ∑ K ∈ Finset.univ.powersetCard m, (stackedMinor A B I₁ I₂ K) ^ 2) •
          (MvPolynomial.X 0 ^ (k - m) * MvPolynomial.X 1 ^ r * MvPolynomial.X 2 ^ (m - r)) := by
      rw [MvPolynomial.smul_eq_C_mul]; ring
    rw [hsm]; simp_rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one, fin3Exp]
  rw [Finset.sum_congr rfl hterm]
  let rhsSet := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p ↦ p.1 + p.2 ≤ k
  have hsum_mr : ∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (m + 1),
      MvPolynomial.monomial (fin3Exp (k - m) r (m - r))
        (∑ I₁ ∈ Finset.univ.powersetCard r,
          ∑ I₂ ∈ Finset.univ.powersetCard (m - r),
            ∑ K ∈ Finset.univ.powersetCard m, (stackedMinor A B I₁ I₂ K) ^ 2) =
      ∑ p ∈ rhsSet,
        MvPolynomial.monomial (fin3Exp (k - (p.1 + p.2)) p.1 p.2)
          (minorSumCoeff A B p.1 p.2) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 - x.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx; have hx' := Finset.mem_sigma.mp hx
      have hm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.1)
      have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro p hp; have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
        dsimp <;> omega
    · rintro ⟨m, r⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hmr : r + (m - r) = m := by omega
      simp [hmr]
    · rintro ⟨a, b⟩ _; simp
    · intro x hx; have hx' := Finset.mem_sigma.mp hx
      have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.2)
      simp [minorSumCoeff_def, show x.2 + (x.1 - x.2) = x.1 by omega]
  rw [hsum_mr]
  have hzero_r : ∀ r s : ℕ, n₁ < r → minorSumCoeff A B r s = 0 := fun r s hr ↦ by
    have hpow : (Finset.univ : Finset (Fin n₁)).powersetCard r = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hr)
    simp [minorSumCoeff_def, hpow]
  have hzero_s : ∀ r s : ℕ, n₂ < s → minorSumCoeff A B r s = 0 := fun r s hs ↦ by
    have hpow : (Finset.univ : Finset (Fin n₂)).powersetCard s = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hs)
    simp [minorSumCoeff_def, hpow]
  have hrhs_eq : ∑ p ∈ rhsSet,
      MvPolynomial.monomial (fin3Exp (k - (p.1 + p.2)) p.1 p.2) (minorSumCoeff A B p.1 p.2) =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s)
        else 0 := by
    symm
    rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [hrhs_eq]
  have htrim_s : ∀ r : ℕ,
      (∑ s ∈ Finset.range (k + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s)
        else 0) =
      ∑ s ∈ Finset.range (n₂ + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s)
        else 0 := fun r ↦ by
    have h1 := Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) (n₂ + 1)))
      (f := fun s ↦ if r + s ≤ k then
        MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s) else 0)
      (fun s _ hs ↦ by
        simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hs
        rw [ite_eq_right (by omega)])
    have h2 := Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) (n₂ + 1)))
      (f := fun s ↦ if r + s ≤ k then
        MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s) else 0)
      (fun s _ hs ↦ by
        simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hs
        split_ifs <;> simp [hzero_s r s hs])
    exact h1.trans h2.symm
  simp_rw [htrim_s]
  have h3 := Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) (n₁ + 1)))
    (f := fun r ↦ ∑ s ∈ Finset.range (n₂ + 1),
      if r + s ≤ k then
        MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s) else 0)
    (fun r _ hr ↦ by
      simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hr
      exact Finset.sum_eq_zero fun s _ ↦ by rw [ite_eq_right (by omega)])
  have h4 := Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) (n₁ + 1)))
    (f := fun r ↦ ∑ s ∈ Finset.range (n₂ + 1),
      if r + s ≤ k then
        MvPolynomial.monomial (fin3Exp (k - (r + s)) r s) (minorSumCoeff A B r s) else 0)
    (fun r _ hr ↦ by
      simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hr
      exact Finset.sum_eq_zero fun s _ ↦ by split_ifs <;> simp [hzero_r r s hr])
  exact h3.trans h4.symm

/-- Support bound for `genCharPoly A B`: every nonzero monomial has exponent
`fin3Exp (k - (r + s)) r s` with `r ≤ n₁`, `s ≤ n₂`, and `r + s ≤ k`. -/
theorem mem_support_genCharPoly {n₁ n₂ k : ℕ}
    {A : Matrix (Fin n₁) (Fin k) ℝ} {B : Matrix (Fin n₂) (Fin k) ℝ}
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (genCharPoly A B).support) :
    ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧ m = fin3Exp (k - (r + s)) r s := by
  classical
  rw [MvPolynomial.mem_support_iff, genCharPoly_eq_sum_minorSumCoeff,
    MvPolynomial.coeff_sum] at hm
  obtain ⟨r, hr, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_sum] at hsum
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  split_ifs at hterm with hrs
  · rw [MvPolynomial.coeff_monomial] at hterm
    split_ifs at hterm with heq
    · exact ⟨r, s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hrs, heq.symm⟩
    · exact absurd rfl hterm
  · simp at hterm

/-- Support of `genCharPoly A B` lies in `suppBound k n₁ n₂`. -/
theorem support_genCharPoly_subset {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (genCharPoly A B).support ⊆ suppBound k n₁ n₂ := by
  intro m hm
  obtain ⟨r, s, hr, hs, _, rfl⟩ := mem_support_genCharPoly hm
  rw [mem_suppBound_iff]
  simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two]
  exact ⟨Nat.sub_le _ _, hr, hs⟩

/-- Coefficient of `genCharPoly A B` at `fin3Exp (k - (r + s)) r s` equals `minorSumCoeff A B r s`
when `r + s ≤ k`. -/
theorem coeff_genCharPoly_minor {n₁ n₂ k r s : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (hrs : r + s ≤ k) :
    (genCharPoly A B).coeff (fin3Exp (k - (r + s)) r s) = minorSumCoeff A B r s := by
  classical
  rw [genCharPoly_eq_sum_minorSumCoeff, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  by_cases hr : r ≤ n₁
  · by_cases hs : s ≤ n₂
    · rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
      · rw [ite_eq_left hrs, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro s' _ hs'
        split_ifs with h1
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro h2; exact hs' (fin3Exp_inj.mp h2).2.2
        · simp
      · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) abs
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        split_ifs with h1
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro h2; exact hr' (fin3Exp_inj.mp h2).2.1
        · simp
      · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) abs
    · have hzero : minorSumCoeff A B r s = 0 := by
        have hpow : (Finset.univ : Finset (Fin n₂)).powersetCard s = ∅ :=
          Finset.powersetCard_eq_empty.mpr (by simpa using not_le.mp hs)
        simp [minorSumCoeff_def, hpow]
      rw [hzero]
      refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro h2
        have hss' : s' = s := (fin3Exp_inj.mp h2).2.2
        have hs'le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
        omega
      · simp
  · have hzero : minorSumCoeff A B r s = 0 := by
      have hpow : (Finset.univ : Finset (Fin n₁)).powersetCard r = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simpa using not_le.mp hr)
      simp [minorSumCoeff_def, hpow]
    rw [hzero]
    refine Finset.sum_eq_zero fun r' hr' ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
    split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h2
      have hrr' : r' = r := (fin3Exp_inj.mp h2).2.1
      have hr'le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      omega
    · simp

/-- Degree of `genCharPoly A B` in $x$ is at most $k$. -/
theorem degreeOf_zero_genCharPoly_le {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (genCharPoly A B).degreeOf 0 ≤ k :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
    (mem_suppBound_iff.mp (support_genCharPoly_subset A B hm)).1

/-- Degree of `genCharPoly A B` in $y$ is at most $n_1$. -/
theorem degreeOf_one_genCharPoly_le {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (genCharPoly A B).degreeOf 1 ≤ n₁ :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
    (mem_suppBound_iff.mp (support_genCharPoly_subset A B hm)).2.1

/-- Degree of `genCharPoly A B` in $z$ is at most $n_2$. -/
theorem degreeOf_two_genCharPoly_le {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (genCharPoly A B).degreeOf 2 ≤ n₂ :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
    (mem_suppBound_iff.mp (support_genCharPoly_subset A B hm)).2.2

/-- The transformed generalized characteristic polynomial
$q_{A, B}(x, y, z) = U^y_{n_1} U^z_{n_2} p_{A, B}(x, y, z)$. -/
noncomputable def transGenCharPoly {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  uOperY n₁ (uOperZ n₂ (genCharPoly A B))

/-- Definitional unfolding of `transGenCharPoly`. -/
theorem transGenCharPoly_def {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    transGenCharPoly A B = uOperY n₁ (uOperZ n₂ (genCharPoly A B)) := rfl

/-- Applying `uOperY n₁ ∘ uOperZ n₂` to `transGenCharPoly A B` recovers `genCharPoly A B`. -/
theorem uOperY_uOperZ_transGenCharPoly {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    uOperY n₁ (uOperZ n₂ (transGenCharPoly A B)) = genCharPoly A B := by
  rw [transGenCharPoly_def, ← uOperY_uOperZ_comm n₁ n₂ (uOperZ n₂ (genCharPoly A B)),
    uOper_involutive_of_degreeOf_le (degreeOf_two_genCharPoly_le A B),
    uOper_involutive_of_degreeOf_le (degreeOf_one_genCharPoly_le A B)]

/-- Evaluation of `transGenCharPoly A B` at `(x, y, z)` for `y ≠ 0` and `z ≠ 0`. -/
theorem eval_transGenCharPoly_of_ne_zero {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (x : ℝ) {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    MvPolynomial.eval ![x, y, z] (transGenCharPoly A B) =
      y ^ n₁ * z ^ n₂ * MvPolynomial.eval ![x, y⁻¹, z⁻¹] (genCharPoly A B) := by
  rw [transGenCharPoly_def]
  have hdeg1 : (uOperZ n₂ (genCharPoly A B)).degreeOf 1 ≤ n₁ :=
    (degreeOf_uOper_of_ne (by decide : (1 : Fin 3) ≠ 2) n₂ _).trans
      (degreeOf_one_genCharPoly_le A B)
  rw [eval_uOperY_of_ne_zero hdeg1 x hy z,
    eval_uOperZ_of_ne_zero (degreeOf_two_genCharPoly_le A B) x y⁻¹ hz]; ring

/-- Left multiplication by signed permutation matrices leaves `transGenCharPoly` invariant. -/
theorem transGenCharPoly_spm_left {n₁ n₂ k : ℕ}
    (g₁ : SignedPerm n₁) (g₂ : SignedPerm n₂)
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    transGenCharPoly (signedPermMatrix g₁ * A) (signedPermMatrix g₂ * B) =
      transGenCharPoly A B := by
  rw [transGenCharPoly_def, genCharPoly_spm_left, ← transGenCharPoly_def]

/-- Minor-sum expansion of `transGenCharPoly A B`: every monomial has exponent
`fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)` with coefficient `minorSumCoeff A B r s`. -/
theorem transGenCharPoly_eq_sum_minorSumCoeff {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    transGenCharPoly A B =
      ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s))
            (minorSumCoeff A B r s)
        else 0 := by
  rw [transGenCharPoly_def, genCharPoly_eq_sum_minorSumCoeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hrle : r ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsle : s ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  split_ifs with hrs
  · rw [uOper_monomial, ite_eq_left (by simpa using hsle),
      uOper_monomial, ite_eq_left (by simp [hrle])]
    exact congrArg (fun e ↦ MvPolynomial.monomial e (minorSumCoeff A B r s))
      (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
  · simp

/-- For zero matrices, `transGenCharPoly 0 0 = X 0 ^ k * X 1 ^ n₁ * X 2 ^ n₂`. -/
@[simp]
theorem transGenCharPoly_zero_zero (n₁ n₂ k : ℕ) :
    transGenCharPoly (0 : Matrix (Fin n₁) (Fin k) ℝ) (0 : Matrix (Fin n₂) (Fin k) ℝ) =
      monomialXYZ k n₁ n₂ := by
  rw [transGenCharPoly_def, genCharPoly_zero_zero,
    show MvPolynomial.X (0 : Fin 3) ^ k = MvPolynomial.monomial (fin3Exp k 0 0) (1 : ℝ) by
      simp [fin3Exp, MvPolynomial.X_pow_eq_monomial],
    uOper_monomial, ite_eq_left (by simp), uOper_monomial, ite_eq_left (by simp),
    monomialXYZ_eq_monomial]
  exact congrArg (fun e ↦ MvPolynomial.monomial e (1 : ℝ))
    (Finsupp.ext fun i ↦ by fin_cases i <;> simp)

/-- Every nonzero monomial of `transGenCharPoly A B` has exponent
`fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)` with `r ≤ n₁`, `s ≤ n₂`, and `r + s ≤ k`. -/
theorem mem_support_transGenCharPoly {n₁ n₂ k : ℕ}
    {A : Matrix (Fin n₁) (Fin k) ℝ} {B : Matrix (Fin n₂) (Fin k) ℝ}
    {m : Fin 3 →₀ ℕ} (hm : m ∈ (transGenCharPoly A B).support) :
    ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      m = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s) := by
  classical
  rw [MvPolynomial.mem_support_iff, transGenCharPoly_eq_sum_minorSumCoeff,
    MvPolynomial.coeff_sum] at hm
  obtain ⟨r, hr, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_sum] at hsum
  obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  split_ifs at hterm with hrs
  · rw [MvPolynomial.coeff_monomial] at hterm
    split_ifs at hterm with heq
    · exact ⟨r, s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hrs, heq.symm⟩
    · exact absurd rfl hterm
  · simp at hterm

/-- Support of `transGenCharPoly A B` lies in `suppBound k n₁ n₂`. -/
theorem support_transGenCharPoly_subset {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (transGenCharPoly A B).support ⊆ suppBound k n₁ n₂ := by
  intro m hm
  obtain ⟨r, s, _, _, _, rfl⟩ := mem_support_transGenCharPoly hm
  rw [mem_suppBound_iff]; simp only [fin3Exp_apply_zero, fin3Exp_apply_one, fin3Exp_apply_two]
  exact ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩

/-- Degree of `transGenCharPoly A B` in $x$ is at most $k$. -/
theorem degreeOf_zero_transGenCharPoly_le {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (transGenCharPoly A B).degreeOf 0 ≤ k :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm ↦
    (mem_suppBound_iff.mp (support_transGenCharPoly_subset A B hm)).1

/-- Degree of `transGenCharPoly A B` in $y$ is at most $n_1$. -/
theorem degreeOf_one_transGenCharPoly_le {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (transGenCharPoly A B).degreeOf 1 ≤ n₁ :=
  degreeOf_uOper_le 1 n₁ _

/-- Degree of `transGenCharPoly A B` in $z$ is at most $n_2$. -/
theorem degreeOf_two_transGenCharPoly_le {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    (transGenCharPoly A B).degreeOf 2 ≤ n₂ :=
  (degreeOf_uOper_of_ne (by decide : (2 : Fin 3) ≠ 1) n₁ _).trans (degreeOf_uOper_le 2 n₂ _)

/-- Coefficient of `transGenCharPoly A B` at `fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)` equals
`minorSumCoeff A B r s` when `r ≤ n₁`, `s ≤ n₂`, and `r + s ≤ k`. -/
theorem coeff_transGenCharPoly_minor {n₁ n₂ k r s : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    (hr : r ≤ n₁) (hs : s ≤ n₂) (hrs : r + s ≤ k) :
    (transGenCharPoly A B).coeff (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) =
      minorSumCoeff A B r s := by
  classical
  rw [transGenCharPoly_eq_sum_minorSumCoeff, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
  · rw [ite_eq_left hrs, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro s' hs' hss'; split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro h2
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
      have := (fin3Exp_inj.mp h2).2.2; exact hss' (by omega)
    · simp
  · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) abs
  · intro r' hr' hrr'; refine Finset.sum_eq_zero fun s' _ ↦ ?_; split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro h2
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      have := (fin3Exp_inj.mp h2).2.1; exact hrr' (by omega)
    · simp
  · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) abs

end MinorExpansion

/-! ### 2. Differential Evolution Operator $Q^\theta_{s,t}$ -/

section QThetaOperator

/-- The linear differential operator $y \partial_x$ on $\mathbb{R}[x, y, z]$. -/
noncomputable def yMulDx : Module.End ℝ (MvPolynomial (Fin 3) ℝ) :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 0).toLinearMap

/-- Definitional unfolding of `yMulDx`. -/
theorem yMulDx_def :
    yMulDx = (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 0).toLinearMap :=
  rfl

@[simp, grind =]
theorem yMulDx_apply (p : MvPolynomial (Fin 3) ℝ) :
    yMulDx p = MvPolynomial.X 1 * MvPolynomial.pderiv 0 p := rfl

/-- The linear differential operator $z \partial_x$ on $\mathbb{R}[x, y, z]$. -/
noncomputable def zMulDx : Module.End ℝ (MvPolynomial (Fin 3) ℝ) :=
  (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 0).toLinearMap

/-- Definitional unfolding of `zMulDx`. -/
theorem zMulDx_def :
    zMulDx = (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 0).toLinearMap :=
  rfl

@[simp, grind =]
theorem zMulDx_apply (p : MvPolynomial (Fin 3) ℝ) :
    zMulDx p = MvPolynomial.X 2 * MvPolynomial.pderiv 0 p := rfl

/-- Action of `yMulDx` on `MvPolynomial.monomial (fin3Exp i j k) c`. -/
theorem yMulDx_monomial_fin3Exp (i j k : ℕ) (c : ℝ) :
    yMulDx (MvPolynomial.monomial (fin3Exp i j k) c) =
      MvPolynomial.monomial (fin3Exp (i - 1) (j + 1) k) (c * (i : ℝ)) := by
  rw [yMulDx_apply, MvPolynomial.pderiv_monomial, fin3Exp_apply_zero, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · refine congrArg (fun e ↦ MvPolynomial.monomial e (c * (i : ℝ))) ?_
    exact Finsupp.ext fun v ↦ by fin_cases v <;> simp [fin3Exp]; omega

/-- Action of `zMulDx` on `MvPolynomial.monomial (fin3Exp i j k) c`. -/
theorem zMulDx_monomial_fin3Exp (i j k : ℕ) (c : ℝ) :
    zMulDx (MvPolynomial.monomial (fin3Exp i j k) c) =
      MvPolynomial.monomial (fin3Exp (i - 1) j (k + 1)) (c * (i : ℝ)) := by
  rw [zMulDx_apply, MvPolynomial.pderiv_monomial, fin3Exp_apply_zero, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · refine congrArg (fun e ↦ MvPolynomial.monomial e (c * (i : ℝ))) ?_
    exact Finsupp.ext fun v ↦ by fin_cases v <;> simp [fin3Exp]; omega

/-- `yMulDx` and `zMulDx` commute as linear endomorphisms of `MvPolynomial (Fin 3) ℝ`. -/
theorem yMulDx_comm_zMulDx : yMulDx.comp zMulDx = zMulDx.comp yMulDx := by
  refine LinearMap.ext fun p ↦ ?_
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial m c =>
      rw [eq_fin3Exp m]
      simp only [LinearMap.comp_apply, yMulDx_monomial_fin3Exp, zMulDx_monomial_fin3Exp]

/-- Iterated action of `yMulDx ^ r` on `MvPolynomial.monomial (fin3Exp i j k) c`. -/
theorem yMulDx_pow_monomial (r i j k : ℕ) (c : ℝ) :
    ((yMulDx ^ r) (MvPolynomial.monomial (fin3Exp i j k) c)) =
      MvPolynomial.monomial (fin3Exp (i - r) (j + r) k) (c * (i.descFactorial r : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, yMulDx_monomial_fin3Exp]
      refine congrArg₂ (fun e a ↦ MvPolynomial.monomial e a) (by rw [Nat.sub_sub, add_assoc]) ?_
      push_cast [Nat.descFactorial_succ]; ring

/-- Iterated action of `zMulDx ^ r` on `MvPolynomial.monomial (fin3Exp i j k) c`. -/
theorem zMulDx_pow_monomial (r i j k : ℕ) (c : ℝ) :
    ((zMulDx ^ r) (MvPolynomial.monomial (fin3Exp i j k) c)) =
      MvPolynomial.monomial (fin3Exp (i - r) j (k + r)) (c * (i.descFactorial r : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, zMulDx_monomial_fin3Exp]
      refine congrArg₂ (fun e a ↦ MvPolynomial.monomial e a) (by rw [Nat.sub_sub, add_assoc]) ?_
      push_cast [Nat.descFactorial_succ]; ring

private theorem one_add_smul_end_pow_apply {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (L : Module.End ℝ M) (θ : ℝ) (a : ℕ) (x : M) :
    (((1 + θ • L) ^ a) x) =
      ∑ r ∈ Finset.range (a + 1), ((a.choose r : ℝ) * θ ^ r) • ((L ^ r) x) := by
  have hcomm : Commute (θ • L) (1 : Module.End ℝ M) := Commute.one_right _
  rw [show (1 : Module.End ℝ M) + θ • L = θ • L + 1 from add_comm _ _,
    hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_pow, mul_one, smul_pow]
  have hnat : ∀ y : M, ((a.choose r : Module.End ℝ M)) y = (a.choose r : ℝ) • y := fun y ↦ by
    induction a.choose r with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, LinearMap.add_apply, ih, one_apply_eq_self, Nat.cast_succ,
          add_smul, one_smul]
  rw [mul_apply_eq_comp, hnat, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- Explicit binomial expansion of `(1 + θ y ∂_x)^a` on `c x^i y^j z^k`. -/
theorem one_add_smul_yMulDx_pow_monomial (a i j k : ℕ) (θ c : ℝ) :
    (((1 + θ • yMulDx) ^ a) (MvPolynomial.monomial (fin3Exp i j k) c)) =
      ∑ r ∈ Finset.range (a + 1),
        MvPolynomial.monomial (fin3Exp (i - r) (j + r) k)
          (c * (a.choose r : ℝ) * θ ^ r * (i.descFactorial r : ℝ)) := by
  rw [one_add_smul_end_pow_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [yMulDx_pow_monomial, MvPolynomial.smul_monomial, smul_eq_mul]
  exact congrArg _ (by ring)

/-- Explicit binomial expansion of `(1 + θ z ∂_x)^b` on `c x^i y^j z^k`. -/
theorem one_add_smul_zMulDx_pow_monomial (b i j k : ℕ) (θ c : ℝ) :
    (((1 + θ • zMulDx) ^ b) (MvPolynomial.monomial (fin3Exp i j k) c)) =
      ∑ r ∈ Finset.range (b + 1),
        MvPolynomial.monomial (fin3Exp (i - r) j (k + r))
          (c * (b.choose r : ℝ) * θ ^ r * (i.descFactorial r : ℝ)) := by
  rw [one_add_smul_end_pow_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [zMulDx_pow_monomial, MvPolynomial.smul_monomial, smul_eq_mul]
  exact congrArg _ (by ring)

/-- The trivariate differential evolution operator $Q^\theta_{s,t}$ on $\mathbb{R}[x, y, z]$,
acting linearly on monomials by
$Q^\theta_{s,t}[c x^i y^j z^k] = (1 + \theta y \partial_x)^{s - j} (1 + \theta z \partial_x)^{t - k}
\{c x^i y^j z^k\}$. -/
noncomputable def qThetaOper (s t : ℕ) (θ : ℝ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun p := (AddMonoidAlgebra.coeff p).sum fun m c ↦
    ((1 + θ • yMulDx) ^ (s - m 1))
      (((1 + θ • zMulDx) ^ (t - m 2)) (MvPolynomial.monomial m c))
  map_add' p q := by
    classical
    change (AddMonoidAlgebra.coeff p + AddMonoidAlgebra.coeff q).sum _ = _
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
  map_smul' r p := by
    classical
    change (r • AddMonoidAlgebra.coeff p).sum _ = _
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only; rw [← MvPolynomial.smul_monomial, map_smul, map_smul, RingHom.id_apply]

/-- Action of `qThetaOper s t θ` on a monomial `MvPolynomial.monomial m c`. -/
@[simp, grind =]
theorem qThetaOper_monomial (s t : ℕ) (θ : ℝ) (m : Fin 3 →₀ ℕ) (c : ℝ) :
    qThetaOper s t θ (MvPolynomial.monomial m c) =
      ((1 + θ • yMulDx) ^ (s - m 1))
        (((1 + θ • zMulDx) ^ (t - m 2)) (MvPolynomial.monomial m c)) := by
  dsimp [qThetaOper]
  exact MvPolynomial.sum_monomial_eq (by simp)

/-- At `θ = 0`, `qThetaOper s t 0` is the identity operator on `MvPolynomial (Fin 3) ℝ`. -/
@[simp]
theorem qThetaOper_zero_theta (s t : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    qThetaOper s t 0 p = p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m c => simp

private theorem descFactorial_add_eq (i a b : ℕ) :
    i.descFactorial (a + b) = i.descFactorial a * (i - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub,
        add_comm a b]
      ring

/-- Explicit double-sum expansion of `qThetaOper s t θ` on
`MvPolynomial.monomial (fin3Exp i j k) c`. -/
theorem qThetaOper_monomial_fin3Exp_eq_sum (s t i j k : ℕ) (θ c : ℝ) :
    qThetaOper s t θ (MvPolynomial.monomial (fin3Exp i j k) c) =
      ∑ r₁ ∈ Finset.range (s - j + 1), ∑ r₂ ∈ Finset.range (t - k + 1),
        MvPolynomial.monomial (fin3Exp (i - (r₁ + r₂)) (j + r₁) (k + r₂))
          (c * ((s - j).choose r₁ : ℝ) * ((t - k).choose r₂ : ℝ) *
            θ ^ (r₁ + r₂) * (i.descFactorial (r₁ + r₂) : ℝ)) := by
  rw [qThetaOper_monomial, fin3Exp_apply_one, fin3Exp_apply_two,
    one_add_smul_zMulDx_pow_monomial, map_sum]
  simp_rw [one_add_smul_yMulDx_pow_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  refine congrArg₂ (fun e a ↦ MvPolynomial.monomial e a)
    (by rw [Nat.sub_sub, add_comm r₂ r₁]) ?_
  rw [add_comm r₁ r₂, pow_add, descFactorial_add_eq i r₂ r₁, Nat.cast_mul]
  ring

end QThetaOperator

end Papers.arxiv_2205_00495
