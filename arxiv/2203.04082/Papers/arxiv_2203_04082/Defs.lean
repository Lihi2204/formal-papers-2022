module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Zawalski, "A concise formula for
   the Hessian determinant of a function parameterising a quadratic hypersurface",
   arXiv:2203.04082 (v1), https://arxiv.org/abs/2203.04082. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Definitions and Block Decomposition for Quadratic Hypersurface Parameterisations

Core definitions and algebraic block identities for Bartłomiej Zawalski's formula expressing the
Hessian determinant of a $C^2$ function $y : \mathbb{R}^n \supseteq \Omega \to \mathbb{R}$ whose
graph lies on a quadratic hypersurface
$\mathbf{v}(\mathbf{x})^\top \mathbf{Q} \mathbf{v}(\mathbf{x}) = 0$.

## Main declarations

* `Papers.arxiv_2203_04082.augmentedVec`: the augmented column vector
  $\mathbf{v}(\mathbf{x}) = [\mathbf{x}; y; 1]^\top \in R^{n+2}$.
* `Papers.arxiv_2203_04082.hessianMatrix`: the $n \times n$ Hessian matrix
  $\mathbf{H}_y(\mathbf{x}) = [\partial^2 y / (\partial x_i \partial x_j)]$.
* `Papers.arxiv_2203_04082.quadDiscriminant`: the quadratic discriminant $b^2 - 4ac$.
* `Papers.arxiv_2203_04082.symPartA`, `symPartB`, `symPartC`, `symPartD`, `symPartE`,
  `symPartF`: the symmetric-part block components of $\frac{1}{2}(\mathbf{Q} + \mathbf{Q}^\top)$.
* `Papers.arxiv_2203_04082.hypersurfaceDiscriminant`, `discLambda`, `discMu`, `discNu`,
  `quadBranchDeriv`, `branchOppSign`: discriminant polynomial coefficients and branch sign.
* `Papers.arxiv_2203_04082.dotProduct_augmentedVec_mulVec_eq`,
  `hypersurfaceDiscriminant_eq_quad`, `quadBranchDeriv_sq_eq_hypersurfaceDiscriminant`:
  exact quadratic expansions of the hypersurface equation and its discriminant.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2203.04082v1`):
* Lines 48–50: `augmentedVec`.
* Lines 55–61: `hessianMatrix`, `hessianMatrix_isSymm`.
* Lines 62–63: `quadDiscriminant`.
* Lines 75–95:
  `symPartA`–`symPartF`, `dotProduct_augmentedVec_mulVec_eq`, `discLambda`, `discMu`, `discNu`,
  `hypersurfaceDiscriminant`, `hypersurfaceDiscriminant_eq_quad`.
* Lines 97–102: `quadBranchDeriv`, `branchOppSign`,
  `quadBranchDeriv_sq_eq_hypersurfaceDiscriminant`, `hypersurfaceDiscriminant_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_04082

open Matrix

/-! ### 1. Augmented Vector, Hessian Matrix, and Quadratic Discriminant -/

section CoreDefs

/-- The augmented `(n + 2)`-dimensional column vector `[x; y; 1]ᵀ` associated with
`x : Fin n → R` and scalar `y : R`. -/
def augmentedVec {n : ℕ} {R : Type*} [One R] (x : Fin n → R) (y : R) : Fin (n + 2) → R :=
  Fin.snoc (Fin.snoc x y) 1

/-- Definitional unfolding of `augmentedVec`. -/
theorem augmentedVec_def {n : ℕ} {R : Type*} [One R] (x : Fin n → R) (y : R) :
    augmentedVec x y = Fin.snoc (Fin.snoc x y) 1 := by
  rw [augmentedVec]

/-- Evaluation of `augmentedVec x y` on the first `n` coordinates. -/
@[simp]
theorem augmentedVec_castSucc_castSucc {n : ℕ} {R : Type*} [One R] (x : Fin n → R) (y : R)
    (i : Fin n) :
    augmentedVec x y i.castSucc.castSucc = x i := by
  simp [augmentedVec]

/-- Evaluation of `augmentedVec x y` at the `(n + 1)`-st coordinate (`(Fin.last n).castSucc`). -/
@[simp]
theorem augmentedVec_last_castSucc {n : ℕ} {R : Type*} [One R] (x : Fin n → R) (y : R) :
    augmentedVec x y (Fin.last n).castSucc = y := by
  simp [augmentedVec]

/-- Evaluation of `augmentedVec x y` at the last coordinate (`Fin.last (n + 1)`). -/
@[simp]
theorem augmentedVec_last {n : ℕ} {R : Type*} [One R] (x : Fin n → R) (y : R) :
    augmentedVec x y (Fin.last (n + 1)) = 1 := by
  simp [augmentedVec]

/-- The `n × n` Hessian matrix `[∂²y / (∂xᵢ ∂xⱼ)]` of `y : (Fin n → 𝕜) → 𝕜` at `x`, defined via
iterated Fréchet derivatives along standard basis vectors. -/
noncomputable def hessianMatrix {n : ℕ} (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (y : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ fderiv 𝕜 (fderiv 𝕜 y) x (Pi.single i 1) (Pi.single j 1)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (y : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) :
    hessianMatrix 𝕜 y x =
      Matrix.of fun i j ↦ fderiv 𝕜 (fderiv 𝕜 y) x (Pi.single i 1) (Pi.single j 1) := by
  rw [hessianMatrix]

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp]
theorem hessianMatrix_apply {n : ℕ} (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (y : (Fin n → 𝕜) → 𝕜) (x : Fin n → 𝕜) (i j : Fin n) :
    hessianMatrix 𝕜 y x i j = fderiv 𝕜 (fderiv 𝕜 y) x (Pi.single i 1) (Pi.single j 1) := by
  simp [hessianMatrix]

/-- By Schwarz's theorem, `hessianMatrix 𝕜 y x` is symmetric whenever `y` is `C²` at `x`. -/
theorem hessianMatrix_isSymm {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {y : (Fin n → 𝕜) → 𝕜} {x : Fin n → 𝕜} (hy : ContDiffAt 𝕜 2 y x) :
    (hessianMatrix 𝕜 y x).IsSymm := by
  ext i j
  exact hy.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)

/-- The discriminant `b² - 4ac` of a quadratic polynomial `a Y² + b Y + c`. -/
def quadDiscriminant {R : Type*} [Ring R] (a b c : R) : R :=
  b ^ 2 - 4 * a * c

/-- Definitional unfolding of `quadDiscriminant`. -/
theorem quadDiscriminant_def {R : Type*} [Ring R] (a b c : R) :
    quadDiscriminant a b c = b ^ 2 - 4 * a * c := by
  rw [quadDiscriminant]

end CoreDefs

/-! ### 2. Symmetric-Part Block Decomposition and Discriminant Coefficients -/

section BlockDecompDiag

variable {n : ℕ} {K : Type*}

/-- The scalar `(n + 1, n + 1)` entry `d` of `½ (Q + Qᵀ)`. -/
def symPartD (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : K :=
  Q (Fin.last n).castSucc (Fin.last n).castSucc

/-- Definitional unfolding of `symPartD`. -/
theorem symPartD_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    symPartD Q = Q (Fin.last n).castSucc (Fin.last n).castSucc := by
  rw [symPartD]

/-- The scalar `(n + 2, n + 2)` entry `f` of `½ (Q + Qᵀ)`. -/
def symPartF (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : K :=
  Q (Fin.last (n + 1)) (Fin.last (n + 1))

/-- Definitional unfolding of `symPartF`. -/
theorem symPartF_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    symPartF Q = Q (Fin.last (n + 1)) (Fin.last (n + 1)) := by
  rw [symPartF]

end BlockDecompDiag

section BlockDecomp

variable {n : ℕ} {K : Type*} [Field K]

/-- The top-left `n × n` symmetric block `A = ½ (Q + Qᵀ)₁₁`. -/
def symPartA (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦
    (2 : K)⁻¹ *
      (Q i.castSucc.castSucc j.castSucc.castSucc + Q j.castSucc.castSucc i.castSucc.castSucc)

/-- Entrywise formula for `symPartA`. -/
@[simp]
theorem symPartA_apply (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i j : Fin n) :
    symPartA Q i j =
      (2 : K)⁻¹ * (Q i.castSucc.castSucc j.castSucc.castSucc +
        Q j.castSucc.castSucc i.castSucc.castSucc) := by
  simp [symPartA]

/-- `symPartA Q` is symmetric. -/
theorem symPartA_isSymm (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    (symPartA Q).IsSymm := by
  ext i j
  simp [add_comm]

/-- The `n`-vector block `b` in the symmetric part `½ (Q + Qᵀ)`. -/
def symPartB (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : Fin n → K :=
  fun i ↦
    (2 : K)⁻¹ *
      (Q i.castSucc.castSucc (Fin.last n).castSucc + Q (Fin.last n).castSucc i.castSucc.castSucc)

/-- Entrywise formula for `symPartB`. -/
@[simp]
theorem symPartB_apply (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i : Fin n) :
    symPartB Q i =
      (2 : K)⁻¹ *
        (Q i.castSucc.castSucc (Fin.last n).castSucc +
          Q (Fin.last n).castSucc i.castSucc.castSucc) := by
  rw [symPartB]

/-- The `n`-vector block `c` in the symmetric part `½ (Q + Qᵀ)`. -/
def symPartC (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : Fin n → K :=
  fun i ↦
    (2 : K)⁻¹ *
      (Q i.castSucc.castSucc (Fin.last (n + 1)) + Q (Fin.last (n + 1)) i.castSucc.castSucc)

/-- Entrywise formula for `symPartC`. -/
@[simp]
theorem symPartC_apply (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i : Fin n) :
    symPartC Q i =
      (2 : K)⁻¹ *
        (Q i.castSucc.castSucc (Fin.last (n + 1)) + Q (Fin.last (n + 1)) i.castSucc.castSucc) := by
  rw [symPartC]

/-- The scalar `(n + 1, n + 2)` entry `e` of `½ (Q + Qᵀ)`. -/
def symPartE (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : K :=
  (2 : K)⁻¹ *
    (Q (Fin.last n).castSucc (Fin.last (n + 1)) + Q (Fin.last (n + 1)) (Fin.last n).castSucc)

/-- Definitional unfolding of `symPartE`. -/
theorem symPartE_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    symPartE Q =
      (2 : K)⁻¹ *
        (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
          Q (Fin.last (n + 1)) (Fin.last n).castSucc) := by
  rw [symPartE]

/-- Linear-in-`y` coefficient `2 (bᵀ x + e)` of `v(x)ᵀ Q v(x)`. -/
def quadCoeffB (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) : K :=
  2 * (dotProduct (symPartB Q) x + symPartE Q)

/-- Definitional unfolding of `quadCoeffB`. -/
theorem quadCoeffB_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) :
    quadCoeffB Q x = 2 * (dotProduct (symPartB Q) x + symPartE Q) := by
  rw [quadCoeffB]

/-- Constant-in-`y` coefficient `xᵀ A x + 2 cᵀ x + f` of `v(x)ᵀ Q v(x)`. -/
def quadCoeffC (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) : K :=
  dotProduct x (mulVec (symPartA Q) x) + 2 * dotProduct (symPartC Q) x + symPartF Q

/-- Definitional unfolding of `quadCoeffC`. -/
theorem quadCoeffC_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) :
    quadCoeffC Q x =
      dotProduct x (mulVec (symPartA Q) x) + 2 * dotProduct (symPartC Q) x + symPartF Q := by
  rw [quadCoeffC]

/-- Quadratic expansion of the hypersurface form `v(x)ᵀ Q v(x)` in powers of `y`:
`v(x)ᵀ Q v(x) = d y² + 2(bᵀ x + e) y + (xᵀ A x + 2 cᵀ x + f)`. -/
theorem dotProduct_augmentedVec_mulVec_eq [CharZero K]
    (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) (y : K) :
    dotProduct (augmentedVec x y) (mulVec Q (augmentedVec x y)) =
      symPartD Q * y ^ 2 + quadCoeffB Q x * y + quadCoeffC Q x := by
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, augmentedVec_castSucc_castSucc,
    augmentedVec_last_castSucc, augmentedVec_last, quadCoeffB, quadCoeffC, symPartA_apply,
    symPartB_apply, symPartC_apply, symPartD, symPartE, symPartF, Finset.mul_sum]
  have hdiag :
      ∑ i : Fin n, ∑ j : Fin n,
          x i * ((2 : K)⁻¹ * (Q i.castSucc.castSucc j.castSucc.castSucc +
            Q j.castSucc.castSucc i.castSucc.castSucc) * x j) =
        ∑ i : Fin n, ∑ j : Fin n, x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j) := by
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n,
            x i * ((2 : K)⁻¹ * (Q i.castSucc.castSucc j.castSucc.castSucc +
              Q j.castSucc.castSucc i.castSucc.castSucc) * x j) =
          (2 : K)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
              x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j) +
            (2 : K)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
              x j * (Q j.castSucc.castSucc i.castSucc.castSucc * x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit,
      Finset.sum_comm (f := fun i j ↦ x j * (Q j.castSucc.castSucc i.castSucc.castSucc * x i))]
    calc (2 : K)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
            x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j) +
          (2 : K)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
            x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j)
        = ((2 : K) * (2 : K)⁻¹) * ∑ i : Fin n, ∑ j : Fin n,
            x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j) := by ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j) := by rw [h2, one_mul]
  rw [hdiag]
  have hb_sum :
      (∑ i : Fin n, 2 * ((2 : K)⁻¹ * (Q i.castSucc.castSucc (Fin.last n).castSucc +
          Q (Fin.last n).castSucc i.castSucc.castSucc) * x i)) * y =
        ∑ i : Fin n,
          (x i * (Q i.castSucc.castSucc (Fin.last n).castSucc * y) +
            y * (Q (Fin.last n).castSucc i.castSucc.castSucc * x i)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc 2 * ((2 : K)⁻¹ * (Q i.castSucc.castSucc (Fin.last n).castSucc +
            Q (Fin.last n).castSucc i.castSucc.castSucc) * x i) * y
        = ((2 : K) * (2 : K)⁻¹) *
            (x i * (Q i.castSucc.castSucc (Fin.last n).castSucc * y) +
              y * (Q (Fin.last n).castSucc i.castSucc.castSucc * x i)) := by ring
      _ = x i * (Q i.castSucc.castSucc (Fin.last n).castSucc * y) +
            y * (Q (Fin.last n).castSucc i.castSucc.castSucc * x i) := by rw [h2, one_mul]
  have hc_sum :
      ∑ i : Fin n, 2 * ((2 : K)⁻¹ * (Q i.castSucc.castSucc (Fin.last (n + 1)) +
          Q (Fin.last (n + 1)) i.castSucc.castSucc) * x i) =
        ∑ i : Fin n,
          (x i * Q i.castSucc.castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) i.castSucc.castSucc * x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc 2 * ((2 : K)⁻¹ * (Q i.castSucc.castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) i.castSucc.castSucc) * x i)
        = ((2 : K) * (2 : K)⁻¹) *
            (x i * Q i.castSucc.castSucc (Fin.last (n + 1)) +
              Q (Fin.last (n + 1)) i.castSucc.castSucc * x i) := by ring
      _ = x i * Q i.castSucc.castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) i.castSucc.castSucc * x i := by rw [h2, one_mul]
  have he_term :
      2 * ((2 : K)⁻¹ * (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
          Q (Fin.last (n + 1)) (Fin.last n).castSucc)) * y =
        y * Q (Fin.last n).castSucc (Fin.last (n + 1)) +
          Q (Fin.last (n + 1)) (Fin.last n).castSucc * y := by
    calc 2 * ((2 : K)⁻¹ * (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) (Fin.last n).castSucc)) * y
        = ((2 : K) * (2 : K)⁻¹) *
            (y * Q (Fin.last n).castSucc (Fin.last (n + 1)) +
              Q (Fin.last (n + 1)) (Fin.last n).castSucc * y) := by ring
      _ = y * Q (Fin.last n).castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) (Fin.last n).castSucc * y := by rw [h2, one_mul]
  have hleft :
      ∑ i : Fin n, x i * (∑ j : Fin n, Q i.castSucc.castSucc j.castSucc.castSucc * x j +
          Q i.castSucc.castSucc (Fin.last n).castSucc * y +
          Q i.castSucc.castSucc (Fin.last (n + 1)) * 1) =
        ∑ i : Fin n, ∑ j : Fin n, x i * (Q i.castSucc.castSucc j.castSucc.castSucc * x j) +
          ∑ i : Fin n, x i * (Q i.castSucc.castSucc (Fin.last n).castSucc * y) +
          ∑ i : Fin n, x i * Q i.castSucc.castSucc (Fin.last (n + 1)) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hleft]
  have hrhs :
      Q (Fin.last n).castSucc (Fin.last n).castSucc * y ^ 2 +
          2 *
              (∑ x_1,
                  2⁻¹ * (Q x_1.castSucc.castSucc (Fin.last n).castSucc +
                    Q (Fin.last n).castSucc x_1.castSucc.castSucc) * x x_1 +
                2⁻¹ * (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
                  Q (Fin.last (n + 1)) (Fin.last n).castSucc)) * y =
        Q (Fin.last n).castSucc (Fin.last n).castSucc * y ^ 2 +
          (∑ x_1, 2 * (2⁻¹ * (Q x_1.castSucc.castSucc (Fin.last n).castSucc +
            Q (Fin.last n).castSucc x_1.castSucc.castSucc) * x x_1)) * y +
          2 * (2⁻¹ * (Q (Fin.last n).castSucc (Fin.last (n + 1)) +
            Q (Fin.last (n + 1)) (Fin.last n).castSucc)) * y := by
    rw [mul_add, add_mul, Finset.mul_sum]
    ring
  rw [hrhs, hb_sum, he_term, hc_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [mul_add, mul_one, one_mul, Finset.mul_sum]
  ring

/-- The discriminant `Δ_y(x)` of the quadratic equation `v(x)ᵀ Q v(x) = 0` with respect to `y`. -/
def hypersurfaceDiscriminant (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) : K :=
  quadDiscriminant (symPartD Q) (quadCoeffB Q x) (quadCoeffC Q x)

/-- Definitional unfolding of `hypersurfaceDiscriminant`. -/
theorem hypersurfaceDiscriminant_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (x : Fin n → K) :
    hypersurfaceDiscriminant Q x =
      quadDiscriminant (symPartD Q) (quadCoeffB Q x) (quadCoeffC Q x) := by
  rw [hypersurfaceDiscriminant]

/-- The quadratic matrix coefficient `Λ = d A - b bᵀ` in `Δ_y(x) = -4 xᵀ Λ x + 8 μᵀ x - 4 ν`. -/
def discLambda (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : Matrix (Fin n) (Fin n) K :=
  symPartD Q • symPartA Q - vecMulVec (symPartB Q) (symPartB Q)

/-- Entrywise formula for `discLambda`. -/
@[simp]
theorem discLambda_apply (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i j : Fin n) :
    discLambda Q i j = symPartD Q * symPartA Q i j - symPartB Q i * symPartB Q j := by
  simp [discLambda, vecMulVec_apply]

/-- The linear vector coefficient `μ = e b - d c` in `Δ_y(x) = -4 xᵀ Λ x + 8 μᵀ x - 4 ν`. -/
def discMu (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : Fin n → K :=
  symPartE Q • symPartB Q - symPartD Q • symPartC Q

/-- Entrywise formula for `discMu`. -/
@[simp]
theorem discMu_apply (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i : Fin n) :
    discMu Q i = symPartE Q * symPartB Q i - symPartD Q * symPartC Q i := by
  simp [discMu]

/-- The constant scalar coefficient `ν = d f - e²` in `Δ_y(x) = -4 xᵀ Λ x + 8 μᵀ x - 4 ν`. -/
def discNu (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) : K :=
  symPartD Q * symPartF Q - symPartE Q ^ 2

/-- Definitional unfolding of `discNu`. -/
theorem discNu_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    discNu Q = symPartD Q * symPartF Q - symPartE Q ^ 2 := by
  rw [discNu]

/-- Quadratic expansion of `Δ_y(x)` in `x`:
`Δ_y(x) = -4 xᵀ Λ x + 8 μᵀ x - 4 ν`. -/
theorem hypersurfaceDiscriminant_eq_quad (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (x : Fin n → K) :
    hypersurfaceDiscriminant Q x =
      -4 * dotProduct x (mulVec (discLambda Q) x) + 8 * dotProduct (discMu Q) x -
        4 * discNu Q := by
  simp only [hypersurfaceDiscriminant, quadDiscriminant, quadCoeffB, quadCoeffC, discLambda_apply,
    discMu_apply, discNu, dotProduct, mulVec, Finset.mul_sum]
  have hsq :
      (∑ i : Fin n, symPartB Q i * x i) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, x i * (symPartB Q i * symPartB Q j * x j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad :
      (2 * (∑ i : Fin n, symPartB Q i * x i + symPartE Q)) ^ 2 =
        4 * (∑ i : Fin n, symPartB Q i * x i) ^ 2 +
          8 * symPartE Q * ∑ i : Fin n, symPartB Q i * x i + 4 * symPartE Q ^ 2 := by ring
  rw [hquad, hsq]
  have h1 :
      4 * ∑ i : Fin n, ∑ j : Fin n, x i * (symPartB Q i * symPartB Q j * x j) -
        4 * symPartD Q * ∑ i : Fin n, ∑ j : Fin n, x i * (symPartA Q i j * x j) =
      -4 * ∑ i : Fin n, ∑ j : Fin n,
        x i * ((symPartD Q * symPartA Q i j - symPartB Q i * symPartB Q j) * x j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 :
      8 * symPartE Q * ∑ i : Fin n, symPartB Q i * x i -
        4 * symPartD Q * ∑ i : Fin n, 2 * (symPartC Q i * x i) =
      8 * ∑ i : Fin n, (symPartE Q * symPartB Q i - symPartD Q * symPartC Q i) * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 :
      -4 * ∑ i : Fin n, x i * ∑ j : Fin n,
          (symPartD Q * symPartA Q i j - symPartB Q i * symPartB Q j) * x j =
        -4 * ∑ i : Fin n, ∑ j : Fin n,
          x i * ((symPartD Q * symPartA Q i j - symPartB Q i * symPartB Q j) * x j) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h4 :
      -4 * ∑ i : Fin n, x i * ∑ j : Fin n,
          (symPartD Q * symPartA Q i j - symPartB Q i * symPartB Q j) * x j =
        ∑ i : Fin n, ∑ j : Fin n,
          -4 * (x i * ((symPartD Q * symPartA Q i j - symPartB Q i * symPartB Q j) * x j)) := by
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [← h4, h3, ← Finset.mul_sum (s := Finset.univ) (a := (8 : K))]
  linear_combination h1 + h2

/-- The partial derivative `∂/∂y (v(x)ᵀ Q v(x)) = 2 d y + 2 (bᵀ x + e)` along the `y`-fiber. -/
def quadBranchDeriv (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (y : K) (x : Fin n → K) : K :=
  2 * symPartD Q * y + quadCoeffB Q x

/-- Definitional unfolding of `quadBranchDeriv`. -/
theorem quadBranchDeriv_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (y : K) (x : Fin n → K) :
    quadBranchDeriv Q y x = 2 * symPartD Q * y + quadCoeffB Q x := by
  rw [quadBranchDeriv]

/-- Whenever `v(x)ᵀ Q v(x) = 0`, the square of `quadBranchDeriv Q y x` equals `Δ_y(x)`. -/
theorem quadBranchDeriv_sq_eq_hypersurfaceDiscriminant [CharZero K]
    {Q : Matrix (Fin (n + 2)) (Fin (n + 2)) K} {x : Fin n → K} {y : K}
    (hQ : dotProduct (augmentedVec x y) (mulVec Q (augmentedVec x y)) = 0) :
    quadBranchDeriv Q y x ^ 2 = hypersurfaceDiscriminant Q x := by
  rw [dotProduct_augmentedVec_mulVec_eq] at hQ
  simp only [quadBranchDeriv, hypersurfaceDiscriminant, quadDiscriminant]
  linear_combination 4 * symPartD Q * hQ

end BlockDecomp

/-! ### 3. Real Branch Sign and Nonnegativity of the Discriminant -/

section RealBranch

variable {n : ℕ}

/-- Over `ℝ`, whenever `v(x)ᵀ Q v(x) = 0`, the discriminant `Δ_y(x)` is nonnegative. -/
theorem hypersurfaceDiscriminant_nonneg
    {Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {x : Fin n → ℝ} {y : ℝ}
    (hQ : dotProduct (augmentedVec x y) (mulVec Q (augmentedVec x y)) = 0) :
    0 ≤ hypersurfaceDiscriminant Q x := by
  rw [← quadBranchDeriv_sq_eq_hypersurfaceDiscriminant hQ]
  exact sq_nonneg _

/-- The sign `∓ ∈ {-1, 1}` in `|∓ H_y(x)| · Δ_y(x)^{n/2 + 1} = -|Q + Qᵀ|`, opposite to the
square-root branch sign `±` in `2 d y + 2 (bᵀ x + e) = ± √Δ_y(x)`. -/
noncomputable def branchOppSign (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (y : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  if 0 ≤ quadBranchDeriv Q y x then -1 else 1

/-- Definitional unfolding of `branchOppSign`. -/
theorem branchOppSign_def (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (y : ℝ) (x : Fin n → ℝ) :
    branchOppSign Q y x = if 0 ≤ quadBranchDeriv Q y x then -1 else 1 := by
  rw [branchOppSign]

/-- `branchOppSign Q y x` is always `-1` or `1`. -/
theorem branchOppSign_mem (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (y : ℝ) (x : Fin n → ℝ) :
    branchOppSign Q y x = -1 ∨ branchOppSign Q y x = 1 := by
  rw [branchOppSign]
  split_ifs <;> simp

/-- `branchOppSign Q y x ^ 2 = 1`. -/
@[simp]
theorem branchOppSign_sq (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (y : ℝ) (x : Fin n → ℝ) :
    branchOppSign Q y x ^ 2 = 1 := by
  rcases branchOppSign_mem Q y x with h | h <;> simp [h]

/-- On the hypersurface `v(x)ᵀ Q v(x) = 0`,
`branchOppSign Q y x * quadBranchDeriv Q y x = -√Δ_y(x)`. -/
theorem branchOppSign_mul_quadBranchDeriv
    {Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} {x : Fin n → ℝ} {y : ℝ}
    (hQ : dotProduct (augmentedVec x y) (mulVec Q (augmentedVec x y)) = 0) :
    branchOppSign Q y x * quadBranchDeriv Q y x = -Real.sqrt (hypersurfaceDiscriminant Q x) := by
  rw [← quadBranchDeriv_sq_eq_hypersurfaceDiscriminant hQ, branchOppSign]
  split_ifs with h
  · rw [Real.sqrt_sq h]
    ring
  · push Not at h
    rw [Real.sqrt_sq_eq_abs, abs_of_neg h]
    ring

end RealBranch

end Papers.arxiv_2203_04082
