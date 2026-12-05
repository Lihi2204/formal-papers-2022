module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.CharacterSum
public import PaperLib.InformationTheory.Coding.BinaryHadamard
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete Weight Enumerators and Kronecker Power Eigenspaces of Binary Self-Dual Codes

This module formalizes Section 1 (and the algebraic setup of Section 2) of Vassil Yorgov,
*Derivatives of Complete Weight Enumerators and New Balance Principle of Binary Self-Dual Codes*
(`arXiv:2207.00886v1`):

1. **The quadratic field $\mathbb{Q}(\rho) = \mathbb{Q}(\sqrt{2})$**:
   `QSqrt2` (`QuadraticAlgebra ℚ 2 0`), its field structure via `not_isSquare_two_rat`, the
   elements `sqrtTwo` ($\sqrt{2}$), `rho` ($\rho = \sqrt{2} - 1$), and `mu`
   ($\mu = -\sqrt{2} - 1$), the order-two Galois automorphism `phi` ($\Phi(\rho) = \mu$), and the
   canonical real embedding `toReal : QSqrt2 →ₐ[ℚ] ℝ`.
2. **Matrices $K$, $B$, $D$ and their $n$-th Kronecker powers**:
   the $2 \times 2$ matrices `matrixK`, `matrixB`, `matrixD`, `matrixBInv` over `QSqrt2` and their
   real counterparts `matrixKReal`, `matrixBReal`, `matrixDReal`, `matrixBInvReal`; the relations
   $B K = D B$, $K^2 = I_2$, and $B B^{-1} = B^{-1} B = I_2$; the $n$-th Kronecker power
   `kroneckerPow` indexed by binary words `Fin n → ZMod 2` (together with its big-endian
   lexicographic reindexing `kroneckerPowFin` on `Fin (2 ^ n)`); recursive Kronecker product
   decompositions; and closed-form entry formulas for $D^{[n]}$ and $K^{[n]}$.
3. **Eigenspace basis for $K^{[n]}$**:
   the row eigenvector equation for $B^{[n]}$, the full basis `basisRowKroneckerPowMatrixB` of rows
   of $B^{[n]}$, the $+1$ eigenspace `eigenspaceOneK` (and `eigenspaceOneKReal`), and the basis
   `basisEigenspaceOneK` (and `basisEigenspaceOneKReal`) formed by the even-weight rows of
   $B^{[n]}$.
4. **Complete weight enumerator $W$ and characterization of binary self-dual codes**:
   the indicator vector `completeWeightEnumerator`, its injectivity, the MacWilliams invariance
   $W K^{[n]} = W$ for any binary self-dual code $C$, and the converse theorem that every
   nontrivial $(0, 1)$-vector in the $+1$ eigenspace of $K^{[n]}$ is the complete weight
   enumerator of a unique binary self-dual code.

## Main declarations

* `Papers.arxiv_2207_00886.QSqrt2`, `Papers.arxiv_2207_00886.not_isSquare_two_rat`,
  `Papers.arxiv_2207_00886.sqrtTwo`, `Papers.arxiv_2207_00886.rho`,
  `Papers.arxiv_2207_00886.mu`, `Papers.arxiv_2207_00886.phi`,
  `Papers.arxiv_2207_00886.algEquiv_qsqrt2_eq_refl_or_phi`,
  `Papers.arxiv_2207_00886.card_algEquiv_qsqrt2`,
  `Papers.arxiv_2207_00886.zpowers_phi_eq_top`, `Papers.arxiv_2207_00886.toReal`.
* `Papers.arxiv_2207_00886.matrixK`, `Papers.arxiv_2207_00886.matrixB`,
  `Papers.arxiv_2207_00886.matrixD`, `Papers.arxiv_2207_00886.matrixBInv`,
  `Papers.arxiv_2207_00886.matrixKReal`, `Papers.arxiv_2207_00886.matrixBReal`,
  `Papers.arxiv_2207_00886.matrixDReal`, `Papers.arxiv_2207_00886.matrixBInvReal`.
* `Papers.arxiv_2207_00886.kroneckerPow`, `Papers.arxiv_2207_00886.bitVecLexEquiv`,
  `Papers.arxiv_2207_00886.kroneckerPowFin`,
  `Papers.arxiv_2207_00886.kroneckerPow_matrixD_apply`,
  `Papers.arxiv_2207_00886.kroneckerPow_matrixK_apply`.
* `Papers.arxiv_2207_00886.basisRowKroneckerPowMatrixB`,
  `Papers.arxiv_2207_00886.eigenspaceOneK`, `Papers.arxiv_2207_00886.basisEigenspaceOneK`,
  `Papers.arxiv_2207_00886.eigenspaceOneKReal`,
  `Papers.arxiv_2207_00886.basisEigenspaceOneKReal`.
* `Papers.arxiv_2207_00886.completeWeightEnumerator`,
  `Papers.arxiv_2207_00886.completeWeightEnumerator_injective`,
  `Papers.arxiv_2207_00886.completeWeightEnumerator_vecMul_kroneckerPow_matrixK`,
  `Papers.arxiv_2207_00886.exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixK`.

## Source correspondence

* Section 1, lines 115–130 (complete weight enumerator $W$ and code determination):
  `completeWeightEnumerator`, `completeWeightEnumerator_injective`.
* Section 1, lines 132–155 & Section 2, lines 195–198 ($\mathbb{Q}(\rho)$, $\Phi$, matrices
  $K, B, D$, and Kronecker powers $K^{[n]}, B^{[n]}, D^{[n]}$):
  `QSqrt2`, `rho`, `mu`, `phi`, `algEquiv_qsqrt2_eq_refl_or_phi`, `card_algEquiv_qsqrt2`,
  `zpowers_phi_eq_top`, `toReal`, `matrixK`, `matrixB`, `matrixD`, `kroneckerPow`,
  `basisRowKroneckerPowMatrixB`.
* Section 1, Lemma 1 (lines 157–177):
  `kroneckerPow_matrixB_mul_kroneckerPow_matrixK`, `kroneckerPow_matrixD_apply`,
  `row_kroneckerPow_matrixB_vecMul_kroneckerPow_matrixK`, `basisEigenspaceOneK`,
  `basisEigenspaceOneKReal`, `linearIndependent_even_row_kroneckerPow_matrixB`,
  `span_even_row_kroneckerPow_matrixB`.
* Section 1, Lemma 2 (`\label{Lsim}`, lines 181–186):
  `completeWeightEnumerator_vecMul_kroneckerPow_matrixK`,
  `completeWeightEnumerator_mem_eigenspaceOneK`,
  `completeWeightEnumerator_vecMul_kroneckerPow_matrixKReal`,
  `exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixK`,
  `exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixKReal`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Function Matrix Module TauCeti
open scoped QuadraticAlgebra

/-! ### 1. The quadratic extension $\mathbb{Q}(\rho) = \mathbb{Q}(\sqrt{2})$ and real embedding -/

/-- The quadratic field $\mathbb{Q}(\sqrt{2}) = \mathbb{Q}(\rho)$ realized as
`QuadraticAlgebra ℚ 2 0`. -/
abbrev QSqrt2 : Type := QuadraticAlgebra ℚ 2 0

private lemma not_exists_nat_sq_eq_two_mul_sq (a b : ℕ) (hcop : Nat.Coprime a b) :
    a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have hdvd_a : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨b ^ 2, h⟩
  rcases hdvd_a with ⟨k, rfl⟩
  have h2 : 2 * k ^ 2 = b ^ 2 := by
    have : 4 * k ^ 2 = 2 * b ^ 2 := by linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, h]
    omega
  have hdvd_b : 2 ∣ b := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, h2.symm⟩
  have h2_dvd_gcd : 2 ∣ Nat.gcd (2 * k) b := Nat.dvd_gcd ⟨k, rfl⟩ hdvd_b
  rw [hcop.gcd_eq_one] at h2_dvd_gcd
  exact absurd (Nat.le_of_dvd Nat.one_pos h2_dvd_gcd) (by decide)

/-- The rational number `2 : ℚ` is not a square in `ℚ`. -/
theorem not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨r, hr⟩
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have h2 : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by rw [h1, sq, ← hr]
    rwa [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at h2
  have hint : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have habs : (r.num.natAbs : ℤ) ^ 2 = r.num ^ 2 := Int.natAbs_pow_two r.num
    exact_mod_cast habs.trans hint
  exact not_exists_nat_sq_eq_two_mul_sq r.num.natAbs r.den r.reduced hnat

scoped instance instFactNotIsSquareTwoRat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨not_isSquare_two_rat⟩

@[simp]
private lemma qsqrt2_norm_eq (z : QSqrt2) :
    QuadraticAlgebra.norm z = z.re * z.re - 2 * z.im * z.im := by
  simp [QuadraticAlgebra.norm_def]

/-- The canonical square root $\sqrt{2} = \omega = (0, 1)$ in $\mathbb{Q}(\sqrt{2})$. -/
def sqrtTwo : QSqrt2 := QuadraticAlgebra.omega

/-- Definitional expansion of `sqrtTwo`. -/
theorem sqrtTwo_def : sqrtTwo = QuadraticAlgebra.omega := rfl

@[simp] theorem sqrtTwo_re : sqrtTwo.re = 0 := rfl
@[simp] theorem sqrtTwo_im : sqrtTwo.im = 1 := rfl

/-- The positive root $\rho = \sqrt{2} - 1 = (-1, 1)$ in $\mathbb{Q}(\sqrt{2})$. -/
def rho : QSqrt2 := ⟨-1, 1⟩

/-- Definitional expansion of `rho`. -/
theorem rho_def : rho = ⟨-1, 1⟩ := rfl

@[simp] theorem rho_re : rho.re = -1 := rfl
@[simp] theorem rho_im : rho.im = 1 := rfl

/-- The Galois conjugate $\mu = -\sqrt{2} - 1 = (-1, -1)$ in $\mathbb{Q}(\sqrt{2})$. -/
def mu : QSqrt2 := ⟨-1, -1⟩

/-- Definitional expansion of `mu`. -/
theorem mu_def : mu = ⟨-1, -1⟩ := rfl

@[simp] theorem mu_re : mu.re = -1 := rfl
@[simp] theorem mu_im : mu.im = -1 := rfl

@[simp]
theorem sqrtTwo_mul_sqrtTwo : sqrtTwo * sqrtTwo = 2 := by
  ext <;> simp

@[simp]
theorem sqrtTwo_sq : sqrtTwo ^ 2 = 2 := by
  rw [sq, sqrtTwo_mul_sqrtTwo]

theorem sqrtTwo_ne_zero : sqrtTwo ≠ 0 := by
  intro h
  have h1 : sqrtTwo.im = (0 : QSqrt2).im := congrArg QuadraticAlgebra.im h
  simp at h1

@[simp]
theorem inv_sqrtTwo : sqrtTwo⁻¹ = (2⁻¹ : QSqrt2) * sqrtTwo := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp

theorem rho_eq_sqrtTwo_sub_one : rho = sqrtTwo - 1 := by ext <;> simp
theorem mu_eq_neg_sqrtTwo_sub_one : mu = -sqrtTwo - 1 := by ext <;> simp

theorem rho_mul_neg_mu : rho * (-mu) = 1 := by ext <;> simp; norm_num
@[simp] theorem rho_mul_mu : rho * mu = -1 := by ext <;> simp; norm_num
@[simp] theorem mu_mul_rho : mu * rho = -1 := by ext <;> simp; norm_num
@[simp] theorem rho_add_mu : rho + mu = -2 := by ext <;> simp; norm_num
@[simp] theorem rho_sub_mu : rho - mu = 2 * sqrtTwo := by ext <;> simp; norm_num

theorem rho_ne_zero : rho ≠ 0 := by
  intro h
  have h1 : rho.im = (0 : QSqrt2).im := congrArg QuadraticAlgebra.im h
  simp at h1

theorem mu_ne_zero : mu ≠ 0 := by
  intro h
  have h1 : mu.im = (0 : QSqrt2).im := congrArg QuadraticAlgebra.im h
  simp at h1

@[simp]
theorem inv_rho : rho⁻¹ = -mu :=
  inv_eq_of_mul_eq_one_right rho_mul_neg_mu

@[simp]
theorem inv_mu : mu⁻¹ = -rho := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp

@[simp] theorem one_add_rho : 1 + rho = sqrtTwo := by ext <;> simp
@[simp] theorem rho_add_one : rho + 1 = sqrtTwo := by ext <;> simp

theorem rho_sq : rho ^ 2 = 1 - 2 * rho := by ext <;> simp [sq]; norm_num
theorem mu_sq : mu ^ 2 = 1 - 2 * mu := by ext <;> simp [sq]; norm_num
theorem one_add_rho_sq : 1 + rho ^ 2 = 2 * (1 - rho) := by ext <;> simp [sq] <;> norm_num
theorem one_add_mu_sq : 1 + mu ^ 2 = 2 * (1 - mu) := by ext <;> simp [sq] <;> norm_num

theorem one_add_rho_sq_ne_zero : 1 + rho ^ 2 ≠ 0 := by
  intro h
  have h1 : (1 + rho ^ 2).re = (0 : QSqrt2).re := congrArg QuadraticAlgebra.re h
  simp [sq] at h1
  norm_num at h1

theorem rho_div_one_add_rho_sq : rho / (1 + rho ^ 2) = (1 + rho) / 4 := by
  rw [div_eq_iff one_add_rho_sq_ne_zero]
  ext <;> simp [sq] <;> norm_num

/-- The order-two $\mathbb{Q}$-algebra automorphism $\Phi : \mathbb{Q}(\rho) \simeq_{\mathbb{Q}}
\mathbb{Q}(\rho)$ mapping $\rho \mapsto \mu$. -/
def phi : QSqrt2 ≃ₐ[ℚ] QSqrt2 := QuadraticAlgebra.starAlgEquiv

/-- Definitional expansion of `phi`. -/
theorem phi_def : phi = QuadraticAlgebra.starAlgEquiv := rfl

@[simp] theorem phi_mk (x y : ℚ) : phi ⟨x, y⟩ = ⟨x, -y⟩ := by ext <;> simp [phi]
@[simp] theorem phi_rho : phi rho = mu := by ext <;> simp [phi]
@[simp] theorem phi_mu : phi mu = rho := by ext <;> simp [phi]
@[simp] theorem phi_sqrtTwo : phi sqrtTwo = -sqrtTwo := by ext <;> simp [phi]
@[simp] theorem phi_symm : phi.symm = phi := by ext z <;> rfl
@[simp] theorem phi_phi (z : QSqrt2) : phi (phi z) = z := by ext <;> simp [phi]

theorem phi_involutive : Function.Involutive phi := phi_phi

theorem phi_ne_refl : phi ≠ AlgEquiv.refl := by
  intro h
  have h1 : phi rho = rho := congrFun (congrArg DFunLike.coe h) rho
  rw [phi_rho] at h1
  have h2 : mu.im = rho.im := congrArg QuadraticAlgebra.im h1
  simp at h2
  norm_num at h2

/-- Every $\mathbb{Q}$-algebra automorphism of $\mathbb{Q}(\rho)$ is either the identity or
`phi`. -/
theorem algEquiv_qsqrt2_eq_refl_or_phi (σ : QSqrt2 ≃ₐ[ℚ] QSqrt2) :
    σ = AlgEquiv.refl ∨ σ = phi := by
  have hsq : (σ sqrtTwo) ^ 2 = sqrtTwo ^ 2 := by
    rw [← map_pow, sqrtTwo_sq, map_ofNat]
  have hmul : (σ sqrtTwo - sqrtTwo) * (σ sqrtTwo + sqrtTwo) = 0 := by
    linear_combination hsq
  have hmk : ∀ z : QSqrt2, z = algebraMap ℚ QSqrt2 z.re + algebraMap ℚ QSqrt2 z.im * sqrtTwo := by
    intro z
    ext <;> simp
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left
    apply AlgEquiv.ext
    intro z
    conv_lhs => rw [hmk z]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, sub_eq_zero.mp h1, ← hmk z]
    rfl
  · right
    apply AlgEquiv.ext
    intro z
    conv_lhs => rw [hmk z]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, eq_neg_of_add_eq_zero_left h2]
    ext <;> simp [phi]

/-- The automorphism group $\mathrm{Aut}_{\mathbb{Q}}(\mathbb{Q}(\rho))$ has order two. -/
theorem card_algEquiv_qsqrt2 : Nat.card (QSqrt2 ≃ₐ[ℚ] QSqrt2) = 2 := by
  have heq : (QSqrt2 ≃ₐ[ℚ] QSqrt2) ≃ Bool :=
    { toFun := fun σ ↦ by classical exact decide (σ = phi)
      invFun := fun b ↦ if b then phi else AlgEquiv.refl
      left_inv := fun σ ↦ by
        rcases algEquiv_qsqrt2_eq_refl_or_phi σ with rfl | rfl
        · simp [Ne.symm phi_ne_refl]
        · simp
      right_inv := fun b ↦ by
        cases b <;> simp [Ne.symm phi_ne_refl] }
  rw [Nat.card_congr heq]
  simp

/-- The automorphism group $\mathrm{Aut}_{\mathbb{Q}}(\mathbb{Q}(\rho))$ is generated by `phi`. -/
theorem zpowers_phi_eq_top : Subgroup.zpowers phi = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  rcases algEquiv_qsqrt2_eq_refl_or_phi σ with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers phi

/-- The canonical real embedding $\mathbb{Q}(\rho) \hookrightarrow \mathbb{R}$ sending
$\sqrt{2} \mapsto \sqrt{2} \in \mathbb{R}$. -/
noncomputable def toReal : QSqrt2 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 2, by simp⟩

/-- Definitional expansion of `toReal`. -/
theorem toReal_def : toReal = QuadraticAlgebra.lift ⟨Real.sqrt 2, by simp⟩ := rfl

@[simp]
theorem toReal_mk (x y : ℚ) : toReal ⟨x, y⟩ = (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
  simp [toReal, Algebra.smul_def]

theorem toReal_injective : Function.Injective toReal :=
  RingHom.injective toReal.toRingHom

@[simp] theorem toReal_sqrtTwo : toReal sqrtTwo = Real.sqrt 2 := by simp [toReal, sqrtTwo]
@[simp] theorem toReal_rho : toReal rho = Real.sqrt 2 - 1 := by simp [rho]; ring
@[simp] theorem toReal_mu : toReal mu = -Real.sqrt 2 - 1 := by simp [mu]; ring

theorem toReal_rho_pos : 0 < toReal rho := by
  rw [toReal_rho, sub_pos, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem toReal_rho_nonneg : 0 ≤ toReal rho := le_of_lt toReal_rho_pos

theorem toReal_mu_neg : toReal mu < 0 := by
  rw [toReal_mu]
  have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith

/-! ### 2. Matrices $K$, $B$, $D$ and their $n$-th Kronecker powers -/

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

@[simp]
private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := rfl

@[simp]
private lemma zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  change (∑ x : Fin 2, f x) = f 0 + f 1
  exact Fin.sum_univ_two f

/-- The $2 \times 2$ Hadamard-type matrix $K = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & 1 \\
1 & -1 \end{bmatrix}$ over $\mathbb{Q}(\rho)$. -/
def matrixK : Matrix (ZMod 2) (ZMod 2) QSqrt2 :=
  Matrix.of fun i j ↦ sqrtTwo⁻¹ * if i = 1 ∧ j = 1 then -1 else 1

/-- Definitional expansion of `matrixK`. -/
theorem matrixK_def :
    matrixK = Matrix.of fun i j ↦ sqrtTwo⁻¹ * if i = 1 ∧ j = 1 then -1 else 1 := rfl

@[simp, grind =]
theorem matrixK_apply (i j : ZMod 2) :
    matrixK i j = sqrtTwo⁻¹ * if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- The $2 \times 2$ eigenvector matrix $B = \begin{bmatrix} 1 & \sqrt{2} - 1 \\
1 & -\sqrt{2} - 1 \end{bmatrix} = \begin{bmatrix} 1 & \rho \\ 1 & \mu \end{bmatrix}$ over
$\mathbb{Q}(\rho)$. -/
def matrixB : Matrix (ZMod 2) (ZMod 2) QSqrt2 :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then rho else mu

/-- Definitional expansion of `matrixB`. -/
theorem matrixB_def :
    matrixB = Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then rho else mu := rfl

@[simp, grind =]
theorem matrixB_apply (i j : ZMod 2) :
    matrixB i j = if j = 0 then 1 else if i = 0 then rho else mu := rfl

/-- The $2 \times 2$ diagonal eigenvalue matrix $D = \begin{bmatrix} 1 & 0 \\
0 & -1 \end{bmatrix}$ over $\mathbb{Q}(\rho)$. -/
def matrixD : Matrix (ZMod 2) (ZMod 2) QSqrt2 :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional expansion of `matrixD`. -/
theorem matrixD_def :
    matrixD = Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := rfl

@[simp, grind =]
theorem matrixD_apply (i j : ZMod 2) :
    matrixD i j = if i = j then (if i = 0 then 1 else -1) else 0 := rfl

/-- The explicit inverse matrix $B^{-1} = \frac{1}{2\sqrt{2}} \begin{bmatrix} -\mu & \rho \\
1 & -1 \end{bmatrix}$ of $B$ over $\mathbb{Q}(\rho)$. -/
def matrixBInv : Matrix (ZMod 2) (ZMod 2) QSqrt2 :=
  Matrix.of fun i j ↦
    (2 * sqrtTwo)⁻¹ * if i = 0 then (if j = 0 then -mu else rho) else (if j = 0 then 1 else -1)

/-- Definitional expansion of `matrixBInv`. -/
theorem matrixBInv_def :
    matrixBInv = Matrix.of fun i j ↦
      (2 * sqrtTwo)⁻¹ *
        if i = 0 then (if j = 0 then -mu else rho) else (if j = 0 then 1 else -1) := rfl

@[simp, grind =]
theorem matrixBInv_apply (i j : ZMod 2) :
    matrixBInv i j =
      (2 * sqrtTwo)⁻¹ *
        if i = 0 then (if j = 0 then -mu else rho) else (if j = 0 then 1 else -1) := rfl

/-- Real counterpart of `matrixK` obtained by mapping entries via `toReal`. -/
noncomputable def matrixKReal : Matrix (ZMod 2) (ZMod 2) ℝ := matrixK.map toReal

/-- Real counterpart of `matrixB` obtained by mapping entries via `toReal`. -/
noncomputable def matrixBReal : Matrix (ZMod 2) (ZMod 2) ℝ := matrixB.map toReal

/-- Real counterpart of `matrixD` obtained by mapping entries via `toReal`. -/
noncomputable def matrixDReal : Matrix (ZMod 2) (ZMod 2) ℝ := matrixD.map toReal

/-- Real counterpart of `matrixBInv` obtained by mapping entries via `toReal`. -/
noncomputable def matrixBInvReal : Matrix (ZMod 2) (ZMod 2) ℝ := matrixBInv.map toReal

@[simp, grind =]
theorem matrixKReal_apply (i j : ZMod 2) :
    matrixKReal i j = (Real.sqrt 2)⁻¹ * if i = 1 ∧ j = 1 then -1 else 1 := by
  simp only [matrixKReal, Matrix.map_apply, matrixK_apply, map_mul, map_inv₀, toReal_sqrtTwo]
  split_ifs <;> simp

@[simp, grind =]
theorem matrixBReal_apply (i j : ZMod 2) :
    matrixBReal i j =
      if j = 0 then 1 else if i = 0 then Real.sqrt 2 - 1 else -Real.sqrt 2 - 1 := by
  simp only [matrixBReal, Matrix.map_apply, matrixB_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem matrixDReal_apply (i j : ZMod 2) :
    matrixDReal i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  simp only [matrixDReal, Matrix.map_apply, matrixD_apply]
  split_ifs <;> simp

/-- The intertwining matrix identity $B K = D B$ over $\mathbb{Q}(\rho)$. -/
theorem matrixB_mul_matrixK : matrixB * matrixK = matrixD * matrixB := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_zmod_two, sum_zmod_two]
  rcases zmod_two_cases j with rfl | rfl
  · rcases zmod_two_cases i with rfl | rfl <;> (ext <;> simp)
  · rcases zmod_two_cases i with rfl | rfl <;> (ext <;> simp; norm_num)

/-- The intertwining matrix identity $B K = D B$ over $\mathbb{R}$. -/
theorem matrixBReal_mul_matrixKReal :
    matrixBReal * matrixKReal = matrixDReal * matrixBReal := by
  simpa [matrixBReal, matrixKReal, matrixDReal, Matrix.map_mul] using
    congrArg (fun M : Matrix (ZMod 2) (ZMod 2) QSqrt2 ↦ M.map toReal) matrixB_mul_matrixK

/-- The first row $(1, \sqrt{2} - 1)$ of $B$ is a left eigenvector of $K$ with eigenvalue $1$. -/
theorem row_zero_matrixB_vecMul_matrixK :
    matrixB.row 0 ᵥ* matrixK = matrixB.row 0 := by
  funext j
  change (matrixB * matrixK) 0 j = matrixB 0 j
  rw [matrixB_mul_matrixK, Matrix.mul_apply, sum_zmod_two]
  simp

/-- The second row $(1, -\sqrt{2} - 1)$ of $B$ is a left eigenvector of $K$ with eigenvalue
$-1$. -/
theorem row_one_matrixB_vecMul_matrixK :
    matrixB.row 1 ᵥ* matrixK = -matrixB.row 1 := by
  funext j
  change (matrixB * matrixK) 1 j = -matrixB 1 j
  rw [matrixB_mul_matrixK, Matrix.mul_apply, sum_zmod_two]
  rcases zmod_two_cases j with rfl | rfl <;> simp

/-- Over $\mathbb{R}$, the first row $(1, \sqrt{2} - 1)$ of $B$ is a left eigenvector of $K$
with eigenvalue $1$. -/
theorem row_zero_matrixBReal_vecMul_matrixKReal :
    matrixBReal.row 0 ᵥ* matrixKReal = matrixBReal.row 0 := by
  funext j
  change (matrixBReal * matrixKReal) 0 j = matrixBReal 0 j
  rw [matrixBReal_mul_matrixKReal, Matrix.mul_apply, sum_zmod_two]
  simp

/-- Over $\mathbb{R}$, the second row $(1, -\sqrt{2} - 1)$ of $B$ is a left eigenvector of $K$
with eigenvalue $-1$. -/
theorem row_one_matrixBReal_vecMul_matrixKReal :
    matrixBReal.row 1 ᵥ* matrixKReal = -matrixBReal.row 1 := by
  funext j
  change (matrixBReal * matrixKReal) 1 j = -matrixBReal 1 j
  rw [matrixBReal_mul_matrixKReal, Matrix.mul_apply, sum_zmod_two]
  rcases zmod_two_cases j with rfl | rfl <;> simp

/-- The matrix $K$ is an involution: $K^2 = I_2$. -/
@[simp]
theorem matrixK_mul_matrixK : matrixK * matrixK = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, sum_zmod_two]
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  · ext <;> simp; norm_num
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp; norm_num

/-- Over $\mathbb{R}$, $K^2 = I_2$. -/
@[simp]
theorem matrixKReal_mul_matrixKReal : matrixKReal * matrixKReal = 1 := by
  rw [matrixKReal, ← Matrix.map_mul, matrixK_mul_matrixK]
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;> simp

/-- Right-inverse identity $B B^{-1} = I_2$ over $\mathbb{Q}(\rho)$. -/
@[simp]
theorem matrixB_mul_matrixBInv : matrixB * matrixBInv = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, sum_zmod_two]
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  · ext <;> simp; norm_num
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp; norm_num

/-- Left-inverse identity $B^{-1} B = I_2$ over $\mathbb{Q}(\rho)$. -/
@[simp]
theorem matrixBInv_mul_matrixB : matrixBInv * matrixB = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, sum_zmod_two]
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
  · ext <;> simp; norm_num
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp; norm_num

/-- Right-inverse identity $B B^{-1} = I_2$ over $\mathbb{R}$. -/
@[simp]
theorem matrixBReal_mul_matrixBInvReal : matrixBReal * matrixBInvReal = 1 := by
  rw [matrixBReal, matrixBInvReal, ← Matrix.map_mul, matrixB_mul_matrixBInv]
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;> simp

/-- Left-inverse identity $B^{-1} B = I_2$ over $\mathbb{R}$. -/
@[simp]
theorem matrixBInvReal_mul_matrixBReal : matrixBInvReal * matrixBReal = 1 := by
  rw [matrixBReal, matrixBInvReal, ← Matrix.map_mul, matrixBInv_mul_matrixB]
  ext i j
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;> simp

/-- The $n$-th Kronecker power $M^{[n]}$ of a $2 \times 2$ matrix $M$, indexed by binary words
`u, v : Fin n → ZMod 2`, with $(u, v)$-entry $\prod_{i=0}^{n-1} M_{u_i, v_i}$. -/
def kroneckerPow {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) R :=
  Matrix.of fun u v ↦ ∏ i : Fin n, M (u i) (v i)

/-- Definitional expansion of `kroneckerPow`. -/
theorem kroneckerPow_def {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) :
    kroneckerPow M n = Matrix.of fun u v ↦ ∏ i : Fin n, M (u i) (v i) := rfl

@[simp, grind =]
theorem kroneckerPow_apply {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R)
    (n : ℕ) (u v : Fin n → ZMod 2) :
    kroneckerPow M n u v = ∏ i : Fin n, M (u i) (v i) := rfl

@[simp]
theorem kroneckerPow_zero {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R) :
    kroneckerPow M 0 = 1 := by
  ext u v
  have hu : u = v := Subsingleton.elim u v
  subst hu
  simp

/-- For $n = 1$, reindexing `kroneckerPow M 1` along `fun a (_ : Fin 1) ↦ a` recovers $M$. -/
theorem kroneckerPow_one_submatrix {R : Type*} [CommSemiring R]
    (M : Matrix (ZMod 2) (ZMod 2) R) :
    (kroneckerPow M 1).submatrix (fun a (_ : Fin 1) ↦ a) (fun b (_ : Fin 1) ↦ b) = M := by
  ext i j
  simp

/-- Recursive head-tail factorization of $M^{[n+1]}$, corresponding to the Kronecker product
decomposition $M^{[n+1]} = M \otimes M^{[n]}$. -/
theorem kroneckerPow_succ_apply {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R)
    (n : ℕ) (u v : Fin (n + 1) → ZMod 2) :
    kroneckerPow M (n + 1) u v =
      M (u 0) (v 0) * kroneckerPow M n (Fin.tail u) (Fin.tail v) := by
  simp only [kroneckerPow_apply, Fin.prod_univ_succ, Fin.tail]

/-- Explicit identification of `kroneckerPow M (n + 1)` with the Kronecker product
`Matrix.kroneckerMap (· * ·) M (kroneckerPow M n)` via `Fin.consEquiv`. -/
theorem kroneckerPow_succ_eq_submatrix_kroneckerMap {R : Type*} [CommSemiring R]
    (M : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) :
    kroneckerPow M (n + 1) =
      (Matrix.kroneckerMap (· * ·) M (kroneckerPow M n)).submatrix
        (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)).symm
        (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)).symm := by
  ext u v
  exact kroneckerPow_succ_apply M n u v

/-- Recursive init-last factorization of $M^{[n+1]}$, corresponding to the right Kronecker
product decomposition $M^{[n+1]} = M^{[n]} \otimes M$. -/
theorem kroneckerPow_succ_apply_castSucc {R : Type*} [CommSemiring R]
    (M : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) (u v : Fin (n + 1) → ZMod 2) :
    kroneckerPow M (n + 1) u v =
      kroneckerPow M n (Fin.init u) (Fin.init v) * M (u (Fin.last n)) (v (Fin.last n)) := by
  simp only [kroneckerPow_apply, Fin.prod_univ_castSucc, Fin.init]

/-- Order-preserving equivalence `Bool ≃ ZMod 2` mapping `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := x ≠ 0
  left_inv b := by cases b <;> decide
  right_inv x := by rcases zmod_two_cases x with rfl | rfl <;> decide

/-- Big-endian lexicographic equivalence `Fin (2 ^ n) ≃ (Fin n → ZMod 2)` enumerating the binary
words of length $n$ in lexicographic order. -/
def bitVecLexEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  (TauCeti.bigEndianBitVecEquiv n).trans (Equiv.piCongrRight fun _ ↦ boolEquivZModTwo)

/-- Reindexing of `kroneckerPow M n` as a $2^n \times 2^n$ matrix indexed by `Fin (2 ^ n)` in
lexicographic order on `Fin n → ZMod 2`. -/
def kroneckerPowFin {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  (kroneckerPow M n).submatrix (bitVecLexEquiv n) (bitVecLexEquiv n)

@[simp, grind =]
theorem kroneckerPowFin_apply {R : Type*} [CommSemiring R] (M : Matrix (ZMod 2) (ZMod 2) R)
    (n : ℕ) (i j : Fin (2 ^ n)) :
    kroneckerPowFin M n i j = kroneckerPow M n (bitVecLexEquiv n i) (bitVecLexEquiv n j) := rfl

/-- The $n$-th Kronecker power of the $2 \times 2$ identity matrix is the identity matrix. -/
@[simp]
theorem kroneckerPow_one {R : Type*} [CommSemiring R] (n : ℕ) :
    kroneckerPow (1 : Matrix (ZMod 2) (ZMod 2) R) n = 1 := by
  ext u v
  rw [kroneckerPow_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ v i := Function.ne_iff.mp huv
    rw [Matrix.one_apply_ne huv]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Multiplicativity of the $n$-th Kronecker power: $(A B)^{[n]} = A^{[n]} B^{[n]}$. -/
theorem kroneckerPow_mul {R : Type*} [CommSemiring R]
    (A B : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) :
    kroneckerPow (A * B) n = kroneckerPow A n * kroneckerPow B n := by
  ext u v
  simp only [kroneckerPow_apply, Matrix.mul_apply]
  classical
  have h := Fintype.prod_sum (fun (i : Fin n) (k : ZMod 2) ↦ A (u i) k * B k (v i))
  simpa [Finset.prod_mul_distrib] using h

/-- The transpose of an $n$-th Kronecker power is the $n$-th Kronecker power of the transpose. -/
theorem kroneckerPow_transpose {R : Type*} [CommSemiring R]
    (M : Matrix (ZMod 2) (ZMod 2) R) (n : ℕ) :
    (kroneckerPow M n).transpose = kroneckerPow M.transpose n := by
  ext u v; rfl

/-- Mapping a ring homomorphism over `kroneckerPow M n` commutes with `kroneckerPow`. -/
theorem kroneckerPow_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (M : Matrix (ZMod 2) (ZMod 2) R) (f : R →+* S) (n : ℕ) :
    (kroneckerPow M n).map f = kroneckerPow (M.map f) n := by
  ext u v
  simp [kroneckerPow_apply, map_prod]

/-- The matrix identity $B^{[n]} K^{[n]} = D^{[n]} B^{[n]}$ over $\mathbb{Q}(\rho)$. -/
theorem kroneckerPow_matrixB_mul_kroneckerPow_matrixK (n : ℕ) :
    kroneckerPow matrixB n * kroneckerPow matrixK n =
      kroneckerPow matrixD n * kroneckerPow matrixB n := by
  rw [← kroneckerPow_mul, matrixB_mul_matrixK, kroneckerPow_mul]

/-- The matrix identity $B^{[n]} K^{[n]} = D^{[n]} B^{[n]}$ over $\mathbb{R}$. -/
theorem kroneckerPow_matrixBReal_mul_kroneckerPow_matrixKReal (n : ℕ) :
    kroneckerPow matrixBReal n * kroneckerPow matrixKReal n =
      kroneckerPow matrixDReal n * kroneckerPow matrixBReal n := by
  rw [← kroneckerPow_mul, matrixBReal_mul_matrixKReal, kroneckerPow_mul]

/-- The $n$-th Kronecker power $K^{[n]}$ is an involution: $(K^{[n]})^2 = I_{2^n}$. -/
@[simp]
theorem kroneckerPow_matrixK_mul_self (n : ℕ) :
    kroneckerPow matrixK n * kroneckerPow matrixK n = 1 := by
  rw [← kroneckerPow_mul, matrixK_mul_matrixK, kroneckerPow_one]

/-- Over $\mathbb{R}$, $(K^{[n]})^2 = I_{2^n}$. -/
@[simp]
theorem kroneckerPow_matrixKReal_mul_self (n : ℕ) :
    kroneckerPow matrixKReal n * kroneckerPow matrixKReal n = 1 := by
  rw [← kroneckerPow_mul, matrixKReal_mul_matrixKReal, kroneckerPow_one]

/-- Right-inverse identity $B^{[n]} (B^{-1})^{[n]} = I_{2^n}$ over $\mathbb{Q}(\rho)$. -/
@[simp]
theorem kroneckerPow_matrixB_mul_inv (n : ℕ) :
    kroneckerPow matrixB n * kroneckerPow matrixBInv n = 1 := by
  rw [← kroneckerPow_mul, matrixB_mul_matrixBInv, kroneckerPow_one]

/-- Left-inverse identity $(B^{-1})^{[n]} B^{[n]} = I_{2^n}$ over $\mathbb{Q}(\rho)$. -/
@[simp]
theorem kroneckerPow_matrixBInv_mul_self (n : ℕ) :
    kroneckerPow matrixBInv n * kroneckerPow matrixB n = 1 := by
  rw [← kroneckerPow_mul, matrixBInv_mul_matrixB, kroneckerPow_one]

/-- Right-inverse identity $B^{[n]} (B^{-1})^{[n]} = I_{2^n}$ over $\mathbb{R}$. -/
@[simp]
theorem kroneckerPow_matrixBReal_mul_inv (n : ℕ) :
    kroneckerPow matrixBReal n * kroneckerPow matrixBInvReal n = 1 := by
  rw [← kroneckerPow_mul, matrixBReal_mul_matrixBInvReal, kroneckerPow_one]

/-- Left-inverse identity $(B^{-1})^{[n]} B^{[n]} = I_{2^n}$ over $\mathbb{R}$. -/
@[simp]
theorem kroneckerPow_matrixBInvReal_mul_self (n : ℕ) :
    kroneckerPow matrixBInvReal n * kroneckerPow matrixBReal n = 1 := by
  rw [← kroneckerPow_mul, matrixBInvReal_mul_matrixBReal, kroneckerPow_one]

private lemma matrixD_self_eq_neg_one_pow {R : Type*} [CommRing R] (a : ZMod 2) :
    (if a = 0 then (1 : R) else -1) = (-1 : R) ^ a.val := by
  rcases zmod_two_cases a with rfl | rfl <;> simp

/-- Closed-form entry formula for $D^{[n]}$: $D^{[n]}$ is diagonal with $(-1)^{\mathrm{wt}(u)}$
on row $u$ (hence $+1$ on even-weight rows and $-1$ on odd-weight rows). -/
theorem kroneckerPow_matrixD_apply (n : ℕ) (u v : Fin n → ZMod 2) :
    kroneckerPow matrixD n u v = if u = v then (-1 : QSqrt2) ^ hammingNorm u else 0 := by
  rw [kroneckerPow_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, matrixD_apply, matrixD_self_eq_neg_one_pow]
    rw [Finset.prod_pow_eq_pow_sum, TauCeti.sum_val_eq_hammingNorm]
  · simp only [huv, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ v i := Function.ne_iff.mp huv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [matrixD_apply, hi])

/-- Closed-form entry formula for $D^{[n]}$ over $\mathbb{R}$. -/
theorem kroneckerPow_matrixDReal_apply (n : ℕ) (u v : Fin n → ZMod 2) :
    kroneckerPow matrixDReal n u v = if u = v then (-1 : ℝ) ^ hammingNorm u else 0 := by
  rw [kroneckerPow_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, matrixDReal_apply, matrixD_self_eq_neg_one_pow]
    rw [Finset.prod_pow_eq_pow_sum, TauCeti.sum_val_eq_hammingNorm]
  · simp only [huv, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ v i := Function.ne_iff.mp huv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [matrixDReal_apply, hi])

/-- Entry formula for the zero-th row of $B^{[n]}$: $(B^{[n]})_{0, v} = \rho^{\mathrm{wt}(v)}$. -/
theorem kroneckerPow_matrixB_row_zero (n : ℕ) (v : Fin n → ZMod 2) :
    kroneckerPow matrixB n 0 v = rho ^ hammingNorm v := by
  rw [kroneckerPow_apply, ← TauCeti.sum_val_eq_hammingNorm, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod_two_cases (v i) with h | h <;> simp [h]

private lemma neg_one_pow_zmod_two_add_val {R : Type*} [CommRing R] (x y : ZMod 2) :
    (-1 : R) ^ (x + y).val = (-1 : R) ^ x.val * (-1 : R) ^ y.val := by
  rcases zmod_two_cases x with rfl | rfl <;> rcases zmod_two_cases y with rfl | rfl <;> simp

private lemma neg_one_pow_sum_zmod_two_val {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : R) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : R) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod_two_add_val, ih]

private lemma ite_eq_one_and_eq_one_eq_neg_one_pow_mul {R : Type*} [CommRing R]
    (a b : ZMod 2) :
    (if a = 1 ∧ b = 1 then (-1 : R) else 1) = (-1 : R) ^ (a * b).val := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> simp

/-- Closed-form Walsh-Hadamard entry formula for $K^{[n]}$ over $\mathbb{Q}(\rho)$:
$(K^{[n]})_{u, v} = (\sqrt{2})^{-n} (-1)^{u \cdot v}$. -/
theorem kroneckerPow_matrixK_apply (n : ℕ) (u v : Fin n → ZMod 2) :
    kroneckerPow matrixK n u v = (sqrtTwo⁻¹) ^ n * (-1 : QSqrt2) ^ (u ⬝ᵥ v).val := by
  rw [kroneckerPow_apply]
  simp only [matrixK_apply, ite_eq_one_and_eq_one_eq_neg_one_pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    dotProduct, neg_one_pow_sum_zmod_two_val]

/-- Closed-form Walsh-Hadamard entry formula for $K^{[n]}$ over $\mathbb{R}$:
$(K^{[n]})_{u, v} = (\sqrt{2})^{-n} (-1)^{u \cdot v}$. -/
theorem kroneckerPow_matrixKReal_apply (n : ℕ) (u v : Fin n → ZMod 2) :
    kroneckerPow matrixKReal n u v = ((Real.sqrt 2)⁻¹) ^ n * (-1 : ℝ) ^ (u ⬝ᵥ v).val := by
  rw [kroneckerPow_apply]
  simp only [matrixKReal_apply, ite_eq_one_and_eq_one_eq_neg_one_pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    dotProduct, neg_one_pow_sum_zmod_two_val]

/-! ### 3. Eigenspace basis for $K^{[n]}$ (Lemma 1) -/

/-- Row $u$ of $B^{[n]}$ is a left eigenvector of $K^{[n]}$ with eigenvalue
$(-1)^{\mathrm{wt}(u)}$. -/
theorem row_kroneckerPow_matrixB_vecMul_kroneckerPow_matrixK (n : ℕ) (u : Fin n → ZMod 2) :
    (kroneckerPow matrixB n).row u ᵥ* kroneckerPow matrixK n =
      ((-1 : QSqrt2) ^ hammingNorm u) • (kroneckerPow matrixB n).row u := by
  funext v
  change (kroneckerPow matrixB n * kroneckerPow matrixK n) u v = _
  rw [kroneckerPow_matrixB_mul_kroneckerPow_matrixK, Matrix.mul_apply, Finset.sum_eq_single u]
  · rw [kroneckerPow_matrixD_apply]; simp
  · intro w _ hwu; rw [kroneckerPow_matrixD_apply]; simp [Ne.symm hwu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Over $\mathbb{R}$, row $u$ of $B^{[n]}$ is a left eigenvector of $K^{[n]}$ with eigenvalue
$(-1)^{\mathrm{wt}(u)}$. -/
theorem row_kroneckerPow_matrixBReal_vecMul_kroneckerPow_matrixKReal (n : ℕ) (u : Fin n → ZMod 2) :
    (kroneckerPow matrixBReal n).row u ᵥ* kroneckerPow matrixKReal n =
      ((-1 : ℝ) ^ hammingNorm u) • (kroneckerPow matrixBReal n).row u := by
  funext v
  change (kroneckerPow matrixBReal n * kroneckerPow matrixKReal n) u v = _
  rw [kroneckerPow_matrixBReal_mul_kroneckerPow_matrixKReal, Matrix.mul_apply,
    Finset.sum_eq_single u]
  · rw [kroneckerPow_matrixDReal_apply]; simp
  · intro w _ hwu; rw [kroneckerPow_matrixDReal_apply]; simp [Ne.symm hwu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma single_one_vecMul {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (u : ι) : Pi.single u (1 : R) ᵥ* M = M.row u := by
  funext v; simp [vecMul]

/-- Linear equivalence `(ι → R) ≃ₗ[R] (ι → R)` induced by right multiplication by an invertible
matrix `A` with two-sided inverse `AInv`. -/
def vecMulEquivOfMulEqOne {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A AInv : Matrix ι ι R) (h1 : A * AInv = 1) (h2 : AInv * A = 1) : (ι → R) ≃ₗ[R] (ι → R) where
  toFun w := w ᵥ* AInv
  map_add' x y := by funext j; simp [vecMul, add_dotProduct]
  map_smul' c x := by funext j; simp [vecMul, smul_dotProduct]
  invFun c := c ᵥ* A
  left_inv w := by dsimp; rw [vecMul_vecMul, h2, vecMul_one]
  right_inv c := by dsimp; rw [vecMul_vecMul, h1, vecMul_one]

/-- The rows of $B^{[n]}$ form a basis of the full vector space `(Fin n → ZMod 2) → QSqrt2`. -/
noncomputable def basisRowKroneckerPowMatrixB (n : ℕ) :
    Module.Basis (Fin n → ZMod 2) QSqrt2 ((Fin n → ZMod 2) → QSqrt2) :=
  Module.Basis.ofEquivFun
    (vecMulEquivOfMulEqOne (kroneckerPow matrixB n) (kroneckerPow matrixBInv n)
      (kroneckerPow_matrixB_mul_inv n) (kroneckerPow_matrixBInv_mul_self n))

@[simp]
theorem basisRowKroneckerPowMatrixB_apply (n : ℕ) (u : Fin n → ZMod 2) :
    basisRowKroneckerPowMatrixB n u = (kroneckerPow matrixB n).row u := by
  rw [basisRowKroneckerPowMatrixB,
    congrFun (Module.Basis.coe_ofEquivFun
      (vecMulEquivOfMulEqOne (kroneckerPow matrixB n) (kroneckerPow matrixBInv n)
        (kroneckerPow_matrixB_mul_inv n) (kroneckerPow_matrixBInv_mul_self n))) u]
  exact single_one_vecMul (kroneckerPow matrixB n) u

@[simp]
theorem basisRowKroneckerPowMatrixB_repr_apply (n : ℕ)
    (w : (Fin n → ZMod 2) → QSqrt2) (u : Fin n → ZMod 2) :
    (basisRowKroneckerPowMatrixB n).repr w u = (w ᵥ* kroneckerPow matrixBInv n) u :=
  Module.Basis.ofEquivFun_repr_apply _ w u

/-- Over $\mathbb{R}$, the rows of $B^{[n]}$ form a basis of `(Fin n → ZMod 2) → ℝ`. -/
noncomputable def basisRowKroneckerPowMatrixBReal (n : ℕ) :
    Module.Basis (Fin n → ZMod 2) ℝ ((Fin n → ZMod 2) → ℝ) :=
  Module.Basis.ofEquivFun
    (vecMulEquivOfMulEqOne (kroneckerPow matrixBReal n) (kroneckerPow matrixBInvReal n)
      (kroneckerPow_matrixBReal_mul_inv n) (kroneckerPow_matrixBInvReal_mul_self n))

@[simp]
theorem basisRowKroneckerPowMatrixBReal_apply (n : ℕ) (u : Fin n → ZMod 2) :
    basisRowKroneckerPowMatrixBReal n u = (kroneckerPow matrixBReal n).row u := by
  rw [basisRowKroneckerPowMatrixBReal,
    congrFun (Module.Basis.coe_ofEquivFun
      (vecMulEquivOfMulEqOne (kroneckerPow matrixBReal n) (kroneckerPow matrixBInvReal n)
        (kroneckerPow_matrixBReal_mul_inv n) (kroneckerPow_matrixBInvReal_mul_self n))) u]
  exact single_one_vecMul (kroneckerPow matrixBReal n) u

/-- The left $+1$ eigenspace $\{W \in \mathbb{Q}(\rho)^{F^n} \mid W K^{[n]} = W\}$ of
$K^{[n]}$ over $\mathbb{Q}(\rho)$. -/
def eigenspaceOneK (n : ℕ) : Submodule QSqrt2 ((Fin n → ZMod 2) → QSqrt2) where
  carrier := {W | W ᵥ* kroneckerPow matrixK n = W}
  add_mem' {x y} hx hy := by
    change (x + y) ᵥ* kroneckerPow matrixK n = x + y; rw [add_vecMul, hx, hy]
  zero_mem' := zero_vecMul (kroneckerPow matrixK n)
  smul_mem' c {x} hx := by change (c • x) ᵥ* kroneckerPow matrixK n = c • x; rw [smul_vecMul, hx]

/-- Definitional expansion of `eigenspaceOneK`. -/
theorem eigenspaceOneK_def (n : ℕ) :
    (eigenspaceOneK n : Set ((Fin n → ZMod 2) → QSqrt2)) =
      {W | W ᵥ* kroneckerPow matrixK n = W} := rfl

@[simp, grind =]
theorem mem_eigenspaceOneK_iff {n : ℕ} {W : (Fin n → ZMod 2) → QSqrt2} :
    W ∈ eigenspaceOneK n ↔ W ᵥ* kroneckerPow matrixK n = W := Iff.rfl

/-- The left $+1$ eigenspace $\{W \in \mathbb{R}^{F^n} \mid W K^{[n]} = W\}$ of $K^{[n]}$
over $\mathbb{R}$. -/
noncomputable def eigenspaceOneKReal (n : ℕ) : Submodule ℝ ((Fin n → ZMod 2) → ℝ) where
  carrier := {W | W ᵥ* kroneckerPow matrixKReal n = W}
  add_mem' {x y} hx hy := by
    change (x + y) ᵥ* kroneckerPow matrixKReal n = x + y; rw [add_vecMul, hx, hy]
  zero_mem' := zero_vecMul (kroneckerPow matrixKReal n)
  smul_mem' c {x} hx := by
    change (c • x) ᵥ* kroneckerPow matrixKReal n = c • x; rw [smul_vecMul, hx]

/-- Definitional expansion of `eigenspaceOneKReal`. -/
theorem eigenspaceOneKReal_def (n : ℕ) :
    (eigenspaceOneKReal n : Set ((Fin n → ZMod 2) → ℝ)) =
      {W | W ᵥ* kroneckerPow matrixKReal n = W} := rfl

@[simp, grind =]
theorem mem_eigenspaceOneKReal_iff {n : ℕ} {W : (Fin n → ZMod 2) → ℝ} :
    W ∈ eigenspaceOneKReal n ↔ W ᵥ* kroneckerPow matrixKReal n = W := Iff.rfl

/-- Every even-weight row of $B^{[n]}$ belongs to the $+1$ eigenspace of $K^{[n]}$. -/
theorem row_kroneckerPow_matrixB_mem_eigenspaceOneK (n : ℕ)
    {u : Fin n → ZMod 2} (hu : Even (hammingNorm u)) :
    (kroneckerPow matrixB n).row u ∈ eigenspaceOneK n := by
  rw [mem_eigenspaceOneK_iff, row_kroneckerPow_matrixB_vecMul_kroneckerPow_matrixK,
    hu.neg_one_pow, one_smul]

/-- Over $\mathbb{R}$, every even-weight row of $B^{[n]}$ belongs to the $+1$ eigenspace of
$K^{[n]}$. -/
theorem row_kroneckerPow_matrixBReal_mem_eigenspaceOneKReal (n : ℕ)
    {u : Fin n → ZMod 2} (hu : Even (hammingNorm u)) :
    (kroneckerPow matrixBReal n).row u ∈ eigenspaceOneKReal n := by
  rw [mem_eigenspaceOneKReal_iff, row_kroneckerPow_matrixBReal_vecMul_kroneckerPow_matrixKReal,
    hu.neg_one_pow, one_smul]

/-- Extension of a function on even-weight words `{u : Fin n → ZMod 2 // Even (hammingNorm u)}`
by zero on odd-weight words. -/
def extendEven {R : Type*} [Zero R] {n : ℕ}
    (c : {u : Fin n → ZMod 2 // Even (hammingNorm u)} → R) : (Fin n → ZMod 2) → R :=
  fun u ↦ if h : Even (hammingNorm u) then c ⟨u, h⟩ else 0

private lemma extendEven_single {R : Type*} [Semiring R] {n : ℕ}
    (u : {u : Fin n → ZMod 2 // Even (hammingNorm u)}) :
    extendEven (Pi.single u (1 : R)) = Pi.single u.1 (1 : R) := by
  funext v; dsimp [extendEven]
  by_cases hvu : v = u.1
  · subst hvu; simp [u.2]
  · split_ifs with hv
    · have hne : (⟨v, hv⟩ : {w : Fin n → ZMod 2 // Even (hammingNorm w)}) ≠ u :=
        fun h ↦ hvu (congrArg Subtype.val h)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hvu]
    · rw [Pi.single_eq_of_ne hvu]

private lemma vecMul_kroneckerPow_matrixD_apply (n : ℕ)
    (d : (Fin n → ZMod 2) → QSqrt2) (u : Fin n → ZMod 2) :
    (d ᵥ* kroneckerPow matrixD n) u = d u * (-1 : QSqrt2) ^ hammingNorm u := by
  rw [vecMul, dotProduct, Finset.sum_eq_single u]
  · rw [kroneckerPow_matrixD_apply]; simp
  · intro v _ hvu; rw [kroneckerPow_matrixD_apply]; simp [hvu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma vecMul_kroneckerPow_matrixDReal_apply (n : ℕ)
    (d : (Fin n → ZMod 2) → ℝ) (u : Fin n → ZMod 2) :
    (d ᵥ* kroneckerPow matrixDReal n) u = d u * (-1 : ℝ) ^ hammingNorm u := by
  rw [vecMul, dotProduct, Finset.sum_eq_single u]
  · rw [kroneckerPow_matrixDReal_apply]; simp
  · intro v _ hvu; rw [kroneckerPow_matrixDReal_apply]; simp [hvu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private lemma extendEven_vecMul_kroneckerPow_matrixD (n : ℕ)
    (c : {u : Fin n → ZMod 2 // Even (hammingNorm u)} → QSqrt2) :
    extendEven c ᵥ* kroneckerPow matrixD n = extendEven c := by
  funext u; rw [vecMul_kroneckerPow_matrixD_apply]; dsimp [extendEven]
  split_ifs with hu
  · rw [hu.neg_one_pow, mul_one]
  · rw [zero_mul]

private lemma extendEven_vecMul_kroneckerPow_matrixDReal (n : ℕ)
    (c : {u : Fin n → ZMod 2 // Even (hammingNorm u)} → ℝ) :
    extendEven c ᵥ* kroneckerPow matrixDReal n = extendEven c := by
  funext u; rw [vecMul_kroneckerPow_matrixDReal_apply]; dsimp [extendEven]
  split_ifs with hu
  · rw [hu.neg_one_pow, mul_one]
  · rw [zero_mul]

private lemma extendEven_vecMul_matrixB_mem_eigenspaceOneK (n : ℕ)
    (c : {u : Fin n → ZMod 2 // Even (hammingNorm u)} → QSqrt2) :
    extendEven c ᵥ* kroneckerPow matrixB n ∈ eigenspaceOneK n := by
  rw [mem_eigenspaceOneK_iff, vecMul_vecMul, kroneckerPow_matrixB_mul_kroneckerPow_matrixK,
    ← vecMul_vecMul, extendEven_vecMul_kroneckerPow_matrixD]

private lemma extendEven_vecMul_matrixBReal_mem_eigenspaceOneKReal (n : ℕ)
    (c : {u : Fin n → ZMod 2 // Even (hammingNorm u)} → ℝ) :
    extendEven c ᵥ* kroneckerPow matrixBReal n ∈ eigenspaceOneKReal n := by
  rw [mem_eigenspaceOneKReal_iff, vecMul_vecMul,
    kroneckerPow_matrixBReal_mul_kroneckerPow_matrixKReal, ← vecMul_vecMul,
    extendEven_vecMul_kroneckerPow_matrixDReal]

private lemma coeff_eq_zero_of_not_even_of_mem_eigenspaceOneK {n : ℕ}
    {W : (Fin n → ZMod 2) → QSqrt2} (hW : W ∈ eigenspaceOneK n)
    {u : Fin n → ZMod 2} (hu : ¬ Even (hammingNorm u)) :
    (W ᵥ* kroneckerPow matrixBInv n) u = 0 := by
  set d := W ᵥ* kroneckerPow matrixBInv n
  have hdB : d ᵥ* kroneckerPow matrixB n = W := by
    dsimp [d]; rw [vecMul_vecMul, kroneckerPow_matrixBInv_mul_self, vecMul_one]
  have hdK : d ᵥ* kroneckerPow matrixD n ᵥ* kroneckerPow matrixB n = W := by
    rw [vecMul_vecMul, ← kroneckerPow_matrixB_mul_kroneckerPow_matrixK, ← vecMul_vecMul,
      hdB, mem_eigenspaceOneK_iff.mp hW]
  have hdD : d ᵥ* kroneckerPow matrixD n = d := by
    rw [← vecMul_one (d ᵥ* kroneckerPow matrixD n), ← kroneckerPow_matrixB_mul_inv n,
      ← vecMul_vecMul, hdK]
  have hdu := congrFun hdD u
  rw [vecMul_kroneckerPow_matrixD_apply, (Nat.not_even_iff_odd.mp hu).neg_one_pow] at hdu
  have htwo : (2 : QSqrt2) * d u = 0 := by
    calc (2 : QSqrt2) * d u = d u - d u * (-1) := by ring
      _ = 0 := by rw [hdu, sub_self]
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma coeff_eq_zero_of_not_even_of_mem_eigenspaceOneKReal {n : ℕ}
    {W : (Fin n → ZMod 2) → ℝ} (hW : W ∈ eigenspaceOneKReal n)
    {u : Fin n → ZMod 2} (hu : ¬ Even (hammingNorm u)) :
    (W ᵥ* kroneckerPow matrixBInvReal n) u = 0 := by
  set d := W ᵥ* kroneckerPow matrixBInvReal n
  have hdB : d ᵥ* kroneckerPow matrixBReal n = W := by
    dsimp [d]; rw [vecMul_vecMul, kroneckerPow_matrixBInvReal_mul_self, vecMul_one]
  have hdK : d ᵥ* kroneckerPow matrixDReal n ᵥ* kroneckerPow matrixBReal n = W := by
    rw [vecMul_vecMul, ← kroneckerPow_matrixBReal_mul_kroneckerPow_matrixKReal, ← vecMul_vecMul,
      hdB, mem_eigenspaceOneKReal_iff.mp hW]
  have hdD : d ᵥ* kroneckerPow matrixDReal n = d := by
    rw [← vecMul_one (d ᵥ* kroneckerPow matrixDReal n), ← kroneckerPow_matrixBReal_mul_inv n,
      ← vecMul_vecMul, hdK]
  have hdu := congrFun hdD u
  rw [vecMul_kroneckerPow_matrixDReal_apply, (Nat.not_even_iff_odd.mp hu).neg_one_pow] at hdu
  linarith

/-- Linear equivalence between `eigenspaceOneK n` and functions on even-weight words in
`Fin n → ZMod 2`, mapping $W$ to the restriction of $W (B^{-1})^{[n]}$ to even-weight labels. -/
noncomputable def eigenspaceOneKEquivFun (n : ℕ) :
    eigenspaceOneK n ≃ₗ[QSqrt2] ({u : Fin n → ZMod 2 // Even (hammingNorm u)} → QSqrt2) where
  toFun W u := (W.1 ᵥ* kroneckerPow matrixBInv n) u.1
  map_add' W₁ W₂ := by funext u; simp [vecMul, add_dotProduct]
  map_smul' c W := by funext u; simp [vecMul, smul_dotProduct]
  invFun c := ⟨extendEven c ᵥ* kroneckerPow matrixB n,
    by exact extendEven_vecMul_matrixB_mem_eigenspaceOneK n c⟩
  left_inv W := by
    ext1
    have h1 :
        extendEven (fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦
          (W.1 ᵥ* kroneckerPow matrixBInv n) u.1) = W.1 ᵥ* kroneckerPow matrixBInv n := by
      funext u; dsimp [extendEven]; split_ifs with hu
      · rfl
      · exact (coeff_eq_zero_of_not_even_of_mem_eigenspaceOneK W.2 hu).symm
    change extendEven _ ᵥ* kroneckerPow matrixB n = W.1
    rw [h1, vecMul_vecMul, kroneckerPow_matrixBInv_mul_self, vecMul_one]
  right_inv c := by
    funext u
    change ((extendEven c ᵥ* kroneckerPow matrixB n) ᵥ* kroneckerPow matrixBInv n) u.1 = c u
    rw [vecMul_vecMul, kroneckerPow_matrixB_mul_inv, vecMul_one]; dsimp [extendEven]; simp [u.2]

/-- The rows of $B^{[n]}$ with even-weight labels form a basis of the $+1$ eigenspace
`eigenspaceOneK n` of $K^{[n]}$ over $\mathbb{Q}(\rho)$. -/
noncomputable def basisEigenspaceOneK (n : ℕ) :
    Module.Basis {u : Fin n → ZMod 2 // Even (hammingNorm u)} QSqrt2 (eigenspaceOneK n) :=
  Module.Basis.ofEquivFun (eigenspaceOneKEquivFun n)

@[simp]
theorem coe_basisEigenspaceOneK_apply (n : ℕ)
    (u : {u : Fin n → ZMod 2 // Even (hammingNorm u)}) :
    ((basisEigenspaceOneK n u : eigenspaceOneK n) : (Fin n → ZMod 2) → QSqrt2) =
      (kroneckerPow matrixB n).row u.1 := by
  rw [basisEigenspaceOneK, congrFun (Module.Basis.coe_ofEquivFun (eigenspaceOneKEquivFun n)) u]
  change extendEven (Pi.single u (1 : QSqrt2)) ᵥ* kroneckerPow matrixB n =
    (kroneckerPow matrixB n).row u.1
  rw [extendEven_single, single_one_vecMul]

/-- The even-weight rows of $B^{[n]}$ are linearly independent over $\mathbb{Q}(\rho)$. -/
theorem linearIndependent_even_row_kroneckerPow_matrixB (n : ℕ) :
    LinearIndependent QSqrt2
      (fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦
        (kroneckerPow matrixB n).row u.1) := by
  have h := (basisEigenspaceOneK n).linearIndependent.map' (eigenspaceOneK n).subtype
    (Submodule.ker_subtype (eigenspaceOneK n))
  have hfun : (eigenspaceOneK n).subtype ∘ basisEigenspaceOneK n =
      fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦ (kroneckerPow matrixB n).row u.1 :=
    funext fun u ↦ coe_basisEigenspaceOneK_apply n u
  rwa [hfun] at h

/-- The $\mathbb{Q}(\rho)$-linear span of the even-weight rows of $B^{[n]}$ equals the $+1$
eigenspace `eigenspaceOneK n` of $K^{[n]}$. -/
theorem span_even_row_kroneckerPow_matrixB (n : ℕ) :
    Submodule.span QSqrt2
      (Set.range fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦
        (kroneckerPow matrixB n).row u.1) = eigenspaceOneK n := by
  have h := congrArg (Submodule.map (eigenspaceOneK n).subtype) (basisEigenspaceOneK n).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  have hfun : (eigenspaceOneK n).subtype ∘ basisEigenspaceOneK n =
      fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦ (kroneckerPow matrixB n).row u.1 :=
    funext fun u ↦ coe_basisEigenspaceOneK_apply n u
  rwa [hfun] at h

/-- Linear equivalence between `eigenspaceOneKReal n` and functions on even-weight words in
`Fin n → ZMod 2` over $\mathbb{R}$. -/
noncomputable def eigenspaceOneKRealEquivFun (n : ℕ) :
    eigenspaceOneKReal n ≃ₗ[ℝ] ({u : Fin n → ZMod 2 // Even (hammingNorm u)} → ℝ) where
  toFun W u := (W.1 ᵥ* kroneckerPow matrixBInvReal n) u.1
  map_add' W₁ W₂ := by funext u; simp [vecMul, add_dotProduct]
  map_smul' c W := by funext u; simp [vecMul, smul_dotProduct]
  invFun c := ⟨extendEven c ᵥ* kroneckerPow matrixBReal n,
    by exact extendEven_vecMul_matrixBReal_mem_eigenspaceOneKReal n c⟩
  left_inv W := by
    ext1
    have h1 :
        extendEven (fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦
          (W.1 ᵥ* kroneckerPow matrixBInvReal n) u.1) = W.1 ᵥ* kroneckerPow matrixBInvReal n := by
      funext u; dsimp [extendEven]; split_ifs with hu
      · rfl
      · exact (coeff_eq_zero_of_not_even_of_mem_eigenspaceOneKReal W.2 hu).symm
    change extendEven _ ᵥ* kroneckerPow matrixBReal n = W.1
    rw [h1, vecMul_vecMul, kroneckerPow_matrixBInvReal_mul_self, vecMul_one]
  right_inv c := by
    funext u
    change ((extendEven c ᵥ* kroneckerPow matrixBReal n) ᵥ* kroneckerPow matrixBInvReal n) u.1 = c u
    rw [vecMul_vecMul, kroneckerPow_matrixBReal_mul_inv, vecMul_one]; dsimp [extendEven]; simp [u.2]

/-- Over $\mathbb{R}$, the rows of $B^{[n]}$ with even-weight labels form a basis of the $+1$
eigenspace `eigenspaceOneKReal n` of $K^{[n]}$. -/
noncomputable def basisEigenspaceOneKReal (n : ℕ) :
    Module.Basis {u : Fin n → ZMod 2 // Even (hammingNorm u)} ℝ (eigenspaceOneKReal n) :=
  Module.Basis.ofEquivFun (eigenspaceOneKRealEquivFun n)

@[simp]
theorem coe_basisEigenspaceOneKReal_apply (n : ℕ)
    (u : {u : Fin n → ZMod 2 // Even (hammingNorm u)}) :
    ((basisEigenspaceOneKReal n u : eigenspaceOneKReal n) : (Fin n → ZMod 2) → ℝ) =
      (kroneckerPow matrixBReal n).row u.1 := by
  rw [basisEigenspaceOneKReal,
    congrFun (Module.Basis.coe_ofEquivFun (eigenspaceOneKRealEquivFun n)) u]
  change extendEven (Pi.single u (1 : ℝ)) ᵥ* kroneckerPow matrixBReal n =
    (kroneckerPow matrixBReal n).row u.1
  rw [extendEven_single, single_one_vecMul]

/-- Over $\mathbb{R}$, the even-weight rows of $B^{[n]}$ are linearly independent. -/
theorem linearIndependent_even_row_kroneckerPow_matrixBReal (n : ℕ) :
    LinearIndependent ℝ
      (fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦
        (kroneckerPow matrixBReal n).row u.1) := by
  have h := (basisEigenspaceOneKReal n).linearIndependent.map' (eigenspaceOneKReal n).subtype
    (Submodule.ker_subtype (eigenspaceOneKReal n))
  have hfun : (eigenspaceOneKReal n).subtype ∘ basisEigenspaceOneKReal n =
      fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦ (kroneckerPow matrixBReal n).row u.1 :=
    funext fun u ↦ coe_basisEigenspaceOneKReal_apply n u
  rwa [hfun] at h

/-- Over $\mathbb{R}$, the span of the even-weight rows of $B^{[n]}$ equals the $+1$ eigenspace
`eigenspaceOneKReal n` of $K^{[n]}$. -/
theorem span_even_row_kroneckerPow_matrixBReal (n : ℕ) :
    Submodule.span ℝ
      (Set.range fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦
        (kroneckerPow matrixBReal n).row u.1) = eigenspaceOneKReal n := by
  have h :=
    congrArg (Submodule.map (eigenspaceOneKReal n).subtype) (basisEigenspaceOneKReal n).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  have hfun : (eigenspaceOneKReal n).subtype ∘ basisEigenspaceOneKReal n =
      fun u : {u : Fin n → ZMod 2 // Even (hammingNorm u)} ↦ (kroneckerPow matrixBReal n).row u.1 :=
    funext fun u ↦ coe_basisEigenspaceOneKReal_apply n u
  rwa [hfun] at h

/-! ### 4. Complete weight enumerator $W$ and characterization of binary self-dual codes -/

/-- The complete (exact) weight enumerator $W$ of a binary code $C \subseteq F^n$ with coefficients
in a semiring $R$: the indicator row vector $W[v] = 1$ if $v \in C$ and $W[v] = 0$ if
$v \notin C$. -/
noncomputable def completeWeightEnumerator (R : Type*) [Semiring R] {n : ℕ}
    (C : Set (Fin n → ZMod 2)) : (Fin n → ZMod 2) → R :=
  fun v ↦ by classical exact if v ∈ C then 1 else 0

/-- Definitional expansion of `completeWeightEnumerator`. -/
theorem completeWeightEnumerator_def (R : Type*) [Semiring R] {n : ℕ}
    (C : Set (Fin n → ZMod 2)) :
    completeWeightEnumerator R C =
      fun v ↦ by classical exact if v ∈ C then 1 else 0 := rfl

@[simp, grind =]
theorem completeWeightEnumerator_apply (R : Type*) [Semiring R] {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (v : Fin n → ZMod 2) [Decidable (v ∈ C)] :
    completeWeightEnumerator R C v = if v ∈ C then 1 else 0 := by
  dsimp [completeWeightEnumerator]
  congr

theorem completeWeightEnumerator_eq_one_iff (R : Type*) [Semiring R] [Nontrivial R] {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    completeWeightEnumerator R C v = 1 ↔ v ∈ C := by
  classical simp

theorem completeWeightEnumerator_eq_zero_iff (R : Type*) [Semiring R] [Nontrivial R] {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    completeWeightEnumerator R C v = 0 ↔ v ∉ C := by
  classical simp

theorem completeWeightEnumerator_eq_zero_or_one (R : Type*) [Semiring R] {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    completeWeightEnumerator R C v = 0 ∨ completeWeightEnumerator R C v = 1 := by
  classical
  rw [completeWeightEnumerator_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem completeWeightEnumerator_ne_zero (R : Type*) [Semiring R] [Nontrivial R] {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) :
    completeWeightEnumerator R (C : Set (Fin n → ZMod 2)) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  classical
  simp [completeWeightEnumerator_apply, C.zero_mem] at h0

/-- The complete weight enumerator $W$ completely determines the code $C$. -/
theorem completeWeightEnumerator_injective (R : Type*) [Semiring R] [Nontrivial R] {n : ℕ} :
    Function.Injective (completeWeightEnumerator R (n := n)) := by
  intro C₁ C₂ h
  ext v
  rw [← completeWeightEnumerator_eq_one_iff R C₁ v, ← completeWeightEnumerator_eq_one_iff R C₂ v, h]

@[simp]
theorem toReal_comp_completeWeightEnumerator {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    toReal ∘ completeWeightEnumerator QSqrt2 C = completeWeightEnumerator ℝ C := by
  classical
  funext v
  simp [completeWeightEnumerator_apply]

/-- The primitive additive sign character $x \mapsto (-1)^x$ on `ZMod 2`. -/
def signAddChar (R : Type*) [CommRing R] : AddChar (ZMod 2) R where
  toFun x := (-1 : R) ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by exact neg_one_pow_zmod_two_add_val x y

@[simp]
theorem signAddChar_apply (R : Type*) [CommRing R] (x : ZMod 2) :
    signAddChar R x = (-1 : R) ^ x.val := rfl

private lemma isPrimitive_signAddChar (R : Type*) [CommRing R] [CharZero R] :
    (signAddChar R).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro a ha
  rcases zmod_two_cases a with rfl | rfl
  · rfl
  · exfalso
    change (-1 : R) ^ (1 : ZMod 2).val = 1 at ha
    simp only [zmod_two_val_one, pow_one] at ha
    have h2 : (2 : R) = 0 := by
      calc
        (2 : R) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [ha]
        _ = 0 := sub_self 1
    exact two_ne_zero h2

/-- The complete weight enumerator $W$ of a binary self-dual code $C$ of length $n$ is a left
eigenvector of $K^{[n]}$ with eigenvalue $1$ over $\mathbb{Q}(\rho)$: $W K^{[n]} = W$. -/
theorem completeWeightEnumerator_vecMul_kroneckerPow_matrixK {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) :
    completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) ᵥ* kroneckerPow matrixK n =
      completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) := by
  classical
  funext v
  rw [vecMul, dotProduct]
  simp only [completeWeightEnumerator_apply, SetLike.mem_coe, kroneckerPow_matrixK_apply]
  have hsum :
      (∑ u : Fin n → ZMod 2,
          (if u ∈ C then (1 : QSqrt2) else 0) *
            ((sqrtTwo⁻¹) ^ n * (-1 : QSqrt2) ^ (u ⬝ᵥ v).val)) =
        (sqrtTwo⁻¹) ^ n * ∑ c : C, (signAddChar QSqrt2) ((c : Fin n → ZMod 2) ⬝ᵥ v) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_subtype (Finset.univ.filter (· ∈ C))
      (fun u ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u)))
      (fun u ↦ (signAddChar QSqrt2) (u ⬝ᵥ v))
  rw [hsum, Submodule.sum_addChar_dotProduct (isPrimitive_signAddChar QSqrt2) v,
    hC.euclideanDual_eq]
  have hcard_nat : Fintype.card C = 2 ^ finrank (ZMod 2) C := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card, ZMod.card]
  have hcard_q : (Fintype.card C : QSqrt2) = sqrtTwo ^ n := by
    rw [hcard_nat, Nat.cast_pow, Nat.cast_ofNat, ← sqrtTwo_sq, ← pow_mul,
      hC.two_mul_finrank_eq_card, Fintype.card_fin]
  split_ifs with hv
  · rw [hcard_q, ← mul_pow, inv_mul_cancel₀ sqrtTwo_ne_zero, one_pow]
  · rw [mul_zero]

/-- The complete weight enumerator $W$ of a binary self-dual code $C$ belongs to the $+1$
eigenspace `eigenspaceOneK n` of $K^{[n]}$ over $\mathbb{Q}(\rho)$. -/
theorem completeWeightEnumerator_mem_eigenspaceOneK {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) :
    completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) ∈ eigenspaceOneK n :=
  completeWeightEnumerator_vecMul_kroneckerPow_matrixK hC

/-- Over $\mathbb{R}$, the complete weight enumerator $W$ of a binary self-dual code $C$ of
length $n$ satisfies $W K^{[n]} = W$. -/
theorem completeWeightEnumerator_vecMul_kroneckerPow_matrixKReal {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) :
    completeWeightEnumerator ℝ (C : Set (Fin n → ZMod 2)) ᵥ* kroneckerPow matrixKReal n =
      completeWeightEnumerator ℝ (C : Set (Fin n → ZMod 2)) := by
  have h :=
    congrArg (fun w : (Fin n → ZMod 2) → QSqrt2 ↦ toReal ∘ w)
      (completeWeightEnumerator_vecMul_kroneckerPow_matrixK hC)
  rw [toReal_comp_completeWeightEnumerator] at h
  funext v
  have hv := congrFun h v
  rw [← hv]
  simp only [Function.comp_apply, vecMul, dotProduct, map_sum, map_mul,
    ← toReal_comp_completeWeightEnumerator]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hK := congrFun (congrFun (kroneckerPow_map matrixK toReal.toRingHom n) u) v
  rw [Matrix.map_apply] at hK
  exact congrArg (toReal (completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) u) * ·) hK.symm

/-- Over $\mathbb{R}$, the complete weight enumerator $W$ of a binary self-dual code $C$ belongs
to `eigenspaceOneKReal n`. -/
theorem completeWeightEnumerator_mem_eigenspaceOneKReal {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) :
    completeWeightEnumerator ℝ (C : Set (Fin n → ZMod 2)) ∈ eigenspaceOneKReal n :=
  completeWeightEnumerator_vecMul_kroneckerPow_matrixKReal hC

/-- Over $\mathbb{R}$, any nontrivial $(0, 1)$-vector $W$ in the $+1$ eigenspace of $K^{[n]}$
is the complete weight enumerator of a unique binary self-dual linear code $C$. -/
theorem exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixKReal {n : ℕ}
    {W : (Fin n → ZMod 2) → ℝ} (hW01 : ∀ v, W v = 0 ∨ W v = 1) (hWne : W ≠ 0)
    (hWeig : W ᵥ* kroneckerPow matrixKReal n = W) :
    ∃! C : LinearCode (ZMod 2) (Fin n),
      C.IsSelfDual ∧ W = completeWeightEnumerator ℝ (C : Set (Fin n → ZMod 2)) := by
  classical
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun u ↦ W u = 1
  have hW_ite (u : Fin n → ZMod 2) : W u = if u ∈ S then 1 else 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hW01 u with hu0 | hu1
    · simp [hu0]
    · simp [hu1]
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    apply hWne
    funext u
    rw [hW_ite u, hS_empty]
    simp
  have hS_pos : 0 < S.card := Finset.Nonempty.card_pos hS_nonempty
  have hW_sum (v : Fin n → ZMod 2) :
      W v = ((Real.sqrt 2)⁻¹) ^ n * ∑ u ∈ S, (-1 : ℝ) ^ (u ⬝ᵥ v).val := by
    have hv := (congrFun hWeig v).symm
    rw [vecMul, dotProduct] at hv
    conv_lhs => rw [hv]
    simp_rw [hW_ite, kroneckerPow_matrixKReal_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    congr 1
    exact Finset.filter_congr fun u _ ↦ by simp [S]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pow_pos : 0 < ((Real.sqrt 2)⁻¹) ^ n := pow_pos (inv_pos.mpr hsqrt_pos) n
  have hW0_pos : 0 < W 0 := by
    rw [hW_sum 0]
    simp only [dotProduct_zero, ZMod.val_zero, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact mul_pos hinv_pow_pos (Nat.cast_pos.mpr hS_pos)
  have hW0_eq_one : W 0 = 1 := (hW01 0).resolve_left (ne_of_gt hW0_pos)
  have hScard_real : (S.card : ℝ) = (Real.sqrt 2) ^ n := by
    have h0 := hW_sum 0
    simp only [hW0_eq_one, dotProduct_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h0
    calc
      (S.card : ℝ) = (Real.sqrt 2) ^ n * (((Real.sqrt 2)⁻¹) ^ n * (S.card : ℝ)) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hsqrt_pos), one_pow, one_mul]
      _ = (Real.sqrt 2) ^ n := by rw [← h0, mul_one]
  have hScard_sq : S.card ^ 2 = 2 ^ n := by
    have hsq : ((S.card ^ 2 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      rw [hScard_real, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]
    exact Nat.cast_inj.mp hsq
  have horth_S : ∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ v = 0 := by
    intro u hu v hv
    have hWv : W v = 1 := (Finset.mem_filter.mp hv).2
    have hsum_v : ∑ w ∈ S, (-1 : ℝ) ^ (w ⬝ᵥ v).val = (S.card : ℝ) := by
      have hv_eq := hW_sum v
      rw [hWv] at hv_eq
      calc
        ∑ w ∈ S, (-1 : ℝ) ^ (w ⬝ᵥ v).val =
            (Real.sqrt 2) ^ n * (((Real.sqrt 2)⁻¹) ^ n * ∑ w ∈ S, (-1 : ℝ) ^ (w ⬝ᵥ v).val) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hsqrt_pos), one_pow, one_mul]
        _ = (Real.sqrt 2) ^ n := by rw [← hv_eq, mul_one]
        _ = (S.card : ℝ) := hScard_real.symm
    have hdiff_zero : ∑ w ∈ S, ((1 : ℝ) - (-1 : ℝ) ^ (w ⬝ᵥ v).val) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_v, sub_self]
    have hterm_nonneg : ∀ w ∈ S, 0 ≤ (1 : ℝ) - (-1 : ℝ) ^ (w ⬝ᵥ v).val := by
      intro w _
      rcases zmod_two_cases (w ⬝ᵥ v) with h | h <;> rw [h] <;> simp
    have hu_term := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero u hu
    rcases zmod_two_cases (u ⬝ᵥ v) with h | h
    · exact h
    · exfalso
      rw [h] at hu_term
      simp at hu_term
  let C : LinearCode (ZMod 2) (Fin n) := Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2))
  have hC_orth : C.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
    intro v hv
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    intro u hu
    exact horth_S u hu v hv
  have hdim_le : 2 * finrank (ZMod 2) C ≤ n := by
    simpa using hC_orth.two_mul_finrank_le_card
  let SC : Finset (Fin n → ZMod 2) := Finset.univ.filter fun u ↦ u ∈ C
  have hS_sub_SC : S ⊆ SC := by
    intro u hu
    simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Submodule.subset_span hu
  have hSC_card : SC.card = 2 ^ finrank (ZMod 2) C := by
    have hcard_coe : Fintype.card SC = Fintype.card C :=
      Fintype.card_congr
        { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, hcard_coe, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hScard_le : S.card ≤ 2 ^ finrank (ZMod 2) C :=
    hSC_card ▸ Finset.card_le_card hS_sub_SC
  have hpow_le : 2 ^ n ≤ 2 ^ (2 * finrank (ZMod 2) C) := by
    calc
      2 ^ n = S.card ^ 2 := hScard_sq.symm
      _ ≤ (2 ^ finrank (ZMod 2) C) ^ 2 := Nat.pow_le_pow_left hScard_le 2
      _ = 2 ^ (2 * finrank (ZMod 2) C) := by rw [← pow_mul, mul_comm]
  have hn_le_dim : n ≤ 2 * finrank (ZMod 2) C :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hdim_eq : 2 * finrank (ZMod 2) C = n := le_antisymm hdim_le hn_le_dim
  have hC_selfDual : C.IsSelfDual :=
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
      ⟨hC_orth, by simpa using hdim_eq⟩
  have hS_eq_SC : S = SC := by
    apply Finset.eq_of_subset_of_card_le hS_sub_SC
    have hsq_eq : S.card ^ 2 = SC.card ^ 2 := by
      rw [hScard_sq, hSC_card, ← pow_mul, mul_comm (finrank (ZMod 2) C) 2, hdim_eq]
    nlinarith
  have hW_eq_C : W = completeWeightEnumerator ℝ (C : Set (Fin n → ZMod 2)) := by
    funext u
    rw [hW_ite u, hS_eq_SC, completeWeightEnumerator_apply]
    simp [SC]
  refine ⟨C, ⟨hC_selfDual, hW_eq_C⟩, ?_⟩
  rintro C' ⟨_, hW_eq_C'⟩
  have hset : (C' : Set (Fin n → ZMod 2)) = (C : Set (Fin n → ZMod 2)) :=
    completeWeightEnumerator_injective ℝ (hW_eq_C'.symm.trans hW_eq_C)
  exact SetLike.ext' hset

/-- Over $\mathbb{Q}(\rho)$, any nontrivial $(0, 1)$-vector $W$ in the $+1$ eigenspace of
$K^{[n]}$ is the complete weight enumerator of a unique binary self-dual linear code $C$. -/
theorem exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixK {n : ℕ}
    {W : (Fin n → ZMod 2) → QSqrt2} (hW01 : ∀ v, W v = 0 ∨ W v = 1) (hWne : W ≠ 0)
    (hWeig : W ᵥ* kroneckerPow matrixK n = W) :
    ∃! C : LinearCode (ZMod 2) (Fin n),
      C.IsSelfDual ∧ W = completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) := by
  let WReal : (Fin n → ZMod 2) → ℝ := toReal ∘ W
  have hWReal01 : ∀ v, WReal v = 0 ∨ WReal v = 1 := by
    intro v
    rcases hW01 v with hv | hv <;> simp [WReal, hv]
  have hWReal_ne : WReal ≠ 0 := by
    intro h0
    apply hWne
    funext v
    apply toReal_injective
    simpa [WReal] using congrFun h0 v
  have hWReal_eig : WReal ᵥ* kroneckerPow matrixKReal n = WReal := by
    funext v
    have hmap := congrArg toReal (congrFun hWeig v)
    change (WReal ᵥ* kroneckerPow matrixKReal n) v = toReal (W v)
    rw [← hmap]
    simp only [WReal, Function.comp_apply, vecMul, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hK := congrFun (congrFun (kroneckerPow_map matrixK toReal.toRingHom n) u) v
    rw [Matrix.map_apply] at hK
    exact congrArg (toReal (W u) * ·) hK.symm
  obtain ⟨C, ⟨hC_sd, hCWReal⟩, hC_uniq⟩ :=
    exists_isSelfDual_of_isZeroOne_of_vecMul_kroneckerPow_matrixKReal
      hWReal01 hWReal_ne hWReal_eig
  have hWC : W = completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) := by
    funext v
    apply toReal_injective
    have hv := congrFun hCWReal v
    simpa [WReal, ← toReal_comp_completeWeightEnumerator] using hv
  refine ⟨C, ⟨hC_sd, hWC⟩, ?_⟩
  rintro C' ⟨hC'_sd, hWC'⟩
  apply hC_uniq C'
  refine ⟨hC'_sd, ?_⟩
  dsimp [WReal]
  rw [hWC', toReal_comp_completeWeightEnumerator]

end Papers.arxiv_2207_00886
