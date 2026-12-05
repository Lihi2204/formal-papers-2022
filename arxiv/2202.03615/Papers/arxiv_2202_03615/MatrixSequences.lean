module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Third-order
   $k$-Jacobsthal matrix sequence: Another way of demonstrating their properties",
   arXiv:2202.03615 (v1), https://arxiv.org/abs/2202.03615. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Third-Order $k$-Jacobsthal and $k$-Jacobsthal--Lucas Matrix Sequences

This module formalizes Section 1 of Gamaliel Cerda-Morales, *"Third-order $k$-Jacobsthal matrix
sequence: Another way of demonstrating their properties"* (`arXiv:2202.03615v1`), together with the
two-sided scalar extensions and integer-indexed matrix families used in Sections 2 and 3, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_03615.jacobsthal3`, `modJacobsthal3`, `jacobsthalLucas3`: classical
  third-order Jacobsthal ($J_n^{(3)}$), modified third-order Jacobsthal ($K_n^{(3)}$), and
  third-order Jacobsthal--Lucas ($j_n^{(3)}$) integer sequences.
* `Papers.arxiv_2202_03615.zSeq`, `ySeq`, `cubeRootOmega1`, `cubeRootOmega2`: periodic residue
  sequences and primitive complex cube roots of unity appearing in the Binet and decimation
  identities `jacobsthal3_eq_sub_zSeq`, `jacobsthal3_complex_binet`, `modJacobsthal3_eq_add_ySeq`,
  `modJacobsthal3_complex_binet`, `jacobsthal3_mul_add_three`, `jacobsthal3_mul_eq`, and
  `modJacobsthal3_mul_eq`.
* `Papers.arxiv_2202_03615.kJacobsthal`, `kJacobsthalLucas`, `kJacobsthalAux`,
  `kJacobsthalLucasAux`: two-sided real third-order $k$-Jacobsthal ($J_m^{(3)}(k)$) and
  $k$-Jacobsthal--Lucas ($j_m^{(3)}(k)$) sequences on $\mathbb{Z}$ and their auxiliary combinations
  $T_m^{(3)}(k)$ and $t_m^{(3)}(k)$.
* `Papers.arxiv_2202_03615.kJacobsthalMatrixSeq`, `kJacobsthalLucasMatrixSeq`: the $3 \times 3$
  matrix sequences $\mathrm{M}_{k,n}^{(3)}$ and $\mathrm{N}_{k,n}^{(3)}$ and their power/product
  factorizations `kJacobsthalMatrixSeq_eq_one_pow` and `kJacobsthalLucasMatrixSeq_eq_zero_mul_pow`.
* `Papers.arxiv_2202_03615.kJacobsthalEntryMatrix`, `kJacobsthalLucasEntryMatrix`: explicit
  entrywise $3 \times 3$ matrices, with `kJacobsthalMatrixSeq_one_pow_eq_entryMatrix`,
  `kJacobsthalLucasMatrixSeq_zero_mul_pow_eq_entryMatrix`, and determinant identities
  `det_kJacobsthalMatrixSeq_one_pow` and `det_kJacobsthalLucasMatrixSeq_zero_mul_pow`.
* `Papers.arxiv_2202_03615.kJacobsthalMatrix`, `kJacobsthalLucasMatrix`: integer-indexed matrix
  families $\mathrm{J}_m(k)$ and $\mathrm{j}_m(k)$, together with the explicit inverse of
  $\mathrm{M}_{k,1}^{(3)}$ and polynomial combinations for $\mathrm{N}_{k,0}^{(3)}$.

## Source correspondence

* Section 1, Equations (1)–(4): `jacobsthal3_eq_sub_zSeq`, `jacobsthal3_complex_binet`,
  `modJacobsthal3_eq_add_ySeq`, `modJacobsthal3_complex_binet`, `jacobsthal3_mul_add_three`,
  `jacobsthal3_mul_eq`, `modJacobsthal3_mul_eq`.
* Definitions 1.1–1.2 and backward recurrence (Section 3): `kJacobsthal`, `kJacobsthalLucas`,
  `kJacobsthal_add_three`, `kJacobsthal_backward`, `kJacobsthalLucas_add_three`,
  `kJacobsthalLucas_backward`, `kJacobsthal_two_natCast`, `kJacobsthalLucas_two_natCast`.
* Definitions 1.3–1.4: `kJacobsthalMatrixSeq`, `kJacobsthalLucasMatrixSeq`.
* Propositions 1.5–1.6 and Corollary 1.7 (Equations (5)–(6)):
  `kJacobsthalMatrixSeq_one_pow_eq_entryMatrix`,
  `kJacobsthalLucasMatrixSeq_zero_mul_pow_eq_entryMatrix`,
  `det_kJacobsthalMatrixSeq_one_pow`, `det_kJacobsthalLucasMatrixSeq_zero_mul_pow`.
* Sections 2–3 shared matrix definitions and inverse formulas: `kJacobsthalMatrix`,
  `kJacobsthalLucasMatrix`, `kJacobsthalMatrixSeq_one_inv`, `kJacobsthalMatrixSeq_one_inv_sq`,
  `kJacobsthalLucasMatrixSeq_zero_eq_inv_comb`, `kJacobsthalLucasMatrixSeq_zero_eq_laurent_comb`.

## Formalization Notes

* None in Section 1.
-/

public section

namespace Papers.arxiv_2202_03615

/-! ### Private induction and $3 \times 3$ matrix helpers -/

private lemma nat_ind3 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2) → P (n + 3)) : ∀ n, P n
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | n + 3 =>
    hstep n (nat_ind3 h0 h1 h2 hstep n) (nat_ind3 h0 h1 h2 hstep (n + 1))
      (nat_ind3 h0 h1 h2 hstep (n + 2))

private lemma matrix_fin3_eq_iff (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    A = B ↔
      A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧
      A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
      A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2 := by
  refine ⟨fun h => ?_, fun ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ => ?_⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mul_apply_fin3 (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  ring

/-! ### Classical third-order Jacobsthal sequences and Binet formulas -/

/-- The classical third-order Jacobsthal sequence $J_n^{(3)}$, initialized by $0, 1, 1$ with
recurrence $J_{n+3}^{(3)} = J_{n+2}^{(3)} + J_{n+1}^{(3)} + 2 J_n^{(3)}$. -/
def jacobsthal3 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => jacobsthal3 (n + 2) + jacobsthal3 (n + 1) + 2 * jacobsthal3 n

@[simp] theorem jacobsthal3_zero : jacobsthal3 0 = 0 := by rfl
@[simp] theorem jacobsthal3_one : jacobsthal3 1 = 1 := by rfl
@[simp] theorem jacobsthal3_two : jacobsthal3 2 = 1 := by rfl
@[simp] theorem jacobsthal3_add_three (n : ℕ) :
    jacobsthal3 (n + 3) = jacobsthal3 (n + 2) + jacobsthal3 (n + 1) + 2 * jacobsthal3 n := by rfl

/-- The modified third-order Jacobsthal sequence $K_n^{(3)}$, initialized by $3, 1, 3$ with
recurrence $K_{n+3}^{(3)} = K_{n+2}^{(3)} + K_{n+1}^{(3)} + 2 K_n^{(3)}$. -/
def modJacobsthal3 : ℕ → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | n + 3 => modJacobsthal3 (n + 2) + modJacobsthal3 (n + 1) + 2 * modJacobsthal3 n

@[simp] theorem modJacobsthal3_zero : modJacobsthal3 0 = 3 := by rfl
@[simp] theorem modJacobsthal3_one : modJacobsthal3 1 = 1 := by rfl
@[simp] theorem modJacobsthal3_two : modJacobsthal3 2 = 3 := by rfl
@[simp] theorem modJacobsthal3_add_three (n : ℕ) :
    modJacobsthal3 (n + 3) =
      modJacobsthal3 (n + 2) + modJacobsthal3 (n + 1) + 2 * modJacobsthal3 n := by rfl

/-- The third-order Jacobsthal--Lucas sequence $j_n^{(3)}$, initialized by $2, 1, 5$ with
recurrence $j_{n+3}^{(3)} = j_{n+2}^{(3)} + j_{n+1}^{(3)} + 2 j_n^{(3)}$. -/
def jacobsthalLucas3 : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 5
  | n + 3 => jacobsthalLucas3 (n + 2) + jacobsthalLucas3 (n + 1) + 2 * jacobsthalLucas3 n

@[simp] theorem jacobsthalLucas3_zero : jacobsthalLucas3 0 = 2 := by rfl
@[simp] theorem jacobsthalLucas3_one : jacobsthalLucas3 1 = 1 := by rfl
@[simp] theorem jacobsthalLucas3_two : jacobsthalLucas3 2 = 5 := by rfl
@[simp] theorem jacobsthalLucas3_add_three (n : ℕ) :
    jacobsthalLucas3 (n + 3) =
      jacobsthalLucas3 (n + 2) + jacobsthalLucas3 (n + 1) + 2 * jacobsthalLucas3 n := by rfl

/-- The $3$-periodic integer sequence $Z_n$ taking values $2, -3, 1$ according to $n \bmod 3$. -/
def zSeq (n : ℕ) : ℤ := if n % 3 = 0 then 2 else if n % 3 = 1 then -3 else 1

theorem zSeq_def (n : ℕ) :
    zSeq n = if n % 3 = 0 then 2 else if n % 3 = 1 then -3 else 1 := by rfl
@[simp] theorem zSeq_zero : zSeq 0 = 2 := by rfl
@[simp] theorem zSeq_one : zSeq 1 = -3 := by rfl
@[simp] theorem zSeq_two : zSeq 2 = 1 := by rfl
@[simp] theorem zSeq_add_three (n : ℕ) : zSeq (n + 3) = zSeq n := by simp [zSeq]

/-- The $3$-periodic integer sequence $Y_n$ equal to $2$ when $3 \mid n$ and $-1$ otherwise. -/
def ySeq (n : ℕ) : ℤ := if n % 3 = 0 then 2 else -1

theorem ySeq_def (n : ℕ) : ySeq n = if n % 3 = 0 then 2 else -1 := by rfl
@[simp] theorem ySeq_zero : ySeq 0 = 2 := by rfl
@[simp] theorem ySeq_one : ySeq 1 = -1 := by rfl
@[simp] theorem ySeq_two : ySeq 2 = -1 := by rfl
@[simp] theorem ySeq_add_three (n : ℕ) : ySeq (n + 3) = ySeq n := by simp [ySeq]

/-- The primitive complex cube root of unity $\omega_1 = \frac{-1 + i\sqrt{3}}{2}$. -/
noncomputable def cubeRootOmega1 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

/-- The conjugate primitive complex cube root of unity $\omega_2 = \frac{-1 - i\sqrt{3}}{2}$. -/
noncomputable def cubeRootOmega2 : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2

theorem cubeRootOmega1_def : cubeRootOmega1 = (-1 + Complex.I * Real.sqrt 3) / 2 := by rfl
theorem cubeRootOmega2_def : cubeRootOmega2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by rfl

private lemma complex_I_mul_sqrt_three_sq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
  rw [mul_pow, Complex.I_sq]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [h3]; ring

/-- The cube root $\omega_1$ satisfies $\omega_1^2 + \omega_1 + 1 = 0$. -/
theorem cubeRootOmega1_sq_add_self_add_one : cubeRootOmega1 ^ 2 + cubeRootOmega1 + 1 = 0 := by
  rw [cubeRootOmega1_def]; linear_combination (1 / 4 : ℂ) * complex_I_mul_sqrt_three_sq

/-- The cube root $\omega_2$ satisfies $\omega_2^2 + \omega_2 + 1 = 0$. -/
theorem cubeRootOmega2_sq_add_self_add_one : cubeRootOmega2 ^ 2 + cubeRootOmega2 + 1 = 0 := by
  rw [cubeRootOmega2_def]; linear_combination (1 / 4 : ℂ) * complex_I_mul_sqrt_three_sq

/-- The primitive cube roots $\omega_1$ and $\omega_2$ are distinct. -/
theorem cubeRootOmega1_ne_cubeRootOmega2 : cubeRootOmega1 ≠ cubeRootOmega2 := by
  intro h
  rw [cubeRootOmega1_def, cubeRootOmega2_def] at h
  have hs : Complex.I * (Real.sqrt 3 : ℂ) = 0 := by linear_combination h
  have hsq := complex_I_mul_sqrt_three_sq
  rw [hs] at hsq; norm_num at hsq

/-- Any two distinct roots of $x^2 + x + 1 = 0$ in $\mathbb{C}$ sum to $-1$. -/
theorem cubeRoot_add_eq_neg_one {ω₁ ω₂ : ℂ} (h₁ : ω₁ ^ 2 + ω₁ + 1 = 0)
    (h₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) : ω₁ + ω₂ = -1 := by
  have hmul : (ω₁ - ω₂) * (ω₁ + ω₂ + 1) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hmul with hsub | hsum
  · exact False.elim (hne (sub_eq_zero.mp hsub))
  · linear_combination hsum

/-- Any two distinct roots of $x^2 + x + 1 = 0$ in $\mathbb{C}$ have product $1$. -/
theorem cubeRoot_mul_eq_one {ω₁ ω₂ : ℂ} (h₁ : ω₁ ^ 2 + ω₁ + 1 = 0)
    (h₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) : ω₁ * ω₂ = 1 := by
  have hsum := cubeRoot_add_eq_neg_one h₁ h₂ hne
  linear_combination ω₁ * hsum - h₁

/-- Any root of $x^2 + x + 1 = 0$ in $\mathbb{C}$ satisfies $\omega^3 = 1$. -/
theorem cubeRoot_pow_three {ω : ℂ} (h : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * h

/-- Any root of $x^2 + x + 1 = 0$ in $\mathbb{C}$ is nonzero. -/
theorem cubeRoot_ne_zero {ω : ℂ} (h : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h0; rw [h0] at h; norm_num at h

private lemma cubeRoot_pow_add_three {ω : ℂ} (h : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ω ^ (n + 3) = ω ^ (n + 2) + ω ^ (n + 1) + 2 * ω ^ n := by
  linear_combination ω ^ n * (ω - 2) * h

/-- The product of $\omega_1$ and $\omega_2$ equals $1$. -/
theorem cubeRootOmega1_mul_cubeRootOmega2 : cubeRootOmega1 * cubeRootOmega2 = 1 :=
  cubeRoot_mul_eq_one cubeRootOmega1_sq_add_self_add_one cubeRootOmega2_sq_add_self_add_one
    cubeRootOmega1_ne_cubeRootOmega2

/-- The sum of $\omega_1$ and $\omega_2$ equals $-1$. -/
theorem cubeRootOmega1_add_cubeRootOmega2 : cubeRootOmega1 + cubeRootOmega2 = -1 :=
  cubeRoot_add_eq_neg_one cubeRootOmega1_sq_add_self_add_one cubeRootOmega2_sq_add_self_add_one
    cubeRootOmega1_ne_cubeRootOmega2

private lemma seven_mul_jacobsthal3 (n : ℕ) : 7 * jacobsthal3 n = 2 ^ (n + 1) - zSeq n := by
  induction n using nat_ind3 with
  | h0 | h1 | h2 => rfl
  | hstep n ih0 ih1 ih2 =>
    have hz : zSeq (n + 2) + zSeq (n + 1) + 2 * zSeq n = zSeq n := by
      unfold zSeq; have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [Nat.add_mod, h]
    rw [jacobsthal3_add_three, zSeq_add_three]
    have hpow : (2 : ℤ) ^ (n + 3 + 1) = 2 ^ (n + 2 + 1) + 2 ^ (n + 1 + 1) + 2 * 2 ^ (n + 1) := by
      ring
    linarith

/-- Real closed-form representation $J_n^{(3)} = \frac{1}{7}(2^{n+1} - Z_n)$. -/
theorem jacobsthal3_eq_sub_zSeq (n : ℕ) :
    (jacobsthal3 n : ℝ) = ((2 : ℝ) ^ (n + 1) - zSeq n) / 7 := by
  have h : (7 : ℝ) * (jacobsthal3 n : ℝ) = (2 : ℝ) ^ (n + 1) - zSeq n := by
    exact_mod_cast seven_mul_jacobsthal3 n
  linarith

/-- Complex Binet formula for the classical third-order Jacobsthal sequence $J_n^{(3)}$. -/
theorem jacobsthal3_complex_binet (n : ℕ) :
    (jacobsthal3 n : ℂ) = (1 / 7 : ℂ) * (2 : ℂ) ^ (n + 1) -
      ((3 + 2 * Complex.I * Real.sqrt 3) / 21) * cubeRootOmega1 ^ n -
      ((3 - 2 * Complex.I * Real.sqrt 3) / 21) * cubeRootOmega2 ^ n := by
  induction n using nat_ind3 with
  | h0 => simp only [jacobsthal3_zero, Int.cast_zero, zero_add, pow_one, pow_zero]; ring
  | h1 =>
    simp only [jacobsthal3_one, Int.cast_one, pow_one, cubeRootOmega1_def, cubeRootOmega2_def]
    linear_combination (2 / 21 : ℂ) * complex_I_mul_sqrt_three_sq
  | h2 =>
    simp only [jacobsthal3_two, Int.cast_one, cubeRootOmega1_def, cubeRootOmega2_def]
    linear_combination (-1 / 42 : ℂ) * complex_I_mul_sqrt_three_sq
  | hstep n ih0 ih1 ih2 =>
    push_cast [jacobsthal3_add_three]
    rw [ih0, ih1, ih2, cubeRoot_pow_add_three cubeRootOmega1_sq_add_self_add_one,
      cubeRoot_pow_add_three cubeRootOmega2_sq_add_self_add_one]; ring

/-- Closed-form representation $K_n^{(3)} = 2^n + Y_n$ for the modified third-order Jacobsthal
sequence. -/
theorem modJacobsthal3_eq_add_ySeq (n : ℕ) : modJacobsthal3 n = 2 ^ n + ySeq n := by
  induction n using nat_ind3 with
  | h0 | h1 | h2 => rfl
  | hstep n ih0 ih1 ih2 =>
    have hy : ySeq (n + 2) + ySeq (n + 1) + 2 * ySeq n = ySeq n := by
      unfold ySeq; have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [Nat.add_mod, h]
    rw [modJacobsthal3_add_three, ySeq_add_three, ih0, ih1, ih2]
    have hpow : (2 : ℤ) ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 1) + 2 * 2 ^ n := by ring
    linarith

/-- Complex Binet formula $K_n^{(3)} = 2^n + \omega_1^n + \omega_2^n$ for any pair of distinct
roots $\omega_1, \omega_2 \in \mathbb{C}$ of $x^2 + x + 1 = 0$. -/
theorem modJacobsthal3_complex_binet {ω₁ ω₂ : ℂ} (h₁ : ω₁ ^ 2 + ω₁ + 1 = 0)
    (h₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) (n : ℕ) :
    (modJacobsthal3 n : ℂ) = (2 : ℂ) ^ n + ω₁ ^ n + ω₂ ^ n := by
  have hsum := cubeRoot_add_eq_neg_one h₁ h₂ hne
  induction n using nat_ind3 with
  | h0 => simp only [modJacobsthal3_zero, Int.cast_ofNat, pow_zero]; norm_num
  | h1 => simp only [modJacobsthal3_one, Int.cast_one, pow_one]; linear_combination -hsum
  | h2 => simp only [modJacobsthal3_two, Int.cast_ofNat]; linear_combination -h₁ - h₂ + hsum
  | hstep n ih0 ih1 ih2 =>
    push_cast [modJacobsthal3_add_three]
    rw [ih0, ih1, ih2, cubeRoot_pow_add_three h₁, cubeRoot_pow_add_three h₂]; ring

/-- Specialization of the complex Binet formula for $K_n^{(3)}$ to $\omega_1, \omega_2$. -/
theorem modJacobsthal3_cubeRootOmega_binet (n : ℕ) :
    (modJacobsthal3 n : ℂ) = (2 : ℂ) ^ n + cubeRootOmega1 ^ n + cubeRootOmega2 ^ n :=
  modJacobsthal3_complex_binet cubeRootOmega1_sq_add_self_add_one
    cubeRootOmega2_sq_add_self_add_one cubeRootOmega1_ne_cubeRootOmega2 n

/-- Third-order decimation recurrence for $J_{rn}^{(3)}$ with step $r \ge 0$. -/
theorem jacobsthal3_mul_add_three (r n : ℕ) :
    jacobsthal3 (r * (n + 3)) = modJacobsthal3 r * jacobsthal3 (r * (n + 2)) -
      (2 ^ r * ySeq r + 1) * jacobsthal3 (r * (n + 1)) + 2 ^ r * jacobsthal3 (r * n) := by
  suffices h7 : 7 * jacobsthal3 (r * (n + 3)) =
      modJacobsthal3 r * (7 * jacobsthal3 (r * (n + 2))) -
        (2 ^ r * ySeq r + 1) * (7 * jacobsthal3 (r * (n + 1))) +
        2 ^ r * (7 * jacobsthal3 (r * n)) by linarith
  rw [seven_mul_jacobsthal3, seven_mul_jacobsthal3, seven_mul_jacobsthal3, seven_mul_jacobsthal3,
    modJacobsthal3_eq_add_ySeq]
  have hpow : (2 : ℤ) ^ (r * (n + 3) + 1) = (2 ^ r + ySeq r) * 2 ^ (r * (n + 2) + 1) -
      (2 ^ r * ySeq r + 1) * 2 ^ (r * (n + 1) + 1) + 2 ^ r * 2 ^ (r * n + 1) := by
    rw [show r * (n + 3) + 1 = (r * n + 1) + r + r + r by ring,
      show r * (n + 2) + 1 = (r * n + 1) + r + r by ring,
      show r * (n + 1) + 1 = (r * n + 1) + r by ring]; simp only [pow_add]; ring
  have hz3 : zSeq (r * (n + 3)) = zSeq (r * n) := by
    unfold zSeq; rw [show r * (n + 3) = r * n + 3 * r by ring, Nat.add_mul_mod_self_left]
  have hzcomb : zSeq (r * n) = (2 ^ r + ySeq r) * zSeq (r * (n + 2)) -
      (2 ^ r * ySeq r + 1) * zSeq (r * (n + 1)) + 2 ^ r * zSeq (r * n) := by
    unfold ySeq zSeq
    have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    have hn : (r * n) % 3 = 0 ∨ (r * n) % 3 = 1 ∨ (r * n) % 3 = 2 := by omega
    have hm1 : (r * (n + 1)) % 3 = ((r * n) % 3 + r % 3) % 3 := by
      rw [Nat.mul_add, mul_one, Nat.add_mod]
    have hm2 : (r * (n + 2)) % 3 = ((r * n) % 3 + 2 * (r % 3)) % 3 := by
      rw [show r * (n + 2) = r * n + 2 * r by ring, Nat.add_mod, Nat.mul_mod]; omega
    rw [hm1, hm2]
    rcases hr with hr0 | hr1 | hr2 <;> rcases hn with hn0 | hn1 | hn2 <;> simp [*] <;> ring
  rw [hz3]; linarith

/-- Closed-form decimation formula $J_{rn}^{(3)} = \frac{1}{7}(2^{rn+1} - Z_{rn})$. -/
theorem jacobsthal3_mul_eq (r n : ℕ) :
    (jacobsthal3 (r * n) : ℝ) = ((2 : ℝ) ^ (r * n + 1) - zSeq (r * n)) / 7 :=
  jacobsthal3_eq_sub_zSeq (r * n)

/-- Closed-form decimation formula $K_{rn}^{(3)} = 2^{rn} + Y_{rn}$. -/
theorem modJacobsthal3_mul_eq (r n : ℕ) :
    modJacobsthal3 (r * n) = 2 ^ (r * n) + ySeq (r * n) :=
  modJacobsthal3_eq_add_ySeq (r * n)

/-! ### Two-sided $k$-Jacobsthal and $k$-Jacobsthal--Lucas scalar sequences -/

private noncomputable def kJacobsthalNat (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => k - 1
  | n + 3 =>
    (k - 1) * kJacobsthalNat k (n + 2) + (k - 1) * kJacobsthalNat k (n + 1) +
      k * kJacobsthalNat k n

private noncomputable def kJacobsthalNeg (k : ℝ) : ℕ → ℝ
  | 0 => ((1 - k) / k) * kJacobsthalNat k 0 + ((1 - k) / k) * kJacobsthalNat k 1 +
      (1 / k) * kJacobsthalNat k 2
  | 1 => ((1 - k) / k) * kJacobsthalNeg k 0 + ((1 - k) / k) * kJacobsthalNat k 0 +
      (1 / k) * kJacobsthalNat k 1
  | 2 => ((1 - k) / k) * kJacobsthalNeg k 1 + ((1 - k) / k) * kJacobsthalNeg k 0 +
      (1 / k) * kJacobsthalNat k 0
  | n + 3 => ((1 - k) / k) * kJacobsthalNeg k (n + 2) +
      ((1 - k) / k) * kJacobsthalNeg k (n + 1) + (1 / k) * kJacobsthalNeg k n

/-- The two-sided third-order $k$-Jacobsthal sequence $J_m^{(3)}(k)$ for $m \in \mathbb{Z}$. -/
noncomputable def kJacobsthal (k : ℝ) : ℤ → ℝ
  | (n : ℕ) => kJacobsthalNat k n
  | Int.negSucc n => kJacobsthalNeg k n

@[simp] theorem kJacobsthal_zero (k : ℝ) : kJacobsthal k 0 = 0 := by rfl
@[simp] theorem kJacobsthal_one (k : ℝ) : kJacobsthal k 1 = 1 := by rfl
@[simp] theorem kJacobsthal_two (k : ℝ) : kJacobsthal k 2 = k - 1 := by rfl

@[simp] theorem kJacobsthal_natCast_add_three (k : ℝ) (n : ℕ) :
    kJacobsthal k ((n : ℤ) + 3) = (k - 1) * kJacobsthal k ((n : ℤ) + 2) +
      (k - 1) * kJacobsthal k ((n : ℤ) + 1) + k * kJacobsthal k (n : ℤ) := by
  change kJacobsthal k ((n + 3 : ℕ) : ℤ) = (k - 1) * kJacobsthal k ((n + 2 : ℕ) : ℤ) +
    (k - 1) * kJacobsthal k ((n + 1 : ℕ) : ℤ) + k * kJacobsthal k (n : ℤ); rfl

private lemma kJacobsthal_negSucc_backward (k : ℝ) :
    ∀ n : ℕ, kJacobsthal k (Int.negSucc n) =
      ((1 - k) / k) * kJacobsthal k (Int.negSucc n + 1) +
        ((1 - k) / k) * kJacobsthal k (Int.negSucc n + 2) +
        (1 / k) * kJacobsthal k (Int.negSucc n + 3)
  | 0 | 1 | 2 | _ + 3 => rfl

/-- Two-sided forward recurrence for $J_m^{(3)}(k)$ for all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthal_add_three {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthal k (m + 3) = (k - 1) * kJacobsthal k (m + 2) +
      (k - 1) * kJacobsthal k (m + 1) + k * kJacobsthal k m := by
  rcases m with n | n
  · exact kJacobsthal_natCast_add_three k n
  · have hb := kJacobsthal_negSucc_backward k n; have hk0 : k ≠ 0 := hk.ne'
    have hmul : k * kJacobsthal k (Int.negSucc n) =
        (1 - k) * kJacobsthal k (Int.negSucc n + 1) +
          (1 - k) * kJacobsthal k (Int.negSucc n + 2) +
          kJacobsthal k (Int.negSucc n + 3) := by rw [hb]; field_simp [hk0]
    linarith

/-- Two-sided backward recurrence for $J_m^{(3)}(k)$ for all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthal_backward {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthal k m = ((1 - k) / k) * kJacobsthal k (m + 1) +
      ((1 - k) / k) * kJacobsthal k (m + 2) + (1 / k) * kJacobsthal k (m + 3) := by
  rw [kJacobsthal_add_three hk m]; field_simp [hk.ne']; ring

@[simp] theorem kJacobsthal_neg_one (k : ℝ) : kJacobsthal k (-1) = 0 := by
  change kJacobsthalNeg k 0 = 0; unfold kJacobsthalNeg kJacobsthalNat; ring

@[simp] theorem kJacobsthal_neg_two (k : ℝ) : kJacobsthal k (-2) = 1 / k := by
  rw [show (-2 : ℤ) = Int.negSucc 1 by rfl, kJacobsthal_negSucc_backward]
  change ((1 - k) / k) * kJacobsthal k (-1) + ((1 - k) / k) * kJacobsthal k 0 +
    (1 / k) * kJacobsthal k 1 = 1 / k
  rw [kJacobsthal_neg_one, kJacobsthal_zero, kJacobsthal_one]; ring

@[simp] theorem kJacobsthal_neg_three (k : ℝ) : kJacobsthal k (-3) = (1 - k) / k ^ 2 := by
  rw [show (-3 : ℤ) = Int.negSucc 2 by rfl, kJacobsthal_negSucc_backward]
  change ((1 - k) / k) * kJacobsthal k (-2) + ((1 - k) / k) * kJacobsthal k (-1) +
    (1 / k) * kJacobsthal k 0 = (1 - k) / k ^ 2
  rw [kJacobsthal_neg_two, kJacobsthal_neg_one, kJacobsthal_zero]; ring

private noncomputable def kJacobsthalLucasNat (k : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => k - 1
  | 2 => k ^ 2 + 1
  | n + 3 => (k - 1) * kJacobsthalLucasNat k (n + 2) + (k - 1) * kJacobsthalLucasNat k (n + 1) +
      k * kJacobsthalLucasNat k n

private noncomputable def kJacobsthalLucasNeg (k : ℝ) : ℕ → ℝ
  | 0 => ((1 - k) / k) * kJacobsthalLucasNat k 0 + ((1 - k) / k) * kJacobsthalLucasNat k 1 +
      (1 / k) * kJacobsthalLucasNat k 2
  | 1 => ((1 - k) / k) * kJacobsthalLucasNeg k 0 + ((1 - k) / k) * kJacobsthalLucasNat k 0 +
      (1 / k) * kJacobsthalLucasNat k 1
  | 2 => ((1 - k) / k) * kJacobsthalLucasNeg k 1 + ((1 - k) / k) * kJacobsthalLucasNeg k 0 +
      (1 / k) * kJacobsthalLucasNat k 0
  | n + 3 => ((1 - k) / k) * kJacobsthalLucasNeg k (n + 2) +
      ((1 - k) / k) * kJacobsthalLucasNeg k (n + 1) + (1 / k) * kJacobsthalLucasNeg k n

/-- The two-sided third-order $k$-Jacobsthal--Lucas sequence $j_m^{(3)}(k)$ for
$m \in \mathbb{Z}$. -/
noncomputable def kJacobsthalLucas (k : ℝ) : ℤ → ℝ
  | (n : ℕ) => kJacobsthalLucasNat k n
  | Int.negSucc n => kJacobsthalLucasNeg k n

@[simp] theorem kJacobsthalLucas_zero (k : ℝ) : kJacobsthalLucas k 0 = 2 := by rfl
@[simp] theorem kJacobsthalLucas_one (k : ℝ) : kJacobsthalLucas k 1 = k - 1 := by rfl
@[simp] theorem kJacobsthalLucas_two (k : ℝ) : kJacobsthalLucas k 2 = k ^ 2 + 1 := by rfl

@[simp] theorem kJacobsthalLucas_natCast_add_three (k : ℝ) (n : ℕ) :
    kJacobsthalLucas k ((n : ℤ) + 3) = (k - 1) * kJacobsthalLucas k ((n : ℤ) + 2) +
      (k - 1) * kJacobsthalLucas k ((n : ℤ) + 1) + k * kJacobsthalLucas k (n : ℤ) := by
  change kJacobsthalLucas k ((n + 3 : ℕ) : ℤ) = (k - 1) * kJacobsthalLucas k ((n + 2 : ℕ) : ℤ) +
    (k - 1) * kJacobsthalLucas k ((n + 1 : ℕ) : ℤ) + k * kJacobsthalLucas k (n : ℤ); rfl

private lemma kJacobsthalLucas_negSucc_backward (k : ℝ) :
    ∀ n : ℕ, kJacobsthalLucas k (Int.negSucc n) =
      ((1 - k) / k) * kJacobsthalLucas k (Int.negSucc n + 1) +
        ((1 - k) / k) * kJacobsthalLucas k (Int.negSucc n + 2) +
        (1 / k) * kJacobsthalLucas k (Int.negSucc n + 3)
  | 0 | 1 | 2 | _ + 3 => rfl

/-- Two-sided forward recurrence for $j_m^{(3)}(k)$ for all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucas_add_three {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucas k (m + 3) = (k - 1) * kJacobsthalLucas k (m + 2) +
      (k - 1) * kJacobsthalLucas k (m + 1) + k * kJacobsthalLucas k m := by
  rcases m with n | n
  · exact kJacobsthalLucas_natCast_add_three k n
  · have hb := kJacobsthalLucas_negSucc_backward k n; have hk0 : k ≠ 0 := hk.ne'
    have hmul : k * kJacobsthalLucas k (Int.negSucc n) =
        (1 - k) * kJacobsthalLucas k (Int.negSucc n + 1) +
          (1 - k) * kJacobsthalLucas k (Int.negSucc n + 2) +
          kJacobsthalLucas k (Int.negSucc n + 3) := by rw [hb]; field_simp [hk0]
    linarith

/-- Two-sided backward recurrence for $j_m^{(3)}(k)$ for all $m \in \mathbb{Z}$ when $0 < k$. -/
theorem kJacobsthalLucas_backward {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucas k m = ((1 - k) / k) * kJacobsthalLucas k (m + 1) +
      ((1 - k) / k) * kJacobsthalLucas k (m + 2) + (1 / k) * kJacobsthalLucas k (m + 3) := by
  rw [kJacobsthalLucas_add_three hk m]; field_simp [hk.ne']; ring

@[simp] theorem kJacobsthalLucas_neg_one (k : ℝ) : kJacobsthalLucas k (-1) = 2 / k := by
  change kJacobsthalLucasNeg k 0 = 2 / k; unfold kJacobsthalLucasNeg kJacobsthalLucasNat; ring

theorem kJacobsthalLucas_neg_two {k : ℝ} (hk : 0 < k) :
    kJacobsthalLucas k (-2) = -(k ^ 2 + k - 2) / k ^ 2 := by
  rw [show (-2 : ℤ) = Int.negSucc 1 by rfl, kJacobsthalLucas_negSucc_backward]
  change ((1 - k) / k) * kJacobsthalLucas k (-1) + ((1 - k) / k) * kJacobsthalLucas k 0 +
    (1 / k) * kJacobsthalLucas k 1 = -(k ^ 2 + k - 2) / k ^ 2
  rw [kJacobsthalLucas_neg_one, kJacobsthalLucas_zero, kJacobsthalLucas_one]
  field_simp [hk.ne']; ring

/-- At $k = 2$, $J_n^{(3)}(2)$ coincides with the classical third-order Jacobsthal number
$J_n^{(3)}$. -/
theorem kJacobsthal_two_natCast (n : ℕ) : kJacobsthal 2 n = jacobsthal3 n := by
  induction n using nat_ind3 with
  | h0 | h1 => simp
  | h2 => norm_num [kJacobsthal_two]
  | hstep n ih0 ih1 ih2 =>
    push_cast [jacobsthal3_add_three]; rw [← ih0, ← ih1, ← ih2]
    have hstep_k := kJacobsthal_natCast_add_three 2 n
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
      show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring]; linarith

/-- At $k = 2$, $j_n^{(3)}(2)$ coincides with the classical third-order Jacobsthal--Lucas number
$j_n^{(3)}$. -/
theorem kJacobsthalLucas_two_natCast (n : ℕ) : kJacobsthalLucas 2 n = jacobsthalLucas3 n := by
  induction n using nat_ind3 with
  | h0 => simp
  | h1 => norm_num [kJacobsthalLucas_one]
  | h2 => norm_num [kJacobsthalLucas_two]
  | hstep n ih0 ih1 ih2 =>
    push_cast [jacobsthalLucas3_add_three]; rw [← ih0, ← ih1, ← ih2]
    have hstep_k := kJacobsthalLucas_natCast_add_three 2 n
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
      show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring]; linarith

/-- Auxiliary sequence $T_m^{(3)}(k) = (k - 1) J_{m+1}^{(3)}(k) + k J_m^{(3)}(k)$ appearing in the
middle column of the $k$-Jacobsthal entry matrix. -/
noncomputable def kJacobsthalAux (k : ℝ) (m : ℤ) : ℝ :=
  (k - 1) * kJacobsthal k (m + 1) + k * kJacobsthal k m

theorem kJacobsthalAux_def (k : ℝ) (m : ℤ) :
    kJacobsthalAux k m = (k - 1) * kJacobsthal k (m + 1) + k * kJacobsthal k m := by rfl

/-- Auxiliary sequence $t_m^{(3)}(k) = (k - 1) j_{m+1}^{(3)}(k) + k j_m^{(3)}(k)$ appearing in the
middle column of the $k$-Jacobsthal--Lucas entry matrix. -/
noncomputable def kJacobsthalLucasAux (k : ℝ) (m : ℤ) : ℝ :=
  (k - 1) * kJacobsthalLucas k (m + 1) + k * kJacobsthalLucas k m

theorem kJacobsthalLucasAux_def (k : ℝ) (m : ℤ) :
    kJacobsthalLucasAux k m =
      (k - 1) * kJacobsthalLucas k (m + 1) + k * kJacobsthalLucas k m := by rfl

/-! ### Third-order $k$-Jacobsthal and $k$-Jacobsthal--Lucas matrix sequences -/

/-- The third-order $k$-Jacobsthal matrix sequence $\mathrm{M}_{k,n}^{(3)}$ of $3 \times 3$ real
matrices. -/
noncomputable def kJacobsthalMatrixSeq (k : ℝ) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | 1 => Matrix.of ![![k - 1, k - 1, k], ![1, 0, 0], ![0, 1, 0]]
  | 2 => Matrix.of ![![k ^ 2 - k, k ^ 2 - k + 1, k ^ 2 - k], ![k - 1, k - 1, k], ![1, 0, 0]]
  | n + 3 => (k - 1) • kJacobsthalMatrixSeq k (n + 2) +
      (k - 1) • kJacobsthalMatrixSeq k (n + 1) + k • kJacobsthalMatrixSeq k n

theorem kJacobsthalMatrixSeq_zero (k : ℝ) :
    kJacobsthalMatrixSeq k 0 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by rfl
@[simp] theorem kJacobsthalMatrixSeq_zero_eq_one (k : ℝ) : kJacobsthalMatrixSeq k 0 = 1 := by
  rw [kJacobsthalMatrixSeq_zero, matrix_fin3_eq_iff]; simp
theorem kJacobsthalMatrixSeq_one (k : ℝ) :
    kJacobsthalMatrixSeq k 1 = Matrix.of ![![k - 1, k - 1, k], ![1, 0, 0], ![0, 1, 0]] := by rfl
theorem kJacobsthalMatrixSeq_two (k : ℝ) :
    kJacobsthalMatrixSeq k 2 =
      Matrix.of ![![k ^ 2 - k, k ^ 2 - k + 1, k ^ 2 - k], ![k - 1, k - 1, k], ![1, 0, 0]] := by rfl
@[simp] theorem kJacobsthalMatrixSeq_add_three (k : ℝ) (n : ℕ) :
    kJacobsthalMatrixSeq k (n + 3) = (k - 1) • kJacobsthalMatrixSeq k (n + 2) +
      (k - 1) • kJacobsthalMatrixSeq k (n + 1) + k • kJacobsthalMatrixSeq k n := by rfl

/-- The third-order $k$-Jacobsthal--Lucas matrix sequence $\mathrm{N}_{k,n}^{(3)}$ of $3 \times 3$
real matrices. -/
noncomputable def kJacobsthalLucasMatrixSeq (k : ℝ) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of ![![k - 1, 2 * k, 2 * k], ![2, 1 - k, 2],
      ![2 / k, 2 / k, -(1 / k) * (k ^ 2 + k - 2)]]
  | 1 => Matrix.of ![![k ^ 2 + 1, k ^ 2 + 1, k ^ 2 - k], ![k - 1, 2 * k, 2 * k], ![2, 1 - k, 2]]
  | 2 => Matrix.of ![![k ^ 3 + k, k ^ 3 - 1, k ^ 3 + k],
      ![k ^ 2 + 1, k ^ 2 + 1, k ^ 2 - k], ![k - 1, 2 * k, 2 * k]]
  | n + 3 =>
    (k - 1) • kJacobsthalLucasMatrixSeq k (n + 2) +
      (k - 1) • kJacobsthalLucasMatrixSeq k (n + 1) + k • kJacobsthalLucasMatrixSeq k n

theorem kJacobsthalLucasMatrixSeq_zero (k : ℝ) :
    kJacobsthalLucasMatrixSeq k 0 = Matrix.of ![![k - 1, 2 * k, 2 * k], ![2, 1 - k, 2],
      ![2 / k, 2 / k, -(1 / k) * (k ^ 2 + k - 2)]] := by rfl

theorem kJacobsthalLucasMatrixSeq_one (k : ℝ) :
    kJacobsthalLucasMatrixSeq k 1 = Matrix.of ![![k ^ 2 + 1, k ^ 2 + 1, k ^ 2 - k],
      ![k - 1, 2 * k, 2 * k], ![2, 1 - k, 2]] := by rfl

theorem kJacobsthalLucasMatrixSeq_two (k : ℝ) :
    kJacobsthalLucasMatrixSeq k 2 = Matrix.of ![![k ^ 3 + k, k ^ 3 - 1, k ^ 3 + k],
      ![k ^ 2 + 1, k ^ 2 + 1, k ^ 2 - k], ![k - 1, 2 * k, 2 * k]] := by rfl

@[simp] theorem kJacobsthalLucasMatrixSeq_add_three (k : ℝ) (n : ℕ) :
    kJacobsthalLucasMatrixSeq k (n + 3) =
      (k - 1) • kJacobsthalLucasMatrixSeq k (n + 2) +
        (k - 1) • kJacobsthalLucasMatrixSeq k (n + 1) + k • kJacobsthalLucasMatrixSeq k n := by rfl

private lemma kJacobsthalMatrixSeq_one_sq (k : ℝ) :
    (kJacobsthalMatrixSeq k 1) ^ 2 = kJacobsthalMatrixSeq k 2 := by
  rw [sq, kJacobsthalMatrixSeq_one, kJacobsthalMatrixSeq_two, matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma kJacobsthalMatrixSeq_one_cube (k : ℝ) :
    (kJacobsthalMatrixSeq k 1) ^ 3 =
      (k - 1) • (kJacobsthalMatrixSeq k 1) ^ 2 +
        (k - 1) • kJacobsthalMatrixSeq k 1 + k • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h3 : (kJacobsthalMatrixSeq k 1) ^ 3 =
      (kJacobsthalMatrixSeq k 1) ^ 2 * kJacobsthalMatrixSeq k 1 := pow_succ _ 2
  rw [h3, kJacobsthalMatrixSeq_one_sq, kJacobsthalMatrixSeq_two, kJacobsthalMatrixSeq_one,
    matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Every matrix $\mathrm{M}_{k,n}^{(3)}$ equals the $n$-th power of $\mathrm{M}_{k,1}^{(3)}$. -/
theorem kJacobsthalMatrixSeq_eq_one_pow (k : ℝ) (n : ℕ) :
    kJacobsthalMatrixSeq k n = (kJacobsthalMatrixSeq k 1) ^ n := by
  induction n using nat_ind3 with
  | h0 => simp
  | h1 => simp
  | h2 => exact (kJacobsthalMatrixSeq_one_sq k).symm
  | hstep n ih0 ih1 ih2 =>
    rw [kJacobsthalMatrixSeq_add_three, ih0, ih1, ih2, pow_add _ n 3, pow_add _ n 2,
      pow_succ _ n, kJacobsthalMatrixSeq_one_cube]
    simp only [mul_add, Matrix.mul_smul, mul_one]

/-- The matrices $\mathrm{N}_{k,0}^{(3)}$ and $\mathrm{M}_{k,1}^{(3)}$ commute for $0 < k$. -/
theorem kJacobsthalLucasMatrixSeq_zero_mul_one_comm {k : ℝ} (hk : 0 < k) :
    kJacobsthalLucasMatrixSeq k 0 * kJacobsthalMatrixSeq k 1 =
      kJacobsthalMatrixSeq k 1 * kJacobsthalLucasMatrixSeq k 0 := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [kJacobsthalLucasMatrixSeq_zero, kJacobsthalMatrixSeq_one, matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hk0] <;> ring

/-- Every matrix $\mathrm{N}_{k,n}^{(3)}$ factors as $\mathrm{N}_{k,0}^{(3)}
(\mathrm{M}_{k,1}^{(3)})^n$ for $0 < k$. -/
theorem kJacobsthalLucasMatrixSeq_eq_zero_mul_pow {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrixSeq k n =
      kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ n := by
  have hk0 : k ≠ 0 := hk.ne'
  have h1 : kJacobsthalLucasMatrixSeq k 1 =
      kJacobsthalLucasMatrixSeq k 0 * kJacobsthalMatrixSeq k 1 := by
    rw [kJacobsthalLucasMatrixSeq_one, kJacobsthalLucasMatrixSeq_zero, kJacobsthalMatrixSeq_one,
      matrix_fin3_eq_iff]
    simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hk0] <;> ring
  have h2 : kJacobsthalLucasMatrixSeq k 2 =
      kJacobsthalLucasMatrixSeq k 1 * kJacobsthalMatrixSeq k 1 := by
    rw [kJacobsthalLucasMatrixSeq_two, kJacobsthalLucasMatrixSeq_one, kJacobsthalMatrixSeq_one,
      matrix_fin3_eq_iff]
    simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  induction n using nat_ind3 with
  | h0 => simp
  | h1 => simpa using h1
  | h2 => rw [h2, h1, mul_assoc, ← sq]
  | hstep n ih0 ih1 ih2 =>
    rw [kJacobsthalLucasMatrixSeq_add_three, ih0, ih1, ih2, pow_add _ n 3, pow_add _ n 2,
      pow_succ _ n, kJacobsthalMatrixSeq_one_cube]
    simp only [mul_add, Matrix.mul_smul, mul_one]

/-! ### Entrywise $3 \times 3$ representations and determinant formulas -/

/-- Entrywise $3 \times 3$ matrix built from the third-order $k$-Jacobsthal sequence
$J_m^{(3)}(k)$ and auxiliary sequence $T_m^{(3)}(k)$. -/
noncomputable def kJacobsthalEntryMatrix (k : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![kJacobsthal k (m + 1), kJacobsthalAux k (m - 1), k * kJacobsthal k m],
    ![kJacobsthal k m, kJacobsthalAux k (m - 2), k * kJacobsthal k (m - 1)],
    ![kJacobsthal k (m - 1), kJacobsthalAux k (m - 3), k * kJacobsthal k (m - 2)]]

theorem kJacobsthalEntryMatrix_def (k : ℝ) (m : ℤ) :
    kJacobsthalEntryMatrix k m = Matrix.of
      ![![kJacobsthal k (m + 1), kJacobsthalAux k (m - 1), k * kJacobsthal k m],
        ![kJacobsthal k m, kJacobsthalAux k (m - 2), k * kJacobsthal k (m - 1)],
        ![kJacobsthal k (m - 1), kJacobsthalAux k (m - 3), k * kJacobsthal k (m - 2)]] := by rfl

/-- Entrywise $3 \times 3$ matrix built from the third-order $k$-Jacobsthal--Lucas sequence
$j_m^{(3)}(k)$ and auxiliary sequence $t_m^{(3)}(k)$. -/
noncomputable def kJacobsthalLucasEntryMatrix (k : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![kJacobsthalLucas k (m + 1), kJacobsthalLucasAux k (m - 1), k * kJacobsthalLucas k m],
      ![kJacobsthalLucas k m, kJacobsthalLucasAux k (m - 2), k * kJacobsthalLucas k (m - 1)],
      ![kJacobsthalLucas k (m - 1), kJacobsthalLucasAux k (m - 3), k * kJacobsthalLucas k (m - 2)]]

theorem kJacobsthalLucasEntryMatrix_def (k : ℝ) (m : ℤ) :
    kJacobsthalLucasEntryMatrix k m = Matrix.of
      ![![kJacobsthalLucas k (m + 1), kJacobsthalLucasAux k (m - 1), k * kJacobsthalLucas k m],
        ![kJacobsthalLucas k m, kJacobsthalLucasAux k (m - 2), k * kJacobsthalLucas k (m - 1)],
        ![kJacobsthalLucas k (m - 1), kJacobsthalLucasAux k (m - 3),
          k * kJacobsthalLucas k (m - 2)]] := by rfl

private lemma kJacobsthal_rec_at {k : ℝ} (hk : 0 < k) (a b c d : ℤ)
    (hb : b = a + 1) (hc : c = a + 2) (hd : d = a + 3) :
    kJacobsthal k d =
      (k - 1) * kJacobsthal k c + (k - 1) * kJacobsthal k b + k * kJacobsthal k a := by
  subst hb hc hd; exact kJacobsthal_add_three hk a

private lemma kJacobsthalAux_eq_at (k : ℝ) (a b c : ℤ) (hb : b = a) (hc : c = a + 1) :
    kJacobsthalAux k a = (k - 1) * kJacobsthal k c + k * kJacobsthal k b := by
  subst hb hc; exact kJacobsthalAux_def k _

private lemma kJacobsthalLucas_rec_at {k : ℝ} (hk : 0 < k) (a b c d : ℤ)
    (hb : b = a + 1) (hc : c = a + 2) (hd : d = a + 3) :
    kJacobsthalLucas k d =
      (k - 1) * kJacobsthalLucas k c + (k - 1) * kJacobsthalLucas k b +
        k * kJacobsthalLucas k a := by
  subst hb hc hd; exact kJacobsthalLucas_add_three hk a

private lemma kJacobsthalLucasAux_eq_at (k : ℝ) (a b c : ℤ) (hb : b = a) (hc : c = a + 1) :
    kJacobsthalLucasAux k a = (k - 1) * kJacobsthalLucas k c + k * kJacobsthalLucas k b := by
  subst hb hc; exact kJacobsthalLucasAux_def k _

/-- Right-multiplication of the $k$-Jacobsthal entry matrix at index $m \in \mathbb{Z}$ by
$\mathrm{M}_{k,1}^{(3)}$ shifts the index to $m + 1$. -/
theorem kJacobsthalEntryMatrix_mul_one {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalEntryMatrix k m * kJacobsthalMatrixSeq k 1 =
      kJacobsthalEntryMatrix k (m + 1) := by
  have h0 := kJacobsthal_rec_at hk (m - 1) m (m + 1) (m + 1 + 1) (by ring) (by ring) (by ring)
  have h1 := kJacobsthal_rec_at hk (m - 2) (m - 1) m (m + 1) (by ring) (by ring) (by ring)
  have h2 := kJacobsthal_rec_at hk (m - 3) (m - 2) (m - 1) (m + 1 - 1) (by ring) (by ring)
    (by ring)
  rw [kJacobsthalEntryMatrix_def, kJacobsthalEntryMatrix_def, kJacobsthalMatrixSeq_one,
    matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination kJacobsthalAux_eq_at k (m - 1) (m - 1) m rfl (by ring) - h0
  · linear_combination -kJacobsthalAux_eq_at k (m + 1 - 1) m (m + 1) (by ring) (by ring)
  · ring
  · linear_combination kJacobsthalAux_eq_at k (m - 2) (m - 2) (m - 1) rfl (by ring) - h1
  · linear_combination -kJacobsthalAux_eq_at k (m + 1 - 2) (m - 1) m (by ring) (by ring)
  · rw [show m + 1 - 1 = m by ring]; ring
  · linear_combination kJacobsthalAux_eq_at k (m - 3) (m - 3) (m - 2) rfl (by ring) - h2
  · linear_combination -kJacobsthalAux_eq_at k (m + 1 - 3) (m - 2) (m - 1) (by ring) (by ring)
  · rw [show m + 1 - 2 = m - 1 by ring]; ring

/-- Right-multiplication of the $k$-Jacobsthal--Lucas entry matrix at index $m \in \mathbb{Z}$ by
$\mathrm{M}_{k,1}^{(3)}$ shifts the index to $m + 1$. -/
theorem kJacobsthalLucasEntryMatrix_mul_one {k : ℝ} (hk : 0 < k) (m : ℤ) :
    kJacobsthalLucasEntryMatrix k m * kJacobsthalMatrixSeq k 1 =
      kJacobsthalLucasEntryMatrix k (m + 1) := by
  have h0 := kJacobsthalLucas_rec_at hk (m - 1) m (m + 1) (m + 1 + 1) (by ring) (by ring) (by ring)
  have h1 := kJacobsthalLucas_rec_at hk (m - 2) (m - 1) m (m + 1) (by ring) (by ring) (by ring)
  have h2 := kJacobsthalLucas_rec_at hk (m - 3) (m - 2) (m - 1) (m + 1 - 1) (by ring) (by ring)
    (by ring)
  rw [kJacobsthalLucasEntryMatrix_def, kJacobsthalLucasEntryMatrix_def, kJacobsthalMatrixSeq_one,
    matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination kJacobsthalLucasAux_eq_at k (m - 1) (m - 1) m rfl (by ring) - h0
  · linear_combination -kJacobsthalLucasAux_eq_at k (m + 1 - 1) m (m + 1) (by ring) (by ring)
  · ring
  · linear_combination kJacobsthalLucasAux_eq_at k (m - 2) (m - 2) (m - 1) rfl (by ring) - h1
  · linear_combination -kJacobsthalLucasAux_eq_at k (m + 1 - 2) (m - 1) m (by ring) (by ring)
  · rw [show m + 1 - 1 = m by ring]; ring
  · linear_combination kJacobsthalLucasAux_eq_at k (m - 3) (m - 3) (m - 2) rfl (by ring) - h2
  · linear_combination -kJacobsthalLucasAux_eq_at k (m + 1 - 3) (m - 2) (m - 1) (by ring) (by ring)
  · rw [show m + 1 - 2 = m - 1 by ring]; ring

/-- Entrywise representation of $(\mathrm{M}_{k,1}^{(3)})^n$ in terms of $J_m^{(3)}(k)$ and
$T_m^{(3)}(k)$ for $0 < k$ and $n \in \mathbb{N}$. -/
theorem kJacobsthalMatrixSeq_one_pow_eq_entryMatrix {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (kJacobsthalMatrixSeq k 1) ^ n = kJacobsthalEntryMatrix k (n : ℤ) := by
  induction n with
  | zero =>
    have hk0 : k ≠ 0 := hk.ne'
    rw [pow_zero, Nat.cast_zero, kJacobsthalEntryMatrix_def, matrix_fin3_eq_iff]
    simp only [Matrix.one_apply, Matrix.of_apply, Matrix.cons_val, kJacobsthalAux_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [kJacobsthal_zero, kJacobsthal_one, kJacobsthal_neg_one, kJacobsthal_neg_two,
        kJacobsthal_neg_three]
    all_goals field_simp [hk0]
    ring
  | succ n ih => rw [pow_succ, ih, kJacobsthalEntryMatrix_mul_one hk, Nat.cast_succ]

/-- Entrywise representation of $\mathrm{N}_{k,0}^{(3)} (\mathrm{M}_{k,1}^{(3)})^n$ in terms of
$j_m^{(3)}(k)$ and $t_m^{(3)}(k)$ for $0 < k$ and $n \in \mathbb{N}$. -/
theorem kJacobsthalLucasMatrixSeq_zero_mul_pow_eq_entryMatrix {k : ℝ} (hk : 0 < k) (n : ℕ) :
    kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ n =
      kJacobsthalLucasEntryMatrix k (n : ℤ) := by
  induction n with
  | zero =>
    have hk0 : k ≠ 0 := hk.ne'
    have ht3 : kJacobsthalLucasAux k (-3) = 2 / k := by
      have hf := kJacobsthalLucas_rec_at hk (-3) (-2) (-1) 0 (by ring) (by ring) (by ring)
      rw [kJacobsthalLucas_zero, kJacobsthalLucas_neg_one] at hf
      have ha := kJacobsthalLucasAux_eq_at k (-3) (-3) (-2) rfl (by ring)
      have hlin : kJacobsthalLucasAux k (-3) = 2 - (k - 1) * (2 / k) := by linarith
      rw [hlin]; field_simp [hk0]; ring
    rw [pow_zero, mul_one, Nat.cast_zero, kJacobsthalLucasMatrixSeq_zero,
      kJacobsthalLucasEntryMatrix_def, matrix_fin3_eq_iff]
    simp only [Matrix.of_apply, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [ht3, kJacobsthalLucas_zero, kJacobsthalLucas_one, kJacobsthalLucas_neg_one,
        kJacobsthalLucas_neg_two hk, kJacobsthalLucasAux_def]
    all_goals field_simp [hk0]
    all_goals ring
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, kJacobsthalLucasEntryMatrix_mul_one hk, Nat.cast_succ]

/-- The determinant of $\mathrm{M}_{k,1}^{(3)}$ equals $k$. -/
theorem det_kJacobsthalMatrixSeq_one (k : ℝ) : (kJacobsthalMatrixSeq k 1).det = k := by
  rw [kJacobsthalMatrixSeq_one, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- For $0 < k$, the determinant of $\mathrm{M}_{k,1}^{(3)}$ is a unit in $\mathbb{R}$. -/
theorem isUnit_det_kJacobsthalMatrixSeq_one {k : ℝ} (hk : 0 < k) :
    IsUnit (kJacobsthalMatrixSeq k 1).det := by
  rw [det_kJacobsthalMatrixSeq_one]; exact IsUnit.mk0 k hk.ne'

/-- The determinant of $(\mathrm{M}_{k,1}^{(3)})^n$ equals $k^n$. -/
theorem det_kJacobsthalMatrixSeq_one_pow (k : ℝ) (n : ℕ) :
    ((kJacobsthalMatrixSeq k 1) ^ n).det = k ^ n := by
  rw [Matrix.det_pow, det_kJacobsthalMatrixSeq_one]

/-- The determinant of the $k$-Jacobsthal entry matrix at $n \in \mathbb{N}$ equals $k^n$ for
$0 < k$. -/
theorem det_kJacobsthalEntryMatrix_natCast {k : ℝ} (hk : 0 < k) (n : ℕ) :
    (kJacobsthalEntryMatrix k (n : ℤ)).det = k ^ n := by
  rw [← kJacobsthalMatrixSeq_one_pow_eq_entryMatrix hk, det_kJacobsthalMatrixSeq_one_pow]

/-- The determinant of $\mathrm{N}_{k,0}^{(3)}$ equals $(k + 1)^2 (k^2 + k + 2) / k$ for
$0 < k$. -/
theorem det_kJacobsthalLucasMatrixSeq_zero {k : ℝ} (hk : 0 < k) :
    (kJacobsthalLucasMatrixSeq k 0).det = (k + 1) ^ 2 * (k ^ 2 + k + 2) / k := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [kJacobsthalLucasMatrixSeq_zero, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; field_simp [hk0]; ring

/-- For $0 < k$, the determinant of $\mathrm{N}_{k,0}^{(3)}$ is a unit in $\mathbb{R}$. -/
theorem isUnit_det_kJacobsthalLucasMatrixSeq_zero {k : ℝ} (hk : 0 < k) :
    IsUnit (kJacobsthalLucasMatrixSeq k 0).det := by
  rw [det_kJacobsthalLucasMatrixSeq_zero hk]
  have hpos : 0 < (k + 1) ^ 2 * (k ^ 2 + k + 2) / k := by positivity
  exact IsUnit.mk0 _ hpos.ne'

/-- For $0 < k$ and $n \ge 1$, the determinant of
$\mathrm{N}_{k,0}^{(3)} (\mathrm{M}_{k,1}^{(3)})^n$ equals
$(k + 1)^2 (k^2 + k + 2) k^{n-1}$. -/
theorem det_kJacobsthalLucasMatrixSeq_zero_mul_pow {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) :
    (kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ n).det =
      (k + 1) ^ 2 * (k ^ 2 + k + 2) * k ^ (n - 1) := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [Matrix.det_mul, det_kJacobsthalLucasMatrixSeq_zero hk, det_kJacobsthalMatrixSeq_one_pow]
  have hn_eq : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hn_eq, pow_succ]
  field_simp [hk0]; ring

/-- For $0 < k$ and $n \ge 1$, the determinant of the $k$-Jacobsthal--Lucas entry matrix at $n$
equals $(k + 1)^2 (k^2 + k + 2) k^{n-1}$. -/
theorem det_kJacobsthalLucasEntryMatrix_natCast {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) :
    (kJacobsthalLucasEntryMatrix k (n : ℤ)).det =
      (k + 1) ^ 2 * (k ^ 2 + k + 2) * k ^ (n - 1) := by
  rw [← kJacobsthalLucasMatrixSeq_zero_mul_pow_eq_entryMatrix hk,
    det_kJacobsthalLucasMatrixSeq_zero_mul_pow hk hn]

/-! ### Shared integer-indexed matrix families and inverse identities -/

/-- The integer-indexed third-order $k$-Jacobsthal matrix family
$\mathrm{J}_m(k) = (\mathrm{M}_{k,1}^{(3)})^m$ for $m \in \mathbb{Z}$. -/
noncomputable def kJacobsthalMatrix (k : ℝ) (m : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (kJacobsthalMatrixSeq k 1) ^ m

theorem kJacobsthalMatrix_def (k : ℝ) (m : ℤ) :
    kJacobsthalMatrix k m = (kJacobsthalMatrixSeq k 1) ^ m := by rfl
@[simp] theorem kJacobsthalMatrix_zero (k : ℝ) : kJacobsthalMatrix k 0 = 1 := by
  simp [kJacobsthalMatrix]
@[simp] theorem kJacobsthalMatrix_one (k : ℝ) :
    kJacobsthalMatrix k 1 = kJacobsthalMatrixSeq k 1 := by simp [kJacobsthalMatrix]
@[simp] theorem kJacobsthalMatrix_natCast (k : ℝ) (n : ℕ) :
    kJacobsthalMatrix k (n : ℤ) = (kJacobsthalMatrixSeq k 1) ^ n := by simp [kJacobsthalMatrix]

/-- The integer-indexed third-order $k$-Jacobsthal--Lucas matrix family $\mathrm{j}_m(k)$, defined
as $\mathrm{N}_{k,0}^{(3)} (\mathrm{M}_{k,1}^{(3)})^n$ for nonnegative $m = n \ge 0$ and as the
entrywise generating matrix for negative indices $m < 0$. -/
noncomputable def kJacobsthalLucasMatrix (k : ℝ) : ℤ → Matrix (Fin 3) (Fin 3) ℝ
  | (n : ℕ) => kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ n
  | Int.negSucc n => kJacobsthalLucasEntryMatrix k (Int.negSucc n)

@[simp] theorem kJacobsthalLucasMatrix_zero (k : ℝ) :
    kJacobsthalLucasMatrix k 0 = kJacobsthalLucasMatrixSeq k 0 := by
  change kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ 0 = _; simp
@[simp] theorem kJacobsthalLucasMatrix_natCast (k : ℝ) (n : ℕ) :
    kJacobsthalLucasMatrix k (n : ℤ) =
      kJacobsthalLucasMatrixSeq k 0 * (kJacobsthalMatrixSeq k 1) ^ n := by rfl
@[simp] theorem kJacobsthalLucasMatrix_negSucc (k : ℝ) (n : ℕ) :
    kJacobsthalLucasMatrix k (Int.negSucc n) = kJacobsthalLucasEntryMatrix k (Int.negSucc n) := by
  rfl
theorem kJacobsthalLucasMatrix_neg_natCast_succ (k : ℝ) (n : ℕ) :
    kJacobsthalLucasMatrix k (-((n + 1 : ℕ) : ℤ)) =
      kJacobsthalLucasEntryMatrix k (-((n + 1 : ℕ) : ℤ)) := by rfl

/-- Explicit $3 \times 3$ matrix formula for $(\mathrm{M}_{k,1}^{(3)})^{-1}$ when $0 < k$. -/
theorem kJacobsthalMatrixSeq_one_inv {k : ℝ} (hk : 0 < k) :
    (kJacobsthalMatrixSeq k 1)⁻¹ =
      Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1 / k, (1 - k) / k, (1 - k) / k]] := by
  have hk0 : k ≠ 0 := hk.ne'
  apply Matrix.inv_eq_right_inv
  rw [kJacobsthalMatrixSeq_one, matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> field_simp [hk0] <;> ring

/-- Explicit $3 \times 3$ matrix formula for $((\mathrm{M}_{k,1}^{(3)})^{-1})^2$ when $0 < k$. -/
theorem kJacobsthalMatrixSeq_one_inv_sq {k : ℝ} (hk : 0 < k) :
    ((kJacobsthalMatrixSeq k 1)⁻¹) ^ 2 = Matrix.of ![![0, 0, 1],
      ![1 / k, (1 - k) / k, (1 - k) / k],
      ![(1 - k) / k ^ 2, (1 - k + k ^ 2) / k ^ 2, (1 - k) / k ^ 2]] := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [sq, kJacobsthalMatrixSeq_one_inv hk, matrix_fin3_eq_iff]
  simp only [mul_apply_fin3, Matrix.of_apply, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hk0] <;> ring

/-- Polynomial decomposition of $\mathrm{N}_{k,0}^{(3)}$ in terms of $I$,
$(\mathrm{M}_{k,1}^{(3)})^{-1}$, and $((\mathrm{M}_{k,1}^{(3)})^{-1})^2$ for $0 < k$. -/
theorem kJacobsthalLucasMatrixSeq_zero_eq_inv_comb {k : ℝ} (hk : 0 < k) :
    (k - 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * k) • (kJacobsthalMatrixSeq k 1)⁻¹ +
        (2 * k) • (((kJacobsthalMatrixSeq k 1)⁻¹) ^ 2) = kJacobsthalLucasMatrixSeq k 0 := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [kJacobsthalMatrixSeq_one_inv_sq hk, kJacobsthalMatrixSeq_one_inv hk,
    kJacobsthalLucasMatrixSeq_zero, matrix_fin3_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> field_simp [hk0] <;> ring

/-- Laurent polynomial decomposition of $\mathrm{N}_{k,0}^{(3)}$ in terms of
$\mathrm{M}_{k,1}^{(3)}$, $I$, and $(\mathrm{M}_{k,1}^{(3)})^{-1}$ for $0 < k$. -/
theorem kJacobsthalLucasMatrixSeq_zero_eq_laurent_comb {k : ℝ} (hk : 0 < k) :
    (2 : ℝ) • kJacobsthalMatrixSeq k 1 + (1 - k) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 : ℝ) • (kJacobsthalMatrixSeq k 1)⁻¹ = kJacobsthalLucasMatrixSeq k 0 := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [kJacobsthalMatrixSeq_one_inv hk, kJacobsthalMatrixSeq_one,
    kJacobsthalLucasMatrixSeq_zero, matrix_fin3_eq_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> field_simp [hk0] <;> ring

end Papers.arxiv_2202_03615
