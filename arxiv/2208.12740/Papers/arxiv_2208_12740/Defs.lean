module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadeem Rao, Mamta Rani, Adem Kiliçman,
   Pradeep Malik, Mohammad Ayman-Mursaleen, "Blending type Approximations by Kantorovich variant
   of $\alpha$-Schurer operators", arXiv:2208.12740 (v1), https://arxiv.org/abs/2208.12740.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Blending-Type $\alpha$-Bernstein–Schurer–Kantorovich Operators: Definitions and Basis Moments

Core definitions of the univariate and bivariate $\alpha$-Bernstein–Schurer basis functions,
the $\lambda$-Bernstein–Schurer operators $\Psi_{n,\nu,\lambda}$, their classical Kantorovich
variant $\Psi_{n,\nu,\lambda}^*$, and the univariate and bivariate Kantorovich-type
$\alpha$-Schurer operators $K_{m,q,\lambda}^\rho$ and
$K_{m_1,m_2,q_1,q_2}^{\rho,\lambda_1,\lambda_2}$, together with their canonical
`PositiveLinearMap` bundlings, basic reduction to Mathlib's classical
Bernstein operators (Remark 1.1), discrete basis moment identities, and unit-interval power
integral identities.

## Main declarations
- `alphaSchurerBasis`: the blending basis polynomial $p_{m,q,i}^\lambda(y)$ for $0 \le i \le m + q$.
- `alphaSchurerBasis_nonneg`, `sum_alphaSchurerBasis`, `sum_mul_alphaSchurerBasis`,
  `sum_sq_mul_alphaSchurerBasis`: nonnegativity on $[0,1]$ for $\lambda \in [0,1]$ and exact
  discrete moments of orders $0, 1, 2$.
- `chenOp`, `chenOp_one_eq_bernsteinApproximation`: Chen–Tan–Liu–Xie operator and Remark 1.1.
- `schurerOp`, `schurerKantorovichClassicOp`, `schurerKantorovichOp`: raw operators
  $\Psi_{n,\nu,\lambda}$, $\Psi_{n,\nu,\lambda}^*$, and $K_{m,q,\lambda}^\rho$.
- `schurerKantorovichPosMap`: canonical positive linear operator
  $C([0, 1+q], \mathbb{R}) \to_{\mathrm{p}} C([0, 1], \mathbb{R})$.
- `bivariateSchurerKantorovichOp`, `bivariateSchurerKantorovichOp_mul_sep`: bivariate operator
  $K_{m_1,m_2,q_1,q_2}^{\rho,\lambda_1,\lambda_2}$ and its tensor-product factorization.

## Source correspondence
- `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`):
  Section 1 (Eq. (1.3) at L175–177, Eq. (1.4) at L179–182, Remark 1.1 at L185–187,
  Eq. (1.5) at L189–191, Eq. (1.6) at L194–196, Eq. (1.7) at L202–209) and
  Section 6 (Eq. (6.1) at L479–487).

## Formalization Notes
- The parameter range for positivity of the blending basis is $\lambda \in [0, 1]$ (matching
  $\alpha \in [0, 1]$ in the abstract at L159) rather than $[-1, 1]$ as written at L174; see
  `README.md#formalization-notes`.
- The evaluation domain on which $K_{m,q,\lambda}^\rho$ is a positive operator is $[0, 1]$,
  while the input function domain is $[0, 1 + q]$; see `README.md#formalization-notes`.
-/

public section

open Filter Set Finset BigOperators MeasureTheory
open scoped unitInterval

namespace Papers.arxiv_2208_12740

/-! ### Auxiliary Binomial Moment Identities -/

private lemma sum_choose_pow_mul_one_sub (M : ℕ) (y : ℝ) :
    ∑ i ∈ range (M + 1), (M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i) = 1 := by
  calc
    ∑ i ∈ range (M + 1), (M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)
        = ∑ i ∈ range (M + 1), y ^ i * (1 - y) ^ (M - i) * (M.choose i : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (y + (1 - y)) ^ M := (add_pow y (1 - y) M).symm
    _ = 1 := by simp

private lemma choose_mul_succ_eq (M i : ℕ) :
    ((M + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
      ((M + 1 : ℕ) : ℝ) * (M.choose i : ℝ) := by
  have hnat : (M + 1).choose (i + 1) * (i + 1) = (M + 1) * M.choose i := by
    have h := Nat.add_one_mul_choose_eq M i
    linarith
  exact_mod_cast hnat

private lemma sum_mul_choose_pow_mul_one_sub (M : ℕ) (y : ℝ) :
    ∑ i ∈ range (M + 1), (i : ℝ) * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) =
      (M : ℝ) * y := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ i ∈ range (M + 1),
        ((i + 1 : ℕ) : ℝ) * (((M + 1).choose (i + 1) : ℝ) * y ^ (i + 1) *
          (1 - y) ^ (M + 1 - (i + 1))) =
        ((M + 1 : ℕ) : ℝ) * y * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := fun i _ ↦ by
      have hch := choose_mul_succ_eq M i
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc
        ((i + 1 : ℕ) : ℝ) * (((M + 1).choose (i + 1) : ℝ) * (y ^ i * y) * (1 - y) ^ (M - i))
            = (((M + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
                (y * y ^ i * (1 - y) ^ (M - i)) := by ring
        _ = (((M + 1 : ℕ) : ℝ) * (M.choose i : ℝ)) * (y * y ^ i * (1 - y) ^ (M - i)) := by
              rw [hch]
        _ = ((M + 1 : ℕ) : ℝ) * y * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_pow_mul_one_sub, mul_one]

private lemma sum_falling_choose_pow_mul_one_sub (M : ℕ) (y : ℝ) :
    ∑ i ∈ range (M + 1),
        (i : ℝ) * ((i : ℝ) - 1) * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) =
      (M : ℝ) * ((M : ℝ) - 1) * y ^ 2 := by
  cases M with
  | zero => simp
  | succ M =>
    cases M with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ M =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) *
          (((M + 1 + 1).choose 0 : ℝ) * y ^ 0 * (1 - y) ^ (M + 1 + 1 - 0)) = 0 := by simp
      have h1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
          (((M + 1 + 1).choose (0 + 1) : ℝ) * y ^ (0 + 1) *
            (1 - y) ^ (M + 1 + 1 - (0 + 1))) = 0 := by norm_num
      rw [h0, h1, add_zero, add_zero]
      have hterm : ∀ i ∈ range (M + 1),
          ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
            (((M + 1 + 1).choose (i + 1 + 1) : ℝ) * y ^ (i + 1 + 1) *
              (1 - y) ^ (M + 1 + 1 - (i + 1 + 1))) =
          ((M + 1 + 1 : ℕ) : ℝ) * (((M + 1 + 1 : ℕ) : ℝ) - 1) * y ^ 2 *
            ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := fun i _ ↦ by
        have hch1 := choose_mul_succ_eq (M + 1) (i + 1)
        have hch2 := choose_mul_succ_eq M i
        have hsub : M + 1 + 1 - (i + 1 + 1) = M - i := by omega
        have hisub : (((i + 1 + 1 : ℕ) : ℝ) - 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
        have hMsub : (((M + 1 + 1 : ℕ) : ℝ) - 1) = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub, hisub, hMsub, show y ^ (i + 1 + 1) = y ^ 2 * y ^ i by ring]
        calc
          ((i + 1 + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
              (((M + 1 + 1).choose (i + 1 + 1) : ℝ) * (y ^ 2 * y ^ i) * (1 - y) ^ (M - i))
              = (((M + 1 + 1).choose (i + 1 + 1) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ)) *
                  ((i + 1 : ℕ) : ℝ) * (y ^ 2 * y ^ i * (1 - y) ^ (M - i)) := by ring
          _ = (((M + 1 + 1 : ℕ) : ℝ) * ((M + 1).choose (i + 1) : ℝ)) *
                  ((i + 1 : ℕ) : ℝ) * (y ^ 2 * y ^ i * (1 - y) ^ (M - i)) := by rw [hch1]
          _ = ((M + 1 + 1 : ℕ) : ℝ) * (((M + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
                  (y ^ 2 * y ^ i * (1 - y) ^ (M - i)) := by ring
          _ = ((M + 1 + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) * (M.choose i : ℝ)) *
                  (y ^ 2 * y ^ i * (1 - y) ^ (M - i)) := by rw [hch2]
          _ = ((M + 1 + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * y ^ 2 *
                  ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_pow_mul_one_sub, mul_one]

private lemma sum_sq_choose_pow_mul_one_sub (M : ℕ) (y : ℝ) :
    ∑ i ∈ range (M + 1), (i : ℝ) ^ 2 * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) =
      (M : ℝ) ^ 2 * y ^ 2 + (M : ℝ) * y * (1 - y) := by
  have hsplit : ∀ i ∈ range (M + 1),
      (i : ℝ) ^ 2 * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) =
      (i : ℝ) * ((i : ℝ) - 1) * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) +
        (i : ℝ) * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_falling_choose_pow_mul_one_sub,
    sum_mul_choose_pow_mul_one_sub]
  ring

/-! ### Blending-Type $\alpha$-Bernstein–Schurer Basis -/

/-- The blending-type $\alpha$-Bernstein–Schurer basis polynomial $p_{m,q,i}^\lambda(y)$ for
degree $m + q \ge 2$, written in polynomial form without negative powers so that it is globally
defined and smooth on all of $\mathbb{R}$ and agrees identically with the rational-power form on
$(0, 1)$. -/
def alphaSchurerBasis (m q i : ℕ) (lam y : ℝ) : ℝ :=
  (1 - lam) * (((m + q - 2).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - 1 - i)) +
    (if 2 ≤ i then
      (1 - lam) * (((m + q - 2).choose (i - 2) : ℝ) * y ^ (i - 1) * (1 - y) ^ (m + q - i))
    else 0) +
    lam * (((m + q).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - i))

/-- Definitional equation for `alphaSchurerBasis`. -/
lemma alphaSchurerBasis_def (m q i : ℕ) (lam y : ℝ) :
    alphaSchurerBasis m q i lam y =
      (1 - lam) * (((m + q - 2).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - 1 - i)) +
        (if 2 ≤ i then
          (1 - lam) * (((m + q - 2).choose (i - 2) : ℝ) * y ^ (i - 1) * (1 - y) ^ (m + q - i))
        else 0) +
        lam * (((m + q).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - i)) := by
  unfold alphaSchurerBasis; rfl

/-- At $\lambda = 1$, `alphaSchurerBasis` reduces to the classical Bernstein–Schurer basis. -/
@[simp]
theorem alphaSchurerBasis_one (m q i : ℕ) (y : ℝ) :
    alphaSchurerBasis m q i 1 y = ((m + q).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - i) := by
  simp [alphaSchurerBasis_def]

/-- For $q = 0$ and $\lambda = 1$, `alphaSchurerBasis` equals Mathlib's `bernstein` basis on
the unit interval. -/
theorem alphaSchurerBasis_zero_one_eq_bernstein (m i : ℕ) (y : unitInterval) :
    alphaSchurerBasis m 0 i 1 (y : ℝ) = bernstein m i y := by
  simp [alphaSchurerBasis_one, bernstein_apply]

/-- Continuity of $y \mapsto p_{m,q,i}^\lambda(y)$. -/
theorem continuous_alphaSchurerBasis (m q i : ℕ) (lam : ℝ) :
    Continuous (alphaSchurerBasis m q i lam) := by
  unfold alphaSchurerBasis
  split_ifs <;> fun_prop

/-- Nonnegativity of `alphaSchurerBasis` for $\lambda \in [0, 1]$ and $y \in [0, 1]$. -/
theorem alphaSchurerBasis_nonneg (m q i : ℕ) {lam y : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ alphaSchurerBasis m q i lam y := by
  rw [alphaSchurerBasis_def]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have ht1 : 0 ≤ (1 - lam) * (((m + q - 2).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - 1 - i)) :=
    mul_nonneg h1lam (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
      (pow_nonneg h1y _))
  have ht2 : 0 ≤ if 2 ≤ i then
      (1 - lam) * (((m + q - 2).choose (i - 2) : ℝ) * y ^ (i - 1) * (1 - y) ^ (m + q - i))
    else 0 := by
    split_ifs
    · exact mul_nonneg h1lam (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
        (pow_nonneg h1y _))
    · exact le_rfl
  have ht3 : 0 ≤ lam * (((m + q).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - i)) :=
    mul_nonneg hlam.1 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 _))
      (pow_nonneg h1y _))
  linarith

/-- Evaluation of `alphaSchurerBasis` at $y = 0$: only $i = 0$ survives with weight $1$. -/
theorem alphaSchurerBasis_at_zero (m q i : ℕ) (lam : ℝ) :
    alphaSchurerBasis m q i lam 0 = if i = 0 then 1 else 0 := by
  rw [alphaSchurerBasis_def]
  cases i with
  | zero =>
    simp
  | succ i =>
    have h1 : (0 : ℝ) ^ (i + 1) = 0 := zero_pow (Nat.succ_ne_zero i)
    simp only [Nat.succ_ne_zero, ↓reduceIte, h1, mul_zero, zero_mul, zero_add, add_zero]
    split_ifs with hi
    · have hi1 : i ≠ 0 := by omega
      simp [hi1]
    · rfl

/-- Evaluation of `alphaSchurerBasis` at $y = 1$: only $i = m + q$ survives with weight $1$. -/
theorem alphaSchurerBasis_at_one {m q : ℕ} (hN : 2 ≤ m + q) {i : ℕ} (hi : i ≤ m + q) (lam : ℝ) :
    alphaSchurerBasis m q i lam 1 = if i = m + q then 1 else 0 := by
  rw [alphaSchurerBasis_def]
  by_cases heq : i = m + q
  · subst heq
    have hge2 : 2 ≤ m + q := hN
    have hgt : m + q - 2 < m + q := by omega
    simp [hge2, Nat.choose_eq_zero_of_lt hgt]
  · have hlt : i < m + q := lt_of_le_of_ne hi heq
    have hsub1 : m + q - i ≠ 0 := by omega
    have hterm3 : (1 - (1 : ℝ)) ^ (m + q - i) = 0 := by
      rw [sub_self, zero_pow hsub1]
    simp only [heq, ↓reduceIte, hterm3, mul_zero, add_zero]
    have ht1 : ((m + q - 2).choose i : ℝ) * (1 : ℝ) ^ i * (1 - (1 : ℝ)) ^ (m + q - 1 - i) = 0 := by
      by_cases hi2 : i ≤ m + q - 2
      · have hsub2 : m + q - 1 - i ≠ 0 := by omega
        rw [sub_self, zero_pow hsub2, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
    rw [ht1, mul_zero, zero_add]
    split_ifs
    · ring
    · rfl

private lemma sum_term1_weighted (M : ℕ) (y : ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range (M + 2 + 1),
        g i * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M + 1 - i)) =
      (1 - y) * ∑ i ∈ range (M + 1), g i * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : M.choose (M + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : M.choose (M + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [h1, h2, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : M + 1 - i = (M - i) + 1 := by omega
  rw [hsub, pow_succ]
  ring

private lemma sum_term2_weighted (M : ℕ) (y : ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range (M + 2 + 1),
        (if 2 ≤ i then g i * ((M.choose (i - 2) : ℝ) * y ^ (i - 1) * (1 - y) ^ (M + 2 - i))
        else 0) =
      y * ∑ j ∈ range (M + 1), g (j + 2) * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j)) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hge : 2 ≤ j + 1 + 1 := by omega
  have hsub1 : j + 1 + 1 - 2 = j := by omega
  have hsub2 : j + 1 + 1 - 1 = j + 1 := by omega
  have hsub3 : M + 2 - (j + 1 + 1) = M - j := by omega
  simp only [hge, ↓reduceIte, hsub1, hsub2, hsub3, pow_succ]
  ring

private lemma sum_weighted_alphaSchurerBasis {m q : ℕ} (hN : 2 ≤ m + q) (lam y : ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range (m + q + 1), g i * alphaSchurerBasis m q i lam y =
      (1 - lam) * (1 - y) *
          ∑ i ∈ range (m + q - 2 + 1),
            g i * (((m + q - 2).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - 2 - i)) +
        (1 - lam) * y *
          ∑ j ∈ range (m + q - 2 + 1),
            g (j + 2) * (((m + q - 2).choose j : ℝ) * y ^ j * (1 - y) ^ (m + q - 2 - j)) +
        lam *
          ∑ i ∈ range (m + q + 1),
            g i * (((m + q).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - i)) := by
  set M := m + q - 2 with hM_def
  have hMN : m + q = M + 2 := by omega
  have hMN1 : m + q - 1 = M + 1 := by omega
  have hsplit : ∀ i ∈ range (m + q + 1),
      g i * alphaSchurerBasis m q i lam y =
        (1 - lam) * (g i * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M + 1 - i))) +
        (1 - lam) * (if 2 ≤ i then
          g i * ((M.choose (i - 2) : ℝ) * y ^ (i - 1) * (1 - y) ^ (M + 2 - i)) else 0) +
        lam * (g i * (((m + q).choose i : ℝ) * y ^ i * (1 - y) ^ (m + q - i))) := fun i _ ↦ by
    rw [alphaSchurerBasis_def, ← hM_def, hMN1]
    split_ifs <;> rw [hMN] <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ i ∈ range (m + q + 1),
      g i * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M + 1 - i)) =
      (1 - y) * ∑ i ∈ range (M + 1), g i * ((M.choose i : ℝ) * y ^ i * (1 - y) ^ (M - i)) := by
    rw [hMN]; exact sum_term1_weighted M y g
  have h2 : ∑ i ∈ range (m + q + 1),
      (if 2 ≤ i then g i * ((M.choose (i - 2) : ℝ) * y ^ (i - 1) * (1 - y) ^ (M + 2 - i))
      else 0) =
      y * ∑ j ∈ range (M + 1), g (j + 2) * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j)) := by
    rw [hMN]; exact sum_term2_weighted M y g
  rw [h1, h2]
  ring

/-- Partition of unity: $\sum_{i=0}^{m+q} p_{m,q,i}^\lambda(y) = 1$ for $m + q \ge 2$. -/
theorem sum_alphaSchurerBasis {m q : ℕ} (hN : 2 ≤ m + q) (lam y : ℝ) :
    ∑ i ∈ range (m + q + 1), alphaSchurerBasis m q i lam y = 1 := by
  have h := sum_weighted_alphaSchurerBasis hN lam y (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h, sum_choose_pow_mul_one_sub, sum_choose_pow_mul_one_sub]
  ring

/-- First discrete moment: $\sum_{i=0}^{m+q} i\, p_{m,q,i}^\lambda(y) = (m + q) y$. -/
theorem sum_mul_alphaSchurerBasis {m q : ℕ} (hN : 2 ≤ m + q) (lam y : ℝ) :
    ∑ i ∈ range (m + q + 1), (i : ℝ) * alphaSchurerBasis m q i lam y = ((m + q : ℕ) : ℝ) * y := by
  have h := sum_weighted_alphaSchurerBasis hN lam y (fun i ↦ (i : ℝ))
  have hshift :
      ∑ j ∈ range (m + q - 2 + 1),
        ((j + 2 : ℕ) : ℝ) *
          (((m + q - 2).choose j : ℝ) * y ^ j * (1 - y) ^ (m + q - 2 - j)) =
      ((m + q - 2 : ℕ) : ℝ) * y + 2 := by
    have hs : ∀ j ∈ range (m + q - 2 + 1),
        ((j + 2 : ℕ) : ℝ) * (((m + q - 2).choose j : ℝ) * y ^ j * (1 - y) ^ (m + q - 2 - j)) =
        (j : ℝ) * (((m + q - 2).choose j : ℝ) * y ^ j * (1 - y) ^ (m + q - 2 - j)) +
        2 * (((m + q - 2).choose j : ℝ) * y ^ j * (1 - y) ^ (m + q - 2 - j)) := fun j _ ↦ by
      push_cast; ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_mul_choose_pow_mul_one_sub, sum_choose_pow_mul_one_sub, mul_one]
  rw [h, sum_mul_choose_pow_mul_one_sub, hshift, sum_mul_choose_pow_mul_one_sub]
  have hcast : ((m + q - 2 : ℕ) : ℝ) = ((m + q : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub hN]; norm_num
  rw [hcast]
  ring

/-- Second discrete moment:
$\sum_{i=0}^{m+q} i^2 p_{m,q,i}^\lambda(y) = (m+q)^2 y^2 + (m + q + 2(1-\lambda)) y(1-y)$. -/
theorem sum_sq_mul_alphaSchurerBasis {m q : ℕ} (hN : 2 ≤ m + q) (lam y : ℝ) :
    ∑ i ∈ range (m + q + 1), (i : ℝ) ^ 2 * alphaSchurerBasis m q i lam y =
      ((m + q : ℕ) : ℝ) ^ 2 * y ^ 2 +
        (((m + q : ℕ) : ℝ) + 2 * (1 - lam)) * y * (1 - y) := by
  have h := sum_weighted_alphaSchurerBasis hN lam y (fun i ↦ (i : ℝ) ^ 2)
  set M := m + q - 2
  have hshift :
      ∑ j ∈ range (M + 1),
        ((j + 2 : ℕ) : ℝ) ^ 2 * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j)) =
      (M : ℝ) ^ 2 * y ^ 2 + (M : ℝ) * y * (1 - y) + 4 * ((M : ℝ) * y) + 4 := by
    have hs : ∀ j ∈ range (M + 1),
        ((j + 2 : ℕ) : ℝ) ^ 2 * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j)) =
        (j : ℝ) ^ 2 * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j)) +
        4 * ((j : ℝ) * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j))) +
        4 * ((M.choose j : ℝ) * y ^ j * (1 - y) ^ (M - j)) := fun j _ ↦ by
      push_cast; ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_choose_pow_mul_one_sub,
      sum_mul_choose_pow_mul_one_sub, sum_choose_pow_mul_one_sub, mul_one]
  rw [h, sum_sq_choose_pow_mul_one_sub, hshift, sum_sq_choose_pow_mul_one_sub]
  have hcast : (M : ℝ) = ((m + q : ℕ) : ℝ) - 2 := by
    dsimp [M]; rw [Nat.cast_sub hN]; norm_num
  rw [hcast]
  ring

/-! ### Unit-Interval Power Integrals -/

/-- Exact unit-interval integral $\int_0^1 t^r \, dt = (r + 1)^{-1}$ for $r \ge 0$. -/
theorem integral_rpow_unit {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in (0 : ℝ)..1, t ^ r = 1 / (r + 1) := by
  have hr1 : (-1 : ℝ) < r := by linarith
  rw [integral_rpow (Or.inl hr1), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

/-! ### Univariate Operators: Chen, Özger–Srivastava–Mohiuddine, and Kantorovich Variants -/

/-- Chen–Tan–Liu–Xie $\lambda$-Bernstein operator $T_{m,\lambda}(g; y)$. -/
noncomputable def chenOp (m : ℕ) (lam : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), g ((i : ℝ) / m) * alphaSchurerBasis m 0 i lam y

/-- Definitional equation for `chenOp`. -/
lemma chenOp_def (m : ℕ) (lam : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    chenOp m lam g y = ∑ i ∈ range (m + 1), g ((i : ℝ) / m) * alphaSchurerBasis m 0 i lam y := by
  unfold chenOp; rfl

/-- For $\lambda = 1$, `chenOp` reduces to Mathlib's `bernsteinApproximation`. -/
theorem chenOp_one_eq_bernsteinApproximation (m : ℕ) (f : C(unitInterval, ℝ)) (y : unitInterval) :
    chenOp m 1 (fun t ↦ f (Set.projIcc 0 1 zero_le_one t)) (y : ℝ) =
      bernsteinApproximation m f y := by
  rw [chenOp_def, bernsteinApproximation.apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alphaSchurerBasis_zero_one_eq_bernstein, smul_eq_mul, mul_comm]
  congr 1
  by_cases hm : m = 0
  · subst hm
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (((i : ℕ) : ℝ) / (0 : ℕ)) = bernstein.z i := by
      ext
      simp [bernstein.z]
    rw [hproj]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmem : ((i : ℕ) : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_one hm_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))⟩
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (((i : ℕ) : ℝ) / m) = bernstein.z i := by
      ext
      simp [Set.projIcc_of_mem zero_le_one hmem, bernstein.z]
    rw [hproj]

/-- Özger–Srivastava–Mohiuddine $\lambda$-Bernstein–Schurer operator $\Psi_{n,\nu,\lambda}$. -/
noncomputable def schurerOp (n ν : ℕ) (lam : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (n + ν + 1), g ((k : ℝ) / n) * alphaSchurerBasis n ν k lam u

/-- Definitional equation for `schurerOp`. -/
lemma schurerOp_def (n ν : ℕ) (lam : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    schurerOp n ν lam g u =
      ∑ k ∈ range (n + ν + 1), g ((k : ℝ) / n) * alphaSchurerBasis n ν k lam u := by
  unfold schurerOp; rfl

/-- Classical Kantorovich variant $\Psi_{n,\nu,\lambda}^*$ of the $\lambda$-Bernstein–Schurer
operator. -/
noncomputable def schurerKantorovichClassicOp (n ν : ℕ) (lam : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ((n : ℝ) + 1) *
    ∑ k ∈ range (n + ν + 1),
      alphaSchurerBasis n ν k lam u *
        ∫ s in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), g s

/-- Definitional equation for `schurerKantorovichClassicOp`. -/
lemma schurerKantorovichClassicOp_def (n ν : ℕ) (lam : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    schurerKantorovichClassicOp n ν lam g u =
      ((n : ℝ) + 1) *
        ∑ k ∈ range (n + ν + 1),
          alphaSchurerBasis n ν k lam u *
            ∫ s in ((k : ℝ) / ((n : ℝ) + 1))..(((k : ℝ) + 1) / ((n : ℝ) + 1)), g s := by
  unfold schurerKantorovichClassicOp; rfl

/-- Univariate blending-type Kantorovich $\alpha$-Schurer operator $K_{m,q,\lambda}^\rho(f; y)$. -/
noncomputable def schurerKantorovichOp (m q : ℕ) (lam rho : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ range (m + q + 1),
    alphaSchurerBasis m q i lam y *
      ∫ t in (0 : ℝ)..1, f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))

/-- Definitional equation for `schurerKantorovichOp`. -/
lemma schurerKantorovichOp_def (m q : ℕ) (lam rho : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    schurerKantorovichOp m q lam rho f y =
      ∑ i ∈ range (m + q + 1),
        alphaSchurerBasis m q i lam y *
          ∫ t in (0 : ℝ)..1, f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1)) := by
  unfold schurerKantorovichOp; rfl

/-- Every sampling node $(i + t^\rho) / (m + 1)$ lies in $[0, 1 + q]$ for $i \le m + q$,
$t \in [0, 1]$, and $\rho > 0$. -/
theorem kantorovichNode_mem_Icc {m q i : ℕ} (hi : i ≤ m + q) {rho t : ℝ} (hrho : 0 < rho)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((i : ℝ) + t ^ rho) / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) (1 + (q : ℝ)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have htpow_nonneg : 0 ≤ t ^ rho := Real.rpow_nonneg ht.1 rho
  have htpow_le_one : t ^ rho ≤ 1 := Real.rpow_le_one ht.1 ht.2 hrho.le
  refine ⟨div_nonneg (by positivity) hm1.le, (div_le_iff₀ hm1).mpr ?_⟩
  have hi_cast : (i : ℝ) ≤ (m : ℝ) + (q : ℝ) := by exact_mod_cast hi
  have hmq : 0 ≤ (m : ℝ) * (q : ℝ) := by positivity
  nlinarith

/-- Continuity of the sampled integrand $t \mapsto f((i + t^\rho)/(m + 1))$ on $[0, 1]$ for
$f \in C([0, 1 + q], \mathbb{R})$. -/
theorem continuousOn_kantorovichIntegrand (m q i : ℕ) {rho : ℝ} (hrho : 0 < rho)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) :
    ContinuousOn
      (fun t : ℝ ↦
        f (Set.projIcc (0 : ℝ) (1 + (q : ℝ)) (by positivity)
          (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))))
      (Set.Icc (0 : ℝ) 1) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ rho) (Set.Icc (0 : ℝ) 1) := fun t _ ↦
    (Real.continuousAt_rpow_const t rho (Or.inr hrho.le)).continuousWithinAt
  have harg : ContinuousOn (fun t : ℝ ↦ ((i : ℝ) + t ^ rho) / ((m : ℝ) + 1)) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.add hpow).div_const _
  exact f.continuous.comp_continuousOn (continuous_projIcc.comp_continuousOn harg)

/-- Congruence of `schurerKantorovichOp` when two functions agree on $[0, 1 + q]$. -/
theorem schurerKantorovichOp_congr_on {m q : ℕ} {lam rho : ℝ} (hrho : 0 < rho)
    {f g : ℝ → ℝ} (hfg : ∀ x ∈ Set.Icc (0 : ℝ) (1 + (q : ℝ)), f x = g x) (y : ℝ) :
    schurerKantorovichOp m q lam rho f y = schurerKantorovichOp m q lam rho g y := by
  rw [schurerKantorovichOp_def, schurerKantorovichOp_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ m + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact hfg _ (kantorovichNode_mem_Icc hi' hrho ht)

/-- Canonical `PositiveLinearMap` bundling of $K_{m,q,\lambda}^\rho$ acting from
$C([0, 1 + q], \mathbb{R})$ into $C([0, 1], \mathbb{R})$ for $\lambda \in [0, 1]$ and $\rho > 0$. -/
noncomputable def schurerKantorovichPosMap (m q : ℕ) (lam rho : ℝ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho) :
    C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ) →ₚ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  let ext (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) : ℝ → ℝ :=
    fun t ↦ f (Set.projIcc (0 : ℝ) (1 + (q : ℝ)) (by positivity) t)
  { toFun := fun f ↦
      ⟨fun y ↦ schurerKantorovichOp m q lam rho (ext f) (y : ℝ), by
        have hcont : Continuous (fun y : ℝ ↦ schurerKantorovichOp m q lam rho (ext f) y) := by
          unfold schurerKantorovichOp
          have hterm : ∀ i, Continuous (fun y : ℝ ↦ alphaSchurerBasis m q i lam y *
              ∫ t in (0 : ℝ)..1, ext f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) := fun i ↦
            (continuous_alphaSchurerBasis m q i lam).mul continuous_const
          fun_prop
        exact hcont.comp continuous_subtype_val⟩
    map_add' := fun f g ↦ by
      ext y
      simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, schurerKantorovichOp_def]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfI : IntervalIntegrable
          (fun t ↦ ext f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) volume 0 1 :=
        (continuousOn_kantorovichIntegrand m q i hrho f).intervalIntegrable_of_Icc zero_le_one
      have hgI : IntervalIntegrable
          (fun t ↦ ext g (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) volume 0 1 :=
        (continuousOn_kantorovichIntegrand m q i hrho g).intervalIntegrable_of_Icc zero_le_one
      have hadd :
          (fun t ↦ ext (f + g) (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) =
          (fun t ↦ ext f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1)) +
            ext g (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) := rfl
      rw [hadd, intervalIntegral.integral_add hfI hgI, mul_add]
    map_smul' := fun c f ↦ by
      ext y
      simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul,
        schurerKantorovichOp_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsmul :
          (fun t ↦ ext (c • f) (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) =
          (fun t ↦ c * ext f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) := rfl
      rw [hsmul, intervalIntegral.integral_const_mul]
      ring
    monotone' := fun f g hfg y ↦ by
      simp only [schurerKantorovichOp_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfI : IntervalIntegrable
          (fun t ↦ ext f (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) volume 0 1 :=
        (continuousOn_kantorovichIntegrand m q i hrho f).intervalIntegrable_of_Icc zero_le_one
      have hgI : IntervalIntegrable
          (fun t ↦ ext g (((i : ℝ) + t ^ rho) / ((m : ℝ) + 1))) volume 0 1 :=
        (continuousOn_kantorovichIntegrand m q i hrho g).intervalIntegrable_of_Icc zero_le_one
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on zero_le_one hfI hgI fun t _ ↦ hfg _)
        (alphaSchurerBasis_nonneg m q i hlam y.2) }

/-- Pointwise evaluation of `schurerKantorovichPosMap` in terms of `schurerKantorovichOp`. -/
@[simp]
theorem schurerKantorovichPosMap_apply (m q : ℕ) (lam rho : ℝ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (f : C(Set.Icc (0 : ℝ) (1 + (q : ℝ)), ℝ)) (y : Set.Icc (0 : ℝ) 1) :
    schurerKantorovichPosMap m q lam rho hlam hrho f y =
      schurerKantorovichOp m q lam rho
        (fun t ↦ f (Set.projIcc (0 : ℝ) (1 + (q : ℝ)) (by positivity) t)) (y : ℝ) := by
  unfold schurerKantorovichPosMap; rfl

/-- Evaluation of `schurerKantorovichPosMap` on the restriction of a global continuous function
`g : C(ℝ, ℝ)` agrees with `schurerKantorovichOp` applied directly to `g`. -/
theorem schurerKantorovichPosMap_restrict (m q : ℕ) (lam rho : ℝ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 < rho)
    (g : C(ℝ, ℝ)) (y : Set.Icc (0 : ℝ) 1) :
    schurerKantorovichPosMap m q lam rho hlam hrho
        (g.restrict (Set.Icc (0 : ℝ) (1 + (q : ℝ)))) y =
      schurerKantorovichOp m q lam rho g (y : ℝ) := by
  rw [schurerKantorovichPosMap_apply]
  refine schurerKantorovichOp_congr_on hrho (fun x hx ↦ ?_) (y : ℝ)
  simp [ContinuousMap.restrict_apply, Set.projIcc_of_mem (by positivity : (0 : ℝ) ≤ 1 + (q : ℝ)) hx]

/-! ### Bivariate Operator -/

/-- Bivariate blending-type Kantorovich $\alpha$-Schurer operator
$K_{m_1,m_2,q_1,q_2}^{\rho,\lambda_1,\lambda_2}(f; y_1, y_2)$. -/
noncomputable def bivariateSchurerKantorovichOp
    (m₁ m₂ q₁ q₂ : ℕ) (lam₁ lam₂ rho : ℝ) (f : ℝ × ℝ → ℝ) (y₁ y₂ : ℝ) : ℝ :=
  ∑ i₁ ∈ range (m₁ + q₁ + 1),
    alphaSchurerBasis m₁ q₁ i₁ lam₁ y₁ *
      ∑ i₂ ∈ range (m₂ + q₂ + 1),
        alphaSchurerBasis m₂ q₂ i₂ lam₂ y₂ *
          ∫ t₂ in (0 : ℝ)..1,
            ∫ t₁ in (0 : ℝ)..1,
              f (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1),
                ((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1))

/-- Definitional equation for `bivariateSchurerKantorovichOp`. -/
lemma bivariateSchurerKantorovichOp_def
    (m₁ m₂ q₁ q₂ : ℕ) (lam₁ lam₂ rho : ℝ) (f : ℝ × ℝ → ℝ) (y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho f y₁ y₂ =
      ∑ i₁ ∈ range (m₁ + q₁ + 1),
        alphaSchurerBasis m₁ q₁ i₁ lam₁ y₁ *
          ∑ i₂ ∈ range (m₂ + q₂ + 1),
            alphaSchurerBasis m₂ q₂ i₂ lam₂ y₂ *
              ∫ t₂ in (0 : ℝ)..1,
                ∫ t₁ in (0 : ℝ)..1,
                  f (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1),
                    ((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1)) := by
  unfold bivariateSchurerKantorovichOp; rfl

/-- Congruence of `bivariateSchurerKantorovichOp` when two functions agree on
$[0, 1 + q_1] \times [0, 1 + q_2]$. -/
theorem bivariateSchurerKantorovichOp_congr_on
    {m₁ m₂ q₁ q₂ : ℕ} {lam₁ lam₂ rho : ℝ} (hrho : 0 < rho)
    {f g : ℝ × ℝ → ℝ}
    (hfg : ∀ p ∈ Set.Icc (0 : ℝ) (1 + (q₁ : ℝ)) ×ˢ Set.Icc (0 : ℝ) (1 + (q₂ : ℝ)), f p = g p)
    (y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho f y₁ y₂ =
      bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho g y₁ y₂ := by
  rw [bivariateSchurerKantorovichOp_def, bivariateSchurerKantorovichOp_def]
  refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
  have hi₁' : i₁ ≤ m₁ + q₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
  congr 1
  refine Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
  have hi₂' : i₂ ≤ m₂ + q₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
  congr 1
  refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht₂
  refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht₁
  exact hfg _ ⟨kantorovichNode_mem_Icc hi₁' hrho ht₁, kantorovichNode_mem_Icc hi₂' hrho ht₂⟩

/-- Tensor-product factorization of `bivariateSchurerKantorovichOp` on separable functions
$f(t_1, t_2) = f_1(t_1) f_2(t_2)$. -/
theorem bivariateSchurerKantorovichOp_mul_sep
    (m₁ m₂ q₁ q₂ : ℕ) (lam₁ lam₂ rho : ℝ) (f₁ f₂ : ℝ → ℝ) (y₁ y₂ : ℝ) :
    bivariateSchurerKantorovichOp m₁ m₂ q₁ q₂ lam₁ lam₂ rho (fun p ↦ f₁ p.1 * f₂ p.2) y₁ y₂ =
      schurerKantorovichOp m₁ q₁ lam₁ rho f₁ y₁ *
        schurerKantorovichOp m₂ q₂ lam₂ rho f₂ y₂ := by
  rw [bivariateSchurerKantorovichOp_def, schurerKantorovichOp_def, schurerKantorovichOp_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have hinner : ∀ (i₂ : ℕ) (t₂ : ℝ),
      (∫ t₁ in (0 : ℝ)..1,
        f₁ (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1)) *
          f₂ (((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1))) =
      (∫ t₁ in (0 : ℝ)..1, f₁ (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1))) *
        f₂ (((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1)) := fun i₂ t₂ ↦
    intervalIntegral.integral_mul_const _ _
  calc
    alphaSchurerBasis m₁ q₁ i₁ lam₁ y₁ *
        ∑ i₂ ∈ range (m₂ + q₂ + 1),
          alphaSchurerBasis m₂ q₂ i₂ lam₂ y₂ *
            ∫ t₂ in (0 : ℝ)..1,
              ∫ t₁ in (0 : ℝ)..1,
                f₁ (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1)) *
                  f₂ (((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1))
        = alphaSchurerBasis m₁ q₁ i₁ lam₁ y₁ *
            ∑ i₂ ∈ range (m₂ + q₂ + 1),
              (∫ t₁ in (0 : ℝ)..1, f₁ (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1))) *
                (alphaSchurerBasis m₂ q₂ i₂ lam₂ y₂ *
                  ∫ t₂ in (0 : ℝ)..1, f₂ (((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1))) := by
          congr 1
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          simp_rw [hinner i₂, intervalIntegral.integral_const_mul]
          ring
    _ = alphaSchurerBasis m₁ q₁ i₁ lam₁ y₁ *
          (∫ t₁ in (0 : ℝ)..1, f₁ (((i₁ : ℝ) + t₁ ^ rho) / ((m₁ : ℝ) + 1))) *
          ∑ i₂ ∈ range (m₂ + q₂ + 1),
            alphaSchurerBasis m₂ q₂ i₂ lam₂ y₂ *
              ∫ t₂ in (0 : ℝ)..1, f₂ (((i₂ : ℝ) + t₂ ^ rho) / ((m₂ : ℝ) + 1)) := by
          rw [← Finset.mul_sum, mul_assoc]

end Papers.arxiv_2208_12740
