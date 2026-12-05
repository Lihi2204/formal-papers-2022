module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.ShiftOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Al--Salam--Chihara Polynomial Realization

Formalization of Proposition 2 (--, Eqs. (266)--(290)) of
El Moize, Mouayn, and Ahbli (`arXiv:2212.13601v1`):

1. **Al--Salam--Chihara polynomials (`alSalamChiharaTrig`, `alSalamChihara`)**: definition of
   $Q_n(\xi; a, b \mid q)$ via ${}_3\phi_2$, cosine invariance, and symmetric specialization
   $b = -a$ (`alSalamChiharaPolySum`).
2. **Three-term recurrence and Proposition 2 (`alSalamChiharaPolySum_succ_succ`,
   `monicPolyRealization`, `polyBasis`, `polyBasis_three_term_recurrence`,
   `polyBasis_eq_alSalamChihara`)**: recurrence
   $x \varphi_{n+1}^{(q)}(x) = \sqrt{x_{n+1}^{q,\alpha}}\,\varphi_n^{(q)}(x) +
   \sqrt{x_{n+2}^{q,\alpha}}\,\varphi_{n+2}^{(q)}(x)$ and identification
   $\varphi_n^{(q)}(x) = ((-\alpha, q; q)_n)^{-1/2} Q_n(\frac{x\sqrt{1-q}}{2}; \sqrt{\alpha},
   -\sqrt{\alpha} \mid q)$.

## Main declarations

* `Papers.arxiv_2212_13601.alSalamChiharaTrig`, `Papers.arxiv_2212_13601.alSalamChihara`,
  `Papers.arxiv_2212_13601.alSalamChiharaPolySum`,
  `Papers.arxiv_2212_13601.alSalamChiharaPolySum_succ_succ`.
* `Papers.arxiv_2212_13601.monicPolyRealization`, `Papers.arxiv_2212_13601.polyBasis`,
  `Papers.arxiv_2212_13601.polyBasis_three_term_recurrence`,
  `Papers.arxiv_2212_13601.polyBasis_eq_alSalamChihara`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open scoped BigOperators

/-! ### Al--Salam--Chihara polynomials and Proposition 2 -/

section AlSalamChihara

/-- Trigonometric form of the Al--Salam--Chihara polynomials:
$Q_n(\cos\theta; a, b \mid q) = \frac{(ab; q)_n}{a^n}
{}_3\phi_2(q^{-n}, a e^{i\theta}, a e^{-i\theta}; a b, 0 \mid q; q)$. -/
noncomputable def alSalamChiharaTrig (n : ℕ) (θ : ℝ) (a b q : ℂ) : ℂ :=
  (TauCeti.qPochhammer (a * b) q n / a ^ n) *
    QCalculus.phi32 ((q ^ n)⁻¹) (a * Complex.exp ((θ : ℂ) * Complex.I))
      (a * Complex.exp (-((θ : ℂ) * Complex.I))) (a * b) 0 q q

/-- Al--Salam--Chihara polynomials $Q_n(\xi; a, b \mid q)$, parameterized by
$\xi = \cos\theta$ via $\theta = \arccos\xi$. -/
noncomputable def alSalamChihara (n : ℕ) (ξ : ℝ) (a b q : ℂ) : ℂ :=
  alSalamChiharaTrig n (Real.arccos ξ) a b q

private lemma exp_mul_I_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * (Real.cos θ : ℂ) := by
  rw [show -((θ : ℂ) * Complex.I) = (-θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

private lemma trig_factor_eq_poly (θ : ℝ) (a q : ℂ) (j : ℕ) :
    (1 - a * Complex.exp ((θ : ℂ) * Complex.I) * q ^ j) *
      (1 - a * Complex.exp (-((θ : ℂ) * Complex.I)) * q ^ j) =
      1 - 2 * a * (Real.cos θ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j) := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (1 - a * Complex.exp ((θ : ℂ) * Complex.I) * q ^ j) *
        (1 - a * Complex.exp (-((θ : ℂ) * Complex.I)) * q ^ j)
      = 1 - a * (Complex.exp ((θ : ℂ) * Complex.I) +
          Complex.exp (-((θ : ℂ) * Complex.I))) * q ^ j +
          a ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp (-((θ : ℂ) * Complex.I))) * q ^ (2 * j) := by
        rw [two_mul, pow_add]; ring
    _ = 1 - 2 * a * (Real.cos θ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j) := by
        rw [exp_mul_I_add_exp_neg_mul_I, hexp]; ring

private lemma qPochhammer_trig_pair (θ : ℝ) (a q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (a * Complex.exp ((θ : ℂ) * Complex.I)) q k *
      TauCeti.qPochhammer (a * Complex.exp (-((θ : ℂ) * Complex.I))) q k =
      ∏ j ∈ Finset.range k, (1 - 2 * a * (Real.cos θ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j)) := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ trig_factor_eq_poly θ a q j

theorem alSalamChiharaTrig_eq_of_cos_eq {θ₁ θ₂ : ℝ} (hcos : Real.cos θ₁ = Real.cos θ₂)
    (n : ℕ) (a b q : ℂ) :
    alSalamChiharaTrig n θ₁ a b q = alSalamChiharaTrig n θ₂ a b q := by
  rw [alSalamChiharaTrig, alSalamChiharaTrig, QCalculus.phi32_def, QCalculus.basicHypergeom_def,
    QCalculus.phi32_def, QCalculus.basicHypergeom_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [QCalculus.basicHypergeomTerm_def]
  have hprod : TauCeti.qPochhammer (a * Complex.exp ((θ₁ : ℂ) * Complex.I)) q k *
      TauCeti.qPochhammer (a * Complex.exp (-((θ₁ : ℂ) * Complex.I))) q k =
      TauCeti.qPochhammer (a * Complex.exp ((θ₂ : ℂ) * Complex.I)) q k *
        TauCeti.qPochhammer (a * Complex.exp (-((θ₂ : ℂ) * Complex.I))) q k := by
    rw [qPochhammer_trig_pair, qPochhammer_trig_pair, hcos]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [mul_assoc (TauCeti.qPochhammer ((q ^ n)⁻¹) q k), hprod, ← mul_assoc]

theorem alSalamChihara_cos (n : ℕ) (θ : ℝ) (a b q : ℂ) :
    alSalamChihara n (Real.cos θ) a b q = alSalamChiharaTrig n θ a b q :=
  alSalamChiharaTrig_eq_of_cos_eq (Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ))
    n a b q

theorem alSalamChiharaTrig_zero (θ : ℝ) (a b q : ℂ) :
    alSalamChiharaTrig 0 θ a b q = 1 := by
  rw [alSalamChiharaTrig, QCalculus.phi32_def, QCalculus.basicHypergeom_def, tsum_eq_single 0]
  · simp [QCalculus.basicHypergeomTerm_def]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    clear hk
    have h1 : TauCeti.qPochhammer (1 : ℂ) q (m + 1) = 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [TauCeti.qPochhammer_succ, ih, zero_mul]
    simp [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, h1]

theorem alSalamChihara_zero (ξ : ℝ) (a b q : ℂ) :
    alSalamChihara 0 ξ a b q = 1 :=
  alSalamChiharaTrig_zero _ a b q

/-- Polynomial-in-$\xi$ expansion of $Q_n(\xi; a, -a \mid q)$ valid for all $\xi \in \mathbb{R}$
and $a \ne 0$, independent of $\arccos\xi$. -/
noncomputable def alSalamChiharaPolySum (n : ℕ) (ξ : ℝ) (a q : ℂ) : ℂ :=
  (TauCeti.qPochhammer (-(a ^ 2)) q n / a ^ n) *
    ∑ k ∈ Finset.range (n + 1),
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q k *
        (∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-(a ^ 2)) q k)) * q ^ k

theorem alSalamChiharaTrig_symm_eq_polySum {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) (θ : ℝ) (a : ℂ) :
    alSalamChiharaTrig n θ a (-a) q = alSalamChiharaPolySum n (Real.cos θ) a q := by
  unfold alSalamChiharaTrig alSalamChiharaPolySum
  have hab : a * (-a) = -(a ^ 2) := by ring
  rw [hab, QCalculus.phi32_inv_pow_eq_sum_range hq0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [TauCeti.qPochhammer_zero_left, mul_one]
  rw [mul_assoc (TauCeti.qPochhammer ((q ^ n)⁻¹) q k), qPochhammer_trig_pair]

theorem alSalamChihara_symm_eq_polySum {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) {ξ : ℝ}
    (hξ1 : -1 ≤ ξ) (hξ2 : ξ ≤ 1) (a : ℂ) :
    alSalamChihara n ξ a (-a) q = alSalamChiharaPolySum n ξ a q := by
  rw [alSalamChihara, alSalamChiharaTrig_symm_eq_polySum hq0, Real.cos_arccos hξ1 hξ2]

private noncomputable def polySumCoeffTerm (n k : ℕ) (ξ : ℝ) (a q : ℂ) : ℂ :=
  a⁻¹ ^ n * TauCeti.qPochhammer (-(a ^ 2)) q n *
    ((-1 : ℂ) ^ k * q ^ (k.choose 2) * (q ^ (n * k))⁻¹ * q ^ k *
      (TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k) *
          TauCeti.qPochhammer (-(a ^ 2)) q k))) *
    (∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j)))

private lemma alSalamChiharaPolySum_eq_sum_coeff {q : ℂ} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    (n : ℕ) (ξ : ℝ) (a : ℂ) :
    alSalamChiharaPolySum n ξ a q =
      ∑ k ∈ Finset.range (n + 1), polySumCoeffTerm n k ξ a q := by
  have hqq : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      exact mul_ne_zero ih (by simpa [← pow_succ'] using hq m)
  unfold alSalamChiharaPolySum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [QCalculus.qPochhammer_inv_pow_eq hq0 hkn (hqq (n - k)), polySumCoeffTerm, inv_pow]
  field_simp [hqq k, hqq (n - k)]

private lemma choose_two_succ' (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma hB_penult_aux {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    (hab : ∀ m : ℕ, 1 + a ^ 2 * q ^ m ≠ 0) (n : ℕ) (ξ : ℝ) :
    polySumCoeffTerm (n + 2) (n + 1) ξ a q -
      ((1 + a ^ 2 * q ^ (2 * (n + 1))) / (a * q ^ (n + 1))) *
        polySumCoeffTerm (n + 1) (n + 1) ξ a q =
    -(a * q ^ n)⁻¹ * polySumCoeffTerm (n + 1) n ξ a q *
      (1 - 2 * a * (ξ : ℂ) * q ^ n + a ^ 2 * q ^ (2 * n)) := by
  have hqq : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      exact mul_ne_zero ih (by simpa [← pow_succ'] using hq m)
  have hpoch : ∀ m : ℕ, TauCeti.qPochhammer (-(a ^ 2)) q m ≠ 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      exact mul_ne_zero ih (by simpa [sub_eq_add_neg, neg_mul] using hab m)
  dsimp only [polySumCoeffTerm]
  have hW1 : (∏ j ∈ Finset.range (n + 1),
      (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) =
      (∏ j ∈ Finset.range n,
        (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
      (1 - 2 * a * (ξ : ℂ) * q ^ n + a ^ 2 * q ^ (2 * n)) :=
    Finset.prod_range_succ _ n
  rw [hW1, show n + 2 - (n + 1) = 1 by omega, show n + 1 - n = 1 by omega,
    Nat.sub_self, choose_two_succ']
  have hq_n2 : TauCeti.qPochhammer q q (n + 2) =
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ' q (n + 1),
      ← pow_succ' q n]
  have hq_n1 : TauCeti.qPochhammer q q (n + 1) =
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ' q n]
  have hp_n2 : TauCeti.qPochhammer (-(a ^ 2)) q (n + 2) =
      TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n) * (1 + a ^ 2 * q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]; ring
  have hp_n1 : TauCeti.qPochhammer (-(a ^ 2)) q (n + 1) =
      TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n) := by
    rw [TauCeti.qPochhammer_succ]; ring
  rw [hq_n2, hq_n1, hp_n2, hp_n1, TauCeti.qPochhammer_one, TauCeti.qPochhammer_zero]
  have hqpow_ne : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq0
  have hpow_neg : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by rw [pow_succ]; ring
  have hexp1 : q ^ ((n + 2) * (n + 1)) = q ^ ((n + 1) * n) * (q ^ (n + 2) * q ^ n) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hexp2 : q ^ ((n + 1) * (n + 1)) = q ^ ((n + 1) * n) * q ^ (n + 1) := by
    rw [← pow_add]; congr 1
  rw [pow_add a⁻¹ n 2, pow_succ a⁻¹ n, hpow_neg, pow_add q (n.choose 2) n,
    hexp1, hexp2]
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = a⁻¹ ^ n * TauCeti.qPochhammer (-(a ^ 2)) q n *
    ((-1 : ℂ) ^ n * q ^ n.choose 2 * (q ^ ((n + 1) * n))⁻¹ * q ^ n *
      (1 / TauCeti.qPochhammer (-(a ^ 2)) q n)) *
    ((∏ j ∈ Finset.range n, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
      (1 - 2 * a * (ξ : ℂ) * q ^ n + a ^ 2 * q ^ (2 * n))) := ⟨_, rfl⟩
  have hqn_cancel : q ^ n * (q ^ (n + 2) * q ^ n)⁻¹ = (q ^ (n + 2))⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm (q ^ n), mul_assoc,
      mul_inv_cancel₀ (hqpow_ne n), mul_one]
  have hq1_simp :
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) /
        (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q) * (1 + a ^ 2 * q ^ n)) =
      (1 - q ^ (n + 2)) / ((1 - q) * (1 + a ^ 2 * q ^ n)) := by
    calc _ = ((TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) * (1 - q ^ (n + 2))) /
            ((TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) *
              ((1 - q) * (1 + a ^ 2 * q ^ n))) := by
          ring
      _ = _ := mul_div_mul_left _ _ (mul_ne_zero (hqq n) (hq n))
  have hq2_simp :
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
        (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * 1 * (1 + a ^ 2 * q ^ n)) =
      1 / (1 + a ^ 2 * q ^ n) := by
    calc _ = ((TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) * 1) /
            ((TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))) * (1 + a ^ 2 * q ^ n)) := by
          ring
      _ = _ := mul_div_mul_left _ _ (mul_ne_zero (hqq n) (hq n))
  have hq3_simp :
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
        (TauCeti.qPochhammer q q n * (1 - q)) =
      (1 - q ^ (n + 1)) / (1 - q) :=
    mul_div_mul_left _ _ (hqq n)
  have hp1 : a⁻¹ ^ n * a⁻¹ ^ 2 *
        (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n) *
          (1 + a ^ 2 * q ^ (n + 1))) *
        (-((-1 : ℂ) ^ n) * (q ^ n.choose 2 * q ^ n) *
          (q ^ ((n + 1) * n) * (q ^ (n + 2) * q ^ n))⁻¹ * q ^ (n + 1) *
          (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) /
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q) *
              (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n))))) *
        ((∏ j ∈ Finset.range n, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
          (1 - 2 * a * (ξ : ℂ) * q ^ n + a ^ 2 * q ^ (2 * n))) =
      D * (-(a⁻¹ ^ 2 * (1 + a ^ 2 * q ^ n) * (1 + a ^ 2 * q ^ (n + 1)) *
        (q ^ (n + 2))⁻¹ * q * ((1 - q ^ (n + 2)) / ((1 - q) * (1 + a ^ 2 * q ^ n))))) := by
    calc _ = D * (-(a⁻¹ ^ 2 * (1 + a ^ 2 * q ^ n) * (1 + a ^ 2 * q ^ (n + 1)) *
            (q ^ n * (q ^ (n + 2) * q ^ n)⁻¹) * q *
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) /
              (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) *
                (1 - q) * (1 + a ^ 2 * q ^ n))))) := by
          rw [hD, pow_succ q n]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [hqn_cancel, hq1_simp]
  have hp2 : (1 + a ^ 2 * q ^ (2 * (n + 1))) / (a * q ^ (n + 1)) *
        (a⁻¹ ^ n * a⁻¹ * (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n)) *
          (-((-1 : ℂ) ^ n) * (q ^ n.choose 2 * q ^ n) *
            (q ^ ((n + 1) * n) * q ^ (n + 1))⁻¹ * q ^ (n + 1) *
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
              (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * 1 *
                (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n))))) *
          ((∏ j ∈ Finset.range n, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
            (1 - 2 * a * (ξ : ℂ) * q ^ n + a ^ 2 * q ^ (2 * n)))) =
      D * (-((1 + a ^ 2 * q ^ (2 * (n + 1))) / (a * q ^ (n + 1)) * a⁻¹ *
        (1 + a ^ 2 * q ^ n) * (1 / (1 + a ^ 2 * q ^ n)))) := by
    have hq_cancel : q ^ (n + 1) * (q ^ (n + 1))⁻¹ = 1 := mul_inv_cancel₀ (hqpow_ne (n + 1))
    calc _ = D * (-((1 + a ^ 2 * q ^ (2 * (n + 1))) / (a * q ^ (n + 1)) * a⁻¹ *
            (1 + a ^ 2 * q ^ n) * (q ^ (n + 1) * (q ^ (n + 1))⁻¹) *
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
              (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * 1 * (1 + a ^ 2 * q ^ n))))) := by
          rw [hD]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by rw [hq_cancel, mul_one, hq2_simp]
  have hdiv_split :
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
        (TauCeti.qPochhammer q q n * (1 - q) * TauCeti.qPochhammer (-(a ^ 2)) q n) =
      (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
        (TauCeti.qPochhammer q q n * (1 - q))) *
        (1 / TauCeti.qPochhammer (-(a ^ 2)) q n) := by
    rw [div_mul_eq_div_div, div_eq_mul_one_div]
  have hp3 : -(a * q ^ n)⁻¹ *
        (a⁻¹ ^ n * a⁻¹ * (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n)) *
          ((-1 : ℂ) ^ n * q ^ n.choose 2 * (q ^ ((n + 1) * n))⁻¹ * q ^ n *
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
              (TauCeti.qPochhammer q q n * (1 - q) * TauCeti.qPochhammer (-(a ^ 2)) q n))) *
          (∏ j ∈ Finset.range n, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j)))) *
        (1 - 2 * a * (ξ : ℂ) * q ^ n + a ^ 2 * q ^ (2 * n)) =
      D * (-(a * q ^ n)⁻¹ * a⁻¹ * (1 + a ^ 2 * q ^ n) *
        ((1 - q ^ (n + 1)) / (1 - q))) := by
    rw [hD, hdiv_split, hq3_simp]
    ring
  have h1q : 1 - q ≠ 0 := by simpa using hq 0
  rw [hp1, hp2, hp3, ← mul_sub]
  congr 1
  rw [pow_succ q (n + 1), pow_succ q n, show 2 * (n + 1) = 2 * n + 2 by omega,
    pow_add q (2 * n) 2]
  field_simp [ha, hq0, h1q, hab n, hqpow_ne n]
  ring

/-- Three-term recurrence for the symmetric Al--Salam--Chihara polynomials
$Q_n(\xi; a, -a \mid q)$:
$Q_{n+2}(\xi; a, -a \mid q) = 2\xi Q_{n+1}(\xi; a, -a \mid q) -
(1 - q^{n+1})(1 + a^2 q^n) Q_n(\xi; a, -a \mid q)$. -/
theorem alSalamChiharaPolySum_succ_succ {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (hab : ∀ m : ℕ, 1 + a ^ 2 * q ^ m ≠ 0)
    (n : ℕ) (ξ : ℝ) :
    alSalamChiharaPolySum (n + 2) ξ a q =
      2 * (ξ : ℂ) * alSalamChiharaPolySum (n + 1) ξ a q -
        (1 - q ^ (n + 1)) * (1 + a ^ 2 * q ^ n) * alSalamChiharaPolySum n ξ a q := by
  have hqq : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      exact mul_ne_zero ih (by simpa [← pow_succ'] using hq m)
  have hpoch : ∀ m : ℕ, TauCeti.qPochhammer (-(a ^ 2)) q m ≠ 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      exact mul_ne_zero ih (by simpa [sub_neg_eq_add] using hab m)
  rw [alSalamChiharaPolySum_eq_sum_coeff hq0 hq (n + 2),
    alSalamChiharaPolySum_eq_sum_coeff hq0 hq (n + 1),
    alSalamChiharaPolySum_eq_sum_coeff hq0 hq n]
  let W : ℕ → ℂ := fun k ↦
    ∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))
  have hW_step : ∀ k : ℕ,
      2 * (ξ : ℂ) * W k =
        ((1 + a ^ 2 * q ^ (2 * k)) * W k - W (k + 1)) / (a * q ^ k) := by
    intro k
    have hWk1 : W (k + 1) = W k * (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)) :=
      Finset.prod_range_succ _ k
    have hden : a * q ^ k ≠ 0 := mul_ne_zero ha (pow_ne_zero k hq0)
    rw [hWk1]
    field_simp [hden]
    ring
  have hmid : 2 * (ξ : ℂ) * (∑ k ∈ Finset.range (n + 2), polySumCoeffTerm (n + 1) k ξ a q) =
      (∑ k ∈ Finset.range (n + 2),
        ((1 + a ^ 2 * q ^ (2 * k)) / (a * q ^ k)) * polySumCoeffTerm (n + 1) k ξ a q) -
      (∑ k ∈ Finset.range (n + 2),
        (a * q ^ k)⁻¹ * polySumCoeffTerm (n + 1) k ξ a q *
          (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hden : a * q ^ k ≠ 0 := mul_ne_zero ha (pow_ne_zero k hq0)
    dsimp only [polySumCoeffTerm]
    change 2 * (ξ : ℂ) * (_ * W k) = _ * (_ * W k) - _ * (_ * W k) * _
    have hW1 : W (k + 1) = W k * (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)) :=
      Finset.prod_range_succ _ k
    have hs := hW_step k
    rw [hW1] at hs
    calc 2 * (ξ : ℂ) *
          (a⁻¹ ^ (n + 1) * TauCeti.qPochhammer (-(a ^ 2)) q (n + 1) *
            ((-1 : ℂ) ^ k * q ^ k.choose 2 * (q ^ ((n + 1) * k))⁻¹ * q ^ k *
              (TauCeti.qPochhammer q q (n + 1) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n + 1 - k) *
                  TauCeti.qPochhammer (-(a ^ 2)) q k))) * W k)
        = (a⁻¹ ^ (n + 1) * TauCeti.qPochhammer (-(a ^ 2)) q (n + 1) *
            ((-1 : ℂ) ^ k * q ^ k.choose 2 * (q ^ ((n + 1) * k))⁻¹ * q ^ k *
              (TauCeti.qPochhammer q q (n + 1) /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n + 1 - k) *
                  TauCeti.qPochhammer (-(a ^ 2)) q k)))) * (2 * (ξ : ℂ) * W k) := by ring
      _ = _ := by rw [hs]; field_simp [hden]
  rw [hmid]
  let A : ℕ → ℂ := fun k ↦
    polySumCoeffTerm (n + 2) k ξ a q -
      ((1 + a ^ 2 * q ^ (2 * k)) / (a * q ^ k)) * polySumCoeffTerm (n + 1) k ξ a q +
      (1 - q ^ (n + 1)) * (1 + a ^ 2 * q ^ n) * polySumCoeffTerm n k ξ a q
  let B : ℕ → ℂ := fun k ↦
    -(a * q ^ k)⁻¹ * polySumCoeffTerm (n + 1) k ξ a q *
      (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k))
  have hrel : ∀ k ∈ Finset.range n, A (k + 1) = B k := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    dsimp only [A, B, polySumCoeffTerm]
    have hW1 : (∏ j ∈ Finset.range (k + 1),
        (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) =
        (∏ j ∈ Finset.range k,
          (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
        (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)) :=
      Finset.prod_range_succ _ k
    rw [hW1]
    have hsub1 : n + 2 - (k + 1) = n + 1 - k := by omega
    have hsub2 : n + 1 - (k + 1) = n - k := by omega
    rw [hsub1, hsub2, choose_two_succ']
    have hq_n1k : TauCeti.qPochhammer q q (n + 1 - k) =
        TauCeti.qPochhammer q q (n - k) * (1 - q ^ (n + 1 - k)) := by
      have heq : n + 1 - k = (n - k) + 1 := by omega
      rw [heq, TauCeti.qPochhammer_succ, ← pow_succ' q (n - k)]
    have hq_n2 : TauCeti.qPochhammer q q (n + 2) =
        TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ' q (n + 1),
        ← pow_succ' q n]
    have hq_n1 : TauCeti.qPochhammer q q (n + 1) =
        TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ' q n]
    have hp_n2 : TauCeti.qPochhammer (-(a ^ 2)) q (n + 2) =
        TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n) * (1 + a ^ 2 * q ^ (n + 1)) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]; ring
    have hp_n1 : TauCeti.qPochhammer (-(a ^ 2)) q (n + 1) =
        TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n) := by
      rw [TauCeti.qPochhammer_succ]; ring
    have hq_k1 : TauCeti.qPochhammer q q (k + 1) =
        TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ' q k]
    have hp_k1 : TauCeti.qPochhammer (-(a ^ 2)) q (k + 1) =
        TauCeti.qPochhammer (-(a ^ 2)) q k * (1 + a ^ 2 * q ^ k) := by
      rw [TauCeti.qPochhammer_succ]; ring
    rw [hq_n1k, hq_n2, hq_n1, hp_n2, hp_n1, hq_k1, hp_k1]
    have h1 : 1 - q ^ (k + 1) ≠ 0 := hq k
    have h2 : 1 + a ^ 2 * q ^ k ≠ 0 := hab k
    have h3 : 1 - q ^ (n + 1 - k) ≠ 0 := by
      have heq : n + 1 - k = (n - k) + 1 := by omega
      rw [heq]; exact hq (n - k)
    have hqpow_ne : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq0
    have hpow_a1 : a⁻¹ ^ (n + 2) = a⁻¹ ^ n * a⁻¹ ^ 2 := by rw [pow_add]
    have hpow_a2 : a⁻¹ ^ (n + 1) = a⁻¹ ^ n * a⁻¹ := by rw [pow_succ]
    have hpow_neg : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ]; ring
    have hpow_q1 : q ^ (k.choose 2 + k) = q ^ k.choose 2 * q ^ k := by rw [pow_add]
    have hexp1 : q ^ ((n + 2) * (k + 1)) = q ^ ((n + 1) * k) * (q ^ (n + 2) * q ^ k) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hexp2 : q ^ ((n + 1) * (k + 1)) = q ^ ((n + 1) * k) * q ^ (n + 1) := by
      rw [← pow_add]; congr 1
    have hexp3 : q ^ (n * (k + 1)) = q ^ ((n + 1) * k) * q ^ n * (q ^ k)⁻¹ := by
      have hpos : q ^ (n * (k + 1)) * q ^ k = q ^ ((n + 1) * k) * q ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [← hpos]; field_simp [hqpow_ne k]
    rw [hpow_a1, hpow_a2, hpow_neg, hpow_q1, hexp1, hexp2, hexp3]
    set C : ℂ := a⁻¹ ^ n * TauCeti.qPochhammer (-(a ^ 2)) q n *
      ((-1 : ℂ) ^ k * q ^ k.choose 2 * (q ^ ((n + 1) * k))⁻¹ * q ^ k *
        (TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k) *
            TauCeti.qPochhammer (-(a ^ 2)) q k))) *
      ((∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
        (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)))
    have hterm1 : a⁻¹ ^ n * a⁻¹ ^ 2 *
          (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n) *
            (1 + a ^ 2 * q ^ (n + 1))) *
          (-((-1 : ℂ) ^ k) * (q ^ k.choose 2 * q ^ k) *
            (q ^ ((n + 1) * k) * (q ^ (n + 2) * q ^ k))⁻¹ * (q ^ k * q) *
            (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) /
              (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) *
                (TauCeti.qPochhammer q q (n - k) * (1 - q ^ (n + 1 - k))) *
                (TauCeti.qPochhammer (-(a ^ 2)) q k * (1 + a ^ 2 * q ^ k))))) *
          ((∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
            (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k))) =
        C * (-(a⁻¹ ^ 2 * (1 + a ^ 2 * q ^ n) * (1 + a ^ 2 * q ^ (n + 1)) *
          (q ^ (n + 2) * q ^ k)⁻¹ * q ^ k * q *
          ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) /
            ((1 - q ^ (k + 1)) * (1 - q ^ (n + 1 - k)) * (1 + a ^ 2 * q ^ k))))) := by
      dsimp only [C]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hterm2 : (1 + a ^ 2 * q ^ (2 * (k + 1))) / (a * (q ^ k * q)) *
          (a⁻¹ ^ n * a⁻¹ * (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n)) *
            (-((-1 : ℂ) ^ k) * (q ^ k.choose 2 * q ^ k) *
              (q ^ ((n + 1) * k) * q ^ (n + 1))⁻¹ * (q ^ k * q) *
              (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
                (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) *
                  TauCeti.qPochhammer q q (n - k) *
                  (TauCeti.qPochhammer (-(a ^ 2)) q k * (1 + a ^ 2 * q ^ k))))) *
            ((∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
              (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)))) =
        C * (-((1 + a ^ 2 * q ^ (2 * (k + 1))) / (a * (q ^ k * q)) * a⁻¹ *
          (1 + a ^ 2 * q ^ n) * (q ^ (n + 1))⁻¹ * q ^ k * q *
          ((1 - q ^ (n + 1)) / ((1 - q ^ (k + 1)) * (1 + a ^ 2 * q ^ k))))) := by
      dsimp only [C]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hterm3 : (1 - q ^ (n + 1)) * (1 + a ^ 2 * q ^ n) *
          (a⁻¹ ^ n * TauCeti.qPochhammer (-(a ^ 2)) q n *
            (-((-1 : ℂ) ^ k) * (q ^ k.choose 2 * q ^ k) *
              (q ^ ((n + 1) * k) * q ^ n * (q ^ k)⁻¹)⁻¹ * (q ^ k * q) *
              (TauCeti.qPochhammer q q n /
                (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) *
                  TauCeti.qPochhammer q q (n - (k + 1)) *
                  (TauCeti.qPochhammer (-(a ^ 2)) q k * (1 + a ^ 2 * q ^ k))))) *
            ((∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
              (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)))) =
        C * (-((1 - q ^ (n + 1)) * (1 + a ^ 2 * q ^ n) *
          (q ^ n * (q ^ k)⁻¹)⁻¹ * q ^ k * q * (1 - q ^ (n - k)) /
            ((1 - q ^ (k + 1)) * (1 + a ^ 2 * q ^ k)))) := by
      have hq_nk : TauCeti.qPochhammer q q (n - k) =
          TauCeti.qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) := by
        have heq : n - k = (n - (k + 1)) + 1 := by omega
        rw [heq, TauCeti.qPochhammer_succ, ← pow_succ' q (n - (k + 1)), ← heq]
      dsimp only [C]; rw [hq_nk]; simp only [div_eq_mul_inv, mul_inv, inv_inv]
      have hqqk : TauCeti.qPochhammer q q k ≠ 0 := hqq k
      have hqqnk : TauCeti.qPochhammer q q (n - (k + 1)) ≠ 0 := hqq (n - (k + 1))
      have hpk : TauCeti.qPochhammer (-(a ^ 2)) q k ≠ 0 := hpoch k
      have h1nk : 1 - q ^ (n - k) ≠ 0 := by
        have heq : n - k = (n - (k + 1)) + 1 := by omega
        rw [heq]; exact hq (n - (k + 1))
      field_simp [hqqk, hqqnk, hpk, h1, h2, h1nk, hqpow_ne n, hqpow_ne k, hqpow_ne (n * k)]
    have hterm4 : -(a * q ^ k)⁻¹ *
          (a⁻¹ ^ n * a⁻¹ * (TauCeti.qPochhammer (-(a ^ 2)) q n * (1 + a ^ 2 * q ^ n)) *
            ((-1 : ℂ) ^ k * q ^ k.choose 2 * (q ^ ((n + 1) * k))⁻¹ * q ^ k *
              (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) /
                (TauCeti.qPochhammer q q k *
                  (TauCeti.qPochhammer q q (n - k) * (1 - q ^ (n + 1 - k))) *
                  TauCeti.qPochhammer (-(a ^ 2)) q k))) *
            (∏ j ∈ Finset.range k, (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j)))) *
          (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k)) =
        C * (-(a * q ^ k)⁻¹ * a⁻¹ * (1 + a ^ 2 * q ^ n) *
          ((1 - q ^ (n + 1)) / (1 - q ^ (n + 1 - k)))) := by
      dsimp only [C]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [← pow_succ q k] at hterm1 hterm2 hterm3
    rw [hterm1, hterm2, hterm3, hterm4, ← mul_sub, ← mul_add]
    congr 1
    have hnk_inv : q ^ (n + 1 - k) = q ^ n * q * (q ^ k)⁻¹ := by
      have hpow_nk : q ^ (n + 1 - k) * q ^ k = q ^ n * q := by
        rw [← pow_add, show n + 1 - k + k = n + 1 by omega, pow_succ]
      rw [← hpow_nk]; field_simp [hqpow_ne k]
    have hnk_inv' : q ^ (n - k) = q ^ n * (q ^ k)⁻¹ := by
      have hpow_nk' : q ^ (n - k) * q ^ k = q ^ n := by
        rw [← pow_add, show n - k + k = n by omega]
      rw [← hpow_nk']; field_simp [hqpow_ne k]
    have h1' : 1 - q * q ^ k ≠ 0 := by simpa [← pow_succ'] using hq k
    have hsub_ne : q ^ k - q ^ n * q ≠ 0 := by
      have hmul : q ^ k - q ^ n * q = q ^ k * (1 - q ^ (n + 1 - k)) := by
        rw [hnk_inv]; field_simp [hqpow_ne k]
      rw [hmul]; exact mul_ne_zero (hqpow_ne k) h3
    rw [mul_inv, pow_succ q (n + 1), pow_succ q n, pow_succ q k,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add q (2 * k) 2, hnk_inv, hnk_inv']
    field_simp [ha, hq0, h1', h2, hsub_ne, hqpow_ne n, hqpow_ne k]
    ring
  have hA0 : A 0 = 0 := by
    dsimp only [A, polySumCoeffTerm]
    simp only [pow_zero, mul_one, mul_zero, Nat.sub_zero]
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, pow_succ a⁻¹ (n + 1), pow_succ a⁻¹ n]
    field_simp [ha, hqq (n + 2), hqq (n + 1), hqq n]
    ring
  have hB_penult : polySumCoeffTerm (n + 2) (n + 1) ξ a q -
      ((1 + a ^ 2 * q ^ (2 * (n + 1))) / (a * q ^ (n + 1))) *
        polySumCoeffTerm (n + 1) (n + 1) ξ a q = B n :=
    hB_penult_aux ha hq0 hq hab n ξ
  have hB_last : polySumCoeffTerm (n + 2) (n + 2) ξ a q = B (n + 1) := by
    dsimp only [B, polySumCoeffTerm]
    have hW1 : (∏ j ∈ Finset.range (n + 2),
        (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) =
        (∏ j ∈ Finset.range (n + 1),
          (1 - 2 * a * (ξ : ℂ) * q ^ j + a ^ 2 * q ^ (2 * j))) *
        (1 - 2 * a * (ξ : ℂ) * q ^ (n + 1) + a ^ 2 * q ^ (2 * (n + 1))) :=
      Finset.prod_range_succ _ (n + 1)
    rw [hW1, Nat.sub_self, Nat.sub_self, choose_two_succ']
    have hq_n2 : TauCeti.qPochhammer q q (n + 2) =
        TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 2)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ' q (n + 1)]
    have hp_n2 : TauCeti.qPochhammer (-(a ^ 2)) q (n + 2) =
        TauCeti.qPochhammer (-(a ^ 2)) q (n + 1) * (1 + a ^ 2 * q ^ (n + 1)) := by
      rw [TauCeti.qPochhammer_succ]; ring
    rw [hq_n2, hp_n2, TauCeti.qPochhammer_zero]
    have hqpow_ne : ∀ m : ℕ, q ^ m ≠ 0 := fun m ↦ pow_ne_zero m hq0
    have hexp1 : q ^ ((n + 2) * (n + 2)) =
        q ^ ((n + 1) * (n + 1)) * (q ^ (n + 2) * q ^ (n + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [pow_succ a⁻¹ (n + 1), pow_succ (-1 : ℂ) (n + 1), pow_add q ((n + 1).choose 2) (n + 1),
      hexp1]
    field_simp [ha, hq0, hq (n + 1), hab (n + 1), hqq (n + 1), hpoch (n + 1),
      hqpow_ne ((n + 1) * (n + 1)), hqpow_ne (n + 2), hqpow_ne (n + 1)]
  have hsum_rel : ∑ k ∈ Finset.range n, A (k + 1) = ∑ k ∈ Finset.range n, B k :=
    Finset.sum_congr rfl hrel
  have hS2 : (∑ k ∈ Finset.range (n + 3), polySumCoeffTerm (n + 2) k ξ a q) =
      polySumCoeffTerm (n + 2) 0 ξ a q +
        (∑ k ∈ Finset.range n, polySumCoeffTerm (n + 2) (k + 1) ξ a q) +
        polySumCoeffTerm (n + 2) (n + 1) ξ a q +
        polySumCoeffTerm (n + 2) (n + 2) ξ a q := by
    rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ' _ n]
    ring
  have hS1 : (∑ k ∈ Finset.range (n + 2),
        ((1 + a ^ 2 * q ^ (2 * k)) / (a * q ^ k)) * polySumCoeffTerm (n + 1) k ξ a q) =
      ((1 + a ^ 2 * q ^ (2 * 0)) / (a * q ^ 0)) * polySumCoeffTerm (n + 1) 0 ξ a q +
        (∑ k ∈ Finset.range n,
          ((1 + a ^ 2 * q ^ (2 * (k + 1))) / (a * q ^ (k + 1))) *
            polySumCoeffTerm (n + 1) (k + 1) ξ a q) +
        ((1 + a ^ 2 * q ^ (2 * (n + 1))) / (a * q ^ (n + 1))) *
          polySumCoeffTerm (n + 1) (n + 1) ξ a q := by
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    ring
  have hS0 : (∑ k ∈ Finset.range (n + 1), polySumCoeffTerm n k ξ a q) =
      polySumCoeffTerm n 0 ξ a q +
        ∑ k ∈ Finset.range n, polySumCoeffTerm n (k + 1) ξ a q := by
    rw [Finset.sum_range_succ' _ n]; ring
  have hBsum : (∑ k ∈ Finset.range (n + 2), B k) =
      (∑ k ∈ Finset.range n, B k) + B n + B (n + 1) := by
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n]
  have hA_split : (∑ k ∈ Finset.range n, A (k + 1)) =
      (∑ k ∈ Finset.range n, polySumCoeffTerm (n + 2) (k + 1) ξ a q) -
        (∑ k ∈ Finset.range n,
          ((1 + a ^ 2 * q ^ (2 * (k + 1))) / (a * q ^ (k + 1))) *
            polySumCoeffTerm (n + 1) (k + 1) ξ a q) +
        (1 - q ^ (n + 1)) * (1 + a ^ 2 * q ^ n) *
          (∑ k ∈ Finset.range n, polySumCoeffTerm n (k + 1) ξ a q) := by
    simp only [A, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnegB : (∑ k ∈ Finset.range (n + 2),
        (a * q ^ k)⁻¹ * polySumCoeffTerm (n + 1) k ξ a q *
          (1 - 2 * a * (ξ : ℂ) * q ^ k + a ^ 2 * q ^ (2 * k))) =
      -(∑ k ∈ Finset.range (n + 2), B k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [B]; ring
  rw [hS2, hS1, hS0, hnegB, hBsum]
  dsimp only [A] at hA0
  rw [hA_split] at hsum_rel
  linear_combination hA0 + hsum_rel + hB_penult + hB_last

theorem alSalamChiharaPolySum_zero (ξ : ℝ) (a q : ℂ) :
    alSalamChiharaPolySum 0 ξ a q = 1 := by
  simp [alSalamChiharaPolySum]

theorem alSalamChiharaPolySum_one {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hab : 1 + a ^ 2 ≠ 0) (ξ : ℝ) :
    alSalamChiharaPolySum 1 ξ a q = 2 * (ξ : ℂ) := by
  rw [alSalamChiharaPolySum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, TauCeti.qPochhammer_zero, div_one, Finset.range_zero,
    Finset.prod_empty, pow_one, TauCeti.qPochhammer_one, Finset.range_one, Finset.prod_singleton]
  have hq : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1q : 1 - q⁻¹ = -(1 - q) / q := by field_simp [hq0]; ring
  have hab' : 1 - -(a ^ 2) ≠ 0 := by simpa [sub_neg_eq_add] using hab
  rw [h1q]
  field_simp [ha, hq0, hq, hab']
  ring

/-- The polynomial realization $\{\varphi_n^{(q)}(x)\}_{n=0}^\infty$ of the Fock basis, defined
via the monic three-term recurrence
$x P_n(x) = P_{n+1}(x) + (1 + \alpha q^{n-1})[n]_q P_{n-1}(x)$ and normalized by
$\varphi_n^{(q)}(x) = (x_n^{q,\alpha}!)^{-1/2} P_n(x)$, which equals
$((-\alpha, q; q)_n)^{-1/2} Q_n(\frac{x\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \mid q)$. -/
noncomputable def monicPolyRealization (q α x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => x * monicPolyRealization q α x (n + 1) -
      qAlphaSeq q α (n + 1) * monicPolyRealization q α x n

/-- Normalized polynomial basis functions $\varphi_n^{(q)}(x)$. -/
noncomputable def polyBasis (q α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (qAlphaFactorial q α n))⁻¹ * monicPolyRealization q α x n

theorem polyBasis_def (q α : ℝ) (n : ℕ) (x : ℝ) :
    polyBasis q α n x =
      (Real.sqrt (qAlphaFactorial q α n))⁻¹ * monicPolyRealization q α x n := rfl

theorem monicPolyRealization_zero (q α x : ℝ) : monicPolyRealization q α x 0 = 1 := rfl
theorem monicPolyRealization_one (q α x : ℝ) : monicPolyRealization q α x 1 = x := rfl

theorem monicPolyRealization_succ_succ (q α x : ℝ) (n : ℕ) :
    monicPolyRealization q α x (n + 2) =
      x * monicPolyRealization q α x (n + 1) -
        qAlphaSeq q α (n + 1) * monicPolyRealization q α x n := rfl

/-- Identification of $P_n(x)$ with $(1 - q)^{-n/2} Q_n(\frac{x\sqrt{1-q}}{2}; a, -a \mid q)$
where $a^2 = \alpha$ (Eq. (288)). -/
theorem monicPolyRealization_eq_alSalamChihara {q α : ℝ} (h : IsValidParam q α)
    {a : ℂ} (ha0 : a ≠ 0) (ha2 : a ^ 2 = (α : ℂ)) (n : ℕ) (x : ℝ) :
    (monicPolyRealization q α x n : ℂ) =
      ((Real.sqrt (1 - q) : ℝ) : ℂ)⁻¹ ^ n *
        alSalamChiharaPolySum n (x * Real.sqrt (1 - q) / 2) a q := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_ne_zero
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast h.q_ne_one
  have h1q : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.one_sub_q_pos).ne'
  have hq_ne : ∀ m : ℕ, 1 - (q : ℂ) ^ (m + 1) ≠ 0 := by
    intro m hm
    have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ h.q_pos.le h.q_lt_one (Nat.succ_ne_zero m)
    have hr : (1 - q ^ (m + 1) : ℝ) = 0 := by exact_mod_cast hm
    linarith
  have hab_ne : ∀ m : ℕ, 1 + a ^ 2 * (q : ℂ) ^ m ≠ 0 := by
    intro m hm
    rw [ha2] at hm
    have hr : 1 + α * q ^ m = 0 := by exact_mod_cast hm
    linarith [h.one_add_alpha_mul_pow_pos m]
  have hab0 : 1 + a ^ 2 ≠ 0 := by simpa using hab_ne 0
  have hpair : ∀ m : ℕ,
      (monicPolyRealization q α x m : ℂ) =
        ((Real.sqrt (1 - q) : ℝ) : ℂ)⁻¹ ^ m *
          alSalamChiharaPolySum m (x * Real.sqrt (1 - q) / 2) a q ∧
      (monicPolyRealization q α x (m + 1) : ℂ) =
        ((Real.sqrt (1 - q) : ℝ) : ℂ)⁻¹ ^ (m + 1) *
          alSalamChiharaPolySum (m + 1) (x * Real.sqrt (1 - q) / 2) a q := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [monicPolyRealization_zero, alSalamChiharaPolySum_zero]
      · rw [monicPolyRealization_one, alSalamChiharaPolySum_one ha0 hq0 hq1 hab0]
        push_cast
        field_simp [h1q]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [monicPolyRealization_succ_succ,
        alSalamChiharaPolySum_succ_succ ha0 hq0 hq_ne hab_ne]
      push_cast
      rw [ih.1, ih.2, ha2]
      have hseq : (qAlphaSeq q α (m + 1) : ℂ) =
          (1 + (α : ℂ) * (q : ℂ) ^ m) * ((1 - (q : ℂ) ^ (m + 1)) / (1 - (q : ℂ))) := by
        rw [qAlphaSeq_succ, QCalculus.qInt_eq_one_sub_pow_div h.q_ne_one]
        push_cast; ring
      have hsq : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ 2 = 1 - (q : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt h.one_sub_q_pos.le]
        push_cast; ring
      have h2' : 1 + (α : ℂ) * (q : ℂ) ^ m ≠ 0 := by
        have := hab_ne m; rwa [ha2] at this
      have h3' : 1 - (q : ℂ) ^ (m + 1) ≠ 0 := hq_ne m
      rw [hseq, pow_succ' _ (m + 1), pow_succ' _ m]
      field_simp [h1q, Complex.ofReal_ne_zero.mpr h.one_sub_q_pos.ne', h2', h3']
      have hsq_elim : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ 2 *
          alSalamChiharaPolySum m (x * Real.sqrt (1 - q) / 2) a q =
          (1 - (q : ℂ)) * alSalamChiharaPolySum m (x * Real.sqrt (1 - q) / 2) a q := by
        rw [hsq]
      linear_combination (1 + (α : ℂ) * (q : ℂ) ^ m) * ((q : ℂ) ^ (m + 1) - 1) * hsq_elim
  exact (hpair n).1

/-- **Proposition 2 ( and Eq. (280))**:
For $0 < q < 1$ and $-1 < \alpha < q$, the normalized polynomials $\varphi_n^{(q)}(x)$ satisfy
$x \varphi_{n+1}^{(q)}(x) = \sqrt{x_{n+1}^{q,\alpha}}\,\varphi_n^{(q)}(x) +
\sqrt{x_{n+2}^{q,\alpha}}\,\varphi_{n+2}^{(q)}(x)$, and for $\alpha \ne 0$ and
$x \in [-2/\sqrt{1-q}, 2/\sqrt{1-q}]$ coincide with
$((-\alpha, q; q)_n)^{-1/2} Q_n(\frac{x\sqrt{1-q}}{2}; \sqrt{\alpha}, -\sqrt{\alpha} \mid q)$. -/
theorem polyBasis_three_term_recurrence {q α : ℝ} (h : IsValidParam q α) (n : ℕ) (x : ℝ) :
    x * polyBasis q α (n + 1) x =
      Real.sqrt (qAlphaSeq q α (n + 1)) * polyBasis q α n x +
        Real.sqrt (qAlphaSeq q α (n + 2)) * polyBasis q α (n + 2) x := by
  unfold polyBasis
  have h1 : 0 < qAlphaFactorial q α n := qAlphaFactorial_pos h n
  have h2 : 0 < qAlphaSeq q α (n + 1) := qAlphaSeq_pos h (n + 1)
  have h3 : 0 < qAlphaSeq q α (n + 2) := qAlphaSeq_pos h (n + 2)
  have hf1 : qAlphaFactorial q α (n + 1) = qAlphaFactorial q α n * qAlphaSeq q α (n + 1) :=
    qAlphaFactorial_succ q α n
  have hf2 : qAlphaFactorial q α (n + 2) =
      qAlphaFactorial q α n * qAlphaSeq q α (n + 1) * qAlphaSeq q α (n + 2) := by
    rw [qAlphaFactorial_succ, hf1]
  rw [hf1, hf2, Real.sqrt_mul h1.le, Real.sqrt_mul (mul_pos h1 h2).le,
    Real.sqrt_mul h1.le, monicPolyRealization_succ_succ]
  have hs1 : Real.sqrt (qAlphaFactorial q α n) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : Real.sqrt (qAlphaSeq q α (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have hs3 : Real.sqrt (qAlphaSeq q α (n + 2)) ≠ 0 := (Real.sqrt_pos.mpr h3).ne'
  have hsq2 : Real.sqrt (qAlphaSeq q α (n + 1)) ^ 2 = qAlphaSeq q α (n + 1) :=
    Real.sq_sqrt h2.le
  field_simp [hs1, hs2, hs3]
  rw [hsq2]
  ring

theorem polyBasis_eq_alSalamChihara {q α : ℝ} (h : IsValidParam q α) (hα : α ≠ 0)
    (n : ℕ) {x : ℝ} (hx : |x * Real.sqrt (1 - q) / 2| ≤ 1) :
    (polyBasis q α n x : ℂ) =
      (((Real.sqrt (TauCeti.qPochhammer (-α) q n * TauCeti.qPochhammer q q n) : ℝ) : ℂ))⁻¹ *
        alSalamChihara n (x * Real.sqrt (1 - q) / 2)
          ((α : ℂ) ^ (1 / 2 : ℂ)) (-((α : ℂ) ^ (1 / 2 : ℂ))) q := by
  have ha2 : ((α : ℂ) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = (α : ℂ) := by
    rw [← Complex.cpow_nat_mul]; norm_num
  have ha0 : (α : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at ha2
    exact hα (Complex.ofReal_eq_zero.mp ha2.symm)
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_ne_zero
  rw [polyBasis, Complex.ofReal_mul, Complex.ofReal_inv,
    monicPolyRealization_eq_alSalamChihara h ha0 ha2 n x,
    alSalamChihara_symm_eq_polySum hq0 n (neg_le_of_abs_le hx) (le_of_abs_le hx),
    qAlphaFactorial_def, QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have h1q : 0 < 1 - q := h.one_sub_q_pos
  have hpow : (1 - q) ^ n = (Real.sqrt (1 - q) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h1q.le]
  have hrew : TauCeti.qPochhammer (-α) q n * ((1 - q) ^ n * QAnalogue.qFactorial q n) =
      (Real.sqrt (1 - q) ^ n) ^ 2 * (TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n) := by
    rw [hpow]; ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n)]
  push_cast
  ring

end AlSalamChihara

end Papers.arxiv_2212_13601
