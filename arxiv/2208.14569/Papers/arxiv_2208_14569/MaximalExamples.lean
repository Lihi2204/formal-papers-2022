module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2208_14569.MaximalCodes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical Examples via Maximal Function Fields and Table III (`arXiv:2208.14569`)

Formalization of Subsection 5.3 (`Numerical examples`, compiled lines 760--842) of Shu Liu, Liming
Ma, Ting-Yi Wu, and Chaoping Xing, *A new construction of nonlinear codes via algebraic function
fields* (`arXiv:2208.14569v1`), in `namespace Papers.arxiv_2208_14569` under standard Lean axioms.

## Source correspondence

* Rational function field example (`\mathbb{F}_q(x)`, lines 763--774):
  `ratFunc_zetaPolynomial_and_effectiveDivisorCount`, `exists_code_ratFunc_example`,
  `ratFunc_size_gt_alphabetRestriction_of_log`, `ratFunc_ineq_counterexample_q2_d2`,
  `jmx21CodeSize`, `jmx21_size_gt_pow`, `jmx21_rate_tradeoff`,
  `ncard_constructionShellUnion_ratFunc_zero_one`, `ratFunc_zero_divisor_ne_jmx21_q2_s1`.
* Example 5.4 (`\label{ex:5.4}`, $y^3 + y = x^4$ over $\mathbb{F}_9$, lines 777--786) and Table III
  (`\label{table:3}`, lines 789--842): `ex5_4DivisorCount`, `ex5_4Bound`, `ex5_4MaxBound`,
  `ex5_4TableFormula`, `hermitian_nine_invariants`, `ex5_4_codes`, `ex5_4_table_three`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators
open Polynomial TauCeti Coding FunctionField TauCeti.AlgebraicGeometry

/-! ### 1. Rational function field example (`\mathbb{F}_q(x)`, lines 763--774) -/

/-- **$L$-polynomial and effective divisor counts of $\mathbb{F}_q(x)$** (lines 764--765). -/
theorem ratFunc_zetaPolynomial_and_effectiveDivisorCount {k : Type*} [Field k] [Finite k] :
    zetaPolynomial k (RatFunc k) = 1 ∧
      (∀ i : ℕ, (Nat.card k - 1) * Divisor.effectiveDivisorCount k (RatFunc k) i =
        Nat.card k ^ (i + 1) - 1) ∧
      (∀ i : ℕ, (Divisor.effectiveDivisorCount k (RatFunc k) i : ℝ) =
        ((Nat.card k : ℝ) ^ (i + 1) - 1) / ((Nat.card k : ℝ) - 1)) := by
  have hF := IsFunctionField.ratFunc k; have hex := isIntegrallyClosedIn_ratFunc (k := k)
  have hg : genus k (RatFunc k) = 0 := genus_ratFunc k
  have hL : zetaPolynomial k (RatFunc k) = 1 := by
    rw [zetaPolynomial_eq_pow_of_isSerreMaximal hF hex (isSerreMaximal_ratFunc k), hg, pow_zero]
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card; have hq1 : 1 ≤ Nat.card k := by omega
  have hnat : ∀ i : ℕ, (Nat.card k - 1) * Divisor.effectiveDivisorCount k (RatFunc k) i =
      Nat.card k ^ (i + 1) - 1 := fun i ↦ by
    have hZ := intCast_card_sub_one_mul_effectiveDivisorCount_eq_sum_lpoly hF hex i
    rw [hg, mul_zero, Nat.min_zero, Finset.sum_range_one, Nat.sub_zero, hL,
      AddMonoidAlgebra.coeff_one_zero, mul_one] at hZ
    zify [hq1, Nat.one_le_pow (i + 1) (Nat.card k) Finite.card_pos]; exact hZ
  refine ⟨hL, hnat, fun i ↦ ?_⟩
  have hqR : (2 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast hq2
  have hcast := congrArg (Nat.cast : ℕ → ℝ) (hnat i)
  push_cast [Nat.cast_sub hq1,
    Nat.cast_sub (Nat.one_le_pow (i + 1) (Nat.card k) Finite.card_pos)] at hcast
  exact (eq_div_iff (by linarith)).mpr (by linarith)

/-- **Rational function field nonlinear code (`\mathbb{F}_q(x)`, lines 766--767)**. -/
theorem exists_code_ratFunc_example {k : Type*} [Field k] [Finite k] [DecidableEq k] {n d : ℕ}
    (hn : n = Nat.card k + 1) (hd_low : 2 ≤ d) (hd_high : d ≤ n) :
    ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧ 1 + Nat.card k ^ (n + 1 - d) ≤ C.card := by
  have hg : genus k (RatFunc k) = 0 := genus_ratFunc k
  have hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 +
      2 * (genus k (RatFunc k) : ℝ) * Real.sqrt (Nat.card k) := by
    rw [hn, hg, Nat.cast_zero, mul_zero, zero_mul, add_zero]; push_cast; rfl
  obtain ⟨C, hC2, hCd, hCgt, _⟩ := exists_code_maximal_gt_pow
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc (isMaximalFunctionField_ratFunc k)
    hn.symm.le hn_high hd_low (by rw [hg, add_zero]; exact hd_high)
  rw [hg, Nat.sub_zero] at hCgt; exact ⟨C, hC2, hCd, by omega⟩

/-- **Strict superiority over MDS alphabet restriction under Proposition 5.2's log threshold**
(lines 767--768): $1 + q^{n + 1 - d} > (q + 1)^n / (q + 2)^{d - 1}$ when
$d \ge 1 + n \frac{\ln(1 + 1/q)}{\ln(1 + 2/q)}$. -/
theorem ratFunc_size_gt_alphabetRestriction_of_log {k : Type*} [Field k] [Finite k] [DecidableEq k]
    {n d : ℕ} (hn : n = Nat.card k + 1) (hd_low : 2 ≤ d) (hd_high : d ≤ n)
    (hd_log : (1 : ℝ) + (n : ℝ) *
      (Real.log (1 + 1 / (Nat.card k : ℝ)) / Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (d : ℝ)) :
    ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d - 1) <
        1 + (Nat.card k : ℝ) ^ (n + 1 - d) ∧
      ∃ C : Finset (Fin n → Option k), 2 ≤ C.card ∧
        (C : Set (Fin n → Option k)).hammingMinDist = d ∧ 1 + Nat.card k ^ (n + 1 - d) ≤ C.card ∧
        ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d - 1) < (C.card : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := k))
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log (1 + 2 / (Nat.card k : ℝ)) :=
    Real.log_pos (by linarith [div_pos two_pos hq_pos])
  have hlog_mul : (n : ℝ) * Real.log (1 + 1 / (Nat.card k : ℝ)) ≤
      ((d - 1 : ℕ) : ℝ) * Real.log (1 + 2 / (Nat.card k : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) *
      (Real.log (1 + 1 / (Nat.card k : ℝ)) / Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (d : ℝ) - 1)
      hlog2_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
  rw [show 1 + 1 / (Nat.card k : ℝ) = ((Nat.card k : ℝ) + 1) / (Nat.card k : ℝ) by
        field_simp [hq_pos.ne'], show 1 + 2 / (Nat.card k : ℝ) =
        ((Nat.card k : ℝ) + 2) / (Nat.card k : ℝ) by field_simp [hq_pos.ne'],
      ← Real.log_pow, ← Real.log_pow] at hlog_mul
  have hpow_le := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_mul
  rw [div_pow, div_pow] at hpow_le
  have hcross := (div_le_div_iff₀ (pow_pos hq_pos n) (pow_pos hq_pos (d - 1))).mp hpow_le
  rw [show (Nat.card k : ℝ) ^ n = (Nat.card k : ℝ) ^ (n + 1 - d) * (Nat.card k : ℝ) ^ (d - 1) by
    rw [← pow_add, show (n + 1 - d) + (d - 1) = n by omega]] at hcross
  have hle_pow : ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d - 1) ≤
      (Nat.card k : ℝ) ^ (n + 1 - d) := (div_le_iff₀ (pow_pos (by linarith) (d - 1))).mpr
    (le_of_mul_le_mul_right (by linarith) (pow_pos hq_pos (d - 1)))
  have hstrict : ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d - 1) <
      1 + (Nat.card k : ℝ) ^ (n + 1 - d) := by linarith
  obtain ⟨C, hC2, hCd, hCcard⟩ := exists_code_ratFunc_example hn hd_low hd_high
  have hc : ((1 + Nat.card k ^ (n + 1 - d) : ℕ) : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hCcard
  exact ⟨hstrict, C, hC2, hCd, hCcard, hstrict.trans_le (by simpa using hc)⟩

/-- **Counterexample to the unguarded strict inequality on line 767**: at $q = 2$, $n = 3$, $d = 2$,
Proposition 5.2's log condition fails and $1 + q^{n + 1 - d} = 5 < 27 / 4 = (q + 1)^n / (q + 2)$. -/
theorem ratFunc_ineq_counterexample_q2_d2 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (ZMod 2) = 2 ∧ ¬ ((1 : ℝ) + (3 : ℝ) * (Real.log (1 + 1 / (Nat.card (ZMod 2) : ℝ)) /
        Real.log (1 + 2 / (Nat.card (ZMod 2) : ℝ))) ≤ (2 : ℝ)) ∧
      1 + (Nat.card (ZMod 2) : ℝ) ^ (3 + 1 - 2) = 5 ∧
      ((Nat.card (ZMod 2) : ℝ) + 1) ^ 3 / ((Nat.card (ZMod 2) : ℝ) + 2) ^ (2 - 1) = 27 / 4 ∧
      1 + (Nat.card (ZMod 2) : ℝ) ^ (3 + 1 - 2) <
        ((Nat.card (ZMod 2) : ℝ) + 1) ^ 3 / ((Nat.card (ZMod 2) : ℝ) + 2) ^ (2 - 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  refine ⟨hcard, ?_, by rw [hcard]; norm_num, by rw [hcard]; norm_num, by rw [hcard]; norm_num⟩
  rw [hcard, Nat.cast_ofNat]; intro hle
  have hlog2_pos : 0 < Real.log (1 + 2 / (2 : ℝ)) := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : (3 : ℝ) * (Real.log (1 + 1 / (2 : ℝ)) / Real.log (1 + 2 / (2 : ℝ))) ≤ 1)
    hlog2_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at hmul
  have hpow : Real.log ((1 + 1 / (2 : ℝ)) ^ (3 : ℕ)) ≤ Real.log (1 + 2 / (2 : ℝ)) := by
    rw [Real.log_pow]; simpa using hmul
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 + 2 / 2)
    (by norm_num : (1 + 2 / (2 : ℝ)) < (1 + 1 / (2 : ℝ)) ^ (3 : ℕ))]

/-- Codeword count formula $q^{2s + 1} + q^{2s} - 2 q^s + 2$ from `\cite[Theorem III.5]{JMX21}`. -/
def jmx21CodeSize (q s : ℕ) : ℕ := q ^ (2 * s + 1) + q ^ (2 * s) - 2 * q ^ s + 2
/-- Definitional expansion of `jmx21CodeSize`. -/
theorem jmx21CodeSize_def (q s : ℕ) :
    jmx21CodeSize q s = q ^ (2 * s + 1) + q ^ (2 * s) - 2 * q ^ s + 2 := by rfl

/-- Subtraction-guard and real-cast formula for `jmx21CodeSize` when `2 ≤ q`. -/
theorem cast_jmx21CodeSize {q : ℕ} (hq : 2 ≤ q) (s : ℕ) :
    2 * q ^ s ≤ q ^ (2 * s + 1) + q ^ (2 * s) ∧ (jmx21CodeSize q s : ℝ) =
      (q : ℝ) ^ (2 * s + 1) + (q : ℝ) ^ (2 * s) - 2 * (q : ℝ) ^ s + 2 := by
  have hsub : 2 * q ^ s ≤ q ^ (2 * s + 1) + q ^ (2 * s) := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp; omega
    · have hqs : 2 ≤ q ^ s := (show 2 = 2 ^ 1 by rfl) ▸
        (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hs0))
      have h2s : 2 * q ^ s ≤ q ^ (2 * s) := by
        rw [show q ^ (2 * s) = q ^ s * q ^ s by rw [two_mul, pow_add]]
        exact Nat.mul_le_mul_right _ hqs
      omega
  exact ⟨hsub, by rw [jmx21CodeSize_def]; push_cast [Nat.cast_sub hsub]; ring⟩

/-- **JMX21 size sandwich** (lines 771--772): for $q \ge 2$ and $2 s \le q$,
$(q + 1)^{2s} < q^{2s + 1} + q^{2s} - 2 q^s + 2 \le (q + 1)^{2s + 1}$. -/
theorem jmx21_size_gt_pow {q s : ℕ} (hq : 2 ≤ q) (hs : 2 * s ≤ q) :
    (q + 1) ^ (2 * s) < jmx21CodeSize q s ∧ jmx21CodeSize q s ≤ (q + 1) ^ (2 * s + 1) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [jmx21CodeSize_def, mul_zero, zero_add, pow_zero, pow_one, mul_one]; omega
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hupper : jmx21CodeSize q s ≤ (q + 1) ^ (2 * s + 1) := by
      have hqs1 : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
      have hsub := (cast_jmx21CodeSize hq s).1
      have hle1 : jmx21CodeSize q s ≤ q ^ (2 * s + 1) + q ^ (2 * s) := by
        rw [jmx21CodeSize_def]; omega
      have hfac : q ^ (2 * s + 1) + q ^ (2 * s) = q ^ (2 * s) * (q + 1) := by rw [pow_succ]; ring
      have hpow : q ^ (2 * s) * (q + 1) ≤ (q + 1) ^ (2 * s + 1) := by
        rw [pow_succ _ (2 * s)]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      exact hle1.trans (hfac ▸ hpow)
    refine ⟨?_, hupper⟩; rcases eq_or_lt_of_le hq with rfl | hq3
    · rw [show s = 1 by omega]; decide
    · have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have h1q : ((q : ℝ) + 1) / (q : ℝ) = 1 / (q : ℝ) + 1 := by field_simp [hqR_pos.ne']; ring
      have hexp_step : (((q : ℝ) + 1) / (q : ℝ)) ^ (2 * s) < 3 := by
        have hbase_ge1 : 1 ≤ ((q : ℝ) + 1) / (q : ℝ) := by
          rw [h1q]; linarith [div_nonneg zero_le_one hqR_pos.le]
        have hpow_exp : (((q : ℝ) + 1) / (q : ℝ)) ^ q ≤ Real.exp 1 := by
          rw [h1q]; calc (1 / (q : ℝ) + 1) ^ q ≤ (Real.exp (1 / (q : ℝ))) ^ q :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (q : ℝ))) q
            _ = Real.exp ((q : ℝ) * (1 / (q : ℝ))) := (Real.exp_nat_mul (1 / (q : ℝ)) q).symm
            _ = Real.exp 1 := by rw [mul_one_div_cancel hqR_pos.ne']
        exact ((pow_le_pow_right₀ hbase_ge1 hs).trans hpow_exp).trans_lt Real.exp_one_lt_three
      rw [div_pow] at hexp_step
      have hlt_3q := (div_lt_iff₀ (pow_pos hqR_pos (2 * s))).mp hexp_step
      have hqs_ge3 : (3 : ℝ) ≤ (q : ℝ) ^ s := (pow_one (3 : ℝ) ▸ pow_le_pow_left₀ (by norm_num)
        hqR3 1).trans (pow_le_pow_right₀ (by linarith) hs1)
      have hq2s_ge : 3 * (q : ℝ) ^ s ≤ (q : ℝ) ^ (2 * s) := by
        rw [two_mul, pow_add]; nlinarith [pow_pos hqR_pos s]
      have hq2s1_ge : 3 * (q : ℝ) ^ (2 * s) ≤ (q : ℝ) ^ (2 * s + 1) := by
        rw [pow_succ]; nlinarith [pow_pos hqR_pos (2 * s)]
      exact_mod_cast (show ((q : ℝ) + 1) ^ (2 * s) < (jmx21CodeSize q s : ℝ) by
        rw [(cast_jmx21CodeSize hq s).2]; linarith)

/-- **Logarithmic rate--distance trade-off of `\cite{JMX21}`** (line 772):
$n < \log_{q + 1} M + d \le n + 1$ for $n = q + 1$, $d = q + 1 - 2s$, and
$M = \mathrm{jmx21CodeSize}\; q\; s$. -/
theorem jmx21_rate_tradeoff {q s : ℕ} (hq : 2 ≤ q) (hs : 2 * s ≤ q) :
    let n : ℕ := q + 1; let d : ℕ := q + 1 - 2 * s; let M : ℕ := jmx21CodeSize q s
    (n : ℝ) < Real.logb (q + 1) M + (d : ℝ) ∧ Real.logb (q + 1) M + (d : ℝ) ≤ (n : ℝ) + 1 := by
  dsimp only; obtain ⟨hlow, hhigh⟩ := jmx21_size_gt_pow hq hs
  have hb : (1 : ℝ) < (q : ℝ) + 1 := by linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  have hM_pos : (0 : ℝ) < (jmx21CodeSize q s : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (pow_ne_zero (2 * s) (by omega : q + 1 ≠ 0))).trans hlow
  have hd_cast : ((q + 1 - 2 * s : ℕ) : ℝ) = (q : ℝ) + 1 - 2 * (s : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * s ≤ q + 1)]; push_cast; ring
  have hlog_low : (2 * s : ℝ) < Real.logb ((q : ℝ) + 1) (jmx21CodeSize q s) := by
    rw [Real.lt_logb_iff_rpow_lt hb hM_pos,
      show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hlow
  have hlog_high : Real.logb ((q : ℝ) + 1) (jmx21CodeSize q s) ≤ (2 * s + 1 : ℝ) := by
    rw [Real.logb_le_iff_le_rpow hb hM_pos,
      show (2 * (s : ℝ) + 1) = ((2 * s + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hhigh
  rw [show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl, hd_cast]
  exact ⟨by linarith, by linarith⟩

/-- **Exact shell-union and code cardinality on $\mathbb{F}_q(x)$ at $D = 0, s = 1$**:
$|\mathcal{L}_1(0)| = q^3$ and $|\mathrm{constructionCode}\; P\; hP\; 0\; 1| = q^3 + 1 <
\mathrm{jmx21CodeSize}\; q\; 1$. -/
theorem ncard_constructionShellUnion_ratFunc_zero_one {k : Type*} [Field k] [Finite k] :
    (constructionShellUnion (0 : Divisor k (RatFunc k)) 1).ncard = Nat.card k ^ 3 ∧
      ∀ {n : ℕ}, n = Nat.card k + 1 → ∀ (P : Fin n → Place k (RatFunc k))
        (hP : ∀ i, (P i).degree = 1), Function.Injective P →
        (constructionCode P hP (0 : Divisor k (RatFunc k)) 1).card = Nat.card k ^ 3 + 1 ∧
        (constructionCode P hP (0 : Divisor k (RatFunc k)) 1).card <
          jmx21CodeSize (Nat.card k) 1 := by
  classical
  have hF := IsFunctionField.ratFunc k; have hex := isIntegrallyClosedIn_ratFunc (k := k)
  have hg : genus k (RatFunc k) = 0 := genus_ratFunc k; let D : Divisor k (RatFunc k) := 0
  have hm : 2 * (genus k (RatFunc k) : ℤ) - 1 ≤ Divisor.degree D := by simp [D, hg]
  let F₁ : Finset (Divisor k (RatFunc k)) :=
    (Divisor.finite_effectiveDivisorsOfDegree hF 1).toFinset
  let T : Divisor k (RatFunc k) → Finset (RatFunc k) := fun G ↦
    (finite_riemannRochShell hF D G).toFinset
  have hU_eq : (finite_constructionShellUnion hF D 1).toFinset = T 0 ∪ F₁.biUnion T := by
    ext f; simp only [(finite_constructionShellUnion hF D 1).mem_toFinset,
      mem_constructionShellUnion_iff, Finset.mem_union, Finset.mem_biUnion, T,
      (finite_riemannRochShell hF D _).mem_toFinset, F₁,
      (Divisor.finite_effectiveDivisorsOfDegree hF 1).mem_toFinset,
      Divisor.mem_effectiveDivisorsOfDegree_iff, Nat.cast_one]
    refine ⟨fun ⟨G, hG0, hGdeg, hfG⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases (by have := Divisor.degree_nonneg hG0; omega :
        Divisor.degree G = 0 ∨ Divisor.degree G = 1) with h0 | h1
      · exact Or.inl (((Divisor.degree_eq_zero_iff hF hG0).mp h0) ▸ hfG)
      · exact Or.inr ⟨G, ⟨hG0, h1⟩, hfG⟩
    · rcases h with hf0 | ⟨G, ⟨hG0, h1⟩, hfG⟩
      · exact ⟨0, le_rfl, by simp, hf0⟩
      · exact ⟨G, hG0, by omega, hfG⟩
  have hdisj0 : Disjoint (T 0) (F₁.biUnion T) := Finset.disjoint_left.mpr fun f hf0 hf1 ↦ by
    obtain ⟨G, hG, hfG⟩ := Finset.mem_biUnion.mp hf1
    obtain ⟨hG0, h1⟩ := Divisor.mem_effectiveDivisorsOfDegree_iff.mp
      ((Divisor.finite_effectiveDivisorsOfDegree hF 1).mem_toFinset.mp hG)
    exact Set.disjoint_left.mp (disjoint_riemannRochShell_of_ne D le_rfl hG0 fun h ↦ by
      simp [← h] at h1) ((finite_riemannRochShell hF D 0).mem_toFinset.mp hf0)
      ((finite_riemannRochShell hF D G).mem_toFinset.mp hfG)
  have hT_disj : Set.PairwiseDisjoint (F₁ : Set (Divisor k (RatFunc k))) T :=
    fun G₁ h₁ G₂ h₂ hne ↦ by
      have hdisj := disjoint_riemannRochShell_of_ne D
        (Divisor.mem_effectiveDivisorsOfDegree_iff.mp
          ((Divisor.finite_effectiveDivisorsOfDegree hF 1).mem_toFinset.mp h₁)).1
        (Divisor.mem_effectiveDivisorsOfDegree_iff.mp
          ((Divisor.finite_effectiveDivisorsOfDegree hF 1).mem_toFinset.mp h₂)).1 hne
      rwa [← (finite_riemannRochShell hF D G₁).coe_toFinset,
        ← (finite_riemannRochShell hF D G₂).coe_toFinset, Finset.disjoint_coe] at hdisj
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card; have hq1 : 1 ≤ Nat.card k := by omega
  have hcard0 : (T 0).card = Nat.card k := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_riemannRochShell hF D 0), riemannRochShell_zero,
      ← Nat.card_coe_set_eq]
    simpa [D] using
      natCard_riemannRochSpace_eq_pow_of_intCast_eq hF hex hm (n := 1) (by simp [D, hg])
  have hterm1 : ∀ G ∈ F₁, (T G).card = Nat.card k * (Nat.card k - 1) := fun G hG ↦ by
    obtain ⟨hG0, hGdeg⟩ := Divisor.mem_effectiveDivisorsOfDegree_iff.mp
      ((Divisor.finite_effectiveDivisorsOfDegree hF 1).mem_toFinset.mp hG)
    have hsupp_ne : G.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦ by
      rw [h0, map_zero] at hGdeg; omega
    have hG_deg := Divisor.degree_eq_sum_support G; rw [hGdeg, Nat.cast_one] at hG_deg
    have hcard_le1 : (G.support.card : ℤ) ≤ 1 :=
      calc (G.support.card : ℤ) = ∑ _ ∈ G.support, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ G.support, G.coeff Q * (Q.degree : ℤ) := Finset.sum_le_sum fun Q hQ ↦
            one_le_mul_of_one_le_of_one_le
              (by have := WeilDivisor.mem_support_iff.mp hQ
                  have := WeilDivisor.coeff_nonneg hG0 Q; omega)
              (by exact_mod_cast Q.one_le_degree_of_isFunctionField hF)
        _ = 1 := hG_deg.symm
    have hcard_pos : 1 ≤ G.support.card := Finset.one_le_card.mpr hsupp_ne
    obtain ⟨Q, hQ_eq⟩ := Finset.card_eq_one.mp (by omega : G.support.card = 1)
    have hQ_deg : Q.degree = 1 := by
      rw [hQ_eq, Finset.sum_singleton] at hG_deg
      have hc1 : 1 ≤ G Q := by
        change 1 ≤ G.coeff Q; have := WeilDivisor.coeff_nonneg hG0 Q
        have := WeilDivisor.mem_support_iff.mp (hQ_eq ▸ Finset.mem_singleton_self Q); omega
      have hd1Z : (1 : ℤ) ≤ (Q.degree : ℤ) :=
        by exact_mod_cast Q.one_le_degree_of_isFunctionField hF
      exact_mod_cast (by nlinarith : (Q.degree : ℤ) = 1)
    have heq := (ncard_riemannRochShell_eq_and_le hF hex hm hG0).1
    rw [show Divisor.degree D = 0 from map_zero _, hGdeg, hg, hQ_eq, Finset.prod_singleton,
      hQ_deg, Nat.cast_zero, Nat.cast_one] at heq
    have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by positivity
    have hcalc : (Nat.card k : ℝ) ^ ((0 : ℤ) + 1 - 0 + 1) * (1 - (Nat.card k : ℝ) ^ (-1 : ℤ)) =
        ((Nat.card k * (Nat.card k - 1) : ℕ) : ℝ) := by
      rw [show ((0 : ℤ) + 1 - 0 + 1) = (2 : ℤ) by ring, zpow_ofNat, zpow_neg_one,
        Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]; field_simp [hq_pos.ne']
    rw [hcalc, Set.ncard_eq_toFinset_card _ (finite_riemannRochShell hF D G)] at heq
    exact_mod_cast heq
  have hA1 : F₁.card = Nat.card k + 1 := by
    have hmul := (ratFunc_zetaPolynomial_and_effectiveDivisorCount (k := k)).2.1 1
    have hrhs : Nat.card k ^ (1 + 1) - 1 = (Nat.card k - 1) * (Nat.card k + 1) := by
      change Nat.card k ^ 2 - 1 = (Nat.card k - 1) * (Nat.card k + 1)
      zify [hq1, Nat.one_le_pow 2 (Nat.card k) (by omega)]; ring
    rw [show F₁.card = Divisor.effectiveDivisorCount k (RatFunc k) 1 by
      rw [Divisor.effectiveDivisorCount_def, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ (Divisor.finite_effectiveDivisorsOfDegree hF 1)]]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card k - 1) (hmul.trans hrhs)
  have hU_card : (constructionShellUnion D 1).ncard = Nat.card k ^ 3 := by
    rw [Set.ncard_eq_toFinset_card _ (finite_constructionShellUnion hF D 1), hU_eq,
      Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hT_disj,
      Finset.sum_congr rfl hterm1, Finset.sum_const, smul_eq_mul, hcard0, hA1]; zify [hq1]; ring
  refine ⟨hU_card, fun {n} hn P hP hPinj ↦ ?_⟩
  have hcode : (constructionCode P hP D 1).card = Nat.card k ^ 3 + 1 := by
    rw [card_constructionCode_eq hF P hPinj hP (fun _ ↦ rfl) (by omega)
      (by simp [D, hn]; omega), hU_card, add_comm]
  refine ⟨hcode, ?_⟩; rw [hcode, jmx21CodeSize_def]
  have hsub := (cast_jmx21CodeSize hq2 1).1; zify [hsub]; norm_num; nlinarith

/-- **Counterexample to the $D = 0$ equivalence claim with `\cite{JMX21}` (lines 769--772)**:
on $\mathbb{F}_2(x) / \mathbb{F}_2$ ($q = 2$, $n = 3$, $D = 0$, $s = 1$, $d = 1$),
$|\mathcal{L}_1(0)| = 8$, and `constructionCode P hP 0 1` has size $9 \ne 10$ and
$\log_3 |C| + d = 3 \not> 3 = n$. -/
theorem ratFunc_zero_divisor_ne_jmx21_q2_s1 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (constructionShellUnion (0 : Divisor (ZMod 2) (RatFunc (ZMod 2))) 1).ncard = 8 ∧
      (∃ P : Fin 3 → Place (ZMod 2) (RatFunc (ZMod 2)),
        Function.Injective P ∧ ∀ i, (P i).degree = 1) ∧
      ∀ (P : Fin 3 → Place (ZMod 2) (RatFunc (ZMod 2))) (hP : ∀ i, (P i).degree = 1),
        Function.Injective P →
        (constructionCode P hP (0 : Divisor (ZMod 2) (RatFunc (ZMod 2))) 1).card = 9 ∧
        jmx21CodeSize 2 1 = 10 ∧ (constructionCode P hP
          (0 : Divisor (ZMod 2) (RatFunc (ZMod 2))) 1).card ≠ jmx21CodeSize 2 1 ∧ Real.logb 3
          ((constructionCode P hP (0 : Divisor (ZMod 2) (RatFunc (ZMod 2))) 1).card : ℝ) + 1 = 3 ∧
        ¬ ((3 : ℝ) < Real.logb 3
          ((constructionCode P hP (0 : Divisor (ZMod 2) (RatFunc (ZMod 2))) 1).card : ℝ) + 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  obtain ⟨hU, hC⟩ := ncard_constructionShellUnion_ratFunc_zero_one (k := ZMod 2); rw [hcard] at hU
  have hexP := exists_rationalPlaces_embedding (IsFunctionField.ratFunc (ZMod 2)) (n := 3)
    (by rw [closedPointCount_ratFunc_zmod_two_one])
  refine ⟨by norm_num at hU; exact hU, hexP, fun P hP hPinj ↦ ?_⟩
  obtain ⟨hcardC, _⟩ := hC (by rw [hcard]) P hP hPinj; rw [hcard] at hcardC
  have hC9 : (constructionCode P hP (0 : Divisor (ZMod 2) (RatFunc (ZMod 2))) 1).card = 9 := by
    norm_num at hcardC; exact hcardC
  have hlog : Real.logb 3 (9 : ℝ) + 1 = 3 := by
    have h3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.logb, show Real.log (9 : ℝ) = 2 * Real.log (3 : ℝ) by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num,
      mul_div_cancel_right₀ _ h3]; norm_num
  exact ⟨hC9, by decide, by rw [hC9]; decide, by rw [hC9]; exact_mod_cast hlog,
    by rw [hC9, Nat.cast_ofNat, hlog]; norm_num⟩

/-! ### 2. Example 5.4 (`\label{ex:5.4}`) and Table III (`\label{table:3}`, lines 777--842) -/

/-- Closed-form effective divisor count $A_i$ of $H / \mathbb{F}_9$ in Example 5.4 (line 782). -/
def ex5_4DivisorCount (i : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (i + 1), (Nat.choose 6 j * 3 ^ j) * (9 ^ (i + 1 - j) - 1)) / 8
/-- Definitional expansion of `ex5_4DivisorCount`. -/
theorem ex5_4DivisorCount_def (i : ℕ) : ex5_4DivisorCount i =
    (∑ j ∈ Finset.range (i + 1), (Nat.choose 6 j * 3 ^ j) * (9 ^ (i + 1 - j) - 1)) / 8 := by rfl

/-- Lower-bound formula from Example 5.4 (`\label{ex:5.4}`, line 784). -/
def ex5_4Bound (d m : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range ((28 - d - m) / 2 + 1), 8 ^ i * 9 ^ (m - 2) * ex5_4DivisorCount i
/-- Definitional expansion of `ex5_4Bound`. -/
theorem ex5_4Bound_def (d m : ℕ) : ex5_4Bound d m = 1 + ∑ i ∈ Finset.range ((28 - d - m) / 2 + 1),
    8 ^ i * 9 ^ (m - 2) * ex5_4DivisorCount i := by rfl

/-- Maximum of `ex5_4Bound d m` over $5 \le m \le 28 - d$ in Example 5.4 (lines 784--785). -/
def ex5_4MaxBound (d : ℕ) : ℕ := (Finset.Icc 5 (28 - d)).sup (ex5_4Bound d)
/-- Definitional expansion of `ex5_4MaxBound`. -/
theorem ex5_4MaxBound_def (d : ℕ) :
    ex5_4MaxBound d = (Finset.Icc 5 (28 - d)).sup (ex5_4Bound d) := by rfl

/-- The $s = 2$ specialization `ex5_4Bound d (24 - d)` printed across Table III (lines 798--832). -/
def ex5_4TableFormula (d : ℕ) : ℕ := ex5_4Bound d (24 - d)
/-- Definitional expansion of `ex5_4TableFormula`. -/
theorem ex5_4TableFormula_def (d : ℕ) : ex5_4TableFormula d = ex5_4Bound d (24 - d) := by rfl

/-- **Invariants of the Hermitian function field $H = K(x, y)$ ($y^3 + y = x^4$) over a field $K$
of cardinality $9$** (`\label{ex:5.4}`, lines 777--782). -/
theorem hermitian_nine_invariants
    {K H : Type*} [Field K] [Finite K] [Field H] [Algebra K H] [ExpChar K 3]
    {x y : H} (hH : IsHermitianCoordinates K 3 x y) (hcard : Nat.card K = 9) :
    IsFunctionField K H ∧ IsIntegrallyClosedIn K H ∧ genus K H = 3 ∧ IsMaximalFunctionField K H ∧
      closedPointCount K H 1 = 28 ∧ zetaPolynomial K H = (1 + C 3 * X) ^ 6 ∧
      (∀ j ≤ 6, (zetaPolynomial K H).coeff j = ↑(Nat.choose 6 j * 3 ^ j)) ∧
      (∀ j, 7 ≤ j → (zetaPolynomial K H).coeff j = 0) ∧
      (∀ i : ℕ, 8 * Divisor.effectiveDivisorCount K H i =
        ∑ j ∈ Finset.range (i + 1), (Nat.choose 6 j * 3 ^ j) * (9 ^ (i + 1 - j) - 1)) ∧
      (∀ i : ℕ, Divisor.effectiveDivisorCount K H i = ex5_4DivisorCount i) ∧
      (∀ i : ℕ, (Divisor.effectiveDivisorCount K H i : ℝ) = ∑ j ∈ Finset.range (i + 1),
        (Nat.choose 6 j * 3 ^ j : ℝ) * (((9 : ℝ) ^ (i + 1 - j) - 1) / 8)) := by
  have hH1 : IsHermitianCoordinates K (3 ^ 1) x y := by simpa only [pow_one] using hH
  have hK1 : Nat.card K = (3 ^ 1) ^ 2 := by norm_num [hcard]
  have : CharP K 3 := (expChar_prime_iff (R := K) (by decide : Nat.Prime 3)).mp inferInstance
  have hchar : ((3 : ℕ) : K) = 0 := CharP.cast_eq_zero K 3
  have hF := hH.isFunctionField; have hex := hH.isIntegrallyClosedIn (by decide) hchar
  have hg : genus K H = 3 := by have := hH.two_mul_genus_eq (by decide) hchar; omega
  have hcnt : closedPointCount K H 1 = 28 := by
    have hc := closedPointCount_hermitian_eq (p := 3) (n := 1) hH1 hK1; norm_num at hc; exact hc
  have hmax := isMaximalFunctionField_of_isHermitianCoordinates (p := 3) (n := 1) hH1 hK1
  have hr : 3 ^ 2 = Nat.card K := by omega
  have hL : zetaPolynomial K H = (1 + C 3 * X) ^ 6 := by
    simpa [hg] using zetaPolynomial_eq_pow_of_isMaximalFunctionField hF hex hmax hr
  have hcoeff_le : ∀ j ≤ 6, (zetaPolynomial K H).coeff j = ↑(Nat.choose 6 j * 3 ^ j) :=
    fun j hj ↦ by
      have hc := coeff_zetaPolynomial_of_isMaximalFunctionField_of_le hF hex hmax hr
        (by rw [hg]; omega : j ≤ 2 * genus K H); rw [hg] at hc; push_cast; simpa using hc
  have hcoeff_gt : ∀ j, 7 ≤ j → (zetaPolynomial K H).coeff j = 0 := fun j hj ↦ by
    rw [coeff_zetaPolynomial_of_isMaximalFunctionField hF hex hmax hr j, hg]
    exact ite_eq_right_iff.mpr fun hle ↦ by omega
  have heff8 : ∀ i : ℕ, 8 * Divisor.effectiveDivisorCount K H i =
      ∑ j ∈ Finset.range (i + 1), (Nat.choose 6 j * 3 ^ j) * (9 ^ (i + 1 - j) - 1) := fun i ↦ by
    have hZ := intCast_card_sub_one_mul_effectiveDivisorCount_of_isMaximalFunctionField
      hF hex hmax hr i; rw [hcard, hg] at hZ; norm_num at hZ
    have hsumZ : (∑ j ∈ Finset.range (i + 1),
          (Nat.choose 6 j : ℤ) * (3 : ℤ) ^ j * ((9 : ℤ) ^ (i + 1 - j) - 1)) =
        ((∑ j ∈ Finset.range (i + 1),
          (Nat.choose 6 j * 3 ^ j) * (9 ^ (i + 1 - j) - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (Nat.one_le_pow (i + 1 - j) 9 (by decide)), Nat.cast_pow, Nat.cast_one]
      norm_num
    rw [hsumZ, show (8 : ℤ) * (Divisor.effectiveDivisorCount K H i : ℤ) =
      ((8 * Divisor.effectiveDivisorCount K H i : ℕ) : ℤ) by push_cast; rfl] at hZ
    exact_mod_cast hZ
  have heff_eq : ∀ i : ℕ, Divisor.effectiveDivisorCount K H i = ex5_4DivisorCount i := fun i ↦ by
    rw [ex5_4DivisorCount_def, ← heff8 i, Nat.mul_div_right _ (by decide)]
  have heff_real : ∀ i : ℕ, (Divisor.effectiveDivisorCount K H i : ℝ) = ∑ j ∈ Finset.range (i + 1),
      (Nat.choose 6 j * 3 ^ j : ℝ) * (((9 : ℝ) ^ (i + 1 - j) - 1) / 8) := fun i ↦ by
    have hR := effectiveDivisorCount_of_isMaximalFunctionField hF hex hmax hr i
    rw [hcard, hg] at hR; exact hR.trans (Finset.sum_congr rfl fun _ _ ↦ by norm_num)
  exact ⟨hF, hex, hg, hmax, hcnt, hL, hcoeff_le, hcoeff_gt, heff8, heff_eq, heff_real⟩

private lemma expChar_galoisField_three_two :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; ExpChar (GaloisField 3 2) 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (expChar_prime_iff (R := GaloisField 3 2) (by decide : Nat.Prime 3)).mpr
    (charP_of_injective_algebraMap (algebraMap (ZMod 3) (GaloisField 3 2)).injective 3)

/-- **Example 5.4 (`\label{ex:5.4}`, lines 777--785) over `GaloisField 3 2`**: constructs the
Hermitian function field $H = \mathbb{F}_9(x, y)$ ($y^3 + y = x^4$), verifies its invariants, and
produces $10$-ary $(28, M, d)$ nonlinear codes for all $2 \le d \le 23$. -/
theorem ex5_4_codes :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
    ∃ (H : Type) (_ : Field H) (_ : Algebra (GaloisField 3 2) H) (x y : H),
      IsHermitianCoordinates (GaloisField 3 2) 3 x y ∧ y ^ 3 + y = x ^ 4 ∧
      genus (GaloisField 3 2) H = 3 ∧ IsMaximalFunctionField (GaloisField 3 2) H ∧
      closedPointCount (GaloisField 3 2) H 1 = 28 ∧
      zetaPolynomial (GaloisField 3 2) H = (1 + C 3 * X) ^ 6 ∧
      (∀ j ≤ 6, (zetaPolynomial (GaloisField 3 2) H).coeff j = ↑(Nat.choose 6 j * 3 ^ j)) ∧
      (∀ j, 7 ≤ j → (zetaPolynomial (GaloisField 3 2) H).coeff j = 0) ∧
      (∀ i : ℕ, 8 * Divisor.effectiveDivisorCount (GaloisField 3 2) H i =
        ∑ j ∈ Finset.range (i + 1), (Nat.choose 6 j * 3 ^ j) * (9 ^ (i + 1 - j) - 1)) ∧
      ∀ {d : ℕ}, 2 ≤ d → d ≤ 23 → ∃ C : Finset (Fin 28 → Option (GaloisField 3 2)),
        2 ≤ C.card ∧ (C : Set (Fin 28 → Option (GaloisField 3 2))).hammingMinDist = d ∧
        ex5_4MaxBound d ≤ C.card ∧ ∀ m : ℕ, 5 ≤ m → m ≤ 28 - d →
          1 + ∑ i ∈ Finset.range ((28 - d - m) / 2 + 1),
            8 ^ i * 9 ^ (m - 2) * Divisor.effectiveDivisorCount (GaloisField 3 2) H i ≤ C.card := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  have : ExpChar (GaloisField 3 2) 3 := expChar_galoisField_three_two
  have hcard : Nat.card (GaloisField 3 2) = 9 := by rw [GaloisField.card 3 2 (by decide)]; norm_num
  obtain ⟨H, hField, hAlg, x, y, hH⟩ :=
    TauCeti.exists_isHermitianCoordinates (GaloisField 3 2) (q := 3) (by decide)
  obtain ⟨hF, hex, hg, hmax, hcnt, hL, hcle, hcgt, heff8, heff_eq, _⟩ :=
    hermitian_nine_invariants hH hcard
  refine ⟨H, hField, hAlg, x, y, hH, hH.equation, hg, hmax, hcnt, hL, hcle, hcgt, heff8,
    fun {d} hd_low hd_high ↦ ?_⟩
  obtain ⟨C, hC2, hCd, hC_forall, _, _, _⟩ := exists_code_construction_exact_dist hF hex
    (n := 28) (d := d) (by rw [hcnt]) (m := 5) (by decide) (by rw [hg]; decide) hd_low (by omega)
  have hbound_m : ∀ m : ℕ, 5 ≤ m → m ≤ 28 - d → 1 + ∑ i ∈ Finset.range ((28 - d - m) / 2 + 1),
      8 ^ i * 9 ^ (m - 2) * Divisor.effectiveDivisorCount (GaloisField 3 2) H i ≤ C.card :=
    fun m hm5 hm_hi ↦ by
      simpa only [hcard] using hC_forall (m : ℤ) (by rw [hg, Finset.mem_Icc]; omega)
        (m₀ := m - 2) (s₀ := (28 - d - m) / 2) (by rw [hg]; omega) (by omega)
  refine ⟨C, hC2, hCd, ?_, hbound_m⟩; rw [ex5_4MaxBound_def]; refine Finset.sup_le fun m hm ↦ ?_
  rw [ex5_4Bound_def]
  simpa only [heff_eq] using hbound_m m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2

private lemma natCeil_rat_pow_lt_of_mul_le {d M : ℕ} (hM : 1 ≤ M)
    (hle : 11 ^ (26 - d) * 10 ^ 28 ≤ (M - 1) * 11 ^ 28) :
    Nat.ceil ((11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) < M := by
  have hle_ceil : Nat.ceil ((11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) ≤ M - 1 := by
    rw [Nat.ceil_le, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]; exact_mod_cast hle
  omega

private lemma natCeil_rat_pow_eq {d c : ℕ} (hc : 1 ≤ c)
    (hle : (11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28 ≤ c)
    (hgt : ¬ (11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28 ≤ ((c - 1 : ℕ) : ℚ)) :
    Nat.ceil ((11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) = c := by
  have h1 := (Nat.ceil_le (a := (11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) (n := c)).mpr hle
  have h2 : ¬ Nat.ceil ((11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) ≤ c - 1 := by rwa [Nat.ceil_le]
  omega

/-- **Table III verification and full $6 \le d \le 22$ comparison (`\label{table:3}`, lines
789--842)**: exact integer entries at $d = 21, 22$, comparison between `ex5_4TableFormula`
($m = 24 - d$) and `ex5_4MaxBound` ($5 \le m \le 28 - d$), and strict dominance of `ex5_4_codes`
over both $9^{26 - d}$ and $\lceil 11^{26 - d} (10 / 11)^{28} \rceil$ across $6 \le d \le 22$. -/
theorem ex5_4_table_three :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
    (9 ^ (26 - 21) = 59049 ∧ Nat.ceil ((11 : ℚ) ^ (26 - 21) * (10 / 11 : ℚ) ^ 28) = 11168 ∧
      ex5_4TableFormula 21 = 235882 ∧ ex5_4MaxBound 21 = 164026 ∧
      59049 < ex5_4MaxBound 21 ∧ 11168 < ex5_4MaxBound 21) ∧
    (9 ^ (26 - 22) = 6561 ∧ Nat.ceil ((11 : ℚ) ^ (26 - 22) * (10 / 11 : ℚ) ^ 28) = 1016 ∧
      ex5_4TableFormula 22 = 26210 ∧ ex5_4MaxBound 22 = 6562 ∧
      6561 < ex5_4MaxBound 22 ∧ 1016 < ex5_4MaxBound 22) ∧
    (∀ d ∈ Finset.Icc 6 19, ex5_4TableFormula d ≤ ex5_4MaxBound d) ∧
    (∀ d ∈ Finset.Icc 20 22, ex5_4MaxBound d < ex5_4TableFormula d) ∧
    (∀ d : ℕ, 6 ≤ d → d ≤ 22 → 9 ^ (26 - d) < ex5_4MaxBound d ∧
      Nat.ceil ((11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) < ex5_4MaxBound d ∧
      ∃ C : Finset (Fin 28 → Option (GaloisField 3 2)),
        2 ≤ C.card ∧ (C : Set (Fin 28 → Option (GaloisField 3 2))).hammingMinDist = d ∧
        9 ^ (26 - d) < C.card ∧ Nat.ceil ((11 : ℚ) ^ (26 - d) * (10 / 11 : ℚ) ^ 28) < C.card) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  have htab_le : ∀ d ∈ Finset.Icc 6 19, ex5_4TableFormula d ≤ ex5_4MaxBound d := fun d hd ↦
    Finset.le_sup (f := ex5_4Bound d) (Finset.mem_Icc.mpr ⟨by grind, by grind⟩)
  have hall_ext : ∀ d ∈ Finset.Icc 6 22, 9 ^ (26 - d) < ex5_4MaxBound d := by decide
  have hall_res_mul : ∀ d ∈ Finset.Icc 6 22,
      11 ^ (26 - d) * 10 ^ 28 ≤ (ex5_4MaxBound d - 1) * 11 ^ 28 := by decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes⟩ := ex5_4_codes
  refine ⟨⟨by decide, natCeil_rat_pow_eq (by decide) (by norm_num) (by norm_num),
      by decide, by decide, by decide, by decide⟩,
    ⟨by decide, natCeil_rat_pow_eq (by decide) (by norm_num) (by norm_num),
      by decide, by decide, by decide, by decide⟩, htab_le, by decide, fun d hd6 hd22 ↦ ?_⟩
  have hmem : d ∈ Finset.Icc 6 22 := Finset.mem_Icc.mpr ⟨hd6, hd22⟩; have hext := hall_ext d hmem
  have hres := natCeil_rat_pow_lt_of_mul_le (Nat.one_le_of_lt hext) (hall_res_mul d hmem)
  obtain ⟨C, hC2, hCd, hCmax, _⟩ := hcodes (d := d) (by omega) (by omega)
  exact ⟨hext, hres, C, hC2, hCd, hext.trans_le hCmax, hres.trans_le hCmax⟩

end Papers.arxiv_2208_14569
