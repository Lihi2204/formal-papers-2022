module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture on shifted
   primes with large prime factors", arXiv:2208.11316, https://arxiv.org/abs/2208.11316.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11316.GoldfeldSums
public import Papers.arxiv_2208_11316.ShiftedPrimeCounts

import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Shifted Primes with Large Prime Factors: Upper Bounds and Disproof of Chen–Chen's Conjecture

Formalization of the main argument of Yuchen Ding, *On a conjecture on shifted primes with large
prime factors* (`main.tex`).

The dyadic von Mangoldt / totient lower and exceptional-set bounds and the $c \le 0$ boundary
density limit are proved under standard Lean axioms. Combining those dyadic bounds with the
Baker–Harman–Mikawa progression equidistribution corollary
`PaperLib.NumberTheory.Sieve.exists_mikawa_dyadic_lower_bound_congrOne` (derived from
`PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution` and
`PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`) yields a positive
linear lower bound on
$L(x; x^{1/2}, x^{33/64})$, strictly sub-half upper bounds on $L(x; x^c, x)$,
$\sum_{x^c \le q \le x} \pi(x; q, 1) \log q$, and $T_c(x)$ (`Nat.shiftedPrimeLargeFactorCount x c`),
the existence of $c < 1$ with $\limsup_{x \to \infty} T_c(x) / \pi(\lfloor x \rfloor_+) < 1 / 2$,
and the refutation of the Chen–Chen conjecture at $k = 1$.

## Main declarations

- `Papers.arxiv_2208_11316.exists_quarter_le_sum_dyadicModuli_vonMangoldt_div_totient`,
  `Papers.arxiv_2208_11316.sum_vonMangoldt_div_totient_le_of_subset_dyadicModuli`,
  `Papers.arxiv_2208_11316.exists_one_fifth_le_sum_dyadicModuli_sdiff_vonMangoldt_div_totient`:
  dyadic shell lower bound $\sum_{Q < m \le 2Q} \Lambda(m) / \varphi(m) \ge 1 / 4$,
  Landau-totient upper bound over sparse exceptional subsets $S \subseteq \mathcal{D}(Q)$, and
  residual lower bound $\sum_{m \in \mathcal{D}(Q) \setminus S} \Lambda(m) / \varphi(m) \ge 1 / 5$
  in Lean with standard axioms.
- `Papers.arxiv_2208_11316.exists_pos_mul_le_goldfeldSum_rpow_half_thirtyThreeSixtyFourths`:
  positive linear lower bound $L(x; x^{1/2}, x^{33/64}) \ge \delta x$ via dyadic summation over
  $Q_j = 2^j x^{1/2}$ ($1 \le j \le \lfloor \log x / (65 \log 2) \rfloor$) and
  `PaperLib.NumberTheory.Sieve.exists_mikawa_dyadic_lower_bound_congrOne`.
- `Papers.arxiv_2208_11316.exists_goldfeldSum_rpow_self_le_half_sub`,
  `Papers.arxiv_2208_11316.exists_sum_primesLE_primeCountingMod_mul_log_le_half_sub`,
  `Papers.arxiv_2208_11316.exists_shiftedPrimeLargeFactorCount_le_inv_mul_half_sub`: $(1 / 2 -
  \delta)$ upper bounds for $L(x; x^c, x)$ ($33 / 64 < c < 1$),
  $\sum_{x^c \le q \le x} \pi(x; q, 1) \log q$ ($3 / 4 < c < 1$), and $T_c(x)$ ($3 / 4 < c < 1$).
- In `Papers.arxiv_2208_11316`:
  `exists_mem_Ico_four_fifths_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`,
  `exists_mem_Ioo_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`,
  `exists_lt_one_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`:
  existence of $c \in [4 / 5, 1)$ (hence $c \in (0, 1)$ and $c < 1$) satisfying
  $\limsup_{x \to \infty} T_c(x) / \pi(\lfloor x \rfloor_+) < 1 / 2$.
- `Papers.arxiv_2208_11316.tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_nonpos`:
  boundary check under standard Lean axioms showing $T_c(x) / \pi(\lfloor x \rfloor_+) \to 1$ as
  $x \to \infty$ whenever $c \le 0$.
- `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjectureAt_one`,
  `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjecture`: refutation of
  `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt 1` and
  `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjecture`.

## Source correspondence

`main.tex`:
- Section 2, lines 202–218 (`\label{inequality}`):
  `Papers.arxiv_2208_11316.exists_quarter_le_sum_dyadicModuli_vonMangoldt_div_totient`,
  `Papers.arxiv_2208_11316.sum_vonMangoldt_div_totient_le_of_subset_dyadicModuli`,
  `Papers.arxiv_2208_11316.exists_one_fifth_le_sum_dyadicModuli_sdiff_vonMangoldt_div_totient`.
- Section 2, lines 192–201 (`\label{eq2-3}`, `\label{eq2-4}`):
  `Papers.arxiv_2208_11316.exists_pos_mul_le_goldfeldSum_rpow_half_thirtyThreeSixtyFourths`.
- Section 2, lines 219–238 (`\label{eq2-5}`, `\label{eq2-8}`, and line 238):
  `Papers.arxiv_2208_11316.exists_goldfeldSum_rpow_self_le_half_sub`,
  `Papers.arxiv_2208_11316.exists_sum_primesLE_primeCountingMod_mul_log_le_half_sub`,
  `Papers.arxiv_2208_11316.exists_shiftedPrimeLargeFactorCount_le_inv_mul_half_sub`.
- Section 1 (`\label{thm1}`, lines 138–140; `\label{conje1}`, lines 118–120, 137) and Section 2
  (line 239), in `Papers.arxiv_2208_11316`:
  `exists_mem_Ico_four_fifths_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`,
  `exists_mem_Ioo_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`,
  `exists_lt_one_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`,
  `Papers.arxiv_2208_11316.tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_nonpos`,
  `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjectureAt_one`,
  `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11316

open Filter Finset
open scoped ArithmeticFunction Topology

/-! ### 1. Dyadic von Mangoldt / Totient Lower and Exceptional-Set Bounds -/

section DyadicVonMangoldtBounds

private lemma log_div_self_le_two_div_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u / u ≤ 2 / Real.sqrt u := by
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hlog : Real.log u ≤ 2 * Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt hu.le]
  calc Real.log u / u
      ≤ (2 * Real.sqrt u) / u := div_le_div_of_nonneg_right hlog hu.le
    _ = (2 * Real.sqrt u) / (Real.sqrt u * Real.sqrt u) := by rw [Real.mul_self_sqrt hu.le]
    _ = 2 / Real.sqrt u := by field_simp [hsq_pos.ne']

private lemma exp_one_lt_four_and_exp_two_lt_sixteen :
    Real.exp 1 < 4 ∧ Real.exp 2 < 16 := by
  have h1 := Real.add_one_le_exp (-1 / 3 : ℝ)
  have hprod : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have hle : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by nlinarith
  have hexp1 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp2 : Real.exp 2 = (Real.exp (1 / 3 : ℝ)) ^ 6 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  refine ⟨?_, ?_⟩
  · have hp := pow_le_pow_left₀ hpos.le hle 3
    linarith [hexp1]
  · have hp := pow_le_pow_left₀ hpos.le hle 6
    linarith [hexp2]

/-- For all sufficiently large $Q \ge 8$, the dyadic sum
$\sum_{m \in \mathcal{D}(Q)} \Lambda(m) / \varphi(m)$ is at least $1 / 4$. -/
theorem exists_quarter_le_sum_dyadicModuli_vonMangoldt_div_totient :
    ∃ Q₀ ≥ (8 : ℝ), ∀ {Q : ℝ}, Q₀ ≤ Q →
      1 / 4 ≤
        ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli Q,
          (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ) := by
  obtain ⟨C, _, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  let Q₀ : ℝ := max 8 (Real.exp (8 * C))
  refine ⟨Q₀, le_max_left _ _, fun {Q} hQ ↦ ?_⟩
  have hQ8 : 8 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_exp : Real.exp (8 * C) ≤ Q := (le_max_right _ _).trans hQ
  have h8C_le_logQ : 8 * C ≤ Real.log Q := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hQ_exp
  have hlogQ_pos : 0 < Real.log Q := by linarith
  have hlog2Q_ge : Real.log Q ≤ Real.log (2 * Q) := Real.log_le_log (by linarith) (by linarith)
  have hlog2Q_pos : 0 < Real.log (2 * Q) := hlogQ_pos.trans_le hlog2Q_ge
  have herr_Q : |Chebyshev.theta Q - Q| ≤ Q / 8 := by
    calc |Chebyshev.theta Q - Q|
        ≤ C * Q / Real.log Q := by simpa only [pow_one] using htheta Q (by linarith)
      _ ≤ Q / 8 := by
          rw [div_le_div_iff₀ hlogQ_pos (by norm_num)]
          nlinarith
  have herr_2Q : |Chebyshev.theta (2 * Q) - 2 * Q| ≤ Q / 4 := by
    calc |Chebyshev.theta (2 * Q) - 2 * Q|
        ≤ C * (2 * Q) / Real.log (2 * Q) := by
          simpa only [pow_one] using htheta (2 * Q) (by linarith)
      _ ≤ Q / 4 := by
          rw [div_le_div_iff₀ hlog2Q_pos (by norm_num)]
          nlinarith
  have htheta_diff : Q / 2 ≤ Chebyshev.theta (2 * Q) - Chebyshev.theta Q := by
    linarith [(abs_le.mp herr_Q).2, (abs_le.mp herr_2Q).1]
  have hsum_primes : Chebyshev.theta (2 * Q) - Chebyshev.theta Q =
      ∑ p ∈ (PaperLib.NumberTheory.Sieve.dyadicModuli Q).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [PaperLib.NumberTheory.Sieve.dyadicModuli_def, show 2 * Q = Q + Q by ring]
    exact (Nat.sum_log_primes_Ioc_floor_eq_theta_sub Q (by linarith)).symm
  have hpt : ∀ p ∈ (PaperLib.NumberTheory.Sieve.dyadicModuli Q).filter Nat.Prime,
      Real.log (p : ℝ) / (2 * Q) ≤
        (ArithmeticFunction.vonMangoldt p : ℝ) / (p.totient : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hpr⟩
    rcases (PaperLib.NumberTheory.Sieve.mem_dyadicModuli_iff (by linarith)).mp hpD with ⟨_, hp_hi⟩
    have htot_pos : (0 : ℝ) < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpr.pos)
    have htot_le : (p.totient : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr (Nat.totient_le p)).trans hp_hi
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) htot_pos htot_le
  calc (1 / 4 : ℝ)
      = (Q / 2) / (2 * Q) := by field_simp [show Q ≠ 0 by linarith]; ring
    _ ≤ (Chebyshev.theta (2 * Q) - Chebyshev.theta Q) / (2 * Q) :=
        div_le_div_of_nonneg_right htheta_diff (by linarith)
    _ = ∑ p ∈ (PaperLib.NumberTheory.Sieve.dyadicModuli Q).filter Nat.Prime,
          Real.log (p : ℝ) / (2 * Q) := by
        rw [hsum_primes, Finset.sum_div]
    _ ≤ ∑ p ∈ (PaperLib.NumberTheory.Sieve.dyadicModuli Q).filter Nat.Prime,
          (ArithmeticFunction.vonMangoldt p : ℝ) / (p.totient : ℝ) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli Q,
          (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)

/-- Upper bound for $\sum_{m \in S} \Lambda(m) / \varphi(m)$ over any subset
$S \subseteq \mathcal{D}(Q)$ of cardinality at most $B Q (\log x)^{-2}$ when $8 \le Q$ and
$2Q \le x$. -/
theorem sum_vonMangoldt_div_totient_le_of_subset_dyadicModuli {x Q B : ℝ} {S : Finset ℕ}
    (hQ8 : 8 ≤ Q) (h2Qx : 2 * Q ≤ x) (hB : 0 ≤ B)
    (hS_sub : S ⊆ PaperLib.NumberTheory.Sieve.dyadicModuli Q)
    (hS_card : (S.card : ℝ) ≤ B * Q * (Real.log x) ^ (-2 : ℝ)) :
    (∑ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ)) ≤
      B * Real.exp 11 * Real.log (Real.log x) / Real.log x := by
  have hQ_pos : 0 < Q := by linarith
  have he2_lt16 : Real.exp 2 < 16 := exp_one_lt_four_and_exp_two_lt_sixteen.2
  have hlog2Q_gt2 : 2 < Real.log (2 * Q) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 2) (he2_lt16.trans_le (by linarith))
  have hlogx_ge : Real.log (2 * Q) ≤ Real.log x := Real.log_le_log (by linarith) h2Qx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll2Q_pos : 0 < Real.log (Real.log (2 * Q)) := Real.log_pos (by linarith)
  have hll_le : Real.log (Real.log (2 * Q)) ≤ Real.log (Real.log x) :=
    Real.log_le_log (by linarith) hlogx_ge
  have hterm : ∀ m ∈ S,
      (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ) ≤
        (1 / Q) * (Real.log (2 * Q) * (Real.exp 11 * Real.log (Real.log (2 * Q)))) := by
    intro m hm
    rcases (PaperLib.NumberTheory.Sieve.mem_dyadicModuli_iff hQ_pos.le).mp (hS_sub hm) with
      ⟨hQm, hm2Q⟩
    have hm8 : 8 ≤ m := by
      have : (8 : ℝ) < (m : ℝ) := hQ8.trans_lt hQm
      exact_mod_cast this.le
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
      have he1_lt8 : Real.exp 1 < 8 := by linarith [exp_one_lt_four_and_exp_two_lt_sixteen.1]
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos 1) (he1_lt8.trans (hQ8.trans_lt hQm))
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (2 * Q) := Real.log_le_log hm_pos hm2Q
    have hllm_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (2 * Q)) :=
      Real.log_le_log (by linarith) hlogm_le
    have hvon : (ArithmeticFunction.vonMangoldt m : ℝ) ≤ Real.log (2 * Q) :=
      ArithmeticFunction.vonMangoldt_le_log.trans hlogm_le
    have htot : 1 / (m.totient : ℝ) ≤ Real.exp 11 * Real.log (Real.log (2 * Q)) / Q := by
      have hm_tot : (m : ℝ) / (m.totient : ℝ) ≤ Real.exp 11 * Real.log (Real.log (2 * Q)) :=
        (Nat.div_totient_le_const_mul_log_log hm8).trans
          (mul_le_mul_of_nonneg_left hllm_le (Real.exp_pos 11).le)
      calc 1 / (m.totient : ℝ)
          = ((m : ℝ) / (m.totient : ℝ)) / (m : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ (Real.exp 11 * Real.log (Real.log (2 * Q))) / Q :=
            div_le_div₀ (by positivity) hm_tot hQ_pos hQm.le
    calc (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ)
        = (ArithmeticFunction.vonMangoldt m : ℝ) * (1 / (m.totient : ℝ)) :=
          (mul_one_div _ _).symm
      _ ≤ Real.log (2 * Q) * (Real.exp 11 * Real.log (Real.log (2 * Q)) / Q) :=
          mul_le_mul hvon htot (by positivity) (by linarith)
      _ = (1 / Q) * (Real.log (2 * Q) * (Real.exp 11 * Real.log (Real.log (2 * Q)))) := by ring
  have hcard_div : (S.card : ℝ) / Q ≤ B * (Real.log x) ^ (-2 : ℝ) := by
    rw [div_le_iff₀ hQ_pos]
    linarith
  have hwt_mono : Real.log (2 * Q) * (Real.exp 11 * Real.log (Real.log (2 * Q))) ≤
      Real.log x * (Real.exp 11 * Real.log (Real.log x)) :=
    mul_le_mul hlogx_ge (mul_le_mul_of_nonneg_left hll_le (Real.exp_pos 11).le)
      (by positivity) hlogx_pos.le
  have hB_rpow_nn : 0 ≤ B * (Real.log x) ^ (-2 : ℝ) :=
    mul_nonneg hB (Real.rpow_nonneg hlogx_pos.le _)
  calc (∑ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ))
      ≤ ∑ _m ∈ S, (1 / Q) * (Real.log (2 * Q) * (Real.exp 11 * Real.log (Real.log (2 * Q)))) :=
        Finset.sum_le_sum hterm
    _ = ((S.card : ℝ) / Q) *
          (Real.log (2 * Q) * (Real.exp 11 * Real.log (Real.log (2 * Q)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (B * (Real.log x) ^ (-2 : ℝ)) *
          (Real.log x * (Real.exp 11 * Real.log (Real.log x))) :=
        mul_le_mul hcard_div hwt_mono (by positivity) hB_rpow_nn
    _ = B * Real.exp 11 * Real.log (Real.log x) / Real.log x := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx_pos.le,
          Real.rpow_natCast]
        field_simp [hlogx_pos.ne']

/-- For every $B \ge 0$, there exists $X_0 \ge 16$ such that whenever $x \ge X_0$,
$x^{1/2} \le Q$, $2Q \le x$, and $S \subseteq \mathcal{D}(Q)$ satisfies
$|S| \le B Q (\log x)^{-2}$, the residual sum
$\sum_{m \in \mathcal{D}(Q) \setminus S} \Lambda(m) / \varphi(m)$ is at least $1 / 5$. -/
theorem exists_one_fifth_le_sum_dyadicModuli_sdiff_vonMangoldt_div_totient (B : ℝ) (hB : 0 ≤ B) :
    ∃ X₀ ≥ (16 : ℝ), ∀ {x Q : ℝ} {S : Finset ℕ},
      X₀ ≤ x → x ^ (1 / 2 : ℝ) ≤ Q → 2 * Q ≤ x → S ⊆ PaperLib.NumberTheory.Sieve.dyadicModuli Q →
        (S.card : ℝ) ≤ B * Q * (Real.log x) ^ (-2 : ℝ) →
        1 / 5 ≤ ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli Q \ S,
          (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ) := by
  obtain ⟨Q₀, hQ₀8, hQ₀_sum⟩ := exists_quarter_le_sum_dyadicModuli_vonMangoldt_div_totient
  let M : ℝ := B * Real.exp 11 + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ B * Real.exp 11 := mul_nonneg hB (Real.exp_pos 11).le
    linarith
  let U₀ : ℝ := (40 * M) ^ 2
  let X₀ : ℝ := max (max 16 (Q₀ ^ 2)) (Real.exp U₀)
  refine ⟨X₀, le_trans (le_max_left 16 (Q₀ ^ 2)) (le_max_left _ _),
    fun {x Q S} hx hQx h2Qx hS_sub hS_card ↦ ?_⟩
  have hx16 : 16 ≤ x := (le_trans (le_max_left 16 (Q₀ ^ 2)) (le_max_left _ _)).trans hx
  have hQ₀_sq : Q₀ ^ 2 ≤ x := (le_trans (le_max_right 16 (Q₀ ^ 2)) (le_max_left _ _)).trans hx
  have hx_exp : Real.exp U₀ ≤ x := (le_max_right _ _).trans hx
  have hQ₀_le_Q : Q₀ ≤ Q := by
    have hsq : Q₀ = (Q₀ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast Q₀ 2, ← Real.rpow_mul (by linarith : 0 ≤ Q₀)]
      norm_num
    rw [hsq]
    exact (Real.rpow_le_rpow (by positivity) hQ₀_sq (by norm_num)).trans hQx
  have hlogx_ge_U₀ : U₀ ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_ge : 40 * M ≤ Real.sqrt (Real.log x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 40 * M)]
    exact Real.sqrt_le_sqrt hlogx_ge_U₀
  have hratio_le : Real.log (Real.log x) / Real.log x ≤ 1 / (20 * M) := by
    calc Real.log (Real.log x) / Real.log x
        ≤ 2 / Real.sqrt (Real.log x) := log_div_self_le_two_div_sqrt hlogx_pos
      _ ≤ 2 / (40 * M) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
      _ = 1 / (20 * M) := by field_simp [hM_pos.ne']; ring
  have hS_sum : (∑ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ)) ≤ 1 / 20 := by
    have h1 := sum_vonMangoldt_div_totient_le_of_subset_dyadicModuli
      (hQ₀8.trans hQ₀_le_Q) h2Qx hB hS_sub hS_card
    have h2 : B * Real.exp 11 * Real.log (Real.log x) / Real.log x ≤ 1 / 20 := by
      rw [mul_div_assoc]
      calc B * Real.exp 11 * (Real.log (Real.log x) / Real.log x)
          ≤ B * Real.exp 11 * (1 / (20 * M)) :=
            mul_le_mul_of_nonneg_left hratio_le (mul_nonneg hB (Real.exp_pos 11).le)
        _ ≤ M * (1 / (20 * M)) := by
            gcongr; dsimp only [M]; linarith
        _ = 1 / 20 := by field_simp [hM_pos.ne']
    exact h1.trans h2
  have hfull := hQ₀_sum hQ₀_le_Q
  have hsplit := Finset.sum_sdiff hS_sub
    (f := fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ))
  linarith

end DyadicVonMangoldtBounds

/-! ### 2. Dyadic Mikawa Lower Bound on $L(x; x^{1/2}, x^{33/64})$ -/

section DyadicMikawaLowerBound

/-- Positive linear lower bound on Goldfeld's intermediate sum $L(x; x^{1/2}, x^{33/64})$:
there exist $\delta > 0$ and $X_0 \ge 16$ such that
$\delta x \le L(x; x^{1/2}, x^{33/64})$ for all $x \ge X_0$. -/
theorem exists_pos_mul_le_goldfeldSum_rpow_half_thirtyThreeSixtyFourths :
    ∃ δ > (0 : ℝ), ∃ X₀ ≥ (16 : ℝ), ∀ {x : ℝ}, X₀ ≤ x →
      δ * x ≤ goldfeldSum x (x ^ (1 / 2 : ℝ)) (x ^ (33 / 64 : ℝ)) := by
  obtain ⟨c₀, hc₀, B, hB, X₁, hX₁, hmik⟩ :=
    PaperLib.NumberTheory.Sieve.exists_mikawa_dyadic_lower_bound_congrOne (θ₁ := 33 / 64) (A := 2)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨X₂, hX₂, hsdiff⟩ :=
    exists_one_fifth_le_sum_dyadicModuli_sdiff_vonMangoldt_div_totient B hB.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δ : ℝ := c₀ / (650 * Real.log 2)
  let X₀ : ℝ := max (max X₁ X₂) (Real.exp (4160 * Real.log 2))
  refine ⟨δ, by dsimp only [δ]; positivity, X₀,
    le_trans hX₁ (le_trans (le_max_left X₁ X₂) (le_max_left _ _)), fun {x} hx ↦ ?_⟩
  have hxX₁ : X₁ ≤ x := (le_trans (le_max_left X₁ X₂) (le_max_left _ _)).trans hx
  have hxX₂ : X₂ ≤ x := (le_trans (le_max_right X₁ X₂) (le_max_left _ _)).trans hx
  have hx_exp : Real.exp (4160 * Real.log 2) ≤ x := (le_max_right _ _).trans hx
  have hx16 : 16 ≤ x := hX₁.trans hxX₁
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : 4160 * Real.log 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let y : ℝ := Real.log x / (65 * Real.log 2)
  have hy_ge64 : 64 ≤ y := by
    dsimp only [y]
    rw [le_div_iff₀ (by positivity)]
    linarith
  let J : ℕ := ⌊y⌋₊
  have hJ_ge1 : 1 ≤ J := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hJ_real_lo : Real.log x / (130 * Real.log 2) ≤ (J : ℝ) := by
    have hsub : y - 1 < (J : ℝ) := Nat.sub_one_lt_floor y
    have hhalf : Real.log x / (130 * Real.log 2) = y / 2 := by dsimp only [y]; ring
    linarith
  let Q : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * x ^ (1 / 2 : ℝ)
  have hQ_bounds : ∀ j ∈ Finset.Icc 1 J,
      x ^ (1 / 2 : ℝ) ≤ Q j ∧ 2 * Q j ≤ x ^ (33 / 64 : ℝ) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjJ⟩
    have hx_half_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have h2j_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hj1
    have hlo : x ^ (1 / 2 : ℝ) ≤ Q j := by
      dsimp only [Q]
      nlinarith
    have hj_le_y : (j : ℝ) ≤ y := (Nat.cast_le.mpr hjJ).trans (Nat.floor_le (by linarith))
    have hj_log2 : (j : ℝ) * Real.log 2 ≤ Real.log x / 65 := by
      have hmul := mul_le_mul_of_nonneg_right hj_le_y hlog2_pos.le
      dsimp only [y] at hmul
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hlog2_pos.ne'] at hmul
    have h2Qj_pos : 0 < 2 * Q j := by dsimp only [Q]; positivity
    have hlog_2Qj : Real.log (2 * Q j) ≤ Real.log (x ^ (33 / 64 : ℝ)) := by
      have hrew : 2 * Q j = (2 : ℝ) ^ (j + 1) * x ^ (1 / 2 : ℝ) := by
        dsimp only [Q]; rw [pow_add, pow_one]; ring
      rw [hrew, Real.log_mul (by positivity) hx_half_pos.ne', Real.log_pow,
        Real.log_rpow hx_pos, Real.log_rpow hx_pos, Nat.cast_add, Nat.cast_one]
      linarith
    have hhi : 2 * Q j ≤ x ^ (33 / 64 : ℝ) := by
      rw [← Real.exp_log h2Qj_pos, ← Real.exp_log (Real.rpow_pos_of_pos hx_pos _)]
      exact Real.exp_le_exp.mpr hlog_2Qj
    exact ⟨hlo, hhi⟩
  have hdisj : (↑(Finset.Icc 1 J) : Set ℕ).PairwiseDisjoint
      (fun j ↦ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j)) := by
    intro j₁ _ j₂ _ hne
    have hstep : ∀ {a b : ℕ}, a < b →
        Disjoint (PaperLib.NumberTheory.Sieve.dyadicModuli (Q a))
          (PaperLib.NumberTheory.Sieve.dyadicModuli (Q b)) := by
      intro a b hab
      refine PaperLib.NumberTheory.Sieve.disjoint_dyadicModuli ?_
      dsimp only [Q]
      calc 2 * ((2 : ℝ) ^ a * x ^ (1 / 2 : ℝ))
          = (2 : ℝ) ^ (a + 1) * x ^ (1 / 2 : ℝ) := by rw [pow_add, pow_one]; ring
        _ ≤ (2 : ℝ) ^ b * x ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hab)
              (Real.rpow_nonneg hx_pos.le _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstep hlt
    · exact (hstep hgt).symm
  have hbiUnion_sub :
      (Finset.Icc 1 J).biUnion (fun j ↦ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j)) ⊆
      Finset.Ioc ⌊x ^ (1 / 2 : ℝ)⌋₊ ⌊x ^ (33 / 64 : ℝ)⌋₊ := by
    intro m hm
    rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hmD⟩
    rw [PaperLib.NumberTheory.Sieve.dyadicModuli_def] at hmD
    rcases hQ_bounds j hj with ⟨hlo, hhi⟩
    exact Finset.Ioc_subset_Ioc (Nat.floor_mono hlo) (Nat.floor_mono hhi) hmD
  let g : ℕ → ℝ := fun m ↦
    (ArithmeticFunction.vonMangoldt m : ℝ) * (Nat.primeCountingMod x m 1 : ℝ)
  have hshell_lb : ∀ j ∈ Finset.Icc 1 J,
      (c₀ * x / Real.log x) * (1 / 5) ≤
        ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j), g m := by
    intro j hj
    rcases hQ_bounds j hj with ⟨hlo, hhi⟩
    have hQj_pos : 0 < Q j := (Real.rpow_pos_of_pos hx_pos _).trans_le hlo
    have hQj_hi : Q j ≤ x ^ (33 / 64 : ℝ) := (by linarith : Q j ≤ 2 * Q j).trans hhi
    have h2Qj_x : 2 * Q j ≤ x := hhi.trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (33 / 64 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one x))
    let S := (PaperLib.NumberTheory.Sieve.dyadicModuli (Q j)).filter fun m : ℕ ↦
      (Nat.primeCountingMod x m 1 : ℝ) ≤ c₀ * x / ((m.totient : ℝ) * Real.log x)
    have hS_card : (S.card : ℝ) ≤ B * Q j * (Real.log x) ^ (-2 : ℝ) := hmik hxX₁ hlo hQj_hi
    have h15 : 1 / 5 ≤ ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j) \ S,
        (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ) :=
      hsdiff hxX₂ hlo h2Qj_x (Finset.filter_subset _ _) hS_card
    have hgood : ∀ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j) \ S,
        (c₀ * x / Real.log x) * ((ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ)) ≤
          g m := by
      intro m hm
      rcases Finset.mem_sdiff.mp hm with ⟨hmD, hm_notS⟩
      have hgt : c₀ * x / ((m.totient : ℝ) * Real.log x) < (Nat.primeCountingMod x m 1 : ℝ) := by
        by_contra hle
        exact hm_notS (Finset.mem_filter.mpr ⟨hmD, not_lt.mp hle⟩)
      calc (c₀ * x / Real.log x) * ((ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ))
          = (ArithmeticFunction.vonMangoldt m : ℝ) *
              (c₀ * x / ((m.totient : ℝ) * Real.log x)) := by ring
        _ ≤ g m := mul_le_mul_of_nonneg_left hgt.le ArithmeticFunction.vonMangoldt_nonneg
    calc (c₀ * x / Real.log x) * (1 / 5)
        ≤ (c₀ * x / Real.log x) *
            ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j) \ S,
              (ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ) :=
          mul_le_mul_of_nonneg_left h15 (by positivity)
      _ = ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j) \ S,
            (c₀ * x / Real.log x) *
              ((ArithmeticFunction.vonMangoldt m : ℝ) / (m.totient : ℝ)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j) \ S, g m := Finset.sum_le_sum hgood
      _ ≤ ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j), g m :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hcard_J : ((Finset.Icc 1 J).card : ℝ) = (J : ℝ) := by
    rw [Nat.card_Icc, show J + 1 - 1 = J by omega]
  calc δ * x
      = (Real.log x / (130 * Real.log 2)) * ((c₀ * x / Real.log x) * (1 / 5)) := by
        dsimp only [δ]
        field_simp [hlogx_pos.ne', hlog2_pos.ne']
        ring
    _ ≤ (J : ℝ) * ((c₀ * x / Real.log x) * (1 / 5)) :=
        mul_le_mul_of_nonneg_right hJ_real_lo (by positivity)
    _ = ∑ _j ∈ Finset.Icc 1 J, (c₀ * x / Real.log x) * (1 / 5) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_J]
    _ ≤ ∑ j ∈ Finset.Icc 1 J, ∑ m ∈ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j), g m :=
        Finset.sum_le_sum hshell_lb
    _ = ∑ m ∈ (Finset.Icc 1 J).biUnion
          (fun j ↦ PaperLib.NumberTheory.Sieve.dyadicModuli (Q j)), g m :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ goldfeldSum x (x ^ (1 / 2 : ℝ)) (x ^ (33 / 64 : ℝ)) := by
        rw [goldfeldSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun _ _ _ ↦
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)

end DyadicMikawaLowerBound

/-! ### 3. Sub-Half Upper Bounds on $L(x; x^c, x)$, Prime Progression Sums, and $T_c(x)$ -/

section SubHalfUpperBounds

/-- Uniform $(1 / 2 - \delta)$ upper bound for Goldfeld's sum $L(x; x^c, x)$ across
$33 / 64 < c < 1$. -/
theorem exists_goldfeldSum_rpow_self_le_half_sub :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1),
      ∀ {c x : ℝ}, 33 / 64 < c → c < 1 → X₀ ≤ x →
        goldfeldSum x (x ^ c) x ≤
          (1 / 2 - δ) * x + C * (x * Real.log (Real.log x) / Real.log x) := by
  obtain ⟨C, hC, X₁, hX₁, hgs⟩ :=
    exists_goldfeldSum_rpow_self_le (θ := 33 / 64) (by norm_num)
  obtain ⟨δ₀, hδ₀, X₂, _, hlb⟩ := exists_pos_mul_le_goldfeldSum_rpow_half_thirtyThreeSixtyFourths
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨δ, hδ_mem, C, hC, max X₁ X₂, hX₁.trans (le_max_left _ _), fun {c x} hc_lo hc_hi hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (hX₁.trans ((le_max_left _ _).trans hx))
  have hδ_le : δ * x ≤ δ₀ * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx_pos.le
  have h1 := hgs hc_lo.le hc_hi ((le_max_left _ _).trans hx)
  have h2 := hδ_le.trans (hlb ((le_max_right _ _).trans hx))
  linarith

/-- Uniform $(1 / 2 - \delta)$ upper bound for the prime-modulus progression sum
$\sum_{x^c \le q \le x} \pi(x; q, 1) \log q$ across $3 / 4 < c < 1$. -/
theorem exists_sum_primesLE_primeCountingMod_mul_log_le_half_sub :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1),
      ∀ {c x : ℝ}, 3 / 4 < c → c < 1 → X₀ ≤ x →
        (∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ)),
          (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) ≤
          (1 / 2 - δ) * x + C * (x * Real.log (Real.log x) / Real.log x) := by
  obtain ⟨δ, hδ_mem, C₁, hC₁, X₁, hX₁, hgs⟩ := exists_goldfeldSum_rpow_self_le_half_sub
  obtain ⟨C₂, hC₂, htr⟩ := exists_abs_sum_primesLE_primeCountingMod_mul_log_sub_goldfeldSum_le
  let X₀ : ℝ := max X₁ (Real.exp 6144)
  refine ⟨δ, hδ_mem, C₁ + C₂, by positivity, X₀, hX₁.trans (le_max_left _ _),
    fun {c x} hc_lo hc_hi hx ↦ ?_⟩
  have hxX₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp 6144 ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp 6144]
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : 6144 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx_gt_ee : Real.exp (Real.exp 1) < x :=
    (Real.exp_lt_exp.mpr
      (by linarith [exp_one_lt_four_and_exp_two_lt_sixteen.1] : Real.exp 1 < 6144)).trans_le hx_exp
  have hll_gt1 : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx_gt_ee
  have hlog3_le_qtr : (Real.log x) ^ 3 ≤ x ^ (1 / 4 : ℝ) := by
    have hexp_qtr : Real.exp (Real.log x / 4) = x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    have hpow := Real.pow_div_factorial_le_exp (Real.log x / 4) (by positivity) 4
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by
      exact_mod_cast (by decide : (4 : ℕ).factorial = 24)
    rw [hfac, hexp_qtr] at hpow
    calc (Real.log x) ^ 3
        ≤ (Real.log x) ^ 3 * (Real.log x / 6144) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div (by norm_num)).mpr hlogx_ge)
      _ = (Real.log x / 4) ^ 4 / 24 := by ring
      _ ≤ x ^ (1 / 4 : ℝ) := hpow
  have htail_le : x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 ≤
      x * Real.log (Real.log x) / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    calc x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 * Real.log x
        = x ^ (3 / 4 : ℝ) * (Real.log x) ^ 3 := by ring
      _ ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog3_le_qtr (Real.rpow_nonneg hx_pos.le _)
      _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ x * Real.log (Real.log x) := le_mul_of_one_le_right hx_pos.le hll_gt1.le
  have h1 := hgs (by linarith : (33 / 64 : ℝ) < c) hc_hi hxX₁
  have h2 := (le_abs_self _).trans (htr hc_lo hc_hi hx2)
  have h3 : C₂ * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 ≤
      C₂ * (x * Real.log (Real.log x) / Real.log x) := by
    calc C₂ * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2
        = C₂ * (x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2) := by ring
      _ ≤ C₂ * (x * Real.log (Real.log x) / Real.log x) :=
          mul_le_mul_of_nonneg_left htail_le hC₂.le
  linarith

/-- Upper bound on $T_c(x)$ (`Nat.shiftedPrimeLargeFactorCount x c`) for $3 / 4 < c < 1$: there
exists an absolute constant $\delta \in (0, 1 / 2)$ such that for every $c \in (3 / 4, 1)$,
$T_c(x) \le \frac{1}{c}(1 / 2 - \delta) \frac{x}{\log x} +
O_c\bigl(\frac{x \log \log x}{(\log x)^2}\bigr)$. -/
theorem exists_shiftedPrimeLargeFactorCount_le_inv_mul_half_sub :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ {c : ℝ}, 3 / 4 < c → c < 1 →
      ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1), ∀ {x : ℝ}, X₀ ≤ x →
        (Nat.shiftedPrimeLargeFactorCount x c : ℝ) ≤
          (1 / c) * (1 / 2 - δ) * (x / Real.log x) +
            C * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
  obtain ⟨δ, hδ_mem, C₁, hC₁, X₁, hX₁, hsum⟩ :=
    exists_sum_primesLE_primeCountingMod_mul_log_le_half_sub
  refine ⟨δ, hδ_mem, fun {c} hc_lo hc_hi ↦ ?_⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨C₂, hC₂, X₂, hX₂, hT⟩ :=
    exists_shiftedPrimeLargeFactorCount_le_inv_mul_log_sum_add hc0 hc_hi
  refine ⟨C₁ / c + C₂, by positivity, max X₁ X₂, hX₁.trans (le_max_left _ _), fun {x} hx ↦ ?_⟩
  have hx1 : 1 < x :=
    (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le (hX₁.trans ((le_max_left _ _).trans hx))
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hb_T := hT ((le_max_right _ _).trans hx)
  have hb_S := hsum hc_lo hc_hi ((le_max_left _ _).trans hx)
  have hmul := mul_le_mul_of_nonneg_left hb_S (by positivity : 0 ≤ 1 / (c * Real.log x))
  have hrew : 1 / (c * Real.log x) *
      ((1 / 2 - δ) * x + C₁ * (x * Real.log (Real.log x) / Real.log x)) =
      (1 / c) * (1 / 2 - δ) * (x / Real.log x) +
        (C₁ / c) * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
    field_simp [hc0.ne', hlogx_pos.ne']
  rw [hrew] at hmul
  linarith [show (C₁ / c + C₂) * (x * Real.log (Real.log x) / (Real.log x) ^ 2) =
    (C₁ / c) * (x * Real.log (Real.log x) / (Real.log x) ^ 2) +
      C₂ * (x * Real.log (Real.log x) / (Real.log x) ^ 2) by ring]

end SubHalfUpperBounds

/-! ### 4. Main Upper-Density Theorem, Boundary Limit, and Disproof of Chen–Chen's Conjecture -/

section MainTheoremAndDisproof

/-- Quantitative main result on $[4 / 5, 1)$: there exist $c \in [4 / 5, 1)$ and $\eta < 1 / 2$
such that $T_c(x) / \pi(\lfloor x \rfloor_+) \le \eta$ eventually as $x \to \infty$, and
consequently $\limsup_{x \to \infty} T_c(x) / \pi(\lfloor x \rfloor_+) < 1 / 2$. -/
theorem exists_mem_Ico_four_fifths_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half :
    ∃ c ∈ Set.Ico (4 / 5 : ℝ) 1, ∃ η < (1 / 2 : ℝ),
      (∀ᶠ x in Filter.atTop,
        (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ η) ∧
      Filter.limsup
        (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
        Filter.atTop < 1 / 2 := by
  obtain ⟨δ, ⟨hδ0, hδ_half⟩, hT_all⟩ := exists_shiftedPrimeLargeFactorCount_le_inv_mul_half_sub
  let c : ℝ := max (1 - δ) (4 / 5)
  have hc_ge : 4 / 5 ≤ c := le_max_right _ _
  have hc_lt1 : c < 1 := max_lt (by linarith) (by norm_num)
  have hc_pos : 0 < c := by linarith
  have hc_1δ : 1 - δ ≤ c := le_max_left _ _
  obtain ⟨C, hC, X₀, hX₀, hT⟩ := hT_all (by linarith : (3 / 4 : ℝ) < c) hc_lt1
  let α : ℝ := (1 / c) * (1 / 2 - δ)
  have hα_pos : 0 < α := by
    dsimp only [α]
    exact mul_pos (one_div_pos.mpr hc_pos) (by linarith)
  have hα_lt_half : α < 1 / 2 := by
    dsimp only [α]
    rw [one_div_mul_eq_div, div_lt_iff₀ hc_pos]
    linarith
  let η : ℝ := (α + 1 / 2) / 2
  let β : ℝ := (α + η) / 2
  have hη_lt_half : η < 1 / 2 := by dsimp only [η]; linarith
  have hα_lt_β : α < β := by dsimp only [β, η]; linarith
  have hβ_lt_η : β < η := by dsimp only [β, η]; linarith
  have hη_pos : 0 < η := by linarith
  have hβ_div_lt1 : β / η < 1 := (div_lt_one hη_pos).mpr hβ_lt_η
  have hev_pnt : ∀ᶠ x : ℝ in Filter.atTop,
      β / η < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) :=
    Nat.tendsto_primeCounting_floor_div_div_log.eventually (eventually_gt_nhds hβ_div_lt1)
  let X₁ : ℝ := max X₀ (Real.exp ((2 * C / (β - α)) ^ 2))
  have hev : ∀ᶠ x in Filter.atTop,
      (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ η := by
    filter_upwards [Filter.eventually_ge_atTop X₁, hev_pnt] with x hx hpnt
    have hxX₀ : X₀ ≤ x := (le_max_left _ _).trans hx
    have hx_exp : Real.exp ((2 * C / (β - α)) ^ 2) ≤ x := (le_max_right _ _).trans hx
    have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le (hX₀.trans hxX₀)
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
    have hquot_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlogx_pos
    have hsqrt_ge : 2 * C / (β - α) ≤ Real.sqrt (Real.log x) := by
      have hlog_ge : (2 * C / (β - α)) ^ 2 ≤ Real.log x := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C / (β - α))]
      exact Real.sqrt_le_sqrt hlog_ge
    have herr_le : C * (Real.log (Real.log x) / Real.log x) ≤ β - α := by
      have hsub_pos : 0 < β - α := sub_pos.mpr hα_lt_β
      calc C * (Real.log (Real.log x) / Real.log x)
          ≤ C * (2 / Real.sqrt (Real.log x)) :=
            mul_le_mul_of_nonneg_left (log_div_self_le_two_div_sqrt hlogx_pos) hC.le
        _ ≤ C * (2 / (2 * C / (β - α))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge) hC.le
        _ = β - α := by field_simp [hC.ne', hsub_pos.ne']
    have hT_β : (Nat.shiftedPrimeLargeFactorCount x c : ℝ) ≤ β * (x / Real.log x) := by
      have h1 := hT hxX₀
      have hrew : C * (x * Real.log (Real.log x) / (Real.log x) ^ 2) =
          C * (Real.log (Real.log x) / Real.log x) * (x / Real.log x) := by
        field_simp [hlogx_pos.ne']
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right herr_le hquot_pos.le
      dsimp only [α] at h2
      linarith
    have hpi_lo : (β / η) * (x / Real.log x) < (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
      (lt_div_iff₀ hquot_pos).mp hpnt
    have hpi_pos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
      lt_trans (by positivity) hpi_lo
    rw [div_le_iff₀ hpi_pos]
    calc (Nat.shiftedPrimeLargeFactorCount x c : ℝ)
        ≤ β * (x / Real.log x) := hT_β
      _ = η * ((β / η) * (x / Real.log x)) := by field_simp [hη_pos.ne']
      _ ≤ η * (Nat.primeCounting ⌊x⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hpi_lo.le hη_pos.le
  refine ⟨c, ⟨hc_ge, hc_lt1⟩, η, hη_lt_half, hev, ?_⟩
  exact (Filter.limsup_le_of_le
    (isCoboundedUnder_le_shiftedPrimeLargeFactorCount_div_primeCounting c) hev).trans_lt
    hη_lt_half

/-- Existence of an exponent $c \in (0, 1)$ for which
$\limsup_{x \to \infty} T_c(x) / \pi(\lfloor x \rfloor_+) < 1 / 2$. -/
theorem exists_mem_Ioo_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Filter.limsup
        (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
        Filter.atTop < 1 / 2 := by
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, _, _, _, hlim⟩ :=
    exists_mem_Ico_four_fifths_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half
  exact ⟨c, ⟨by linarith, hc_hi⟩, hlim⟩

/-- Existence of an absolute constant $c < 1$ such that
$\limsup_{x \to \infty} T_c(x) / \pi(\lfloor x \rfloor_+) < 1 / 2$. -/
theorem exists_lt_one_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half :
    ∃ c < (1 : ℝ),
      Filter.limsup
        (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
        Filter.atTop < 1 / 2 := by
  obtain ⟨c, ⟨_, hc_hi⟩, hlim⟩ :=
    exists_mem_Ioo_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half
  exact ⟨c, hc_hi, hlim⟩

/-- For any nonpositive exponent $c \le 0$, every prime $p \ge 2$ satisfies
$p^c \le 1 \le P^+(p - 1)$, so $T_c(x) / \pi(\lfloor x \rfloor_+) \to 1$ as $x \to \infty$
(confirming under standard Lean axioms that $\limsup < 1 / 2$ automatically forces $c > 0$). -/
theorem tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_nonpos {c : ℝ} (hc : c ≤ 0) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx2
  have hfin : Nat.shiftedPrimeLargeFactorFinset x c = Nat.primesLE ⌊x⌋₊ := by
    ext p
    rw [Nat.mem_shiftedPrimeLargeFactorFinset_iff, Nat.mem_primesLE]
    refine ⟨fun ⟨hpr, hpx, _⟩ ↦ ⟨(Nat.le_floor_iff (by linarith)).mpr hpx, hpr⟩, ?_⟩
    rintro ⟨hpx, hpr⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
    have hmax1 : 1 ≤ (p - 1).maxPrimeFac :=
      Nat.one_le_maxPrimeFac_iff.mpr (Nat.sub_pos_of_lt hpr.one_lt)
    exact ⟨hpr, (Nat.le_floor_iff (by linarith)).mp hpx,
      (Real.rpow_le_one_of_one_le_of_nonpos hp1 hc).trans (by exact_mod_cast hmax1)⟩
  have heq : Nat.shiftedPrimeLargeFactorCount x c = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.shiftedPrimeLargeFactorCount_def, hfin, Nat.primesLE_card_eq_primeCounting]
  have hpi_pos : 0 < Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, Finset.card_pos]
    exact ⟨2, Nat.mem_primesLE.mpr ⟨Nat.le_floor hx2, Nat.prime_two⟩⟩
  have hpi_ne : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpi_pos.ne'
  rw [heq, div_self hpi_ne]

/-- Disproof of the Chen–Chen conjecture at $k = 1$
(`Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt 1`): there exists $c \in [1 / 2, 1)$
violating $T_c(x) \ge \frac{1}{2} \frac{x}{\log x} + o\bigl(\frac{x}{\log x}\bigr)$. -/
theorem not_chenChenShiftedPrimeConjectureAt_one : ¬ ChenChenShiftedPrimeConjectureAt 1 := by
  intro h1
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, η, hη_lt, hev_hi, _⟩ :=
    exists_mem_Ico_four_fifths_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half
  have hc_Ico : c ∈ Set.Ico (1 / (((1 : ℕ) : ℝ) + 1)) (1 / ((1 : ℕ) : ℝ)) :=
    ⟨by norm_num; linarith, by simpa using hc_hi⟩
  let η' : ℝ := max η 0
  have hη'_nn : 0 ≤ η' := le_max_right _ _
  have hη'_lt : η' < 1 / 2 := max_lt hη_lt (by norm_num)
  let ε : ℝ := (1 / 2 - η') / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hev_lo := (chenChenShiftedPrimeConjectureAt_iff_eventually_ge 1).mp h1 c hc_Ico ε hε_pos
  have hev_pnt : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 1 + ε / 2 :=
    Nat.tendsto_primeCounting_floor_div_div_log.eventually
      (eventually_lt_nhds (by linarith : (1 : ℝ) < 1 + ε / 2))
  have hfalse : ∀ᶠ _x : ℝ in Filter.atTop, False := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hev_hi, hev_lo, hev_pnt] with
      x hx2 hhi hlo hpnt
    have hquot_pos : 0 < x / Real.log x :=
      _root_.div_pos (by linarith) (Real.log_pos (by linarith))
    have hpi_hi : (Nat.primeCounting ⌊x⌋₊ : ℝ) < (1 + ε / 2) * (x / Real.log x) :=
      (div_lt_iff₀ hquot_pos).mp hpnt
    have hT_le_η' : (Nat.shiftedPrimeLargeFactorCount x c : ℝ) ≤
        η' * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      rcases eq_or_ne (Nat.primeCounting ⌊x⌋₊) 0 with h0 | hne
      · have hle := shiftedPrimeLargeFactorCount_le_primeCounting c x
        rw [h0, Nat.le_zero] at hle
        simp [hle, h0]
      · have hpos : 0 < (Nat.primeCounting ⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        exact (div_le_iff₀ hpos).mp (hhi.trans (le_max_left η 0))
    have hT_upper : (Nat.shiftedPrimeLargeFactorCount x c : ℝ) ≤
        η' * (1 + ε / 2) * (x / Real.log x) := by
      calc (Nat.shiftedPrimeLargeFactorCount x c : ℝ)
          ≤ η' * (Nat.primeCounting ⌊x⌋₊ : ℝ) := hT_le_η'
        _ ≤ η' * ((1 + ε / 2) * (x / Real.log x)) :=
            mul_le_mul_of_nonneg_left hpi_hi.le hη'_nn
        _ = η' * (1 + ε / 2) * (x / Real.log x) := by ring
    have hT_lower : (1 / 2 - ε) * (x / Real.log x) ≤
        (Nat.shiftedPrimeLargeFactorCount x c : ℝ) := by
      have hrew : (1 : ℝ) - 1 / (((1 : ℕ) : ℝ) + 1) - ε = 1 / 2 - ε := by norm_num
      rwa [hrew] at hlo
    have hcoef_lt : η' * (1 + ε / 2) < 1 / 2 - ε := by
      dsimp only [ε]
      nlinarith
    have hstrict := mul_lt_mul_of_pos_right hcoef_lt hquot_pos
    linarith
  rcases hfalse.exists with ⟨_, h⟩
  exact h

/-- Disproof of the global Chen–Chen conjecture
(`Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjecture`) across $k \ge 1$. -/
theorem not_chenChenShiftedPrimeConjecture : ¬ ChenChenShiftedPrimeConjecture := by
  intro h
  exact not_chenChenShiftedPrimeConjectureAt_one
    (chenChenShiftedPrimeConjecture_def.mp h 1 le_rfl)

end MainTheoremAndDisproof

end Papers.arxiv_2208_11316
