module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09410.Basic

import Papers.arxiv_2207_09410.LowerBound
import Papers.arxiv_2207_09410.UpperBound

/-!
# Elementary Proof of the Hardy–Ramanujan Asymptotic for $\log Q(n)$ (`arXiv:2207.09410`)

Main asymptotic theorem for Asaf Cohen Antonir and Asaf Shapira, *An Elementary Proof of a Theorem
of Hardy and Ramanujan* (`arXiv:2207.09410`), combining the elementary inductive upper bound of
Section 2 (`eventually_log_primeExpAntitoneCount_le`) and the elementary inductive lower bound
of Section 4 (`eventually_log_primeExpAntitoneCount_ge`) to establish Hardy and Ramanujan's
asymptotic formula
$$\log Q(n) \sim \frac{2\pi}{\sqrt{3}} \sqrt{\frac{\log n}{\log \log n}} \qquad (n \to \infty)$$
without invoking the Prime Number Theorem or Tauberian machinery.

We also bridge the Section 1 primorial-product counting function $Q(n)$
(`primeExpAntitoneCount`) directly to both formulations of the prime-factorization condition in
the Abstract (`IsPrimeExpAntitone` and explicit non-increasing prime-power products
$q = \prod_{i=1}^{t} p_i^{a_i}$ with $a_1 \ge a_2 \ge \dots \ge a_t$, both for $t \in \mathbb{N}$
and with the explicit Abstract/Section 1 convention $t \ge 1$), transferring the headline
asymptotic equivalence to each formulation and recording that $\log Q(n) \to \infty$ and
$Q(n) \to \infty$ as $n \to \infty$.

## Main declarations

* `primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone`: equality of `primeExpAntitoneCount n`
  with the cardinality of $\{q \in \mathbb{N} \mid 1 \le q \le n \wedge
  \text{`IsPrimeExpAntitone` } q\}$.
* `primeExpAntitoneCount_eq_ncard_prod_prime_pow`,
  `primeExpAntitoneCount_eq_ncard_prod_prime_pow_pos`: equality of `primeExpAntitoneCount n`
  with the cardinality of integers $1 \le q \le n$ expressible as $\prod_{i=1}^{t} p_i^{a_i}$ with
  $a_1 \ge a_2 \ge \dots \ge a_t$ (and explicitly with $t \ge 1$).
* `tendsto_log_primeExpAntitoneCount_div`: ratio-limit form
  $\lim_{n \to \infty} \frac{\log Q(n)}{(2\pi / \sqrt{3}) \sqrt{\log n / \log \log n}} = 1$.
* `log_primeExpAntitoneCount_isEquivalent`: asymptotic equivalence
  $\log Q(n) \sim \frac{2\pi}{\sqrt{3}} \sqrt{\frac{\log n}{\log \log n}}$ as $n \to \infty$.
* `log_ncard_isPrimeExpAntitone_isEquivalent`,
  `log_ncard_prod_prime_pow_isEquivalent`,
  `log_ncard_prod_prime_pow_pos_isEquivalent`: the Hardy–Ramanujan asymptotic stated directly on
  the prime-factorization counting formulations of $Q(n)$.
* `tendsto_log_primeExpAntitoneCount_atTop`, `tendsto_primeExpAntitoneCount_atTop`:
  divergence $\log Q(n) \to \infty$ and $Q(n) \to \infty$ as $n \to \infty$.

## Source correspondence

* Abstract (lines 137–142) & Section 1 (line 158, equivalence of the primorial-product and
  prime-factorization definitions of $Q(n)$):
  `primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone`,
  `primeExpAntitoneCount_eq_ncard_prod_prime_pow`,
  `primeExpAntitoneCount_eq_ncard_prod_prime_pow_pos`,
  `log_ncard_isPrimeExpAntitone_isEquivalent`,
  `log_ncard_prod_prime_pow_isEquivalent`,
  `log_ncard_prod_prime_pow_pos_isEquivalent`.
* Abstract (lines 140–142) & Section 1 `\label{eqHR}` (lines 161–163):
  `tendsto_log_primeExpAntitoneCount_div`,
  `log_primeExpAntitoneCount_isEquivalent`,
  `tendsto_log_primeExpAntitoneCount_atTop`,
  `tendsto_primeExpAntitoneCount_atTop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09410

open Nat

/-! ### 1. Equivalence with the prime-factorization counting formulations -/

/-- The primorial-product counting function `primeExpAntitoneCount n` equals the
cardinality of $\{q \in \mathbb{N} \mid 1 \le q \le n \wedge \text{`IsPrimeExpAntitone` } q\}$.
-/
theorem primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone (n : ℕ) :
    primeExpAntitoneCount n =
      {q : ℕ | 1 ≤ q ∧ q ≤ n ∧ IsPrimeExpAntitone q}.ncard := by
  rw [primeExpAntitoneCount_eq_ncard]
  congr 1
  ext q
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
    mem_primeExpAntitoneSet_iff_isPrimeExpAntitone]
  tauto

/-- The counting function `primeExpAntitoneCount n` equals the number of integers
$1 \le q \le n$ expressible as a prime-power product $q = \prod_{i=1}^{t} p_i^{a_i}$ with
non-increasing exponents $a_1 \ge a_2 \ge \dots \ge a_t$. -/
theorem primeExpAntitoneCount_eq_ncard_prod_prime_pow (n : ℕ) :
    primeExpAntitoneCount n =
      {q : ℕ | 1 ≤ q ∧ q ≤ n ∧
        ∃ (t : ℕ) (a : ℕ → ℕ),
          (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → a j ≤ a i) ∧
          q = ∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i}.ncard := by
  rw [primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, isPrimeExpAntitone_iff_exists_prod_prime_pow]

/-- The counting function `primeExpAntitoneCount n` equals the number of integers
$1 \le q \le n$ expressible as a prime-power product $q = \prod_{i=1}^{t} p_i^{a_i}$ with
$t \ge 1$ and non-increasing exponents $a_1 \ge a_2 \ge \dots \ge a_t$. -/
theorem primeExpAntitoneCount_eq_ncard_prod_prime_pow_pos (n : ℕ) :
    primeExpAntitoneCount n =
      {q : ℕ | 1 ≤ q ∧ q ≤ n ∧
        ∃ (t : ℕ) (a : ℕ → ℕ), 1 ≤ t ∧
          (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → a j ≤ a i) ∧
          q = ∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i}.ncard := by
  rw [primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, isPrimeExpAntitone_iff_exists_prod_prime_pow_pos]

/-! ### 2. The Hardy–Ramanujan asymptotic for $\log Q(n)$ -/

private lemma two_pi_div_sqrt_three_pos : 0 < 2 * Real.pi / Real.sqrt 3 :=
  _root_.div_pos (mul_pos zero_lt_two Real.pi_pos) (Real.sqrt_pos.mpr (by norm_num))

private lemma eventually_hrScale_pos :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually_gt_atTop 0, hloglog.eventually_gt_atTop 0] with n hL hLL
  exact mul_pos two_pi_div_sqrt_three_pos (Real.sqrt_pos.mpr (_root_.div_pos hL hLL))

private lemma tendsto_hrScale_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hlog.eventually_gt_atTop 0,
        hloglog.eventually_ge_atTop (4 * max b 0 ^ 2 + 1)] with n hL hLL
    set L : ℝ := Real.log (Real.log (n : ℝ))
    have hL_pos : 0 < L := by nlinarith [sq_nonneg (max b 0)]
    have hexp_eq : Real.exp L = Real.log (n : ℝ) := Real.exp_log hL
    have hhalf : L / 2 ≤ Real.exp (L / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (L / 2))
    have hsq_le : L ^ 2 / 4 ≤ Real.log (n : ℝ) := by
      calc
        L ^ 2 / 4 = (L / 2) * (L / 2) := by ring
        _ ≤ Real.exp (L / 2) * Real.exp (L / 2) :=
          mul_le_mul hhalf hhalf (by linarith) (Real.exp_pos _).le
        _ = Real.exp L := by rw [← Real.exp_add, add_halves]
        _ = Real.log (n : ℝ) := hexp_eq
    have hdiv_ge : max b 0 ^ 2 ≤ Real.log (n : ℝ) / L := by
      have h1 : max b 0 ^ 2 ≤ L / 4 := by linarith
      have h2 : L / 4 ≤ Real.log (n : ℝ) / L := by
        rw [div_le_div_iff₀ (by norm_num) hL_pos]
        linarith
      exact h1.trans h2
    calc
      b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (Real.log (n : ℝ) / L) := Real.sqrt_le_sqrt hdiv_ge
  exact hsqrt.const_mul_atTop two_pi_div_sqrt_three_pos

/-- Ratio-limit formulation of the Hardy–Ramanujan asymptotic for $\log Q(n)$: as $n \to \infty$,
$$\frac{\log Q(n)}{\frac{2\pi}{\sqrt{3}} \sqrt{\frac{\log n}{\log \log n}}} \longrightarrow 1.$$ -/
theorem tendsto_log_primeExpAntitoneCount_div :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (primeExpAntitoneCount n : ℝ) /
        ((2 * Real.pi / Real.sqrt 3) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))))
      Filter.atTop (nhds 1) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hε : 0 < (1 - b) / 2 := by linarith
    filter_upwards [eventually_hrScale_pos, eventually_log_primeExpAntitoneCount_ge hε]
      with n hg hge
    rw [lt_div_iff₀ hg]
    have hdiff : 0 < ((1 - (1 - b) / 2) - b) *
        ((2 * Real.pi / Real.sqrt 3) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
      mul_pos (by linarith) hg
    linarith
  · have hε : 0 < (b - 1) / 2 := by linarith
    filter_upwards [eventually_hrScale_pos, eventually_log_primeExpAntitoneCount_le hε]
      with n hg hle
    rw [div_lt_iff₀ hg]
    have hdiff : 0 < (b - (1 + (b - 1) / 2)) *
        ((2 * Real.pi / Real.sqrt 3) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
      mul_pos (by linarith) hg
    linarith

/-- Hardy–Ramanujan asymptotic formula for the number $Q(n)$ (`primeExpAntitoneCount n`) of
integers $1 \le q \le n$ with non-increasing prime factorization exponents:
$$\log Q(n) \sim \frac{2\pi}{\sqrt{3}} \sqrt{\frac{\log n}{\log \log n}} \qquad (n \to \infty).$$ -/
theorem log_primeExpAntitoneCount_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.log (primeExpAntitoneCount n : ℝ))
      (fun n : ℕ ↦ (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_log_primeExpAntitoneCount_div

/-- Hardy–Ramanujan asymptotic formula stated directly on the prime-factorization valuation count
$|\{q \in \mathbb{N} \mid 1 \le q \le n \wedge \text{`IsPrimeExpAntitone` } q\}|$. -/
theorem log_ncard_isPrimeExpAntitone_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.log ({q : ℕ | 1 ≤ q ∧ q ≤ n ∧ IsPrimeExpAntitone q}.ncard : ℝ))
      (fun n : ℕ ↦ (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  simpa only [primeExpAntitoneCount_eq_ncard_isPrimeExpAntitone] using
    log_primeExpAntitoneCount_isEquivalent

/-- Hardy–Ramanujan asymptotic formula stated directly on the explicit prime-power product count of
integers $1 \le q \le n$ expressible as $q = \prod_{i=1}^{t} p_i^{a_i}$ with
$a_1 \ge a_2 \ge \dots \ge a_t$. -/
theorem log_ncard_prod_prime_pow_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.log ({q : ℕ | 1 ≤ q ∧ q ≤ n ∧
        ∃ (t : ℕ) (a : ℕ → ℕ),
          (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → a j ≤ a i) ∧
          q = ∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i}.ncard : ℝ))
      (fun n : ℕ ↦ (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  simpa only [primeExpAntitoneCount_eq_ncard_prod_prime_pow] using
    log_primeExpAntitoneCount_isEquivalent

/-- Hardy–Ramanujan asymptotic formula stated directly on the explicit $t \ge 1$ prime-power
product count of integers $1 \le q \le n$ expressible as $q = \prod_{i=1}^{t} p_i^{a_i}$ with
$t \ge 1$ and $a_1 \ge a_2 \ge \dots \ge a_t$. -/
theorem log_ncard_prod_prime_pow_pos_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.log ({q : ℕ | 1 ≤ q ∧ q ≤ n ∧
        ∃ (t : ℕ) (a : ℕ → ℕ), 1 ≤ t ∧
          (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → a j ≤ a i) ∧
          q = ∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i}.ncard : ℝ))
      (fun n : ℕ ↦ (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
  simpa only [primeExpAntitoneCount_eq_ncard_prod_prime_pow_pos] using
    log_primeExpAntitoneCount_isEquivalent

/-! ### 3. Divergence of $\log Q(n)$ and $Q(n)$ -/

/-- The real logarithm $\log Q(n)$ tends to $+\infty$ as $n \to \infty$. -/
theorem tendsto_log_primeExpAntitoneCount_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (primeExpAntitoneCount n : ℝ))
      Filter.atTop Filter.atTop :=
  log_primeExpAntitoneCount_isEquivalent.tendsto_atTop_iff.mpr tendsto_hrScale_atTop

/-- The counting function $Q(n)$ (`primeExpAntitoneCount n`) tends to $+\infty$ as
$n \to \infty$. -/
theorem tendsto_primeExpAntitoneCount_atTop :
    Filter.Tendsto primeExpAntitoneCount Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
      tendsto_log_primeExpAntitoneCount_atTop.eventually_ge_atTop (b : ℝ)] with n hn1 hlog
  have hQ_pos : 0 < (primeExpAntitoneCount n : ℝ) :=
    Nat.cast_pos.mpr (primeExpAntitoneCount_pos hn1)
  have hlog_le :
      Real.log (primeExpAntitoneCount n : ℝ) ≤ (primeExpAntitoneCount n : ℝ) :=
    (Real.log_le_sub_one_of_pos hQ_pos).trans (by linarith)
  exact Nat.cast_le.mp (hlog.trans hlog_le)

end Papers.arxiv_2207_09410
