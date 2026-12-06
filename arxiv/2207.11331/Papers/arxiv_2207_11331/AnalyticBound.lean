module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v1, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11331.PadovanFibonacci
public import Papers.arxiv_2207_11331.TranscendentalTools

import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Analytic Upper Bound via Matveev's Theorem on Linear Forms in Logarithms

This module formalizes the Section 3 setup and Section 3.1 analytic bound for Pagdame Tiebekabe
and Serge Adonsou, *On Pillai's problem involving two linear recurrent sequences : Padovan and
Fibonacci* (`arXiv:2207.11331v1`). Monotonicity reductions, exponential and logarithmic bounds,
degree-6 field constructions over $\mathbb{K} = \mathbb{Q}(\sqrt{5}, \alpha)$, $\mathbb{Q}$-linear
independence and nonvanishing of $\Lambda, \Lambda_1, \Lambda_2, \Lambda_3$, Mahler/Weil height
evaluations, and Binet tail bounds are proved under standard Lean axioms; the three-stage Matveev
bootstrap specializes `PaperLib.Real.matveev_linearForm_log` (derived from the registered `PaperLib`
megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`).

## Main declarations

* `pillai_ne_m_of_ne_pair`, `pillai_lt_n_of_lt_m`, `pillai_goldenRatio_lt_padovanAlpha`,
  `pillai_padovanAlpha_lt_goldenRatio`
* `not_printed_bound_n_twentyFour_fifteen`, `pillai_bound_n`, `pillai_m_lt_two_n`,
  `pillai_m_le_two_n`
* `padovanFibField`, `finrank_padovanFibField`, `eq_zero_of_add_mul_sqrt5_eq_sqrt5_mul`,
  `irrat_log_goldenRatio_div_log_padovanAlpha`
* `pillai_lambda_ne_zero`, `pillai_lambda1_ne_zero`, `pillai_lambda2_ne_zero`,
  `pillai_lambda3_ne_zero`
* `absLogHeight_goldenRatio`, `absLogHeight_padovanAlpha`, `absLogHeight_padovanCoeffA`,
  `six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_lt`
* `pillai_tail_bound`, `pillai_lambda_abs_lt`, `pillai_lambda1_abs_lt`, `pillai_lambda2_abs_lt`,
  `pillai_lambda3_abs_lt`, `pillai_step1_min_lt`, `pillai_step2_max_lt`, `pillai_step3_log_bound`,
  `pillai_analytic_bound`

## Source correspondence

* `main.tex`, Section 3, lines 227–250:
  `\eqref{ppeq:Fibonacci_2}`, `\eqref{ppeq:maj_n}`, `\eqref{ppeq:min_n}`, `\eqref{ppeq:bound_n}`,
  and $m < 2n$.
* `main.tex`, Section 3.1, lines 251–471:
  `\eqref{ppnumer_ineq}`, `\eqref{ppeq:Lambda}`, $\mathbb{K} = \mathbb{Q}(\sqrt{5}, \alpha)$,
  heights, nonvanishing, `\eqref{eq:Lambda_1}`, `\eqref{ppeq:Lambda_2}`, `\eqref{min}`,
  `\eqref{max}`, `\eqref{eq:lambda_3}`, and analytic upper bound $n < 7 \cdot 10^{47}$.

## Formalization Notes

* Section 3, Eq. (11) (`\eqref{ppeq:bound_n}`, `main.tex` L245): $m - 1$ and $m - 7$ are
  transposed (`not_printed_bound_n_twentyFour_fifteen`; repaired in `pillai_bound_n`).
* Section 3.1, Eq. (15)/(17b) (`\eqref{ppmaj_h(gamma_1)}`, `\eqref{max}`, `main.tex` L359–373,
  L433): Case 1 rounds down $4.225 \cdot 10^{13}$ to $4.22 \cdot 10^{13}$ (`pillai_step2_max_lt`).
* Section 3.1 (`main.tex` L468–470): omits $\log \delta$ when comparing $\log |\Lambda_3|$ with
  Eq. (18); `pillai_step3_log_bound` and `pillai_analytic_bound` give $n < 7 \cdot 10^{47}$.
-/

public section

namespace Papers.arxiv_2207_11331

open scoped Polynomial IntermediateField

/-! ## 1. Tight Numerical Enclosures for Radicals and Logarithms -/

private lemma sqrt5_tight_bounds : 2.23606 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt3_tight_bounds : 1.73205 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.732051 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

private lemma goldenRatio_tight_bounds :
    1.61803 < Real.goldenRatio ∧ Real.goldenRatio < 1.61804 := by
  rw [Real.goldenRatio]
  exact ⟨by linarith [sqrt5_tight_bounds.1], by linarith [sqrt5_tight_bounds.2]⟩

private lemma abs_goldenConj_lt : |Real.goldenConj| < 0.61804 := by
  rw [Real.goldenConj, abs_lt]
  exact ⟨by linarith [sqrt5_tight_bounds.2], by linarith [sqrt5_tight_bounds.1]⟩

private lemma padovanAlpha_very_tight_bounds :
    1.32471 < padovanAlpha ∧ padovanAlpha < 1.32472 := by
  constructor <;> nlinarith [padovanAlpha_pos, padovanAlpha_pow_three, sq_nonneg padovanAlpha]

private lemma padovanAlpha_pow_four_gt : (3.079 : ℝ) < padovanAlpha ^ 4 := by
  have h4 : padovanAlpha ^ 4 = padovanAlpha ^ 2 + padovanAlpha := by
    linear_combination padovanAlpha * padovanAlpha_pow_three
  rw [h4]; nlinarith [padovanAlpha_tight_bounds.1]

private lemma atanhTaylor_two_eq (u : ℝ) : atanhTaylor u 2 = 2 * (u + u ^ 3 / 3) := by
  rw [atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_zero_right]; norm_num; ring

private lemma atanhTaylor_four_eq (u : ℝ) :
    atanhTaylor u 4 = 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) := by
  rw [atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ, atanhTaylor_succ,
    atanhTaylor_zero_right]; norm_num; ring

private lemma atanhTaylor_five_eq (u : ℝ) :
    atanhTaylor u 5 = 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) := by
  rw [atanhTaylor_succ, atanhTaylor_four_eq]; norm_num; ring

private lemma log_two_tight_bounds : 0.69314 < Real.log 2 ∧ Real.log 2 < 0.69316 := by
  have h := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 2) 5
  rw [atanhTaylor_five_eq] at h; norm_num at h
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private lemma log_three_lt : Real.log 3 < 1.09881 := by
  have h := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 3) 4
  rw [atanhTaylor_four_eq] at h; norm_num at h; linarith [(abs_le.mp h).2]

private lemma log_goldenRatio_tight_bounds :
    0.48120 < Real.log Real.goldenRatio ∧ Real.log Real.goldenRatio < 0.48122 := by
  have hlo := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 1.61803) 4
  have hhi := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 1.61804) 4
  rw [atanhTaylor_four_eq] at hlo hhi; norm_num at hlo hhi
  have h1 := Real.log_lt_log (by norm_num) goldenRatio_tight_bounds.1
  have h2 := Real.log_lt_log Real.goldenRatio_pos goldenRatio_tight_bounds.2
  norm_num at h1 h2; exact ⟨by linarith [(abs_le.mp hlo).1], by linarith [(abs_le.mp hhi).2]⟩

private lemma log_padovanAlpha_tight_bounds :
    0.28119 < Real.log padovanAlpha ∧ Real.log padovanAlpha < 0.28121 := by
  have hlo := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 1.32471) 4
  have hhi := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 1.32472) 4
  rw [atanhTaylor_four_eq] at hlo hhi; norm_num at hlo hhi
  have h1 := Real.log_lt_log (by norm_num) padovanAlpha_very_tight_bounds.1
  have h2 := Real.log_lt_log padovanAlpha_pos padovanAlpha_very_tight_bounds.2
  norm_num at h1 h2; exact ⟨by linarith [(abs_le.mp hlo).1], by linarith [(abs_le.mp hhi).2]⟩

private lemma log_1380_lt : Real.log 1380 < 7.23 := by
  have hlog : Real.log 1380 = 10 * Real.log 2 + Real.log (345 / 256) := by
    rw [show (1380 : ℝ) = (2 : ℝ) ^ 10 * (345 / 256) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hrem := abs_log_sub_atanhTaylor_le (by norm_num : (0 : ℝ) < 345 / 256) 2
  rw [atanhTaylor_two_eq] at hrem; norm_num at hrem
  linarith [log_two_tight_bounds.2, (abs_le.mp hrem).2]

private lemma sqrt5_mul_padovanCoeffA_enclosure :
    1.614 < Real.sqrt 5 * padovanCoeffA ∧ Real.sqrt 5 * padovanCoeffA < 1.616 ∧
      |Real.log (Real.sqrt 5 * padovanCoeffA)| ≤ 1 := by
  have hlo : 1.614 < Real.sqrt 5 * padovanCoeffA := by
    nlinarith [sqrt5_tight_bounds.1, padovanCoeffA_tight_bounds.1, padovanCoeffA_pos]
  have hhi : Real.sqrt 5 * padovanCoeffA < 1.616 := by
    nlinarith [sqrt5_tight_bounds.2, padovanCoeffA_tight_bounds.2, Real.sqrt_nonneg 5,
      padovanCoeffA_pos]
  have hpos : 0 < Real.sqrt 5 * padovanCoeffA := by linarith
  have hlog_pos : 0 < Real.log (Real.sqrt 5 * padovanCoeffA) := Real.log_pos (by linarith)
  have hlog_lt := Real.log_lt_log hpos (by linarith : Real.sqrt 5 * padovanCoeffA < 2)
  exact ⟨hlo, hhi, by rw [abs_of_pos hlog_pos]; linarith [log_two_tight_bounds.2]⟩

/-! ## 2. Symmetry Reduction, Exponential Sandwich, and Logarithmic Index Bounds -/

/-- Distinct pairs $(n, m) \ne (n_1, m_1)$ with $n, n_1 > 1$ and
$\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$ satisfy $m \ne m_1$. -/
theorem pillai_ne_m_of_ne_pair {m m₁ n n₁ : ℕ}
    (hn : 1 < n) (hn₁ : 1 < n₁) (hne : (n, m) ≠ (n₁, m₁))
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) : m ≠ m₁ := by
  intro hmm; subst hmm; have hfib : Nat.fib n = Nat.fib n₁ := Nat.cast_injective (R := ℤ) (by omega)
  exact hne (Prod.ext
    (fib_strictMonoOn.injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hfib) rfl)

/-- When $3 < m_1 < m$ and $\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$, strict monotonicity
forces $n_1 < n$ and $F_n - F_{n_1} = \mathcal{P}_m - \mathcal{P}_{m_1}$. -/
theorem pillai_lt_n_of_lt_m {m m₁ n n₁ : ℕ} (hm₁ : 3 < m₁) (hm : m₁ < m)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    n₁ < n ∧ Nat.fib n - Nat.fib n₁ = padovan m - padovan m₁ := by
  have hp_lt := padovan_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hm
  have hf_lt : Nat.fib n₁ < Nat.fib n := by omega
  exact ⟨by by_contra hle; exact (Nat.fib_mono (Nat.le_of_not_lt hle)).not_gt hf_lt, by omega⟩

/-- Upper exponential comparison $\delta^{n-4} < \alpha^{m-1}$ for $3 < m_1 < m$, $1 < n_1 < n$. -/
theorem pillai_goldenRatio_lt_padovanAlpha {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    Real.goldenRatio ^ ((n : ℤ) - 4) < padovanAlpha ^ ((m : ℤ) - 1) := by
  have hdiff := (pillai_lt_n_of_lt_m hm₁ hm heq).2
  have hfib_lo : Real.goldenRatio ^ ((n : ℤ) - 4) ≤ (Nat.fib (n - 2) : ℝ) := by
    simpa [show ((n - 2 : ℕ) : ℤ) - 2 = (n : ℤ) - 4 by omega] using
      (fib_exp_bounds (k := n - 2) (by omega)).1
  have hgap : Nat.fib (n - 2) < padovan m := by
    have := fib_sub_ge_fib_sub_two (by omega) hn; have := padovan_pos m₁
    have := padovan_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hm; omega
  exact (hfib_lo.trans_lt (by exact_mod_cast hgap)).trans_le (padovan_exp_bounds (by omega)).2

/-- Lower exponential comparison $\alpha^{m-7} < \delta^{n-1}$ for $3 < m_1 < m$, $1 < n_1 < n$. -/
theorem pillai_padovanAlpha_lt_goldenRatio {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    padovanAlpha ^ ((m : ℤ) - 7) < Real.goldenRatio ^ ((n : ℤ) - 1) := by
  have hdiff := (pillai_lt_n_of_lt_m hm₁ hm heq).2
  have hp_lo : padovanAlpha ^ ((m : ℤ) - 7) ≤ (padovan (m - 5) : ℝ) := by
    simpa [show ((m - 5 : ℕ) : ℤ) - 2 = (m : ℤ) - 7 by omega] using padovan_lower_exp_bound (m - 5)
  have hgap : padovan (m - 5) < Nat.fib n := by
    have := padovan_sub_ge_padovan_sub_five (by omega) hm
    have : 0 < Nat.fib n₁ := Nat.fib_pos.mpr (by omega)
    have := fib_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hn; omega
  exact (hp_lo.trans_lt (by exact_mod_cast hgap)).trans_le (fib_exp_bounds (by omega)).2

/-- Sharp rational enclosure $0.5843 < \frac{\log \alpha}{\log \delta} < 0.5844$. -/
theorem log_padovanAlpha_div_log_goldenRatio_bounds :
    4 / 7 < Real.log padovanAlpha / Real.log Real.goldenRatio ∧
      0.5843 < Real.log padovanAlpha / Real.log Real.goldenRatio ∧
      Real.log padovanAlpha / Real.log Real.goldenRatio < 0.5844 := by
  have hd := log_goldenRatio_tight_bounds; have ha := log_padovanAlpha_tight_bounds
  have hd_pos : 0 < Real.log Real.goldenRatio := by linarith
  have hlo : 0.5843 < Real.log padovanAlpha / Real.log Real.goldenRatio :=
    (lt_div_iff₀ hd_pos).mpr (by linarith)
  exact ⟨by linarith, hlo, (div_lt_iff₀ hd_pos).mpr (by linarith)⟩

/-- Counterexample $(m, n) = (24, 15)$, $(m_1, n_1) = (9, 4)$ refuting the transposed bounds. -/
theorem not_printed_bound_n_twentyFour_fifteen :
    (3 < 9 ∧ 9 < 24 ∧ 1 < 4 ∧ 4 < 15 ∧
      (padovan 24 : ℤ) - (Nat.fib 15 : ℤ) = (padovan 9 : ℤ) - (Nat.fib 4 : ℤ)) ∧
    ¬ (1 + (Real.log padovanAlpha / Real.log Real.goldenRatio) * (24 - 1) < (15 : ℝ) ∧
        (15 : ℝ) < (Real.log padovanAlpha / Real.log Real.goldenRatio) * (24 - 7) + 4) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  linarith [log_padovanAlpha_div_log_goldenRatio_bounds.1]

/-- Repaired logarithmic bounds
$1 + \frac{\log \alpha}{\log \delta}(m - 7) < n < \frac{\log \alpha}{\log \delta}(m - 1) + 4$. -/
theorem pillai_bound_n {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    1 + (Real.log padovanAlpha / Real.log Real.goldenRatio) * ((m : ℝ) - 7) < (n : ℝ) ∧
      (n : ℝ) < (Real.log padovanAlpha / Real.log Real.goldenRatio) * ((m : ℝ) - 1) + 4 := by
  have hd_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog1 := Real.log_lt_log (zpow_pos padovanAlpha_pos _)
    (pillai_padovanAlpha_lt_goldenRatio hm₁ hm hn₁ hn heq)
  have hlog2 := Real.log_lt_log (zpow_pos Real.goldenRatio_pos _)
    (pillai_goldenRatio_lt_padovanAlpha hm₁ hm hn₁ hn heq)
  rw [Real.log_zpow, Real.log_zpow] at hlog1 hlog2; push_cast at hlog1 hlog2; refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    have hlt : Real.log padovanAlpha * ((m : ℝ) - 7) < ((n : ℝ) - 1) * Real.log Real.goldenRatio :=
      by linarith
    linarith [(div_lt_iff₀ hd_pos).mpr hlt]
  · rw [div_mul_eq_mul_div]
    have hlt : ((n : ℝ) - 4) * Real.log Real.goldenRatio < Real.log padovanAlpha * ((m : ℝ) - 1) :=
      by linarith
    linarith [(lt_div_iff₀ hd_pos).mpr hlt]

/-- Strict linear bound $m < 2n$ for $3 < m_1 < m$, $1 < n_1 < n$, and $12 \le n$. -/
theorem pillai_m_lt_two_n {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ))
    (hn12 : 12 ≤ n) : m < 2 * n := by
  by_contra hge; have hm2n : 2 * n ≤ m := Nat.le_of_not_lt hge
  rcases le_or_gt 21 n with hn21 | hlt21
  · have hmR : 2 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2n
    have hnR : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn21
    nlinarith [(pillai_bound_n hm₁ hm hn₁ hn heq).1, log_padovanAlpha_div_log_goldenRatio_bounds.1]
  · have hdiff := (pillai_lt_n_of_lt_m hm₁ hm heq).2
    have hgap : padovan (2 * n - 5) ≤ Nat.fib n - 1 := by
      have := padovan_mono (show 2 * n - 5 ≤ m - 5 by omega)
      have := padovan_sub_ge_padovan_sub_five (m := m) (m₁ := m₁) (by omega) hm
      have : 1 ≤ Nat.fib n₁ := Nat.fib_pos.mpr (by omega); omega
    interval_cases n <;> revert hgap <;> decide

/-- Weak linear bound $m \le 2n$ for $3 < m_1 < m$, $1 < n_1 < n$, and $8 \le n$. -/
theorem pillai_m_le_two_n {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ))
    (hn8 : 8 ≤ n) : m ≤ 2 * n := by
  rcases le_or_gt 12 n with hn12 | hlt12
  · exact (pillai_m_lt_two_n hm₁ hm hn₁ hn heq hn12).le
  · by_contra hgt; have hdiff := (pillai_lt_n_of_lt_m hm₁ hm heq).2
    have hgap : padovan (2 * n - 4) ≤ Nat.fib n - 1 := by
      have := padovan_mono (show 2 * n - 4 ≤ m - 5 by omega)
      have := padovan_sub_ge_padovan_sub_five (m := m) (m₁ := m₁) (by omega) hm
      have : 1 ≤ Nat.fib n₁ := Nat.fib_pos.mpr (by omega); omega
    interval_cases n <;> revert hgap <;> decide

/-! ## 3. Ambient Number Field, Heights, and Nonvanishing -/

private lemma no_rat_root_padovanCharPoly (q : ℚ) : q ^ 3 - q - 1 ≠ 0 := by
  intro hq; set num : ℤ := q.num; set den : ℕ := q.den
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (((num : ℚ) / (den : ℚ)) ^ 3 - (num : ℚ) / (den : ℚ) - 1) * (den : ℚ) ^ 3 = 0 := by
    rw [Rat.num_div_den q, hq, zero_mul]
  have hclear : (num : ℚ) ^ 3 - (num : ℚ) * (den : ℚ) ^ 2 - (den : ℚ) ^ 3 = 0 := by
    field_simp at hmul; linarith
  have hZ : num ^ 3 - num * (den : ℤ) ^ 2 - (den : ℤ) ^ 3 = 0 := by exact_mod_cast hclear
  have hdvdZ : (den : ℤ) ∣ num ^ 3 := ⟨num * (den : ℤ) + (den : ℤ) ^ 2, by linarith⟩
  have hdvdN : den ∣ num.natAbs ^ 3 := by
    simpa [Int.natAbs_pow] using
      Int.natCast_dvd_natCast.mp (hdvdZ.trans (Int.dvd_natAbs.mpr dvd_rfl))
  have hden1 : den = 1 :=
    Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right 3).dvd_of_dvd_mul_right (by simpa using hdvdN))
  rw [hden1] at hZ; norm_num at hZ
  rcases le_or_gt num (-2) with hle | hgt
  · nlinarith [sq_nonneg (num + 2)]
  · rcases le_or_gt 2 num with hge | hlt
    · nlinarith [sq_nonneg (num - 2)]
    · interval_cases num <;> omega

private lemma natDegree_pos_of_not_isUnit {f : ℚ[X]} (hne : f ≠ 0) (hnu : ¬IsUnit f) :
    0 < f.natDegree :=
  Nat.pos_of_ne_zero fun hz ↦ hnu
    (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hne, hz]; rfl))

private lemma irreducible_padovanCharPoly :
    Irreducible (Polynomial.X ^ 3 - Polynomial.X - 1 : ℚ[X]) := by
  set p : ℚ[X] := Polynomial.X ^ 3 - Polynomial.X - 1
  have hdeg : p.natDegree = 3 := by dsimp [p]; compute_degree!
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hnu : ¬IsUnit p := fun hu ↦ by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp_ne] at hu
    norm_cast at hu; omega
  refine ⟨hnu, fun f g hfg ↦ ?_⟩
  by_contra hboth; push Not at hboth; obtain ⟨hf_nu, hg_nu⟩ := hboth
  have hf_ne : f ≠ 0 := fun h0 ↦ hp_ne (by rw [hfg, h0, zero_mul])
  have hg_ne : g ≠ 0 := fun h0 ↦ hp_ne (by rw [hfg, h0, mul_zero])
  have hf_deg := natDegree_pos_of_not_isUnit hf_ne hf_nu
  have hg_deg := natDegree_pos_of_not_isUnit hg_ne hg_nu
  have hsum : f.natDegree + g.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hf_ne hg_ne, ← hfg, hdeg]
  obtain ⟨h, ⟨k, hpk⟩, hh1⟩ : ∃ h : ℚ[X], h ∣ p ∧ h.natDegree = 1 := by
    rcases (by omega : f.natDegree = 1 ∨ g.natDegree = 1) with hf1 | hg1
    exacts [⟨f, ⟨g, hfg⟩, hf1⟩, ⟨g, ⟨f, by rw [hfg, mul_comm]⟩, hg1⟩]
  have hh_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hh1.le
  have hc1 : h.coeff 1 ≠ 0 := fun hc0 ↦ by rw [hh_eq, hc0] at hh1; simp at hh1
  let r : ℚ := -h.coeff 0 / h.coeff 1
  have hroot_h : h.eval r = 0 := by rw [hh_eq]; simp [r, mul_div_cancel₀ _ hc1]
  exact no_rat_root_padovanCharPoly r
    (by simpa [p] using (show p.eval r = 0 by rw [hpk, Polynomial.eval_mul, hroot_h, zero_mul]))

private lemma monic_of_leadingCoeff_eq_one {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (hd : p.natDegree = d) (hc : p.coeff d = 1) : p.Monic := by
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hd, hc]

private lemma isIntegral_int_padovanAlpha : IsIntegral ℤ padovanAlpha :=
  ⟨Polynomial.X ^ 3 - Polynomial.X - 1, monic_of_leadingCoeff_eq_one (d := 3) (by compute_degree!)
    (by simp [Polynomial.coeff_X, Polynomial.coeff_one]), by simpa using padovanAlpha_char_eq⟩

/-- The minimal polynomial of $\alpha$ over $\mathbb{Q}$ is $X^3 - X - 1$. -/
theorem minpoly_padovanAlpha : minpoly ℚ padovanAlpha = Polynomial.X ^ 3 - Polynomial.X - 1 :=
  (minpoly.eq_of_irreducible_of_monic irreducible_padovanCharPoly
    (by simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]; exact padovanAlpha_char_eq)
    (monic_of_leadingCoeff_eq_one (d := 3) (by compute_degree!)
      (by simp [Polynomial.coeff_X, Polynomial.coeff_one]))).symm

private lemma natDegree_minpoly_padovanAlpha : (minpoly ℚ padovanAlpha).natDegree = 3 := by
  rw [minpoly_padovanAlpha]; compute_degree!

/-- The simple extension $\mathbb{Q}(\alpha)$ has degree $3$ over $\mathbb{Q}$. -/
theorem finrank_adjoin_padovanAlpha : Module.finrank ℚ ℚ⟮padovanAlpha⟯ = 3 := by
  rw [IntermediateField.adjoin.finrank isIntegral_int_padovanAlpha.tower_top,
    natDegree_minpoly_padovanAlpha]

private lemma isIntegral_int_sqrt5 : IsIntegral ℤ (Real.sqrt 5) :=
  ⟨Polynomial.X ^ 2 - 5, monic_of_leadingCoeff_eq_one (d := 2) (by compute_degree!) (by simp),
    by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩

private lemma minpoly_eq_of_irrational_deg_two {x : ℝ} (hirr : Irrational x) {P : ℚ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 2) (haeval : Polynomial.aeval x P = 0) :
    minpoly ℚ x = P := by
  have hint : IsIntegral ℚ x := ⟨P, hmon, haeval⟩
  have hdvd : minpoly ℚ x ∣ P := minpoly.dvd ℚ x haeval
  have hle : (minpoly ℚ x).natDegree ≤ 2 :=
    hdeg ▸ Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
  have hpos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ x).natDegree ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp
        ((IntermediateField.adjoin.finrank hint).trans h1))
    exact hirr ⟨q, hq⟩
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmon hdvd
    (by omega)).symm

private lemma finrank_adjoin_sqrt5 : Module.finrank ℚ ℚ⟮Real.sqrt 5⟯ = 2 := by
  have hmp : minpoly ℚ (Real.sqrt 5) = Polynomial.X ^ 2 - 5 :=
    minpoly_eq_of_irrational_deg_two (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5))
      (monic_of_leadingCoeff_eq_one (d := 2) (by compute_degree!) (by simp))
      (by compute_degree!) (by simp [map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
  rw [IntermediateField.adjoin.finrank isIntegral_int_sqrt5.tower_top, hmp]; compute_degree!

private lemma isIntegral_int_goldenRatio : IsIntegral ℤ Real.goldenRatio :=
  ⟨Polynomial.X ^ 2 - Polynomial.X - 1, monic_of_leadingCoeff_eq_one (d := 2) (by compute_degree!)
    (by simp [Polynomial.coeff_X, Polynomial.coeff_one]), by simp⟩

private lemma minpoly_goldenRatio :
    minpoly ℚ Real.goldenRatio = Polynomial.X ^ 2 - Polynomial.X - 1 :=
  minpoly_eq_of_irrational_deg_two Real.goldenRatio_irrational
    (monic_of_leadingCoeff_eq_one (d := 2) (by compute_degree!)
      (by simp [Polynomial.coeff_X, Polynomial.coeff_one])) (by compute_degree!)
    (by simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]; linarith [Real.goldenRatio_sq])

/-- Ambient real number field $\mathbb{K} = \mathbb{Q}(\sqrt{5}, \alpha) \subseteq \mathbb{R}$. -/
@[expose] noncomputable def padovanFibField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt 5, padovanAlpha}

/-- Defining formula for `padovanFibField`. -/
theorem padovanFibField_def :
    padovanFibField = IntermediateField.adjoin ℚ {Real.sqrt 5, padovanAlpha} := rfl

/-- Finite-dimensionality of $\mathbb{K} = \mathbb{Q}(\sqrt{5}, \alpha)$ over $\mathbb{Q}$. -/
scoped instance instFiniteDimensionalPadovanFibField : FiniteDimensional ℚ padovanFibField :=
  IntermediateField.finiteDimensional_adjoin_pair isIntegral_int_sqrt5.tower_top
    isIntegral_int_padovanAlpha.tower_top

/-- Membership $\sqrt{5} \in \mathbb{Q}(\sqrt{5}, \alpha)$. -/
theorem sqrt5_mem_padovanFibField : Real.sqrt 5 ∈ padovanFibField :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

/-- Membership $\alpha \in \mathbb{Q}(\sqrt{5}, \alpha)$. -/
theorem padovanAlpha_mem_padovanFibField : padovanAlpha ∈ padovanFibField :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

/-- Membership $\delta \in \mathbb{Q}(\sqrt{5}, \alpha)$. -/
theorem goldenRatio_mem_padovanFibField : Real.goldenRatio ∈ padovanFibField := by
  rw [Real.goldenRatio]
  exact padovanFibField.div_mem (padovanFibField.add_mem padovanFibField.one_mem
    sqrt5_mem_padovanFibField) (padovanFibField.natCast_mem 2)

private lemma padovanCoeffA_mem_adjoin_alpha : padovanCoeffA ∈ ℚ⟮padovanAlpha⟯ := by
  have ha := IntermediateField.mem_adjoin_simple_self ℚ padovanAlpha
  rw [padovanCoeffA_eq_quad]
  exact ℚ⟮padovanAlpha⟯.div_mem (ℚ⟮padovanAlpha⟯.add_mem (ℚ⟮padovanAlpha⟯.add_mem
    (ℚ⟮padovanAlpha⟯.mul_mem (ℚ⟮padovanAlpha⟯.natCast_mem 7) (pow_mem ha 2)) ha)
    (ℚ⟮padovanAlpha⟯.natCast_mem 3)) (ℚ⟮padovanAlpha⟯.natCast_mem 23)

/-- Membership $a \in \mathbb{Q}(\sqrt{5}, \alpha)$. -/
theorem padovanCoeffA_mem_padovanFibField : padovanCoeffA ∈ padovanFibField :=
  (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr padovanAlpha_mem_padovanFibField)) padovanCoeffA_mem_adjoin_alpha

/-- The ambient number field $\mathbb{K} = \mathbb{Q}(\sqrt{5}, \alpha)$ has degree $6$ over
$\mathbb{Q}$. -/
theorem finrank_padovanFibField : Module.finrank ℚ padovanFibField = 6 := by
  have hsup : padovanFibField = ℚ⟮Real.sqrt 5⟯ ⊔ ℚ⟮padovanAlpha⟯ := by
    rw [padovanFibField_def, ← Set.singleton_union, IntermediateField.adjoin_union]
  have hdvd2 : 2 ∣ Module.finrank ℚ padovanFibField :=
    finrank_adjoin_sqrt5 ▸ IntermediateField.finrank_dvd_of_le_right (hsup ▸ le_sup_left)
  have hdvd3 : 3 ∣ Module.finrank ℚ padovanFibField :=
    finrank_adjoin_padovanAlpha ▸ IntermediateField.finrank_dvd_of_le_right (hsup ▸ le_sup_right)
  have hdvd6 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
  have hle6 : Module.finrank ℚ padovanFibField ≤ 6 := by
    rw [hsup]
    exact (IntermediateField.finrank_sup_le ℚ⟮Real.sqrt 5⟯ ℚ⟮padovanAlpha⟯).trans
      (by rw [finrank_adjoin_sqrt5, finrank_adjoin_padovanAlpha])
  exact Nat.le_antisymm hle6 (Nat.le_of_dvd Module.finrank_pos hdvd6)

private lemma sqrt5_notMem_adjoin_padovanAlpha : Real.sqrt 5 ∉ ℚ⟮padovanAlpha⟯ := fun hmem ↦ by
  have hdvd := IntermediateField.finrank_dvd_of_le_right
    (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem))
  rw [finrank_adjoin_sqrt5, finrank_adjoin_padovanAlpha] at hdvd; omega

/-- Unified $\mathbb{Q}$-linear independence: for $x, y \in \mathbb{Q}$ and $z \in
\mathbb{Q}(\alpha)$, $x + y \sqrt{5} = \sqrt{5} z$ implies $x = 0$ and $z = y$. -/
theorem eq_zero_of_add_mul_sqrt5_eq_sqrt5_mul {x y : ℚ} {z : ℝ} (hz : z ∈ ℚ⟮padovanAlpha⟯)
    (heq : (x : ℝ) + (y : ℝ) * Real.sqrt 5 = Real.sqrt 5 * z) : x = 0 ∧ z = (y : ℝ) := by
  have hsub : (x : ℝ) = Real.sqrt 5 * (z - (y : ℝ)) := by linarith
  have hzy : z - (y : ℝ) = 0 := by
    by_contra hne
    have hs5 : Real.sqrt 5 = (x : ℝ) / (z - (y : ℝ)) := by rw [eq_div_iff hne]; exact hsub.symm
    exact sqrt5_notMem_adjoin_padovanAlpha (hs5 ▸ ℚ⟮padovanAlpha⟯.div_mem
      (ℚ⟮padovanAlpha⟯.algebraMap_mem x)
      (ℚ⟮padovanAlpha⟯.sub_mem hz (ℚ⟮padovanAlpha⟯.algebraMap_mem y)))
  exact ⟨Rat.cast_injective (by rw [hsub, hzy, mul_zero]; simp), sub_eq_zero.mp hzy⟩

private lemma exists_rat_goldenRatio_pow (k : ℕ) :
    ∃ x y : ℚ, Real.goldenRatio ^ k = (x : ℝ) + (y : ℝ) * Real.sqrt 5 ∧
      Real.goldenConj ^ k = (x : ℝ) - (y : ℝ) * Real.sqrt 5 := by
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, h1, h2⟩ := ih
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    refine ⟨(x + 5 * y) / 2, (x + y) / 2, ?_, ?_⟩
    · rw [pow_succ, h1, Real.goldenRatio]; push_cast; linear_combination ((y : ℝ) / 2) * h5
    · rw [pow_succ, h2, Real.goldenConj]; push_cast; linear_combination ((y : ℝ) / 2) * h5

/-- The ratio $\frac{\log \delta}{\log \alpha}$ is irrational. -/
theorem irrat_log_goldenRatio_div_log_padovanAlpha :
    Irrational (Real.log Real.goldenRatio / Real.log padovanAlpha) := by
  rintro ⟨q, hq⟩
  have hlog_a : 0 < Real.log padovanAlpha := Real.log_pos one_lt_padovanAlpha
  have heq_log : Real.log (Real.goldenRatio ^ q.den) = Real.log (padovanAlpha ^ q.num) := by
    rw [Real.log_pow, Real.log_zpow]
    have hdiv : (q : ℝ) * Real.log padovanAlpha = Real.log Real.goldenRatio := by
      rw [hq, div_mul_cancel₀ _ hlog_a.ne']
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    rw [hq_eq] at hdiv; field_simp at hdiv; linarith
  have hpow_eq := Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos Real.goldenRatio_pos _))
    (Set.mem_Ioi.mpr (zpow_pos padovanAlpha_pos _)) heq_log
  have hmem : Real.goldenRatio ^ q.den ∈ ℚ⟮padovanAlpha⟯ :=
    hpow_eq ▸ zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ padovanAlpha) q.num
  obtain ⟨x, y, h1, h2⟩ := exists_rat_goldenRatio_pow q.den
  have hy_ne : (y : ℝ) ≠ 0 := by
    have hgt1 : 1 < Real.goldenRatio ^ q.den := one_lt_pow₀ Real.one_lt_goldenRatio q.pos.ne'
    have hlt1 : |Real.goldenConj ^ q.den| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (by linarith [abs_goldenConj_lt]) q.pos.ne'
    have hpos : 0 < 2 * (y : ℝ) * Real.sqrt 5 := by linarith [le_abs_self (Real.goldenConj ^ q.den)]
    intro hy0; rw [hy0] at hpos; norm_num at hpos
  have hs5 : Real.sqrt 5 = (Real.goldenRatio ^ q.den - (x : ℝ)) / (y : ℝ) := by
    rw [eq_div_iff hy_ne]; linarith
  exact sqrt5_notMem_adjoin_padovanAlpha (hs5 ▸ ℚ⟮padovanAlpha⟯.div_mem
    (ℚ⟮padovanAlpha⟯.sub_mem hmem (ℚ⟮padovanAlpha⟯.algebraMap_mem x))
    (ℚ⟮padovanAlpha⟯.algebraMap_mem y))

/-- The reciprocal ratio $\frac{\log \alpha}{\log \delta}$ is irrational. -/
theorem irrat_log_padovanAlpha_div_log_goldenRatio :
    Irrational (Real.log padovanAlpha / Real.log Real.goldenRatio) := by
  simpa [inv_div] using irrat_log_goldenRatio_div_log_padovanAlpha.inv

private lemma goldenRatio_pow_ne_sqrt5_mul {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : z ∈ ℚ⟮padovanAlpha⟯) : Real.goldenRatio ^ n ≠ Real.sqrt 5 * z := fun heq ↦ by
  obtain ⟨x, y, h1, h2⟩ := exists_rat_goldenRatio_pow n
  have hx0 : x = 0 := (eq_zero_of_add_mul_sqrt5_eq_sqrt5_mul hz (h1.symm.trans heq)).1
  have hsum : Real.goldenRatio ^ n + Real.goldenConj ^ n = 0 := by
    rw [hx0, Rat.cast_zero] at h1 h2; linarith
  have hgt1 : 1 < Real.goldenRatio ^ n := one_lt_pow₀ Real.one_lt_goldenRatio (by omega)
  have hlt1 : |Real.goldenConj ^ n| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (by linarith [abs_goldenConj_lt]) (by omega)
  linarith [(abs_lt.mp hlt1).1]

private lemma goldenRatio_pow_sub_ne_sqrt5_mul {n n₁ : ℕ} (hn : 3 ≤ n) (hn₁ : n₁ < n) {z : ℝ}
    (hz : z ∈ ℚ⟮padovanAlpha⟯) :
    Real.goldenRatio ^ n - Real.goldenRatio ^ n₁ ≠ Real.sqrt 5 * z := fun heq ↦ by
  obtain ⟨xn, yn, hn1, hn2⟩ := exists_rat_goldenRatio_pow n
  obtain ⟨x1, y1, h11, h12⟩ := exists_rat_goldenRatio_pow n₁
  have hcomb : ((xn - x1 : ℚ) : ℝ) + ((yn - y1 : ℚ) : ℝ) * Real.sqrt 5 = Real.sqrt 5 * z := by
    push_cast; linarith
  have hxn_eq : (xn : ℝ) = (x1 : ℝ) := by
    exact_mod_cast sub_eq_zero.mp (eq_zero_of_add_mul_sqrt5_eq_sqrt5_mul hz hcomb).1
  have hle_n1 := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show n₁ ≤ n - 1 by omega)
  have hn0 : Real.goldenRatio ^ n = Real.goldenRatio ^ (n - 2) * Real.goldenRatio ^ 2 := by
    rw [← pow_add, show n - 2 + 2 = n by omega]
  have hn10 : Real.goldenRatio ^ (n - 1) = Real.goldenRatio ^ (n - 2) * Real.goldenRatio := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hstep : Real.goldenRatio ^ n - Real.goldenRatio ^ (n - 1) = Real.goldenRatio ^ (n - 2) := by
    rw [hn0, hn10]; linear_combination Real.goldenRatio ^ (n - 2) * Real.goldenRatio_sq
  have hge_d : Real.goldenRatio ≤ Real.goldenRatio ^ (n - 2) := by
    simpa using pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show 1 ≤ n - 2 by omega)
  have h1 : |Real.goldenConj ^ n₁| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith [abs_goldenConj_lt])
  have h2 : |Real.goldenConj ^ n| ≤ 0.61804 ^ 3 := by
    rw [abs_pow]
    exact (pow_le_pow_of_le_one (abs_nonneg _) (by linarith [abs_goldenConj_lt]) hn).trans
      (pow_le_pow_left₀ (abs_nonneg _) abs_goldenConj_lt.le 3)
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, goldenRatio_tight_bounds.1]

private lemma goldenRatio_sub_one_mul_pow {n n₁ : ℕ} (hn : n₁ < n) :
    (Real.goldenRatio ^ (n - n₁) - 1) * Real.goldenRatio ^ n₁ =
      Real.goldenRatio ^ n - Real.goldenRatio ^ n₁ := by
  rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hn.le]

private lemma padovan_prod_sub_eq {m m₁ : ℕ} (hm : m₁ < m) :
    padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1) * padovanAlpha ^ m₁ =
      padovanCoeffA * padovanAlpha ^ m - padovanCoeffA * padovanAlpha ^ m₁ := by
  have hm_add : padovanAlpha ^ (m - m₁) * padovanAlpha ^ m₁ = padovanAlpha ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm.le]
  linear_combination padovanCoeffA * hm_add

private lemma padovan_diff_mem_adjoin (m m₁ : ℕ) :
    padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1) * padovanAlpha ^ m₁ ∈ ℚ⟮padovanAlpha⟯ := by
  have ha := IntermediateField.mem_adjoin_simple_self ℚ padovanAlpha
  exact ℚ⟮padovanAlpha⟯.mul_mem (ℚ⟮padovanAlpha⟯.mul_mem padovanCoeffA_mem_adjoin_alpha
    (ℚ⟮padovanAlpha⟯.sub_mem (pow_mem ha (m - m₁)) ℚ⟮padovanAlpha⟯.one_mem)) (pow_mem ha m₁)

/-- Nonvanishing of $\Lambda = (\sqrt{5} a)^{-1} \delta^n \alpha^{-m} - 1$ for $n \ge 1$. -/
theorem pillai_lambda_ne_zero {n m : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt 5 * padovanCoeffA)⁻¹ * Real.goldenRatio ^ n * padovanAlpha ^ (-(m : ℤ)) - 1 ≠ 0 :=
  fun h0 ↦ by
  have := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'; have := padovanCoeffA_ne_zero
  have := pow_ne_zero m padovanAlpha_ne_zero
  have hmul := congrArg (fun t ↦ t * (Real.sqrt 5 * padovanCoeffA) * padovanAlpha ^ m)
    (sub_eq_zero.mp h0)
  rw [zpow_neg, zpow_natCast] at hmul; field_simp at hmul
  exact goldenRatio_pow_ne_sqrt5_mul hn (ℚ⟮padovanAlpha⟯.mul_mem padovanCoeffA_mem_adjoin_alpha
    (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ padovanAlpha) m))
    (by linear_combination hmul)

/-- Nonvanishing of $\Lambda_1$ for $3 \le n$ and $n_1 < n$. -/
theorem pillai_lambda1_ne_zero {n n₁ m : ℕ} (hn : 3 ≤ n) (hn₁ : n₁ < n) :
    ((Real.goldenRatio ^ (n - n₁) - 1) / (Real.sqrt 5 * padovanCoeffA)) *
      Real.goldenRatio ^ n₁ * padovanAlpha ^ (-(m : ℤ)) - 1 ≠ 0 := fun h0 ↦ by
  have := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'; have := padovanCoeffA_ne_zero
  have := pow_ne_zero m padovanAlpha_ne_zero; have hgd := goldenRatio_sub_one_mul_pow hn₁
  have hmul := congrArg (fun t ↦ t * (Real.sqrt 5 * padovanCoeffA) * padovanAlpha ^ m)
    (sub_eq_zero.mp h0)
  rw [zpow_neg, zpow_natCast] at hmul; field_simp at hmul
  exact goldenRatio_pow_sub_ne_sqrt5_mul hn hn₁ (ℚ⟮padovanAlpha⟯.mul_mem
    padovanCoeffA_mem_adjoin_alpha (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) m))
    (by linear_combination hmul - hgd)

/-- Nonvanishing of $\Lambda_2$ for $1 \le n$ and $m_1 < m$. -/
theorem pillai_lambda2_ne_zero {n m m₁ : ℕ} (hn : 1 ≤ n) (hm : m₁ < m) :
    (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))⁻¹ *
      Real.goldenRatio ^ n * padovanAlpha ^ (-(m₁ : ℤ)) - 1 ≠ 0 := fun h0 ↦ by
  have := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'; have := padovanCoeffA_ne_zero
  have := (sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (show m - m₁ ≠ 0 by omega))).ne'
  have := pow_ne_zero m₁ padovanAlpha_ne_zero
  have hmul := congrArg
    (fun t ↦ t * (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1)) * padovanAlpha ^ m₁)
    (sub_eq_zero.mp h0)
  rw [zpow_neg, zpow_natCast] at hmul; field_simp at hmul
  exact goldenRatio_pow_ne_sqrt5_mul hn (padovan_diff_mem_adjoin m m₁) (by linear_combination hmul)

/-- Nonvanishing of $\Lambda_3$ for $3 \le n$, $n_1 < n$, and $m_1 < m$. -/
theorem pillai_lambda3_ne_zero {n n₁ m m₁ : ℕ} (hn : 3 ≤ n) (hn₁ : n₁ < n) (hm : m₁ < m) :
    ((Real.goldenRatio ^ (n - n₁) - 1) /
        (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))) *
      Real.goldenRatio ^ n₁ * padovanAlpha ^ (-(m₁ : ℤ)) - 1 ≠ 0 := fun h0 ↦ by
  have := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'; have := padovanCoeffA_ne_zero
  have := (sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (show m - m₁ ≠ 0 by omega))).ne'
  have := pow_ne_zero m₁ padovanAlpha_ne_zero; have hgd := goldenRatio_sub_one_mul_pow hn₁
  have hmul := congrArg
    (fun t ↦ t * (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1)) * padovanAlpha ^ m₁)
    (sub_eq_zero.mp h0)
  rw [zpow_neg, zpow_natCast] at hmul; field_simp at hmul
  exact goldenRatio_pow_sub_ne_sqrt5_mul hn hn₁ (padovan_diff_mem_adjoin m m₁)
    (by linear_combination hmul - hgd)

private lemma roots_prod_two {z₁ z₂ : ℂ} :
    ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)).roots = {z₁, z₂} := by
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z₁)
    (Polynomial.X_sub_C_ne_zero z₂)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma roots_prod_three {z₁ z₂ z₃ : ℂ} :
    ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
      (Polynomial.X - Polynomial.C z₃)).roots = {z₁, z₂, z₃} := by
  have h12 := mul_ne_zero (Polynomial.X_sub_C_ne_zero z₁) (Polynomial.X_sub_C_ne_zero z₂)
  rw [Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero z₃)),
    roots_prod_two, Polynomial.roots_X_sub_C]; ext w; simp

/-- Exact absolute logarithmic height $h(\delta) = \frac{\log \delta}{2}$ of the golden ratio. -/
theorem absLogHeight_goldenRatio :
    NumberField.absLogHeight₁ Real.goldenRatio = Real.log Real.goldenRatio / 2 := by
  have hdeg : (minpoly ℚ Real.goldenRatio).natDegree = 2 := by
    rw [minpoly_goldenRatio]; compute_degree!
  have hfac : (Polynomial.X - Polynomial.C (Real.goldenRatio : ℂ)) *
      (Polynomial.X - Polynomial.C (Real.goldenConj : ℂ)) =
      Polynomial.X ^ 2 - Polynomial.X - 1 := by
    have hc1 := congrArg Polynomial.C (show (Real.goldenRatio : ℂ) + Real.goldenConj = 1 by
      exact_mod_cast Real.goldenRatio_add_goldenConj)
    have hc2 := congrArg Polynomial.C (show (Real.goldenRatio : ℂ) * Real.goldenConj = -1 by
      exact_mod_cast Real.goldenRatio_mul_goldenConj)
    simp only [map_add, map_mul, map_one, map_neg] at hc1 hc2
    linear_combination -Polynomial.X * hc1 + hc2
  have haroots : (minpoly ℚ Real.goldenRatio).aroots ℂ =
      {(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)} := by
    rw [minpoly_goldenRatio, Polynomial.aroots_def,
      show (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]).map (algebraMap ℚ ℂ) =
        Polynomial.X ^ 2 - Polynomial.X - 1 by simp, ← hfac, roots_prod_two]
  rw [absLogHeight_eq_log_div_natDegree isIntegral_int_goldenRatio Real.one_lt_goldenRatio.le, hdeg]
  · norm_num
  · intro z hz
    simp only [haroots, Multiset.insert_eq_cons, Multiset.erase_cons_head,
      Multiset.mem_singleton] at hz
    rw [hz, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_goldenConj_lt]

/-- Exact absolute logarithmic height $h(\alpha) = \frac{\log \alpha}{3}$ of $\alpha$. -/
theorem absLogHeight_padovanAlpha :
    NumberField.absLogHeight₁ padovanAlpha = Real.log padovanAlpha / 3 := by
  have haroots : (minpoly ℚ padovanAlpha).aroots ℂ =
      {(padovanAlpha : ℂ), padovanBeta, padovanGamma} := by
    rw [minpoly_padovanAlpha, Polynomial.aroots_def,
      show (Polynomial.X ^ 3 - Polynomial.X - 1 : ℚ[X]).map (algebraMap ℚ ℂ) =
        Polynomial.X ^ 3 - Polynomial.X - 1 by simp, ← padovan_charPoly_factor, roots_prod_three]
  rw [absLogHeight_eq_log_div_natDegree isIntegral_int_padovanAlpha one_lt_padovanAlpha.le,
    natDegree_minpoly_padovanAlpha]
  · norm_num
  · intro z hz
    simp only [haroots, Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.mem_cons,
      Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · linarith [norm_padovanBeta_bounds.2]
    · rw [← norm_padovanBeta_eq_norm_padovanGamma]; linarith [norm_padovanBeta_bounds.2]

private lemma isAlgebraic_and_natDegree_three_of_mem_adjoin_alpha {y : ℝ}
    (hy_mem : y ∈ ℚ⟮padovanAlpha⟯) (hy_not_bot : y ∉ (⊥ : IntermediateField ℚ ℝ)) :
    IsAlgebraic ℚ y ∧ (minpoly ℚ y).natDegree = 3 := by
  have hfd_α : FiniteDimensional ℚ ℚ⟮padovanAlpha⟯ :=
    IntermediateField.adjoin.finiteDimensional isIntegral_int_padovanAlpha.tower_top
  have hy_int : IsIntegral ℚ y :=
    IntermediateField.isIntegral_iff.mp (IsIntegral.of_finite ℚ (⟨y, hy_mem⟩ : ℚ⟮padovanAlpha⟯))
  have hle := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy_mem)
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle
  rw [finrank_adjoin_padovanAlpha] at hdvd
  have hfd_y : FiniteDimensional ℚ ℚ⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy_int
  have hpos : 0 < Module.finrank ℚ ℚ⟮y⟯ := Module.finrank_pos
  have hne1 : Module.finrank ℚ ℚ⟮y⟯ ≠ 1 :=
    fun h1 ↦ hy_not_bot (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h1)
  have hle3 := Nat.le_of_dvd (by decide) hdvd
  have hfin3 : Module.finrank ℚ ℚ⟮y⟯ = 3 := by interval_cases Module.finrank ℚ ℚ⟮y⟯ <;> omega
  exact ⟨hy_int.isAlgebraic, (IntermediateField.adjoin.finrank hy_int).symm.trans hfin3⟩

private lemma cubic_primitiveMinpoly_and_aroots {y : ℝ} (halg : IsAlgebraic ℚ y)
    (hdeg : (minpoly ℚ y).natDegree = 3) {P : ℤ[X]} (hPx : Polynomial.aeval y P = 0)
    (hP_deg : P.natDegree = 3) (hlc : 0 < P.leadingCoeff) (hprim : P.IsPrimitive) {z₂ z₃ : ℂ}
    (hfac : (P.leadingCoeff : ℂ[X]) *
        ((Polynomial.X - Polynomial.C (y : ℂ)) * (Polynomial.X - Polynomial.C z₂) *
          (Polynomial.X - Polynomial.C z₃)) =
      (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) :
    TauCeti.primitiveMinpoly y = P ∧ (minpoly ℚ y).aroots ℂ = {(y : ℂ), z₂, z₃} := by
  have hdvdP := (TauCeti.primitiveMinpoly_dvd_iff halg).mpr hPx
  obtain ⟨u, hu⟩ := hprim.exists_eq_mul_C_unit_of_dvd_of_natDegree_le hdvdP
    (by rw [TauCeti.natDegree_primitiveMinpoly, hP_deg, hdeg])
  have hlc_pos := TauCeti.leadingCoeff_primitiveMinpoly_pos y
  have hlc_eq : P.leadingCoeff = (TauCeti.primitiveMinpoly y).leadingCoeff * (u : ℤ) := by
    rw [hu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hprim_eq : TauCeti.primitiveMinpoly y = P := by
    rcases Int.units_eq_one_or u with hu1 | hum1
    · rw [hu, hu1, Units.val_one, map_one, mul_one]
    · rw [hum1, Units.val_neg, Units.val_one] at hlc_eq; linarith
  have hmapC := congrArg (Polynomial.map (algebraMap ℚ ℂ)) (TauCeti.map_primitiveMinpoly halg)
  have hc1 : (P.leadingCoeff : ℂ[X]) = Polynomial.C (P.leadingCoeff : ℂ) := by simp
  have hc2 : (Polynomial.C (P.leadingCoeff : ℚ) : ℚ[X]).map (algebraMap ℚ ℂ) =
      Polynomial.C (P.leadingCoeff : ℂ) := by simp
  rw [hprim_eq, ← hfac, hc1, Polynomial.map_mul, hc2] at hmapC
  have hlc_ne : (P.leadingCoeff : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hlc.ne'
  have hroots := congrArg Polynomial.roots hmapC
  rw [Polynomial.roots_C_mul _ hlc_ne, Polynomial.roots_C_mul _ hlc_ne, roots_prod_three] at hroots
  exact ⟨hprim_eq, (Polynomial.aroots_def (minpoly ℚ y) ℂ).trans hroots.symm⟩

private lemma padovanCoeffA_alg_and_deg :
    IsAlgebraic ℚ padovanCoeffA ∧ (minpoly ℚ padovanCoeffA).natDegree = 3 := by
  refine isAlgebraic_and_natDegree_three_of_mem_adjoin_alpha padovanCoeffA_mem_adjoin_alpha ?_
  intro hmem; obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  let P : ℚ[X] := Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (3 - 23 * q)
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have haeval : Polynomial.aeval padovanAlpha P = 0 := by
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    push_cast; rw [eq_ratCast] at hq; linarith [padovanCoeffA_eq_quad]
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ padovanAlpha haeval) hP_ne
  rw [natDegree_minpoly_padovanAlpha, hP_deg] at hle; omega

/-- Exact absolute logarithmic height $h(a) = \frac{\log 23}{3}$ of $a$. -/
theorem absLogHeight_padovanCoeffA :
    NumberField.absLogHeight₁ padovanCoeffA = Real.log 23 / 3 := by
  obtain ⟨halg, hdeg⟩ := padovanCoeffA_alg_and_deg
  let Pa : ℤ[X] := 23 * Polynomial.X ^ 3 - 23 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1
  have hPa_deg : Pa.natDegree = 3 := by dsimp [Pa]; compute_degree!
  have hPa_lc : Pa.leadingCoeff = 23 := by
    rw [Polynomial.leadingCoeff, hPa_deg]; simp [Pa, Polynomial.coeff_X, Polynomial.coeff_one]
  have hPa_prim : Pa.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]; intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    exact isUnit_of_dvd_unit (by simpa [Pa, Polynomial.coeff_X, Polynomial.coeff_one] using hr 0)
      isUnit_one.neg
  have hPa_aeval : Polynomial.aeval padovanCoeffA Pa = 0 := by
    simp only [Pa, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
    exact padovanCoeffA_cubic
  have hfac : (Pa.leadingCoeff : ℂ[X]) *
      ((Polynomial.X - Polynomial.C (padovanCoeffA : ℂ)) *
        (Polynomial.X - Polynomial.C padovanCoeffB) *
        (Polynomial.X - Polynomial.C padovanCoeffC)) =
      (Pa.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [hPa_lc, Int.cast_ofNat, show (Pa.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      23 * Polynomial.X ^ 3 - 23 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1 by simp [Pa],
      ← padovanCoeff_cubic_factor]; ring
  obtain ⟨hprim_eq, haroots⟩ := cubic_primitiveMinpoly_and_aroots halg hdeg hPa_aeval hPa_deg
    (by omega) hPa_prim hfac
  rw [absLogHeight_eq_of_aroots_norm_le_one halg, hprim_eq, hPa_lc, hdeg]; · norm_num
  intro z hz
  simp only [haroots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos padovanCoeffA_pos]
    linarith [padovanCoeffA_bounds.2]
  · linarith [norm_padovanCoeffB_bounds.2]
  · rw [← norm_padovanCoeffB_eq_norm_padovanCoeffC]; linarith [norm_padovanCoeffB_bounds.2]

private lemma padovanCoeff_sq_cubic_factor :
    529 * (Polynomial.X - Polynomial.C (5 * (padovanCoeffA : ℂ) ^ 2)) *
      (Polynomial.X - Polynomial.C (5 * padovanCoeffB ^ 2)) *
      (Polynomial.X - Polynomial.C (5 * padovanCoeffC ^ 2)) =
      529 * Polynomial.X ^ 3 - 1265 * Polynomial.X ^ 2 - 250 * Polynomial.X - 125 := by
  have hs1 : (padovanCoeffA : ℂ) ^ 2 + padovanCoeffB ^ 2 + padovanCoeffC ^ 2 = 11 / 23 := by
    linear_combination
      ((padovanCoeffA : ℂ) + padovanCoeffB + padovanCoeffC + 1) * padovanCoeff_sum -
      2 * padovanCoeff_esymm2
  have hs2 : (padovanCoeffA : ℂ) ^ 2 * padovanCoeffB ^ 2 + padovanCoeffA ^ 2 * padovanCoeffC ^ 2 +
      padovanCoeffB ^ 2 * padovanCoeffC ^ 2 = -10 / 529 := by
    linear_combination ((padovanCoeffA : ℂ) * padovanCoeffB + padovanCoeffA * padovanCoeffC +
      padovanCoeffB * padovanCoeffC + 6 / 23) * padovanCoeff_esymm2 -
      2 * ((padovanCoeffA : ℂ) * padovanCoeffB * padovanCoeffC) * padovanCoeff_sum -
      2 * padovanCoeff_prod
  have hs3 : (padovanCoeffA : ℂ) ^ 2 * padovanCoeffB ^ 2 * padovanCoeffC ^ 2 = 1 / 529 := by
    linear_combination ((padovanCoeffA : ℂ) * padovanCoeffB * padovanCoeffC + 1 / 23) *
      padovanCoeff_prod
  have hp1 := congrArg Polynomial.C (show 529 * (5 * (padovanCoeffA : ℂ) ^ 2 +
      5 * padovanCoeffB ^ 2 + 5 * padovanCoeffC ^ 2) = 1265 by linear_combination 2645 * hs1)
  have hp2 := congrArg Polynomial.C (show 529 * ((5 * (padovanCoeffA : ℂ) ^ 2) *
      (5 * padovanCoeffB ^ 2) + (5 * (padovanCoeffA : ℂ) ^ 2) * (5 * padovanCoeffC ^ 2) +
      (5 * padovanCoeffB ^ 2) * (5 * padovanCoeffC ^ 2)) = -250 by linear_combination 13225 * hs2)
  have hp3 := congrArg Polynomial.C (show 529 * ((5 * (padovanCoeffA : ℂ) ^ 2) *
      (5 * padovanCoeffB ^ 2) * (5 * padovanCoeffC ^ 2)) = 125 by linear_combination 66125 * hs3)
  simp only [map_mul, map_pow, map_add, map_neg, map_ofNat] at hp1 hp2 hp3 ⊢
  linear_combination -Polynomial.X ^ 2 * hp1 + Polynomial.X * hp2 - hp3

/-- Exact Mahler formula $6 h(\sqrt{5} a) = \log(529 \cdot 5 a^2)$ for $\gamma_1 = \sqrt{5} a$. -/
theorem six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_eq :
    6 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA) =
      Real.log (529 * 5 * padovanCoeffA ^ 2) := by
  have hpow : 2 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA) =
      NumberField.absLogHeight₁ (5 * padovanCoeffA ^ 2) := by
    have h := NumberField.absLogHeight₁_pow (Real.sqrt 5 * padovanCoeffA) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num), Nat.cast_ofNat] at h; exact h.symm
  rw [show 6 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA) =
    3 * NumberField.absLogHeight₁ (5 * padovanCoeffA ^ 2) by linarith]
  let y : ℝ := 5 * padovanCoeffA ^ 2
  have hy_mem := ℚ⟮padovanAlpha⟯.mul_mem (ℚ⟮padovanAlpha⟯.natCast_mem 5)
    (pow_mem padovanCoeffA_mem_adjoin_alpha 2)
  obtain ⟨hy_alg, hy_deg⟩ : IsAlgebraic ℚ y ∧ (minpoly ℚ y).natDegree = 3 := by
    refine isAlgebraic_and_natDegree_three_of_mem_adjoin_alpha hy_mem fun hbot ↦ ?_
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hbot
    let P : ℚ[X] := Polynomial.C 5 * Polynomial.X ^ 2 - Polynomial.C q
    have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
    have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    have haeval : Polynomial.aeval padovanCoeffA P = 0 := by
      simp only [P, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      push_cast; rw [eq_ratCast] at hq; dsimp [y] at hq; linarith
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ padovanCoeffA haeval) hP_ne
    rw [padovanCoeffA_alg_and_deg.2, hP_deg] at hle; omega
  let Py : ℤ[X] := 529 * Polynomial.X ^ 3 - 1265 * Polynomial.X ^ 2 - 250 * Polynomial.X - 125
  have hPy_deg : Py.natDegree = 3 := by dsimp [Py]; compute_degree!
  have hPy_lc : Py.leadingCoeff = 529 := by
    rw [Polynomial.leadingCoeff, hPy_deg]; simp [Py, Polynomial.coeff_X]
  have hPy_prim : Py.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]; intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    exact IsCoprime.isUnit_of_dvd' (a := 529) (b := -125) ⟨69, 292, by norm_num⟩
      (by simpa [Py, Polynomial.coeff_X] using hr 3) (by simpa [Py, Polynomial.coeff_X] using hr 0)
  have hPy_aeval : Polynomial.aeval y Py = 0 := by
    simp only [Py, y, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h54 : Real.sqrt 5 ^ 4 = 25 := by linear_combination (Real.sqrt 5 ^ 2 + 5) * h5
    have h56 : Real.sqrt 5 ^ 6 = 125 := by linear_combination Real.sqrt 5 ^ 2 * h54 + 25 * h5
    have hsex := sqrt5_mul_padovanCoeffA_sextic
    rw [mul_pow, mul_pow, mul_pow, h5, h54, h56] at hsex; linarith
  have hfacY : (Py.leadingCoeff : ℂ[X]) *
      ((Polynomial.X - Polynomial.C (y : ℂ)) *
        (Polynomial.X - Polynomial.C (5 * padovanCoeffB ^ 2)) *
        (Polynomial.X - Polynomial.C (5 * padovanCoeffC ^ 2))) =
      (Py.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [hPy_lc, Int.cast_ofNat, show (Py.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) =
      529 * Polynomial.X ^ 3 - 1265 * Polynomial.X ^ 2 - 250 * Polynomial.X - 125 by simp [Py],
      ← padovanCoeff_sq_cubic_factor]
    have hyC : (y : ℂ) = 5 * (padovanCoeffA : ℂ) ^ 2 := by dsimp [y]; push_cast; rfl
    rw [hyC]; ring
  obtain ⟨hprim_eq, haroots⟩ := cubic_primitiveMinpoly_and_aroots hy_alg hy_deg hPy_aeval hPy_deg
    (by omega) hPy_prim hfacY
  have hy_pos : 0 < y := by dsimp [y]; have := padovanCoeffA_pos; positivity
  rw [absLogHeight_eq_mahler_formula hy_alg hy_pos.ne', hprim_eq, hPy_lc, hy_deg, haroots]
  have hy1 : 1 ≤ y := by dsimp [y]; nlinarith [padovanCoeffA_bounds.1]
  have hb1 : ‖5 * padovanCoeffB ^ 2‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow]
    nlinarith [norm_padovanCoeffB_bounds.2, norm_nonneg padovanCoeffB]
  have hc1 : ‖5 * padovanCoeffC ^ 2‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow, ← norm_padovanCoeffB_eq_norm_padovanCoeffC]
    nlinarith [norm_padovanCoeffB_bounds.2, norm_nonneg padovanCoeffB]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, max_eq_left hb1, max_eq_left hc1, Real.log_one, add_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos, max_eq_right hy1]
  rw [Nat.cast_ofNat, Int.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
    ← Real.log_mul (by norm_num) hy_pos.ne']; dsimp [y]; ring_nf

/-- Sharp upper bound $6 h(\sqrt{5} a) < 7.23$ for Matveev's parameter $A_1$. -/
theorem six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_lt :
    6 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA) < 7.23 := by
  rw [six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_eq]
  have hpos : 0 < 529 * 5 * padovanCoeffA ^ 2 := by have := padovanCoeffA_pos; positivity
  exact (Real.log_lt_log hpos
    (by nlinarith [padovanCoeffA_tight_bounds.2, padovanCoeffA_pos])).trans log_1380_lt

/-! ## 4. Binet Tail Estimate, Upper Bounds on $|\Lambda_i|$, and Three-Stage Matveev Bootstrap -/

private lemma pow_le_pow_of_le_of_le_one {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc1 : c ≤ 1)
    {k k₀ : ℕ} (hk : k₀ ≤ k) : x ^ k ≤ c ^ k₀ :=
  (pow_le_pow_of_le_one hx0 (hxc.trans hc1) hk).trans (pow_le_pow_left₀ hx0 hxc k₀)

private lemma pillai_tail_tight_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) :
    |Real.goldenConj| ^ n / Real.sqrt 5 + |Real.goldenConj| ^ n₁ / Real.sqrt 5 +
      ‖padovanCoeffB‖ * ‖padovanBeta‖ ^ m + ‖padovanCoeffC‖ * ‖padovanGamma‖ ^ m +
      ‖padovanCoeffB‖ * ‖padovanBeta‖ ^ m₁ + ‖padovanCoeffC‖ * ‖padovanGamma‖ ^ m₁ < 0.82 := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgn := pow_le_pow_of_le_of_le_one (abs_nonneg _) abs_goldenConj_lt.le (by norm_num)
    (show 3 ≤ n by omega)
  have hgn1 := pow_le_pow_of_le_of_le_one (abs_nonneg _) abs_goldenConj_lt.le (by norm_num)
    (show 2 ≤ n₁ by omega)
  have hdiv_g : |Real.goldenConj| ^ n / Real.sqrt 5 + |Real.goldenConj| ^ n₁ / Real.sqrt 5 <
      0.28 := by rw [← add_div, div_lt_iff₀ h5_pos]; nlinarith [sqrt5_tight_bounds.1]
  have hbm := pow_le_pow_of_le_of_le_one (norm_nonneg _) norm_padovanBeta_bounds.2.le (by norm_num)
    (show 5 ≤ m by omega)
  have hbm1 := pow_le_pow_of_le_of_le_one (norm_nonneg _) norm_padovanBeta_bounds.2.le (by norm_num)
    (show 4 ≤ m₁ by omega)
  rw [← norm_padovanCoeffB_eq_norm_padovanCoeffC, ← norm_padovanBeta_eq_norm_padovanGamma]
  nlinarith [norm_padovanCoeffB_bounds.2, norm_nonneg padovanCoeffB,
    pow_nonneg (norm_nonneg padovanBeta) m, pow_nonneg (norm_nonneg padovanBeta) m₁]

/-- Numerical Binet tail inequality bounding conjugate error terms by $1.9$. -/
theorem pillai_tail_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) :
    |Real.goldenConj| ^ n / Real.sqrt 5 + |Real.goldenConj| ^ n₁ / Real.sqrt 5 +
      ‖padovanCoeffB‖ * ‖padovanBeta‖ ^ m + ‖padovanCoeffC‖ * ‖padovanGamma‖ ^ m +
      ‖padovanCoeffB‖ * ‖padovanBeta‖ ^ m₁ + ‖padovanCoeffC‖ * ‖padovanGamma‖ ^ m₁ < 1.9 :=
  (pillai_tail_tight_bound hm₁ hm hn₁ hn).trans (by norm_num)

private lemma pillai_binet_main_diff_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    |(Real.goldenRatio ^ n / Real.sqrt 5 - Real.goldenRatio ^ n₁ / Real.sqrt 5) -
      (padovanCoeffA * padovanAlpha ^ m - padovanCoeffA * padovanAlpha ^ m₁)| < 0.82 := by
  have heqR : (Nat.fib n : ℝ) - (Nat.fib n₁ : ℝ) = (padovan m : ℝ) - (padovan m₁ : ℝ) := by
    exact_mod_cast (by omega : (Nat.fib n : ℤ) - Nat.fib n₁ = padovan m - padovan m₁)
  have hfn := fib_binet n; have hfn1 := fib_binet n₁
  have hident : (Real.goldenRatio ^ n / Real.sqrt 5 - Real.goldenRatio ^ n₁ / Real.sqrt 5) -
      (padovanCoeffA * padovanAlpha ^ m - padovanCoeffA * padovanAlpha ^ m₁) =
      (Real.goldenConj ^ n / Real.sqrt 5 - Real.goldenConj ^ n₁ / Real.sqrt 5) +
      ((padovan m : ℝ) - padovanCoeffA * padovanAlpha ^ m) -
      ((padovan m₁ : ℝ) - padovanCoeffA * padovanAlpha ^ m₁) := by
    rw [sub_div] at hfn hfn1; linarith
  rw [hident]; have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hg_abs : |Real.goldenConj ^ n / Real.sqrt 5 - Real.goldenConj ^ n₁ / Real.sqrt 5| ≤
      |Real.goldenConj| ^ n / Real.sqrt 5 + |Real.goldenConj| ^ n₁ / Real.sqrt 5 := by
    refine (abs_sub _ _).trans ?_; rw [abs_div, abs_div, abs_pow, abs_pow, abs_of_pos h5_pos]
  have htri1 := abs_sub ((Real.goldenConj ^ n / Real.sqrt 5 - Real.goldenConj ^ n₁ / Real.sqrt 5) +
    ((padovan m : ℝ) - padovanCoeffA * padovanAlpha ^ m))
    ((padovan m₁ : ℝ) - padovanCoeffA * padovanAlpha ^ m₁)
  have htri2 := abs_add_le (Real.goldenConj ^ n / Real.sqrt 5 - Real.goldenConj ^ n₁ / Real.sqrt 5)
    ((padovan m : ℝ) - padovanCoeffA * padovanAlpha ^ m)
  linarith [padovan_sub_main_abs_le m, padovan_sub_main_abs_le m₁,
    pillai_tail_tight_bound hm₁ hm hn₁ hn]

private lemma zpow_mul_pow_eq_pow_mul_pow {x : ℝ} (hx : x ≠ 0) (a : ℤ) (b c d : ℕ)
    (h : a + (b : ℤ) = (c : ℤ) + (d : ℤ)) : x ^ a * x ^ b = x ^ c * x ^ d := by
  rw [← zpow_natCast x b, ← zpow_natCast x c, ← zpow_natCast x d,
    ← zpow_add₀ hx, ← zpow_add₀ hx, h]

/-- Upper bound $|\Lambda| < \max\{\delta^{n_1 - n + 6}, \alpha^{m_1 - m + 3}\}$ on $\Lambda$. -/
theorem pillai_lambda_abs_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    |(Real.sqrt 5 * padovanCoeffA)⁻¹ * Real.goldenRatio ^ n * padovanAlpha ^ (-(m : ℤ)) - 1| <
      max (Real.goldenRatio ^ ((n₁ : ℤ) - n + 6)) (padovanAlpha ^ ((m₁ : ℤ) - m + 3)) := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos := mul_pos padovanCoeffA_pos (pow_pos padovanAlpha_pos m)
  have hrew : (Real.sqrt 5 * padovanCoeffA)⁻¹ * Real.goldenRatio ^ n *
      padovanAlpha ^ (-(m : ℤ)) - 1 =
      (Real.goldenRatio ^ n / Real.sqrt 5 - padovanCoeffA * padovanAlpha ^ m) /
        (padovanCoeffA * padovanAlpha ^ m) := by
    rw [zpow_neg, zpow_natCast]
    have := h5_pos.ne'; have := padovanCoeffA_ne_zero; have := (pow_pos padovanAlpha_pos m).ne'
    field_simp
  rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  obtain ⟨herr1, herr2⟩ := abs_lt.mp (pillai_binet_main_diff_lt hm₁ hm hn₁ hn heq)
  have hnum_lt : |Real.goldenRatio ^ n / Real.sqrt 5 - padovanCoeffA * padovanAlpha ^ m| <
      Real.goldenRatio ^ n₁ / Real.sqrt 5 + padovanCoeffA * padovanAlpha ^ m₁ + 0.82 := by
    have : 0 ≤ Real.goldenRatio ^ n₁ / Real.sqrt 5 := by positivity
    have := mul_nonneg padovanCoeffA_pos.le (pow_nonneg padovanAlpha_pos.le m₁)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let M : ℝ := max (Real.goldenRatio ^ n₁) (padovanAlpha ^ m₁)
  have ha4_gt : (3.079 : ℝ) < M :=
    (padovanAlpha_pow_four_gt.trans_le
      (pow_le_pow_right₀ one_lt_padovanAlpha.le (Nat.succ_le_of_lt hm₁))).trans_le
      (le_max_right _ _)
  have hnum_M : Real.goldenRatio ^ n₁ / Real.sqrt 5 + padovanCoeffA * padovanAlpha ^ m₁ + 0.82 <
      1.44 * M := by
    have h1 : Real.goldenRatio ^ n₁ / Real.sqrt 5 ≤ 0.4473 * M := by
      rw [div_le_iff₀ h5_pos]
      nlinarith [le_max_left (Real.goldenRatio ^ n₁) (padovanAlpha ^ m₁), sqrt5_tight_bounds.1]
    have h2 : padovanCoeffA * padovanAlpha ^ m₁ ≤ 0.7222 * M := by
      nlinarith [padovanCoeffA_tight_bounds.2, le_max_right (Real.goldenRatio ^ n₁)
        (padovanAlpha ^ m₁), pow_nonneg padovanAlpha_pos.le m₁]
    linarith
  rcases le_total (Real.goldenRatio ^ n₁) (padovanAlpha ^ m₁) with hcase | hcase
  · rw [show M = padovanAlpha ^ m₁ from max_eq_right hcase] at hnum_M
    have hz : padovanAlpha ^ ((m₁ : ℤ) - m + 3) * (padovanCoeffA * padovanAlpha ^ m) =
        (padovanCoeffA * padovanAlpha ^ 3) * padovanAlpha ^ m₁ := by
      linear_combination padovanCoeffA *
        zpow_mul_pow_eq_pow_mul_pow padovanAlpha_ne_zero ((m₁ : ℤ) - m + 3) m m₁ 3 (by omega)
    have hcoef : 1.44 < padovanCoeffA * padovanAlpha ^ 3 := by
      rw [padovanAlpha_pow_three]
      nlinarith [padovanCoeffA_tight_bounds.1, padovanAlpha_tight_bounds.1]
    have hrhs := hz ▸ mul_lt_mul_of_pos_right hcoef (pow_pos padovanAlpha_pos m₁)
    have hmax := mul_le_mul_of_nonneg_right
      (le_max_right (Real.goldenRatio ^ ((n₁ : ℤ) - n + 6)) (padovanAlpha ^ ((m₁ : ℤ) - m + 3)))
      hden_pos.le
    linarith
  · rw [show M = Real.goldenRatio ^ n₁ from max_eq_left hcase] at hnum_M
    have ha_m : padovanAlpha * Real.goldenRatio ^ ((n : ℤ) - 4) < padovanAlpha ^ m := by
      have hm_eq : padovanAlpha ^ m = padovanAlpha * padovanAlpha ^ ((m : ℤ) - 1) := by
        conv_lhs => rw [← zpow_natCast, show (m : ℤ) = 1 + ((m : ℤ) - 1) by omega,
          zpow_add₀ padovanAlpha_ne_zero, zpow_one]
      rw [hm_eq]
      exact mul_lt_mul_of_pos_left (pillai_goldenRatio_lt_padovanAlpha hm₁ hm hn₁ hn heq)
        padovanAlpha_pos
    have hz : Real.goldenRatio ^ ((n₁ : ℤ) - n + 6) *
        (padovanCoeffA * (padovanAlpha * Real.goldenRatio ^ ((n : ℤ) - 4))) =
        (padovanCoeffA * padovanAlpha * Real.goldenRatio ^ 2) * Real.goldenRatio ^ n₁ := by
      have hpow_z : Real.goldenRatio ^ ((n₁ : ℤ) - n + 6) * Real.goldenRatio ^ ((n : ℤ) - 4) =
          Real.goldenRatio ^ n₁ * Real.goldenRatio ^ 2 := by
        rw [← zpow_add₀ Real.goldenRatio_pos.ne',
          show ((n₁ : ℤ) - n + 6) + ((n : ℤ) - 4) = (n₁ : ℤ) + (2 : ℕ) by omega,
          zpow_add₀ Real.goldenRatio_pos.ne', zpow_natCast, zpow_natCast]
      linear_combination padovanCoeffA * padovanAlpha * hpow_z
    have hca : 0.956 < padovanCoeffA * padovanAlpha := by
      nlinarith [padovanCoeffA_tight_bounds.1, padovanAlpha_tight_bounds.1]
    have hcoef : 1.44 < padovanCoeffA * padovanAlpha * Real.goldenRatio ^ 2 := by
      rw [Real.goldenRatio_sq]; nlinarith [hca, goldenRatio_tight_bounds.1]
    have hrhs1 := hz.symm ▸ mul_lt_mul_of_pos_right hcoef (pow_pos Real.goldenRatio_pos n₁)
    have hrhs2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ha_m padovanCoeffA_pos)
      (zpow_pos Real.goldenRatio_pos ((n₁ : ℤ) - n + 6))
    have hmax := mul_le_mul_of_nonneg_right
      (le_max_left (Real.goldenRatio ^ ((n₁ : ℤ) - n + 6)) (padovanAlpha ^ ((m₁ : ℤ) - m + 3)))
      hden_pos.le
    linarith

/-- Upper bound $|\Lambda_1| < 3.65 \alpha^{m_1 - m}$ on $\Lambda_1$. -/
theorem pillai_lambda1_abs_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    |((Real.goldenRatio ^ (n - n₁) - 1) / (Real.sqrt 5 * padovanCoeffA)) *
        Real.goldenRatio ^ n₁ * padovanAlpha ^ (-(m : ℤ)) - 1| <
      3.65 * padovanAlpha ^ ((m₁ : ℤ) - m) := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos := mul_pos padovanCoeffA_pos (pow_pos padovanAlpha_pos m)
  have hgd := goldenRatio_sub_one_mul_pow hn
  have hrew : ((Real.goldenRatio ^ (n - n₁) - 1) / (Real.sqrt 5 * padovanCoeffA)) *
      Real.goldenRatio ^ n₁ * padovanAlpha ^ (-(m : ℤ)) - 1 =
      ((Real.goldenRatio ^ n / Real.sqrt 5 - Real.goldenRatio ^ n₁ / Real.sqrt 5) -
        padovanCoeffA * padovanAlpha ^ m) / (padovanCoeffA * padovanAlpha ^ m) := by
    rw [zpow_neg, zpow_natCast]
    have := h5_pos.ne'; have := padovanCoeffA_ne_zero; have := (pow_pos padovanAlpha_pos m).ne'
    field_simp; linarith
  rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  obtain ⟨herr1, herr2⟩ := abs_lt.mp (pillai_binet_main_diff_lt hm₁ hm hn₁ hn heq)
  have hnum_lt : |(Real.goldenRatio ^ n / Real.sqrt 5 - Real.goldenRatio ^ n₁ / Real.sqrt 5) -
      padovanCoeffA * padovanAlpha ^ m| < padovanCoeffA * padovanAlpha ^ m₁ + 0.82 := by
    have := mul_nonneg padovanCoeffA_pos.le (pow_nonneg padovanAlpha_pos.le m₁)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have ha_m1_gt := padovanAlpha_pow_four_gt.trans_le
    (pow_le_pow_right₀ one_lt_padovanAlpha.le (Nat.succ_le_of_lt hm₁))
  have hrhs_eq : 3.65 * padovanAlpha ^ ((m₁ : ℤ) - m) * (padovanCoeffA * padovanAlpha ^ m) =
      (3.65 * padovanCoeffA) * padovanAlpha ^ m₁ := by
    have hz := zpow_mul_pow_eq_pow_mul_pow padovanAlpha_ne_zero ((m₁ : ℤ) - m) m m₁ 0 (by omega)
    rw [pow_zero, mul_one] at hz; linear_combination 3.65 * padovanCoeffA * hz
  rw [hrhs_eq]; nlinarith [padovanCoeffA_tight_bounds.1, padovanCoeffA_tight_bounds.2]

private lemma padovan_diff_lower_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    0.234 * Real.goldenRatio ^ ((n : ℤ) - 4) <
      padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1) * padovanAlpha ^ m₁ := by
  have hm1_le := pow_le_pow_right₀ one_lt_padovanAlpha.le (show m₁ ≤ m - 1 by omega)
  have hm_pow : padovanAlpha ^ m = padovanAlpha * padovanAlpha ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hm_split : padovanAlpha ^ m - padovanAlpha ^ (m - 1) =
      (padovanAlpha - 1) * padovanAlpha ^ ((m : ℤ) - 1) := by
    rw [hm_pow, show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast]; ring
  have hmaj := pillai_goldenRatio_lt_padovanAlpha hm₁ hm hn₁ hn heq
  have hcoef : (0.234 : ℝ) < padovanCoeffA * (padovanAlpha - 1) := by
    nlinarith [padovanCoeffA_tight_bounds.1, padovanAlpha_tight_bounds.1]
  rw [padovan_prod_sub_eq hm]
  nlinarith [padovanCoeffA_pos, zpow_pos Real.goldenRatio_pos ((n : ℤ) - 4)]

/-- Upper bound $|\Lambda_2| < 17 \delta^{n_1 - n + 4}$ on $\Lambda_2$. -/
theorem pillai_lambda2_abs_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    |(Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))⁻¹ *
        Real.goldenRatio ^ n * padovanAlpha ^ (-(m₁ : ℤ)) - 1| <
      17 * Real.goldenRatio ^ ((n₁ : ℤ) - n + 4) := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsub_pos := sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (show m - m₁ ≠ 0 by omega))
  have hden_pos := mul_pos (mul_pos padovanCoeffA_pos hsub_pos) (pow_pos padovanAlpha_pos m₁)
  have hprod := padovan_prod_sub_eq hm
  have hrew : (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))⁻¹ *
      Real.goldenRatio ^ n * padovanAlpha ^ (-(m₁ : ℤ)) - 1 =
      (Real.goldenRatio ^ n / Real.sqrt 5 -
        (padovanCoeffA * padovanAlpha ^ m - padovanCoeffA * padovanAlpha ^ m₁)) /
        (padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1) * padovanAlpha ^ m₁) := by
    rw [zpow_neg, zpow_natCast]
    have := h5_pos.ne'; have := hsub_pos.ne'; have := padovanCoeffA_ne_zero
    have := (pow_pos padovanAlpha_pos m₁).ne'; field_simp; linear_combination -Real.sqrt 5 * hprod
  rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  obtain ⟨herr1, herr2⟩ := abs_lt.mp (pillai_binet_main_diff_lt hm₁ hm hn₁ hn heq)
  have hnum_lt : |Real.goldenRatio ^ n / Real.sqrt 5 -
      (padovanCoeffA * padovanAlpha ^ m - padovanCoeffA * padovanAlpha ^ m₁)| <
      Real.goldenRatio ^ n₁ / Real.sqrt 5 + 0.82 := by
    have : 0 ≤ Real.goldenRatio ^ n₁ / Real.sqrt 5 := by positivity
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgd_n1 : (2.618 : ℝ) < Real.goldenRatio ^ n₁ := by
    have h2 : (2.618 : ℝ) < Real.goldenRatio ^ 2 := by
      rw [Real.goldenRatio_sq]; linarith [goldenRatio_tight_bounds.1]
    exact h2.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega))
  have hnum_gd : Real.goldenRatio ^ n₁ / Real.sqrt 5 + 0.82 < 0.77 * Real.goldenRatio ^ n₁ := by
    have h1 : Real.goldenRatio ^ n₁ / Real.sqrt 5 ≤ 0.4473 * Real.goldenRatio ^ n₁ := by
      rw [div_le_iff₀ h5_pos]; nlinarith [sqrt5_tight_bounds.1, pow_pos Real.goldenRatio_pos n₁]
    linarith
  have hz : 17 * Real.goldenRatio ^ ((n₁ : ℤ) - n + 4) *
      (0.234 * Real.goldenRatio ^ ((n : ℤ) - 4)) = (17 * 0.234) * Real.goldenRatio ^ n₁ := by
    have hpow_z : Real.goldenRatio ^ ((n₁ : ℤ) - n + 4) * Real.goldenRatio ^ ((n : ℤ) - 4) =
        Real.goldenRatio ^ n₁ := by
      rw [← zpow_add₀ Real.goldenRatio_pos.ne',
        show ((n₁ : ℤ) - n + 4) + ((n : ℤ) - 4) = n₁ by omega, zpow_natCast]
    linear_combination (17 * 0.234) * hpow_z
  have hrhs_lo := hz ▸ mul_lt_mul_of_pos_left (padovan_diff_lower_bound hm₁ hm hn₁ hn heq)
    (mul_pos (by norm_num : (0 : ℝ) < 17) (zpow_pos Real.goldenRatio_pos ((n₁ : ℤ) - n + 4)))
  linarith

/-- Upper bound $|\Lambda_3| < 13.8 \delta^{4 - n}$ on $\Lambda_3$. -/
theorem pillai_lambda3_abs_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    |((Real.goldenRatio ^ (n - n₁) - 1) /
        (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))) *
      Real.goldenRatio ^ n₁ * padovanAlpha ^ (-(m₁ : ℤ)) - 1| <
      13.8 * Real.goldenRatio ^ (4 - (n : ℤ)) := by
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsub_pos := sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (show m - m₁ ≠ 0 by omega))
  have hden_pos := mul_pos (mul_pos padovanCoeffA_pos hsub_pos) (pow_pos padovanAlpha_pos m₁)
  have hprod := padovan_prod_sub_eq hm; have hgd := goldenRatio_sub_one_mul_pow hn
  have hrew : ((Real.goldenRatio ^ (n - n₁) - 1) /
        (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))) *
      Real.goldenRatio ^ n₁ * padovanAlpha ^ (-(m₁ : ℤ)) - 1 =
      ((Real.goldenRatio ^ n / Real.sqrt 5 - Real.goldenRatio ^ n₁ / Real.sqrt 5) -
        (padovanCoeffA * padovanAlpha ^ m - padovanCoeffA * padovanAlpha ^ m₁)) /
        (padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1) * padovanAlpha ^ m₁) := by
    rw [zpow_neg, zpow_natCast]
    have := h5_pos.ne'; have := hsub_pos.ne'; have := padovanCoeffA_ne_zero
    have := (pow_pos padovanAlpha_pos m₁).ne'; field_simp
    linear_combination hgd - Real.sqrt 5 * hprod
  rw [hrew, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have hz : 13.8 * Real.goldenRatio ^ (4 - (n : ℤ)) *
      (0.234 * Real.goldenRatio ^ ((n : ℤ) - 4)) = 13.8 * 0.234 := by
    have hpow_z : Real.goldenRatio ^ (4 - (n : ℤ)) * Real.goldenRatio ^ ((n : ℤ) - 4) = 1 := by
      rw [← zpow_add₀ Real.goldenRatio_pos.ne', show (4 - (n : ℤ)) + ((n : ℤ) - 4) = 0 by omega,
        zpow_zero]
    linear_combination (13.8 * 0.234) * hpow_z
  have hrhs_lo := hz ▸ mul_lt_mul_of_pos_left (padovan_diff_lower_bound hm₁ hm hn₁ hn heq)
    (mul_pos (by norm_num : (0 : ℝ) < 13.8) (zpow_pos Real.goldenRatio_pos (4 - (n : ℤ))))
  linarith [pillai_binet_main_diff_lt hm₁ hm hn₁ hn heq]

private lemma matveevConst_three_six_mul_lt :
    matveevConst 3 6 * (3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha) <
      1.1686e13 := by
  rw [matveevConst_def]
  have hrpow : ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) = 81 * Real.sqrt 3 := by
    rw [Nat.cast_ofNat, show (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow]; norm_num
  have hlog6 : Real.log (6 : ℕ) < 1.792 := by
    rw [show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_tight_bounds.2, log_three_lt]
  rw [hrpow]
  have hlog6_nn : 0 ≤ 1 + Real.log (6 : ℕ) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (6 : ℕ))]
  have hs3 := sqrt3_tight_bounds; have hd := log_goldenRatio_tight_bounds
  have ha := log_padovanAlpha_tight_bounds
  have hC_nn : 0 ≤ 1.4 * 30 ^ (3 + 3) * (81 * Real.sqrt 3) * (6 : ℕ) ^ 2 * (1 + Real.log (6 : ℕ)) :=
    by positivity
  have hC : 1.4 * 30 ^ (3 + 3) * (81 * Real.sqrt 3) * (6 : ℕ) ^ 2 * (1 + Real.log (6 : ℕ)) <
      1.4392e13 := by norm_num at *; nlinarith
  have hda : (3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha) < 0.81195 := by nlinarith
  have hda_nn : 0 ≤ (3 * Real.log Real.goldenRatio) * (2 * Real.log padovanAlpha) := by nlinarith
  linarith [mul_lt_mul'' hC hda hC_nn hda_nn]

private lemma one_add_log_two_n_gt {n : ℕ} (hn : 300 ≤ n) : 7 < 1 + Real.log (2 * (n : ℝ)) := by
  have h600 : (2 : ℝ) ^ 9 ≤ 2 * (n : ℝ) := by
    have hnR : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    norm_num; linarith
  have hlog512 := Real.log_le_log (by positivity) h600
  rw [Real.log_pow] at hlog512; norm_num at hlog512; linarith [log_two_tight_bounds.1]

private lemma one_le_two_mul_cast {n : ℕ} (hn : 300 ≤ n) : 1 ≤ 2 * (n : ℝ) := by
  have : (300 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma matveev_padovanFib_three
    {γ₁ : ℝ} (hγ₁_mem : γ₁ ∈ padovanFibField) (hγ₁_pos : 0 < γ₁)
    (b₁ b₂ b₃ : ℤ) {B A₁ : ℝ} (hB1 : 1 ≤ B)
    (hb₁ : |(b₁ : ℝ)| ≤ B) (hb₂ : |(b₂ : ℝ)| ≤ B) (hb₃ : |(b₃ : ℝ)| ≤ B)
    (hA₁_h : 6 * NumberField.absLogHeight₁ γ₁ ≤ A₁)
    (hA₁_log : |Real.log γ₁| ≤ A₁) (hA₁_min : 0.16 ≤ A₁)
    (hne : γ₁ ^ b₁ * Real.goldenRatio ^ b₂ * padovanAlpha ^ b₃ ≠ 1) :
    -1.1686e13 * A₁ * (1 + Real.log B) <
      Real.log |γ₁ ^ b₁ * Real.goldenRatio ^ b₂ * padovanAlpha ^ b₃ - 1| := by
  let γ : Fin 3 → ℝ := ![γ₁, Real.goldenRatio, padovanAlpha]; let b : Fin 3 → ℤ := ![b₁, b₂, b₃]
  let A : Fin 3 → ℝ := ![A₁, 3 * Real.log Real.goldenRatio, 2 * Real.log padovanAlpha]
  have hmem : ∀ j : Fin 3, γ j ∈ padovanFibField := fun j ↦ by
    fin_cases j; exacts [hγ₁_mem, goldenRatio_mem_padovanFibField, padovanAlpha_mem_padovanFibField]
  have hpos : ∀ j : Fin 3, 0 < γ j := fun j ↦ by
    fin_cases j; exacts [hγ₁_pos, Real.goldenRatio_pos, padovanAlpha_pos]
  have hprod : (∏ j : Fin 3, γ j ^ b j) = γ₁ ^ b₁ * Real.goldenRatio ^ b₂ * padovanAlpha ^ b₃ := by
    rw [Fin.prod_univ_three]; rfl
  have hB : ∀ j : Fin 3, |(b j : ℝ)| ≤ B := fun j ↦ by fin_cases j <;> assumption
  have hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ padovanFibField : ℝ) * NumberField.absLogHeight₁ (γ j))
        (max |Real.log (γ j)| 0.16) ≤ A j := by
    rw [finrank_padovanFibField, Nat.cast_ofNat]; intro j; fin_cases j
    · exact max_le hA₁_h (max_le hA₁_log hA₁_min)
    · dsimp [γ, A]; rw [absLogHeight_goldenRatio, abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]
      have := log_goldenRatio_tight_bounds.1
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · dsimp [γ, A]; rw [absLogHeight_padovanAlpha, abs_of_pos (Real.log_pos one_lt_padovanAlpha)]
      have := log_padovanAlpha_tight_bounds.1
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hmat := matveev_log_lower_bound_of_mem padovanFibField γ hmem b B A hpos (hprod ▸ hne) hB hA
  rw [hprod, finrank_padovanFibField, Fin.prod_univ_three] at hmat; dsimp [A] at hmat
  have hbase := mul_lt_mul_of_pos_right matveevConst_three_six_mul_lt
    (mul_pos (by linarith : 0 < A₁) (by linarith [Real.log_nonneg hB1] : 0 < 1 + Real.log B))
  linarith

private lemma isAlgebraic_of_mem_padovanFibField {x : ℝ} (hx : x ∈ padovanFibField) :
    IsAlgebraic ℚ x :=
  (IntermediateField.isIntegral_iff.mp
    (IsIntegral.of_finite ℚ (⟨x, hx⟩ : padovanFibField))).isAlgebraic

private lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma goldenRatio_pow_sub_one_height_and_log {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ k - 1 ∈ padovanFibField ∧ 0 < Real.goldenRatio ^ k - 1 ∧
      6 * NumberField.absLogHeight₁ (Real.goldenRatio ^ k - 1) ≤
        3 * (k : ℝ) * Real.log Real.goldenRatio + 6 * Real.log 2 ∧
      |Real.log (Real.goldenRatio ^ k - 1)| ≤ (k : ℝ) * Real.log Real.goldenRatio + 1 := by
  have hpow_mem := pow_mem goldenRatio_mem_padovanFibField k
  have hmem := padovanFibField.sub_mem hpow_mem padovanFibField.one_mem
  have hpos := sub_pos.mpr (one_lt_pow₀ Real.one_lt_goldenRatio (show k ≠ 0 by omega))
  have hsub := absLogHeight_sub_le (x := Real.goldenRatio ^ k) (y := 1)
    (isAlgebraic_of_mem_padovanFibField hpow_mem)
    (isAlgebraic_of_mem_padovanFibField padovanFibField.one_mem)
  have h10 : NumberField.absLogHeight₁ (1 : ℝ) = 0 := by simp
  rw [NumberField.absLogHeight₁_pow, absLogHeight_goldenRatio, h10, add_zero] at hsub
  have hhi : Real.log (Real.goldenRatio ^ k - 1) < (k : ℝ) * Real.log Real.goldenRatio := by
    rw [← Real.log_pow]; exact Real.log_lt_log hpos (by linarith)
  have hlo : -1 < Real.log (Real.goldenRatio ^ k - 1) := by
    have := pow_le_pow_right₀ Real.one_lt_goldenRatio.le hk
    simpa using Real.log_lt_log (Real.exp_pos _)
      (exp_neg_one_le_half.trans_lt (by linarith [goldenRatio_tight_bounds.1]))
  have hk_nn := mul_nonneg (Nat.cast_nonneg k) (Real.log_pos Real.one_lt_goldenRatio).le
  exact ⟨hmem, hpos, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma sqrt5_a_mul_padovanAlpha_pow_sub_one_height_and_log {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ k - 1) ∈ padovanFibField ∧
      0 < Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ k - 1) ∧
      6 * NumberField.absLogHeight₁ (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ k - 1)) ≤
        2 * (k : ℝ) * Real.log padovanAlpha + 7.23 + 6 * Real.log 2 ∧
      |Real.log (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ k - 1))| ≤
        (k : ℝ) * Real.log padovanAlpha + 1 := by
  let u := Real.sqrt 5 * padovanCoeffA; let v := padovanAlpha ^ k - 1
  have hu_mem := padovanFibField.mul_mem sqrt5_mem_padovanFibField
    padovanCoeffA_mem_padovanFibField
  have hp_mem := pow_mem padovanAlpha_mem_padovanFibField k
  have hv_mem : v ∈ padovanFibField := padovanFibField.sub_mem hp_mem padovanFibField.one_mem
  have hu_pos : 0 < u := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) padovanCoeffA_pos
  have hv_pos : 0 < v := sub_pos.mpr (one_lt_pow₀ one_lt_padovanAlpha (by omega))
  have hsub := absLogHeight_sub_le (x := padovanAlpha ^ k) (y := 1)
    (isAlgebraic_of_mem_padovanFibField hp_mem)
    (isAlgebraic_of_mem_padovanFibField padovanFibField.one_mem)
  have h10 : NumberField.absLogHeight₁ (1 : ℝ) = 0 := by simp
  rw [NumberField.absLogHeight₁_pow, absLogHeight_padovanAlpha, h10, add_zero] at hsub
  have hhmul := absLogHeight_mul_le (isAlgebraic_of_mem_padovanFibField hu_mem)
    (isAlgebraic_of_mem_padovanFibField hv_mem)
  have hu_enc := sqrt5_mul_padovanCoeffA_enclosure
  have hhi : Real.log (u * v) < (k : ℝ) * Real.log padovanAlpha + 1 := by
    have hexp1 : u < Real.exp 1 := by dsimp [u]; linarith [Real.add_one_le_exp (1 : ℝ), hu_enc.2.1]
    have huv_lt : u * v < Real.exp 1 * padovanAlpha ^ k := by
      have hv_lt : v < padovanAlpha ^ k := by dsimp [v]; linarith
      nlinarith [Real.exp_pos 1, pow_pos padovanAlpha_pos k]
    have hlt := Real.log_lt_log (mul_pos hu_pos hv_pos) huv_lt
    rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos padovanAlpha_pos k).ne', Real.log_exp,
      Real.log_pow] at hlt; linarith
  have hlo : -1 < Real.log (u * v) := by
    have hv_ge : padovanAlpha - 1 ≤ v := by
      dsimp [v]; linarith [pow_le_pow_right₀ one_lt_padovanAlpha.le hk]
    have hgt : Real.exp (-1) < u * v := by
      dsimp [u]
      exact exp_neg_one_le_half.trans_lt (by nlinarith [hu_enc.1, padovanAlpha_tight_bounds.1])
    simpa using Real.log_lt_log (Real.exp_pos _) hgt
  have hk_nn := mul_nonneg (Nat.cast_nonneg k) (Real.log_pos one_lt_padovanAlpha).le
  exact ⟨padovanFibField.mul_mem hu_mem hv_mem, mul_pos hu_pos hv_pos,
    by dsimp [v] at hhmul ⊢; linarith [six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_lt],
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma abs_intCast_le_two_n {b : ℤ} {n : ℕ} (h : b.natAbs ≤ 2 * n) :
    |(b : ℝ)| ≤ 2 * (n : ℝ) := by
  have hR : (b.natAbs : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h
  rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Step 1 of the Matveev bootstrap for $3 < m_1 < m$, $1 < n_1 < n$, and $300 \le n$. -/
theorem pillai_step1_min_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) (hn300 : 300 ≤ n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    min (((n : ℝ) - n₁) * Real.log Real.goldenRatio) (((m : ℝ) - m₁) * Real.log padovanAlpha) <
      8.45e13 * (1 + Real.log (2 * n)) := by
  have hm2n := pillai_m_lt_two_n hm₁ hm hn₁ hn heq (by omega)
  let γ₁ := Real.sqrt 5 * padovanCoeffA
  have hγ₁_mem := padovanFibField.mul_mem sqrt5_mem_padovanFibField
    padovanCoeffA_mem_padovanFibField
  have hγ₁_pos : 0 < γ₁ := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) padovanCoeffA_pos
  have hne_zero := pillai_lambda_ne_zero (m := m) (n := n) (by omega)
  have hne : γ₁ ^ (-1 : ℤ) * Real.goldenRatio ^ (n : ℤ) * padovanAlpha ^ (-(m : ℤ)) ≠ 1 := by
    rw [zpow_neg_one, zpow_natCast]; exact fun h ↦ hne_zero (sub_eq_zero.mpr h)
  have hmat := matveev_padovanFib_three hγ₁_mem hγ₁_pos (-1) (n : ℤ) (-(m : ℤ))
    (one_le_two_mul_cast hn300) (abs_intCast_le_two_n (by omega)) (abs_intCast_le_two_n (by omega))
    (abs_intCast_le_two_n (by omega)) six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_lt.le
    (sqrt5_mul_padovanCoeffA_enclosure.2.2.trans (by norm_num)) (by norm_num) hne
  rw [zpow_neg_one, zpow_natCast] at hmat
  have hlog_lt := Real.log_lt_log (abs_pos.mpr hne_zero) (pillai_lambda_abs_lt hm₁ hm hn₁ hn heq)
  have hL := one_add_log_two_n_gt hn300
  rcases le_total (Real.goldenRatio ^ ((n₁ : ℤ) - n + 6)) (padovanAlpha ^ ((m₁ : ℤ) - m + 3))
    with hmax | hmax
  · rw [max_eq_right hmax, Real.log_zpow] at hlog_lt; push_cast at hlog_lt
    linarith [min_le_right (((n : ℝ) - n₁) * Real.log Real.goldenRatio)
      (((m : ℝ) - m₁) * Real.log padovanAlpha), log_padovanAlpha_tight_bounds.2]
  · rw [max_eq_left hmax, Real.log_zpow] at hlog_lt; push_cast at hlog_lt
    linarith [min_le_left (((n : ℝ) - n₁) * Real.log Real.goldenRatio)
      (((m : ℝ) - m₁) * Real.log padovanAlpha), log_goldenRatio_tight_bounds.2]

/-- Step 2 of the Matveev bootstrap for $3 < m_1 < m$, $1 < n_1 < n$, and $300 \le n$. -/
theorem pillai_step2_max_lt {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) (hn300 : 300 ≤ n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    max (((n : ℝ) - n₁) * Real.log Real.goldenRatio) (((m : ℝ) - m₁) * Real.log padovanAlpha) <
      2.97e27 * (1 + Real.log (2 * n)) ^ 2 := by
  have hm2n := pillai_m_lt_two_n hm₁ hm hn₁ hn heq (by omega); have hB1 := one_le_two_mul_cast hn300
  have hstep1 := pillai_step1_min_lt hm₁ hm hn₁ hn hn300 heq
  set L : ℝ := 1 + Real.log (2 * (n : ℝ))
  have hL : 7 < L := one_add_log_two_n_gt hn300; have hL_sq : 49 < L ^ 2 := by nlinarith
  rcases le_total (((n : ℝ) - n₁) * Real.log Real.goldenRatio)
      (((m : ℝ) - m₁) * Real.log padovanAlpha) with hcase | hcase
  · rw [min_eq_left hcase] at hstep1
    obtain ⟨hnum_mem, hnum_pos, hnum_h, hnum_log⟩ :=
      goldenRatio_pow_sub_one_height_and_log (k := n - n₁) (by omega)
    rw [Nat.cast_sub hn.le] at hnum_h hnum_log; let u := Real.sqrt 5 * padovanCoeffA
    have hu_mem := padovanFibField.mul_mem sqrt5_mem_padovanFibField
      padovanCoeffA_mem_padovanFibField
    have hu_pos : 0 < u := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) padovanCoeffA_pos
    let γ₁ := (Real.goldenRatio ^ (n - n₁) - 1) / u; let A₁ : ℝ := 2.536e14 * L
    have hA₁_h : 6 * NumberField.absLogHeight₁ γ₁ ≤ A₁ := by
      have hdiv := absLogHeight_div_le (isAlgebraic_of_mem_padovanFibField hnum_mem)
        (isAlgebraic_of_mem_padovanFibField hu_mem)
      dsimp [γ₁, A₁, u] at hdiv ⊢
      linarith [six_mul_absLogHeight_sqrt5_mul_padovanCoeffA_lt, log_two_tight_bounds.2]
    have hA₁_log : |Real.log γ₁| ≤ A₁ := by
      have hldiv := Real.log_div hnum_pos.ne' hu_pos.ne'
      have htri := abs_sub (Real.log (Real.goldenRatio ^ (n - n₁) - 1)) (Real.log u)
      dsimp [A₁, γ₁]; rw [hldiv]; linarith [sqrt5_mul_padovanCoeffA_enclosure.2.2]
    have hne_zero := pillai_lambda1_ne_zero (m := m) (by omega : 3 ≤ n) hn
    have hne : γ₁ ^ (1 : ℤ) * Real.goldenRatio ^ (n₁ : ℤ) * padovanAlpha ^ (-(m : ℤ)) ≠ 1 := by
      rw [zpow_one, zpow_natCast]; exact fun h ↦ hne_zero (sub_eq_zero.mpr h)
    have hmat := matveev_padovanFib_three (padovanFibField.div_mem hnum_mem hu_mem)
      (div_pos hnum_pos hu_pos) 1 (n₁ : ℤ) (-(m : ℤ)) hB1 (abs_intCast_le_two_n (by omega))
      (abs_intCast_le_two_n (by omega)) (abs_intCast_le_two_n (by omega)) hA₁_h hA₁_log
      (by dsimp [A₁]; linarith) hne
    rw [zpow_one, zpow_natCast] at hmat
    have hlog_lt := Real.log_lt_log (abs_pos.mpr hne_zero)
      (pillai_lambda1_abs_lt hm₁ hm hn₁ hn heq)
    rw [Real.log_mul (by norm_num) (zpow_pos padovanAlpha_pos _).ne', Real.log_zpow] at hlog_lt
    push_cast at hlog_lt; dsimp [A₁, γ₁, u] at hmat
    have hlog365 : Real.log 3.65 ≤ 2.65 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3.65)]
    have hm_bound : ((m : ℝ) - m₁) * Real.log padovanAlpha < 2.97e27 * L ^ 2 := by nlinarith
    exact max_lt (hcase.trans_lt hm_bound) hm_bound
  · rw [min_eq_right hcase] at hstep1
    obtain ⟨hγ₁_mem, hγ₁_pos, hγ₁_h, hγ₁_log⟩ :=
      sqrt5_a_mul_padovanAlpha_pow_sub_one_height_and_log (k := m - m₁) (by omega)
    rw [Nat.cast_sub hm.le] at hγ₁_h hγ₁_log
    let γ₁ := Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1)
    let A₁ : ℝ := 1.691e14 * L
    have hA₁_h : 6 * NumberField.absLogHeight₁ γ₁ ≤ A₁ := by
      dsimp [A₁, γ₁]; linarith [log_two_tight_bounds.2]
    have hA₁_log : |Real.log γ₁| ≤ A₁ := by dsimp [A₁, γ₁]; linarith
    have hne_zero := pillai_lambda2_ne_zero (n := n) (by omega : 1 ≤ n) hm
    have hne : γ₁ ^ (-1 : ℤ) * Real.goldenRatio ^ (n : ℤ) * padovanAlpha ^ (-(m₁ : ℤ)) ≠ 1 := by
      rw [zpow_neg_one, zpow_natCast]; exact fun h ↦ hne_zero (sub_eq_zero.mpr h)
    have hmat := matveev_padovanFib_three hγ₁_mem hγ₁_pos (-1) (n : ℤ) (-(m₁ : ℤ)) hB1
      (abs_intCast_le_two_n (by omega)) (abs_intCast_le_two_n (by omega))
      (abs_intCast_le_two_n (by omega)) hA₁_h hA₁_log (by dsimp [A₁]; linarith) hne
    rw [zpow_neg_one, zpow_natCast] at hmat
    have hlog_lt := Real.log_lt_log (abs_pos.mpr hne_zero)
      (pillai_lambda2_abs_lt hm₁ hm hn₁ hn heq)
    rw [Real.log_mul (by norm_num) (zpow_pos Real.goldenRatio_pos _).ne', Real.log_zpow] at hlog_lt
    push_cast at hlog_lt; dsimp [A₁, γ₁] at hmat
    have hlog17 : Real.log 17 ≤ 16 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)]
    have hn_bound : ((n : ℝ) - n₁) * Real.log Real.goldenRatio < 2.97e27 * L ^ 2 := by
      nlinarith [log_goldenRatio_tight_bounds.2]
    exact max_lt hn_bound (hcase.trans_lt hn_bound)

/-- Step 3 of the Matveev bootstrap for $3 < m_1 < m$, $1 < n_1 < n$, and $300 \le n$. -/
theorem pillai_step3_log_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) (hn300 : 300 ≤ n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    ((n : ℝ) - 4) * Real.log Real.goldenRatio - Real.log 13.8 <
      2.081e41 * (1 + Real.log (2 * n)) ^ 3 := by
  have hm2n := pillai_m_lt_two_n hm₁ hm hn₁ hn heq (by omega)
  have hstep2 := pillai_step2_max_lt hm₁ hm hn₁ hn hn300 heq
  set L : ℝ := 1 + Real.log (2 * (n : ℝ))
  have hL : 7 < L := one_add_log_two_n_gt hn300; have hL_sq : 49 < L ^ 2 := by nlinarith
  have hn_lt := (le_max_left _ _).trans_lt hstep2; have hm_lt := (le_max_right _ _).trans_lt hstep2
  obtain ⟨hnum_mem, hnum_pos, hnum_h, hnum_log⟩ :=
    goldenRatio_pow_sub_one_height_and_log (k := n - n₁) (by omega)
  obtain ⟨hden_mem, hden_pos, hden_h, hden_log⟩ :=
    sqrt5_a_mul_padovanAlpha_pow_sub_one_height_and_log (k := m - m₁) (by omega)
  rw [Nat.cast_sub hn.le] at hnum_h hnum_log; rw [Nat.cast_sub hm.le] at hden_h hden_log
  let γ₁ := (Real.goldenRatio ^ (n - n₁) - 1) /
    (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1))
  let A₁ : ℝ := 1.78e28 * L ^ 2
  have hA₁_h : 6 * NumberField.absLogHeight₁ γ₁ ≤ A₁ := by
    have hdiv := absLogHeight_div_le (isAlgebraic_of_mem_padovanFibField hnum_mem)
      (isAlgebraic_of_mem_padovanFibField hden_mem)
    dsimp [γ₁, A₁] at hdiv ⊢; linarith [log_two_tight_bounds.2]
  have hA₁_log : |Real.log γ₁| ≤ A₁ := by
    have hldiv := Real.log_div hnum_pos.ne' hden_pos.ne'
    have htri := abs_sub (Real.log (Real.goldenRatio ^ (n - n₁) - 1))
      (Real.log (Real.sqrt 5 * padovanCoeffA * (padovanAlpha ^ (m - m₁) - 1)))
    dsimp [A₁, γ₁]; rw [hldiv]; linarith
  have hne_zero := pillai_lambda3_ne_zero (by omega : 3 ≤ n) hn hm
  have hne : γ₁ ^ (1 : ℤ) * Real.goldenRatio ^ (n₁ : ℤ) * padovanAlpha ^ (-(m₁ : ℤ)) ≠ 1 := by
    rw [zpow_one, zpow_natCast]; exact fun h ↦ hne_zero (sub_eq_zero.mpr h)
  have hmat := matveev_padovanFib_three (padovanFibField.div_mem hnum_mem hden_mem)
    (div_pos hnum_pos hden_pos) 1 (n₁ : ℤ) (-(m₁ : ℤ)) (one_le_two_mul_cast hn300)
    (abs_intCast_le_two_n (by omega)) (abs_intCast_le_two_n (by omega))
    (abs_intCast_le_two_n (by omega)) hA₁_h hA₁_log (by dsimp [A₁]; linarith) hne
  rw [zpow_one, zpow_natCast] at hmat
  have hlog_lt := Real.log_lt_log (abs_pos.mpr hne_zero) (pillai_lambda3_abs_lt hm₁ hm hn₁ hn heq)
  rw [Real.log_mul (by norm_num) (zpow_pos Real.goldenRatio_pos _).ne', Real.log_zpow] at hlog_lt
  push_cast at hlog_lt; dsimp [A₁, γ₁] at hmat; nlinarith

/-- Explicit upper bound $n < 7 \cdot 10^{47}$ from `pillai_step3_log_bound` for $n \ge 300$. -/
theorem pillai_n_lt_of_ge_300 {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n) (hn300 : 300 ≤ n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    n < 7 * 10 ^ 47 := by
  by_contra hge; have hn_ge : 7 * 10 ^ 47 ≤ n := Nat.le_of_not_lt hge
  have hnR : (7 : ℝ) * 10 ^ 47 ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hstep3 := pillai_step3_log_bound hm₁ hm hn₁ hn hn300 heq
  set x : ℝ := 2 * (n : ℝ); set K : ℝ := 14 * 10 ^ 47
  have hx_ge : K ≤ x := by dsimp [x, K]; linarith
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hxK_ge1 : 1 ≤ x / K := (one_le_div hK_pos).mpr hx_ge
  have hlogK_lt : Real.log K < 112 := by
    have hlt := Real.log_lt_log hK_pos (show K < (2 : ℝ) ^ 160 by dsimp [K]; norm_num)
    rw [Real.log_pow, show ((160 : ℕ) : ℝ) = 160 by norm_num] at hlt
    linarith [log_two_tight_bounds.2]
  set u : ℝ := (x / K) ^ ((1 : ℝ) / 4)
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow hxK_ge1 (by norm_num)
  have hu4 : u ^ 4 = x / K := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hlog_xK : Real.log (x / K) ≤ 4 * (u - 1) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    rw [← hu4, Real.log_pow, show ((4 : ℕ) : ℝ) = 4 by norm_num]; linarith
  have h1_log_x : 1 + Real.log x < 113 * u := by
    have hx_split : Real.log x = Real.log K + Real.log (x / K) := by
      conv_lhs => rw [show x = K * (x / K) from (mul_div_cancel₀ x hK_pos.ne').symm,
        Real.log_mul hK_pos.ne' (by positivity)]
    have hlt1 := add_lt_add_of_lt_of_le (by gcongr : 1 + Real.log K < 1 + 112) hlog_xK
    have hu_step : (1 + 112) + 4 * (u - 1) ≤ 113 * u := sub_nonneg.mp (by
      rw [show 113 * u - ((1 + 112) + 4 * (u - 1)) = 109 * (u - 1) by ring]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr hu_ge1))
    rw [hx_split, ← add_assoc]; exact hlt1.trans_le hu_step
  have h1_log_pos : 0 < 1 + Real.log x := (one_add_log_two_n_gt hn300).trans' (by norm_num)
  have hcube_lt : (1 + Real.log x) ^ 3 < 113 ^ 3 * (x / K) := by
    have := pow_lt_pow_left₀ h1_log_x h1_log_pos.le (by decide : 3 ≠ 0)
    have : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ hu_ge1 (by decide); rw [← hu4]; nlinarith
  have hrhs_lt : 2.081e41 * (1 + Real.log x) ^ 3 < 0.43 * (n : ℝ) := by
    rw [show x / K = (n : ℝ) / (7 * 10 ^ 47) by dsimp [x, K]; ring] at hcube_lt
    norm_num at hcube_lt ⊢; linarith
  have hlog138 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13.8)
  nlinarith [log_goldenRatio_tight_bounds.1]

/-- Analytic upper bound on all solutions $(m, m_1, n, n_1)$ of $\mathcal{P}_m - F_n =
\mathcal{P}_{m_1} - F_{n_1}$ with $3 < m_1 < m$ and $1 < n_1 < n$: $n < 7 \cdot 10^{47}$, together
with $m < 2n$ for $n \ge 12$ and $m \le 2n$ for $n \ge 8$. -/
theorem pillai_analytic_bound {m m₁ n n₁ : ℕ}
    (hm₁ : 3 < m₁) (hm : m₁ < m) (hn₁ : 1 < n₁) (hn : n₁ < n)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    n < 7 * 10 ^ 47 ∧ (12 ≤ n → m < 2 * n) ∧ (8 ≤ n → m ≤ 2 * n) := by
  refine ⟨?_, pillai_m_lt_two_n hm₁ hm hn₁ hn heq, pillai_m_le_two_n hm₁ hm hn₁ hn heq⟩
  rcases le_or_gt 300 n with hn300 | hlt300
  exacts [pillai_n_lt_of_ge_300 hm₁ hm hn₁ hn hn300 heq, by omega]

end Papers.arxiv_2207_11331
