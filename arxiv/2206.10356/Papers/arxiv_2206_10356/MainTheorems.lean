module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "Sums of Fibonacci
   numbers close to a power of 2", arXiv:2206.10356, https://arxiv.org/abs/2206.10356. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10356.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.DujellaPetho
public import Mathlib.NumberTheory.Height.NumberField

import Papers.arxiv_2206_10356.LogBounds
import Papers.arxiv_2206_10356.Reduction
import Papers.arxiv_2206_10356.SmallSolutions
import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Main Theorems, Preliminary Criteria, and Errata Witnesses (`arXiv:2206.10356`)

This module establishes Theorem 1.1 and Corollary 1.2 of Elchin Hasanalizade
(*Sums of Fibonacci numbers close to a power of 2*, `arXiv:2206.10356`), formalizes verbatim
statements of the preliminary tools (Theorem 2.1 / Matveev, Lemma 2.2 / Legendre, Lemma 2.3 /
Dujella–Pethő; Proposition 3.1 lives in `SmallSolutions`), records intended-domain sanity checks,
and provides explicit disproof witnesses for the source discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2206_10356.theorem_1_1`: exact classification of the 52 Fibonacci-sum solutions
  `(n, m, a)` to `|F_n + F_m - 2^a| < 2^(a/2)` (`n ≤ 42`, `a ≤ 28`), proved using Matveev's
  explicit linear-forms bound (`PaperLib.Real.matveev_linearForm_log` via `MatveevBound`).
- `Papers.arxiv_2206_10356.corollary_1_2`: exact classification of the 9 Lucas numbers `L_n`
  close to a power of `2` (`|L_n - 2^a| < 2^(a/2)`).
- `Papers.arxiv_2206_10356.theorem_2_1`: Matveev's linear-forms-in-logarithms lower bound
  (via `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).
- `Papers.arxiv_2206_10356.lemma_2_2`: bounded-partial-quotient Legendre criterion (standard
  Lean axioms).
- `Papers.arxiv_2206_10356.lemma_2_3`: Dujella–Pethő Baker–Davenport reduction lemma (standard
  Lean axioms).
- `Papers.arxiv_2206_10356.shifted_fib_contradicts_appendix_and_lucas`,
  `Papers.arxiv_2206_10356.not_eq7_and_na_lt_158_implies_n_lt_213`,
  `Papers.arxiv_2206_10356.not_step2_dp_bound_le_67`,
  `Papers.arxiv_2206_10356.step2_dp_bound_gt_67_at_q41`: errata disproof witnesses proved
  under standard Lean axioms.

## Source correspondence

Formalizes Theorem 1.1, Corollary 1.2, Theorem 2.1, Lemma 2.2, and Lemma 2.3 of `main.tex`.

## Formalization Notes

See `README.md#formalization-notes` and the errata witness theorems below; also
`not_fib_three_le_source_eq5` and `not_n_sub_a_source_404` in `Defs.lean`.
-/

public section

namespace Papers.arxiv_2206_10356

/-! ### Main Results (Theorem 1.1 and Corollary 1.2) -/

/-- **Theorem 1.1** (Hasanalizade, `arXiv:2206.10356`): there are exactly 52 solutions
`(n, m, a)` in positive integers (`1 ≤ m ≤ n`, `1 ≤ a`) to `|F_n + F_m - 2^a| < 2^(a/2)`, given
explicitly by `fibSumSolutions`. Every solution satisfies `n ≤ 42` and `a ≤ 28`.

Proved by combining the brute-force classification for `n ≤ 250` (`proposition_3_1`) with the
Matveev/Dujella–Pethő/Legendre nonexistence proof for `n > 250`
(`no_fibSumCloseToPowTwo_of_gt_250`). -/
theorem theorem_1_1 :
    (∀ n m a : ℕ, IsFibSumCloseToPowTwo n m a ↔ (n, m, a) ∈ fibSumSolutions) ∧
      fibSumSolutions.card = 52 ∧
      (∀ n m a : ℕ, (n, m, a) ∈ fibSumSolutions → n ≤ 42 ∧ a ≤ 28) := by
  refine ⟨fun n m a ↦ ?_, card_fibSumSolutions, fun n m a h ↦
    ⟨le_42_of_mem_fibSumSolutions h, le_28_of_mem_fibSumSolutions h⟩⟩
  by_cases hn : n ≤ 250
  · exact isFibSumCloseToPowTwo_le_250_iff hn
  · constructor
    · intro hsol
      exact absurd hsol (fun h ↦ no_fibSumCloseToPowTwo_of_gt_250 h (by omega))
    · intro hmem
      have h42 := le_42_of_mem_fibSumSolutions hmem
      omega

/-- **Corollary 1.2** (Hasanalizade, `arXiv:2206.10356`): there are exactly 9 pairs `(n, a)` of
positive integers (`1 ≤ n`, `1 ≤ a`) satisfying `|L_n - 2^a| < 2^(a/2)`, given explicitly by
`lucasSolutions = {(1, 1), (2, 1), (2, 2), (3, 2), (4, 3), (6, 4), (7, 5), (10, 7), (13, 9)}`.
-/
theorem corollary_1_2 :
    (∀ n a : ℕ, IsLucasCloseToPowTwo n a ↔ (n, a) ∈ lucasSolutions) ∧
      lucasSolutions.card = 9 := by
  refine ⟨fun n a ↦ ?_, card_lucasSolutions⟩
  by_cases hn : n ≤ 249
  · exact isLucasCloseToPowTwo_le_249_iff hn
  · constructor
    · intro hsol
      exact absurd hsol (fun h ↦ no_lucasCloseToPowTwo_of_gt_249 h (by omega))
    · intro hmem
      have h13 : n ≤ 13 := by
        rw [lucasSolutions_def] at hmem
        have hall : ∀ p ∈ ({(1, 1), (2, 1), (2, 2), (3, 2), (4, 3), (6, 4), (7, 5), (10, 7),
            (13, 9)} : Finset (ℕ × ℕ)), p.1 ≤ 13 := by decide
        exact hall (n, a) hmem
      omega

/-! ### Preliminary Criteria (Theorem 2.1, Lemma 2.2, Lemma 2.3) -/

/-- **Theorem 2.1** (Matveev, 2000; `\label{Matveev}` in Hasanalizade, `arXiv:2206.10356`):
explicit lower bound for a nonvanishing multiplicative linear form `∏_{i=1}^t γ_i^{b_i} - 1`
in positive real algebraic numbers `γ_i` in a real number field `E` of degree `D = [E : ℚ]`.
Derived from the registered `PaperLib` megatheorem
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log` via
`PaperLib.Real.exp_neg_lt_abs_of_matveev` (with no assumption that every `b_i` is nonzero). -/
theorem theorem_2_1 {t : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin t → E} {b : Fin t → ℤ} {B : ℝ} {A : Fin t → ℝ}
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hΛ : (∏ i : Fin t, (γ i : ℝ) ^ b i) - 1 ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    Real.exp (-(1.4 * 30 ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ E)) * (1 + Real.log B) * ∏ i : Fin t, A i)) <
      |(∏ i : Fin t, (γ i : ℝ) ^ b i) - 1| := by
  simpa [PaperLib.Real.matveevLowerBoundRHS_def, PaperLib.Real.mulLinearFormSubOne_def] using
    PaperLib.Real.exp_neg_lt_abs_of_matveev E hγ_pos
      (by simpa [PaperLib.Real.mulLinearFormSubOne_def] using hΛ) hB hA

/-- **Lemma 2.2** (Legendre criterion; `\label{Legendre}` in Hasanalizade, `arXiv:2206.10356`):
for an irrational real number `τ` whose `N`-th regular continued-fraction convergent denominator
exceeds `M ≥ 1`, every rational `r / s` with `0 < s < M` satisfies
`1 / ((a(M) + 2) * s ^ 2) < |τ - r / s|`, where `a(M) = max_{0 ≤ i ≤ N} a_i(τ)`. Proved under
standard Lean axioms via `Real.legendre_bound_of_convDen_gt`. -/
theorem lemma_2_2 {τ : ℝ} (hτ : Irrational τ) {M N : ℕ}
    (hM : 1 ≤ M) (hqN : M < (τ.convergent N).den) {r : ℤ} {s : ℕ}
    (hs0 : 0 < s) (hsM : s < M) :
    1 / (((Finset.range (N + 1)).sup (Dynamics.cfPartQuotNat τ) + 2 : ℕ) * (s : ℝ) ^ 2) <
      |τ - (r : ℝ) / (s : ℝ)| :=
  Real.legendre_bound_of_convDen_gt hτ hM (Dynamics.den_convergent_eq_convDen hτ N ▸ hqN)
    hs0 hsM

/-- **Lemma 2.3** (Dujella–Pethő, 1998; `\label{DP}` in Hasanalizade, `arXiv:2206.10356`): if
`ε := distInt (q * μ) - M * distInt (q * γ) > 0` for `q ≥ 1`, `A > 0`, `B > 1`, then no `(u, v, w)`
with `(u : ℝ) ≤ M` and `w ≥ log (A * q / ε) / log B` can satisfy
`|(u : ℝ) * γ - v + μ| < A * B ^ (-w)`. Strict generalization of the positive-integer convergent
statement, proved under standard Lean axioms via `Real.dujella_petho_no_solution`. -/
theorem lemma_2_3 {γ μ A B M w : ℝ} {q u : ℕ} {v : ℤ}
    (hq : 1 ≤ q) (hA : 0 < A) (hB : 1 < B) (hu : (u : ℝ) ≤ M)
    (hε : 0 < Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * γ))
    (hw : Real.log (A * (q : ℝ) /
      (Real.distInt ((q : ℝ) * μ) - M * Real.distInt ((q : ℝ) * γ))) / Real.log B ≤ w) :
    ¬ |(u : ℝ) * γ - (v : ℝ) + μ| < A * B ^ (-w) :=
  Real.dujella_petho_no_solution hq hA hB hu hε hw

/-! ### Intended-Domain Sanity Checks -/

/-- The largest Fibonacci-sum solution `(42, 29, 28)` in `fibSumSolutions` satisfies
`IsFibSumCloseToPowTwo`. -/
theorem isFibSumCloseToPowTwo_42_29_28 : IsFibSumCloseToPowTwo 42 29 28 :=
  isFibSumCloseToPowTwo_of_mem_fibSumSolutions (by rw [fibSumSolutions_def]; decide)

/-- Non-solution sanity check: `(43, 29, 28)` is not a Fibonacci-sum solution. -/
theorem not_isFibSumCloseToPowTwo_43_29_28 : ¬ IsFibSumCloseToPowTwo 43 29 28 := by
  intro h
  have hmem : (43, 29, 28) ∈ fibSumSolutions := theorem_1_1.1 43 29 28 |>.mp h
  exact absurd (le_42_of_mem_fibSumSolutions hmem) (by omega)

/-- The largest Lucas solution `(13, 9)` in `lucasSolutions` satisfies `IsLucasCloseToPowTwo`. -/
theorem isLucasCloseToPowTwo_13_9 : IsLucasCloseToPowTwo 13 9 :=
  isLucasCloseToPowTwo_of_mem_lucasSolutions (by rw [lucasSolutions_def]; decide)

/-- Non-solution sanity check: `(14, 9)` is not a Lucas solution. -/
theorem not_isLucasCloseToPowTwo_14_9 : ¬ IsLucasCloseToPowTwo 14 9 := by
  intro h
  have hmem : (14, 9) ∈ lucasSolutions := corollary_1_2.1 14 9 |>.mp h
  revert hmem
  rw [lucasSolutions_def]
  decide

/-! ### Source Discrepancy Disproof Witnesses -/

/-- Shifting Fibonacci indices to `F'_k = F_{k+1}` (corresponding to `F_0 = F_1 = 1` in Section 1
of `main.tex`) contradicts both `L_1 = F_0 + F_2` and the Appendix entry `(42, 29, 28)`,
confirming that standard indexing `F_0 = 0, F_1 = 1` (`Nat.fib`) is intended. -/
theorem shifted_fib_contradicts_appendix_and_lucas :
    Nat.fib (0 + 1) + Nat.fib (2 + 1) ≠ Nat.lucas 1 ∧
      ¬ IsCloseToPowTwo (Nat.fib (42 + 1) + Nat.fib (29 + 1)) 28 := by
  refine ⟨by rw [Nat.lucas_one]; decide, ?_⟩
  rw [isCloseToPowTwo_iff_sq_lt]
  decide

/-- Witness that the upper bound and lower bound of `\eqref{Eq7}` together with `n - a < 158` do
not imply `n < 213` (as asserted in Section 3.2, Step 1 of `main.tex`), witnessed at `(300, 208)`.
-/
theorem not_eq7_and_na_lt_158_implies_n_lt_213 :
    (300 : ℝ) * (Real.log Real.goldenRatio / Real.log 2) + Real.log 0.38 / Real.log 2 - 1 <
        (208 : ℝ) ∧
      (208 : ℝ) < (300 : ℝ) * (Real.log Real.goldenRatio / Real.log 2) + 1 ∧
      300 - 208 < 158 ∧
      ¬ (300 : ℕ) < 213 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog038_neg : Real.log 0.38 / Real.log 2 < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) hlog2_pos
  have hgt := log_goldenRatio_div_log_two_gt
  have hlt := log_goldenRatio_div_log_two_lt
  exact ⟨by nlinarith, by nlinarith, by omega, by omega⟩

/-- General Step 2 discrepancy witness: for every `q > 6 * (1.3e16)` and every `μ : ℝ` with
positive Dujella–Pethő margin `ε := distInt (q * μ) - 1.3e16 * distInt (q * γ)`, the
Dujella–Pethő threshold `log ((4 / log φ) * q / ε) / log √2` strictly exceeds `120` (hence is
never `≤ 67` as stated in Section 3.2, Step 2 of `main.tex`). -/
theorem not_step2_dp_bound_le_67 {q : ℕ} {μ : ℝ}
    (hq : 6 * (1.3e16 : ℝ) < (q : ℝ))
    (hε : 0 < Real.distInt ((q : ℝ) * μ) - (1.3e16 : ℝ) * Real.distInt ((q : ℝ) * gamma)) :
    120 < Real.log ((4 / Real.log Real.goldenRatio) * (q : ℝ) /
        (Real.distInt ((q : ℝ) * μ) - (1.3e16 : ℝ) * Real.distInt ((q : ℝ) * gamma))) /
      Real.log (Real.sqrt 2) := by
  set ε : ℝ := Real.distInt ((q : ℝ) * μ) - (1.3e16 : ℝ) * Real.distInt ((q : ℝ) * gamma)
  have hlogphi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogsqrt2_pos : 0 < Real.log (Real.sqrt 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    linarith
  have hε_le : ε ≤ 1 / 2 := by
    have h1 := Real.distInt_le_half ((q : ℝ) * μ)
    have h2 := Real.distInt_nonneg ((q : ℝ) * gamma)
    dsimp [ε]
    nlinarith
  have hA_gt : (8.31 : ℝ) < 4 / Real.log Real.goldenRatio := by
    rw [lt_div_iff₀ hlogphi_pos]
    linarith [log_goldenRatio_lt]
  have hnum_gt : (2 : ℝ) ^ (60 : ℕ) / 2 < (4 / Real.log Real.goldenRatio) * (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hmul : (8.31 : ℝ) * (6 * (1.3e16 : ℝ)) < (4 / Real.log Real.goldenRatio) * (q : ℝ) :=
      mul_lt_mul' hA_gt.le hq (by norm_num) (by positivity)
    linarith [show (2 : ℝ) ^ (60 : ℕ) / 2 < (8.31 : ℝ) * (6 * (1.3e16 : ℝ)) by norm_num]
  have hquot_gt : (2 : ℝ) ^ (60 : ℕ) < (4 / Real.log Real.goldenRatio) * (q : ℝ) / ε := by
    rw [lt_div_iff₀ hε]
    have h1 : (2 : ℝ) ^ (60 : ℕ) * ε ≤ (2 : ℝ) ^ (60 : ℕ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hε_le (by positivity)
    linarith
  have hlog_gt := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (60 : ℕ)) hquot_gt
  rw [Real.log_pow] at hlog_gt
  rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
  rw [lt_div_iff₀ (by linarith)]
  push_cast at hlog_gt
  linarith

/-- Concrete instantiation of `not_step2_dp_bound_le_67` at `q_{41} = 2252596765806035975` and
`t = 1` (`μ = log (√5 / (1 + φ⁻¹)) / log φ`), showing the actual Dujella–Pethő threshold exceeds
`67`. -/
theorem step2_dp_bound_gt_67_at_q41 :
    67 < Real.log ((4 / Real.log Real.goldenRatio) * ((gamma.convergent 41).den : ℝ) /
        (Real.distInt (((gamma.convergent 41).den : ℝ) *
            (Real.log (Real.sqrt 5 / (1 + Real.goldenRatio ^ (-1 : ℤ))) /
              Real.log Real.goldenRatio)) -
          (1.3e16 : ℝ) * Real.distInt (((gamma.convergent 41).den : ℝ) * gamma))) /
      Real.log (Real.sqrt 2) := by
  have hstep := step2_dp_bound (t := 1) (by decide) (by decide) (by decide) (by decide)
  rw [muT_apply, phiT_apply, Nat.cast_one] at hstep
  have hq41 : (6 * (1.3e16 : ℝ)) < ((gamma.convergent 41).den : ℝ) := by
    rw [convergent_den_gamma_eq 41, convDen_gamma_41_eq]
    norm_num
  linarith [not_step2_dp_bound_le_67 hq41 hstep.1]

end Papers.arxiv_2206_10356
