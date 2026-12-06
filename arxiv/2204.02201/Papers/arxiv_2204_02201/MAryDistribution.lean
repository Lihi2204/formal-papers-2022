module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02201.BinaryDistribution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 and Appendix A: The Size Distribution of Radius-One FLL Balls in the $m$-ary Case

This module formalizes Section 3.2 and Appendix A of Geyang Wang and
Qi Wang, *"On the size distribution of the fixed-length Levenshtein balls with radius one"*
(`arXiv:2204.02201`, 2024-02-23 revision):

1. **Auxiliary function $f_{m, n}(\boldsymbol{y})$ (`maryF`, lines 415–418)**:
   for integers $m, n, n'$ and $\boldsymbol{y} \in \mathbb{Z}_m^{n'}$,
   $$f_{m, n}(\boldsymbol{y}) = \rho(\boldsymbol{y})(m n - n - 1)
     - \frac{1}{2}\sum_{i=1}^{a(\boldsymbol{y})} s_i^2
     + \frac{3}{2}\sum_{i=1}^{a(\boldsymbol{y})} s_i - a(\boldsymbol{y}),$$
   satisfying $|L_1(\boldsymbol{x})| = f_{m, n}(\boldsymbol{x}) + 2$ for every
   $\boldsymbol{x} \in \mathbb{Z}_m^n$ (`card_fllBall_one_eq_maryF_add_two`).
2. **Lemma 3.4 (`maryF_partition_of_eq`,
   `maryF_partition_le_of_ne`, `maryF_partition_ge_of_ne`, `maryF_partition`)**:
   - Eq. (12): if $y_i = y_{i+1}$,
     $$f_{m, n}(\boldsymbol{y}) = f_{m, n}(\boldsymbol{y}_{[1, i]})
       + f_{m, n}(\boldsymbol{y}_{[i+1, n']}) - m n + n + 1;$$
   - Eq. (13): if $y_i \ne y_{i+1}$,
     $$f_{m, n}(\boldsymbol{y}_{[1, i]}) + f_{m, n}(\boldsymbol{y}_{[i+1, n']}) + 1
       - t(\boldsymbol{y}_{[1, i]}) h(\boldsymbol{y}_{[i+1, n']})
       \le f_{m, n}(\boldsymbol{y})
       \le f_{m, n}(\boldsymbol{y}_{[1, i]}) + f_{m, n}(\boldsymbol{y}_{[i+1, n']}).$$
3. **Doob martingale bounds Eq. (16), Eq. (17),
   Eq. (18), and Appendix A**:
   - $Z_1(\boldsymbol{x}) = Z_0(\boldsymbol{x})$ (`wordDoobMartingale_maryF_one_sub_zero`),
   - upper and lower bounds on $Z_i(\boldsymbol{x})$ (`wordDoobMartingale_maryF_le`,
     `wordDoobMartingale_maryF_ge`),
   - closed form for $g_{m, n}(i) = \mathbb{E}_{\boldsymbol{v} \in \mathbb{Z}_m^{n-i}}
     [f_{m, n}(\boldsymbol{v})]$ (`maryG`, `expect_maryF_eq_maryG`, `maryG_sub_prev`),
   - $|Z_i(\boldsymbol{x}) - Z_{i-1}(\boldsymbol{x})| \le n(m + 1/m)$ for $2 \le i \le n$
     (`abs_wordDoobMartingale_maryF_sub_le`).
4. **Theorem 3.5 (`mary_fllBall_one_tail_ge_lambda`,
   `mary_fllBall_one_tail_le_lambda`, `mary_fllBall_one_upper_tail`,
   `mary_fllBall_one_lower_tail`)**:
   for integers $m > 2, n > 3$ and any constant $c > 0$,
   $$\Pr\!\left(|L_1(\boldsymbol{x})| - \mathbb{E}[|L_1(\boldsymbol{x})|]
     \ge c \left(m + \frac{1}{m}\right) n \sqrt{n - 1}\right) \le e^{-c^2 / 2},$$
   $$\Pr\!\left(|L_1(\boldsymbol{x})| - \mathbb{E}[|L_1(\boldsymbol{x})|]
     \le -c \left(m + \frac{1}{m}\right) n \sqrt{n - 1}\right) \le e^{-c^2 / 2}.$$

## Main declarations

* `Papers.arxiv_2204_02201.maryF`: $f_{m, n}(\boldsymbol{y})$.
* `Papers.arxiv_2204_02201.card_fllBall_one_eq_maryF_add_two`:
  $|L_1(\boldsymbol{x})| = f_{m, n}(\boldsymbol{x}) + 2$.
* `Papers.arxiv_2204_02201.maryF_partition_of_eq`,
  `Papers.arxiv_2204_02201.maryF_partition_le_of_ne`,
  `Papers.arxiv_2204_02201.maryF_partition_ge_of_ne`,
  `Papers.arxiv_2204_02201.maryF_partition`: Lemma 3.4.
* `Papers.arxiv_2204_02201.maryG`,
  `Papers.arxiv_2204_02201.expect_maryF_eq_maryG`: Eq. (17).
* `Papers.arxiv_2204_02201.wordDoobMartingale_maryF_le`,
  `Papers.arxiv_2204_02201.wordDoobMartingale_maryF_ge`: Eq. (16).
* `Papers.arxiv_2204_02201.wordDoobMartingale_maryF_one_sub_zero`,
  `Papers.arxiv_2204_02201.abs_wordDoobMartingale_maryF_sub_le`: Eq. (18) and Appendix A.
* `Papers.arxiv_2204_02201.mary_fllBall_one_upper_tail`,
  `Papers.arxiv_2204_02201.mary_fllBall_one_lower_tail`: Theorem 3.5.

## Source correspondence

* `fllball_arxiv.tex`, Section 3.2 (lines 410–550) and
  Appendix A (lines 641–721).
-/

public section

namespace Papers.arxiv_2204_02201

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Definition of $f_{m, n}(\boldsymbol{y})$ and Relation to $|L_1(\boldsymbol{x})|$ -/

/-- **Auxiliary function $f_{m, n}(\boldsymbol{y})$ (Section 3.2, line 416)**: for parameters
$m, n \in \mathbb{N}$ and an $m$-ary word $\boldsymbol{y} \in \mathbb{Z}_m^{n'}$,
$$f_{m, n}(\boldsymbol{y}) = \rho(\boldsymbol{y})(m n - n - 1)
  - \frac{1}{2}\sum_{i=1}^{a(\boldsymbol{y})} s_i^2
  + \frac{3}{2}\sum_{i=1}^{a(\boldsymbol{y})} s_i - a(\boldsymbol{y}).$$ -/
@[nolint defsWithUnderscore]
noncomputable def maryF (m n : ℕ) {n' : ℕ} (y : Word m n') : ℝ :=
  (numRuns y : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) -
    (sumAltSegLenSq y : ℝ) / 2 + 3 * (sumAltSegLen y : ℝ) / 2 - (numAltSegments y : ℝ)

/-- By `half_sumAltSegLenSq_sub_three_halves`, for every word
$\boldsymbol{y} \in \mathbb{Z}_m^{n'}$,
$f_{m, n}(\boldsymbol{y}) = \rho(\boldsymbol{y})(m n - n - 1)
  - \#\mathrm{altSubsegments3}(\boldsymbol{y})$. -/
theorem maryF_eq_sub_card_altSubsegments3 (m n : ℕ) {n' : ℕ} (y : Word m n') :
    maryF m n y =
      (numRuns y : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) -
        ((altSubsegments3 y).card : ℝ) := by
  have hsq := half_sumAltSegLenSq_sub_three_halves y
  dsimp [maryF]
  linarith

/-- For any length-$1$ word $\boldsymbol{y} \in \mathbb{Z}_m^1$,
$f_{m, n}(\boldsymbol{y}) = m n - n - 1$ (Footnote 3, line 667). -/
@[simp, grind =]
theorem maryF_len_one (m n : ℕ) (y : Word m 1) :
    maryF m n y = (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 := by
  rw [maryF_eq_sub_card_altSubsegments3, numRuns_one]
  have hzero : (altSubsegments3 y).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨p, q⟩ h
    rw [mem_altSubsegments3_iff] at h
    have := h.2.2.1
    omega
  rw [hzero]
  push_cast
  ring

theorem maryF_of_len_eq_one (m n : ℕ) {k : ℕ} (hk : k = 1) (y : Word m k) :
    maryF m n y = (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 := by
  subst hk
  exact maryF_len_one m n y

/-- **Line 418 identity**: for any $m, n > 0$ and $\boldsymbol{x} \in \mathbb{Z}_m^n$,
$|L_1(\boldsymbol{x})| = f_{m, n}(\boldsymbol{x}) + 2$. -/
theorem card_fllBall_one_eq_maryF_add_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Word m n) :
    ((fllBall 1 x).card : ℝ) = maryF m n x + 2 := by
  have hball :
      ((fllBall 1 x).card : ℝ) + ((altSubsegments3 x).card : ℝ) +
        (numRuns x : ℝ) * ((n : ℝ) + 1) =
      (numRuns x : ℝ) * ((m : ℝ) * (n : ℝ)) + 2 := by
    exact_mod_cast card_fllBall_one_add_card_altSubsegments3 hm hn x
  have hf := maryF_eq_sub_card_altSubsegments3 m n x
  linarith

/-! ### 2. Lemma 3.4 and 1-Step Difference Bounds -/

/-- **Lemma 3.4(1) (Eq. (12))**:
for any cut index $0 < i < n'$ and $\boldsymbol{y} \in \mathbb{Z}_m^{n'}$ with $y_{i-1} = y_i$,
$$f_{m, n}(\boldsymbol{y}) = f_{m, n}(\boldsymbol{y}_{[1, i]})
  + f_{m, n}(\boldsymbol{y}_{[i+1, n']}) - m n + n + 1.$$ -/
theorem maryF_partition_of_eq (m n : ℕ) {n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (heq : y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩) :
    maryF m n y =
      maryF m n (prefixWord y i hi_lt.le) + maryF m n (suffixWord y i hi_lt.le) -
        (m : ℝ) * (n : ℝ) + (n : ℝ) + 1 := by
  rw [maryF_eq_sub_card_altSubsegments3 m n y,
    maryF_eq_sub_card_altSubsegments3 m n (prefixWord y i hi_lt.le),
    maryF_eq_sub_card_altSubsegments3 m n (suffixWord y i hi_lt.le)]
  have hruns := numRuns_prefix_add_suffix y hi_pos hi_lt
  simp only [heq, ↓reduceIte] at hruns
  have hruns_r :
      (numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        (numRuns y : ℝ) + 1 := by
    exact_mod_cast hruns
  have hmul :
      ((numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ)) *
        ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) =
      ((numRuns y : ℝ) + 1) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) := by
    rw [hruns_r]
  have halt :
      ((altSubsegments3 y).card : ℝ) =
        ((altSubsegments3 (prefixWord y i hi_lt.le)).card : ℝ) +
          ((altSubsegments3 (suffixWord y i hi_lt.le)).card : ℝ) := by
    exact_mod_cast card_altSubsegments3_of_eq y hi_pos hi_lt heq
  rw [halt]
  linarith

/-- **Lemma 3.4(2a) (Eq. (13) upper bound)**: for any cut index $0 < i < n'$ and
$\boldsymbol{y} \in \mathbb{Z}_m^{n'}$ with $y_{i-1} \ne y_i$,
$$f_{m, n}(\boldsymbol{y}) \le
  f_{m, n}(\boldsymbol{y}_{[1, i]}) + f_{m, n}(\boldsymbol{y}_{[i+1, n']}).$$ -/
theorem maryF_partition_le_of_ne (m n : ℕ) {n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (hne : y ⟨i - 1, by omega⟩ ≠ y ⟨i, hi_lt⟩) :
    maryF m n y ≤
      maryF m n (prefixWord y i hi_lt.le) + maryF m n (suffixWord y i hi_lt.le) := by
  rw [maryF_eq_sub_card_altSubsegments3 m n y,
    maryF_eq_sub_card_altSubsegments3 m n (prefixWord y i hi_lt.le),
    maryF_eq_sub_card_altSubsegments3 m n (suffixWord y i hi_lt.le)]
  have hruns := numRuns_prefix_add_suffix y hi_pos hi_lt
  simp only [hne, ↓reduceIte, add_zero] at hruns
  have hruns_r :
      (numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        (numRuns y : ℝ) := by
    exact_mod_cast hruns
  have hmul :
      ((numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ)) *
        ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) =
      (numRuns y : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) := by
    rw [hruns_r]
  have hcut := card_altSubsegments3_of_ne y hi_pos hi_lt hne
  dsimp only at hcut
  set l := i - altLeftEnd y i
  set r := altRightEnd y (i - 1) + 1 - i
  have hlr_ge : 1 ≤ l * r := Nat.mul_pos hcut.1 hcut.2.2.1
  have halt_ge_nat :
      (altSubsegments3 (prefixWord y i hi_lt.le)).card +
        (altSubsegments3 (suffixWord y i hi_lt.le)).card ≤
      (altSubsegments3 y).card := by
    have hEq := hcut.2.2.2.2.2
    omega
  have halt_ge :
      ((altSubsegments3 (prefixWord y i hi_lt.le)).card : ℝ) +
        ((altSubsegments3 (suffixWord y i hi_lt.le)).card : ℝ) ≤
      ((altSubsegments3 y).card : ℝ) := by
    exact_mod_cast halt_ge_nat
  linarith

/-- **Lemma 3.4(2b) (Eq. (13) lower bound)**: for any cut index $0 < i < n'$ and
$\boldsymbol{y} \in \mathbb{Z}_m^{n'}$ with $y_{i-1} \ne y_i$,
$$f_{m, n}(\boldsymbol{y}) \ge
  f_{m, n}(\boldsymbol{y}_{[1, i]}) + f_{m, n}(\boldsymbol{y}_{[i+1, n']}) + 1
  - t(\boldsymbol{y}_{[1, i]}) h(\boldsymbol{y}_{[i+1, n']}).$$ -/
theorem maryF_partition_ge_of_ne (m n : ℕ) {n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (hne : y ⟨i - 1, by omega⟩ ≠ y ⟨i, hi_lt⟩) :
    maryF m n (prefixWord y i hi_lt.le) + maryF m n (suffixWord y i hi_lt.le) + 1 -
      (lastAltLen (prefixWord y i hi_lt.le) : ℝ) *
        (firstAltLen (suffixWord y i hi_lt.le) : ℝ) ≤
    maryF m n y := by
  rw [maryF_eq_sub_card_altSubsegments3 m n y,
    maryF_eq_sub_card_altSubsegments3 m n (prefixWord y i hi_lt.le),
    maryF_eq_sub_card_altSubsegments3 m n (suffixWord y i hi_lt.le)]
  have hruns := numRuns_prefix_add_suffix y hi_pos hi_lt
  simp only [hne, ↓reduceIte, add_zero] at hruns
  have hruns_r :
      (numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        (numRuns y : ℝ) := by
    exact_mod_cast hruns
  have hmul :
      ((numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ)) *
        ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) =
      (numRuns y : ℝ) * ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) := by
    rw [hruns_r]
  have hcut := card_altSubsegments3_of_ne y hi_pos hi_lt hne
  dsimp only at hcut
  set l := i - altLeftEnd y i
  set r := altRightEnd y (i - 1) + 1 - i
  have hlr_le :
      l * r ≤ lastAltLen (prefixWord y i hi_lt.le) * firstAltLen (suffixWord y i hi_lt.le) :=
    Nat.mul_le_mul hcut.2.1 hcut.2.2.2.1
  have halt_le_nat :
      (altSubsegments3 y).card + 1 ≤
        (altSubsegments3 (prefixWord y i hi_lt.le)).card +
          (altSubsegments3 (suffixWord y i hi_lt.le)).card +
          lastAltLen (prefixWord y i hi_lt.le) * firstAltLen (suffixWord y i hi_lt.le) := by
    have hEq := hcut.2.2.2.2.2
    omega
  have halt_le :
      ((altSubsegments3 y).card : ℝ) + 1 ≤
        ((altSubsegments3 (prefixWord y i hi_lt.le)).card : ℝ) +
          ((altSubsegments3 (suffixWord y i hi_lt.le)).card : ℝ) +
          (lastAltLen (prefixWord y i hi_lt.le) : ℝ) *
            (firstAltLen (suffixWord y i hi_lt.le) : ℝ) := by
    exact_mod_cast halt_le_nat
  linarith

/-- **Lemma 3.4 (combined statement)**: for any $0 < i < n'$ and
$\boldsymbol{y} \in \mathbb{Z}_m^{n'}$, Eq. (12) holds when $y_{i-1} = y_i$ and Eq. (13) holds
when $y_{i-1} \ne y_i$. -/
theorem maryF_partition (m n : ℕ) {n' : ℕ} (y : Word m n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') :
    (y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩ →
      maryF m n y =
        maryF m n (prefixWord y i hi_lt.le) + maryF m n (suffixWord y i hi_lt.le) -
          (m : ℝ) * (n : ℝ) + (n : ℝ) + 1) ∧
    (y ⟨i - 1, by omega⟩ ≠ y ⟨i, hi_lt⟩ →
      maryF m n y ≤
        maryF m n (prefixWord y i hi_lt.le) + maryF m n (suffixWord y i hi_lt.le) ∧
      maryF m n (prefixWord y i hi_lt.le) + maryF m n (suffixWord y i hi_lt.le) + 1 -
        (lastAltLen (prefixWord y i hi_lt.le) : ℝ) *
          (firstAltLen (suffixWord y i hi_lt.le) : ℝ) ≤
        maryF m n y) :=
  ⟨maryF_partition_of_eq m n y hi_pos hi_lt,
    fun hne ↦ ⟨maryF_partition_le_of_ne m n y hi_pos hi_lt hne,
      maryF_partition_ge_of_ne m n y hi_pos hi_lt hne⟩⟩

/-- **Appendix A 1-step bounds on $f_{m, n}(\boldsymbol{y}) - f_{m, n}(\boldsymbol{y}_{[1, n'-1]})$
(lines 669 and 700)**: for $m \ge 2$, $2 \le n' \le n$, and $\boldsymbol{y} \in \mathbb{Z}_m^{n'}$,
$$0 \le f_{m, n}(\boldsymbol{y}) - f_{m, n}(\boldsymbol{y}_{[1, n'-1]}) \le m n - n - 1.$$ -/
theorem maryF_sub_prefixWord_sub_one_bounds {m n n' : ℕ} (hm : 2 ≤ m) (hn' : 1 < n')
    (hn'_le : n' ≤ n) (y : Word m n') :
    0 ≤ maryF m n y - maryF m n (prefixWord y (n' - 1) (by omega)) ∧
      maryF m n y - maryF m n (prefixWord y (n' - 1) (by omega)) ≤
        (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 := by
  have hi_pos : 0 < n' - 1 := by omega
  have hi_lt : n' - 1 < n' := by omega
  have hsub : n' - (n' - 1) = 1 := by omega
  have hsuf_f : maryF m n (suffixWord y (n' - 1) hi_lt.le) = (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 :=
    maryF_of_len_eq_one m n hsub (suffixWord y (n' - 1) hi_lt.le)
  have hsuf_h : firstAltLen (suffixWord y (n' - 1) hi_lt.le) = 1 :=
    firstAltLen_of_len_eq_one hsub (suffixWord y (n' - 1) hi_lt.le)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hmn_ge : (n : ℝ) ≤ (m : ℝ) * (n : ℝ) - (n : ℝ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  by_cases heq : y ⟨n' - 1 - 1, by omega⟩ = y ⟨n' - 1, hi_lt⟩
  · have h1 := maryF_partition_of_eq m n y hi_pos hi_lt heq
    rw [hsuf_f] at h1
    constructor <;> linarith
  · have hle := maryF_partition_le_of_ne m n y hi_pos hi_lt heq
    have hge := maryF_partition_ge_of_ne m n y hi_pos hi_lt heq
    rw [hsuf_f] at hle
    rw [hsuf_f, hsuf_h, Nat.cast_one, mul_one] at hge
    have ht_le_n : (lastAltLen (prefixWord y (n' - 1) hi_lt.le) : ℝ) ≤ (n : ℝ) := by
      have ht_le : lastAltLen (prefixWord y (n' - 1) hi_lt.le) ≤ n' - 1 :=
        (lastAltLen_spec hi_pos (prefixWord y (n' - 1) hi_lt.le)).2.1
      have : lastAltLen (prefixWord y (n' - 1) hi_lt.le) ≤ n := by omega
      exact_mod_cast this
    constructor <;> linarith

/-! ### 3. Closed-Form $g_{m, n}(i)$ (Eq. (17)) and Doob Martingale Bounds (Eqs. (16), (18)) -/

/-- **Equation (17) (line 521)**: for parameters $m, n, i \in \mathbb{N}$,
$$g_{m, n}(i) = n(n - i)\left(m + \frac{1}{m} - 2\right) - \frac{n}{m} + \frac{1}{m - 1}
  - \frac{1}{(m - 1)m^{n-i}} + i - \frac{1}{m^{n-i}}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def maryG (m n i : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - (i : ℝ)) * ((m : ℝ) + 1 / (m : ℝ) - 2) - (n : ℝ) / (m : ℝ) +
    1 / ((m : ℝ) - 1) - 1 / (((m : ℝ) - 1) * ((m : ℝ) ^ (n - i))) + (i : ℝ) -
    1 / ((m : ℝ) ^ (n - i))

/-- **Equation (17) (lines 518–522)**: for $m > 1$ and $i < n$, the uniform
expectation of $f_{m, n}(\boldsymbol{v})$ over $\boldsymbol{v} \in \mathbb{Z}_m^{n-i}$ equals
`maryG m n i`. -/
theorem expect_maryF_eq_maryG {m n i : ℕ} (hm : 1 < m) (hi : i < n) :
    uniformExpect (fun v : Word m (n - i) ↦ maryF m n v) = maryG m n i := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hni : 0 < n - i := Nat.sub_pos_of_lt hi
  have hpoint :
      (fun v : Word m (n - i) ↦ maryF m n v) =
        fun v : Word m (n - i) ↦
          ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) * (numRuns v : ℝ) -
            ((altSubsegments3 v).card : ℝ) := by
    funext v
    have h := maryF_eq_sub_card_altSubsegments3 m n v
    linarith
  have hruns :
      uniformExpect (fun v : Word m (n - i) ↦ (numRuns v : ℝ)) =
        ((n - i : ℕ) : ℝ) - (((n - i : ℕ) : ℝ) - 1) / (m : ℝ) := by
    rw [uniformExpect_def]
    have hsum :
        (∑ v : Word m (n - i), (numRuns v : ℝ)) =
          ((m : ℝ) ^ (n - i)) +
            ((n - i - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m : ℝ) ^ (n - i - 1)) := by
      exact_mod_cast sum_numRuns_eq (m := m) hni
    have hpow : (m : ℝ) ^ (n - i) = (m : ℝ) * ((m : ℝ) ^ (n - i - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hni]
    rw [hsum, Nat.cast_sub hni, Nat.cast_sub (by omega : 1 ≤ m), hpow]
    push_cast
    field_simp
    ring
  rw [hpoint, uniformExpect_sub, uniformExpect_const_mul, hruns,
    expect_card_altSubsegments3 hm hni, maryG]
  have hlen : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
  have hpow : (m : ℝ) ^ (n - i) = (m : ℝ) * ((m : ℝ) ^ (n - i - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hni]
  rw [hlen, hpow]
  field_simp
  ring

/-- At $i = n - 1$ ($n \ge 1, m > 1$), $g_{m, n}(n - 1) = m n - n - 1$. -/
theorem maryG_sub_one {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    maryG m n (n - 1) = (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsub : n - (n - 1) = 1 := by omega
  dsimp [maryG]
  rw [hsub, Nat.cast_sub hn, Nat.cast_one, pow_one]
  field_simp
  ring

/-- **Appendix A difference formula for $g_{m, n}$ (line 673)**: for $m > 1$ and $k + 1 < n$,
$$g_{m, n}(k + 1) - g_{m, n}(k) =
  1 - n\left(m + \frac{1}{m} - 2\right) - \frac{1}{m^{n - (k + 1)}}.$$ -/
theorem maryG_sub_prev {m n k : ℕ} (hm : 1 < m) (hk : k + 1 < n) :
    maryG m n (k + 1) - maryG m n k =
      1 - (n : ℝ) * ((m : ℝ) + 1 / (m : ℝ) - 2) - 1 / ((m : ℝ) ^ (n - (k + 1))) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm1_pos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow : (m : ℝ) ^ (n - k) = (m : ℝ) * ((m : ℝ) ^ (n - (k + 1))) := by
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  dsimp [maryG]
  rw [hpow]
  push_cast
  field_simp
  ring

private lemma adjNeFinset_comp_equiv {m n : ℕ} (σ : Fin m ≃ Fin m) (x : Word m n) :
    adjNeFinset (σ ∘ x) = adjNeFinset x := by
  ext k
  simp [adjNeFinset_def, σ.injective.ne_iff]

private lemma numRuns_comp_equiv {m n : ℕ} (σ : Fin m ≃ Fin m) (x : Word m n) :
    numRuns (σ ∘ x) = numRuns x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [numRuns_eq_one_add_card_adjNe hn, numRuns_eq_one_add_card_adjNe hn,
      adjNeFinset_comp_equiv]

private lemma altSubsegments3_comp_equiv {m n : ℕ} (σ : Fin m ≃ Fin m) (x : Word m n) :
    altSubsegments3 (σ ∘ x) = altSubsegments3 x := by
  ext ⟨p, q⟩
  simp only [mem_altSubsegments3_iff, isAltSegment_comp_equiv]

/-- **Equation (18), Case $i = 1$ (lines 483, 530, and 646)**:
for integers $m, n > 0$ and any $\boldsymbol{x} \in \mathbb{Z}_m^n$,
$$Z_1(\boldsymbol{x}) = Z_0(\boldsymbol{x}) \quad\text{and}\quad
  Z_1(\boldsymbol{x}) - Z_0(\boldsymbol{x}) = 0.$$ -/
theorem wordDoobMartingale_maryF_one_sub_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : Word m n) :
    wordDoobMartingale (maryF m n) 1 x - wordDoobMartingale (maryF m n) 0 x = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmin : min 1 n = 1 := Nat.min_eq_left hn
  have hfilter :
      (Finset.univ : Finset (Word m n)).filter
        (fun y ↦ prefixWord y (min 1 n) (min_le_right 1 n) =
          prefixWord x (min 1 n) (min_le_right 1 n)) =
      (Finset.univ : Finset (Word m n)).filter (fun y ↦ y ⟨0, hn⟩ = x ⟨0, hn⟩) := by
    refine Finset.filter_congr fun y _ ↦ ?_
    constructor
    · intro h
      exact congrFun h ⟨0, by omega⟩
    · intro h
      funext k
      have hk0 : k.1 = 0 := by omega
      have h1 : (⟨k.1, by omega⟩ : Fin n) = ⟨0, hn⟩ := by ext; exact hk0
      change y ⟨k.1, by omega⟩ = x ⟨k.1, by omega⟩
      rw [h1, h]
  have hsum_runs :
      (m : ℝ) * (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y ⟨0, hn⟩ = x ⟨0, hn⟩),
        (numRuns y : ℝ)) =
      ∑ y : Word m n, (numRuns y : ℝ) := by
    exact_mod_cast sum_filter_coord_eq_of_perm_invariant numRuns_comp_equiv ⟨0, hn⟩ (x ⟨0, hn⟩)
  have hsum_alt3 :
      (m : ℝ) * (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y ⟨0, hn⟩ = x ⟨0, hn⟩),
        ((altSubsegments3 y).card : ℝ)) =
      ∑ y : Word m n, ((altSubsegments3 y).card : ℝ) := by
    exact_mod_cast sum_filter_coord_eq_of_perm_invariant
      (fun σ y ↦ congrArg Finset.card (altSubsegments3_comp_equiv σ y)) ⟨0, hn⟩ (x ⟨0, hn⟩)
  have hsum_f :
      (m : ℝ) * (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y ⟨0, hn⟩ = x ⟨0, hn⟩),
        maryF m n y) =
      ∑ y : Word m n, maryF m n y := by
    simp_rw [maryF_eq_sub_card_altSubsegments3, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linear_combination ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) * hsum_runs - hsum_alt3
  rw [wordDoobMartingale_zero, wordDoobMartingale_def, uniformExpect_def, hfilter, hmin, ← hsum_f]
  have hpow : (m : ℝ) ^ n = (m : ℝ) * ((m : ℝ) ^ (n - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp
  ring

/-- **Equation (16), upper bound (lines 503–506)**: for $m > 1$,
$1 \le i < n$, and $\boldsymbol{x} \in \mathbb{Z}_m^n$,
$$Z_i(\boldsymbol{x}) \le f_{m, n}(\boldsymbol{x}_{[1, i]}) + g_{m, n}(i)
  - n + \frac{n}{m} + \frac{1}{m}.$$ -/
theorem wordDoobMartingale_maryF_le {m n i : ℕ} (hm : 1 < m) (hi_pos : 0 < i) (hi_lt : i < n)
    (x : Word m n) :
    wordDoobMartingale (maryF m n) i x ≤
      maryF m n (prefixWord x i hi_lt.le) + maryG m n i -
        (n : ℝ) + (n : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hni : 0 < n - i := Nat.sub_pos_of_lt hi_lt
  rw [wordDoobMartingale_eq_uniformExpect_suffix (maryF m n) hi_lt.le x]
  set u := prefixWord x i hi_lt.le
  set a := u ⟨i - 1, by omega⟩
  have hpoint_le :
      ∀ v : Word m (n - i),
        maryF m n (joinPrefixSuffix hi_lt.le u v) ≤
          (maryF m n u + maryF m n v) -
            if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 else 0 := by
    intro v
    have hleft : (joinPrefixSuffix hi_lt.le u v) ⟨i - 1, by omega⟩ = a := by
      have hlt : i - 1 < i := by omega
      simp [joinPrefixSuffix_def, hlt, a]
    have hright : (joinPrefixSuffix hi_lt.le u v) ⟨i, hi_lt⟩ = v ⟨0, hni⟩ := by
      simp [joinPrefixSuffix_def]
    by_cases hva : v ⟨0, hni⟩ = a
    · have heq := maryF_partition_of_eq m n (joinPrefixSuffix hi_lt.le u v) hi_pos hi_lt
        (by rw [hleft, hright, hva])
      rw [prefixWord_joinPrefixSuffix, suffixWord_joinPrefixSuffix] at heq
      simp only [hva, ↓reduceIte]
      linarith
    · have hle := maryF_partition_le_of_ne m n (joinPrefixSuffix hi_lt.le u v) hi_pos hi_lt
        (by rw [hleft, hright]; exact Ne.symm hva)
      rw [prefixWord_joinPrefixSuffix, suffixWord_joinPrefixSuffix] at hle
      simp only [hva, ↓reduceIte, sub_zero]
      exact hle
  have hexp_le :
      uniformExpect (fun v : Word m (n - i) ↦ maryF m n (joinPrefixSuffix hi_lt.le u v)) ≤
        uniformExpect (fun v : Word m (n - i) ↦
          (maryF m n u + maryF m n v) -
            if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 else 0) :=
    uniformExpect_le_uniformExpect hpoint_le
  refine hexp_le.trans_eq ?_
  rw [uniformExpect_sub, uniformExpect_add, uniformExpect_const (by omega),
    expect_maryF_eq_maryG hm hi_lt]
  have hcond :
      uniformExpect (fun v : Word m (n - i) ↦
        if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 else 0) =
      ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) / (m : ℝ) := by
    rw [uniformExpect_def]
    have hcard_eq :
        ((Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ = a)).card =
          m ^ (n - i - 1) := by
      have h1 := sum_filter_coord_eq_of_perm_invariant (m := m) (n := n - i)
        (g := fun _ ↦ 1) (fun _ _ ↦ rfl) ⟨0, hni⟩ a
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin] at h1
      have hpow : m ^ (n - i) = m * m ^ (n - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hni]
      exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans hpow)
    rw [← Finset.sum_filter, Finset.sum_const, hcard_eq, nsmul_eq_mul, Nat.cast_pow]
    have hpow : (m : ℝ) ^ (n - i) = (m : ℝ) * ((m : ℝ) ^ (n - i - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hni]
    rw [hpow]
    field_simp
  rw [hcond]
  field_simp
  ring

/-- **Equation (16), lower bound (lines 507–514)**: for $m > 1$,
$1 \le i < n$, and $\boldsymbol{x} \in \mathbb{Z}_m^n$,
$$Z_i(\boldsymbol{x}) \ge f_{m, n}(\boldsymbol{x}_{[1, i]}) + g_{m, n}(i)
  + 1 - n + \frac{n}{m}
  - \frac{m - 1}{m}\,t(\boldsymbol{x}_{[1, i]})\left(2 - \frac{1}{m^{n - i - 1}}\right).$$ -/
theorem wordDoobMartingale_maryF_ge {m n i : ℕ} (hm : 1 < m) (hi_pos : 0 < i) (hi_lt : i < n)
    (x : Word m n) :
    maryF m n (prefixWord x i hi_lt.le) + maryG m n i + 1 - (n : ℝ) + (n : ℝ) / (m : ℝ) -
      (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen (prefixWord x i hi_lt.le) : ℝ) *
        (2 - 1 / ((m : ℝ) ^ (n - i - 1))) ≤
    wordDoobMartingale (maryF m n) i x := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hni : 0 < n - i := Nat.sub_pos_of_lt hi_lt
  rw [wordDoobMartingale_eq_uniformExpect_suffix (maryF m n) hi_lt.le x]
  set u := prefixWord x i hi_lt.le
  set a := u ⟨i - 1, by omega⟩
  have hpoint_ge :
      ∀ v : Word m (n - i),
        (maryF m n u + maryF m n v) -
          (if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1
           else (lastAltLen u : ℝ) * (firstAltLen v : ℝ) - 1) ≤
        maryF m n (joinPrefixSuffix hi_lt.le u v) := by
    intro v
    have hleft : (joinPrefixSuffix hi_lt.le u v) ⟨i - 1, by omega⟩ = a := by
      have hlt : i - 1 < i := by omega
      simp [joinPrefixSuffix_def, hlt, a]
    have hright : (joinPrefixSuffix hi_lt.le u v) ⟨i, hi_lt⟩ = v ⟨0, hni⟩ := by
      simp [joinPrefixSuffix_def]
    by_cases hva : v ⟨0, hni⟩ = a
    · have heq := maryF_partition_of_eq m n (joinPrefixSuffix hi_lt.le u v) hi_pos hi_lt
        (by rw [hleft, hright, hva])
      rw [prefixWord_joinPrefixSuffix, suffixWord_joinPrefixSuffix] at heq
      simp only [hva, ↓reduceIte]
      linarith
    · have hge := maryF_partition_ge_of_ne m n (joinPrefixSuffix hi_lt.le u v) hi_pos hi_lt
        (by rw [hleft, hright]; exact Ne.symm hva)
      rw [prefixWord_joinPrefixSuffix, suffixWord_joinPrefixSuffix] at hge
      simp only [hva, ↓reduceIte]
      linarith
  have hexp_ge :
      uniformExpect (fun v : Word m (n - i) ↦
        (maryF m n u + maryF m n v) -
          (if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1
           else (lastAltLen u : ℝ) * (firstAltLen v : ℝ) - 1)) ≤
      uniformExpect (fun v : Word m (n - i) ↦ maryF m n (joinPrefixSuffix hi_lt.le u v)) :=
    uniformExpect_le_uniformExpect hpoint_ge
  refine le_trans ?_ hexp_ge
  rw [uniformExpect_sub, uniformExpect_add, uniformExpect_const (by omega),
    expect_maryF_eq_maryG hm hi_lt]
  have hcond :
      uniformExpect (fun v : Word m (n - i) ↦
        if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1
        else (lastAltLen u : ℝ) * (firstAltLen v : ℝ) - 1) =
      ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) / (m : ℝ) +
        (((m : ℝ) - 1) / (m : ℝ)) *
          ((lastAltLen u : ℝ) * (2 - 1 / ((m : ℝ) ^ (n - i - 1))) - 1) := by
    rw [uniformExpect_def]
    have hsplit :
        (∑ v : Word m (n - i),
          if v ⟨0, hni⟩ = a then (m : ℝ) * (n : ℝ) - (n : ℝ) - 1
          else (lastAltLen u : ℝ) * (firstAltLen v : ℝ) - 1) =
        (∑ v ∈ (Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ = a),
          ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1)) +
        (∑ v ∈ (Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a),
          ((lastAltLen u : ℝ) * (firstAltLen v : ℝ) - 1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Word m (n - i))) (fun v ↦ v ⟨0, hni⟩ = a)]
      congr 1
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [(Finset.mem_filter.mp hv).2]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [(Finset.mem_filter.mp hv).2]
    have hcard_eq :
        ((Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ = a)).card =
          m ^ (n - i - 1) := by
      have h1 := sum_filter_coord_eq_of_perm_invariant (m := m) (n := n - i)
        (g := fun _ ↦ 1) (fun _ _ ↦ rfl) ⟨0, hni⟩ a
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin] at h1
      have hpow : m ^ (n - i) = m * m ^ (n - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hni]
      exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans hpow)
    have hcard_ne :
        ((Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a)).card =
          (m - 1) * m ^ (n - i - 1) := by
      have htot := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Word m (n - i))) (fun v ↦ v ⟨0, hni⟩ = a) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_eq, Finset.card_univ,
        Fintype.card_pi, Finset.prod_const, Fintype.card_fin] at htot
      have hpow : m ^ (n - i) = m * m ^ (n - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hni]
      have htot' :
          m ^ (n - i - 1) +
            ((Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a)).card =
          (1 + (m - 1)) * m ^ (n - i - 1) := by
        rw [Nat.add_sub_of_le (by omega : 1 ≤ m), ← hpow, htot]
      rw [add_mul, one_mul] at htot'
      exact Nat.add_left_cancel htot'
    have hsum_h_eq :
        (m : ℝ) * (∑ v ∈ (Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ = a),
          (firstAltLen v : ℝ)) =
        2 * ((m : ℝ) ^ (n - i)) - (m : ℝ) := by
      have h1 :
          (m : ℝ) * (∑ v ∈ (Finset.univ : Finset (Word m (n - i))).filter
            (fun v ↦ v ⟨0, hni⟩ = a), (firstAltLen v : ℝ)) =
          ∑ v : Word m (n - i), (firstAltLen v : ℝ) := by
        exact_mod_cast sum_filter_coord_eq_of_perm_invariant firstAltLen_comp_equiv ⟨0, hni⟩ a
      have h2 :
          (∑ v : Word m (n - i), (firstAltLen v : ℝ)) + (m : ℝ) =
            2 * ((m : ℝ) ^ (n - i)) := by
        exact_mod_cast sum_firstAltLen_add_eq (m := m) hni
      linarith
    have hsum_h_ne :
        (m : ℝ) * (∑ v ∈ (Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a),
          (firstAltLen v : ℝ)) =
        ((m : ℝ) - 1) * (2 * ((m : ℝ) ^ (n - i)) - (m : ℝ)) := by
      have htotal :=
        Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Word m (n - i))) (fun v ↦ v ⟨0, hni⟩ = a)
          (fun v ↦ (firstAltLen v : ℝ))
      have h2 :
          (∑ v : Word m (n - i), (firstAltLen v : ℝ)) + (m : ℝ) =
            2 * ((m : ℝ) ^ (n - i)) := by
        exact_mod_cast sum_firstAltLen_add_eq (m := m) hni
      linear_combination (m : ℝ) * htotal + (m : ℝ) * h2 - hsum_h_eq
    have hne_val :
        (∑ v ∈ (Finset.univ : Finset (Word m (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a),
          (firstAltLen v : ℝ)) =
        ((m : ℝ) - 1) * (2 * ((m : ℝ) ^ (n - i)) - (m : ℝ)) / (m : ℝ) := by
      rw [eq_div_iff hm_pos.ne']
      linarith
    rw [hsplit, Finset.sum_const, hcard_eq, nsmul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, hcard_ne, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hne_val,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_pow]
    have hpow : (m : ℝ) ^ (n - i) = (m : ℝ) * ((m : ℝ) ^ (n - i - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hni]
    rw [hpow]
    field_simp
  rw [hcond]
  refine le_of_eq ?_
  field_simp
  ring

theorem maryF_prefixWord_of_eq (m n : ℕ) {k : ℕ} (x : Word m n) (hle : k ≤ n) (h : k = n) :
    maryF m n (prefixWord x k hle) = maryF m n x := by
  subst h
  rw [prefixWord_self]

/-- **Equation (18) and Appendix A (lines 528–536 and 641–720)**: for integers $m \ge 2$,
$n > 1$, $1 \le k < n$, and any $\boldsymbol{x} \in \mathbb{Z}_m^n$,
$$|Z_{k+1}(\boldsymbol{x}) - Z_k(\boldsymbol{x})| \le n\left(m + \frac{1}{m}\right).$$ -/
theorem abs_wordDoobMartingale_maryF_sub_le {m n k : ℕ} (hm : 2 ≤ m) (hk_pos : 0 < k)
    (hk_lt : k < n) (x : Word m n) :
    |wordDoobMartingale (maryF m n) (k + 1) x - wordDoobMartingale (maryF m n) k x| ≤
      (n : ℝ) * ((m : ℝ) + 1 / (m : ℝ)) := by
  have hm1 : 1 < m := by omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_le_n : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
  have hk1_le : k + 1 ≤ n := hk_lt
  set u₁ := prefixWord x (k + 1) hk1_le
  set u₀ := prefixWord x k (by omega : k ≤ n)
  have hu₀_eq : prefixWord u₁ k (Nat.le_succ k) = u₀ := by
    funext j
    rfl
  have hf_bounds := maryF_sub_prefixWord_sub_one_bounds hm (by omega : 1 < k + 1) hk1_le u₁
  have hpre : prefixWord u₁ (k + 1 - 1) (by omega) = u₀ := hu₀_eq
  rw [hpre] at hf_bounds
  have ht0_le : (lastAltLen u₀ : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (lastAltLen_spec hk_pos u₀).2.1
  have ht0_ge : (1 : ℝ) ≤ (lastAltLen u₀ : ℝ) := by
    exact_mod_cast (lastAltLen_spec hk_pos u₀).1
  have ht1_le : (lastAltLen u₁ : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast (lastAltLen_spec (Nat.succ_pos k) u₁).2.1
  have ht1_ge : (1 : ℝ) ≤ (lastAltLen u₁ : ℝ) := by
    exact_mod_cast (lastAltLen_spec (Nat.succ_pos k) u₁).1
  have hm_frac_nonneg : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    rw [div_nonneg_iff]
    left
    exact ⟨by linarith, by linarith⟩
  have hm_frac_le_one : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hinv_le_one : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hinv_nonneg : 0 ≤ 1 / (m : ℝ) := by positivity
  rw [abs_le]
  rcases eq_or_lt_of_le hk1_le with hkn | hk1_lt
  · -- Case $i = k + 1 = n$ (Appendix A, lines 696–720)
    have hk_eq : k = n - 1 := by omega
    have hu₁_self : maryF m n u₁ = maryF m n x :=
      maryF_prefixWord_of_eq m n x hk1_le hkn
    have hZn : wordDoobMartingale (maryF m n) (k + 1) x = maryF m n u₁ := by
      have h1 : wordDoobMartingale (maryF m n) (k + 1) x =
          wordDoobMartingale (maryF m n) n x := congrArg (fun j ↦ wordDoobMartingale _ j x) hkn
      rw [h1, wordDoobMartingale_self, hu₁_self]
    have hZk_le := wordDoobMartingale_maryF_le hm1 hk_pos hk_lt x
    have hZk_ge := wordDoobMartingale_maryF_ge hm1 hk_pos hk_lt x
    have hg_k : maryG m n k = (m : ℝ) * (n : ℝ) - (n : ℝ) - 1 := by
      rw [hk_eq]
      exact maryG_sub_one hm1 (by omega)
    have hsub0 : n - k - 1 = 0 := by omega
    rw [hg_k] at hZk_le hZk_ge
    rw [hsub0, pow_zero, div_one] at hZk_ge
    rw [hZn]
    have h_alg1 :
        maryF m n u₀ + ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) -
          (n : ℝ) + (n : ℝ) / (m : ℝ) + 1 / (m : ℝ) =
        maryF m n u₀ + (m : ℝ) * (n : ℝ) - 2 * (n : ℝ) - 1 +
          ((n : ℝ) + 1) * (1 / (m : ℝ)) := by ring
    have h_alg2 :
        maryF m n u₀ + ((m : ℝ) * (n : ℝ) - (n : ℝ) - 1) + 1 -
          (n : ℝ) + (n : ℝ) / (m : ℝ) -
          ((m : ℝ) - 1) / (m : ℝ) * (lastAltLen u₀ : ℝ) * (2 - 1) =
        maryF m n u₀ + (m : ℝ) * (n : ℝ) - 2 * (n : ℝ) + (n : ℝ) * (1 / (m : ℝ)) -
          ((m : ℝ) - 1) / (m : ℝ) * (lastAltLen u₀ : ℝ) := by ring
    have h_prod_nonneg : 0 ≤ ((n : ℝ) + 1) * (1 / (m : ℝ)) := by positivity
    have h_t_term_nonneg : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) * (lastAltLen u₀ : ℝ) :=
      mul_nonneg hm_frac_nonneg (by linarith)
    have h_t_term_le : ((m : ℝ) - 1) / (m : ℝ) * (lastAltLen u₀ : ℝ) ≤ (n : ℝ) := by
      calc
        ((m : ℝ) - 1) / (m : ℝ) * (lastAltLen u₀ : ℝ) ≤ 1 * (lastAltLen u₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hm_frac_le_one (by linarith)
        _ ≤ (n : ℝ) := by linarith
    have h_mn : 2 * (n : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      nlinarith [ (by positivity : (0 : ℝ) ≤ (n : ℝ)) ]
    have h_n_inv : 0 ≤ (n : ℝ) * (1 / (m : ℝ)) := by positivity
    have h_n_inv_le : (n : ℝ) * (1 / (m : ℝ)) ≤ (n : ℝ) := by
      nlinarith [ (by positivity : (0 : ℝ) ≤ (n : ℝ)) ]
    have h_target :
        (n : ℝ) * ((m : ℝ) + 1 / (m : ℝ)) =
          (m : ℝ) * (n : ℝ) + (n : ℝ) * (1 / (m : ℝ)) := by ring
    constructor
    · linarith [hf_bounds.1, hZk_le, h_alg1, h_target]
    · linarith [hf_bounds.2, hZk_ge, h_alg2, h_target]
  · -- Case $1 < i = k + 1 < n$ (Appendix A, lines 648–695)
    have hZ1_le := wordDoobMartingale_maryF_le hm1 (Nat.succ_pos k) hk1_lt x
    have hZ1_ge := wordDoobMartingale_maryF_ge hm1 (Nat.succ_pos k) hk1_lt x
    have hZ0_le := wordDoobMartingale_maryF_le hm1 hk_pos hk_lt x
    have hZ0_ge := wordDoobMartingale_maryF_ge hm1 hk_pos hk_lt x
    have hg_diff := maryG_sub_prev hm1 hk1_lt
    have hpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (n - (k + 1)) :=
      one_le_pow₀ (by linarith)
    have hpow_inv_le1 : 1 / ((m : ℝ) ^ (n - (k + 1))) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow_inv_nonneg : 0 ≤ 1 / ((m : ℝ) ^ (n - (k + 1))) := by positivity
    have hpow1_inv_nonneg : 0 ≤ 1 / ((m : ℝ) ^ (n - (k + 1) - 1)) := by positivity
    have hpow1_inv_le1 : 1 / ((m : ℝ) ^ (n - (k + 1) - 1)) ≤ 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ (n - (k + 1) - 1) := one_le_pow₀ (by linarith)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsub_eq : n - k - 1 = n - (k + 1) := by omega
    rw [hsub_eq] at hZ0_ge
    have ht1_bound :
        (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₁ : ℝ) *
          (2 - 1 / ((m : ℝ) ^ (n - (k + 1) - 1))) ≤ 2 * ((n : ℝ) - 1) := by
      have hfactor1 :
          (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₁ : ℝ) ≤ (n : ℝ) - 1 := by
        calc
          (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₁ : ℝ) ≤ 1 * (lastAltLen u₁ : ℝ) :=
            mul_le_mul_of_nonneg_right hm_frac_le_one (by linarith)
          _ ≤ (k : ℝ) + 1 := by linarith
          _ ≤ (n : ℝ) - 1 := by
            have : k + 1 + 1 ≤ n := hk1_lt
            have hr : (k : ℝ) + 1 + 1 ≤ (n : ℝ) := by exact_mod_cast this
            linarith
      have hfactor2 : 2 - 1 / ((m : ℝ) ^ (n - (k + 1) - 1)) ≤ 2 := by linarith
      have hfactor1_nonneg : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₁ : ℝ) :=
        mul_nonneg hm_frac_nonneg (by linarith)
      calc
        (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₁ : ℝ) *
            (2 - 1 / ((m : ℝ) ^ (n - (k + 1) - 1))) ≤
          (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₁ : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hfactor2 hfactor1_nonneg
        _ ≤ ((n : ℝ) - 1) * 2 := mul_le_mul_of_nonneg_right hfactor1 (by positivity)
        _ = 2 * ((n : ℝ) - 1) := by ring
    have ht0_bound :
        (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₀ : ℝ) *
          (2 - 1 / ((m : ℝ) ^ (n - (k + 1)))) ≤ (m : ℝ) * (n : ℝ) - (n : ℝ) := by
      have h2m_le : (((m : ℝ) - 1) / (m : ℝ)) * 2 ≤ (m : ℝ) - 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        nlinarith
      have hfactor2 : 2 - 1 / ((m : ℝ) ^ (n - (k + 1))) ≤ 2 := by linarith
      have hfactor1_nonneg : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₀ : ℝ) :=
        mul_nonneg hm_frac_nonneg (by linarith)
      calc
        (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₀ : ℝ) *
            (2 - 1 / ((m : ℝ) ^ (n - (k + 1)))) ≤
          (((m : ℝ) - 1) / (m : ℝ)) * (lastAltLen u₀ : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hfactor2 hfactor1_nonneg
        _ = (lastAltLen u₀ : ℝ) * ((((m : ℝ) - 1) / (m : ℝ)) * 2) := by ring
        _ ≤ (n : ℝ) * ((m : ℝ) - 1) :=
          mul_le_mul (by linarith) h2m_le (by positivity) (by positivity)
        _ = (m : ℝ) * (n : ℝ) - (n : ℝ) := by ring
    have h_mn : 2 * (n : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      nlinarith [ (by positivity : (0 : ℝ) ≤ (n : ℝ)) ]
    have h_n_inv : 0 ≤ (n : ℝ) / (m : ℝ) := by positivity
    have h_expand :
        (n : ℝ) * ((m : ℝ) + 1 / (m : ℝ) - 2) =
          (m : ℝ) * (n : ℝ) + (n : ℝ) / (m : ℝ) - 2 * (n : ℝ) := by ring
    have h_target :
        (n : ℝ) * ((m : ℝ) + 1 / (m : ℝ)) =
          (m : ℝ) * (n : ℝ) + (n : ℝ) / (m : ℝ) := by ring
    constructor
    · linarith [hZ1_ge, hZ0_le, hf_bounds.1, hg_diff, ht1_bound, h_expand, h_target]
    · linarith [hZ1_le, hZ0_ge, hf_bounds.2, hg_diff, ht0_bound, h_expand, h_target]

/-! ### 4. Theorem 3.5 and Non-Vacuity Witnesses -/

/-- **$m$-ary FLL ball Azuma upper-tail bound in $\lambda$-form**: for integers $m \ge 2$,
$n > 1$, and any $\lambda > 0$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \ge \lambda\right)
  \le \exp\!\left(\frac{-\lambda^2}{2(n - 1) n^2 \left(m + \frac{1}{m}\right)^2}\right).$$ -/
theorem mary_fllBall_one_tail_ge_lambda {m n : ℕ} (hm : 2 ≤ m) (hn : 1 < n)
    {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.univ : Finset (Word m n)).filter
      (fun x ↦ lam ≤ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)))).card : ℝ) /
      ((m : ℝ) ^ n) ≤
    Real.exp (-lam ^ 2 / (2 * ((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2)) := by
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  let c : ℕ → ℝ≥0 := fun k ↦
    if k = 0 then 0 else (n : ℝ≥0) * ((m : ℝ≥0) + 1 / (m : ℝ≥0))
  have hbound : ∀ k < n, ∀ x : Word m n,
      |wordDoobMartingale (maryF m n) (k + 1) x - wordDoobMartingale (maryF m n) k x| ≤
        (c k : ℝ) := by
    intro k hk x
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [wordDoobMartingale_maryF_one_sub_zero hm_pos hn_pos x, abs_zero]
      simp [c]
    · simp only [c, hk_pos.ne', ↓reduceIte]
      push_cast
      exact abs_wordDoobMartingale_maryF_sub_le hm hk_pos hk x
  have htail := wordDoobMartingale_tail_ge (m := m) (n := n) (maryF m n) hbound hlam
  have hpoint :
      (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) =
        fun y : Word m n ↦ maryF m n y + 2 := by
    funext y
    exact card_fllBall_one_eq_maryF_add_two hm_pos hn_pos y
  have hexp_shift :
      uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) =
        uniformExpect (n := n) (maryF m n) + 2 := by
    rw [hpoint, uniformExpect_add, uniformExpect_const hm_pos]
  have hfilter :
      (Finset.univ : Finset (Word m n)).filter
        (fun x ↦ lam ≤ ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ))) =
      (Finset.univ : Finset (Word m n)).filter
        (fun x ↦ lam ≤ maryF m n x - uniformExpect (n := n) (maryF m n)) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [card_fllBall_one_eq_maryF_add_two hm_pos hn_pos x, hexp_shift]
    constructor <;> intro h <;> linarith
  have hsum_c :
      2 * (∑ k ∈ Finset.range n, (c k : ℝ) ^ 2) =
        2 * ((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2 := by
    obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [c, ↓reduceIte, NNReal.coe_zero, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hfilter]
  refine htail.trans_eq ?_
  rw [hsum_c]

/-- **$m$-ary FLL ball Azuma lower-tail bound in $\lambda$-form**: for integers $m \ge 2$,
$n > 1$, and any $\lambda > 0$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \le -\lambda\right)
  \le \exp\!\left(\frac{-\lambda^2}{2(n - 1) n^2 \left(m + \frac{1}{m}\right)^2}\right).$$ -/
theorem mary_fllBall_one_tail_le_lambda {m n : ℕ} (hm : 2 ≤ m) (hn : 1 < n)
    {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.univ : Finset (Word m n)).filter
      (fun x ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) ≤ -lam)).card : ℝ) /
      ((m : ℝ) ^ n) ≤
    Real.exp (-lam ^ 2 / (2 * ((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2)) := by
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  let c : ℕ → ℝ≥0 := fun k ↦
    if k = 0 then 0 else (n : ℝ≥0) * ((m : ℝ≥0) + 1 / (m : ℝ≥0))
  have hbound : ∀ k < n, ∀ x : Word m n,
      |wordDoobMartingale (maryF m n) (k + 1) x - wordDoobMartingale (maryF m n) k x| ≤
        (c k : ℝ) := by
    intro k hk x
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [wordDoobMartingale_maryF_one_sub_zero hm_pos hn_pos x, abs_zero]
      simp [c]
    · simp only [c, hk_pos.ne', ↓reduceIte]
      push_cast
      exact abs_wordDoobMartingale_maryF_sub_le hm hk_pos hk x
  have htail := wordDoobMartingale_tail_le (m := m) (n := n) (maryF m n) hbound hlam
  have hpoint :
      (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) =
        fun y : Word m n ↦ maryF m n y + 2 := by
    funext y
    exact card_fllBall_one_eq_maryF_add_two hm_pos hn_pos y
  have hexp_shift :
      uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) =
        uniformExpect (n := n) (maryF m n) + 2 := by
    rw [hpoint, uniformExpect_add, uniformExpect_const hm_pos]
  have hfilter :
      (Finset.univ : Finset (Word m n)).filter
        (fun x ↦ ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) ≤ -lam) =
      (Finset.univ : Finset (Word m n)).filter
        (fun x ↦ maryF m n x - uniformExpect (n := n) (maryF m n) ≤ -lam) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [card_fllBall_one_eq_maryF_add_two hm_pos hn_pos x, hexp_shift]
    constructor <;> intro h <;> linarith
  have hsum_c :
      2 * (∑ k ∈ Finset.range n, (c k : ℝ) ^ 2) =
        2 * ((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2 := by
    obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [c, ↓reduceIte, NNReal.coe_zero, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hfilter]
  refine htail.trans_eq ?_
  rw [hsum_c]

/-- **Theorem 3.5 (Eq. (14))**:
for any integers $m > 2, n > 3$ and any constant $c > 0$, under the uniform distribution on
$\mathbb{Z}_m^n$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \ge c \left(m + \frac{1}{m}\right) n \sqrt{n - 1}\right)
  \le e^{-c^2 / 2}.$$ -/
theorem mary_fllBall_one_upper_tail {m n : ℕ} (hm : 2 < m) (hn : 3 < n)
    {c : ℝ} (hc : 0 < c) :
    (((Finset.univ : Finset (Word m n)).filter
      (fun x ↦ c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)))).card : ℝ) /
      ((m : ℝ) ^ n) ≤
    Real.exp (-c ^ 2 / 2) := by
  have hm2 : 2 ≤ m := hm.le
  have hn1 : 1 < n := by omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_inv_pos : 0 < (m : ℝ) + 1 / (m : ℝ) := by positivity
  have hlam : 0 < c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) := by
    positivity
  refine (mary_fllBall_one_tail_ge_lambda hm2 hn1 hlam).trans_eq ?_
  congr 1
  have hsq :
      (c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)) ^ 2 =
        c ^ 2 * (((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn1_pos.le]
    ring
  rw [hsq]
  field_simp

/-- **Theorem 3.5 (Eq. (15))**:
for any integers $m > 2, n > 3$ and any constant $c > 0$, under the uniform distribution on
$\mathbb{Z}_m^n$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_m^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \le -c \left(m + \frac{1}{m}\right) n \sqrt{n - 1}\right)
  \le e^{-c^2 / 2}.$$ -/
theorem mary_fllBall_one_lower_tail {m n : ℕ} (hm : 2 < m) (hn : 3 < n)
    {c : ℝ} (hc : 0 < c) :
    (((Finset.univ : Finset (Word m n)).filter
      (fun x ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word m n ↦ ((fllBall 1 y).card : ℝ)) ≤
          -(c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)))).card : ℝ) /
      ((m : ℝ) ^ n) ≤
    Real.exp (-c ^ 2 / 2) := by
  have hm2 : 2 ≤ m := hm.le
  have hn1 : 1 < n := by omega
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_inv_pos : 0 < (m : ℝ) + 1 / (m : ℝ) := by positivity
  have hlam : 0 < c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) := by
    positivity
  refine (mary_fllBall_one_tail_le_lambda hm2 hn1 hlam).trans_eq ?_
  congr 1
  have hsq :
      (c * ((m : ℝ) + 1 / (m : ℝ)) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)) ^ 2 =
        c ^ 2 * (((n : ℝ) - 1) * (n : ℝ) ^ 2 * ((m : ℝ) + 1 / (m : ℝ)) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn1_pos.le]
    ring
  rw [hsq]
  field_simp

/-- Intended-domain non-vacuity witness for Theorem 3.3 and Theorem 3.5:
1. on the paper's Example 2.1 binary word `exampleWord : Word 2 9`
   ($001100101 \in \mathbb{Z}_2^9$, $n = 9 > 3$), $|L_1(001100101)| = 47$,
   $\mathbb{E}_{\boldsymbol{x} \in \mathbb{Z}_2^9}[|L_1(\boldsymbol{x})|] = 39 - 1/256$, and both
   tail bounds of Theorem 3.3 hold at $n = 9, c = 1$;
2. on the ternary word class $\mathbb{Z}_3^6$ ($m = 3 > 2, n = 6 > 3$),
   $\mathbb{E}_{\boldsymbol{x} \in \mathbb{Z}_3^6}[|L_1(\boldsymbol{x})|] = 48 + 121/243$, and
   both tail bounds of Theorem 3.5 hold at $m = 3, n = 6, c = 1$. -/
theorem nonvacuity_fllBall_and_concentration_tails :
    (fllBall 1 exampleWord).card = 47 ∧
    uniformExpect (fun y : Word 2 9 ↦ ((fllBall 1 y).card : ℝ)) = 39 - 1 / 256 ∧
    (((Finset.univ : Finset (Word 2 9)).filter
      (fun x ↦ (1 : ℝ) * (9 : ℝ) * Real.sqrt ((9 : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word 2 9 ↦ ((fllBall 1 y).card : ℝ)))).card : ℝ) /
      ((2 : ℝ) ^ 9) ≤
    Real.exp (-2 * (1 : ℝ) ^ 2) ∧
    uniformExpect (fun y : Word 3 6 ↦ ((fllBall 1 y).card : ℝ)) = 48 + 121 / 243 ∧
    (((Finset.univ : Finset (Word 3 6)).filter
      (fun x ↦ (1 : ℝ) * ((3 : ℝ) + 1 / (3 : ℝ)) * (6 : ℝ) * Real.sqrt ((6 : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word 3 6 ↦ ((fllBall 1 y).card : ℝ)))).card : ℝ) /
      ((3 : ℝ) ^ 6) ≤
    Real.exp (-(1 : ℝ) ^ 2 / 2) ∧
    (((Finset.univ : Finset (Word 3 6)).filter
      (fun x ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 3 6 ↦ ((fllBall 1 y).card : ℝ)) ≤
          -((1 : ℝ) * ((3 : ℝ) + 1 / (3 : ℝ)) * (6 : ℝ) * Real.sqrt ((6 : ℝ) - 1)))).card : ℝ) /
      ((3 : ℝ) ^ 6) ≤
    Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  refine ⟨?_, ?_,
    binary_fllBall_one_upper_tail (by decide : 3 < 9) one_pos,
    ?_,
    mary_fllBall_one_upper_tail (by decide : 2 < 3) (by decide : 3 < 6) one_pos,
    mary_fllBall_one_lower_tail (by decide : 2 < 3) (by decide : 3 < 6) one_pos⟩
  · have h := card_fllBall_one_eq (by decide : 0 < 2) (by decide : 0 < 9) exampleWord
    have hruns : (numRuns exampleWord : ℝ) = 6 := by
      exact_mod_cast numRuns_exampleWord
    have halt : (numAltSegments exampleWord : ℝ) = 4 := by
      exact_mod_cast numAltSegments_exampleWord
    have hsum : (sumAltSegLen exampleWord : ℝ) = 9 := by
      exact_mod_cast sumAltSegLen_binary exampleWord
    have hsq : (sumAltSegLenSq exampleWord : ℝ) = 25 := by
      have : sumAltSegLenSq exampleWord = 25 := by decide
      exact_mod_cast this
    rw [hruns, halt, hsum, hsq] at h
    norm_num at h
    exact_mod_cast h
  · rw [expect_card_fllBall_one_binary (by decide : 1 < 9)]
    norm_num
  · rw [expect_card_fllBall_one (by decide : 1 < 3) (by decide : 1 < 6)]
    norm_num

end Papers.arxiv_2204_02201
