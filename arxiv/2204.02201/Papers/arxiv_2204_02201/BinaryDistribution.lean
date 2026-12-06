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

public import Papers.arxiv_2204_02201.Expectations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: The Size Distribution of Radius-One FLL Balls in the Binary Case

This module formalizes Section 3.1 of Geyang Wang and Qi Wang,
*"On the size distribution of the fixed-length Levenshtein balls with radius one"*
(`arXiv:2204.02201`, 2024-02-23 revision):

1. **Auxiliary function $f_n(\boldsymbol{y})$ (`binaryF`, Eq. (6))**:
   for $n, n' \in \mathbb{N}$ and $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$,
   $$f_n(\boldsymbol{y}) = \rho(\boldsymbol{y}) n -
     \frac{1}{2}\sum_{i=1}^{a(\boldsymbol{y})} s_i^2,$$
   satisfying $|L_1(\boldsymbol{x})| = f_n(\boldsymbol{x}) + \frac{n}{2} + 1$ for every
   $\boldsymbol{x} \in \mathbb{Z}_2^n$ (`card_fllBall_one_binary_eq`).
2. **Lemma 3.1 (`binaryF_partition_of_eq`,
   `binaryF_partition_of_ne`, `binaryF_partition`)**:
   for $i \in [n' - 1]$ and $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$,
   $$f_n(\boldsymbol{y}) = \begin{cases}
     f_n(\boldsymbol{y}_{[1, i]}) + f_n(\boldsymbol{y}_{[i+1, n']}) - n, &
       \text{if } y_i = y_{i+1}, \\
     f_n(\boldsymbol{y}_{[1, i]}) + f_n(\boldsymbol{y}_{[i+1, n']}) -
       t(\boldsymbol{y}_{[1, i]}) h(\boldsymbol{y}_{[i+1, n']}), &
       \text{if } y_i \ne y_{i+1}.
   \end{cases}$$
3. **Corollary 3.2 (`binaryF_sub_prefixWord_sub_one`)**:
   for $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$ ($n' \ge 2$),
   $$f_n(\boldsymbol{y}) - f_n(\boldsymbol{y}_{[1, n'-1]}) = \begin{cases}
     -\frac{1}{2}, & \text{if } y_{n'-1} = y_{n'}, \\
     n - \frac{1}{2} - t(\boldsymbol{y}_{[1, n'-1]}), & \text{if } y_{n'-1} \ne y_{n'}.
   \end{cases}$$
4. **Doob martingale closed-form Eq. (9) (`wordDoobMartingale_binaryF_eq`),
   step difference (`wordDoobMartingale_binaryF_sub_prev`), and
   Theorem 3.3 (`binary_fllBall_one_tail_ge_lambda`,
   `binary_fllBall_one_tail_le_lambda`, `binary_fllBall_one_upper_tail`,
   `binary_fllBall_one_lower_tail`)**:
   for $n > 3$ and $c > 0$,
   $$\Pr\!\left(|L_1(\boldsymbol{x})| - \mathbb{E}[|L_1(\boldsymbol{x})|]
     \ge c n \sqrt{n - 1}\right) \le e^{-2 c^2},$$
   $$\Pr\!\left(|L_1(\boldsymbol{x})| - \mathbb{E}[|L_1(\boldsymbol{x})|]
     \le -c n \sqrt{n - 1}\right) \le e^{-2 c^2}.$$

## Main declarations

* `Papers.arxiv_2204_02201.binaryF`: $f_n(\boldsymbol{y})$ (Eq. (6)).
* `Papers.arxiv_2204_02201.card_fllBall_one_binary_eq`:
  $|L_1(\boldsymbol{x})| = f_n(\boldsymbol{x}) + \frac{n}{2} + 1$.
* `Papers.arxiv_2204_02201.binaryF_partition_of_eq`,
  `Papers.arxiv_2204_02201.binaryF_partition_of_ne`,
  `Papers.arxiv_2204_02201.binaryF_partition`: Lemma 3.1.
* `Papers.arxiv_2204_02201.binaryF_sub_prefixWord_sub_one`: Corollary 3.2.
* `Papers.arxiv_2204_02201.wordDoobMartingale_binaryF_eq`: Eq. (9).
* `Papers.arxiv_2204_02201.wordDoobMartingale_binaryF_sub_prev`: Doob martingale differences.
* `Papers.arxiv_2204_02201.wordDoobMartingale_binaryF_one_sub_zero`: $Z_1 - Z_0 = 0$.
* `Papers.arxiv_2204_02201.abs_wordDoobMartingale_binaryF_sub_le`: $|Z_i - Z_{i-1}| \le n / 2$.
* `Papers.arxiv_2204_02201.expect_card_fllBall_one_binary`:
  $\mathbb{E}_{\boldsymbol{x} \in \mathbb{Z}_2^n}[|L_1(\boldsymbol{x})|] =
    \frac{n^2}{2} - \frac{n}{2} - \frac{1}{2^{n-1}} + 3$.
* `Papers.arxiv_2204_02201.binary_fllBall_one_upper_tail`,
  `Papers.arxiv_2204_02201.binary_fllBall_one_lower_tail`: Theorem 3.3.

## Source correspondence

* `fllball_arxiv.tex`, Section 3.1, lines 265–405.
-/

public section

namespace Papers.arxiv_2204_02201

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Definition of $f_n(\boldsymbol{y})$ (Eq. (6)) and Relation to $|L_1(\boldsymbol{x})|$ -/

@[simp]
theorem prefixWord_self {m n : ℕ} (x : Word m n) (h : n ≤ n := le_rfl) :
    prefixWord x n h = x :=
  rfl

theorem prefixWord_succ_eq_snocWord {m n k : ℕ} (hk : k < n) (x : Word m n) :
    prefixWord x (k + 1) hk = snocWord (prefixWord x k hk.le) (x ⟨k, hk⟩) := by
  funext j
  by_cases hj : j.1 < k
  · have hcast : j = (⟨j.1, hj⟩ : Fin k).castSucc := rfl
    rw [hcast, snocWord_castSucc]
    rfl
  · have hlast : j = Fin.last k := Fin.ext (by dsimp; omega)
    rw [hlast, snocWord_last]
    rfl

theorem firstAltLen_of_len_eq_one {m k : ℕ} (hk : k = 1) (y : Word m k) :
    firstAltLen y = 1 := by
  subst hk
  exact firstAltLen_one y

/-- **Equation (6)**: for a parameter $n \in \mathbb{N}$ and a binary word
$\boldsymbol{y} \in \mathbb{Z}_2^{n'}$,
$$f_n(\boldsymbol{y}) = \rho(\boldsymbol{y}) n -
  \frac{1}{2}\sum_{i=1}^{a(\boldsymbol{y})} s_i^2.$$ -/
@[nolint defsWithUnderscore]
noncomputable def binaryF (n : ℕ) {n' : ℕ} (y : Word 2 n') : ℝ :=
  (numRuns y : ℝ) * (n : ℝ) - (sumAltSegLenSq y : ℝ) / 2

/-- For $n' > 0$ and $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$,
$f_n(\boldsymbol{y}) = (n - 1) \rho(\boldsymbol{y}) - \#\mathrm{altSubsegments3}(\boldsymbol{y})
  - \frac{n'}{2} + 1$. -/
theorem binaryF_eq_sub_card_altSubsegments3 (n : ℕ) {n' : ℕ} (hn' : 0 < n') (y : Word 2 n') :
    binaryF n y =
      ((n : ℝ) - 1) * (numRuns y : ℝ) - ((altSubsegments3 y).card : ℝ) - (n' : ℝ) / 2 + 1 := by
  have hsq := half_sumAltSegLenSq_sub_three_halves y
  have hsum : (sumAltSegLen y : ℝ) = (n' : ℝ) := by
    exact_mod_cast sumAltSegLen_binary y
  have hruns : (numRuns y : ℝ) + (numAltSegments y : ℝ) = (n' : ℝ) + 1 := by
    exact_mod_cast numRuns_add_numAltSegments_binary hn' y
  dsimp [binaryF]
  linarith

/-- For any length-$1$ binary word $\boldsymbol{y} \in \mathbb{Z}_2^1$,
$f_n(\boldsymbol{y}) = n - \frac{1}{2}$. -/
@[simp, grind =]
theorem binaryF_len_one (n : ℕ) (y : Word 2 1) :
    binaryF n y = (n : ℝ) - 1 / 2 := by
  rw [binaryF_eq_sub_card_altSubsegments3 n Nat.one_pos y, numRuns_one]
  have hzero : (altSubsegments3 y).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨p, q⟩ h
    rw [mem_altSubsegments3_iff] at h
    have := h.2.2.1
    omega
  rw [hzero]
  push_cast
  ring

theorem binaryF_of_len_eq_one (n : ℕ) {k : ℕ} (hk : k = 1) (y : Word 2 k) :
    binaryF n y = (n : ℝ) - 1 / 2 := by
  subst hk
  exact binaryF_len_one n y

/-- **Line 274 identity**: for any $n > 0$ and $\boldsymbol{x} \in \mathbb{Z}_2^n$,
$|L_1(\boldsymbol{x})| = f_n(\boldsymbol{x}) + \frac{n}{2} + 1$. -/
theorem card_fllBall_one_binary_eq {n : ℕ} (hn : 0 < n) (x : Word 2 n) :
    ((fllBall 1 x).card : ℝ) = binaryF n x + (n : ℝ) / 2 + 1 := by
  have hball :
      ((fllBall 1 x).card : ℝ) + ((altSubsegments3 x).card : ℝ) +
        (numRuns x : ℝ) * ((n : ℝ) + 1) =
      (numRuns x : ℝ) * (2 * (n : ℝ)) + 2 := by
    exact_mod_cast card_fllBall_one_add_card_altSubsegments3 (by decide : 0 < 2) hn x
  have hf := binaryF_eq_sub_card_altSubsegments3 n hn x
  linarith

/-! ### 2. Lemma 3.1 and Corollary 3.2 -/

/-- **Lemma 3.1 (Case 1: $y_i = y_{i+1}$)**: for $n \in \mathbb{N}$,
$n' \ge 2$, any cut index $0 < i < n'$, and $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$ with
$y_{i-1} = y_i$,
$$f_n(\boldsymbol{y}) = f_n(\boldsymbol{y}_{[1, i]}) + f_n(\boldsymbol{y}_{[i+1, n']}) - n.$$ -/
theorem binaryF_partition_of_eq (n : ℕ) {n' : ℕ} (y : Word 2 n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (heq : y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩) :
    binaryF n y =
      binaryF n (prefixWord y i hi_lt.le) + binaryF n (suffixWord y i hi_lt.le) - (n : ℝ) := by
  have hn' : 0 < n' := lt_trans hi_pos hi_lt
  have hni : 0 < n' - i := Nat.sub_pos_of_lt hi_lt
  rw [binaryF_eq_sub_card_altSubsegments3 n hn' y,
    binaryF_eq_sub_card_altSubsegments3 n hi_pos (prefixWord y i hi_lt.le),
    binaryF_eq_sub_card_altSubsegments3 n hni (suffixWord y i hi_lt.le)]
  have hruns := numRuns_prefix_add_suffix y hi_pos hi_lt
  simp only [heq, ↓reduceIte] at hruns
  have hruns_r :
      (numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        (numRuns y : ℝ) + 1 := by
    exact_mod_cast hruns
  have hmul :
      ((n : ℝ) - 1) * (numRuns (prefixWord y i hi_lt.le) : ℝ) +
        ((n : ℝ) - 1) * (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        ((n : ℝ) - 1) * (numRuns y : ℝ) + ((n : ℝ) - 1) := by
    calc
      ((n : ℝ) - 1) * (numRuns (prefixWord y i hi_lt.le) : ℝ) +
          ((n : ℝ) - 1) * (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        ((n : ℝ) - 1) *
          ((numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ)) := by
        ring
      _ = ((n : ℝ) - 1) * (numRuns y : ℝ) + ((n : ℝ) - 1) := by
        rw [hruns_r]
        ring
  have halt :
      ((altSubsegments3 y).card : ℝ) =
        ((altSubsegments3 (prefixWord y i hi_lt.le)).card : ℝ) +
          ((altSubsegments3 (suffixWord y i hi_lt.le)).card : ℝ) := by
    exact_mod_cast card_altSubsegments3_of_eq y hi_pos hi_lt heq
  have hlen : ((n' - i : ℕ) : ℝ) = (n' : ℝ) - (i : ℝ) := Nat.cast_sub hi_lt.le
  rw [hlen, halt]
  linarith

/-- **Lemma 3.1 (Case 2: $y_i \ne y_{i+1}$)**: for
$n \in \mathbb{N}$, $n' \ge 2$, any cut index $0 < i < n'$, and
$\boldsymbol{y} \in \mathbb{Z}_2^{n'}$ with $y_{i-1} \ne y_i$,
$$f_n(\boldsymbol{y}) = f_n(\boldsymbol{y}_{[1, i]}) + f_n(\boldsymbol{y}_{[i+1, n']})
  - t(\boldsymbol{y}_{[1, i]}) h(\boldsymbol{y}_{[i+1, n']}).$$ -/
theorem binaryF_partition_of_ne (n : ℕ) {n' : ℕ} (y : Word 2 n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') (hne : y ⟨i - 1, by omega⟩ ≠ y ⟨i, hi_lt⟩) :
    binaryF n y =
      binaryF n (prefixWord y i hi_lt.le) + binaryF n (suffixWord y i hi_lt.le) -
        (lastAltLen (prefixWord y i hi_lt.le) : ℝ) *
          (firstAltLen (suffixWord y i hi_lt.le) : ℝ) := by
  have hn' : 0 < n' := lt_trans hi_pos hi_lt
  have hni : 0 < n' - i := Nat.sub_pos_of_lt hi_lt
  rw [binaryF_eq_sub_card_altSubsegments3 n hn' y,
    binaryF_eq_sub_card_altSubsegments3 n hi_pos (prefixWord y i hi_lt.le),
    binaryF_eq_sub_card_altSubsegments3 n hni (suffixWord y i hi_lt.le)]
  have hruns := numRuns_prefix_add_suffix y hi_pos hi_lt
  simp only [hne, ↓reduceIte, add_zero] at hruns
  have hruns_r :
      (numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        (numRuns y : ℝ) := by
    exact_mod_cast hruns
  have hmul :
      ((n : ℝ) - 1) * (numRuns (prefixWord y i hi_lt.le) : ℝ) +
        ((n : ℝ) - 1) * (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        ((n : ℝ) - 1) * (numRuns y : ℝ) := by
    calc
      ((n : ℝ) - 1) * (numRuns (prefixWord y i hi_lt.le) : ℝ) +
          ((n : ℝ) - 1) * (numRuns (suffixWord y i hi_lt.le) : ℝ) =
        ((n : ℝ) - 1) *
          ((numRuns (prefixWord y i hi_lt.le) : ℝ) + (numRuns (suffixWord y i hi_lt.le) : ℝ)) := by
        ring
      _ = ((n : ℝ) - 1) * (numRuns y : ℝ) := by rw [hruns_r]
  have hcut := card_altSubsegments3_of_ne y hi_pos hi_lt hne
  dsimp only at hcut
  have hlr := hcut.2.2.2.2.1 rfl
  have halt_nat :
      (altSubsegments3 y).card + 1 =
        (altSubsegments3 (prefixWord y i hi_lt.le)).card +
          (altSubsegments3 (suffixWord y i hi_lt.le)).card +
          lastAltLen (prefixWord y i hi_lt.le) * firstAltLen (suffixWord y i hi_lt.le) := by
    have hEq := hcut.2.2.2.2.2
    rw [hlr.1, hlr.2] at hEq
    exact hEq
  have halt :
      ((altSubsegments3 y).card : ℝ) + 1 =
        ((altSubsegments3 (prefixWord y i hi_lt.le)).card : ℝ) +
          ((altSubsegments3 (suffixWord y i hi_lt.le)).card : ℝ) +
          (lastAltLen (prefixWord y i hi_lt.le) : ℝ) *
            (firstAltLen (suffixWord y i hi_lt.le) : ℝ) := by
    exact_mod_cast halt_nat
  have hlen : ((n' - i : ℕ) : ℝ) = (n' : ℝ) - (i : ℝ) := Nat.cast_sub hi_lt.le
  rw [hlen]
  linarith

/-- **Lemma 3.1 (unified form)**: for $n \in \mathbb{N}$,
$n' \ge 2$, $0 < i < n'$, and $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$,
$$f_n(\boldsymbol{y}) = f_n(\boldsymbol{y}_{[1, i]}) + f_n(\boldsymbol{y}_{[i+1, n']}) -
  \begin{cases}
    n, & \text{if } y_i = y_{i+1}, \\
    t(\boldsymbol{y}_{[1, i]}) h(\boldsymbol{y}_{[i+1, n']}), & \text{if } y_i \ne y_{i+1}.
  \end{cases}$$ -/
theorem binaryF_partition (n : ℕ) {n' : ℕ} (y : Word 2 n') {i : ℕ}
    (hi_pos : 0 < i) (hi_lt : i < n') :
    binaryF n y =
      binaryF n (prefixWord y i hi_lt.le) + binaryF n (suffixWord y i hi_lt.le) -
        if y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩ then (n : ℝ)
        else (lastAltLen (prefixWord y i hi_lt.le) : ℝ) *
          (firstAltLen (suffixWord y i hi_lt.le) : ℝ) := by
  by_cases heq : y ⟨i - 1, by omega⟩ = y ⟨i, hi_lt⟩
  · simp [heq, binaryF_partition_of_eq n y hi_pos hi_lt heq]
  · simp [heq, binaryF_partition_of_ne n y hi_pos hi_lt heq]

/-- **Corollary 3.2**: for $n \in \mathbb{N}$, $n' \ge 2$, and
any binary word $\boldsymbol{y} \in \mathbb{Z}_2^{n'}$,
$$f_n(\boldsymbol{y}) - f_n(\boldsymbol{y}_{[1, n'-1]}) = \begin{cases}
  -\frac{1}{2}, & \text{if } y_{n'-1} = y_{n'}, \\
  n - \frac{1}{2} - t(\boldsymbol{y}_{[1, n'-1]}), & \text{if } y_{n'-1} \ne y_{n'}.
\end{cases}$$ -/
theorem binaryF_sub_prefixWord_sub_one (n : ℕ) {n' : ℕ} (hn' : 1 < n') (y : Word 2 n') :
    binaryF n y - binaryF n (prefixWord y (n' - 1) (by omega)) =
      if y ⟨n' - 2, by omega⟩ = y ⟨n' - 1, by omega⟩ then -(1 / 2 : ℝ)
      else (n : ℝ) - 1 / 2 - (lastAltLen (prefixWord y (n' - 1) (by omega)) : ℝ) := by
  have hi_pos : 0 < n' - 1 := by omega
  have hi_lt : n' - 1 < n' := by omega
  have hpart := binaryF_partition n y hi_pos hi_lt
  have hsub : n' - (n' - 1) = 1 := by omega
  have hsuf_f : binaryF n (suffixWord y (n' - 1) hi_lt.le) = (n : ℝ) - 1 / 2 :=
    binaryF_of_len_eq_one n hsub (suffixWord y (n' - 1) hi_lt.le)
  have hsuf_h : firstAltLen (suffixWord y (n' - 1) hi_lt.le) = 1 :=
    firstAltLen_of_len_eq_one hsub (suffixWord y (n' - 1) hi_lt.le)
  have hidx : (⟨n' - 1 - 1, by omega⟩ : Fin n') = ⟨n' - 2, by omega⟩ := by
    ext; dsimp; omega
  rw [hsuf_f, hsuf_h, hidx, Nat.cast_one, mul_one] at hpart
  by_cases heq : y ⟨n' - 2, by omega⟩ = y ⟨n' - 1, by omega⟩
  · simp only [heq, ↓reduceIte] at hpart ⊢
    linarith
  · simp only [heq, ↓reduceIte] at hpart ⊢
    linarith

/-! ### 3. Closed-Form Doob Martingale (Eq. (9)), Step Bounds, and Theorem 3.3 -/

/-- Closed-form uniform expectation of $f_n(\boldsymbol{y})$ over
$\boldsymbol{y} \in \mathbb{Z}_2^{n'}$ for any $n' > 0$:
$$\underset{\boldsymbol{y} \in \mathbb{Z}_2^{n'}}{\mathbb{E}}[f_n(\boldsymbol{y})]
  = \frac{n(n' + 1)}{2} - \frac{3 n'}{2} + 2 - \frac{1}{2^{n'-1}}.$$ -/
theorem expect_binaryF (n : ℕ) {n' : ℕ} (hn' : 0 < n') :
    uniformExpect (fun y : Word 2 n' ↦ binaryF n y) =
      (n : ℝ) * ((n' : ℝ) + 1) / 2 - 3 * (n' : ℝ) / 2 + 2 - 1 / ((2 : ℝ) ^ (n' - 1)) := by
  have hpoint :
      (fun y : Word 2 n' ↦ binaryF n y) =
        fun y : Word 2 n' ↦
          (((n : ℝ) - 1) * (numRuns y : ℝ) - ((altSubsegments3 y).card : ℝ)) +
            (1 - (n' : ℝ) / 2) := by
    funext y
    have h := binaryF_eq_sub_card_altSubsegments3 n hn' y
    linarith
  have hruns :
      uniformExpect (fun y : Word 2 n' ↦ (numRuns y : ℝ)) = ((n' : ℝ) + 1) / 2 := by
    rw [uniformExpect_def, Nat.cast_ofNat]
    have hsum :
        (∑ y : Word 2 n', (numRuns y : ℝ)) =
          ((2 : ℝ) ^ n') + ((n' - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n' - 1)) := by
      have hnat := sum_numRuns_eq (m := 2) (n := n') hn'
      have hsub : 2 - 1 = 1 := rfl
      rw [hsub, mul_one] at hnat
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ n' = 2 * ((2 : ℝ) ^ (n' - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hn']
    rw [hsum, Nat.cast_sub hn', hpow]
    push_cast
    field_simp
    ring
  rw [hpoint, uniformExpect_add, uniformExpect_sub, uniformExpect_const_mul,
    uniformExpect_const (by decide), hruns,
    expect_card_altSubsegments3 (by decide : 1 < 2) hn']
  push_cast
  field_simp
  ring

/-- For $n > 1$, the expected size of the binary radius-$1$ FLL ball is
$$\underset{\boldsymbol{x} \in \mathbb{Z}_2^n}{\mathbb{E}}[|L_1(\boldsymbol{x})|]
  = \frac{n^2}{2} - \frac{n}{2} - \frac{1}{2^{n-1}} + 3.$$ -/
theorem expect_card_fllBall_one_binary {n : ℕ} (hn : 1 < n) :
    uniformExpect (fun x : Word 2 n ↦ ((fllBall 1 x).card : ℝ)) =
      (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 - 1 / ((2 : ℝ) ^ (n - 1)) + 3 := by
  rw [expect_card_fllBall_one (by decide : 1 < 2) hn]
  push_cast
  field_simp
  ring

/-- **Equation (9)**: for integers $n > 0$ and $1 \le i \le n$, and any
$\boldsymbol{x} \in \mathbb{Z}_2^n$, the Doob martingale
$Z_i(\boldsymbol{x}) = \mathbb{E}_{\boldsymbol{y} \in \mathbb{Z}_2^n}[f_n(\boldsymbol{y}) \mid
  \boldsymbol{y}_{[1, i]} = \boldsymbol{x}_{[1, i]}]$ satisfies
$$Z_i(\boldsymbol{x}) = f_n(\boldsymbol{x}_{[1, i]}) + \frac{n^2}{2} - \frac{i n}{2} + 2
  - \frac{3}{2}(n - i) - 2^{1 - (n - i)} -
  t(\boldsymbol{x}_{[1, i]})\left(1 - 2^{-(n - i)}\right).$$ -/
theorem wordDoobMartingale_binaryF_eq {n i : ℕ} (hi_pos : 0 < i) (hi_le : i ≤ n)
    (x : Word 2 n) :
    wordDoobMartingale (binaryF n) i x =
      binaryF n (prefixWord x i hi_le) + (n : ℝ) ^ 2 / 2 - (i : ℝ) * (n : ℝ) / 2 + 2 -
        3 * ((n : ℝ) - (i : ℝ)) / 2 - 2 / ((2 : ℝ) ^ (n - i)) -
        (lastAltLen (prefixWord x i hi_le) : ℝ) * (1 - 1 / ((2 : ℝ) ^ (n - i))) := by
  rcases eq_or_lt_of_le hi_le with rfl | hi_lt
  · rw [wordDoobMartingale_self, prefixWord_self, Nat.sub_self, pow_zero]
    ring
  · have hni : 0 < n - i := Nat.sub_pos_of_lt hi_lt
    rw [wordDoobMartingale_eq_uniformExpect_suffix (binaryF n) hi_le x]
    set u := prefixWord x i hi_le
    set a := u ⟨i - 1, by omega⟩
    have hpart_v :
        (fun v : Word 2 (n - i) ↦ binaryF n (joinPrefixSuffix hi_le u v)) =
          fun v : Word 2 (n - i) ↦
            (binaryF n u + binaryF n v) -
              if v ⟨0, hni⟩ = a then (n : ℝ)
              else (lastAltLen u : ℝ) * (firstAltLen v : ℝ) := by
      funext v
      have hp := binaryF_partition n (joinPrefixSuffix hi_le u v) hi_pos hi_lt
      rw [prefixWord_joinPrefixSuffix, suffixWord_joinPrefixSuffix] at hp
      have hleft : (joinPrefixSuffix hi_le u v) ⟨i - 1, by omega⟩ = a := by
        have hlt : i - 1 < i := by omega
        simp [joinPrefixSuffix_def, hlt, a]
      have hright : (joinPrefixSuffix hi_le u v) ⟨i, hi_lt⟩ = v ⟨0, hni⟩ := by
        simp [joinPrefixSuffix_def]
      rw [hleft, hright] at hp
      have hcomm : (a = v ⟨0, hni⟩) ↔ (v ⟨0, hni⟩ = a) := eq_comm
      simp only [hcomm] at hp
      linarith
    rw [hpart_v, uniformExpect_sub, uniformExpect_add, uniformExpect_const (by decide),
      expect_binaryF n hni]
    have hcond :
        uniformExpect (fun v : Word 2 (n - i) ↦
          if v ⟨0, hni⟩ = a then (n : ℝ)
          else (lastAltLen u : ℝ) * (firstAltLen v : ℝ)) =
        (n : ℝ) / 2 + (lastAltLen u : ℝ) * (1 - 1 / ((2 : ℝ) ^ (n - i))) := by
      rw [uniformExpect_def]
      have hsplit :
          (∑ v : Word 2 (n - i),
            if v ⟨0, hni⟩ = a then (n : ℝ)
            else (lastAltLen u : ℝ) * (firstAltLen v : ℝ)) =
          (∑ v ∈ (Finset.univ : Finset (Word 2 (n - i))).filter (fun v ↦ v ⟨0, hni⟩ = a),
            (n : ℝ)) +
          (∑ v ∈ (Finset.univ : Finset (Word 2 (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a),
            (lastAltLen u : ℝ) * (firstAltLen v : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Word 2 (n - i))) (fun v ↦ v ⟨0, hni⟩ = a)]
        congr 1
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          simp [(Finset.mem_filter.mp hv).2]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          simp [(Finset.mem_filter.mp hv).2]
      have hcard_eq :
          ((Finset.univ : Finset (Word 2 (n - i))).filter (fun v ↦ v ⟨0, hni⟩ = a)).card =
            2 ^ (n - i - 1) := by
        have h1 := sum_filter_coord_eq_of_perm_invariant (m := 2) (n := n - i)
          (g := fun _ ↦ 1) (fun _ _ ↦ rfl) ⟨0, hni⟩ a
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
          Finset.prod_const, Fintype.card_fin] at h1
        have hpow2 : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hni]
        omega
      have hsum_ne :
          2 * (∑ v ∈ (Finset.univ : Finset (Word 2 (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a),
            (firstAltLen v : ℝ)) =
          ∑ v : Word 2 (n - i), (firstAltLen v : ℝ) := by
        have htotal :=
           Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Word 2 (n - i))) (fun v ↦ v ⟨0, hni⟩ = a)
            (fun v ↦ (firstAltLen v : ℝ))
        have heq_half :
            (2 : ℝ) * (∑ v ∈ (Finset.univ : Finset (Word 2 (n - i))).filter
              (fun v ↦ v ⟨0, hni⟩ = a), (firstAltLen v : ℝ)) =
            ∑ v : Word 2 (n - i), (firstAltLen v : ℝ) := by
          exact_mod_cast sum_filter_coord_eq_of_perm_invariant firstAltLen_comp_equiv ⟨0, hni⟩ a
        linarith
      have hsum_h :
          (∑ v : Word 2 (n - i), (firstAltLen v : ℝ)) = 2 * ((2 : ℝ) ^ (n - i)) - 2 := by
        have hnat := sum_firstAltLen_add_eq (m := 2) hni
        have hr : (∑ v : Word 2 (n - i), (firstAltLen v : ℝ)) + 2 = 2 * ((2 : ℝ) ^ (n - i)) := by
          exact_mod_cast hnat
        linarith
      rw [hsplit, Finset.sum_const, hcard_eq, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum]
      have hne_val :
          (∑ v ∈ (Finset.univ : Finset (Word 2 (n - i))).filter (fun v ↦ v ⟨0, hni⟩ ≠ a),
            (firstAltLen v : ℝ)) = ((2 : ℝ) ^ (n - i)) - 1 := by
        linarith
      have hpow2 : (2 : ℝ) ^ (n - i) = 2 * ((2 : ℝ) ^ (n - i - 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel hni]
      rw [hne_val, hpow2]
      field_simp
    rw [hcond]
    have hlen : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
    have hpow2 : (2 : ℝ) ^ (n - i) = 2 * ((2 : ℝ) ^ (n - i - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hni]
    rw [hlen, hpow2]
    field_simp
    ring

/-- **First Doob martingale difference (`Z_1 - Z_0 = 0`, line 388)**: for any $n > 0$ and
$\boldsymbol{x} \in \mathbb{Z}_2^n$,
$$Z_1(\boldsymbol{x}) = Z_0(\boldsymbol{x}) \quad\text{and}\quad
  Z_1(\boldsymbol{x}) - Z_0(\boldsymbol{x}) = 0.$$ -/
theorem wordDoobMartingale_binaryF_one_sub_zero {n : ℕ} (hn : 0 < n) (x : Word 2 n) :
    wordDoobMartingale (binaryF n) 1 x - wordDoobMartingale (binaryF n) 0 x = 0 := by
  rw [wordDoobMartingale_binaryF_eq Nat.one_pos hn x, wordDoobMartingale_zero,
    expect_binaryF n hn, binaryF_len_one, lastAltLen_one]
  have hpow : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n / 2 := by
    have h : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    linarith
  rw [hpow]
  push_cast
  field_simp
  ring

/-- **Doob martingale increment formula (lines 381–385)**: for $1 \le k < n$
and $\boldsymbol{x} \in \mathbb{Z}_2^n$,
$$Z_{k+1}(\boldsymbol{x}) - Z_k(\boldsymbol{x}) = \begin{cases}
  -\frac{n}{2} + t(\boldsymbol{x}_{[1, k]})\left(1 - \frac{1}{2^{n-k}}\right), &
    \text{if } x_k = x_{k+1}, \\
  \frac{n}{2} - t(\boldsymbol{x}_{[1, k]})\left(1 - \frac{1}{2^{n-k}}\right), &
    \text{if } x_k \ne x_{k+1}.
\end{cases}$$ -/
theorem wordDoobMartingale_binaryF_sub_prev {n k : ℕ} (hk_pos : 0 < k) (hk_lt : k < n)
    (x : Word 2 n) :
    wordDoobMartingale (binaryF n) (k + 1) x - wordDoobMartingale (binaryF n) k x =
      if x ⟨k - 1, by omega⟩ = x ⟨k, hk_lt⟩ then
        -(n : ℝ) / 2 +
          (lastAltLen (prefixWord x k hk_lt.le) : ℝ) * (1 - 1 / ((2 : ℝ) ^ (n - k)))
      else
        (n : ℝ) / 2 -
          (lastAltLen (prefixWord x k hk_lt.le) : ℝ) * (1 - 1 / ((2 : ℝ) ^ (n - k))) := by
  have hk1_pos : 0 < k + 1 := Nat.succ_pos k
  have hk1_le : k + 1 ≤ n := hk_lt
  rw [wordDoobMartingale_binaryF_eq hk1_pos hk1_le x,
    wordDoobMartingale_binaryF_eq hk_pos hk_lt.le x]
  set u₁ := prefixWord x (k + 1) hk1_le
  set u₀ := prefixWord x k hk_lt.le
  have hu₀_eq : prefixWord u₁ k (Nat.le_succ k) = u₀ := by
    funext j
    rfl
  have hf_diff :
      binaryF n u₁ - binaryF n u₀ =
        if x ⟨k - 1, by omega⟩ = x ⟨k, hk_lt⟩ then -(1 / 2 : ℝ)
        else (n : ℝ) - 1 / 2 - (lastAltLen u₀ : ℝ) := by
    have hcor := binaryF_sub_prefixWord_sub_one n (by omega : 1 < k + 1) u₁
    have hpre : prefixWord u₁ (k + 1 - 1) (by omega) = u₀ := hu₀_eq
    have h1 : u₁ ⟨k + 1 - 2, by omega⟩ = x ⟨k - 1, by omega⟩ := by
      simp [u₁, show k + 1 - 2 = k - 1 by omega]
    have h2 : u₁ ⟨k + 1 - 1, by omega⟩ = x ⟨k, hk_lt⟩ := by
      simp [u₁]
    rw [hpre, h1, h2] at hcor
    exact hcor
  have hu₁_snoc : u₁ = snocWord u₀ (x ⟨k, hk_lt⟩) :=
    prefixWord_succ_eq_snocWord hk_lt x
  have ht_u₁ :
      (lastAltLen u₁ : ℝ) =
        if x ⟨k - 1, by omega⟩ = x ⟨k, hk_lt⟩ then 1 else (lastAltLen u₀ : ℝ) + 1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hbin := lastAltLen_snocWord_binary u₀ (x ⟨k' + 1, hk_lt⟩)
    rw [← hu₁_snoc] at hbin
    have hlast : u₀ (Fin.last k') = x ⟨k' + 1 - 1, by omega⟩ := rfl
    rw [hlast] at hbin
    by_cases heq : x ⟨k' + 1 - 1, by omega⟩ = x ⟨k' + 1, hk_lt⟩
    · simp only [heq, ↓reduceIte] at hbin ⊢
      exact_mod_cast hbin
    · simp only [heq, ↓reduceIte] at hbin ⊢
      exact_mod_cast hbin
  have hpow : (2 : ℝ) ^ (n - k) = 2 * ((2 : ℝ) ^ (n - (k + 1))) := by
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  push_cast
  by_cases heq : x ⟨k - 1, by omega⟩ = x ⟨k, hk_lt⟩
  · simp only [heq, ↓reduceIte] at hf_diff ht_u₁ ⊢
    have hf_u₁ : binaryF n u₁ = binaryF n u₀ - 1 / 2 := by linarith
    rw [hf_u₁, ht_u₁, hpow]
    field_simp
    ring
  · simp only [heq, ↓reduceIte] at hf_diff ht_u₁ ⊢
    have hf_u₁ : binaryF n u₁ = binaryF n u₀ + (n : ℝ) - 1 / 2 - (lastAltLen u₀ : ℝ) := by
      linarith
    rw [hf_u₁, ht_u₁, hpow]
    field_simp
    ring

/-- **Doob martingale bounded-difference inequality (`|Z_{k+1} - Z_k| \le n / 2`, line 388)**:
for all $1 \le k < n$ and $\boldsymbol{x} \in \mathbb{Z}_2^n$,
$$|Z_{k+1}(\boldsymbol{x}) - Z_k(\boldsymbol{x})| \le \frac{n}{2}.$$ -/
theorem abs_wordDoobMartingale_binaryF_sub_le {n k : ℕ} (hk_pos : 0 < k) (hk_lt : k < n)
    (x : Word 2 n) :
    |wordDoobMartingale (binaryF n) (k + 1) x - wordDoobMartingale (binaryF n) k x| ≤
      (n : ℝ) / 2 := by
  rw [wordDoobMartingale_binaryF_sub_prev hk_pos hk_lt x]
  have ht_ge : (1 : ℝ) ≤ (lastAltLen (prefixWord x k hk_lt.le) : ℝ) := by
    exact_mod_cast (lastAltLen_spec hk_pos (prefixWord x k hk_lt.le)).1
  have ht_le : (lastAltLen (prefixWord x k hk_lt.le) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (lastAltLen_spec hk_pos (prefixWord x k hk_lt.le)).2.1
  set t := (lastAltLen (prefixWord x k hk_lt.le) : ℝ)
  set p := 1 - 1 / ((2 : ℝ) ^ (n - k))
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt.le
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - k) := by
    have h1 : 1 ≤ n - k := by omega
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (n - k) := pow_le_pow_right₀ (by norm_num) h1
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hp_le_one : p ≤ 1 := by
    dsimp [p]
    have : 0 ≤ 1 / ((2 : ℝ) ^ (n - k)) := by positivity
    linarith
  have htp_nonneg : 0 ≤ t * p := mul_nonneg (by linarith) hp_nonneg
  have htp_le_n : t * p ≤ (n : ℝ) := by
    calc
      t * p ≤ t * 1 := mul_le_mul_of_nonneg_left hp_le_one (by linarith)
      _ = t := mul_one t
      _ ≤ (k : ℝ) := ht_le
      _ ≤ (n : ℝ) := hk_le_n
  by_cases heq : x ⟨k - 1, by omega⟩ = x ⟨k, hk_lt⟩
  · simp only [heq, ↓reduceIte, abs_le]
    constructor <;> linarith
  · simp only [heq, ↓reduceIte, abs_le]
    constructor <;> linarith

/-- **Binary FLL ball Azuma upper-tail bound in $\lambda$-form (line 391)**: for every integer
$n > 1$ and $\lambda > 0$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_2^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \ge \lambda\right)
  \le \exp\!\left(\frac{-2\lambda^2}{n^2 (n - 1)}\right).$$ -/
theorem binary_fllBall_one_tail_ge_lambda {n : ℕ} (hn : 1 < n) {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.univ : Finset (Word 2 n)).filter
      (fun x ↦ lam ≤ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)))).card : ℝ) /
      ((2 : ℝ) ^ n) ≤
    Real.exp (-2 * lam ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
  have hn_pos : 0 < n := by omega
  let c : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 0 else (n : ℝ≥0) / 2
  have hbound : ∀ k < n, ∀ x : Word 2 n,
      |wordDoobMartingale (binaryF n) (k + 1) x - wordDoobMartingale (binaryF n) k x| ≤
        (c k : ℝ) := by
    intro k hk x
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [wordDoobMartingale_binaryF_one_sub_zero hn_pos x, abs_zero]
      simp [c]
    · simp only [c, hk_pos.ne', ↓reduceIte]
      push_cast
      exact abs_wordDoobMartingale_binaryF_sub_le hk_pos hk x
  have htail := wordDoobMartingale_tail_ge (m := 2) (n := n) (binaryF n) hbound hlam
  rw [Nat.cast_ofNat] at htail
  have hpoint :
      (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) =
        fun y : Word 2 n ↦ binaryF n y + ((n : ℝ) / 2 + 1) := by
    funext y
    have h := card_fllBall_one_binary_eq hn_pos y
    linarith
  have hexp_shift :
      uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) =
        uniformExpect (n := n) (binaryF n) + ((n : ℝ) / 2 + 1) := by
    rw [hpoint, uniformExpect_add, uniformExpect_const (by decide)]
  have hfilter :
      (Finset.univ : Finset (Word 2 n)).filter
        (fun x ↦ lam ≤ ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ))) =
      (Finset.univ : Finset (Word 2 n)).filter
        (fun x ↦ lam ≤ binaryF n x - uniformExpect (n := n) (binaryF n)) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [card_fllBall_one_binary_eq hn_pos x, hexp_shift]
    constructor <;> intro h <;> linarith
  have hsum_c :
      2 * (∑ k ∈ Finset.range n, (c k : ℝ) ^ 2) = (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [c, ↓reduceIte, NNReal.coe_zero, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hfilter]
  refine htail.trans_eq ?_
  rw [hsum_c]
  congr 1
  field_simp

/-- **Binary FLL ball Azuma lower-tail bound in $\lambda$-form (line 391)**: for every integer
$n > 1$ and $\lambda > 0$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_2^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \le -\lambda\right)
  \le \exp\!\left(\frac{-2\lambda^2}{n^2 (n - 1)}\right).$$ -/
theorem binary_fllBall_one_tail_le_lambda {n : ℕ} (hn : 1 < n) {lam : ℝ} (hlam : 0 < lam) :
    (((Finset.univ : Finset (Word 2 n)).filter
      (fun x ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) ≤ -lam)).card : ℝ) /
      ((2 : ℝ) ^ n) ≤
    Real.exp (-2 * lam ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
  have hn_pos : 0 < n := by omega
  let c : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 0 else (n : ℝ≥0) / 2
  have hbound : ∀ k < n, ∀ x : Word 2 n,
      |wordDoobMartingale (binaryF n) (k + 1) x - wordDoobMartingale (binaryF n) k x| ≤
        (c k : ℝ) := by
    intro k hk x
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [wordDoobMartingale_binaryF_one_sub_zero hn_pos x, abs_zero]
      simp [c]
    · simp only [c, hk_pos.ne', ↓reduceIte]
      push_cast
      exact abs_wordDoobMartingale_binaryF_sub_le hk_pos hk x
  have htail := wordDoobMartingale_tail_le (m := 2) (n := n) (binaryF n) hbound hlam
  rw [Nat.cast_ofNat] at htail
  have hpoint :
      (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) =
        fun y : Word 2 n ↦ binaryF n y + ((n : ℝ) / 2 + 1) := by
    funext y
    have h := card_fllBall_one_binary_eq hn_pos y
    linarith
  have hexp_shift :
      uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) =
        uniformExpect (n := n) (binaryF n) + ((n : ℝ) / 2 + 1) := by
    rw [hpoint, uniformExpect_add, uniformExpect_const (by decide)]
  have hfilter :
      (Finset.univ : Finset (Word 2 n)).filter
        (fun x ↦ ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) ≤ -lam) =
      (Finset.univ : Finset (Word 2 n)).filter
        (fun x ↦ binaryF n x - uniformExpect (n := n) (binaryF n) ≤ -lam) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    rw [card_fllBall_one_binary_eq hn_pos x, hexp_shift]
    constructor <;> intro h <;> linarith
  have hsum_c :
      2 * (∑ k ∈ Finset.range n, (c k : ℝ) ^ 2) = (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [c, ↓reduceIte, NNReal.coe_zero, Nat.succ_ne_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hfilter]
  refine htail.trans_eq ?_
  rw [hsum_c]
  congr 1
  field_simp

/-- **Theorem 3.3 (Eq. (7))**:
for any integer $n > 3$ and real constant $c > 0$, under the uniform distribution on
$\mathbb{Z}_2^n$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_2^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \ge c n \sqrt{n - 1}\right) \le e^{-2 c^2}.$$ -/
theorem binary_fllBall_one_upper_tail {n : ℕ} (hn : 3 < n) {c : ℝ} (hc : 0 < c) :
    (((Finset.univ : Finset (Word 2 n)).filter
      (fun x ↦ c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        ((fllBall 1 x).card : ℝ) -
          uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)))).card : ℝ) /
      ((2 : ℝ) ^ n) ≤
    Real.exp (-2 * c ^ 2) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlam : 0 < c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) := by positivity
  refine (binary_fllBall_one_tail_ge_lambda hn1 hlam).trans_eq ?_
  congr 1
  have hsq : (c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)) ^ 2 =
      c ^ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn1_pos.le]
    ring
  rw [hsq]
  field_simp

/-- **Theorem 3.3 (Eq. (8))**:
for any integer $n > 3$ and real constant $c > 0$, under the uniform distribution on
$\mathbb{Z}_2^n$,
$$\Pr\!\left(|L_1(\boldsymbol{x})| - \underset{\boldsymbol{x} \in \mathbb{Z}_2^n}{\mathbb{E}}
  [|L_1(\boldsymbol{x})|] \le -c n \sqrt{n - 1}\right) \le e^{-2 c^2}.$$ -/
theorem binary_fllBall_one_lower_tail {n : ℕ} (hn : 3 < n) {c : ℝ} (hc : 0 < c) :
    (((Finset.univ : Finset (Word 2 n)).filter
      (fun x ↦ ((fllBall 1 x).card : ℝ) -
        uniformExpect (fun y : Word 2 n ↦ ((fllBall 1 y).card : ℝ)) ≤
          -(c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)))).card : ℝ) /
      ((2 : ℝ) ^ n) ≤
    Real.exp (-2 * c ^ 2) := by
  have hn1 : 1 < n := by omega
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlam : 0 < c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) := by positivity
  refine (binary_fllBall_one_tail_le_lambda hn1 hlam).trans_eq ?_
  congr 1
  have hsq : (c * (n : ℝ) * Real.sqrt ((n : ℝ) - 1)) ^ 2 =
      c ^ 2 * ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn1_pos.le]
    ring
  rw [hsq]
  field_simp

end Papers.arxiv_2204_02201
