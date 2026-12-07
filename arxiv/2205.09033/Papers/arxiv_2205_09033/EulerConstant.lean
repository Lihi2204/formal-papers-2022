module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, "A visual tour via the
   Definite Integration $\int_{a}^{b}\frac{1}{x}dx$", arXiv:2205.09033 (v3),
   https://arxiv.org/abs/2205.09033v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09033.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Order.Interval.Finset.Nat

/-!
# Convergence and Bounds for the Euler–Mascheroni Constant

This module formalizes Section 6 (`Tour-5`) of Bikash Chakraborty, *"A visual tour via the Definite
Integration $\int_{a}^{b}\frac{1}{x}dx$"* (`arXiv:2205.09033v3`). Using the area inequalities for
`∫ x in a..b, 1 / x` established in `Papers.arxiv-2205.09033.Basic`, we prove monotonicity,
positivity, and convergence to `Real.eulerMascheroniConstant` for the harmonic-logarithmic
sequences
- `gammaSeq n = harmonic n - log n` ($\gamma_n$),
- Mathlib's `Real.eulerMascheroniSeq n = harmonic n - log (n + 1)` ($A_n$), and
- `halfShiftSeq n = harmonic n - log (n + 1 / 2)` ($\Gamma_n$),
directly via the paper's monotone-boundedness arguments, with bounds $\gamma \in [0, 1)$,
$\gamma \in [1 / 2, 1)$, and $\gamma \in (1 / 2, 1)$, as well as compiling under standard Lean
axioms
counterexample theorems for the Section 6 typographical and boundary slips.

## Main declarations

- `Papers.arxiv_2205_09033.gammaSeq` and `Papers.arxiv_2205_09033.halfShiftSeq`: the sequences
  $\gamma_n = H_n - \ln n$ and $\Gamma_n = H_n - \ln(n + 1 / 2)$.
- `Papers.arxiv_2205_09033.gammaSeq_eq_eulerMascheroniSeq'` and
  `Papers.arxiv_2205_09033.eulerMascheroniSeq_eq_gammaSeq_sub`: bridges identifying $\gamma_n$
  (for $n \ge 1$) with `Real.eulerMascheroniSeq'` and relating Mathlib's `Real.eulerMascheroniSeq`
  ($A_n$) to $\gamma_n - \ln(n + 1) + \ln n$.
- `Papers.arxiv_2205_09033.one_sub_gammaSeq_eq`,
  `Papers.arxiv_2205_09033.strictMonoOn_one_sub_gammaSeq`, and
  `Papers.arxiv_2205_09033.strictAntiOn_gammaSeq`: area identity for $1 - \gamma_n$, strict
  monotonicity of $1 - \gamma_n$, and strict antitonicity of $\gamma_n$ on $[1, \infty)$.
- `Papers.arxiv_2205_09033.gammaSeq_le_one` and `Papers.arxiv_2205_09033.gammaSeq_lt_one`:
  $\gamma_n \le 1$ for $n \ge 1$ and $\gamma_n < 1$ for $n \ge 2$.
- `Papers.arxiv_2205_09033.one_sub_gammaSeq_one_eq_zero` and
  `Papers.arxiv_2205_09033.not_forall_one_le_zero_lt_one_sub_gammaSeq`: counterexamples at
  $n = 1$ to the source claim $1 - \gamma_n > 0$ for all $n \ge 1$.
- `Papers.arxiv_2205_09033.strictMonoOn_eulerMascheroniSeq_Ici` and
  `Papers.arxiv_2205_09033.eulerMascheroniSeq_pos`: strict monotonicity and positivity of
  `Real.eulerMascheroniSeq` ($A_n$) on $[1, \infty)$, proved via `log_sub_log_lt_div`.
- `Papers.arxiv_2205_09033.log_succ_sub_log_lt_gammaSeq` and
  `Papers.arxiv_2205_09033.one_div_succ_lt_gammaSeq`: lower bounds
  $1 / (n + 1) < \ln(n + 1) - \ln n < \gamma_n$ for $n \ge 1$.
- `Papers.arxiv_2205_09033.log_succ_sub_log_lt_one_div`,
  `Papers.arxiv_2205_09033.not_one_div_lt_log_succ_sub_log`, and
  `Papers.arxiv_2205_09033.not_one_div_lt_gammaSeq_one`: counterexamples to the source claim
  $\gamma_n > \ln(n + 1) - \ln n > 1 / n$.
- `Papers.arxiv_2205_09033.exists_tendsto_gammaSeq_mem_Ico` and
  `Papers.arxiv_2205_09033.tendsto_gammaSeq_mem_Ico_zero_one`: monotone-boundedness convergence
  of $\gamma_n$ to $\gamma \in [0, 1)$, identified with `Real.eulerMascheroniConstant`.
- `Papers.arxiv_2205_09033.strictAntiOn_halfShiftSeq`: strict antitonicity of $\Gamma_n$ on
  $[1, \infty)$ via `midpoint_lt_log_sub_log`.
- `Papers.arxiv_2205_09033.halfShiftSeq_step_gt_upper_rect_diff` and
  `Papers.arxiv_2205_09033.not_halfShiftSeq_step_lt_upper_rect_diff`: counterexamples to the
  source inequality $\Gamma_{n + 1} - \Gamma_n < 1 / (n + 1) - 1 / (n + 1 / 2)$.
- `Papers.arxiv_2205_09033.integral_one_to_nat_lt_trapezoid_sum`,
  `Papers.arxiv_2205_09033.trapezoid_sum_eq`, and
  `Papers.arxiv_2205_09033.one_half_lt_halfShiftSeq`: trapezoidal bound on $\int_1^n \frac{dx}{x}$
  and strict lower bound $1 / 2 < \Gamma_n$ for $n \ge 1$.
- `Papers.arxiv_2205_09033.gammaSeq_sub_halfShiftSeq_bounds`,
  `Papers.arxiv_2205_09033.exists_tendsto_halfShiftSeq_mem_Ico`,
  `Papers.arxiv_2205_09033.tendsto_gammaSeq_and_halfShiftSeq_mem_Ico`, and
  `Papers.arxiv_2205_09033.eulerMascheroniConstant_mem_Ioo`: two-sided bound on
  $\gamma_n - \Gamma_n$, monotone convergence of $\Gamma_n$ in $[1 / 2, 1)$, identification of the
  common limit `Real.eulerMascheroniConstant`, and open enclosure $\gamma \in (1 / 2, 1)$.

## Source correspondence

- `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`, lines 163–172): definition of
  $\gamma_n$, identity for $1 - \gamma_n$, strict monotonicity of $1 - \gamma_n$, strict
  antitonicity of $\gamma_n$, and upper bound by $1$.
- `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`, lines 174–189): definition of $A_n$
  (`Real.eulerMascheroniSeq`), strict monotonicity and positivity of $A_n$, lower bound on
  $\gamma_n$, monotone convergence $\gamma_n \to \gamma$, and $\gamma \in [0, 1)$.
- `Visual_tour_via_integration.tex`, Section 6 (`Tour-5`, lines 191–218): definition and strict
  antitonicity of $\Gamma_n$, trapezoidal bound on $\int_1^n \frac{dx}{x}$, strict bound
  $\Gamma_n > 1 / 2$, monotone convergence of $\Gamma_n$ in $[1 / 2, 1)$, sandwich inequality
  $1 / (2n + 1) < \gamma_n - \Gamma_n < 1 / (2n)$, and common limit $\gamma \in [1 / 2, 1)$
  (plus $\gamma \in (1 / 2, 1)$ matching line 165).

## Formalization Notes

1. In `Visual_tour_via_integration.tex`, line 172 (`Tour-5`), the text states `$1 - \gamma_n > 0$`.
   At $n = 1$, $\gamma_1 = 1$ so $1 - \gamma_1 = 0$ (`one_sub_gammaSeq_one_eq_zero`,
   `not_forall_one_le_zero_lt_one_sub_gammaSeq`); strict positivity $1 - \gamma_n > 0$ (i.e.,
   $\gamma_n < 1$) holds for all $n \ge 2$, while $\gamma_n \le 1$ holds for all $n \ge 1$.
2. In `Visual_tour_via_integration.tex`, line 187 (`Tour-5`), when applying
   $\ln b - \ln a > (b - a) / b$ with $a = n$ and $b = n + 1$, the source writes
   $\gamma_n > \ln(n + 1) - \ln n > \frac{1}{n} > 0$, a typographical error for
   $\frac{1}{n + 1} > 0$: in fact $\ln(n + 1) - \ln n < \frac{1}{n}$ for all $n \ge 1$
   (`log_succ_sub_log_lt_one_div`, `not_one_div_lt_log_succ_sub_log`), and at $n = 1$ we have
   $\gamma_1 = 1$ (`not_one_div_lt_gammaSeq_one`).
3. In `Visual_tour_via_integration.tex`, line 198 (`Tour-5`), the source applies the upper rectangle
   bound $\ln(n + 3 / 2) - \ln(n + 1 / 2) < 1 / (n + 1 / 2)$ in the wrong direction when
   bounding $\Gamma_{n + 1} - \Gamma_n = 1 / (n + 1) - (\ln(n + 3 / 2) - \ln(n + 1 / 2))$, claiming
   $\Gamma_{n + 1} - \Gamma_n < 1 / (n + 1) - 1 / (n + 1 / 2) < 0$. In fact,
   $1 / (n + 1) - 1 / (n + 1 / 2) < \Gamma_{n + 1} - \Gamma_n$ for all $n \ge 1$
   (`halfShiftSeq_step_gt_upper_rect_diff`, `not_halfShiftSeq_step_lt_upper_rect_diff`); using the
   midpoint tangent lower bound `midpoint_lt_log_sub_log` on $[n + 1 / 2, n + 3 / 2]$ yields
   $1 / (n + 1) < \ln(n + 3 / 2) - \ln(n + 1 / 2)$ and hence $\Gamma_{n + 1} - \Gamma_n < 0$.
4. In `Visual_tour_via_integration.tex`, lines 189, 215, and 218 (`Tour-5`), the source deduces
   $\gamma \in [0, 1)$ and $\gamma \in [1 / 2, 1)$ directly from strict inequalities $\gamma_n > 0$
   and $\Gamma_n > 1 / 2$ (contrast line 165, which states $\gamma \in (1 / 2, 1)$); passing to
   the limit directly from $\Gamma_n > 1 / 2$ and $\gamma_n < 1$ ($n \ge 2$) yields
   $\gamma \in [1 / 2, 1)$ (`Set.Ico (1 / 2) 1`), while combining
   `Real.one_half_lt_eulerMascheroniConstant` with $\gamma < 1$ yields the open-interval enclosure
   `eulerMascheroniConstant_mem_Ioo` ($\gamma \in (1 / 2, 1)$).
-/

public section

namespace Papers.arxiv_2205_09033

open Filter MeasureTheory Set
open scoped Topology

/-- The `n`-th Euler–Mascheroni approximant `γ_n = harmonic n - Real.log n`. -/
noncomputable def gammaSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n

/-- Unapplied definitional equality for `gammaSeq`. -/
theorem gammaSeq_def : gammaSeq = fun n ↦ (harmonic n : ℝ) - Real.log n := by
  rfl

/-- Evaluation of `gammaSeq` at `n`. -/
@[simp]
theorem gammaSeq_apply (n : ℕ) : gammaSeq n = (harmonic n : ℝ) - Real.log n := by
  rfl

/-- The midpoint-shifted sequence `Γ_n = harmonic n - Real.log (n + 1 / 2)`. -/
noncomputable def halfShiftSeq (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

/-- Unapplied definitional equality for `halfShiftSeq`. -/
theorem halfShiftSeq_def :
    halfShiftSeq = fun n ↦ (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := by
  rfl

/-- Evaluation of `halfShiftSeq` at `n`. -/
@[simp]
theorem halfShiftSeq_apply (n : ℕ) :
    halfShiftSeq n = (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := by
  rfl

/-- At `n = 1`, `gammaSeq 1 = 1`. -/
theorem gammaSeq_one : gammaSeq 1 = 1 := by
  simp [gammaSeq_apply]

/-- For `1 ≤ n`, `gammaSeq n` agrees with Mathlib's `Real.eulerMascheroniSeq' n`. -/
theorem gammaSeq_eq_eulerMascheroniSeq' {n : ℕ} (hn : 1 ≤ n) :
    gammaSeq n = Real.eulerMascheroniSeq' n := by
  rw [gammaSeq_apply, Real.eulerMascheroniSeq']
  split_ifs with h
  · omega
  · rfl

/-- Mathlib's `Real.eulerMascheroniSeq n` equals `gammaSeq n - Real.log (n + 1) + Real.log n`. -/
theorem eulerMascheroniSeq_eq_gammaSeq_sub (n : ℕ) :
    Real.eulerMascheroniSeq n = gammaSeq n - Real.log ((n : ℝ) + 1) + Real.log n := by
  rw [Real.eulerMascheroniSeq, gammaSeq_apply]
  ring

/-- Helper criterion: a sequence `f : ℕ → ℝ` satisfying `f n < f (n + 1)` for all `n ≥ 1` is
strictly increasing on `[1, ∞)`. -/
private lemma strictMonoOn_Ici_one_of_lt_succ {f : ℕ → ℝ} (hstep : ∀ n ≥ 1, f n < f (n + 1)) :
    StrictMonoOn f (Ici 1) := by
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    simpa using hstep a ha
  | succ k ih =>
    have h1 : a < a + k + 1 := by omega
    have h2 : a + k + 1 ∈ Ici 1 := by
      simp only [mem_Ici] at ha ⊢
      omega
    exact (ih h2 h1).trans (hstep (a + k + 1) h2)

/-- Helper criterion: a sequence `f : ℕ → ℝ` satisfying `f (n + 1) < f n` for all `n ≥ 1` is
strictly decreasing on `[1, ∞)`. -/
private lemma strictAntiOn_Ici_one_of_succ_lt {f : ℕ → ℝ} (hstep : ∀ n ≥ 1, f (n + 1) < f n) :
    StrictAntiOn f (Ici 1) := by
  have hmono : StrictMonoOn (fun n ↦ -f n) (Ici 1) :=
    strictMonoOn_Ici_one_of_lt_succ (fun n hn ↦ neg_lt_neg (hstep n hn))
  intro a ha b hb hab
  exact neg_lt_neg_iff.mp (hmono ha hb hab)

/-- Helper criterion: shifting a strictly decreasing sequence on `[1, ∞)` by `1` yields an
antitone sequence on `ℕ`. -/
private lemma antitone_shift_of_strictAntiOn_Ici_one {f : ℕ → ℝ} (hf : StrictAntiOn f (Ici 1)) :
    Antitone (fun k : ℕ ↦ f (k + 1)) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hf (mem_Ici.mpr (Nat.succ_pos a)) (mem_Ici.mpr (Nat.succ_pos b))
      (Nat.add_lt_add_right hlt 1))

/-- For `1 ≤ n`, `(harmonic n : ℝ) = 1 + ∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ))`. -/
private lemma harmonic_cast_eq_one_add_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) = 1 + ∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by
      simp
    rw [harmonic_succ, Rat.cast_add, ih, hIcc, Finset.sum_insert hnotmem]
    push_cast
    ring

/-- For `1 ≤ n`, `1 - gammaSeq n = Real.log n - ∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ))`. -/
theorem one_sub_gammaSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    1 - gammaSeq n = Real.log n - ∑ k ∈ Finset.Icc 2 n, (1 / (k : ℝ)) := by
  rw [gammaSeq_apply, harmonic_cast_eq_one_add_sum_Icc hn]
  ring

/-- The sequence `n ↦ 1 - gammaSeq n` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_one_sub_gammaSeq :
    StrictMonoOn (fun n ↦ 1 - gammaSeq n) (Ici 1) := by
  refine strictMonoOn_Ici_one_of_lt_succ (fun n hn ↦ ?_)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  have hrect := div_lt_log_sub_log hnpos hlt
  have hstep :
      (1 - gammaSeq (n + 1)) - (1 - gammaSeq n) =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) -
          (((n : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) + 1) := by
    simp only [gammaSeq_apply, harmonic_succ]
    push_cast
    field_simp [ne_of_gt (add_pos hnpos zero_lt_one)]
    ring
  linarith

/-- The sequence `gammaSeq` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_gammaSeq : StrictAntiOn gammaSeq (Ici 1) := by
  intro a ha b hb hab
  have h := strictMonoOn_one_sub_gammaSeq ha hb hab
  dsimp only at h
  linarith

/-- For all `n ≥ 1`, `gammaSeq n ≤ 1`. -/
theorem gammaSeq_le_one {n : ℕ} (hn : 1 ≤ n) : gammaSeq n ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact le_of_eq gammaSeq_one
  · have h := strictAntiOn_gammaSeq (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn) hgt
    rw [gammaSeq_one] at h
    exact le_of_lt h

/-- For all `n ≥ 2`, `gammaSeq n < 1` (equivalently, `0 < 1 - gammaSeq n`). -/
theorem gammaSeq_lt_one {n : ℕ} (hn : 2 ≤ n) : gammaSeq n < 1 := by
  have h := strictAntiOn_gammaSeq (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega : 1 < n)
  rwa [gammaSeq_one] at h

/-- At `n = 1`, `1 - gammaSeq 1 = 0`. -/
theorem one_sub_gammaSeq_one_eq_zero : 1 - gammaSeq 1 = 0 := by
  rw [gammaSeq_one, sub_self]

/-- The strict inequality `0 < 1 - gammaSeq n` fails for all `n ≥ 1` simultaneously, because
`1 - gammaSeq 1 = 0`. -/
theorem not_forall_one_le_zero_lt_one_sub_gammaSeq :
    ¬ (∀ n : ℕ, 1 ≤ n → 0 < 1 - gammaSeq n) := by
  intro h
  have h1 := h 1 le_rfl
  linarith [one_sub_gammaSeq_one_eq_zero]

/-- Mathlib's `Real.eulerMascheroniSeq` is strictly increasing on `[1, ∞)`, proved via the upper
rectangle bound `log_sub_log_lt_div`. -/
theorem strictMonoOn_eulerMascheroniSeq_Ici : StrictMonoOn Real.eulerMascheroniSeq (Ici 1) := by
  refine strictMonoOn_Ici_one_of_lt_succ (fun n hn ↦ ?_)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos hnpos zero_lt_one
  have hlt : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  have hrect := log_sub_log_lt_div hn1pos hlt
  have hstep :
      Real.eulerMascheroniSeq (n + 1) - Real.eulerMascheroniSeq n =
        (((n : ℝ) + 2) - ((n : ℝ) + 1)) / ((n : ℝ) + 1) -
          (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) := by
    simp only [Real.eulerMascheroniSeq, harmonic_succ]
    push_cast
    have hcast : ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 := by ring
    rw [hcast]
    field_simp [ne_of_gt hn1pos]
    ring
  linarith

/-- For all `n ≥ 1`, `0 < Real.eulerMascheroniSeq n`. -/
theorem eulerMascheroniSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.eulerMascheroniSeq n := by
  have h1 : 0 < Real.eulerMascheroniSeq 1 := by
    have hrect := log_sub_log_lt_div (zero_lt_one (α := ℝ)) (by norm_num : (1 : ℝ) < 2)
    have hval : Real.eulerMascheroniSeq 1 = 1 - Real.log 2 := by
      simp only [Real.eulerMascheroniSeq, harmonic_succ, harmonic_zero, zero_add]
      push_cast
      norm_num
    rw [Real.log_one, sub_zero] at hrect
    linarith
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact h1
  · exact lt_trans h1
      (strictMonoOn_eulerMascheroniSeq_Ici (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn) hgt)

/-- For `1 ≤ n`, `Real.log ((n : ℝ) + 1) - Real.log n < gammaSeq n`. -/
theorem log_succ_sub_log_lt_gammaSeq {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log n < gammaSeq n := by
  have hpos := eulerMascheroniSeq_pos hn
  rw [eulerMascheroniSeq_eq_gammaSeq_sub] at hpos
  linarith

/-- For `1 ≤ n`, `1 / ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) - Real.log n` and
`1 / ((n : ℝ) + 1) < gammaSeq n`. -/
theorem one_div_succ_lt_gammaSeq {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) - Real.log n ∧
      1 / ((n : ℝ) + 1) < gammaSeq n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
  have hrect := div_lt_log_sub_log hnpos hlt
  have hdiff : (((n : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by ring
  rw [hdiff] at hrect
  exact ⟨hrect, lt_trans hrect (log_succ_sub_log_lt_gammaSeq hn)⟩

/-- For every `n ≥ 1`, `Real.log ((n : ℝ) + 1) - Real.log n < 1 / (n : ℝ)`. -/
theorem log_succ_sub_log_lt_one_div {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log n < 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrect := log_sub_log_lt_div hnpos (lt_add_one (n : ℝ))
  have hdiff : (((n : ℝ) + 1) - (n : ℝ)) / (n : ℝ) = 1 / (n : ℝ) := by ring
  rwa [hdiff] at hrect

/-- For every `n ≥ 1`, `1 / (n : ℝ) < Real.log ((n : ℝ) + 1) - Real.log n` is false. -/
theorem not_one_div_lt_log_succ_sub_log {n : ℕ} (hn : 1 ≤ n) :
    ¬ (1 / (n : ℝ) < Real.log ((n : ℝ) + 1) - Real.log n) :=
  not_lt_of_gt (log_succ_sub_log_lt_one_div hn)

/-- At `n = 1`, `1 / (1 : ℝ) < gammaSeq 1` is false because `gammaSeq 1 = 1`. -/
theorem not_one_div_lt_gammaSeq_one : ¬ (1 / (1 : ℝ) < gammaSeq 1) := by
  rw [gammaSeq_one, div_one]
  exact lt_irrefl 1

/-- Existence of a limit `γ ∈ [0, 1)` for `gammaSeq`, proved directly from strict antitonicity,
positivity, and `gammaSeq 2 < 1` via monotone convergence. -/
theorem exists_tendsto_gammaSeq_mem_Ico :
    ∃ γ : ℝ, Tendsto gammaSeq atTop (𝓝 γ) ∧ γ ∈ Ico 0 1 := by
  have hanti : Antitone (fun k : ℕ ↦ gammaSeq (k + 1)) :=
    antitone_shift_of_strictAntiOn_Ici_one strictAntiOn_gammaSeq
  have hnonneg : ∀ k : ℕ, 0 ≤ gammaSeq (k + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    exact le_of_lt (lt_trans hpos (one_div_succ_lt_gammaSeq (Nat.succ_pos k)).2)
  have hbdd : BddBelow (range (fun k : ℕ ↦ gammaSeq (k + 1))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  have htend_shift :
      Tendsto (fun k : ℕ ↦ gammaSeq (k + 1)) atTop (𝓝 (⨅ k : ℕ, gammaSeq (k + 1))) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend : Tendsto gammaSeq atTop (𝓝 (⨅ k : ℕ, gammaSeq (k + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_shift
  refine ⟨⨅ k : ℕ, gammaSeq (k + 1), htend, ?_⟩
  exact ⟨le_ciInf hnonneg, lt_of_le_of_lt (ciInf_le hbdd 1) (gammaSeq_lt_one (by norm_num))⟩

/-- The sequence `gammaSeq` converges to `Real.eulerMascheroniConstant`, and
`Real.eulerMascheroniConstant ∈ Set.Ico 0 1`. -/
theorem tendsto_gammaSeq_mem_Ico_zero_one :
    Tendsto gammaSeq atTop (𝓝 Real.eulerMascheroniConstant) ∧
      Real.eulerMascheroniConstant ∈ Ico 0 1 := by
  obtain ⟨γ, htend, hmem⟩ := exists_tendsto_gammaSeq_mem_Ico
  have hmathlib : Tendsto gammaSeq atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.congr (fun n ↦ (gammaSeq_apply n).symm)
  obtain rfl : γ = Real.eulerMascheroniConstant := tendsto_nhds_unique htend hmathlib
  exact ⟨htend, hmem⟩

/-- Step difference formula for `halfShiftSeq`. -/
private lemma halfShiftSeq_succ_sub (n : ℕ) :
    halfShiftSeq (n + 1) - halfShiftSeq n =
      1 / ((n : ℝ) + 1) - (Real.log ((n : ℝ) + 3 / 2) - Real.log ((n : ℝ) + 1 / 2)) := by
  simp only [halfShiftSeq_apply, harmonic_succ]
  push_cast
  have hcast : (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 := by ring
  rw [hcast]
  ring

/-- The midpoint-shifted sequence `halfShiftSeq` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_halfShiftSeq : StrictAntiOn halfShiftSeq (Ici 1) := by
  refine strictAntiOn_Ici_one_of_succ_lt (fun n hn ↦ ?_)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hapos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hlt : (n : ℝ) + 1 / 2 < (n : ℝ) + 3 / 2 := by linarith
  have hmid := midpoint_lt_log_sub_log hapos hlt
  have hmid_val :
      2 / (((n : ℝ) + 1 / 2) + ((n : ℝ) + 3 / 2)) * (((n : ℝ) + 3 / 2) - ((n : ℝ) + 1 / 2)) =
        1 / ((n : ℝ) + 1) := by
    field_simp [ne_of_gt (add_pos hnpos zero_lt_one)]
    ring
  rw [hmid_val] at hmid
  have hstep := halfShiftSeq_succ_sub n
  linarith

/-- For every `n ≥ 1`, `1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 2) < halfShiftSeq (n + 1) -
halfShiftSeq n`. -/
theorem halfShiftSeq_step_gt_upper_rect_diff {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 2) < halfShiftSeq (n + 1) - halfShiftSeq n := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hapos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hlt : (n : ℝ) + 1 / 2 < (n : ℝ) + 3 / 2 := by linarith
  have hrect := log_sub_log_lt_div hapos hlt
  have hdiff : (((n : ℝ) + 3 / 2) - ((n : ℝ) + 1 / 2)) / ((n : ℝ) + 1 / 2) =
      1 / ((n : ℝ) + 1 / 2) := by
    ring
  rw [hdiff] at hrect
  have hstep := halfShiftSeq_succ_sub n
  linarith

/-- For every `n ≥ 1`, `halfShiftSeq (n + 1) - halfShiftSeq n < 1 / ((n : ℝ) + 1) -
1 / ((n : ℝ) + 1 / 2)` is false. -/
theorem not_halfShiftSeq_step_lt_upper_rect_diff {n : ℕ} (hn : 1 ≤ n) :
    ¬ (halfShiftSeq (n + 1) - halfShiftSeq n < 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 2)) :=
  not_lt_of_gt (halfShiftSeq_step_gt_upper_rect_diff hn)

/-- For `2 ≤ n`, `∫ x in (1 : ℝ)..n, 1 / x` is strictly bounded above by the composite trapezoidal
sum `∑ i ∈ Finset.Ico 1 n, (1 / 2) * (1 / (i : ℝ) + 1 / ((i : ℝ) + 1))`. -/
theorem integral_one_to_nat_lt_trapezoid_sum {n : ℕ} (hn : 2 ≤ n) :
    (∫ x in (1 : ℝ)..n, 1 / x) <
      ∑ i ∈ Finset.Ico 1 n, (1 / 2) * (1 / (i : ℝ) + 1 / ((i : ℝ) + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton, Nat.cast_two]
    have htrap := integral_one_div_lt_trapezoid (zero_lt_one (α := ℝ)) (by norm_num : (1 : ℝ) < 2)
    linarith
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := add_pos hmpos zero_lt_one
    have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Ico 1 m := by
      simp
    have hsplit :
        (∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), 1 / x) =
          (∫ x in (1 : ℝ)..(m : ℝ), 1 / x) + (∫ x in (m : ℝ)..((m : ℝ) + 1), 1 / x) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_one_div zero_lt_one hmpos)
        (intervalIntegrable_one_div hmpos hm1pos)).symm
    have htrap := integral_one_div_lt_trapezoid hmpos (lt_add_one (m : ℝ))
    rw [hsplit, hIco, Finset.sum_insert hnotmem]
    linarith

/-- Evaluation of the telescoping composite trapezoidal sum on `[1, n]` for `1 ≤ n`:
`∑ i ∈ Finset.Ico 1 n, (1 / 2) * (1 / (i : ℝ) + 1 / ((i : ℝ) + 1)) =
  (harmonic n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ))`. -/
theorem trapezoid_sum_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Ico 1 n, (1 / 2) * (1 / (i : ℝ) + 1 / ((i : ℝ) + 1))) =
      (harmonic n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := add_pos hmpos zero_lt_one
    have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : m ∉ Finset.Ico 1 m := by
      simp
    rw [hIco, Finset.sum_insert hnotmem, ih, harmonic_succ, add_comm ((1 / 2) * _)]
    push_cast
    field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]
    ring

/-- For all `n ≥ 1`, `1 / 2 < halfShiftSeq n`. -/
theorem one_half_lt_halfShiftSeq {n : ℕ} (hn : 1 ≤ n) : 1 / 2 < halfShiftSeq n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hrect := log_sub_log_lt_div (zero_lt_one (α := ℝ)) (by norm_num : (1 : ℝ) < 1 + 1 / 2)
    rw [Real.log_one, sub_zero] at hrect
    have hval : halfShiftSeq 1 = 1 - Real.log ((1 : ℕ) + 1 / 2) := by
      simp only [halfShiftSeq_apply, harmonic_succ, harmonic_zero, zero_add, Rat.cast_inv]
      norm_num
    linarith
  · have hn2 : 2 ≤ n := hgt
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhalfpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
    have h1 : (∫ x in (1 : ℝ)..n, 1 / x) < (harmonic n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)) := by
      rw [← trapezoid_sum_eq hn]
      exact integral_one_to_nat_lt_trapezoid_sum hn2
    have h2 : (∫ x in (n : ℝ)..((n : ℝ) + 1 / 2), 1 / x) < 1 / (2 * (n : ℝ)) := by
      have hrect := integral_one_div_lt_div hnpos (by linarith : (n : ℝ) < (n : ℝ) + 1 / 2)
      have hval : (((n : ℝ) + 1 / 2) - (n : ℝ)) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by
        field_simp [ne_of_gt hnpos]
        ring
      rwa [hval] at hrect
    have hlog :
        Real.log ((n : ℝ) + 1 / 2) =
          (∫ x in (1 : ℝ)..n, 1 / x) + (∫ x in (n : ℝ)..((n : ℝ) + 1 / 2), 1 / x) := by
      rw [← sub_zero (Real.log ((n : ℝ) + 1 / 2)), ← Real.log_one,
        ← integral_one_div_eq_log_sub zero_lt_one hhalfpos]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_one_div zero_lt_one hnpos)
        (intervalIntegrable_one_div hnpos hhalfpos)).symm
    rw [halfShiftSeq_apply]
    linarith

/-- For all `n ≥ 1`, `1 / (2 * (n : ℝ) + 1) < gammaSeq n - halfShiftSeq n` and
`gammaSeq n - halfShiftSeq n < 1 / (2 * (n : ℝ))`. -/
theorem gammaSeq_sub_halfShiftSeq_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ) + 1) < gammaSeq n - halfShiftSeq n ∧
      gammaSeq n - halfShiftSeq n < 1 / (2 * (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalfpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have h2n1pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have hlt : (n : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hdiff : gammaSeq n - halfShiftSeq n = Real.log ((n : ℝ) + 1 / 2) - Real.log (n : ℝ) := by
    simp only [gammaSeq_apply, halfShiftSeq_apply]
    ring
  rw [hdiff]
  have hlow := div_lt_log_sub_log hnpos hlt
  have hlow_val : (((n : ℝ) + 1 / 2) - (n : ℝ)) / ((n : ℝ) + 1 / 2) = 1 / (2 * (n : ℝ) + 1) := by
    field_simp [ne_of_gt hhalfpos, ne_of_gt h2n1pos]
    ring
  rw [hlow_val] at hlow
  have hhigh := log_sub_log_lt_div hnpos hlt
  have hhigh_val : (((n : ℝ) + 1 / 2) - (n : ℝ)) / (n : ℝ) = 1 / (2 * (n : ℝ)) := by
    field_simp [ne_of_gt hnpos]
    ring
  rw [hhigh_val] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Existence of a limit `L ∈ [1 / 2, 1)` for `halfShiftSeq`, proved directly from strict
antitonicity, `1 / 2 < halfShiftSeq n`, and `halfShiftSeq 2 < gammaSeq 2 < 1` via monotone
convergence. -/
theorem exists_tendsto_halfShiftSeq_mem_Ico :
    ∃ L : ℝ, Tendsto halfShiftSeq atTop (𝓝 L) ∧ L ∈ Ico (1 / 2) 1 := by
  have hanti : Antitone (fun k : ℕ ↦ halfShiftSeq (k + 1)) :=
    antitone_shift_of_strictAntiOn_Ici_one strictAntiOn_halfShiftSeq
  have hge_half : ∀ k : ℕ, 1 / 2 ≤ halfShiftSeq (k + 1) :=
    fun k ↦ le_of_lt (one_half_lt_halfShiftSeq (Nat.succ_pos k))
  have hbdd : BddBelow (range (fun k : ℕ ↦ halfShiftSeq (k + 1))) :=
    ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact hge_half k⟩
  have htend_shift :
      Tendsto (fun k : ℕ ↦ halfShiftSeq (k + 1)) atTop (𝓝 (⨅ k : ℕ, halfShiftSeq (k + 1))) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend : Tendsto halfShiftSeq atTop (𝓝 (⨅ k : ℕ, halfShiftSeq (k + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_shift
  have hhalf2_lt_gamma2 : halfShiftSeq 2 < gammaSeq 2 := by
    have hpos : (0 : ℝ) < 1 / (2 * (2 : ℝ) + 1) := by positivity
    linarith [(gammaSeq_sub_halfShiftSeq_bounds (by norm_num : 1 ≤ 2)).1]
  have hhalf2_lt_one : halfShiftSeq 2 < 1 :=
    lt_trans hhalf2_lt_gamma2 (gammaSeq_lt_one (by norm_num))
  refine ⟨⨅ k : ℕ, halfShiftSeq (k + 1), htend, ?_⟩
  exact ⟨le_ciInf hge_half, lt_of_le_of_lt (ciInf_le hbdd 1) hhalf2_lt_one⟩

/-- Both `gammaSeq` and `halfShiftSeq` converge to `Real.eulerMascheroniConstant`, and
`Real.eulerMascheroniConstant ∈ Set.Ico (1 / 2) 1`. -/
theorem tendsto_gammaSeq_and_halfShiftSeq_mem_Ico :
    Tendsto gammaSeq atTop (𝓝 Real.eulerMascheroniConstant) ∧
      Tendsto halfShiftSeq atTop (𝓝 Real.eulerMascheroniConstant) ∧
      Real.eulerMascheroniConstant ∈ Ico (1 / 2) 1 := by
  obtain ⟨htend_gamma, _hmem01⟩ := tendsto_gammaSeq_mem_Ico_zero_one
  obtain ⟨L, htend_L, hL_mem⟩ := exists_tendsto_halfShiftSeq_mem_Ico
  have htend_diff : Tendsto (fun n ↦ gammaSeq n - halfShiftSeq n) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 :
          Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h1
      refine h1.congr (fun n ↦ ?_)
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
      linarith [(gammaSeq_sub_halfShiftSeq_bounds hn).1]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_of_lt (gammaSeq_sub_halfShiftSeq_bounds hn).2
  have htend_half : Tendsto halfShiftSeq atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hsub := htend_gamma.sub htend_diff
    rw [sub_zero] at hsub
    refine hsub.congr (fun n ↦ ?_)
    ring
  obtain rfl : L = Real.eulerMascheroniConstant := tendsto_nhds_unique htend_L htend_half
  exact ⟨htend_gamma, htend_half, hL_mem⟩

/-- Open-interval enclosure `Real.eulerMascheroniConstant ∈ Set.Ioo (1 / 2) 1`. -/
theorem eulerMascheroniConstant_mem_Ioo :
    Real.eulerMascheroniConstant ∈ Ioo (1 / 2) 1 :=
  ⟨Real.one_half_lt_eulerMascheroniConstant, tendsto_gammaSeq_mem_Ico_zero_one.2.2⟩

end Papers.arxiv_2205_09033

end
