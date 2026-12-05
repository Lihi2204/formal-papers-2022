module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Distribution of runs and
   patterns in four state trials", arXiv:2211.00774v2, https://arxiv.org/abs/2211.00774, DOI:
   https://doi.org/10.5666/KMJ.2024.64.2.287. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00774.OrderKDistributions
public import Papers.arxiv_2211_00774.RunLengthDistributions

import Mathlib.Tactic.NormNum

/-!
# Counterexample Witnesses for Compiled Statement Discrepancies

This module constructs explicit finite-trial witnesses on the canonical i.i.d. four-state product
measure space (`canonicalSampleSpace`, `canonicalMeasure`, `canonicalTrial`) demonstrating the
statement discrepancies documented in `README.md#formalization-notes` for Theorems 2.2, 4.2, 4.3,
and 4.4 of Jungtaek Oh, *"Distribution of runs and patterns in four state trials"*
(`arXiv:2211.00774v2`):

1. **Theorem 2.2 (`erratum_thm2_ratio_inversion`, `erratum_thm2_upper_bound`)**:
   - The printed ratio $(P_b / P_d)^{\sum z_t}$ in place of $(P_d / P_b)^{\sum z_t}$ fails at
     $(n, k, x) = (1, 1, 0)$ for $(P_a, P_b, P_c, P_d) = (1/4, 1/8, 1/8, 1/2)$.
   - Truncating the block-length index to $t \le n - x(k + 1)$ omits valid words such as `BBAB`
     at $(n, k, x) = (4, 1, 1)$ (where $0 \le 1 \le \lfloor 5/2 \rfloor = 2$ and $t = 3 > 2$).
2. **Theorem 4.2 (`erratum_thm6_trailing_bound`)**:
   - Restricting $i = \ell$ by $0 \le i \le \min(\ell, n - x(\ell + 1))$ fails at
     $(n, \ell, x) = (3, 1, 2)$ on the word `BAB` ($i = \ell = 1 > -1$).
3. **Theorem 4.3 (`erratum_thm7_prefactor_and_exponent`, `erratum_thm7_zero_case`)**:
   - Omitting the prefactor $P_b^n$ and truncating exponents at $n - s$ fails at
     $(n, s) = (2, 1)$ (where `BA` uses $t = 2 > n - s = 1$).
   - At $s = 0$, the condition $i = s = 0$ admits words containing `B`'s such as `BA` at $n = 2$.
4. **Theorem 4.4 (`erratum_thm8_ratio_and_trailing_bound`)**:
   - Restricting $i \in \{0, s, \dots, n - x(s + 1)\}$ fails at $(n, s, x) = (3, 1, 2)$ on `BAB`
     ($i = s = 1 > -1$), and $(P_b / P_d)^{\sum z_t}$ fails at $(n, s, x) = (2, 1, 1)$ for
     $(P_a, P_b, P_c, P_d) = (1/4, 1/8, 1/8, 1/2)$ on `BD`.

## Main declarations

- `erratum_thm2_ratio_inversion`, `erratum_thm2_upper_bound`.
- `erratum_thm6_trailing_bound`.
- `erratum_thm7_prefactor_and_exponent`, `erratum_thm7_zero_case`.
- `erratum_thm8_ratio_and_trailing_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2211_00774

private noncomputable def fairTwoStateMeasure : Measure canonicalSampleSpace :=
  canonicalMeasure (Pa := 1 / 2) (Pb := 1 / 2) (Pc := 0) (Pd := 0)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)

private lemma prob_fairTwoState_pred_eq (n : ℕ) (Q : List TrialState → Prop) [DecidablePred Q] :
    fairTwoStateMeasure.real {ω | Q (prefixWord canonicalTrial n ω)} =
      ∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        ((1 / 2 : ℝ) ^ (w.count .A) * (1 / 2 : ℝ) ^ (w.count .B) *
          (0 : ℝ) ^ (w.count .C) * (0 : ℝ) ^ (w.count .D)) :=
  prob_prefixWord_pred_eq_sum (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    measurable_canonicalTrial
    (iIndepFun_canonicalTrial (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num))
    (prob_canonicalTrial_eq (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)) n Q

private noncomputable def asymmetricFourStateMeasure : Measure canonicalSampleSpace :=
  canonicalMeasure (Pa := 1 / 4) (Pb := 1 / 8) (Pc := 1 / 8) (Pd := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma prob_asymmetricFourState_pred_eq (n : ℕ) (Q : List TrialState → Prop)
    [DecidablePred Q] :
    asymmetricFourStateMeasure.real {ω | Q (prefixWord canonicalTrial n ω)} =
      ∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        ((1 / 4 : ℝ) ^ (w.count .A) * (1 / 8 : ℝ) ^ (w.count .B) *
          (1 / 8 : ℝ) ^ (w.count .C) * (1 / 2 : ℝ) ^ (w.count .D)) :=
  prob_prefixWord_pred_eq_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    measurable_canonicalTrial
    (iIndepFun_canonicalTrial (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (prob_canonicalTrial_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    n Q

private lemma fairTwoState_word_weight_eq_zero_of_CD {w : List TrialState}
    (h : ¬ (w.count .C = 0 ∧ w.count .D = 0)) :
    (1 / 2 : ℝ) ^ (w.count .A) * (1 / 2 : ℝ) ^ (w.count .B) *
      (0 : ℝ) ^ (w.count .C) * (0 : ℝ) ^ (w.count .D) = 0 := by
  by_cases hC0 : w.count .C = 0
  · have hD0 : w.count .D ≠ 0 := fun hD ↦ h ⟨hC0, hD⟩
    simp [zero_pow hD0]
  · simp [zero_pow hC0]

private lemma sum_fairTwoState_filter_CD (n : ℕ) (Q : List TrialState → Prop) [DecidablePred Q] :
    (∑ w ∈ (List.wordsOfLength TrialState n).filter Q,
        ((1 / 2 : ℝ) ^ (w.count .A) * (1 / 2 : ℝ) ^ (w.count .B) *
          (0 : ℝ) ^ (w.count .C) * (0 : ℝ) ^ (w.count .D))) =
      ∑ w ∈ (List.wordsOfLength TrialState n).filter
        (fun w ↦ Q w ∧ w.count .C = 0 ∧ w.count .D = 0),
        ((1 / 2 : ℝ) ^ (w.count .A) * (1 / 2 : ℝ) ^ (w.count .B) *
          (0 : ℝ) ^ (w.count .C) * (0 : ℝ) ^ (w.count .D)) := by
  refine (Finset.sum_subset (fun w hw ↦ ?_) (fun w hw hnot ↦ ?_)).symm
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩
  · simp only [Finset.mem_filter] at hw hnot
    exact fairTwoState_word_weight_eq_zero_of_CD fun hCD ↦
      hnot ⟨hw.1, hw.2, hCD.1, hCD.2⟩

private lemma wordsOfLength_four_filter_exactRuns :
    ((List.wordsOfLength TrialState 4).filter fun w ↦
      List.exactRunCount .B 1 w = 1 ∧ w.count .C = 0 ∧ w.count .D = 0) =
      {[.B, .A, .A, .A], [.A, .B, .A, .A], [.A, .A, .B, .A], [.A, .A, .A, .B],
       [.B, .B, .A, .B], [.B, .A, .B, .B]} := by
  ext w
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_insert,
      Finset.mem_singleton, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, reduceCtorEq, or_self,
      true_and, Nat.succ.injEq, List.cons.injEq, iff_self]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ### 1. Theorem 2.2 Counterexamples -/

/-- Counterexample to the inverted ratio $(P_b / P_d)^{\sum z_t}$ in Theorem 2.2 at
$(n, k, x) = (1, 1, 0)$ with $(P_a, P_b, P_c, P_d) = (1/4, 1/8, 1/8, 1/2)$:
$P(E_1^1 = 0) = 7/8 \ne 13/32 = P_b (P_a / P_b + P_c / P_b + P_b / P_d)$. -/
theorem erratum_thm2_ratio_inversion :
    (canonicalMeasure (Pa := 1 / 4) (Pb := 1 / 8) (Pc := 1 / 8) (Pd := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).real
        {ω | exactRuns 1 1 canonicalTrial ω = 0} = 7 / 8 ∧
      (1 / 8 : ℝ) * ((1 / 4) / (1 / 8) + (1 / 8) / (1 / 8) + (1 / 8) / (1 / 2)) = 13 / 32 := by
  refine ⟨?_, by norm_num⟩
  have hwords : ((List.wordsOfLength TrialState 1).filter fun w ↦ List.exactRunCount .B 1 w = 0) =
      {[.A], [.C], [.D]} := by decide
  change asymmetricFourStateMeasure.real
    {ω | List.exactRunCount .B 1 (prefixWord canonicalTrial 1 ω) = 0} = 7 / 8
  rw [prob_asymmetricFourState_pred_eq 1 (Q := fun w ↦ List.exactRunCount .B 1 w = 0), hwords]
  norm_num

/-- Counterexample to the block-length upper limit $t \le n - x(k + 1)$ in Theorem 2.2 at
$(n, k, x) = (4, 1, 1)$ (where $0 \le 1 \le \lfloor (4 + 1)/(1 + 1) \rfloor = 2$) with
$(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$: `BBAB` has $E_4^1 = 1$ via block $O_3 = \mathrm{BBA}$
($t = 3 > n - x(k + 1) = 2$), so $P(E_4^1 = 1) = 3/8 \ne 5/16$. -/
theorem erratum_thm2_upper_bound :
    (canonicalMeasure (Pa := 1 / 2) (Pb := 1 / 2) (Pc := 0) (Pd := 0)
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)).real
        {ω | exactRuns 1 4 canonicalTrial ω = 1} = 3 / 8 := by
  change fairTwoStateMeasure.real
    {ω | List.exactRunCount .B 1 (prefixWord canonicalTrial 4 ω) = 1} = 3 / 8
  rw [prob_fairTwoState_pred_eq 4 (Q := fun w ↦ List.exactRunCount .B 1 w = 1),
    sum_fairTwoState_filter_CD, wordsOfLength_four_filter_exactRuns]
  simp only [Finset.mem_insert, List.cons.injEq, reduceCtorEq, and_false, false_and,
    Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  norm_num

/-! ### 2. Theorem 4.2 Counterexample -/

/-- Counterexample to the trailing-run bound $0 \le i \le \min(\ell, n - x(\ell + 1))$ in
Theorem 4.2 at $(n, \ell, x) = (3, 1, 2)$ with $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$:
the word `BAB` satisfies $L_3 = 1$ and $NL_3 = 2$ with trailing run $i = 1 > n - x(\ell + 1) = -1$,
so $P(L_3 = 1 \wedge NL_3 = 2) = 1/8 \ne 0$. -/
theorem erratum_thm6_trailing_bound :
    (canonicalMeasure (Pa := 1 / 2) (Pb := 1 / 2) (Pc := 0) (Pd := 0)
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)).real
        {ω | longestRunRV 3 canonicalTrial ω = 1 ∧ longestRunFreqRV 3 canonicalTrial ω = 2} =
          1 / 8 := by
  change fairTwoStateMeasure.real
    {ω | List.longestRun .B (prefixWord canonicalTrial 3 ω) = 1 ∧
      List.longestRunFreq .B (prefixWord canonicalTrial 3 ω) = 2} = 1 / 8
  rw [prob_fairTwoState_pred_eq 3
    (Q := fun w ↦ List.longestRun .B w = 1 ∧ List.longestRunFreq .B w = 2),
    sum_fairTwoState_filter_CD]
  have hwords : ((List.wordsOfLength TrialState 3).filter fun w ↦
      (List.longestRun .B w = 1 ∧ List.longestRunFreq .B w = 2) ∧
        w.count .C = 0 ∧ w.count .D = 0) = {[.B, .A, .B]} := by
    ext w
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
      simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_singleton,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, false_and, reduceCtorEq, true_and, Nat.succ.injEq, List.cons.injEq, iff_self]
    cases a <;> cases b <;> cases c <;> decide
  rw [hwords]
  norm_num

/-! ### 3. Theorem 4.3 Counterexamples -/

/-- Counterexample to the omitted prefactor $P_b^n$ and exponent truncation at $n - s$ in
Theorem 4.3 at $(n, s) = (2, 1)$ with $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$:
$P(M_2 = 1) = 1/2$ (realized by `AB` and `BA`), whereas omitting $P_b^2$ and summing exponents up
to $n - s = 1$ yields $(P_a / P_b)^1 + (P_a / P_b)^0 = 2 \ne 1/2$. -/
theorem erratum_thm7_prefactor_and_exponent :
    (canonicalMeasure (Pa := 1 / 2) (Pb := 1 / 2) (Pc := 0) (Pd := 0)
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)).real
        {ω | shortestRunRV 2 canonicalTrial ω = 1} = 1 / 2 ∧
      ((1 / 2 : ℝ) / (1 / 2)) ^ 1 + ((1 / 2 : ℝ) / (1 / 2)) ^ 0 = 2 := by
  refine ⟨?_, by norm_num⟩
  have hwords : ((List.wordsOfLength TrialState 2).filter fun w ↦
      List.shortestRun .B w = 1 ∧ w.count .C = 0 ∧ w.count .D = 0) =
      {[.A, .B], [.B, .A]} := by decide
  change fairTwoStateMeasure.real
    {ω | List.shortestRun .B (prefixWord canonicalTrial 2 ω) = 1} = 1 / 2
  rw [prob_fairTwoState_pred_eq 2 (Q := fun w ↦ List.shortestRun .B w = 1),
    sum_fairTwoState_filter_CD, hwords]
  norm_num

/-- Counterexample to the $s = 0$ case of Theorem 4.3 at $n = 2$ with
$(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$: $P(M_2 = 0) = 1/4$ (only `AA`), whereas Theorem 4.3's
condition $i = s = 0$ also admits `BA` ($x_2 = 1, i = 0$), which has
$M_2(\mathrm{BA}) = 1 \ne 0$. -/
theorem erratum_thm7_zero_case :
    (canonicalMeasure (Pa := 1 / 2) (Pb := 1 / 2) (Pc := 0) (Pd := 0)
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)).real
        {ω | shortestRunRV 2 canonicalTrial ω = 0} = 1 / 4 ∧
      List.shortestRun TrialState.B [TrialState.B, TrialState.A] = 1 := by
  refine ⟨?_, by decide⟩
  rw [prob_shortestRunRV_zero_eq (Pb := 1 / 2) measurable_canonicalTrial
    (iIndepFun_canonicalTrial (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num))
    (prob_canonicalTrial_eq (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)) 2]
  norm_num

/-! ### 4. Theorem 4.4 Counterexamples -/

/-- Counterexample to the trailing-run bound $i \in \{0, s, \dots, n - x(s + 1)\}$ and the
inverted ratio $(P_b / P_d)^{\sum z_t}$ in Theorem 4.4:
1. At $(n, s, x) = (3, 1, 2)$ with $(P_a, P_b, P_c, P_d) = (1/2, 1/2, 0, 0)$, `BAB` realizes
   $M_3 = 1 \wedge NM_3 = 2$ with $i = s = 1 > n - x(s + 1) = -1$, so
   $P(M_3 = 1 \wedge NM_3 = 2) = 1/8 \ne 0$.
2. At $(n, s, x) = (2, 1, 1)$ with $(P_a, P_b, P_c, P_d) = (1/4, 1/8, 1/8, 1/2)$,
   $P(M_2 = 1 \wedge NM_2 = 1) = 7/32$, whereas replacing $(P_d / P_b)^{\sum z_t}$ by
   $(P_b / P_d)^{\sum z_t}$ gives $13/128 \ne 7/32$. -/
theorem erratum_thm8_ratio_and_trailing_bound :
    (canonicalMeasure (Pa := 1 / 2) (Pb := 1 / 2) (Pc := 0) (Pd := 0)
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)).real
        {ω | shortestRunRV 3 canonicalTrial ω = 1 ∧ shortestRunFreqRV 3 canonicalTrial ω = 2} =
          1 / 8 ∧
    ((canonicalMeasure (Pa := 1 / 4) (Pb := 1 / 8) (Pc := 1 / 8) (Pd := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).real
        {ω | shortestRunRV 2 canonicalTrial ω = 1 ∧ shortestRunFreqRV 2 canonicalTrial ω = 1} =
          7 / 32 ∧
      (1 / 8 : ℝ) ^ 2 * (2 * ((1 / 4) / (1 / 8) + (1 / 8) / (1 / 8) + (1 / 8) / (1 / 2))) =
        13 / 128) := by
  constructor
  · change fairTwoStateMeasure.real
      {ω | List.shortestRun .B (prefixWord canonicalTrial 3 ω) = 1 ∧
        List.shortestRunFreq .B (prefixWord canonicalTrial 3 ω) = 2} = 1 / 8
    rw [prob_fairTwoState_pred_eq 3
      (Q := fun w ↦ List.shortestRun .B w = 1 ∧ List.shortestRunFreq .B w = 2),
      sum_fairTwoState_filter_CD]
    have hwords : ((List.wordsOfLength TrialState 3).filter fun w ↦
        (List.shortestRun .B w = 1 ∧ List.shortestRunFreq .B w = 2) ∧
          w.count .C = 0 ∧ w.count .D = 0) = {[.B, .A, .B]} := by
      ext w
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
        simp only [Finset.mem_filter, List.mem_wordsOfLength, Finset.mem_singleton,
          List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, false_and, reduceCtorEq, true_and, Nat.succ.injEq, List.cons.injEq, iff_self]
      cases a <;> cases b <;> cases c <;> decide
    rw [hwords]
    norm_num
  · refine ⟨?_, by norm_num⟩
    change asymmetricFourStateMeasure.real
      {ω | List.shortestRun .B (prefixWord canonicalTrial 2 ω) = 1 ∧
        List.shortestRunFreq .B (prefixWord canonicalTrial 2 ω) = 1} = 7 / 32
    rw [prob_asymmetricFourState_pred_eq 2
      (Q := fun w ↦ List.shortestRun .B w = 1 ∧ List.shortestRunFreq .B w = 1)]
    have hwords : ((List.wordsOfLength TrialState 2).filter fun w ↦
        List.shortestRun .B w = 1 ∧ List.shortestRunFreq .B w = 1) =
        {[.A, .B], [.B, .A], [.C, .B], [.B, .C], [.D, .B], [.B, .D]} := by decide
    rw [hwords]
    simp only [Finset.mem_insert, List.cons.injEq, reduceCtorEq, and_false, false_and,
      Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    norm_num

end Papers.arxiv_2211_00774
