module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Decoupled
   Fitness Criteria for Reactive Systems", arXiv:2212.12455, https://arxiv.org/abs/2212.12455.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2212_12455.MatrixReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decoupled Fitness Criteria: Worked Examples, Symbolic Limit, and Witnesses

This module formalizes all self-contained examples, closed-form symbolic calculations,
counterexamples, and non-vacuity witnesses from Derek Egolf and Stavros Tripakis,
*Decoupled Fitness Criteria for Reactive Systems* (`arXiv:2212.12455`):

- Section 2 multiset cardinality and coordinate-sum examples (`example_multiset_card`,
  `example_coordSum`) and Example `ex:two-systems` (`twoSys1`, `twoSys2`).
- Section 3.1 examples (`ex:income-rate`, `ex:avg-rate`, `def:max-rate`, `ex:lex-rate`,
  fitness scores `1` vs `1/2`, and comparison preference `twoSys1 ≼ twoSys2`).
- Section 3.2 Example `ex_rate_DFA` and Appendix A.3 (`dollarCountDFA`, `wordLengthDFA`,
  `dfaTupleFitness_rateDFAs`, and trace check on `$0$$0 ↦ (3, 5)`).
- Section 4.1 toy product `P_1` (`toyProd`), recurrence matrix `ξ_1`, initial vector `v_1`,
  numerical values (`β_0^{s_0} = 1, ..., α_4 = 10`), and formalization-note witness for the
  printed initial vector entry typo (`toyInitVec_printed_counterexample`).
- Section 4.2 exact closed form for `g_1(n)` (`toyG1_closed_form`), formalization-note witness for
  the printed overall sign (`toyClosedForm_printed_neg`), and exact golden-ratio limit
  `lim_{n → ∞} g_1(n) / g_1(n + 1) = 2 / (1 + √5)` (`tendsto_toyG1_ratio`).
- Section 5.1 parametric interval-count DFA (`intervalCountDFA`, `sendAckDFA`, and
  `example_sendAck_count`).
- Appendix A.1 Example `ex:osc-fitness`: oscillating system `oscSystem` with fitness score `⊥`
  (`oscSystem_fitnessScore_bot`).
- Non-degenerate joint-hypothesis witness for Theorem 1 and Corollary 1 on a 2-state
  nondeterministic LTS (`cor_main_correctness_nonvacuous_witness`).
-/

public section

open Cslib Cslib.Automata Filter Matrix Topology

namespace Papers.arxiv_2212_12455

/-! ### Section 2: Multiset and Coordinate-Sum Examples -/

/-- Section 2 multiset example: `X = {{0, 0, 1, 1, 1}}` has multiplicities `2, 3` and
cardinality `5`. -/
theorem example_multiset_card :
    let X : Multiset ℕ := {0, 0, 1, 1, 1}
    X.count 0 = 2 ∧ X.count 1 = 3 ∧ X.card = 5 := by
  decide

/-- Section 2 coordinate-sum example: `sum({{(1, 2), (1, 2), (3, 4)}}, 2) = 2 + 2 + 4 = 8`. -/
theorem example_coordSum :
    let X : Multiset (Fin 2 → ℕ) := {![1, 2], ![1, 2], ![3, 4]}
    multisetCoordSum X 1 = 8 := by
  simp

/-! ### Section 2 & 3.1: Two Systems (`ex:two-systems`) and Aggregate Examples -/

/-- The `n`-th word of system `M^{(1)}` in Example `ex:two-systems`: `$^n`. -/
def twoSys1Word (n : ℕ) : List DollarSym :=
  List.replicate n DollarSym.dollar

/-- The `n`-th word of system `M^{(2)}` in Example `ex:two-systems`: the `n`-length prefix of
`($ 0)^ω`, i.e., `($ 0)^{⌊n/2⌋} $^{n mod 2}`. -/
def twoSys2Word (n : ℕ) : List DollarSym :=
  List.ofFn fun i : Fin n => if i.val % 2 = 0 then DollarSym.dollar else DollarSym.zero

/-- System `M^{(1)}_n := {{$^n}}` from Example `ex:two-systems`. -/
def twoSys1 : AbstractDenotation DollarSym :=
  fun n => {twoSys1Word n}

/-- System `M^{(2)}_n := {{($ 0)^{⌊n/2⌋} $^{n mod 2}}}` from Example `ex:two-systems`. -/
def twoSys2 : AbstractDenotation DollarSym :=
  fun n => {twoSys2Word n}

/-- `M^{(1)}` satisfies the abstract system axioms (Section 2). -/
theorem isAbstractSystem_twoSys1 : IsAbstractSystem twoSys1 := by
  rw [isAbstractSystem_iff]
  refine ⟨fun n w hw => ?_, fun π π' hpref hnot hmem' => ?_⟩
  · simp only [twoSys1, Multiset.mem_singleton] at hw
    simp [hw, twoSys1Word]
  · apply hnot
    simp only [twoSys1, Multiset.mem_singleton] at hmem' ⊢
    obtain ⟨t, ht⟩ := hpref
    have hlen : π.length ≤ π'.length := by rw [← ht]; simp
    have htake : π'.take π.length = π := by rw [← ht]; simp
    calc
      π = π'.take π.length := htake.symm
      _ = (twoSys1Word π'.length).take π.length := congrArg (List.take π.length) hmem'
      _ = twoSys1Word π.length := by
        simp [twoSys1Word, List.take_replicate, min_eq_left hlen]

/-- `M^{(2)}` satisfies the abstract system axioms (Section 2). -/
theorem isAbstractSystem_twoSys2 : IsAbstractSystem twoSys2 := by
  rw [isAbstractSystem_iff]
  refine ⟨fun n w hw => ?_, fun π π' hpref hnot hmem' => ?_⟩
  · simp only [twoSys2, Multiset.mem_singleton] at hw
    simp [hw, twoSys2Word]
  · apply hnot
    simp only [twoSys2, Multiset.mem_singleton] at hmem' ⊢
    obtain ⟨t, ht⟩ := hpref
    have hlen : π.length ≤ π'.length := by rw [← ht]; simp
    have htake : π'.take π.length = π := by rw [← ht]; simp
    rw [← htake, hmem']
    apply List.ext_getElem
    · simp [twoSys2Word, hlen]
    · intro k hk₁ hk₂
      simp [twoSys2Word, List.getElem_take, List.getElem_ofFn]

/-- Number of `$` symbols in `twoSys2Word n` equals `⌈n / 2⌉ = (n + 1) / 2`. -/
theorem countDollar_twoSys2Word (n : ℕ) :
    countDollar (twoSys2Word n) = (n + 1) / 2 := by
  induction n with
  | zero => simp [twoSys2Word]
  | succ n ih =>
    have hsnoc : twoSys2Word (n + 1) =
        twoSys2Word n ++ [if n % 2 = 0 then DollarSym.dollar else DollarSym.zero] := by
      apply List.ext_getElem (by simp [twoSys2Word])
      intro k hk₁ hk₂
      simp only [twoSys2Word, List.getElem_ofFn]
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by simp [hkn])]
        simp [List.getElem_ofFn]
      · have hkeq : k = n := by
          simp only [twoSys2Word, List.length_ofFn] at hk₁
          omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]
        simp
    rw [hsnoc, countDollar_append]
    split_ifs with h
    · rw [countDollar_cons_dollar, countDollar_nil, ih]
      omega
    · rw [countDollar_cons_zero, countDollar_nil, ih]
      omega

/-- Example `ex:income-rate`: `rate_$ ⊙ M^{(1)}_n = {{(n, n)}}`. -/
theorem example_incomeRate_twoSys1 (n : ℕ) :
    (twoSys1 n).map rateDollar = {![n, n]} := by
  simp only [twoSys1, Multiset.map_singleton]
  congr 1
  funext i
  fin_cases i
  · simp [twoSys1Word]
  · simp [twoSys1Word]

/-- Example `ex:income-rate`: `rate_$ ⊙ M^{(2)}_n = {{(⌈n/2⌉, n)}}`. -/
theorem example_incomeRate_twoSys2 (n : ℕ) :
    (twoSys2 n).map rateDollar = {![(n + 1) / 2, n]} := by
  simp only [twoSys2, Multiset.map_singleton]
  congr 1
  funext i
  fin_cases i
  · simp [countDollar_twoSys2Word]
  · simp [twoSys2Word]

/-- Section 3.1 multiplicity example for `@_avg`:
`@_avg({{(1, 3), (1, 3), (2, 3)}}) = 4 / 9`. -/
theorem example_avgRate_multiplicity :
    avgRate ({![1, 3], ![1, 3], ![2, 3]} : Multiset (Fin 2 → ℕ)) = 4 / 9 := by
  rw [avgRate_eq_sum_div_card]
  norm_num

/-- Example `ex:avg-rate`: `@_avg(rate_$ ⊙ M^{(1)}_n) = 1` for all `n ≥ 1`. -/
theorem example_avgRate_twoSys1 {n : ℕ} (hn : 1 ≤ n) :
    avgRate ((twoSys1 n).map rateDollar) = 1 := by
  rw [example_incomeRate_twoSys1, avgRate_singleton]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hn0]

/-- Example `ex:avg-rate`: `@_avg(rate_$ ⊙ M^{(2)}_n) = ⌈n/2⌉ / n`. -/
theorem example_avgRate_twoSys2 (n : ℕ) :
    avgRate ((twoSys2 n).map rateDollar) = (((n + 1) / 2 : ℕ) : ℚ) / (n : ℚ) := by
  rw [example_incomeRate_twoSys2, avgRate_singleton]
  rfl

/-- Section 3.1 example for `@_max`: `@_max({{(1, 3), (1, 3), (2, 3)}}) = 2 / 3`. -/
theorem example_maxRate :
    maxRate ({![1, 3], ![1, 3], ![2, 3]} : Multiset (Fin 2 → ℕ)) = 2 / 3 := by
  have hne : ({![1, 3], ![1, 3], ![2, 3]} : Multiset (Fin 2 → ℕ)) ≠ 0 := by
    intro h
    have hc := congrArg Multiset.card h
    simp at hc
  rw [maxRate_eq_iff hne]
  refine ⟨⟨![2, 3], Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
    (Multiset.mem_singleton_self _)), by norm_num⟩, ?_⟩
  intro x hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

/-- Example `ex:lex-rate`: for `X_1 = {{(3, 6), (2, 6), (4, 6)}}` and
`X_2 = {{(1, 4), (2, 4), (3, 4)}}`, `lexAvgMaxAgg X_1 = (1/2, 2/3)`,
`lexAvgMaxAgg X_2 = (1/2, 3/4)`, and the lexicographic comparator prefers `(1/2, 3/4)`. -/
theorem example_lexRate :
    let X₁ : Multiset (Fin 2 → ℕ) := {![3, 6], ![2, 6], ![4, 6]}
    let X₂ : Multiset (Fin 2 → ℕ) := {![1, 4], ![2, 4], ![3, 4]}
    lexAvgMaxAgg X₁ = ![1 / 2, 2 / 3] ∧
      lexAvgMaxAgg X₂ = ![1 / 2, 3 / 4] ∧
      lexGeComp
        ![FitnessVal.finite (1 / 2), FitnessVal.finite (3 / 4)]
        ![FitnessVal.finite (1 / 2), FitnessVal.finite (2 / 3)] := by
  dsimp only
  have h1avg : avgRate ({![3, 6], ![2, 6], ![4, 6]} : Multiset (Fin 2 → ℕ)) = 1 / 2 := by
    rw [avgRate_eq_sum_div_card]; norm_num
  have h2avg : avgRate ({![1, 4], ![2, 4], ![3, 4]} : Multiset (Fin 2 → ℕ)) = 1 / 2 := by
    rw [avgRate_eq_sum_div_card]; norm_num
  have hne1 : ({![3, 6], ![2, 6], ![4, 6]} : Multiset (Fin 2 → ℕ)) ≠ 0 := by
    intro h; have hc := congrArg Multiset.card h; simp at hc
  have hne2 : ({![1, 4], ![2, 4], ![3, 4]} : Multiset (Fin 2 → ℕ)) ≠ 0 := by
    intro h; have hc := congrArg Multiset.card h; simp at hc
  have h1max : maxRate ({![3, 6], ![2, 6], ![4, 6]} : Multiset (Fin 2 → ℕ)) = 2 / 3 := by
    rw [maxRate_eq_iff hne1]
    refine ⟨⟨![4, 6], Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_singleton_self _)), by norm_num⟩, fun x hx => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have h2max : maxRate ({![1, 4], ![2, 4], ![3, 4]} : Multiset (Fin 2 → ℕ)) = 3 / 4 := by
    rw [maxRate_eq_iff hne2]
    refine ⟨⟨![3, 4], Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_singleton_self _)), by norm_num⟩, fun x hx => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i
    · change lexAvgMaxAgg _ 0 = 1 / 2
      rw [lexAvgMaxAgg_zero, h1avg]
    · change lexAvgMaxAgg _ 1 = 2 / 3
      rw [lexAvgMaxAgg_one, h1max]
  · funext i
    fin_cases i
    · change lexAvgMaxAgg _ 0 = 1 / 2
      rw [lexAvgMaxAgg_zero, h2avg]
    · change lexAvgMaxAgg _ 1 = 3 / 4
      rw [lexAvgMaxAgg_one, h2max]
  · rw [lexGeComp_finite_iff rfl rfl rfl rfl]
    right
    refine ⟨rfl, ?_⟩
    rw [← NNReal.coe_le_coe]
    norm_num

/-- Section 3.1 concluding example: `@_{rate_$} M^{(1)} = 1`. -/
theorem example_fitnessScore_twoSys1 :
    fitnessScore twoSys1 rateDollar avgRateAgg 0 = FitnessVal.finite 1 := by
  rw [fitnessScore_apply, seqLimit_eq_finite_iff]
  have hev : (fun n : ℕ => ((avgRateAgg ((twoSys1 n).map rateDollar) 0 : ℚ) : ℝ)) =ᶠ[atTop]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [example_avgRate_twoSys1 hn]
  exact tendsto_const_nhds.congr' hev.symm

/-- Section 3.1 concluding example: `@_{rate_$} M^{(2)} = 1 / 2`. -/
theorem example_fitnessScore_twoSys2 :
    fitnessScore twoSys2 rateDollar avgRateAgg 0 = FitnessVal.finite (1 / 2) := by
  rw [fitnessScore_apply, seqLimit_eq_finite_iff]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ≤ ((avgRateAgg ((twoSys2 n).map rateDollar) 0 : ℚ) : ℝ) ∧
        ((avgRateAgg ((twoSys2 n).map rateDollar) 0 : ℚ) : ℝ) ≤ 1 / 2 + 1 / (2 * (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hval : ((avgRateAgg ((twoSys2 n).map rateDollar) 0 : ℚ) : ℝ) =
        (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
      simp [example_avgRate_twoSys2]
    rw [hval]
    have hle1 : (n : ℕ) ≤ 2 * ((n + 1) / 2) := by omega
    have hle2 : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    have hr1 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle1
    have hr2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle2
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hn_pos]
      linarith
    · rw [div_le_iff₀ hn_pos]
      have : (1 / 2 + 1 / (2 * (n : ℝ))) * (n : ℝ) = ((n : ℝ) + 1) / 2 := by
        field_simp
      linarith
  have hlo : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 ((1 / 2 : NNReal) : ℝ)) := by
    simp
  have hhi : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (2 * (n : ℝ))) atTop
      (𝓝 ((1 / 2 : NNReal) : ℝ)) := by
    have hzero : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
      refine this.congr fun n => ?_
      ring
    simpa using hlo.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hbound n hn).1)
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hbound n hn).2)

/-- Section 3.1 concluding example: under `≼ := ≥`, `M^{(1)}` is preferred to `M^{(2)}`. -/
theorem example_prefer_twoSys1_over_twoSys2 :
    realGeComp
      (fitnessScore twoSys1 rateDollar avgRateAgg)
      (fitnessScore twoSys2 rateDollar avgRateAgg) := by
  rw [realGeComp_finite_iff example_fitnessScore_twoSys1 example_fitnessScore_twoSys2]
  norm_num

/-! ### Section 3.2 Example `ex_rate_DFA` and Appendix A.3 -/

/-- Two-state DFA `f_1` representing `#_$(w)` (Example `ex_rate_DFA` & Appendix A.3):
state `0` is initial (non-accepting), state `1` is accepting, transitioning to `1` on `$` and `0`
on `0`. -/
def dollarCountDFA : DA.FinAcc (Fin 2) DollarSym where
  tr _ a := match a with
    | DollarSym.dollar => 1
    | DollarSym.zero => 0
  start := 0
  accept := {1}

/-- Two-state DFA `f_2` representing `|w|` (Example `ex_rate_DFA` & Appendix A.3):
state `0` is initial (non-accepting), state `1` is accepting, transitioning to `1` on every symbol.
-/
def wordLengthDFA : DA.FinAcc (Fin 2) DollarSym where
  tr _ _ := 1
  start := 0
  accept := {1}

/-- The 2-tuple of DFAs `⟨f_1, f_2⟩` representing `rate_$` (Example `ex_rate_DFA`). -/
def rateDFAs : ∀ _ : Fin 2, DA.FinAcc (Fin 2) DollarSym :=
  ![dollarCountDFA, wordLengthDFA]

/-- `dollarCountDFA` computes `#_$(w)` for every word `w : List DollarSym`. -/
theorem dfaFitness_dollarCountDFA (w : List DollarSym) :
    dfaFitness dollarCountDFA w = countDollar w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [dfaFitness_nil_of_notMem dollarCountDFA (by simp [dollarCountDFA]), countDollar_nil]
  | append_singleton w a ih =>
    rw [countDollar_append]
    cases a with
    | zero =>
      have hnot : dollarCountDFA.mtr dollarCountDFA.start (w ++ [DollarSym.zero]) ∉
          dollarCountDFA.accept := by
        rw [FLTS.mtr_concat_eq]
        simp [dollarCountDFA]
      rw [dfaFitness_append_singleton_of_notMem dollarCountDFA w DollarSym.zero hnot, ih]
      simp
    | dollar =>
      have hmem : dollarCountDFA.mtr dollarCountDFA.start (w ++ [DollarSym.dollar]) ∈
          dollarCountDFA.accept := by
        rw [FLTS.mtr_concat_eq]
        simp [dollarCountDFA]
      rw [dfaFitness_append_singleton_of_mem dollarCountDFA w DollarSym.dollar hmem, ih]
      simp

/-- `wordLengthDFA` computes `|w|` for every word `w : List DollarSym`. -/
theorem dfaFitness_wordLengthDFA (w : List DollarSym) :
    dfaFitness wordLengthDFA w = w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [dfaFitness_nil_of_notMem wordLengthDFA (by simp [wordLengthDFA]), List.length_nil]
  | append_singleton w a ih =>
    have hmem : wordLengthDFA.mtr wordLengthDFA.start (w ++ [a]) ∈ wordLengthDFA.accept := by
      rw [FLTS.mtr_concat_eq]
      simp [wordLengthDFA]
    rw [dfaFitness_append_singleton_of_mem wordLengthDFA w a hmem, ih, List.length_append,
      List.length_singleton]

/-- The DFA tuple `rateDFAs` faithfully computes `rate_$` on every word. -/
theorem dfaTupleFitness_rateDFAs (w : List DollarSym) :
    dfaTupleFitness rateDFAs w = rateDollar w := by
  funext i
  fin_cases i
  · simpa [rateDFAs] using dfaFitness_dollarCountDFA w
  · simpa [rateDFAs] using dfaFitness_wordLengthDFA w

/-- Appendix A.3 (`sec_example_exrateDFA_continued`): on input `$ 0 $ $ 0`, `f_1` yields `3` and
`f_2` yields `5`. -/
theorem example_rateDFA_appendix :
    let w : List DollarSym :=
      [DollarSym.dollar, DollarSym.zero, DollarSym.dollar, DollarSym.dollar, DollarSym.zero]
    dfaFitness dollarCountDFA w = 3 ∧ dfaFitness wordLengthDFA w = 5 := by
  dsimp only
  rw [dfaFitness_dollarCountDFA, dfaFitness_wordLengthDFA]
  simp

/-! ### Section 5.1: Parametric Interval-Count DFA and Send-Ack Example -/

/-- Alphabet `Σ = {s, t, a}` for Case Study #1 (Section 5.1). -/
inductive ProtoSym : Type
  /-- Send (`s`). -/
  | s
  /-- Timeout (`t`). -/
  | t
  /-- Acknowledge (`a`). -/
  | a
  deriving DecidableEq, Repr

/-- Parametric 3-state DFA for `f_1` in Section 5.1 (Figure `fig:protocol-fitness`), parameterized
by left endpoints `L` and right endpoints `R` (counting `L (Σ \ R)* R` blocks):
state `0` is idle (initial), state `1` is active (after seeing `L`), state `2` is accepting
(after seeing `R` from state `1`). From states `0` and `2`, `x ∈ L` moves to `1` and `x ∉ L` moves
to `0`; from state `1`, `x ∈ R` moves to `2` and `x ∉ R` stays in `1`. -/
def intervalCountDFA {Sym : Type*} (L R : Set Sym) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] :
    DA.FinAcc (Fin 3) Sym where
  tr q x :=
    if q = 1 then
      if x ∈ R then 2 else 1
    else
      if x ∈ L then 1 else 0
  start := 0
  accept := {2}

/-- From state `1`, `intervalCountDFA L R` transitions to state `2` on every `x ∈ R` (regardless
of whether `x ∈ L`). -/
@[simp]
theorem intervalCountDFA_tr_one_of_mem_right {Sym : Type*} (L R : Set Sym)
    [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {x : Sym} (hx : x ∈ R) :
    (intervalCountDFA L R).tr 1 x = 2 := by
  simp [intervalCountDFA, hx]

/-- Send-ack DFA `f_1` for Case Study #1 with `L = {s}` and `R = {a}` (Section 5.1). -/
def sendAckDFA : DA.FinAcc (Fin 3) ProtoSym :=
  intervalCountDFA {ProtoSym.s} {ProtoSym.a}

/-- Section 5.1 example: `f_1(a a t [s a] [s t a] a s [s t t a] s t t [s a]) = 4`. -/
theorem example_sendAck_count :
    let w : List ProtoSym :=
      [.a, .a, .t, .s, .a, .s, .t, .a, .a, .s, .s, .t, .t, .a, .s, .t, .t, .s, .a]
    dfaFitness sendAckDFA w = 4 := by
  dsimp only
  have hcard : dfaFitness sendAckDFA
      [.a, .a, .t, .s, .a, .s, .t, .a, .a, .s, .s, .t, .t, .a, .s, .t, .t, .s, .a] =
      ((Finset.univ : Finset (Fin 20)).filter
        (fun k => sendAckDFA.mtr 0
          ([ProtoSym.a, .a, .t, .s, .a, .s, .t, .a, .a, .s, .s, .t, .t, .a, .s, .t, .t, .s, .a].take
            k.val) = 2)).card := by
    rw [dfaFitness_eq_card_fin]
    dsimp only
    congr 1
    apply Finset.ext
    intro k
    simp [sendAckDFA, intervalCountDFA]
  rw [hcard]
  decide

/-! ### Section 4.1 & 4.2: Toy Product `P_1`, Matrix Check, Closed Form, and Golden-Ratio Limit -/

/-- The 2-state toy product automaton `P_1` from Section 4.1 (Figure `fig:rec-P` and Equations
`eqn:rec0`–`eqn:rec4`): states `{s_0, s_1} = Fin 2`, initial state `s_0 = 0`, accepting state
`s_1 = 1`, and transitions `0 → 0`, `0 → 1`, `1 → 0`. -/
def toyProd : NA.FinAcc (Fin 2) Unit where
  Tr s _ t := (s = 0 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
  start := {0}
  accept := {1}

/-- Predecessor matrix `D` of `toyProd` is `[[1, 1], [1, 0]]`. -/
theorem toyProd_predecessorMatrix :
    predecessorMatrix toyProd = Matrix.of fun i j : Fin 2 =>
      if i = 1 ∧ j = 1 then 0 else 1 := by
  ext i j
  rw [predecessorMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [toyProd]

/-- Accepting matrix `A` of `toyProd` has `1` at `(1, 0)` and `0` elsewhere. -/
theorem toyProd_acceptingMatrix :
    acceptingMatrix toyProd = Matrix.of fun i j : Fin 2 =>
      if i = 1 ∧ j = 0 then 1 else 0 := by
  ext i j
  fin_cases i
  · rw [acceptingMatrix_apply_of_notMem toyProd (by simp [toyProd])]
    simp
  · rw [acceptingMatrix_apply_of_mem toyProd (by simp [toyProd]), toyProd_predecessorMatrix]
    fin_cases j <;> simp

/-- Explicit 5 × 5 recurrence matrix `ξ_1` from Section 4.1 (matching the matrix on page 9). -/
def toyXiExplicit : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 | 0, 2 => 1
    | 1, 1 | 1, 2 => 1
    | 2, 1 | 2, 3 => 1
    | 3, 3 | 3, 4 => 1
    | 4, 3 => 1
    | _, _ => 0

/-- Helper evaluating `(blockEquivFin (Equiv.refl (Fin 2))).symm` on each index of `Fin 5`. -/
private theorem blockEquivFin_two_symm :
    (blockEquivFin (Equiv.refl (Fin 2))).symm 0 = Sum.inl () ∧
      (blockEquivFin (Equiv.refl (Fin 2))).symm 1 = Sum.inr (Sum.inl 0) ∧
      (blockEquivFin (Equiv.refl (Fin 2))).symm 2 = Sum.inr (Sum.inl 1) ∧
      (blockEquivFin (Equiv.refl (Fin 2))).symm 3 = Sum.inr (Sum.inr 0) ∧
      (blockEquivFin (Equiv.refl (Fin 2))).symm 4 = Sum.inr (Sum.inr 1) := by
  refine ⟨blockEquivFin_symm_zero _, ?_, ?_, ?_, ?_⟩
  · exact blockEquivFin_symm_firstBlock (Equiv.refl (Fin 2)) 1 (by decide) (by decide)
  · exact blockEquivFin_symm_firstBlock (Equiv.refl (Fin 2)) 2 (by decide) (by decide)
  · exact blockEquivFin_symm_secondBlock (Equiv.refl (Fin 2)) 3 (by decide)
  · exact blockEquivFin_symm_secondBlock (Equiv.refl (Fin 2)) 4 (by decide)

/-- The extracted `Fin 5 × Fin 5` recurrence matrix `recurrenceMatrixFin toyProd (Equiv.refl _)`
equals `toyXiExplicit` entry-by-entry (Section 4.1). -/
theorem toyProd_recurrenceMatrixFin_eq :
    recurrenceMatrixFin toyProd (Equiv.refl (Fin 2)) = toyXiExplicit := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := blockEquivFin_two_symm
  ext i j
  rw [recurrenceMatrixFin_apply, recurrenceMatrix_eq_fromBlocks]
  fin_cases i <;> fin_cases j <;>
    simp [h0, h1, h2, h3, h4, toyXiExplicit, toyProd_predecessorMatrix, toyProd_acceptingMatrix]

/-- The extracted initial condition vector `recurrenceInitVecFin toyProd (Equiv.refl _)` equals
`![0, 0, 0, 1, 0]`, matching the symbolic vector `(α_∅, α_0^{s_0}, α_0^{s_1}, β_0^{s_0},
β_0^{s_1})^T` from Equations `eqn:rec0`–`eqn:rec4`. -/
theorem toyProd_recurrenceInitVecFin_eq :
    recurrenceInitVecFin toyProd (Equiv.refl (Fin 2)) = ![0, 0, 0, 1, 0] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := blockEquivFin_two_symm
  ext i
  rw [recurrenceInitVecFin_apply, recurrenceInitVec_eq]
  have hb0 : betaVec toyProd 0 0 = 1 := betaVec_zero_of_mem_start toyProd (by simp [toyProd])
  have hb1 : betaVec toyProd 0 1 = 0 := betaVec_zero_of_notMem_start toyProd (by simp [toyProd])
  have ha0 : alphaVec toyProd 0 0 = 0 :=
    alphaVec_zero_of_not_mem_start_accept toyProd (by simp [toyProd])
  have ha1 : alphaVec toyProd 0 1 = 0 :=
    alphaVec_zero_of_not_mem_start_accept toyProd (by simp [toyProd])
  fin_cases i
  · simp [h0]
  · simp [h1, ha0]
  · simp [h2, ha1]
  · simp [h3, hb0]
  · simp [h4, hb1]

/-- **Formalization Note witness (Section 4.1 printed initial vector)**:
The source prints `v_1 = [0, 0, 1, 0, 0]^T` alongside the symbolic vector
`(α_∅, α_0^{s_0}, α_0^{s_1}, β_0^{s_0}, β_0^{s_1})^T`. With the printed numeric vector, entry `0`
of `ξ_1^1 v_printed` is `1`, whereas `α_0 = 0`. -/
theorem toyInitVec_printed_counterexample :
    let vPrinted : Fin 5 → ℕ := ![0, 0, 1, 0, 0]
    ((recurrenceMatrixFin toyProd (Equiv.refl (Fin 2))) ^ 1 *ᵥ vPrinted) 0 = 1 ∧
      alphaTotal toyProd 0 = 0 ∧
      ((recurrenceMatrixFin toyProd (Equiv.refl (Fin 2))) ^ 1 *ᵥ vPrinted) 0 ≠
        alphaTotal toyProd 0 := by
  dsimp only
  have h1 : ((recurrenceMatrixFin toyProd (Equiv.refl (Fin 2))) ^ 1 *ᵥ ![0, 0, 1, 0, 0]) 0 = 1 := by
    rw [pow_one, toyProd_recurrenceMatrixFin_eq]
    decide
  have h0 : alphaTotal toyProd 0 = 0 := by
    rw [alphaTotal_eq_sum, Fin.sum_univ_two,
      alphaVec_zero_of_not_mem_start_accept toyProd (by simp [toyProd]),
      alphaVec_zero_of_not_mem_start_accept toyProd (by simp [toyProd])]
  exact ⟨h1, h0, by omega⟩

/-- One-step recurrences for `toyProd` matching Equations `eqn:rec0`–`eqn:rec4`. -/
theorem toyProd_recurrences (n : ℕ) :
    betaVec toyProd (n + 1) 0 = betaVec toyProd n 0 + betaVec toyProd n 1 ∧
      betaVec toyProd (n + 1) 1 = betaVec toyProd n 0 ∧
      alphaVec toyProd (n + 1) 0 = alphaVec toyProd n 0 + alphaVec toyProd n 1 ∧
      alphaVec toyProd (n + 1) 1 = alphaVec toyProd n 0 + betaVec toyProd n 0 ∧
      alphaTotal toyProd n = alphaVec toyProd n 0 + alphaVec toyProd n 1 := by
  have hb := betaVec_succ_eq_mulVec toyProd n
  have ha := alphaVec_succ_eq_mulVec toyProd n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [mulVec, dotProduct, Fin.sum_univ_two, toyProd_predecessorMatrix] using congrFun hb 0
  · simpa [mulVec, dotProduct, Fin.sum_univ_two, toyProd_predecessorMatrix] using congrFun hb 1
  · simpa [mulVec, dotProduct, Fin.sum_univ_two, toyProd_predecessorMatrix,
      toyProd_acceptingMatrix] using congrFun ha 0
  · simpa [mulVec, dotProduct, Fin.sum_univ_two, toyProd_predecessorMatrix,
      toyProd_acceptingMatrix] using congrFun ha 1
  · rw [alphaTotal_eq_sum, Fin.sum_univ_two]

/-- Verification of all 12 printed numerical values for `toyProd` in Section 4.1 (`β_0^{s_0} = 1`,
`β_0^{s_1} = 0`, `β_3^{s_0} = 3`, `β_4^{s_1} = 3`, `α_1^{s_0} = 0`, `α_1^{s_1} = 1`,
`α_3^{s_0} = 2`, `α_0 = 0`, `α_1 = 1`, `α_2 = 2`, `α_3 = 5`, `α_4 = 10`). -/
theorem example_toyProd_values :
    betaVec toyProd 0 0 = 1 ∧ betaVec toyProd 0 1 = 0 ∧
      betaVec toyProd 3 0 = 3 ∧ betaVec toyProd 4 1 = 3 ∧
      alphaVec toyProd 1 0 = 0 ∧ alphaVec toyProd 1 1 = 1 ∧
      alphaVec toyProd 3 0 = 2 ∧
      alphaTotal toyProd 0 = 0 ∧ alphaTotal toyProd 1 = 1 ∧
      alphaTotal toyProd 2 = 2 ∧ alphaTotal toyProd 3 = 5 ∧
      alphaTotal toyProd 4 = 10 := by
  have hb00 : betaVec toyProd 0 0 = 1 := betaVec_zero_of_mem_start toyProd (by simp [toyProd])
  have hb01 : betaVec toyProd 0 1 = 0 := betaVec_zero_of_notMem_start toyProd (by simp [toyProd])
  have ha00 : alphaVec toyProd 0 0 = 0 :=
    alphaVec_zero_of_not_mem_start_accept toyProd (by simp [toyProd])
  have ha01 : alphaVec toyProd 0 1 = 0 :=
    alphaVec_zero_of_not_mem_start_accept toyProd (by simp [toyProd])
  obtain ⟨r0a, r0b, r0c, r0d, r0e⟩ := toyProd_recurrences 0
  obtain ⟨r1a, r1b, r1c, r1d, r1e⟩ := toyProd_recurrences 1
  obtain ⟨r2a, r2b, r2c, r2d, r2e⟩ := toyProd_recurrences 2
  obtain ⟨r3a, r3b, r3c, r3d, r3e⟩ := toyProd_recurrences 3
  obtain ⟨r4a, r4b, r4c, r4d, r4e⟩ := toyProd_recurrences 4
  simp only [Nat.reduceAdd] at r0a r0b r0c r0d r1a r1b r1c r1d r2a r2b r2c r2d r3a r3b r3c r3d
  omega

/-- The sequence `g_1(n) = (ξ_1^{n+1} v_1)_0` of Section 4.2 for `toyProd`. -/
noncomputable def toyG1 (n : ℕ) : ℕ :=
  ((recurrenceMatrixFin toyProd (Equiv.refl (Fin 2))) ^ (n + 1) *ᵥ
    recurrenceInitVecFin toyProd (Equiv.refl (Fin 2))) 0

/-- `toyG1 n = alphaTotal toyProd n` by Theorem 1. -/
theorem toyG1_eq_alphaTotal (n : ℕ) : toyG1 n = alphaTotal toyProd n :=
  recurrenceMatrixFin_pow_succ_mulVec_zero toyProd (Equiv.refl (Fin 2)) n

/-- Binet formula for `betaVec toyProd n 0` in terms of `c_1 = 1 + √5` and `k_1 = 1 - √5`:
`β_n^{s_0} = F_{n+1} = ((1 + √5)^{n+1} - (1 - √5)^{n+1}) / (2^{n+1} √5)`. -/
private theorem toyProd_beta0_binet (n : ℕ) :
    ((betaVec toyProd n 0 : ℕ) : ℝ) =
      ((1 + Real.sqrt 5) ^ (n + 1) - (1 - Real.sqrt 5) ^ (n + 1)) /
        (2 ^ (n + 1) * Real.sqrt 5) := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have hb00 : betaVec toyProd 0 0 = 1 :=
        betaVec_zero_of_mem_start toyProd (by simp [toyProd])
      rw [hb00]
      push_cast
      field_simp
      ring
    | 1 =>
      have hb00 : betaVec toyProd 0 0 = 1 :=
        betaVec_zero_of_mem_start toyProd (by simp [toyProd])
      have hb01 : betaVec toyProd 0 1 = 0 :=
        betaVec_zero_of_notMem_start toyProd (by simp [toyProd])
      have hb10 : betaVec toyProd 1 0 = 1 := by
        obtain ⟨r0a, _, _, _, _⟩ := toyProd_recurrences 0
        rw [Nat.zero_add] at r0a
        omega
      rw [hb10]
      push_cast
      field_simp
      ring
    | n + 2 =>
      have hrec : betaVec toyProd (n + 2) 0 =
          betaVec toyProd (n + 1) 0 + betaVec toyProd n 0 := by
        obtain ⟨r1a, _, _, _, _⟩ := toyProd_recurrences (n + 1)
        obtain ⟨_, r0b, _, _, _⟩ := toyProd_recurrences n
        rw [r1a, r0b]
      rw [hrec, Nat.cast_add, ih (n + 1) (by omega), ih n (by omega)]
      set c : ℝ := 1 + Real.sqrt 5
      set k : ℝ := 1 - Real.sqrt 5
      have hc2 : c ^ 2 = 2 * c + 4 := by
        simp only [c]; nlinarith [hs5]
      have hk2 : k ^ 2 = 2 * k + 4 := by
        simp only [k]; nlinarith [hs5]
      have hc_pow : c ^ (n + 3) = 2 * c ^ (n + 2) + 4 * c ^ (n + 1) := by
        calc
          c ^ (n + 3) = c ^ (n + 1) * c ^ 2 := by ring
          _ = c ^ (n + 1) * (2 * c + 4) := by rw [hc2]
          _ = 2 * c ^ (n + 2) + 4 * c ^ (n + 1) := by ring
      have hk_pow : k ^ (n + 3) = 2 * k ^ (n + 2) + 4 * k ^ (n + 1) := by
        calc
          k ^ (n + 3) = k ^ (n + 1) * k ^ 2 := by ring
          _ = k ^ (n + 1) * (2 * k + 4) := by rw [hk2]
          _ = 2 * k ^ (n + 2) + 4 * k ^ (n + 1) := by ring
      have h2ne1 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have h2ne2 : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
      have h2ne3 : (2 : ℝ) ^ (n + 3) ≠ 0 := by positivity
      rw [hc_pow, hk_pow]
      field_simp
      ring

/-- The literal closed-form expression printed in Section 4.2 for `g_1(n)` with
`c_1 = 1 + √5` and `k_1 = 1 - √5`. -/
noncomputable def toyPrintedClosedForm (n : ℕ) : ℝ :=
  let c₁ : ℝ := 1 + Real.sqrt 5
  let k₁ : ℝ := 1 - Real.sqrt 5
  (4 * Real.sqrt 5 * k₁ ^ n - 4 * Real.sqrt 5 * c₁ ^ n
    - 5 * k₁ ^ n * (n : ℝ) + 5 * Real.sqrt 5 * k₁ ^ n * (n : ℝ)
    - 5 * c₁ ^ n * (n : ℝ) - 5 * Real.sqrt 5 * c₁ ^ n * (n : ℝ)) /
    (25 * (2 : ℝ) ^ (1 + n))

/-- Exact closed form for `toyG1 n` (Section 4.2, with corrected overall sign):
`(toyG1 n : ℝ) = - toyPrintedClosedForm n` for every `n ∈ ℕ`. -/
theorem toyG1_closed_form (n : ℕ) :
    ((toyG1 n : ℕ) : ℝ) = - toyPrintedClosedForm n := by
  rw [toyG1_eq_alphaTotal]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : alphaTotal toyProd 0 = 0 := example_toyProd_values.2.2.2.2.2.2.2.1
      rw [h0]
      unfold toyPrintedClosedForm
      simp
    | 1 =>
      have h1 : alphaTotal toyProd 1 = 1 := example_toyProd_values.2.2.2.2.2.2.2.2.1
      rw [h1]
      unfold toyPrintedClosedForm
      dsimp only
      push_cast
      field_simp
      nlinarith [hs5]
    | n + 2 =>
      have hrec : alphaTotal toyProd (n + 2) =
          alphaTotal toyProd (n + 1) + alphaTotal toyProd n + betaVec toyProd (n + 1) 0 := by
        obtain ⟨_, _, rnc, _, rne⟩ := toyProd_recurrences n
        obtain ⟨_, _, rn1c, rn1d, rn1e⟩ := toyProd_recurrences (n + 1)
        obtain ⟨_, _, _, _, rn2e⟩ := toyProd_recurrences (n + 2)
        rw [rn2e, rn1c, rn1d, ← rn1e, rnc, ← rne]
        ring
      rw [hrec, Nat.cast_add, Nat.cast_add, ih (n + 1) (by omega), ih n (by omega),
        toyProd_beta0_binet (n + 1)]
      unfold toyPrintedClosedForm
      dsimp only
      set s : ℝ := Real.sqrt 5
      set c : ℝ := 1 + s
      set k : ℝ := 1 - s
      have hc2 : c ^ 2 = 2 * c + 4 := by simp only [c]; nlinarith [hs5]
      have hk2 : k ^ 2 = 2 * k + 4 := by simp only [k]; nlinarith [hs5]
      have hc_n1 : c ^ (n + 1) = c ^ n * c := by ring
      have hc_n2 : c ^ (n + 2) = c ^ n * (2 * c + 4) := by
        calc c ^ (n + 2) = c ^ n * c ^ 2 := by ring
          _ = c ^ n * (2 * c + 4) := by rw [hc2]
      have hk_n1 : k ^ (n + 1) = k ^ n * k := by ring
      have hk_n2 : k ^ (n + 2) = k ^ n * (2 * k + 4) := by
        calc k ^ (n + 2) = k ^ n * k ^ 2 := by ring
          _ = k ^ n * (2 * k + 4) := by rw [hk2]
      have hs_ne : s ≠ 0 := by positivity
      have h2_0 : (2 : ℝ) ^ (1 + n) ≠ 0 := by positivity
      have h2_1 : (2 : ℝ) ^ (1 + (n + 1)) ≠ 0 := by positivity
      have h2_2 : (2 : ℝ) ^ (1 + (n + 2)) ≠ 0 := by positivity
      have h2_3 : (2 : ℝ) ^ (n + 1 + 1) ≠ 0 := by positivity
      have hpow1 : (2 : ℝ) ^ (1 + (n + 1)) = 2 * (2 : ℝ) ^ (1 + n) := by ring
      have hpow2 : (2 : ℝ) ^ (1 + (n + 2)) = 4 * (2 : ℝ) ^ (1 + n) := by ring
      have hpow3 : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (1 + n) := by ring
      have hs3 : s ^ 3 = 5 * s := by nlinarith [hs5]
      rw [hc_n2, hk_n2, hc_n1, hk_n1, hpow1, hpow2, hpow3]
      push_cast
      field_simp
      simp only [c, k]
      ring_nf
      rw [hs3, hs5]
      ring

/-- **Formalization Note witness (Section 4.2 printed closed-form sign)**:
The printed formula `toyPrintedClosedForm n` equals `-(toyG1 n : ℝ)` for every `n`, and in
particular evaluates to `-1 ≠ 1 = toyG1 1` at `n = 1`. -/
theorem toyClosedForm_printed_neg :
    (∀ n : ℕ, toyPrintedClosedForm n = - ((toyG1 n : ℕ) : ℝ)) ∧
      toyPrintedClosedForm 1 = -1 ∧ toyG1 1 = 1 := by
  have h1 : toyG1 1 = 1 := by
    rw [toyG1_eq_alphaTotal]
    exact example_toyProd_values.2.2.2.2.2.2.2.2.1
  refine ⟨fun n => by linarith [toyG1_closed_form n], ?_, h1⟩
  have := toyG1_closed_form 1
  rw [h1] at this
  push_cast at this
  linarith

/-- Exact symbolic limit from Section 4.2:
`lim_{n → ∞} g_1(n) / g_1(n + 1) = 2 / (1 + √5)` (the reciprocal of the golden ratio). -/
theorem tendsto_toyG1_ratio :
    Tendsto (fun n : ℕ => ((toyG1 n : ℕ) : ℝ) / ((toyG1 (n + 1) : ℕ) : ℝ))
      atTop (𝓝 (2 / (1 + Real.sqrt 5))) := by
  set s : ℝ := Real.sqrt 5
  set c : ℝ := 1 + s
  set k : ℝ := 1 - s
  have hs_gt2 : 2 < s := by
    have h4 : (2 : ℝ) ^ 2 < 5 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) h4
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hs_lt3 : s < 3 := by
    have h9 : (5 : ℝ) < 3 ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) h9
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using this
  have hc_pos : 0 < c := by linarith
  have hr_abs : |k / c| < 1 := by
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ hc_pos]; linarith
    · rw [div_lt_iff₀ hc_pos]; linarith
  have hr_pow : Tendsto (fun n : ℕ => (k / c) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
  have hinv_n : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  -- Asymptotic normalization `g_1(n) / (n * (c / 2)^n) → (5 + 5 s) / 50`.
  have hnorm : Tendsto
      (fun n : ℕ => ((toyG1 n : ℕ) : ℝ) / ((n : ℝ) * (c / 2) ^ n))
      atTop (𝓝 ((5 + 5 * s) / 50)) := by
    have hlim : Tendsto
        (fun n : ℕ =>
          ((4 * s * (1 / (n : ℝ)) + (5 + 5 * s)) +
            ((5 - 5 * s) - 4 * s * (1 / (n : ℝ))) * (k / c) ^ n) / 50)
        atTop (𝓝 ((5 + 5 * s) / 50)) := by
      have h1 : Tendsto (fun n : ℕ => 4 * s * (1 / (n : ℝ)) + (5 + 5 * s))
          atTop (𝓝 (4 * s * 0 + (5 + 5 * s))) :=
        (tendsto_const_nhds.mul hinv_n).add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => ((5 - 5 * s) - 4 * s * (1 / (n : ℝ))) * (k / c) ^ n)
          atTop (𝓝 (((5 - 5 * s) - 4 * s * 0) * 0)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_n)).mul hr_pow
      simpa using (h1.add h2).div_const 50
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hcn_ne : c ^ n ≠ 0 := pow_ne_zero n hc_ne
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [toyG1_closed_form]
    unfold toyPrintedClosedForm
    dsimp only
    rw [div_pow, div_pow, pow_add, pow_one]
    field_simp
    ring
  have hnorm_succ : Tendsto
      (fun n : ℕ => ((toyG1 (n + 1) : ℕ) : ℝ) / ((n : ℝ) * (c / 2) ^ n))
      atTop (𝓝 (((5 + 5 * s) / 50) * (c / 2))) := by
    have hshift : Tendsto
        (fun n : ℕ => ((toyG1 (n + 1) : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * (c / 2) ^ (n + 1)))
        atTop (𝓝 ((5 + 5 * s) / 50)) :=
      hnorm.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * (c / 2))
        atTop (𝓝 (1 * (c / 2))) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add hinv_n
        have hsum : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
          simpa using this
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp
      exact h1.mul tendsto_const_nhds
    have hmul := hshift.mul hratio
    simp only [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcn_ne : (c / 2) ^ n ≠ 0 := pow_ne_zero n (by positivity)
    have hc2_ne : (c / 2 : ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
  have hden_ne : ((5 + 5 * s) / 50) * (c / 2) ≠ 0 := by positivity
  have hdiv := hnorm.div hnorm_succ hden_ne
  have hlim_eq : ((5 + 5 * s) / 50) / (((5 + 5 * s) / 50) * (c / 2)) = 2 / c := by
    have h1 : (5 + 5 * s) / 50 ≠ 0 := by positivity
    have h2 : c ≠ 0 := ne_of_gt hc_pos
    field_simp
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hscale_ne : (n : ℝ) * (c / 2) ^ n ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ hscale_ne _ _

/-! ### Appendix A.1: Oscillating Fitness Score (`ex:osc-fitness`) -/

/-- Recursive block construction for the oscillating single-trace system of Appendix A.1
(`ex:osc-fitness`): `oscBlock m` has length `2 · 3^m` and `3^m` occurrences of `$` (rate `1/2`),
while `oscHalf m` has length `4 · 3^m` and `3^{m+1}` occurrences of `$` (rate `3/4`). -/
def oscBlock : ℕ → List DollarSym
  | 0 => [DollarSym.zero, DollarSym.dollar]
  | m + 1 =>
      oscBlock m ++ List.replicate (2 * 3 ^ m) DollarSym.dollar ++
        List.replicate (2 * 3 ^ m) DollarSym.zero

/-- The intermediate prefix of `oscBlock (m + 1)` with rate `3 / 4`. -/
def oscHalf (m : ℕ) : List DollarSym :=
  oscBlock m ++ List.replicate (2 * 3 ^ m) DollarSym.dollar

/-- Length of `oscBlock m` is `2 · 3^m`. -/
theorem oscBlock_length (m : ℕ) : (oscBlock m).length = 2 * 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [oscBlock, List.length_append, List.length_replicate, ih, pow_succ]
    ring

/-- Number of `$` symbols in `oscBlock m` is `3^m`. -/
theorem countDollar_oscBlock (m : ℕ) : countDollar (oscBlock m) = 3 ^ m := by
  induction m with
  | zero => simp [oscBlock]
  | succ m ih =>
    simp only [oscBlock, countDollar_append, countDollar_replicate_dollar,
      countDollar_replicate_zero, ih, pow_succ]
    ring

/-- Length of `oscHalf m` is `4 · 3^m`. -/
theorem oscHalf_length (m : ℕ) : (oscHalf m).length = 4 * 3 ^ m := by
  simp only [oscHalf, List.length_append, List.length_replicate, oscBlock_length]
  ring

/-- Number of `$` symbols in `oscHalf m` is `3^{m+1}`. -/
theorem countDollar_oscHalf (m : ℕ) : countDollar (oscHalf m) = 3 ^ (m + 1) := by
  simp only [oscHalf, countDollar_append, countDollar_replicate_dollar, countDollar_oscBlock,
    pow_succ]
  ring

/-- `oscBlock m` is a prefix of `oscBlock k` whenever `m ≤ k`. -/
private theorem oscBlock_prefix_of_le {m k : ℕ} (h : m ≤ k) :
    oscBlock m <+: oscBlock k := by
  induction h with
  | refl => exact List.prefix_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)

/-- Taking the first `n` symbols of `oscBlock k` is independent of `k` once `n ≤ 2 · 3^k`. -/
private theorem take_oscBlock_eq {n m k : ℕ} (hm : n ≤ 2 * 3 ^ m) (hk : m ≤ k) :
    (oscBlock k).take n = (oscBlock m).take n := by
  obtain ⟨t, ht⟩ := oscBlock_prefix_of_le hk
  rw [← ht, List.take_append_of_le_length (by rw [oscBlock_length]; exact hm)]

/-- Elementary bound `n ≤ 2 · 3^n`. -/
private theorem le_two_mul_three_pow (n : ℕ) : n ≤ 2 * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    rw [pow_succ]
    omega

/-- The unique length-`n` prefix of the oscillating trace `x` in Example `ex:osc-fitness`. -/
def oscWord (n : ℕ) : List DollarSym :=
  (oscBlock n).take n

/-- The single-trace abstract system `M = {x}` of Example `ex:osc-fitness`. -/
def oscSystem : AbstractDenotation DollarSym :=
  fun n => {oscWord n}

/-- `oscSystem` satisfies the abstract system axioms (Section 2). -/
theorem isAbstractSystem_oscSystem : IsAbstractSystem oscSystem := by
  rw [isAbstractSystem_iff]
  refine ⟨fun n w hw => ?_, fun π π' hpref hnot hmem' => ?_⟩
  · simp only [oscSystem, Multiset.mem_singleton] at hw
    rw [hw, oscWord, List.length_take, oscBlock_length, min_eq_left (le_two_mul_three_pow n)]
  · apply hnot
    simp only [oscSystem, Multiset.mem_singleton] at hmem' ⊢
    obtain ⟨t, ht⟩ := hpref
    have hle : π.length ≤ π'.length := by rw [← ht]; simp
    have htake : π'.take π.length = π := by rw [← ht]; simp
    calc
      π = π'.take π.length := htake.symm
      _ = (oscWord π'.length).take π.length := congrArg (List.take π.length) hmem'
      _ = (oscBlock π'.length).take π.length := by
        rw [oscWord, List.take_take, min_eq_left hle]
      _ = oscWord π.length := take_oscBlock_eq (le_two_mul_three_pow π.length) hle

/-- First three rows of the prefix table in Appendix A.1 (`ex:osc-fitness`):
`0$`, `0$$$`, `0$$$00`. -/
theorem example_oscSystem_prefixes :
    oscWord 2 = [DollarSym.zero, DollarSym.dollar] ∧
      oscWord 4 = [DollarSym.zero, DollarSym.dollar, DollarSym.dollar, DollarSym.dollar] ∧
      oscWord 6 = [DollarSym.zero, DollarSym.dollar, DollarSym.dollar, DollarSym.dollar,
        DollarSym.zero, DollarSym.zero] := by
  have h2 : oscWord 2 = oscBlock 0 := by
    unfold oscWord
    rw [take_oscBlock_eq (m := 0) (by norm_num) (by norm_num)]
    simp [oscBlock]
  have h4 : oscWord 4 = oscHalf 0 := by
    unfold oscWord
    rw [take_oscBlock_eq (m := 1) (by norm_num) (by norm_num)]
    simp [oscBlock, oscHalf]
  have h6 : oscWord 6 = oscBlock 1 := by
    unfold oscWord
    rw [take_oscBlock_eq (m := 1) (by norm_num) (by norm_num)]
    simp [oscBlock]
  rw [h2, h4, h6]
  decide

/-- At length `2 · 3^m`, `oscWord (2 · 3^m) = oscBlock m` and its rate is `1 / 2`. -/
theorem oscSystem_avgRate_half (m : ℕ) :
    avgRate ((oscSystem (2 * 3 ^ m)).map rateDollar) = 1 / 2 := by
  have hw : oscWord (2 * 3 ^ m) = oscBlock m := by
    unfold oscWord
    have hle : m ≤ 2 * 3 ^ m := le_trans (le_two_mul_three_pow m) (le_refl _)
    rw [take_oscBlock_eq (m := m) (le_refl _) hle, ← oscBlock_length m, List.take_length]
  simp only [oscSystem, Multiset.map_singleton, avgRate_singleton, rateDollar_zero, rateDollar_one,
    hw, countDollar_oscBlock, oscBlock_length]
  have hpos : ((3 : ℕ) ^ m : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- At length `4 · 3^m`, `oscWord (4 · 3^m) = oscHalf m` and its rate is `3 / 4`. -/
theorem oscSystem_avgRate_three_quarters (m : ℕ) :
    avgRate ((oscSystem (4 * 3 ^ m)).map rateDollar) = 3 / 4 := by
  have hw : oscWord (4 * 3 ^ m) = oscHalf m := by
    unfold oscWord
    have hm1 : m + 1 ≤ 4 * 3 ^ m := by
      have h1 := le_two_mul_three_pow m
      have h2 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
      omega
    have hlen : 4 * 3 ^ m ≤ 2 * 3 ^ (m + 1) := by rw [pow_succ]; omega
    rw [take_oscBlock_eq (m := m + 1) hlen hm1]
    have hblk : oscBlock (m + 1) = oscHalf m ++ List.replicate (2 * 3 ^ m) DollarSym.zero := rfl
    rw [hblk, ← oscHalf_length m, List.take_append_of_le_length (le_refl _), List.take_length]
  simp only [oscSystem, Multiset.map_singleton, avgRate_singleton, rateDollar_zero, rateDollar_one,
    hw, countDollar_oscHalf, oscHalf_length]
  have hpos : ((3 : ℕ) ^ m : ℚ) ≠ 0 := by positivity
  push_cast [pow_succ]
  field_simp

/-- **Appendix A.1 Example `ex:osc-fitness`**: The oscillating system `oscSystem` has ill-behaved
fitness score `⊥` (`FitnessVal.bot`) with respect to `rate_$` and `@_avg`. -/
theorem oscSystem_fitnessScore_bot :
    fitnessScore oscSystem rateDollar avgRateAgg 0 = FitnessVal.bot := by
  rw [fitnessScore_apply, seqLimit_eq_bot_iff]
  have hmono2 : Tendsto (fun m : ℕ => 2 * 3 ^ m) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => le_two_mul_three_pow m) tendsto_id
  have hmono4 : Tendsto (fun m : ℕ => 4 * 3 ^ m) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => by
      have := le_two_mul_three_pow m
      change m ≤ 4 * 3 ^ m
      omega) tendsto_id
  constructor
  · rintro ⟨v, hv⟩
    have hv1 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (v : ℝ)) := by
      have hcomp := hv.comp hmono2
      refine hcomp.congr fun m => ?_
      simp [oscSystem_avgRate_half m]
    have hv2 : Tendsto (fun _ : ℕ => (3 / 4 : ℝ)) atTop (𝓝 (v : ℝ)) := by
      have hcomp := hv.comp hmono4
      refine hcomp.congr fun m => ?_
      simp [oscSystem_avgRate_three_quarters m]
    have h1 : (v : ℝ) = 1 / 2 := tendsto_nhds_unique hv1 tendsto_const_nhds
    have h2 : (v : ℝ) = 3 / 4 := tendsto_nhds_unique hv2 tendsto_const_nhds
    linarith
  · intro hinf
    have hcomp := hinf.comp hmono2
    have hconst : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop atTop := by
      refine hcomp.congr fun m => ?_
      simp [oscSystem_avgRate_half m]
    exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := (1 / 2 : ℝ))) hconst

/-! ### Non-Degenerate Joint-Hypothesis Witness for Theorem 1 and Corollary 1 -/

/-- A 2-state nondeterministic finite LTS over `{0, $}` with two distinct transitions out of state
`0` on label `$` (`0 —$→ 0` and `0 —$→ 1`) and `1 —0→ 0`, used to witness joint non-vacuity of
Theorem 1, Corollary 1, and Problem 1 (`FitnessEvaluationInstance`) with growing run multiplicity.
-/
def nondetWitnessLTS : NA (Fin 2) DollarSym where
  Tr s a t :=
    (s = 0 ∧ a = DollarSym.dollar ∧ t = 0) ∨
    (s = 0 ∧ a = DollarSym.dollar ∧ t = 1) ∨
    (s = 1 ∧ a = DollarSym.zero ∧ t = 0)
  start := {0}

/-- Compatibility of `rateDFAs` with `@_avg` via `Ψ_rate` and `rateRatioAgg`. -/
theorem isCompatible_rateDFAs_avgRate.{u} :
    IsCompatible.{u} psiRate avgRateAgg rateRatioAgg (dfaTupleFitness rateDFAs) := by
  have heq : dfaTupleFitness rateDFAs = rateDollar := funext dfaTupleFitness_rateDFAs
  rw [heq]
  exact isCompatible_rateDollar_avgRate.{u}

/-- Non-degenerate joint-hypothesis witness for Problem 1 (`FitnessEvaluationInstance`),
Theorem 1 (`thm:main-correctness`), and Corollary 1 (`cor:main-correctness`):
on the 2-state nondeterministic LTS `nondetWitnessLTS` with `rateDFAs` and `@_avg`:
(1) `ltsDenotation nondetWitnessLTS 2` has cardinality `3 ≥ 2` (non-degenerate multiplicity);
(2) `nondetWitnessLTS`, `rateDFAs`, and `@_avg` jointly inhabit `FitnessEvaluationInstance`;
(3) Corollary 1 (`fitnessScore_eq_limit_recurrenceMatrixFin`) equates the fitness score to the
    exact `9 × 9` recurrence-matrix limit. -/
theorem cor_main_correctness_nonvacuous_witness :
    ∃ (inst : FitnessEvaluationInstance.{0, 0, 0} DollarSym 2 1)
      (N : Fin 2 → ℕ)
      (es : ∀ i : Fin 2, (inst.State × inst.DfaState i) ≃ Fin (N i)),
      let _ := inst.finite_state
      let _ := inst.finite_dfaState
      2 ≤ (ltsDenotation inst.lts 2).card ∧
      fitnessScore (ltsDenotation inst.lts) (dfaTupleFitness inst.dfas) inst.agg =
        seqLimitVec (fun n => inst.repr (fun i =>
          ((recurrenceMatrixFin (ltsDfaProduct inst.lts (inst.dfas i)) (es i)) ^ (n + 1) *ᵥ
            recurrenceInitVecFin (ltsDfaProduct inst.lts (inst.dfas i)) (es i)) 0)) := by
  let inst : FitnessEvaluationInstance.{0, 0, 0} DollarSym 2 1 :=
    { State := Fin 2
      finite_state := inferInstance
      lts := nondetWitnessLTS
      DfaState := fun _ => Fin 2
      finite_dfaState := fun _ => inferInstance
      dfas := rateDFAs
      agg := avgRateAgg
      pred := {X | psiRate X}
      repr := rateRatioAgg
      compatible := isCompatible_rateDFAs_avgRate.{0} }
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  refine ⟨inst, fun _ => 4, fun _ => e, ?_, ?_⟩
  · -- Two distinct length-2 words `[$, $]` and `[$, 0]` lie in `ltsDenotation nondetWitnessLTS 2`.
    let r₁ : LtsRun nondetWitnessLTS 2 :=
      { word := fun _ => DollarSym.dollar
        states := fun _ => 0
        start_mem := rfl
        step_tr := fun _ => Or.inl ⟨rfl, rfl, rfl⟩ }
    let r₂ : LtsRun nondetWitnessLTS 2 :=
      { word := ![DollarSym.dollar, DollarSym.zero]
        states := ![0, 1, 0]
        start_mem := rfl
        step_tr := fun i => by
          fin_cases i
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
    have hm1 : [DollarSym.dollar, DollarSym.dollar] ∈ ltsDenotation nondetWitnessLTS 2 := by
      simpa [r₁] using mem_ltsDenotation_of_run nondetWitnessLTS r₁
    have hm2 : [DollarSym.dollar, DollarSym.zero] ∈ ltsDenotation nondetWitnessLTS 2 := by
      simpa [r₂] using mem_ltsDenotation_of_run nondetWitnessLTS r₂
    have hne : [DollarSym.dollar, DollarSym.dollar] ≠ [DollarSym.dollar, DollarSym.zero] := by
      decide
    have hsub : ({[DollarSym.dollar, DollarSym.dollar], [DollarSym.dollar, DollarSym.zero]} :
        Finset (List DollarSym)) ⊆ (ltsDenotation nondetWitnessLTS 2).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset]
      rcases hx with rfl | rfl
      · exact hm1
      · exact hm2
    calc
      2 = ({[DollarSym.dollar, DollarSym.dollar], [DollarSym.dollar, DollarSym.zero]} :
            Finset (List DollarSym)).card := by
        rw [Finset.card_pair hne]
      _ ≤ (ltsDenotation nondetWitnessLTS 2).toFinset.card := Finset.card_le_card hsub
      _ ≤ (ltsDenotation nondetWitnessLTS 2).card := Multiset.toFinset_card_le _
  · exact fitnessScore_eq_limit_recurrenceMatrixFin inst.lts inst.dfas (fun _ => 4)
      (fun _ => e) inst.agg (· ∈ inst.pred) inst.repr inst.compatible

end Papers.arxiv_2212_12455
