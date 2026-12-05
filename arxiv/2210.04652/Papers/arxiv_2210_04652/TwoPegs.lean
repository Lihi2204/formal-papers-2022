module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Frank Drewes, "Optimal
   Strategies for Static Black-Peg AB Game With Two and Three Pegs", arXiv:2210.04652 (v1),
   https://arxiv.org/abs/2210.04652v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2210_04652.Preliminaries

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal Strategies for the Static Black-Peg AB Game With Two Pegs

This file formalizes the construction, feasibility, structural multiplicity analysis, and optimality
of the `(⌈4c / 3⌉₊ - 1)`-strategy for the Static Black-Peg AB Game with `p = 2` pegs and `c ≥ 2`
colors under standard Lean axioms.

For `c ≥ 2`, writing `c = 3s + t` with `s = (c - 2) / 3` and `t = 2 + (c - 2) % 3 ∈ {2, 3, 4}`, the
strategy `strategyTwoPegs c` begins with a base block for `t ∈ {2, 3, 4}` colors and appends `s`
color-shifted copies of the 4-question iterated block. It uses `k = ⌈4c / 3⌉₊ - 2` main questions
(forming a `(⌈4c / 3⌉₊ - 1)`-strategy when counting the final secret-revealing guess), determines
every secret uniquely, and achieves the minimum possible number of questions among all feasible
2-peg strategies.

## Main declarations

* `Papers.arxiv_2210_04652.baseTwoPegs2`, `Papers.arxiv_2210_04652.baseTwoPegs3`,
  `Papers.arxiv_2210_04652.baseTwoPegs4`, `Papers.arxiv_2210_04652.iterBlockTwoPegs`: explicit
  base strategies for `c = 2, 3, 4` and the 4-question iterated block.
* `Papers.arxiv_2210_04652.strategyTwoPegs`: canonical `(⌈4c / 3⌉₊ - 1)`-strategy for `p = 2` and
  all `c`.
* `Papers.arxiv_2210_04652.nodup_strategyTwoPegs`,
  `Papers.arxiv_2210_04652.ceil_four_mul_div_three`,
  `Papers.arxiv_2210_04652.length_strategyTwoPegs`,
  `Papers.arxiv_2210_04652.isKPlusOneStrategy_strategyTwoPegs`: duplicate-freeness and exact
  question count `⌈4c / 3⌉₊ - 2`.
* `Papers.arxiv_2210_04652.remark2a_mastermind_comparison`,
  `Papers.arxiv_2210_04652.remark2b_mastermind_comparison`: arithmetic comparison between
  `⌈4c / 3⌉₊ - 1` and the Static Black-Peg Mastermind bound `⌈(4c - 1) / 3⌉₊`.
* `Papers.arxiv_2210_04652.obs1a_mod_zero`, `Papers.arxiv_2210_04652.obs1b_mod_one`,
  `Papers.arxiv_2210_04652.obs1c_mod_two`: exact missing-color sets and `(a₁, a₂)`-question
  multiplicities for `c % 3 = 0, 1, 2`.
* `Papers.arxiv_2210_04652.isFeasible_strategyTwoPegs`: feasibility of `strategyTwoPegs c` for all
  `c ≥ 2`.
* `Papers.arxiv_2210_04652.lem1a_missingColors_card_le_one`,
  `Papers.arxiv_2210_04652.lem1b_not_areDisjoint_oneOne`,
  `Papers.arxiv_2210_04652.lem1c_three_oneOne_normal_form`,
  `Papers.arxiv_2210_04652.lem1d_three_oneOne_exists_full_peg`,
  `Papers.arxiv_2210_04652.lem1e_card_oneOne_le_three`: structural constraints on missing colors
  and `(1, 1)`-questions of arbitrary feasible 2-peg strategies.
* `Papers.arxiv_2210_04652.length_ge_of_isFeasible_twoPegs`,
  `Papers.arxiv_2210_04652.isOptimal_strategyTwoPegs`,
  `Papers.arxiv_2210_04652.strategyTwoPegs_feasible_and_optimal`,
  `Papers.arxiv_2210_04652.optimalStrategyNum_two`: universal lower bound, optimality, and closed
  formula `s(2, c) = ⌈4c / 3⌉₊ - 1` for `c ≥ 2`.

## Source correspondence

* Section 3, Subsection 3.1 (`\label{ssec-two-pegs-strat}`, lines 403–766):
  - Table 1 (`\label{tab234}`, `\label{tab234a}`–`\label{tab234c}`): `baseTwoPegs2`,
    `baseTwoPegs3`, `baseTwoPegs4`, `strategyTwoPegs_two`, `strategyTwoPegs_three`,
    `strategyTwoPegs_four`.
  - Iterative construction (lines 470–504): `iterBlockTwoPegs`, `baseStrategyTwoPegs`,
    `iterStrategyTwoPegs`, `strategyTwoPegs`, `nodup_strategyTwoPegs`, `length_strategyTwoPegs`,
    `isKPlusOneStrategy_strategyTwoPegs`.
  - Table 2 (`\label{tab2510}`, `\label{tab2a}`–`\label{tabb2f}`): `strategyTwoPegs_five`,
    `strategyTwoPegs_six`, `strategyTwoPegs_seven`, `strategyTwoPegs_eight`,
    `strategyTwoPegs_nine`, `strategyTwoPegs_ten`.
  - Theorem 1 (`\label{thp2}`, lines 757–763): `isOptimal_strategyTwoPegs`,
    `strategyTwoPegs_feasible_and_optimal`, `optimalStrategyNum_two`.
  - Remark 2 (lines 768–783): `remark2a_mastermind_comparison`, `remark2b_mastermind_comparison`.
* Section 3, Subsection 3.2 (`\label{ssec-two-pegs-feas}`, lines 787–910):
  - Observation 1 (`\label{obs1}`, parts (a)–(c), lines 793–825): `obs1a_mod_zero`,
    `obs1b_mod_one`, `obs1c_mod_two`.
  - Feasibility proof (lines 827–910): `isFeasible_strategyTwoPegs`.
* Section 3, Subsection 3.3 (`\label{ssec-two-pegs-opt}`, lines 912–1151):
  - Lemma 1 (`\label{lem1}`, `\label{item1a}`–`\label{item1e}`, lines 917–1033):
    `lem1a_missingColors_card_le_one`, `lem1b_not_areDisjoint_oneOne`,
    `lem1c_three_oneOne_normal_form`, `lem1d_three_oneOne_exists_full_peg`,
    `lem1e_card_oneOne_le_three`, `lem1e_not_four_le_card_oneOne`.
  - Optimality lower bound (lines 1035–1151): `onceColors_add_sub_oneOne_le_length`,
    `length_ge_of_isFeasible_twoPegs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04652

/-! ### Subsection 3.1: Construction of the `(⌈4c / 3⌉₊ - 1)`-Strategy and Tables 1–2 -/

/-- Base strategy `[(0 | 1)]` for `p = 2` pegs and `c = 2` colors (`k = 1`). -/
@[expose] def baseTwoPegs2 : Strategy 2 2 :=
  [codeword2 0 1 (by decide)]

/-- Base strategy `[(0 | 1), (2 | 0)]` for `p = 2` pegs and `c = 3` colors (`k = 2`). -/
@[expose] def baseTwoPegs3 : Strategy 2 3 :=
  [codeword2 0 1 (by decide), codeword2 2 0 (by decide)]

/-- Base strategy `[(0 | 2), (2 | 0), (1 | 2), (2 | 1)]` for `p = 2` pegs and `c = 4` colors
(`k = 4`). -/
@[expose] def baseTwoPegs4 : Strategy 2 4 :=
  [codeword2 0 2 (by decide), codeword2 2 0 (by decide),
   codeword2 1 2 (by decide), codeword2 2 1 (by decide)]

/-- The 4-question iterated block `[(0 | 2), (2 | 0), (1 | 2), (2 | 1)]` on colors `{0, 1, 2}`. -/
@[expose] def iterBlockTwoPegs : Strategy 2 3 :=
  [codeword2 0 2 (by decide), codeword2 2 0 (by decide),
   codeword2 1 2 (by decide), codeword2 2 1 (by decide)]

private lemma castLECodeword_codeword2 {c c' : ℕ} (h : c ≤ c') (a b : Fin c) (hab : a ≠ b)
    (hab' : (⟨a.1, by omega⟩ : Fin c') ≠ ⟨b.1, by omega⟩ := by
      intro heq; apply hab; ext; simpa using congrArg Fin.val heq) :
    castLECodeword h (codeword2 a b hab) =
      codeword2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab' := by
  apply codeword2_ext <;> simp [Fin.ext_iff]

private lemma shiftCodeword_codeword2 {c sh c' : ℕ} (h : c + sh ≤ c') (a b : Fin c) (hab : a ≠ b)
    (hab' : (⟨a.1 + sh, by omega⟩ : Fin c') ≠ ⟨b.1 + sh, by omega⟩ := by
      intro heq; apply hab; ext; have hv := congrArg Fin.val heq; dsimp at hv; omega) :
    shiftCodeword sh c' h (codeword2 a b hab) =
      codeword2 ⟨a.1 + sh, by omega⟩ ⟨b.1 + sh, by omega⟩ hab' := by
  apply codeword2_ext <;> simp

/-- The `c = 4` base strategy equals `iterBlockTwoPegs` embedded from `Fin 3` into `Fin 4`. -/
lemma baseTwoPegs4_eq_map_iterBlockTwoPegs :
    baseTwoPegs4 = iterBlockTwoPegs.map (castLECodeword (by omega)) := by
  simp [baseTwoPegs4, iterBlockTwoPegs, castLECodeword_codeword2]

/-- A single 4-question iterated block shifted to colors `{sh, sh + 1, sh + 2}` inside `Fin c`. -/
@[expose] def iterBlockAt (c sh : ℕ) (h : 3 + sh ≤ c) : Strategy 2 c :=
  iterBlockTwoPegs.map (shiftCodeword sh c h)

lemma iterBlockAt_eq {c sh : ℕ} (h : 3 + sh ≤ c) :
    iterBlockAt c sh h =
      [codeword2 ⟨sh, by omega⟩ ⟨sh + 2, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨sh + 2, by omega⟩ ⟨sh, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨sh + 1, by omega⟩ ⟨sh + 2, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨sh + 2, by omega⟩ ⟨sh + 1, by omega⟩ (by simp [Fin.ext_iff])] := by
  simp [iterBlockAt, iterBlockTwoPegs, shiftCodeword_codeword2, add_comm]

@[simp] lemma length_iterBlockAt {c sh : ℕ} (h : 3 + sh ≤ c) :
    (iterBlockAt c sh h).length = 4 := by
  simp [iterBlockAt, iterBlockTwoPegs]

/-- Base block of questions for `p = 2` pegs and `c` colors, selecting `baseTwoPegs2`,
`baseTwoPegs3`, or `baseTwoPegs4` according to `t = 2 + (c - 2) % 3 ∈ {2, 3, 4}` when `2 ≤ c`. -/
@[expose] def baseStrategyTwoPegs (c : ℕ) : Strategy 2 c :=
  if hc : 2 ≤ c then
    if _ : (c - 2) % 3 = 0 then
      baseTwoPegs2.map (castLECodeword hc)
    else if _ : (c - 2) % 3 = 1 then
      baseTwoPegs3.map (castLECodeword (by omega))
    else
      baseTwoPegs4.map (castLECodeword (by omega))
  else []

/-- Iterated questions for `p = 2` pegs and `c` colors: `(c - 2) / 3` copies of `iterBlockTwoPegs`
shifted by `(2 + (c - 2) % 3) + 3 * l` for `l = 0, ..., (c - 2) / 3 - 1` when `2 ≤ c`. -/
@[expose] def iterStrategyTwoPegs (c : ℕ) : Strategy 2 c :=
  if hc : 2 ≤ c then
    (List.finRange ((c - 2) / 3)).flatMap fun l ↦
      iterBlockAt c (2 + (c - 2) % 3 + 3 * l.1) (by have := l.isLt; omega)
  else []

/-- The canonical `(⌈4c / 3⌉₊ - 1)`-strategy for `p = 2` pegs and `c` colors, formed by appending
the iterated blocks `iterStrategyTwoPegs c` to `baseStrategyTwoPegs c`. -/
@[expose] def strategyTwoPegs (c : ℕ) : Strategy 2 c :=
  baseStrategyTwoPegs c ++ iterStrategyTwoPegs c

lemma strategyTwoPegs_def (c : ℕ) :
    strategyTwoPegs c = baseStrategyTwoPegs c ++ iterStrategyTwoPegs c := rfl

-- Concrete verification against Table 1 (`c = 2, 3, 4`) and Table 2 (`c = 5, ..., 10`).

/-- For `c = 2`, `strategyTwoPegs 2` equals `baseTwoPegs2`. -/
theorem strategyTwoPegs_two : strategyTwoPegs 2 = baseTwoPegs2 := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs2,
    castLECodeword_codeword2]

/-- For `c = 3`, `strategyTwoPegs 3` equals `baseTwoPegs3`. -/
theorem strategyTwoPegs_three : strategyTwoPegs 3 = baseTwoPegs3 := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs3,
    castLECodeword_codeword2]

/-- For `c = 4`, `strategyTwoPegs 4` equals `baseTwoPegs4`. -/
theorem strategyTwoPegs_four : strategyTwoPegs 4 = baseTwoPegs4 := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs4,
    castLECodeword_codeword2]

/-- Explicit 5-question strategy `strategyTwoPegs 5` (`c = 5`, `k = 5`, 0-indexed colors). -/
theorem strategyTwoPegs_five :
    strategyTwoPegs 5 =
      [codeword2 0 1 (by decide),
       codeword2 2 4 (by decide), codeword2 4 2 (by decide),
       codeword2 3 4 (by decide), codeword2 4 3 (by decide)] := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs2,
    List.finRange_succ, castLECodeword_codeword2, iterBlockAt_eq]

/-- Explicit 6-question strategy `strategyTwoPegs 6` (`c = 6`, `k = 6`, 0-indexed colors). -/
theorem strategyTwoPegs_six :
    strategyTwoPegs 6 =
      [codeword2 0 1 (by decide), codeword2 2 0 (by decide),
       codeword2 3 5 (by decide), codeword2 5 3 (by decide),
       codeword2 4 5 (by decide), codeword2 5 4 (by decide)] := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs3,
    List.finRange_succ, castLECodeword_codeword2, iterBlockAt_eq]

/-- Explicit 8-question strategy `strategyTwoPegs 7` (`c = 7`, `k = 8`, 0-indexed colors). -/
theorem strategyTwoPegs_seven :
    strategyTwoPegs 7 =
      [codeword2 0 2 (by decide), codeword2 2 0 (by decide),
       codeword2 1 2 (by decide), codeword2 2 1 (by decide),
       codeword2 4 6 (by decide), codeword2 6 4 (by decide),
       codeword2 5 6 (by decide), codeword2 6 5 (by decide)] := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs4,
    List.finRange_succ, castLECodeword_codeword2, iterBlockAt_eq]

/-- Explicit 9-question strategy `strategyTwoPegs 8` (`c = 8`, `k = 9`, 0-indexed colors). -/
theorem strategyTwoPegs_eight :
    strategyTwoPegs 8 =
      [codeword2 0 1 (by decide),
       codeword2 2 4 (by decide), codeword2 4 2 (by decide),
       codeword2 3 4 (by decide), codeword2 4 3 (by decide),
       codeword2 5 7 (by decide), codeword2 7 5 (by decide),
       codeword2 6 7 (by decide), codeword2 7 6 (by decide)] := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs2,
    List.finRange_succ, castLECodeword_codeword2, iterBlockAt_eq]

/-- Explicit 10-question strategy `strategyTwoPegs 9` (`c = 9`, `k = 10`, 0-indexed colors). -/
theorem strategyTwoPegs_nine :
    strategyTwoPegs 9 =
      [codeword2 0 1 (by decide), codeword2 2 0 (by decide),
       codeword2 3 5 (by decide), codeword2 5 3 (by decide),
       codeword2 4 5 (by decide), codeword2 5 4 (by decide),
       codeword2 6 8 (by decide), codeword2 8 6 (by decide),
       codeword2 7 8 (by decide), codeword2 8 7 (by decide)] := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs3,
    List.finRange_succ, castLECodeword_codeword2, iterBlockAt_eq]

/-- Explicit 12-question strategy `strategyTwoPegs 10` (`c = 10`, `k = 12`, 0-indexed colors). -/
theorem strategyTwoPegs_ten :
    strategyTwoPegs 10 =
      [codeword2 0 2 (by decide), codeword2 2 0 (by decide),
       codeword2 1 2 (by decide), codeword2 2 1 (by decide),
       codeword2 4 6 (by decide), codeword2 6 4 (by decide),
       codeword2 5 6 (by decide), codeword2 6 5 (by decide),
       codeword2 7 9 (by decide), codeword2 9 7 (by decide),
       codeword2 8 9 (by decide), codeword2 9 8 (by decide)] := by
  simp [strategyTwoPegs, baseStrategyTwoPegs, iterStrategyTwoPegs, baseTwoPegs4,
    List.finRange_succ, castLECodeword_codeword2, iterBlockAt_eq]

/-! #### Duplicate-Freeness, Rational Ceiling Formula, Strategy Length, and Remark 2 -/

private lemma nodup_iterBlockTwoPegs : iterBlockTwoPegs.Nodup := by
  simp [iterBlockTwoPegs]

private lemma nodup_baseStrategyTwoPegs (c : ℕ) : (baseStrategyTwoPegs c).Nodup := by
  unfold baseStrategyTwoPegs
  split_ifs
  · exact (by simp [baseTwoPegs2] : baseTwoPegs2.Nodup).map (castLECodeword_injective _)
  · exact (by simp [baseTwoPegs3] : baseTwoPegs3.Nodup).map (castLECodeword_injective _)
  · rw [baseTwoPegs4_eq_map_iterBlockTwoPegs, List.map_map]
    exact nodup_iterBlockTwoPegs.map
      ((castLECodeword_injective _).comp (castLECodeword_injective _))
  · exact List.nodup_nil

private lemma peg_bounds_of_mem_iterBlockAt {c sh : ℕ} {h : 3 + sh ≤ c} {q : Codeword 2 c}
    (hq : q ∈ iterBlockAt c sh h) (i : Fin 2) : sh ≤ (q i).1 ∧ (q i).1 < sh + 3 := by
  rw [iterBlockAt_eq] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  revert i
  rw [Fin.forall_fin_two]
  rcases hq with rfl | rfl | rfl | rfl <;> simp only [codeword2_zero, codeword2_one] <;> omega

private lemma peg_lt_base_of_mem_baseStrategyTwoPegs {c : ℕ} (hc : 2 ≤ c) {q : Codeword 2 c}
    (hq : q ∈ baseStrategyTwoPegs c) (i : Fin 2) : (q i).1 < 2 + (c - 2) % 3 := by
  unfold baseStrategyTwoPegs at hq
  simp only [hc, ↓reduceDIte] at hq
  revert i
  rw [Fin.forall_fin_two]
  split_ifs at hq with h0 h1
  · simp only [baseTwoPegs2, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    subst hq
    simp only [castLECodeword_val, codeword2_zero, codeword2_one]
    exact ⟨by omega, by omega⟩
  · simp only [baseTwoPegs3, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl <;> simp only [castLECodeword_val] <;> omega
  · simp only [baseTwoPegs4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp only [castLECodeword_val] <;> omega

private lemma nodup_iterStrategyTwoPegs (c : ℕ) : (iterStrategyTwoPegs c).Nodup := by
  unfold iterStrategyTwoPegs
  split_ifs with hc
  · rw [List.nodup_flatMap]
    refine ⟨fun l _ ↦ nodup_iterBlockTwoPegs.map (shiftCodeword_injective _ _ _), ?_⟩
    apply (List.nodup_finRange _).pairwise_of_forall_ne
    intro l₁ _ l₂ _ hne q hq₁ hq₂
    have hb₁ := peg_bounds_of_mem_iterBlockAt hq₁ 0
    have hb₂ := peg_bounds_of_mem_iterBlockAt hq₂ 0
    have hne_val : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne hne
    omega
  · exact List.nodup_nil

/-- All questions in `strategyTwoPegs c` are pairwise distinct for `c ≥ 2`. -/
theorem nodup_strategyTwoPegs {c : ℕ} (hc : 2 ≤ c) : (strategyTwoPegs c).Nodup := by
  rw [strategyTwoPegs_def, List.nodup_append]
  refine ⟨nodup_baseStrategyTwoPegs c, nodup_iterStrategyTwoPegs c, ?_⟩
  intro q₁ hq₁ q₂ hq₂ heq
  subst heq
  have hb := peg_lt_base_of_mem_baseStrategyTwoPegs hc hq₁ 0
  unfold iterStrategyTwoPegs at hq₂
  simp only [hc, ↓reduceDIte, List.mem_flatMap] at hq₂
  obtain ⟨l, _, hl⟩ := hq₂
  have hi := peg_bounds_of_mem_iterBlockAt hl 0
  omega

/-- Closed natural-arithmetic formula for the rational ceiling `⌈4c / 3⌉₊`. -/
lemma ceil_four_mul_div_three (c : ℕ) : ⌈(4 * (c : ℚ)) / 3⌉₊ = (4 * c + 2) / 3 := by
  rcases eq_or_ne c 0 with rfl | hc
  · norm_num
  · set m := (4 * c + 2) / 3
    have hm_ne : m ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hm_ne]
    have hlo : 3 * (m - 1) < 4 * c := by omega
    have hhi : 4 * c ≤ 3 * m := by omega
    have hlo_q : (3 : ℚ) * ((m - 1 : ℕ) : ℚ) < 4 * (c : ℚ) := by exact_mod_cast hlo
    have hhi_q : 4 * (c : ℚ) ≤ (3 : ℚ) * (m : ℚ) := by exact_mod_cast hhi
    constructor <;> linarith

private lemma length_iterStrategyTwoPegs {c : ℕ} (hc : 2 ≤ c) :
    (iterStrategyTwoPegs c).length = 4 * ((c - 2) / 3) := by
  unfold iterStrategyTwoPegs
  simp only [hc, ↓reduceDIte, List.length_flatMap, length_iterBlockAt, List.map_const',
    List.length_finRange, List.sum_replicate, smul_eq_mul]
  omega

/-- For `c ≥ 2`, `strategyTwoPegs c` consists of `⌈4c / 3⌉₊ - 2` main questions. -/
theorem length_strategyTwoPegs {c : ℕ} (hc : 2 ≤ c) :
    (strategyTwoPegs c).length = ⌈(4 * (c : ℚ)) / 3⌉₊ - 2 := by
  rw [strategyTwoPegs_def, List.length_append, length_iterStrategyTwoPegs hc,
    ceil_four_mul_div_three]
  unfold baseStrategyTwoPegs
  simp only [hc, ↓reduceDIte]
  split_ifs with h0 h1
  · simp [baseTwoPegs2]; omega
  · simp [baseTwoPegs3]; omega
  · simp [baseTwoPegs4]; omega

/-- For `c ≥ 2`, `strategyTwoPegs c` is a `(⌈4c / 3⌉₊ - 1)`-strategy (having `⌈4c / 3⌉₊ - 2` main
questions plus `1` final secret-revealing guess). -/
theorem isKPlusOneStrategy_strategyTwoPegs {c : ℕ} (hc : 2 ≤ c) :
    IsKPlusOneStrategy (⌈(4 * (c : ℚ)) / 3⌉₊ - 2) (strategyTwoPegs c) :=
  (isKPlusOneStrategy_iff).mpr (length_strategyTwoPegs hc)

private lemma ceil_four_mul_sub_one_div_three {c : ℕ} (hc : 1 ≤ c) :
    ⌈(4 * (c : ℚ) - 1) / 3⌉₊ = (4 * c + 1) / 3 := by
  set m := (4 * c + 1) / 3
  have hm_ne : m ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hm_ne]
  have hlo : 3 * (m - 1) < 4 * c - 1 := by omega
  have hhi : 4 * c - 1 ≤ 3 * m := by omega
  have hlo_q : (3 : ℚ) * ((m - 1 : ℕ) : ℚ) < (4 * c - 1 : ℕ) := by exact_mod_cast hlo
  have hhi_q : ((4 * c - 1 : ℕ) : ℚ) ≤ (3 : ℚ) * (m : ℚ) := by exact_mod_cast hhi
  have hcast : ((4 * c - 1 : ℕ) : ℚ) = 4 * (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hcast] at hlo_q hhi_q
  constructor <;> linarith

-- Remark 2 (lines 768–783): comparison with Static Black-Peg Mastermind (`⌈(4c - 1) / 3⌉₊`).

/-- For `c ≥ 2` with `c % 3 = 0` or `c % 3 = 2`, the 2-peg AB-game strategy number `⌈4c / 3⌉₊ - 1`
is strictly one less than the 2-peg Mastermind strategy number `⌈(4c - 1) / 3⌉₊`. -/
theorem remark2a_mastermind_comparison {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 0 ∨ c % 3 = 2) :
    (⌈(4 * (c : ℚ)) / 3⌉₊ - 1) + 1 = ⌈(4 * (c : ℚ) - 1) / 3⌉₊ := by
  rw [ceil_four_mul_div_three, ceil_four_mul_sub_one_div_three (by omega)]
  omega

/-- For `c ≥ 2` with `c % 3 = 1`, the 2-peg AB-game strategy number `⌈4c / 3⌉₊ - 1` equals the
2-peg Mastermind strategy number `⌈(4c - 1) / 3⌉₊`. -/
theorem remark2b_mastermind_comparison {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 1) :
    ⌈(4 * (c : ℚ)) / 3⌉₊ - 1 = ⌈(4 * (c : ℚ) - 1) / 3⌉₊ := by
  rw [ceil_four_mul_div_three, ceil_four_mul_sub_one_div_three (by omega)]
  omega

/-! ### Subsection 3.2: Multiplicity Analysis (Observation 1) and Feasibility -/

/-- Peg-multiplicity specification `(1, 1)` for `2`-peg strategies. -/
@[expose] def specOneOne : Fin 2 → PegSpec
  | 0 => .exact 1
  | 1 => .exact 1

@[simp] lemma specOneOne_zero : specOneOne 0 = .exact 1 := rfl

@[simp] lemma specOneOne_one : specOneOne 1 = .exact 1 := rfl

/-- Exact peg-multiplicity tuple `(a₀, a₁)` for `2`-peg strategies. -/
@[expose] def mulPair (a₀ a₁ : ℕ) : Fin 2 → ℕ
  | 0 => a₀
  | 1 => a₁

@[simp] lemma mulPair_zero (a₀ a₁ : ℕ) : mulPair a₀ a₁ 0 = a₀ := rfl

@[simp] lemma mulPair_one (a₀ a₁ : ℕ) : mulPair a₀ a₁ 1 = a₁ := rfl

lemma isExactQuestion_two_iff {c : ℕ} {S : Strategy 2 c} {a₀ a₁ : ℕ} {q : Codeword 2 c} :
    IsExactQuestion S (mulPair a₀ a₁) q ↔
      q ∈ S ∧ pegColorCount S 0 (q 0) = a₀ ∧ pegColorCount S 1 (q 1) = a₁ := by
  rw [isExactQuestion_iff, Fin.forall_fin_two]
  simp

lemma mem_typedQuestions_specOneOne_iff {c : ℕ} {S : Strategy 2 c} {q : Codeword 2 c} :
    q ∈ typedQuestions S specOneOne ↔ IsExactQuestion S (mulPair 1 1) q := by
  rw [mem_typedQuestions_iff, isTypedQuestion_iff, isExactQuestion_two_iff, Fin.forall_fin_two]
  simp

private lemma list_sum_map_eq_single {α : Type*} {L : List α} (hnd : L.Nodup)
    {x : α} (hx : x ∈ L) (g : α → ℕ) (h0 : ∀ y ∈ L, y ≠ x → g y = 0) :
    (L.map g).sum = g x := by
  classical
  induction L with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    by_cases hax : a = x
    · subst hax
      have htl0 : (tl.map g).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
        exact h0 y (List.mem_cons_of_mem a hy) (fun hyx ↦ hnd.1 (hyx ▸ hy))
      rw [htl0, add_zero]
    · obtain rfl | hxtl := List.mem_cons.mp hx
      · exact (hax rfl).elim
      · rw [h0 a List.mem_cons_self hax, zero_add]
        exact ih hnd.2 hxtl fun y hy hne ↦ h0 y (List.mem_cons_of_mem a hy) hne

private lemma pegColorCount_flatMap {p c : ℕ} {α : Type*} (L : List α) (f : α → Strategy p c)
    (i : Fin p) (col : Fin c) :
    pegColorCount (L.flatMap f) i col = (L.map fun x ↦ pegColorCount (f x) i col).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]

private lemma pegColorCount_iterBlockAt {c sh : ℕ} (h : 3 + sh ≤ c) (i : Fin 2) (col : Fin c) :
    pegColorCount (iterBlockAt c sh h) i col =
      if col.1 = sh ∨ col.1 = sh + 1 then 1 else if col.1 = sh + 2 then 2 else 0 := by
  rw [iterBlockAt_eq]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp only [pegColorCount_cons, pegColorCount_nil, codeword2_zero, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [pegColorCount_cons, pegColorCount_nil, codeword2_one, Fin.ext_iff]
    split_ifs <;> omega

private lemma pegColorCount_iterStrategyTwoPegs {c : ℕ} (hc : 2 ≤ c) (i : Fin 2) (col : Fin c) :
    pegColorCount (iterStrategyTwoPegs c) i col =
      if col.1 < 2 + (c - 2) % 3 then 0
      else if (col.1 - (2 + (c - 2) % 3)) % 3 = 2 then 2
      else 1 := by
  set t := 2 + (c - 2) % 3
  set s := (c - 2) / 3
  unfold iterStrategyTwoPegs
  simp only [hc, ↓reduceDIte, pegColorCount_flatMap]
  split_ifs with hlt hmod
  · apply List.sum_eq_zero
    intro v hv
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    rw [pegColorCount_iterBlockAt]
    split_ifs <;> omega
  · let l₀ : Fin s := ⟨(col.1 - t) / 3, by have := col.isLt; omega⟩
    rw [list_sum_map_eq_single (List.nodup_finRange s) (List.mem_finRange l₀)]
    · rw [pegColorCount_iterBlockAt]
      have hl₀ : l₀.1 = (col.1 - t) / 3 := rfl
      split_ifs <;> omega
    · intro l _ hne
      rw [pegColorCount_iterBlockAt]
      have hne_val : l.1 ≠ (col.1 - t) / 3 := Fin.val_ne_of_ne hne
      split_ifs <;> omega
  · let l₀ : Fin s := ⟨(col.1 - t) / 3, by have := col.isLt; omega⟩
    rw [list_sum_map_eq_single (List.nodup_finRange s) (List.mem_finRange l₀)]
    · rw [pegColorCount_iterBlockAt]
      have hl₀ : l₀.1 = (col.1 - t) / 3 := rfl
      split_ifs <;> omega
    · intro l _ hne
      rw [pegColorCount_iterBlockAt]
      have hne_val : l.1 ≠ (col.1 - t) / 3 := Fin.val_ne_of_ne hne
      split_ifs <;> omega

private lemma pegColorCount_baseStrategyTwoPegs_eq_zero_of_ge {c : ℕ} (hc : 2 ≤ c) (i : Fin 2)
    {col : Fin c} (hge : 2 + (c - 2) % 3 ≤ col.1) :
    pegColorCount (baseStrategyTwoPegs c) i col = 0 := by
  rw [pegColorCount_eq_zero_iff]
  intro q hq heq
  have hlt := peg_lt_base_of_mem_baseStrategyTwoPegs hc hq i
  rw [heq] at hlt
  omega

private lemma isExactQuestion_of_mem_iterStrategyTwoPegs {c : ℕ} (hc : 2 ≤ c) {q : Codeword 2 c}
    (hq : q ∈ iterStrategyTwoPegs c) :
    IsExactQuestion (strategyTwoPegs c) (mulPair 1 2) q ∨
      IsExactQuestion (strategyTwoPegs c) (mulPair 2 1) q := by
  have hmem : q ∈ strategyTwoPegs c := by
    rw [strategyTwoPegs_def]
    exact List.mem_append_right _ hq
  unfold iterStrategyTwoPegs at hq
  simp only [hc, ↓reduceDIte, List.mem_flatMap] at hq
  obtain ⟨l, _, hl⟩ := hq
  rw [iterBlockAt_eq] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  have hcount : ∀ i : Fin 2, ∀ col : Fin c, 2 + (c - 2) % 3 ≤ col.1 →
      pegColorCount (strategyTwoPegs c) i col =
        if (col.1 - (2 + (c - 2) % 3)) % 3 = 2 then 2 else 1 := by
    intro i col hge
    rw [strategyTwoPegs_def, pegColorCount_append,
      pegColorCount_baseStrategyTwoPegs_eq_zero_of_ge hc i hge, zero_add,
      pegColorCount_iterStrategyTwoPegs hc]
    split_ifs <;> omega
  rcases hl with rfl | rfl | rfl | rfl
  · left
    rw [isExactQuestion_two_iff]
    refine ⟨hmem, ?_, ?_⟩
    · rw [codeword2_zero, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
    · rw [codeword2_one, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
  · right
    rw [isExactQuestion_two_iff]
    refine ⟨hmem, ?_, ?_⟩
    · rw [codeword2_zero, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
    · rw [codeword2_one, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
  · left
    rw [isExactQuestion_two_iff]
    refine ⟨hmem, ?_, ?_⟩
    · rw [codeword2_zero, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
    · rw [codeword2_one, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
  · right
    rw [isExactQuestion_two_iff]
    refine ⟨hmem, ?_, ?_⟩
    · rw [codeword2_zero, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega
    · rw [codeword2_one, hcount _ _ (by dsimp; omega)]; dsimp; split_ifs <;> omega

private lemma baseStrategyTwoPegs_mod_zero {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 0) :
    baseStrategyTwoPegs c =
      [codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])] := by
  unfold baseStrategyTwoPegs
  split_ifs
  · omega
  · simp [baseTwoPegs3, castLECodeword_codeword2]
  · omega

private lemma baseStrategyTwoPegs_mod_one {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 1) :
    baseStrategyTwoPegs c =
      [codeword2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]),
       codeword2 ⟨2, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])] := by
  unfold baseStrategyTwoPegs
  split_ifs
  · omega
  · omega
  · simp [baseTwoPegs4, castLECodeword_codeword2]

private lemma baseStrategyTwoPegs_mod_two {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 2) :
    baseStrategyTwoPegs c =
      [codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])] := by
  unfold baseStrategyTwoPegs
  split_ifs
  · simp [baseTwoPegs2, castLECodeword_codeword2]
  · omega
  · omega

private lemma pegColorCount_iterStrategyTwoPegs_eq_zero_iff {c : ℕ} (hc : 2 ≤ c) (i : Fin 2)
    (col : Fin c) :
    pegColorCount (iterStrategyTwoPegs c) i col = 0 ↔ col.1 < 2 + (c - 2) % 3 := by
  rw [pegColorCount_iterStrategyTwoPegs hc]
  split_ifs with hlt
  · exact iff_of_true rfl hlt
  · exact iff_of_false (by decide) hlt
  · exact iff_of_false (by decide) hlt

-- Observation 1(a) (`c % 3 = 0`): missing colors and exact question multiplicities.

/-- When `2 ≤ c` and `c % 3 = 0`, only color `1` (paper color `2`) is missing on peg `0`, and only
color `2` (paper color `3`) is missing on peg `1`. -/
theorem missingColors_strategyTwoPegs_mod_zero {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 0) :
    missingColors (strategyTwoPegs c) 0 = {⟨1, by omega⟩} ∧
      missingColors (strategyTwoPegs c) 1 = {⟨2, by omega⟩} := by
  have ht : 2 + (c - 2) % 3 = 3 := by omega
  constructor
  · ext col
    rw [mem_missingColors_iff, Finset.mem_singleton, strategyTwoPegs_def, pegColorCount_append,
      Nat.add_eq_zero_iff, pegColorCount_iterStrategyTwoPegs_eq_zero_iff hc, ht,
      pegColorCount_eq_zero_iff, baseStrategyTwoPegs_mod_zero hc hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      codeword2_zero, ne_eq, Fin.ext_iff]
    refine ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun h ↦ by rw [h]; decide⟩
    rcases (by omega : col.1 = 0 ∨ col.1 = 1 ∨ col.1 = 2) with h | h | h <;> simp_all
  · ext col
    rw [mem_missingColors_iff, Finset.mem_singleton, strategyTwoPegs_def, pegColorCount_append,
      Nat.add_eq_zero_iff, pegColorCount_iterStrategyTwoPegs_eq_zero_iff hc, ht,
      pegColorCount_eq_zero_iff, baseStrategyTwoPegs_mod_zero hc hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      codeword2_one, ne_eq, Fin.ext_iff]
    refine ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun h ↦ by rw [h]; decide⟩
    rcases (by omega : col.1 = 0 ∨ col.1 = 1 ∨ col.1 = 2) with h | h | h <;> simp_all

/-- When `2 ≤ c` and `c % 3 = 0`, the first two questions `(0 | 1)` and `(2 | 0)` of
`strategyTwoPegs c` are `(1, 1)`-questions, all remaining questions are `(1, 2)`- or
`(2, 1)`-questions, only color `1` is missing on peg `0`, and only color `2` is missing on peg `1`.
-/
theorem obs1a_mod_zero {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 0) :
    let q₁ : Codeword 2 c := codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    let q₂ : Codeword 2 c := codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
    strategyTwoPegs c = q₁ :: q₂ :: iterStrategyTwoPegs c ∧
      IsExactQuestion (strategyTwoPegs c) (mulPair 1 1) q₁ ∧
      IsExactQuestion (strategyTwoPegs c) (mulPair 1 1) q₂ ∧
      (∀ q ∈ iterStrategyTwoPegs c,
        IsExactQuestion (strategyTwoPegs c) (mulPair 1 2) q ∨
          IsExactQuestion (strategyTwoPegs c) (mulPair 2 1) q) ∧
      missingColors (strategyTwoPegs c) 0 = {⟨1, by omega⟩} ∧
      missingColors (strategyTwoPegs c) 1 = {⟨2, by omega⟩} := by
  intro q₁ q₂
  have hhead : strategyTwoPegs c = q₁ :: q₂ :: iterStrategyTwoPegs c := by
    rw [strategyTwoPegs_def, baseStrategyTwoPegs_mod_zero hc hmod]; rfl
  have ht : 2 + (c - 2) % 3 = 3 := by omega
  have hmiss := missingColors_strategyTwoPegs_mod_zero hc hmod
  refine ⟨hhead, ?_, ?_, fun _ hq ↦ isExactQuestion_of_mem_iterStrategyTwoPegs hc hq,
    hmiss.1, hmiss.2⟩
  · rw [isExactQuestion_two_iff]
    refine ⟨by simp [hhead], ?_, ?_⟩ <;>
      simp [hhead, q₁, q₂, pegColorCount_iterStrategyTwoPegs hc, ht, Fin.ext_iff]
  · rw [isExactQuestion_two_iff]
    refine ⟨by simp [hhead], ?_, ?_⟩ <;>
      simp [hhead, q₁, q₂, pegColorCount_iterStrategyTwoPegs hc, ht, Fin.ext_iff]

-- Observation 1(b) (`c % 3 = 1`): missing colors and exact question multiplicities.

/-- When `2 ≤ c` and `c % 3 = 1`, only color `3` (paper color `4`) is missing on both peg `0` and
peg `1`. -/
theorem missingColors_strategyTwoPegs_mod_one {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 1) :
    missingColors (strategyTwoPegs c) 0 = {⟨3, by omega⟩} ∧
      missingColors (strategyTwoPegs c) 1 = {⟨3, by omega⟩} := by
  have ht : 2 + (c - 2) % 3 = 4 := by omega
  constructor
  · ext col
    rw [mem_missingColors_iff, Finset.mem_singleton, strategyTwoPegs_def, pegColorCount_append,
      Nat.add_eq_zero_iff, pegColorCount_iterStrategyTwoPegs_eq_zero_iff hc, ht,
      pegColorCount_eq_zero_iff, baseStrategyTwoPegs_mod_one hc hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      codeword2_zero, ne_eq, Fin.ext_iff]
    refine ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun h ↦ by rw [h]; decide⟩
    rcases (by omega : col.1 = 0 ∨ col.1 = 1 ∨ col.1 = 2 ∨ col.1 = 3) with h | h | h | h <;>
      simp_all
  · ext col
    rw [mem_missingColors_iff, Finset.mem_singleton, strategyTwoPegs_def, pegColorCount_append,
      Nat.add_eq_zero_iff, pegColorCount_iterStrategyTwoPegs_eq_zero_iff hc, ht,
      pegColorCount_eq_zero_iff, baseStrategyTwoPegs_mod_one hc hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      codeword2_one, ne_eq, Fin.ext_iff]
    refine ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun h ↦ by rw [h]; decide⟩
    rcases (by omega : col.1 = 0 ∨ col.1 = 1 ∨ col.1 = 2 ∨ col.1 = 3) with h | h | h | h <;>
      simp_all

/-- When `2 ≤ c` and `c % 3 = 1`, every question in `strategyTwoPegs c` is a `(1, 2)`- or
`(2, 1)`-question (so there are no `(1, 1)`-questions), and only color `3` is missing on each peg.
-/
theorem obs1b_mod_one {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 1) :
    (∀ q ∈ strategyTwoPegs c,
      IsExactQuestion (strategyTwoPegs c) (mulPair 1 2) q ∨
        IsExactQuestion (strategyTwoPegs c) (mulPair 2 1) q) ∧
      typedQuestions (strategyTwoPegs c) specOneOne = ∅ ∧
      missingColors (strategyTwoPegs c) 0 = {⟨3, by omega⟩} ∧
      missingColors (strategyTwoPegs c) 1 = {⟨3, by omega⟩} := by
  have ht : 2 + (c - 2) % 3 = 4 := by omega
  have hmiss := missingColors_strategyTwoPegs_mod_one hc hmod
  have hall : ∀ q ∈ strategyTwoPegs c,
      IsExactQuestion (strategyTwoPegs c) (mulPair 1 2) q ∨
        IsExactQuestion (strategyTwoPegs c) (mulPair 2 1) q := by
    intro q hq
    rw [strategyTwoPegs_def, List.mem_append] at hq
    rcases hq with hbase | hiter
    · have hmem : q ∈ strategyTwoPegs c := by
        rw [strategyTwoPegs_def]; exact List.mem_append_left _ hbase
      rw [baseStrategyTwoPegs_mod_one hc hmod] at hbase
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
      rcases hbase with rfl | rfl | rfl | rfl
      · refine Or.inl (isExactQuestion_two_iff.mpr ⟨hmem, ?_, ?_⟩) <;>
          simp [strategyTwoPegs_def, baseStrategyTwoPegs_mod_one hc hmod,
            pegColorCount_iterStrategyTwoPegs hc, ht, Fin.ext_iff]
      · refine Or.inr (isExactQuestion_two_iff.mpr ⟨hmem, ?_, ?_⟩) <;>
          simp [strategyTwoPegs_def, baseStrategyTwoPegs_mod_one hc hmod,
            pegColorCount_iterStrategyTwoPegs hc, ht, Fin.ext_iff]
      · refine Or.inl (isExactQuestion_two_iff.mpr ⟨hmem, ?_, ?_⟩) <;>
          simp [strategyTwoPegs_def, baseStrategyTwoPegs_mod_one hc hmod,
            pegColorCount_iterStrategyTwoPegs hc, ht, Fin.ext_iff]
      · refine Or.inr (isExactQuestion_two_iff.mpr ⟨hmem, ?_, ?_⟩) <;>
          simp [strategyTwoPegs_def, baseStrategyTwoPegs_mod_one hc hmod,
            pegColorCount_iterStrategyTwoPegs hc, ht, Fin.ext_iff]
    · exact isExactQuestion_of_mem_iterStrategyTwoPegs hc hiter
  refine ⟨hall, Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_, hmiss.1, hmiss.2⟩
  rw [mem_typedQuestions_specOneOne_iff, isExactQuestion_two_iff] at hq
  rcases hall q hq.1 with h12 | h21 <;> rw [isExactQuestion_two_iff] at * <;> omega

-- Observation 1(c) (`c % 3 = 2`): missing colors and exact question multiplicities.

/-- When `2 ≤ c` and `c % 3 = 2`, only color `1` (paper color `2`) is missing on peg `0`, and only
color `0` (paper color `1`) is missing on peg `1`. -/
theorem missingColors_strategyTwoPegs_mod_two {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 2) :
    missingColors (strategyTwoPegs c) 0 = {⟨1, by omega⟩} ∧
      missingColors (strategyTwoPegs c) 1 = {⟨0, by omega⟩} := by
  have ht : 2 + (c - 2) % 3 = 2 := by omega
  constructor
  · ext col
    rw [mem_missingColors_iff, Finset.mem_singleton, strategyTwoPegs_def, pegColorCount_append,
      Nat.add_eq_zero_iff, pegColorCount_iterStrategyTwoPegs_eq_zero_iff hc, ht,
      pegColorCount_eq_zero_iff, baseStrategyTwoPegs_mod_two hc hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, codeword2_zero, ne_eq,
      Fin.ext_iff]
    refine ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun h ↦ by rw [h]; decide⟩
    rcases (by omega : col.1 = 0 ∨ col.1 = 1) with h | h <;> simp_all
  · ext col
    rw [mem_missingColors_iff, Finset.mem_singleton, strategyTwoPegs_def, pegColorCount_append,
      Nat.add_eq_zero_iff, pegColorCount_iterStrategyTwoPegs_eq_zero_iff hc, ht,
      pegColorCount_eq_zero_iff, baseStrategyTwoPegs_mod_two hc hmod]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, codeword2_one, ne_eq,
      Fin.ext_iff]
    refine ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun h ↦ by rw [h]; decide⟩
    rcases (by omega : col.1 = 0 ∨ col.1 = 1) with h | h <;> simp_all

/-- When `2 ≤ c` and `c % 3 = 2`, the first question `(0 | 1)` of `strategyTwoPegs c` is a
`(1, 1)`-question, all remaining questions are `(1, 2)`- or `(2, 1)`-questions, only color `1` is
missing on peg `0`, and only color `0` is missing on peg `1`. -/
theorem obs1c_mod_two {c : ℕ} (hc : 2 ≤ c) (hmod : c % 3 = 2) :
    let q₁ : Codeword 2 c := codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    strategyTwoPegs c = q₁ :: iterStrategyTwoPegs c ∧
      IsExactQuestion (strategyTwoPegs c) (mulPair 1 1) q₁ ∧
      (∀ q ∈ iterStrategyTwoPegs c,
        IsExactQuestion (strategyTwoPegs c) (mulPair 1 2) q ∨
          IsExactQuestion (strategyTwoPegs c) (mulPair 2 1) q) ∧
      missingColors (strategyTwoPegs c) 0 = {⟨1, by omega⟩} ∧
      missingColors (strategyTwoPegs c) 1 = {⟨0, by omega⟩} := by
  intro q₁
  have hhead : strategyTwoPegs c = q₁ :: iterStrategyTwoPegs c := by
    rw [strategyTwoPegs_def, baseStrategyTwoPegs_mod_two hc hmod]; rfl
  have ht : 2 + (c - 2) % 3 = 2 := by omega
  have hmiss := missingColors_strategyTwoPegs_mod_two hc hmod
  refine ⟨hhead, ?_, fun _ hq ↦ isExactQuestion_of_mem_iterStrategyTwoPegs hc hq,
    hmiss.1, hmiss.2⟩
  rw [isExactQuestion_two_iff]
  refine ⟨by simp [hhead], ?_, ?_⟩ <;>
    simp [hhead, q₁, pegColorCount_iterStrategyTwoPegs hc, ht]

/-! #### Proof of Feasibility (`isFeasible_strategyTwoPegs`) -/

private lemma card_missingColors_strategyTwoPegs {c : ℕ} (hc : 2 ≤ c) (i : Fin 2) :
    (missingColors (strategyTwoPegs c) i).card = 1 := by
  have hmod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hm := missingColors_strategyTwoPegs_mod_zero hc h0
    fin_cases i <;> simp [hm.1, hm.2]
  · have hm := missingColors_strategyTwoPegs_mod_one hc h1
    fin_cases i <;> simp [hm.1, hm.2]
  · have hm := missingColors_strategyTwoPegs_mod_two hc h2
    fin_cases i <;> simp [hm.1, hm.2]

/-- Once two secrets agree on one peg, agreement of black-peg answers on any strategy with at most
one missing color on the other peg forces equality of the two secrets. -/
private lemma eq_of_eq_on_peg_of_missing_le_one {c : ℕ} {S : Strategy 2 c}
    {s₁ s₂ : Codeword 2 c} (heq : ∀ q ∈ S, blackPegs q s₁ = blackPegs q s₂)
    (hmiss0 : (missingColors S 0).card ≤ 1) (hmiss1 : (missingColors S 1).card ≤ 1)
    (hpeg : s₁ 0 = s₂ 0 ∨ s₁ 1 = s₂ 1) : s₁ = s₂ := by
  rcases hpeg with h0 | h1
  · apply codeword2_ext h0
    by_contra hne
    have hm₁ : s₁ 1 ∈ missingColors S 1 := by
      rw [mem_missingColors_iff, pegColorCount_eq_zero_iff]
      intro q hq hq1
      have hbp := heq q hq
      rw [blackPegs_two, blackPegs_two, h0] at hbp
      simp only [hq1, hne, ↓reduceIte] at hbp
      omega
    have hm₂ : s₂ 1 ∈ missingColors S 1 := by
      rw [mem_missingColors_iff, pegColorCount_eq_zero_iff]
      intro q hq hq1
      have hbp := heq q hq
      rw [blackPegs_two, blackPegs_two, h0] at hbp
      simp only [hq1, Ne.symm hne, ↓reduceIte] at hbp
      omega
    exact hne (Finset.card_le_one.mp hmiss1 _ hm₁ _ hm₂)
  · refine codeword2_ext ?_ h1
    by_contra hne
    have hm₁ : s₁ 0 ∈ missingColors S 0 := by
      rw [mem_missingColors_iff, pegColorCount_eq_zero_iff]
      intro q hq hq0
      have hbp := heq q hq
      rw [blackPegs_two, blackPegs_two, h1] at hbp
      simp only [hq0, hne, ↓reduceIte] at hbp
      omega
    have hm₂ : s₂ 0 ∈ missingColors S 0 := by
      rw [mem_missingColors_iff, pegColorCount_eq_zero_iff]
      intro q hq hq0
      have hbp := heq q hq
      rw [blackPegs_two, blackPegs_two, h1] at hbp
      simp only [hq0, Ne.symm hne, ↓reduceIte] at hbp
      omega
    exact hne (Finset.card_le_one.mp hmiss0 _ hm₁ _ hm₂)

/-- Agreement of black-peg answers on a single 4-question block `iterBlockAt c sh h` determines
membership of `s 0` and `s 1` in each of the three shifted colors `sh, sh + 1, sh + 2`. -/
private lemma iterBlockAt_determines_colors {c sh : ℕ} (h : 3 + sh ≤ c)
    {s₁ s₂ : Codeword 2 c} (heq : ∀ q ∈ iterBlockAt c sh h, blackPegs q s₁ = blackPegs q s₂)
    (i : Fin 2) {k : ℕ} (hk : sh ≤ k ∧ k < sh + 3) :
    (s₁ i).1 = k ↔ (s₂ i).1 = k := by
  rw [iterBlockAt_eq] at heq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at heq
  rcases heq with ⟨hb₁, hb₂, hb₃, hb₄⟩
  rw [blackPegs_two, blackPegs_two] at hb₁ hb₂ hb₃ hb₄
  simp only [codeword2_zero, codeword2_one, Fin.ext_iff] at hb₁ hb₂ hb₃ hb₄
  have h1_sh2 : (s₁ 1).1 = sh + 2 ↔ (s₂ 1).1 = sh + 2 := by
    split_ifs at hb₁ hb₃ <;> omega
  have h0_sh2 : (s₁ 0).1 = sh + 2 ↔ (s₂ 0).1 = sh + 2 := by
    split_ifs at hb₂ hb₄ <;> omega
  have h0_sh : (s₁ 0).1 = sh ↔ (s₂ 0).1 = sh := by
    split_ifs at hb₁ <;> omega
  have h1_sh : (s₁ 1).1 = sh ↔ (s₂ 1).1 = sh := by
    split_ifs at hb₂ <;> omega
  have h0_sh1 : (s₁ 0).1 = sh + 1 ↔ (s₂ 0).1 = sh + 1 := by
    split_ifs at hb₃ <;> omega
  have h1_sh1 : (s₁ 1).1 = sh + 1 ↔ (s₂ 1).1 = sh + 1 := by
    split_ifs at hb₄ <;> omega
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by omega, by omega⟩

private lemma iterStrategyTwoPegs_determines_colors {c : ℕ} (hc : 2 ≤ c)
    {s₁ s₂ : Codeword 2 c}
    (heq : ∀ q ∈ iterStrategyTwoPegs c, blackPegs q s₁ = blackPegs q s₂)
    (i : Fin 2) {k : ℕ} (hk : 2 + (c - 2) % 3 ≤ k) (hkc : k < c) :
    (s₁ i).1 = k ↔ (s₂ i).1 = k := by
  set t := 2 + (c - 2) % 3
  let l : Fin ((c - 2) / 3) := ⟨(k - t) / 3, by omega⟩
  have hsub : ∀ q ∈ iterBlockAt c (t + 3 * l.1) (by have := l.isLt; omega),
      blackPegs q s₁ = blackPegs q s₂ := by
    intro q hq
    apply heq
    unfold iterStrategyTwoPegs
    simp only [hc, ↓reduceDIte, List.mem_flatMap]
    exact ⟨l, List.mem_finRange l, hq⟩
  exact iterBlockAt_determines_colors _ hsub i ⟨by dsimp [l]; omega, by dsimp [l]; omega⟩

private lemma isFeasible_baseTwoPegs2 : IsFeasible baseTwoPegs2 := by decide

private lemma isFeasible_baseTwoPegs3 : IsFeasible baseTwoPegs3 := by decide

/-- The canonical `(⌈4c / 3⌉₊ - 1)`-strategy `strategyTwoPegs c` is feasible for every `c ≥ 2`. -/
theorem isFeasible_strategyTwoPegs {c : ℕ} (hc : 2 ≤ c) : IsFeasible (strategyTwoPegs c) := by
  rw [isFeasible_iff]
  intro s₁ s₂ heq
  have hm0 : (missingColors (strategyTwoPegs c) 0).card ≤ 1 :=
    (card_missingColors_strategyTwoPegs hc 0).le
  have hm1 : (missingColors (strategyTwoPegs c) 1).card ≤ 1 :=
    (card_missingColors_strategyTwoPegs hc 1).le
  have hiter : ∀ q ∈ iterStrategyTwoPegs c, blackPegs q s₁ = blackPegs q s₂ := fun q hq ↦
    heq q (by rw [strategyTwoPegs_def]; exact List.mem_append_right _ hq)
  set t := 2 + (c - 2) % 3
  -- Case 1: at least one peg of `s₁` or `s₂` carries an iterated color `≥ t`.
  by_cases hs10 : t ≤ (s₁ 0).1
  · have h := (iterStrategyTwoPegs_determines_colors hc hiter 0 hs10 (s₁ 0).isLt).mp rfl
    exact eq_of_eq_on_peg_of_missing_le_one heq hm0 hm1 (Or.inl (Fin.ext h.symm))
  · by_cases hs11 : t ≤ (s₁ 1).1
    · have h := (iterStrategyTwoPegs_determines_colors hc hiter 1 hs11 (s₁ 1).isLt).mp rfl
      exact eq_of_eq_on_peg_of_missing_le_one heq hm0 hm1 (Or.inr (Fin.ext h.symm))
    · by_cases hs20 : t ≤ (s₂ 0).1
      · have h := (iterStrategyTwoPegs_determines_colors hc hiter 0 hs20 (s₂ 0).isLt).mpr rfl
        exact eq_of_eq_on_peg_of_missing_le_one heq hm0 hm1 (Or.inl (Fin.ext h))
      · by_cases hs21 : t ≤ (s₂ 1).1
        · have h := (iterStrategyTwoPegs_determines_colors hc hiter 1 hs21 (s₂ 1).isLt).mpr rfl
          exact eq_of_eq_on_peg_of_missing_le_one heq hm0 hm1 (Or.inr (Fin.ext h))
        · -- Case 2: all colors of `s₁` and `s₂` lie in `{0, ..., t - 1}`.
          push Not at hs10 hs11 hs20 hs21
          have hbase : ∀ q ∈ baseStrategyTwoPegs c, blackPegs q s₁ = blackPegs q s₂ :=
            fun q hq ↦ heq q (by rw [strategyTwoPegs_def]; exact List.mem_append_left _ hq)
          have hmod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · -- `h = 0` (`t = 3`): reduces to the 6 base secrets of `Codeword 2 3`.
            have ht3 : t = 3 := by omega
            have hc3 : 3 ≤ c := by omega
            let s₁' : Codeword 2 3 :=
              codeword2 ⟨(s₁ 0).1, by omega⟩ ⟨(s₁ 1).1, by omega⟩ (by
                intro h
                exact Fin.zero_ne_one (s₁.injective (Fin.ext (by simpa using congrArg Fin.val h))))
            let s₂' : Codeword 2 3 :=
              codeword2 ⟨(s₂ 0).1, by omega⟩ ⟨(s₂ 1).1, by omega⟩ (by
                intro h
                exact Fin.zero_ne_one (s₂.injective (Fin.ext (by simpa using congrArg Fin.val h))))
            have hs₁_eq : castLECodeword hc3 s₁' = s₁ := by
              apply codeword2_ext <;> simp [s₁']
            have hs₂_eq : castLECodeword hc3 s₂' = s₂ := by
              apply codeword2_ext <;> simp [s₂']
            have heq' : s₁' = s₂' := by
              apply isFeasible_baseTwoPegs3.eq_of_blackPegs_eq
              intro q hq
              have hq' : castLECodeword hc3 q ∈ baseStrategyTwoPegs c := by
                unfold baseStrategyTwoPegs
                split_ifs
                · omega
                · exact List.mem_map_of_mem hq
                · omega
              have hbp := hbase _ hq'
              rwa [← hs₁_eq, ← hs₂_eq, blackPegs_castLECodeword, blackPegs_castLECodeword] at hbp
            rw [← hs₁_eq, ← hs₂_eq, heq']
          · -- `h = 1` (`t = 4`): base block is `iterBlockAt c 0 _`, leaving no secret `(3 | 3)`.
            have ht4 : t = 4 := by omega
            have hc4 : 3 + 0 ≤ c := by omega
            have hbase_eq : baseStrategyTwoPegs c = iterBlockAt c 0 hc4 := by
              rw [baseStrategyTwoPegs_mod_one hc h1, iterBlockAt_eq]
            rw [hbase_eq] at hbase
            by_cases h10_lt : (s₁ 0).1 < 3
            · have h := (iterBlockAt_determines_colors hc4 hbase 0 ⟨by omega, h10_lt⟩).mp rfl
              exact eq_of_eq_on_peg_of_missing_le_one heq hm0 hm1 (Or.inl (Fin.ext h.symm))
            · by_cases h11_lt : (s₁ 1).1 < 3
              · have h := (iterBlockAt_determines_colors hc4 hbase 1 ⟨by omega, h11_lt⟩).mp rfl
                exact eq_of_eq_on_peg_of_missing_le_one heq hm0 hm1 (Or.inr (Fin.ext h.symm))
              · exfalso
                have heq01 : s₁ 0 = s₁ 1 := Fin.ext (by omega)
                exact Fin.zero_ne_one (s₁.injective heq01)
          · -- `h = 2` (`t = 2`): reduces to the 2 base secrets of `Codeword 2 2`.
            have ht2 : t = 2 := by omega
            let s₁' : Codeword 2 2 :=
              codeword2 ⟨(s₁ 0).1, by omega⟩ ⟨(s₁ 1).1, by omega⟩ (by
                intro h
                exact Fin.zero_ne_one (s₁.injective (Fin.ext (by simpa using congrArg Fin.val h))))
            let s₂' : Codeword 2 2 :=
              codeword2 ⟨(s₂ 0).1, by omega⟩ ⟨(s₂ 1).1, by omega⟩ (by
                intro h
                exact Fin.zero_ne_one (s₂.injective (Fin.ext (by simpa using congrArg Fin.val h))))
            have hs₁_eq : castLECodeword hc s₁' = s₁ := by
              apply codeword2_ext <;> simp [s₁']
            have hs₂_eq : castLECodeword hc s₂' = s₂ := by
              apply codeword2_ext <;> simp [s₂']
            have heq' : s₁' = s₂' := by
              apply isFeasible_baseTwoPegs2.eq_of_blackPegs_eq
              intro q hq
              have hq' : castLECodeword hc q ∈ baseStrategyTwoPegs c := by
                unfold baseStrategyTwoPegs
                split_ifs
                · exact List.mem_map_of_mem hq
                · omega
                · omega
              have hbp := hbase _ hq'
              rwa [← hs₁_eq, ← hs₂_eq, blackPegs_castLECodeword, blackPegs_castLECodeword] at hbp
            rw [← hs₁_eq, ← hs₂_eq, heq']

/-! ### Subsection 3.3: Structural Lemmas (Lemma 1), Optimality, and Theorem 1 -/

private lemma lem1a_peg_zero {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S) :
    (missingColors S 0).card ≤ 1 := by
  by_cases hc2 : c ≤ 1
  · exact (Finset.card_le_univ _).trans (by simp [hc2])
  · by_cases hc_eq : c = 2
    · subst hc_eq
      have hne_nil : S ≠ [] := by
        rintro rfl
        have hdist : (codeword2 0 1 (by decide) : Codeword 2 2) ≠ codeword2 1 0 (by decide) := by
          decide
        exact not_isFeasible_of_ne_of_blackPegs_eq hdist (by simp) hS
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil S hne_nil
      have hnotmem : q 0 ∉ missingColors S 0 := by
        rw [mem_missingColors_iff]
        exact (pegColorCount_pos_of_mem hq 0).ne'
      have hsub : missingColors S 0 ⊆ Finset.univ.erase (q 0) :=
        fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnotmem (h ▸ hx), Finset.mem_univ x⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hc3 : 3 ≤ c := by omega
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have hcard_rem : 0 < ((Finset.univ : Finset (Fin c)) \ {a, b}).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hab]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_rem
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hx
      let s₁ : Codeword 2 c := codeword2 a x (Ne.symm hx.1)
      let s₂ : Codeword 2 c := codeword2 b x (Ne.symm hx.2)
      have hs_ne : s₁ ≠ s₂ := by simp [s₁, s₂, hab]
      apply not_isFeasible_of_ne_of_blackPegs_eq hs_ne _ hS
      intro q hq
      have hqa : q 0 ≠ a := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp ha) q hq
      have hqb : q 0 ≠ b := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hb) q hq
      rw [blackPegs_two, blackPegs_two]
      simp only [s₁, s₂, codeword2_zero, codeword2_one, hqa, hqb, ↓reduceIte]
      rfl

/-- For every feasible 2-peg strategy `S` and each peg `i`, at most one color fails to occur on peg
`i` across `S`. -/
theorem lem1a_missingColors_card_le_one {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S)
    (i : Fin 2) : (missingColors S i).card ≤ 1 := by
  fin_cases i
  · exact lem1a_peg_zero hS
  · have hswap : IsFeasible (permutePegsStrategy (Equiv.swap 0 1) S) :=
      (isFeasible_permutePegsStrategy_iff (Equiv.swap 0 1) S).mpr hS
    simpa using lem1a_peg_zero hswap

/-- No feasible 2-peg strategy can contain two disjoint `(1, 1)`-questions. -/
theorem lem1b_not_areDisjoint_oneOne {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S)
    {q₁ q₂ : Codeword 2 c} (hq₁ : q₁ ∈ typedQuestions S specOneOne)
    (hq₂ : q₂ ∈ typedQuestions S specOneOne) : ¬ AreDisjoint q₁ q₂ := by
  intro hdisj
  rw [mem_typedQuestions_specOneOne_iff, isExactQuestion_two_iff] at hq₁ hq₂
  rw [areDisjoint_iff] at hdisj
  let s₁ : Codeword 2 c := codeword2 (q₁ 0) (q₂ 1) (hdisj 0 1)
  let s₂ : Codeword 2 c := codeword2 (q₂ 0) (q₁ 1) (hdisj 1 0).symm
  have hs_ne : s₁ ≠ s₂ := by simp [s₁, s₂, hdisj 0 0]
  apply not_isFeasible_of_ne_of_blackPegs_eq hs_ne _ hS
  intro q hq
  by_cases hqq₁ : q = q₁
  · subst hqq₁
    simp [blackPegs_two, s₁, s₂, hdisj 1 1, hdisj 0 0]
  · by_cases hqq₂ : q = q₂
    · subst hqq₂
      simp [blackPegs_two, s₁, s₂, (hdisj 0 0).symm, (hdisj 1 1).symm]
    · have h01 : q 0 ≠ q₁ 0 := ne_of_pegColorCount_eq_one hq₁.1 hq (Ne.symm hqq₁) hq₁.2.1
      have h12 : q 1 ≠ q₂ 1 := ne_of_pegColorCount_eq_one hq₂.1 hq (Ne.symm hqq₂) hq₂.2.2
      have h02 : q 0 ≠ q₂ 0 := ne_of_pegColorCount_eq_one hq₂.1 hq (Ne.symm hqq₂) hq₂.2.1
      have h11 : q 1 ≠ q₁ 1 := ne_of_pegColorCount_eq_one hq₁.1 hq (Ne.symm hqq₁) hq₁.2.2
      simp [blackPegs_two, s₁, s₂, h01, h12, h02, h11]

/-- Construct a color permutation sending three pairwise distinct colors `a₀, a₁, a₂ : Fin c` to
`0, 1, 2`. -/
private lemma exists_perm_sending_three {c : ℕ} (hc : 3 ≤ c) {a₀ a₁ a₂ : Fin c}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    ∃ σ : Equiv.Perm (Fin c),
      σ a₀ = ⟨0, by omega⟩ ∧ σ a₁ = ⟨1, by omega⟩ ∧ σ a₂ = ⟨2, by omega⟩ := by
  let u₀ : Fin c := ⟨0, by omega⟩
  let u₁ : Fin c := ⟨1, by omega⟩
  let u₂ : Fin c := ⟨2, by omega⟩
  have hu01 : u₀ ≠ u₁ := by simp [u₀, u₁, Fin.ext_iff]
  have hu02 : u₀ ≠ u₂ := by simp [u₀, u₂, Fin.ext_iff]
  have hu12 : u₁ ≠ u₂ := by simp [u₁, u₂, Fin.ext_iff]
  let τ₁ := Equiv.swap a₀ u₀
  have hb₁ : τ₁ a₁ ≠ u₀ := by
    intro h
    apply h01
    exact τ₁.injective (by simp [τ₁, h])
  let τ₂ := Equiv.swap (τ₁ a₁) u₁
  have hb₂_0 : τ₂ (τ₁ a₂) ≠ u₀ := by
    intro h
    have hτ₂0 : τ₂ u₀ = u₀ := Equiv.swap_apply_of_ne_of_ne hb₁.symm hu01
    exact h02 (τ₁.injective (τ₂.injective (by simp [τ₁, h, hτ₂0])))
  have hb₂_1 : τ₂ (τ₁ a₂) ≠ u₁ := by
    intro h
    exact h12 (τ₁.injective (τ₂.injective (by simp [τ₂, h])))
  let τ₃ := Equiv.swap (τ₂ (τ₁ a₂)) u₂
  refine ⟨(τ₁.trans τ₂).trans τ₃, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne hb₁.symm hu01]
    exact Equiv.swap_apply_of_ne_of_ne hb₂_0.symm hu02
  · simp only [Equiv.trans_apply, τ₂, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hb₂_1.symm hu12
  · simp [Equiv.trans_apply, τ₃, u₂]

private lemma peg_one_mem_peg_zero_triple {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S)
    {p₁ p₂ p₃ : Codeword 2 c} (hp₁ : p₁ ∈ typedQuestions S specOneOne)
    (hp₂ : p₂ ∈ typedQuestions S specOneOne) (hp₃ : p₃ ∈ typedQuestions S specOneOne)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    p₁ 1 = p₁ 0 ∨ p₁ 1 = p₂ 0 ∨ p₁ 1 = p₃ 0 := by
  by_contra hnot
  push Not at hnot
  have hp₁_ex := mem_typedQuestions_specOneOne_iff.mp hp₁
  have hp₂_ex := mem_typedQuestions_specOneOne_iff.mp hp₂
  have hp₃_ex := mem_typedQuestions_specOneOne_iff.mp hp₃
  rw [isExactQuestion_two_iff] at hp₁_ex hp₂_ex hp₃_ex
  have h0_12 : p₁ 0 ≠ p₂ 0 := (ne_of_pegColorCount_eq_one hp₁_ex.1 hp₂_ex.1 h12 hp₁_ex.2.1).symm
  have h0_13 : p₁ 0 ≠ p₃ 0 := (ne_of_pegColorCount_eq_one hp₁_ex.1 hp₃_ex.1 h13 hp₁_ex.2.1).symm
  have h1_12 : p₁ 1 ≠ p₂ 1 := (ne_of_pegColorCount_eq_one hp₁_ex.1 hp₂_ex.1 h12 hp₁_ex.2.2).symm
  have h1_13 : p₁ 1 ≠ p₃ 1 := (ne_of_pegColorCount_eq_one hp₁_ex.1 hp₃_ex.1 h13 hp₁_ex.2.2).symm
  have h1_23 : p₂ 1 ≠ p₃ 1 := (ne_of_pegColorCount_eq_one hp₂_ex.1 hp₃_ex.1 h23 hp₂_ex.2.2).symm
  by_cases hp21 : p₂ 1 = p₁ 0
  · have hp31 : p₃ 1 ≠ p₁ 0 := fun h ↦ h1_23 (hp21.trans h.symm)
    have hdisj : AreDisjoint p₁ p₃ := by
      rw [areDisjoint_iff]
      intro i j
      fin_cases i <;> fin_cases j
      · exact h0_13
      · exact hp31.symm
      · exact hnot.2.2
      · exact h1_13
    exact lem1b_not_areDisjoint_oneOne hS hp₁ hp₃ hdisj
  · have hdisj : AreDisjoint p₁ p₂ := by
      rw [areDisjoint_iff]
      intro i j
      fin_cases i <;> fin_cases j
      · exact h0_12
      · exact Ne.symm hp21
      · exact hnot.2.1
      · exact h1_12
    exact lem1b_not_areDisjoint_oneOne hS hp₁ hp₂ hdisj

private lemma perm_three_cases {a₁ a₂ a₃ : ℕ}
    (hy₁ : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2) (hy₂ : a₂ = 1 ∨ a₂ = 0 ∨ a₂ = 2)
    (hy₃ : a₃ = 2 ∨ a₃ = 0 ∨ a₃ = 1)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hn1 : a₁ ≠ 0) (hn2 : a₂ ≠ 1) (hn3 : a₃ ≠ 2) :
    (a₁ = 1 ∧ a₂ = 2 ∧ a₃ = 0) ∨ (a₁ = 2 ∧ a₂ = 0 ∧ a₃ = 1) := by
  rcases hy₁ with rfl | rfl | rfl <;>
    rcases hy₂ with rfl | rfl | rfl <;>
    rcases hy₃ with rfl | rfl | rfl <;>
    simp_all

/-- Any three `(1, 1)`-questions of a feasible 2-peg strategy can be normalized via a color
permutation `σ` to `{(0 | 1), (1 | 2), (2 | 0)}`. -/
theorem lem1c_three_oneOne_normal_form {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S)
    {T : Finset (Codeword 2 c)} (hT : T ⊆ typedQuestions S specOneOne) (hcard : T.card = 3) :
    ∃ (hc : 3 ≤ c) (σ : Equiv.Perm (Fin c)),
      T.image (relabelColors σ) =
        {codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]),
         codeword2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]),
         codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])} := by
  obtain ⟨q₁, q₂, q₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  have hq₁ : q₁ ∈ typedQuestions S specOneOne := hT (by simp)
  have hq₂ : q₂ ∈ typedQuestions S specOneOne := hT (by simp)
  have hq₃ : q₃ ∈ typedQuestions S specOneOne := hT (by simp)
  have hq₁_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hq₁)
  have hq₂_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hq₂)
  have hq₃_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hq₃)
  have h0_12 : q₁ 0 ≠ q₂ 0 := (ne_of_pegColorCount_eq_one hq₁_ex.1 hq₂_ex.1 h12 hq₁_ex.2.1).symm
  have h0_13 : q₁ 0 ≠ q₃ 0 := (ne_of_pegColorCount_eq_one hq₁_ex.1 hq₃_ex.1 h13 hq₁_ex.2.1).symm
  have h0_23 : q₂ 0 ≠ q₃ 0 := (ne_of_pegColorCount_eq_one hq₂_ex.1 hq₃_ex.1 h23 hq₂_ex.2.1).symm
  have hc : 3 ≤ c := by
    have hcard3 : ({q₁ 0, q₂ 0, q₃ 0} : Finset (Fin c)).card = 3 :=
      Finset.card_eq_three.mpr ⟨q₁ 0, q₂ 0, q₃ 0, h0_12, h0_13, h0_23, rfl⟩
    have hle := (Finset.card_le_univ ({q₁ 0, q₂ 0, q₃ 0} : Finset (Fin c))).trans_eq
      (Fintype.card_fin c)
    omega
  obtain ⟨σ₀, hσ₀_1, hσ₀_2, hσ₀_3⟩ := exists_perm_sending_three hc h0_12 h0_13 h0_23
  let S' := relabelStrategy σ₀ S
  have hS' : IsFeasible S' := (isFeasible_relabelStrategy_iff σ₀ S).mpr hS
  let p₁ := relabelColors σ₀ q₁
  let p₂ := relabelColors σ₀ q₂
  let p₃ := relabelColors σ₀ q₃
  have hp₁ : p₁ ∈ typedQuestions S' specOneOne := by
    rw [mem_typedQuestions_iff]
    exact (isTypedQuestion_relabelStrategy_iff σ₀ S specOneOne q₁).mpr
      (mem_typedQuestions_iff.mp hq₁)
  have hp₂ : p₂ ∈ typedQuestions S' specOneOne := by
    rw [mem_typedQuestions_iff]
    exact (isTypedQuestion_relabelStrategy_iff σ₀ S specOneOne q₂).mpr
      (mem_typedQuestions_iff.mp hq₂)
  have hp₃ : p₃ ∈ typedQuestions S' specOneOne := by
    rw [mem_typedQuestions_iff]
    exact (isTypedQuestion_relabelStrategy_iff σ₀ S specOneOne q₃).mpr
      (mem_typedQuestions_iff.mp hq₃)
  have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂, h12]
  have hp13 : p₁ ≠ p₃ := by simp [p₁, p₃, h13]
  have hp23 : p₂ ≠ p₃ := by simp [p₂, p₃, h23]
  have hp₁0 : p₁ 0 = ⟨0, by omega⟩ := hσ₀_1
  have hp₂0 : p₂ 0 = ⟨1, by omega⟩ := hσ₀_2
  have hp₃0 : p₃ 0 = ⟨2, by omega⟩ := hσ₀_3
  have hy₁ := peg_one_mem_peg_zero_triple hS' hp₁ hp₂ hp₃ hp12 hp13 hp23
  have hy₂ := peg_one_mem_peg_zero_triple hS' hp₂ hp₁ hp₃ hp12.symm hp23 hp13
  have hy₃ := peg_one_mem_peg_zero_triple hS' hp₃ hp₁ hp₂ hp13.symm hp23.symm hp12
  have hy12 : p₁ 1 ≠ p₂ 1 := by
    have hp₁_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hp₁)
    have hp₂_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hp₂)
    exact (ne_of_pegColorCount_eq_one hp₁_ex.1 hp₂_ex.1 hp12 hp₁_ex.2.2).symm
  have hy13 : p₁ 1 ≠ p₃ 1 := by
    have hp₁_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hp₁)
    have hp₃_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hp₃)
    exact (ne_of_pegColorCount_eq_one hp₁_ex.1 hp₃_ex.1 hp13 hp₁_ex.2.2).symm
  have hy23 : p₂ 1 ≠ p₃ 1 := by
    have hp₂_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hp₂)
    have hp₃_ex := (isExactQuestion_two_iff).mp (mem_typedQuestions_specOneOne_iff.mp hp₃)
    exact (ne_of_pegColorCount_eq_one hp₂_ex.1 hp₃_ex.1 hp23 hp₂_ex.2.2).symm
  have hneq1 : p₁ 1 ≠ p₁ 0 := fun h ↦ Fin.zero_ne_one (p₁.injective h.symm)
  have hneq2 : p₂ 1 ≠ p₂ 0 := fun h ↦ Fin.zero_ne_one (p₂.injective h.symm)
  have hneq3 : p₃ 1 ≠ p₃ 0 := fun h ↦ Fin.zero_ne_one (p₃.injective h.symm)
  rw [hp₁0, hp₂0, hp₃0] at hy₁ hy₂ hy₃
  rw [hp₁0] at hneq1
  rw [hp₂0] at hneq2
  rw [hp₃0] at hneq3
  simp only [ne_eq, Fin.ext_iff] at hy₁ hy₂ hy₃ hy12 hy13 hy23 hneq1 hneq2 hneq3
  have hcases := perm_three_cases hy₁ hy₂ hy₃ hy12 hy13 hy23 hneq1 hneq2 hneq3
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨hc, σ₀, ?_⟩
    have e₁ : p₁ = codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) :=
      codeword2_ext hp₁0 (Fin.ext h1)
    have e₂ : p₂ = codeword2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) :=
      codeword2_ext hp₂0 (Fin.ext h2)
    have e₃ : p₃ = codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff]) :=
      codeword2_ext hp₃0 (Fin.ext h3)
    simp [p₁, p₂, p₃, e₁, e₂, e₃]
  · let τ := Equiv.swap (⟨1, by omega⟩ : Fin c) ⟨2, by omega⟩
    have hp₁1 : p₁ 1 = ⟨2, by omega⟩ := Fin.ext h1
    have hp₂1 : p₂ 1 = ⟨0, by omega⟩ := Fin.ext h2
    have hp₃1 : p₃ 1 = ⟨1, by omega⟩ := Fin.ext h3
    refine ⟨hc, σ₀.trans τ, ?_⟩
    have e₁ : relabelColors τ p₁ =
        codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) := by
      refine codeword2_ext ?_ ?_
      · rw [relabelColors_apply, hp₁0]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      · rw [relabelColors_apply, hp₁1]; exact Equiv.swap_apply_right _ _
    have e₂ : relabelColors τ p₂ =
        codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff]) := by
      refine codeword2_ext ?_ ?_
      · rw [relabelColors_apply, hp₂0]; exact Equiv.swap_apply_left _ _
      · rw [relabelColors_apply, hp₂1]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have e₃ : relabelColors τ p₃ =
        codeword2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff]) := by
      refine codeword2_ext ?_ ?_
      · rw [relabelColors_apply, hp₃0]; exact Equiv.swap_apply_right _ _
      · rw [relabelColors_apply, hp₃1]; exact Equiv.swap_apply_left _ _
    simp only [Finset.image_insert, Finset.image_singleton, ← relabelColors_trans]
    change {relabelColors τ p₁, relabelColors τ p₂, relabelColors τ p₃} = _
    rw [e₁, e₂, e₃]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl),
      fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)⟩

/-- If a feasible 2-peg strategy contains at least three `(1, 1)`-questions, then on at least one of
the two pegs all `c` colors occur (`missingColors S 0 = ∅` or `missingColors S 1 = ∅`). -/
theorem lem1d_three_oneOne_exists_full_peg {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S)
    (h3 : 3 ≤ (typedQuestions S specOneOne).card) :
    missingColors S 0 = ∅ ∨ missingColors S 1 = ∅ := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨hc, σ, hnorm⟩ := lem1c_three_oneOne_normal_form hS hT hcard
  let S' := relabelStrategy σ S
  have hS' : IsFeasible S' := (isFeasible_relabelStrategy_iff σ S).mpr hS
  by_contra hnot
  push Not at hnot
  have hne0 : (missingColors S' 0).Nonempty := by
    rw [missingColors_relabelStrategy, Finset.map_nonempty]
    exact hnot.1
  have hne1 : (missingColors S' 1).Nonempty := by
    rw [missingColors_relabelStrategy, Finset.map_nonempty]
    exact hnot.2
  obtain ⟨a, ha⟩ := hne0
  obtain ⟨b, hb⟩ := hne1
  let u₀₁ : Codeword 2 c := codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  let u₁₂ : Codeword 2 c := codeword2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  let u₂₀ : Codeword 2 c := codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
  have hsub' : {u₀₁, u₁₂, u₂₀} ⊆ typedQuestions S' specOneOne := by
    rw [← hnorm, typedQuestions_relabelStrategy]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_map.mpr ⟨q, hT hq, rfl⟩
  have hu₀₁_m : u₀₁ ∈ typedQuestions S' specOneOne := hsub' (by simp)
  have hu₁₂_m : u₁₂ ∈ typedQuestions S' specOneOne := hsub' (by simp)
  have hu₂₀_m : u₂₀ ∈ typedQuestions S' specOneOne := hsub' (by simp)
  have hu₀₁ := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hu₀₁_m)
  have hu₁₂ := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hu₁₂_m)
  have hu₂₀ := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hu₂₀_m)
  have ha_ne0 : a ≠ ⟨0, by omega⟩ := by
    rintro rfl
    exact (pegColorCount_pos_of_mem hu₀₁.1 0).ne' (by simpa [u₀₁] using mem_missingColors_iff.mp ha)
  have ha_ne1 : a ≠ ⟨1, by omega⟩ := by
    rintro rfl
    exact (pegColorCount_pos_of_mem hu₁₂.1 0).ne' (by simpa [u₁₂] using mem_missingColors_iff.mp ha)
  have hb_ne0 : b ≠ ⟨0, by omega⟩ := by
    rintro rfl
    exact (pegColorCount_pos_of_mem hu₂₀.1 1).ne' (by simpa [u₂₀] using mem_missingColors_iff.mp hb)
  have hb_ne1 : b ≠ ⟨1, by omega⟩ := by
    rintro rfl
    exact (pegColorCount_pos_of_mem hu₀₁.1 1).ne' (by simpa [u₀₁] using mem_missingColors_iff.mp hb)
  let s₁ : Codeword 2 c := codeword2 ⟨0, by omega⟩ b hb_ne0.symm
  let s₂ : Codeword 2 c := codeword2 a ⟨1, by omega⟩ ha_ne1
  have hs_ne : s₁ ≠ s₂ := by simp [s₁, s₂, ha_ne0.symm]
  apply not_isFeasible_of_ne_of_blackPegs_eq hs_ne _ hS'
  intro q hq
  have hqa : q 0 ≠ a := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp ha) q hq
  have hqb : q 1 ≠ b := pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hb) q hq
  by_cases hqu : q = u₀₁
  · subst hqu
    simp [blackPegs_two, s₁, s₂, u₀₁, ha_ne0.symm, hb_ne1.symm]
  · have hq0 : q 0 ≠ ⟨0, by omega⟩ := ne_of_pegColorCount_eq_one hu₀₁.1 hq (Ne.symm hqu) hu₀₁.2.1
    have hq1 : q 1 ≠ ⟨1, by omega⟩ := ne_of_pegColorCount_eq_one hu₀₁.1 hq (Ne.symm hqu) hu₀₁.2.2
    simp [blackPegs_two, s₁, s₂, hqa, hqb, hq0, hq1]

/-- Every feasible 2-peg strategy contains at most three `(1, 1)`-questions. -/
theorem lem1e_card_oneOne_le_three {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S) :
    (typedQuestions S specOneOne).card ≤ 3 := by
  by_contra hlt
  have h3 : 3 ≤ (typedQuestions S specOneOne).card := by omega
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h3
  have hlt_card : T.card < (typedQuestions S specOneOne).card := by omega
  obtain ⟨q₄, hq₄, hq₄_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨hc, σ, hnorm⟩ := lem1c_three_oneOne_normal_form hS hT hcard
  let S' := relabelStrategy σ S
  have hS' : IsFeasible S' := (isFeasible_relabelStrategy_iff σ S).mpr hS
  let u₀₁ : Codeword 2 c := codeword2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  let u₁₂ : Codeword 2 c := codeword2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  let u₂₀ : Codeword 2 c := codeword2 ⟨2, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff])
  have hsub' : {u₀₁, u₁₂, u₂₀} ⊆ typedQuestions S' specOneOne := by
    rw [← hnorm, typedQuestions_relabelStrategy]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_map.mpr ⟨q, hT hq, rfl⟩
  let p₄ := relabelColors σ q₄
  have hp₄ : p₄ ∈ typedQuestions S' specOneOne := by
    rw [mem_typedQuestions_iff]
    exact (isTypedQuestion_relabelStrategy_iff σ S specOneOne q₄).mpr
      (mem_typedQuestions_iff.mp hq₄)
  have hp₄_notMem : p₄ ∉ ({u₀₁, u₁₂, u₂₀} : Finset (Codeword 2 c)) := by
    rw [← hnorm, Finset.mem_image]
    rintro ⟨q, hq, heq⟩
    exact hq₄_notMem ((relabelColors_injective σ heq) ▸ hq)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp₄_notMem
  have hu₀₁_m : u₀₁ ∈ typedQuestions S' specOneOne := hsub' (by simp)
  have hu₁₂_m : u₁₂ ∈ typedQuestions S' specOneOne := hsub' (by simp)
  have hu₂₀_m : u₂₀ ∈ typedQuestions S' specOneOne := hsub' (by simp)
  have hu₀₁ := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hu₀₁_m)
  have hu₁₂ := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hu₁₂_m)
  have hu₂₀ := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hu₂₀_m)
  have hp₄_ex := isExactQuestion_two_iff.mp (mem_typedQuestions_specOneOne_iff.mp hp₄)
  have hp4_0_ne0 : p₄ 0 ≠ ⟨0, by omega⟩ :=
    ne_of_pegColorCount_eq_one hu₀₁.1 hp₄_ex.1 (Ne.symm hp₄_notMem.1) hu₀₁.2.1
  have hp4_0_ne1 : p₄ 0 ≠ ⟨1, by omega⟩ :=
    ne_of_pegColorCount_eq_one hu₁₂.1 hp₄_ex.1 (Ne.symm hp₄_notMem.2.1) hu₁₂.2.1
  have hp4_1_ne1 : p₄ 1 ≠ ⟨1, by omega⟩ :=
    ne_of_pegColorCount_eq_one hu₀₁.1 hp₄_ex.1 (Ne.symm hp₄_notMem.1) hu₀₁.2.2
  have hp4_1_ne0 : p₄ 1 ≠ ⟨0, by omega⟩ :=
    ne_of_pegColorCount_eq_one hu₂₀.1 hp₄_ex.1 (Ne.symm hp₄_notMem.2.2) hu₂₀.2.2
  have hdisj : AreDisjoint u₀₁ p₄ := by
    rw [areDisjoint_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hp4_0_ne0.symm
    · exact hp4_1_ne0.symm
    · exact hp4_0_ne1.symm
    · exact hp4_1_ne1.symm
  exact lem1b_not_areDisjoint_oneOne hS' hu₀₁_m hp₄ hdisj

/-- No feasible 2-peg strategy can contain four or more `(1, 1)`-questions. -/
theorem lem1e_not_four_le_card_oneOne {c : ℕ} {S : Strategy 2 c} (hS : IsFeasible S) :
    ¬ 4 ≤ (typedQuestions S specOneOne).card := by
  have hle := lem1e_card_oneOne_le_three hS
  omega

/-! #### Inclusion-Exclusion Bound, Universal Lower Bound, and Theorem 1 -/

private lemma card_filter_pegColorCount_eq_one {p c : ℕ} (S : Strategy p c) (i : Fin p) :
    (S.toFinset.filter fun q ↦ pegColorCount S i (q i) = 1).card = (onceColors S i).card := by
  apply Finset.card_bij (fun q _ ↦ q i)
  · intro q hq
    simp only [Finset.mem_filter, List.mem_toFinset] at hq
    exact mem_onceColors_iff.mpr hq.2
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, List.mem_toFinset] at hq₁ hq₂
    exact eq_of_pegColorCount_eq_one hq₁.1 hq₂.1 hq₁.2 heq.symm
  · intro col hcol
    have h1 : pegColorCount S i col = 1 := mem_onceColors_iff.mp hcol
    obtain ⟨q, hq, rfl⟩ := pegColorCount_pos_iff.mp (by omega : 0 < pegColorCount S i col)
    exact ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, h1⟩, rfl⟩

/-- In any 2-peg strategy `S`, the number of peg-`0` once-colors plus peg-`1` once-colors minus the
number of `(1, 1)`-questions is at most `S.length`. -/
theorem onceColors_add_sub_oneOne_le_length {c : ℕ} (S : Strategy 2 c) :
    (onceColors S 0).card + (onceColors S 1).card - (typedQuestions S specOneOne).card ≤
      S.length := by
  set F₀ := S.toFinset.filter fun q ↦ pegColorCount S 0 (q 0) = 1
  set F₁ := S.toFinset.filter fun q ↦ pegColorCount S 1 (q 1) = 1
  have hc₀ : F₀.card = (onceColors S 0).card := card_filter_pegColorCount_eq_one S 0
  have hc₁ : F₁.card = (onceColors S 1).card := card_filter_pegColorCount_eq_one S 1
  have hinter : F₀ ∩ F₁ = typedQuestions S specOneOne := by
    ext q
    simp only [F₀, F₁, Finset.mem_inter, Finset.mem_filter, List.mem_toFinset,
      mem_typedQuestions_specOneOne_iff, isExactQuestion_two_iff]
    exact ⟨fun ⟨⟨hS, h0⟩, ⟨_, h1⟩⟩ ↦ ⟨hS, h0, h1⟩, fun ⟨hS, h0, h1⟩ ↦ ⟨⟨hS, h0⟩, ⟨hS, h1⟩⟩⟩
  have hunion_sub : F₀ ∪ F₁ ⊆ S.toFinset :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion_le : (F₀ ∪ F₁).card ≤ S.length :=
    (Finset.card_le_card hunion_sub).trans (List.toFinset_card_le S)
  have hie := Finset.card_union_add_card_inter F₀ F₁
  rw [hinter] at hie
  omega

/-- Every feasible 2-peg strategy for `c ≥ 2` colors has at least `⌈4c / 3⌉₊ - 2` main questions. -/
theorem length_ge_of_isFeasible_twoPegs {c : ℕ} (hc : 2 ≤ c) {S : Strategy 2 c}
    (hS : IsFeasible S) : ⌈(4 * (c : ℚ)) / 3⌉₊ - 2 ≤ S.length := by
  rw [ceil_four_mul_div_three]
  set l₀ := (onceColors S 0).card
  set l₁ := (onceColors S 1).card
  set d₀ := (missingColors S 0).card
  set d₁ := (missingColors S 1).card
  set m := (typedQuestions S specOneOne).card
  have hd₀ : d₀ ≤ 1 := lem1a_missingColors_card_le_one hS 0
  have hd₁ : d₁ ≤ 1 := lem1a_missingColors_card_le_one hS 1
  have hb₀ : d₀ + l₀ ≤ c := missingColors_card_add_onceColors_card_le S 0
  have hb₁ : d₁ + l₁ ≤ c := missingColors_card_add_onceColors_card_le S 1
  have hlen₀ : l₀ + 2 * (c - d₀ - l₀) ≤ S.length := length_ge_once_add_two_mul_ge_two S 0
  have hlen₁ : l₁ + 2 * (c - d₁ - l₁) ≤ S.length := length_ge_once_add_two_mul_ge_two S 1
  have hsum : l₀ + l₁ - m ≤ S.length := onceColors_add_sub_oneOne_le_length S
  have hm3 : m ≤ 3 := lem1e_card_oneOne_le_three hS
  have hm_full : 3 ≤ m → d₀ = 0 ∨ d₁ = 0 := by
    intro hm
    rcases lem1d_three_oneOne_exists_full_peg hS hm with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mpr h0)
    · exact Or.inr (Finset.card_eq_zero.mpr h1)
  have hmod : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · -- Case (I): `c % 3 = 0` (`k = 4c / 3 - 2`).
    by_cases hl : l₀ ≤ 2 * c / 3 ∨ l₁ ≤ 2 * c / 3 <;> omega
  · -- Case (II): `c % 3 = 1` (`k = (4c - 1) / 3 - 1`), splitting on whether a full peg exists.
    by_cases hfull : d₀ = 0 ∨ d₁ = 0
    · omega
    · have hm2 : m ≤ 2 := by omega
      omega
  · -- Case (III): `c % 3 = 2` (`k = (4c - 2) / 3 - 1`).
    by_cases hl : l₀ ≤ (2 * c - 1) / 3 ∨ l₁ ≤ (2 * c - 1) / 3 <;> omega

/-- The canonical `(⌈4c / 3⌉₊ - 1)`-strategy `strategyTwoPegs c` is optimal for every `c ≥ 2`. -/
theorem isOptimal_strategyTwoPegs {c : ℕ} (hc : 2 ≤ c) : IsOptimal (strategyTwoPegs c) := by
  rw [isOptimal_iff]
  refine ⟨isFeasible_strategyTwoPegs hc, fun S' hS' ↦ ?_⟩
  rw [length_strategyTwoPegs hc]
  exact length_ge_of_isFeasible_twoPegs hc hS'

/-- For `p = 2` pegs and every `c ≥ 2`, `strategyTwoPegs c` is a feasible and optimal
`(⌈4c / 3⌉₊ - 1)`-strategy. -/
theorem strategyTwoPegs_feasible_and_optimal {c : ℕ} (hc : 2 ≤ c) :
    IsKPlusOneStrategy (⌈(4 * (c : ℚ)) / 3⌉₊ - 2) (strategyTwoPegs c) ∧
      IsFeasible (strategyTwoPegs c) ∧
      IsOptimal (strategyTwoPegs c) :=
  ⟨isKPlusOneStrategy_strategyTwoPegs hc, isFeasible_strategyTwoPegs hc,
    isOptimal_strategyTwoPegs hc⟩

/-- For `p = 2` pegs and every `c ≥ 2`, the optimal strategy number is `s(2, c) = ⌈4c / 3⌉₊ - 1`. -/
theorem optimalStrategyNum_two {c : ℕ} (hc : 2 ≤ c) :
    optimalStrategyNum 2 c = ⌈(4 * (c : ℚ)) / 3⌉₊ - 1 := by
  rw [optimalStrategyNum_eq_of_isOptimal (isOptimal_strategyTwoPegs hc),
    length_strategyTwoPegs hc, ceil_four_mul_div_three]
  omega

/-- Concrete specialization in the iterated `s ≥ 2` regime (`c = 9`, `s = 2`, `t = 3`, `k = 10`
main questions, `s(2, 9) = 11`, and `c = 10`, `s = 2`, `t = 4`, `k = 12` main questions,
`s(2, 10) = 13`). -/
theorem strategyTwoPegs_iterated_benchmark :
    IsOptimal (strategyTwoPegs 9) ∧ optimalStrategyNum 2 9 = 11 ∧
      IsOptimal (strategyTwoPegs 10) ∧ optimalStrategyNum 2 10 = 13 := by
  refine ⟨isOptimal_strategyTwoPegs (by omega), ?_, isOptimal_strategyTwoPegs (by omega), ?_⟩
  · rw [optimalStrategyNum_two (by omega), ceil_four_mul_div_three]
  · rw [optimalStrategyNum_two (by omega), ceil_four_mul_div_three]

end Papers.arxiv_2210_04652
