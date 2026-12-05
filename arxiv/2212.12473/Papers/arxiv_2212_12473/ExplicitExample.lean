module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason P. Bell and Jeffrey Shallit, "Counterexamples to a Conjecture of Dombi in Additive Number
Theory", arXiv:2212.12473 (2022), https://arxiv.org/abs/2212.12473. Original paper copyright (c)
2022 Jason P. Bell and Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_12473.ExplicitLinearRep
public import Papers.arxiv_2212_12473.GeneralConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Nat.Digits

/-!
# Explicit Counterexample and Unconditional Refutation of Dombi's Conjecture (arXiv:2212.12473)

This module completes the formalization of Section 4 (`main.tex`,
lines 277–498, `arXiv:2212.12473`) of Jason P. Bell and Jeffrey Shallit, *"Counterexamples to a
Conjecture of Dombi in Additive Number Theory"*, inside `namespace Papers.arxiv_2212_12473`:

1. **Generating-series identity for `k = 3`**: specialization of the complement binomial expansion
   to `dombiExample = Set.univ \ dombiForbidden`
   (`one_sub_X_mul_indicatorSeries_dombiExample_cube`) together with the prefix-counting identity
   `coeff_mk_one_mul_indicatorSeries`, yielding the explicit formula for
   `d(n) = compCountDiff 3 dombiExample n` in terms of `Set.compCount 2 dombiForbidden`,
   `Set.compCount 3 dombiForbidden`, `dombiEFormula`, the `28`-state DFAO `dombiAutE`, and the
   rank-`10` linear representation `dombiRepE`.
2. **Global lower bound, `n ≥ 12` positivity, and initial table**: proof of the lower bound
   `(n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) - 3 ≤ compCountDiff 3 dombiExample n` for `n ≥ 1`,
   positivity for `n ≥ 12`, exact computed values of `Set.compCount 3 dombiExample` and
   `compCountDiff 3 dombiExample` on `0 ≤ n ≤ 17`, and positivity for `0 ≤ n < 12`.
3. **Global strict monotonicity, higher orders, and unconditional refutation**: proof of
   `strictMono_compCount_three_dombiExample`, co-infinitude `dombiExample_coinfinite`, the
   combined formula and `O(log n)` digit-length theorem, persistence to all `k ≥ 3` (including
   `k = 4` and `exists_coinfinite_strictMono_compCount_four`), the unconditional refutation
   `not_dombiConjecture`, and the non-vacuity check verifying that `dombiForbidden` also satisfies
   the general asymptotic criterion.

## Main declarations

- `coeff_mk_one_mul_indicatorSeries`, `one_sub_X_mul_indicatorSeries_dombiExample_cube`,
  `one_sub_X_mul_indicatorSeries_dombiExample_cube_eq_mk`: `k = 3` power-series difference
  identities for `dombiExample`.
- `compCountDiff_three_dombiExample_of_pos`, `compCountDiff_three_dombiExample_eq_eFormula`,
  `compCountDiff_three_dombiExample_eq_aut`, `compCountDiff_three_dombiExample_linearRep`: exact,
  automaton, and linear-representation formulas for the first difference `d(n)`.
- `le_compCountDiff_three_dombiExample`, `not_forall_compCountDiff_three_dombiExample_le`,
  `pos_sub_three_mul_log_sub_three`, `pos_compCountDiff_three_dombiExample_of_twelve_le`: lower
  bound, sign-discrepancy witness, and `n ≥ 12` positivity.
- `compCount_three_dombiExample_table`, `compCountDiff_three_dombiExample_table`,
  `pos_compCountDiff_three_dombiExample_of_lt_twelve`: exact table for `0 ≤ n ≤ 17` and positivity
  for `n < 12`.
- `strictMono_compCount_three_dombiExample`, `dombiExample_coinfinite`,
  `strictMono_compCount_three_dombiExample_and_formula`, `strictMono_compCount_dombiExample`,
  `strictMono_compCount_four_dombiExample`, `exists_coinfinite_strictMono_compCount_four`,
  `not_dombiConjecture`, `natCount_dombiForbidden_isLittleO_rpow`,
  `compCount_three_dombiExample_eventual_from_main1`,
  `compCount_dombiExample_eventual_from_main1`: global strict monotonicity, higher-order
  persistence, refutation of Dombi's conjecture, and asymptotic non-vacuity checks.

## Source correspondence

Corresponds to Section 4 (lines 277–498) of `main.tex`
(`arXiv:2212.12473`):

- Lines 281–283 (eventual strict monotonicity for `k ≥ 3` via the general asymptotic criterion):
  `natCount_dombiForbidden_isLittleO_rpow`, `compCount_three_dombiExample_eventual_from_main1`,
  `compCount_dombiExample_eventual_from_main1`
- Lines 287–297, 337–399 (power-series difference identity, exact formula for `d(n)`, DFAO and
  rank-`10` linear-representation formulas):
  `coeff_mk_one_mul_indicatorSeries`, `one_sub_X_mul_indicatorSeries_dombiExample_cube`,
  `one_sub_X_mul_indicatorSeries_dombiExample_cube_eq_mk`,
  `compCountDiff_three_dombiExample_of_pos`, `compCountDiff_three_dombiExample_eq_eFormula`,
  `compCountDiff_three_dombiExample_eq_aut`, `compCountDiff_three_dombiExample_linearRep`
- Lines 401–406 (lower bound and `n ≥ 12` positivity):
  `le_compCountDiff_three_dombiExample`, `not_forall_compCountDiff_three_dombiExample_le`,
  `pos_sub_three_mul_log_sub_three`, `pos_compCountDiff_three_dombiExample_of_twelve_le`
- `\label{one}` (initial values for `0 ≤ n ≤ 17` and `n < 12` positivity):
  `compCount_three_dombiExample_table`, `compCountDiff_three_dombiExample_table`,
  `pos_compCountDiff_three_dombiExample_of_lt_twelve`
- `\label{main2}` (global strict monotonicity, co-infinitude, and `O(log n)` DFAO evaluation):
  `strictMono_compCount_three_dombiExample`, `dombiExample_coinfinite`,
  `strictMono_compCount_three_dombiExample_and_formula`
- Lines 436–445 (remark on `k ≥ 3` and `k = 4`) and Section 1 refutation:
  `strictMono_compCount_dombiExample`, `strictMono_compCount_four_dombiExample`,
  `exists_coinfinite_strictMono_compCount_four`, `not_dombiConjecture`

## Formalization notes

In Section 4 (`main.tex` lines 403–404, `arXiv:2212.12473`), the
stated bound $d(n) \le n + 1 - 3 \lfloor \log_2(n + 1) \rfloor - 3$ for $n \ge 1$ has a reversed
inequality direction. The mathematically valid bound used to deduce positivity for $n \ge 12$ is the
lower bound $n + 1 - 3 \lfloor \log_2(n + 1) \rfloor - 3 \le d(n)$
(`le_compCountDiff_three_dombiExample`), while the reversed upper bound already fails at $n = 1$
(`not_forall_compCountDiff_three_dombiExample_le`, where $d(1) = 2 > -4$).
-/

public section

namespace Papers.arxiv_2212_12473

open Set PowerSeries TauCeti
open scoped Matrix

/-! ### 1. Power-series difference identities for `dombiExample` -/

section ExplicitDifferenceSeries

/-- Exact coefficient identity for `(PowerSeries.mk 1 : PowerSeries ℤ) * indicatorSeries ℤ F`:
its `n`-th coefficient equals `(F.natCount n : ℤ)`. -/
theorem coeff_mk_one_mul_indicatorSeries (F : Set ℕ) (n : ℕ) :
    coeff (R := ℤ) n ((mk 1 : PowerSeries ℤ) * indicatorSeries ℤ F) = (F.natCount n : ℤ) := by
  classical
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Set.natCount_eq_sum_indicator, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mk, Pi.one_apply, mul_one, coeff_indicatorSeries]
  split_ifs <;> simp

/-- Generating-series difference identity for `k = 3` and
`dombiExample = Set.univ \ dombiForbidden`. -/
theorem one_sub_X_mul_indicatorSeries_dombiExample_cube :
    (1 - X) * indicatorSeries ℤ dombiExample ^ 3 =
      (mk 1 : PowerSeries ℤ) ^ 2 -
        3 * ((mk 1 : PowerSeries ℤ) * indicatorSeries ℤ dombiForbidden) +
        3 * indicatorSeries ℤ dombiForbidden ^ 2 -
        (1 - X) * indicatorSeries ℤ dombiForbidden ^ 3 := by
  have h := one_sub_X_mul_indicatorSeries_compl_pow (k := 3) (by decide) dombiForbidden
  rw [← dombiExample_def] at h
  rw [h]
  have hIcc : Finset.Icc 1 (3 - 2) = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  simp only [Nat.reduceSub, Nat.choose_one_right, pow_one, Nat.cast_ofNat]
  ring

/-- Expanded generating-series difference identity for `k = 3` and `dombiExample`, expressing
`(mk 1 : PowerSeries ℤ) * indicatorSeries ℤ dombiForbidden` in terms of `Nat.log 2 (i + 1) - 1`. -/
theorem one_sub_X_mul_indicatorSeries_dombiExample_cube_eq_mk :
    (1 - X) * indicatorSeries ℤ dombiExample ^ 3 =
      (mk fun i : ℕ ↦ (i + 1 : ℤ)) -
        3 * (1 + mk fun i : ℕ ↦ (Nat.log 2 (i + 1) : ℤ) - 1) +
        3 * indicatorSeries ℤ dombiForbidden ^ 2 -
        (1 - X) * indicatorSeries ℤ dombiForbidden ^ 3 := by
  rw [one_sub_X_mul_indicatorSeries_dombiExample_cube]
  have hG2 : (mk 1 : PowerSeries ℤ) ^ 2 = mk fun i : ℕ ↦ (i + 1 : ℤ) := by
    ext n
    rw [show (2 : ℕ) = 1 + 1 by rfl, coeff_mk_one_pow, coeff_mk, Nat.choose_one_right]
    simp
  have hGF : (mk 1 : PowerSeries ℤ) * indicatorSeries ℤ dombiForbidden =
      1 + mk fun i : ℕ ↦ (Nat.log 2 (i + 1) : ℤ) - 1 := by
    ext n
    rw [coeff_mk_one_mul_indicatorSeries, natCount_dombiForbidden_int, map_add, coeff_one, coeff_mk]
    cases n with
    | zero => simp
    | succ m => simp
  rw [hG2, hGF]

end ExplicitDifferenceSeries

/-! ### 2. Exact, automaton, and linear-representation formulas for `d(n)` -/

section ExplicitDifferenceFormulas

private lemma compCount_zero_of_zero_mem {k : ℕ} {A : Set ℕ} (h0 : 0 ∈ A) :
    compCount k A 0 = 1 := by
  rw [compCount_def]
  have hsing : {c : Fin k → ℕ | (∀ i, c i ∈ A) ∧ ∑ i, c i = 0} = {fun _ ↦ 0} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hsum⟩
      ext i
      exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    · rintro rfl
      exact ⟨fun _ ↦ h0, by simp⟩
  rw [hsing, Set.ncard_singleton]

private lemma coeff_three_mul_ps (n : ℕ) (p : PowerSeries ℤ) :
    PowerSeries.coeff n ((3 : PowerSeries ℤ) * p) = 3 * PowerSeries.coeff n p := by
  rw [show (3 : PowerSeries ℤ) = PowerSeries.C (3 : ℤ) by simp, PowerSeries.coeff_C_mul]

/-- Exact difference formula for `compCountDiff 3 dombiExample n` when `1 ≤ n`. -/
theorem compCountDiff_three_dombiExample_of_pos {n : ℕ} (hn : 1 ≤ n) :
    compCountDiff 3 dombiExample n =
      (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) + 3 +
        3 * (compCount 2 dombiForbidden n : ℤ) -
        ((compCount 3 dombiForbidden n : ℤ) - (compCount 3 dombiForbidden (n - 1) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [compCountDiff_eq_coeff_one_sub_X_mul_indicatorSeries_pow,
    one_sub_X_mul_indicatorSeries_dombiExample_cube]
  simp only [map_sub, map_add, coeff_three_mul_ps]
  have hG2 :
      PowerSeries.coeff (m + 1) ((PowerSeries.mk 1 : PowerSeries ℤ) ^ 2) =
        ((m + 1 : ℕ) : ℤ) + 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, coeff_mk_one_pow, Nat.choose_one_right]
    simp
  have hGF :
      PowerSeries.coeff (m + 1)
          ((PowerSeries.mk 1 : PowerSeries ℤ) * PowerSeries.indicatorSeries ℤ dombiForbidden) =
        (Nat.log 2 (m + 1 + 1) : ℤ) - 1 := by
    rw [coeff_mk_one_mul_indicatorSeries, natCount_dombiForbidden_int]
    simp
  have hg :
      PowerSeries.coeff (m + 1) (PowerSeries.indicatorSeries ℤ dombiForbidden ^ 2) =
        (compCount 2 dombiForbidden (m + 1) : ℤ) :=
    PowerSeries.coeff_indicatorSeries_pow 2 dombiForbidden (m + 1)
  have hh :
      PowerSeries.coeff (m + 1)
          ((1 - PowerSeries.X) * PowerSeries.indicatorSeries ℤ dombiForbidden ^ 3) =
        (compCount 3 dombiForbidden (m + 1) : ℤ) - (compCount 3 dombiForbidden m : ℤ) :=
    PowerSeries.coeff_succ_one_sub_X_mul_indicatorSeries_pow 3 dombiForbidden m
  rw [hG2, hGF, hg, hh, Nat.succ_sub_one]
  ring

/-- Exact formula `d(n) = (n + 1) - 3 ⌊log₂(n + 1)⌋ + e(n)` for all `n : ℕ`. -/
theorem compCountDiff_three_dombiExample_eq_eFormula (n : ℕ) :
    compCountDiff 3 dombiExample n =
      (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) + dombiEFormula n := by
  cases n with
  | zero =>
    rw [compCountDiff_zero, compCount_zero_of_zero_mem zero_mem_dombiExample, dombiEFormula_def]
    simp
  | succ m =>
    rw [compCountDiff_three_dombiExample_of_pos (Nat.succ_pos m), dombiEFormula_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    ring

/-- Explicit `28`-state automaton formula for `compCountDiff 3 dombiExample n` via `dombiAutE` on
reversed canonical binary digits. -/
theorem compCountDiff_three_dombiExample_eq_aut (n : ℕ) :
    compCountDiff 3 dombiExample n =
      (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) +
        dombiAutE.output (dombiAutE.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) := by
  rw [dombiAutE_output_eval]
  simp only [List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits (by decide : 2 ≤ 2) n, Nat.ofDigits_digits]
  exact compCountDiff_three_dombiExample_eq_eFormula n

/-- Rank-`10` linear-representation evaluation of the automatic correction term
`d(n) - (n + 1) + 3 ⌊log₂(n + 1)⌋` in base `2` MSD-first, together with the `O(log n)` digit
word length bound. -/
theorem compCountDiff_three_dombiExample_linearRep (n : ℕ) :
    (dombiRepE.init ᵥ*
        (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse.map dombiRepE.step).prod) ⬝ᵥ
        dombiRepE.out =
      ((compCountDiff 3 dombiExample n - (n + 1 : ℤ) + 3 * (Nat.log 2 (n + 1) : ℤ) : ℤ) : ℚ) ∧
      ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse.length ≤ Nat.log 2 n + 1 := by
  constructor
  · rw [← TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct,
      dombiRepE_computes.eval_digits_reverse (by decide : 2 ≤ 2) n,
      compCountDiff_three_dombiExample_eq_eFormula n]
    congr 1
    ring
  · exact TauCeti.length_digits_map_reverse_le (by decide : 2 ≤ 2) n

end ExplicitDifferenceFormulas

/-! ### 3. Lower bound, initial table, and global positivity -/

section PositivityAndTable

/-- Lower bound `n + 1 - 3 ⌊log₂(n + 1)⌋ - 3 ≤ d(n)` for all `n ≥ 1`. -/
theorem le_compCountDiff_three_dombiExample {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) - 3 ≤ compCountDiff 3 dombiExample n := by
  rw [compCountDiff_three_dombiExample_of_pos hn]
  have hg : (0 : ℤ) ≤ (compCount 2 dombiForbidden n : ℤ) := Int.natCast_nonneg _
  have hh1 : (compCount 3 dombiForbidden n : ℤ) ≤ 6 := by
    exact_mod_cast compCount_three_dombiForbidden_le n
  have hh2 : (0 : ℤ) ≤ (compCount 3 dombiForbidden (n - 1) : ℤ) := Int.natCast_nonneg _
  linarith

private lemma three_mul_add_three_lt_two_pow {k : ℕ} (hk : 4 ≤ k) : 3 * k + 3 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 16 ≤ 2 ^ m :=
      calc
        16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    rw [pow_succ']
    omega

/-- Standard logarithmic growth bound: `0 < n + 1 - 3 ⌊log₂(n + 1)⌋ - 3` for all `n ≥ 12`. -/
theorem pos_sub_three_mul_log_sub_three {n : ℕ} (hn : 12 ≤ n) :
    (0 : ℤ) < (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) - 3 := by
  have hk3 : 3 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by decide) (by omega)
  rcases eq_or_lt_of_le hk3 with hk_eq | hk_gt
  · rw [← hk_eq]
    omega
  · have hpow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt := three_mul_add_three_lt_two_pow hk_gt
    omega

/-- Strict positivity `0 < d(n)` for all `n ≥ 12`. -/
theorem pos_compCountDiff_three_dombiExample_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    0 < compCountDiff 3 dombiExample n :=
  lt_of_lt_of_le (pos_sub_three_mul_log_sub_three hn)
    (le_compCountDiff_three_dombiExample (by omega))

private lemma mem_dombiExample_iff_of_lt_31 {n : ℕ} (hn : n < 31) :
    n ∈ dombiExample ↔ n ≠ 3 ∧ n ≠ 7 ∧ n ≠ 15 := by
  rw [mem_dombiExample_iff, mem_dombiForbidden_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨h3, h7, h15⟩ ⟨m, hm⟩
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
    · exact h3 (by simpa using hm)
    · exact h7 (by simpa using hm)
    · exact h15 (by simpa using hm)
    · have hpow : 32 ≤ 2 ^ (m + 2) :=
        calc
          32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

private def isDombiExSmall (n : ℕ) : Bool :=
  n != 3 && n != 7 && n != 15

private def compCountSmall : ℕ → ℕ → ℕ
  | 0, n => if n == 0 then 1 else 0
  | k + 1, n =>
    ((List.range (n + 1)).map fun a ↦
      if isDombiExSmall a then compCountSmall k (n - a) else 0).sum

private lemma sum_range_eq_list_range_sum (m : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ Finset.range m, f a) = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, ih]

private lemma compCountSmall_eq_compCount :
    ∀ (k n : ℕ), n < 31 → compCountSmall k n = compCount k dombiExample n
  | 0, n, _ => by
    cases n <;> simp [compCountSmall]
  | k + 1, n, hn => by
    rw [compCountSmall, compCount_succ_eq_sum, sum_range_eq_list_range_sum]
    congr 1
    refine List.map_congr_left fun a ha ↦ ?_
    rw [List.mem_range] at ha
    have ha_iff : isDombiExSmall a = true ↔ a ∈ dombiExample := by
      rw [mem_dombiExample_iff_of_lt_31 (by omega)]
      simp [isDombiExSmall, Bool.and_eq_true, bne_iff_ne, and_assoc]
    by_cases h : isDombiExSmall a = true
    · simp only [h, ↓reduceIte, ha_iff.mp h]
      exact compCountSmall_eq_compCount k (n - a) (by omega)
    · have hnot : a ∉ dombiExample := fun hm ↦ h (ha_iff.mpr hm)
      simp [h, hnot]

/-- Exact values of `Set.compCount 3 dombiExample n` for `0 ≤ n ≤ 17`. -/
theorem compCount_three_dombiExample_table :
    (List.range 18).map (compCount 3 dombiExample) =
      [1, 3, 6, 7, 9, 12, 19, 21, 24, 27, 39, 45, 52, 57, 72, 79, 87, 93] := by
  have hmap :
      (List.range 18).map (compCount 3 dombiExample) =
        (List.range 18).map (compCountSmall 3) := by
    refine List.map_congr_left fun n hn ↦ ?_
    rw [List.mem_range] at hn
    exact (compCountSmall_eq_compCount 3 n (by omega)).symm
  rw [hmap]
  decide

private def compCountDiffSmall (n : ℕ) : ℤ :=
  (compCountSmall 3 n : ℤ) - if n = 0 then 0 else (compCountSmall 3 (n - 1) : ℤ)

/-- Exact values of `compCountDiff 3 dombiExample n` for `0 ≤ n ≤ 17`. -/
theorem compCountDiff_three_dombiExample_table :
    (List.range 18).map (compCountDiff 3 dombiExample) =
      [1, 2, 3, 1, 2, 3, 7, 2, 3, 3, 12, 6, 7, 5, 15, 7, 8, 6] := by
  have hmap :
      (List.range 18).map (compCountDiff 3 dombiExample) =
        (List.range 18).map compCountDiffSmall := by
    refine List.map_congr_left fun n hn ↦ ?_
    rw [List.mem_range] at hn
    rw [compCountDiff_def, compCountDiffSmall, compCountSmall_eq_compCount 3 n (by omega)]
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp [hn0, compCountSmall_eq_compCount 3 (n - 1) (by omega)]
  rw [hmap]
  decide

/-- Strict positivity `0 < d(n)` for all `0 ≤ n < 12`, read from the `0 ≤ n ≤ 17` table. -/
theorem pos_compCountDiff_three_dombiExample_of_lt_twelve {n : ℕ} (hn : n < 12) :
    0 < compCountDiff 3 dombiExample n := by
  have hget := congrArg (fun l : List ℤ ↦ l[n]?) compCountDiff_three_dombiExample_table
  have hn18 : n < 18 := by omega
  have hlhs : ((List.range 18).map (compCountDiff 3 dombiExample))[n]? =
      some (compCountDiff 3 dombiExample n) := by
    simp [hn18]
  rw [hlhs] at hget
  have hpos :
      ∀ m : Fin 12,
        ([1, 2, 3, 1, 2, 3, 7, 2, 3, 3, 12, 6, 7, 5, 15, 7, 8, 6] : List ℤ)[m.val]?.any
          (0 < ·) := by
    decide
  have hm := hpos ⟨n, hn⟩
  rw [← hget] at hm
  simpa using hm

/-- Counterexample showing the reversed upper bound `d(n) ≤ n + 1 - 3 ⌊log₂(n + 1)⌋ - 3` fails
for `n ≥ 1` (already at `n = 1`, where `d(1) = 2 > -4`). -/
theorem not_forall_compCountDiff_three_dombiExample_le :
    ¬ ∀ n ≥ 1,
      compCountDiff 3 dombiExample n ≤ (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) - 3 := by
  intro h
  have h1 := h 1 le_rfl
  have hd1 := congrArg (fun l : List ℤ ↦ l[1]?) compCountDiff_three_dombiExample_table
  simp only [List.getElem?_map, List.getElem?_range, Nat.reduceLT, Option.map_some,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hd1
  have hlog : Nat.log 2 (1 + 1) = 1 := by decide
  rw [hd1, hlog] at h1
  norm_num at h1

end PositivityAndTable

/-! ### 4. Global strict monotonicity, higher orders, and refutation of Dombi's conjecture -/

section MainTheoremAndRefutation

/-- `Set.compCount 3 dombiExample` is strictly increasing from `n = 0`. -/
theorem strictMono_compCount_three_dombiExample : StrictMono (compCount 3 dombiExample) := by
  rw [strictMono_compCount_iff_forall_pos_compCountDiff]
  intro n
  rcases lt_or_ge n 12 with hn | hn
  · exact pos_compCountDiff_three_dombiExample_of_lt_twelve hn
  · exact pos_compCountDiff_three_dombiExample_of_twelve_le hn

/-- `dombiExample` is co-infinite in `ℕ`. -/
theorem dombiExample_coinfinite : (Set.univ \ dombiExample).Infinite := by
  rw [dombiExample_def, Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]
  exact dombiForbidden_infinite

/-- Explicit counterexample characterization: `Set.compCount 3 dombiExample` is strictly increasing
from `0`, `dombiExample` is co-infinite, and the first difference `d(n)` equals
`n + 1 - 3 ⌊log₂(n + 1)⌋ + e(n)` where `e(n)` is computed by the `28`-state DFAO `dombiAutE` on
canonical binary digits of length `≤ Nat.log 2 n + 1`. -/
theorem strictMono_compCount_three_dombiExample_and_formula :
    StrictMono (compCount 3 dombiExample) ∧
      (Set.univ \ dombiExample).Infinite ∧
      (∀ n : ℕ,
        compCountDiff 3 dombiExample n =
          (n + 1 : ℤ) - 3 * (Nat.log 2 (n + 1) : ℤ) +
            dombiAutE.output (dombiAutE.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse))) ∧
      (∀ n : ℕ, ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse.length ≤ Nat.log 2 n + 1) :=
  ⟨strictMono_compCount_three_dombiExample, dombiExample_coinfinite,
    compCountDiff_three_dombiExample_eq_aut,
    fun n ↦ TauCeti.length_digits_map_reverse_le (by decide : 2 ≤ 2) n⟩

/-- Persistence to all higher composition orders: `Set.compCount k dombiExample` is strictly
increasing from `n = 0` for every `k ≥ 3`. -/
theorem strictMono_compCount_dombiExample {k : ℕ} (hk : 3 ≤ k) :
    StrictMono (compCount k dombiExample) :=
  Set.StrictMono.compCount_mono_order strictMono_compCount_three_dombiExample hk

/-- Explicit `k = 4` instance: `Set.compCount 4 dombiExample` is strictly increasing from `n = 0`.
-/
theorem strictMono_compCount_four_dombiExample : StrictMono (compCount 4 dombiExample) :=
  strictMono_compCount_dombiExample (by decide)

/-- Existence of a co-infinite subset `A ⊆ ℕ` whose `4`-composition counting sequence
`Set.compCount 4 A` is strictly increasing from `n = 0`. -/
theorem exists_coinfinite_strictMono_compCount_four :
    ∃ A : Set ℕ, (Set.univ \ A).Infinite ∧ StrictMono (compCount 4 A) :=
  ⟨dombiExample, dombiExample_coinfinite, strictMono_compCount_four_dombiExample⟩

/-- **Unconditional refutation of Dombi's conjecture**: `dombiExample` is co-infinite in `ℕ` and
`Set.compCount 3 dombiExample` is (strictly) increasing on `Set.Ici 0`. -/
theorem not_dombiConjecture : ¬ DombiConjecture := by
  rw [dombiConjecture_iff]
  intro hDombi
  exact hDombi dombiExample dombiExample_coinfinite
    ⟨0, (strictMono_compCount_three_dombiExample.strictMonoOn (Set.Ici 0)).monotoneOn⟩

/-- Logarithmic growth rate of `dombiForbidden.natCount`: it is `o(n ^ α)` for every `α > 0`. -/
theorem natCount_dombiForbidden_isLittleO_rpow {α : ℝ} (hα : 0 < α) :
    (fun n : ℕ ↦ (dombiForbidden.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α := by
  have hlog_rpow :
      (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α :=
    (isLittleO_log_rpow_atTop hα).comp_tendsto tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbigO :
      (fun n : ℕ ↦ (dombiForbidden.natCount n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ Real.log (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := hlog2_pos.le.trans hlog_ge
    have hcnt_le : dombiForbidden.natCount n ≤ Nat.log 2 (n + 1) := by
      rw [natCount_dombiForbidden]
      split_ifs <;> omega
    have hpow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hpow_real : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hpow
    have hlog_pow : (Nat.log 2 (n + 1) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_real
    have hlog_succ : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
      have hle2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [hn2]
      have hmul : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
        Real.log_mul (by norm_num) hn_pos.ne'
      calc
        Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hle2n
        _ = Real.log 2 + Real.log (n : ℝ) := hmul
        _ ≤ 2 * Real.log (n : ℝ) := by linarith only [hlog_ge]
    have hnat_le : (dombiForbidden.natCount n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      have h1 : (dombiForbidden.natCount n : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) := by
        exact_mod_cast hcnt_le
      have h2 : (Nat.log 2 (n + 1) : ℝ) ≤ 2 * Real.log (n : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (hlog_pow.trans hlog_succ)
      calc
        (dombiForbidden.natCount n : ℝ) ≤ 2 * Real.log (n : ℝ) / Real.log 2 := h1.trans h2
        _ = (2 / Real.log 2) * Real.log (n : ℝ) := by ring
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
    exact hnat_le
  exact hbigO.trans_isLittleO hlog_rpow

/-- Non-vacuity check: `dombiForbidden` satisfies the asymptotic hypothesis of
`eventually_strictMono_compCount_compl_of_natCount_isLittleO` at `k = 3`, establishing eventual
strict monotonicity of `Set.compCount 3 dombiExample` directly from the general criterion. -/
theorem compCount_three_dombiExample_eventual_from_main1 :
    ∃ N : ℕ, StrictMonoOn (compCount 3 dombiExample) (Set.Ici N) := by
  rw [dombiExample_def]
  exact eventually_strictMono_compCount_compl_of_natCount_isLittleO (k := 3) (by decide)
    (α := (1 : ℝ) / 4) (by norm_num) (natCount_dombiForbidden_isLittleO_rpow (by norm_num))

/-- Non-vacuity check across all orders `k ≥ 3`: `dombiForbidden` satisfies
`eventually_strictMono_compCount_compl_of_natCount_isLittleO`, yielding eventual strict
monotonicity of `Set.compCount k dombiExample`. -/
theorem compCount_dombiExample_eventual_from_main1 {k : ℕ} (hk : 3 ≤ k) :
    ∃ N : ℕ, StrictMonoOn (compCount k dombiExample) (Set.Ici N) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_real]
  have hα_pos : (0 : ℝ) < ((k : ℝ) - 2) / (2 * k) :=
    div_pos (by linarith only [hk_real]) (by positivity)
  have hα_lt : ((k : ℝ) - 2) / (2 * k) < ((k : ℝ) - 2) / k := by
    rw [div_lt_div_iff₀ (by positivity) hk_pos]
    nlinarith
  rw [dombiExample_def]
  exact eventually_strictMono_compCount_compl_of_natCount_isLittleO hk hα_lt
    (natCount_dombiForbidden_isLittleO_rpow hα_pos)

end MainTheoremAndRefutation

end Papers.arxiv_2212_12473

end
