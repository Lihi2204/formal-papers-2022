module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pramod Kumar Kewat, Nilay Kumar Mondal, "A
   class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
   codes via Gray map", arXiv:2205.06470 (v1), https://arxiv.org/abs/2205.06470. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06470.WeightDistributionTable32

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Section 3 Examples and Counterexamples

This module formalizes the four concrete Lee weight enumerator examples in Section 3 of Pramod
Kumar Kewat and Nilay Kumar Mondal, *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes
using simplicial complexes and minimal codes via Gray map* (`arXiv:2205.06470v1`), together with
compiling Lean counterexamples to the two Section 3 statement discrepancies:

1. **Section 3 Examples 1–4**:
   * `section3_example1`: $m = 3$, $D = \{0, 1\}$, $E = \{0, 2\}$, $F = \{1, 2\}$ (1-indexed
     $\{1,2\}, \{1,3\}, \{2,3\}$ in the source), yielding
     $X^{128} + 2 X^{96} Y^{32} + 250 X^{64} Y^{64} + 2 X^{32} Y^{96} + Y^{128}$.
   * `section3_example2`: $m = 3$, $D = \{0\}$, $E = \{1\}$, $F = \{2\}$, yielding the 9-Lee-weight
     enumerator of degree $432$.
   * `section3_example3`: $m = 4$, $D = \{0, 1, 2\}$, $E = \{0, 1, 3\}$, $F = \{0, 2, 3\}$, yielding
     $X^{1024} + 2 X^{768} Y^{256} + 2042 X^{512} Y^{512} + 2 X^{256} Y^{768} + Y^{1024}$.
   * `section3_example4`: $m = 4$, $D = \{0, 1\}$, $E = \{1, 2\}$, $F = \{2, 3\}$, yielding the
     9-Lee-weight enumerator of degree $3456$.
2. **Section 3 Counterexamples**:
   * `lemma3_1_literal_sum_counterexample`: for $m = 2$, $D = \{0\}$, $E = \{1\}$, the literal
     printed sum $\sum_{i=1}^{3} T'_i$ equals $2 \neq (2^2 - 2^{2 - |E|})(2^2 - 2) = 4$.
   * `table3_2_equal_EF_counterexample`: for $m = 2$, $D = E = F = \{0\}$, we have
     $|D| = |E| = |F| = m - 1$ with $m > 1$, yet the frequencies at Lee weights $8$, $4$, and $12$
     are $30$, $0$, and $0$ rather than $2^{3m - 1} - 6 = 26$, $2$, and $2$.

## Source correspondence

* Section 3, Example 1: `section3_example1`.
* Section 3, Example 2: `section3_example2`.
* Section 3, Example 3: `section3_example3`.
* Section 3, Example 4: `section3_example4`.
* Section 3, Lemma 3.1(2) & Table 3.2 errata witnesses: `lemma3_1_literal_sum_counterexample`,
  `table3_2_equal_EF_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for details of the two Section 3 discrepancies witnessed
by `lemma3_1_literal_sum_counterexample` and `table3_2_equal_EF_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2205_06470

open Finset MvPolynomial TauCeti

private lemma tableLeeWeightNat_eq_of_card {m d e f : ℕ} {D E F : Finset (Fin m)}
    (hD : D.card = d) (hE : E.card = e) (hF : F.card = f) (k : Fin 13) :
    tableLeeWeightNat m D E F k =
      let L : ℚ := ((2 ^ m - 2 ^ d) * (2 ^ m - 2 ^ e) * (2 ^ m - 2 ^ f) : ℕ)
      let d2 : ℚ := (2 : ℚ) ^ d
      let e2 : ℚ := (2 : ℚ) ^ e
      let f2 : ℚ := (2 : ℚ) ^ f
      let md : ℚ := (2 : ℚ) ^ m - d2
      let me : ℚ := (2 : ℚ) ^ m - e2
      let mf : ℚ := (2 : ℚ) ^ m - f2
      (match k with
      | 0 => (0 : ℚ)
      | 1 => L
      | 2 => L + md * e2 * mf
      | 3 => L + (1 / 2 : ℚ) * (md * me * f2)
      | 4 => L + (1 / 2 : ℚ) * (md * me * f2 - md * e2 * f2)
      | 5 => L - (1 / 2 : ℚ) * (md * e2 * f2)
      | 6 => L - md * e2 * f2
      | 7 => L + d2 * me * mf
      | 8 => L - d2 * e2 * mf
      | 9 => L - (1 / 2 : ℚ) * (d2 * me * f2)
      | 10 => L - (1 / 2 : ℚ) * (d2 * me * f2 - d2 * e2 * f2)
      | 11 => L + (1 / 2 : ℚ) * (d2 * e2 * f2)
      | 12 => L + d2 * e2 * f2).num.toNat := by
  rw [tableLeeWeightNat_def, tableLeeWeight_def, card_definingSet, hD, hE, hF]
  rfl

/-- Section 3, Example 1: for `m = 3` and `D = {0, 1}`, `E = {0, 2}`, `F = {1, 2}`, the
homogeneous Lee weight enumerator of `C_L` is
`X^128 + 2 X^96 Y^32 + 250 X^64 Y^64 + 2 X^32 Y^96 + Y^128`. -/
theorem section3_example1 :
    let D : Finset (Fin 3) := {0, 1}
    let E : Finset (Fin 3) := {0, 2}
    let F : Finset (Fin 3) := {1, 2}
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      X 0 ^ 128 + C 2 * X 0 ^ 96 * X 1 ^ 32 + C 250 * X 0 ^ 64 * X 1 ^ 64 +
        C 2 * X 0 ^ 32 * X 1 ^ 96 + X 1 ^ 128 := by
  intro D E F
  have hne : E ≠ F := by decide
  rw [leeWeightEnumerator_of_card_eq_sub_one (by decide) (by decide) (by decide) (by decide)]
  simp only [hne, ↓reduceIte]
  norm_num

/-- Section 3, Example 2: for `m = 3` and `D = {0}`, `E = {1}`, `F = {2}`, the homogeneous Lee
weight enumerator of `C_L` is
`X^432 + 11 X^240 Y^192 + 24 X^228 Y^204 + 6 X^224 Y^208 + 416 X^216 Y^216 + 36 X^212 Y^220
+ 6 X^208 Y^224 + 2 X^192 Y^240 + 4 X^180 Y^252 + 6 X^144 Y^288`. -/
theorem section3_example2 :
    let D : Finset (Fin 3) := {0}
    let E : Finset (Fin 3) := {1}
    let F : Finset (Fin 3) := {2}
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      X 0 ^ 432 + C 11 * X 0 ^ 240 * X 1 ^ 192 + C 24 * X 0 ^ 228 * X 1 ^ 204 +
        C 6 * X 0 ^ 224 * X 1 ^ 208 + C 416 * X 0 ^ 216 * X 1 ^ 216 +
        C 36 * X 0 ^ 212 * X 1 ^ 220 + C 6 * X 0 ^ 208 * X 1 ^ 224 +
        C 2 * X 0 ^ 192 * X 1 ^ 240 + C 4 * X 0 ^ 180 * X 1 ^ 252 +
        C 6 * X 0 ^ 144 * X 1 ^ 288 := by
  intro D E F
  have hD : D.card = 1 := by decide
  have hE : E.card = 1 := by decide
  have hF : F.card = 1 := by decide
  have hU : (E ∪ F).card = 2 := by decide
  have hI : (E ∩ F).card = 0 := by decide
  have hL : (definingSet D E F).card = 216 := by
    rw [card_definingSet, hD, hE, hF]
    norm_num
  have h := card_ker_mul_leeWeightEnumerator
    (by decide : D ≠ Finset.univ) (by decide : E ≠ Finset.univ) (by decide : F ≠ Finset.univ)
  have hite : (if D.card = 3 - 1 ∧ E.card = 3 - 1 then (2 : ℤ) else 1) = 1 := by decide
  rw [hite, map_one, one_mul] at h
  rw [h, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [tableLeeWeightNat_eq_of_card hD hE hF, tablePreimageFreq_def, hD, hE, hF, hU, hI, hL]
  norm_num
  ring

/-- Section 3, Example 3: for `m = 4` and `D = {0, 1, 2}`, `E = {0, 1, 3}`, `F = {0, 2, 3}`, the
homogeneous Lee weight enumerator of `C_L` is
`X^1024 + 2 X^768 Y^256 + 2042 X^512 Y^512 + 2 X^256 Y^768 + Y^1024`. -/
theorem section3_example3 :
    let D : Finset (Fin 4) := {0, 1, 2}
    let E : Finset (Fin 4) := {0, 1, 3}
    let F : Finset (Fin 4) := {0, 2, 3}
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      X 0 ^ 1024 + C 2 * X 0 ^ 768 * X 1 ^ 256 + C 2042 * X 0 ^ 512 * X 1 ^ 512 +
        C 2 * X 0 ^ 256 * X 1 ^ 768 + X 1 ^ 1024 := by
  intro D E F
  have hne : E ≠ F := by decide
  rw [leeWeightEnumerator_of_card_eq_sub_one (by decide) (by decide) (by decide) (by decide)]
  simp only [hne, ↓reduceIte]
  norm_num

/-- Section 3, Example 4: for `m = 4` and `D = {0, 1}`, `E = {1, 2}`, `F = {2, 3}`, the
homogeneous Lee weight enumerator of `C_L` is
`X^3456 + 11 X^1920 Y^1536 + 24 X^1824 Y^1632 + 6 X^1792 Y^1664 + 4000 X^1728 Y^1728
+ 36 X^1696 Y^1760 + 6 X^1664 Y^1792 + 2 X^1536 Y^1920 + 4 X^1440 Y^2016 + 6 X^1152 Y^2304`. -/
theorem section3_example4 :
    let D : Finset (Fin 4) := {0, 1}
    let E : Finset (Fin 4) := {1, 2}
    let F : Finset (Fin 4) := {2, 3}
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      X 0 ^ 3456 + C 11 * X 0 ^ 1920 * X 1 ^ 1536 + C 24 * X 0 ^ 1824 * X 1 ^ 1632 +
        C 6 * X 0 ^ 1792 * X 1 ^ 1664 + C 4000 * X 0 ^ 1728 * X 1 ^ 1728 +
        C 36 * X 0 ^ 1696 * X 1 ^ 1760 + C 6 * X 0 ^ 1664 * X 1 ^ 1792 +
        C 2 * X 0 ^ 1536 * X 1 ^ 1920 + C 4 * X 0 ^ 1440 * X 1 ^ 2016 +
        C 6 * X 0 ^ 1152 * X 1 ^ 2304 := by
  intro D E F
  have hD : D.card = 2 := by decide
  have hE : E.card = 2 := by decide
  have hF : F.card = 2 := by decide
  have hU : (E ∪ F).card = 3 := by decide
  have hI : (E ∩ F).card = 1 := by decide
  have hL : (definingSet D E F).card = 1728 := by
    rw [card_definingSet, hD, hE, hF]
    norm_num
  have h := card_ker_mul_leeWeightEnumerator
    (by decide : D ≠ Finset.univ) (by decide : E ≠ Finset.univ) (by decide : F ≠ Finset.univ)
  have hite : (if D.card = 4 - 1 ∧ E.card = 4 - 1 then (2 : ℤ) else 1) = 1 := by decide
  rw [hite, map_one, one_mul] at h
  rw [h, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [tableLeeWeightNat_eq_of_card hD hE hF, tablePreimageFreq_def, hD, hE, hF, hU, hI, hL]
  norm_num
  ring

/-- Counterexample to the literal summation limits `i = 1..3` in Lemma 3.1(2): for `m = 2`,
`D = {0}`, and `E = {1}`, the sum over `i ∈ {1, 2, 3}` equals `2` rather than `4`. -/
theorem lemma3_1_literal_sum_counterexample :
    let D : Finset (Fin 2) := {0}
    let E : Finset (Fin 2) := {1}
    (∑ i ∈ ({1, 2, 3} : Finset ℤ), (symmDiffPairCount 2 D E 0 i : ℤ)) = 2 ∧
      ((2 : ℤ) ^ 2 - (2 : ℤ) ^ (2 - E.card)) * ((2 : ℤ) ^ 2 - 2) = 4 ∧
      (∑ i ∈ ({1, 2, 3} : Finset ℤ), (symmDiffPairCount 2 D E 0 i : ℤ)) ≠
        ((2 : ℤ) ^ 2 - (2 : ℤ) ^ (2 - E.card)) * ((2 : ℤ) ^ 2 - 2) := by
  decide

/-- Counterexample to Table 3.2 when `E = F`: for `m = 2` and `D = E = F = {0}`, all standing
hypotheses (`1 < m`, `Δ_D, Δ_E, Δ_F ≠ ℤ_2^m`, `|D| = |E| = |F| = m - 1`) hold, yet the
frequencies at Lee weights `8`, `4`, and `12` are `30`, `0`, and `0` rather than `26`, `2`,
and `2`. -/
theorem table3_2_equal_EF_counterexample :
    let D : Finset (Fin 2) := {0}
    1 < 2 ∧ D ≠ Finset.univ ∧ D.card = 2 - 1 ∧
      (simplicialMixedCode D D D :
        Set ({l // l ∈ definingSet D D D} → DualNumber (ZMod 2))).leeWeightDistribution
        (2 ^ (3 * 2 - 3)) = 30 ∧
      2 ^ (3 * 2 - 1) - 6 = 26 ∧
      (simplicialMixedCode D D D :
        Set ({l // l ∈ definingSet D D D} → DualNumber (ZMod 2))).leeWeightDistribution
        (2 ^ (3 * 2 - 4)) = 0 ∧
      (simplicialMixedCode D D D :
        Set ({l // l ∈ definingSet D D D} → DualNumber (ZMod 2))).leeWeightDistribution
        (2 ^ (3 * 2 - 3) + 2 ^ (3 * 2 - 4)) = 0 := by
  intro D
  have hm : 1 < 2 := by decide
  have hne : D ≠ Finset.univ := by decide
  have hcard : D.card = 2 - 1 := by decide
  have hw8 := leeWeightDistribution_of_card_eq_sub_one hm hcard hcard hcard (2 ^ (3 * 2 - 3))
  have hw4 := leeWeightDistribution_of_card_eq_sub_one hm hcard hcard hcard (2 ^ (3 * 2 - 4))
  have hw12 := leeWeightDistribution_of_card_eq_sub_one hm hcard hcard hcard
    (2 ^ (3 * 2 - 3) + 2 ^ (3 * 2 - 4))
  refine ⟨hm, hne, hcard, ?_, by decide, ?_, ?_⟩
  · rw [hw8]
    decide
  · rw [hw4]
    decide
  · rw [hw12]
    decide

end Papers.arxiv_2205_06470
