module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pramod Kumar Kewat, Nilay Kumar Mondal, "A
   class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
   codes via Gray map", arXiv:2205.06470 (v2), https://arxiv.org/abs/2205.06470. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06470.MixedRingCode

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lee Weight Distribution of Simplicial-Complex Codes over $\mathbb{Z}_2\mathbb{Z}_2[u]$

This module formalizes Section 3 (Lemma 3.1, Table 3.1, Theorem 3.2, and Remark 3.3) of Pramod
Kumar Kewat and Nilay Kumar Mondal, *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes
using simplicial complexes and minimal codes via Gray map* (`arXiv:2205.06470v2`).

## Main declarations

* **Lemma 3.1**: `card_not_disjoint_not_disjoint_eq`, `card_not_disjoint_disjoint_eq`,
  `card_disjoint_not_disjoint_eq`, `sum_symmDiffPairCount_zero_eq`.
* **Table 3.1 weights and preimage frequencies**: `tableLeeWeight`, `tableLeeWeightNat`,
  `tablePreimageFreq`, `piece`, `leeWeight_codewordMap_of_mem_piece`,
  `sum_tablePreimageFreq_eq_pow`, `card_piece_eq_tablePreimageFreq`,
  `card_filter_leeWeight_codewordMap`.
* **Theorem 3.2 and Remark 3.3**: `card_ker_codewordMap`, `card_simplicialMixedCode`,
  `card_ker_mul_leeWeightDistribution`, `leeWeightDistribution_simplicialMixedCode`,
  `leeWeightDistribution_simplicialMixedCode_rat`, `card_ker_mul_leeWeightEnumerator`.

## Formalization Notes

In Lemma 3.1(2), the literal summation limits $i = 1 \dots 3$ omit
$i = 0$ and include $i = 3$ (where $T'_3 = 0$); `sum_symmDiffPairCount_zero_eq` formalizes the
intended sum over $i \in \{0, 1, 2\}$, and `lemma3_1_literal_sum_counterexample` in
`Papers/arxiv_2205_06470/WeightExamples.lean` gives an explicit counterexample to $i \in [1, 3]$.
See also `Papers/arxiv_2205_06470/WeightDistributionTable32.lean` for Table 3.2.
-/

public section

namespace Papers.arxiv_2205_06470

open Finset TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport)

/-! ### 1. Disjointness and Symmetric-Difference Identities (Lemma 3.1) -/

private lemma sub_card_eq_sub_union_add_sub_inter {m : ℕ} (D E : Finset (Fin m)) :
    m - E.card = (m - (D ∪ E).card) + (D.card - (D ∩ E).card) := by
  have h1 : (D ∩ E).card ≤ D.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (D ∪ E).card + (D ∩ E).card = D.card + E.card :=
    Finset.card_union_add_card_inter D E
  have h3 : (D ∪ E).card ≤ m := by
    simpa using Finset.card_le_univ (D ∪ E)
  omega

/-- Number of subsets of `Fin m` intersecting both `D` and `E`, in `ℤ`. -/
theorem card_not_disjoint_not_disjoint_eq {m : ℕ} (D E : Finset (Fin m)) :
    ((Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D = 0 ∧ disjointChar X E = 0).card : ℤ) =
      (2 : ℤ) ^ m - (2 : ℤ) ^ (m - (D ∪ E).card) *
        ((2 : ℤ) ^ (D.card - (D ∩ E).card) + (2 : ℤ) ^ (E.card - (D ∩ E).card) - 1) := by
  rw [card_filter_not_disjoint_not_disjoint]
  have ha : 1 ≤ 2 ^ (D.card - (D ∩ E).card) := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ (E.card - (D ∩ E).card) := Nat.one_le_two_pow
  have hab : 1 ≤ 2 ^ (D.card - (D ∩ E).card) + 2 ^ (E.card - (D ∩ E).card) := by omega
  have hD : 2 ^ (m - D.card) = 2 ^ (m - (D ∪ E).card) * 2 ^ (E.card - (D ∩ E).card) := by
    rw [sub_card_eq_sub_union_add_sub_inter E D, Finset.union_comm E D, Finset.inter_comm E D,
      pow_add]
  have hE : 2 ^ (m - E.card) = 2 ^ (m - (D ∪ E).card) * 2 ^ (D.card - (D ∩ E).card) := by
    rw [sub_card_eq_sub_union_add_sub_inter D E, pow_add]
  have hsub : Dᶜ.powerset ∩ Eᶜ.powerset = (D ∪ E)ᶜ.powerset := by
    ext X
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right,
      Finset.disjoint_union_right]
  have hunion : (Dᶜ.powerset ∪ Eᶜ.powerset).card =
      2 ^ (m - (D ∪ E).card) *
        (2 ^ (D.card - (D ∩ E).card) + 2 ^ (E.card - (D ∩ E).card) - 1) := by
    rw [Finset.card_union, hsub, Finset.card_powerset, Finset.card_powerset,
      Finset.card_powerset, Finset.card_compl, Finset.card_compl, Finset.card_compl,
      Fintype.card_fin, hD, hE]
    have hle1 : 2 ^ (m - (D ∪ E).card) ≤
        2 ^ (m - (D ∪ E).card) * 2 ^ (E.card - (D ∩ E).card) +
          2 ^ (m - (D ∪ E).card) * 2 ^ (D.card - (D ∩ E).card) :=
      Nat.le_add_left_of_le (Nat.le_mul_of_pos_right _ (by omega))
    zify [hab, hle1]
    ring
  have hle : 2 ^ (m - (D ∪ E).card) *
      (2 ^ (D.card - (D ∩ E).card) + 2 ^ (E.card - (D ∩ E).card) - 1) ≤ 2 ^ m := by
    rw [← hunion]
    calc
      (Dᶜ.powerset ∪ Eᶜ.powerset).card ≤ (Finset.univ : Finset (Finset (Fin m))).card :=
        Finset.card_le_univ _
      _ = 2 ^ m := by simp
  zify [hab, hle]

/-- Number of subsets of `Fin m` not disjoint from `D` and disjoint from `E`, in `ℤ`. -/
theorem card_not_disjoint_disjoint_eq {m : ℕ} (D E : Finset (Fin m)) :
    ((Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D = 0 ∧ disjointChar X E = 1).card : ℤ) =
      (2 : ℤ) ^ (m - (D ∪ E).card) * ((2 : ℤ) ^ (D.card - (D ∩ E).card) - 1) := by
  rw [card_filter_not_disjoint_disjoint]
  have ha : 1 ≤ 2 ^ (D.card - (D ∩ E).card) := Nat.one_le_two_pow
  zify [ha]

/-- Number of subsets of `Fin m` disjoint from `D` and not disjoint from `E`, in `ℤ`. -/
theorem card_disjoint_not_disjoint_eq {m : ℕ} (D E : Finset (Fin m)) :
    ((Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D = 1 ∧ disjointChar X E = 0).card : ℤ) =
      (2 : ℤ) ^ (m - (D ∪ E).card) * ((2 : ℤ) ^ (E.card - (D ∩ E).card) - 1) := by
  rw [card_filter_disjoint_not_disjoint]
  have hb : 1 ≤ 2 ^ (E.card - (D ∩ E).card) := Nat.one_le_two_pow
  zify [hb]

/-- Sum of `symmDiffPairCount m D E 0 i` over `i ∈ ({0, 1, 2} : Finset ℤ)`. -/
theorem sum_symmDiffPairCount_zero_eq (m : ℕ) (D E : Finset (Fin m)) :
    (∑ i ∈ ({0, 1, 2} : Finset ℤ), (symmDiffPairCount m D E 0 i : ℤ)) =
      ((2 : ℤ) ^ m - (2 : ℤ) ^ (m - E.card)) * ((2 : ℤ) ^ m - 2) :=
  sum_symmDiffPairCount_zero m D E

/-! ### 2. Table 3.1 Lee Weights and Preimage Frequencies -/

/-- The 13 Lee weights appearing in Table 3.1 for `D, E, F ⊆ Fin m`. -/
@[nolint defsWithUnderscore]
def tableLeeWeight (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) : ℚ :=
  let L : ℚ := ((definingSet D E F).card : ℚ)
  let d2 : ℚ := (2 : ℚ) ^ D.card
  let e2 : ℚ := (2 : ℚ) ^ E.card
  let f2 : ℚ := (2 : ℚ) ^ F.card
  let md : ℚ := (2 : ℚ) ^ m - d2
  let me : ℚ := (2 : ℚ) ^ m - e2
  let mf : ℚ := (2 : ℚ) ^ m - f2
  match k with
  | 0 => 0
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
  | 12 => L + d2 * e2 * f2

/-- Definitional unfolding of `tableLeeWeight`. -/
theorem tableLeeWeight_def (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) :
    tableLeeWeight m D E F k =
      let L : ℚ := ((definingSet D E F).card : ℚ)
      let d2 : ℚ := (2 : ℚ) ^ D.card
      let e2 : ℚ := (2 : ℚ) ^ E.card
      let f2 : ℚ := (2 : ℚ) ^ F.card
      let md : ℚ := (2 : ℚ) ^ m - d2
      let me : ℚ := (2 : ℚ) ^ m - e2
      let mf : ℚ := (2 : ℚ) ^ m - f2
      match k with
      | 0 => 0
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
      | 12 => L + d2 * e2 * f2 := by
  rfl

/-- The 13 preimage frequencies in `ℤ` corresponding to the rows of Table 3.1. -/
@[nolint defsWithUnderscore]
def tablePreimageFreq (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) : ℤ :=
  let M : ℤ := (2 : ℤ) ^ m
  let d : ℤ := (2 : ℤ) ^ (m - D.card)
  let e : ℤ := (2 : ℤ) ^ (m - E.card)
  let f : ℤ := (2 : ℤ) ^ (m - F.card)
  let u : ℤ := (2 : ℤ) ^ (m - (E ∪ F).card)
  let e1 : ℤ := (2 : ℤ) ^ (E.card - (E ∩ F).card)
  let f1 : ℤ := (2 : ℤ) ^ (F.card - (E ∩ F).card)
  let f2 : ℤ := M - e
  let f4 : ℤ := M - u * (e1 + f1 - 1)
  let f5 : ℤ := u * (f1 - 1)
  let f8_11 : ℤ := (M - f) * (M - 2)
  let f12 : ℤ := M * (f - 1) + e * (1 + u - (2 : ℤ) ^ (m + 1 - F.card))
  let f16 : ℤ := M - u * (e1 + f1 - 1)
  let f17 : ℤ := u * (f1 - 1)
  let f20 : ℤ := M - d
  let f22 : ℤ := (M - d) * (M - e)
  let f23 : ℤ := (d - 1) * (M - e)
  let f24 : ℤ := (M - d) * (e - 1)
  let f26_29 : ℤ := (M - d) * (M - 1)
  let f30 : ℤ := (d - 1) * (M - u * (e1 + f1 - 1))
  let f31 : ℤ := (d - 1) * (u * (f1 - 1))
  let f34_41 : ℤ := (M - d) * (M - 1) * (M - 2)
  let f42_45 : ℤ := (d - 1) * ((M - f) * (M - 2))
  let f46 : ℤ := (d - 1) * (M * (f - 1) + e * (1 + u - (2 : ℤ) ^ (m + 1 - F.card)))
  let f50_53 : ℤ := (M - d) * (M - 1)
  let f54 : ℤ := (d - 1) * (M - u * (e1 + f1 - 1))
  let f55 : ℤ := (d - 1) * (u * (f1 - 1))
  match k with
  | 0 => 1
  | 1 =>
    f2 + f4 + f5 + f8_11 + f12 + f16 + f17 + f20 + f22 + f23 + f24 + f26_29 +
      f30 + f31 + f34_41 + f42_45 + f46 + f50_53 + f54 + f55
  | 2 => e - 1
  | 3 => 2 * (u * (e1 - 1))
  | 4 => 2 * (u - 1)
  | 5 => 2 * (e - 1) * (f - u)
  | 6 => (e - 2) * (u - 1)
  | 7 => d - 1
  | 8 => (d - 1) * (e - 1)
  | 9 => 2 * (d - 1) * (u * (e1 - 1))
  | 10 => 2 * (d - 1) * (u - 1)
  | 11 => (d - 1) * (2 * (e - 1) * (f - u))
  | 12 => (d - 1) * ((e - 2) * (u - 1))

/-- Definitional unfolding of `tablePreimageFreq`. -/
theorem tablePreimageFreq_def (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) :
    tablePreimageFreq m D E F k =
      let M : ℤ := (2 : ℤ) ^ m
      let d : ℤ := (2 : ℤ) ^ (m - D.card)
      let e : ℤ := (2 : ℤ) ^ (m - E.card)
      let f : ℤ := (2 : ℤ) ^ (m - F.card)
      let u : ℤ := (2 : ℤ) ^ (m - (E ∪ F).card)
      let e1 : ℤ := (2 : ℤ) ^ (E.card - (E ∩ F).card)
      let f1 : ℤ := (2 : ℤ) ^ (F.card - (E ∩ F).card)
      let f2 : ℤ := M - e
      let f4 : ℤ := M - u * (e1 + f1 - 1)
      let f5 : ℤ := u * (f1 - 1)
      let f8_11 : ℤ := (M - f) * (M - 2)
      let f12 : ℤ := M * (f - 1) + e * (1 + u - (2 : ℤ) ^ (m + 1 - F.card))
      let f16 : ℤ := M - u * (e1 + f1 - 1)
      let f17 : ℤ := u * (f1 - 1)
      let f20 : ℤ := M - d
      let f22 : ℤ := (M - d) * (M - e)
      let f23 : ℤ := (d - 1) * (M - e)
      let f24 : ℤ := (M - d) * (e - 1)
      let f26_29 : ℤ := (M - d) * (M - 1)
      let f30 : ℤ := (d - 1) * (M - u * (e1 + f1 - 1))
      let f31 : ℤ := (d - 1) * (u * (f1 - 1))
      let f34_41 : ℤ := (M - d) * (M - 1) * (M - 2)
      let f42_45 : ℤ := (d - 1) * ((M - f) * (M - 2))
      let f46 : ℤ := (d - 1) * (M * (f - 1) + e * (1 + u - (2 : ℤ) ^ (m + 1 - F.card)))
      let f50_53 : ℤ := (M - d) * (M - 1)
      let f54 : ℤ := (d - 1) * (M - u * (e1 + f1 - 1))
      let f55 : ℤ := (d - 1) * (u * (f1 - 1))
      match k with
      | 0 => 1
      | 1 =>
        f2 + f4 + f5 + f8_11 + f12 + f16 + f17 + f20 + f22 + f23 + f24 + f26_29 +
          f30 + f31 + f34_41 + f42_45 + f46 + f50_53 + f54 + f55
      | 2 => e - 1
      | 3 => 2 * (u * (e1 - 1))
      | 4 => 2 * (u - 1)
      | 5 => 2 * (e - 1) * (f - u)
      | 6 => (e - 2) * (u - 1)
      | 7 => d - 1
      | 8 => (d - 1) * (e - 1)
      | 9 => 2 * (d - 1) * (u * (e1 - 1))
      | 10 => 2 * (d - 1) * (u - 1)
      | 11 => (d - 1) * (2 * (e - 1) * (f - u))
      | 12 => (d - 1) * ((e - 2) * (u - 1)) := by
  rfl

/-- Auxiliary case classifier `(0..6)` for `(q, r)` pairs in Table 3.1. -/
@[nolint defsWithUnderscore]
def classifyQR {m : ℕ} (E F : Finset (Fin m)) (q r : Fin m → ZMod 2) : Fin 7 :=
  let χE := fun x ↦ disjointChar (wordSupport x) E
  let χF := disjointChar (wordSupport q) F
  if q = 0 then
    if r = 0 then 0
    else if χE r = 1 then 1 else 6
  else if r = 0 ∨ r = q then
    if χF = 1 then (if χE q = 0 then 2 else 3) else 6
  else
    if χF = 1 then
      if χE r + χE (q + r) = 1 then 4
      else if χE r + χE (q + r) = 2 then 5
      else 6
    else 6

/-- Row index `0..12` in Table 3.1 associated with a message vector `a : MixedWord m`. -/
@[nolint defsWithUnderscore]
def classifyPiece {m : ℕ} (D E F : Finset (Fin m)) (a : MixedWord m) : Fin 13 :=
  let p := a.bin
  let χD := disjointChar (wordSupport p) D
  let sub := classifyQR E F a.dualFst a.dualSnd
  if p = 0 then
    match sub with
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 6
    | 6 => 1
  else if χD = 1 then
    match sub with
    | 0 => 7
    | 1 => 8
    | 2 => 9
    | 3 => 10
    | 4 => 11
    | 5 => 12
    | 6 => 1
  else 1

/-- The `k`-th partition cell of `MixedWord m` corresponding to row `k` of Table 3.1. -/
@[nolint defsWithUnderscore]
def piece (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) : Finset (MixedWord m) :=
  Finset.univ.filter fun a ↦ classifyPiece D E F a = k

/-- Definitional unfolding of `piece`. -/
theorem piece_def (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) :
    piece m D E F k = Finset.univ.filter fun a ↦ classifyPiece D E F a = k := by
  rfl

private lemma mem_piece_iff {m : ℕ} {D E F : Finset (Fin m)} {k : Fin 13} {a : MixedWord m} :
    a ∈ piece m D E F k ↔ classifyPiece D E F a = k := by
  simp [piece]

private lemma wordSupport_zero_eq {m : ℕ} :
    wordSupport (0 : Fin m → ZMod 2) = ∅ := by
  ext i
  simp [mem_wordSupport]

private lemma disjointChar_wordSupport_zero {m : ℕ} (S : Finset (Fin m)) :
    disjointChar (wordSupport (0 : Fin m → ZMod 2)) S = 1 := by
  rw [wordSupport_zero_eq]
  simp

private lemma disjointChar_ne_one_iff {α : Type*} [DecidableEq α] (X Y : Finset α) :
    disjointChar X Y ≠ 1 ↔ disjointChar X Y = 0 := by
  rcases disjointChar_zero_or_one X Y with h | h <;> simp [h]

private lemma disjointChar_add_cases {α : Type*} [DecidableEq α] (X₁ X₂ Y : Finset α) :
    (disjointChar X₁ Y = 0 ∧ disjointChar X₂ Y = 0) ∨
      (disjointChar X₁ Y = 1 ∧ disjointChar X₂ Y = 0) ∨
      (disjointChar X₁ Y = 0 ∧ disjointChar X₂ Y = 1) ∨
      (disjointChar X₁ Y = 1 ∧ disjointChar X₂ Y = 1) := by
  rcases disjointChar_zero_or_one X₁ Y with h1 | h1 <;>
    rcases disjointChar_zero_or_one X₂ Y with h2 | h2 <;>
    simp [h1, h2]

private lemma card_definingSet_rat {m : ℕ} (D E F : Finset (Fin m)) :
    ((definingSet D E F).card : ℚ) =
      ((2 : ℚ) ^ m - (2 : ℚ) ^ D.card) *
        ((2 : ℚ) ^ m - (2 : ℚ) ^ E.card) *
        ((2 : ℚ) ^ m - (2 : ℚ) ^ F.card) := by
  rw [card_definingSet]
  have hD : 2 ^ D.card ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by norm_num) (by simpa using Finset.card_le_univ D)
  have hE : 2 ^ E.card ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by norm_num) (by simpa using Finset.card_le_univ E)
  have hF : 2 ^ F.card ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by norm_num) (by simpa using Finset.card_le_univ F)
  push_cast [hD, hE, hF]
  ring

private lemma zmod2_vec_add_self {m : ℕ} (q : Fin m → ZMod 2) : q + q = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize q i = x
  fin_cases x <;> decide

private lemma leeWeight_codewordMap_eq_classifyPiece {m : ℕ} (D E F : Finset (Fin m))
    (a : MixedWord m) :
    (leeWeight (codewordMap D E F a) : ℚ) =
      tableLeeWeight m D E F (classifyPiece D E F a) := by
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r : Fin m → ZMod 2, a = MixedWord.ofTriple p q r :=
    ⟨a.bin, a.dualFst, a.dualSnd, (MixedWord.ofTriple_bin_dualFst_dualSnd a).symm⟩
  rw [leeWeight_codewordMap_eq]
  simp only [MixedWord.ofTriple_bin, MixedWord.ofTriple_dualFst, MixedWord.ofTriple_dualSnd]
  have hL := card_definingSet_rat D E F
  by_cases hp : p = 0
  · subst hp
    by_cases hq : q = 0
    · subst hq
      by_cases hr : r = 0
      · subst hr
        simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
          wordSupport_zero_eq, hL]
        ring
      · by_cases hE : Disjoint (wordSupport r) E <;>
          first
          | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
              wordSupport_zero_eq, hr, hE, hL]; done)
          | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
              wordSupport_zero_eq, hr, hE, hL]; ring)
    · by_cases hF : Disjoint (wordSupport q) F
      · by_cases hr0 : r = 0
        · subst hr0
          by_cases hE : Disjoint (wordSupport q) E <;>
            first
            | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                wordSupport_zero_eq, hq, hF, hE]; done)
            | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                wordSupport_zero_eq, hq, hF, hE]; ring)
        · by_cases hrq : r = q
          · rw [hrq]
            by_cases hE : Disjoint (wordSupport q) E <;>
              first
              | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                  wordSupport_zero_eq, hq, zmod2_vec_add_self, hF, hE]; done)
              | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                  wordSupport_zero_eq, hq, zmod2_vec_add_self, hF, hE]; ring)
          · have hqr : q + r ≠ 0 := by
              intro h
              apply hrq
              have h1 : q + (q + r) = q + 0 := congrArg (q + ·) h
              rw [← add_assoc, zmod2_vec_add_self, zero_add, add_zero] at h1
              exact h1
            by_cases hE1 : Disjoint (wordSupport r) E <;>
              by_cases hE2 : Disjoint (wordSupport (q + r)) E <;>
              first
              | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                  wordSupport_zero_eq, hq, hr0, hrq, hqr, hF, hE1, hE2]; done)
              | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                  wordSupport_zero_eq, hq, hr0, hrq, hqr, hF, hE1, hE2]; ring)
      · simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
          wordSupport_zero_eq, hq, hF]
  · by_cases hD : Disjoint (wordSupport p) D
    · by_cases hq : q = 0
      · subst hq
        by_cases hr : r = 0
        · subst hr
          simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
            wordSupport_zero_eq, hp, hD, hL]
          ring
        · by_cases hE : Disjoint (wordSupport r) E <;>
            first
            | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                wordSupport_zero_eq, hp, hr, hD, hE, hL]; done)
            | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                wordSupport_zero_eq, hp, hr, hD, hE, hL]; ring)
      · by_cases hF : Disjoint (wordSupport q) F
        · by_cases hr0 : r = 0
          · subst hr0
            by_cases hE : Disjoint (wordSupport q) E <;>
              first
              | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                  wordSupport_zero_eq, hp, hq, hD, hF, hE]; done)
              | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                  wordSupport_zero_eq, hp, hq, hD, hF, hE]; ring)
          · by_cases hrq : r = q
            · rw [hrq]
              by_cases hE : Disjoint (wordSupport q) E <;>
                first
                | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                    wordSupport_zero_eq, hp, hq, zmod2_vec_add_self, hD, hF, hE]; done)
                | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                    wordSupport_zero_eq, hp, hq, zmod2_vec_add_self, hD, hF, hE]; ring)
            · have hqr : q + r ≠ 0 := by
                intro h
                apply hrq
                have h1 : q + (q + r) = q + 0 := congrArg (q + ·) h
                rw [← add_assoc, zmod2_vec_add_self, zero_add, add_zero] at h1
                exact h1
              by_cases hE1 : Disjoint (wordSupport r) E <;>
                by_cases hE2 : Disjoint (wordSupport (q + r)) E <;>
                first
                | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                    hp, hq, hr0, hrq, hqr, hD, hF, hE1, hE2]; done)
                | (simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
                    hp, hq, hr0, hrq, hqr, hD, hF, hE1, hE2]; ring)
        · simp [classifyPiece, classifyQR, tableLeeWeight, disjointChar_def,
            hp, hq, hD, hF]
    · simp [classifyPiece, tableLeeWeight, disjointChar_def, hp, hD]

/-- Every word in `piece m D E F k` maps to a codeword of Lee weight `tableLeeWeight m D E F k`. -/
theorem leeWeight_codewordMap_of_mem_piece {m : ℕ} {D E F : Finset (Fin m)} {k : Fin 13}
    {a : MixedWord m} (ha : a ∈ piece m D E F k) :
    (leeWeight (codewordMap D E F a) : ℚ) = tableLeeWeight m D E F k := by
  rw [mem_piece_iff] at ha
  rw [← ha, leeWeight_codewordMap_eq_classifyPiece]

private lemma tablePreimageFreq_one_eq (m : ℕ) (D E F : Finset (Fin m)) :
    tablePreimageFreq m D E F 1 =
      (2 : ℤ) ^ (3 * m) +
        (2 : ℤ) ^ (m - D.card) * (2 : ℤ) ^ (m - E.card) *
          ((2 : ℤ) ^ (m - (E ∪ F).card) - 2 * (2 : ℤ) ^ (m - F.card)) := by
  dsimp [tablePreimageFreq]
  have hF_le : F.card ≤ m := by simpa using Finset.card_le_univ F
  have hexpF1 : (2 : ℤ) ^ (m + 1 - F.card) = 2 * (2 : ℤ) ^ (m - F.card) := by
    have hsub : m + 1 - F.card = (m - F.card) + 1 := by omega
    rw [hsub, pow_succ']
  have hue : (2 : ℤ) ^ (m - (E ∪ F).card) * (2 : ℤ) ^ (E.card - (E ∩ F).card) =
      (2 : ℤ) ^ (m - F.card) := by
    rw [← pow_add, ← sub_card_eq_sub_union_add_sub_inter E F]
  have h3m : (2 : ℤ) ^ (3 * m) = ((2 : ℤ) ^ m) ^ 3 := by
    rw [← pow_mul, mul_comm 3 m]
  rw [hexpF1, h3m]
  ring_nf
  rw [hue]
  ring

/-- The 13 Table 3.1 preimage frequencies sum to `2 ^ (3 * m)`. -/
theorem sum_tablePreimageFreq_eq_pow (m : ℕ) (D E F : Finset (Fin m)) :
    (∑ k : Fin 13, tablePreimageFreq m D E F k) = (2 : ℤ) ^ (3 * m) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  dsimp [tablePreimageFreq]
  have hF_le : F.card ≤ m := by simpa using Finset.card_le_univ F
  have hexpF1 : (2 : ℤ) ^ (m + 1 - F.card) = 2 * (2 : ℤ) ^ (m - F.card) := by
    have hsub : m + 1 - F.card = (m - F.card) + 1 := by omega
    rw [hsub, pow_succ']
  rw [hexpF1]
  ring

private lemma wordSupport_eq_empty_iff {m : ℕ} (w : Fin m → ZMod 2) :
    wordSupport w = ∅ ↔ w = 0 := by
  constructor
  · intro h
    rw [← simplicialIndicator_wordSupport w, h]
    ext i
    simp
  · rintro rfl
    exact wordSupport_zero_eq

private lemma wordSupport_ne_zero_iff {m : ℕ} (w : Fin m → ZMod 2) :
    (wordSupport w).Nonempty ↔ w ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, wordSupport_eq_empty_iff]

private lemma wordSupport_add_zmod2 {m : ℕ} (q r : Fin m → ZMod 2) :
    wordSupport (q + r) = symmDiff (wordSupport q) (wordSupport r) := by
  ext i
  simp only [mem_wordSupport, Pi.add_apply, Finset.mem_symmDiff]
  exact (by decide : ∀ x y : ZMod 2, (x + y ≠ 0 ↔ (x ≠ 0 ∧ ¬ y ≠ 0) ∨ (y ≠ 0 ∧ ¬ x ≠ 0)))
    (q i) (r i)

private lemma card_filter_mixedWord_split {m : ℕ}
    (P : (Fin m → ZMod 2) → Prop) [DecidablePred P]
    (Q : (Fin m → ZMod 2) → (Fin m → ZMod 2) → Prop) [∀ q r, Decidable (Q q r)] :
    (Finset.univ.filter fun a : MixedWord m ↦ P a.bin ∧ Q a.dualFst a.dualSnd).card =
      (Finset.univ.filter P).card *
        (Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
          Q qr.1 qr.2).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun a _ ↦ (a.bin, (a.dualFst, a.dualSnd))) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at ha ⊢
    exact ha
  · intro a₁ _ a₂ _ h
    simp only [Prod.mk.injEq] at h
    exact MixedWord.ext h.1 (by
      rw [← MixedWord.ofTriple_bin_dualFst_dualSnd a₁,
        ← MixedWord.ofTriple_bin_dualFst_dualSnd a₂, h.1, h.2.1, h.2.2])
  · rintro ⟨p, q, r⟩ hpqr
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hpqr
    exact ⟨MixedWord.ofTriple p q r, by simp [hpqr.1, hpqr.2], by simp⟩

private lemma card_filter_bin_eq_zero {m : ℕ} :
    ((Finset.univ.filter fun p : Fin m → ZMod 2 ↦ p = 0).card : ℤ) = 1 := by
  have h : (Finset.univ.filter fun p : Fin m → ZMod 2 ↦ p = 0) = {0} := by
    ext p
    simp
  rw [h]
  simp

private lemma card_filter_bin_disjoint_one {m : ℕ} (D : Finset (Fin m)) :
    ((Finset.univ.filter fun p : Fin m → ZMod 2 ↦
        p ≠ 0 ∧ disjointChar (wordSupport p) D = 1).card : ℤ) =
      (2 : ℤ) ^ (m - D.card) - 1 := by
  have hbij : (Finset.univ.filter fun p : Fin m → ZMod 2 ↦
      p ≠ 0 ∧ disjointChar (wordSupport p) D = 1).card =
      (Finset.univ.filter fun X : Finset (Fin m) ↦
        X.Nonempty ∧ disjointChar X D = 1).card := by
    refine Finset.card_bij (fun p _ ↦ wordSupport p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(wordSupport_ne_zero_iff p).mpr hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      rw [← simplicialIndicator_wordSupport p₁, ← simplicialIndicator_wordSupport p₂, h]
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      refine ⟨simplicialIndicator X, ?_, wordSupport_simplicialIndicator X⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(wordSupport_ne_zero_iff (simplicialIndicator X)).mp
        (by simpa [wordSupport_simplicialIndicator] using hX.1),
        by simpa [wordSupport_simplicialIndicator] using hX.2⟩
  rw [hbij, card_nonempty_disjoint_eq]
  have h1 : 1 ≤ 2 ^ (m - D.card) := Nat.one_le_two_pow
  zify [h1]

private lemma card_qr_zero_zero {m : ℕ} :
    ((Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
        qr.1 = 0 ∧ qr.2 = 0).card : ℤ) = 1 := by
  have h : (Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      qr.1 = 0 ∧ qr.2 = 0) = {(0, 0)} := by
    ext ⟨q, r⟩
    simp
  rw [h]
  simp

private lemma card_qr_zero_disjoint {m : ℕ} (E : Finset (Fin m)) :
    ((Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
        qr.1 = 0 ∧ qr.2 ≠ 0 ∧ disjointChar (wordSupport qr.2) E = 1).card : ℤ) =
      (2 : ℤ) ^ (m - E.card) - 1 := by
  have hbij : (Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      qr.1 = 0 ∧ qr.2 ≠ 0 ∧ disjointChar (wordSupport qr.2) E = 1).card =
      (Finset.univ.filter fun Z : Finset (Fin m) ↦
        Z.Nonempty ∧ disjointChar Z E = 1).card := by
    refine Finset.card_bij (fun qr _ ↦ wordSupport qr.2) ?_ ?_ ?_
    · rintro ⟨q, r⟩ hqr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqr ⊢
      exact ⟨(wordSupport_ne_zero_iff r).mpr hqr.2.1, hqr.2.2⟩
    · rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hq : q₁ = q₂ := h₁.1.trans h₂.1.symm
      have hr : r₁ = r₂ := by
        rw [← simplicialIndicator_wordSupport r₁, ← simplicialIndicator_wordSupport r₂, heq]
      exact Prod.ext hq hr
    · intro Z hZ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
      refine ⟨(0, simplicialIndicator Z), ?_, wordSupport_simplicialIndicator Z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(wordSupport_ne_zero_iff (simplicialIndicator Z)).mp ?_, ?_⟩
      · simpa [wordSupport_simplicialIndicator] using hZ.1
      · simpa [wordSupport_simplicialIndicator] using hZ.2
  rw [hbij, card_nonempty_disjoint_eq]
  have h1 : 1 ≤ 2 ^ (m - E.card) := Nat.one_le_two_pow
  zify [h1]

private lemma card_qr_two_or_eq_not_disjoint {m : ℕ} (E F : Finset (Fin m)) :
    ((Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
        qr.1 ≠ 0 ∧ (qr.2 = 0 ∨ qr.2 = qr.1) ∧
          disjointChar (wordSupport qr.1) F = 1 ∧
          disjointChar (wordSupport qr.1) E = 0).card : ℤ) =
      2 * ((2 : ℤ) ^ (m - (E ∪ F).card) * ((2 : ℤ) ^ (E.card - (E ∩ F).card) - 1)) := by
  have hbij : (Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      qr.1 ≠ 0 ∧ (qr.2 = 0 ∨ qr.2 = qr.1) ∧
        disjointChar (wordSupport qr.1) F = 1 ∧
        disjointChar (wordSupport qr.1) E = 0).card =
      ((Finset.univ.filter fun Y : Finset (Fin m) ↦
        disjointChar Y E = 0 ∧ disjointChar Y F = 1) ×ˢ
        (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun qr _ ↦ (wordSupport qr.1, decide (qr.2 = qr.1))) ?_ ?_ ?_
    · rintro ⟨q, r⟩ hqr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
        at hqr ⊢
      exact ⟨hqr.2.2.2, hqr.2.2.1⟩
    · rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        decide_eq_decide] at h₁ h₂ heq
      have hq : q₁ = q₂ := by
        rw [← simplicialIndicator_wordSupport q₁, ← simplicialIndicator_wordSupport q₂, heq.1]
      have hr : r₁ = r₂ := by
        rcases h₁.2.1 with hr1 | hr1 <;> rcases h₂.2.1 with hr2 | hr2
        · exact hr1.trans hr2.symm
        · exact absurd (hr1.symm.trans (heq.2.mpr hr2)).symm h₁.1
        · exact absurd (hr2.symm.trans (heq.2.mp hr1)).symm h₂.1
        · rw [hr1, hr2, hq]
      exact Prod.ext hq hr
    · rintro ⟨Y, b⟩ hYb
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        at hYb
      have hYne : Y.Nonempty := by
        obtain ⟨i, hiY, _⟩ := Finset.not_disjoint_iff.mp ((disjointChar_eq_zero_iff Y E).mp hYb.1)
        exact ⟨i, hiY⟩
      have hqne : simplicialIndicator Y ≠ 0 := by
        rw [← wordSupport_ne_zero_iff, wordSupport_simplicialIndicator]
        exact hYne
      cases b
      · refine ⟨(simplicialIndicator Y, 0), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordSupport_simplicialIndicator,
            hYb.1, hYb.2, true_or, and_self, and_true]
          exact hqne
        · simp [wordSupport_simplicialIndicator, hqne.symm]
      · refine ⟨(simplicialIndicator Y, simplicialIndicator Y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordSupport_simplicialIndicator,
            hYb.1, hYb.2, or_true, and_self, and_true]
          exact hqne
        · simp [wordSupport_simplicialIndicator]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul,
    card_not_disjoint_disjoint_eq E F]
  push_cast
  ring

private lemma card_qr_two_or_eq_disjoint {m : ℕ} (E F : Finset (Fin m)) :
    ((Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
        qr.1 ≠ 0 ∧ (qr.2 = 0 ∨ qr.2 = qr.1) ∧
          disjointChar (wordSupport qr.1) F = 1 ∧
          disjointChar (wordSupport qr.1) E = 1).card : ℤ) =
      2 * ((2 : ℤ) ^ (m - (E ∪ F).card) - 1) := by
  have hbij : (Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      qr.1 ≠ 0 ∧ (qr.2 = 0 ∨ qr.2 = qr.1) ∧
        disjointChar (wordSupport qr.1) F = 1 ∧
        disjointChar (wordSupport qr.1) E = 1).card =
      ((Finset.univ.filter fun Y : Finset (Fin m) ↦
        Y.Nonempty ∧ disjointChar Y E * disjointChar Y F = 1) ×ˢ
        (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun qr _ ↦ (wordSupport qr.1, decide (qr.2 = qr.1))) ?_ ?_ ?_
    · rintro ⟨q, r⟩ hqr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
        at hqr ⊢
      exact ⟨(wordSupport_ne_zero_iff q).mpr hqr.1, by rw [hqr.2.2.2, hqr.2.2.1, mul_one]⟩
    · rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        decide_eq_decide] at h₁ h₂ heq
      have hq : q₁ = q₂ := by
        rw [← simplicialIndicator_wordSupport q₁, ← simplicialIndicator_wordSupport q₂, heq.1]
      have hr : r₁ = r₂ := by
        rcases h₁.2.1 with hr1 | hr1 <;> rcases h₂.2.1 with hr2 | hr2
        · exact hr1.trans hr2.symm
        · exact absurd (hr1.symm.trans (heq.2.mpr hr2)).symm h₁.1
        · exact absurd (hr2.symm.trans (heq.2.mp hr1)).symm h₂.1
        · rw [hr1, hr2, hq]
      exact Prod.ext hq hr
    · rintro ⟨Y, b⟩ hYb
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        at hYb
      have hEF : disjointChar Y E = 1 ∧ disjointChar Y F = 1 := by
        rcases disjointChar_zero_or_one Y E with hE | hE <;>
          rcases disjointChar_zero_or_one Y F with hF | hF <;>
          simp [hE, hF] at hYb ⊢
      have hqne : simplicialIndicator Y ≠ 0 := by
        rw [← wordSupport_ne_zero_iff, wordSupport_simplicialIndicator]
        exact hYb.1
      cases b
      · refine ⟨(simplicialIndicator Y, 0), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordSupport_simplicialIndicator,
            hEF.1, hEF.2, true_or, and_self, and_true]
          exact hqne
        · simp [wordSupport_simplicialIndicator, hqne.symm]
      · refine ⟨(simplicialIndicator Y, simplicialIndicator Y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordSupport_simplicialIndicator,
            hEF.1, hEF.2, or_true, and_self, and_true]
          exact hqne
        · simp [wordSupport_simplicialIndicator]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    card_nonempty_disjoint_two_eq E F]
  have h1 : 1 ≤ 2 ^ (m - (E ∪ F).card) := Nat.one_le_two_pow
  zify [h1]
  ring

private lemma card_qr_symmDiff {m : ℕ} (E F : Finset (Fin m)) (i : ℤ) :
    (Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
        qr.1 ≠ 0 ∧ qr.2 ≠ 0 ∧ qr.2 ≠ qr.1 ∧
          disjointChar (wordSupport qr.1) F = 1 ∧
          disjointChar (wordSupport qr.2) E +
            disjointChar (wordSupport (qr.1 + qr.2)) E = i).card =
      symmDiffPairCount m E F 1 i := by
  rw [symmDiffPairCount_def]
  refine Finset.card_bij (fun qr _ ↦ (wordSupport qr.2, wordSupport qr.1)) ?_ ?_ ?_
  · rintro ⟨q, r⟩ hqr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqr ⊢
    refine ⟨(wordSupport_ne_zero_iff r).mpr hqr.2.1, (wordSupport_ne_zero_iff q).mpr hqr.1,
      fun heq ↦ hqr.2.2.1 ?_, hqr.2.2.2.1, ?_⟩
    · rw [← simplicialIndicator_wordSupport r, ← simplicialIndicator_wordSupport q, heq]
    · rw [symmDiff_comm, ← wordSupport_add_zmod2]
      exact hqr.2.2.2.2
  · rintro ⟨q₁, r₁⟩ _ ⟨q₂, r₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have hq : q₁ = q₂ := by
      rw [← simplicialIndicator_wordSupport q₁, ← simplicialIndicator_wordSupport q₂, heq.2]
    have hr : r₁ = r₂ := by
      rw [← simplicialIndicator_wordSupport r₁, ← simplicialIndicator_wordSupport r₂, heq.1]
    exact Prod.ext hq hr
  · rintro ⟨Z, Y⟩ hZY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZY
    have hqne : simplicialIndicator Y ≠ 0 := by
      rw [← wordSupport_ne_zero_iff, wordSupport_simplicialIndicator]
      exact hZY.2.1
    have hrne : simplicialIndicator Z ≠ 0 := by
      rw [← wordSupport_ne_zero_iff, wordSupport_simplicialIndicator]
      exact hZY.1
    have hrq : simplicialIndicator Z ≠ simplicialIndicator Y := fun heq ↦
      hZY.2.2.1 (simplicialIndicator_injective heq)
    refine ⟨(simplicialIndicator Y, simplicialIndicator Z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordSupport_simplicialIndicator,
        wordSupport_add_zmod2, symmDiff_comm Y Z]
      exact ⟨hqne, hrne, hrq, hZY.2.2.2.1, hZY.2.2.2.2⟩
    · simp [wordSupport_simplicialIndicator]

private lemma classifyQR_eq_iff {m : ℕ} (E F : Finset (Fin m)) (q r : Fin m → ZMod 2) :
    (classifyQR E F q r = 0 ↔ q = 0 ∧ r = 0) ∧
    (classifyQR E F q r = 1 ↔ q = 0 ∧ r ≠ 0 ∧ disjointChar (wordSupport r) E = 1) ∧
    (classifyQR E F q r = 2 ↔ q ≠ 0 ∧ (r = 0 ∨ r = q) ∧
      disjointChar (wordSupport q) F = 1 ∧ disjointChar (wordSupport q) E = 0) ∧
    (classifyQR E F q r = 3 ↔ q ≠ 0 ∧ (r = 0 ∨ r = q) ∧
      disjointChar (wordSupport q) F = 1 ∧ disjointChar (wordSupport q) E = 1) ∧
    (classifyQR E F q r = 4 ↔ q ≠ 0 ∧ r ≠ 0 ∧ r ≠ q ∧
      disjointChar (wordSupport q) F = 1 ∧
      disjointChar (wordSupport r) E + disjointChar (wordSupport (q + r)) E = 1) ∧
    (classifyQR E F q r = 5 ↔ q ≠ 0 ∧ r ≠ 0 ∧ r ≠ q ∧
      disjointChar (wordSupport q) F = 1 ∧
      disjointChar (wordSupport r) E + disjointChar (wordSupport (q + r)) E = 2) := by
  dsimp only [classifyQR]
  split_ifs <;> simp_all <;> tauto

private lemma match_zero_eq_iff (j0 : Fin 6) (sub : Fin 7) :
    (match sub with
      | 0 => (0 : Fin 13) | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 1) =
      (match j0 with
      | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6) ↔
      sub = j0.castSucc := by
  fin_cases j0 <;> fin_cases sub <;> decide

private lemma match_posD_ne_match_zero (j0 : Fin 6) (sub : Fin 7) :
    (match sub with
      | 0 => (7 : Fin 13) | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12 | 6 => 1) ≠
      (match j0 with
      | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6) := by
  fin_cases j0 <;> fin_cases sub <;> decide

private lemma one_ne_match_zero (j0 : Fin 6) :
    (1 : Fin 13) ≠
      (match j0 with
      | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6) := by
  fin_cases j0 <;> decide

private lemma match_posD_eq_iff (j0 : Fin 6) (sub : Fin 7) :
    (match sub with
      | 0 => (7 : Fin 13) | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12 | 6 => 1) =
      (match j0 with
      | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12) ↔
      sub = j0.castSucc := by
  fin_cases j0 <;> fin_cases sub <;> decide

private lemma match_zero_ne_match_posD (j0 : Fin 6) (sub : Fin 7) :
    (match sub with
      | 0 => (0 : Fin 13) | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 1) ≠
      (match j0 with
      | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12) := by
  fin_cases j0 <;> fin_cases sub <;> decide

private lemma one_ne_match_posD (j0 : Fin 6) :
    (1 : Fin 13) ≠
      (match j0 with
      | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12) := by
  fin_cases j0 <;> decide

private lemma card_piece_eq_tablePreimageFreq_ne_one {m : ℕ} (D E F : Finset (Fin m))
    (k : Fin 13) (hk : k ≠ 1) :
    ((piece m D E F k).card : ℤ) = tablePreimageFreq m D E F k := by
  have hqr := classifyQR_eq_iff E F
  have hzero : ∀ (k0 : Fin 13) (j0 : Fin 6), k0 =
      (match j0 with
      | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6) →
      ∀ (Q : (Fin m → ZMod 2) → (Fin m → ZMod 2) → Prop) [∀ q r, Decidable (Q q r)],
      (∀ q r, classifyQR E F q r = j0.castSucc ↔ Q q r) →
      ((piece m D E F k0).card : ℤ) =
        ((Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
          Q qr.1 qr.2).card : ℤ) := by
    intro k0 j0 h0 Q _ hQ
    have hfilt : piece m D E F k0 =
        Finset.univ.filter fun a : MixedWord m ↦ a.bin = 0 ∧ Q a.dualFst a.dualSnd := by
      ext a
      simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and, ← hQ, h0]
      dsimp only [classifyPiece]
      generalize classifyQR E F a.dualFst a.dualSnd = sub
      by_cases hp : a.bin = 0
      · simp only [hp, ↓reduceIte, true_and]
        exact match_zero_eq_iff j0 sub
      · simp only [hp, ↓reduceIte, false_and, iff_false]
        split_ifs
        · exact match_posD_ne_match_zero j0 sub
        · exact one_ne_match_zero j0
    rw [hfilt]
    convert congrArg Nat.cast
      (card_filter_mixedWord_split (fun p : Fin m → ZMod 2 ↦ p = 0) Q) using 1
    rw [Nat.cast_mul, card_filter_bin_eq_zero, one_mul]
  have hposD : ∀ (k0 : Fin 13) (j0 : Fin 6), k0 =
      (match j0 with
      | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 12) →
      ∀ (Q : (Fin m → ZMod 2) → (Fin m → ZMod 2) → Prop) [∀ q r, Decidable (Q q r)],
      (∀ q r, classifyQR E F q r = j0.castSucc ↔ Q q r) →
      ((piece m D E F k0).card : ℤ) =
        ((2 : ℤ) ^ (m - D.card) - 1) *
          ((Finset.univ.filter fun qr : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
            Q qr.1 qr.2).card : ℤ) := by
    intro k0 j0 h0 Q _ hQ
    have hfilt : piece m D E F k0 =
        Finset.univ.filter fun a : MixedWord m ↦
          (a.bin ≠ 0 ∧ disjointChar (wordSupport a.bin) D = 1) ∧
            Q a.dualFst a.dualSnd := by
      ext a
      simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and, ← hQ, h0]
      dsimp only [classifyPiece]
      generalize classifyQR E F a.dualFst a.dualSnd = sub
      by_cases hp : a.bin = 0
      · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
        exact match_zero_ne_match_posD j0 sub
      · simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        by_cases hD : disjointChar (wordSupport a.bin) D = 1
        · simp only [hD, ↓reduceIte, true_and]
          exact match_posD_eq_iff j0 sub
        · simp only [hD, ↓reduceIte, false_and, iff_false]
          exact one_ne_match_posD j0
    rw [hfilt]
    convert congrArg Nat.cast (card_filter_mixedWord_split
      (fun p : Fin m → ZMod 2 ↦ p ≠ 0 ∧ disjointChar (wordSupport p) D = 1) Q) using 1
    rw [Nat.cast_mul, card_filter_bin_disjoint_one]
  fin_cases k <;> dsimp
  · rw [hzero 0 0 rfl _ (fun q r ↦ (hqr q r).1), card_qr_zero_zero]; rfl
  · exact absurd rfl hk
  · rw [hzero 2 1 rfl _ (fun q r ↦ (hqr q r).2.1), card_qr_zero_disjoint]; rfl
  · rw [hzero 3 2 rfl _ (fun q r ↦ (hqr q r).2.2.1),
      card_qr_two_or_eq_not_disjoint]; rfl
  · rw [hzero 4 3 rfl _ (fun q r ↦ (hqr q r).2.2.2.1),
      card_qr_two_or_eq_disjoint]; rfl
  · rw [hzero 5 4 rfl _ (fun q r ↦ (hqr q r).2.2.2.2.1), card_qr_symmDiff,
      symmDiffPairCount_one_one_eq]; rfl
  · rw [hzero 6 5 rfl _ (fun q r ↦ (hqr q r).2.2.2.2.2), card_qr_symmDiff,
      symmDiffPairCount_one_two_eq]; rfl
  · rw [hposD 7 0 rfl _ (fun q r ↦ (hqr q r).1), card_qr_zero_zero, mul_one]; rfl
  · rw [hposD 8 1 rfl _ (fun q r ↦ (hqr q r).2.1), card_qr_zero_disjoint]; rfl
  · rw [hposD 9 2 rfl _ (fun q r ↦ (hqr q r).2.2.1),
      card_qr_two_or_eq_not_disjoint]
    dsimp [tablePreimageFreq]; ring
  · rw [hposD 10 3 rfl _ (fun q r ↦ (hqr q r).2.2.2.1),
      card_qr_two_or_eq_disjoint]
    dsimp [tablePreimageFreq]; ring
  · rw [hposD 11 4 rfl _ (fun q r ↦ (hqr q r).2.2.2.2.1), card_qr_symmDiff,
      symmDiffPairCount_one_one_eq]; rfl
  · rw [hposD 12 5 rfl _ (fun q r ↦ (hqr q r).2.2.2.2.2), card_qr_symmDiff,
      symmDiffPairCount_one_two_eq]; rfl

/-- For each `k : Fin 13`, the `k`-th partition cell has cardinality
`tablePreimageFreq m D E F k`. -/
theorem card_piece_eq_tablePreimageFreq (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) :
    ((piece m D E F k).card : ℤ) = tablePreimageFreq m D E F k := by
  by_cases hk : k = 1
  · subst hk
    have hsum_piece : (∑ j : Fin 13, ((piece m D E F j).card : ℤ)) = (2 : ℤ) ^ (3 * m) := by
      have hpart : (Finset.univ : Finset (MixedWord m)) =
          (Finset.univ : Finset (Fin 13)).biUnion (piece m D E F) := by
        ext a
        simp [piece]
      have hcard : (Finset.univ : Finset (MixedWord m)).card =
          ∑ j : Fin 13, (piece m D E F j).card := by
        rw [hpart, Finset.card_biUnion]
        intro j _ l _ hjl
        exact Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ hjl (h1.symm.trans h2)
      rw [← Nat.cast_sum, ← hcard, Finset.card_univ, card_mixedWord]
      push_cast
      rfl
    have hsum_freq := sum_tablePreimageFreq_eq_pow m D E F
    have h1 : (∑ j ∈ (Finset.univ : Finset (Fin 13)).erase 1, ((piece m D E F j).card : ℤ)) =
        ∑ j ∈ (Finset.univ : Finset (Fin 13)).erase 1, tablePreimageFreq m D E F j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact card_piece_eq_tablePreimageFreq_ne_one D E F j (Finset.mem_erase.mp hj).1
    have hadd_p := Finset.add_sum_erase (Finset.univ : Finset (Fin 13))
      (fun j ↦ ((piece m D E F j).card : ℤ)) (Finset.mem_univ 1)
    have hadd_f := Finset.add_sum_erase (Finset.univ : Finset (Fin 13))
      (fun j ↦ tablePreimageFreq m D E F j) (Finset.mem_univ 1)
    linarith
  · exact card_piece_eq_tablePreimageFreq_ne_one D E F k hk

/-- Preimage count of words `a : MixedWord m` whose codeword has Lee weight `w : ℚ`. -/
theorem card_filter_leeWeight_codewordMap (m : ℕ) (D E F : Finset (Fin m)) (w : ℚ) :
    ((Finset.univ.filter fun a : MixedWord m ↦
        (leeWeight (codewordMap D E F a) : ℚ) = w).card : ℤ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = w),
        tablePreimageFreq m D E F k := by
  have hfib : (Finset.univ.filter fun a : MixedWord m ↦
      (leeWeight (codewordMap D E F a) : ℚ) = w).card =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = w),
        (piece m D E F k).card := by
    have hpart : (Finset.univ.filter fun a : MixedWord m ↦
        (leeWeight (codewordMap D E F a) : ℚ) = w) =
        (Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = w)).biUnion
          (piece m D E F) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, piece]
      constructor
      · intro ha
        refine ⟨classifyPiece D E F a, ?_, rfl⟩
        rw [← leeWeight_codewordMap_eq_classifyPiece, ha]
      · rintro ⟨k, hk, rfl⟩
        rw [leeWeight_codewordMap_eq_classifyPiece, hk]
    rw [hpart, Finset.card_biUnion]
    intro j _ k _ hjk
    exact Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ hjk (h1.symm.trans h2)
  rw [hfib, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ card_piece_eq_tablePreimageFreq m D E F k

/-! ### 3. Size and Lee Weight Distribution of $C_L$ (Theorem 3.2 and Remark 3.3) -/

private lemma card_lt_of_ne_univ {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ Finset.univ) :
    S.card < m := by
  have hle : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hne : S.card ≠ m := fun h ↦ hS (Finset.eq_univ_of_card S (by simpa using h))
  omega

private lemma pow_card_le_sub_pow {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ Finset.univ) :
    (2 : ℚ) ^ S.card ≤ (2 : ℚ) ^ m - (2 : ℚ) ^ S.card := by
  have hlt : S.card < m := card_lt_of_ne_univ hS
  have hpow : 2 * 2 ^ S.card ≤ 2 ^ m := by
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hlt
  have hpowQ : (2 : ℚ) * (2 : ℚ) ^ S.card ≤ (2 : ℚ) ^ m := by exact_mod_cast hpow
  linarith

private lemma pow_card_eq_sub_pow_iff {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ Finset.univ) :
    (2 : ℚ) ^ S.card = (2 : ℚ) ^ m - (2 : ℚ) ^ S.card ↔ S.card = m - 1 := by
  have hlt : S.card < m := card_lt_of_ne_univ hS
  constructor
  · intro h
    have h2 : (2 : ℚ) * (2 : ℚ) ^ S.card = (2 : ℚ) ^ m := by linarith
    have h2N : 2 ^ (S.card + 1) = 2 ^ m := by
      rw [pow_succ']
      exact_mod_cast h2
    have hinj := Nat.pow_right_injective (by norm_num : 1 < 2) h2N
    omega
  · intro h
    have hm : m = S.card + 1 := by omega
    have h2m : (2 : ℚ) ^ m = (2 : ℚ) ^ (S.card + 1) := congrArg ((2 : ℚ) ^ ·) hm
    rw [h2m, pow_succ']
    ring

private lemma mul_le_mul_pos {a A b B : ℚ} (ha0 : 0 < a) (ha : a ≤ A) (hb0 : 0 < b) (hb : b ≤ B) :
    a * b ≤ A * B :=
  mul_le_mul ha hb hb0.le (ha0.trans_le ha).le

private lemma mul_eq_mul_pos_iff {a A b B : ℚ} (ha0 : 0 < a) (ha : a ≤ A) (hb0 : 0 < b)
    (hb : b ≤ B) :
    a * b = A * B ↔ a = A ∧ b = B := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have haA : a = A := by
    by_contra hne
    have hlt : a < A := lt_of_le_of_ne ha hne
    have h1 : a * b < A * b := mul_lt_mul_of_pos_right hlt hb0
    have h2 : A * b ≤ A * B := mul_le_mul_of_nonneg_left hb (ha0.trans_le ha).le
    linarith
  subst haA
  exact ⟨rfl, mul_left_cancel₀ ha0.ne' heq⟩

private lemma tableLeeWeight_zero_branch {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) (k : Fin 13) :
    (if tableLeeWeight m D E F k = 0 then tablePreimageFreq m D E F k else 0) =
      if k = 0 then 1
      else if k = 8 then (if D.card = m - 1 ∧ E.card = m - 1 then 1 else 0)
      else 0 := by
  have hk0_pos : ∀ (j : Fin 13) (x : ℚ),
      0 < x → (if x = 0 then tablePreimageFreq m D E F j else 0) = 0 :=
    fun j x hx ↦ by simp [hx.ne']
  rw [tableLeeWeight_def, card_definingSet_rat]
  set d2 : ℚ := (2 : ℚ) ^ D.card
  set e2 : ℚ := (2 : ℚ) ^ E.card
  set f2 : ℚ := (2 : ℚ) ^ F.card
  set md : ℚ := (2 : ℚ) ^ m - d2
  set me : ℚ := (2 : ℚ) ^ m - e2
  set mf : ℚ := (2 : ℚ) ^ m - f2
  have hd0 : 0 < d2 := by positivity
  have he0 : 0 < e2 := by positivity
  have hf0 : 0 < f2 := by positivity
  have hd : d2 ≤ md := pow_card_le_sub_pow hD
  have he : e2 ≤ me := pow_card_le_sub_pow hE
  have hf : f2 ≤ mf := pow_card_le_sub_pow hF
  have hmd0 : 0 < md := hd0.trans_le hd
  have hme0 : 0 < me := he0.trans_le he
  have hmf0 : 0 < mf := hf0.trans_le hf
  have hef : e2 * f2 ≤ me * mf := mul_le_mul_pos he0 he hf0 hf
  have hde : d2 * e2 ≤ md * me := mul_le_mul_pos hd0 hd he0 he
  have hdf : d2 * f2 ≤ md * mf := mul_le_mul_pos hd0 hd hf0 hf
  fin_cases k <;> dsimp only
  · simp [tablePreimageFreq]
  · exact hk0_pos _ _ (by positivity)
  · exact hk0_pos _ _ (by positivity)
  · exact hk0_pos _ _ (by positivity)
  · have h1 : md * e2 * f2 ≤ md * me * f2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hmd0.le) hf0.le
    have h2 : 0 < md * me * mf := by positivity
    exact hk0_pos _ _ (by linarith)
  · have h1 : md * (e2 * f2) ≤ md * (me * mf) := mul_le_mul_of_nonneg_left hef hmd0.le
    have h2 : 0 < md * (me * mf) := by positivity
    exact hk0_pos _ _ (by linarith)
  · have hk0 : ¬((⟨6, by decide⟩ : Fin 13) = 0) := by decide
    have hk8 : ¬((⟨6, by decide⟩ : Fin 13) = 8) := by decide
    rw [ite_eq_right hk0, ite_eq_right hk8]
    by_cases hzero : md * me * mf - md * e2 * f2 = 0
    · rw [ite_eq_left hzero]
      have hmul : e2 * f2 = me * mf := by
        apply mul_left_cancel₀ hmd0.ne'
        linarith
      have he_eq : e2 = me := (mul_eq_mul_pos_iff he0 he hf0 hf).mp hmul |>.1
      have hEm1 : E.card = m - 1 := (pow_card_eq_sub_pow_iff hE).mp he_eq
      have hmE : m - E.card = 1 := by
        have hlt : E.card < m := card_lt_of_ne_univ hE
        omega
      simp [tablePreimageFreq, hmE]
    · exact ite_eq_right hzero
  · exact hk0_pos _ _ (by positivity)
  · have hk0 : ¬((⟨8, by decide⟩ : Fin 13) = 0) := by decide
    have hk8 : (⟨8, by decide⟩ : Fin 13) = 8 := by decide
    rw [ite_eq_right hk0, ite_eq_left hk8]
    have hiff : md * me * mf - d2 * e2 * mf = 0 ↔ D.card = m - 1 ∧ E.card = m - 1 := by
      have hsub : md * me * mf - d2 * e2 * mf = (md * me - d2 * e2) * mf := by ring
      rw [hsub, mul_eq_zero, or_iff_left hmf0.ne', sub_eq_zero, eq_comm,
        mul_eq_mul_pos_iff hd0 hd he0 he,
        pow_card_eq_sub_pow_iff hD, pow_card_eq_sub_pow_iff hE]
    by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
    · have hzero : md * me * mf - d2 * e2 * mf = 0 := hiff.mpr hDE
      rw [ite_eq_left hzero, ite_eq_left hDE]
      have hltD : D.card < m := card_lt_of_ne_univ hD
      have hltE : E.card < m := card_lt_of_ne_univ hE
      have hmD : m - D.card = 1 := by omega
      have hmE : m - E.card = 1 := by omega
      simp [tablePreimageFreq, hmD, hmE]
    · have hzero : md * me * mf - d2 * e2 * mf ≠ 0 := mt hiff.mp hDE
      rw [ite_eq_right hzero, ite_eq_right hDE]
  · have h1 : d2 * f2 * me ≤ md * mf * me := mul_le_mul_of_nonneg_right hdf hme0.le
    have h2 : 0 < md * mf * me := by positivity
    exact hk0_pos _ _ (by linarith)
  · have h1 : d2 * f2 * me ≤ md * mf * me := mul_le_mul_of_nonneg_right hdf hme0.le
    have h2 : 0 < md * mf * me := by positivity
    have h3 : 0 < d2 * e2 * f2 := by positivity
    exact hk0_pos _ _ (by linarith)
  · exact hk0_pos _ _ (by positivity)
  · exact hk0_pos _ _ (by positivity)

private noncomputable def subtypeRangeProdKerEquiv {R A B : Type*} [Ring R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (φ : A →ₗ[R] B) (P : B → Prop) :
    {a : A // P (φ a)} ≃ {b : LinearMap.range φ // P b.1} × LinearMap.ker φ :=
  let sec : LinearMap.range φ → A := fun b ↦ Classical.choose b.2
  { toFun := fun a ↦
      (⟨⟨φ a.1, a.1, rfl⟩, a.2⟩,
       ⟨a.1 - sec ⟨φ a.1, a.1, rfl⟩, by
         rw [LinearMap.mem_ker, map_sub, Classical.choose_spec (⟨a.1, rfl⟩ : ∃ x, φ x = φ a.1),
           sub_self]⟩)
    invFun := fun bk ↦
      ⟨sec bk.1.1 + bk.2.1, by
        have hk : φ bk.2.1 = 0 := LinearMap.mem_ker.mp bk.2.2
        rw [map_add, hk, add_zero, Classical.choose_spec bk.1.1.2]
        exact bk.1.2⟩
    left_inv := fun a ↦ Subtype.ext (add_sub_cancel _ _)
    right_inv := by
      rintro ⟨⟨b, hPb⟩, ⟨k, hk⟩⟩
      have hk0 : φ k = 0 := LinearMap.mem_ker.mp hk
      have hmem : φ (sec b + k) ∈ LinearMap.range φ := ⟨sec b + k, rfl⟩
      have hval : φ (sec b + k) = b.1 := by
        rw [map_add, hk0, add_zero]
        exact Classical.choose_spec b.2
      have hφ : (⟨φ (sec b + k), hmem⟩ : LinearMap.range φ) = b := Subtype.ext hval
      have hsec : sec ⟨φ (sec b + k), hmem⟩ = sec b := congrArg sec hφ
      refine Prod.ext (Subtype.ext hφ) (Subtype.ext ?_)
      change sec b + k - sec ⟨φ (sec b + k), hmem⟩ = k
      rw [hsec]
      abel }

private lemma card_filter_linearMap_eq {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (φ : A →ₗ[R] B) (P : B → Prop) :
    (Nat.card {a : A // P (φ a)} : ℤ) =
      (Nat.card {b : B // b ∈ LinearMap.range φ ∧ P b} : ℤ) *
        (Nat.card (LinearMap.ker φ) : ℤ) := by
  let eSub : {b : LinearMap.range φ // P b.1} ≃ {b : B // b ∈ LinearMap.range φ ∧ P b} :=
    { toFun := fun b ↦ ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ((subtypeRangeProdKerEquiv φ P).trans (Equiv.prodCongr eSub (Equiv.refl _))),
    Nat.card_prod, Nat.cast_mul]

private lemma card_filter_eq_natCard_linearMap {R A B : Type*} [Ring R] [AddCommGroup A]
    [Module R A] [Fintype A] [AddCommGroup B] [Module R B]
    (φ : A →ₗ[R] B) (P : B → Prop) (Q : A → Prop) [DecidablePred Q]
    (hPQ : ∀ a : A, Q a ↔ P (φ a)) :
    ((Finset.univ.filter Q).card : ℤ) =
      (Nat.card {b : B // b ∈ LinearMap.range φ ∧ P b} : ℤ) *
        (Nat.card (LinearMap.ker φ) : ℤ) := by
  have h1 : (Finset.univ.filter Q).card = Nat.card {a : A // P (φ a)} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    exact
      { toFun := fun a ↦ ⟨a.1, (hPQ a.1).mp a.2⟩
        invFun := fun a ↦ ⟨a.1, (hPQ a.1).mpr a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, card_filter_linearMap_eq]

/-- Cardinality of the kernel of the encoding map `codewordMap D E F`: it equals `2` when
`D.card = m - 1` and `E.card = m - 1`, and `1` otherwise. -/
theorem card_ker_codewordMap {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) :
    Nat.card (LinearMap.ker (codewordMap D E F)) =
      if D.card = m - 1 ∧ E.card = m - 1 then 2 else 1 := by
  have hcard : (Nat.card (LinearMap.ker (codewordMap D E F)) : ℤ) =
      ((Finset.univ.filter fun a : MixedWord m ↦
        (leeWeight (codewordMap D E F a) : ℚ) = 0).card : ℤ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    congr 1
    refine Nat.card_congr ?_
    exact
      { toFun := fun a ↦ ⟨a.1, by
          have ha := LinearMap.mem_ker.mp a.2
          simp [ha]⟩
        invFun := fun a ↦ ⟨a.1, LinearMap.mem_ker.mpr (by
          have ha : (leeWeight (codewordMap D E F a.1) : ℚ) = 0 := a.2
          exact (leeWeight_eq_zero_iff (codewordMap D E F a.1)).mp (Nat.cast_eq_zero.mp ha))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsum : (Nat.card (LinearMap.ker (codewordMap D E F)) : ℤ) =
      1 + (if D.card = m - 1 ∧ E.card = m - 1 then 1 else 0) := by
    rw [hcard, card_filter_leeWeight_codewordMap m D E F 0, Finset.sum_filter]
    simp_rw [tableLeeWeight_zero_branch hD hE hF]
    let f : Fin 13 → ℤ := fun k ↦
      if k = 0 then 1
      else if k = 8 then (if D.card = m - 1 ∧ E.card = m - 1 then 1 else 0)
      else 0
    change (∑ k : Fin 13, f k) = 1 + (if D.card = m - 1 ∧ E.card = m - 1 then 1 else 0)
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) f
        (by decide : (8 : Fin 13) ∈ Finset.univ.erase 0)]
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase 8, f k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      simp [f, hk.1, hk.2]
    have hf0 : f 0 = 1 := by simp [f]
    have hf8 : f 8 = if D.card = m - 1 ∧ E.card = m - 1 then 1 else 0 := by
      simp [f, show (8 : Fin 13) ≠ 0 by decide]
    rw [hf0, hf8, hrest, add_zero]
  by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
  · rw [ite_eq_left hDE] at hsum ⊢
    exact Int.ofNat.inj hsum
  · rw [ite_eq_right hDE] at hsum ⊢
    exact Int.ofNat.inj hsum

/-- Size of the simplicial-complex code `C_L` (Theorem 3.2): `2 ^ (3 * m - 1)` when
`D.card = m - 1` and `E.card = m - 1`, and `2 ^ (3 * m)` otherwise. -/
theorem card_simplicialMixedCode {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) :
    Nat.card (simplicialMixedCode D E F) =
      if D.card = m - 1 ∧ E.card = m - 1 then 2 ^ (3 * m - 1) else 2 ^ (3 * m) := by
  have hm : 1 ≤ m := by
    have hlt := card_lt_of_ne_univ hD
    omega
  have hprod := card_filter_eq_natCard_linearMap (codewordMap D E F)
    (fun _ ↦ True) (fun _ : MixedWord m ↦ True) (fun _ ↦ Iff.rfl)
  have hleft : (Finset.univ.filter fun _ : MixedWord m ↦ True).card = 2 ^ (3 * m) := by
    rw [Finset.filter_true, Finset.card_univ, card_mixedWord]
  have hright : Nat.card {b : {l // l ∈ definingSet D E F} → DualNumber (ZMod 2) //
      b ∈ LinearMap.range (codewordMap D E F) ∧ True} =
      Nat.card (simplicialMixedCode D E F) := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun b ↦ ⟨b.1, by rw [simplicialMixedCode_def]; exact b.2.1⟩
        invFun := fun b ↦ ⟨b.1, by rw [← simplicialMixedCode_def]; exact b.2, trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hleft, hright, card_ker_codewordMap hD hE hF] at hprod
  by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
  · simp only [hDE, and_self, ↓reduceIte] at hprod ⊢
    have hexp : 3 * m = (3 * m - 1) + 1 := by omega
    have hpow : ((2 ^ (3 * m) : ℕ) : ℤ) = ((2 ^ (3 * m - 1) : ℕ) : ℤ) * 2 := by
      rw [hexp, pow_succ]
      push_cast
      ring
    rw [hpow] at hprod
    have hprod' : ((2 ^ (3 * m - 1) : ℕ) : ℤ) * 2 =
        (Nat.card (simplicialMixedCode D E F) : ℤ) * 2 := hprod
    have hZ : (Nat.card (simplicialMixedCode D E F) : ℤ) = ((2 ^ (3 * m - 1) : ℕ) : ℤ) := by
      linarith
    exact Int.ofNat.inj hZ
  · simp only [hDE, ↓reduceIte] at hprod ⊢
    have hprod' : ((2 ^ (3 * m) : ℕ) : ℤ) = (Nat.card (simplicialMixedCode D E F) : ℤ) * 1 :=
      hprod
    have hZ : (Nat.card (simplicialMixedCode D E F) : ℤ) = ((2 ^ (3 * m) : ℕ) : ℤ) := by
      linarith
    exact Int.ofNat.inj hZ

/-- Multiplicative relation between `|Ker(f)|`, `|C_L|`, and the Table 3.1 preimage frequencies. -/
theorem card_ker_mul_leeWeightDistribution {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) (w : ℕ) :
    (if D.card = m - 1 ∧ E.card = m - 1 then (2 : ℤ) else 1) *
      ((simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℤ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
        tablePreimageFreq m D E F k := by
  have h1 := card_filter_eq_natCard_linearMap (codewordMap D E F)
    (fun b ↦ leeWeight b = w) (fun a ↦ (leeWeight (codewordMap D E F a) : ℚ) = (w : ℚ))
    (fun _ ↦ Nat.cast_inj)
  have h2 := card_filter_leeWeight_codewordMap m D E F (w : ℚ)
  have hdist : Nat.card {b : {l // l ∈ definingSet D E F} → DualNumber (ZMod 2) //
      b ∈ LinearMap.range (codewordMap D E F) ∧ leeWeight b = w} =
      (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w := by
    rw [Set.leeWeightDistribution_def, simplicialMixedCode_def]
    rfl
  rw [h2, hdist, card_ker_codewordMap hD hE hF] at h1
  by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
  · simp only [hDE, and_self, ↓reduceIte] at h1 ⊢
    have h1' : (∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
        tablePreimageFreq m D E F k) =
        ((simplicialMixedCode D E F :
          Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℤ) *
          2 := h1
    linarith
  · simp only [hDE, ↓reduceIte] at h1 ⊢
    have h1' : (∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
        tablePreimageFreq m D E F k) =
        ((simplicialMixedCode D E F :
          Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℤ) *
          1 := h1
    linarith

/-- Lee weight distribution of `C_L` in `ℤ` from Table 3.1 and Remark 3.3 (Theorem 3.2). -/
theorem leeWeightDistribution_simplicialMixedCode {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) (w : ℕ) :
    ((simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℤ) =
      if D.card = m - 1 ∧ E.card = m - 1 then
        (∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
          tablePreimageFreq m D E F k) / 2
      else
        ∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
          tablePreimageFreq m D E F k := by
  have h := card_ker_mul_leeWeightDistribution hD hE hF w
  by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
  · simp only [hDE, and_self, ↓reduceIte] at h ⊢
    omega
  · simp only [hDE, ↓reduceIte, one_mul] at h ⊢
    exact h

/-- Rational Lee weight distribution of `C_L` highlighting the `1 / 2` multiplicity factor when
`D.card = m - 1` and `E.card = m - 1` (Remark 3.3). -/
theorem leeWeightDistribution_simplicialMixedCode_rat {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) (w : ℕ) :
    ((simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℚ) =
      (if D.card = m - 1 ∧ E.card = m - 1 then (1 / 2 : ℚ) else 1) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
          tablePreimageFreq m D E F k : ℤ) : ℚ) := by
  have h := card_ker_mul_leeWeightDistribution hD hE hF w
  have hQ : (if D.card = m - 1 ∧ E.card = m - 1 then (2 : ℚ) else 1) *
      ((simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℚ) =
      ((∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
        tablePreimageFreq m D E F k : ℤ) : ℚ) := by
    by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
    · simp only [hDE, and_self, ↓reduceIte] at h ⊢
      exact_mod_cast h
    · simp only [hDE, ↓reduceIte] at h ⊢
      exact_mod_cast h
  by_cases hDE : D.card = m - 1 ∧ E.card = m - 1
  · simp only [hDE, and_self, ↓reduceIte] at hQ ⊢
    linarith
  · simp only [hDE, ↓reduceIte, one_mul] at hQ ⊢
    exact hQ

/-- Natural-number Table 3.1 Lee weight value `(tableLeeWeight m D E F k).num.toNat`. -/
@[nolint defsWithUnderscore]
def tableLeeWeightNat (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) : ℕ :=
  (tableLeeWeight m D E F k).num.toNat

/-- Definitional unfolding of `tableLeeWeightNat`. -/
theorem tableLeeWeightNat_def (m : ℕ) (D E F : Finset (Fin m)) (k : Fin 13) :
    tableLeeWeightNat m D E F k = (tableLeeWeight m D E F k).num.toNat := by
  rfl

private lemma tableLeeWeightNat_of_freq_ne_zero {m : ℕ} (D E F : Finset (Fin m)) (k : Fin 13)
    (hfreq : tablePreimageFreq m D E F k ≠ 0) :
    (tableLeeWeightNat m D E F k : ℚ) = tableLeeWeight m D E F k ∧
      tableLeeWeightNat m D E F k ≤ 2 * (definingSet D E F).card := by
  have hpos : 0 < (piece m D E F k).card := by
    have hcard := card_piece_eq_tablePreimageFreq m D E F k
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hwt := leeWeight_codewordMap_of_mem_piece ha
  have hnat : tableLeeWeightNat m D E F k = leeWeight (codewordMap D E F a) := by
    rw [tableLeeWeightNat, ← hwt]
    simp
  rw [hnat]
  refine ⟨hwt, ?_⟩
  have hle := leeWeight_le_two_mul_card (codewordMap D E F a)
  rwa [Fintype.card_coe] at hle

/-- Homogeneous Lee weight enumerator identity for `C_L` scaled by `|Ker(f)|` (Theorem 3.2). -/
theorem card_ker_mul_leeWeightEnumerator {m : ℕ} {D E F : Finset (Fin m)}
    (hD : D ≠ Finset.univ) (hE : E ≠ Finset.univ) (hF : F ≠ Finset.univ) :
    MvPolynomial.C (if D.card = m - 1 ∧ E.card = m - 1 then (2 : ℤ) else 1) *
      (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      ∑ k : Fin 13,
        MvPolynomial.C (tablePreimageFreq m D E F k) *
          MvPolynomial.X 0 ^ (2 * (definingSet D E F).card - tableLeeWeightNat m D E F k) *
          MvPolynomial.X 1 ^ tableLeeWeightNat m D E F k := by
  set N := (definingSet D E F).card
  let mono : ℕ → MvPolynomial (Fin 2) ℤ :=
    fun w ↦ MvPolynomial.X 0 ^ (2 * N - w) * MvPolynomial.X 1 ^ w
  rw [Set.leeWeightEnumerator_def, Fintype.card_coe, Finset.mul_sum]
  have hterm : ∀ w ∈ Finset.range (2 * N + 1),
      MvPolynomial.C (if D.card = m - 1 ∧ E.card = m - 1 then (2 : ℤ) else 1) *
        (MvPolynomial.C ((simplicialMixedCode D E F :
          Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℤ) *
          MvPolynomial.X 0 ^ (2 * N - w) * MvPolynomial.X 1 ^ w) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
        MvPolynomial.C (tablePreimageFreq m D E F k) * mono w := by
    intro w _
    have hker := card_ker_mul_leeWeightDistribution hD hE hF w
    rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, hker]
    simp only [map_sum, Finset.sum_mul, mono, mul_assoc]
  rw [Finset.sum_congr rfl hterm]
  have hcomm : (∑ w ∈ Finset.range (2 * N + 1),
      ∑ k ∈ Finset.univ.filter (fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)),
        MvPolynomial.C (tablePreimageFreq m D E F k) * mono w) =
      ∑ k : Fin 13, ∑ w ∈ Finset.range (2 * N + 1),
        if tableLeeWeight m D E F k = (w : ℚ) then
          MvPolynomial.C (tablePreimageFreq m D E F k) * mono w
        else 0 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hfreq : tablePreimageFreq m D E F k = 0
  · simp [hfreq]
  · obtain ⟨hwt, hle⟩ := tableLeeWeightNat_of_freq_ne_zero D E F k hfreq
    have hmem : tableLeeWeightNat m D E F k ∈ Finset.range (2 * N + 1) :=
      Finset.mem_range_succ_iff.mpr hle
    have huniq : ∀ w : ℕ, (tableLeeWeight m D E F k = (w : ℚ)) ↔
        w = tableLeeWeightNat m D E F k := by
      intro w
      rw [← hwt, Nat.cast_inj, eq_comm]
    simp_rw [huniq]
    rw [Finset.sum_ite_eq' (Finset.range (2 * N + 1)) (tableLeeWeightNat m D E F k)
      (fun w ↦ MvPolynomial.C (tablePreimageFreq m D E F k) * mono w)]
    simp only [hmem, ↓reduceIte, mono, mul_assoc]

end Papers.arxiv_2205_06470
