module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning Two Conjectures of Frick and Jafari", arXiv:2206.00836 (v1),
https://arxiv.org/abs/2206.00836v1. Original paper copyright (c) 2022 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_00836.TrivialCounterexamples

/-!
# Almost-`s`-Stable Kneser Hypergraphs and Conditional Deficit Bounds

This module formalizes the almost-`s`-stable conjecture, the unit chromatic-number comparison
between `s`-stable and almost-`s`-stable Kneser hypergraphs, and the conditional negative answer to
the unbounded-deficit problem of Saeed Shaebani, *"Concerning Two Conjectures of Frick and Jafari"*
(`arXiv:2206.00836v1`), proved under standard Lean axioms:

1. **Almost-`s`-stable Kneser conjecture and chromatic-number comparison**:
   `AlmostStableKneserConjecture`, `almostStableKneserConjecture_iff`, and
   `chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`.
2. **Conditional resolution of the unbounded-deficit problem**:
   `ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one`,
   `ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one_all`, and
   `not_forall_exists_le_ceil_cd_sub_chromaticNum_sStableSub`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.00836v1`):
- Conjecture 3 (`main.tex:724–728`): `AlmostStableKneserConjecture`,
  `almostStableKneserConjecture_iff`.
- Remark on `χ(KG^r(G_{almost s-stable})) ≤ χ(KG^r(G_{s-stable})) + 1` (`main.tex:729–739`):
  `chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one`.
- Conditional resolution of Problem 3 (`main.tex:740–745`):
  `ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one`,
  `ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one_all`,
  `not_forall_exists_le_ceil_cd_sub_chromaticNum_sStableSub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00836

open Hypergraph
open scoped Finset Function Hypergraph

/-! ### 1. Almost-`s`-Stable Kneser Conjecture and Chromatic-Number Comparison -/

/-- The almost-`s`-stable Kneser hypergraph conjecture: for all integers `2 ≤ n`, `2 ≤ s ≤ r`, and
every spanning hypergraph `G` on `Fin n` with nonempty hyperedges,
`⌈cd^r(G) / (r - 1)⌉ ≤ χ(KG^r(G_{almost s-stable}))`. -/
abbrev AlmostStableKneserConjecture : Prop :=
  Hypergraph.AlmostStableKneserConjecture

/-- Universal quantifier characterization of `AlmostStableKneserConjecture`. -/
theorem almostStableKneserConjecture_iff :
    AlmostStableKneserConjecture ↔
      ∀ n r s : ℕ, 2 ≤ n → 2 ≤ r → 2 ≤ s → s ≤ r →
        AlmostStableKneserConjectureAt n r s :=
  Hypergraph.almostStableKneserConjecture_iff

/-- For every hypergraph `G` on `Fin n` and integers `1 ≤ s ≤ r`, the `r`-uniform Kneser chromatic
number of the almost-`s`-stable subhypergraph exceeds that of the `s`-stable subhypergraph by at
most `1`. -/
theorem chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one {n r s : ℕ}
    (G : Hypergraph (Fin n)) (hs : 1 ≤ s) (hsr : s ≤ r) :
    ((G.almostSStableSub s).kneserHypergraph r).chromaticNumber ≤
      ((G.sStableSub s).kneserHypergraph r).chromaticNumber + 1 :=
  Hypergraph.chromaticNumber_kneserHypergraph_almostSStableSub_le_add_one G hs hsr

/-! ### 2. Conditional Resolution of the Unbounded-Deficit Problem -/

private lemma int_ceil_eq_natCast_ceil_of_nonneg {q : ℚ} (hq : 0 ≤ q) :
    (⌈q⌉ : ℤ) = (⌈q⌉₊ : ℤ) := by
  refine le_antisymm (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil q)) ?_
  have hceil_nn : 0 ≤ (⌈q⌉ : ℤ) := Int.ceil_nonneg hq
  have htoNat : ((⌈q⌉.toNat : ℕ) : ℤ) = ⌈q⌉ := Int.toNat_of_nonneg hceil_nn
  have hle_nat : ⌈q⌉₊ ≤ ⌈q⌉.toNat := by
    refine Nat.ceil_le.mpr ?_
    have hq_le : q ≤ (⌈q⌉ : ℚ) := Int.le_ceil q
    rwa [← htoNat, Int.cast_natCast] at hq_le
  exact htoNat ▸ Int.ofNat_le.mpr hle_nat

/-- **Conditional unit upper bound on `⌈cd^r(G) / (r - 1)⌉ - χ(KG^r(G_{s-stable}))`.**
Assuming `AlmostStableKneserConjecture`, for all integers `n, r, s` with `2 ≤ n`, `2 ≤ r`, `2 ≤ s`,
and `s ≤ r`, and every spanning hypergraph `G` on `Fin n` with nonempty hyperedges, the integer
deficit `(⌈cd^r(G) / (r - 1)⌉ : ℤ) - χ(KG^r(G_{s-stable}))` is at most `1`. -/
theorem ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one
    (hConj : AlmostStableKneserConjecture) {n r s : ℕ}
    (hn : 2 ≤ n) (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r)
    (G : Hypergraph (Fin n)) (hV : V(G) = Set.univ) (hne : G.HasNonemptyEdges) :
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉ : ℤ) -
      (((G.sStableSub s).kneserHypergraph r).chromaticNum : ℤ) ≤ 1 := by
  have halm := hConj n r s hn hr hs hsr G hV hne
  rw [← cast_chromaticNum_kneserHypergraph hr (Set.toFinite _), Nat.cast_le] at halm
  have hext := chromaticNum_kneserHypergraph_almostSStableSub_le_add_one G hr
    (Nat.le_of_succ_le hs) hsr
  have hle_nat : ⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ((G.sStableSub s).kneserHypergraph r).chromaticNum + 1 := halm.trans hext
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hr)
  have hq_nn : (0 : ℚ) ≤ (G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) hr_pos.le
  rw [int_ceil_eq_natCast_ceil_of_nonneg hq_nn]
  omega

/-- **Conditional unit deficit bound across all ground-set orders `n : ℕ`.** Combining
`AlmostStableKneserConjecture` for `2 ≤ n` with the unconditional small-order theorem
`almostStableKneserConjectureAt_of_le` for `n < 2 ≤ r`, the bound `≤ 1` holds for every `n : ℕ`
and every `G : Hypergraph (Fin n)` with nonempty hyperedges. -/
theorem ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one_all
    (hConj : AlmostStableKneserConjecture) {n r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsr : s ≤ r)
    (G : Hypergraph (Fin n)) (hne : G.HasNonemptyEdges) :
    (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉ : ℤ) -
      (((G.sStableSub s).kneserHypergraph r).chromaticNum : ℤ) ≤ 1 := by
  have hAt : AlmostStableKneserConjectureAt n r s := by
    by_cases hn : 2 ≤ n
    · exact hConj n r s hn hr hs hsr
    · exact almostStableKneserConjectureAt_of_le hr (by omega)
  have hle_nat := hAt.ceil_colorabilityDefect_div_le_add_one hr (Nat.le_of_succ_le hs) hsr G hne
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hr)
  have hq_nn : (0 : ℚ) ≤ (G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) hr_pos.le
  rw [int_ceil_eq_natCast_ceil_of_nonneg hq_nn]
  omega

/-- **Conditional negative answer to the unbounded-deficit problem.** Assuming
`AlmostStableKneserConjecture`, the integer difference
`⌈cd^r(G) / (r - 1)⌉ - χ(KG^r(G_{s-stable}))` cannot be made arbitrarily large across `2 ≤ n` and
`2 ≤ s ≤ r`. -/
theorem not_forall_exists_le_ceil_cd_sub_chromaticNum_sStableSub
    (hConj : AlmostStableKneserConjecture) :
    ¬ ∀ M : ℤ, ∃ n r s : ℕ, 2 ≤ n ∧ 2 ≤ s ∧ s ≤ r ∧
      ∃ G : Hypergraph (Fin n), V(G) = Set.univ ∧ G.HasNonemptyEdges ∧
        M ≤ (⌈(G.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉ : ℤ) -
          (((G.sStableSub s).kneserHypergraph r).chromaticNum : ℤ) := by
  intro hUnb
  obtain ⟨n, r, s, hn, hs, hsr, G, hV, hne, hge2⟩ := hUnb 2
  have hle1 := ceil_colorabilityDefect_sub_chromaticNum_sStableSub_le_one hConj hn (hs.trans hsr)
    hs hsr G hV hne
  omega

end Papers.arxiv_2206_00836
