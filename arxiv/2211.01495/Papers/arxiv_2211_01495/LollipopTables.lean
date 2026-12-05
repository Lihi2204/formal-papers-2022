/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v1,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation
public import PaperLib.Combinatorics.SimpleGraph.Lollipop
public import Papers.arxiv_2211_01495.LollipopCore

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2211_01495.Kemeny

/-!
# Lollipop Rational Bridges and Section 3.2 Table 1 (`fig:max-dk`, `5 ≤ n ≤ 12`)

Formalization of Section 3.2 Table 1 (`fig:max-dk`, `main.tex:1059–1085`) of
`arXiv:2211.01495v1`, under standard Lean axioms:

1. Computable rational formulas `lollipopKemenyRat` and `lollipopFarEdgeDerivRat` with exact
   bridges to `(SimpleGraph.lollipopGraph r s).kemenyConstant` and
   `(SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv {SimpleGraph.lollipopFarEdge ...}` for all
   `1 ≤ r`, `1 ≤ s`, together with the Theorem `kbounds` upper bound `dK_far ≤ K`.
2. Table 1 (`5 ≤ n ≤ 12`): exact rational `dK_far`, exact rational `K` (= Theorem `kbounds` upper
   bound), `dK_far ≤ K`, two-decimal / one-decimal rounded bounds, and
   `lollipop_three_three_farEdge_lt_printed` (`133 / 72 < 1855 / 1000`, proving two-decimal rounding
   gives `1.85` rather than `1.86` printed at `main.tex:1065`).
3. Full Table 1 optimality comparisons (`5 ≤ n ≤ 12`): for every `1 ≤ r'`, `1 ≤ s'` with
   `r' + s' = n`, the far-edge Kemeny derivative of `L_{r', s'}` is bounded above by that of the
   Table 1 optimal lollipop `L_{r*, s*}`, with strict inequality whenever `(r', s') ≠ (r*, s*)`.

## Main declarations

- `Papers.arxiv_2211_01495.lollipopKemenyRat`,
  `Papers.arxiv_2211_01495.lollipopKemenyRat_def`,
  `Papers.arxiv_2211_01495.lollipopFarEdgeDerivRat`,
  `Papers.arxiv_2211_01495.lollipopFarEdgeDerivRat_def`
- `Papers.arxiv_2211_01495.kemenyConstant_lollipopGraph_eq_rat`,
  `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_farEdge_eq_rat`,
  `Papers.arxiv_2211_01495.kemenyEdgeDeriv_lollipopGraph_farEdge_le_kemenyConstant`
- `Papers.arxiv_2211_01495.lollipop_table1_farEdgeDeriv_exact`,
  `Papers.arxiv_2211_01495.lollipop_table1_kemenyConstant_exact`,
  `Papers.arxiv_2211_01495.lollipop_table1_farEdgeDeriv_le_kemenyConstant`,
  `Papers.arxiv_2211_01495.lollipop_table1_approx`,
  `Papers.arxiv_2211_01495.lollipop_three_three_farEdge_lt_printed`,
  `Papers.arxiv_2211_01495.lollipop_three_three_farEdge_rounding`
- `Papers.arxiv_2211_01495.lollipop_farEdge_max_five`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_six`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_seven`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_eight`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_nine`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_ten`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_eleven`,
  `Papers.arxiv_2211_01495.lollipop_farEdge_max_twelve`,
  `Papers.arxiv_2211_01495.lollipop_table1_optimality`
-/

public section

namespace Papers.arxiv_2211_01495

/-! ### 1. Computable Rational Formulas and Real-Valued Bridges -/

section RationalFormulas

/-- Computable rational closed form for the Kemeny constant of `SimpleGraph.lollipopGraph r s`
(`1 ≤ r`, `1 ≤ s`). -/
def lollipopKemenyRat (r s : ℕ) : ℚ :=
  (3 * (r : ℚ) * ((r : ℚ) - 1) ^ 3 +
      (s : ℚ) * (12 * (r : ℚ) ^ 2 - 23 * (r : ℚ) + 12) +
      3 * (r : ℚ) ^ 2 * ((r : ℚ) - 1) * (s : ℚ) ^ 2 +
      2 * (r : ℚ) * (s : ℚ) ^ 3) /
    (3 * (r : ℚ) * ((r : ℚ) * ((r : ℚ) - 1) + 2 * (s : ℚ)))

/-- Definitional expansion of `lollipopKemenyRat`. -/
theorem lollipopKemenyRat_def (r s : ℕ) :
    lollipopKemenyRat r s =
      (3 * (r : ℚ) * ((r : ℚ) - 1) ^ 3 +
          (s : ℚ) * (12 * (r : ℚ) ^ 2 - 23 * (r : ℚ) + 12) +
          3 * (r : ℚ) ^ 2 * ((r : ℚ) - 1) * (s : ℚ) ^ 2 +
          2 * (r : ℚ) * (s : ℚ) ^ 3) /
        (3 * (r : ℚ) * ((r : ℚ) * ((r : ℚ) - 1) + 2 * (s : ℚ))) := by rfl

/-- Computable rational closed form for the far-edge Kemeny derivative of
`SimpleGraph.lollipopGraph r s` (`1 ≤ r`, `1 ≤ s`). -/
def lollipopFarEdgeDerivRat (r s : ℕ) : ℚ :=
  (6 * (r : ℚ) ^ 4 * (s : ℚ) - 6 * (r : ℚ) ^ 4 - 12 * (r : ℚ) ^ 3 * (s : ℚ) +
      18 * (r : ℚ) ^ 3 + 12 * (r : ℚ) ^ 2 * (s : ℚ) ^ 2 -
      18 * (r : ℚ) ^ 2 * (s : ℚ) - 15 * (r : ℚ) ^ 2 -
      12 * (r : ℚ) * (s : ℚ) ^ 2 + 24 * (r : ℚ) * (s : ℚ) + 9 * (r : ℚ) +
      8 * (s : ℚ) ^ 3 - 24 * (s : ℚ) ^ 2 + 16 * (s : ℚ) - 6) /
    (3 * ((r : ℚ) * ((r : ℚ) - 1) + 2 * (s : ℚ)) ^ 2)

/-- Definitional expansion of `lollipopFarEdgeDerivRat`. -/
theorem lollipopFarEdgeDerivRat_def (r s : ℕ) :
    lollipopFarEdgeDerivRat r s =
      (6 * (r : ℚ) ^ 4 * (s : ℚ) - 6 * (r : ℚ) ^ 4 - 12 * (r : ℚ) ^ 3 * (s : ℚ) +
          18 * (r : ℚ) ^ 3 + 12 * (r : ℚ) ^ 2 * (s : ℚ) ^ 2 -
          18 * (r : ℚ) ^ 2 * (s : ℚ) - 15 * (r : ℚ) ^ 2 -
          12 * (r : ℚ) * (s : ℚ) ^ 2 + 24 * (r : ℚ) * (s : ℚ) + 9 * (r : ℚ) +
          8 * (s : ℚ) ^ 3 - 24 * (s : ℚ) ^ 2 + 16 * (s : ℚ) - 6) /
        (3 * ((r : ℚ) * ((r : ℚ) - 1) + 2 * (s : ℚ)) ^ 2) := by rfl

end RationalFormulas

noncomputable section

section RealBridges

/-- Bridge identifying `(SimpleGraph.lollipopGraph r s).kemenyConstant` with the real cast of
`lollipopKemenyRat r s` for all `1 ≤ r`, `1 ≤ s`. -/
theorem kemenyConstant_lollipopGraph_eq_rat {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (SimpleGraph.lollipopGraph r s).kemenyConstant = (lollipopKemenyRat r s : ℝ) := by
  rw [kemenyConstant_lollipopGraph hr hs, lollipopKemenyRat_def]
  push_cast
  rfl

/-- Bridge identifying the far-edge Kemeny derivative of `SimpleGraph.lollipopGraph r s` with the
real cast of `lollipopFarEdgeDerivRat r s` for all `1 ≤ r`, `1 ≤ s`. -/
theorem kemenyEdgeDeriv_lollipopGraph_farEdge_eq_rat {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr hs (by omega)} =
      (lollipopFarEdgeDerivRat r s : ℝ) := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs2
  · rw [kemenyEdgeDeriv_lollipopGraph_farEdge_one hr, lollipopFarEdgeDerivRat_def]
    push_cast
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpos : 0 < (r : ℝ) * ((r : ℝ) - 1) + 2 := by nlinarith
    have hne : (r : ℝ) * ((r : ℝ) - 1) + 2 ≠ 0 := hpos.ne'
    have hne2 : (r : ℝ) * ((r : ℝ) - 1) + 2 * 1 ≠ 0 := by simpa using hne
    field_simp [hne, hne2]
    ring
  · rw [kemenyEdgeDeriv_lollipopGraph_farEdge_of_two_le hr hs2, lollipopFarEdgeDerivRat_def]
    push_cast
    rfl

/-- By Theorem `kbounds`, the far-edge Kemeny derivative of `SimpleGraph.lollipopGraph r s` is at
most `(SimpleGraph.lollipopGraph r s).kemenyConstant` for all `1 ≤ r`, `1 ≤ s`. -/
theorem kemenyEdgeDeriv_lollipopGraph_farEdge_le_kemenyConstant {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr hs (by omega)} ≤
      (SimpleGraph.lollipopGraph r s).kemenyConstant := by
  rw [SimpleGraph.lollipopFarEdge_def]
  split_ifs
  · exact (kemenyEdgeDeriv_bounds (SimpleGraph.connected_lollipopGraph hr hs) _ _).2
  · exact (kemenyEdgeDeriv_bounds (SimpleGraph.connected_lollipopGraph hr hs) _ _).2

end RealBridges

/-! ### 2. Table 1 (`fig:max-dk`, `5 ≤ n ≤ 12`) Exact Values, Bounds, and Rounding -/

section Table1Values

/-- Exact rational far-edge Kemeny derivatives for the eight Table 1 (`fig:max-dk`) optimal
lollipop graphs `L_{r*, s*}` (`5 ≤ n ≤ 12`). -/
theorem lollipop_table1_farEdgeDeriv_exact :
    (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 53 / 50 ∧
    (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 133 / 72 ∧
    (SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 253 / 98 ∧
    (SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 701 / 200 ∧
    (SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 1061 / 242 ∧
    (SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 1187 / 225 ∧
    (SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 1607 / 256 ∧
    (SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 2087 / 289 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [kemenyEdgeDeriv_lollipopGraph_farEdge_eq_rat]
      norm_num [lollipopFarEdgeDerivRat_def]

/-- Exact rational Kemeny constants (= Theorem `kbounds` upper bounds) for the eight Table 1
(`fig:max-dk`) optimal lollipop graphs `L_{r*, s*}` (`5 ≤ n ≤ 12`). -/
theorem lollipop_table1_kemenyConstant_exact :
    (SimpleGraph.lollipopGraph 3 2).kemenyConstant = 73 / 15 ∧
    (SimpleGraph.lollipopGraph 3 3).kemenyConstant = 97 / 12 ∧
    (SimpleGraph.lollipopGraph 3 4).kemenyConstant = 254 / 21 ∧
    (SimpleGraph.lollipopGraph 4 4).kemenyConstant = 299 / 20 ∧
    (SimpleGraph.lollipopGraph 4 5).kemenyConstant = 457 / 22 ∧
    (SimpleGraph.lollipopGraph 5 5).kemenyConstant = 713 / 30 ∧
    (SimpleGraph.lollipopGraph 5 6).kemenyConstant = 2517 / 80 ∧
    (SimpleGraph.lollipopGraph 5 7).kemenyConstant = 6823 / 170 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [kemenyConstant_lollipopGraph_eq_rat (by omega) (by omega)]
      norm_num [lollipopKemenyRat_def]

/-- Explicit `dK_far ≤ K` inequalities for all eight Table 1 (`fig:max-dk`) lollipop graphs. -/
theorem lollipop_table1_farEdgeDeriv_le_kemenyConstant :
    (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 3 2).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 3 3).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 3 4).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 4 4).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 4 5).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 5 5).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 5 6).kemenyConstant ∧
    (SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ≤
      (SimpleGraph.lollipopGraph 5 7).kemenyConstant := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact kemenyEdgeDeriv_lollipopGraph_farEdge_le_kemenyConstant (by omega) (by omega)

/-- Two-decimal rounding bounds for `dK_far` (`1.85` at `(3, 3)` vs printed `1.86`, half-up
`3.505 → 3.51` at `(4, 4)`) and one-decimal rounding bounds for `K` (`14.95 → 15.0` half-up at
`(4, 4)`) across all eight rows of Table 1 (`fig:max-dk`, `main.tex:1059–1071`). -/
theorem lollipop_table1_approx :
    (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 1.06 ∧
    |(SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 1.85| < 1 / 200 ∧
    |(SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 2.58| < 1 / 200 ∧
    ((SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 3.505 ∧
      |(SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 3.51| ≤ 1 / 200) ∧
    |(SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 4.38| < 1 / 200 ∧
    |(SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 5.28| < 1 / 200 ∧
    |(SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 6.28| < 1 / 200 ∧
    |(SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 7.22| < 1 / 200 ∧
    |(SimpleGraph.lollipopGraph 3 2).kemenyConstant - 4.9| < 1 / 20 ∧
    |(SimpleGraph.lollipopGraph 3 3).kemenyConstant - 8.1| < 1 / 20 ∧
    |(SimpleGraph.lollipopGraph 3 4).kemenyConstant - 12.1| < 1 / 20 ∧
    ((SimpleGraph.lollipopGraph 4 4).kemenyConstant = 14.95 ∧
      |(SimpleGraph.lollipopGraph 4 4).kemenyConstant - 15.0| ≤ 1 / 20) ∧
    |(SimpleGraph.lollipopGraph 4 5).kemenyConstant - 20.8| < 1 / 20 ∧
    |(SimpleGraph.lollipopGraph 5 5).kemenyConstant - 23.8| < 1 / 20 ∧
    |(SimpleGraph.lollipopGraph 5 6).kemenyConstant - 31.5| < 1 / 20 ∧
    |(SimpleGraph.lollipopGraph 5 7).kemenyConstant - 40.1| < 1 / 20 := by
  rcases lollipop_table1_farEdgeDeriv_exact with ⟨d5, d6, d7, d8, d9, d10, d11, d12⟩
  rcases lollipop_table1_kemenyConstant_exact with ⟨k5, k6, k7, k8, k9, k10, k11, k12⟩
  simp only [d5, d6, d7, d8, d9, d10, d11, d12, k5, k6, k7, k8, k9, k10, k11, k12]
  norm_num

/-- At `n = 6`, `(SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv` at its far edge equals
`133 / 72 < 1855 / 1000`, so rounding to two decimal places gives `1.85` rather than `1.86`
printed in Table 1 (`main.tex:1065`). -/
theorem lollipop_three_three_farEdge_lt_printed :
    (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} < 1855 / 1000 := by
  rw [lollipop_table1_farEdgeDeriv_exact.2.1]
  norm_num

/-- Detailed rounding certificate for `L_{3, 3}` (`133 / 72 ∈ (1.845, 1.855)`), separating its
two-decimal value `1.85` from printed `1.86` (`main.tex:1065`) by more than `1 / 100`. -/
theorem lollipop_three_three_farEdge_rounding :
    (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 133 / 72 ∧
    1845 / 1000 < (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} < 1855 / 1000 ∧
    |(SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 1.85| < 1 / 200 ∧
    1 / 100 < |(SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} - 1.86| := by
  rw [lollipop_table1_farEdgeDeriv_exact.2.1]
  norm_num

end Table1Values

/-! ### 3. Full Table 1 Optimality Comparisons (`5 ≤ n ≤ 12`) -/

section Table1Optimality

private lemma lollipop_opt_of_rat_bound {n rStar sStar : ℕ} (hrS : 1 ≤ rStar)
    (hsS : 1 ≤ sStar) (hsumS : rStar + sStar = n)
    (hopt : ∀ r' : ℕ, 1 ≤ r' → r' < n →
      lollipopFarEdgeDerivRat r' (n - r') ≤ lollipopFarEdgeDerivRat rStar sStar ∧
        (r' ≠ rStar →
          lollipopFarEdgeDerivRat r' (n - r') < lollipopFarEdgeDerivRat rStar sStar))
    {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s') (hsum' : r' + s' = n) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph rStar sStar).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hrS hsS (by omega)} ∧
    ((r', s') ≠ (rStar, sStar) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph rStar sStar).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hrS hsS (by omega)}) := by
  rw [kemenyEdgeDeriv_lollipopGraph_farEdge_eq_rat hr' hs',
    kemenyEdgeDeriv_lollipopGraph_farEdge_eq_rat hrS hsS]
  have hs'_eq : s' = n - r' := by omega
  subst hs'_eq
  obtain ⟨hle, hlt⟩ := hopt r' hr' (by omega)
  exact ⟨by exact_mod_cast hle,
    fun hne ↦ by exact_mod_cast hlt (fun h ↦ hne (Prod.ext h (by omega)))⟩

/-- Table 1 optimality at `n = 5`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s', r' + s' = 5`),
`L_{3, 2}` uniquely maximizes the far-edge Kemeny derivative (`53 / 50`). -/
theorem lollipop_farEdge_max_five {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 5) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (3, 2) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 6`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s', r' + s' = 6`),
`L_{3, 3}` uniquely maximizes the far-edge Kemeny derivative (`133 / 72`). -/
theorem lollipop_farEdge_max_six {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 6) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (3, 3) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 7`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s', r' + s' = 7`),
`L_{3, 4}` uniquely maximizes the far-edge Kemeny derivative (`253 / 98`). -/
theorem lollipop_farEdge_max_seven {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 7) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (3, 4) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 8`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s', r' + s' = 8`),
`L_{4, 4}` uniquely maximizes the far-edge Kemeny derivative (`701 / 200`). -/
theorem lollipop_farEdge_max_eight {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 8) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (4, 4) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 9`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s', r' + s' = 9`),
`L_{4, 5}` uniquely maximizes the far-edge Kemeny derivative (`1061 / 242`). -/
theorem lollipop_farEdge_max_nine {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 9) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (4, 5) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 10`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s',
r' + s' = 10`), `L_{5, 5}` uniquely maximizes the far-edge Kemeny derivative (`1187 / 225`). -/
theorem lollipop_farEdge_max_ten {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 10) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (5, 5) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 11`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s',
r' + s' = 11`), `L_{5, 6}` uniquely maximizes the far-edge Kemeny derivative (`1607 / 256`). -/
theorem lollipop_farEdge_max_eleven {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 11) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (5, 6) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Table 1 optimality at `n = 12`: among all lollipops `L_{r', s'}` (`1 ≤ r', 1 ≤ s',
r' + s' = 12`), `L_{5, 7}` uniquely maximizes the far-edge Kemeny derivative (`2087 / 289`). -/
theorem lollipop_farEdge_max_twelve {r' s' : ℕ} (hr' : 1 ≤ r') (hs' : 1 ≤ s')
    (hsum : r' + s' = 12) :
    (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
      (SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
        {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
    ((r', s') ≠ (5, 7) →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
        (SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)}) := by
  refine lollipop_opt_of_rat_bound (by omega) (by omega) rfl (fun r' _ _ ↦ ?_) hr' hs' hsum
  interval_cases r' <;>
    exact ⟨by norm_num [lollipopFarEdgeDerivRat_def],
      fun hne ↦ by first | exact absurd rfl hne | norm_num [lollipopFarEdgeDerivRat_def]⟩

/-- Combined Table 1 (`fig:max-dk`) strict optimality across all orders `5 ≤ n ≤ 12`. -/
theorem lollipop_table1_optimality :
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 5 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (3, 2) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 3 2).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 6 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (3, 3) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 3 3).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 7 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (3, 4) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 3 4).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 8 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (4, 4) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 4 4).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 9 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (4, 5) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 4 5).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 10 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (5, 5) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 5 5).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 11 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (5, 6) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 5 6).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) ∧
    (∀ r' s' : ℕ, (hr' : 1 ≤ r') → (hs' : 1 ≤ s') → r' + s' = 12 →
      (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} ≤
        (SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} ∧
      ((r', s') ≠ (5, 7) →
        (SimpleGraph.lollipopGraph r' s').kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge hr' hs' (by omega)} <
          (SimpleGraph.lollipopGraph 5 7).kemenyEdgeDeriv
            {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)})) :=
  ⟨fun _ _ hr' hs' h ↦ lollipop_farEdge_max_five hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_six hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_seven hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_eight hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_nine hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_ten hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_eleven hr' hs' h,
   fun _ _ hr' hs' h ↦ lollipop_farEdge_max_twelve hr' hs' h⟩

end Table1Optimality

end

end Papers.arxiv_2211_01495
