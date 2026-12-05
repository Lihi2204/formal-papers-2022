module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Rowshan, "The $m$-bipartite Ramsey
   number of the $K_{2,2}$ versus $K_{6,6}$", arXiv:2202.13167,
   https://arxiv.org/abs/2202.13167. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13167.Defs

import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2202_13167.Eight
import Papers.arxiv_2202_13167.Seven

/-!
# Main Theorem: $m$-Bipartite Ramsey Number of $K_{2,2}$ versus $K_{6,6}$

This module assembles the main piecewise classification of $BR_m(K_{2,2}, K_{6,6})$ for all
$m \le 8$ from Yaser Rowshan, *The $m$-bipartite Ramsey number of the $K_{2,2}$ versus $K_{6,6}$*
(`arXiv:2202.13167`), together with sharpness of the $m \le 8$ range at $m = 9$ and resulting
lower and upper bounds on the balanced two-color bipartite Ramsey number $BR(K_{2,2}, K_{6,6})$,
under standard Lean axioms.

## Main declarations

- `mBipartiteRamseyNumber₂_k22_k66`, `mBipartiteRamseyNumber₂_k66_k22`,
  `mBipartiteRamseyNumber_k22_k66`: exact piecewise formula for $BR_m(K_{2,2}, K_{6,6})$ (and its
  symmetric and `Fin 2`-multicolor forms) across $m \le 8$.
- `isEdgeRamsey₂_completeBipartiteGraph_nine_fortythree`,
  `mBipartiteRamseyNumber₂_nine_k22_k66_le`, `mBipartiteRamseyNumber₂_nine_lt_eight_k22_k66`:
  star double-counting upper bound $BR_9(K_{2,2}, K_{6,6}) \le 43 < 45 = BR_8(K_{2,2}, K_{6,6})$,
  demonstrating that the piecewise formula for $m \le 8$ strictly drops at $m = 9$.
- `seven_le_bipartiteRamseyNumber₂_k22_k66`, `nine_le_bipartiteRamseyNumber₂_k22_k66`,
  `bipartiteRamseyNumber₂_k22_k66_le_fortyfive`, `bipartiteRamseyNumber₂_k22_k66_le_fortythree`:
  consequences for the balanced bipartite Ramsey number $BR(K_{2,2}, K_{6,6})$.

## Source correspondence

Source file: `BI.tex` (`arXiv:2202.13167`):

- Section 1, Main Theorem (, `BI.tex` lines 149–161) and Section 2 proof (`BI.tex`
  lines 335–337): `mBipartiteRamseyNumber₂_k22_k66`, `mBipartiteRamseyNumber₂_k66_k22`, and
  `mBipartiteRamseyNumber_k22_k66`.
- Additional consequences for $m = 9$ hypothesis sharpness and the diagonal bipartite Ramsey number
  $BR(K_{2,2}, K_{6,6})$ (`BI.tex` lines 96–97, 104–106):
  `isEdgeRamsey₂_completeBipartiteGraph_nine_fortythree`,
  `mBipartiteRamseyNumber₂_nine_k22_k66_le`, `mBipartiteRamseyNumber₂_nine_lt_eight_k22_k66`,
  `seven_le_bipartiteRamseyNumber₂_k22_k66`, `nine_le_bipartiteRamseyNumber₂_k22_k66`,
  `bipartiteRamseyNumber₂_k22_k66_le_fortyfive`, and
  `bipartiteRamseyNumber₂_k22_k66_le_fortythree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_13167

open Finset
open scoped SimpleGraph

/-! ### 1. Main Piecewise Evaluation for $m \le 8$ -/

section MainTheorem

/-- Exact piecewise evaluation of the two-color $m$-bipartite Ramsey number
$BR_m(K_{2,2}, K_{6,6})$ for all $m \le 8$: it diverges (`= ⊤`) for $m \le 6$, equals $57$ at
$m = 7$, and equals $45$ at $m = 8$. -/
theorem mBipartiteRamseyNumber₂_k22_k66 {m : ℕ} (hm : m ≤ 8) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) =
      if m ≤ 6 then ⊤ else if m = 7 then 57 else 45 := by
  split_ifs with h6 h7
  · exact mBipartiteRamseyNumber₂_k22_k66_eq_top_of_le_six h6
  · subst h7
    exact mBipartiteRamseyNumber₂_seven_k22_k66
  · obtain rfl : m = 8 := by omega
    exact mBipartiteRamseyNumber₂_eight_k22_k66

/-- Symmetric piecewise evaluation of $BR_m(K_{6,6}, K_{2,2})$ for all $m \le 8$ obtained by
swapping the two target graphs. -/
theorem mBipartiteRamseyNumber₂_k66_k22 {m : ℕ} (hm : m ≤ 8) :
    mBipartiteRamseyNumber₂ m (completeBipartiteGraph (Fin 6) (Fin 6))
      (completeBipartiteGraph (Fin 2) (Fin 2)) =
      if m ≤ 6 then ⊤ else if m = 7 then 57 else 45 := by
  rw [mBipartiteRamseyNumber₂_comm, mBipartiteRamseyNumber₂_k22_k66 hm]

/-- Multicolor `Fin 2`-indexed specialization of the exact piecewise formula for
$BR_m(K_{2,2}, K_{6,6})$ across all $m \le 8$. -/
theorem mBipartiteRamseyNumber_k22_k66 {m : ℕ} (hm : m ≤ 8) :
    mBipartiteRamseyNumber m
      (W := Fin.cases (motive := fun _ ↦ Type) (Fin 2 ⊕ Fin 2) (fun _ : Fin 1 ↦ Fin 6 ⊕ Fin 6))
      (Fin.cases (completeBipartiteGraph (Fin 2) (Fin 2))
        (fun _ ↦ completeBipartiteGraph (Fin 6) (Fin 6))) =
      if m ≤ 6 then ⊤ else if m = 7 then 57 else 45 := by
  rw [mBipartiteRamseyNumber_fin_two, mBipartiteRamseyNumber₂_k22_k66 hm]

end MainTheorem

/-! ### 2. Sharpness of $m \le 8$ at $m = 9$ -/

section SharpnessAtNine

/-- Upper Ramsey arrow at $m = 9$, $b = 43$: `completeBipartiteGraph (Fin 9) (Fin 43)` is
edge-Ramsey for $(K_{2,2}, K_{6,6})$, proved via star double-counting on right-part degrees in a
subgraph $G$ and its relative bipartite complement $\overline{G}$. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_nine_fortythree :
    (completeBipartiteGraph (Fin 9) (Fin 43)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  classical
  rw [isEdgeRamsey₂_iff_forall_le]
  intro G hG
  by_contra hnot
  rw [not_or, ← bipartiteCompl_def] at hnot
  rcases hnot with ⟨h22, h66⟩
  have hc2 : ∑ y : Fin 43, (rightNeighborFinset G y).card.choose 2 ≤ 36 :=
    (sum_choose_card_rightNeighborFinset_le hG h22).trans (by decide)
  have hc6 : ∑ y : Fin 43, (9 - (rightNeighborFinset G y).card).choose 6 ≤ 420 := by
    have h := sum_choose_sub_card_rightNeighborFinset_le h66
    rw [Fintype.card_fin] at h
    exact h.trans (by decide)
  have hpt : ∀ d : ℕ, d ≤ 9 → 28 ≤ 21 * d.choose 2 + (9 - d).choose 6 := fun d hd ↦ by
    interval_cases d <;> decide
  have hsum : 1204 ≤ ∑ y : Fin 43,
      (21 * (rightNeighborFinset G y).card.choose 2 +
        (9 - (rightNeighborFinset G y).card).choose 6) := by
    calc
      1204 = ∑ _y : Fin 43, 28 := by simp
      _ ≤ ∑ y : Fin 43,
            (21 * (rightNeighborFinset G y).card.choose 2 +
              (9 - (rightNeighborFinset G y).card).choose 6) :=
          Finset.sum_le_sum fun y _ ↦
            hpt _ ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin]))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  omega

/-- Upper bound $BR_9(K_{2,2}, K_{6,6}) \le 43$ at $m = 9$. -/
theorem mBipartiteRamseyNumber₂_nine_k22_k66_le :
    mBipartiteRamseyNumber₂ 9 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) ≤ 43 := by
  change mBipartiteRamseyNumber₂ 9 (completeBipartiteGraph (Fin 2) (Fin 2))
    (completeBipartiteGraph (Fin 6) (Fin 6)) ≤ ((43 : ℕ) : ℕ∞)
  exact mBipartiteRamseyNumber₂_le_coe_iff.mpr
    isEdgeRamsey₂_completeBipartiteGraph_nine_fortythree

/-- Strict decrease $BR_9(K_{2,2}, K_{6,6}) < BR_8(K_{2,2}, K_{6,6})$, confirming that the upper
bound $m \le 8$ in `mBipartiteRamseyNumber₂_k22_k66` cannot be extended to $m = 9$ with value
$45$. -/
theorem mBipartiteRamseyNumber₂_nine_lt_eight_k22_k66 :
    mBipartiteRamseyNumber₂ 9 (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) <
      mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 2) (Fin 2))
        (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  rw [mBipartiteRamseyNumber₂_eight_k22_k66]
  refine lt_of_le_of_lt mBipartiteRamseyNumber₂_nine_k22_k66_le ?_
  change ((43 : ℕ) : ℕ∞) < ((45 : ℕ) : ℕ∞)
  exact Nat.cast_lt.mpr (by decide)

end SharpnessAtNine

/-! ### 3. Diagonal Bipartite Ramsey Number Bounds -/

section DiagonalBounds

/-- Lower bound $7 \le BR(K_{2,2}, K_{6,6})$ on the balanced two-color bipartite Ramsey number,
deduced from the non-existence $BR_b(K_{2,2}, K_{6,6}) = \top$ for all $b \le 6$. -/
theorem seven_le_bipartiteRamseyNumber₂_k22_k66 :
    7 ≤ bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  change ((7 : ℕ) : ℕ∞) ≤ _
  rw [bipartiteRamseyNumber₂_eq_sInf_mBipartiteRamseyNumber₂]
  refine le_iInf fun b ↦ ?_
  by_cases hb : b ≤ 6
  · rw [mBipartiteRamseyNumber₂_k22_k66_eq_top_of_le_six hb]
    exact le_top.trans (le_max_right _ _)
  · exact (Nat.cast_le.mpr (by omega : 7 ≤ b)).trans (le_max_left _ _)

/-- Sharper lower bound $9 \le BR(K_{2,2}, K_{6,6})$ on the balanced two-color bipartite Ramsey
number, combining the full $m \le 8$ evaluation `mBipartiteRamseyNumber₂_k22_k66`. -/
theorem nine_le_bipartiteRamseyNumber₂_k22_k66 :
    9 ≤ bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) := by
  change ((9 : ℕ) : ℕ∞) ≤ _
  rw [bipartiteRamseyNumber₂_eq_sInf_mBipartiteRamseyNumber₂]
  refine le_iInf fun b ↦ ?_
  by_cases hb : b ≤ 8
  · rw [mBipartiteRamseyNumber₂_k22_k66 hb]
    split_ifs
    · exact le_top.trans (le_max_right _ _)
    · exact (Nat.cast_le.mpr (by decide : 9 ≤ 57)).trans (le_max_right _ _)
    · exact (Nat.cast_le.mpr (by decide : 9 ≤ 45)).trans (le_max_right _ _)
  · exact (Nat.cast_le.mpr (by omega : 9 ≤ b)).trans (le_max_left _ _)

/-- Diagonal upper bound $BR(K_{2,2}, K_{6,6}) \le 45$, deduced from $BR_8(K_{2,2}, K_{6,6}) = 45$
and antitonicity of $BR_m$ in $m$ along $8 \le 45$. -/
theorem bipartiteRamseyNumber₂_k22_k66_le_fortyfive :
    bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) ≤ 45 := by
  change bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin 2) (Fin 2))
    (completeBipartiteGraph (Fin 6) (Fin 6)) ≤ ((45 : ℕ) : ℕ∞)
  rw [mBipartiteRamseyNumber₂_self_le_iff]
  calc
    mBipartiteRamseyNumber₂ 45 (completeBipartiteGraph (Fin 2) (Fin 2))
        (completeBipartiteGraph (Fin 6) (Fin 6))
      ≤ mBipartiteRamseyNumber₂ 8 (completeBipartiteGraph (Fin 2) (Fin 2))
          (completeBipartiteGraph (Fin 6) (Fin 6)) :=
        mBipartiteRamseyNumber₂_anti_left (by decide : 8 ≤ 45)
    _ = ((45 : ℕ) : ℕ∞) := mBipartiteRamseyNumber₂_eight_k22_k66

/-- Refined diagonal upper bound $BR(K_{2,2}, K_{6,6}) \le 43$, deduced from
$BR_9(K_{2,2}, K_{6,6}) \le 43$ and antitonicity of $BR_m$ in $m$ along $9 \le 43$. -/
theorem bipartiteRamseyNumber₂_k22_k66_le_fortythree :
    bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 6) (Fin 6)) ≤ 43 := by
  change bipartiteRamseyNumber₂ (completeBipartiteGraph (Fin 2) (Fin 2))
    (completeBipartiteGraph (Fin 6) (Fin 6)) ≤ ((43 : ℕ) : ℕ∞)
  rw [mBipartiteRamseyNumber₂_self_le_iff]
  exact (mBipartiteRamseyNumber₂_anti_left (by decide : 9 ≤ 43)).trans
    mBipartiteRamseyNumber₂_nine_k22_k66_le

end DiagonalBounds

end Papers.arxiv_2202_13167
