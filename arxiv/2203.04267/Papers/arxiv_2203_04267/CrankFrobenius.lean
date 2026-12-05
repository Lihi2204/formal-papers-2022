module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "A Bijective Proof of a
   Generalization of the Non-Negative Crank-Odd Mex Identity", arXiv:2203.04267,
   https://arxiv.org/abs/2203.04267, DOI: https://doi.org/10.37236/11472. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04267.Defs
import PaperLib.Combinatorics.Young.RowLens

/-!
# Crank–Frobenius Bijection $\Gamma_j$ and Theorem 1.12

This module formalizes Section 6 (*Bijective proof of Theorem 1.12*) and Theorem 1.12 of
Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex Identity*
(`arXiv:2203.04267`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `YoungDiagram` and `Nat.Partition` carriers.

## Main declarations

- `crank_le_neg_iff_frobeniusCritIdx_diagram`, `crank_le_neg_iff_konanCritIdx`:
  Hopkins–Sellers–Yee combinatorial characterization $\mathrm{crank}(\lambda) \le -j \iff
  \omega(\lambda) \ge d_j^\lambda + j$.
- `crank_eq_neg_iff_interval_diagram`, `crank_eq_neg_iff_interval`,
  `crank_eq_neg_iff_frobeniusCritIdx_diagram`, `crank_eq_neg_iff_konanCritIdx`:
  interval and exact equality characterizations of $\mathrm{crank}(\lambda) = -j$.
- `gammaMultiset`, `gammaDiagram`, `gammaInvSplitIdx`, `gammaInvMultiset`, `gammaInvDiagram`:
  Konan's explicit forward and inverse part-surgery maps $\Gamma_j$ and $\Gamma_j^{-1}$.
- `gammaDiagram_rowLen`, `colLen_zero_gammaDiagram`, `card_gammaDiagram`,
  `frobeniusCritIdx_gammaDiagram`, `crank_gammaDiagram_le`,
  `two_mul_frobeniusCritIdx_add_le_colLen_zero`, `gammaInvDiagram_rowLen`,
  `colLen_zero_gammaInvDiagram`, `card_gammaInvDiagram`, `frobeniusCritIdx_gammaInvDiagram`,
  `avoidsFrobeniusTop_gammaInvDiagram`, `hasPartDiagram_gammaInvDiagram`,
  `gammaInvDiagram_gammaDiagram`, `gammaDiagram_gammaInvDiagram`:
  piecewise row-length formulas, length/weight identities, critical-index invariance, codomain
  membership, and mutual invertibility for $|\lambda| > 1$.
- `gammaDiagramEquiv`, `gammaPartEquiv`, `thm_crank_frobenius`,
  `thm_crank_frobenius_sharp_one_zero`: ungraded and weight-graded bijections, equinumerosity for
  $n > 1$, and sharpness at $n = 1, j = 0$.
- `example_crank_frobenius_row1`, `example_crank_frobenius_row2`,
  `example_crank_frobenius_row3_counterexample`, `example_crank_frobenius_row3_repaired`,
  `example_crank_frobenius_row4`, `example_crank_frobenius_row5`, `example_crank_frobenius_row6`:
  worked evaluations of $\Gamma_j$, shifted-staircase families, and the row-3 odd-length repair.

## Source correspondence

Source file: `main.tex` (lines 208–210 and 603–676):
-  (lines 208–210): `gammaPartEquiv`, `thm_crank_frobenius`,
  `thm_crank_frobenius_sharp_one_zero`.
-  & proof (lines 607–610, 616–628):
  `crank_le_neg_iff_frobeniusCritIdx_diagram`, `crank_le_neg_iff_konanCritIdx`.
- Remark (lines 612–614): `crank_eq_neg_iff_interval_diagram`, `crank_eq_neg_iff_interval`,
  `crank_eq_neg_iff_frobeniusCritIdx_diagram`, `crank_eq_neg_iff_konanCritIdx`.
- Construction of $\Gamma_j$ and $\Gamma_j^{-1}$ (lines 630–656): `gammaDiagram`,
  `gammaInvDiagram`, `gammaDiagram_rowLen`, `colLen_zero_gammaDiagram`,
  `two_mul_frobeniusCritIdx_add_le_colLen_zero`, `gammaInvDiagram_rowLen`,
  `colLen_zero_gammaInvDiagram`, `card_gammaDiagram`, `frobeniusCritIdx_gammaDiagram`,
  `crank_gammaDiagram_le`, `card_gammaInvDiagram`, `frobeniusCritIdx_gammaInvDiagram`,
  `avoidsFrobeniusTop_gammaInvDiagram`, `hasPartDiagram_gammaInvDiagram`,
  `gammaInvDiagram_gammaDiagram`, `gammaDiagram_gammaInvDiagram`, `gammaDiagramEquiv`.
-  (lines 658–676): `example_crank_frobenius_row1`,
  `example_crank_frobenius_row2`, `example_crank_frobenius_row3_counterexample`,
  `example_crank_frobenius_row3_repaired`, `example_crank_frobenius_row4`,
  `example_crank_frobenius_row5`, `example_crank_frobenius_row6`.

## Formalization Notes

In  (`main.tex`, line 668), row 3 lists $\lambda = \Delta_{j-1, 2k}$
for $j \ge 1$ with critical index $k$ and image
$(2k - 1 + j, \dots, k + j, k + j, \dots, 1 + j, 1^{k + j})$. However, for $j \ge 1$,
$\Delta_{j-1, 0} = \emptyset \notin \overline{\mathcal{P}}_j$, and for $k \ge 1$,
$\Delta_{j-1, 2k} = (2k - 1 + j, \dots, j)$ has $k$-th part $k + j$, so
$\lambda_k - k = j$ ($\Delta_{j-1, 2k} \notin \mathcal{F}_j$) and $|\Delta_{j-1, 2k}|$ is strictly
smaller than the column-4 weight by $2k + j$ (`example_crank_frobenius_row3_counterexample`). The
intended odd-length shifted staircase $\lambda = \Delta_{j-1, 2k+1} = (2k + j, \dots, j)$ belongs
to $\mathcal{F}_j \cap \overline{\mathcal{P}}_j$ and satisfies all columns of row 3
(`example_crank_frobenius_row3_repaired`).
-/

public section

namespace Papers.arxiv_2203_04267

open YoungDiagram Nat.Partition
open scoped BigOperators Finset

private theorem ite_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private theorem ite_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-! ### Hopkins–Sellers–Yee Crank Inequality and Negative-Crank Characterizations -/

/-- **Hopkins–Sellers–Yee crank inequality** on `YoungDiagram`:
$\mathrm{crank}(\lambda) \le -j \iff d_j^\lambda + j \le \omega(\lambda)$, proved directly along
the empty, $\omega(\lambda) \ge d_j^\lambda + j$, $0 < \omega(\lambda) < d_j^\lambda + j$, and
$\omega(\lambda) = 0$ cases. -/
theorem crank_le_neg_iff_frobeniusCritIdx_diagram (la : YoungDiagram) (j : ℕ) :
    la.crank ≤ -(j : ℤ) ↔ la.frobeniusCritIdx j + j ≤ la.onesCount := by
  rcases eq_or_ne la ⊥ with rfl | hne
  · simp only [crank_bot, frobeniusCritIdx_bot, zero_add, onesCount_bot]; omega
  · have hdur_len : 0 < la.durfeeLen :=
      Nat.pos_of_ne_zero (fun h0 ↦ hne (durfeeLen_eq_zero_iff.mp h0))
    have hmem00 : (0, 0) ∈ la := diag_mem_iff_lt_durfeeLen.mpr hdur_len
    have hdur_pos : 0 < la.frobeniusCritIdx 0 := by
      rw [frobeniusCritIdx_zero, lt_durfee_iff]; exact hmem00
    have hrow0_pos : 0 < la.rowLen 0 := mem_iff_lt_rowLen.mp hmem00
    constructor
    · intro hle
      rcases Nat.eq_zero_or_pos la.onesCount with hw0 | hw_pos
      · rw [crank_of_onesCount_eq_zero hw0] at hle; omega
      · by_contra! hlt
        have hgt_ge : la.frobeniusCritIdx j ≤ la.gtOnesCount := by
          rcases Nat.eq_zero_or_pos (la.frobeniusCritIdx j) with hd0 | hd_pos
          · omega
          · have hrow_ge := (frobeniusCritIdx_bounds la j).1 hd_pos
            have hmem : (la.frobeniusCritIdx j - 1, la.onesCount) ∈ la :=
              mem_iff_lt_rowLen.mpr (by omega)
            rw [gtOnesCount_eq_colLen]; have := mem_iff_lt_colLen.mp hmem; omega
        rw [crank_of_onesCount_pos hw_pos] at hle; omega
    · intro hge
      have hd0_le : la.frobeniusCritIdx 0 ≤ la.frobeniusCritIdx j + j := by
        simpa using la.monotone_frobeniusCritIdx_add (Nat.zero_le j)
      have hw_pos : 0 < la.onesCount := lt_of_lt_of_le hdur_pos (hd0_le.trans hge)
      have hrow_le : la.rowLen (la.frobeniusCritIdx j) ≤ la.onesCount := by
        have := (frobeniusCritIdx_bounds la j).2; omega
      have hgt_le : la.gtOnesCount ≤ la.frobeniusCritIdx j := by
        rw [gtOnesCount_eq_colLen]; by_contra! hlt
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt); omega
      rw [crank_of_onesCount_pos hw_pos]; omega

/-- **Hopkins–Sellers–Yee crank inequality** on `n.Partition`:
`p.crank ≤ -(j : ℤ) ↔ konanCritIdx p j + j ≤ p.onesCount`. -/
theorem crank_le_neg_iff_konanCritIdx {n : ℕ} (p : n.Partition) (j : ℕ) :
    p.crank ≤ -(j : ℤ) ↔ konanCritIdx p j + j ≤ p.onesCount := by
  rw [← p.crank_ofPartition, ← p.onesCount_ofPartition, konanCritIdx_def]
  exact crank_le_neg_iff_frobeniusCritIdx_diagram (YoungDiagram.ofPartition p) j

/-- Interval characterization of negative crank on `YoungDiagram`:
`la.crank = -(j : ℤ)` iff `d_j^λ + j ≤ ω(λ) < d_{j+1}^λ + j + 1`. -/
theorem crank_eq_neg_iff_interval_diagram (la : YoungDiagram) (j : ℕ) :
    la.crank = -(j : ℤ) ↔
      la.frobeniusCritIdx j + j ≤ la.onesCount ∧
        la.onesCount < la.frobeniusCritIdx (j + 1) + j + 1 := by
  have h1 := crank_le_neg_iff_frobeniusCritIdx_diagram la j
  have h2 := crank_le_neg_iff_frobeniusCritIdx_diagram la (j + 1)
  have heq : la.crank = -(j : ℤ) ↔ la.crank ≤ -(j : ℤ) ∧ ¬ la.crank ≤ -((j + 1 : ℕ) : ℤ) := by
    push_cast; omega
  rw [heq, h1, h2, not_le]; omega

/-- Interval characterization of negative crank on `n.Partition`:
`p.crank = -(j : ℤ)` iff `konanCritIdx p j + j ≤ p.onesCount < konanCritIdx p (j + 1) + j + 1`. -/
theorem crank_eq_neg_iff_interval {n : ℕ} (p : n.Partition) (j : ℕ) :
    p.crank = -(j : ℤ) ↔
      konanCritIdx p j + j ≤ p.onesCount ∧
        p.onesCount < konanCritIdx p (j + 1) + j + 1 := by
  rw [← p.crank_ofPartition, ← p.onesCount_ofPartition, konanCritIdx_def, konanCritIdx_def]
  exact crank_eq_neg_iff_interval_diagram (YoungDiagram.ofPartition p) j

/-- Exact negative-crank triple characterization on `YoungDiagram`:
`la.crank = -(j : ℤ)` iff `ω(λ) = d_j^λ + j`, `η(λ) = d_j^λ`, and `d_{j+1}^λ = d_j^λ`. -/
theorem crank_eq_neg_iff_frobeniusCritIdx_diagram (la : YoungDiagram) (j : ℕ) :
    la.crank = -(j : ℤ) ↔
      la.onesCount = la.frobeniusCritIdx j + j ∧ la.gtOnesCount = la.frobeniusCritIdx j ∧
        la.frobeniusCritIdx (j + 1) = la.frobeniusCritIdx j :=
  la.crank_eq_neg_iff_frobeniusCritIdx j

/-- Exact negative-crank triple characterization on `n.Partition`:
`p.crank = -(j : ℤ)` iff `p.onesCount = konanCritIdx p j + j`,
`p.gtOnesCount = konanCritIdx p j`, and `konanCritIdx p (j + 1) = konanCritIdx p j`. -/
theorem crank_eq_neg_iff_konanCritIdx {n : ℕ} (p : n.Partition) (j : ℕ) :
    p.crank = -(j : ℤ) ↔
      p.onesCount = konanCritIdx p j + j ∧ p.gtOnesCount = konanCritIdx p j ∧
        konanCritIdx p (j + 1) = konanCritIdx p j := by
  rw [konanCritIdx_def, konanCritIdx_def]; exact p.crank_eq_neg_iff_frobeniusCritIdx j

/-! ### Konan's Explicit Part-Surgery Maps $\Gamma_j$ and $\Gamma_j^{-1}$ -/

/-- Multiset of positive parts defining Konan's forward map $\Gamma_j$: subtract `1` from the
`d = la.frobeniusCritIdx j` largest finite parts (retaining positive parts), delete one part
equal to `j` when `1 ≤ j`, and append `d + j` parts equal to `1`. -/
def gammaMultiset (j : ℕ) (la : YoungDiagram) : Multiset ℕ :=
  let d := la.frobeniusCritIdx j
  ((((la.rowLens.take d).map (· - 1)).filter (0 < ·) : List ℕ) : Multiset ℕ) +
    (if 1 ≤ j then ((la.rowLens.drop d : List ℕ) : Multiset ℕ).erase j
     else (la.rowLens.drop d : List ℕ)) + Multiset.replicate (d + j) 1

/-- Definitional unfolding of `gammaMultiset`. -/
theorem gammaMultiset_def (j : ℕ) (la : YoungDiagram) :
    gammaMultiset j la =
      let d := la.frobeniusCritIdx j
      ((((la.rowLens.take d).map (· - 1)).filter (0 < ·) : List ℕ) : Multiset ℕ) +
        (if 1 ≤ j then ((la.rowLens.drop d : List ℕ) : Multiset ℕ).erase j
         else (la.rowLens.drop d : List ℕ)) + Multiset.replicate (d + j) 1 := by rfl

private theorem pos_of_mem_gammaMultiset (j : ℕ) (la : YoungDiagram) {x : ℕ}
    (hx : x ∈ gammaMultiset j la) : 0 < x := by
  rw [gammaMultiset_def] at hx; simp only [Multiset.mem_add] at hx
  rcases hx with (hx1 | hx2) | hx3
  · rw [Multiset.mem_coe, List.mem_filter] at hx1; exact of_decide_eq_true hx1.2
  · split_ifs at hx2 with hj
    · exact la.pos_of_mem_rowLens x
        (List.mem_of_mem_drop (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hx2)))
    · rw [Multiset.mem_coe] at hx2; exact la.pos_of_mem_rowLens x (List.mem_of_mem_drop hx2)
  · rw [Multiset.mem_replicate] at hx3; omega

/-- Konan's forward part-surgery map $\Gamma_j$ on `YoungDiagram`. -/
def gammaDiagram (j : ℕ) (la : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLens ((gammaMultiset j la).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE

/-- Definitional unfolding of `gammaDiagram`. -/
theorem gammaDiagram_def (j : ℕ) (la : YoungDiagram) :
    gammaDiagram j la = YoungDiagram.ofRowLens ((gammaMultiset j la).sort (· ≥ ·))
      (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE := by rfl

/-- Split index $t^\mu$ for Konan's inverse map $\Gamma_j^{-1}$: `μ.colLen 0 - μ.frobeniusCritIdx 0`
when `j = 0`, and `μ.colLen j` (the number of parts strictly greater than `j`) when `1 ≤ j`. -/
def gammaInvSplitIdx (j : ℕ) (μ : YoungDiagram) : ℕ :=
  if j = 0 then μ.colLen 0 - μ.frobeniusCritIdx 0 else μ.colLen j

/-- Definitional unfolding of `gammaInvSplitIdx`. -/
theorem gammaInvSplitIdx_def (j : ℕ) (μ : YoungDiagram) :
    gammaInvSplitIdx j μ =
      if j = 0 then μ.colLen 0 - μ.frobeniusCritIdx 0 else μ.colLen j := by rfl

/-- Evaluation of `gammaInvSplitIdx` at `0`. -/
@[simp]
theorem gammaInvSplitIdx_zero (μ : YoungDiagram) :
    gammaInvSplitIdx 0 μ = μ.colLen 0 - μ.frobeniusCritIdx 0 := by rfl

/-- Evaluation of `gammaInvSplitIdx` at `1 ≤ j`. -/
theorem gammaInvSplitIdx_of_pos {j : ℕ} (hj : 1 ≤ j) (μ : YoungDiagram) :
    gammaInvSplitIdx j μ = μ.colLen j := by rw [gammaInvSplitIdx_def, ite_neg (by omega)]

/-- Multiset of positive parts defining Konan's inverse map $\Gamma_j^{-1}$: delete
`d + j` parts equal to `1` (`d = μ.frobeniusCritIdx j`), add `1` to the `d` largest remaining
finite parts, and add one part equal to `j` when `1 ≤ j`. -/
def gammaInvMultiset (j : ℕ) (μ : YoungDiagram) : Multiset ℕ :=
  let d := μ.frobeniusCritIdx j
  let rem := (((μ.rowLens : Multiset ℕ) - Multiset.replicate (d + j) 1).sort (· ≥ ·))
  (((rem.take d).map (· + 1) : List ℕ) : Multiset ℕ) + (rem.drop d : List ℕ) +
    (if 1 ≤ j then {j} else 0)

/-- Definitional unfolding of `gammaInvMultiset`. -/
theorem gammaInvMultiset_def (j : ℕ) (μ : YoungDiagram) :
    gammaInvMultiset j μ =
      let d := μ.frobeniusCritIdx j
      let rem := (((μ.rowLens : Multiset ℕ) - Multiset.replicate (d + j) 1).sort (· ≥ ·))
      (((rem.take d).map (· + 1) : List ℕ) : Multiset ℕ) + (rem.drop d : List ℕ) +
        (if 1 ≤ j then {j} else 0) := by rfl

private theorem pos_of_mem_gammaInvMultiset (j : ℕ) (μ : YoungDiagram) {x : ℕ}
    (hx : x ∈ gammaInvMultiset j μ) : 0 < x := by
  rw [gammaInvMultiset_def] at hx; simp only [Multiset.mem_add] at hx
  rcases hx with (hx1 | hx2) | hx3
  · rw [Multiset.mem_coe, List.mem_map] at hx1; rcases hx1 with ⟨_, _, rfl⟩; omega
  · rw [Multiset.mem_coe] at hx2
    have hmem := (Multiset.mem_sort _).mp (List.mem_of_mem_drop hx2)
    exact μ.pos_of_mem_rowLens x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem)
  · split_ifs at hx3 with hj
    · rw [Multiset.mem_singleton] at hx3; omega
    · simp at hx3

/-- Konan's inverse part-surgery map $\Gamma_j^{-1}$ on `YoungDiagram`. -/
def gammaInvDiagram (j : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLens ((gammaInvMultiset j μ).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE

/-- Definitional unfolding of `gammaInvDiagram`. -/
theorem gammaInvDiagram_def (j : ℕ) (μ : YoungDiagram) :
    gammaInvDiagram j μ =
      YoungDiagram.ofRowLens ((gammaInvMultiset j μ).sort (· ≥ ·))
        (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE := by rfl

/-! ### Row-Length Formulas, Length Bounds, and Bijection Properties -/

private theorem frobeniusCritIdx_le_colLen (μ : YoungDiagram) (j : ℕ) :
    μ.frobeniusCritIdx j ≤ μ.colLen j := by
  rcases Nat.eq_zero_or_pos (μ.frobeniusCritIdx j) with h0 | hpos
  · omega
  · have hmem : (μ.frobeniusCritIdx j - 1, μ.frobeniusCritIdx j - 1 + j) ∈ μ :=
      lt_frobeniusCritIdx_iff.mp (Nat.sub_lt hpos Nat.one_pos)
    have hj : (μ.frobeniusCritIdx j - 1, j) ∈ μ :=
      μ.up_left_mem le_rfl (by omega : j ≤ μ.frobeniusCritIdx j - 1 + j) hmem
    have := mem_iff_lt_colLen.mp hj; omega

private theorem colLen_lt_colLen_zero_and_rowLen_eq {μ : YoungDiagram} {j : ℕ}
    (hj : 1 ≤ j) (hpart : hasPartDiagram μ j) :
    μ.colLen j < μ.colLen 0 ∧ μ.rowLen (μ.colLen j) = j := by
  have hrm : 0 < μ.rowMult j := (hasPartDiagram_of_pos (by omega)).mp hpart
  rw [rowMult_def, Finset.card_pos] at hrm
  obtain ⟨r, hr⟩ := hrm
  rw [Finset.mem_filter, Finset.mem_range] at hr
  have hge : μ.colLen j ≤ r := by
    by_contra! hlt
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt); omega
  refine ⟨by omega, ?_⟩
  have hle1 : μ.rowLen (μ.colLen j) ≤ j := by
    by_contra! hgt
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt); omega
  have hle2 : j ≤ μ.rowLen (μ.colLen j) := hr.2 ▸ μ.rowLen_anti (μ.colLen j) r hge
  omega

private theorem rowLens_eq_ofFn (μ : YoungDiagram) :
    μ.rowLens = List.ofFn (fun i : Fin (μ.colLen 0) ↦ μ.rowLen i) := by
  apply List.ext_getElem
  · rw [μ.length_rowLens, List.length_ofFn]
  · intro i hi1 _
    rw [List.getElem_ofFn]
    have hget := μ.getD_rowLens i
    rwa [List.getD_eq_getElem _ _ hi1] at hget

private def gammaRowFun (j : ℕ) (la : YoungDiagram) (i : ℕ) : ℕ :=
  let d := la.frobeniusCritIdx j
  let t := la.colLen j
  let L := la.colLen 0 - (if 1 ≤ j then 1 else 0)
  if i < d then la.rowLen i - 1
  else if i < t then la.rowLen i
  else if i < L then la.rowLen (i + 1)
  else if i < L + d + j then 1
  else 0

private theorem gammaRowFun_antitone {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) :
    Antitone (gammaRowFun j la) := by
  have hdt : la.frobeniusCritIdx j ≤ la.colLen j := frobeniusCritIdx_le_colLen la j
  have hd_strict := (avoidsFrobeniusTop_iff_strict la j).mp hfrob
  have hd_upper : la.rowLen (la.frobeniusCritIdx j) ≤ la.frobeniusCritIdx j + j := by
    have := (frobeniusCritIdx_bounds la j).2; omega
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hanti1 := la.rowLen_anti i (i + 1) (Nat.le_succ i)
  have hanti2 := la.rowLen_anti i (i + 2) (by omega)
  have hanti3 := la.rowLen_anti (i + 1) (i + 2) (Nat.le_succ _)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · dsimp only [gammaRowFun]
    rw [ite_neg (by decide : ¬ (1 ≤ 0))]; simp only [Nat.sub_zero, add_zero]
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals try omega
    · have htop := hd_strict (by omega)
      rw [show la.frobeniusCritIdx 0 - 1 = i by omega] at htop
      rw [show i + 1 = la.frobeniusCritIdx 0 by omega]; omega
    · have htop := hd_strict (by omega)
      rw [show la.frobeniusCritIdx 0 - 1 = i by omega] at htop; omega
    · exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr ‹i < la.colLen 0›)
  · have hj1 : 1 ≤ j := hj
    have ht_lt : la.colLen j < la.colLen 0 := (colLen_lt_colLen_zero_and_rowLen_eq hj1 hpart).1
    dsimp only [gammaRowFun]; rw [ite_pos hj1]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try omega
    · have htop := hd_strict (by omega)
      rw [show la.frobeniusCritIdx j - 1 = i by omega] at htop
      rw [show i + 1 = la.frobeniusCritIdx j by omega]; omega
    · have htop := hd_strict (by omega)
      rw [show la.frobeniusCritIdx j - 1 = i by omega] at htop
      have := la.rowLen_anti (la.frobeniusCritIdx j) (i + 1 + 1) (by omega); omega
    · have htop := hd_strict (by omega)
      rw [show la.frobeniusCritIdx j - 1 = i by omega] at htop; omega
    · exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (lt_trans ‹i < la.colLen j› ht_lt))
    · exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))

private theorem take_sub_one_filter {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) :
    ((la.rowLens.take (la.frobeniusCritIdx j)).map (· - 1)).filter (0 < ·) =
      List.ofFn (fun i : Fin (la.frobeniusCritIdx j) ↦ la.rowLen i - 1) ∧
      ((la.rowLens.take (la.frobeniusCritIdx j)).map (· - 1)).filter (0 < ·) =
        (la.rowLens.take (la.frobeniusCritIdx j)).map (· - 1) := by
  have hdℓ : la.frobeniusCritIdx j ≤ la.colLen 0 := frobeniusCritIdx_le_colLen_zero la j
  have hd_strict : ∀ i < la.frobeniusCritIdx j, 0 < la.rowLen i - 1 := fun i hi ↦ by
    have hgt := (avoidsFrobeniusTop_iff_strict la j).mp hfrob (by omega)
    have hle := la.rowLen_anti i (la.frobeniusCritIdx j - 1) (by omega); omega
  have hrl := rowLens_eq_ofFn la
  have h1 : (la.rowLens.take (la.frobeniusCritIdx j)).map (· - 1) =
      List.ofFn (fun i : Fin (la.frobeniusCritIdx j) ↦ la.rowLen i - 1) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_take, la.length_rowLens, List.length_ofFn]; omega
    · intro i _ _; simp [hrl]
  have hflt : ((la.rowLens.take (la.frobeniusCritIdx j)).map (· - 1)).filter (0 < ·) =
      List.ofFn (fun i : Fin (la.frobeniusCritIdx j) ↦ la.rowLen i - 1) := by
    rw [h1, List.filter_eq_self]
    rintro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
    exact decide_eq_true (hd_strict i.val i.isLt)
  exact ⟨hflt, hflt.trans h1.symm⟩

private theorem gammaMultiset_eq_ofFn {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) :
    gammaMultiset j la =
      (List.ofFn (fun i : Fin (la.colLen 0 - (if 1 ≤ j then 1 else 0) + la.frobeniusCritIdx j + j) ↦
        gammaRowFun j la i) : Multiset ℕ) := by
  have hdℓ : la.frobeniusCritIdx j ≤ la.colLen 0 := frobeniusCritIdx_le_colLen_zero la j
  have hdt : la.frobeniusCritIdx j ≤ la.colLen j := frobeniusCritIdx_le_colLen la j
  have hrl := rowLens_eq_ofFn la
  have hdrop : la.rowLens.drop (la.frobeniusCritIdx j) =
      List.ofFn (fun i : Fin (la.colLen 0 - la.frobeniusCritIdx j) ↦
        la.rowLen (la.frobeniusCritIdx j + i)) := by
    apply List.ext_getElem
    · rw [List.length_drop, la.length_rowLens, List.length_ofFn]
    · intro i _ _; simp [hrl]
  rw [gammaMultiset_def]; dsimp only; rw [(take_sub_one_filter hfrob).1, hdrop]
  rcases lt_or_ge j 1 with hj0 | hj1
  · have h0 : j = 0 := by omega
    subst h0
    have hnot10 : ¬ (1 ≤ 0) := by decide
    rw [ite_neg hnot10, ← Multiset.coe_replicate, Multiset.coe_add, Multiset.coe_add]
    congr 1; apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, List.length_replicate, ite_neg hnot10]; omega
    · intro i _ hi2
      rw [List.length_ofFn, ite_neg hnot10] at hi2
      simp only [List.getElem_append, List.length_append, List.length_ofFn,
        List.getElem_ofFn, List.getElem_replicate, Fin.val_cast, gammaRowFun, ite_neg hnot10]
      split_ifs with h1 h2 h3 h4 h5
      all_goals try omega
      · exact congrArg la.rowLen (by omega)
  · rw [ite_pos hj1]
    have ⟨ht_lt, hrow_t⟩ := colLen_lt_colLen_zero_and_rowLen_eq hj1 hpart
    set a := List.ofFn (fun i : Fin (la.colLen j - la.frobeniusCritIdx j) ↦
      la.rowLen (la.frobeniusCritIdx j + i))
    set b := List.ofFn (fun i : Fin (la.colLen 0 - 1 - la.colLen j) ↦
      la.rowLen (la.colLen j + 1 + i))
    have hsplit : List.ofFn (fun i : Fin (la.colLen 0 - la.frobeniusCritIdx j) ↦
        la.rowLen (la.frobeniusCritIdx j + i)) = a ++ [j] ++ b := by
      apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn, List.length_singleton, a, b]; omega
      · intro i _ _
        simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
          List.length_singleton, List.getElem_singleton, a, b]
        split_ifs with h1 h2
        · rfl
        · exact (congrArg la.rowLen (by omega)).trans hrow_t
        · exact congrArg la.rowLen (by omega)
    have herase : ((a ++ [j] ++ b : List ℕ) : Multiset ℕ).erase j =
        ((a ++ b : List ℕ) : Multiset ℕ) := by
      rw [List.append_assoc, List.singleton_append, ← Multiset.coe_add, ← Multiset.cons_coe,
        Multiset.add_cons, Multiset.erase_cons_head, Multiset.coe_add]
    rw [hsplit, herase, ← Multiset.coe_replicate, Multiset.coe_add, Multiset.coe_add]
    congr 1; apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, List.length_replicate, a, b, ite_pos hj1]
      omega
    · intro i _ hi2
      rw [List.length_ofFn, ite_pos hj1] at hi2
      simp only [List.getElem_append, List.length_append, List.length_ofFn,
        List.getElem_ofFn, List.getElem_replicate, Fin.val_cast, gammaRowFun, ite_pos hj1, a, b]
      split_ifs <;> first | rfl | omega | exact congrArg la.rowLen (by omega)

private theorem ofRowLens_congr {w₁ w₂ : List ℕ} {h1 : w₁.SortedGE} {h2 : w₂.SortedGE}
    (heq : w₁ = w₂) : YoungDiagram.ofRowLens w₁ h1 = YoungDiagram.ofRowLens w₂ h2 := by
  subst heq; rfl

private theorem ofRowLens_eq_ofRowLensFin {M : ℕ} {w : List ℕ} {hw : w.SortedGE}
    (f : Fin M → ℕ) (hf : Antitone f) (heq : w = List.ofFn f) :
    YoungDiagram.ofRowLens w hw = YoungDiagram.ofRowLensFin f hf := by
  rw [ofRowLens_congr (h2 := hf.sortedGE_ofFn) heq]
  apply rowLen_injective; ext k
  by_cases hk : k < M
  · have hlen : k < (List.ofFn f).length := by rw [List.length_ofFn]; exact hk
    rw [YoungDiagram.rowLen_ofRowLens (hw := hf.sortedGE_ofFn) ⟨k, hlen⟩,
      rowLen_ofRowLensFin f hf ⟨k, hk⟩]
    simp
  · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf (by omega)]
    by_contra hne
    obtain ⟨hlen, _⟩ := mem_ofRowLens.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
    rw [List.length_ofFn] at hlen; exact hk hlen

private theorem rowLens_gammaDiagram (j : ℕ) (la : YoungDiagram) :
    ((gammaDiagram j la).rowLens : Multiset ℕ) = gammaMultiset j la := by
  rw [gammaDiagram_def, rowLens_ofRowLens_eq_self]
  · exact Multiset.sort_eq _ (· ≥ ·)
  · intro x hx; rw [Multiset.mem_sort] at hx; exact pos_of_mem_gammaMultiset j la hx

private theorem colLen_eq_iff (μ : YoungDiagram) (k c : ℕ) :
    μ.colLen k = c ↔ (0 < c → k < μ.rowLen (c - 1)) ∧ μ.rowLen c ≤ k := by
  constructor
  · rintro rfl
    refine ⟨fun hc ↦ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt hc Nat.one_pos)), ?_⟩
    by_contra! hgt; exact lt_irrefl _ (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt))
  · rintro ⟨hlo, hhi⟩; apply le_antisymm
    · by_contra! hgt; have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt); omega
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (hlo hc)); omega

private theorem frobeniusCritIdx_eq_iff (μ : YoungDiagram) (j d : ℕ) :
    μ.frobeniusCritIdx j = d ↔
      (0 < d → d + j ≤ μ.rowLen (d - 1)) ∧ μ.rowLen d ≤ d + j := by
  constructor
  · rintro rfl; have hb := frobeniusCritIdx_bounds μ j; exact ⟨hb.1, by omega⟩
  · rintro ⟨hlo, hhi⟩; apply le_antisymm
    · by_contra! hgt; have := lt_frobeniusCritIdx_iff_le_rowLen.mp hgt; omega
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · omega
      · have : d - 1 < μ.frobeniusCritIdx j :=
          lt_frobeniusCritIdx_iff_le_rowLen.mpr (by have := hlo hd; omega)
        omega

private theorem onesCount_eq_colLen_zero_sub_colLen_one (μ : YoungDiagram) :
    μ.onesCount = μ.colLen 0 - μ.colLen 1 := by
  have hsub := μ.colLen_sub_colLen_add_eq_sum_rowMult 0 1
  simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, ← μ.onesCount_def] at hsub
  exact hsub.symm

/-- Exact piecewise `rowLen` formula for Konan's forward map $\Gamma_j(\lambda)$ when
`la.AvoidsFrobeniusTop j` and `hasPartDiagram la j`. -/
theorem gammaDiagram_rowLen {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) (i : ℕ) :
    (gammaDiagram j la).rowLen i =
      let d := la.frobeniusCritIdx j
      let t := la.colLen j
      let L := la.colLen 0 - (if 1 ≤ j then 1 else 0)
      if i < d then la.rowLen i - 1
      else if i < t then la.rowLen i
      else if i < L then la.rowLen (i + 1)
      else if i < L + d + j then 1
      else 0 := by
  set M := la.colLen 0 - (if 1 ≤ j then 1 else 0) + la.frobeniusCritIdx j + j
  set f : Fin M → ℕ := fun k ↦ gammaRowFun j la k
  have hf : Antitone f := fun a b hab ↦ gammaRowFun_antitone hfrob hpart hab
  have hsort : (gammaMultiset j la).sort (· ≥ ·) = List.ofFn f := by
    rw [gammaMultiset_eq_ofFn hfrob hpart, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hf.sortedGE_ofFn.pairwise
  rw [gammaDiagram_def, ofRowLens_eq_ofRowLensFin f hf hsort]
  by_cases hi : i < M
  · rw [rowLen_ofRowLensFin f hf ⟨i, hi⟩]; rfl
  · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf (by omega)]; dsimp only
    have hdt : la.frobeniusCritIdx j ≤ la.colLen j := frobeniusCritIdx_le_colLen la j
    have hM_def : M = la.colLen 0 - (if 1 ≤ j then 1 else 0) + la.frobeniusCritIdx j + j := rfl
    rw [hM_def] at hi
    rcases lt_or_ge j 1 with hj0 | hj1
    · have h0 : j = 0 := by omega
      subst h0; rw [ite_neg (by decide : ¬ (1 ≤ 0))] at hi ⊢; split_ifs <;> omega
    · have := (colLen_lt_colLen_zero_and_rowLen_eq hj1 hpart).1
      rw [ite_pos hj1] at hi ⊢; split_ifs <;> omega

/-- Length formula for $\Gamma_j(\lambda)$:
$\ell(\Gamma_j(\lambda)) = \ell(\lambda) + d_j^\lambda + j - \chi(j \ge 1)$. -/
theorem colLen_zero_gammaDiagram {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) :
    (gammaDiagram j la).colLen 0 =
      la.colLen 0 + la.frobeniusCritIdx j + j - (if 1 ≤ j then 1 else 0) := by
  rw [← length_rowLens, ← Multiset.coe_card, rowLens_gammaDiagram,
    gammaMultiset_eq_ofFn hfrob hpart, Multiset.coe_card, List.length_ofFn]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have := (colLen_lt_colLen_zero_and_rowLen_eq hj hpart).1
    rw [ite_pos (by omega : 1 ≤ j)]; omega

/-- Weight preservation under Konan's forward map $\Gamma_j$. -/
theorem card_gammaDiagram {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) :
    (gammaDiagram j la).card = la.card := by
  rw [← sum_rowLens_eq_card, ← Multiset.sum_coe, rowLens_gammaDiagram,
    ← la.sum_rowLens_eq_card, ← List.take_append_drop (la.frobeniusCritIdx j) la.rowLens,
    List.sum_append]
  have hdℓ : la.frobeniusCritIdx j ≤ la.colLen 0 := frobeniusCritIdx_le_colLen_zero la j
  have hpos_row : ∀ x ∈ la.rowLens.take (la.frobeniusCritIdx j), 1 ≤ x :=
    fun x hx ↦ la.pos_of_mem_rowLens x (List.mem_of_mem_take hx)
  have hsum_sub : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → (l.map (· - 1)).sum + l.length = l.sum := by
    intro l hl; induction l with
    | nil => simp
    | cons a tl ih =>
      have ha : 1 ≤ a := hl a List.mem_cons_self
      have htl := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have htake_sum := hsum_sub (la.rowLens.take (la.frobeniusCritIdx j)) hpos_row
  rw [List.length_take, la.length_rowLens, Nat.min_eq_left hdℓ] at htake_sum
  rw [gammaMultiset_def]; dsimp only
  rw [(take_sub_one_filter hfrob).2, Multiset.sum_add, Multiset.sum_add, Multiset.sum_coe,
    Multiset.sum_replicate, smul_eq_mul, mul_one]
  rcases lt_or_ge j 1 with hj0 | hj1
  · have h0 : j = 0 := by omega
    subst h0; rw [ite_neg (by decide : ¬ (1 ≤ 0)), Multiset.sum_coe]; omega
  · rw [ite_pos hj1]
    have ⟨ht_lt, hrow_t⟩ := colLen_lt_colLen_zero_and_rowLen_eq hj1 hpart
    have hdt : la.frobeniusCritIdx j ≤ la.colLen j := frobeniusCritIdx_le_colLen la j
    have hj_mem : j ∈ ((la.rowLens.drop (la.frobeniusCritIdx j) : List ℕ) : Multiset ℕ) := by
      rw [Multiset.mem_coe, List.mem_iff_getElem]
      refine ⟨la.colLen j - la.frobeniusCritIdx j,
        by rw [List.length_drop, la.length_rowLens]; omega, ?_⟩
      rw [List.getElem_drop]
      have hlen_t : la.frobeniusCritIdx j + (la.colLen j - la.frobeniusCritIdx j) <
          la.rowLens.length := by rw [la.length_rowLens]; omega
      have hget := la.getD_rowLens (la.frobeniusCritIdx j + (la.colLen j - la.frobeniusCritIdx j))
      rw [List.getD_eq_getElem _ _ hlen_t] at hget
      rw [hget, Nat.add_sub_of_le hdt, hrow_t]
    have herase := Multiset.sum_erase hj_mem; rw [Multiset.sum_coe] at herase; omega

/-- Invariance of Konan's critical index under $\Gamma_j$:
$d_j^{\Gamma_j(\lambda)} = d_j^\lambda$. -/
theorem frobeniusCritIdx_gammaDiagram {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) :
    (gammaDiagram j la).frobeniusCritIdx j = la.frobeniusCritIdx j := by
  rw [frobeniusCritIdx_eq_iff]; refine ⟨fun hd_pos ↦ ?_, ?_⟩
  · rw [gammaDiagram_rowLen hfrob hpart (la.frobeniusCritIdx j - 1)]
    dsimp only; rw [ite_pos (Nat.sub_lt hd_pos Nat.one_pos)]
    have := (avoidsFrobeniusTop_iff_strict la j).mp hfrob hd_pos; omega
  · rw [gammaDiagram_rowLen hfrob hpart (la.frobeniusCritIdx j)]
    dsimp only; rw [ite_neg (lt_irrefl _)]
    have hd_up := (frobeniusCritIdx_bounds la j).2
    have hanti :=
      la.rowLen_anti (la.frobeniusCritIdx j) (la.frobeniusCritIdx j + 1) (Nat.le_succ _)
    split_ifs <;> omega

/-- Codomain crank bound for $\Gamma_j$: $\mathrm{crank}(\Gamma_j(\lambda)) \le -j$. -/
theorem crank_gammaDiagram_le {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) :
    (gammaDiagram j la).crank ≤ -(j : ℤ) := by
  rw [crank_le_neg_iff_frobeniusCritIdx_diagram, frobeniusCritIdx_gammaDiagram hfrob hpart,
    onesCount_eq_count_rowLens, ← Multiset.coe_count, rowLens_gammaDiagram, gammaMultiset_def]
  simp only [Multiset.count_add, Multiset.count_replicate_self]; omega

/-- Key length lower bound $2 d_j^\mu + j \le \ell(\mu)$ for every partition $\mu$ with
$\mathrm{crank}(\mu) \le -j$ and $|\mu| > 1$. -/
theorem two_mul_frobeniusCritIdx_add_le_colLen_zero {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    2 * μ.frobeniusCritIdx j + j ≤ μ.colLen 0 := by
  have hones := (crank_le_neg_iff_frobeniusCritIdx_diagram μ j).mp hcrank
  rcases Nat.eq_zero_or_pos (μ.frobeniusCritIdx j) with hd0 | hd_pos
  · have := μ.onesCount_le_colLen_zero; omega
  · have hrow_ge := (frobeniusCritIdx_bounds μ j).1 hd_pos
    rcases lt_or_ge (μ.rowLen (μ.frobeniusCritIdx j - 1)) 2 with h1 | h2
    · have hd1 : μ.frobeniusCritIdx j = 1 := by omega
      have hj0 : j = 0 := by omega
      have hr0 : μ.rowLen 0 = 1 := by simp only [hd1, Nat.sub_self] at h1 hrow_ge; omega
      have hcard_le : μ.card ≤ μ.colLen 0 := by
        rw [μ.card_eq_sum_range_rowLen le_rfl]
        calc ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i
            ≤ ∑ _ ∈ Finset.range (μ.colLen 0), 1 :=
              Finset.sum_le_sum fun i _ ↦ hr0 ▸ μ.rowLen_anti 0 i (Nat.zero_le i)
          _ = μ.colLen 0 := by simp
      rw [hd1, hj0]; omega
    · have hc1 : μ.frobeniusCritIdx j ≤ μ.colLen 1 := by
        have hmem : (μ.frobeniusCritIdx j - 1, 1) ∈ μ := mem_iff_lt_rowLen.mpr (by omega)
        have := mem_iff_lt_colLen.mp hmem; omega
      have hsub := onesCount_eq_colLen_zero_sub_colLen_one μ
      have hc_le : μ.colLen 1 ≤ μ.colLen 0 := μ.colLen_anti 0 1 (Nat.zero_le 1)
      omega

private theorem rowLen_eq_one_of_sub_onesCount_le {μ : YoungDiagram} {i : ℕ}
    (hi1 : μ.colLen 0 - μ.onesCount ≤ i) (hi2 : i < μ.colLen 0) : μ.rowLen i = 1 := by
  have hsub := onesCount_eq_colLen_zero_sub_colLen_one μ
  have hc_le : μ.colLen 1 ≤ μ.colLen 0 := μ.colLen_anti 0 1 (Nat.zero_le 1)
  have hle1 : μ.rowLen i ≤ 1 := by
    by_contra! hgt; have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt); omega
  have hpos : 1 ≤ μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi2)
  omega

private theorem gammaInvSplitIdx_bounds {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    μ.frobeniusCritIdx j ≤ gammaInvSplitIdx j μ ∧
      gammaInvSplitIdx j μ ≤ μ.colLen 0 - μ.frobeniusCritIdx j - j := by
  have hones := (crank_le_neg_iff_frobeniusCritIdx_diagram μ j).mp hcrank
  have h2d := two_mul_frobeniusCritIdx_add_le_colLen_zero hcrank hcard
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [gammaInvSplitIdx_zero]; omega
  · rw [gammaInvSplitIdx_of_pos hj μ]; refine ⟨frobeniusCritIdx_le_colLen μ j, ?_⟩
    by_contra! hgt
    have h1 := rowLen_eq_one_of_sub_onesCount_le (μ := μ)
      (i := μ.colLen 0 - μ.frobeniusCritIdx j - j) (by omega) (by omega)
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt); omega

private def gammaInvRowFun (j : ℕ) (μ : YoungDiagram) (i : ℕ) : ℕ :=
  let d := μ.frobeniusCritIdx j
  let t := gammaInvSplitIdx j μ
  if i < d then μ.rowLen i + 1 else if i < t then μ.rowLen i
  else if i = t then j else if i < μ.colLen 0 - d - j + 1 then μ.rowLen (i - 1) else 0

private theorem gammaInvRowFun_antitone {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    Antitone (gammaInvRowFun j μ) := by
  have ⟨hdt, ht_ub⟩ := gammaInvSplitIdx_bounds hcrank hcard
  have h2d := two_mul_frobeniusCritIdx_add_le_colLen_zero hcrank hcard
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hanti1 := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · dsimp only [gammaInvRowFun]; rw [gammaInvSplitIdx_zero]; simp only [Nat.sub_zero]
    split_ifs <;> omega
  · have hj1 : 1 ≤ j := hj
    dsimp only [gammaInvRowFun]; rw [gammaInvSplitIdx_of_pos hj1 μ] at hdt ht_ub ⊢
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try omega
    · have hge := (frobeniusCritIdx_bounds μ j).1 (by omega)
      rw [show μ.frobeniusCritIdx j - 1 = i by omega] at hge; omega
    · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr ‹i < μ.colLen j›); omega
    · rw [show i + 1 - 1 = μ.colLen j by omega]
      by_contra! hgt; have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt); omega
    · rw [show i + 1 - 1 = i by omega]; exact μ.rowLen_anti (i - 1) i (by omega)

private theorem gammaInvMultiset_eq_ofFn {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    gammaInvMultiset j μ =
      (List.ofFn (fun i : Fin (μ.colLen 0 - μ.frobeniusCritIdx j - j + (if 1 ≤ j then 1 else 0)) ↦
        gammaInvRowFun j μ i) : Multiset ℕ) := by
  have hones := (crank_le_neg_iff_frobeniusCritIdx_diagram μ j).mp hcrank
  have h2d := two_mul_frobeniusCritIdx_add_le_colLen_zero hcrank hcard
  have ⟨hdt, ht_ub⟩ := gammaInvSplitIdx_bounds hcrank hcard
  set R := μ.colLen 0 - μ.frobeniusCritIdx j - j
  have hR_def : R = μ.colLen 0 - μ.frobeniusCritIdx j - j := rfl
  have hrl_split : μ.rowLens =
      List.ofFn (fun i : Fin R ↦ μ.rowLen i) ++
        List.replicate (μ.frobeniusCritIdx j + j) 1 := by
    rw [rowLens_eq_ofFn μ]; apply List.ext_getElem
    · simp [hR_def]; omega
    · intro i hi1 _
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_replicate]
      split_ifs with hlt
      · rfl
      · rw [List.length_ofFn] at hi1; exact rowLen_eq_one_of_sub_onesCount_le (by omega) hi1
  have hrem_mset : (μ.rowLens : Multiset ℕ) - Multiset.replicate (μ.frobeniusCritIdx j + j) 1 =
      (List.ofFn (fun i : Fin R ↦ μ.rowLen i) : Multiset ℕ) := by
    rw [hrl_split, ← Multiset.coe_add, Multiset.coe_replicate, add_tsub_cancel_right]
  have hrem_anti : Antitone (fun i : Fin R ↦ μ.rowLen i) := fun a b hab ↦ μ.rowLen_anti a b hab
  have hrem_sort :
      (((μ.rowLens : Multiset ℕ) - Multiset.replicate (μ.frobeniusCritIdx j + j) 1).sort (· ≥ ·)) =
        List.ofFn (fun i : Fin R ↦ μ.rowLen i) := by
    rw [hrem_mset, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hrem_anti.sortedGE_ofFn.pairwise
  have htake : ((List.ofFn (fun i : Fin R ↦ μ.rowLen i)).take (μ.frobeniusCritIdx j)).map (· + 1) =
      List.ofFn (fun i : Fin (μ.frobeniusCritIdx j) ↦ μ.rowLen i + 1) := by
    apply List.ext_getElem
    · simp [hR_def]; omega
    · intro i _ _; simp
  set b := List.ofFn (fun i : Fin (gammaInvSplitIdx j μ - μ.frobeniusCritIdx j) ↦
    μ.rowLen (μ.frobeniusCritIdx j + i))
  set c := List.ofFn (fun i : Fin (R - gammaInvSplitIdx j μ) ↦
    μ.rowLen (gammaInvSplitIdx j μ + i))
  have hdrop : (List.ofFn (fun i : Fin R ↦ μ.rowLen i)).drop (μ.frobeniusCritIdx j) = b ++ c := by
    apply List.ext_getElem
    · simp [b, c, hR_def]; omega
    · intro i _ _
      simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_append, List.length_ofFn, b, c]
      split_ifs <;> first | rfl | exact congrArg μ.rowLen (by omega)
  rw [gammaInvMultiset_def]; dsimp only; rw [hrem_sort, htake, hdrop]
  rcases lt_or_ge j 1 with hj0 | hj1
  · have h0 : j = 0 := by omega
    subst h0
    have hnot10 : ¬ (1 ≤ 0) := by decide
    rw [ite_neg hnot10, add_zero, Multiset.coe_add]; congr 1; apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, b, c, hR_def, gammaInvSplitIdx_zero,
        ite_neg hnot10]; omega
    · intro i _ hi2
      rw [List.length_ofFn, ite_neg hnot10] at hi2
      simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn,
        Fin.val_cast, gammaInvRowFun, b, c, gammaInvSplitIdx_zero]
      split_ifs <;> first | rfl | omega | exact congrArg μ.rowLen (by omega)
  · rw [ite_pos hj1]
    have hmset :
        ((List.ofFn (fun i : Fin (μ.frobeniusCritIdx j) ↦ μ.rowLen i + 1) : List ℕ) : Multiset ℕ) +
          ((b ++ c : List ℕ) : Multiset ℕ) + {j} =
        ((List.ofFn (fun i : Fin (μ.frobeniusCritIdx j) ↦ μ.rowLen i + 1) ++ b ++ [j] ++ c :
          List ℕ) : Multiset ℕ) := by
      have hj_eq : ({j} : Multiset ℕ) = ([j] : List ℕ) := rfl
      rw [hj_eq]; simp only [← Multiset.coe_add]; ac_rfl
    rw [hmset]; congr 1; apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, List.length_singleton, b, c, hR_def,
        ite_pos hj1]; omega
    · intro i _ hi2
      rw [List.length_ofFn, ite_pos hj1] at hi2
      simp only [List.getElem_append, List.length_append, List.length_ofFn, List.length_singleton,
        List.getElem_ofFn, List.getElem_singleton, gammaInvRowFun, b, c]
      split_ifs <;> first | rfl | omega | exact congrArg μ.rowLen (by omega)

private theorem rowLens_gammaInvDiagram (j : ℕ) (μ : YoungDiagram) :
    ((gammaInvDiagram j μ).rowLens : Multiset ℕ) = gammaInvMultiset j μ := by
  rw [gammaInvDiagram_def, rowLens_ofRowLens_eq_self]
  · exact Multiset.sort_eq _ (· ≥ ·)
  · intro x hx; rw [Multiset.mem_sort] at hx; exact pos_of_mem_gammaInvMultiset j μ hx

/-- Exact piecewise `rowLen` formula for Konan's inverse map $\Gamma_j^{-1}(\mu)$ when
`μ.crank ≤ -(j : ℤ)` and `1 < μ.card`. -/
theorem gammaInvDiagram_rowLen {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) (i : ℕ) :
    (gammaInvDiagram j μ).rowLen i =
      let d := μ.frobeniusCritIdx j
      let t := gammaInvSplitIdx j μ
      if i < d then μ.rowLen i + 1
      else if i < t then μ.rowLen i
      else if i = t then j
      else if i < μ.colLen 0 - d - j + 1 then μ.rowLen (i - 1)
      else 0 := by
  set N := μ.colLen 0 - μ.frobeniusCritIdx j - j + (if 1 ≤ j then 1 else 0)
  set f : Fin N → ℕ := fun k ↦ gammaInvRowFun j μ k
  have hf : Antitone f := fun a b hab ↦ gammaInvRowFun_antitone hcrank hcard hab
  have hsort : (gammaInvMultiset j μ).sort (· ≥ ·) = List.ofFn f := by
    rw [gammaInvMultiset_eq_ofFn hcrank hcard, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hf.sortedGE_ofFn.pairwise
  rw [gammaInvDiagram_def, ofRowLens_eq_ofRowLensFin f hf hsort]
  by_cases hi : i < N
  · rw [rowLen_ofRowLensFin f hf ⟨i, hi⟩]; rfl
  · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf (by omega)]; dsimp only
    have ⟨hdt, ht_ub⟩ := gammaInvSplitIdx_bounds hcrank hcard
    have h2d := two_mul_frobeniusCritIdx_add_le_colLen_zero hcrank hcard
    have hN_def : N = μ.colLen 0 - μ.frobeniusCritIdx j - j + (if 1 ≤ j then 1 else 0) := rfl
    rcases lt_or_ge j 1 with hj0 | hj1
    · have h0 : j = 0 := by omega
      subst h0; rw [ite_neg (by decide : ¬ (1 ≤ 0)), add_zero] at hN_def
      rw [gammaInvSplitIdx_zero]; split_ifs <;> omega
    · rw [ite_pos hj1] at hN_def; split_ifs <;> omega

/-- Length formula for $\Gamma_j^{-1}(\mu)$:
$\ell(\Gamma_j^{-1}(\mu)) = \ell(\mu) - d_j^\mu - j + \chi(j \ge 1)$. -/
theorem colLen_zero_gammaInvDiagram {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    (gammaInvDiagram j μ).colLen 0 =
      μ.colLen 0 - μ.frobeniusCritIdx j - j + (if 1 ≤ j then 1 else 0) := by
  rw [← length_rowLens, ← Multiset.coe_card, rowLens_gammaInvDiagram,
    gammaInvMultiset_eq_ofFn hcrank hcard, Multiset.coe_card, List.length_ofFn]

/-- Weight preservation under Konan's inverse map $\Gamma_j^{-1}$. -/
theorem card_gammaInvDiagram {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    (gammaInvDiagram j μ).card = μ.card := by
  have hones := (crank_le_neg_iff_frobeniusCritIdx_diagram μ j).mp hcrank
  have h2d := two_mul_frobeniusCritIdx_add_le_colLen_zero hcrank hcard
  set d := μ.frobeniusCritIdx j
  set rem := (((μ.rowLens : Multiset ℕ) - Multiset.replicate (d + j) 1).sort (· ≥ ·))
  have hle_rep : Multiset.replicate (d + j) 1 ≤ (μ.rowLens : Multiset ℕ) := by
    rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate, Multiset.coe_count]
    split_ifs with hx
    · subst hx; rw [← μ.onesCount_eq_count_rowLens]; exact hones
    · omega
  have hrem_len : rem.length = μ.colLen 0 - (d + j) := by
    rw [Multiset.length_sort, Multiset.card_sub hle_rep, Multiset.coe_card, μ.length_rowLens,
      Multiset.card_replicate]
  have hrem_sum : rem.sum + (d + j) = μ.card := by
    have hs : (rem : Multiset ℕ).sum + (Multiset.replicate (d + j) 1).sum =
        (μ.rowLens : Multiset ℕ).sum := by
      rw [Multiset.sort_eq, ← Multiset.sum_add, tsub_add_cancel_of_le hle_rep]
    rwa [Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_coe,
      μ.sum_rowLens_eq_card] at hs
  have hsum_add : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hsplit_sum : (rem.take d).sum + (rem.drop d).sum = rem.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have htake_len : (rem.take d).length = d := by rw [List.length_take, hrem_len]; omega
  rw [← sum_rowLens_eq_card, ← Multiset.sum_coe, rowLens_gammaInvDiagram, gammaInvMultiset_def]
  change ((((rem.take d).map (· + 1) : List ℕ) : Multiset ℕ) + (rem.drop d : List ℕ) +
      (if 1 ≤ j then {j} else 0)).sum = μ.card
  rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe, hsum_add, htake_len]
  split_ifs with hj1
  · rw [Multiset.sum_singleton]; omega
  · rw [Multiset.sum_zero]; omega

/-- Invariance of Konan's critical index under $\Gamma_j^{-1}$:
$d_j^{\Gamma_j^{-1}(\mu)} = d_j^\mu$. -/
theorem frobeniusCritIdx_gammaInvDiagram {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    (gammaInvDiagram j μ).frobeniusCritIdx j = μ.frobeniusCritIdx j := by
  rw [frobeniusCritIdx_eq_iff]
  refine ⟨fun hd_pos ↦ ?_, ?_⟩
  · rw [gammaInvDiagram_rowLen hcrank hcard (μ.frobeniusCritIdx j - 1)]
    dsimp only; rw [ite_pos (Nat.sub_lt hd_pos Nat.one_pos)]
    have := (frobeniusCritIdx_bounds μ j).1 hd_pos; omega
  · rw [gammaInvDiagram_rowLen hcrank hcard (μ.frobeniusCritIdx j)]
    dsimp only; rw [ite_neg (lt_irrefl _)]
    have hd_up := (frobeniusCritIdx_bounds μ j).2
    have ⟨hdt, _⟩ := gammaInvSplitIdx_bounds hcrank hcard
    split_ifs <;> omega

/-- $\Gamma_j^{-1}(\mu)$ avoids the Frobenius arm $j$ ($\Gamma_j^{-1}(\mu) \in \mathcal{F}_j$). -/
theorem avoidsFrobeniusTop_gammaInvDiagram {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    (gammaInvDiagram j μ).AvoidsFrobeniusTop j := by
  rw [avoidsFrobeniusTop_iff_strict, frobeniusCritIdx_gammaInvDiagram hcrank hcard]
  intro hd_pos
  rw [gammaInvDiagram_rowLen hcrank hcard (μ.frobeniusCritIdx j - 1)]
  dsimp only; rw [ite_pos (Nat.sub_lt hd_pos Nat.one_pos)]
  have := (frobeniusCritIdx_bounds μ j).1 hd_pos; omega

/-- $\Gamma_j^{-1}(\mu)$ contains $j$ as a part
($\Gamma_j^{-1}(\mu) \in \overline{\mathcal{P}}_j$). -/
theorem hasPartDiagram_gammaInvDiagram {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    hasPartDiagram (gammaInvDiagram j μ) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hasPartDiagram_zero _
  · have hj1 : 1 ≤ j := hj
    rw [hasPartDiagram_of_pos hj, rowMult_def, Finset.card_pos]
    have ⟨hdt, ht_ub⟩ := gammaInvSplitIdx_bounds hcrank hcard
    refine ⟨gammaInvSplitIdx j μ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · rw [colLen_zero_gammaInvDiagram hcrank hcard, ite_pos hj1]; omega
    · rw [gammaInvDiagram_rowLen hcrank hcard (gammaInvSplitIdx j μ)]
      dsimp only; rw [ite_neg (by omega), ite_neg (lt_irrefl _), ite_pos rfl]

/-- Left-inverse identity $\Gamma_j^{-1}(\Gamma_j(\lambda)) = \lambda$ for
$\lambda \in \mathcal{F}_j \cap \overline{\mathcal{P}}_j$ with $|\lambda| > 1$. -/
theorem gammaInvDiagram_gammaDiagram {j : ℕ} {la : YoungDiagram}
    (hfrob : la.AvoidsFrobeniusTop j) (hpart : hasPartDiagram la j) (hcard : 1 < la.card) :
    gammaInvDiagram j (gammaDiagram j la) = la := by
  set μ := gammaDiagram j la
  have hμ_crank : μ.crank ≤ -(j : ℤ) := crank_gammaDiagram_le hfrob hpart
  have hμ_card : 1 < μ.card := by rwa [card_gammaDiagram hfrob hpart]
  have hd_eq : μ.frobeniusCritIdx j = la.frobeniusCritIdx j :=
    frobeniusCritIdx_gammaDiagram hfrob hpart
  have hdℓ : la.frobeniusCritIdx j ≤ la.colLen 0 := frobeniusCritIdx_le_colLen_zero la j
  have hdt : la.frobeniusCritIdx j ≤ la.colLen j := frobeniusCritIdx_le_colLen la j
  have ht_eq : gammaInvSplitIdx j μ = la.colLen j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [gammaInvSplitIdx_zero, colLen_zero_gammaDiagram hfrob hpart, hd_eq]; simp
    · have hj1 : 1 ≤ j := hj
      have ⟨ht_lt, hrow_t⟩ := colLen_lt_colLen_zero_and_rowLen_eq hj1 hpart
      rw [gammaInvSplitIdx_of_pos hj1 μ, colLen_eq_iff]
      refine ⟨fun ht_pos ↦ ?_, ?_⟩
      · rw [gammaDiagram_rowLen hfrob hpart (la.colLen j - 1)]; dsimp only
        have hlt_j : j < la.rowLen (la.colLen j - 1) :=
          mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt ht_pos Nat.one_pos))
        by_cases h1 : la.colLen j - 1 < la.frobeniusCritIdx j
        · rw [ite_pos h1]
          have := (avoidsFrobeniusTop_iff_strict la j).mp hfrob (by omega)
          have := la.rowLen_anti (la.colLen j - 1) (la.frobeniusCritIdx j - 1) (by omega); omega
        · rw [ite_neg h1, ite_pos (Nat.sub_lt ht_pos Nat.one_pos)]; exact hlt_j
      · rw [gammaDiagram_rowLen hfrob hpart (la.colLen j)]; dsimp only; rw [ite_pos hj1]
        have := la.rowLen_anti (la.colLen j) (la.colLen j + 1) (Nat.le_succ _)
        split_ifs <;> omega
  apply rowLen_injective; ext i
  rw [gammaInvDiagram_rowLen hμ_crank hμ_card i]
  dsimp only; rw [hd_eq, ht_eq, colLen_zero_gammaDiagram hfrob hpart]
  by_cases hi1 : i < la.frobeniusCritIdx j
  · rw [ite_pos hi1, gammaDiagram_rowLen hfrob hpart i]; dsimp only; rw [ite_pos hi1]
    have := (avoidsFrobeniusTop_iff_strict la j).mp hfrob (by omega)
    have := la.rowLen_anti i (la.frobeniusCritIdx j - 1) (by omega); omega
  · rw [ite_neg hi1]
    by_cases hi2 : i < la.colLen j
    · rw [ite_pos hi2, gammaDiagram_rowLen hfrob hpart i]
      dsimp only; rw [ite_neg hi1, ite_pos hi2]
    · rw [ite_neg hi2]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [ite_neg (by decide : ¬ (1 ≤ 0))]
        have hzero : la.rowLen i = 0 := rowLen_eq_zero_of_colLen_le (by omega)
        split_ifs <;> omega
      · have hj1 : 1 ≤ j := hj
        have ⟨ht_lt, hrow_t⟩ := colLen_lt_colLen_zero_and_rowLen_eq hj1 hpart
        rw [ite_pos hj1]
        by_cases hi3 : i = la.colLen j
        · subst hi3; rw [ite_pos rfl, hrow_t]
        · rw [ite_neg hi3]
          by_cases hi4 : i < la.colLen 0 + la.frobeniusCritIdx j + j - 1 -
              la.frobeniusCritIdx j - j + 1
          · rw [ite_pos hi4, gammaDiagram_rowLen hfrob hpart (i - 1)]; dsimp only
            rw [ite_pos hj1, ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
              Nat.sub_add_cancel (by omega)]
          · rw [ite_neg hi4, rowLen_eq_zero_of_colLen_le (by omega)]

/-- Right-inverse identity $\Gamma_j(\Gamma_j^{-1}(\mu)) = \mu$ for $\mu \in \mathcal{C}_{\le -j}$
with $|\mu| > 1$. -/
theorem gammaDiagram_gammaInvDiagram {j : ℕ} {μ : YoungDiagram}
    (hcrank : μ.crank ≤ -(j : ℤ)) (hcard : 1 < μ.card) :
    gammaDiagram j (gammaInvDiagram j μ) = μ := by
  set la := gammaInvDiagram j μ
  have hfrob : la.AvoidsFrobeniusTop j := avoidsFrobeniusTop_gammaInvDiagram hcrank hcard
  have hpart : hasPartDiagram la j := hasPartDiagram_gammaInvDiagram hcrank hcard
  have hd_eq : la.frobeniusCritIdx j = μ.frobeniusCritIdx j :=
    frobeniusCritIdx_gammaInvDiagram hcrank hcard
  have hones := (crank_le_neg_iff_frobeniusCritIdx_diagram μ j).mp hcrank
  have h2d := two_mul_frobeniusCritIdx_add_le_colLen_zero hcrank hcard
  have ⟨hdt, ht_ub⟩ := gammaInvSplitIdx_bounds hcrank hcard
  have ht_la : la.colLen j = gammaInvSplitIdx j μ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [colLen_zero_gammaInvDiagram hcrank hcard, gammaInvSplitIdx_zero]; simp
    · have hj1 : 1 ≤ j := hj
      rw [colLen_eq_iff]
      refine ⟨fun ht_pos ↦ ?_, ?_⟩
      · rw [gammaInvDiagram_rowLen hcrank hcard (gammaInvSplitIdx j μ - 1)]; dsimp only
        by_cases h1 : gammaInvSplitIdx j μ - 1 < μ.frobeniusCritIdx j
        · rw [ite_pos h1]
          have := (frobeniusCritIdx_bounds μ j).1 (by omega)
          have := μ.rowLen_anti (gammaInvSplitIdx j μ - 1) (μ.frobeniusCritIdx j - 1) (by omega)
          omega
        · rw [ite_neg h1, ite_pos (Nat.sub_lt ht_pos Nat.one_pos)]
          have hcj : gammaInvSplitIdx j μ - 1 < μ.colLen j := by
            rw [← gammaInvSplitIdx_of_pos hj1 μ]; omega
          exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hcj)
      · rw [gammaInvDiagram_rowLen hcrank hcard (gammaInvSplitIdx j μ)]; dsimp only
        rw [ite_neg (by omega), ite_neg (lt_irrefl _), ite_pos rfl]
  apply rowLen_injective; ext i
  rw [gammaDiagram_rowLen hfrob hpart i]
  dsimp only; rw [hd_eq, ht_la, colLen_zero_gammaInvDiagram hcrank hcard]
  have hL_eq : μ.colLen 0 - μ.frobeniusCritIdx j - j + (if 1 ≤ j then 1 else 0) -
      (if 1 ≤ j then 1 else 0) = μ.colLen 0 - μ.frobeniusCritIdx j - j := by split_ifs <;> omega
  have hM_eq : μ.colLen 0 - μ.frobeniusCritIdx j - j + μ.frobeniusCritIdx j + j =
      μ.colLen 0 := by omega
  rw [hL_eq, hM_eq]
  by_cases hi1 : i < μ.frobeniusCritIdx j
  · rw [ite_pos hi1, gammaInvDiagram_rowLen hcrank hcard i]; dsimp only; rw [ite_pos hi1]; omega
  · rw [ite_neg hi1]
    by_cases hi2 : i < gammaInvSplitIdx j μ
    · rw [ite_pos hi2, gammaInvDiagram_rowLen hcrank hcard i]
      dsimp only; rw [ite_neg hi1, ite_pos hi2]
    · rw [ite_neg hi2]
      by_cases hi3 : i < μ.colLen 0 - μ.frobeniusCritIdx j - j
      · rw [ite_pos hi3, gammaInvDiagram_rowLen hcrank hcard (i + 1)]; dsimp only
        rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_pos (by omega),
          Nat.add_sub_cancel]
      · rw [ite_neg hi3]
        by_cases hi4 : i < μ.colLen 0
        · rw [ite_pos hi4]; exact (rowLen_eq_one_of_sub_onesCount_le (by omega) hi4).symm
        · rw [ite_neg hi4, rowLen_eq_zero_of_colLen_le (by omega)]

/-! ### Ungraded and Weight-Graded Equivalences, Theorem 1.12, and Sharpness -/

/-- Konan's weight-preserving ungraded bijection $\Gamma_j$ between
$(\mathcal{F}_j \cap \overline{\mathcal{P}}_j) \setminus \{\emptyset, (1)\}$ and
$\mathcal{C}_{\le -j} \setminus \{\emptyset, (1)\}$. -/
def gammaDiagramEquiv (j : ℕ) :
    {la : YoungDiagram // la.AvoidsFrobeniusTop j ∧ hasPartDiagram la j ∧ 1 < la.card} ≃
      {μ : YoungDiagram // μ.crank ≤ -(j : ℤ) ∧ 1 < μ.card} where
  toFun la :=
    ⟨gammaDiagram j la.1, crank_gammaDiagram_le la.2.1 la.2.2.1,
      by rw [card_gammaDiagram la.2.1 la.2.2.1]; exact la.2.2.2⟩
  invFun μ :=
    ⟨gammaInvDiagram j μ.1, avoidsFrobeniusTop_gammaInvDiagram μ.2.1 μ.2.2,
      hasPartDiagram_gammaInvDiagram μ.2.1 μ.2.2,
      by rw [card_gammaInvDiagram μ.2.1 μ.2.2]; exact μ.2.2⟩
  left_inv la := Subtype.ext (gammaInvDiagram_gammaDiagram la.2.1 la.2.2.1 la.2.2.2)
  right_inv μ := Subtype.ext (gammaDiagram_gammaInvDiagram μ.2.1 μ.2.2)

/-- Underlying Young diagram of `gammaDiagramEquiv j la`. -/
@[simp]
theorem gammaDiagramEquiv_apply_coe (j : ℕ)
    (la : {la : YoungDiagram // la.AvoidsFrobeniusTop j ∧ hasPartDiagram la j ∧ 1 < la.card}) :
    (gammaDiagramEquiv j la : YoungDiagram) = gammaDiagram j la.1 := by rfl

/-- Underlying Young diagram of `(gammaDiagramEquiv j).symm μ`. -/
@[simp]
theorem gammaDiagramEquiv_symm_apply_coe (j : ℕ)
    (μ : {μ : YoungDiagram // μ.crank ≤ -(j : ℤ) ∧ 1 < μ.card}) :
    ((gammaDiagramEquiv j).symm μ : YoungDiagram) = gammaInvDiagram j μ.1 := by rfl

/-- Konan's weight-graded bijection $\Gamma_j$ on partitions of weight `n > 1` between
`{p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j}` and `{p : n.Partition // p.crank ≤ -j}`. -/
def gammaPartEquiv (j : ℕ) {n : ℕ} (hn : 1 < n) :
    {p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j} ≃
      {p : n.Partition // p.crank ≤ -(j : ℤ)} where
  toFun p :=
    have hfrob := (avoidsFrobPart_ofPartition p.1 j).mpr p.2.1
    have hpart := (hasPartDiagram_ofPartition p.1 j).mpr p.2.2
    ⟨(gammaDiagram j (YoungDiagram.ofPartition p.1)).toPartition
      (by rw [card_gammaDiagram hfrob hpart, YoungDiagram.card_ofPartition]),
      by rw [Nat.Partition.crank_toPartition]; exact crank_gammaDiagram_le hfrob hpart⟩
  invFun p :=
    have hcrank : (YoungDiagram.ofPartition p.1).crank ≤ -(j : ℤ) := by
      rw [Nat.Partition.crank_ofPartition]; exact p.2
    have hgt1 : 1 < (YoungDiagram.ofPartition p.1).card := by
      rw [YoungDiagram.card_ofPartition]; exact hn
    ⟨(gammaInvDiagram j (YoungDiagram.ofPartition p.1)).toPartition
      (by rw [card_gammaInvDiagram hcrank hgt1, YoungDiagram.card_ofPartition]),
      by rw [avoidsFrobPart_toPartition, hasPart_toPartition]
         exact ⟨avoidsFrobeniusTop_gammaInvDiagram hcrank hgt1,
           hasPartDiagram_gammaInvDiagram hcrank hgt1⟩⟩
  left_inv p := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective; dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition]
    exact gammaInvDiagram_gammaDiagram ((avoidsFrobPart_ofPartition p.1 j).mpr p.2.1)
      ((hasPartDiagram_ofPartition p.1 j).mpr p.2.2)
      (by rw [YoungDiagram.card_ofPartition]; exact hn)
  right_inv p := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective; dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition]
    exact gammaDiagram_gammaInvDiagram (by rw [Nat.Partition.crank_ofPartition]; exact p.2)
      (by rw [YoungDiagram.card_ofPartition]; exact hn)

/-- Forward evaluation of `gammaPartEquiv` via `toPartition`. -/
@[simp]
theorem gammaPartEquiv_apply_coe (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j}) :
    (gammaPartEquiv j hn p : n.Partition) =
      (gammaDiagram j (YoungDiagram.ofPartition p.1)).toPartition
        (by rw [card_gammaDiagram ((avoidsFrobPart_ofPartition p.1 j).mpr p.2.1)
              ((hasPartDiagram_ofPartition p.1 j).mpr p.2.2),
              YoungDiagram.card_ofPartition]) := by rfl

/-- Inverse evaluation of `gammaPartEquiv` via `toPartition`. -/
@[simp]
theorem gammaPartEquiv_symm_apply_coe (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // p.crank ≤ -(j : ℤ)}) :
    ((gammaPartEquiv j hn).symm p : n.Partition) =
      (gammaInvDiagram j (YoungDiagram.ofPartition p.1)).toPartition
        (by rw [card_gammaInvDiagram (by rw [Nat.Partition.crank_ofPartition]; exact p.2)
              (by rw [YoungDiagram.card_ofPartition]; exact hn),
              YoungDiagram.card_ofPartition]) := by rfl

/-- Young diagram of `gammaPartEquiv j hn p`. -/
theorem ofPartition_gammaPartEquiv_apply (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j}) :
    YoungDiagram.ofPartition (gammaPartEquiv j hn p).1 =
      gammaDiagram j (YoungDiagram.ofPartition p.1) := by simp

/-- Young diagram of `(gammaPartEquiv j hn).symm p`. -/
theorem ofPartition_gammaPartEquiv_symm_apply (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // p.crank ≤ -(j : ℤ)}) :
    YoungDiagram.ofPartition ((gammaPartEquiv j hn).symm p).1 =
      gammaInvDiagram j (YoungDiagram.ofPartition p.1) := by simp

/-- Critical-index invariance under `gammaPartEquiv`. -/
theorem konanCritIdx_gammaPartEquiv (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // AvoidsFrobPart p j ∧ hasPart p j}) :
    konanCritIdx (gammaPartEquiv j hn p).1 j = konanCritIdx p.1 j := by
  rw [konanCritIdx_def, ofPartition_gammaPartEquiv_apply,
    frobeniusCritIdx_gammaDiagram ((avoidsFrobPart_ofPartition p.1 j).mpr p.2.1)
      ((hasPartDiagram_ofPartition p.1 j).mpr p.2.2),
    ← konanCritIdx_def]

/-- **Crank–Frobenius Equinumerosity**: for every `j : ℕ` and fixed weight `n > 1`, there are as
many partitions of `n` in $\mathcal{F}_j \cap \overline{\mathcal{P}}_j$ as partitions of `n` with
crank at most `-j`. -/
theorem thm_crank_frobenius (j : ℕ) {n : ℕ} (hn : 1 < n) :
    #{p : n.Partition | AvoidsFrobPart p j ∧ hasPart p j} =
      #{p : n.Partition | p.crank ≤ -(j : ℤ)} := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (gammaPartEquiv j hn)

/-- Sharpness of the hypothesis `1 < n`: at `n = 1` and `j = 0`, the unique partition `(1)` of `1`
has `d_0 = 1` and arm `1 - 1 = 0` (`¬ AvoidsFrobPart (1) 0`), whereas `crank((1)) = -1 ≤ 0`, so the
two counts are `0` and `1`. -/
theorem thm_crank_frobenius_sharp_one_zero :
    #{p : Nat.Partition 1 | AvoidsFrobPart p 0 ∧ hasPart p 0} = 0 ∧
      #{p : Nat.Partition 1 | p.crank ≤ -(0 : ℤ)} = 1 ∧
      #{p : Nat.Partition 1 | AvoidsFrobPart p 0 ∧ hasPart p 0} ≠
        #{p : Nat.Partition 1 | p.crank ≤ -(0 : ℤ)} := by
  let p1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
  have hp_eq : ∀ p : Nat.Partition 1, p = p1 := fun p ↦ Subsingleton.elim p p1
  have hc_len : (YoungDiagram.ofPartition p1).colLen 0 = 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition]; simp [p1, Nat.Partition.indiscrete]
  have hrow0 : (YoungDiagram.ofPartition p1).rowLen 0 = 1 := by
    have hs := (YoungDiagram.ofPartition p1).card_eq_sum_range_rowLen le_rfl
    rw [YoungDiagram.card_ofPartition, hc_len, Finset.sum_range_one] at hs; exact hs.symm
  have hc0 : konanCritIdx p1 0 = 1 := by
    rw [konanCritIdx_def, frobeniusCritIdx_eq_iff]
    exact ⟨fun _ ↦ by simp [hrow0], by rw [rowLen_eq_zero_of_colLen_le (by omega)]; omega⟩
  have hnot_frob : ¬ AvoidsFrobPart p1 0 :=
    (not_avoidsFrobPart_iff p1 0).mpr ⟨by omega, by simp [hc0, hrow0]⟩
  have hcrank1 : p1.crank = -1 := by
    rw [show p1 = Nat.Partition.indiscrete 1 from rfl, Nat.Partition.crank_indiscrete]; decide
  have hc_left : #{p : Nat.Partition 1 | AvoidsFrobPart p 0 ∧ hasPart p 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [Finset.mem_filter, hp_eq p] at hp; exact hnot_frob hp.2.1
  have hc_right : #{p : Nat.Partition 1 | p.crank ≤ -(0 : ℤ)} = 1 := by
    rw [Finset.card_eq_one]; refine ⟨p1, ?_⟩
    ext p; rw [Finset.mem_filter, Finset.mem_singleton, hp_eq p]
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, by rw [hcrank1]; omega⟩⟩
  exact ⟨hc_left, hc_right, by omega⟩

/-! ### Worked Evaluations of $\Gamma_j$ and Shifted-Staircase Families -/

private theorem frobeniusCritIdx_eq_and_avoids {μ : YoungDiagram} {j d : ℕ}
    (hlo : 0 < d → d + j < μ.rowLen (d - 1)) (hhi : μ.rowLen d ≤ d + j) :
    μ.frobeniusCritIdx j = d ∧ μ.AvoidsFrobeniusTop j := by
  have hd : μ.frobeniusCritIdx j = d :=
    (frobeniusCritIdx_eq_iff μ j d).mpr ⟨fun hp ↦ (hlo hp).le, hhi⟩
  exact ⟨hd, (avoidsFrobeniusTop_iff_strict μ j).mpr (hd ▸ hlo)⟩

private theorem rowLen_joinParts_of_le {μ ν : YoungDiagram}
    (h : μ.colLen 0 = 0 ∨ ν.rowLen 0 ≤ μ.rowLen (μ.colLen 0 - 1)) (i : ℕ) :
    (joinParts μ ν).rowLen i =
      if i < μ.colLen 0 then μ.rowLen i else ν.rowLen (i - μ.colLen 0) := by
  have hall : ∀ a ∈ μ.rowLens, ∀ b ∈ ν.rowLens, b ≤ a := by
    intro a ha b hb
    rw [rowLens_eq_ofFn μ, List.mem_ofFn] at ha
    rw [rowLens_eq_ofFn ν, List.mem_ofFn] at hb
    rcases ha with ⟨⟨ia, hia⟩, rfl⟩; rcases hb with ⟨⟨ib, _⟩, rfl⟩
    rcases h with h0 | hle
    · omega
    · exact (ν.rowLen_anti 0 ib (Nat.zero_le _)).trans
        (hle.trans (μ.rowLen_anti ia (μ.colLen 0 - 1) (by omega)))
  have hsort : (μ.rowLens ++ ν.rowLens).SortedGE :=
    List.sortedGE_append.mpr ⟨μ.rowLens_sorted, ν.rowLens_sorted, hall⟩
  have hrl : (joinParts μ ν).rowLens = μ.rowLens ++ ν.rowLens := by
    apply List.Perm.eq_of_sortedGE (joinParts μ ν).rowLens_sorted hsort
    rw [← Multiset.coe_eq_coe, rowLens_joinParts, Multiset.coe_add]
  rw [← (joinParts μ ν).getD_rowLens, hrl, ← μ.getD_rowLens, ← ν.getD_rowLens]
  by_cases hi : i < μ.colLen 0
  · rw [ite_pos hi, List.getD_append μ.rowLens ν.rowLens 0 i (by rwa [μ.length_rowLens])]
  · rw [ite_neg hi,
      List.getD_append_right μ.rowLens ν.rowLens 0 i (by rw [μ.length_rowLens]; omega),
      μ.length_rowLens]

private theorem rowLen_joinParts_two_staircases_ones (r s k m : ℕ)
    (hrs : 1 ≤ k → s + k ≤ r + 1) (i : ℕ) :
    (joinParts (joinParts (shiftedStaircase r k) (shiftedStaircase s k))
      (YoungDiagram.ofRowLens (List.replicate m 1)
        ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE))).rowLen i =
      if i < k then r + (k - i)
      else if i < 2 * k then s + (2 * k - i)
      else if i < 2 * k + m then 1
      else 0 := by
  set A := shiftedStaircase r k
  set B := shiftedStaircase s k
  set ones := YoungDiagram.ofRowLens (List.replicate m 1)
    ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)
  have hones_rl : ones.rowLens = List.replicate m 1 :=
    rowLens_ofRowLens_eq_self fun x hx ↦ by rw [List.mem_replicate] at hx; omega
  have hones_row : ∀ q, ones.rowLen q = if q < m then 1 else 0 := fun q ↦ by
    rw [← ones.getD_rowLens, hones_rl]
    by_cases hq : q < m
    · rw [ite_pos hq, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hq),
        List.getElem_replicate]
    · rw [ite_neg hq, List.getD_eq_default _ _ (by rw [List.length_replicate]; omega)]
  have hAB_cond : A.colLen 0 = 0 ∨ B.rowLen 0 ≤ A.rowLen (A.colLen 0 - 1) := by
    rw [colLen_zero_shiftedStaircase, rowLen_shiftedStaircase, rowLen_shiftedStaircase]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inl rfl
    · right; rw [ite_pos hk, ite_pos (by omega)]; have := hrs hk; omega
  have hAB_row : ∀ q, (joinParts A B).rowLen q =
      if q < k then r + (k - q) else if q < 2 * k then s + (2 * k - q) else 0 := fun q ↦ by
    rw [rowLen_joinParts_of_le hAB_cond, colLen_zero_shiftedStaircase,
      rowLen_shiftedStaircase, rowLen_shiftedStaircase]
    split_ifs <;> omega
  have hAB_col : (joinParts A B).colLen 0 = 2 * k := by
    rw [colLen_joinParts, colLen_zero_shiftedStaircase, colLen_zero_shiftedStaircase]; omega
  have hones_cond : (joinParts A B).colLen 0 = 0 ∨
      ones.rowLen 0 ≤ (joinParts A B).rowLen ((joinParts A B).colLen 0 - 1) := by
    rw [hAB_col]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inl rfl
    · right; rw [hAB_row, hones_row]; split_ifs <;> omega
  rw [rowLen_joinParts_of_le hones_cond, hAB_col, hAB_row, hones_row]
  split_ifs <;> omega

private theorem eval_concrete_row {j d o e : ℕ} {w w' : List ℕ}
    (hw : w.SortedGE) (hw' : w'.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hpos' : ∀ x ∈ w', 0 < x)
    (hlo : 0 < d → d + j < w.getD (d - 1) 0) (hhi : w.getD d 0 ≤ d + j)
    (hpart : j = 0 ∨ 0 < w.count j)
    (hraw : ((w.take d).map (· - 1)).filter (0 < ·) ++
      (if 1 ≤ j then (w.drop d).erase j else w.drop d) ++
      List.replicate (d + j) 1 = w')
    (ho : w'.count 1 = o) (ho_pos : 0 < o)
    (he_lo : 0 < e → o < w'.getD (e - 1) 0) (he_hi : w'.getD e 0 ≤ o) :
    let la := YoungDiagram.ofRowLens w hw
    let μ := YoungDiagram.ofRowLens w' hw'
    la.AvoidsFrobeniusTop j ∧ hasPartDiagram la j ∧
      la.frobeniusCritIdx j = d ∧ gammaDiagram j la = μ ∧
      μ.crank = (e : ℤ) - (o : ℤ) := by
  set la := YoungDiagram.ofRowLens w hw
  set μ := YoungDiagram.ofRowLens w' hw'
  have hla_rl : la.rowLens = w := rowLens_ofRowLens_eq_self hpos
  have hμ_rl : μ.rowLens = w' := rowLens_ofRowLens_eq_self hpos'
  have ⟨hd, hfrob⟩ := frobeniusCritIdx_eq_and_avoids (μ := la) (j := j) (d := d)
    (by rwa [← la.getD_rowLens, hla_rl]) (by rwa [← la.getD_rowLens, hla_rl])
  have hp : hasPartDiagram la j := by
    rw [hasPartDiagram_iff, rowMult_eq_count_rowLens, Multiset.coe_count, hla_rl]; exact hpart
  have hgm : gammaMultiset j la = (w' : Multiset ℕ) := by
    rw [← hraw, gammaMultiset_def]; dsimp only
    rw [hd, hla_rl, ← Multiset.coe_replicate]
    by_cases hj : 1 ≤ j
    · rw [ite_pos hj, ite_pos hj, Multiset.coe_erase, Multiset.coe_add, Multiset.coe_add]
    · rw [ite_neg hj, ite_neg hj, Multiset.coe_add, Multiset.coe_add]
  have hgamma : gammaDiagram j la = μ := by
    rw [gammaDiagram_def]
    exact ofRowLens_congr
      (by rw [hgm, Multiset.coe_sort]; exact List.mergeSort_eq_self _ hw'.pairwise)
  have hμ_ones : μ.onesCount = o := by rw [onesCount_eq_count_rowLens, hμ_rl, ho]
  have hμ_gt : μ.gtOnesCount = e := by
    rw [gtOnesCount_eq_colLen, hμ_ones, colLen_eq_iff, ← μ.getD_rowLens, ← μ.getD_rowLens, hμ_rl]
    exact ⟨he_lo, he_hi⟩
  exact ⟨hfrob, hp, hd, hgamma,
    by rw [crank_of_onesCount_pos (hμ_ones ▸ ho_pos), hμ_gt, hμ_ones]⟩

/-- Evaluation of $\Gamma_1$ on $(1)$: critical index `0`, image `(1)`, and crank `-1`. -/
theorem example_crank_frobenius_row1 :
    let la := YoungDiagram.ofRowLens [1] (by decide)
    la.AvoidsFrobeniusTop 1 ∧ hasPartDiagram la 1 ∧
      la.frobeniusCritIdx 1 = 0 ∧ gammaDiagram 1 la = la ∧
      (gammaDiagram 1 la).crank = -1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eval_concrete_row (j := 1) (d := 0) (o := 1) (e := 0)
    (w := [1]) (w' := [1]) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide)
  exact ⟨h1, h2, h3, h4, by rw [h4, h5]; rfl⟩

/-- Evaluation of $\Gamma_0$ on the even shifted staircase $\Delta_{0, 2k}$: critical index `k`,
image $(2k - 1, \dots, k, k, \dots, 1, 1^k)$, and crank `-3` for `1 ≤ k` (`0` for `k = 0`). -/
theorem example_crank_frobenius_row2 (k : ℕ) :
    let la := YoungDiagram.shiftedStaircase 0 (2 * k)
    let ones := YoungDiagram.ofRowLens (List.replicate k 1)
      ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)
    la.AvoidsFrobeniusTop 0 ∧ hasPartDiagram la 0 ∧
      la.frobeniusCritIdx 0 = k ∧
      gammaDiagram 0 la =
        joinParts (joinParts (shiftedStaircase (k - 1) k) (shiftedStaircase 0 k)) ones ∧
      (∀ i : ℕ, (gammaDiagram 0 la).rowLen i =
        if i < k then 2 * k - 1 - i
        else if i < 2 * k then 2 * k - i
        else if i < 3 * k then 1
        else 0) ∧
      (gammaDiagram 0 la).crank = if 1 ≤ k then -3 else 0 := by
  set la := YoungDiagram.shiftedStaircase 0 (2 * k)
  set ones := YoungDiagram.ofRowLens (List.replicate k 1)
    ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)
  have ⟨hd, hfrob⟩ := frobeniusCritIdx_eq_and_avoids (μ := la) (j := 0) (d := k)
    (fun hk ↦ by rw [rowLen_shiftedStaircase, ite_pos (by omega)]; omega)
    (by rw [rowLen_shiftedStaircase]; split_ifs <;> omega)
  have hp : hasPartDiagram la 0 := hasPartDiagram_zero la
  have hrow : ∀ i : ℕ, (gammaDiagram 0 la).rowLen i =
      if i < k then 2 * k - 1 - i
      else if i < 2 * k then 2 * k - i
      else if i < 3 * k then 1
      else 0 := fun i ↦ by
    rw [gammaDiagram_rowLen hfrob hp i]; dsimp only
    rw [hd, colLen_zero_shiftedStaircase, ite_neg (by decide : ¬ (1 ≤ 0)),
      rowLen_shiftedStaircase, rowLen_shiftedStaircase]
    split_ifs <;> omega
  have heq : gammaDiagram 0 la =
      joinParts (joinParts (shiftedStaircase (k - 1) k) (shiftedStaircase 0 k)) ones := by
    apply rowLen_injective; ext i
    rw [hrow i, rowLen_joinParts_two_staircases_ones (k - 1) 0 k k (fun _ ↦ by omega) i]
    split_ifs <;> omega
  have hcrank : (gammaDiagram 0 la).crank = if 1 ≤ k then -3 else 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hbot : gammaDiagram 0 la = ⊥ := by
        apply rowLen_injective; ext i; rw [hrow i, rowLen_bot]; simp
      rw [hbot, crank_bot, ite_neg (by omega)]
    · rw [ite_pos (by omega : 1 ≤ k)]
      have hcol0 : (gammaDiagram 0 la).colLen 0 = 3 * k := by
        rw [colLen_zero_gammaDiagram hfrob hp, colLen_zero_shiftedStaircase, hd]; simp; omega
      rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
      · have hc1 : (gammaDiagram 0 la).colLen 1 = 0 :=
          (colLen_eq_iff _ 1 0).mpr ⟨fun h ↦ by omega, by rw [hrow 0]; decide⟩
        have ho : (gammaDiagram 0 la).onesCount = 3 := by
          rw [onesCount_eq_colLen_zero_sub_colLen_one, hcol0, hc1]
        have hgt : (gammaDiagram 0 la).gtOnesCount = 0 :=
          (gtOnesCount_eq_colLen _).trans <| ho ▸
            (colLen_eq_iff _ 3 0).mpr ⟨fun h ↦ by omega, by rw [hrow 0]; decide⟩
        rw [crank_of_onesCount_pos (by omega), hgt, ho]; rfl
      · have hc1 : (gammaDiagram 0 la).colLen 1 = 2 * k - 1 :=
          (colLen_eq_iff _ 1 _).mpr ⟨fun _ ↦ by rw [hrow (2 * k - 1 - 1)]; split_ifs <;> omega,
            by rw [hrow (2 * k - 1)]; split_ifs <;> omega⟩
        have ho : (gammaDiagram 0 la).onesCount = k + 1 := by
          rw [onesCount_eq_colLen_zero_sub_colLen_one, hcol0, hc1]; omega
        have hgt : (gammaDiagram 0 la).gtOnesCount = k - 2 :=
          (gtOnesCount_eq_colLen _).trans <| ho ▸
            (colLen_eq_iff _ (k + 1) _).mpr ⟨fun _ ↦ by rw [hrow (k - 2 - 1)]; split_ifs <;> omega,
              by rw [hrow (k - 2)]; split_ifs <;> omega⟩
        rw [crank_of_onesCount_pos (by omega), hgt, ho]; omega
  exact ⟨hfrob, hp, hd, heq, hrow, hcrank⟩

/-- Counterexample to the printed even-length staircase $\Delta_{j-1, 2k}$ ($1 \le j$):
at $j = 1, k = 1$, $\Delta_{0, 2} = (2, 1)$ fails `AvoidsFrobeniusTop 1` and has weight `3`
whereas the target partition $(2, 2, 1, 1)$ has weight `6`; in general, $\Delta_{j-1, 0}$ fails
`hasPartDiagram _ j` and $\Delta_{j-1, 2k}$ fails `AvoidsFrobeniusTop j` for $1 \le j, 1 \le k$. -/
theorem example_crank_frobenius_row3_counterexample :
    let la11 := YoungDiagram.shiftedStaircase (1 - 1) (2 * 1)
    let target11 := joinParts
      (joinParts (shiftedStaircase (1 + 1 - 1) 1) (shiftedStaircase 1 1))
      (YoungDiagram.ofRowLens (List.replicate (1 + 1) 1)
        ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE))
    ¬ la11.AvoidsFrobeniusTop 1 ∧ la11.card = 3 ∧ target11.card = 6 ∧ la11.card ≠ target11.card ∧
      (∀ j : ℕ, 1 ≤ j → ¬ hasPartDiagram (shiftedStaircase (j - 1) (2 * 0)) j) ∧
      (∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
        ¬ (shiftedStaircase (j - 1) (2 * k)).AvoidsFrobeniusTop j) := by
  have hgen_frob : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
      ¬ (shiftedStaircase (j - 1) (2 * k)).AvoidsFrobeniusTop j := fun j k hj hk ↦ by
    have hd : (shiftedStaircase (j - 1) (2 * k)).frobeniusCritIdx j = k := by
      rw [frobeniusCritIdx_eq_iff, rowLen_shiftedStaircase, rowLen_shiftedStaircase]
      exact ⟨fun _ ↦ by rw [ite_pos (by omega)]; omega, by rw [ite_pos (by omega)]; omega⟩
    rw [not_avoidsFrobeniusTop_iff, hd, rowLen_shiftedStaircase, ite_pos (by omega)]; omega
  have hgen_part : ∀ j : ℕ, 1 ≤ j → ¬ hasPartDiagram (shiftedStaircase (j - 1) (2 * 0)) j :=
    fun j hj ↦ by rw [Nat.mul_zero, shiftedStaircase_zero, hasPartDiagram_bot]; omega
  have hc_la : (shiftedStaircase (1 - 1) (2 * 1)).card = 3 := by rw [card_shiftedStaircase]; decide
  have hc_ones : (YoungDiagram.ofRowLens (List.replicate (1 + 1) 1)
      ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)).card = 2 := by
    rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self (by decide)]; decide
  have hc_tgt : (joinParts (joinParts (shiftedStaircase (1 + 1 - 1) 1) (shiftedStaircase 1 1))
      (YoungDiagram.ofRowLens (List.replicate (1 + 1) 1)
        ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE))).card = 6 := by
    rw [card_joinParts, card_joinParts, card_shiftedStaircase, hc_ones]; decide
  exact ⟨hgen_frob 1 1 le_rfl le_rfl, hc_la, hc_tgt, by omega, hgen_part, hgen_frob⟩

/-- Repaired evaluation of $\Gamma_j$ ($1 \le j$) on the odd-length shifted staircase
$\Delta_{j-1, 2k+1}$: critical index `k`, image
$(2k - 1 + j, \dots, k + j, k + j, \dots, 1 + j, 1^{k + j})$, and crank `-j - χ(k ≥ 1)`. -/
theorem example_crank_frobenius_row3_repaired {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    let la := YoungDiagram.shiftedStaircase (j - 1) (2 * k + 1)
    let ones := YoungDiagram.ofRowLens (List.replicate (k + j) 1)
      ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)
    la.AvoidsFrobeniusTop j ∧ hasPartDiagram la j ∧ la.frobeniusCritIdx j = k ∧
      gammaDiagram j la =
        joinParts (joinParts (shiftedStaircase (k + j - 1) k) (shiftedStaircase j k)) ones ∧
      (∀ i : ℕ, (gammaDiagram j la).rowLen i =
        if i < k then 2 * k - 1 + j - i
        else if i < 2 * k then 2 * k + j - i
        else if i < 3 * k + j then 1
        else 0) ∧
      (gammaDiagram j la).crank = -(j : ℤ) - (if 1 ≤ k then 1 else 0) := by
  set la := YoungDiagram.shiftedStaircase (j - 1) (2 * k + 1)
  set ones := YoungDiagram.ofRowLens (List.replicate (k + j) 1)
    ((List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE)
  have ⟨hd, hfrob⟩ := frobeniusCritIdx_eq_and_avoids (μ := la) (j := j) (d := k)
    (fun _ ↦ by rw [rowLen_shiftedStaircase, ite_pos (by omega)]; omega)
    (by rw [rowLen_shiftedStaircase, ite_pos (by omega)]; omega)
  have hp : hasPartDiagram la j := by
    rw [hasPartDiagram_of_pos (by omega), rowMult_shiftedStaircase, ite_pos ⟨by omega, by omega⟩]
    exact Nat.one_pos
  have hcol_j : la.colLen j = 2 * k :=
    (colLen_eq_iff la j _).mpr
      ⟨fun _ ↦ by rw [rowLen_shiftedStaircase, ite_pos (by omega)]; omega,
       by rw [rowLen_shiftedStaircase, ite_pos (by omega)]; omega⟩
  have hrow : ∀ i : ℕ, (gammaDiagram j la).rowLen i =
      if i < k then 2 * k - 1 + j - i
      else if i < 2 * k then 2 * k + j - i
      else if i < 3 * k + j then 1
      else 0 := fun i ↦ by
    rw [gammaDiagram_rowLen hfrob hp i]; dsimp only
    rw [hd, hcol_j, colLen_zero_shiftedStaircase, ite_pos hj,
      rowLen_shiftedStaircase, rowLen_shiftedStaircase]; split_ifs <;> omega
  have heq : gammaDiagram j la =
      joinParts (joinParts (shiftedStaircase (k + j - 1) k) (shiftedStaircase j k)) ones := by
    apply rowLen_injective; ext i
    rw [hrow i,
      rowLen_joinParts_two_staircases_ones (k + j - 1) j k (k + j) (fun _ ↦ by omega) i]
    split_ifs <;> omega
  have hcol0 : (gammaDiagram j la).colLen 0 = 3 * k + j := by
    rw [colLen_zero_gammaDiagram hfrob hp, colLen_zero_shiftedStaircase, hd, ite_pos hj]; omega
  have hc1 : (gammaDiagram j la).colLen 1 = 2 * k :=
    (colLen_eq_iff _ 1 _).mpr ⟨fun _ ↦ by rw [hrow (2 * k - 1)]; split_ifs <;> omega,
      by rw [hrow (2 * k)]; split_ifs <;> omega⟩
  have ho : (gammaDiagram j la).onesCount = k + j := by
    rw [onesCount_eq_colLen_zero_sub_colLen_one, hcol0, hc1]; omega
  have hgt : (gammaDiagram j la).gtOnesCount = k - 1 := by
    rw [gtOnesCount_eq_colLen, ho, colLen_eq_iff]
    exact ⟨fun _ ↦ by rw [hrow (k - 1 - 1)]; split_ifs <;> omega,
      by rw [hrow (k - 1)]; split_ifs <;> omega⟩
  have hcrank : (gammaDiagram j la).crank = -(j : ℤ) - (if 1 ≤ k then 1 else 0) := by
    rw [crank_of_onesCount_pos (by omega), hgt, ho]; split_ifs <;> omega
  exact ⟨hfrob, hp, hd, heq, hrow, hcrank⟩

/-- Evaluation of $\Gamma_0$ on `(13, 10, 9, 9, 4, 3, 2, 2, 1, 1)`: critical index `4`, image
`(12, 9, 8, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1)`, inverse recovery, and crank `-2`. -/
theorem example_crank_frobenius_row4 :
    let la := YoungDiagram.ofRowLens [13, 10, 9, 9, 4, 3, 2, 2, 1, 1] (by decide)
    let μ := YoungDiagram.ofRowLens [12, 9, 8, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1] (by decide)
    la.AvoidsFrobeniusTop 0 ∧ hasPartDiagram la 0 ∧ la.frobeniusCritIdx 0 = 4 ∧
      gammaDiagram 0 la = μ ∧ gammaInvDiagram 0 μ = la ∧ μ.crank = -2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eval_concrete_row (j := 0) (d := 4) (o := 6) (e := 4)
    (w := [13, 10, 9, 9, 4, 3, 2, 2, 1, 1]) (w' := [12, 9, 8, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide)
  have hcard : 1 < (YoungDiagram.ofRowLens [13, 10, 9, 9, 4, 3, 2, 2, 1, 1] (by decide)).card := by
    rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self (by decide)]; decide
  exact ⟨h1, h2, h3, h4, h4 ▸ gammaInvDiagram_gammaDiagram h1 h2 hcard, by rw [h5]; rfl⟩

/-- Evaluation of $\Gamma_3$ on `(12, 9, 9, 5, 4, 4, 4, 3, 2, 2)`: critical index `3`, image
`(11, 8, 8, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1)`, inverse recovery, and crank `-3`. -/
theorem example_crank_frobenius_row5 :
    let la := YoungDiagram.ofRowLens [12, 9, 9, 5, 4, 4, 4, 3, 2, 2] (by decide)
    let μ := YoungDiagram.ofRowLens [11, 8, 8, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1] (by decide)
    la.AvoidsFrobeniusTop 3 ∧ hasPartDiagram la 3 ∧ la.frobeniusCritIdx 3 = 3 ∧
      gammaDiagram 3 la = μ ∧ gammaInvDiagram 3 μ = la ∧ μ.crank = -3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eval_concrete_row (j := 3) (d := 3) (o := 6) (e := 3)
    (w := [12, 9, 9, 5, 4, 4, 4, 3, 2, 2])
    (w' := [11, 8, 8, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide)
  have hcard : 1 < (YoungDiagram.ofRowLens [12, 9, 9, 5, 4, 4, 4, 3, 2, 2] (by decide)).card := by
    rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self (by decide)]; decide
  exact ⟨h1, h2, h3, h4, h4 ▸ gammaInvDiagram_gammaDiagram h1 h2 hcard, by rw [h5]; rfl⟩

/-- Evaluation of $\Gamma_5$ on `(11, 8, 7, 7, 5, 5, 4, 3, 2, 2)`: critical index `2`, image
`(10, 7, 7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1)`, inverse recovery, and crank `-6`. -/
theorem example_crank_frobenius_row6 :
    let la := YoungDiagram.ofRowLens [11, 8, 7, 7, 5, 5, 4, 3, 2, 2] (by decide)
    let μ := YoungDiagram.ofRowLens [10, 7, 7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide)
    la.AvoidsFrobeniusTop 5 ∧ hasPartDiagram la 5 ∧ la.frobeniusCritIdx 5 = 2 ∧
      gammaDiagram 5 la = μ ∧ gammaInvDiagram 5 μ = la ∧ μ.crank = -6 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eval_concrete_row (j := 5) (d := 2) (o := 7) (e := 1)
    (w := [11, 8, 7, 7, 5, 5, 4, 3, 2, 2])
    (w' := [10, 7, 7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide)
  have hcard : 1 < (YoungDiagram.ofRowLens [11, 8, 7, 7, 5, 5, 4, 3, 2, 2] (by decide)).card := by
    rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self (by decide)]; decide
  exact ⟨h1, h2, h3, h4, h4 ▸ gammaInvDiagram_gammaDiagram h1 h2 hcard, by rw [h5]; rfl⟩

end Papers.arxiv_2203_04267
