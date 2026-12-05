module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zikai Tang and Hanyuan Deng,
"Molecular trees with extremal values of the second Sombor index",
arXiv:2208.09154 (v1), https://arxiv.org/abs/2208.09154.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09154.Defs

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Octane Isomers and Their Second Sombor Indices

Formalization (under standard Lean axioms) of the 18 octane isomers on `Fin 8` as genuine
molecular trees (`SimpleGraph.IsTree` with maximum vertex degree at most `4`), their exact
rational second Sombor indices `SimpleGraph.secondSomborIndex`, their four-decimal rounded
evaluations, their extremal realizations among 8-vertex molecular trees, and the two pairs of
non-isomorphic octane isomers sharing identical degree and edge-degree coordinates.

## Main declarations

- **Decreasing parent-pointer tree constructor**:
  `finParentTree`, `finParentTree_def`, `finParentTree_adj`,
  `instDecidableRelFinParentTreeAdj`, `isTree_finParentTree`.
- **The 18 octane isomer molecular trees on `Fin 8`**:
  - `octaneGraph` (*n*-octane, $SO_2 = 6 / 5 = 1.2$),
    `isTree_octaneGraph`, `degree_octaneGraph_le_four`,
    `secondSomborIndex_octaneGraph`,
    `secondSomborIndex_octaneGraph_decimal`.
  - `twoMethylHeptaneGraph` (2-methyl-heptane, $SO_2 = 168 / 65 \approx 2.5846$),
    `isTree_twoMethylHeptaneGraph`,
    `degree_twoMethylHeptaneGraph_le_four`,
    `secondSomborIndex_twoMethylHeptaneGraph`,
    `abs_secondSomborIndex_twoMethylHeptaneGraph_sub_lt`.
  - `threeMethylHeptaneGraph` (3-methyl-heptane, $SO_2 = 36 / 13 \approx 2.7692$),
    `isTree_threeMethylHeptaneGraph`,
    `degree_threeMethylHeptaneGraph_le_four`,
    `secondSomborIndex_threeMethylHeptaneGraph`,
    `abs_secondSomborIndex_threeMethylHeptaneGraph_sub_lt`.
  - `fourMethylHeptaneGraph` (4-methyl-heptane, $SO_2 = 36 / 13 \approx 2.7692$),
    `isTree_fourMethylHeptaneGraph`,
    `degree_fourMethylHeptaneGraph_le_four`,
    `secondSomborIndex_fourMethylHeptaneGraph`,
    `abs_secondSomborIndex_fourMethylHeptaneGraph_sub_lt`.
  - `threeEthylHexaneGraph` (3-ethyl-hexane, $SO_2 = 192 / 65 \approx 2.9538$),
    `isTree_threeEthylHexaneGraph`,
    `degree_threeEthylHexaneGraph_le_four`,
    `secondSomborIndex_threeEthylHexaneGraph`,
    `abs_secondSomborIndex_threeEthylHexaneGraph_sub_lt`.
  - `twoTwoDimethylHexaneGraph`
    (2,2-dimethyl-hexane, $SO_2 = 327 / 85 \approx 3.8471$),
    `isTree_twoTwoDimethylHexaneGraph`,
    `degree_twoTwoDimethylHexaneGraph_le_four`,
    `secondSomborIndex_twoTwoDimethylHexaneGraph`,
    `abs_secondSomborIndex_twoTwoDimethylHexaneGraph_sub_lt`.
  - `twoThreeDimethylHexaneGraph`
    (2,3-dimethyl-hexane, $SO_2 = 44 / 13 \approx 3.3846$),
    `isTree_twoThreeDimethylHexaneGraph`,
    `degree_twoThreeDimethylHexaneGraph_le_four`,
    `secondSomborIndex_twoThreeDimethylHexaneGraph`,
    `abs_secondSomborIndex_twoThreeDimethylHexaneGraph_sub_lt`.
  - `twoFourDimethylHexaneGraph`
    (2,4-dimethyl-hexane, $SO_2 = 54 / 13 \approx 4.1538$),
    `isTree_twoFourDimethylHexaneGraph`,
    `degree_twoFourDimethylHexaneGraph_le_four`,
    `secondSomborIndex_twoFourDimethylHexaneGraph`,
    `abs_secondSomborIndex_twoFourDimethylHexaneGraph_sub_lt`.
  - `twoFiveDimethylHexaneGraph`
    (2,5-dimethyl-hexane, $SO_2 = 258 / 65 \approx 3.9692$),
    `isTree_twoFiveDimethylHexaneGraph`,
    `degree_twoFiveDimethylHexaneGraph_le_four`,
    `secondSomborIndex_twoFiveDimethylHexaneGraph`,
    `abs_secondSomborIndex_twoFiveDimethylHexaneGraph_sub_lt`.
  - `threeThreeDimethylHexaneGraph`
    (3,3-dimethyl-hexane, $SO_2 = 354 / 85 \approx 4.1647$),
    `isTree_threeThreeDimethylHexaneGraph`,
    `degree_threeThreeDimethylHexaneGraph_le_four`,
    `secondSomborIndex_threeThreeDimethylHexaneGraph`,
    `abs_secondSomborIndex_threeThreeDimethylHexaneGraph_sub_lt`.
  - `threeFourDimethylHexaneGraph`
    (3,4-dimethyl-hexane, $SO_2 = 232 / 65 \approx 3.5692$),
    `isTree_threeFourDimethylHexaneGraph`,
    `degree_threeFourDimethylHexaneGraph_le_four`,
    `secondSomborIndex_threeFourDimethylHexaneGraph`,
    `abs_secondSomborIndex_threeFourDimethylHexaneGraph_sub_lt`.
  - `twoMethylThreeEthylPentaneGraph`
    (2-methyl-3-ethyl-pentane, $SO_2 = 232 / 65 \approx 3.5692$),
    `isTree_twoMethylThreeEthylPentaneGraph`,
    `degree_twoMethylThreeEthylPentaneGraph_le_four`,
    `secondSomborIndex_twoMethylThreeEthylPentaneGraph`,
    `abs_secondSomborIndex_twoMethylThreeEthylPentaneGraph_sub_lt`.
  - `threeMethylThreeEthylPentaneGraph`
    (3-methyl-3-ethyl-pentane, $SO_2 = 381 / 85 \approx 4.4824$),
    `isTree_threeMethylThreeEthylPentaneGraph`,
    `degree_threeMethylThreeEthylPentaneGraph_le_four`,
    `secondSomborIndex_threeMethylThreeEthylPentaneGraph`,
    `abs_secondSomborIndex_threeMethylThreeEthylPentaneGraph_sub_lt`.
  - `twoTwoThreeTrimethylPentaneGraph`
    (2,2,3-trimethyl-pentane, $SO_2 = 26032 / 5525 \approx 4.7117$),
    `isTree_twoTwoThreeTrimethylPentaneGraph`,
    `degree_twoTwoThreeTrimethylPentaneGraph_le_four`,
    `secondSomborIndex_twoTwoThreeTrimethylPentaneGraph`,
    `abs_secondSomborIndex_twoTwoThreeTrimethylPentaneGraph_sub_lt`.
  - `twoTwoFourTrimethylPentaneGraph`
    (2,2,4-trimethyl-pentane, $SO_2 = 5781 / 1105 \approx 5.2317$),
    `isTree_twoTwoFourTrimethylPentaneGraph`,
    `degree_twoTwoFourTrimethylPentaneGraph_le_four`,
    `secondSomborIndex_twoTwoFourTrimethylPentaneGraph`,
    `abs_secondSomborIndex_twoTwoFourTrimethylPentaneGraph_sub_lt`.
  - `twoThreeThreeTrimethylPentaneGraph`
    (2,3,3-trimethyl-pentane, $SO_2 = 2059 / 425 \approx 4.8447$),
    `isTree_twoThreeThreeTrimethylPentaneGraph`,
    `degree_twoThreeThreeTrimethylPentaneGraph_le_four`,
    `secondSomborIndex_twoThreeThreeTrimethylPentaneGraph`,
    `abs_secondSomborIndex_twoThreeThreeTrimethylPentaneGraph_sub_lt`.
  - `twoThreeFourTrimethylPentaneGraph`
    (2,3,4-trimethyl-pentane, $SO_2 = 4$),
    `isTree_twoThreeFourTrimethylPentaneGraph`,
    `degree_twoThreeFourTrimethylPentaneGraph_le_four`,
    `secondSomborIndex_twoThreeFourTrimethylPentaneGraph`.
  - `twoTwoThreeThreeTetramethylbutaneGraph`
    (2,2,3,3-tetramethylbutane, $SO_2 = 90 / 17 \approx 5.2941$),
    `isTree_twoTwoThreeThreeTetramethylbutaneGraph`,
    `degree_twoTwoThreeThreeTetramethylbutaneGraph_le_four`,
    `secondSomborIndex_twoTwoThreeThreeTetramethylbutaneGraph`,
    `abs_secondSomborIndex_twoTwoThreeThreeTetramethylbutaneGraph_sub_lt`.
- **Degenerate non-isomorphic pairs with identical degree coordinates**:
  - `secondSomborIndex_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph`,
    `degreeCount_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph`,
    `edgeDegreeCount_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph`,
    `isEmpty_iso_threeMethylHeptaneGraph_fourMethylHeptaneGraph`,
    `threeMethylHeptane_fourMethylHeptane_degenerate`.
  - `secondSomborIndex_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane`,
    `degreeCount_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane`,
    `edgeDegreeCount_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane`,
    `isEmpty_iso_threeFourDimethylHexaneGraph_twoMethylThreeEthylPentaneGraph`,
    `threeFourDimethylHexane_twoMethylThreeEthylPentane_degenerate`.
- **Extremal 8-vertex realizations**:
  `nonempty_iso_octaneGraph_pathGraph`,
  `secondSomborIndex_octaneGraph_le_of_isTree`,
  `edgeDegreeCount_twoTwoThreeThreeTetramethylbutaneGraph`,
  `secondSomborIndex_twoTwoThreeThreeTetramethylbutane_eq_bound`.

## Source correspondence

Corresponds to `the_second_Sombor_index.tex`
(`arXiv:2208.09154v1`, Section 2, `lines 89–121`):
- Table 1 (`\label{tb-1}`, `lines 94–121`): exact rational and 4-decimal `secondSomborIndex`
  evaluations for all 18 molecular-tree isomers of octane on `Fin 8`.
- Section 2 degenerate-pair observation (`line 92`): the non-isomorphic pairs
  (3-methyl-heptane, 4-methyl-heptane) and (3,4-dimethyl-hexane, 2-methyl-3-ethyl-pentane)
  have identical `degreeCount`, `edgeDegreeCount`, and `secondSomborIndex` values.
- Section 3 specialization at $n = 8$ (`\label{thm-2}`, `\label{thm-3}`): *n*-octane attains
  the global tree minimum $6 / 5$, while 2,2,3,3-tetramethylbutane realizes the $\mathcal{T}_0$
  molecular-tree maximum $(126 \cdot 8 - 108) / 170 = 90 / 17$.
-/

@[expose] public section

namespace Papers.arxiv_2208_09154

open SimpleGraph
open scoped Finset

/-! ### 1. Decreasing Parent-Pointer Tree Constructor and Evaluation Helpers -/

section ParentTree

/-- The simple graph on `Fin n` whose edges connect each nonzero vertex `v` to its parent `p v`,
under the decreasing-index condition `(p v).val < v.val` for `v.val ≠ 0`. -/
def finParentTree {n : ℕ} (p : Fin n → Fin n)
    (hp : ∀ v : Fin n, v.val ≠ 0 → (p v).val < v.val) : SimpleGraph (Fin n) where
  Adj u v := (u.val ≠ 0 ∧ p u = v) ∨ (v.val ≠ 0 ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v hv ↦ by
    rcases hv with ⟨hv0, hpv⟩ | ⟨hv0, hpv⟩ <;> {
      have hlt := hp v hv0
      rw [hpv] at hlt
      exact Nat.lt_irrefl v.val hlt }⟩

theorem finParentTree_def {n : ℕ} (p : Fin n → Fin n)
    (hp : ∀ v : Fin n, v.val ≠ 0 → (p v).val < v.val) :
    finParentTree p hp =
      { Adj := fun u v ↦ (u.val ≠ 0 ∧ p u = v) ∨ (v.val ≠ 0 ∧ p v = u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun v hv ↦ by
          rcases hv with ⟨hv0, hpv⟩ | ⟨hv0, hpv⟩ <;> {
            have hlt := hp v hv0
            rw [hpv] at hlt
            exact Nat.lt_irrefl v.val hlt }⟩ } := rfl

@[simp, grind =] theorem finParentTree_adj {n : ℕ} (p : Fin n → Fin n)
    (hp : ∀ v : Fin n, v.val ≠ 0 → (p v).val < v.val) (u v : Fin n) :
    (finParentTree p hp).Adj u v ↔ (u.val ≠ 0 ∧ p u = v) ∨ (v.val ≠ 0 ∧ p v = u) :=
  Iff.rfl

/-- Adjacency in `finParentTree` is decidable. -/
instance instDecidableRelFinParentTreeAdj {n : ℕ} (p : Fin n → Fin n)
    (hp : ∀ v : Fin n, v.val ≠ 0 → (p v).val < v.val) :
    DecidableRel (finParentTree p hp).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val ≠ 0 ∧ p u = v) ∨ (v.val ≠ 0 ∧ p v = u)))

/-- For every nonempty `Fin n` and every strictly decreasing parent map `p`,
`finParentTree p hp` is a tree. -/
theorem isTree_finParentTree {n : ℕ} [NeZero n] (p : Fin n → Fin n)
    (hp : ∀ v : Fin n, v.val ≠ 0 → (p v).val < v.val) :
    (finParentTree p hp).IsTree := by
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨0, ?_⟩,
    isAcyclic_of_forall_adj_le_eq Fin.val ?_⟩
  · suffices hreach : ∀ k : ℕ, ∀ w : Fin n, w.val = k → (finParentTree p hp).Reachable 0 w from
      fun w ↦ hreach w.val w rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw
      by_cases hw0 : w.val = 0
      · have hw_eq : w = 0 := Fin.ext (hw0.trans (Fin.val_zero n).symm)
        exact hw_eq ▸ Reachable.rfl
      · have hlt : (p w).val < k := hw ▸ hp w hw0
        have hadj : (finParentTree p hp).Adj (p w) w := Or.inr ⟨hw0, rfl⟩
        exact (ih (p w).val hlt (p w) rfl).trans hadj.reachable
  · intro v u w hvu hvw huv hwv
    have hu : u = p v := by
      rcases hvu with ⟨_, rfl⟩ | ⟨hu0, rfl⟩
      · rfl
      · exact absurd (hp u hu0) (by omega)
    have hw : w = p v := by
      rcases hvw with ⟨_, rfl⟩ | ⟨hw0, rfl⟩
      · rfl
      · exact absurd (hp w hw0) (by omega)
    exact hu.trans hw.symm

private lemma octane_secondSomborIndex_of_counts {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 4) (c₁₂ c₁₃ c₁₄ c₂₃ c₂₄ c₃₄ : ℕ) {val : ℝ}
    (hc : (edgeDegreeCount G 1 2, edgeDegreeCount G 1 3, edgeDegreeCount G 1 4,
        edgeDegreeCount G 2 3, edgeDegreeCount G 2 4, edgeDegreeCount G 3 4) =
      (c₁₂, c₁₃, c₁₄, c₂₃, c₂₄, c₃₄))
    (hval : (3 / 5 : ℝ) * c₁₂ + (4 / 5 : ℝ) * c₁₃ + (15 / 17 : ℝ) * c₁₄ +
        (5 / 13 : ℝ) * c₂₃ + (3 / 5 : ℝ) * c₂₄ + (7 / 25 : ℝ) * c₃₄ = val) :
    G.secondSomborIndex = val := by
  rw [secondSomborIndex_eq_edgeDegreeCount_linear_of_degree_le_four G hdeg]
  rcases Prod.mk.inj hc with ⟨h12, hc⟩
  rcases Prod.mk.inj hc with ⟨h13, hc⟩
  rcases Prod.mk.inj hc with ⟨h14', hc⟩
  rcases Prod.mk.inj hc with ⟨h23, hc⟩
  rcases Prod.mk.inj hc with ⟨h24', h34'⟩
  rw [h12, h13, h14', h23, h24', h34']
  linarith

private lemma degreeCount_eq_zero_of_four_lt {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hG : ∀ v, G.degree v ≤ 4) {i : ℕ} (hi : 4 < i) : degreeCount G i = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv
  have := hG v
  omega

private lemma degreeCount_eq_of_fin5_eq {G H : SimpleGraph (Fin 8)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v, G.degree v ≤ 4) (hH : ∀ v, H.degree v ≤ 4)
    (h5 : ∀ k : Fin 5, degreeCount G k.val = degreeCount H k.val) (i : ℕ) :
    degreeCount G i = degreeCount H i := by
  by_cases hi : i < 5
  · exact h5 ⟨i, hi⟩
  · rw [degreeCount_eq_zero_of_four_lt hG (by omega),
      degreeCount_eq_zero_of_four_lt hH (by omega)]

private lemma edgeDegreeCount_eq_zero_of_four_lt {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hG : ∀ v, G.degree v ≤ 4) {i j : ℕ} (hij : 4 < i ∨ 4 < j) :
    edgeDegreeCount G i j = 0 := by
  rw [edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ he
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.map_mk, Sym2.eq_iff] at he
  have hu := hG u
  have hv := hG v
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma edgeDegreeCount_eq_of_fin5_eq {G H : SimpleGraph (Fin 8)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ v, G.degree v ≤ 4) (hH : ∀ v, H.degree v ≤ 4)
    (h5 : ∀ a b : Fin 5, edgeDegreeCount G a.val b.val = edgeDegreeCount H a.val b.val)
    (i j : ℕ) :
    edgeDegreeCount G i j = edgeDegreeCount H i j := by
  by_cases hij : i < 5 ∧ j < 5
  · exact h5 ⟨i, hij.1⟩ ⟨j, hij.2⟩
  · rw [edgeDegreeCount_eq_zero_of_four_lt hG (by omega),
      edgeDegreeCount_eq_zero_of_four_lt hH (by omega)]

end ParentTree

/-! ### 2. The 18 Octane Isomers on `Fin 8` -/

section OctaneIsomers

/-- 1. The molecular graph of *n*-octane on `Fin 8`. -/
def octaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 5, 6] (by decide)

/-- Decidable adjacency for `octaneGraph`. -/
instance instDecidableRelOctaneGraphAdj : DecidableRel octaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `octaneGraph` is a tree. -/
theorem isTree_octaneGraph : octaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `octaneGraph` has degree at most `4`. -/
theorem degree_octaneGraph_le_four : ∀ v, octaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of *n*-octane is $6 / 5$. -/
theorem secondSomborIndex_octaneGraph : octaneGraph.secondSomborIndex = 6 / 5 :=
  octane_secondSomborIndex_of_counts degree_octaneGraph_le_four 2 0 0 0 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of *n*-octane equals the exact decimal $1.2$. -/
theorem secondSomborIndex_octaneGraph_decimal : octaneGraph.secondSomborIndex = 1.2 := by
  rw [secondSomborIndex_octaneGraph]; norm_num

/-- 2. The molecular graph of 2-methyl-heptane on `Fin 8`. -/
def twoMethylHeptaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 5, 1] (by decide)

/-- Decidable adjacency for `twoMethylHeptaneGraph`. -/
instance instDecidableRelTwoMethylHeptaneGraphAdj : DecidableRel twoMethylHeptaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoMethylHeptaneGraph` is a tree. -/
theorem isTree_twoMethylHeptaneGraph : twoMethylHeptaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoMethylHeptaneGraph` has degree at most `4`. -/
theorem degree_twoMethylHeptaneGraph_le_four :
    ∀ v, twoMethylHeptaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2-methyl-heptane is $168 / 65$. -/
theorem secondSomborIndex_twoMethylHeptaneGraph :
    twoMethylHeptaneGraph.secondSomborIndex = 168 / 65 :=
  octane_secondSomborIndex_of_counts degree_twoMethylHeptaneGraph_le_four 1 2 0 1 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 2-methyl-heptane rounds to $2.5846$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoMethylHeptaneGraph_sub_lt :
    |twoMethylHeptaneGraph.secondSomborIndex - 2.5846| < 1 / 10000 := by
  rw [secondSomborIndex_twoMethylHeptaneGraph]; norm_num

/-- 3. The molecular graph of 3-methyl-heptane on `Fin 8`. -/
def threeMethylHeptaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 5, 2] (by decide)

/-- Decidable adjacency for `threeMethylHeptaneGraph`. -/
instance instDecidableRelThreeMethylHeptaneGraphAdj : DecidableRel threeMethylHeptaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `threeMethylHeptaneGraph` is a tree. -/
theorem isTree_threeMethylHeptaneGraph : threeMethylHeptaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `threeMethylHeptaneGraph` has degree at most `4`. -/
theorem degree_threeMethylHeptaneGraph_le_four :
    ∀ v, threeMethylHeptaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 3-methyl-heptane is $36 / 13$. -/
theorem secondSomborIndex_threeMethylHeptaneGraph :
    threeMethylHeptaneGraph.secondSomborIndex = 36 / 13 :=
  octane_secondSomborIndex_of_counts degree_threeMethylHeptaneGraph_le_four 2 1 0 2 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 3-methyl-heptane rounds to $2.7692$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_threeMethylHeptaneGraph_sub_lt :
    |threeMethylHeptaneGraph.secondSomborIndex - 2.7692| < 1 / 10000 := by
  rw [secondSomborIndex_threeMethylHeptaneGraph]; norm_num

/-- 4. The molecular graph of 4-methyl-heptane on `Fin 8`. -/
def fourMethylHeptaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 5, 3] (by decide)

/-- Decidable adjacency for `fourMethylHeptaneGraph`. -/
instance instDecidableRelFourMethylHeptaneGraphAdj : DecidableRel fourMethylHeptaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `fourMethylHeptaneGraph` is a tree. -/
theorem isTree_fourMethylHeptaneGraph : fourMethylHeptaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `fourMethylHeptaneGraph` has degree at most `4`. -/
theorem degree_fourMethylHeptaneGraph_le_four :
    ∀ v, fourMethylHeptaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 4-methyl-heptane is $36 / 13$. -/
theorem secondSomborIndex_fourMethylHeptaneGraph :
    fourMethylHeptaneGraph.secondSomborIndex = 36 / 13 :=
  octane_secondSomborIndex_of_counts degree_fourMethylHeptaneGraph_le_four 2 1 0 2 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 4-methyl-heptane rounds to $2.7692$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_fourMethylHeptaneGraph_sub_lt :
    |fourMethylHeptaneGraph.secondSomborIndex - 2.7692| < 1 / 10000 := by
  rw [secondSomborIndex_fourMethylHeptaneGraph]; norm_num

/-- 5. The molecular graph of 3-ethyl-hexane on `Fin 8`. -/
def threeEthylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 2, 6] (by decide)

/-- Decidable adjacency for `threeEthylHexaneGraph`. -/
instance instDecidableRelThreeEthylHexaneGraphAdj : DecidableRel threeEthylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `threeEthylHexaneGraph` is a tree. -/
theorem isTree_threeEthylHexaneGraph : threeEthylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `threeEthylHexaneGraph` has degree at most `4`. -/
theorem degree_threeEthylHexaneGraph_le_four :
    ∀ v, threeEthylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 3-ethyl-hexane is $192 / 65$. -/
theorem secondSomborIndex_threeEthylHexaneGraph :
    threeEthylHexaneGraph.secondSomborIndex = 192 / 65 :=
  octane_secondSomborIndex_of_counts degree_threeEthylHexaneGraph_le_four 3 0 0 3 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 3-ethyl-hexane rounds to $2.9538$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_threeEthylHexaneGraph_sub_lt :
    |threeEthylHexaneGraph.secondSomborIndex - 2.9538| < 1 / 10000 := by
  rw [secondSomborIndex_threeEthylHexaneGraph]; norm_num

/-- 6. The molecular graph of 2,2-dimethyl-hexane on `Fin 8`. -/
def twoTwoDimethylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 1, 1] (by decide)

/-- Decidable adjacency for `twoTwoDimethylHexaneGraph`. -/
instance instDecidableRelTwoTwoDimethylHexaneGraphAdj :
    DecidableRel twoTwoDimethylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoTwoDimethylHexaneGraph` is a tree. -/
theorem isTree_twoTwoDimethylHexaneGraph : twoTwoDimethylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoTwoDimethylHexaneGraph` has degree at most `4`. -/
theorem degree_twoTwoDimethylHexaneGraph_le_four :
    ∀ v, twoTwoDimethylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,2-dimethyl-hexane is $327 / 85$. -/
theorem secondSomborIndex_twoTwoDimethylHexaneGraph :
    twoTwoDimethylHexaneGraph.secondSomborIndex = 327 / 85 :=
  octane_secondSomborIndex_of_counts degree_twoTwoDimethylHexaneGraph_le_four 1 0 3 0 1 0
    (by decide) (by norm_num)

/-- The second Sombor index of 2,2-dimethyl-hexane rounds to $3.8471$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoTwoDimethylHexaneGraph_sub_lt :
    |twoTwoDimethylHexaneGraph.secondSomborIndex - 3.8471| < 1 / 10000 := by
  rw [secondSomborIndex_twoTwoDimethylHexaneGraph]; norm_num

/-- 7. The molecular graph of 2,3-dimethyl-hexane on `Fin 8`. -/
def twoThreeDimethylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 1, 2] (by decide)

/-- Decidable adjacency for `twoThreeDimethylHexaneGraph`. -/
instance instDecidableRelTwoThreeDimethylHexaneGraphAdj :
    DecidableRel twoThreeDimethylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoThreeDimethylHexaneGraph` is a tree. -/
theorem isTree_twoThreeDimethylHexaneGraph : twoThreeDimethylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoThreeDimethylHexaneGraph` has degree at most `4`. -/
theorem degree_twoThreeDimethylHexaneGraph_le_four :
    ∀ v, twoThreeDimethylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,3-dimethyl-hexane is $44 / 13$. -/
theorem secondSomborIndex_twoThreeDimethylHexaneGraph :
    twoThreeDimethylHexaneGraph.secondSomborIndex = 44 / 13 :=
  octane_secondSomborIndex_of_counts degree_twoThreeDimethylHexaneGraph_le_four 1 3 0 1 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 2,3-dimethyl-hexane rounds to $3.3846$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoThreeDimethylHexaneGraph_sub_lt :
    |twoThreeDimethylHexaneGraph.secondSomborIndex - 3.3846| < 1 / 10000 := by
  rw [secondSomborIndex_twoThreeDimethylHexaneGraph]; norm_num

/-- 8. The molecular graph of 2,4-dimethyl-hexane on `Fin 8`. -/
def twoFourDimethylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 1, 3] (by decide)

/-- Decidable adjacency for `twoFourDimethylHexaneGraph`. -/
instance instDecidableRelTwoFourDimethylHexaneGraphAdj :
    DecidableRel twoFourDimethylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoFourDimethylHexaneGraph` is a tree. -/
theorem isTree_twoFourDimethylHexaneGraph : twoFourDimethylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoFourDimethylHexaneGraph` has degree at most `4`. -/
theorem degree_twoFourDimethylHexaneGraph_le_four :
    ∀ v, twoFourDimethylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,4-dimethyl-hexane is $54 / 13$. -/
theorem secondSomborIndex_twoFourDimethylHexaneGraph :
    twoFourDimethylHexaneGraph.secondSomborIndex = 54 / 13 :=
  octane_secondSomborIndex_of_counts degree_twoFourDimethylHexaneGraph_le_four 1 3 0 3 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 2,4-dimethyl-hexane rounds to $4.1538$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoFourDimethylHexaneGraph_sub_lt :
    |twoFourDimethylHexaneGraph.secondSomborIndex - 4.1538| < 1 / 10000 := by
  rw [secondSomborIndex_twoFourDimethylHexaneGraph]; norm_num

/-- 9. The molecular graph of 2,5-dimethyl-hexane on `Fin 8`. -/
def twoFiveDimethylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 1, 4] (by decide)

/-- Decidable adjacency for `twoFiveDimethylHexaneGraph`. -/
instance instDecidableRelTwoFiveDimethylHexaneGraphAdj :
    DecidableRel twoFiveDimethylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoFiveDimethylHexaneGraph` is a tree. -/
theorem isTree_twoFiveDimethylHexaneGraph : twoFiveDimethylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoFiveDimethylHexaneGraph` has degree at most `4`. -/
theorem degree_twoFiveDimethylHexaneGraph_le_four :
    ∀ v, twoFiveDimethylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,5-dimethyl-hexane is $258 / 65$. -/
theorem secondSomborIndex_twoFiveDimethylHexaneGraph :
    twoFiveDimethylHexaneGraph.secondSomborIndex = 258 / 65 :=
  octane_secondSomborIndex_of_counts degree_twoFiveDimethylHexaneGraph_le_four 0 4 0 2 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 2,5-dimethyl-hexane rounds to $3.9692$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoFiveDimethylHexaneGraph_sub_lt :
    |twoFiveDimethylHexaneGraph.secondSomborIndex - 3.9692| < 1 / 10000 := by
  rw [secondSomborIndex_twoFiveDimethylHexaneGraph]; norm_num

/-- 10. The molecular graph of 3,3-dimethyl-hexane on `Fin 8`. -/
def threeThreeDimethylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 2, 2] (by decide)

/-- Decidable adjacency for `threeThreeDimethylHexaneGraph`. -/
instance instDecidableRelThreeThreeDimethylHexaneGraphAdj :
    DecidableRel threeThreeDimethylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `threeThreeDimethylHexaneGraph` is a tree. -/
theorem isTree_threeThreeDimethylHexaneGraph : threeThreeDimethylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `threeThreeDimethylHexaneGraph` has degree at most `4`. -/
theorem degree_threeThreeDimethylHexaneGraph_le_four :
    ∀ v, threeThreeDimethylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 3,3-dimethyl-hexane is $354 / 85$. -/
theorem secondSomborIndex_threeThreeDimethylHexaneGraph :
    threeThreeDimethylHexaneGraph.secondSomborIndex = 354 / 85 :=
  octane_secondSomborIndex_of_counts degree_threeThreeDimethylHexaneGraph_le_four 2 0 2 0 2 0
    (by decide) (by norm_num)

/-- The second Sombor index of 3,3-dimethyl-hexane rounds to $4.1647$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_threeThreeDimethylHexaneGraph_sub_lt :
    |threeThreeDimethylHexaneGraph.secondSomborIndex - 4.1647| < 1 / 10000 := by
  rw [secondSomborIndex_threeThreeDimethylHexaneGraph]; norm_num

/-- 11. The molecular graph of 3,4-dimethyl-hexane on `Fin 8`. -/
def threeFourDimethylHexaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 4, 2, 3] (by decide)

/-- Decidable adjacency for `threeFourDimethylHexaneGraph`. -/
instance instDecidableRelThreeFourDimethylHexaneGraphAdj :
    DecidableRel threeFourDimethylHexaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `threeFourDimethylHexaneGraph` is a tree. -/
theorem isTree_threeFourDimethylHexaneGraph : threeFourDimethylHexaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `threeFourDimethylHexaneGraph` has degree at most `4`. -/
theorem degree_threeFourDimethylHexaneGraph_le_four :
    ∀ v, threeFourDimethylHexaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 3,4-dimethyl-hexane is $232 / 65$. -/
theorem secondSomborIndex_threeFourDimethylHexaneGraph :
    threeFourDimethylHexaneGraph.secondSomborIndex = 232 / 65 :=
  octane_secondSomborIndex_of_counts degree_threeFourDimethylHexaneGraph_le_four 2 2 0 2 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 3,4-dimethyl-hexane rounds to $3.5692$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_threeFourDimethylHexaneGraph_sub_lt :
    |threeFourDimethylHexaneGraph.secondSomborIndex - 3.5692| < 1 / 10000 := by
  rw [secondSomborIndex_threeFourDimethylHexaneGraph]; norm_num

/-- 12. The molecular graph of 2-methyl-3-ethyl-pentane on `Fin 8`. -/
def twoMethylThreeEthylPentaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 1, 2, 6] (by decide)

/-- Decidable adjacency for `twoMethylThreeEthylPentaneGraph`. -/
instance instDecidableRelTwoMethylThreeEthylPentaneGraphAdj :
    DecidableRel twoMethylThreeEthylPentaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoMethylThreeEthylPentaneGraph` is a tree. -/
theorem isTree_twoMethylThreeEthylPentaneGraph : twoMethylThreeEthylPentaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoMethylThreeEthylPentaneGraph` has degree at most `4`. -/
theorem degree_twoMethylThreeEthylPentaneGraph_le_four :
    ∀ v, twoMethylThreeEthylPentaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2-methyl-3-ethyl-pentane is $232 / 65$. -/
theorem secondSomborIndex_twoMethylThreeEthylPentaneGraph :
    twoMethylThreeEthylPentaneGraph.secondSomborIndex = 232 / 65 :=
  octane_secondSomborIndex_of_counts degree_twoMethylThreeEthylPentaneGraph_le_four 2 2 0 2 0 0
    (by decide) (by norm_num)

/-- The second Sombor index of 2-methyl-3-ethyl-pentane rounds to $3.5692$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoMethylThreeEthylPentaneGraph_sub_lt :
    |twoMethylThreeEthylPentaneGraph.secondSomborIndex - 3.5692| < 1 / 10000 := by
  rw [secondSomborIndex_twoMethylThreeEthylPentaneGraph]; norm_num

/-- 13. The molecular graph of 3-methyl-3-ethyl-pentane on `Fin 8`. -/
def threeMethylThreeEthylPentaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 2, 2, 6] (by decide)

/-- Decidable adjacency for `threeMethylThreeEthylPentaneGraph`. -/
instance instDecidableRelThreeMethylThreeEthylPentaneGraphAdj :
    DecidableRel threeMethylThreeEthylPentaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `threeMethylThreeEthylPentaneGraph` is a tree. -/
theorem isTree_threeMethylThreeEthylPentaneGraph : threeMethylThreeEthylPentaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `threeMethylThreeEthylPentaneGraph` has degree at most `4`. -/
theorem degree_threeMethylThreeEthylPentaneGraph_le_four :
    ∀ v, threeMethylThreeEthylPentaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 3-methyl-3-ethyl-pentane is $381 / 85$. -/
theorem secondSomborIndex_threeMethylThreeEthylPentaneGraph :
    threeMethylThreeEthylPentaneGraph.secondSomborIndex = 381 / 85 :=
  octane_secondSomborIndex_of_counts
    degree_threeMethylThreeEthylPentaneGraph_le_four 3 0 1 0 3 0 (by decide) (by norm_num)

/-- The second Sombor index of 3-methyl-3-ethyl-pentane rounds to $4.4824$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_threeMethylThreeEthylPentaneGraph_sub_lt :
    |threeMethylThreeEthylPentaneGraph.secondSomborIndex - 4.4824| < 1 / 10000 := by
  rw [secondSomborIndex_threeMethylThreeEthylPentaneGraph]; norm_num

/-- 14. The molecular graph of 2,2,3-trimethyl-pentane on `Fin 8`. -/
def twoTwoThreeTrimethylPentaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 1, 1, 2] (by decide)

/-- Decidable adjacency for `twoTwoThreeTrimethylPentaneGraph`. -/
instance instDecidableRelTwoTwoThreeTrimethylPentaneGraphAdj :
    DecidableRel twoTwoThreeTrimethylPentaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoTwoThreeTrimethylPentaneGraph` is a tree. -/
theorem isTree_twoTwoThreeTrimethylPentaneGraph : twoTwoThreeTrimethylPentaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoTwoThreeTrimethylPentaneGraph` has degree at most `4`. -/
theorem degree_twoTwoThreeTrimethylPentaneGraph_le_four :
    ∀ v, twoTwoThreeTrimethylPentaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,2,3-trimethyl-pentane is $26032 / 5525$. -/
theorem secondSomborIndex_twoTwoThreeTrimethylPentaneGraph :
    twoTwoThreeTrimethylPentaneGraph.secondSomborIndex = 26032 / 5525 :=
  octane_secondSomborIndex_of_counts
    degree_twoTwoThreeTrimethylPentaneGraph_le_four 1 1 3 1 0 1 (by decide) (by norm_num)

/-- The second Sombor index of 2,2,3-trimethyl-pentane rounds to $4.7117$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoTwoThreeTrimethylPentaneGraph_sub_lt :
    |twoTwoThreeTrimethylPentaneGraph.secondSomborIndex - 4.7117| < 1 / 10000 := by
  rw [secondSomborIndex_twoTwoThreeTrimethylPentaneGraph]; norm_num

/-- 15. The molecular graph of 2,2,4-trimethyl-pentane on `Fin 8`. -/
def twoTwoFourTrimethylPentaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 1, 1, 3] (by decide)

/-- Decidable adjacency for `twoTwoFourTrimethylPentaneGraph`. -/
instance instDecidableRelTwoTwoFourTrimethylPentaneGraphAdj :
    DecidableRel twoTwoFourTrimethylPentaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoTwoFourTrimethylPentaneGraph` is a tree. -/
theorem isTree_twoTwoFourTrimethylPentaneGraph : twoTwoFourTrimethylPentaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoTwoFourTrimethylPentaneGraph` has degree at most `4`. -/
theorem degree_twoTwoFourTrimethylPentaneGraph_le_four :
    ∀ v, twoTwoFourTrimethylPentaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,2,4-trimethyl-pentane is $5781 / 1105$. -/
theorem secondSomborIndex_twoTwoFourTrimethylPentaneGraph :
    twoTwoFourTrimethylPentaneGraph.secondSomborIndex = 5781 / 1105 :=
  octane_secondSomborIndex_of_counts
    degree_twoTwoFourTrimethylPentaneGraph_le_four 0 2 3 1 1 0 (by decide) (by norm_num)

/-- The second Sombor index of 2,2,4-trimethyl-pentane rounds to $5.2317$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoTwoFourTrimethylPentaneGraph_sub_lt :
    |twoTwoFourTrimethylPentaneGraph.secondSomborIndex - 5.2317| < 1 / 10000 := by
  rw [secondSomborIndex_twoTwoFourTrimethylPentaneGraph]; norm_num

/-- 16. The molecular graph of 2,3,3-trimethyl-pentane on `Fin 8`. -/
def twoThreeThreeTrimethylPentaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 1, 2, 2] (by decide)

/-- Decidable adjacency for `twoThreeThreeTrimethylPentaneGraph`. -/
instance instDecidableRelTwoThreeThreeTrimethylPentaneGraphAdj :
    DecidableRel twoThreeThreeTrimethylPentaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoThreeThreeTrimethylPentaneGraph` is a tree. -/
theorem isTree_twoThreeThreeTrimethylPentaneGraph : twoThreeThreeTrimethylPentaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoThreeThreeTrimethylPentaneGraph` has degree at most `4`. -/
theorem degree_twoThreeThreeTrimethylPentaneGraph_le_four :
    ∀ v, twoThreeThreeTrimethylPentaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,3,3-trimethyl-pentane is $2059 / 425$. -/
theorem secondSomborIndex_twoThreeThreeTrimethylPentaneGraph :
    twoThreeThreeTrimethylPentaneGraph.secondSomborIndex = 2059 / 425 :=
  octane_secondSomborIndex_of_counts
    degree_twoThreeThreeTrimethylPentaneGraph_le_four 1 2 2 0 1 1 (by decide) (by norm_num)

/-- The second Sombor index of 2,3,3-trimethyl-pentane rounds to $4.8447$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoThreeThreeTrimethylPentaneGraph_sub_lt :
    |twoThreeThreeTrimethylPentaneGraph.secondSomborIndex - 4.8447| < 1 / 10000 := by
  rw [secondSomborIndex_twoThreeThreeTrimethylPentaneGraph]; norm_num

/-- 17. The molecular graph of 2,3,4-trimethyl-pentane on `Fin 8`. -/
def twoThreeFourTrimethylPentaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 3, 1, 2, 3] (by decide)

/-- Decidable adjacency for `twoThreeFourTrimethylPentaneGraph`. -/
instance instDecidableRelTwoThreeFourTrimethylPentaneGraphAdj :
    DecidableRel twoThreeFourTrimethylPentaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoThreeFourTrimethylPentaneGraph` is a tree. -/
theorem isTree_twoThreeFourTrimethylPentaneGraph : twoThreeFourTrimethylPentaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoThreeFourTrimethylPentaneGraph` has degree at most `4`. -/
theorem degree_twoThreeFourTrimethylPentaneGraph_le_four :
    ∀ v, twoThreeFourTrimethylPentaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,3,4-trimethyl-pentane is exactly $4$. -/
theorem secondSomborIndex_twoThreeFourTrimethylPentaneGraph :
    twoThreeFourTrimethylPentaneGraph.secondSomborIndex = 4 :=
  octane_secondSomborIndex_of_counts
    degree_twoThreeFourTrimethylPentaneGraph_le_four 0 5 0 0 0 0 (by decide) (by norm_num)

/-- 18. The molecular graph of 2,2,3,3-tetramethylbutane on `Fin 8`. -/
def twoTwoThreeThreeTetramethylbutaneGraph : SimpleGraph (Fin 8) :=
  finParentTree ![0, 0, 1, 2, 1, 1, 2, 2] (by decide)

/-- Decidable adjacency for `twoTwoThreeThreeTetramethylbutaneGraph`. -/
instance instDecidableRelTwoTwoThreeThreeTetramethylbutaneGraphAdj :
    DecidableRel twoTwoThreeThreeTetramethylbutaneGraph.Adj :=
  instDecidableRelFinParentTreeAdj _ _

/-- The molecular graph `twoTwoThreeThreeTetramethylbutaneGraph` is a tree. -/
theorem isTree_twoTwoThreeThreeTetramethylbutaneGraph :
    twoTwoThreeThreeTetramethylbutaneGraph.IsTree :=
  isTree_finParentTree _ _

/-- Every vertex of `twoTwoThreeThreeTetramethylbutaneGraph` has degree at most `4`. -/
theorem degree_twoTwoThreeThreeTetramethylbutaneGraph_le_four :
    ∀ v, twoTwoThreeThreeTetramethylbutaneGraph.degree v ≤ 4 := by decide

/-- The second Sombor index of 2,2,3,3-tetramethylbutane is $90 / 17$. -/
theorem secondSomborIndex_twoTwoThreeThreeTetramethylbutaneGraph :
    twoTwoThreeThreeTetramethylbutaneGraph.secondSomborIndex = 90 / 17 :=
  octane_secondSomborIndex_of_counts
    degree_twoTwoThreeThreeTetramethylbutaneGraph_le_four 0 0 6 0 0 0 (by decide) (by norm_num)

/-- The second Sombor index of 2,2,3,3-tetramethylbutane rounds to $5.2941$ within $10^{-4}$. -/
theorem abs_secondSomborIndex_twoTwoThreeThreeTetramethylbutaneGraph_sub_lt :
    |twoTwoThreeThreeTetramethylbutaneGraph.secondSomborIndex - 5.2941| < 1 / 10000 := by
  rw [secondSomborIndex_twoTwoThreeThreeTetramethylbutaneGraph]; norm_num

end OctaneIsomers

/-! ### 3. Degenerate Non-Isomorphic Pairs with Identical Degree Coordinates -/

section DegeneratePairs

/-- 3-methyl-heptane and 4-methyl-heptane have identical second Sombor indices ($36 / 13$). -/
theorem secondSomborIndex_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph :
    threeMethylHeptaneGraph.secondSomborIndex = fourMethylHeptaneGraph.secondSomborIndex := by
  rw [secondSomborIndex_threeMethylHeptaneGraph, secondSomborIndex_fourMethylHeptaneGraph]

/-- 3-methyl-heptane and 4-methyl-heptane have identical vertex-degree counts `degreeCount i`
for all `i : ℕ`. -/
theorem degreeCount_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph (i : ℕ) :
    degreeCount threeMethylHeptaneGraph i = degreeCount fourMethylHeptaneGraph i :=
  degreeCount_eq_of_fin5_eq degree_threeMethylHeptaneGraph_le_four
    degree_fourMethylHeptaneGraph_le_four (by decide) i

/-- 3-methyl-heptane and 4-methyl-heptane have identical edge-degree counts
`edgeDegreeCount i j` for all `i j : ℕ`. -/
theorem edgeDegreeCount_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph (i j : ℕ) :
    edgeDegreeCount threeMethylHeptaneGraph i j = edgeDegreeCount fourMethylHeptaneGraph i j :=
  edgeDegreeCount_eq_of_fin5_eq degree_threeMethylHeptaneGraph_le_four
    degree_fourMethylHeptaneGraph_le_four (by decide) i j

/-- 3-methyl-heptane and 4-methyl-heptane are non-isomorphic graphs: in 3-methyl-heptane the
unique degree-3 vertex `2` has a degree-2 neighbor `1` adjacent to leaf `0`, whereas in
4-methyl-heptane no degree-2 neighbor of the unique degree-3 vertex `3` is adjacent to a leaf. -/
theorem isEmpty_iso_threeMethylHeptaneGraph_fourMethylHeptaneGraph :
    IsEmpty (threeMethylHeptaneGraph ≃g fourMethylHeptaneGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hx : fourMethylHeptaneGraph.degree (e 2) = 3 :=
    (e.degree_eq 2).trans (by decide : threeMethylHeptaneGraph.degree 2 = 3)
  have hy : fourMethylHeptaneGraph.degree (e 1) = 2 :=
    (e.degree_eq 1).trans (by decide : threeMethylHeptaneGraph.degree 1 = 2)
  have hz : fourMethylHeptaneGraph.degree (e 0) = 1 :=
    (e.degree_eq 0).trans (by decide : threeMethylHeptaneGraph.degree 0 = 1)
  have hxy : fourMethylHeptaneGraph.Adj (e 2) (e 1) :=
    e.map_adj_iff.mpr (by decide : threeMethylHeptaneGraph.Adj 2 1)
  have hyz : fourMethylHeptaneGraph.Adj (e 1) (e 0) :=
    e.map_adj_iff.mpr (by decide : threeMethylHeptaneGraph.Adj 1 0)
  have he2 : e 2 = 3 :=
    (by decide : ∀ x : Fin 8, fourMethylHeptaneGraph.degree x = 3 → x = 3) (e 2) hx
  exact (by decide : ∀ y z : Fin 8, fourMethylHeptaneGraph.Adj 3 y →
    fourMethylHeptaneGraph.degree y = 2 → fourMethylHeptaneGraph.Adj y z →
    fourMethylHeptaneGraph.degree z ≠ 1) (e 1) (e 0) (he2 ▸ hxy) hy hyz hz

/-- Summary of the first degenerate octane pair: 3-methyl-heptane and 4-methyl-heptane are
non-isomorphic molecular trees on `Fin 8` with identical degree coordinates, edge-degree
coordinates, and second Sombor index $36 / 13$. -/
theorem threeMethylHeptane_fourMethylHeptane_degenerate :
    threeMethylHeptaneGraph.IsTree ∧ (∀ v, threeMethylHeptaneGraph.degree v ≤ 4) ∧
      fourMethylHeptaneGraph.IsTree ∧ (∀ v, fourMethylHeptaneGraph.degree v ≤ 4) ∧
      (∀ i, degreeCount threeMethylHeptaneGraph i = degreeCount fourMethylHeptaneGraph i) ∧
      (∀ i j, edgeDegreeCount threeMethylHeptaneGraph i j =
        edgeDegreeCount fourMethylHeptaneGraph i j) ∧
      threeMethylHeptaneGraph.secondSomborIndex = 36 / 13 ∧
      fourMethylHeptaneGraph.secondSomborIndex = 36 / 13 ∧
      IsEmpty (threeMethylHeptaneGraph ≃g fourMethylHeptaneGraph) :=
  ⟨isTree_threeMethylHeptaneGraph, degree_threeMethylHeptaneGraph_le_four,
    isTree_fourMethylHeptaneGraph, degree_fourMethylHeptaneGraph_le_four,
    degreeCount_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph,
    edgeDegreeCount_threeMethylHeptaneGraph_eq_fourMethylHeptaneGraph,
    secondSomborIndex_threeMethylHeptaneGraph, secondSomborIndex_fourMethylHeptaneGraph,
    isEmpty_iso_threeMethylHeptaneGraph_fourMethylHeptaneGraph⟩

/-- 3,4-dimethyl-hexane and 2-methyl-3-ethyl-pentane have identical second Sombor indices
($232 / 65$). -/
theorem secondSomborIndex_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane :
    threeFourDimethylHexaneGraph.secondSomborIndex =
      twoMethylThreeEthylPentaneGraph.secondSomborIndex := by
  rw [secondSomborIndex_threeFourDimethylHexaneGraph,
    secondSomborIndex_twoMethylThreeEthylPentaneGraph]

/-- 3,4-dimethyl-hexane and 2-methyl-3-ethyl-pentane have identical vertex-degree counts
`degreeCount i` for all `i : ℕ`. -/
theorem degreeCount_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane (i : ℕ) :
    degreeCount threeFourDimethylHexaneGraph i =
      degreeCount twoMethylThreeEthylPentaneGraph i :=
  degreeCount_eq_of_fin5_eq degree_threeFourDimethylHexaneGraph_le_four
    degree_twoMethylThreeEthylPentaneGraph_le_four (by decide) i

/-- 3,4-dimethyl-hexane and 2-methyl-3-ethyl-pentane have identical edge-degree counts
`edgeDegreeCount i j` for all `i j : ℕ`. -/
theorem edgeDegreeCount_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane (i j : ℕ) :
    edgeDegreeCount threeFourDimethylHexaneGraph i j =
      edgeDegreeCount twoMethylThreeEthylPentaneGraph i j :=
  edgeDegreeCount_eq_of_fin5_eq degree_threeFourDimethylHexaneGraph_le_four
    degree_twoMethylThreeEthylPentaneGraph_le_four (by decide) i j

/-- 3,4-dimethyl-hexane and 2-methyl-3-ethyl-pentane are non-isomorphic graphs: every degree-3
vertex of 3,4-dimethyl-hexane is adjacent to a leaf, whereas vertex `2` of
2-methyl-3-ethyl-pentane has degree `3` and zero leaf neighbors. -/
theorem isEmpty_iso_threeFourDimethylHexaneGraph_twoMethylThreeEthylPentaneGraph :
    IsEmpty (threeFourDimethylHexaneGraph ≃g twoMethylThreeEthylPentaneGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hu : threeFourDimethylHexaneGraph.degree (e.symm 2) = 3 :=
    (e.symm.degree_eq 2).trans (by decide : twoMethylThreeEthylPentaneGraph.degree 2 = 3)
  obtain ⟨v, huv, hv⟩ : ∃ v : Fin 8,
      threeFourDimethylHexaneGraph.Adj (e.symm 2) v ∧
        threeFourDimethylHexaneGraph.degree v = 1 :=
    (by decide : ∀ u : Fin 8, threeFourDimethylHexaneGraph.degree u = 3 →
      ∃ v : Fin 8, threeFourDimethylHexaneGraph.Adj u v ∧
        threeFourDimethylHexaneGraph.degree v = 1) (e.symm 2) hu
  have hadj : twoMethylThreeEthylPentaneGraph.Adj 2 (e v) := by
    have := e.map_adj_iff.mpr huv
    rwa [e.apply_symm_apply] at this
  have hdeg : twoMethylThreeEthylPentaneGraph.degree (e v) = 1 :=
    (e.degree_eq v).trans hv
  exact (by decide : ∀ w : Fin 8,
    twoMethylThreeEthylPentaneGraph.Adj 2 w →
      twoMethylThreeEthylPentaneGraph.degree w ≠ 1) (e v) hadj hdeg

/-- Summary of the second degenerate octane pair: 3,4-dimethyl-hexane and
2-methyl-3-ethyl-pentane are non-isomorphic molecular trees on `Fin 8` with identical degree
coordinates, edge-degree coordinates, and second Sombor index $232 / 65$. -/
theorem threeFourDimethylHexane_twoMethylThreeEthylPentane_degenerate :
    threeFourDimethylHexaneGraph.IsTree ∧ (∀ v, threeFourDimethylHexaneGraph.degree v ≤ 4) ∧
      twoMethylThreeEthylPentaneGraph.IsTree ∧
      (∀ v, twoMethylThreeEthylPentaneGraph.degree v ≤ 4) ∧
      (∀ i, degreeCount threeFourDimethylHexaneGraph i =
        degreeCount twoMethylThreeEthylPentaneGraph i) ∧
      (∀ i j, edgeDegreeCount threeFourDimethylHexaneGraph i j =
        edgeDegreeCount twoMethylThreeEthylPentaneGraph i j) ∧
      threeFourDimethylHexaneGraph.secondSomborIndex = 232 / 65 ∧
      twoMethylThreeEthylPentaneGraph.secondSomborIndex = 232 / 65 ∧
      IsEmpty (threeFourDimethylHexaneGraph ≃g twoMethylThreeEthylPentaneGraph) :=
  ⟨isTree_threeFourDimethylHexaneGraph, degree_threeFourDimethylHexaneGraph_le_four,
    isTree_twoMethylThreeEthylPentaneGraph, degree_twoMethylThreeEthylPentaneGraph_le_four,
    degreeCount_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane,
    edgeDegreeCount_threeFourDimethylHexane_eq_twoMethylThreeEthylPentane,
    secondSomborIndex_threeFourDimethylHexaneGraph,
    secondSomborIndex_twoMethylThreeEthylPentaneGraph,
    isEmpty_iso_threeFourDimethylHexaneGraph_twoMethylThreeEthylPentaneGraph⟩

end DegeneratePairs

/-! ### 4. Extremal Realizations on `Fin 8` -/

section ExtremalOctanes

/-- The *n*-octane graph `octaneGraph` is isomorphic to the 8-vertex path `pathGraph 8`.
-/
theorem nonempty_iso_octaneGraph_pathGraph : Nonempty (octaneGraph ≃g pathGraph 8) := by
  have h := (secondSomborIndex_eq_six_fifths_iff_iso_pathGraph
    isTree_octaneGraph (by simp)).mp secondSomborIndex_octaneGraph
  rwa [Fintype.card_fin] at h

/-- Among all trees on `Fin 8`, `octaneGraph` attains the global minimum second
Sombor index $6 / 5$. -/
theorem secondSomborIndex_octaneGraph_le_of_isTree {T : SimpleGraph (Fin 8)} [DecidableRel T.Adj]
    (hT : T.IsTree) : octaneGraph.secondSomborIndex ≤ T.secondSomborIndex := by
  rw [secondSomborIndex_octaneGraph]
  exact six_fifths_le_secondSomborIndex_of_isTree hT (by simp)

/-- Edge-degree profile of 2,2,3,3-tetramethylbutane: six $(1, 4)$-edges, one $(4, 4)$-edge, and
zero edges in all other degree classes, realizing the $n \equiv 0 \pmod 4$ extremal molecular-tree
family at $n = 8$. -/
theorem edgeDegreeCount_twoTwoThreeThreeTetramethylbutaneGraph :
    edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 1 4 = 6 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 4 4 = 1 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 1 2 = 0 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 1 3 = 0 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 2 2 = 0 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 2 3 = 0 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 2 4 = 0 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 3 3 = 0 ∧
      edgeDegreeCount twoTwoThreeThreeTetramethylbutaneGraph 3 4 = 0 ∧
      degreeCount twoTwoThreeThreeTetramethylbutaneGraph 3 = 0 := by
  decide

/-- On $n = 8$ vertices, 2,2,3,3-tetramethylbutane achieves the $n \equiv 0 \pmod 4$ molecular-tree
upper bound $(126 \cdot 8 - 108) / 170 = 90 / 17$. -/
theorem secondSomborIndex_twoTwoThreeThreeTetramethylbutane_eq_bound :
    twoTwoThreeThreeTetramethylbutaneGraph.secondSomborIndex = (126 * 8 - 108 : ℝ) / 170 := by
  rw [secondSomborIndex_twoTwoThreeThreeTetramethylbutaneGraph]
  norm_num

end ExtremalOctanes

end Papers.arxiv_2208_09154
