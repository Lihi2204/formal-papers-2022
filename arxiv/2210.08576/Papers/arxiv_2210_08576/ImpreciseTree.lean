module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonatan Carlos Carranza Alarcón, Vu-Linh
   Nguyen, "Skeptical inferences in multi-label ranking with sets of probabilities",
   arXiv:2210.08576 (v1), https://arxiv.org/abs/2210.08576. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08576.RankingLoss

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Partial Hamming Loss and Imprecise Probabilistic Tree Models

This module formalizes Section 3.2 of Carranza Alarcón and Nguyen, *"Skeptical inferences in
multi-label ranking with sets of probabilities"* (`arXiv:2210.08576v1`), in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2210_08576.weightedPartialHammingLoss`: weighted partial Hamming loss
  $\ell_{H\bm{w}}^*(\bm{a}_{\mathcal{U}}, \bm{y}) =
  \sum_{i \in \mathcal{U}} w_i \mathbbm{1}_{a_i \neq y_i}$ restricted to an index subset
  $\mathcal{U} \subseteq \mathrm{Fin}\,m$.
- `Papers.arxiv_2210_08576.disagreementLeftSet`,
  `Papers.arxiv_2210_08576.disagreementRightSet`,
  `Papers.arxiv_2210_08576.disagreementLeftWeight`,
  `Papers.arxiv_2210_08576.disagreementRightWeight`: projected label index sets
  $\mathcal{U}^i, \mathcal{U}^j$ and multiplicity weights $\bm{w}^{\mathcal{U}^i}$,
  $\bm{w}^{\mathcal{U}^j}$ induced by $\mathscr{I}_{\sigma_1 \neq \sigma_2}$.
- `Papers.arxiv_2210_08576.sum_disagreement_eq_expected_weightedPartialHamming_sub`,
  `Papers.arxiv_2210_08576.expected_rankLoss_sub_eq_weightedPartialHamming_sub`,
  `Papers.arxiv_2210_08576.inf_disagreement_eq_inf_weightedPartialHamming_sub`,
  `Papers.arxiv_2210_08576.maximalPref_rankLoss_iff_weightedPartialHamming`: reformulation of the
  disagreement-set marginal-difference sum and the Maximality ranking preference in terms of the
  difference of two weighted partial Hamming losses.
- `Papers.arxiv_2210_08576.ImpreciseProbTree`,
  `Papers.arxiv_2210_08576.ImpreciseProbTree.Valid`,
  `Papers.arxiv_2210_08576.iptCredalSet`,
  `Papers.arxiv_2210_08576.isProbSet_iptCredalSet`,
  `Papers.arxiv_2210_08576.isCredalSet_iptCredalSet`: binary imprecise probabilistic tree (IPT)
  model over $\mathscr{Y} = \{0, 1\}^m$ and proof that every valid tree induces a convex credal set.
- `Papers.arxiv_2210_08576.iptLowerExp`,
  `Papers.arxiv_2210_08576.iptLowerExp_eq_lowerExp`: recursive leaf-to-root backward-induction
  lower expectation operator and the law of iterated lower expectation equating it to
  `lowerExp (iptCredalSet tree) f`.
- `Papers.arxiv_2210_08576.exaIPT`, `Papers.arxiv_2210_08576.exaIPT_valid`,
  `Papers.arxiv_2210_08576.exaTreePair1Fst`, `Papers.arxiv_2210_08576.exaTreePair1Snd`,
  `Papers.arxiv_2210_08576.exaTreePair2Fst`, `Papers.arxiv_2210_08576.exaTreePair2Snd`,
  `Papers.arxiv_2210_08576.exaLossDiff`, `Papers.arxiv_2210_08576.exaLeafValues`,
  `Papers.arxiv_2210_08576.exaIPT_lowerExp`,
  `Papers.arxiv_2210_08576.not_maximalPref_exaTreePair1`,
  `Papers.arxiv_2210_08576.not_maximalPref_exaTreePair2`: full verification of the three-label
  imprecise probabilistic tree example, including all 8 leaf differences, all 6 internal subtree
  lower expectations, the exact root lower expectation $-1305936/1000000 < 0$, and the failure of
  Maximality dominance for both ranking pairs.

## Source correspondence

Source file: `mlc_ranking_credal.tex` and
`eg_improb_loss_tree.tex`:

- Equation (16) (`mlc_ranking_credal.tex:487-490`): `weightedPartialHammingLoss`,
  `weightedPartialHammingLoss_def`, `weightedPartialHammingLoss_apply`,
  `weightedPartialHammingLoss_zero`.
- Proposition 2 (`mlc_ranking_credal.tex:492-520`, Eq. (17)):
  `disagreementLeftSet`, `disagreementRightSet`, `disagreementLeftWeight`,
  `disagreementRightWeight`, `sum_disagreement_eq_expected_weightedPartialHamming_sub`,
  `inf_disagreement_eq_inf_weightedPartialHamming_sub`,
  `maximalPref_rankLoss_iff_weightedPartialHamming`.
- Imprecise probabilistic tree model and law of iterated lower expectation:
  `ImpreciseProbTree`, `ImpreciseProbTree.Valid`, `iptCredalSet`, `isProbSet_iptCredalSet`,
  `isCredalSet_iptCredalSet`, `iptLowerExp`, `iptLowerExp_eq_lowerExp`.
- Example 4 and Figure 2 (`mlc_ranking_credal.tex:523-605`, `eg_improb_loss_tree.tex:1-159`,
  Eq. (20)): `exaIPT`, `exaIPT00`, `exaIPT01`, `exaIPT10`, `exaIPT11`, `exaIPT0`,
  `exaIPT1`, `exaIPT_valid`, `exaTreePair1Fst`, `exaTreePair1Snd`, `exaTreePair2Fst`,
  `exaTreePair2Snd`, `exaLossDiff`, `exaLeafValues`, `exaIPT00_lowerExp`, `exaIPT01_lowerExp`,
  `exaIPT10_lowerExp`, `exaIPT11_lowerExp`, `exaIPT0_lowerExp`, `exaIPT1_lowerExp`,
  `exaIPT_iptLowerExp`, `exaIPT_lowerExp`, `not_maximalPref_exaTreePair1`,
  `not_maximalPref_exaTreePair2`.

## Formalization Notes

In Example 4 (`mlc_ranking_credal.tex:588-602`), the prose writes
$\bm{w}^{\mathcal{U}^i} = (1, 0, 0)$ instead of $(2, 0, 0)$ (whereas the defining multiplicity
formula, table values, and tree differences use $w_0 = 2$), the last four rows of the binary
vector table repeat $(0,0,0), (0,0,1), (0,1,0), (0,1,1)$ in place of $(1,0,0), (1,0,1),
(1,1,0), (1,1,1)$, and Figure 2 (`eg_improb_loss_tree.tex:130,132`) rounds the depth-2 node lower
expectations $-1.392$ and $0.7596$ to two decimal places ($-1.39$ and $0.76$).
-/

public section

namespace Papers.arxiv_2210_08576

open scoped BigOperators

/-! ### Weighted partial Hamming loss and disagreement-set reformulation -/

/-- Weighted partial Hamming loss $\ell_{H\bm{w}}^*(\bm{a}_{\mathcal{U}}, \bm{y}) =
\sum_{i \in \mathcal{U}} w_i \mathbbm{1}_{a_i \neq y_i}$ between a binary vector $\bm{a}$
restricted to index subset $\mathcal{U} \subseteq \mathrm{Fin}\,m$ and an observation $\bm{y}$,
weighted by $\bm{w} : \mathrm{Fin}\,m \to \mathbb{R}$. -/
@[expose] def weightedPartialHammingLoss {m : ℕ} (U : Finset (Fin m)) (w : Fin m → ℝ)
    (a y : LabelVec m) : ℝ :=
  ∑ i ∈ U, w i * if a i ≠ y i then 1 else 0

/-- Unfolding formula for `weightedPartialHammingLoss`. -/
lemma weightedPartialHammingLoss_def {m : ℕ} (U : Finset (Fin m)) (w : Fin m → ℝ)
    (a y : LabelVec m) :
    weightedPartialHammingLoss U w a y = ∑ i ∈ U, w i * if a i ≠ y i then 1 else 0 :=
  rfl

/-- Pointwise evaluation formula for `weightedPartialHammingLoss`. -/
@[simp, grind =]
lemma weightedPartialHammingLoss_apply {m : ℕ} (U : Finset (Fin m)) (w : Fin m → ℝ)
    (a y : LabelVec m) :
    weightedPartialHammingLoss U w a y = ∑ i ∈ U, w i * if ¬ a i = y i then 1 else 0 :=
  rfl

/-- Evaluating `weightedPartialHammingLoss` at the all-zero binary vector $\bm{0}$ yields
$\sum_{i \in \mathcal{U}} \mathbbm{1}_{y_i = 1} w_i$. -/
lemma weightedPartialHammingLoss_zero {m : ℕ} (U : Finset (Fin m)) (w : Fin m → ℝ)
    (y : LabelVec m) :
    weightedPartialHammingLoss U w (fun _ ↦ false) y =
      ∑ i ∈ U, if y i = true then w i else 0 := by
  rw [weightedPartialHammingLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases y i <;> simp

/-- Left projection $\mathcal{U}^i =
\{ i \mid \exists j, (i, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2} \}$ of the disagreement
set of two rankings $\sigma_1$ and $\sigma_2$. -/
@[expose] def disagreementLeftSet {m : ℕ} (σ₁ σ₂ : Ranking m) : Finset (Fin m) :=
  (disagreementSet σ₁ σ₂).image Prod.fst

/-- Unfolding formula for `disagreementLeftSet`. -/
lemma disagreementLeftSet_def {m : ℕ} (σ₁ σ₂ : Ranking m) :
    disagreementLeftSet σ₁ σ₂ = (disagreementSet σ₁ σ₂).image Prod.fst :=
  rfl

/-- Right projection $\mathcal{U}^j =
\{ j \mid \exists i, (i, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2} \}$ of the disagreement
set of two rankings $\sigma_1$ and $\sigma_2$. -/
@[expose] def disagreementRightSet {m : ℕ} (σ₁ σ₂ : Ranking m) : Finset (Fin m) :=
  (disagreementSet σ₁ σ₂).image Prod.snd

/-- Unfolding formula for `disagreementRightSet`. -/
lemma disagreementRightSet_def {m : ℕ} (σ₁ σ₂ : Ranking m) :
    disagreementRightSet σ₁ σ₂ = (disagreementSet σ₁ σ₂).image Prod.snd :=
  rfl

/-- Left multiplicity weight $w^{\mathcal{U}^i}_i =
\#\{ (i, \cdot) \in \mathscr{I}_{\sigma_1 \neq \sigma_2} \}$ counting how many times label $i$
appears as the preferred label in `disagreementSet σ₁ σ₂`. -/
@[expose] def disagreementLeftWeight {m : ℕ} (σ₁ σ₂ : Ranking m) (i : Fin m) : ℝ :=
  ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.1 = i)).card

/-- Unfolding formula for `disagreementLeftWeight`. -/
lemma disagreementLeftWeight_def {m : ℕ} (σ₁ σ₂ : Ranking m) (i : Fin m) :
    disagreementLeftWeight σ₁ σ₂ i =
      ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.1 = i)).card :=
  rfl

/-- Right multiplicity weight $w^{\mathcal{U}^j}_j =
\#\{ (\cdot, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2} \}$ counting how many times label $j$
appears as the dispreferred label in `disagreementSet σ₁ σ₂`. -/
@[expose] def disagreementRightWeight {m : ℕ} (σ₁ σ₂ : Ranking m) (j : Fin m) : ℝ :=
  ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.2 = j)).card

/-- Unfolding formula for `disagreementRightWeight`. -/
lemma disagreementRightWeight_def {m : ℕ} (σ₁ σ₂ : Ranking m) (j : Fin m) :
    disagreementRightWeight σ₁ σ₂ j =
      ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.2 = j)).card :=
  rfl

private lemma expected_weightedPartialHammingLoss_zero {m : ℕ} (P : LabelVec m → ℝ)
    (U : Finset (Fin m)) (w : Fin m → ℝ) (σ : Ranking m) :
    expectedLoss P (fun _ y ↦ weightedPartialHammingLoss U w (fun _ ↦ false) y) σ =
      ∑ i ∈ U, w i * marginalProb P i := by
  rw [expectedLoss_def]
  simp_rw [weightedPartialHammingLoss_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [marginalProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  cases y i <;> simp [mul_comm]

private lemma sum_image_mul_card_filter {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (g : β → ℝ) :
    (∑ x ∈ S, g (f x)) =
      ∑ b ∈ S.image f, ((S.filter (fun x ↦ f x = b)).card : ℝ) * g b := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem f hx)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hconst : (∑ x ∈ S.filter (fun x ↦ f x = b), g (f x)) =
      ∑ _x ∈ S.filter (fun x ↦ f x = b), g b := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- Disagreement-set marginal-difference sum rewritten as the difference of two expected weighted
partial Hamming losses evaluated at the all-zero vector $\bm{0}$:
$\sum_{(i, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2}} (P(Y_i = 1) - P(Y_j = 1)) =
\mathbb{E}_P[\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^i}, \cdot)] -
\mathbb{E}_P[\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^j}, \cdot)]$. -/
theorem sum_disagreement_eq_expected_weightedPartialHamming_sub {m : ℕ}
    (P : LabelVec m → ℝ) (σ₁ σ₂ : Ranking m) :
    (∑ p ∈ disagreementSet σ₁ σ₂, (marginalProb P p.1 - marginalProb P p.2)) =
      expectedLoss P (fun _ y ↦
        weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y) σ₁ -
      expectedLoss P (fun _ y ↦
        weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y) σ₁ := by
  rw [Finset.sum_sub_distrib,
    expected_weightedPartialHammingLoss_zero P (disagreementLeftSet σ₁ σ₂)
      (disagreementLeftWeight σ₁ σ₂) σ₁,
    expected_weightedPartialHammingLoss_zero P (disagreementRightSet σ₁ σ₂)
      (disagreementRightWeight σ₁ σ₂) σ₁]
  congr 1
  · exact sum_image_mul_card_filter (disagreementSet σ₁ σ₂) Prod.fst (marginalProb P)
  · exact sum_image_mul_card_filter (disagreementSet σ₁ σ₂) Prod.snd (marginalProb P)

/-- Expected ranking-loss difference between $\sigma_2$ and $\sigma_1$ expressed as the difference
of two expected weighted partial Hamming losses:
$\mathbb{E}_P[\ell_R(\sigma_2, \cdot)] - \mathbb{E}_P[\ell_R(\sigma_1, \cdot)] =
\mathbb{E}_P[\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^i}, \cdot)] -
\mathbb{E}_P[\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^j}, \cdot)]$. -/
theorem expected_rankLoss_sub_eq_weightedPartialHamming_sub {m : ℕ}
    (P : LabelVec m → ℝ) (σ₁ σ₂ : Ranking m) :
    expectedLoss P rankLoss σ₂ - expectedLoss P rankLoss σ₁ =
      expectedLoss P (fun _ y ↦
        weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y) σ₁ -
      expectedLoss P (fun _ y ↦
        weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y) σ₁ := by
  rw [expected_rankLoss_sub_eq_sum_disagreement,
    sum_disagreement_eq_expected_weightedPartialHamming_sub]

/-- Infimum of the disagreement-set marginal-difference sum over $\mathscr{P}$ rewritten as the
lower expectation of the difference of two weighted partial Hamming losses:
$\inf_{P \in \mathscr{P}} \sum_{(i, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2}}
(P(Y_i = 1) - P(Y_j = 1)) =
\underline{\mathbb{E}}[\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^i}, \cdot) -
\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^j}, \cdot)]$. -/
theorem inf_disagreement_eq_inf_weightedPartialHamming_sub {m : ℕ}
    (Pset : Set (LabelVec m → ℝ)) (σ₁ σ₂ : Ranking m) :
    sInf ((fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
      (marginalProb P p.1 - marginalProb P p.2)) '' Pset) =
      lowerExp Pset (fun y ↦
        weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y -
        weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y) := by
  rw [lowerExp_def]
  congr 1
  ext x
  simp only [Set.mem_image]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  have hdiff :
      (∑ y : LabelVec m, P y *
        (weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y -
         weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y)) =
      expectedLoss P (fun _ y ↦
        weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y) σ₁ -
      expectedLoss P (fun _ y ↦
        weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y) σ₁ := by
    simp only [mul_sub, Finset.sum_sub_distrib, expectedLoss_def]
  rw [hdiff, sum_disagreement_eq_expected_weightedPartialHamming_sub P σ₁ σ₂]

/-- Characterization of Maximality dominance under the ranking loss via the lower expectation of
the difference of weighted partial Hamming losses. -/
theorem maximalPref_rankLoss_iff_weightedPartialHamming {m : ℕ}
    (Pset : Set (LabelVec m → ℝ)) (σ₁ σ₂ : Ranking m) :
    MaximalPref rankLoss Pset σ₁ σ₂ ↔
      0 < lowerExp Pset (fun y ↦
        weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y -
        weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y) := by
  rw [maximalPref_rankLoss_iff, inf_disagreement_eq_inf_weightedPartialHamming_sub]

/-! ### Imprecise probabilistic tree (IPT) model and iterated lower expectation -/

/-- Binary imprecise probabilistic tree (IPT) of depth $m$ over $m$ binary labels. A `leaf`
represents the trivial distribution on `LabelVec 0`, and `node lo hi left right` specifies that
conditioned on the prefix, $P(Y_0 = 0) \in [\mathrm{lo}, \mathrm{hi}]$ (branching to `left` when
$Y_0 = 0$ and to `right` with $P(Y_0 = 1) = 1 - P(Y_0 = 0)$ when $Y_0 = 1$). -/
inductive ImpreciseProbTree : ℕ → Type
  | leaf : ImpreciseProbTree 0
  | node {k : ℕ} (lo hi : ℝ) (left right : ImpreciseProbTree k) : ImpreciseProbTree (k + 1)

/-- Validity predicate on an `ImpreciseProbTree m`, requiring every conditional lower/upper
probability bound $[\mathrm{lo}, \mathrm{hi}]$ to satisfy $0 \le \mathrm{lo} \le \mathrm{hi} \le 1$.
-/
@[expose] def ImpreciseProbTree.Valid : {m : ℕ} → ImpreciseProbTree m → Prop
  | 0, .leaf => True
  | _ + 1, .node lo hi left right =>
      0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ left.Valid ∧ right.Valid

/-- Unfolding characterization of `ImpreciseProbTree.Valid` on leaves and internal nodes. -/
lemma ImpreciseProbTree.valid_def :
    ((ImpreciseProbTree.leaf).Valid ↔ True) ∧
    (∀ {k : ℕ} (lo hi : ℝ) (left right : ImpreciseProbTree k),
      (ImpreciseProbTree.node lo hi left right).Valid ↔
        0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ left.Valid ∧ right.Valid) :=
  ⟨Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩

/-- A leaf `ImpreciseProbTree.leaf` is always valid. -/
@[simp]
lemma ImpreciseProbTree.valid_leaf : (ImpreciseProbTree.leaf).Valid :=
  trivial

/-- Node validity characterization for `ImpreciseProbTree.Valid`. -/
@[grind =]
lemma ImpreciseProbTree.valid_node_iff {k : ℕ} (lo hi : ℝ)
    (left right : ImpreciseProbTree k) :
    (ImpreciseProbTree.node lo hi left right).Valid ↔
      0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 ∧ left.Valid ∧ right.Valid :=
  Iff.rfl

/-- Credal set $\mathscr{P}_{\mathcal{T}} \subseteq (\mathscr{Y} \to \mathbb{R})$ of all joint
probability distributions compatible with an imprecise probabilistic tree $\mathcal{T}$. -/
@[expose] def iptCredalSet : {m : ℕ} → ImpreciseProbTree m → Set (LabelVec m → ℝ)
  | 0, .leaf => {P | P (fun i ↦ Fin.elim0 i) = 1}
  | _ + 1, .node lo hi left right =>
      {P | ∃ p ∈ Set.Icc lo hi, ∃ P₀ ∈ iptCredalSet left, ∃ P₁ ∈ iptCredalSet right,
        ∀ y : LabelVec (_ + 1),
          P y = if y 0 = false then p * P₀ (Fin.tail y) else (1 - p) * P₁ (Fin.tail y)}

/-- Unfolding characterization of `iptCredalSet` on leaves and internal nodes. -/
lemma iptCredalSet_def :
    (iptCredalSet ImpreciseProbTree.leaf = {P | P (fun i ↦ Fin.elim0 i) = 1}) ∧
    (∀ {k : ℕ} (lo hi : ℝ) (left right : ImpreciseProbTree k),
      iptCredalSet (ImpreciseProbTree.node lo hi left right) =
        {P | ∃ p ∈ Set.Icc lo hi, ∃ P₀ ∈ iptCredalSet left, ∃ P₁ ∈ iptCredalSet right,
          ∀ y : LabelVec (k + 1),
            P y = if y 0 = false then p * P₀ (Fin.tail y) else (1 - p) * P₁ (Fin.tail y)}) :=
  ⟨rfl, fun _ _ _ _ ↦ rfl⟩

/-- Membership characterization for `iptCredalSet` at a leaf. -/
lemma mem_iptCredalSet_leaf_iff (P : LabelVec 0 → ℝ) :
    P ∈ iptCredalSet ImpreciseProbTree.leaf ↔ P (fun i ↦ Fin.elim0 i) = 1 :=
  Iff.rfl

/-- Membership characterization for `iptCredalSet` at an internal node. -/
lemma mem_iptCredalSet_node_iff {k : ℕ} (lo hi : ℝ)
    (left right : ImpreciseProbTree k) (P : LabelVec (k + 1) → ℝ) :
    P ∈ iptCredalSet (ImpreciseProbTree.node lo hi left right) ↔
      ∃ p ∈ Set.Icc lo hi, ∃ P₀ ∈ iptCredalSet left, ∃ P₁ ∈ iptCredalSet right,
        ∀ y : LabelVec (k + 1),
          P y = if y 0 = false then p * P₀ (Fin.tail y) else (1 - p) * P₁ (Fin.tail y) :=
  Iff.rfl

private def labelVecSuccEquiv (k : ℕ) : Bool × LabelVec k ≃ LabelVec (k + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun y := (y 0, Fin.tail y)
  left_inv p := by
    rcases p with ⟨b, y'⟩
    exact Prod.ext rfl (by simp)
  right_inv y := Fin.cons_self_tail y

private lemma sum_labelVec_zero (g : LabelVec 0 → ℝ) :
    (∑ y : LabelVec 0, g y) = g (fun i ↦ Fin.elim0 i) := by
  refine Finset.sum_eq_single (fun i ↦ Fin.elim0 i) ?_ ?_
  · intro y _ hne
    exact False.elim (hne (funext fun i ↦ Fin.elim0 i))
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_labelVec_succ {k : ℕ} (g : LabelVec (k + 1) → ℝ) :
    (∑ y : LabelVec (k + 1), g y) =
      (∑ y' : LabelVec k, g (Fin.cons false y')) +
        (∑ y' : LabelVec k, g (Fin.cons true y')) := by
  rw [← Fintype.sum_equiv (labelVecSuccEquiv k) (fun p ↦ g (Fin.cons p.1 p.2)) g
    (fun ⟨_, _⟩ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Every valid `ImpreciseProbTree` induces a nonempty probability set (`IsProbSet`). -/
theorem isProbSet_iptCredalSet {m : ℕ} {tree : ImpreciseProbTree m}
    (hvalid : tree.Valid) :
    IsProbSet (iptCredalSet tree) := by
  induction tree with
  | leaf =>
    rw [isProbSet_iff]
    refine ⟨⟨fun _ ↦ 1, rfl⟩, fun P hP ↦ ?_⟩
    rw [mem_iptCredalSet_leaf_iff] at hP
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · have hy : y = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i
      rw [hy, hP]
      exact zero_le_one
    · rw [sum_labelVec_zero, hP]
  | node lo hi left right ih_left ih_right =>
    rw [ImpreciseProbTree.valid_node_iff] at hvalid
    rcases hvalid with ⟨hlo, hlohi, hhi, hleft, hright⟩
    have hprob_left := ih_left hleft
    have hprob_right := ih_right hright
    rw [isProbSet_iff] at hprob_left hprob_right ⊢
    obtain ⟨P₀_wit, hP₀_wit⟩ := hprob_left.1
    obtain ⟨P₁_wit, hP₁_wit⟩ := hprob_right.1
    refine ⟨⟨fun y ↦ if y 0 = false then lo * P₀_wit (Fin.tail y)
      else (1 - lo) * P₁_wit (Fin.tail y), ?_⟩, fun P hP ↦ ?_⟩
    · rw [mem_iptCredalSet_node_iff]
      exact ⟨lo, ⟨le_rfl, hlohi⟩, P₀_wit, hP₀_wit, P₁_wit, hP₁_wit, fun _ ↦ rfl⟩
    · rw [mem_iptCredalSet_node_iff] at hP
      rcases hP with ⟨p, hp, P₀, hP₀, P₁, hP₁, hP⟩
      have hdist₀ := hprob_left.2 P₀ hP₀
      have hdist₁ := hprob_right.2 P₁ hP₁
      have hp0 : 0 ≤ p := le_trans hlo hp.1
      have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (le_trans hp.2 hhi)
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun y ↦ ?_, ?_⟩
      · rw [hP y]
        split_ifs
        · exact mul_nonneg hp0 (hdist₀.nonneg _)
        · exact mul_nonneg hp1 (hdist₁.nonneg _)
      · rw [sum_labelVec_succ]
        have hsum0 : (∑ y' : LabelVec _, P (Fin.cons false y')) = p := by
          have hcongr : (∑ y' : LabelVec _, P (Fin.cons false y')) =
              ∑ y' : LabelVec _, p * P₀ y' := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [hP (Fin.cons false y')]
            simp
          rw [hcongr, ← Finset.mul_sum, hdist₀.sum_eq_one, mul_one]
        have hsum1 : (∑ y' : LabelVec _, P (Fin.cons true y')) = 1 - p := by
          have hcongr : (∑ y' : LabelVec _, P (Fin.cons true y')) =
              ∑ y' : LabelVec _, (1 - p) * P₁ y' := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [hP (Fin.cons true y')]
            simp
          rw [hcongr, ← Finset.mul_sum, hdist₁.sum_eq_one, mul_one]
        rw [hsum0, hsum1]
        ring

private lemma convex_iptCredalSet {m : ℕ} {tree : ImpreciseProbTree m}
    (hvalid : tree.Valid) :
    Convex ℝ (iptCredalSet tree) := by
  induction tree with
  | leaf =>
    intro P hP Q hQ a b _ _ hab
    rw [mem_iptCredalSet_leaf_iff] at hP hQ ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP, hQ, mul_one, hab]
  | node lo hi left right ih_left ih_right =>
    rw [ImpreciseProbTree.valid_node_iff] at hvalid
    rcases hvalid with ⟨hlo, _, hhi, hleft, hright⟩
    have hconv_left := ih_left hleft
    have hconv_right := ih_right hright
    intro P hP Q hQ a b ha hb hab
    rw [mem_iptCredalSet_node_iff] at hP hQ ⊢
    rcases hP with ⟨p, hp, P₀, hP₀, P₁, hP₁, hP⟩
    rcases hQ with ⟨q, hq, Q₀, hQ₀, Q₁, hQ₁, hQ⟩
    let r : ℝ := a * p + b * q
    have hr_mem : r ∈ Set.Icc lo hi := by
      refine ⟨?_, ?_⟩
      · calc
          lo = a * lo + b * lo := by
            have h1 : a * lo + b * lo = (a + b) * lo := by ring
            rw [h1, hab, one_mul]
          _ ≤ a * p + b * q :=
            add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
      · calc
          a * p + b * q ≤ a * hi + b * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
          _ = hi := by
            have h1 : a * hi + b * hi = (a + b) * hi := by ring
            rw [h1, hab, one_mul]
    have hp0 : 0 ≤ p := le_trans hlo hp.1
    have hq0 : 0 ≤ q := le_trans hlo hq.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (le_trans hp.2 hhi)
    have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr (le_trans hq.2 hhi)
    have hleft_ex : ∃ R₀ ∈ iptCredalSet left,
        ∀ y', r * R₀ y' = a * (p * P₀ y') + b * (q * Q₀ y') := by
      by_cases hr0 : r = 0
      · have hap0 : a * p = 0 := by
          have hap_nn : 0 ≤ a * p := mul_nonneg ha hp0
          have hbq_nn : 0 ≤ b * q := mul_nonneg hb hq0
          linarith
        have hbq0 : b * q = 0 := by
          have hap_nn : 0 ≤ a * p := mul_nonneg ha hp0
          have hbq_nn : 0 ≤ b * q := mul_nonneg hb hq0
          linarith
        refine ⟨P₀, hP₀, fun y' ↦ ?_⟩
        rw [hr0, zero_mul, ← mul_assoc, ← mul_assoc, hap0, hbq0, zero_mul, zero_mul, add_zero]
      · have hr_pos : 0 < r :=
          lt_of_le_of_ne (add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0)) (Ne.symm hr0)
        let α₀ : ℝ := (a * p) / r
        let β₀ : ℝ := (b * q) / r
        have hα₀ : 0 ≤ α₀ := div_nonneg (mul_nonneg ha hp0) hr_pos.le
        have hβ₀ : 0 ≤ β₀ := div_nonneg (mul_nonneg hb hq0) hr_pos.le
        have hsum₀ : α₀ + β₀ = 1 := by
          dsimp only [α₀, β₀]
          rw [← add_div]
          exact div_self hr0
        refine ⟨α₀ • P₀ + β₀ • Q₀, hconv_left hP₀ hQ₀ hα₀ hβ₀ hsum₀, fun y' ↦ ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α₀, β₀]
        field_simp [hr0]
    have h1r_eq : 1 - r = a * (1 - p) + b * (1 - q) := by
      dsimp only [r]
      have h1 : (1 : ℝ) = a + b := hab.symm
      linarith
    have hright_ex : ∃ R₁ ∈ iptCredalSet right,
        ∀ y', (1 - r) * R₁ y' = a * ((1 - p) * P₁ y') + b * ((1 - q) * Q₁ y') := by
      by_cases hs0 : 1 - r = 0
      · have hap1 : a * (1 - p) = 0 := by
          have hap_nn : 0 ≤ a * (1 - p) := mul_nonneg ha hp1
          have hbq_nn : 0 ≤ b * (1 - q) := mul_nonneg hb hq1
          linarith
        have hbq1 : b * (1 - q) = 0 := by
          have hap_nn : 0 ≤ a * (1 - p) := mul_nonneg ha hp1
          have hbq_nn : 0 ≤ b * (1 - q) := mul_nonneg hb hq1
          linarith
        refine ⟨P₁, hP₁, fun y' ↦ ?_⟩
        rw [hs0, zero_mul, ← mul_assoc, ← mul_assoc, hap1, hbq1, zero_mul, zero_mul, add_zero]
      · have hs_pos : 0 < 1 - r := by
          have hap_nn : 0 ≤ a * (1 - p) := mul_nonneg ha hp1
          have hbq_nn : 0 ≤ b * (1 - q) := mul_nonneg hb hq1
          exact lt_of_le_of_ne (by linarith) (Ne.symm hs0)
        let α₁ : ℝ := (a * (1 - p)) / (1 - r)
        let β₁ : ℝ := (b * (1 - q)) / (1 - r)
        have hα₁ : 0 ≤ α₁ := div_nonneg (mul_nonneg ha hp1) hs_pos.le
        have hβ₁ : 0 ≤ β₁ := div_nonneg (mul_nonneg hb hq1) hs_pos.le
        have hsum₁ : α₁ + β₁ = 1 := by
          dsimp only [α₁, β₁]
          rw [← add_div, ← h1r_eq]
          exact div_self hs0
        refine ⟨α₁ • P₁ + β₁ • Q₁, hconv_right hP₁ hQ₁ hα₁ hβ₁ hsum₁, fun y' ↦ ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α₁, β₁]
        field_simp [hs0]
    rcases hleft_ex with ⟨R₀, hR₀, hR₀_eq⟩
    rcases hright_ex with ⟨R₁, hR₁, hR₁_eq⟩
    refine ⟨r, hr_mem, R₀, hR₀, R₁, hR₁, fun y ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP y, hQ y]
    split_ifs
    · rw [hR₀_eq]
    · rw [hR₁_eq]

/-- Every valid `ImpreciseProbTree` induces a convex credal set (`IsCredalSet`). -/
theorem isCredalSet_iptCredalSet {m : ℕ} {tree : ImpreciseProbTree m}
    (hvalid : tree.Valid) :
    IsCredalSet (iptCredalSet tree) :=
  (isCredalSet_iff (iptCredalSet tree)).mpr
    ⟨isProbSet_iptCredalSet hvalid, convex_iptCredalSet hvalid⟩

/-- Recursive leaf-to-root backward-induction lower expectation operator on an
`ImpreciseProbTree m`. At a `leaf`, it evaluates $f$ on the unique empty label vector; at
`node lo hi left right`, it recursively computes the conditional lower expectations $v_0, v_1$
on the `false` and `true` branches and minimizes $p v_0 + (1 - p) v_1$ over the interval
endpoints $p \in \{\mathrm{lo}, \mathrm{hi}\}$. -/
@[expose] def iptLowerExp : {m : ℕ} → ImpreciseProbTree m → (LabelVec m → ℝ) → ℝ
  | 0, .leaf, f => f (fun i ↦ Fin.elim0 i)
  | _ + 1, .node lo hi left right, f =>
      let v₀ := iptLowerExp left (fun y' ↦ f (Fin.cons false y'))
      let v₁ := iptLowerExp right (fun y' ↦ f (Fin.cons true y'))
      min (lo * v₀ + (1 - lo) * v₁) (hi * v₀ + (1 - hi) * v₁)

/-- Unfolding characterization of `iptLowerExp` on leaves and internal nodes. -/
lemma iptLowerExp_def :
    (∀ f : LabelVec 0 → ℝ,
      iptLowerExp ImpreciseProbTree.leaf f = f (fun i ↦ Fin.elim0 i)) ∧
    (∀ {k : ℕ} (lo hi : ℝ) (left right : ImpreciseProbTree k)
      (f : LabelVec (k + 1) → ℝ),
      iptLowerExp (ImpreciseProbTree.node lo hi left right) f =
        let v₀ := iptLowerExp left (fun y' ↦ f (Fin.cons false y'))
        let v₁ := iptLowerExp right (fun y' ↦ f (Fin.cons true y'))
        min (lo * v₀ + (1 - lo) * v₁) (hi * v₀ + (1 - hi) * v₁)) :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Leaf evaluation of `iptLowerExp`. -/
lemma iptLowerExp_leaf (f : LabelVec 0 → ℝ) :
    iptLowerExp ImpreciseProbTree.leaf f = f (fun i ↦ Fin.elim0 i) :=
  rfl

/-- Node recursion equation for `iptLowerExp`. -/
lemma iptLowerExp_node {k : ℕ} (lo hi : ℝ) (left right : ImpreciseProbTree k)
    (f : LabelVec (k + 1) → ℝ) :
    iptLowerExp (ImpreciseProbTree.node lo hi left right) f =
      let v₀ := iptLowerExp left (fun y' ↦ f (Fin.cons false y'))
      let v₁ := iptLowerExp right (fun y' ↦ f (Fin.cons true y'))
      min (lo * v₀ + (1 - lo) * v₁) (hi * v₀ + (1 - hi) * v₁) :=
  rfl

private lemma sum_node_prob_mul {k : ℕ} {p : ℝ} {P₀ P₁ : LabelVec k → ℝ}
    {P : LabelVec (k + 1) → ℝ}
    (hP : ∀ y : LabelVec (k + 1),
      P y = if y 0 = false then p * P₀ (Fin.tail y) else (1 - p) * P₁ (Fin.tail y))
    (f : LabelVec (k + 1) → ℝ) :
    (∑ y : LabelVec (k + 1), P y * f y) =
      p * (∑ y' : LabelVec k, P₀ y' * f (Fin.cons false y')) +
        (1 - p) * (∑ y' : LabelVec k, P₁ y' * f (Fin.cons true y')) := by
  rw [sum_labelVec_succ]
  have h0 :
      (∑ y' : LabelVec k, P (Fin.cons false y') * f (Fin.cons false y')) =
      p * (∑ y' : LabelVec k, P₀ y' * f (Fin.cons false y')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [hP (Fin.cons false y')]
    simp [mul_assoc]
  have h1 :
      (∑ y' : LabelVec k, P (Fin.cons true y') * f (Fin.cons true y')) =
      (1 - p) * (∑ y' : LabelVec k, P₁ y' * f (Fin.cons true y')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [hP (Fin.cons true y')]
    simp [mul_assoc]
  rw [h0, h1]

private lemma min_convex_comb_le {lo hi p v₀ v₁ : ℝ} (hlo : lo ≤ p) (hhi : p ≤ hi) :
    min (lo * v₀ + (1 - lo) * v₁) (hi * v₀ + (1 - hi) * v₁) ≤
      p * v₀ + (1 - p) * v₁ := by
  rcases le_total v₀ v₁ with hle | hle
  · refine min_le_of_right_le ?_
    have hnonneg : 0 ≤ (hi - p) * (v₁ - v₀) :=
      mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hle)
    linarith
  · refine min_le_of_left_le ?_
    have hnonneg : 0 ≤ (p - lo) * (v₀ - v₁) :=
      mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hle)
    linarith

/-- **Law of Iterated Lower Expectation**: for every valid binary imprecise probabilistic tree
`tree : ImpreciseProbTree m` and every real-valued function $f : \mathscr{Y} \to \mathbb{R}$,
backward induction `iptLowerExp tree f` equals the global lower expectation
`lowerExp (iptCredalSet tree) f`. -/
theorem iptLowerExp_eq_lowerExp {m : ℕ} {tree : ImpreciseProbTree m}
    (hvalid : tree.Valid) (f : LabelVec m → ℝ) :
    iptLowerExp tree f = lowerExp (iptCredalSet tree) f := by
  induction tree with
  | leaf =>
    rw [iptLowerExp_leaf, lowerExp_def]
    have himg :
        ((fun P : LabelVec 0 → ℝ ↦ ∑ y : LabelVec 0, P y * f y) ''
          iptCredalSet ImpreciseProbTree.leaf) = {f (fun i ↦ Fin.elim0 i)} := by
      ext x
      simp only [Set.mem_image, mem_iptCredalSet_leaf_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, hP, rfl⟩
        rw [sum_labelVec_zero, hP, one_mul]
      · rintro rfl
        refine ⟨fun _ ↦ 1, rfl, ?_⟩
        rw [sum_labelVec_zero, one_mul]
    rw [himg, csInf_singleton]
  | node lo hi left right ih_left ih_right =>
    rw [ImpreciseProbTree.valid_node_iff] at hvalid
    rcases hvalid with ⟨hlo, hlohi, hhi, hleft, hright⟩
    have hprob_all := isProbSet_iptCredalSet
      ((ImpreciseProbTree.valid_node_iff lo hi left right).mpr
        ⟨hlo, hlohi, hhi, hleft, hright⟩)
    have hprob_left := isProbSet_iptCredalSet hleft
    have hprob_right := isProbSet_iptCredalSet hright
    let f₀ : LabelVec _ → ℝ := fun y' ↦ f (Fin.cons false y')
    let f₁ : LabelVec _ → ℝ := fun y' ↦ f (Fin.cons true y')
    have ih₀ : iptLowerExp left f₀ = lowerExp (iptCredalSet left) f₀ := ih_left hleft f₀
    have ih₁ : iptLowerExp right f₁ = lowerExp (iptCredalSet right) f₁ := ih_right hright f₁
    rw [iptLowerExp_node]
    dsimp only
    set v₀ : ℝ := iptLowerExp left f₀
    set v₁ : ℝ := iptLowerExp right f₁
    refine le_antisymm ?_ ?_
    · rw [lowerExp_def]
      obtain ⟨P_wit, hP_wit⟩ := hprob_all.1
      refine le_csInf ⟨_, ⟨P_wit, hP_wit, rfl⟩⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [mem_iptCredalSet_node_iff] at hP
      rcases hP with ⟨p, hp, P₀, hP₀, P₁, hP₁, hP_eq⟩
      have hp0 : 0 ≤ p := le_trans hlo hp.1
      have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (le_trans hp.2 hhi)
      have hv₀_le : v₀ ≤ ∑ y' : LabelVec _, P₀ y' * f₀ y' := by
        rw [ih₀, lowerExp_def]
        exact csInf_le (bddBelow_expImage hprob_left f₀) ⟨P₀, hP₀, rfl⟩
      have hv₁_le : v₁ ≤ ∑ y' : LabelVec _, P₁ y' * f₁ y' := by
        rw [ih₁, lowerExp_def]
        exact csInf_le (bddBelow_expImage hprob_right f₁) ⟨P₁, hP₁, rfl⟩
      have hcomb_min := min_convex_comb_le (v₀ := v₀) (v₁ := v₁) hp.1 hp.2
      have hcomb_exp :
          p * v₀ + (1 - p) * v₁ ≤
            p * (∑ y' : LabelVec _, P₀ y' * f₀ y') +
              (1 - p) * (∑ y' : LabelVec _, P₁ y' * f₁ y') :=
        add_le_add (mul_le_mul_of_nonneg_left hv₀_le hp0)
          (mul_le_mul_of_nonneg_left hv₁_le hp1)
      dsimp only
      rw [sum_node_prob_mul hP_eq f]
      exact le_trans hcomb_min hcomb_exp
    · have hle_of_mem : ∀ p ∈ Set.Icc lo hi,
          lowerExp (iptCredalSet (ImpreciseProbTree.node lo hi left right)) f ≤
            p * v₀ + (1 - p) * v₁ := by
        intro p hp
        have hp0 : 0 ≤ p := le_trans hlo hp.1
        have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (le_trans hp.2 hhi)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hlt₀ : lowerExp (iptCredalSet left) f₀ < v₀ + ε / 2 := by
          rw [← ih₀]
          linarith
        have hlt₁ : lowerExp (iptCredalSet right) f₁ < v₁ + ε / 2 := by
          rw [← ih₁]
          linarith
        rw [lowerExp_def] at hlt₀ hlt₁
        obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hE₀⟩ :=
          exists_lt_of_csInf_lt (hprob_left.1.image _) hlt₀
        obtain ⟨_, ⟨P₁, hP₁, rfl⟩, hE₁⟩ :=
          exists_lt_of_csInf_lt (hprob_right.1.image _) hlt₁
        let P : LabelVec (_ + 1) → ℝ := fun y ↦
          if y 0 = false then p * P₀ (Fin.tail y) else (1 - p) * P₁ (Fin.tail y)
        have hP_mem : P ∈ iptCredalSet (ImpreciseProbTree.node lo hi left right) :=
          (mem_iptCredalSet_node_iff lo hi left right P).mpr
            ⟨p, hp, P₀, hP₀, P₁, hP₁, fun _ ↦ rfl⟩
        have hle_P : lowerExp (iptCredalSet (ImpreciseProbTree.node lo hi left right)) f ≤
            ∑ y : LabelVec (_ + 1), P y * f y := by
          rw [lowerExp_def]
          exact csInf_le (bddBelow_expImage hprob_all f) ⟨P, hP_mem, rfl⟩
        have hsum_P : (∑ y : LabelVec (_ + 1), P y * f y) =
            p * (∑ y' : LabelVec _, P₀ y' * f₀ y') +
              (1 - p) * (∑ y' : LabelVec _, P₁ y' * f₁ y') :=
          sum_node_prob_mul (fun _ ↦ rfl) f
        have hmul₀ : p * (∑ y' : LabelVec _, P₀ y' * f₀ y') ≤ p * (v₀ + ε / 2) :=
          mul_le_mul_of_nonneg_left hE₀.le hp0
        have hmul₁ : (1 - p) * (∑ y' : LabelVec _, P₁ y' * f₁ y') ≤ (1 - p) * (v₁ + ε / 2) :=
          mul_le_mul_of_nonneg_left hE₁.le hp1
        have hbound : p * (v₀ + ε / 2) + (1 - p) * (v₁ + ε / 2) =
            p * v₀ + (1 - p) * v₁ + ε / 2 := by
          ring
        linarith
      exact le_min (hle_of_mem lo ⟨le_rfl, hlohi⟩) (hle_of_mem hi ⟨hlohi, le_rfl⟩)

/-! ### Three-label imprecise probabilistic tree example -/

/-- Subtree of the three-label imprecise probabilistic tree conditioned on
$(Y_0, Y_1) = (0, 0)$, with conditional interval $[7/100, 37/100]$. -/
@[expose] noncomputable def exaIPT00 : ImpreciseProbTree 1 :=
  .node (7 / 100) (37 / 100) .leaf .leaf

/-- Subtree of the three-label imprecise probabilistic tree conditioned on
$(Y_0, Y_1) = (0, 1)$, with conditional interval $[37/100, 67/100]$. -/
@[expose] noncomputable def exaIPT01 : ImpreciseProbTree 1 :=
  .node (37 / 100) (67 / 100) .leaf .leaf

/-- Subtree of the three-label imprecise probabilistic tree conditioned on
$(Y_0, Y_1) = (1, 0)$, with conditional interval $[44/100, 74/100]$. -/
@[expose] noncomputable def exaIPT10 : ImpreciseProbTree 1 :=
  .node (44 / 100) (74 / 100) .leaf .leaf

/-- Subtree of the three-label imprecise probabilistic tree conditioned on
$(Y_0, Y_1) = (1, 1)$, with conditional interval $[63/100, 93/100]$. -/
@[expose] noncomputable def exaIPT11 : ImpreciseProbTree 1 :=
  .node (63 / 100) (93 / 100) .leaf .leaf

/-- Subtree of the three-label imprecise probabilistic tree conditioned on $Y_0 = 0$, with
conditional interval $[34/100, 64/100]$. -/
@[expose] noncomputable def exaIPT0 : ImpreciseProbTree 2 :=
  .node (34 / 100) (64 / 100) exaIPT00 exaIPT01

/-- Subtree of the three-label imprecise probabilistic tree conditioned on $Y_0 = 1$, with
conditional interval $[16/100, 46/100]$. -/
@[expose] noncomputable def exaIPT1 : ImpreciseProbTree 2 :=
  .node (16 / 100) (46 / 100) exaIPT10 exaIPT11

/-- Three-label imprecise probabilistic tree `exaIPT : ImpreciseProbTree 3` over
$\mathscr{Y} = \{0, 1\}^3$ with root interval $[67/100, 96/100]$. -/
@[expose] noncomputable def exaIPT : ImpreciseProbTree 3 :=
  .node (67 / 100) (96 / 100) exaIPT0 exaIPT1

/-- The three-label imprecise probabilistic tree `exaIPT` satisfies `ImpreciseProbTree.Valid`
and therefore defines a convex credal set via `isCredalSet_iptCredalSet`. -/
theorem exaIPT_valid : exaIPT.Valid := by
  simp only [exaIPT, exaIPT0, exaIPT1, exaIPT00, exaIPT01, exaIPT10, exaIPT11,
    ImpreciseProbTree.valid_node_iff, ImpreciseProbTree.valid_leaf]
  norm_num

/-- First ranking of the first three-label comparison pair: $0 \succ 1 \succ 2$. -/
@[expose] def exaTreePair1Fst : Ranking 3 :=
  Equiv.refl (Fin 3)

/-- Second ranking of the first three-label comparison pair: $1 \succ 2 \succ 0$. -/
@[expose] def exaTreePair1Snd : Ranking 3 :=
  (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)

/-- First ranking of the second three-label comparison pair: $0 \succ 2 \succ 1$. -/
@[expose] def exaTreePair2Fst : Ranking 3 :=
  Equiv.swap (1 : Fin 3) 2

/-- Second ranking of the second three-label comparison pair: $2 \succ 1 \succ 0$. -/
@[expose] def exaTreePair2Snd : Ranking 3 :=
  Equiv.swap (0 : Fin 3) 2

/-- Disagreement set $\{(0, 1), (0, 2)\}$ for the first ranking pair
$(0 \succ 1 \succ 2, 1 \succ 2 \succ 0)$. -/
theorem exaTreePair1_disagreement :
    disagreementSet exaTreePair1Fst exaTreePair1Snd = {(0, 1), (0, 2)} := by
  decide

/-- Disagreement set $\{(0, 1), (0, 2)\}$ for the second ranking pair
$(0 \succ 2 \succ 1, 2 \succ 1 \succ 0)$. -/
theorem exaTreePair2_disagreement :
    disagreementSet exaTreePair2Fst exaTreePair2Snd = {(0, 1), (0, 2)} := by
  decide

/-- Left projected index set $\mathcal{U}^i = \{0\}$ for any pair with disagreement set
$\{(0, 1), (0, 2)\}$. -/
lemma disagreementLeftSet_of_eq_exa {σ₁ σ₂ : Ranking 3}
    (h : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2)}) :
    disagreementLeftSet σ₁ σ₂ = {0} := by
  rw [disagreementLeftSet_def, h]
  decide

/-- Right projected index set $\mathcal{U}^j = \{1, 2\}$ for any pair with disagreement set
$\{(0, 1), (0, 2)\}$. -/
lemma disagreementRightSet_of_eq_exa {σ₁ σ₂ : Ranking 3}
    (h : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2)}) :
    disagreementRightSet σ₁ σ₂ = {1, 2} := by
  rw [disagreementRightSet_def, h]
  decide

/-- Left multiplicity weight $w^{\mathcal{U}^i}_0 = 2$ for any pair with disagreement set
$\{(0, 1), (0, 2)\}$. (Note: in the source paper's prose for this three-label example, the
left weight vector is misprinted as $(1, 0, 0)$, whereas the defining formula, the value table,
and the recursive lower-expectation calculation all use $w_0 = 2$.) -/
lemma disagreementLeftWeight_zero_of_eq_exa {σ₁ σ₂ : Ranking 3}
    (h : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2)}) :
    disagreementLeftWeight σ₁ σ₂ 0 = 2 := by
  rw [disagreementLeftWeight_def, h]
  have hcard :
      (({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 = 0)).card = 2 := by
    decide
  rw [hcard]
  norm_num

/-- Right multiplicity weight $w^{\mathcal{U}^j}_1 = 1$ for any pair with disagreement set
$\{(0, 1), (0, 2)\}$. -/
lemma disagreementRightWeight_one_of_eq_exa {σ₁ σ₂ : Ranking 3}
    (h : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2)}) :
    disagreementRightWeight σ₁ σ₂ 1 = 1 := by
  rw [disagreementRightWeight_def, h]
  have hcard :
      (({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.2 = 1)).card = 1 := by
    decide
  rw [hcard]
  norm_num

/-- Right multiplicity weight $w^{\mathcal{U}^j}_2 = 1$ for any pair with disagreement set
$\{(0, 1), (0, 2)\}$. -/
lemma disagreementRightWeight_two_of_eq_exa {σ₁ σ₂ : Ranking 3}
    (h : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2)}) :
    disagreementRightWeight σ₁ σ₂ 2 = 1 := by
  rw [disagreementRightWeight_def, h]
  have hcard :
      (({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.2 = 2)).card = 1 := by
    decide
  rw [hcard]
  norm_num

/-- Weighted partial Hamming loss difference
$\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^i}, \bm{y}) -
\ell_{H\bm{w}}^*(\bm{0}_{\mathcal{U}^j}, \bm{y})$
for the disagreement set $\{(0, 1), (0, 2)\}$ on $\mathscr{Y} = \{0, 1\}^3$. -/
@[expose] noncomputable def exaLossDiff (y : LabelVec 3) : ℝ :=
  weightedPartialHammingLoss (disagreementLeftSet exaTreePair1Fst exaTreePair1Snd)
    (disagreementLeftWeight exaTreePair1Fst exaTreePair1Snd) (fun _ ↦ false) y -
  weightedPartialHammingLoss (disagreementRightSet exaTreePair1Fst exaTreePair1Snd)
    (disagreementRightWeight exaTreePair1Fst exaTreePair1Snd) (fun _ ↦ false) y

/-- Closed-form evaluation of `exaLossDiff` as
$2\,\mathbbm{1}_{y_0 = 1} - (\mathbbm{1}_{y_1 = 1} + \mathbbm{1}_{y_2 = 1})$. -/
lemma exaLossDiff_apply (y : LabelVec 3) :
    exaLossDiff y =
      (if y 0 = true then 2 else 0) -
        ((if y 1 = true then 1 else 0) + (if y 2 = true then 1 else 0)) := by
  rw [exaLossDiff, weightedPartialHammingLoss_zero, weightedPartialHammingLoss_zero,
    disagreementLeftSet_of_eq_exa exaTreePair1_disagreement,
    disagreementRightSet_of_eq_exa exaTreePair1_disagreement]
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [Finset.sum_singleton, Finset.sum_insert h12, Finset.sum_singleton,
    disagreementLeftWeight_zero_of_eq_exa exaTreePair1_disagreement,
    disagreementRightWeight_one_of_eq_exa exaTreePair1_disagreement,
    disagreementRightWeight_two_of_eq_exa exaTreePair1_disagreement]

/-- Explicit three-bit binary label vector constructor `(b₀, b₁, b₂) : LabelVec 3`. -/
@[expose] def exaVec3 (b₀ b₁ b₂ : Bool) : LabelVec 3 :=
  Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ (fun i ↦ Fin.elim0 i)))

private lemma exaLossDiff_vec3 (b₀ b₁ b₂ : Bool) :
    exaLossDiff (exaVec3 b₀ b₁ b₂) =
      (if b₀ = true then 2 else 0) -
        ((if b₁ = true then 1 else 0) + (if b₂ = true then 1 else 0)) := by
  rw [exaLossDiff_apply]
  rfl

private lemma exaLossDiff_000 : exaLossDiff (exaVec3 false false false) = 0 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_001 : exaLossDiff (exaVec3 false false true) = -1 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_010 : exaLossDiff (exaVec3 false true false) = -1 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_011 : exaLossDiff (exaVec3 false true true) = -2 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_100 : exaLossDiff (exaVec3 true false false) = 2 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_101 : exaLossDiff (exaVec3 true false true) = 1 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_110 : exaLossDiff (exaVec3 true true false) = 1 := by
  rw [exaLossDiff_vec3]
  norm_num

private lemma exaLossDiff_111 : exaLossDiff (exaVec3 true true true) = 0 := by
  rw [exaLossDiff_vec3]
  norm_num

/-- List of the 8 leaf values of `exaLossDiff` across $\mathscr{Y} = \{0, 1\}^3$ in lexicographic
order $(0,0,0)$ through $(1,1,1)$. -/
@[expose] noncomputable def exaLeafValues : List ℝ :=
  [ exaLossDiff (exaVec3 false false false),
    exaLossDiff (exaVec3 false false true),
    exaLossDiff (exaVec3 false true false),
    exaLossDiff (exaVec3 false true true),
    exaLossDiff (exaVec3 true false false),
    exaLossDiff (exaVec3 true false true),
    exaLossDiff (exaVec3 true true false),
    exaLossDiff (exaVec3 true true true) ]

/-- Exact evaluation of all 8 leaf values of `exaLeafValues` as `[0, -1, -1, -2, 2, 1, 1, 0]`. -/
theorem exaLeafValues_eq :
    exaLeafValues = [0, -1, -1, -2, 2, 1, 1, 0] := by
  simp only [exaLeafValues, exaLossDiff_000, exaLossDiff_001, exaLossDiff_010, exaLossDiff_011,
    exaLossDiff_100, exaLossDiff_101, exaLossDiff_110, exaLossDiff_111]

/-- Lower expectation $-93/100$ at subtree `exaIPT00` conditioned on $(Y_0, Y_1) = (0, 0)$. -/
theorem exaIPT00_lowerExp :
    iptLowerExp exaIPT00 (fun y'' ↦ exaLossDiff (Fin.cons false (Fin.cons false y''))) =
      -93 / 100 := by
  rw [exaIPT00, iptLowerExp_node, iptLowerExp_leaf, iptLowerExp_leaf]
  change min ((7 / 100) * exaLossDiff (exaVec3 false false false) +
      (1 - 7 / 100) * exaLossDiff (exaVec3 false false true))
    ((37 / 100) * exaLossDiff (exaVec3 false false false) +
      (1 - 37 / 100) * exaLossDiff (exaVec3 false false true)) = -93 / 100
  rw [exaLossDiff_000, exaLossDiff_001]
  norm_num

/-- Lower expectation $-163/100$ at subtree `exaIPT01` conditioned on $(Y_0, Y_1) = (0, 1)$. -/
theorem exaIPT01_lowerExp :
    iptLowerExp exaIPT01 (fun y'' ↦ exaLossDiff (Fin.cons false (Fin.cons true y''))) =
      -163 / 100 := by
  rw [exaIPT01, iptLowerExp_node, iptLowerExp_leaf, iptLowerExp_leaf]
  change min ((37 / 100) * exaLossDiff (exaVec3 false true false) +
      (1 - 37 / 100) * exaLossDiff (exaVec3 false true true))
    ((67 / 100) * exaLossDiff (exaVec3 false true false) +
      (1 - 67 / 100) * exaLossDiff (exaVec3 false true true)) = -163 / 100
  rw [exaLossDiff_010, exaLossDiff_011]
  norm_num

/-- Lower expectation $144/100$ at subtree `exaIPT10` conditioned on $(Y_0, Y_1) = (1, 0)$. -/
theorem exaIPT10_lowerExp :
    iptLowerExp exaIPT10 (fun y'' ↦ exaLossDiff (Fin.cons true (Fin.cons false y''))) =
      144 / 100 := by
  rw [exaIPT10, iptLowerExp_node, iptLowerExp_leaf, iptLowerExp_leaf]
  change min ((44 / 100) * exaLossDiff (exaVec3 true false false) +
      (1 - 44 / 100) * exaLossDiff (exaVec3 true false true))
    ((74 / 100) * exaLossDiff (exaVec3 true false false) +
      (1 - 74 / 100) * exaLossDiff (exaVec3 true false true)) = 144 / 100
  rw [exaLossDiff_100, exaLossDiff_101]
  norm_num

/-- Lower expectation $63/100$ at subtree `exaIPT11` conditioned on $(Y_0, Y_1) = (1, 1)$. -/
theorem exaIPT11_lowerExp :
    iptLowerExp exaIPT11 (fun y'' ↦ exaLossDiff (Fin.cons true (Fin.cons true y''))) =
      63 / 100 := by
  rw [exaIPT11, iptLowerExp_node, iptLowerExp_leaf, iptLowerExp_leaf]
  change min ((63 / 100) * exaLossDiff (exaVec3 true true false) +
      (1 - 63 / 100) * exaLossDiff (exaVec3 true true true))
    ((93 / 100) * exaLossDiff (exaVec3 true true false) +
      (1 - 93 / 100) * exaLossDiff (exaVec3 true true true)) = 63 / 100
  rw [exaLossDiff_110, exaLossDiff_111]
  norm_num

/-- Lower expectation $-1392/1000$ at subtree `exaIPT0` conditioned on $Y_0 = 0$. -/
theorem exaIPT0_lowerExp :
    iptLowerExp exaIPT0 (fun y' ↦ exaLossDiff (Fin.cons false y')) = -1392 / 1000 := by
  rw [exaIPT0, iptLowerExp_node]
  dsimp only
  rw [exaIPT00_lowerExp, exaIPT01_lowerExp]
  norm_num

/-- Lower expectation $7596/10000$ at subtree `exaIPT1` conditioned on $Y_0 = 1$. -/
theorem exaIPT1_lowerExp :
    iptLowerExp exaIPT1 (fun y' ↦ exaLossDiff (Fin.cons true y')) = 7596 / 10000 := by
  rw [exaIPT1, iptLowerExp_node]
  dsimp only
  rw [exaIPT10_lowerExp, exaIPT11_lowerExp]
  norm_num

/-- Exact root backward-induction lower expectation
`iptLowerExp exaIPT exaLossDiff = -1305936 / 1000000`. -/
theorem exaIPT_iptLowerExp :
    iptLowerExp exaIPT exaLossDiff = -1305936 / 1000000 := by
  rw [exaIPT, iptLowerExp_node]
  dsimp only
  rw [exaIPT0_lowerExp, exaIPT1_lowerExp]
  norm_num

/-- Exact credal-set lower expectation
`lowerExp (iptCredalSet exaIPT) exaLossDiff = -1305936 / 1000000`. -/
theorem exaIPT_lowerExp :
    lowerExp (iptCredalSet exaIPT) exaLossDiff = -1305936 / 1000000 := by
  rw [← iptLowerExp_eq_lowerExp exaIPT_valid exaLossDiff, exaIPT_iptLowerExp]

/-- Strict negativity of `lowerExp (iptCredalSet exaIPT) exaLossDiff`. -/
theorem exaIPT_lowerExp_neg :
    lowerExp (iptCredalSet exaIPT) exaLossDiff < 0 := by
  rw [exaIPT_lowerExp]
  norm_num

private lemma not_maximalPref_exaIPT_of_disagreementSet_eq {σ₁ σ₂ : Ranking 3}
    (h : disagreementSet σ₁ σ₂ = {(0, 1), (0, 2)}) :
    ¬ MaximalPref rankLoss (iptCredalSet exaIPT) σ₁ σ₂ := by
  rw [maximalPref_rankLoss_iff_weightedPartialHamming]
  have hfun :
      (fun y : LabelVec 3 ↦
        weightedPartialHammingLoss (disagreementLeftSet σ₁ σ₂)
          (disagreementLeftWeight σ₁ σ₂) (fun _ ↦ false) y -
        weightedPartialHammingLoss (disagreementRightSet σ₁ σ₂)
          (disagreementRightWeight σ₁ σ₂) (fun _ ↦ false) y) = exaLossDiff := by
    ext y
    rw [exaLossDiff_apply, weightedPartialHammingLoss_zero, weightedPartialHammingLoss_zero,
      disagreementLeftSet_of_eq_exa h, disagreementRightSet_of_eq_exa h]
    have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    rw [Finset.sum_singleton, Finset.sum_insert h12, Finset.sum_singleton,
      disagreementLeftWeight_zero_of_eq_exa h,
      disagreementRightWeight_one_of_eq_exa h,
      disagreementRightWeight_two_of_eq_exa h]
  rw [hfun]
  exact not_lt_of_gt exaIPT_lowerExp_neg

/-- The ranking $0 \succ 1 \succ 2$ does not strictly dominate $1 \succ 2 \succ 0$ under
Maximality for the credal set of `exaIPT`. -/
theorem not_maximalPref_exaTreePair1 :
    ¬ MaximalPref rankLoss (iptCredalSet exaIPT) exaTreePair1Fst exaTreePair1Snd :=
  not_maximalPref_exaIPT_of_disagreementSet_eq exaTreePair1_disagreement

/-- The ranking $0 \succ 2 \succ 1$ does not strictly dominate $2 \succ 1 \succ 0$ under
Maximality for the credal set of `exaIPT`. -/
theorem not_maximalPref_exaTreePair2 :
    ¬ MaximalPref rankLoss (iptCredalSet exaIPT) exaTreePair2Fst exaTreePair2Snd :=
  not_maximalPref_exaIPT_of_disagreementSet_eq exaTreePair2_disagreement

attribute [nolint defsWithUnderscore] weightedPartialHammingLoss disagreementLeftSet
  disagreementRightSet disagreementLeftWeight disagreementRightWeight ImpreciseProbTree.Valid
  iptCredalSet iptLowerExp exaIPT00 exaIPT01 exaIPT10 exaIPT11 exaIPT0 exaIPT1 exaIPT
  exaTreePair1Fst exaTreePair1Snd exaTreePair2Fst exaTreePair2Snd exaLossDiff exaVec3
  exaLeafValues

end Papers.arxiv_2210_08576
