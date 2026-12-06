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

public import Papers.arxiv_2210_08576.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skeptical Inference for the Ranking Loss

This module formalizes Section 3 and Section 3.1 of Carranza Alarcón and Nguyen, *"Skeptical
inferences in multi-label ranking with sets of probabilities"* (`arXiv:2210.08576v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2210_08576.rankLoss`, `Papers.arxiv_2210_08576.rankLossAlt`,
  `Papers.arxiv_2210_08576.rankLoss_eq_rankLossAlt`: position-indexed and label-indexed
  formulations of the multi-label ranking loss $\ell_R(\sigma, \bm{y})$ and their equivalence.
- `Papers.arxiv_2210_08576.marginalProb`, `Papers.arxiv_2210_08576.pairProb`,
  `Papers.arxiv_2210_08576.pairProb_false_true_sub_symm`: marginal label relevance probabilities
  $P(Y_i = 1)$, pairwise joint probabilities $P(Y_i = a, Y_j = b)$, and the pairwise marginal
  difference identity.
- `Papers.arxiv_2210_08576.expected_rankLoss_eq_sum_pairProb`,
  `Papers.arxiv_2210_08576.expected_rankLoss_sub_eq_sum_pairProb`: expected ranking loss and
  expected ranking-loss difference expressed via pairwise joint probabilities.
- `Papers.arxiv_2210_08576.expected_rankLoss_sub_eq_sum_disagreement`,
  `Papers.arxiv_2210_08576.maximalPref_rankLoss_iff`: reduction of expected ranking-loss
  differences and the Maximality preference $\sigma_1 \sqsupset_{\ell_R, \mathscr{P}} \sigma_2$
  to sums of marginal differences over the disagreement set $\mathscr{I}_{\sigma_1 \neq \sigma_2}$.
- `Papers.arxiv_2210_08576.expected_rankLoss_sub_swap`,
  `Papers.arxiv_2210_08576.expected_rankLoss_sub_swap_adjacent`,
  `Papers.arxiv_2210_08576.isBayesOptimal_rankLoss_iff_antitone`: transposition identities and
  characterization of Bayes-optimal rankings as sorting labels in nonincreasing order of marginal
  probabilities.
- `Papers.arxiv_2210_08576.HeuristicPref`,
  `Papers.arxiv_2210_08576.maximalPref_of_forall_heuristicPref`,
  `Papers.arxiv_2210_08576.maximalSet_rankLoss_subset_heuristic`,
  `Papers.arxiv_2210_08576.exists_heuristic_not_maximal`: interval-dominance heuristic preference
  and proof that its linear extensions form a strict outer-approximation of the Maximality set.
- `Papers.arxiv_2210_08576.exaPair1Fst`, `Papers.arxiv_2210_08576.exaPair1Snd`, ...,
  `Papers.arxiv_2210_08576.exaPair6Fst`, `Papers.arxiv_2210_08576.exaPair6Snd`,
  `Papers.arxiv_2210_08576.maximalPref_rankLoss_of_disagreementSet_eq_exa`,
  `Papers.arxiv_2210_08576.maximalPref_exaPairs_iff`: verification of the six four-label ranking
  pairs sharing disagreement set $\{(0, 1), (2, 1), (3, 1)\}$.

## Source correspondence

Source file: `mlc_ranking_credal.tex`:

- Section 3 (`mlc_ranking_credal.tex:234-270`, Eq. (7)–(10)): `rankLoss`, `rankLossAlt`,
  `rankLoss_eq_rankLossAlt`, `marginalProb`, `pairProb`, `expected_rankLoss_sub_swap`,
  `expected_rankLoss_sub_swap_positions`, `expected_rankLoss_sub_swap_adjacent`,
  `isBayesOptimal_rankLoss_iff_antitone`, `HeuristicPref`, `maximalPref_of_forall_heuristicPref`,
  `maximalSet_rankLoss_subset_heuristic`, `exists_heuristic_not_maximal`.
- Lemma 1 (`mlc_ranking_credal.tex:274-283`, Eq. (11)): `expected_rankLoss_eq_sum_pairProb`,
  `expected_rankLoss_sub_eq_sum_pairProb`.
- Proposition 1 (`mlc_ranking_credal.tex:287-303`, Eq. (12)):
  `expected_rankLoss_sub_eq_sum_disagreement`, `maximalPref_rankLoss_iff`.
- Example 2 (`mlc_ranking_credal.tex:307-361`, Eq. (13)): `exaPair1Fst`, `exaPair1Snd`,
  `exaPair2Fst`, `exaPair2Snd`, `exaPair3Fst`, `exaPair3Snd`, `exaPair4Fst`, `exaPair4Snd`,
  `exaPair5Fst`, `exaPair5Snd`, `exaPair6Fst`, `exaPair6Snd`, `exaPair1_disagreement`,
  `exaPair2_disagreement`, `exaPair3_disagreement`, `exaPair4_disagreement`,
  `exaPair5_disagreement`, `exaPair6_disagreement`,
  `maximalPref_rankLoss_of_disagreementSet_eq_exa`, `maximalPref_exaPairs_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08576

open scoped BigOperators

/-! ### Ranking loss -/

/-- Position-indexed ranking loss $\ell_R(\sigma, \bm{y}) =
\sum_{i < j} \mathbbm{1}_{y_{\sigma(i)} = 0 \wedge y_{\sigma(j)} = 1}$ counting inverted pairs of
positions where an irrelevant label precedes a relevant label. -/
@[expose] def rankLoss {m : ℕ} (σ : Ranking m) (y : LabelVec m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j ∧ y (σ i) = false ∧ y (σ j) = true then 1 else 0

/-- Unfolding formula for `rankLoss`. -/
lemma rankLoss_def {m : ℕ} (σ : Ranking m) (y : LabelVec m) :
    rankLoss σ y =
      ∑ i : Fin m, ∑ j : Fin m, if i < j ∧ y (σ i) = false ∧ y (σ j) = true then 1 else 0 :=
  rfl

/-- Label-indexed ranking loss
$\sum_{i, j} \mathbbm{1}_{y_i = 1 \wedge y_j = 0 \wedge \sigma^{-1}(j) < \sigma^{-1}(i)}$
counting pairs $(i, j)$ where relevant label $i$ is ranked below irrelevant label $j$. -/
@[expose] def rankLossAlt {m : ℕ} (σ : Ranking m) (y : LabelVec m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if y i = true ∧ y j = false ∧ σ.symm j < σ.symm i then 1 else 0

/-- Unfolding formula for `rankLossAlt`. -/
lemma rankLossAlt_def {m : ℕ} (σ : Ranking m) (y : LabelVec m) :
    rankLossAlt σ y =
      ∑ i : Fin m, ∑ j : Fin m, if y i = true ∧ y j = false ∧ σ.symm j < σ.symm i then 1 else 0 :=
  rfl

/-- The ranking loss `rankLoss σ y` is always nonnegative. -/
lemma rankLoss_nonneg {m : ℕ} (σ : Ranking m) (y : LabelVec m) : 0 ≤ rankLoss σ y := by
  rw [rankLoss_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> norm_num

/-- Equivalence between the position-indexed ranking loss `rankLoss` and the label-indexed
formulation `rankLossAlt`. -/
theorem rankLoss_eq_rankLossAlt {m : ℕ} (σ : Ranking m) (y : LabelVec m) :
    rankLoss σ y = rankLossAlt σ y := by
  rw [rankLoss_def, rankLossAlt_def]
  have hreidx :
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j ∧ y (σ i) = false ∧ y (σ j) = true then (1 : ℝ) else 0) =
      ∑ a : Fin m, ∑ b : Fin m,
        if σ.symm a < σ.symm b ∧ y a = false ∧ y b = true then 1 else 0 := by
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
    refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
    simp only [Equiv.symm_apply_apply]
  rw [hreidx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [and_comm, and_assoc]

/-! ### Marginal and pairwise joint probabilities -/

/-- Marginal relevance probability $P(Y_i = 1) = \sum_{\bm{y} \in \mathscr{Y}}
\mathbbm{1}_{y_i = 1} P(\bm{y})$ of label $i$ under weight function $P$. -/
@[expose] def marginalProb {m : ℕ} (P : LabelVec m → ℝ) (i : Fin m) : ℝ :=
  ∑ y : LabelVec m, if y i = true then P y else 0

/-- Unfolding formula for `marginalProb`. -/
lemma marginalProb_def {m : ℕ} (P : LabelVec m → ℝ) (i : Fin m) :
    marginalProb P i = ∑ y : LabelVec m, if y i = true then P y else 0 :=
  rfl

/-- Pairwise joint probability $P(Y_i = a, Y_j = b) = \sum_{\bm{y} \in \mathscr{Y}}
\mathbbm{1}_{y_i = a \wedge y_j = b} P(\bm{y})$ of labels $i$ and $j$ taking Boolean values $a$
and $b$ under weight function $P$. -/
@[expose] def pairProb {m : ℕ} (P : LabelVec m → ℝ) (i j : Fin m) (a b : Bool) : ℝ :=
  ∑ y : LabelVec m, if y i = a ∧ y j = b then P y else 0

/-- Unfolding formula for `pairProb`. -/
lemma pairProb_def {m : ℕ} (P : LabelVec m → ℝ) (i j : Fin m) (a b : Bool) :
    pairProb P i j a b = ∑ y : LabelVec m, if y i = a ∧ y j = b then P y else 0 :=
  rfl

/-- Marginal relevance probabilities of a probability distribution are nonnegative. -/
lemma marginalProb_nonneg {m : ℕ} {P : LabelVec m → ℝ} (hP : ProbabilityTheory.IsProbDist P)
    (i : Fin m) : 0 ≤ marginalProb P i := by
  rw [marginalProb_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact hP.nonneg y
  · exact le_rfl

/-- Marginal relevance probabilities of a probability distribution are at most $1$. -/
lemma marginalProb_le_one {m : ℕ} {P : LabelVec m → ℝ} (hP : ProbabilityTheory.IsProbDist P)
    (i : Fin m) : marginalProb P i ≤ 1 := by
  rw [marginalProb_def]
  calc
    (∑ y : LabelVec m, if y i = true then P y else 0)
      ≤ ∑ y : LabelVec m, P y := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hP.nonneg y
    _ = 1 := hP.sum_eq_one

/-- Marginal relevance probabilities of a probability distribution lie in $[0, 1]$. -/
lemma marginalProb_mem_Icc {m : ℕ} {P : LabelVec m → ℝ} (hP : ProbabilityTheory.IsProbDist P)
    (i : Fin m) : marginalProb P i ∈ Set.Icc 0 1 :=
  ⟨marginalProb_nonneg hP i, marginalProb_le_one hP i⟩

/-- Marginalizing over the first coordinate of `pairProb P i j _ true` recovers
`marginalProb P j`. -/
lemma pairProb_false_true_add_true_true {m : ℕ} (P : LabelVec m → ℝ) (i j : Fin m) :
    pairProb P i j false true + pairProb P i j true true = marginalProb P j := by
  rw [pairProb_def, pairProb_def, marginalProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  cases y i <;> cases y j <;> simp

/-- Marginalizing over the second coordinate of `pairProb P i j true _` recovers
`marginalProb P i`. -/
lemma pairProb_true_false_add_true_true {m : ℕ} (P : LabelVec m → ℝ) (i j : Fin m) :
    pairProb P i j true false + pairProb P i j true true = marginalProb P i := by
  rw [pairProb_def, pairProb_def, marginalProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  cases y i <;> cases y j <;> simp

/-- Symmetry of `pairProb` under swapping label indices and their Boolean values. -/
lemma pairProb_symm {m : ℕ} (P : LabelVec m → ℝ) (i j : Fin m) (a b : Bool) :
    pairProb P i j a b = pairProb P j i b a := by
  simp only [pairProb_def, and_comm]

/-- Pairwise disagreement probability difference identity:
$P(Y_j = 0, Y_i = 1) - P(Y_i = 0, Y_j = 1) = P(Y_i = 1) - P(Y_j = 1)$. -/
lemma pairProb_false_true_sub_symm {m : ℕ} (P : LabelVec m → ℝ) (i j : Fin m) :
    pairProb P j i false true - pairProb P i j false true =
      marginalProb P i - marginalProb P j := by
  rw [pairProb_symm P j i false true]
  linarith [pairProb_false_true_add_true_true P i j, pairProb_true_false_add_true_true P i j]

private lemma sum_mem_event_eq_marginalProb {m : ℕ} (P : LabelVec m → ℝ) (i : Fin m)
    [DecidablePred (· ∈ ({y : LabelVec m | y i = true} : Set (LabelVec m)))] :
    (∑ y : LabelVec m, if y ∈ ({y : LabelVec m | y i = true} : Set (LabelVec m)) then P y else 0) =
      marginalProb P i := by
  rw [marginalProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y i = true <;> simp [hy]

/-- Rewriting `lowerProb Pset {y | y i = true}` in terms of `marginalProb`. -/
lemma lowerProb_marginal_eq {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (i : Fin m)
    [DecidablePred (· ∈ ({y : LabelVec m | y i = true} : Set (LabelVec m)))] :
    lowerProb Pset {y | y i = true} = sInf ((fun P ↦ marginalProb P i) '' Pset) := by
  rw [lowerProb_def]
  congr 1
  ext x
  simp only [Set.mem_image]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  rw [sum_mem_event_eq_marginalProb]

/-- Rewriting `upperProb Pset {y | y i = true}` in terms of `marginalProb`. -/
lemma upperProb_marginal_eq {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (i : Fin m)
    [DecidablePred (· ∈ ({y : LabelVec m | y i = true} : Set (LabelVec m)))] :
    upperProb Pset {y | y i = true} = sSup ((fun P ↦ marginalProb P i) '' Pset) := by
  rw [upperProb_def]
  congr 1
  ext x
  simp only [Set.mem_image]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  rw [sum_mem_event_eq_marginalProb]

/-! ### Expected ranking loss and disagreement-set reduction -/

/-- Expected ranking loss decomposed into pairwise joint probabilities:
$\mathbb{E}_P[\ell_R(\sigma, \cdot)] = \sum_{i < j} P(Y_{\sigma(i)} = 0, Y_{\sigma(j)} = 1)$. -/
theorem expected_rankLoss_eq_sum_pairProb {m : ℕ} (P : LabelVec m → ℝ) (σ : Ranking m) :
    expectedLoss P rankLoss σ =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then pairProb P (σ i) (σ j) false true else 0 := by
  rw [expectedLoss_def]
  simp_rw [rankLoss_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, true_and, ↓reduceIte, pairProb_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  · simp [hij]

/-- Expected ranking-loss difference between two rankings $\sigma_2$ and $\sigma_1$:
$\mathbb{E}_P[\ell_R(\sigma_2, \cdot)] - \mathbb{E}_P[\ell_R(\sigma_1, \cdot)] =
\sum_{i < j} \bigl(P(Y_{\sigma_2(i)} = 0, Y_{\sigma_2(j)} = 1) -
P(Y_{\sigma_1(i)} = 0, Y_{\sigma_1(j)} = 1)\bigr)$. -/
theorem expected_rankLoss_sub_eq_sum_pairProb {m : ℕ} (P : LabelVec m → ℝ)
    (σ₁ σ₂ : Ranking m) :
    expectedLoss P rankLoss σ₂ - expectedLoss P rankLoss σ₁ =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          pairProb P (σ₂ i) (σ₂ j) false true - pairProb P (σ₁ i) (σ₁ j) false true
        else 0 := by
  rw [expected_rankLoss_eq_sum_pairProb, expected_rankLoss_eq_sum_pairProb,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> simp [hij]

private lemma expected_rankLoss_eq_sum_disagreement_add_agreement {m : ℕ}
    (P : LabelVec m → ℝ) (σ₁ σ₂ : Ranking m) :
    expectedLoss P rankLoss σ₁ =
      (∑ p ∈ disagreementSet σ₁ σ₂, pairProb P p.1 p.2 false true) +
        (∑ p ∈ agreementSet σ₁ σ₂, pairProb P p.1 p.2 false true) := by
  rw [expected_rankLoss_eq_sum_pairProb]
  have hreidx :
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then pairProb P (σ₁ i) (σ₁ j) false true else 0) =
      ∑ a : Fin m, ∑ b : Fin m,
        if σ₁.symm a < σ₁.symm b then pairProb P a b false true else 0 := by
    refine Fintype.sum_equiv σ₁ _ _ fun i ↦ ?_
    refine Fintype.sum_equiv σ₁ _ _ fun j ↦ ?_
    simp only [Equiv.symm_apply_apply]
  rw [hreidx, ← Fintype.sum_prod_type']
  have hfilt :
      (∑ p : Fin m × Fin m,
        if σ₁.symm p.1 < σ₁.symm p.2 then pairProb P p.1 p.2 false true else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ σ₁.symm p.1 < σ₁.symm p.2),
        pairProb P p.1 p.2 false true := by
    rw [← Finset.sum_filter]
  rw [hfilt, ← disagreementSet_union_agreementSet σ₁ σ₂,
    Finset.sum_union (disjoint_disagreementSet_agreementSet σ₁ σ₂)]

/-- Disagreement-set reduction for the expected ranking-loss difference:
$\mathbb{E}_P[\ell_R(\sigma_2, \cdot)] - \mathbb{E}_P[\ell_R(\sigma_1, \cdot)] =
\sum_{(i, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2}} (P(Y_i = 1) - P(Y_j = 1))$. -/
theorem expected_rankLoss_sub_eq_sum_disagreement {m : ℕ} (P : LabelVec m → ℝ)
    (σ₁ σ₂ : Ranking m) :
    expectedLoss P rankLoss σ₂ - expectedLoss P rankLoss σ₁ =
      ∑ p ∈ disagreementSet σ₁ σ₂, (marginalProb P p.1 - marginalProb P p.2) := by
  rw [expected_rankLoss_eq_sum_disagreement_add_agreement P σ₂ σ₁,
    expected_rankLoss_eq_sum_disagreement_add_agreement P σ₁ σ₂]
  have hdis :
      (∑ q ∈ disagreementSet σ₂ σ₁, pairProb P q.1 q.2 false true) =
      ∑ p ∈ disagreementSet σ₁ σ₂, pairProb P p.2 p.1 false true := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
      (fun p _ ↦ rfl)
    · exact (mem_disagreementSet_swap σ₁ σ₂ p).mpr hp
    · exact (mem_disagreementSet_swap σ₂ σ₁ q).mpr hq
  have hagr : agreementSet σ₂ σ₁ = agreementSet σ₁ σ₂ := by
    ext p
    simp only [mem_agreementSet, and_comm]
  rw [hdis, hagr, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ pairProb_false_true_sub_symm P p.1 p.2

/-- Characterization of Maximality preference under the ranking loss in terms of the infimum over
$\mathscr{P}$ of the marginal probability differences on `disagreementSet σ₁ σ₂`. -/
theorem maximalPref_rankLoss_iff {m : ℕ} (Pset : Set (LabelVec m → ℝ))
    (σ₁ σ₂ : Ranking m) :
    MaximalPref rankLoss Pset σ₁ σ₂ ↔
      0 < sInf ((fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
        (marginalProb P p.1 - marginalProb P p.2)) '' Pset) := by
  rw [maximalPref_iff, lowerExp_def]
  have hfun :
      (fun P : LabelVec m → ℝ ↦ ∑ y : LabelVec m, P y * (rankLoss σ₂ y - rankLoss σ₁ y)) =
      (fun P : LabelVec m → ℝ ↦
        ∑ p ∈ disagreementSet σ₁ σ₂, (marginalProb P p.1 - marginalProb P p.2)) := by
    ext P
    have hsub :
        (∑ y : LabelVec m, P y * (rankLoss σ₂ y - rankLoss σ₁ y)) =
        expectedLoss P rankLoss σ₂ - expectedLoss P rankLoss σ₁ := by
      simp only [mul_sub, Finset.sum_sub_distrib, expectedLoss_def]
    rw [hsub, expected_rankLoss_sub_eq_sum_disagreement P σ₁ σ₂]
  rw [hfun]

/-! ### Transpositions and Bayes-optimal rankings -/

private lemma disagreementSet_trans_swap {m : ℕ} (σ : Ranking m) {i j : Fin m}
    (hij : σ.symm i < σ.symm j) :
    let S : Finset (Fin m) :=
      Finset.univ.filter (fun v ↦ σ.symm i < σ.symm v ∧ σ.symm v < σ.symm j)
    disagreementSet (σ.trans (Equiv.swap i j)) σ =
      insert (j, i) (S.image (fun v ↦ (j, v)) ∪ S.image (fun u ↦ (u, i))) := by
  intro S
  have hij_ne : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hij)
  ext ⟨u, v⟩
  simp only [mem_disagreementSet, Equiv.symm_trans_apply, Equiv.symm_swap,
    Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq, S]
  rcases eq_or_ne u i with hui | hui
  · rw [hui]
    rcases eq_or_ne v i with hvi | hvi
    · rw [hvi]
      simp [hij_ne]
    · rcases eq_or_ne v j with hvj | hvj
      · rw [hvj]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        refine iff_of_false (fun h ↦ lt_asymm hij h.1) ?_
        rintro (⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1⟩)
        · exact hij_ne h1
        · exact hij_ne h1.symm
        · exact hij_ne h1
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvi hvj]
        refine iff_of_false (fun h ↦ lt_irrefl _ (lt_trans hij (lt_trans h.1 h.2))) ?_
        rintro (⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1⟩)
        · exact hij_ne h1
        · exact hij_ne h1.symm
        · exact hvi h1.symm
  · rcases eq_or_ne u j with huj | huj
    · rw [huj]
      rcases eq_or_ne v i with hvi | hvi
      · rw [hvi]
        simp [hij]
      · rcases eq_or_ne v j with hvj | hvj
        · rw [hvj]
          simp [hij_ne.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj, hvi]
    · rcases eq_or_ne v i with hvi | hvi
      · rw [hvi]
        simp [Equiv.swap_apply_of_ne_of_ne hui huj, huj, and_comm]
      · rcases eq_or_ne v j with hvj | hvj
        · rw [hvj]
          simp only [Equiv.swap_apply_of_ne_of_ne hui huj, Equiv.swap_apply_right]
          refine iff_of_false (fun h ↦ lt_irrefl _ (lt_trans h.1 (lt_trans hij h.2))) ?_
          rintro (⟨_, h1⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1⟩)
          · exact hij_ne h1.symm
          · exact huj h1.symm
          · exact hij_ne h1
        · simp only [Equiv.swap_apply_of_ne_of_ne hui huj, Equiv.swap_apply_of_ne_of_ne hvi hvj]
          refine iff_of_false (fun h ↦ lt_asymm h.1 h.2) ?_
          rintro (⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1⟩)
          · exact huj h1
          · exact huj h1.symm
          · exact hvi h1.symm

/-- Expected ranking-loss difference induced by swapping two labels $i$ and $j$ in $\sigma$ with
$\sigma^{-1}(i) < \sigma^{-1}(j)$:
$\mathbb{E}_P[\ell_R(\sigma, \cdot)] - \mathbb{E}_P[\ell_R(\sigma \circ (i\,j), \cdot)] =
(P(Y_j = 1) - P(Y_i = 1))(\sigma^{-1}(j) - \sigma^{-1}(i))$. -/
theorem expected_rankLoss_sub_swap {m : ℕ} (P : LabelVec m → ℝ) (σ : Ranking m)
    {i j : Fin m} (hij : σ.symm i < σ.symm j) :
    expectedLoss P rankLoss σ - expectedLoss P rankLoss (σ.trans (Equiv.swap i j)) =
      (marginalProb P j - marginalProb P i) * ((σ.symm j : ℝ) - (σ.symm i : ℝ)) := by
  rw [expected_rankLoss_sub_eq_sum_disagreement P (σ.trans (Equiv.swap i j)) σ]
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun v ↦ σ.symm i < σ.symm v ∧ σ.symm v < σ.symm j)
  have hdis : disagreementSet (σ.trans (Equiv.swap i j)) σ =
      insert (j, i) (S.image (fun v ↦ (j, v)) ∪ S.image (fun u ↦ (u, i))) :=
    disagreementSet_trans_swap σ hij
  have hmem_ji : (j, i) ∉ S.image (fun v ↦ (j, v)) ∪ S.image (fun u ↦ (u, i)) := by
    intro hmem
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨v, hv, heq⟩ | ⟨u, hu, heq⟩
    · rw [Finset.mem_filter] at hv
      exact lt_irrefl _ ((Prod.mk.inj heq).2 ▸ hv.2.1)
    · rw [Finset.mem_filter] at hu
      exact lt_irrefl _ ((Prod.mk.inj heq).1 ▸ hu.2.2)
  have hdisj : Disjoint (S.image (fun v ↦ (j, v))) (S.image (fun u ↦ (u, i))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp1 hp2
    rcases hp1 with ⟨v, _, rfl⟩
    rcases hp2 with ⟨u, hu, heq⟩
    exact lt_irrefl _ ((Prod.mk.inj heq).1 ▸ hu.2)
  rw [hdis, Finset.sum_insert hmem_ji, Finset.sum_union hdisj,
    Finset.sum_image (fun v₁ _ v₂ _ h ↦ (Prod.mk.inj h).2),
    Finset.sum_image (fun u₁ _ u₂ _ h ↦ (Prod.mk.inj h).1)]
  dsimp only
  have hcomb :
      (marginalProb P j - marginalProb P i) +
        ((∑ v ∈ S, (marginalProb P j - marginalProb P v)) +
          (∑ u ∈ S, (marginalProb P u - marginalProb P i))) =
      (marginalProb P j - marginalProb P i) * (1 + (S.card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    have hconst :
        (∑ x ∈ S, ((marginalProb P j - marginalProb P x) +
          (marginalProb P x - marginalProb P i))) =
        ∑ _x ∈ S, (marginalProb P j - marginalProb P i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcomb]
  have hcard : S.card = (σ.symm j).val - (σ.symm i).val - 1 := by
    have hbij : S.card = (Finset.Ioo (σ.symm i).val (σ.symm j).val).card := by
      refine Finset.card_bij (fun v _ ↦ (σ.symm v).val) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hv
        exact Finset.mem_Ioo.mpr ⟨hv.1, hv.2⟩
      · intro v₁ _ v₂ _ heq
        exact σ.symm.injective (Fin.ext heq)
      · intro c hc
        rw [Finset.mem_Ioo] at hc
        refine ⟨σ ⟨c, lt_trans hc.2 (σ.symm j).isLt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, S]
          exact ⟨hc.1, hc.2⟩
        · simp only [Equiv.symm_apply_apply]
    rw [hbij, Nat.card_Ioo]
  have hnat : 1 + ((σ.symm j).val - (σ.symm i).val - 1) = (σ.symm j).val - (σ.symm i).val := by
    have hij_val : (σ.symm i).val < (σ.symm j).val := hij
    omega
  have hcast : (1 : ℝ) + (S.card : ℝ) = (σ.symm j : ℝ) - (σ.symm i : ℝ) := by
    rw [hcard]
    have h1 : (1 : ℝ) + (((σ.symm j).val - (σ.symm i).val - 1 : ℕ) : ℝ) =
        ((1 + ((σ.symm j).val - (σ.symm i).val - 1) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [h1, hnat, Nat.cast_sub (le_of_lt hij)]
  rw [hcast]

/-- Expected ranking-loss difference induced by swapping the labels at two positions $a < b$ in
$\sigma$:
$\mathbb{E}_P[\ell_R(\sigma, \cdot)] - \mathbb{E}_P[\ell_R(\sigma \circ (a\,b), \cdot)] =
(P(Y_{\sigma(b)} = 1) - P(Y_{\sigma(a)} = 1))(b - a)$. -/
theorem expected_rankLoss_sub_swap_positions {m : ℕ} (P : LabelVec m → ℝ) (σ : Ranking m)
    {a b : Fin m} (hab : a < b) :
    expectedLoss P rankLoss σ - expectedLoss P rankLoss ((Equiv.swap a b).trans σ) =
      (marginalProb P (σ b) - marginalProb P (σ a)) * ((b : ℝ) - (a : ℝ)) := by
  have heq : (Equiv.swap a b).trans σ = σ.trans (Equiv.swap (σ a) (σ b)) := by
    ext x
    simp only [Equiv.trans_apply]
    by_cases h1 : x = a
    · subst h1
      simp
    · by_cases h2 : x = b
      · subst h2
        simp
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (σ.injective.ne h1) (σ.injective.ne h2)]
  rw [heq]
  have hab' : σ.symm (σ a) < σ.symm (σ b) := by simpa using hab
  simpa using expected_rankLoss_sub_swap P σ hab'

/-- Expected ranking-loss difference induced by swapping two adjacent positions $a$ and $a + 1$ in
$\sigma$:
$\mathbb{E}_P[\ell_R(\sigma, \cdot)] - \mathbb{E}_P[\ell_R(\sigma \circ (a\;\;a+1), \cdot)] =
P(Y_{\sigma(a+1)} = 1) - P(Y_{\sigma(a)} = 1)$. -/
theorem expected_rankLoss_sub_swap_adjacent {m : ℕ} (P : LabelVec m → ℝ) (σ : Ranking m)
    (a : Fin m) (ha : a.val + 1 < m) :
    expectedLoss P rankLoss σ -
        expectedLoss P rankLoss ((Equiv.swap a ⟨a.val + 1, ha⟩).trans σ) =
      marginalProb P (σ ⟨a.val + 1, ha⟩) - marginalProb P (σ a) := by
  have hab : a < ⟨a.val + 1, ha⟩ := Nat.lt_succ_self a.val
  rw [expected_rankLoss_sub_swap_positions P σ hab]
  have hdiff : ((⟨a.val + 1, ha⟩ : Fin m) : ℝ) - (a : ℝ) = 1 := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, mul_one]

/-- Characterization of Bayes-optimal rankings for the ranking loss: $\sigma$ is Bayes-optimal
under $P$ if and only if $k \mapsto P(Y_{\sigma(k)} = 1)$ is antitone (nonincreasing). -/
theorem isBayesOptimal_rankLoss_iff_antitone {m : ℕ} (P : LabelVec m → ℝ) (σ : Ranking m) :
    IsBayesOptimal P rankLoss σ ↔ Antitone (fun k : Fin m ↦ marginalProb P (σ k)) := by
  rw [isBayesOptimal_iff]
  constructor
  · intro hopt a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle : expectedLoss P rankLoss σ ≤
          expectedLoss P rankLoss ((Equiv.swap a b).trans σ) :=
        hopt ((Equiv.swap a b).trans σ)
      have hsub : 0 ≤ (marginalProb P (σ a) - marginalProb P (σ b)) *
          ((b : ℝ) - (a : ℝ)) := by
        have h := expected_rankLoss_sub_swap_positions P σ hlt
        linarith
      have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by
        have hlt' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      have hdiff : 0 ≤ marginalProb P (σ a) - marginalProb P (σ b) :=
        nonneg_of_mul_nonneg_left hsub hpos
      linarith
  · intro hant σ'
    rw [← sub_nonneg, expected_rankLoss_sub_eq_sum_disagreement]
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rw [mem_disagreementSet] at hp
    have hle := hant hp.1.le
    simp only [Equiv.apply_symm_apply] at hle
    linarith

/-! ### Heuristic interval-dominance preference and four-label example -/

/-- Heuristic pairwise preference $\lambda_i \succ_{\hat{\sigma}^*_{\ell_R, \mathscr{P}}}
\lambda_j$ defined by strict interval dominance $\overline{P}(Y_j = 1) < \underline{P}(Y_i = 1)$.
-/
@[expose] def HeuristicPref {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (i j : Fin m) : Prop :=
  upperProb Pset {y | y j = true} < lowerProb Pset {y | y i = true}

/-- Unfolding formula for `HeuristicPref`. -/
lemma heuristicPref_def {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (i j : Fin m) :
    HeuristicPref Pset i j =
      (upperProb Pset {y | y j = true} < lowerProb Pset {y | y i = true}) :=
  rfl

/-- Characterization of `HeuristicPref` via upper and lower marginal probabilities. -/
@[simp, grind =]
lemma heuristicPref_iff {m : ℕ} (Pset : Set (LabelVec m → ℝ)) (i j : Fin m) :
    HeuristicPref Pset i j ↔
      upperProb Pset {y | y j = true} < lowerProb Pset {y | y i = true} :=
  Iff.rfl

private lemma lowerProb_le_upperProb_event {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) (i : Fin m) :
    lowerProb Pset {y | y i = true} ≤ upperProb Pset {y | y i = true} := by
  obtain ⟨P₀, hP₀⟩ := hPset.1
  rw [lowerProb_def, upperProb_def]
  have h1 := csInf_le (bddBelow_probImage hPset {y | y i = true}) ⟨P₀, hP₀, rfl⟩
  have h2 := le_csSup (bddAbove_probImage hPset {y | y i = true}) ⟨P₀, hP₀, rfl⟩
  exact le_trans h1 h2

/-- Over any probability set, `HeuristicPref` is asymmetric. -/
lemma heuristicPref_asymm {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    {i j : Fin m} (hij : HeuristicPref Pset i j) : ¬ HeuristicPref Pset j i := by
  rw [heuristicPref_iff] at hij ⊢
  have hi := lowerProb_le_upperProb_event hPset i
  have hj := lowerProb_le_upperProb_event hPset j
  linarith

/-- Over any probability set, `HeuristicPref` is transitive. -/
lemma heuristicPref_trans {m : ℕ} {Pset : Set (LabelVec m → ℝ)} (hPset : IsProbSet Pset)
    {i j k : Fin m} (hij : HeuristicPref Pset i j) (hjk : HeuristicPref Pset j k) :
    HeuristicPref Pset i k := by
  rw [heuristicPref_iff] at hij hjk ⊢
  have hj := lowerProb_le_upperProb_event hPset j
  linarith

private lemma lowerProb_le_marginalProb {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) {P : LabelVec m → ℝ} (hP : P ∈ Pset) (i : Fin m) :
    lowerProb Pset {y | y i = true} ≤ marginalProb P i := by
  rw [lowerProb_def]
  have hle := csInf_le (bddBelow_probImage hPset {y | y i = true}) ⟨P, hP, rfl⟩
  simpa only [Set.mem_ofPred_eq, marginalProb_def] using hle

private lemma marginalProb_le_upperProb {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) {P : LabelVec m → ℝ} (hP : P ∈ Pset) (i : Fin m) :
    marginalProb P i ≤ upperProb Pset {y | y i = true} := by
  rw [upperProb_def]
  have hle := le_csSup (bddAbove_probImage hPset {y | y i = true}) ⟨P, hP, rfl⟩
  simpa only [Set.mem_ofPred_eq, marginalProb_def] using hle

/-- If two distinct rankings $\sigma_1$ and $\sigma_2$ satisfy `HeuristicPref Pset p.1 p.2` on
every pair $p \in \mathscr{I}_{\sigma_1 \neq \sigma_2}$, then $\sigma_1$ strictly dominates
$\sigma_2$ under Maximality (`MaximalPref rankLoss Pset σ₁ σ₂`). -/
theorem maximalPref_of_forall_heuristicPref {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) {σ₁ σ₂ : Ranking m}
    (hne : (disagreementSet σ₁ σ₂).Nonempty)
    (h : ∀ p ∈ disagreementSet σ₁ σ₂, HeuristicPref Pset p.1 p.2) :
    MaximalPref rankLoss Pset σ₁ σ₂ := by
  rw [maximalPref_rankLoss_iff]
  let δ : Fin m × Fin m → ℝ := fun p ↦
    lowerProb Pset {y | y p.1 = true} - upperProb Pset {y | y p.2 = true}
  have hδ_pos : ∀ p ∈ disagreementSet σ₁ σ₂, 0 < δ p := by
    intro p hp
    have hhp := h p hp
    rw [heuristicPref_iff] at hhp
    exact sub_pos.mpr hhp
  have hsum_pos : 0 < ∑ p ∈ disagreementSet σ₁ σ₂, δ p :=
    Finset.sum_pos hδ_pos hne
  obtain ⟨P₀, hP₀⟩ := hPset.1
  have hne_img :
      ((fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
        (marginalProb P p.1 - marginalProb P p.2)) '' Pset).Nonempty :=
    ⟨_, ⟨P₀, hP₀, rfl⟩⟩
  have hle_img :
      ∀ x ∈ (fun P ↦ ∑ p ∈ disagreementSet σ₁ σ₂,
        (marginalProb P p.1 - marginalProb P p.2)) '' Pset,
      (∑ p ∈ disagreementSet σ₁ σ₂, δ p) ≤ x := by
    rintro _ ⟨P, hP, rfl⟩
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 := lowerProb_le_marginalProb hPset hP p.1
    have h2 := marginalProb_le_upperProb hPset hP p.2
    dsimp only [δ]
    linarith
  exact lt_of_lt_of_le hsum_pos (le_csInf hne_img hle_img)

/-- Every ranking in `maximalSet rankLoss Pset` is a linear extension of `HeuristicPref Pset`:
if $\overline{P}(Y_j = 1) < \underline{P}(Y_i = 1)$, then $\lambda_i \succ_\sigma \lambda_j$. -/
theorem maximalSet_rankLoss_subset_heuristic {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) {σ : Ranking m} (hσ : σ ∈ maximalSet rankLoss Pset)
    {i j : Fin m} (hij : HeuristicPref Pset i j) : Prefers σ i j := by
  have hne : i ≠ j := fun heq ↦ heuristicPref_asymm hPset hij (heq ▸ hij)
  rcases prefers_total σ hne with hpref | hji
  · exact hpref
  · exfalso
    rw [mem_maximalSet_iff] at hσ
    apply hσ (σ.trans (Equiv.swap j i))
    rw [maximalPref_iff, lowerExp_def]
    rw [heuristicPref_iff] at hij
    let δ : ℝ := lowerProb Pset {y | y i = true} - upperProb Pset {y | y j = true}
    have hδ : 0 < δ := sub_pos.mpr hij
    obtain ⟨P₀, hP₀⟩ := hPset.1
    have hne_img :
        ((fun P ↦ ∑ y : LabelVec m,
          P y * (rankLoss σ y - rankLoss (σ.trans (Equiv.swap j i)) y)) '' Pset).Nonempty :=
      ⟨_, ⟨P₀, hP₀, rfl⟩⟩
    have hle_img :
        ∀ x ∈ (fun P ↦ ∑ y : LabelVec m,
          P y * (rankLoss σ y - rankLoss (σ.trans (Equiv.swap j i)) y)) '' Pset,
        δ ≤ x := by
      rintro _ ⟨P, hP, rfl⟩
      change δ ≤ ∑ y : LabelVec m, P y * (rankLoss σ y - rankLoss (σ.trans (Equiv.swap j i)) y)
      have hsub1 :
          (∑ y : LabelVec m, P y * (rankLoss σ y - rankLoss (σ.trans (Equiv.swap j i)) y)) =
          expectedLoss P rankLoss σ - expectedLoss P rankLoss (σ.trans (Equiv.swap j i)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, expectedLoss_def]
      rw [hsub1, expected_rankLoss_sub_swap P σ ((prefers_iff σ j i).mp hji)]
      have h1 := lowerProb_le_marginalProb hPset hP i
      have h2 := marginalProb_le_upperProb hPset hP j
      have hmarg : δ ≤ marginalProb P i - marginalProb P j := by
        dsimp only [δ]
        linarith
      have hpos_diff : (1 : ℝ) ≤ (σ.symm i : ℝ) - (σ.symm j : ℝ) := by
        have hlt_nat : (σ.symm j).val + 1 ≤ (σ.symm i).val := (prefers_iff σ j i).mp hji
        have hlt_real : ((σ.symm j).val : ℝ) + 1 ≤ ((σ.symm i).val : ℝ) := by exact_mod_cast hlt_nat
        linarith
      nlinarith
    exact lt_of_lt_of_le hδ (le_csInf hne_img hle_img)

private lemma isProbDist_convex_comb_rl {m : ℕ} {P₀ P₁ : LabelVec m → ℝ}
    (h₀ : ProbabilityTheory.IsProbDist P₀) (h₁ : ProbabilityTheory.IsProbDist P₁)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ProbabilityTheory.IsProbDist (a • P₀ + b • P₁) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₀.nonneg y)) (mul_nonneg hb (h₁.nonneg y))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₀.sum_eq_one, h₁.sum_eq_one, mul_one, hab]

private lemma marginalProb_add_smul {m : ℕ} (P Q : LabelVec m → ℝ) (a b : ℝ) (i : Fin m) :
    marginalProb (a • P + b • Q) i = a * marginalProb P i + b * marginalProb Q i := by
  simp only [marginalProb_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

private lemma marginalProb_pi_single {m : ℕ} (y₀ : LabelVec m) (i : Fin m) :
    marginalProb (Pi.single y₀ (1 : ℝ)) i = if y₀ i = true then 1 else 0 := by
  rw [marginalProb_def, Finset.sum_eq_single y₀]
  · simp
  · intro y _ hne
    simp [hne]
  · simp

/-- Strict outer-approximation witness: there exists a nontrivial convex credal set `Pset` over
`LabelVec 2` and a complete ranking `σ` that respects every strict `HeuristicPref Pset` relation
yet does not belong to `maximalSet rankLoss Pset`. -/
theorem exists_heuristic_not_maximal :
    ∃ (Pset : Set (LabelVec 2 → ℝ)) (σ : Ranking 2),
      IsCredalSet Pset ∧
      (∀ i j : Fin 2, HeuristicPref Pset i j → Prefers σ i j) ∧
      σ ∉ maximalSet rankLoss Pset := by
  let y₁₀ : LabelVec 2 := fun k ↦ if k = 0 then true else false
  let y₀₁ : LabelVec 2 := fun k ↦ if k = 1 then true else false
  let y₀₀ : LabelVec 2 := fun _ ↦ false
  let P₀ : LabelVec 2 → ℝ := (3 / 5 : ℝ) • Pi.single y₁₀ 1 + (2 / 5 : ℝ) • Pi.single y₀₁ 1
  let P₁ : LabelVec 2 → ℝ := (1 / 5 : ℝ) • Pi.single y₁₀ 1 + (4 / 5 : ℝ) • Pi.single y₀₀ 1
  have h₀ : ProbabilityTheory.IsProbDist P₀ :=
    isProbDist_convex_comb_rl (ProbabilityTheory.isProbDist_pi_single y₁₀)
      (ProbabilityTheory.isProbDist_pi_single y₀₁) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : ProbabilityTheory.IsProbDist P₁ :=
    isProbDist_convex_comb_rl (ProbabilityTheory.isProbDist_pi_single y₁₀)
      (ProbabilityTheory.isProbDist_pi_single y₀₀) (by norm_num) (by norm_num) (by norm_num)
  let Pset : Set (LabelVec 2 → ℝ) := segment ℝ P₀ P₁
  have hcred : IsCredalSet Pset := by
    rw [isCredalSet_iff, isProbSet_iff]
    refine ⟨⟨⟨P₀, left_mem_segment ℝ P₀ P₁⟩, ?_⟩, convex_segment P₀ P₁⟩
    intro P hP
    change P ∈ segment ℝ P₀ P₁ at hP
    rw [segment_eq_image'] at hP
    rcases hP with ⟨t, ht, rfl⟩
    have hsub : (1 - t) • P₀ + t • P₁ = P₀ + t • (P₁ - P₀) := by
      ext y
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    dsimp only
    rw [← hsub]
    exact isProbDist_convex_comb_rl h₀ h₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hP0_m0 : marginalProb P₀ 0 = 3 / 5 := by
    rw [marginalProb_add_smul, marginalProb_pi_single, marginalProb_pi_single]
    norm_num [y₁₀, y₀₁]
  have hP0_m1 : marginalProb P₀ 1 = 2 / 5 := by
    rw [marginalProb_add_smul, marginalProb_pi_single, marginalProb_pi_single]
    norm_num [y₁₀, y₀₁]
  have hP1_m0 : marginalProb P₁ 0 = 1 / 5 := by
    rw [marginalProb_add_smul, marginalProb_pi_single, marginalProb_pi_single]
    norm_num [y₁₀, y₀₀]
  have hP1_m1 : marginalProb P₁ 1 = 0 := by
    rw [marginalProb_add_smul, marginalProb_pi_single, marginalProb_pi_single]
    norm_num [y₁₀, y₀₀]
  let σ : Ranking 2 := Equiv.swap (0 : Fin 2) 1
  refine ⟨Pset, σ, hcred, ?_, ?_⟩
  · intro i j hij
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rw [heuristicPref_iff] at hij
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · have h1 := lowerProb_le_marginalProb hcred.1 (right_mem_segment ℝ P₀ P₁) 0
      have h2 := marginalProb_le_upperProb hcred.1 (left_mem_segment ℝ P₀ P₁) 0
      linarith
    · have h1 := lowerProb_le_marginalProb hcred.1 (right_mem_segment ℝ P₀ P₁) 0
      have h2 := marginalProb_le_upperProb hcred.1 (left_mem_segment ℝ P₀ P₁) 1
      linarith
    · have h1 := lowerProb_le_marginalProb hcred.1 (right_mem_segment ℝ P₀ P₁) 1
      have h2 := marginalProb_le_upperProb hcred.1 (left_mem_segment ℝ P₀ P₁) 0
      linarith
    · have h1 := lowerProb_le_marginalProb hcred.1 (right_mem_segment ℝ P₀ P₁) 1
      have h2 := marginalProb_le_upperProb hcred.1 (left_mem_segment ℝ P₀ P₁) 1
      linarith
  · rw [mem_maximalSet_iff]
    push Not
    refine ⟨Equiv.refl (Fin 2), ?_⟩
    rw [maximalPref_rankLoss_iff]
    have hdis : disagreementSet (Equiv.refl (Fin 2)) σ = {(0, 1)} := by
      decide
    rw [hdis]
    have himg :
        ((fun P ↦ ∑ p ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)),
          (marginalProb P p.1 - marginalProb P p.2)) '' Pset) = {1 / 5} := by
      ext x
      simp only [Finset.sum_singleton, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, hP, rfl⟩
        change P ∈ segment ℝ P₀ P₁ at hP
        rw [segment_eq_image'] at hP
        rcases hP with ⟨t, _, rfl⟩
        have hsub : (1 - t) • P₀ + t • P₁ = P₀ + t • (P₁ - P₀) := by
          ext y
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        dsimp only
        rw [← hsub, marginalProb_add_smul P₀ P₁, marginalProb_add_smul P₀ P₁,
          hP0_m0, hP1_m0, hP0_m1, hP1_m1]
        ring
      · rintro rfl
        refine ⟨P₀, left_mem_segment ℝ P₀ P₁, ?_⟩
        rw [hP0_m0, hP0_m1]
        ring
    rw [himg, csInf_singleton]
    norm_num

/-! ### Four-label disagreement example -/

/-- First ranking of pair 1: $0 \succ 2 \succ 3 \succ 1$. -/
@[expose] def exaPair1Fst : Ranking 4 := exaSigma1

/-- Second ranking of pair 1: $1 \succ 0 \succ 2 \succ 3$. -/
@[expose] def exaPair1Snd : Ranking 4 := exaSigma2

/-- First ranking of pair 2: $0 \succ 3 \succ 2 \succ 1$. -/
@[expose] def exaPair2Fst : Ranking 4 := Equiv.swap (1 : Fin 4) 3

/-- Second ranking of pair 2: $1 \succ 0 \succ 3 \succ 2$. -/
@[expose] def exaPair2Snd : Ranking 4 := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (2 : Fin 4) 3)

/-- First ranking of pair 3: $2 \succ 0 \succ 3 \succ 1$. -/
@[expose] def exaPair3Fst : Ranking 4 := (Equiv.swap (0 : Fin 4) 1).trans exaSigma1

/-- Second ranking of pair 3: $1 \succ 2 \succ 0 \succ 3$. -/
@[expose] def exaPair3Snd : Ranking 4 := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap (0 : Fin 4) 1)

/-- First ranking of pair 4: $3 \succ 0 \succ 2 \succ 1$. -/
@[expose] def exaPair4Fst : Ranking 4 := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (1 : Fin 4) 3)

/-- Second ranking of pair 4: $1 \succ 3 \succ 0 \succ 2$. -/
@[expose] def exaPair4Snd : Ranking 4 :=
  ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (2 : Fin 4) 3)).trans (Equiv.swap (1 : Fin 4) 3)

/-- First ranking of pair 5: $2 \succ 3 \succ 0 \succ 1$. -/
@[expose] def exaPair5Fst : Ranking 4 := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)

/-- Second ranking of pair 5: $1 \succ 2 \succ 3 \succ 0$. -/
@[expose] def exaPair5Snd : Ranking 4 :=
  ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap (2 : Fin 4) 3)).trans (Equiv.swap (1 : Fin 4) 2)

/-- First ranking of pair 6: $3 \succ 2 \succ 0 \succ 1$. -/
@[expose] def exaPair6Fst : Ranking 4 :=
  ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (2 : Fin 4) 3)).trans (Equiv.swap (1 : Fin 4) 2)

/-- Second ranking of pair 6: $1 \succ 3 \succ 2 \succ 0$. -/
@[expose] def exaPair6Snd : Ranking 4 := (Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 3)

/-- Disagreement set for pair 1 equals $\{(0, 1), (2, 1), (3, 1)\}$. -/
theorem exaPair1_disagreement :
    disagreementSet exaPair1Fst exaPair1Snd = {(0, 1), (2, 1), (3, 1)} :=
  exaSetDisagreements_disagreement

/-- Disagreement set for pair 2 equals $\{(0, 1), (2, 1), (3, 1)\}$. -/
theorem exaPair2_disagreement :
    disagreementSet exaPair2Fst exaPair2Snd = {(0, 1), (2, 1), (3, 1)} := by
  decide

/-- Disagreement set for pair 3 equals $\{(0, 1), (2, 1), (3, 1)\}$. -/
theorem exaPair3_disagreement :
    disagreementSet exaPair3Fst exaPair3Snd = {(0, 1), (2, 1), (3, 1)} := by
  decide

/-- Disagreement set for pair 4 equals $\{(0, 1), (2, 1), (3, 1)\}$. -/
theorem exaPair4_disagreement :
    disagreementSet exaPair4Fst exaPair4Snd = {(0, 1), (2, 1), (3, 1)} := by
  decide

/-- Disagreement set for pair 5 equals $\{(0, 1), (2, 1), (3, 1)\}$. -/
theorem exaPair5_disagreement :
    disagreementSet exaPair5Fst exaPair5Snd = {(0, 1), (2, 1), (3, 1)} := by
  decide

/-- Disagreement set for pair 6 equals $\{(0, 1), (2, 1), (3, 1)\}$. -/
theorem exaPair6_disagreement :
    disagreementSet exaPair6Fst exaPair6Snd = {(0, 1), (2, 1), (3, 1)} := by
  decide

/-- Characterization of Maximality preference under `rankLoss` for any four-label ranking pair
whose disagreement set equals $\{(0, 1), (2, 1), (3, 1)\}$ via positivity of the lower
expectation of
$\mathbbm{1}_{y_0 = 1} + \mathbbm{1}_{y_2 = 1} + \mathbbm{1}_{y_3 = 1} - 3\,\mathbbm{1}_{y_1 = 1}$.
-/
theorem maximalPref_rankLoss_of_disagreementSet_eq_exa (Pset : Set (LabelVec 4 → ℝ))
    {σ₁ σ₂ : Ranking 4} (h : disagreementSet σ₁ σ₂ = {(0, 1), (2, 1), (3, 1)}) :
    MaximalPref rankLoss Pset σ₁ σ₂ ↔
      0 < lowerExp Pset (fun y : LabelVec 4 ↦
        (if y 0 = true then 1 else 0) + (if y 2 = true then 1 else 0) +
        (if y 3 = true then 1 else 0) - 3 * (if y 1 = true then 1 else 0)) := by
  rw [maximalPref_rankLoss_iff, lowerExp_def, h]
  refine iff_of_eq (congrArg (fun S ↦ 0 < sInf S) ?_)
  ext x
  simp only [Set.mem_image]
  refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  have hdistinct :
      (0, (1 : Fin 4)) ∉ ({(2, 1), (3, 1)} : Finset (Fin 4 × Fin 4)) ∧
      (2, (1 : Fin 4)) ∉ ({(3, 1)} : Finset (Fin 4 × Fin 4)) := by
    decide
  have hsum :
      (∑ p ∈ ({(0, 1), (2, 1), (3, 1)} : Finset (Fin 4 × Fin 4)),
        (marginalProb P p.1 - marginalProb P p.2)) =
      ∑ y : LabelVec 4, P y *
        ((if y 0 = true then 1 else 0) + (if y 2 = true then 1 else 0) +
        (if y 3 = true then 1 else 0) - 3 * (if y 1 = true then 1 else 0)) := by
    rw [Finset.sum_insert hdistinct.1, Finset.sum_insert hdistinct.2, Finset.sum_singleton]
    have hterm : ∀ y : LabelVec 4,
        P y * ((if y 0 = true then 1 else 0) + (if y 2 = true then 1 else 0) +
          (if y 3 = true then 1 else 0) - 3 * (if y 1 = true then 1 else 0)) =
        (if y 0 = true then P y else 0) + (if y 2 = true then P y else 0) +
          (if y 3 = true then P y else 0) - 3 * (if y 1 = true then P y else 0) := by
      intro y
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← marginalProb_def]
    ring
  rw [hsum]

/-- Equivalence of all six four-label Maximality comparisons sharing disagreement set
$\{(0, 1), (2, 1), (3, 1)\}$ with positivity of the lower expectation of
$\mathbbm{1}_{y_0 = 1} + \mathbbm{1}_{y_2 = 1} + \mathbbm{1}_{y_3 = 1} - 3\,\mathbbm{1}_{y_1 = 1}$.
-/
theorem maximalPref_exaPairs_iff (Pset : Set (LabelVec 4 → ℝ)) :
    (MaximalPref rankLoss Pset exaPair1Fst exaPair1Snd ∧
     MaximalPref rankLoss Pset exaPair2Fst exaPair2Snd ∧
     MaximalPref rankLoss Pset exaPair3Fst exaPair3Snd ∧
     MaximalPref rankLoss Pset exaPair4Fst exaPair4Snd ∧
     MaximalPref rankLoss Pset exaPair5Fst exaPair5Snd ∧
     MaximalPref rankLoss Pset exaPair6Fst exaPair6Snd) ↔
    0 < lowerExp Pset (fun y : LabelVec 4 ↦
      (if y 0 = true then 1 else 0) + (if y 2 = true then 1 else 0) +
      (if y 3 = true then 1 else 0) - 3 * (if y 1 = true then 1 else 0)) := by
  simp only [maximalPref_rankLoss_of_disagreementSet_eq_exa Pset exaPair1_disagreement,
    maximalPref_rankLoss_of_disagreementSet_eq_exa Pset exaPair2_disagreement,
    maximalPref_rankLoss_of_disagreementSet_eq_exa Pset exaPair3_disagreement,
    maximalPref_rankLoss_of_disagreementSet_eq_exa Pset exaPair4_disagreement,
    maximalPref_rankLoss_of_disagreementSet_eq_exa Pset exaPair5_disagreement,
    maximalPref_rankLoss_of_disagreementSet_eq_exa Pset exaPair6_disagreement, and_self]

attribute [nolint defsWithUnderscore] rankLoss rankLossAlt marginalProb pairProb HeuristicPref
  exaPair1Fst exaPair1Snd exaPair2Fst exaPair2Snd exaPair3Fst exaPair3Snd exaPair4Fst exaPair4Snd
  exaPair5Fst exaPair5Snd exaPair6Fst exaPair6Snd

end Papers.arxiv_2210_08576
